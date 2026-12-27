import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2476681 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144046262788145326) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 3424627) (lf 125905692598437) (lf 125905692598437)) (lf 4362592289) (lf 53332555817045)) (node (node (lf 1695903) (lf 2089087) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 1187975) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 140202833862863)) (node (node (lf 963857191810515078) (lf 3293455) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417827) (lf 105563317338136) (lf 417827) (lf 417827)) (lf 6375989323) (lf 129757943210180)) (node (node (lf 6375596059) (lf 3227975) (lf 6375596059) (lf 6375596059)) (node (lf 11584825526706189451290) (lf 138552693194836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 52232775721031) (lf 6644391979))) (node (node (node (lf 1089541) (lf 141303419347177) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 3416479) (lf 96218610196643) (lf 96218610196643)) (lf 1153027620231151776) (lf 105180088500219139439820828)) (node (node (lf 5570207763) (lf 141304359002305) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 14630838362) (lf 3288719403) (lf 3288719403)) (lf 15638143185) (lf 53332690051153)) (node (node (lf 972865490711117960) (lf 3522845) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12617949332) (lf 119858042454056) (lf 12617949332) (lf 12617949332)) (lf 53331750412365) (lf 131407143297191)) (node (node (lf 53330676293663) (lf 3490133) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311901) (lf 139652607492186) (lf 68723839311901) (lf 68723839311901)) (lf 53332287348821) (lf 68727060930661))) (node (node (node (lf 1630343) (lf 8121032793) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 10200743941) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 46732801187861) (lf 141303419248833) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 10201735192) (lf 16040452267) (lf 16040452267)) (lf 120410416455883) (lf 123710025113761)) (node (node (lf 837756402579759250) (lf 3457325) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 434217) (lf 131953475846196) (lf 434217) (lf 434217)) (lf 5839167571) (lf 66528037642281)) (node (node (lf 1335331) (lf 3408225) (lf 1335331) (lf 1335331)) (node (lf 139101174472877) (lf 136355548954736) (lf 139101174472877) (lf 139101174472877)) (lf 123709622509721) (lf 1135039063399366828))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 3020251171) (lf 15033171973) (lf 3020251171) (lf 3020251171)) (lf 15369674949) (lf 69825498701855)) (node (node (lf 7822230220957885309060) (lf 3449251) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 15033573472) (lf 106114751783081) (lf 106114751783081)) (lf 14027432139) (lf 811075)) (node (node (lf 10537361557) (lf 3391803) (lf 10537361557) (lf 10537361557)) (node (lf 8120705065) (lf 117660629778496) (lf 8120705065) (lf 8120705065)) (lf 12544200349672429731908) (lf 136904835899561)) (node (node (lf 55528894275619) (lf 3178857) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 52233044189259) (lf 7449927759)))) (node (node (node (node (lf 548899) (lf 62129856946257) (lf 548899) (lf 548899)) (node (lf 8412490009117514285188) (lf 3252619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421873) (lf 51133398294605)) (node (node (lf 139273) (lf 1720444884026638398) (lf 139273) (lf 139273)) (node (lf 90673421238059478307651620) (lf 11275395112) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15637995717) (lf 122610245099679)) (node (node (lf 2214797335) (lf 3522835) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 123155503644696) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 1062977070777794724)) (node (node (lf 10805829787) (lf 3244363) (lf 10805829787) (lf 10805829787)) (node (lf 35738222026805) (lf 125358687682646) (lf 35738222026805) (lf 35738222026805)) (lf 12617996333166656897094) (lf 1630362445313294378))) (node (node (node (lf 565253) (lf 141303419117745) (lf 565253) (lf 565253)) (node (lf 783718705347707014) (lf 3539325) (lf 783718705347707014) (lf 783718705347707014)) (lf 4765294659) (lf 123709890977949)) (node (node (lf 5570256915) (lf 141304358904033) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 15301927012) (lf 3154468903) (lf 3154468903)) (lf 1044953874766020804) (lf 53332689952801)) (node (node (lf 50031738724379) (lf 3457315) (lf 50031738724379) (lf 50031738724379)) (node (lf 516147) (lf 131952670539816) (lf 516147) (lf 516147)) (lf 12396716465226540220432) (lf 127558852591782)) (node (node (lf 87045020344130017658339344) (lf 3473751) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 95509714830349899919687724) (lf 136354475212896) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 53332287348761) (lf 68727060930605))) (node (node (node (lf 237585) (lf 17181909224) (lf 237585) (lf 237585)) (node (lf 97318121808009) (lf 12080021509) (lf 97318121808009) (lf 97318121808009)) (lf 55530505150531) (lf 9298167940976811278492)) (node (node (lf 99516071190675) (lf 9482770506746634698944) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 12080783412) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119860593516738) (lf 8302034753247350751392)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (node (lf 532505) (lf 105565599039546) (lf 532505) (lf 532505)) (lf 6107619411) (lf 15638257893)) (node (node (lf 6644080675) (lf 3514795) (lf 6644080675) (lf 6644080675)) (node (lf 9298023808194401632412) (lf 139654620758136) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15101272277) (lf 9298240007367613317292))) (node (node (node (lf 385041) (lf 208915598639164) (lf 385041) (lf 385041)) (node (lf 3959775267) (lf 15435874309) (lf 3959775267) (lf 3959775267)) (lf 47834057990211) (lf 69825364451407)) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833321) (lf 15436226662) (lf 132503030833321) (lf 132503030833321)) (lf 14027432133) (lf 59930162520101)) (node (node (lf 14832378013) (lf 3277117) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 126456722931776) (lf 1531963) (lf 1531963)) (lf 12544200349672429617172) (lf 16175145129)) (node (node (lf 55528894341157) (lf 3441003) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405471) (lf 52232909840411) (lf 69826438291535)))) (node (node (node (node (lf 1597573) (lf 13577312605488510795824) (lf 1597573) (lf 1597573)) (node (lf 2751782947) (lf 3449251) (lf 2751782947) (lf 2751782947)) (lf 141300197744817) (lf 68725718605853)) (node (node (lf 1187977) (lf 141304358887647) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 12483354682) (lf 11879686309) (lf 11879686309)) (lf 15638143175) (lf 140202699579551)) (node (node (lf 119307817394327) (lf 3277077) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538661834773) (lf 136349643374616) (lf 33538661834773) (lf 33538661834773)) (lf 16040730831) (lf 56631493189671)) (node (node (lf 10671579287) (lf 3211601) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504365) (lf 138552827412566) (lf 33539064504365) (lf 33539064504365)) (lf 12617996332616565440534) (lf 8389533805))) (node (node (node (lf 1613957) (lf 9445818464107209818288) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 3441023) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 10403111059) (lf 141304224751841) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 16107233392) (lf 7449600047) (lf 7449600047)) (lf 1044953874766020744) (lf 106389051217826615441096736)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 516119) (lf 102266661453876) (lf 516119) (lf 516119)) (lf 15101206735) (lf 66527500755045)) (node (node (lf 106113677893785) (lf 3440987) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187741) (lf 131956697071716) (lf 106115557187741) (lf 106115557187741)) (lf 66526426865689) (lf 139104396091621))) (node (node (node (lf 630813) (lf 140754200363224) (lf 630813) (lf 630813)) (node (lf 792726454291169416) (lf 12885426181) (lf 792726454291169416) (lf 792726454291169416)) (lf 11953940561512599404548) (lf 53332690034775)) (node (node (lf 117110136283283) (lf 3195139) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695688745) (lf 12886089792) (lf 62125695688745) (lf 62125695688745)) (lf 6241755211) (lf 9445746396616225063072)) (node (node (lf 6241361947) (lf 3375413) (lf 6241361947) (lf 6241361947)) (node (lf 991257) (lf 123157785346106) (lf 991257) (lf 991257)) (lf 6107586579) (lf 132506789404841)) (node (node (lf 87650737709102135901454371) (lf 3457381) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956091) (lf 14564368537) (lf 7584211023))) (node (node (node (lf 9961593105864873607174) (lf 17249050861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102266125508770) (lf 16643981317) (lf 102266125508770) (lf 102266125508770)) (lf 12027736546106338197510) (lf 105785658228184424395685918)) (node (node (lf 84023517438318590189256710) (lf 3244301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855234388183685070992) (lf 16644186232) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15906480325) (lf 13134568226422340206628)) (node (node (lf 8117414157133615939732) (lf 3457347) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064422427) (lf 139650862661696) (lf 33539064422427) (lf 33539064422427)) (lf 121510330671253) (lf 7449976907)) (node (node (lf 88255274414894044026257412) (lf 3375473) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 864796144299262110) (lf 12765570287955624935450) (lf 132507192058031)))) (node (node (node (node (lf 1335443) (lf 132507192107217) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 3187075) (lf 6912548903) (lf 6912548903)) (lf 141300197728417) (lf 68725987057741)) (node (node (lf 1204243) (lf 1153061708313116862) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 14228185172) (lf 15906218149) (lf 15906218149)) (lf 14027366537) (lf 9371954918371161129118)) (node (node (lf 7969714099905612644488) (lf 3244315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464594523139899412) (lf 102265856147496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714439) (lf 13208337187768711561254)) (node (node (lf 14966841503) (lf 3375445) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860061) (lf 126458467762266) (lf 68723570860061) (lf 68723570860061)) (lf 118761685827734) (lf 7315693645))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 1105925) (lf 7046766631) (lf 7046766631)) (lf 6644392003) (lf 123709890928797)) (node (node (lf 46731190509587) (lf 141304224555201) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 16912539772) (lf 12819243183) (lf 12819243183)) (lf 6107553867) (lf 12986944727638820388896)) (node (node (lf 120407194837147) (lf 3162411) (lf 120407194837147) (lf 120407194837147)) (node (lf 3422871575) (lf 119858847760436) (lf 3422871575) (lf 3422871575)) (lf 16174948557) (lf 66527500754985)) (node (node (lf 7084274890716363292816) (lf 3342685) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021045) (lf 131956831289446) (lf 139100906021045) (lf 139100906021045)) (lf 136903762043093) (lf 139104396091565))) (node (node (node (lf 1417361) (lf 2089179) (lf 1417361) (lf 1417361)) (node (lf 1044931881915957384) (lf 14362001413) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 117110136348821) (lf 3293443) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 14362484822) (lf 62126769446953) (lf 62126769446953)) (lf 7315529805) (lf 6778806307)) (node (node (lf 6241361941) (lf 3424567) (lf 6241361941) (lf 6241361941)) (node (lf 3557105689) (lf 136351925076026) (lf 3557105689) (lf 3557105689)) (lf 51132995625029) (lf 136905372803301)) (node (node (lf 93469629776035) (lf 3424615) (lf 93469629776035) (lf 93469629776035)) (lf 4228341807) (lf 136904298930329) (lf 62129856897071))) (node (node (node (lf 1302663) (lf 141304224653533) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 17046683653) (lf 3020251173) (lf 3020251173)) (lf 14430101703) (lf 123710025195679)) (node (node (lf 118208171532435) (lf 3162383) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 17046839422) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 130307766132933)) (node (node (lf 4228128799) (lf 3293509) (lf 4228128799) (lf 4228128799)) (node (lf 32439015923739) (lf 125358553464916) (lf 32439015923739) (lf 32439015923739)) (lf 120960574849172) (lf 7315480619)) (node (node (lf 99517413499043) (lf 3482023) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196232862) (lf 14832853195) (lf 140203773452463))))) (node (node (node (node (node (lf 548869) (lf 1144045712428351662) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 3473779) (lf 125906229469349) (lf 125906229469349)) (lf 4362575921) (lf 53332555817037)) (node (node (lf 1695919) (lf 210015244632158) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 10200743943) (lf 4094009381) (lf 4094009381)) (lf 8486466157489704943750) (lf 140202833862815)) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 116558433779736) (lf 417811) (lf 417811)) (lf 7449731147) (lf 129757943210148)) (node (node (lf 4228112407) (lf 3342663) (lf 4228112407) (lf 4228112407)) (node (lf 11584834533905444192282) (lf 139652204838996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 52232641470535) (lf 1630363545496207434))) (node (node (node (lf 73733) (lf 141303419347153) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 3441021) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 123709890978005)) (node (node (lf 1812127763) (lf 141304358969585) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 15033171975) (lf 3288719399) (lf 3288719399)) (lf 14564335753) (lf 53332690051105)) (node (node (lf 1269787) (lf 3178785) (lf 1269787) (lf 1269787)) (node (lf 12148048020) (lf 123156577386536) (lf 12148048020) (lf 12148048020)) (lf 62128917192783) (lf 130857454854342)) (node (node (lf 53328528777241) (lf 3359063) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810925) (lf 125359358771296) (lf 68723570810925) (lf 68723570810925)) (lf 66526426882133) (lf 62129722662989))) (node (node (node (lf 9739988966106397196292) (lf 206716307046488) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92919941079177) (lf 10201636888) (lf 92919941079177) (lf 92919941079177)) (lf 111063963566275) (lf 9298167940976811344076)) (node (node (lf 83417800140907063963435012) (lf 9482770506747171700960) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 11274616849) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 141302345474265)) (node (node (lf 981871590655615122) (lf 3522861) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 434201) (lf 136351522422836) (lf 434201) (lf 434201)) (lf 6107603027) (lf 13282196222757368004648)) (node (node (lf 2617548835) (lf 3440993) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472861) (lf 138554572243056) (lf 139101174472861) (lf 139101174472861)) (lf 16711885015) (lf 1080994217999302828))) (node (node (node (lf 1679533) (lf 68726792364093) (lf 1679533) (lf 1679533)) (node (lf 3959791659) (lf 15033475168) (lf 3959791659) (lf 3959791659)) (lf 125908377247941) (lf 52232909938767)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 15301640209) (lf 132503030849705) (lf 132503030849705)) (lf 13758980293) (lf 811043)) (node (node (lf 12684861595) (lf 3440955) (lf 12684861595) (lf 12684861595)) (node (lf 8120705049) (lf 119859653066816) (lf 8120705049) (lf 8120705049)) (lf 12544200349672429731860) (lf 15638241449)) (node (node (lf 29140078370853) (lf 3211625) (lf 29140078370853) (lf 29140078370853)) (lf 8523341871) (lf 51133398278219) (lf 7449927727)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856913489) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 3375481) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421857) (lf 68725718605909)) (node (node (lf 270353) (lf 1720444884026638398) (lf 270353) (lf 270353)) (node (lf 97318390292645) (lf 12080021511) (lf 97318390292645) (lf 97318390292645)) (lf 13356277897) (lf 140202699612367)) (node (node (lf 2214797333) (lf 3178773) (lf 2214797333) (lf 2214797333)) (node (lf 4094074931) (lf 125354526933016) (lf 4094074931) (lf 4094074931)) (lf 14027448523) (lf 1892455)) (node (node (lf 10805829783) (lf 3293515) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026797) (lf 126458199326806) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656897046) (lf 1630363544824922154))) (node (node (node (lf 1122437) (lf 9445818464107210014928) (lf 1122437) (lf 1122437)) (node (lf 1035920284480454790) (lf 3359103) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5033730115) (lf 121510733455565)) (node (node (lf 82814444134824463330082835) (lf 141304358904001) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243499) (lf 15435874311) (lf 4228243499) (lf 4228243499)) (lf 972891882010476680) (lf 53332555800657)) (node (node (lf 50031738740763) (lf 3522851) (lf 50031738740763) (lf 50031738740763)) (node (lf 417831) (lf 136350717116456) (lf 417831) (lf 417831)) (lf 14027448525) (lf 130857387475110)) (node (node (lf 106113677910169) (lf 3490135) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919687708) (lf 138553498501216) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 66526426882073) (lf 68726792429645))) (node (node (node (lf 368657) (lf 17181909208) (lf 368657) (lf 368657)) (node (lf 128104984289445) (lf 12080685108) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 9298154428528259072156)) (node (node (lf 117108257235091) (lf 9482761497348356702400) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 12482723857) (lf 1450033) (lf 1450033)) (lf 1679437) (lf 9445746397716005191840)) (node (node (lf 2214830107) (lf 3244337) (lf 2214830107) (lf 2214830107)) (node (lf 991297) (lf 116560715481146) (lf 991297) (lf 991297)) (lf 5839151171) (lf 128108608659625)) (node (node (lf 2886000675) (lf 3375461) (lf 2886000675) (lf 2886000675)) (node (lf 9298010295745849426076) (lf 139654889193596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136904298930389) (lf 1957999))) (node (node (node (lf 647185) (lf 1711436585126035516) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 15436128358) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687883331) (lf 69825364451359)) (node (node (lf 2080563219) (lf 3211529) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607917) (lf 16107044881) (lf 132504104607917) (lf 132504104607917)) (lf 14832771277) (lf 55531981545509)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (node (lf 34638710399019) (lf 131954281152576) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237829) (lf 16712016041)) (node (node (lf 88253503491431971867082756) (lf 3457387) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117051) (lf 50033349713947) (lf 69826438291503)))) (node (node (node (node (lf 1204359) (lf 13577312605488242360368) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 3473785) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744801) (lf 53332555767885)) (node (node (lf 1319057) (lf 17114718431) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 12885426183) (lf 12685025453) (lf 12685025453)) (lf 14564253833) (lf 9371954918371161194702)) (node (node (lf 119307817394325) (lf 3227927) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074917) (lf 138548666662936) (lf 4094074917) (lf 4094074917)) (lf 13893198023) (lf 13208364209916567371846)) (node (node (lf 12819095707) (lf 3244369) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504349) (lf 139652339056726) (lf 33539064504349) (lf 33539064504349)) (lf 122609976533143) (lf 7584194637))) (node (node (node (lf 73735) (lf 9445818464106941382832) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 3473791) (lf 26940786663461) (lf 26940786663461)) (lf 5570617411) (lf 139103053766813)) (node (node (lf 84672462880915) (lf 141304224751809) (lf 84672462880915) (lf 84672462880915)) (node (lf 91277957943850287122169894) (lf 16643981319) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1044953874766004360) (lf 12986944728738600517664)) (node (node (lf 10404369013426501156891) (lf 3309861) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 319511) (lf 105565196386356) (lf 319511) (lf 319511)) (lf 16174948559) (lf 57731273498665)) (node (node (lf 123705863938201) (lf 3490139) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472891) (lf 136354743648356) (lf 139101174472891) (lf 139101174472891)) (lf 66526963769369) (lf 132507057823949))) (node (node (node (lf 630829) (lf 2089213) (lf 630829) (lf 630829)) (node (lf 1044931881915957412) (lf 12885991488) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 13758931139) (lf 53332690034767)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446959) (lf 14227767313) (lf 62126769446959) (lf 62126769446959)) (lf 7315497035) (lf 6913040483)) (node (node (lf 2214830101) (lf 3391797) (lf 2214830101) (lf 2214830101)) (node (lf 4362510377) (lf 125356808634426) (lf 4362510377) (lf 4362510377)) (lf 1744981) (lf 16712016103)) (node (node (lf 11208532131) (lf 3506533) (lf 11208532131) (lf 11208532131)) (lf 8523358271) (lf 136903762026649) (lf 7584210991))) (node (node (node (lf 1302673) (lf 17249050845) (lf 1302673) (lf 1302673)) (node (lf 102266259726498) (lf 16644087928) (lf 102266259726498) (lf 102266259726498)) (lf 13893165251) (lf 123710025195735)) (node (node (lf 87421443301523) (lf 3260685) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497320592) (lf 16912449553) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906611405) (lf 13134550210374361710628)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 117661971955796) (lf 34638576115755) (lf 34638576115755)) (lf 120960776315076) (lf 7449976875)) (node (node (lf 95119098552483) (lf 3408241) (lf 95119098552483) (lf 95119098552483)) (lf 1144019871287689390) (lf 12765561280206010400794) (lf 140203907735759)))) (node (node (node (node (lf 1597587) (lf 132507192107185) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 3219847) (lf 56628003266595) (lf 56628003266595)) (lf 141300197630113) (lf 68725987057693)) (node (node (lf 1543675923) (lf 141304359002361) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 14362001415) (lf 15906349229) (lf 15906349229)) (lf 15638143173) (lf 9371954918370892693662)) (node (node (lf 972865490711134356) (lf 3277083) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103915996881045) (lf 105564391079976) (lf 103915996881045) (lf 103915996881045)) (lf 16040845519) (lf 13208364209916567142438)) (node (node (lf 8191210140627843104918) (lf 3391829) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977629) (lf 131956025983066) (lf 35738221977629) (lf 35738221977629)) (lf 999917878962077846) (lf 7315693613))) (node (node (node (lf 1122439) (lf 679987) (lf 1122439) (lf 1122439)) (node (lf 3288670245) (lf 1187845) (lf 3288670245) (lf 3288670245)) (lf 97322144410151951708749891) (lf 139103322218701)) (node (node (lf 46732801122323) (lf 141303956250849) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 17046683655) (lf 16040468655) (lf 16040468655)) (lf 6107521091) (lf 123710025212121)) (node (node (lf 102814874558611) (lf 3195179) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228177943) (lf 123157382692916) (lf 4228177943) (lf 4228177943)) (lf 132506252353741) (lf 66528037642341)) (node (node (lf 8264866511433774596240) (lf 3277151) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557138605) (lf 136354877866086) (lf 106115557138605) (lf 106115557138605)) (lf 119311441764505) (lf 139104127590605))) (node (node (node (lf 1679505) (lf 2089147) (lf 1679505) (lf 1679505)) (node (lf 1044931881915941000) (lf 14362386518) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 125908377182403) (lf 69825498701911)) (node (node (lf 6641530511650192507012) (lf 3326211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91880723694654925561987088) (lf 14630469649) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6241755205) (lf 843875)) (node (node (lf 6241624093) (lf 3522871) (lf 6241624093) (lf 6241624093)) (node (lf 8120606761) (lf 138550948364346) (lf 8120606761) (lf 8120606761)) (lf 51132995624981) (lf 16175145189)) (node (node (lf 1351717) (lf 3457383) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 16711884953) (lf 69826572574799))) (node (node (node (lf 1433735) (lf 141304224653501) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 17046741118) (lf 4094009387) (lf 4094009387)) (lf 15503843527) (lf 123710025162959)) (node (node (lf 711652314142883974) (lf 3211535) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 92369177608216) (lf 3557187619) (lf 3557187619)) (lf 6376005711) (lf 130307766132901)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455804051498) (lf 126458065109076) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 990910679573102740) (lf 7449894987)) (node (node (lf 125905692565667) (lf 3506545) (lf 125905692565667) (lf 125905692565667)) (lf 1581121) (lf 14967070923) (lf 1144046262788341966))))) (node (node (node (node (node (lf 286739) (lf 1974385) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 3506547) (lf 125906229502117) (lf 125906229502117)) (lf 4362575905) (lf 68725987057755)) (node (node (lf 927837191354318982) (lf 210015244632126) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 10201653272) (lf 7315234853) (lf 7315234853)) (lf 14027382981) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3358995) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 117657945423896) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 127558718357668)) (node (node (lf 6375596055) (lf 3162443) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 119861129461846) (lf 855787295844155546) (lf 855787295844155546)) (lf 47834326425623) (lf 1630363545496207402))) (node (node (node (lf 172037) (lf 141303419314385) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 3473789) (lf 127005338443943) (lf 127005338443943)) (lf 1153027620231053472) (lf 123709890977997)) (node (node (lf 3422740499) (lf 141304358969569) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 15033491552) (lf 4228259887) (lf 4228259887)) (lf 15638077577) (lf 53332690018385)) (node (node (lf 50029859676187) (lf 3277089) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366241058964) (lf 125355600674856) (lf 103366241058964) (lf 103366241058964)) (lf 62128917192781) (lf 130857454854310)) (node (node (lf 53330676293661) (lf 3408215) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810909) (lf 126458870415456) (lf 68723570810909) (lf 68723570810909)) (lf 48934106603545) (lf 62129722662957))) (node (node (node (lf 11342651529) (lf 141303956185305) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402149) (lf 11274616837) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 8265136760400524181660)) (node (node (lf 83418980732527781374738436) (lf 9482770506747171700928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 11275477032) (lf 16040452263) (lf 16040452263)) (lf 113263389532354) (lf 123709890961569)) (node (node (lf 981886983952629915) (lf 3522863) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 991285) (lf 138550545711156) (lf 991285) (lf 991285)) (lf 5704933443) (lf 132506789404901)) (node (node (lf 2885984291) (lf 3473761) (lf 2885984291) (lf 2885984291)) (node (lf 139100905971885) (lf 139654083887216) (lf 139100905971885) (lf 139100905971885)) (lf 14564384921) (lf 1135039063399170220))) (node (node (node (lf 918828892453732484) (lf 208915598770268) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 32438747488291) (lf 15301640197) (lf 32438747488291) (lf 32438747488291)) (lf 8412670172895966150788) (lf 69825364451415)) (node (node (lf 47830433718291) (lf 3514795) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607919) (lf 15302008932) (lf 132504104607919) (lf 132504104607919)) (lf 14832738507) (lf 1876069)) (node (node (lf 10805813397) (lf 3506491) (lf 10805813397) (lf 10805813397)) (node (lf 8120508441) (lf 123158187999296) (lf 8120508441) (lf 8120508441)) (lf 12544182333624451366932) (lf 16712081641)) (node (node (lf 55528357437477) (lf 3359083) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 51133398278171) (lf 8523735119)))) (node (node (node (node (lf 1204357) (lf 13577312605488510992464) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 3408249) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197744829) (lf 51133398294557)) (node (node (lf 401425) (lf 1720444884026638398) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 12080701492) (lf 11879686315) (lf 11879686315)) (lf 14564335815) (lf 140202699612319)) (node (node (lf 88520954929301) (lf 3195157) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187605) (lf 126454038577176) (lf 3557187605) (lf 3557187605)) (lf 14027448519) (lf 61029942616163)) (node (node (lf 12819112095) (lf 3342667) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (lf 12617969311018801217558) (lf 1941613))) (node (node (node (lf 1220741) (lf 9445818464107210014896) (lf 1220741) (lf 1220741)) (node (lf 1035923583082487942) (lf 3383707) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5570601027) (lf 139103053766869)) (node (node (lf 10134659219) (lf 141304358772929) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 15436144742) (lf 7449468971) (lf 7449468971)) (lf 1044949476048404616) (lf 53332287299617)) (node (node (lf 50031738707987) (lf 3178789) (lf 50031738707987) (lf 50031738707987)) (node (lf 417815) (lf 138549740404776) (lf 417815) (lf 417815)) (lf 123709085573325) (lf 1908841)) (node (node (lf 123705863954585) (lf 3359067) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 139653010145376) (lf 106115557187765) (lf 106115557187765)) (lf 66526963769429) (lf 68726792429613))) (node (node (node (lf 630801) (lf 16712007896) (lf 630801) (lf 630801)) (node (lf 128104447385737) (lf 12482723845) (lf 128104447385737) (lf 128104447385737)) (lf 55531042086981) (lf 9298167940976408625308)) (node (node (lf 99516339626131) (lf 3162371) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941189365801) (lf 12483436602) (lf 26941189365801) (lf 26941189365801)) (lf 5436448843) (lf 9445746397716005126304)) (node (node (lf 1946378261) (lf 3309873) (lf 1946378261) (lf 1946378261)) (node (lf 335897) (lf 117660227125306) (lf 335897) (lf 335897)) (lf 5839151123) (lf 136905372803303)) (node (node (lf 3422871587) (lf 3391845) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 123709622493337) (lf 7584211047))) (node (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 16107044869) (lf 96218878664867) (lf 96218878664867)) (lf 56630687948871) (lf 69825364418639)) (node (node (lf 5838659603) (lf 3178765) (lf 5838659603) (lf 5838659603)) (node (lf 132504104607913) (lf 16107315312) (lf 132504104607913) (lf 132504104607913)) (lf 15906513101) (lf 59930430971973)) (node (node (lf 14832345237) (lf 3522881) (lf 14832345237) (lf 14832345237)) (node (lf 33539064487979) (lf 136352327729216) (lf 33539064487979) (lf 33539064487979)) (lf 121510599237781) (lf 9150666052579048063144)) (node (node (lf 88255274378863047984037892) (lf 3342701) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 12765570287955625001034) (lf 140203907735783)))) (node (node (node (node (lf 1335431) (lf 13577312604388730732592) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 3506553) (lf 3154452519) (lf 3154452519)) (lf 106115557105825) (lf 68725987057749)) (node (node (lf 1450129) (lf 17114718399) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 12886007872) (lf 15906250925) (lf 15906250925)) (lf 14564335813) (lf 8265145767599913156766)) (node (node (lf 119307280490633) (lf 3162395) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074901) (lf 139648178307096) (lf 4094074901) (lf 4094074901)) (lf 16040714443) (lf 13208364209916567371814)) (node (node (lf 12819095703) (lf 3260753) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860085) (lf 123159932829786) (lf 68723570860085) (lf 68723570860085)) (lf 122060287959238) (lf 7584194605))) (node (node (node (lf 188423) (lf 9445818463007429755056) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 3506559) (lf 2751782949) (lf 2751782949)) (lf 6644359235) (lf 123709890928845)) (node (node (lf 1220629) (lf 141304224686305) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 16644104312) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 12986944728738600452128)) (node (node (lf 87421711769747) (lf 3326245) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228276263) (lf 116560312827956) (lf 4228276263) (lf 4228276263)) (lf 132506252353743) (lf 66528037642343)) (node (node (lf 123708011454621) (lf 3178845) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665325) (lf 138553766936676) (lf 103916399665325) (lf 103916399665325)) (lf 123709622509781) (lf 132507057823917))) (node (node (node (lf 9887797121271134814212) (lf 2072795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 14227767301) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14295802051) (lf 69825498701915)) (node (node (lf 117108525703317) (lf 3227907) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 14228267092) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 827491)) (node (node (lf 4093911069) (lf 3424565) (lf 4093911069) (lf 4093911069)) (node (lf 4362510361) (lf 126456320278586) (lf 4362510361) (lf 4362510361)) (lf 51133264076883) (lf 136904835915945)) (node (node (lf 11476967587) (lf 3359079) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 16711950553) (lf 69826572574823))) (node (node (node (lf 1433745) (lf 16980484317) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 16912449541) (lf 1417261) (lf 1417261)) (lf 14430036163) (lf 123710025195727)) (node (node (lf 118207768879251) (lf 3293453) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827363070096) (lf 16912621692) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8707854109071898132676) (lf 13134568224772871192612)) (node (node (lf 2214846491) (lf 3195205) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (lf 120960776315028) (lf 7315677259)) (node (node (lf 99517145063587) (lf 3441009) (lf 99517145063587) (lf 99517145063587)) (lf 1144019871287689374) (lf 12765570287405265141786) (lf 140203907735727)))) (node (node (node (node (lf 1597603) (lf 141303419363561) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 3375485) (lf 6912532515) (lf 6912532515)) (lf 869299194305052832) (lf 68725718556749)) (node (node (lf 1812111379) (lf 141304359002353) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 14362402902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564237449) (lf 9371950412022486253726)) (node (node (lf 972861642219094152) (lf 3375389) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103366241058964) (lf 116559507521576) (lf 103366241058964) (lf 103366241058964)) (lf 8781650092566125297862) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3424597) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 136354072559706) (lf 68723839311925) (lf 68723839311925)) (lf 122060220711062) (lf 8389501005))) (node (node (node (lf 1237127) (lf 203416228479026) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 1089553) (lf 7046766629) (lf 7046766629)) (lf 13356277955) (lf 139103322218653)) (node (node (lf 46731190542357) (lf 141303956250817) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 17046757502) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 120409073885339) (lf 3244331) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149972701069334) (lf 125356405981236) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 16175079633) (lf 62129454227497)) (node (node (lf 8265006124671624773776) (lf 3318163) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557138589) (lf 138553901154406) (lf 106115557138589) (lf 106115557138589)) (lf 15101272279) (lf 139104127590573))) (node (node (node (lf 1679493) (lf 1794235) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 14295867589) (lf 53332690001951)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 14630920282) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315497029) (lf 6913024067)) (node (node (lf 85837127663781805736280084) (lf 3309881) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8120606745) (lf 139650460008506) (lf 8120606745) (lf 8120606745)) (lf 46734814781461) (lf 132506789388457)) (node (node (lf 55528088969251) (lf 3506535) (lf 55528088969251) (lf 55528088969251)) (lf 8523341883) (lf 9150593986187843240088) (lf 69826572574767))) (node (node (node (lf 1695879) (lf 141304224522429) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 1187847) (lf 7315234859) (lf 7315234859)) (lf 15503909063) (lf 140202833862871)) (node (node (lf 963853893275631750) (lf 3244303) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187603) (lf 98966247473176) (lf 3557187603) (lf 3557187603)) (lf 7449747535) (lf 128108474179749)) (node (node (lf 2080595991) (lf 3162439) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455804051482) (lf 131955623329876) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1761367) (lf 7449894955)) (node (node (lf 125906229436579) (lf 3359091) (lf 125906229436579) (lf 125906229436579)) (lf 4362592317) (lf 999920078253801626) (lf 1144046262788341934))))) (node (node (node (node (node (lf 548883) (lf 62129856946281) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 3539315) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779502624) (lf 53332555816989)) (node (node (lf 1187857) (lf 210015244501054) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 11274616839) (lf 7315365933) (lf 7315365933)) (lf 14564253893) (lf 140202699612375)) (node (node (lf 1677910037) (lf 3424531) (lf 1677910037) (lf 1677910037)) (node (lf 3959840787) (lf 119856968712216) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 129757741613220)) (node (node (lf 6375858207) (lf 3195211) (lf 6375858207) (lf 6375858207)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (lf 52232641372183) (lf 1630363545496010794))) (node (node (node (lf 303109) (lf 141303419314353) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 3506557) (lf 127005338427555) (lf 127005338427555)) (lf 1153027620096835744) (lf 139103322218715)) (node (node (lf 3422773267) (lf 141304358969537) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 15301640199) (lf 7449485359) (lf 7449485359)) (lf 15638143113) (lf 53332690018337)) (node (node (lf 32437539397651) (lf 3424547) (lf 32437539397651) (lf 32437539397651)) (node (lf 103366241058964) (lf 126455112319016) (lf 103366241058964) (lf 103366241058964)) (lf 12396644407632502292496) (lf 1071984270166769830)) (node (node (lf 53330676293657) (lf 3424599) (lf 53330676293657) (lf 53330676293657)) (node (lf 95507501207548606221221916) (lf 131956428636256) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 66526963769431) (lf 68727060930637))) (node (node (node (lf 6198790635083801870468) (lf 140754200363224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 11275378728) (lf 128104984289447) (lf 128104984289447)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 86321931657363) (lf 9482770506747171569856) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 12080021521) (lf 16040583343) (lf 16040583343)) (lf 119860593524939) (lf 9445746397716005191888)) (node (node (lf 981886983818403986) (lf 3178801) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 532521) (lf 139650057355316) (lf 532521) (lf 532521)) (lf 5704933395) (lf 136904835916005)) (node (node (lf 3422855203) (lf 3490145) (lf 3422855203) (lf 3422855203)) (node (lf 139100905971869) (lf 138555109113976) (lf 139100905971869) (lf 139100905971869)) (lf 136903762043033) (lf 1135037413527748780))) (node (node (node (lf 253969) (lf 208915598770236) (lf 253969) (lf 253969)) (node (lf 3959808043) (lf 15301910628) (lf 3959808043) (lf 3959808043)) (lf 1630279) (lf 52232909938719)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766697) (lf 15435874321) (lf 106114751766697) (lf 106114751766697)) (lf 15906480331) (lf 59930162520133)) (node (node (lf 12684894365) (lf 3522875) (lf 12684894365) (lf 12684894365)) (node (lf 11511308769137906745368) (lf 125357211287616) (lf 11511308769137906745368) (lf 11511308769137906745368)) (lf 12544200348022960848916) (lf 136905372803241)) (node (node (lf 55528894308389) (lf 3391851) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405487) (lf 51133398212635) (lf 8523735087)))) (node (node (node (node (lf 1335429) (lf 13577312605488510992432) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 3424633) (lf 1368103) (lf 1368103)) (lf 106115691323553) (lf 68725718605901)) (node (node (lf 663569) (lf 17249067231) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 12482723847) (lf 11611234469) (lf 11611234469)) (lf 15638077639) (lf 140202699579599)) (node (node (lf 119307280507029) (lf 3227925) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834789) (lf 131951596797976) (lf 33538661834789) (lf 33538661834789)) (lf 14966989007) (lf 61029942616103)) (node (node (lf 14966595743) (lf 3178833) (lf 14966595743) (lf 14966595743)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656798742) (lf 7584194661))) (node (node (node (lf 1351813) (lf 8892402629997261095088) (lf 1351813) (lf 1351813)) (node (lf 1035923583015338118) (lf 3408255) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644342851) (lf 121510733455517)) (node (node (lf 10403094675) (lf 141304224751857) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 16107044871) (lf 4228243495) (lf 4228243495)) (lf 1044953874094915720) (lf 12986944728738600517712)) (node (node (lf 10404224882845128286226) (lf 3195173) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 516135) (lf 139649252048936) (lf 516135) (lf 516135)) (lf 132505178595533) (lf 62129454243941)) (node (node (lf 123708011454623) (lf 3391835) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187757) (lf 126459138850916) (lf 106115557187757) (lf 106115557187757)) (lf 53332287332377) (lf 110016824881924623227781164))) (node (node (node (lf 368669) (lf 140754200363224) (lf 368669) (lf 368669)) (node (lf 128104984289417) (lf 12483338298) (lf 128104984289417) (lf 128104984289417)) (lf 11953868503918561476612) (lf 1826911)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688749) (lf 12885426193) (lf 62125695688749) (lf 62125695688749)) (lf 5167996997) (lf 9445746397715736690848)) (node (node (lf 4093878299) (lf 3326257) (lf 4093878299) (lf 4093878299)) (node (lf 991273) (lf 119859250413626) (lf 991273) (lf 991273)) (lf 6107586627) (lf 16175145191)) (node (node (lf 3422904355) (lf 3424613) (lf 3422904355) (lf 3422904355)) (lf 4362592315) (lf 16711885013) (lf 8523751535))) (node (node (node (lf 647215) (lf 1711436585126035516) (lf 647215) (lf 647215)) (node (lf 95669055742114) (lf 16107217008) (lf 95669055742114) (lf 95669055742114)) (lf 12027664488512300269574) (lf 69825364418591)) (node (node (lf 5838725143) (lf 3195149) (lf 5838725143) (lf 5838725143)) (node (lf 7084346957107568115856) (lf 16643981329) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14832738501) (lf 13134568226422340206660)) (node (node (lf 14832607389) (lf 3547567) (lf 14832607389) (lf 14832607389)) (node (lf 33539064487963) (lf 138551351017536) (lf 33539064487963) (lf 33539064487963)) (lf 119311307415701) (lf 7449976931)) (node (node (lf 88255274414891845003001860) (lf 3285391) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 140200686117023) (lf 12765570287955625000986) (lf 132507192058063)))) (node (node (node (node (lf 1597575) (lf 141303419363565) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 3539321) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728433) (lf 53332555767837)) (node (node (lf 1712273) (lf 17114587327) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 14227767303) (lf 12684992677) (lf 12684992677)) (lf 15638077637) (lf 9371954918371161194654)) (node (node (lf 720660063086346376) (lf 3195163) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557072917) (lf 98967321215016) (lf 3557072917) (lf 3557072917)) (lf 14966972615) (lf 108202919607636519910162470)) (node (node (lf 14966579351) (lf 3342673) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860077) (lf 125358956118106) (lf 68723570860077) (lf 68723570860077)) (lf 122060287959190) (lf 8389501029))) (node (node (node (lf 319495) (lf 811091) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 3539327) (lf 3288670247) (lf 3288670247)) (lf 5570650179) (lf 139103322218709)) (node (node (lf 46730922074131) (lf 141304224686273) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 16912449543) (lf 11879702695) (lf 11879702695)) (lf 6107537483) (lf 12986944728738332016672)) (node (node (lf 102815008792731) (lf 3424553) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228276247) (lf 117659824472116) (lf 4228276247) (lf 4228276247)) (lf 15101206733) (lf 62129454243881)) (node (node (lf 123708011454617) (lf 3277149) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665309) (lf 139653278580836) (lf 103916399665309) (lf 103916399665309)) (lf 14564384981) (lf 139104396091597))) (node (node (node (lf 1286289) (lf 2072763) (lf 1286289) (lf 1286289)) (node (lf 1044928033423917192) (lf 14228168788) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15369543875) (lf 53332690034719)) (node (node (lf 117110136316053) (lf 3260675) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446957) (lf 14362001425) (lf 62126769446957) (lf 62126769446957)) (lf 6241787981) (lf 6778806339)) (node (node (lf 4093878293) (lf 3359031) (lf 4093878293) (lf 4093878293)) (node (lf 8120705077) (lf 131953878499386) (lf 8120705077) (lf 8120705077)) (lf 48933972369477) (lf 15638257833)) (node (node (lf 11476983971) (lf 3408231) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 15101272217) (lf 62129856897103))) (node (node (node (lf 1695889) (lf 16980353213) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 16912523388) (lf 3288703019) (lf 3288703019)) (lf 15503777987) (lf 140202833862875)) (node (node (lf 118208171548823) (lf 3326221) (lf 118208171548823) (lf 118208171548823)) (node (lf 434227) (lf 17046683665) (lf 434227) (lf 434227)) (lf 5436465227) (lf 13134568226422339960868)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 123159530176596) (lf 34638576050203) (lf 34638576050203)) (lf 118761551593620) (lf 7315677227)) (node (node (lf 125905424130211) (lf 3457393) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751483038) (lf 14967087323) (lf 140203773452495)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 3391869) (lf 6912598055) (lf 6912598055)) (lf 1153027620231151792) (lf 68725718556701)) (node (node (lf 3422724115) (lf 141304359002337) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 14630469639) (lf 1433647) (lf 1433647)) (lf 15637979273) (lf 1843297)) (node (node (lf 972865490711134344) (lf 3490077) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12617949348) (lf 117659019165736) (lf 12617949348) (lf 12617949348)) (lf 1712209) (lf 131407277777063)) (node (node (lf 53328528793625) (lf 3473749) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311917) (lf 138553095848026) (lf 68723839311917) (lf 68723839311917)) (lf 1777753) (lf 8389500973))) (node (node (node (lf 1368199) (lf 2039929) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 1187973) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 46732801155093) (lf 141303956119745) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 10200743953) (lf 12819226795) (lf 12819226795)) (lf 113813212455107) (lf 141302345490641)) (node (node (lf 120407194820755) (lf 3309867) (lf 120407194820755) (lf 120407194820755)) (node (lf 532533) (lf 126455917625396) (lf 532533) (lf 532533)) (lf 8855446076609906966672) (lf 66527500738601)) (node (node (lf 8265006124671624741008) (lf 3375457) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472885) (lf 139653412798566) (lf 139101174472885) (lf 139101174472885)) (lf 136904298930391) (lf 1135039063399366860))) (node (node (node (lf 1417373) (lf 139654889947322) (lf 1417373) (lf 1417373)) (node (lf 3154485291) (lf 14630821978) (lf 3154485291) (lf 3154485291)) (lf 15369609413) (lf 69825498701903)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 15033171985) (lf 106114751783085) (lf 106114751783085)) (lf 7315628109) (lf 6913024035)) (node (node (lf 10805813403) (lf 3359035) (lf 10805813403) (lf 10805813403)) (node (lf 4362412057) (lf 116561118134336) (lf 4362412057) (lf 4362412057)) (lf 51132995510293) (lf 16712016101)) (node (node (lf 55528357404707) (lf 3539303) (lf 55528357404707) (lf 55528357404707)) (lf 69823216705583) (lf 1794139) (lf 8523735143))) (node (node (node (lf 1433759) (lf 1153060608667254972) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 1105937) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 123710025162911)) (node (node (lf 963857191877664902) (lf 3260687) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 483379) (lf 102264782405656) (lf 483379) (lf 483379)) (lf 5302214727) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3211591) (lf 4228112411) (lf 4228112411)) (node (lf 11584834534455803985946) (lf 136353669906516) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 48934106587207) (lf 7449698347)) (node (node (lf 99517413531813) (lf 3391859) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260897) (lf 1810525) (lf 1080995317645164718))))))
set_option maxRecDepth 524288 in
private def p2476681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da441a4dcb8e5a096a652c0bf194937260ed809501221da412d4dc7845e00742414dc590621f2c6e1c2190e29311e04b8095113a311a6e0c8ed00a936fe1a28af09b7b1f3c5764dbb95e236e61a28ac89b6f2fa45074db58a8236ce05f85629b630d8c5684daf8baa2bc26d0c4671b41300e4678c029b5b175c5604dab943e36a63cb88649b4f20d45764da58e762bb26d1c39d10d1368622284ac9b3f098c13485ef0bda04a409684bb096e30026cec3d11111366e3a78c290e45261650c89849b3310fc27184649b2f21a46caca1d1b2723a45158bf499df14ec67749a1878626826c8c4ed09d21c026c7c7f1044e1c926c6c80508fa2f426c5c1b50c7a1b2a6a6c4811a99362627980650c7a1f1a09cc1390bf9361e00e847f0e461ca43f882289b0b170c2ea8b869b0713bc2324d818fe220ca6bfcb890e5e2e2a6bec05900b6025c3e388349af7214c42a8bc90caa2e72606c633181935e63f98d778a6620ca6bac1b7023d35ce2eb86ce9ae30efc1904d6f88f61c8a6b6c7ed0e4535ae2dd85989ad319ec3634c298fe230a26b3c74f0e493596176841e9ac730744214d6184b20aec3924d5f8b4632b26aec835057620aa6adc8df13821aca6acca0d1085355e0fa8d558442095a6a9c1d3063d35465188d4f998a210a6a6c7ef0e45352e3c687009a93011408f4d478ca21aca6a2c3dd19c1350e6378a0c9a83011408e4cfd87a62212661ca71198633f269fc9cb0faa23a4515888c99fb33f46918a409a7b171c4264d3990ca34766338a1c998729c469c8cc314a222f453688a714f20cc43a98d3b1a3a29a2661ca711a7221146614d3b8e5a1d7c3a98d1899870d1c6614d3999fa34845204d378ebe213269ac65b1a670f4c4434d3199c234be62a85889a5b28444d34d2b8406095a694c5db10a1349e60885889a4b28b44d14d238bb6212a690c5db1099347e61e89ca9a3334645344d1d8faa346e4e8888511c628ca68ccc5b14c9345e101875d0e0534561c78d138f22219a669c4fb19a5344623e859c99fb33f41a88a70993300a40128c989a1f0eb418f4d0d85da107246ec07111ba240a67ec0e919f9342e1ca837c9a1333dc4414d078a9219442f74d0591d228ac681c7cf110533f667e8a589a03170c4254cfd8b8633f267fc99b1442270267ec84d0ed60d345224cfb8f66019267cc7e9110524de508893699ef319c4e54cf58b3e320a62dc029004e316a679c4610e0133c63db883499df1ecc41a4ccd8f6e3332676cbe7133933ae3ea8ce98da61c4a673c6d30e31339636d871499c71b4c3ea872f0e29338632d888699bf11f43914cdd9106336e63389be99b30b0c0424c0f981e28aa66bc74d108d335632f86b719a713f444149539442254a668c6730b2d333e51089cc999b1ee40324ccb98a62212664c7df0e39331e22e8572998b2384507491594322452661cc831489330623e8598997f1f9444249179436245a65ec5cf109932ee3d0872f187532e632d8cb78fbe220a65ac5890a0e220a659c8e91456221a658c2ed084932be18d8706995b00a40128ca4995717544254ca98baa1b3a653c46300c932962a0856499470e3c4344ca18ebe211a64fc4590ae532763de806499371d544244c998c2a15a215ac8e91456220a145c3ad083a0e1418f828b056a325e0ea826e992b1dac6394c9390d232465068c8f9442287a646c5bf191722fc4234c898b72212a625c029004a312a643c76b18d9321646f89d699071dac4264c818ed6211a63fc655110d31f62da867d0b2d31ee344859c98f30bb42134c778ed6212263ac8fb0fd601c2639c5c3109d26861e0806491cb23944d04c719166212a637ca21133531b62e1884c98d723a45158c4c98d3282c633ca2d145531963d08a6498c71c4c630cc3d1415317e5078a1113e93176302886898b71b4c379495f91d2257a62cc47d1891315e3a3884698ab269c629ca111461314645e8848989f11f4394498194122602626c7df1109312e2a18564989316dc2cc4c478fda20ca622c8ad0b7a19f43674c43877e109a620c8bb108d30fe23e87530e5130f651689d498771b4c3784c3981a215d261bc4630ade0c941de8c3587760192619c2a104d530c64c28a1912e530be382870309e21ed40324c218a323082616c7f90a320212615c6d50f1e1e12614c7ef0109309e36a87970f05309650e8c23945a2792610c2c70109307e3e68ba4983b27345108a0c983703bc0768c16983327e44ed4c17843a087c5f6cbed0015305605a85629827238c4e84c119346303e474899897ff002c0f48bfe981b18c40324c0b8b8a1662604c8fb180f0154469c8d311dd30163e68714980723340054c0180162ffe02a88cd143223b24abca2d12ad2ff639d86f097f32fe447c4bfb934623a4505884297f328644c74bf791ba265a5fac3dd11092fce3d08bf1873a219a5f7c47d0b292fb603888d1143623ea5f5c8fb00e12fa64328be791c2288a5f2c34b16d52f8e0fa832297c3035c2bb4bdf8e6a210a5eec2030e092f6e59f873516812f565ea8bd297b32dec39a8b7c97ab2f541a7834b04062c6a5ebc4610ae52f5618f8bd3868a0d2c5994bd197a22ecc5dd872f17812f465e88baf0e6a2ec25e8c7310e762ee25e7cb890b4e2e8a5e6cbcd179e2dcc2d38b76979f16b42d18b86979b2dfc5c785a11751) (q (ReplayFast.packedGroup 6 0x36842c44d098daa1e3c623c7cf1a121bc24b6ccf70de123b6074858a919f1e5c6d388af15e903860708ac10bb603845608ddb01c22b046d88af104aa038456085d115aa150405a8dd315ea1b942cf8097012a02445408059147e233c396873b0e7e1cc44b68aed158a2ba412c8c4703a62be4105865b0192007c23b84ad088a15944cc88e9134628ac2c5833119c1233e56a85410daa29f451d80871086282c50688e911be268c515899b139a379c2b286f11bca185c225879b00aa23b442988cf15f225f432d88830b121f943ef84709ba71e5c6e985d115a9374e6e98ddb8bae2b826e9c59f0c2a219451188e1133a379c6d8c5c515b1038605a8ddb01c22bd41a88af10baa2b846d885c315b2167c4328a2311c226746e98de78a82158a6d8c6151ba5346e0cf86b693cb015425e898511d9267e396873b0e62379a471cd630de1038642980e08adb0d4457840e1810e025404b8a3b14fa167c12a80b51bb62be468d80e10daa040c2b68ae110aa2b7432a8857159a238c56a856f133e272c47489fd1bf215246ec499f810e025404b8a3b14fa167c12a8af915c2195442b8acd11c62b5436a807700ea1bc439688331006267c4e8c5cf15e1267e3968097012a024439f8ac5095a1c8412c48e38daa150c30085631332267c47488e3135a27944e88d9f0de21e1439687cb106515b62b6885515b915b604b809300ee01cc2ef8db10ada16d434e86cc9b63177c57c80b50dca167c04b8093012201dc039805b00ae28fc56a80dd0a86006c23285bd15b21a7433286cd0bfe158c4cc899f11d2238c4d189d10b121bc4233872d0959038668d8af91bb6038405a82550daa1b942cf8a7d1476021c02d805900ae2bb43e187cf10fe215c42a85ff0ada2b3456e8ad50c8a150c34f85631332267c47488e3135a27944e88c2b0de2367c39d86651b0a2bc268dcaf91bb602d412a86d510ae21545668add1b622b8445888b511722bc45768ad10e761f3c1e88d1b0de136c636a859f14fa28ec04386551b622bb43e78df115aa220c51588e91396173c5fe8af09be3150c3008563133223a44d689e51b3e30aa6f4ca0b11d228ac6994ddb8f2e1e3c57a8aed1bb636c645788b71b622bc26f1c3d118fd376e3c6879715ea1e3c5768853012e025403b80751b4e37a441840e181c22bc46f1879715ea376c0708df115e1378e0708af104aa378c6f8c35d1591378e1c386d5063625b437889cf11c2288c6f18ddb877e36c24b6c09501221cb439f825b158903866f883871c1a03843c6878f1bb62bb2070c0e11c11239e473896c81c30e1c706810304aa1b5404a809100ae28fc70b88af108a384c5768a2b11d2272c378873d158a173c12d831b01c1385e12a86d510921cb437889cb11d22754396876b0eca1d4c5628aed15d21f346e14e158fbe1c4a709c8af11362bb457c8e118f9e380a706c0b50b3e2bd43cb85d515c237146e94e038cb6220a6e2c5410c2a38342b1425584aa237c4eb8dcb15e237147014e0f86be2b02706cced10d9380e36a81db1c062b44705c347158938262ea8ae09c0f2f9c6f04dc59b962bc412a88df13ae076c36a8e03158a3714396873d1c1221226e2c25511be372c5788a2f1b8a212445f88a715c22be47038e09917a2bb2703c7cf1106196c6f84dc583b61b5412a88df13ae372c5788e03158a079c56486e5012a024c02d8059108a109c1df8af50f8e1d4c6e58af1108a2b1412a88df13e6275c36a8097012a2ba47038dc515d9381e5748797158a1b543e687151c0b08cc4074e03812a0244128825b041e1cb43b3875515da30145744be797ce273a6e5c59f04aa237c5068dca9c031cc44214deb8fbe1c526e5c1db012a02446ef8ac51b96210a6efc73f108523362a58c0284ab23346ef8af104aa2b140f38ac903b637cc6f54dff8f2e21b26f9c0d7064523366ef8af11be60954562873f03ce2b240ee81e513fe27344cd8ad51bca233457085d71bd70d945604de98e9e200a466cad50a82076c2cf88cd1bd2158a466c6d50a82167c53e8a3b010e185430b8af500aa23b446788cd1bd60c7c22583b900162b34183883c9bfb2b846fdc61510c937ce6f98ad89bf316dc56c4df784321c626f9cdf31beb17145604df384aa2b146ef836515e1379636a8799089a1bba6efc255158a079c5648a1f13fe266c0ed8ddf1bc937c62e18ad89bdf1d346f6c8af109137ae2a085651bd302d41914de58b9e170c56a8ad90a8237926d3c097012a1e343c78da69bcf2ba46238aec9bcb1b542cf8565016a0c941c38dd9159a0ee46f1caf51bc31e5c4334ddf84aa2b140ee81e513fe266c36a859f14fa28ec04385c315b2173c2ea85db15aa2b84560844d089615046ee85630c2e015447688cf119a002c181883c9bbb29f451d8087016e02f46004ddb812e025403b8075115e20d441888530e9a200a6ecc2ff1079375e1c3831e9bab1b543c7873b0ddd095612a8dd491a3286c4684dd595d2076c04a80911ba9302660480709bab1d5c12d4dc981d21632623c097012a016c02c87ed188e1f1c41742558daa3724576878f0f9a09526e9c5cf15a9095639789cd03b6167c04a80910dde09545788843141623a44ea87151b8f083c1284255888a1c2c04b8095012201dc03a8a810b861dac12a8dc7095937463c5878509a612f26e7c78d1b9b) (ReplayFast.packedGroup 6 0x2be276ec8c111763a6a72bcae511763a2c5768ad90e5e395a745caf515ca22ec4528aed15f21e843328e8a9b57283444fca211b551ffe4e887ff00ae016c325889f1c663b6e7448af09db31f2c4424ed78e8e1c92750c7cf1109227e343809713a2024c02b805b0ffe1924367889f15f239c645288ad1d35227e4e887ff00b6015c3258add15b2152433280970122118462b889f09561d7c3b1888308ce2bc45628a311422269c2c48ea106b62b22719c75f18ad227e62b87490eb62ba43ea8aec8fff1ffc44f8aed0eb6398244fced71c662bc444f88b91c5939a605a81209cb3025c048872d0e6a3964258489f913e2be44e88add00ae016c570864518ae1cb43a48e7115d1227e76b8e3315e2274434380970126015c02d889f114219145688c570ec639a276bce331c7a2bc2738c7d51ce13b5623385889ce3025c0488655110628c450889d908c212ac2338e709c671d7c7194ecd9466204c763c9f913ed3b1645886ce9c67274402b805b108e22c43228c5788c2025c04884b28fff27447628e3315e201d403b88010ffe226c62b4e339d8a274434380970126024403a805700ee016c71988790d9e1ffc32284610e9212ca719c9d115ba025c04885ff1d9a2ba47638af91da22b542a18ecf088a1d24258846708fa2b642d186651c653b4e4218d430ac13b463a48cf29d8f3b345748ec71d9f1d243804ec793a2016c02b8093012e1a1c763889f913e1b3a766c0771d8a01d438587fe9d973a542c44ec98f62025c04a88af0eb220d2762c7b1012e025402b805b1d8a1d143808835116a3b1e23086449d8b1ec404b809500ea01dc401889d1d7d3ade101874b0e0936be1e8888493a3274475b8dae9d871e3c75e4ec1812a024c6214ebf8eb620d26e5c78f1b963af636a86f091fb23f40384ebb9b6e210a75cc7450e0136b61a88dac9d6f274402b805b1d6e192c2e68e249d6f1b0c71ec3451c7a2b2275ac8ed1581274602b805b0c8a174471289d09c4f025c04a872d1c4d3ace5058a2d1346152432888ec9d63336c35949c79392271a757c0731502035c06880fa91bf237c50f8e789d5b1e3c3784ea5984a1e12447c47708851aee3d086ee8d0f1a1c44786ba9d0f024c04885cf1d0d1aee75286bb15e13aae2a488ec9d531e4440746bb8d763a9e2e7884a9d4b38946dc86bb01260244751c0d70ba20482750c0930122167c2d58e87158138ee71d81189d3f0e544344e9d91563a6e7168af09d330d2c5784e9791be287c4324e959a4a26fa726c76510651a1e34386bb00ee01cc34d86230d391a1e35d86871c9a322457848e98f4236da470c72d145628c447488e1143a276443287a115da1d9c3a68ac515d237de3698df69d2730f450e46878d0e01dc03986bd0bee1a62748c80d1d1f28ac746ca2d13e13a2e4328d0514393a260498091068a0d445648ac10b763a1e06b81209d0b34744344e8390ca3a0668e88829cff340c73eca2b11d239ee50e8e798f22219273bc6b31ceb21a4736cc8f13811a1e02b805b0cfa1a1c32486bb1cda2bc4726ce250d7616dc04b809301223932739c7cd1ce31b6c3894e6f8f9a1c4a736c5b91cd7226c4254e6986c22b12726c11f0242164c71dc57109550ffe1ff86b29c53119c2584df583ce30ea35dc05b00ae38a435d867d0d0e191235dce3b1c522b5432786bb15c239346fa8aec9ccf171c4254e658b5a210a731c20304b537d657c8df511061f2c3ef8ae90e9e398604b8095106621e44174df5945623a45058df515e222bc639c76518e537d62d688430e5a3984572873115d211f46fa4e61812e02543d888351cbf22dc7164e4d8d7638a45708af915aa193c7264e5d8f1a1bba72cc47d15d139367268ae91cb22bc42d6847d1bea396e6828a0a9beb025c04888430e5a0d446fa84b09cb3393472bcae91cab025c0488e5388fa1d4c2e184b09c9b1f544418a2b146223a44708a0b13b239445788e4d18d939462d68bde9c9f16bc70d4e4d8e5a1d7c3b58ae5158a39063698dc28d771aec35e8e4110962bc2725c76b1589321610c883d0e2a32144ff4e499462256650889589c8f28c4722ca1113b1390e51a88e50ac139066dc86bd1c7a38ea71fc095012601d403983f9084538f604a80930696310c5684e3b9c52016c02b864d0ce6192a71cc38906f937c66f88ae49c6f1d7c42449fd91d227f441e4e35934a28844ff4df18e5a37c26adcd5b133538ce2c48c110ac138c644d8e2f8e5a2122716c34b15a138ae22284aa9c5301dc039805b00ae17dc32588530d39389e41988350fda1ec4574873115c9386670c8e239c4638961a88ac09c47024c048811e9c430e1c4344d279a4e379a70fc0e9034e162c70ec9a311d226fc3594e098b4215047044e1b834e1aca70cc093012201cc5408e19024203fa70cc073150202b40804e179a4a282a709c467095538362d2854111d9382605f8de71a13266407488e91346162a02ccdf100b21b9404a88a310a635f2467c2d9101d01667048af91be2095436a86e5012e025432d8d0915da233c37889cb11d228ac02c88330f96380a02cc097012a016c02c88af11061f1c6fcc7cb105d37c612a8df915f21754570865b1a1237c26fcc2550daa214c57a87970de2273c4708a230b9e17546fe8ad49be31d945764ddb8a8215826e9c85315e936c645188489b4f))) (q (q (ReplayFast.packedGroup 6 0x3cae4078f2990ce3c9e64789f29e4b117c3804cfb868a2cd41d6841c8f831ed467d47bf8f7e018c3e04f23943225f2790c6f10dee1b5c2274f1f8da61f5438a4f1d8e7a233a78dc2ff07ba0df278cc06100be1f0a1fac47b0e510fce1fa807f07e53c5e51189c30c3621a40aa86b29e2b0f94789c66f110d3a467488bf49e23332c4ec4f0f8c8218fc0324f0d8c7618f40324f0b8cb21adc27c85889e13228c4234f078b42376a782c323063e05ac06e4f0390b23c0642e8b5c9dff2e8442d8b4e9dc7228c6394eb38ece21224ffc9ff107939ae0fb870299b300fc66c4e6185c61fd44194e358b7215d26eccdd91c6a23b247cca1911f1397e21f84c49b93173c5ce4da78e26347c37749a7907a38d42c4499d805a00c42bc499b80b62bc457288e10afa1ffc04b80910bfe189c3168ae1179a2b542a0899b0e5a1cec57688531cc22be43e5865b110628c4508899d134e369c2b0499b80b62bc43ff862715c223843168ad50a8215f45e68097012217fc7328ed31336282c2228ac10bba28b425589a313a3119c6e4499b91c21ffc3168ad50a8215f402d8627179a2b8457885ff1cca28345058a21145a266c4d1856313a2196c718c85315f11b0e23386c293a302d404980910b16038c08b46c381c6163202dc6c315da274447087ff00b618b456a862715c217fc7358af90cb6397c68149d18bfe23844e8805b0ffe189c570862d15aa1b0c7184e5f8a8216840498091146228ac5088a2d133a269c4df85630b161acc05a810501c6045c5604e3195da15042d08ae90f9a214c57c865b110628c45158a11145a26744d389bf0b161acc2ed8ac11c5304146f346c380b623847648ae51c521b0c02cce3100b138a602d89d10eca3b8a361c05b0eca38a202dc05b0b9e1b0c57688e113a2016c2be8e138eca397a361c9d115d21f343614df185b22052361c5ff11c227445748af500b637c42be8eb31c662b9436987a10d86384c2228efd8dde2fa65f489ce9df7288c43246c393a22ba436988e100b637c42be8eb30e26275c5108a1f0d853ace3968e5e9c27025c0488e1299531cbc37746c38bfe2bd402d8df110ca1e84759405b95ea1a1c04b809300ae016c3268ca911c22744574857d012e024454080770bfe1b0c45288bb15f22bb477d8ae50da61e843978c4310ca119c51184ab142211144e786ee9df71d7c25984b108ae120a719c5cf1c653be64328ef799da158277aca11133927463a989d1109938a647087ff012e0244313862d15c22b5442385410b42226c4578af915da1f3c32d8e289be3015c02d8df09de728444e749d180b6274402b8df18baa173c32649d191c227446f68df09ddf26ac4e48a35110537c647087ff0c5a2b544e885410c4e2b842cf807500ee2bb46f8889b15f2200432d87cf0e46220c2338d2e9be3238442489d18e8e37c2470c7ff10aa23844e88af115b2015c02d85b90b7e1932470caf513a22bc43ff85ff11c23bbc5644ef1914e212a777c85d159a3bbc1ca8d970f9e1f7c19f8aed15d22b4476dc8bd19ad3abe1a18ac091c31ffc76d89d115e21a1c56c85970bfe3a1c7578ac10aee2384777c85915f1238647083dd10ba2b32470c59511c236f4776c8bd109536f61a48ad091c32bd42338dbd110a213419188e10dfa2b9276dc68713a22bc457a80970126015c02d85ff0c9a1b3c45d88a5117e2bb457c8ad107a636f473e88849d8b212c426876511913ace7198ae498871e846758e9310c9274656c8c4313a139662db8bee9caf2b843118ad493a3274434380970126015c02d8e8906a2193456085c10d9d38f636d87df1b8527464e88aed00ae016c744834b0c9a23045684c4395b22744576809501260d2c1a28ad1159222dc621495b92de256a71dc5bd0d9d372e39d8dca9c47080c12849d193a2171471249d18d0e27445f78ae893a3388c4e88af51cb21a1c2ff85951c762be434380970126015c02d8e890696193456888ad0d9d38ee3ea8467012a024451f8a81069e0d441a28ac515822b2407a8475003e07d4128825b041e1d8c38d8ae513ae1e8474b49d190aa1ffe34380970126015c02d89d10ffe191432586cf1d8a383e45c8e9a8fff1ffc57289d115ba025c04980911cae18dc5708e0f15e238f4576873b1db62b642a486510b4e210c7598a0b158228b44d185890b16119c0718e3a9db7383c76d4e29910628c450889a71c521622775c5890e263ba660c89a89cbf025c0488a8100ee12c42598455090538f67078af11cae397c71e4ee790863b9663488829cbf383c5788e5f1cad383e70789d110953b8e03a807710063982770c6d30faa314e41e888318a6280276fc72f19d6391c4434e0f9cae18dc5708add11362be432a88b315a222bc57687ff13a23b7c04b8093012212ac25885710ed604847078ac49dbf2b942338e8b15d21cbc3ea8ceb1dbb391c4414e8b8ea6213272bc7ff15ca274456e8687012e024c02b805b0bfe2bd432486cf1dba2bb43d08865144628444ec8edf15e2229445f8e8b1cae2be45688ad90b2a21342338ceb15d21d54562835f06a62b047438ac89dbf3b7c7448ad89dbf1ffc57289d100ae016c3248687012e024c3678edd15da1cec57a85ff15ba1e844328a231422283c4d380910a92210c2d58ac1023e0484071857101ae12ac564846706ae16445688665115a) (ReplayFast.packedGroup 6 0x2bc0b080de9ef307541054f77808a045a797cb7905173d847a9424f8516093c7978b791ec22cd47b18f61166a106c6e38f4e9eeb12743824f2f849e25f47978b7f1eea3d5a7b8c7cf1ee13dd64be828b049e3cbc5bf857d1e8a210c5078a1114620bb45be8f4716ee3dce42d8e1117053da63e58f5588ce1c8a797c2ed16fa0b2c45388b3117e2e0c5c08b770f421f3c756ce031d1e203a6e3c0450bb6047a6cdc60510c933560228b02849f093c7b08b351ec61d8c4e649038bb63d3a127cb79049e240c1d68419166a273464bccfb16fd2fde0748b02939b34847a7490396f2093c145897d0afa2b4c54b841d033a325c5bf8f451086283c50889c31462371c12d81db139a2e0c6cd8b7d116e23045c08b771c06196c66a8f1519c20ac435b86b300e218644818bf70a51366e4218a0f142228c47ab8f471c222dda4e6ca0d1442273445588a116fa2e043d08ebc992f2de4127897d114e22f445f8ead1a422e0c5be8b771606196c42e8b750a92340c4a5cc5511d90a2e1458f61166a1d8c4be857d1532366c17082e7082e252c64b80fc9b370a2c7b08b350ec625f47b18a990afa215c5c088a7117a22fc4268b8316fa2ddc2ed865b01fe062c20e83870f22340c4d1cd1d10cd0a2e14582e105ce105c54c897d0afa252c080819113462cd407e8b79049e325e6908f6293470e1464b8d0e92970064058826f07090a2e5bc824f12fa15f47aa8b8312962dec1458b83153225f42be824f01c62b545bf8f6916fa23045bb8bcd1ee2196c42187cb141a282c5108a2d143e268c797858f0316119c6cd4f6996fe2a644be857d10ae2e0452b88050f42230c7b48b0301fe16ac0c58843083a28341c38a21143e219a7b4c0450bae06dc090841d1e6b02b479a428b9532348458180fd01fe02c40c5828b1e970d0c59a4ead8b3e21324a5c97d12962df445e88c10fbe3dc24a5cb790da61c2c127897d0afa08c454c87d512962dfc7b88f73160603f407f85ab003201fc421822f1426304c756494b8faa0fec5698a55116622fc5c08b770f42380c5188a2f14663d2c5088a2113f225dc4e789d9143e27dc5048c3b1e3e219c407894b043e0a0c16d4f5596f2093c4be857d114e22ac45088ad16fe2df45c08bcd0f42210c5068a21139a1b5437881db04b6371e0228f56849f25f43ab876b0ed22dec5be8f55048e093c7b48b7f0afa1f547a18f71108622e46e387a117013d563b58b7f0eae2dec369876916fa25f42be8f75170622844568b81179a1e844218a0d144227347aa4f758ed62dfc3b48b7d0eae2dec4be87d51ee23d5c3b58b7f1ee706dc67d4f7196fe15f45bb8bcd0cb63b9a4becb7312fa2dec23e87571ee60bb45be8f7118da2dfc2cc859d0b3e193c4218a0f142228c442d8d0317053dc67b982e116e625f45bd875708fa3dc45bf8f5715322b542e2804501ee12c4042850f0b293dce56a8a9916e625f45bd8f6516063d9c7b8c75718d93d963ab847d0b8a011412c84b1044a16642ca80f70a1e02124becb731eca25f27b7cf6316693db610e86df0e293dae29b86c89ea3076c12d497d92fa2c0c7a88f6786a22dfa79bc655196d2fe62948bf900e13ab65bc825303b63ab24eac6551dcd25f65bc89d516e6295c2e280451ece215c5c08c8116fe3cdc4be8f6990b62e0a7b3c5c5008a047c0d5811d02ca1c2c54c841b0832320c5bf8f670ed2096412d81d3045e0af41a28b3501920e1442e81429ecf17146418f4710b6215c46149db8faa1b4c1188a0d1426371c51089f90f461e944e689f713b63c7c675820f043e119c12881db0de61114214844f095625dc28f8a091026252c16d49d596e627547b2cf61166a3d3c7b08b350ec617144268f63868a2dfa7b0c2031a1d3d6e165820f04b13cde5be82ed0ed2107c12d8259075a0ebc0e9820a92fb295454b87a112fa2ddc1a281b7166a0eb421049d59ea22dfc7ab8b7910b62e0c3698b731532295c2e2804501ea3d6c5be82ed0ed2096c12c81db041e074c00f8475095e111437989cb145a1f7c4ea871492fb1f544be8dc7110a220c421832f0d4a3cda7adcb7910b63d6c7afc85717013d763c78dc69e7b171454c8ad514ae1e3c79e4f5b97062dcc2e28a9915aa295c3d08f3c9eb30eb47a94f5786a22c0a6e3c6d3141a284c51089f9139a27dc4ed86f1101e1c540ed8dc69eab1bc40ed8d0f1ea70d1459a4dc78596371a7a8cc8716e53d3e1a18b0292fb1f543698a3114663d2c50889f912e6273c4ec89f714321bbc675880d12fa10a427c846e9e7b1f5436980f7008a03d47a788830c9e1654233847908ea33ac042801f04423cf27a7c7d50da628c45198a1113f2273c4ec89f70dde33ac40684451e9b119c79f4f4b8faa1b4c5188a33142227e44e789d913ee1bbc675880d09aa10a42274f498312057c0dd4f47808a06dc2eb811e9e8b2dfc5b9859f179a16ac58180451ae93d0e36987d516fe2dcc2cf8bcd0b5622e45818b81008a1e8479e8ceb08ce16044418a31146628444fc89cf13ee1bbc4068f41888a3cfe28f84aa9e7b275c4ea8a21145a27344f886f1101e076c16582509e771d844244f398f423caa79bcf1f101a3a3674689d49e6b0eb41d880de9e6715245ba4f31918214f44194f2f95aa295c212841d116e0e1c1d883af1702219c032878d0a7220ba796c7c11069)) (q (ReplayFast.packedGroup 6 0xfd26c1c7331be9227644e8e26985b22e46c54527808230b2078c03501e10b7604682dc8353022c0d440c5804a031216dc08d05b507c601381f083d7009c0f541ef804e07ba0f6c02703d911be01c846e88e300e4238445180521142227c029089d010e04785268047008c0214529811e14a2061c025018535de3af8c6c99ab0a3c7bc4ccb91663b02619c0311b05120e02084828a7f025c29f40db805a036a06ec02d01b9037e01680de85e3025417842ef812a0bba17ac09505e906e604981b8837f024c0df40478076011a614c277186506ee04981ba9843010461040fb807a03ea07fc03d01fd03f601e80fc845b00fc1164229807e08a2080c03d02010bce04a82f2841b00bc10641bd812606f2115c03f045508be01f822e88cb00c4232420b805e082a104c02f0411081e01782069457024c7a44a1f805a3dea4fbc4e31cbd25de7818efe920700c46cc428b8ec22132127c839060207ac378424d849e2a6456a83e707d20214126890305160bb461487511aed0a2e1458b7d1ebe2dfc12783eb17060f341fd836912ee3cba4ecce8f1109240e481824d13b22ddc4fb8b7f068a0d4459a8b03075a283e0db8c7893ef1d9c4edc5d5109d27664818b7b049e0fac5c18a9915aa0f9c1f48085079a27645bf8f2f0d3e276a4ecc903049a3aca4e7c51b0a1e20ca4e6c82d0a2220d2481cb7b16fa0a2c5bf8bd91ebe093c1f58b830faa0f341fd823115a629544428a2b146228bc5088a21139e276450f89031e5d0a2e63b824d849e0a2c126875115aa2a641f48c2907ce35bc042428b939a2dfc1458b7d049e27345bf83eb17060f341fd836916f2283c5bb88b9170225de3d0873b15a629543e78885146228bc5198a11144227e44e78a1f13ee21944bb84d71019283e4e68b7d049e093420883eb17060f345074c9791da2c0a507c69f16fe1cec54c8ad50f9e22145188a11141e210c1a88bcd1eca2c0a4e6c8bf16ee093c1f58b83117a2df44598f87170125de3d0886510ce056c407828100aa23cc47889ef141225a44bb83a706263c82126c9cd16fe3cbc12789cd16f60fac5c18a9915aa0f9c1f48085079a093446089db96ee2dfc3b48533189a28c45088a0f1c02167c5e685b308f22c0c253c045096109365bd824f07d62e0c5be87d5139a2dfc20883cd049a332c39889d91e3e083c1a88cd504b109365bd824f07d62e0c3ea89cd16fe1cc4126859f094e3d74421424d939a2dfc7a98b7b139a2dfc398824f082610441f58b8307f62b4c52a8d0f048a09344ed8e0106a23d0c5818f3d023d27365bd824f07d62e0c1e683fb04622b4c52a88bd11662df45c087d5110a28c45178a33142228844fc89cf13b2287c4fb890316f21d8479a49038faa1cbc78f86d30f4230ec675821f0dde219c1418f8091f7336c35b424f91f6093c5bc8f3b192d093e71782ed16fa27341d68b3511f6093c396873b16fe240c42749eb93f227aa717c9cd075a2cd447d8eca992f27341d68f6e939b093c71788fb19362dfc20f82ed1f4923ee47d8419082e273464b4cfb848612b24e6c8fb075a2cd4127872d139923ee67d8fa716fe2b5454c8e2f11f630a4176841d03563d5a7acc3e311093cd67b08f349e5b01140904e2f849e1cb456a8a5716f63e1471783ad07620ebc59a80651f622dfc5ec873105da14e47968b789c5f3e141278e2f16fe35945ec4e2f9c5e093a47dc8fb049e1cb44248b7f1eb2215c5c0824f0e5a23ec4248b7f10b62e0c54c8ad51f5e0bb41708b7d17b23e1c3918b7708f63ea42104ecb9d963d8a7d8cd291e9d3ebe47d841e9f5b1c14381845f0f893eae22f870492ab28444aa48fb90b62e0c67d88fb049e1cb47c28fa711822ddc42e872316ea119c23e865516e62f3444185491a5d3ea60d780849f4f33ec5bf824f1f4b2df439d8f2e9f3719945ba4f8599f62dfc1278b7b0e623cba4f3ca2113cd3cd64e68b3499f7229c5c188bd16fa22cc5c088bf1f0e2dda47dc8fb05da3cd247dc24f11f61f2c3968cfb07622b5452b83af00ca3e3479acf8516f93b2e6948f3499f7107c47dcf8516fa0bb445e8b7f1d96106467d48ef9f3a1f9403888fb143623bc7cd879f0f3a0152765cf8516fa22ac5c188c116ee22dc5c088bd05da1f2c127872d10ba2dd432a86050fbe2dec391841d08ce11f40ce8b73179a1acc2a48eca9f47117c3844f8590b63e127d0c54916e53e7e29d86cc91f323e40384f9d8c360e944344f9b90ce21941d283a30c3201527ccc3e51f2f19844434a2b93ea27c45088a2d13b228ac4428345065e2cd478f8f6116f123d602a89bd11e93e563328f938a9216227c8c16d0d913e3e3028b749f1b20b42768832938b27dc4fc89c49f17323c4d24f8988ce1652794cf2910193e1e42e8b750caa181473f4f858f9e2e0a7c1c6d316f13e062148f8091a323440054f81901e203416d84d5129a113c4bcc9bd12f13dfe3028e789ee72dec7b8c7df1705234e16d805511a625227b3c055089e23c47a5ca0912ed3d163ea8e0292fb26444baca1b12e9093e4be8b031ece093c63b4f359606107c1d68f4a92fb093c4be857d1efe0bb45be8d2916fe3cd47a38f4516ee210c5078a1114623dca79ac24f1a5201144be8a5710b62e0c7b885d7036e048479a84209a531dac6944f7f849e107c1d68b351ec63df63b58d209ef7) (ReplayFast.packedGroup 6 0x367c3c243759ef20dd45a88b4b16ba29345478acb16a62cc45a78b4d0c02150c2d08fa518de25842b08de70bde17b422580c101763f4c4948d25146a26fc44388830d6605e428182b11f0e04ba7e9c5890b163f240be8967025e0bec46a89189f4b2d2c5a885a1169e150c3008acb151e26944e08a2f0b12162c35786b3110e220c27c8177056223744798983132e246c7df85ef13623bd42b08fa5089a1f542944fbf82ee028c0a5812e9f4b2d2c5a7854316a218042b0844b08e10dd67bc8fa5168e2cd458b8b3b167a29245458ac716722cdc30085430b423efc63789610ac217bc2f6844d089604ac094812d1fa616244948a35110e220c1ef83750a062fac4b386d911a13f4e6678fc912ce0c1446a8fc711e21ccc3cd8a089f931b4c36c8fc69f4b0be47bc8fa517062de45b98b750a923f067e48fbe9f4b0be47bc8fc114ca2a9c5718ba3176e2e245cb86010a9216847df8c6f12c2259c2b08de70bde17b421780bf017604ac2678fa50b1213fc7e1c45112e63c8c60186df08e13e964948d25146a26fc44383df07a23e927e0c2f91ef23f042a18341165e3efc4b386d31f862c9a7e8c967145d3f2e7e58fbe9f8b1b6436b86d30072379c05d8fc49f9f06a47e6c8db12493f2e17c8fc98daa259a7e3c03909fe3f16238800b13053f0e3a988489f830d045904fbf945e2ac27dec44d0ac13bfe77f8f7b10a62f1a7ddc35b16493ee636d89669f6f2ce43288b369f6b2ddc7d4cb750ca22dca77fcbcd1ef23dec5bf8a7117522cac5598bb3173a2d645c78b430c02150c17c83531dfe28c45178a351dea24844b089c71f52379a7d9c6011bcd3ec65e48b2f1f5f0d6c5a34fa98dae1b642f786b3013a053405f8c0302563e9e49181a89f4b150c30086af0d66334c47989250352052c0a985ef0ac63bd44d84f87922e2faa486cbeb121a030a7c2c5490b153e067c0836106ae2c5a7c0cb1b06b62cca7bdc34f068a2c5a7bccf791ef62e543328b869ef7195432d8b849ef32eb45c98651174135ee6bd8ba89edf2ea43028b9c9ecb143c28b84b09ec714942918c089ebf125424d882e9ebb32446f04f4981b20ef41904f4381d2163a79ec351069e2bea79acbad0c0a2e82797c18f03753c7e16082c503b1089e113872a9dff2d645588bc89d971d3c3914ec1808200f42cc4e5f832e03fa71fcab115fd38be28b84829bd71b6c6f54abd95622af26fbcdf71c4f1e5c5db4e138f9a1e0a6fbcab9176d37160708ae499d71b543cb86ee99ab2edc5b8838f1bc12af66998b4895731b543774ab58f221e5c5d84ab187ba221a556c3dd06f52aa65db8b2f1bee2efa552c07f0d351a5e017802d06451a4e34b80810d252a8603e80790d352a7622e84aa953311542554a5f9502297a54ac73d0e822eca548c34706922bea546cba30b662c2a542c0e9160d2a065408b870b562c2250cca19150a2192544c57702da15ca542c867072a2cec3028b389503169c2d98b0494ff27bc2d38a0294ef25ac30289ee9473006451c4a6f9d3e21943d08b3c94bf2ea45c785a91621295e59d8b370b4e2d0a51fc041007e1caa51ec72f164d28e60688a2d86460c8414b8208943328644324a218b9e3a2a50dc5cf1a6d28665a88605169d28462d488ec9413079461d49c58d6a271440a424f85ee093a503c5a11b8928163978cea803f29bc00f4a0394b62822500ca57140d27fe5298a0493f329dc50149ef94c628024e4ca7313fd26f653d89f89367292c4f749af948627224d6ca6b137926ae53389b2932b291c4d7498b949e26b24b5ca5f1355022651f8994810b28f44c5403b805600ea010c02112d5011e0178cd4806700ac0234023811200cc0114017802e021200ac0150109004e0098084803f2ac400f4a09953a007a503ca99003d281654a801e94072ae400f4a01954a007a4ffcab5003d27e655e801e93df2a3400f49c9950a007a4decaad003d26ce554801e935f2a2400f49ad9522007a4d5caa1003d2656540801e931729fc00f407b80f6007a03cc079003d0106020801e807f00fc00f403b8076007a4b5ca39003d01f603e801e807b00f400f405592d60152005c96b0015253e4b5894e926b25ac49a4071937a01c246cc9bd11b1261e4de898a91e727bc47948db93de236a46bc9ef11ad25c64f7899491ab282446a4931941224c2489ca091225243e504890e92df286c4c3493b943624ea497ca1b125d243650d890c9273286449c492194222482484ca11121102ae50880aa92cf28844ff4961944226ba4a2ca2112c123de51688f6928728b44d642b392de0aca144c96f0511241e4b78906920b25bc48248ff92de23fa4a0c96f12cd24064e48900925727244d94929939226aa21dc9f9087524764fc891c83a327e40e8483d940e20f2493ca0510792486500883c923f280c41e443b92e210ea159c94505650a264a18288923b250414441d192520742484c92703a1241e49581d082bb24740ae490592420572480c91f02b902ae48380aa91ff242405548f7920a02aa038c90100e123ce47f807080ab23dc02a48f191e2015246dc8f300a9002e46d800a91b3236400548d791ae002a46ac8d50015310e3978c42986f00c461b4da78da6369a6c3c0171b0d306e01a8c1a982f00dc60b4df5877e38fa6ccc5cf1c2535f604a8d7c99931b6c6644d8b8e92)))) (q (q (q (ReplayFast.packedGroup 6 0x1abc0bb81a90a4a3f3285ec6e112cd42ee09485ee924b06a44798924a173058405780da89c710fc2718081098942de3e78b9aa1531d2466f4fed8f9e2df2427c20f1426306438d41e39fda078c5a3884f166a2c5c854834d1fea2bf285ac39710ce09f41bd50b38fd23db2858c3e107be2faa856c7ad141142a67f68fe8a0e3221c1ef83e110d221943579055072e1364604484f962e0d347bd8b43167618545638a49162e2bf41a3884f146228bc51a8ef51a5a323c4e3886910ca0e5c1cc8e67166e196c2d085412159213e58b8b3b1ef60f7417f8afd168618546708885110e2cdc32785c70b2e213c07190a914462564838833ca15321a44328397073242a2857cac90026005c00a89b2a1532cec32f8661158e2a2c52490a8a15b3c1c2c586b309ba236c4928177035142a63f390a8a1571e5c59e50a997d61e746034fed9fda3bfa853c1050d65428e2d38b929fdb3fb40f18341214542966478e9e9f1f18547c750a396462c84850c3dd21393e9e3bb892082a723e40a98fa6a13f05a4090509d8c0a195474f909b9a3a221a0bec17d014604c284cc62111b626da7f6cfed06822c747bd8b2b1fea425e1a18afaa12b00544ca509391e224c46f081eca12300544e4508f8a521ada846ca27138e1aca845cbe710cd4216603908517d542261758834a10f1f9447c50858cbe415466986191f9e1ada841c4610e1142062308576a0ff1534051858a9fdb3fb477f507982f21aca7f6c1e307ba41e47f6507d922a370283dc37b0ee6221283cc6151d3e28746338885110e33843278fbb20f2167c1a08b1f0b2a11f4593884f0faa1d9459450798c2a3a7c50e8c67110e197c3308885072a0be44af837b055a0df451189551dea177c64c907706822b0c54388f317d6246c09880c10632158c0e29064a0ef151c05d8562a0eb306448f4cb58cda32d282cc5070b1134be3368d2f19f1415632f905486eb23e482c8bea83c7078c1ba8855168941ce11d880ea0e308643a98b3ea0df2d043ea8b3ea0db1d3c66f50599b824164468506b8db21b5c46850698cb64112833c7cf174d41962a2854711a1418e2ed8ca0a0c315045c9505f93fa272c3784cc18b8a330282ec7df1775416e3e78bc0a0b315142238560a0af17142cb505599a61aba829cc67157941463ea8b68a09f1f3c5d8504d8f9e2daa52dca5b1cce290a825c80f101a0b447b150498a8a1b8449050478f9e2ca2822c5410b15410e2a08920a083063c2115035802e004c01f4fd788c215e27d2c7450e0532263d1852510190dd60f188551f49078e1ba8c8903c62d1c7f48b3516762ce47e0903b16793f0617f86551562150c7eb41e383c62c8c7e081e3164640d41ba503f8f9e2fd281ec941146d40d61ac884b0b8e2c220f1c37503c62cbc81a835b179140d659783591cce2c520f1cc8906ea40d41ad81e28723185c3098c06859b20dc2ae86f28513074c11441e383c62ac432a8b9d0caa0d647338b0683c728bc4b08a3105f234045bf8a7115662bbc5ce85430c02195449085ef0bda04a4096812b087228bc4b08a371b3e1b8c25b84b90eea23446018dc117d60e440f182cd051140ee2e18ca0a07315142a38c02a06b2c8432a8b1d0c02150c81a4db38b5e36ca81aca87148a2b0c17c8ab1146228bc490894512c240ac3718d9f0bde17b4094812d025612dc25c88d511e223f41c883df06f532261ba903519123fa281bc55111a940d61ba83411ef63224595503387c2221a818c5b9108d40be5738aab181140b66c98a0aa0571b842a78966a053085c1098beca04f3eec7f450258f96337a811ce5918b2337c28d81970d31408638287010532081a80fcf2312e540762a8854f02562fb2804c9851b813fae4418d031fcb1f7c5dc437586ea40247f24fe78b4215045188a351dea34b47f589209fcb38dc7d88e371fce38dc7f28fe9962e0d3c5a14fe59ef238dc5e68fe51fd23f045914fe985f21b945588549146228d477a8d2d1242271c2c48039203a0d6c58e8a451fd1407601c8b7f14e23fa63008fe8a037152462950198c02158a804c375201a402280bc347166540561a08b1aa0270d0458f5011867e2c6a4a5c94b1561314e36d87df18a5403e5178882a01b1d7c2e78850a0171d1c391500986ea40245a28bc706b62cb2804cfbb168e2c5c59d8b431672295c8048b410e821f3c4ea5009a0121ec467950098e5a27543e787df16821d1459f4fbb86823eea7e0c35b17513eee7bd8b2a9423319c55843759ef20da41ba8fc117462cf45db8b89172e15247dd8bb3156228c46968ff514222c2a803c3e107be3022802c35b165d3f067bc8fc1163e0d0459b4fc19f823f7a801c74d10913f2e7fd8ab09f8315247e08fcaa00323b458a4fff8e5a1bc27e0c5491f822d1c36a8ffd87ba33847fdca311ff30bfc4904ff7825a30027e0c54905f20d047e08b2e9feb174c4254ff3811e022c35b4fcb975a3f2c59d4ff197463fbe5c48651172d3fb61a08b2295bb2b7400b8013002a25aa7f5c9c70b123fa67e186ae9fcf2e3c58f835b166d3f96590835b17393f8e36d8bae9fc31144005897a9f8710d427c85630ac202ec26a8fc29fbf2c841a08b389fbb214c5a24fdb85fe259a7ecc2f912cd3f5e5188fd58daa248277fc341165d0dd677f837510a63f4e5a28fa586822cb27c3c9431846) (ReplayFast.packedGroup 6 0x89417082c8a3a3353c51151cf868a26ca4cec011001e00342ff8615133a28028e6c7ed20d9472664791c910c9472e2ac8966a39331bc4b386e70ac1471e0d186b8a38b06dc21251c38b7e44f28e0d039125a07aa8dfc7290fe208a28dec6d70db2300a8ddc25704b60adc17951b98faa3caa8dbc8bb0eca276a8dac6cd108a1b228d9c8bf13b529ae3a98a6aa3631d545338949135946be3328d32a35b048408e818b03790176018802b00ba433e25790cf096546ae4d288eca3531e8400f51a7889a112c60051a593fa28728d1c4f91f893bae36d8eeaa343063c0de519f878a21fc8cec299063d466e2da85749d7b07a475e519981ae0c828cbc06100be1f1a8cac58d1dd21c628c9c46b08da2fb28c8c3c5078e01928c7c5430c0236ca8c6c9211446219a8c5c53d0961462621e84828cb316a432c8f42a30f16946da518596e20f3c5ae512b96e23b0e1a38b2e85530aa40e5826a9d1f080c381406d8e7a1e8416c8a2f1466323c763806d102913f639e86d50f9e1bbc78e8ccf13e5028e36a912b1d8501b63d08867073e0e841c788651d1e135c03684f709f213f427d90991b823c742a4891513ea27cc69689610bea04bc05185909d1f219c43283a1073e135c88f4d9d9b3a3a3c78e5183831e06e28c0c4cf089d45fe89586eea2fb2b8400a801313dd381636c82fb12412ffe0f08bfe98b70e8c3d6886698871b6417d896692931e84369872f0faa25244418c5b0e26369c62189d71c8a00a426d8ccf191e27d461d8867224e20340ad828300aa334c35089970085316e3ea8949110a220c39786d30f4200e42828e0513ea27cc7798e45191e30ec3778c5b19c62194214917f12fe11bc2c1917ca2ff136c0e1897511a2113c2a3917d866a2482702c7d51292220c2828039110a45f40c3872f0da61e84893880d11f223744c789831c0a1bbc6098a2510ca135c35080429c0b141421484d508de196c02149498faa1cbc36987a1146228bc5198ef31c8a323c7638c3b0dde316c6718e0510ca219c893880f0506070c26d82a302b6301c47a894912660b6c5f881eaa2fb1f5439787a1055e0a946718e8d101d45ee4538e66a2f3064407d5177830e2faa653c5750aee05bc6534c359e9230d28bac76322e701142574c058db6301237dc6fb0dfa13d28b8c45d21f545be00a8017007945b60db8120a2d719a467c4d698a6a35a28b4c4450ae5459e3a7882aa2cb118c75c50fd888a43f28b1c6651711458629d86d0a2bf150c2f750f585d620c27ddcfbb068243d4594515d8b4641128adc73b164945663c88b28839307240f6515782a242628aac1291201454e3c88f2aa2a322fc363514f917e3fd283dc963146241ea8a6c7a11019452e50e89430bd945264a08a289f77008c7dd8341165a451e2ea9140a28b23944935143836e1b2a8a0c8b1109544fe2a08b1ca27b22fc4255137a26e2faa89dc6230ae944e639e8ec2a26f41ac4fe4ca18baa328289ac5cb109544ce4c78042a2633754897ccf71a0544b605a8564a257304c48f51299d8e2032893c08f011a204a892c3df22471f744424c9d8f763272343d1230126025c34386d0a247024c04b86ce9d87079c7615121807200d42c6511f8086447602a8996a23728bc68151198daa44563c786eea21b18242b0510994162fbe633903e91d717243118bd683c716f45f7402383c63bfc5a38b3b221a442401191150c9e196c59b88bd16660f4447585c3110a165423e9104a22b22f459983d1167623ac44350cb8e9a2132475c8bd166628bc6478ca30c2a2cd42ff838f2196378459e4023a2123bfc5a38b3b162e2d04011864f0cb623ac59b50dd847e29bc6e086190f4e2192537c61b126f0e6443448eb8b861654233847d167e1cdc3ea83dd21b9008e8868eff168244245a38b3b00462c5a11fc39703e31ea44334023958e2a2c52483dd110e28c45178a331de63bd449b89591c8a323c76387cf222a439417f8a6f167e084c10c8e050e361c5419e8b3d086a0d346bb8b3701de03b423688d911a224cc4758beb03e2008c168823e9c5334b477a8e292089381667187a11c0a30ea537c75314422cd430a886514de1e346bb8701166e111478351158e6e1cf459f8b3d1442437c69b8d77166a2bf42cf8b370c2a44544419117946228d4853cef51a5a271c6f390a720894456405880722271abc888ce6d10c9443e1cb8866a21b3bfc0f18b45221222cc80b50dd910a28c472290dca02f405c58b510b860e0df2884ceff1fd1084e36f82130e290b5616a91078f2a203a882c7df167d3bfe8088efea207150c2b051018dc2235287fc1a502b21aca87ec0b50af143ee2db8572a1f31b4c5df50f78c5a2f5a1edc3db17d543d61ee90f0a1bf176c69b50118682437c7dd81e307ba43c459488bd202143c6750839521e143ce16d8814a1e328bc877cc8f1a2543b63af8702a1d70e5474f90e990ce18543c88b7ca1cf152c2c450e585aa1ea440750e39d3e39b435750e1872a344a7b1c08f1ec5437e1a081e31f762cb44599010a1bb086438d50db8a82162286cc75319bd435e4bf846e9d17176c74550d5886a11c2869c5c317dd43461e88886a19f143429f50cd88ce110a865c5cf17ad43263ef8b26a18f150c62950c58a82314a861c5250d5d43063a287b10e0542ee30390baa17f1b545d94fcd8d66)) (q (ReplayFast.packedGroup 6 0x4a0e7228712908b211412d528199062b1293fc1a71d613b2645888a515ea252457c48df91be27ca02ccee315b23b2402c8ae4a4fb333c4d2527b8a923f448fe4c5781260244039927685671d2462b421587c61f741688215056549e62be8e18a4ef047c09080ad0201423e02a8c07132e2fac0bc908ea4eb035c2ba518989624624259527385da20b2938c78f0f0549be71e8b5ca4db006c06e526786460c7c0b59266a4d70c7c1dbc3b5076e0192934c323063e1c0c382816b09e2499e14d8064a4cb196c44185890a0e11c2891c73b10850a961529122a4c7219443487a707323702930c0330959497e16383f90102200292ecc5f101d496e2dc8572a06f13cc0b7806482bf153c81b414382be050a92cc5fd10ba06240af8140a4af02b42ba525592c217b48af88870a0605fc04e814d056223cc47e8beb12362354835812f060a259a5fcc6551cca16b45068a0b142a2754769896118ce271c226915f110e4154357817f05622fe2929c53d0b921b1a928c751044a1c92927c4770e5149364538c9aa497396462c819701f5492645b82ed1069491e29e88c10da1491601480270ded26be5608015002e004c4d74eff85ee3bfa921c5250c26489a6d2c1a50c2e1aca44ec89d1b49490616b8c08a1cf11142bc80e10ae530d621490e6801b003461a5191801a46428b7c00d22dd32760068c9c994f00346535035801a40d203dc00d00f52a860068aa080f3003403c403d801a00f203ec00d00f900fe006803e9d8300347604041801a010251fc00d147d3c3e0068f0e8f8300343e04f0d801a3c32782c00d1e0936260068d88999b003466649a1801a2682606c00d181930be0068c2e80cb0034032523f870e0c6291ecc8f12ce21947ce842d0c3218547b35129a252284a91dc665110547a68f48842a46b0a4c179522f82c6050279fc6db12410cce3d08c3a8113022445088b3139222e4917800d137a27bc00f8079007e00f4020807b00fa21544b58699100219542ce872b1a06280c53f89ad0e6a28c46968e4523f20ccc6f54089a46a48bc1df80891e7d48e6101832681130034020807b0076022418f8321052205b41788f0f00ca092c1018c33233f13ac2564f3f801a48d491783bf00f621fc8cf885305e20c7c4de824b1092080c4e48f3f135548d6006923500f201ec91bc853246548b61df922ca46b0efc20f523390ae0fe2918c169037548be006808910aa25ac45b83bf00f201ec91782ed05d648c4429887f10ae26f47868f0f131627bc500831f064219542a1820902da019417f84ef0e021d1462989aca4631ec4104831ea45f22dc1df922b90ae48ac20f522d82ca0c82915c85307f145de27d91769e7f007c3e7878d0dca1b543df8f3f0f9e22141ee885713153cfe006873b008200ec5188a331de6331476386ef10862034222859f1e7d489e32d86ae97ff11342258bfe941330ec5049226a4530794913c1dd180148966a18564a447175477652218ece214290fc67d1cb148763d6839f10cd486e3328d02a433206436652179162276a90ac0e70cce4112909c66d19f148464a4801ea41f06bc212520d8842107441388c2a40f1524903520b88ce147c256520988f212b2903c6650b15481629a882aa4071acc7368da2a403229442551ff87ae30228fec665110d47ee6478de0a3f31524328858aa3ef18546ed51eb916621228f3c4670baa12ba8f0c61510d105ee2a0858c82f305e40bd88869b6b14542624d0985b20e747954a7b835e1b22539c3030a8e259a535c6b909f614a2533c44b0ac1296e7dc8a0c94a71694476400d801a4782527c60b10d1292e2a1860b0ac50036006833f14a5290e5188d349367319c69a486f8f9a007a34bc6151d3d0c763a8872480bb141438940318c16199484d8da2805f062c080402d8eaa2132015c44b11a900463d0886e801f150c2d28db50cca3422006c697001a003c008803113f200b453988b3005e343c4d9805d00560d0c4d7405d801e0034008802f1a1e26cc1a18a4e806300b4539805d14ce00c4017875f0e0901760168a7323ce29ec18e8a430022003c00685db14b63bb400f805d129229aa18ec00f001a004401786971a1e47aa016c697005a00bc1a28a4b075a0c728f2c7cf1855478e114872aa39f136c43251b1813a04ba0f8c3a303e143ce26b90f29c2f385c2c6516d82aa14a435c4a47916e359234bc697148e0044007800d139227e48f291ce948f003400780110d2e27e48f289b311660d0c1a08a431a52291a77fc6d3134d00ae016802b001a399c090811d03560402527c5db14851a5e34b8a4f23c1298e30e886494b700b4015916c949f00b40158343068a290c539899d8bb245b234bd1e714f6293c1ee8011001e0034531869713663bfc4ce8e9f143a319c6708a0323c629cc1a18a4314b6171c45e884d051646c400f51f5885612f28f3d1e7001e0034008869713660d141a08a7318ee291a8f3c00f001a004445391e6a0f3197483c51f381de162a8f8c61511d31cec4748842874f236c4b483a6a3df185473c51ed8ba20462051c73d014547ae1a189b2a3bf1cdc8ef51e993fa282a8f3d1e313914796016802f077e0c928f1c34523c31a5c52551df8f9a1b6c6424f9787c23e5a8eec5430ac5476e2d18de6a3b3135426b8ddaa3af056c0ab8de6a3ab1f6c32f8882a3a7) (ReplayFast.packedGroup 6 0x2bd442288a30eca232e3728d7c908b2b540368ae10c2a16bc51d8ae91b562bc2199ca3b15d21b4c6e28af50f421cbc37784450666076c0368805012e02446b38d8315a2232c1a38ac5108a37763b584b2908b025404888449b07359c0438af9114e15b26b3ca3b15d2360c6b38af09b9701b457085ff0c2a439c56a4d8394762ba46e28af50f4201d403980771b9642bc6c18c771589372e51d8ae90da6371457a87a10e5e1bbc19981db18ee2b1485681dd00da2b84425859f0b86173c56c8ad5063e11342258615070e37746f38ced002137160438e309acf1cbc3698097012237143c786ef088a359a6e2c06d15c228ec57485b31c02284c60c872f0da639ba6b3cdcb09552b3622a8dc494fb1b640e186f09477021c57c8349069a0d445688ac5249a2bc24cdc9671349227e39d86d525350abe3f68d6682a71f7c5fa40e18fd6221415792bc810f01dc03a807301c242bc0438dbe81c3021c57880930122038456a83511d462b02070c0e115ea01b4570861502a6227c5174153810e2bc40368ae10b5a038457a861514762b4404a809313360eb420e808715e201b457088e915da0f344428ce10f962b640a98da89337038457a806d15c2021c5788acd0b5a18544748aed14762b444408095012601d40398bf51a8a0fe43e58ad9083a0e1c434815394463314700906d15d103860708e4d158103860708ad514762b441df808715e20254049841d084e0f3445b8aed0e760c7c0ed878f00da2b840438af10b5a210c5058c67141a333c04b80910dee30ec2228ae919c22b642e2847d0955038651d8ad1077e1b944cd8df514fa054c22280e10af129f651d8ad1110229f24bcc97912993936043856c9beb28ec56883bf0dca266c4408573088a054c53ec85710e237d20a9c6e5133601b4570808715e228ec568807500e601dc43f8855116e2b7457686552261021e0438ad514762b442e7815315d229f4576894918e22bd26ccce47111529f645e8c731b31054e0438a2115a9021e51d806d15c229f40438e4d15d24b2457a87970c2a21945118a1d144e3bd463389c71caa2b6432d85a119c2380c6f386b320aa41e41588e2902a54b267268ae914762b44963c75323d53936963888100ee01d40398a3b15a2393457a8ccb215e22cc04a8093084e0ecc56688490ed63eea963ca3b15a2393457a88b30eca2122726ce4d14762b440368ae11292185457688bd012a024c2128427079a0e1c962ce851109393651d8ad1012e02543e587d515da22f472652c38cb6150430a858925833e2c43252bf8daa238a95ec6d30e2941a62d09068a5771e5c36a92af9bc21bc4952c38703b60c7a940c1d3041128ee51d8e0aa4f30f4c369873304323c4438a4ec9946234b482249d98f9e276478e4e898c0a34e470c4e7184b609640e9820a9c3319546994e0f8c2a328a51dce9914760d245608dad8b8e320a51dc68715aa01b45708ad90cb615042d08a3b158223b462bcd2d148528ee2ed8c568fff26fc35b46878b9e320a036c0970126021c51d869f1c1e2bd43438ad50ffe36b42e486c90c9e386457888a5117e22ec7198af915a22bb4572894915d2395456c8d3300da4a0270cc0930ffe025c3438ad50b921b2403980771ce23864744869c9ce34abc6d64dbd8bc21e0a3ffc68715aa188c3ff46878d0e36f404b809300ea01cc03b85410a862b644708add0b8219cc36446879b7a175c3434e69910e201e0c1858a8d0f4a947648ad11ce22be46de8e0f15ea025c049809100ea01cc03b8687117e23045788aed24f223843648e190c9e2b7430588071cd2158a403c99918de3bd46338a0d1446220c421880710c94a967648ad11c1e2bd47388af91b7a025c049807500e601dc2cf8687117e23045788aed24f2395c56c86c91c32193c56e860b0a864aec4cc8ef518ce288c44192a50f961f5457290a915d14aee04b80930122048408f80b50b2638ac2b352b98a823b4a764cdbd0bae3b2295bc3a1256b187c4344ec99c1e2bd46de8e7115f23b245788093012e49e447086c900e601d403b8e1915ba182c2a1864f24f22b6404b80930122048408f80b50b2634cc51884ab1dea11142b34ec99b7a176434388bb15da3a2c5748ec91a6e2b9202bc0930122015c090811f015a037a959c5d70d9149061699240a5631ea416b880e9ce339c46d652af915a38b26decac11b7a15b294ec74710913b668e484509c4b0f3476c4dbda53a2b047128af1117e36f2684c7911a113d663ee8f58a55b0a0440a505981ce19bc2c545098a12416265acd2518ce32d2955c4450e014aa63ea8e7d11054a9e5188a2f1dea323c2b08d4b90ca11146a552a59c1e2bd44708ad9012601d403980770b7a491c70c8aed15ba1e849425287a50e2832951c38f10cd2b26560835d06ca2b2456292a184060c7a27dc4fb0a122032707cdad1162383a94fc1db187536b6343929d1b5a2bc294ec5d50d0d386604b80930d9219cc70c529b8f1e238a782c323015a3c120cfc19f0d654a6657885d11c494a5e4218c1d0de54a5687d84829cdf119c7374dab9b56380272bc7ff11c2169c2d18e56a5271e5c3785291812a024403a822f069e0d145628e2315914a3e101928d8ec6096a945c79711c537162b98dc50af1447688e85289dfb1e8477e52898c2a3be63c88ef8a50f323c942c60b10c9))) (q (q (ReplayFast.packedGroup 6 0x4a8a964c22304ad4b0e2df8594a5570f7494dc967253328bc44649019d0236a2354c6151b5228944f58c2b184e28744a18ec714463bcc51387970daa3bf46f286f1101a203c22581c504f2148c1508f6317d624ec4b7906511a230a425e812d017242ec1cc86a912014a562d092c2a523145c03a528f96821f3c5a3528da5464a2e68e90d0a4e31f7c93c52518baa3102914c7650baa12a290ac2ff22c9474617f8b30a327168432886aea3032da45b28b6b16ce2d7c5b091798da618543d091778a8245968d28864a1cf0d0458c50ad96a6079c58c43f1832a0fc2853cb570f422d4a83ac0b1028140d6599902f86922bf2814c057002645ba7e3c6d31f8d40463698ca89fff2cfc5b4835516193f365a08b6b06aa2c3a7e4cb410f9a2cfa7e3c7130e661cbc5944fc39f1e2ddc3058b949f7703d406f81209dff083c16582529d7b13ac3264eb58a16138429f4eaf81ee165a751d0751ce535062d781a71ab636ca0dfc1bd037e05946a04e9d85ee16842a0872f0da63bfc48f896708da11ac60c89a5208a306c3e692bc9d37015c00a8017002627e274cc4831d2f12bc25884e908c93a1e22284ae9cdf2d841a98b1e9cc7011412d4e57808a096272ac2c500e539361aa8b0480e7015c0394e4b9f1e219270ac8371f8513f63c784fc9c17220470a47fd8612382a3fdc79b1d79191e3fd80830ff9190e32180610c8d38ce7f98fcc9c63009c9144bff804e2ffa716c039232538a62d28e289c2b0c247dd4e0b910240426fec0372051249604589249beb29a48174dbb8daa49c26b7c5a5242933663d99164999710c47e3443988723f2257ac6db1c292bc639990ac95cb1fc49284ad98856460256ac0b122f12b4622284a8958b12bc28684b28adb015c00a8013002e26b215ac3531639095602b80150026005c4ff40979ade01de02b8013002e005451f407580ae3362039c015206901665c08bcb20d22e4202bc07700ea01cc02b90af1d5e0164572809721be2bc204bc07700ea01cc02b856c812b1f5c86b409194161f5415a406d9416319c708405780ae2bc4562805915ca0254048928e80af0164572875f1aee2b646dd8ad119962bd402b89991a4a095402c8ae51c662b546bb8ad90a821d7c03680970122162423384b10bb63ad26e9c7391c792be617f8fb895c31b6c38c4ac18c2a3c1a02bc0570f1a0164572870115f2118456a4a3b8fbe222a036c05915ca01b45708a3b15e238cc56a85a11aee2b6251dc06d15c216cc51d8ac095f30164572806d15c2015c30a878d25563c1a12ac06d15c2196c12a8af89b97336c9134dbf8caa1814357425580da2b8403a807300ee194412a46c38032036a159c5c50965024e5118e7880af015c56c8dbf15e201b457082b315aa16842a08615012e024c048886514463bd46968cc51e0e158c4218445016a0d4439686c3158136fe02b8ad91b7e0acc56a806d15c2168430a805915ca437c3af8ac11092229c57c88650cb6360e51190a7144d015e02c8ae500ae35dc5784ac98eb2314202bc05705662b540368ae10c2a01645728097012216b46c18a231dea33146e580b50ad21114421872d09661c142e2831b1591372e02c8ae50646080c5624dc5980e45da6dfc05715a23a645688dbb9b7e382a02bcdbb00ee01d403990af05660d0c02b8ac08d87045c36184ac9b070acc56a806d1bf90ace02c8ae50566360a6dfc05915ca1d8404a80911cc5267e32f8cf885670acc4cf805915ca36fc0fb92909b7f267c02c8ae5012a02449464db98bfe21926d5c39510cd0ace02c8ae51c664a641594d839c662bc24cfc99f15e22b161a78ac495db1d24392499f80b238cc57248e18e8e2132199c8bd10a1021e4538ff480b301d40398077010e2be402c8ac10666360c4538ad1133e3a1c8578dab06662384641499f86662384426899f1c952ba66098a251b51267e199808715f2360c44d8af500da2b8456a8615133e2ba474b89f295d30ccc0438af91b06229c56888a315da2384426899f1e3a1d4c3e68ae89b570d4c5624d83866601646918ac0933f021c57c87971ba5238602c8ac10bb60cca02bc5db00ad22762d391f88667021c57c8333113a228474d489d80ee01d4039889d1b7e42ba44ec99f15ea1e8444e8af100b22b0451d8843141a323c4704d7d8ba215d24cfcaed010e2be474e8332913b2bc40438af90dca267a199caf1010e2be46be872d0e7622741994d7d95e2016456080950126371457a87971b7228ec7168427070e2b368e88866947701b4570859f0b5a395c93a8ad491c30164560806d15c2219c43283870c2a466456a48cb8032037a422c5d101ae3cb22b6c345215d0cce4658aec80b3371457a879700da2b8402c8c13144a021c57c807500e601dc432860504ab216456e405b8b66380202cca3b15d21b4c0438af900da2b841998aed1b8a2bd402c805b11462bc42d987312515016e57a87971ffe232a02ccdc515ea095402c879714762ba40368ae10bfe238402d85a915e21cc475d40599b8a2bd43cb805906662bb451d8ae90da61b9404b809100ee2b3442288cb0e5a15b437748459b8a2bd43cb833315da28ec57486d3010e2be40368ae111462bc42d9873110861bbc5068dcb1d2d15b62229295095501661998aed108a15b40438af900b2359e3b28f08908b0ccc576808715f2) (ReplayFast.packedGroup 6 0x502e32d8ba2a81318545d154078daa4a5aa02cbc317962f1c8988bb4a8072de45c18b7d22622dfaa00cb8f171237545c653ffa7fe500458185a916ed50062d085a516114ffe5c38b730b5e2c129fecb8716e64a245c653fb85ee477a9fcc34f162d4fde1a18b10a7eb219440684d721314fce31192530b9214f4460913b037306e43645211a42226aa9f8c191016204029f7c73b0f1e1b548bf53ed977a182c5cc4d6d8e9a35b29f5c06100c60f2a9f4c8c125d14f9e3ad8cf2a7cb16b42d18bad0ce62e4a1edc3d907b54f8e10b87e30e294e9600a93a4a2c323048b04ea38db63a8a9f0c7a111c54f7e176875104b14f766ed85610a862e129edc453095a4f662708442a7af01949ba911ca7ab07d496453d38e5a4c129e8c4ef26e935ce29e8d72a79f14f436653cd8eba4ca29e5c5490ca2169c2c453c98b924ee29e3c30713f94eb622293aca78b16ec93a53c38b764cdc06b857509de3c3c8c893c183fe0c9a99bc0d7266d4efe3a587249fef04a47fb53bd920612b29ddce5918b21a443479028a7731d2498253b7872a36ac9dad14906f94ece73c8bb8a763245409753af88aa15ca97cc5b725f14eb62ff8572a7570b84128533f8fee4cfa18ec7ed06394ea623f8040a74f0ae441853a58026005c4de53a3a63a2eb29d0c7ef0fe240a2177c83310560a54177539f926223c29cec7ed115622629cdc2d91e554e660098040a72f005c009801514054e563a08b26a72705b406e53918fea1fcc8b7538f870e0c9a179c25904ae0a44179538d991e366a9c5c29105e14e266488ca2a70f1fdc3fc90288df70c8c1908a2d0df64dd29c2c4790b354e0e5df8b2f168e3adc5db538185c620ba66eccdd0d69421e2a089a69dd72ec45cb8b79175e2e245db85430faa3baa70bc7e7210d10163a892488803168c2a08e17265d0ff62d3861508020ff443443ff87fe33821fec65b07fa10147588ce08803185432d8a1d144e319c4e38ce108021aca9bdc843265e39942cf8b8917464dec9bfc34f16494dee9bd937d86962d9a9bdc0451aea06dc07b8f2d01a64dec17082e72052019423c867b0a6212ac27786c8a6f701146ba80f5036e3cb4069937d01c62204128820f26f610741d692d916a54df60ff81f500ca26ac29b847508a612aa9bdc0451aea03dc03a82c308f214c41fc84b1048a343a9bcc60b0be54dde413882105394dd61de83bb00c94dce2cf869f151a15cc2ba845d01aa01929b8c8bd18e54dbe2dc8594a6db0d441a58b00a3071b448c186c69acf173c6b3536b87060dfc182830707320e5c600536983ee1c1276ec7df1dba37aa7d3cfa706f54d9e0fa831ea6cb1e84432436d946228bc4f3892106da1e129b1c7750bd94d861e7837aa6bf0d7c582535d85fe27f29adc345166d209641286caa6b30ec41d78064a6af1d2404b5355896e30229a9c3d316c14d4636a8de10f2e3a929a7cb1f06c22d829a6c3231ef54d2e0658d7ca6934d245928739175d4d26398873f164d40de5d486011739015e02b9036a4cf015c933526b80ae49aa930c05724c149a602b9268a323015c8c8516f80ae45ba64ec0571939329e02b8ca6802b015c00a401380ae004a00bc057002d3c3e02b8f0e8f83015c3e04f0d80ae3c326c4c0571b11333602b8ccc9343015c4d04c0d80ae303261bc057186d149e02b8526985f015c617403380ae00ca610c0571841019602b8064a68f0a1c1d353458a8a151c60b5343836e49da9a0c74f0fde4cfe23d8726a67b015c0398013002e00540208726a6771b4c39886eea673015c317862b00c94cde2dd8576a66b0c8c0fa803ca667059c8cc533180ae175c42280d70aee06cc191857509de07fc032532f8b46210a006c0d700194a4e36a9292a65b0a5c105509180ae005c848532b80ae3c3c3e2532980ae080c747870509e2499a993cbc507a62daa992c8bb18e50ede02b83b6801b015c8cc8323001a4c8e14b932182de0f2298fc29b05320c9a88ec0d3064143fe35790ff22394c7630a8da8a637015c3a984ad0952176c01953198b2a16742e280faa433205c90c509580ae005c84a531786962da298ac20306453c9e793880ca62702b407d5311858a08a2987c01b00321194031820aa61b015c31a863900c94c2e44593099c8e4af2983c7d51b32338a909c057002a004c00b898aa3b328c44e1865b1c0618547cc92130fd61abc78b886910ca2fac8ec8287180d4c1602b846117ae1c043828a8909e60a6403252f5805a2cfc7788b4726062d04425828b11664bd2981c8bd2441049e60388d10172049c47f4bf98eae313a4eac7310b5a275430085430faa2fe283ac19120e94c0636588230d914bfe08681b982ca06e297ec79116814bee3a28724a5f311e42ca52f78ed2395a97acb3d12922d12979c35115f94bc619689209a63150469852ef871e293a976c4671ce54bae73c8b40a5d306dc36751b18be617b40c091b0a5cf2f4c5a152e587de0fb485752e385d6109a970c3dd11194b7e02b882d10560bac29d8f0d134221fa07cc0f900f14b7630a865b0b4215045188a2f146a3bd46968c8f138e376c6f3858910ca21a4913844d02ae11b43d6911ca22720cc416851f0f1a444a96dca2f17e94b661ee82ff06794b5e0798078a5ab2194969cd1d1a654b464a48b40a59f029c09752cd9c521aca965cdaf1a3a)) (q (ReplayFast.packedGroup 6 0x2f22a36c0af28d952de17f854123bd510617b93b6a5131bbc8bf8c1328aa28949515151979a2dfc5e38b8f0a824a2266ac2c3058e12241e6885910aa1cac66a94412952111439691510c9e1daca4c5151892e1224222872d09361dac2ca949928f652348a894b39fc6508ca158949285d52c65da91151785523e55a8866a90b215442c8f0317962dc47138df717ce4a8aa20c76519ab215424482c3058e1cac42c82b9092e11143968cd50eda126c24f94a92882076c128547d92922f02a20cfe3079a511ca3e864f291e5214a409403288219cc2d68ba2a8fb0f34a238fe30b2a51f494b9465179952a642c83f299ab215424482c3058e1cac42c82b9092e0f34222872d288e52a466a94832962193ca59888714623bcc66294b729732e047328baaa96f33aca5ac345167952ce42c949ea963216424484450e5a126c3b4859528dd3356396844510b2215466a54af97024cbc5c84df79bee2f2aa54c859295e0fcca54885909120b0c163872b10aa0f34222872d288e1da47f183cd088a1cb418f81db291e5204a4654af90b20fcc24482c3058e1cac42a8769295b1cb422283cd288e52a47f182b9058e122424d84970b2a520ca228bcd063e5234a55c1db252d52a615c82c726ea10342748830a94f496436454a5a6f62de2a4ec06100c60f220a0c85d0281513e5b3839d1679512e0fc829c99ab1da4a254141a89e0504a1b801508c23352a1bc1990326527266ac859057e0b0c03f8141289e0064222872d13ee529424d94a703b2076c66a876b0eca2154a3d864f1fc60f344438a311de61bcca46537385b22d9a66ac14100fe0b0c15f849b03b20064a2789f7294e127ca528859088a33529a1d4471fc64d0c443944114622a3477986f2a6872eb4a1b85b316293356396857510aa076c3278fe300fe0f34a2393730d3633544438a311de639143798b53175e2e2457a94410b5615fc585892101ae0be459e4cd580fe0f345db8b93252e1bcc2d58cd526862c529b9c3cd10aa511c0ed864f1fc619cca54888714623bcc3798ba328824dcc0f9948ca9532eb4a1b85b3162a035ca5054a78bfa51b42ba54a5858e12241135497956a525c5da54a3956a1bdc4338b53072a2cf2a50cbc9293f0d145a35437976e1b54a1b549d93ee17f20a0c85d0281526e32794999fc651eca46888714623bcc3778ab5292f1e3c5e15495a6da2db41a48b10a9272f24a48c34b16e1523e5db8bc90daa5202a46cb25175e3134a45ce471c7952265dc84fd16d151ee5978bcb177e2f146fb8219139630f460254778f9e49e22c0d4471fc651f437992971396319c61e9477110e4d3ca3d858115ea2deaa3bcb2f06c22dc20a0d44f02821bf44fb9476a90f008c7bd8b58a8f3221c442942b0faa50baa1ccb5906ba2bfaa1acb2b26170d045a14141a89e122424d801d088a1194481947900c251dc00c81410bfa216498553a3965e2f2c5db8bbf16ba2dc45e282d90f9a0e3c79c530b8c9e005416381db079a1cb442a82271fc60fcca1c876b0eca212c45f930b286a1bcc4e58c1318ce28946818bcb27462e0aa1cc015044e076c3969439290b3f8ca23948128f9520e4608830a8733f8c32781db0e5a19cca419403288e52045db8ba317621f3c2d69438a9073f8c32781db0e5a1da4a239481286b2c945db9435175d520632786f3252e272c633888727cb4f945c15447a88e2f2266ac8551396304c6338a25110e3c0c66a8bcaa8ff2cbc5b88361179151f65bc8b89176e51eea2085a3288d51dea3b94798332064c2fe5477802a01d415f81d8a8eb020404183f8a8e71ff41ad8b18a8a35144a38c02316ba2d4c5aa894916ad51be42a944518d6511c0118b4d0b4e2d42a36c161028151460118b5a98d731ac0118b5898d7210ca288023141631ac5aa546b893615d2a34cbb51baa2f0a685c2f91a15519e1a08b28a8cb1b1c20986c8a8c72c9c5b48353167d454ea319465244a168c58f8b911716454c5b0546597762cac5b68bc722a70b643e69152a44b4894421546397825186594836116d5517e08e811f02ca037aa2ecb7d0a822e32a2dc6db16f551665e3834f1659515e76e8b7a80db01b40119455969a15045a55453893612242ca545180463c0aa27c85d0106020442c83f8a89b1bbc4329409a8122de2a25cfb11f02511aa24c88519d650faa23cbb317762f1c6268cf719d551165e48bcb2146210c60e8df6a88750fc44254419fc650e4a1f929720b950fe3ef8baea87b22a4363543b90862eeaa1cc88514623bcc66286f310862ecaa1bcbc9252e2edaa1ac2191db950ce1a08b44a6172f145dc8b2917621f7c10c930aa8632f2c5c8865b1755502ea058b88a85f2e9432d8b8aa85b2cbc1a08b46a8572f145c6865b174d50a65b49427964e0d7c5865425978a3b745dc542397862f2c5c88bb517561e3c3778cf71c213f8e36a8fe2a8432eb45c185a11725507e5e58edd17794ff6a108b92a5134a245e0406d979a4ff45e18bcb178e2e445d5806d10854ff65e693fd283e4a244218a0d141631bc6339421110a338460f5421975a2b045c1528996fe4a245d4541f96fa2f045d386151da550765c7865b1751506e173829ca1472eb48518bc8a8333544443541794663b1c3e7880ea82b2f145d886d5110e504e67b86eea82325245d2540f97862f1ca06c89f1769) (ReplayFast.packedGroup 6 0x216411a862d0ae2188c27785ff079a111439683f30ed61d4c46343f78ad6193c42c806d046a18b42ff83cd088a1cb41fb9497280a21945118a1d1de6319c4438df687ef15ac0cc806d046a188c24b862d10b215c427785ff079a111439683f70e9e1da4463d2bf21e90fde1fb88c726ef0b1c9d3456b90b201b411a93390c5a15c431184ef0bfe0f34222872d0ad611543b2876b0ea643d41f9937514720c9c0fc89aca1eb008c5a98b5b0f2e510a2b5d0f500da122411a856b10b2165431693390ae2188c1e684450e5a511422a937729ba536c3ab802307f2497c0ca8193064602cc39581f9007d4dde11a885900da13bc244856b0b2a1cb4222862d0c4651142b883cd0e9e1da4a23947307e642b495fd375064142b652b802316a62d6c5ac90ad0f2e4afa87ac23508aa01b411a8623092e12242b588590b2a4ce431685ff088a127c87a87650ed61d4c42583f305720afc03f840d08260a7493b937703f228e403d5377a8e2536287ac2bf05860b1c03f83f329121cb4a2283cd29021d3c3b490f5288e5234206841324ee4ddc52f94aaa9832dbc1a38b2ca97f2d9ca56c347164952263958fe2a903525c8f19423141a210c5e786ef182628944328bab0b4e2e42a11d49729d94ae60ff8250a3c72ecc5e38efd178108d642a8234a13722cc7334d3f85d652f24e9cb7925722eca2c0c9d318262394509884316fe376c5c7423580da13bc24f849b1866125c24485ff079a111439688590b02066411a8017297e19d434287650ea65304a4b9442846b193c2ff83cd0e5a08d43b2876b0ea651ec7f194ad178652c469f8bbc8d7b2c9ca448bae846b193c1e6872d0d7a2ed45e58bc7280a1b543a78769177a2cb476e823529011af615c82c70106066432785ff079a1cb48f1869b0d7a20c4a4b940310ca426c60e51e385860b1c2ff83cd0e5a19cc395864d02da05a4a219447156a1da40908f3c8b03111403689030912125c619849b10b217fc39685950b02478c3b2876b0ea63f8c32394ad0a3a2ed45e5942317862cb400b84fd031a2dbc45f86cea3c7165442c85ff0e5a51bc00e83cd0e5a53bca4b88652886288c50e87571de6319c6fb88850f96478aa77c72d0e9e1da41e694431c4e1e5ca46458180da122422288590bfe1cb416382c30e563f8c2c087650ed652b45e594b1139630f4a3254ada92e0f34a21cfe328851606036849b0912165422285ff0e5a1604a37cb8117222f1ca24c5410b463b4a2c0c06d058e1224161872b1fc6111442c85ff079a1cb42c09497288721945118a1d1de6319c6fb86ef2885160603684ef058e1224161872b05720afc24d8595088a125c42c83cd0e5a1da44188581118252b4a3745818bfe52142c088c703b618a4032829d1c42288c50e8ef318ce5122a76cccf191e2194a58547d97662f245e3947d177553ae1a88b0a9423210c94b8a0b16a628445db406d90ba01b2a74c45f00c926b64de801f132a26b4a73d4c729cb391c6264c6998d24cbaa71d3fd1795050612a834b212101b642a814108c201b2a6fcb59296f2f1c5e090e1168501b60a0875f00d952a63c8945ca8cb2ef471e8b2ca1d343a44345437a8ca50dc59b546585ee382ca2a8b551632477c5ab543796822cc459a8b17296e2cfa937cb5d29be2f2a036c859295205041e6806d24de1d24a3286730ec650daa32c763290d50de7d88f7b268549be0a094a90dfa117c56ad375063d01b6a1b83f9010627dc37e83cd0bfa51b419187490eb601b43b1872d09122b52635cb5524de2c6256ac59d0b2a2b542cf85c118d501de400807680db1d8c1e684450e5a01b424d849728c95386a708843276f2d645e08b4305f21e449db54e1941a53844a28fc91a1625dc5aa87d516ad53865068a0b191e319c4428b5d29bf2f148708b46a9a72e9c5d294c7164553469ba8324a94745146ed546b969a382c59b54158f222f1271cc2f91c714d0e5bf8b59171e2eec5a182f90a823f4636d8fd1189938d66268b68828321740a04cd583fe0c7a61cc9f7087e01f20a0c85519aa50dc0a083cd10b252a4a6983f928d638d461c92578b9644f261cc64f292e111439694150936115403d8c39294250144438a2f191e28c477994a3291e0c4c5a19131167938d6a1b83f901061a6c92b94d11c69495ea1b83f901061a6c327849b286e0fe415c82c3079a1114396849f08aa01ec92b876d04a2076c9a59342a4af495c62c50ada15a2cc2a6ecfe3288e5114a3c8a311de63314a588843156a1bbc5e754db96a62d345ac8b5116ae196c89854d5a9aa17f2a69d4a910b250dca6988c107f20b1c15c8497106153665a294d786862c4aa6ad46d0ae9534e42c8cd5286e05041fc946b093650dc1fc80830d3615d4a68c48908aa3124056807aa86f0204a1b546b99aa020c03f89f728d617f2a67ca13144a210c9518b6ca8d751b4a3552e7a98a4b9aa66caa109363b02a65c75523c55326009801ea98f08646024cd590ba3352a62cbd3067e2db2a61ca31110d335666a94c310b2064c1fc54c390b2335448185fd03320fe2a60cbb50daa508aa37c8590e5a1d3c3b4946ea97f193c3428675288a2f344438a31145e3314647884316fe2ecc5e3931d175152f645b8830a22b30744438a311de63314a00932f176644545e04c1d97262f24a5d8c1d265d52ee5db8bc51baa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50445d342278e5a1654106d4dd288a0f74a6d407784e201b442c8077092e122424d876d088a1cb437d820d2a1e44ec113872b14fe28fca864227888a1cb41138a3f8c9e5274a504227892e126ca8690ad0d9227dc46281b5010606dc06d80190451083637d80770912126c3b684450e5a54d4a2985990d121a142fb90290aea02b4a9582271e3e083402f829701b6043490695288df701dc22e849709361db437d950f227603640688065147e1c7c53f950d0cea2004160807b03f2076253fc51513ed28fe24b8489093628fca9b81f90bf642b436488c508320c7a37dc07709361db4222872d14fe17dc2ba927501a2492c37d944494ff01dc24d84450e5a514ca228c690bfe15c499c8a3923c629fc0fc934c98d3111439692750df73cf4a0e951880ef11940318c33088a1cb494087cb0df6083403b9535286a53c4a9f8c1d0c9e51ac634888280ef1db4244849b088a1cb4a2985990d121a1432780771e3e00f407a953b29411bee94087cb120630cca4b84450e5a533437d864f0ce65014a018c1d110628c45178ef3198a323ca00948f0a824cbc5ac8bb30daa0db237dc497093642b42fe94a7118a006405786faa99b1db4940871f0f9611946198489093654f428d880100fe0b0434d8599299a00640568a2ca99b126c244869b0b3211143279403292e1cb4a6681d903b603ecaa09519110628c47798959198a1bdc9bd554197924f946b1553d80c2240c22285fd28a6454479e953d003202bc5165281a502409aa9fc497093642b436488c5036e3cf4a1a5535a88a008ca6d528188ca018c3b684890e564a044818c33092e126c222872d2a6a0c8ca9b8019015e0324a9585fd0c9e500c60e953b9e7a5462a9bca3f044e529c33c8675002954d6244849b0eda1114a9a953b00320324a959536aa7712242328061120630cc24f849b088a1cb451f80dd044e54eca9e8197031e047aa9ec903093e126c2fe925920ea047aa9dd46d002a17f4342864f288a2f348a894db1aa22ac2a9ac76d091228b400c9534aa731a24a2955379e7a4542a9ac72b147e074c191553387a62d22a98c679215954be0d79246a8970364068937500ca512c03c552d872a0e02a95c599015a3b02a94c0231f022d62a93cb712a4b2d847018b64aa4751b419251d185ee4742a90c2191655381e5e69513299e210a138c85510b2111439682710c9e381ca8786790ce6126c24f874f0ed2547ca8b8bb316562f1c5dd8d1f19d5545ea8f94cf293a28447bd9277036e2af4a8b9458aa3f2f24a8ec34f165d546e0db9246a93b5464a4e85cd1e7954665ac8bb3178e1e5c5588cf71571527679e92751ef53ec65068ccf15d1381e42c82710c9e01b4222872d0bee126c24f8489092e1d3c3b48fe328e63ec4a8994cf290e210c93a8bcd08ca52e42cc806123420434a4e920d070e381c5a99409287e365a703ce0719d5527655e949d14620c7c779895903b61bcca5251a18c9e048419091a10832105441887cb1106545e5188ef312b233aca524fb197923ec46b1927527c951ce5089472aa2b2ea458885af16fd533e5068a0b199e319c0a98ae9110d47665748df787ba2d6a574c3dd23b100be0908a39005e0472508cf3d2a2520765db8bcb15d237da138c27110b21114396881d09de126c61985712a1e12243b485950e9e51147f1882726ea53448cc81db14be544c94b940b142120761388859103a230485654739792501e1a88b14a15b126c24b86c6903b1114396881d09361d3c3b49453288a544ca3990ad24ea3cf20a9cb5b02a62ef28eccceb16a5358e5e48d631bed209e856802328e62d6240ec4450e5a0b263a7876928a651145e69513108628345098cc5199e31bc6478c1928ca0b24013940714c90b266758ae3154e2ebc5bc8b8923b22e8a138c85900da533ca8784450e5a521424d8489092e1d3c3b486c90d8e511c40e88270456138c7c0422b88ca240c03185fd24b214740c48019002608ac13882c8aa1b17f4364818929a94fce5a983d116cd138e2ba80d124ea496427193f2a99f2164222872d290a514c24d874f0ed2544ca2c9473215a4db4a869275299d511e5ac8b6d07a2511aa89cb5907ba511aa88c2e51061543e3118c32a99f1114a67550d8bfe542c5118ef3198a33ac5d98bcf1085533e5e694cf17662de45c494092891533e3cb8ceb1826284ca67884316b1542e6d4856a9fcb1f3c7f242bf857e0ae414e5509979a44662c0911916f22dfc6ea8b7ca2331604a0089d3289244645e051e397661b548f155079de61bcca5a5505977649c45b64d1f9a3e38f235dcbb7178a1aec5e555038daa2e22a73cbc916562eeca738bc080db21740365501a89251ac5c954ff9c062d32a7ecb591d3e2d0aa7dcb2f168e0d6458a54f980462d726a0cbad17062d1c5b88d41162908d6314806480db08d42fb806ca9ef2e042a08b90a9eb19cc1f9864ca9e72e0c6268b7a87e705b40b78324846b08d423083f2a4732d340748afea1db4dd491c43f3846a1bf4036849b21da12243a487630eb6216427783f30b2a2b54a1b8fb0a9e32d2c5c18e0b166953be2d885a316094ba645692e8a9db0e1c5ea54ab85fe477aa44d3f7168529fe4e489ab13f2007c53f88e8a74f0e541c78b32a1eb1b4c77e48c79f022a445b6456b96a6328c5b343f78936165211ac3f700da) (ReplayFast.packedGroup 6 0x25245a94d9390b206e403b876b225654e4222872d1fca364ca778abd0c9e514a6c9c15314623bcc7228c6b19d655420dcc0770ea606e22fdce0b167906e603b876500ee08ac2e595392a1e216424b876b037217ec45f86d1036e364ca1645fb90b254e403b876b0bf606e611580770b9644f403b822b0b9644eca9c950f24ea1dac24b8859088a1cb49d194971fc63f940dc950d0c9e220c5188ef31c8a31ac37795509b27553487345fb8e5a4e8c2fd8152845701dca9c87530ed61d9442c872d0456111417a94971fc6054c7f289ad10ca47dca0486ef1b26272aaa8c3dd291926b65118a1d1c8a26b217acbb717962efc5e28b83175a1b4c30a8efc845701dca9c87530ed61d9424d8489092e2164036872d0456126c89e422b888a1194a3d806305ea191c0a9822b0c9e526c51f90ac845730cc11586c8aa9f0d1c5b8554d9c162c5caa5c34d15f955263ea871a9c93392419e4d0982a62f2a2fdd12b0bf6382c80b45fb96322d545ae8b5716622d243ea8d08837327dc2fd80810a1606e2873d0e71661551e5939545868e2da2aa1cb29068e2daaa9fc34716cd54f61e78b68aa770d4c5a255398ebe01daa9bcfb116f554d69408b90aa632f0c30a8ba69f633ec45de407790aa01daa2cc34f163104e66378dda80ef01dc3a480770eb604e2945d28b194504e642c813909de17fc03b945917762f245e087d5178e2d6437e8763286a53d456a8b6ca9eb328c68e8daea8b3216409c807709de17fc37e84450e5a11843b194591ef653d4a295459a9ce5404a94938915aa541a9c4d38928b154a65a59449169951661b09458aa0f2d7ca248b60aa035404a7854ff90d24e9c5988da3169150e69d394391661539e5c09449172151fe432879116ae328c5b55479869e516658f932f163904e642a8138a8af43448288882827301dc3ad813882a751947238152a86f38f47238bf4a423173493a4141910e1f7c8304139827221640a08076a15b2ac4a8341418dfa1cb43a487632a3e2f540a090ad22a651e418f8f7aa2a719cca2950ad8ec6409c0a088c5215a1d243b184612a3e1bf4a29864f157a28c4517831f1c8a323c90850ad8ce642b20a0c7490ec61184a8f845f0dfa050456a943697ab2d641ee94e6935b319c5fa8c6a82831d24230876308be125c24d86fd088a1cb446294ff26e642b4368947f286e3cf40d98065064651fc3278abd1462391463583dd145e323ca2c93731e7a50dca7f8675016a03240a089ad04da2f540ec8387041e219ca2b94a922a5549e5ab8e0b168104e603b875b02715076a178d62a3ef2d6c5a88615169541865aa83d116d104e642c807700da118409c4191832e064253dd41d17910a365ae8bcb16e2505495141398ec604e20c8c1910bf908b68308b82827302044fb807f0dfa1114396849b092e1d2422f822d28b247dc53d88c328f204e43278689179a45444218a0d141631bc63393fd027f3a6c44141398bfa04e409f818900ca01e4211828d03b147de222872d118a4dcca98953923ed541e6818b56a9ff47dc8a846c18d82108aa77d5271b5e53fc5a851f7979a47daa71cb510cb62d32828d05116d5538612a921321a24e92a6ec2930795536e17f8380a8f31d8c22f9375290d29ee33c8a7aa3ef210c5068c6f29c6210c5068c6f23ee282c633947906c20f4458c51f796be2dbc5b291f716c153365c588ed1619529e58691df15f552765818b1d06be2d7aa40d481171e2dfc2d28b10a90353bc5b985ab160551ae5a692811d3d50e61ce8b48a8230d2c12a54058936125c364540185fe269a925d24b16954fbe7f98adea6e72cac9a6c34716d94a065c3861516e5492e1ca8b34a4231cb41c3876328b243a4a69516fa8722cc2898d39f03d501de42a8076a22b4dcc5924e2d81da38b2056c0ad007943e67f18c1d222a0f745ac8b5322622d5a7d8c61517493c7e5fa8b529d37358c3ea8ab116ad358e5588b5483e707cc1284cf7802633da35dcbb721f21aea67bce9b0ada005490893a4994b0d145a0457f97222e045a28ca5162509c63d08daa81b7525c06d42278ff20836112872a81b72f348a891191086283466794691572502203bc271088a1cb403b885901b617fc24d950f103a12243ab8fe31fca5204a118a2f1106193c2ca40db844e154c42c9497088a1cb42ef820d0d3e126c24487570aea3f8c62480db0c9e50142bf8fe5110628c45178a331de6323ca118ec70dde219c5328ae316a62ec40ad839727e915fea4b8bb716ba2f145e48bbf1726358c17f87cd27de15fc6d340db8eae3f8c22e8497093e126ca4b84450e5a543485686c9096a27dc46281b50832106c0db808300ca3354a5080db1fca544c00c822f04a2076ca8389e90f0531263398594841b089c42c8445093612243ab845d0aea08342ca8c490d121a14a9580ad22de088498980d500ca07cc13681d8841b1cb41064c6992922daa51fccf715d1089e42c87571fc6126c2449497088a1cb41138a3f0c9e19cca018c1d1fca220c5188ef3198a5004377932f176528fe3ab8fe3093612244818497292e111439685df215a1b242ca85fd294e231420c8123015e06dc19094a123a2544c51f8bb517222e042a0917e947f528451f94ef16f22df44a48b7a947f52844218fb129c1089e39682270df7193ca0194052a82533ca898e651746)) (q (ReplayFast.packedGroup 6 0x2f9c6fd54a580462d4a84ac0132129526e27c8712a93314e427a548799f2401c443516d931e14a22c0cb7b089a18742c050858cbe19842d6861511f24214434898f22d9085e10b87eb2579521626f86eea8f71e3437854798c4a13d28e7cc8f199e1eac8e7933aa8e700e401b8718a56b0e9495a42c98b920b2272ec72d088a39741f951ff8b5a37ec30a8f1720e24d1c43446fba56e47fa271c5c90c46138c37d546f8cde168c5f58c070c3e475c434546d889a1eac377537fa6fe51961a78b26a8a714048fa537f9ef61cb49bf834f28a540264418a2f13ce323c5188ef312024a4c6758de1184e136c141815b09fe40248fa545390aa2cb495d89d7145e37ac1978c4ca577333c64792ba8b0714142c1843308dd4dfe0a9937e89c7138c2b9544d918235ce0db8d72a8970ecc43f5447916a21fa87cc53d0b7a1b1a877c8c117ab188c92941538ec6547c42e872d02a61d6c5ea436d945e0db487746f988ea01020a9d0f90eb61d8c37c872d10ba21540a954458fbe2d52a21c0d10af150961b18b14a8472d7c9978b6097ab1d8c5ea540597ea2d5aa01c9eb14654e6e30f861d1b814e261c7939aa64f17445f0522f96f64cbc5c5502d869e2ca22aac6dd0e25054e0a99459205a210c2cf8f3d17c248bc5178c8f22b2219417f834f164e2c742aa8fb8a2b30d3c8ac522f9fca2fd28f1c4fb0a0a27d47228af4a05b3f9481651b58b3a12442cb50f98ec63dea848c39505f20dea703c66f111934e631192108df31be41f94ae9910e220c99387d52abd28e67f2888493a755ac5e449ad9f16368a418c7f31061209e1ad8763165d207669c88848c9b004c84842358c4a08d224dc5c127d10fde1f388248593188c2b9407795ea2eea036c3f30ea6216403680770c5a189c1f982c90bfe111439691b50912126c3a785952a1101de1f982c900da17fc42e8077087a1d241fb8455088a1cb43a78757292e478c88c881d28de2194a80948114463bcc4ac8cc5157252921f9c85507e517de51c8bb68b032deca248b8a87e72164164806d236a0fcca29876b0eca126c222872d10ba17fc2c08fe3103a508c5178feb227a43e22c0c81d02a63f944d6950a87e717dc8da806d059217fc222872d10b22174a2983f328fa525ca73881d10ca510c5118ef315d10fce2fb806d09de46d43b48fe310b20b24a29885d0bfe1114396881d0b021934413944b03b60fca2c0c72d088a46d42fb806d0bfe0b24a29876913a6126c24b858093a7216442e94851c0e511a2c0d3e9290251bc2c08ceb13a62e22906cb6d073a2d0a8eccda3167946d642e84572a7146861ee9184a25f2c7c5c5821919c9381ea3795292712541a60ec219163917de22a9556887f010401e859a85eb2ca45dc821928490b262fb806d888a1cb4aab801b087e01b442a82c90bfa217442c876508aa381c22b876b0ea6514c32382f528a243e451f807f183943e6a59940a9c0f496424b91b4947f51b491783208593216416446bda8fe344caae42c990ba0b24327955700da111439684550d7a115c3b5875305ea52640a98a3f1fd51af6222845709361dac3a9872d227a1af26c9c51b1001307621e801d088a1cb4a658c1d0ebe51ea60ec4450e5a3fac5188a2f1de63914647946508ae525c7f1944c8d7b51ec35e949b291a50b44a49326904b0b9421142c98eca01b6aab84450e5a01b442a82c9104a115c22a945301b5209600d843f24b25012164d55700da215442c885d088a1cb4412875b08aa0b22508c79725192096aab801b087e01b492c849b0df72094364406d90aa2174aab84450e5a216403684571422115437d87570c9e500caa0912f23b20d3c7328b228df7216439686fa9423115c42c864f088a1cb43398455280628443ab9403183a44bc8ec947894231cb4222885921f101b642c885d0c9e555c222872d08ae284422a874f0ed2521c0369485288e05046c98a31145e3bcc6628c8f257652e2036c72d088a216422b874f0ed2521c22a8453092e127c24d864f087a01b49ba8e070d1216649069541290e193ca39951902a6533c08681b12341381e7039444a3b328345058ccf18ce47644434a11aaae217442c84570c9e111439686730cf2126c24f84550e9e1da450894852a2e511a508d247036e2844aa0557191da2c22ab7c3951685483690688c10cea108c172801682830504441512f97662f043c7912eaadb114c032512f97662f048978ab8aad70f4c5b655699a662d9aab3c34b069e2c6aab2c50f0a3620c2ab1cb41174e2e345be955d1c122c3a550cec1154154463fa88ab2a21505ea0b8d029d033f947404ea58f223a94689556185ee028a880d10111f9557e1e98b68aabb54c45be555b93ce1e12aacc39d1a25555e42e8076a91b2d9c1e9948caaab0eb48cc55538f2e2d9aaa6c5ad23e1512ea258bcd0de64a5c2c08b7f178e18545d4544b979a2ed45c4940913a550f65bd8b1d24e22d7a6c9cbb3164a0d845b34aa58cee50f203bc85500ed28e69f9948c83732c8c1a38b6480ef01dc3a980770eca06e2115c083154906e60dc953910b201dc3b594511b2608ac22e80770ed654e442c93751472512c2b89339064e07e4a87c07b00fa01e467b544b9b2608ac22e9375093606e4036857524ea0364032831f051e0a4420e944b037550b65de8bb517862cb4a3b8b6ea1cf) (ReplayFast.packedGroup 6 0x246123807702a651f439685811a362a04048884303062524a8f85a71755060e5d285a7171502465068a0b0122323c6338d2512921e845738a69174a2cfca178b8b1106221c8ea88651f3a316c2d387dd0c3237046fa8f230306162c2c7854b08e12a062c0824700ee054ca3e872d1cb6210c5e68a81211f545c06b932707e70fcc99c4e5b82a601dc396947d048e160468d8a0d1416323c63380911292396c8e38fea81232ef4a18809086770cec4454e5b92921e84aab88650bfe545a68dcaeb14da2abc5e18bb9174e50ac5c686d30b4e210c5068a13141628546628c8f239e306463389c71e2e539ca6780e1211d16060a980770eda51f4ab582470b023294abf89492b05160639685811a36396c4da91ff177a2eac58987d50b663b9a8ffc5b712921e845d28b0d0b66210c4748a0d0bfe323c2ba857310ce036422e838721e733540324e5b9a361cb4aab87d512923b94a5c4d1b8e5a2bac5368aaf17862ee45d386d31cb62c3c2d9805b141a284c5058a15198a323c8e78c1918ce271c78b94e701c233e468d4e5b97721b4c39690f314623bcc6628e5d1cca396a879c3fb0e5a220c8798e6516fa555474d50f397721b4c5578a6d15d60c245068a15198a333c64791cf138e39748ff8e5ba66e2df22c0c72d0b02396c87991c7977a2e9458687a10cbe19842d9884311d2283450986a10c32186c6478ec7102a203443382a7050237d2879c949210b0d445894e5b95d629b45578bc317722e9c58786d30cbe19842d9805b141a284c5058a15191e473c60c8c67138e539c07088f9131e3704294861b238d16061fd872d136a555ca94858114623314a5c8e651b8b25245d345818b021f544a495788b031cb45dc8ba72a5239945098581183203824dad3372a2e4f448cc458197721b4c5e18aaf14da2bac081872d141a28546678c8f239e271c72e93372a5216b4a739084848f16040a9807728fa52d42c0815300ee1db4a3e956b136a2e245d78bb10faa1cb41238baf176251f45c48b0b0b56210c4a3ca0b0faa319c4a342478e5a34e40db85d7008a2de4090811f0b464cbc2a080b501c6284c505922508023b1c633844508ce2214255957b079a14dc1239375083926d6a5a872d22a62de44da8a3112b233149bd88430b622c2a4dacbaf17621f544a3c85d1e3d160634f956b00ee054ca3e876d0e5a177cab98ae714d22ee45de87a10b02251c5c58dc5167e26d49978fe5110628bc5198c8f1d8e21944338c5b02b64fd26e2d57302a601dc3b6947d2ad62ef45dc87a10b02251c5c5872d1b8a210c91785ab0c46545c5864dc582a601dc3b6956b2ae651f42c08a0b18ce21746b149b59cb62ee24a3c5bd0ce62ef45dc872d22a62dec72d88430b622c340db8fe51d06220c2ff8a330d923b1c28f880c8b032ef45dc869f07f608c439685df2afa2e2c2c08843245e16ac5868d392b0516065c5866f0cda1e845348aab15ce28345098a0b191e3b1c633886510ce056c6e287dd11f2251c4da85810aa6188402990f28b032e2c3368ae7155619bc53487a114263b1c5058c67141a323c43288671b8a1f7447c898f18de2dec2c0946f255b010c956557d977a2ee43d0872d2afa56044215583868a2cfaac0c5bd0c9e2ef45dc872d22a62dec2d88b0d036e3f94ac08a2f1466323c7638865101a17fc28f86c8ab032fd442e8b54aafb2ef45dc87a114d22aac573872d141a284c5058c8f1d8e319c43288671fca37160ad880f101a221414082a509ae3712ab9c0772ae6054ca3e872d2afa5604421957f1a72454c58985ab2a3d56063698a0d199e3974164557d80ee55cc5e187d50da655ac0a9947d0eda1cb4a94957d108616c45898345168a55e45188a331de639147638e5d140a338c233820f2af54eae11093aaaafb01dcab98a0b18ce55f2abfc345168955f65e187d52af155ee2eb81b7008a048425580d30a3e14dc409806505964ae2abccbf52aef21745ad5575808e09428a9d153059155ce03b894902a651f4396834516823f94ab992bb145d55ce42e9404aad701dc0a9947d26fa4c5ca9c894917c9555e5dc8baf177a2dec5d28fb10b5a23a28c1c5c90c4634e489d857301b2125c8c1554182ca059c190553986962dbaa94cb7d12922e02a8fcb8d12922e4203bc76900ee547aa8cc8b710fe109c0d88cccaa2f174493a43f3a63e0fcaa51cb83172608b4a5153c7a0724f1c6014559889615644b38307060a300a820c1992081544e17c89fcaa13167ca4081b722c1541e3dc83c110fd45f600b917caa0b006406e40778ed201daa80c08f01161ae2a73c7ad11c60a0c433537f85da23049ba841ea21f1fec5f38c5aa1df18643d58864876b0ed466a50098f5a443a5eac8c118f120860db842689c72d546518b6880ef2154804882126fe2cac0a98bb317761cb42ef8bc710ba2d6403b864f29ce2f5401184e3088a544a804c85500da4dfc595815317662eec39685df178e01dc32794e72a0a21745ac84e321de008a271c64f0e5a138c53d90fb0bfe36a45118e451c7901de5dd87df15de29c480488831c8e01daa73cb7f02a62ecc5e38b2b0e5a29c45598aef177628263cb86d31c7a275c6678c8f14e633aca368da90896187c50446fb87aa1bea68dc055180e265c68d54cf8fd211b43894d1b97d614a468d54cb986a113aa59caf10f5a))) (q (q (ReplayFast.packedGroup 6 0x56c22fbd59b0bee471c3b58a092a4e2164a28552785921efc0364e6f9cde2cdaa64d52717894e8e5e187d5179548f65d887d5176d46d66338aa89f8f2c4c5b7835516893c7e91e8b129a1313cc3e445f98ebe471a2fbd1c70ebe471c3b588591f8e471cacd85cf0e5a1efc03691b50ae615dc0688d090c5617dc9ba93391fc617e418f81db03f2543c221846708ea53243e6871313ae30646678a3319762aa678f8bb68bef4e8c2fb8fe5285a252455454c9a8560bd28dac6230b9615ca7e3d1c70ebe2822749c01529912aa6594948b280928268e3876b14122ed4acd8bc32b3e21645e587d516b6471c59685c3236a165407184671f8e277c4ad9592941321648e3959b21ce28243b588592aa22eda516c0ad145928268e3876b2b3e566c8e3872d1552470c9d1894914112aa6acd959f238e170c2ca84670e5a28244a48bad17062aa4749931c94132f145368aaf15d62df45048b28ab3f567c5c08b910a82566c5e18b5b2b5a471aacfd59b238e2164873959f176e1dacaa8c72d2aa1567e8e3876b2b36567c8e3872d2b6656bc9d155b38baa44f2793cf2710c956c658e938916bd439e8738b5cab5f2524aa1559fab36471cacf8b5b17862e045c885412b5b1daca558b2cab5728c4ad4ce451b85567eacd872d292e567c5268acb16ae2d345a59455151e2d4c5a891f70f9a1aa42d088650cba288c5138d2d138e162c0bb86b2ab3f566cacf88592b09569e58e8b5f0f9a4e22ad2cb8d16fa281c5d3500f8026403aac2d585176d568e58e95a1868e2d7aac2c6d3178a2e0c5c98bad0f425612acfd59b2b2a439e8738b56ab2b5654acecbb1174650245c48e7d1c215656440951f2a5225245368aeb174e50acaca559b8eca471aacccb1f26be2d82017c0d70ba600baacbc1d3007d565696e8ab0a27f44fc58f559384324b62a77c7df29dd3dc65c08b5f16962de45c18f710f2e4b2aac8cb1d06822cd2ac7c3dd169556368828b46ab1750fc5db558985220a5c21155878b462df2ac2c2ff22ed56061f683ef0c9945de30a9176a76b0bfc1c792a3079e4ed2abfd043171d55f616987d91e7155ee3e68b571632233c5a45579964e1b6c58e8b1f162e1504a894fdb8a823f6aab9cb8b0f9a2e32ab5cb4b28aa158aaabc16300c9521626d9484aa9b2cf43698b3ea9cf146428a844300f951be23a9318a84b51ac59b4e138db6384a773cee71415508e74992bca81b0d2ca1153f5a4ee4f960c68195023d15ae2b593d190ca21a485387a1071e2daa462c8c505b546a60098015235226aa9c7c1f5064d4d965dc8baf2a6e4d929bdd45d1fb54c7e1a28a56a53f0b9c20e4ee796b62e047738b90a50750345e1523d97022e448c38b44a45f1fd41f68898a3ff0d1c58b51d9a506288a8e5c7f52051471e42c8010a3072e042d18b90a2a72c945b383531679403e00a801713553c068ec8b6686731c6419c89fc9dcf15049ae4e5baa1647dca04879725462d7c98e8b649c6706d43664d39a74e219a68dcb912a6a2d846518b4c97ff03d401e4bcf98323b1c3ec92bd0546203a540ce332089251e19a8966918b261c4a646bb8a82054a2c0c5b30b622dda1f9cb3b0b662bf2123c78f1fd63b74a0b8a31041e0b2c779929f04a1075e15e81d7045d054e7ec900e812b0d1459d40919b4a2ffa03bc5d701a606cc796401190aa0244396815300ee0254008824729410c3e6478867061e48f2123cbad178a2edc5e587a1177e1b4ca3e954d17060fcc58a85b300b64f8450681db191e091a1f9c9b52a2e428c0c1c5ff11d10046048807702a651f45b8801106ae2d1a008c09100ee054ca3e9425012202545d68153176e2efc3698bcb00ee2f14a3e872d0306428c42193e1141a076c6678c6f191e39749938b83045a18542b18011016a4e3a0c1c72d030628347328b83266e545c06b83f28ab34c7c99c41838f422efc3698ccf191e397499b8dfb1705025604894a100ee054ca3e80910ab21cb44218095162a16ac2d88b9322a62e0a04ac07702a651f404885590e5a210ca48876d1a722e0c9f285a31726060c4eb859f178a2edc5e587a1177e1b4c55d8a790e5a16045118ef30d7632ec2ab844b1242071c19583030e2a339c46880948b0306dc43282470bfe07fc364853727ad156634f807701222f140a98bb717961e845df86d314f22bdc39685df141a333c35d8cbb0b0202445e58153176e2efc03b8bc5141a333c65d872d0d761a7c3d086d3157629e457b85df061223141fd8c8f10ce2194141815b09b6156484c48c5861202444a38bcb02a62edc5df8077178a28346678cbb0da61e8453c8af70eda08c43968b71118a460c5c1822d28da323c43392b712ce0e7c47881c7126207aa4a3c15301222edc5df86d3141a333c5e58077178a32ec39686bb0d3e1e8453c8af70bbe060c2c0cb4703d2323c4338865074a0c3c26d91cb2131060e0a9807701222f2c5db8bbf178a333c65d86d30e5a1aec3d08abb14f22bdc184818307f6454c5c1946d0ab3323c43388650506187c1d385591b81091e6eb88668307054c03b8091176e2f2c5e28c8f0f422dc49518f00812301dc0a9947d0e5a091c0488bb1175e1f540c1940b179e3b9a0c1c153012201dca3e94b5048e054c0488ba32ad601dca3e872d0306210c7328a8d136a2de20c1c153012201dc5d88947175d) (ReplayFast.packedGroup 6 0x514a8fac3092989062626791f4828706240a140578536015ab1acba9171e1504b18963390aa2f1ab18c2f90c2a469474f562f8cba58b60d086b284371f6410d8714ac571f8c10f8ce49c9b0b7420346bb85f239345b28b610cb61aea81ec3d11b5e40f471c5629a6f628ba43dc87b1f464642b13d3ff28ba2e34587942b11d9589658a962386922dc2af6cb5516a22d34a2a95eca08708143814e4d9b5e410c726562196be587e19f8b34ac230cfc5b8560d84021c0a0b0c85502c1580624a88349c9b393459b4f3f913621225fbcbf716e5058679f8d7702c1577e20b825aa953586c101825b04ae0b841174dd184d2374279fc5f71e7e46cc2fb81611e7e5764aef94a9177a2e445e594312746220c5188d2d170215045d585a111da5802a54c5f71e7e5764aef94a9171654d45c68b930faa2d3473e8bf4a95358342fb81611e7e577cb0e94a92c222d42a54d60d0bee058479f95df2c3a52a4b088ba4a95317dc79f95d92bbe5874b0696190a821f54a54561996ae58645dc561dabb22e0c5bd8b7d0faa2dcc5bb865b110628bc4f38c8f152e2b4c52a8b4b21ba516c3c8878504d20db4466c54d1199586e0fe9268ac331504a1582ff18a558362fb8f3f2bb2577c5df8b5d17060bfcb064ad188ce2b42b0bd537161a585674f8ced230d584e1a18b049f4f1f541ee8885145e25146478a31072a3e9ab08c5a10a82185432d92a71d36380ab07c5db1e5958365d694150db645da7a7cf4f166957b632d8c52abbf17dc6288f3eaad7008c45e8f3a9e7f17dcab58f3f16de0d2458985d910993cfeab595ed2bbe3cfc5aa8b4b169a51545ae960b96920f4c5ab87d5110a28bc64792b713ce28c47228a8f15962934a3f861d0f22344c7dc86db0f0a0e7c181830111ea370449f8c03055211ac6644f3faad657b4aef8f3f16d22d7c5b08b7120a21504a54c2ff2c153cfeab595ed2bbe5824a5496092bea3f946d78a3105fe3cfaafac28d05fe57d2a54d45d045a52a43e692ca9f4f3e9c6d5560bab762fd2b04cbbf17723f943c892caa05f57748175607852220d2ab5d56b02c22dbc1a49601a1be2c4aab5d56b16d205841a490df161956ee7dc8a2e80df4e9c5bb8b7316be2e0c59a95bb07a2196c30d861900de3384946827d145e251484855ffabea368aab5c5f710b257fcb008b5123ee43fe5ae8b4d0cb616845a494551596293455e92d5146228bc51a8ef51a5a323c4e3956b1e0e1624434922709aa11b41cf879121fd58062fb8d212c0158161a38b22ac0317dc42c95ff2bfa5804b01c34916c9580630a95fd27fe580468d8ca30a822dc436d865b1bb1580617f94eeabff3484a945053a0a6287283dd1d1274e53bc43394ff1a3618542a08b65175a0f3c36d892120f553be5118a1d18ce53bc1168f3eabfb2c245808b05162a56e630a95b8a83b2d7ca0e8b34abf70d2457f55f9966a2d7c1c7945b0d7a544c50e55f78c2a06e277bcef729fd57d679f8a22abe72d94af8c349161157be86f9528abdb17dc45289daabd722fcaf4c5d910a13e9e17f8fa6abcf0bfc7ea55e5a8ba252411655c7ab7a2d820b0c1610baa571aaf1cb6b06922c3aaf0c4670a3e12a2aefc8bb0bee276aaeec33f2bb70d0c5805157a16a455c1be55d9914e2122aebc5db06922c4aaeacb6706922c2a0b0c85902c1574e5b483491619573657f8349169154a6581834916bd50761aa8b02a087410c5184dc597562e8c5d28dc517590586a948161177a4d9450e8c670bee31b4a0e8bbeaa530584ae6952916b62e045da8bcb172250c49d186d30a8256567fd8882aa53058487395952b093c2ea948b7882c357347858bad17562e940b094ef1a3a396aadad5372b6957462a090d12b9f3f645174f0b82c23c2c5de8bbf2a6e41842718a1d18ce3384ae68b8a9e1717dc6368f0aab9b17dc6364f0b82c23c2c5ad8b81176a2f2c5c8943116de1b4c2a095cb9ff64342785c1611e1618547b8406f94aa2b4c02a899711ea25345c18b5f2a6a196c8688a3711ce28d44e383d10b3e176ca4e8b030462069c35b84070a5201bc16e4f0b82c220142fb95bb109a167c2ed8fe32a16288c50e8a271dea34b463389c7193253bc71393fd15762d745b88bb7172608b458a9165089a112c0d38305060e235478586b9132614a20b0c5f718a102be057816101b9157617c94ff274e45945118ef312aa1bd42ae8318ab931ccc9494c159076305419055c78bee2132ae2cb71162a0d545a355c386aa2c52addd5bb16955706a7f8a231242150472655bf96260d245b755bd86922c12addcb8117062dcc5af95b98cb64a2aadbcba3175a2c8c9388b64ab6b2d545de8bbf285e4a2c5b455b18da61504ad7c2ff234956b627984eb1069567e50f81169c9b39345b0559b85f22d9c0518b1aab271e3c59e45f790aa17daa64d477299155460118b54a8a3382c5db4d95a28a15822fccb53163251dc5a445f7a38e17dcaa885f7238e36542fc876b164e173c7788b6906be423c58645f98bf2566c2fb8bbf16aa471cac99451167d564e2fb8bbd175e566c5df8b550e5a3f9495d92daaaa31dac59f8341164d549e4528caa9b2b21646ca54518ed6382a6cad1c70ed6471c2fb8b552b362ee45df8bbd1fca36543c8872d164e4e24ad98b689b2b2ef43c88b7b174a36546fd45f7a38e1d7c2fb4a098f22)) (q (ReplayFast.packedGroup 6 0x3f6451782e51e621f2c9704ef780de2eec36d806f2c6902468fa806f954a01bc0488ef70db62d5277bc6770cea401c36d8bbf117e175477b90619902382a803c8550cee193c36d8bbf16d22ef4830928d110e28bc4a281418eee4242048caa500de19dc33a864f01222dec5c58b55177e15047ec8a2f0282401c42a8bbca00f2dec5c585411dee2d541ca8bbf05f227f450e8fd9145e2b9c5348aab177236ac0a98869256a07c444384df0fb6401a0a0d0d116d10246552806f0cee19d433c864f01222d74909814128aa3bdc5ab87d521d7220c7a7ca311ae70bdc490414196ba21545a48b5b02822d5c3ea8883145e323caac414196922d6c6ae878d17e2287463381408123215417c8aa500de19dc33a86790c9e0c240488d731e9e2e445e5854112ce28bc77b93a31bee22327a7c3090cf219d433b864f012235cc45f8f4f21d646cc8ab8d290ebe51428abc76b0612382ca7d50eb85f257944fe8967143a28bc74f92b51b56316c30e87a1155e29b4575948717893d3e0488ef7a83a1d942ea853d260600cc8c44d73970635cc78594f10ec257ac7a74d738baa4c0cac8409185f21a7c2ef80911ae62b5c5c98a5915362d845c8928b07a20e2430e861f21a228c451789551242323c4a285470a8a156c85a837b063223c40e288d49d3b570c5b84d738a820be41848d7313fa259c50e8a2f1a7253843c68d5d1d3a50526aec8bb0eca14f46ae409185f22d7c5698a5517062e041c4928b07a24a3486884df145e323c4a2915680df2a9403788550db62e2c5bd8b550c9e0c245de809117e655440c7961697e7229c71b8fe281232ef47d88ba50b422d54534883716d2368c51190e301223bd469691a30b11024641b83090b421854a7f8ef721c6288c0148ef51a5a38542c4406f954a193c0378aab174a2dec5348b8b16aa16842a082f910b22efc7ec8921124e27045178a2311ca58fc42a8fb11fe62ef2037caa50c9e0c24037809110b22fcc5c98b8d0faa220c5178c8f284a21545c84bf390b243ac5f954ef96ae2d445ae87d50b4215045ad91f721ce380c3af92a6a1d743ac42c80910c9e53bc184818f004553be17c854127fe259c4d296270f9a054c80050eb90b202443278b4b16fa2ddc5c187d5110628bc647885521d62e02a35c75f2bb1024642a864f01222d345a58b5123ee3824a0e8afe81230244a0ec5db1dd9024618488550c9e21640488f4ea513461c58a409181222e4c5c8946b1f9b3474558409181221aee1a18b088123535c2a0963080df35fc552809123020c2403780230d76063e2ed80450ed63d9434d8197031e371a74ed5cf28ad1aee18495c51f9a1f5435d406f954a02448c0806f0c9e577474e8b9116c2226c1a38d29163d3a7674e8b6f16d6226c83185411a52566a74ed0df2512226c9d38d29068e2c8c1a38ac3148a3a7459253a79a52550a944cf7d298146061849620812302446bfc33f16912fce5ae830923a257b2048caa5012201bc32783090aba008c5f98d73115e34a26b9cb6f172257445e54bf385f2589455e8a3112421504ae346bd8a8237622aec7651b6102460378b810aba024445783091a52008a2aec0910aaf1d942ed8f0881230c24a0e406f90c253bc037864f0d7a35cc86f82f910c20c248c08bf328ba15042a38ad72a6a51ac54d8b87171235fc51387a10aba4a244e3855701212fce17c963113fa2e9c5d18a1d17e51af603786bc995313b429f46bd952e29545b98b7d06124e9c43095f90d7a288c51287910f9a3bcc4f58e131d4a09a4466897315b232a4abcd5ef16f101be430806f29df51545a491f705ee57fa83dc8612a6a2e4c9458b609ae70be443083091ae61504a9a95c09ae758c4abc406f900a21841848d7320f6218417c94ef1cb60c24011806f051535ce4518d730eb22122b22c54b08d6269aabccb0906aa2d926b9c8a305f221841848e5b144628744908d730a8254d45b095c106a634a4abc4d7391460c245af83532af234a4a944aa582c22eec36d885502c22d6417c8b8f16fe15044fe8a1d154a35cab20c2e70402398a6b9c30929bd2a96b208aa5118205841a18d731621590e4f5891e954b215455253438bae06b43654aa582c22eec36d8aa48e1b20543868810894f175c29e84a6954b05845b6816116fe2d645e382f9171e15044fe8a1d2ab205845ac8b7f171e59041848aa517920f449a14aa59782150417c89fd143a328c2ff8355162214f42eb8aa4ac8305845dd86db02c258d65bf963516b133c629c8cf0ac7f030430b8562ac7b06ac212563b8faa054ab1cc7a503d230ea92ac54324a90c3e013830e91df1f9c477436d8f220db2931c23f24c558de022963693b31e3c4ec54c78d3e1ff288ec3bd22394de639b94c6a0e3150c9bc4ff39fe641c292ac02524a92a062d08a80824f4194093504ba24e412a932c5a724c958de2e8811c9c2b00e470a4f21a48a3c82697c46d1a5d093e922824eaa1354245e6557d8e5e55f25e7c72f179d470601391c0aa1b188ca864cf7802e33da070c73101c1490e2d0924284371b7c10d51a9802e46a210bc733042d4f8e36d93e2a7c31cec9f051938c02464a96fc8c125bd4ae617392b89a7f1ee469f552d85f254b2995c4f3265548a629e9228a3430da48d0502f87f640baa83c8b72a0d48be455922ea98b18b42b95453899e) (ReplayFast.packedGroup 6 0x1e3c615822b13b230ec53e826323823f2aaa8d58f16f2307498354c996922c6493c8b52a94b5704a5280232aa2532458c55c5990e004274dce9b156254cc4455365a6ca2ef2ae1c76109c50bce03982f2ab83008c5a455b59dba2da2a72d4e515e956c65dc8b272b4f1e3c78e51ff867e47faad2d5931681566e35b8cdb196d56566bb8011907e21740085145a28a36caa6bcb45283a535aac8cae91b8a16845d78bb9177a54dc3d08de719da37eaac2cbb7247a380a607c6150cb6221c6078de6a7f72d145e193fb16593b267648cb680573bd4490856106060c0401555798b422d9c5db8bb528164aa4585551f91463acaa7dd5a5178553be18188d4a9c31854adf548793b22c8aa3fcbaf17622edc59287372919349e2a08d26a8a31dac1794ae995d22deaa12d42d17954f4629c883481ff02cc86f80fea767018402f87c4a553150430a8e1ea4d7017c1028c2ea46b1ecc79251f58f9a1cdc9bc8e8d119d468e3b09328a31b0edc9358321040a034c03251578e0e01b43814ffba0ee3f9c61a8ffa9ffb364429f455588d615527fdc2fb1fc13dc636d8d728c2f0cfc5b341a38c2e068c3594f0b86a62cba169c2d3101d3bde01c8035006e4652716c72f0da61c4c644846b089d358e6b98a229a2b2e0c5d6822d1796389c30a871185ee459233bc1610cf219d442a88bf0cee193c8db8cf70e222dec5c58bbf175e2ef45dc85410f42358c5188a2f1a5a323c5298867161a0e1c0db842705721082388c29f10aa34543888d5daa3e2e22388cae90a8222fc2ea8c8110a21cb47e58ab10da61b7c5188ae314ca2c9491e89591a5a391410c87110e3603bc7164d15917e08b45e282ff0baa32048ef8b2e95d33c2c5c1490d8bb249da04dc1610cee026c5aa945516962d7442a8b5b236e582c5a6409b82c219dc574885501362da45de960910aa026c5b481610cee2efc3278bbd251a1e3433c86751aba15b204dc6db01351c4641b85910e224b6204dcd4b02c2193c04d9457145e323c77b890d16c22e4468a8b8c9def54a4ad185d90515352e3ac925081371b6c0b08677170608b45c9864f013657d25f9c5d51a6d026e45d87592bd22c542d2809a95d3058433b864f15d22dec5c58bbf0a823f8c7e54ae990aa058433b864f15d22e4c5b08b9114222e22574c6db17e615040b086770c9e352c5744ec398d22d9a574cae91f962dc45e58bb7071e1e8417f918c9a972fcc0b086770c9e243445d8b712c4a57a43b38ec297e721540b086771ee100460088bbb0db6004442c8bc916b229ec5c78b7f121b15047e5468d8c2a31bc6478d4b15811a2e3b1932889c7080cb0d818e886b080cb0d8045031f096c12b82b7045d00460b0864f0022063c41b883910aa10d45d28b7b17163ec45de85a117e62efc2718c6f191e47245608dfb175e11143c687010eb24eca271ca2f1ac510d600886db031d06e618f820527ad063e0b0864f031e2dec5c5854110b22efc5aa8ffb1ac5063e42a885902fa063c5a694ef1695063e42a885902fa058432781b917222e045d58a7515e62f2c5e193a30a8216844418d2f146234b4722805911da162407780ed162611ac60b818f0e2a1cdc59641b990b205840be88550c9e06e45c98b8d2a6a4aa20dcc85902c205f442a864f037210d42a084e32c321f54aca44e38a82508486f809a886b1d7cb0e41b99b8a561478585411ff905f63b28c508137376458a406f9bb22c22008c1610c9e00442ef806f106e3bdc5558ba516f629a45738b8b16aa2da459f85a122ae2ee404d8bbf21a228c45178a351a5a25144e390690b12490c6d2843501da05f45d781b920f505f636c91bd11aa370448c838b02fa3c6a04dc64f0d161a342b6829f10aa2e942d08b6915ce2aac7d88bbd09c6288c5138ef51a5a271c6f390451b4a58bc35786b30136148c0d3890ca2af2da442a95b511463acc83dc347164d3bde36d806f82c2193c008806f16f62e2c5aa8b690a823bdcae58bbe9def2dec5d28b6916aa05843278b8b06923bdc5868bbd1136348a037c06f20f543fe647947ea0f741ec5ab8b4928aa2d340b0864f21fe2c648d18b5322ae21548fb515796a22d2c2d09156a3471f343c78090a2af387c86f8afea1ff320c2ed95cca0f72d345a58b510b422d24a2a81610c9e21545ad91f71c3e2bfc2ab90fea00f28c4696906884574de458d41b982c208ac3af82032c3608bc1299235063d01be0dc806e95d32f14b148ae8837321540dc46bd868e2bea0dcc1610d7a193c0dc4e2198de323c4b38e2118293bde2d086150a82328c5118a271dea34b449089c7195a2b046f39121186a0c1c1828da50d66300c0d3890b018506e60dc8b6f068e2cb4aeb8c8283733bdcafb81b91fb32d84707c347163d06e60dc8e0f21be52fcad893d09c1f16847074ef79dee3bfe5b08c830bb656f277bcc830b3e176c707c54105fe37644fe8b091602287470746bd82c2157442a864f0d7a2a963b28d208d7b56fc9ff95fd0d7a41ea037c06f02c22d7ca948347031e2c72037c06f10aa2e02048c72f1e3a3a346e1406f80de55e45be8b5f071e1e843978867144628947798e451d8e32ec0ed95a70f9a3aa4672876b1dfd01be2ab952880232a940378b7f17762d6477b80910db619dc0088b8f177619dc5e486790cea19342a0864f1fb258ec5e04fd98a82)))) (q (q (q (ReplayFast.packedGroup 6 0x2f1a504ca0916f93a4e00b8e92adc31d2c74756df8f3a1e7c4784a638f4e298ab6ec5d70d8d5b6e02196d985b6253c4cb56d798c239caaacca232ab15b56b5285a32d4d5b4e2228ef8ad8f2d7c5b28b4916ce1b54b6356d185fe1b548b24a0994122e02b66c7b5105d5b0e5c08b7d11d22de2b5cc7450e4516062c08b030b5a2c2218ec2230639415e07b905698c7318c421568d96ae2d4c5ad91f711d154c605a8f76a73704c40e28380a4c708fc9cd9262a2b345645a851f18da623a49bd515996b62d4c8f88b569fb7398c0e9822e9dcf0fbcb1e49e5979a2794b5c85411dce3f6c5dc8d592a621b6c17f8ca522ca36543c696cd22b13f6e5e68ee71fb65b44b4691ef14463314728834f06a22c9c21a8b0c9fb72e947ed8a0d17bd3b9e7738bbc9d77525c5e88ebaad1b2014b61968cada320145e896c310855b3e5d28e0117455b3622282030e1127965bb89e517015aae39d937c9ab33f8c5e896ab1ab125e64218a13183258ac4bc4fdb974a1b6c7ed510785ae441a95ec7cd043e4af2b65c7f726ad05ee01c803502f62a6ab64c73b0daa47a27edcb871fb62d428adc039006a100454d473f952a2f0439f8bb0952b2a548ad8b2aad8f2dbc17f917716c151be00d946ead8b2d2c2d68b50ad732d2c5a88b5b16ae5ae4b61cc9123dd5b061a58b649dcf2f0c36d8ee717bd5afe98b873126f947ce6898ba697b330bc10080648cbb19748f949e596f62b4c52a8b7d17b22f7c3c887cd141a284c64789e71d8e306473c90e91c26203c40685550c32186c14084f713c94ef675a93bc87170e2c60356bd8daa269ab5dc7472bad5ae65ab8e5116a9041630a8541141a282c50a8cc518de34944e38f171bce436c8ae91210d5e1acc27c8104ad6f4a8c5a54e2d883e10949ac93750536059c1e549798f9a2de4421878f113e28345098ccf1d8e30646ea880f180a38b413f823312f20b6ab5ac44b0e7a38c4949410582ee041449256b38c2a53fab58c6d51bb15abe5a885a116995ab67459528ad574dec5ab56a9a8022e3ab53c34b16c15a961a58b5ead473c8c23756a196ee379c5c3569f85d620b2b4ec34b0c9945ce2e89172ad37121441756998e9e471ab4bc2e52d2b0fb4212473f8e7e2ca2b49cb2d0f422ca28ecc7a10da647644325691976a33a45de53698ec64da2979c34525e55a3e3a49594984b1e0c612948ead1b210c1a28bdaad170b2c7544c3195b230c40c45469a92e333c647886528d138be2208e2e89b7136c26a86aead131b545da568796821cec59e56859682344c5a25645883249da36ec6dd2c895a0e41d837ca28717348a1568185d207fc12d4df98a3e37e2b3fc1fb0e0559f6174825b053220baa6ec42129ba10924fbc51313ee1c049d995ceacf72f0c39d8bb4acf32f0c6dd8bb4a2531e3c8948842acef06ac20e567597661e5c5e353bf844a4efab39c477095159c62208722a007228c80155f7919a3702746ce8d2bed59be7798cbaacdb06f40b281690ae959ae2e9884cacd31cf477e45598ba649d406b85590ba62f84b33c06d10995996580834d1635598e2e78c80acc30d3484a565f8b9e3bc2b2ec8b1108d596e28984412bad294e5a68b4b28aa294c57f55edabda2d7ab2cc78d0e02525a928c74d24a1595e3a68c509b1f363c00a4e859d0a220ab2ac3d316dd594e28b851b0e45513e5c6945d0b110aee43487a1289d0ade15d82b70e49594615e82c10e49593e03d807910021d4c99e564d8ea6026ab25cbc5165e3c745db528997064a245c9504fa09e2edab24c721105d591e5d585a1172134565a38bb70daa3452b1fc6d50f9e58ba610d5d700ea3084392563b858e2002b1ac7cf0f1e1b54b17c78328062212b14c7ef012d587601f80410e5158669d495feac2f11dcaff560b844a0b8412956099166326aab0cbb517862cb4ab08b44aaf32de4abc8ba2abff1ca439182c51001419e8338bacabb7576c59955fd8daa421aaf4cb7917122edca0590daabaf1ca472a87229caf232442445138a2a144c391409b8136549ca0f46778ed6395a0b0c8bb0ece57a204dd41f013619cc42e81608137507c42e809b117e21548db8ca10cee575aae5d5cb162533f64a49279165131a667e8c68abf31b6c3c255f78e6e233aafaca311a5a294a634cc6916d157be2ea8c82abdb2d847068b009347268c44355e5a15e42541a98254abbb0d244d755d796a62d545ae8b5712922d6aae8c791282d24360db890cab9f565438084e700c935766ae8b8aab972c34587894916153b0e7618b68ab2b1c1414c870099fb3f9467e541f90b20046008885d02c2193c50285c326e256547f1885515d23714a4b8c87283d4b4659f8b47168a4b4459e52138046484aa0fd41f2b531cb4426541f85ea507c30a8e8110ca2efc5978a230f9a56a2740ce8110c9507e5de8b2d0432507aae2ca65154e2b8c60455c189e61f12aa8c041007a1672a52ccbb176d3ace45e8eb2a85308bc12c4a05940a1d9463680109e031854780542590d2219c3cb94089e034c747805307996e557c4434a05ab8a28149838b71165e0d7c58a5307ab8a56545029543285252fc4a488552849470625884af09d214fa502d5c5225600442e395c510ba058432790df294a2134aa1872d06123a6c51789e71462391477995470faa5324aa883dd297e281498386d30072) (ReplayFast.packedGroup 6 0x12ac61986c8881f07d4087c3bf063d040607980b1008a040404080f7035652a4422810f003a3a62087c101016206ac79680ad008a03cc069810f095e110404080f72312063c0ff806509d606440ca831b0a6e343423381db108a52a40718c83179a103c4298d56881f2f445e694a510ae3b22080c0f30162038c02284651e5a4f04b7981b70362320c6b0902908f23d9428c850d020212cc00c8d71031e08bc0ed81ff04b20194176841b081e117444c8bcd2949358605893c101e601141708e6304b207d46b080f508ea164caa8446581e602c402280d70192034c0868111015a043c25784750201044600e81f52c36355400a810108f23a5a087c0ad08a64dd403282e72c1d03ce05880450eae5bbc079902908f64f0425880c90a22337c08040f38eae01149ea80b101e606540d580791e5a11dc06984b1095e13a406dd375253e0192058c04501b61d5c9ea80b10102503cb6193748163011406d87572dde478408781110b8a17442eb85db205211ec058937508ca4e1c1934465a6ea1d5cb77902908f643b4080801b1ae2119421384ad0a66230a058c0db0eae0114058924eaddf08941708258ad8703ccb778078a81f043c06d8757008a4f5408883272a1240a4079819500f2107423b938784821ca2927c47b1ebf14ac25640b1821e036c87691e10eae01149ea81110b8a17442eb85db08a613c4277803d2de202c46b8832112061d5c2cf8387075a493c12c822507f2109446193a11ebd493e07182ed05c2482c81496530bf943b692790eca3c3036c3ab85c50ba2043c2eb85db0b3e038c42c91e1064e398c1c383bf26ea0bb4905924f88be3ada905d6f7270e2ed45e19123178d47862ed85c501b61d5c02293d50ba2175c2cf81db0406482c1c383bf26ea493c170824123c1493e42c875701c60964112924f07de065c9ce940f270f3f0cb7a8a231a5a49f499f88e9173a2e3c8fc8ba8a67f2e6c5d391f9171949f65cb8ba323f22e22927c85920524e1c23d852b095a1114278882f22a24a0c7e196f52d86288c77a93dca417043c19051e1a67e40a4079924f00f1036e08780db0641355e5f38fc31d762f045ce8bbb17662e3c5d48cbb24fa47e25f3cbbd176a2f1c5c08b9117562e7c70086010ca2482a06dc0db10b20114b7981110b8a17442eb85db0b3e038c1c383bf075a355c0ed91e117ce0bb44558d7925ee32c41f7807497cf2f44b7b884328762f045bf8b9d178e2ecc65d8be7149d478642c872d0ed25bdc421943b17822dfc5e38b5917662e3c5d487a123c15bde5068a0b191e3494b7a8b91175647e45cf56f59f8621a28f0c2ff0da645da6abc10f0645036e022810f2de617142e885d70bb6038c06d8d57064e0e1c1df91e0ade71d8ca5451e197a235745748dc528fa4cbc5068a0b191e34948f080589aaf038c2cf85db0bae043c2e885c501b6076c1018d712949036e088804505da1da497b8e6303a6583c9ba820303b617142e8810f0bae176c2cf80e3008a35c4a5287690a72355c06d54a597a235745748dc528fa15049978a0d1416333c692858b00b241a4a1594a5177d036e0fa8203095a11142788d7101b60bb44178259058a08bab14cfc30c022e7ab07d4292a13020c03f82e104b201d420e53c1808a3cb425884af036213a46bed375278201926abc0451afa03d423c847501ee00f46ab90289afb01146be82591cc6074c6b0c22f010601fc6b04d7d88ce038ca84841b2c1e35f2764cf791dd635645e48b7f17763b245c74d59913e3562a84c0e3109235f61768d7126522f44a3e8d5d08022ba48cc8415108935766ae8b9281b72f4406d4d618906006c08049bd808a0c8c95f8d711efa080c0fa8bc9176e58a46be87572dde26f4b789509044a3582a84d3a50a565bca6becf7d17920c8c1018bb72c5235c45e581f503b60c841c392bf008a2efc369908b05da1da429c8259041e54244de845327b612cc23384750b3e175c2e88ce7045a2eb45c189d71afa3882a84c769008a0bb412c8539045e0b14419882f08321e3402b8845022e238c07a9508a1172f2c5e287a1211632eab79c47b012e12c425687ef0bae17442e2844501b558a639687310e762efc5e2804515ca4f54b4093d72dde26f406496f12c524e92b78c0f303563ddab77c47727b535f62ff86151afa2e0a905c5a3141a282c50a8c6f1a4a271c78393cb0d5e111490556ed8a22146c36756eb813e055c600533381b2174c9998120ac03580438056e98a862e82b19c02d013553fe23e95d6a973026c8c1c67303c52f8655e8d1d29fd2316b1988c510aa2f0a462c8c50c9e21645f0867311d621545e591831a06319c505884317be1d045de8345165a5b945a24be1918a193c42c8be110aa2f2c6818a31198a52e43968741068a2cb49948b44acf708b432e8b9297c32314327885910aa2f2c6818a31198a2f8439a8741177a2cb42308eb72cf52f86421834506a2167c2308b4517c22c4ab73c351161959ee1a2835115fa17449dc48c5918a58caa9cc30119952316a9c83fb0c9e21642ef885517962f0c5da967b0f9e340ca0986d50f1e28c45178a33282e3bcc4f38ec70de236ec615880d047609fc27b818905422312a06ccc528195b963a59328adc72d842d18b5e926b071427b804303d624d44cb553990aa54e2a09c6d50f1e504c6815539aa72)) (q (ReplayFast.packedGroup 6 0x3cc0a187690161050e4228bd1057e210c506846518de3b247d440f38bae171408085d10bb6011442c91c701624ef4a878453233e4962058c04505da14e497b84ad08a600fa008c03d008a04746ba8d4f1a9202d406b80c9033a06ac05880f30912043c21f8143091e0af442c8011238e1002247c143091200f46a481ab008a047406b87572dca5bbc00b8e96857b0af4200d189095e4704274968100c90af63b187690ed610020a1c03d008a047406480f31a9206ac244810f087e02c40ce80d7016a353c6ba804108ee110428681430ed6123a0a1c03d1a92011408e80c91aea353c06b80b101e612240d5810f087e010423b84410a1a050c00b82e108ce067405a9189031e0964a54851f03fe0c6c03a82bd00ca0e1429c84011fc657647bc8d5d1b8a2ba42a095910b42566ca008b5c8a1b216400891c724b23af48c4443f8b3611d421f448981e600f49c2850d01e6011401e811d0192035c6a48d4f1aea122442c8011238e145c17380650a56130425984ef24b1145e286803d008a35d408e80d710b200448e380c91a9e096473181d3007e07fc23993db00c914366a780450eae11ec258852b00ca125e0ff82e71cc51226041803d1a9206ac02284890ed634a4b22841b26ce50a2244c0b1007a35240ce8045023a032406b80b51aea123c24494a90801122602282ed0a66096473184b103a611cc01f4401979a21145e882bf09121002247cbcd0e5a1d8c3b48401108a0afc244c843141a282c2328c6f1a4a3b245b98b750b0e4f2a15fcbcd16fe2e745c790371d9219446ad40f3816200f46a4819d008a047406b80b51aea193c0798f650a2e143c39687630ed21d5c3b591c70956111415f868f179a2114232884328762f045bf8bc7176640dc87a4465941a285463789c71d921acc7e18b80857f51f45748dc50b5a48942a18ba1173e2e645cb8949173503ce01e8d490356011408e80c91aea040408786f9008a00f46a481ab1aea03ca087c1f527560052079c599020102c601e8d490356011408e80c91a9e35d41df840f011203cc08780b121e5043e23a847302031a5442c869a81e7011401e811d0192103c04483bf1a9206ac0798473002e0b8442a810125ee0b0c5234101807a011408e80c901ae103c0448d49035611cc00b82e108ea11dc2338d7502020f341f6807507ce3de4711867704a22f445e681db1dd604365e68d5917922f0476f8bba820300f46a48045023a032406b840f011206ac239801705c211d423b8467077e35d41fd8857083e22844598f79179a043c0ed820317a23f8c77589791ab2355cb548b5881e7011401e811d0192035c6a7840f01120efc6ba859b016201940ff92b91a1e0b9c7318757045e0af42fb8769053a01141178083195238ac05a83fb1cc61cb43b1876b179a25e488c8d57244a40da058c453095e12ac3b48eb5088500f624780f501ee0434207803d08ea4c6405880f302021dac8e3848f1a9e043407a840f007a11d442983bf01ee011415f90290d320b8445c8820857f020c287822f09564ae4ab6410d821a02c4080876b01e6123c3b189b501ee03d48e387690e5a01143df82bf007a14340fa8445092e122448193ab205211947f18ae928fa191c28e867b1b8a39945068ccf28d23f0ca5844658d1e165215fc0b11a9e123c07981010ed6471c022801d08ea1194255845326ea01940ff92b9057e08ba6a7c0d309c306c47964465892e110c270850b098d043624780f701ea02c402284650a1a11d425593d902192b565e08c0517750436058810d1e5a06c46be410d81a6043406d450d807a07d49d5902908f212ac2958ad488cb123c07b80f501e60114232810d036214348148d7d08a600f40fa93aa8a1b020c99a801d08a608bc95c806488cb123c4da81010ec61224222876b01e603dc07a91c70ed21cb405880451e5a02d406980db08a602b40e081f5275640a42868ae928fa11944618dc5084216b473283ad244a5a346a78a0b106e150c2a28a23173e2a7c56d8a5d17364f1c86e44658cf61192286c68f263110062008b81179a2de45bf850d16f9123e058848f1ac3035c2bb951709de4afa247c0f302021dac8e387690ec61cb405880e3008a123c93b819d036e04345e68d71108a10045b98b7f16ea2fec8fc4401979a21142008b9d171e40dc3288e1d23f110064218a0d1416323c692927d267e10045c887a11c9510064218a15138e282c6928a0d18de10048fc8467173e3f0c5608f410d71123e080876b0ec61da439680f30162038c0228081032a06ac0cb8f2d016a034c06d80631ac2119c244848f0906110474c91e11e1a4ba4574947d080235728f0d1e12416217442b8642a4172f342ff872d0bee190c6ab83bf0ac610844cc8c6f1142319c5068f79215a210c5e451e1979a2dcc5bf8b7b16fa09345bb8bdf0bee282c5ba8d2523f13a660ca80db09ea1efc1df841d04960c7a4bccbcd16e62dfc5bd8b7d12f22dda6b0c19501b602d46b080ad08a64f642554d61832a036c0cb876b0ec61da439680e3003a103c2328bcd1ac212ac28f8eb509d606444228e99108628345058c6f1a4a3b245b991f916e93b266ab96290ac53a665bf8b9d171e47e474a91929ac3103c5e6801d01c6240c619819126ce0e1c9054d578a8615045c2484597522e9c5d58ba30a1b3f0c47444658a6e) (ReplayFast.packedGroup 6 0x22402f829704024a7c21393e5032a174408b80df261e03cc390848d2cf903ce256881f1d950226022803d05da4f7c7318223011206ac032820b0162565c23b8457095a03ccb1e8427032a05ac08b40f390463b3a058c0c72de1022603080630a72082c22f87c12c9212b201ec045007a10fc07987572dde4f54086806501120bb49ef8e63028601cc0d58117019202c423b9596828714e492787ef09e220ba044c0f3008a1d5cb77814701925bc404b822f075a0e1c02280f3087e043403287572dde051c06496f10026493c222814303b643b400885d70bb602242e885c50b3e1f2c3fb89bd22a24a0ca47959d143a227c6339404845f051c0648320828f022421f810d00ca03cc022875727aa5bbc00885c50bae176c2cf82471d6e493c0a38477045d091e3ab845f08a601f41174147811210fc086806501e601143ab93d52dde00442e285d70bb6167c75b924f028e08be4f78079140600fc4fc89c91356007c19d933d04b246a439d88590f960b2c75693a4828f004402280f30eae17442eb8eb7277a223a044c43f021a019407980450eae4f5400882bd081635c4064808908ee114c256410d81e61d5c24b40f3802217142e885d70bb6011407982bd021a1d8c6b891c70e5a0efc2cf8113028e0b8420e82c307ce0fb41288f7903b608ba0a3c113077e167c0a3831f238e11cc7bc872d03b6092c20e83e9045f08bc4218d5914162ebc91e91b4845f2f045dd8bb3048e2f220a3c113077e0c7c12592370839043607982bd077e10fc00885c50ba2175c2ed859f007a011411782e705c201946b880c90226103c044840b08a60afc256846717ba0c7c0ed847317a2215442b86931ef23bac0a3819b079a0432239c8a107de1082117c0f31ae2398c0fa804504b203cc1df801102265424117440b877e175c24a848d1d6a0c8422180c901110af61df843f002217442eb82ed0ed221546669519249213ac32240f38022176c2e285d10bae167c01e804501e602d4b798f77033a122420582ed057a4bda205c0f3016a00f4008859f0bb6175c2e885c5008a5bcc7bb819d0912050c0ed8bd108162ef45da8bc717022eac5f394af0da6216450a92972862271c2af86b28817011407980b52de600442ed8bd10bae00f47bb819d0ba217142cf840b10b22ba4a3e8d5d1b8a399430a8a0d141628546478c67138e21949b295850d661e84a15440b808a03cc05a96f30022176c5e885d7007a167c2e885c51eee0674422840b1086283450a8c8f138e11ca244c72d0ed2471c422840b1086283450a8c8f138e11cc5c08b91173e18046a344739f861acc6d48fee881721145e08b7f173a2f1c5d98b8f0f4240dc328908d1b350cee4fc89c91356007c53b88e8857f114c00b84731ebd0af619080f3016a050c12081db007a3ddc0d5843f1afa0114b7980110ba2176c2e285d70b3e0e1c1d6840b0832043c04182c502023e3444c8bd115d251f46ae8dc5108628345058c8f18ce4d948ac8d4521162eda0a1c03d1eee0c9c20a8e6281e70114b79803d008a03cc0ce8117019200442e885db0b8a175c2cf814308ce0af415f8bd115d251f46ae8dc50a82210cac88a0d1426282c6378c1918ce34942b1955d0c2a1a8c5da8bcb2746016419d8ce2857f10fc176876925ee02c4731801d2b2d0af6079819d002217142e885d70bb6167c42c82bf05da1da415e42bf97a2211415f8bc7170252bc6a18ec8857f21145e88f8f057e210c5068c6f1d922de45bd824d23e22d2a15fc84517822dfc5ce8bb30f423b246768d9a828703cc0ce80110ba2176c2e285d70b3e01140a18859091e0af41768bd1108a2f9c15f8f8f16fe2e742448b8e891f1cb43b48845057e2dfc5ce8b8f206e12263288d26857f210c5068a0b18de34947648b7327962dd215ec2bf021d050e2e285d10bae176c2cf82bd041e050c200c2ed25ed050e5e88ae928fa35746e28541108628345058c6f1a4a158c35190da81e700442e285d10bae176c2cf804501e6119c248848d2de6050c17692f7041e0af44558e61021d0af615e8b8f171610045c442bd857a2dfc5e38465975229ec30a8d26857b0af45bc8b7b08031cc47008c6119cd0af62a082bd08025b3c2a0840108ca269463785632a6e18543988bb488cb57a486d8e010cb62efa200ca0d141631bc69285632bd21cc4a9b42bd908628345098a0b18de306469285632bd2339ca9b414382862f4442c8ae928fa35746e28e650a8228345058c6f1a4a158c86d8615286103ce21f840101e6020c00885c50ba2175c2ed859f008a5bcc15e443f807a034c0d88f7688030114b79804500fe00442e285d10bae176c2cf82bd857a043c15e82cb05da050c5e8885915d251f46ae8dc51cca1504ac88a0d142648946378ec7088a158c256955d0c2a147c9d18812821f01147ed825881e700442e285d10bae176c2cf804501e6032400996f31afa0b8408782bd8ed2471c0a1410f84b239540878539105e13c4256410f8286177c42c885d28fa27946ae40f3808a043c00885db01e60af442c91c701620afc0398d2b19ed0afe01e8045022e0b84a84831b1cc50af600885c50ba2175c2ed859f057a1d8c3b48142857b011408780110b8a17442eb85db0b3e02c4a54814281630114b4080b100c903ce022810f002217142e885d70bb6167c08996f31afa))) (q (q (ReplayFast.packedGroup 6 0x16948be89af1bde047c0db94511ab209526f7c7652315360600b859f1ab7004c00a8ec09ab30d1c84a4d578c9a504400a801700260d3c4ca8d4f86a20d144d7803d215d34c633287d51d9a220a695c7490e4d346e2e4863717ad336e2e98c8298c313a427786cc989f18d47b541118b8a011407b80f50222010261cc72d16d21cc421a8b6697cf23246804aa9970618545e545938b26065caeb4aa1aca6575c0cb859894fb49544414a4788fa394c86c85112bfd290e8058a11a6221ca2501c2030dfe00cc25949ef998241b407b93a091131f547728bde90fb02d406b85631705208e25c87e10f050c4645f85d519010b0e56d885915ed027e6478c6f0a86293c4328561050e055c26e8dc111b60154488897b013e030c18890bd0585027e003809f1db10b0e63790770586300a390c4131615123e86585c3091d1bee133837a87170e341c5448f9d16123c3a68c512b8d123e3a68c5124a2400c24788230cb65892373cbcb0caa2e7a247c0ff1bde28843a690cb0b3e1c849288c51091e1b9c5bb8b5f17022dcc69e8b03034e1acc4e08c8f10f91b9e24790cb1b0a432c801848f0dce170c5c946e78e9a314407f8721219637bc24786e70b3e27bc6378ef51382288c357886509b2542c3a68c5101fe494439090cb1bde123c3738ef5144621a4143859f18de27049f789991286319c42e85870a8617b425c8da90ee22a9c5328b670df622224f7c74d18a2494439090cb1bde288424786e70b3e27944f7885d1d9202d41908e8b070e39d429549ef9a36289c4e38e8b0a5527962e190ca8dcf170c5c8448f9d1603fc6f78a210e9a432c2cf90030e424944628857d2af256fc2be830913ca1b9c5b895ed091e2d8c696885d14622af2373c6e7162a4aa45c146e794860d2496a8d351dea2c0c5178ac10a821b9c71049e58afa2d945d68b0916ee1fdcafa8d329393336c70c448f8a922dbc580848f11d926f679a8bca8e433a2c3a68c5124a21c846f795f30d0e5384a9447218e42432a4bccc671c31240e61c8aa100f22174a6a47218b9e4944390885910a61022390c74d18a21c8469e884595225992390c74d18a21c844228e8b152121f66d48b78908b3a2c58047218e42217442b925108121d34628855f1ef20c24081884510fa2dbc5b88b6116c657b4247cd2d1462123a43ec10327fe069c35989bf18ce21f46998b9290fb040c9ff8e1e908b494408193ff0e4221742af8f790e9a31445c38b65175a2e541e988ed1a5a28c48fe47219bde1c8240fc6d524f51c863a68c5101fe49443908e8b2a52211440f8b1515fe2c0458295b9162521163a68c5124a2208e74595f2903f1a54acc96232a52196cafa8ce08e4344fc2af88550e421fde5c3854116ed1c86a7b9455045a1c845af8b7316f2196c50847218a820d1c5b046f98cb634c2351c66521b508b611688590abd1a6e5b98b8317ee2dd49038c551109157e2af8d5716e51a568c291a12a65191e7138bca8b0f2e5c3cb8b9e898b0f4c5b140ff81fe1d34b0d40ff81fe1d34262455f9aae3cca262c45708ee3adc262452b960a2e1c70d8b608a2f2dbc3058b5e81ff1d3407f88488a1b0adc6c044c5a37e5ae207fc74d234603fc03f82290e4a1ca440b8701090e213207fc74d24d603fc3e08f2500c9058eb5c87ef2d7503fe3a6961d098a0334190816301fd13163a68d4d098a53fc8d1807f045113163a68c4e892f1d9c42644958cfa1b1a248cbcb2746220a247ca2313622ac45288acf0c0a15242f785ed0913219443484d3029e4d1a239c5b9190511965fa9533110911062ff925a887f2d245b491a129c9104e07485a923f11046214846e881f30ec4078a7d04fe08cc898440ba06e2dfa204cfc3173e2eac3008b80867719ec9c242c385f60afe3718966857b119c743422fa332035c43e919108ba15ea105d04f1551043622080b18a26131204ad64129d100fe02296ef012a167c2e885c50bae00fa04ac4b127ca11dc9cc403f821a0114b77803d016208bc03981ab007e0b9c7318297084d00fe01e80b10416398c20480452dde08bc03983e9032a06ac08b83ef021a34a404480952c2e00fa04ac0b523a2064c0cc83cd00ca037c00d82bd0e46119c04a82c3057e21547bc42bf857e2edc5c9822d2d790b0e5bf8bb3171e29ecafe4095812a2dfc5e38465171d0256a4f82bf286250aca05809511d2196ca9a42bfa98634b4662944f224657a215ec7cb0e424ef425684f1186621fc2fe88451ef2091c63780f31d925a3459a8b75170242745c1422f84b2095c173820a816302c41f78c208163590402296ef01624cf41f4822e81630224b1d403f80e602c401f422f821a34a4022814701125bbc01e83f9035606540cc8193022e02d403c80c700ca050c22f84ad08ce08ba123ca2f11165282117c45f1d9e573c27985fd1ef208bc51790ad294108be7bc8c6f191e03cc9378095215a3b245188b7316ea34b49e5410d81120114b77803d0822104c12c8e6300e64f940ca83e907de167c2ed85d70ba2171408b88c3021a082c0a180b12b2e051e23b84570959050e0328c9d1e49043605a81db00be080406f930f095a119c42a8f79028631bc08680f31682227c59e4143934a2834517944f2bd242b48918bc8821b31bc1a280f396fe40dc6ab856281130114b77803d05da4f7c73180730356) (ReplayFast.packedGroup 6 0x21845b183f10f2e4aec50688430b3e09b45af8517094f150c8b2426da66209b48cc448186524aec5178e3523fa27bc5b0431d805e2dc4ab38bd326da1cb461c884126522d9c39d8b6b13de2d8436a831d05fe0ca41968b4910ba2d8c21fd1fd18aa481a18ec9ef16c20114b408b71063a21745b1854924f6249c1988929240d0c764f78b6115ca4ca45b3886116e22d2434a927b16c61e5c0ec8b5f2d8e15042eb84a70a7a08d47e5847b0c9e004c0d686c883b34ce4a8b402faace2f4c9b6885910a6216c5b18b6f16920bfc1f8802f0e5a30e49948b670f2e1cec5b589ef0fda0c745b087230a9211dc8b289ff0bfe4d2c28b402fa6da2f4cab383f110b62d2417f885316de00bc07a81d887e31b6c36a8b692dca2d9a017c85916c6559c5e9936d16de0bfc5b2802f16be37cc8cc826d040616ec5b386d503b109b606b92750aee13bc0b78648805f1814ab38bd305fe39942d68543141a3b4c0178af9088a2d9c75b8b6881eb4db42e080f483b321645b18b610a9227f44e5899903b20c8c6f980b516be5b8c52541d983b6080c9498b6681eb559c5e9936d16920bfc0068b5f03b2216433e8b630b2a165c2a1846701ea03dc1368b6918721b6c7dc8ea313ae2dac38c88a92722083c44c83f105c64bda136c67d03c507669b68bd32ace10fc42f8cd10ce603d407b8595275212040fa822303b2004c191831f04da034c1e4443f96e24db45e9800d16be559c61c899516c619cc7c4843e932b559c5e9936d16d21a545b88b6f16920bfc2a18995146228bc4908c8f0da6293ca768b66932b221463f888723fa41445b2864f16c217042ca8597001a1da4088c4750221003693a933709de00324c5cb7110b22d8a4b5c75318d924364a18a1c9207181441b8c8f12c24d8c432486f8d221a3c00942b191060ac444348298b4e1aca3ffc7612bb119de55f8ac31a522bba326c7cd16f9166e27885728adb16a470f42f3961a2efc5c58b7b18ae2e9212ac0451bb906f67b291c082c71e846cd41618f1e2de201dc4db0ac1004e01d909500260d3c326407388561142020c74b0e5100ee010825500265a72017c543239100860098d4f0c99007e49286b2802f14f43b484b0802b0bb43b48f30802700540098017005e007c010917d008209540b093a507a6058c4fc88b1037a26ac01d8c9b13b2425201dc017002a004c0de89ab02c24e940208255005e007c01d80730ada1f5493c9451132906f6010917d002a005c009816313f222c402082550692418c4d74163808209544308d5902c201040178017002a004c01d82f30ec21d54a874161804245f42ea8021240245f2042d2070cca3bba020c163004245f400a8013002e00ec48689af06225982010c02f002a005c009804100761a7c01080850ada1d4c0b0408580421a7c0178015002e004c020803b010a05868e081bd2bb20952042c163272e008442c8add0ca215240b08017002a004c3af89ab0da602142ed89af10b637644c541bd8042216456e8015002e004c2e78a010c02176c4d78163272e19442a481611c3d021600b801500261d7c4d586d30e5a021401088590d3e00bc0de885313f106f600b8015002626ac00f8041007629dc8d48f271e823bf2042c0150026005c017886e804300540098017005e007c9d2964f0ada1f540b1869f274a004c00a8017005e593c2b693970cb60584020803b0042220c3968a3123823bcc69685db010a06f2010c163272e4e9432d869f0e16220c5188ef3010a3914010408582c64e5c0178015002e004c020803b106e15042a48a0112d6173c8e0875f135633dc72e94c48043058c9cb85550cb60054009801702c2021401088831a5e28c4696858b0b36306c38a459b8d3e058c9cb802f02c2005400b8013008200ec369900f0ebe47042ed81bd91da26ba0b1c5c3002e356a017c017002a004c0178d810b3500be00a80170026010401d81bd0eca05f412a81630b9e359c257802f12d659b44818017002a004c01d90290ae247b4aee402f802e005400981630eca00ec02085cf095e11840de917d02fa09546b393a50962147c9cb867702c238645188a351a5a271c2098dbf135e27e401788572425058e9cb8015002e004c020803b037a05f412a917d02c228042a081630bb626bc62b93a510b22b743008e2282c7005400b80131402010401d81bd22fa1d940be825502c23a5c25881630a3e026c7848add274a18046e58e188cef1d9400a80170026010401d80730ffe166c9cb8cb3135e176c6948677105212c22cdc765002a005c0098041007606f48148073187e170c04d859b1e121a62659c015002e004c3ff8a01008200ec0de917d02fa095462b951f2749315e0748c5720d11ffe00a80170026010401d81bd22fa1d940be825502c2173c6b38d8109624e949cb851f07a6196c7be89af034e32cc3ff4e238ca2387a70dc5431c8638626f7c5cf1dd936062dc8ec0837b17546f7416182c2388c4d78e1b1d2650746ab41619c4626bc70d8e931aae36042cf8017002a004c01d9029023e047406b8165037a0584af24e239c363a4c0098015002e167c6ab8ec1272e010401d85a91bde45f270dc8051aae36042cf8a211436386c12a8ef118e233da70ec5490145386e6ab859f109a1dac6ac4d819aae167c00a80170026010401d902900e628046c093970b42)) (q (ReplayFast.packedGroup 6 0x216442a806303fe0c7c9ba8c3ea6330d545985231884e107c0c69230a62350aca2e86d51f95145628a9671016136d623f87228a2b14544008db500fe596a987c6b71d2a23b297bc89b2cc53b667e18ed91b45243648685eea5c73b0c5b752d5ab962c528dcc7a9073e46e295ccb5f16ca36cc58052979736195417a528396fa2c748ef8b7aa05f40bcaed527d992a226c0df526f96de2d7cb598b64a4bf12e49aa4ded8eca37b292cc2f9124d495631d89a0a4932e642a18b7aa47b2e5c2a18b78a46b2c842a18b1ca44b018c02f86452a0d484e9898576a4172e4c2a48ba0a407563c5c14e1b8c02386a900c6551f9547c6040807f100547b65b183d1169d02ce0598078a3c31b5459e51c187de108a8dfcb5d05f22d1a8ddd6e9170528ee1ee8a3aa36b2e2c3328b98a2c7458c5cb51a996962dcca2d8dd8a343170c3a9847d21a6146c749519f87a627624c3c50104d624fc4c380710cd6514a8c5c1b71182109a8c4c75b2469461627982990f821f1a8bec79716490f061e08f0ca2b3175ca8d43c187824b8a8a5c1b7116e0efc213911d05d6333478690caa23f06dc2eb86d0a23318dca2350f58f9e3a42508ca110e45403e1c1900f0be543ce4b0911aa1970efc85ec8b910fd42be27b911e9f6f2cdc7db865b10b22d1a803d0071c21427e0748084a12b080cb70825b052a425284ec0d3213d425610191ba837b06f42ca508b8b861d7c729847d215214448e040cd819a01e2821c7bd208540a63409028a0c71994446505191663cea271c76109c63dd414542f18842109c15c82f0a06f1d5469e50298d06004a807c92b12c93fbe2e58c408e3f007400c95970e3e1c0a6e3c8b31c6d35068a58864987f175446447d78e5e1f5ca4d880c950b2ce45998b47166e2cd4332860b25a922be7a78d3290a331cc9ff44838b1216343288a84857b286c5c141bf837e2e0c2e7876b057a2d1c42888b32c2106fe42a8553190e08b43b582bd168e485c7f78bad17423de430081bf16e222cc6948c3e857b1dac42482bd0d0e2e0a15ec8b11166321c2a982bd1ef2402c50242bd990e2e4c4588bad0b42154c459885716ba402c04d8ba10c0258942a98c87177e2e4c2a0876b008a176cae18bb705fe1b4ca5182bd134d06fe2a983fb2016026c6438bbf17261dac5a392171a823fbc69488af05ee06fc071858b1f7226920dfc5db008a1daca2f8dc7003606fc0408483238135065d08bad0c02154c6a0500b9d1658927f7cc8728413f6e369844b005239142a18ce30faa2484a398883039a28bc519896113ce3b1c8af9127014e235449e878f282e30ac6cf8c289f53073439786d30c12183420791a71f521bca207c72f2c721e942074fa9839a0bdc8984f8f8faa48ea7c4cb61166638245804f6b925247e26a0cba10a8635027afc6db1e6b0bdc8a24f33ab762232777c6551d05033e06780789dd7026c5bd8b99001e215c9f6449189222ef276fd2851db333b45254ecdaa8206ea765c7eb07be2212764c6052296366a760cab116a138ce4608e329d7b0fbc1f680129d5b11849b44eab88aa12a274ccbc717922db4a7a8b589d2f165433d8e938b32164c2ca4e8783161b2273ac0fb0b3e4ee272ec7030e02081423180649c0f036431c857495431f3c58a4a2d87ba207207dd4811c0e167c2cc8595032e28b407d45818b025452516caa10eae167c70394810b2a16640cb801b003238ac5164aa18b3e381ca408aa10b2938ae3a48e1e9c4f0a641044e1faca6575a703c47d290137764328bca9b972edc5d18655172d36fe9228a648e57065c93b424b84964e1a122c723048a1caa6c0c3e90025059601e81649ab74ea439194e72bfd21c65e48b8f010a2e720b2c3bf10e205946b8831f019a333442988570eae356c6c0841f05c209041fac72507ea20026c0c18d28ea30826adc4270842090492f872482cb0efc1908871077e01ec06e81651ab631e43a58f189ab70efc190932901ba3c64aa08c789ab353ac8918d4f86a22c3a668d12329d501ee03e84f109ce13cca21807b077e334418f407b80fa13c427994431d6e01ec11181f50f7e34be3a882ed04a501ee03e84f109ce01ea67bc7552bbe2122668c1f500f7223c03cc07900f501f67a4937521e501ee03e807b0025252e5e48b11173a2d645c786650a92252a659d35907d2108a62bc5c710a130fe1168b93251230448004c3996fe182c5ce4c1b8fe21fbc0094af98cca2e7a56ed0b11c0e2faa113c47d044e4eea53bc8b913421082500c47b1d9527fe42c8b8493f32e8c39e8b22935f2e5c39e8b209357288c6968588932b2ed439e8b2c8d232e6c5c68b41161e2e9c5e185a90ca2069c30292028d1f1a3c348847d041b0834009448196f21cec5be43f18b563aaa18ec2ff169909b62b9857508ba036403241d9915219f444c40178bae011400b40f58f62345a017c26d17a64db401795671be607fc0ec402f805e2dc4ab38bd316be0fc45b7831d04da217434a84811086399407a96e28903283450592bb18ce2d9c7508e3526521d445b543f190aa09b65b1802f16e2559c5e9936d04da2dbc42b869510ae2d2417f83f124f62d849e18b5f0a8624847e58a310c9e195471a81e316c909b65e9956726da1a2c5b3802f16e20c7413640f581ea2d92136cb632ace4aec1368a2f065212047508b6a84db) (ReplayFast.packedGroup 6 0xc0c0e788d4a75b2d645e0885d173a216c5e492bf171e486c517833510ae2f1c9e093c716b22f0442e8b9d10b62f2495f8b8f10ae199419a93b927594f1e5ac8bc110ba2e7442d8bc9257e2e3c90d8a311c8a28bc19a8857178e2eeca3e937916564f043b19304a783323c3c88b9d0b92366c5d452bf866a2d6442d8bc910ae2f042db93c11a0628c472292bf275a4ee49828bbb0ec64de459553ad978e4eb45d952bf8b6e1cb498292bea7830cd42db8b5910b6215c5e0864f1cb22eeca3e93d327814eb63e79413275a24029e0cb5910b62f2442b8bc70f2221745ce864f0b2a119c57a89d7191e279c9bdce130bc2219219acb5910ba2e7442d8bc910ae2f1c5e08b7f187239e42a18a23143a3914633921b171e340c750864f0caa2ea442d8bc903c616f45dd85950db6119c4fe833519914afe42d885728fa11f45e08bc70f222f243e7885d173a1cb4aff965303c63bbc5d4507d811e41f2207c025257d014e029840e9cb7218472d52dd92924b727e2ccad1f891be62d086f8a61f16a498747d78da61f5a95ec0252dd503ce5e680f2a2535b14b4640918da60242504c73526f521462a98850940b1cec89448238db6208a0d1c5af034504ee3979638826b1cbc95e40d190b2281203cc0d100f103f609d807881bf04d403c40c7818e01e2065c0cb00f1032606480788133026403c401b8036037a00cc01901f919365bd8b4b0c9a28229decb210c162c729d5c51716c54ea6300962c8c73035431c84610af54e9e3328e82a74b2cdc5c28b05017e3b7a348c0110d2112463738490a743004458753998c16003a9cbd65517954e4e5b1854316bd4e4667692b8a70f2eac5b781a716251a463488b6a9c4716a471153538cca4d4a9c2c7371be14dbe5969365869a2c4a15cc42705721082554caa917594b369668b5d15522e0c58a8b472c2a2e4a966d2cd0c2a54d432d9364a59b4ffc9668fb70cb6584a966c865144e271c50e8c6714464d949b792cd1c7d4dee39b868b1655350e52a8d5f1a864cba066d61b019a0c829b2cb4b166a2e0c9019364a6df2cdc5c98b4d07ba4d961ca89a2a6ab15042d18cb4a697115cb3952b3836e4aca19dc5bd06754cfe1a78351165200f4587533d80be327410087630e0505a62798421083e05a414a8064a52f15f434f8651252e50aa99cc5a721b63c1c41486af186a06a427c89231e4611c215cc2b9271504162d38a0b020a319c15853358e960594747415582aa056c414529790b22e6a777c6051ddd00460088b9b1d16026c2ac92971681004600892979efa519a008d3350bb63bc45e28b410022177c745884d227a1cb494b8ba6a66b3df4aa148a590b222945cd8605174d4afe2f785ed029a10ac600508fa11e026a925c57d16d6176c7458bb921be215c9d38bb116ae226c45886d3178a50ac8688a2f045e4dea018c3d30061007e32d899918de3bd46338cb513823c5c78a82b1003d47de17b81e720bd41f64cc8ef51286288c2f685ef149e1334097839f20f946b61de841ca34306646104ec592e625ec49c88f91806015461486571ab7154485d4d1581ae46b267bc5cf1d8932f65d28c3f8fbe2eb25f1c5cf260528fe3b58a3e8cb332dc32c8af4947f32f42514a078b72213232cc64f08ce4dba28ec4a30b9e00b228ac5d30059128e04d8e8b01b90f268d08cde81bb0f2475980dc893b170c98140dd81ba40ba206c9eb184d0f2606e885910ba2154206851d07911036206809b2306215442c8be6881b103445f80dd10b2217442a8c8707934ffc68a83c92d1212745ad440d9936026a1e4d3ff23a21034a4b959d0daa492c1e48395167645dc59b43c995fe2d4459891f728aa451206ec09b0eaa2164247802d07920374b2995ff092611dc9ea807881bb0f2406e885510b2026c247875510921474464802d0b3e217432c85fd2726281c00e8321257e0e1c2778d5b0819037604d848f0eaa216428a84a300c203745034659879202bc32c8a0797c601e232cc0af0792147404d802d0b3e1d54247885910ba215400e8321147e0e1c04096190819147604d84c18baa00b2251c859098614521e4c09b005a175404d8855091e525c42c885d07922e0c5d68b5d176e2f2c36a82ff190e45dc5c943c98136123c42e885507922d445ab8b5316b647dc3e789010cb6321c5a643c981360f240ed8099005a167c42a848f292e1c2c42c885d0bbe321c2518ef31a5a589c81f84c12d12127658994310939130651789e7191e0f74a4b959d10ca54d436a87cf23ca58fc1b686f504d21fdc2a0802919962c0c32c8c308947288c51890ad17ea50c47f68dfb20cd1036a4b840d175a2d745db822d17962aa4b68440da92e128c206942a894742b45188a2f1a5a323c529948f2d122c4c24ed4f71bb22e42206d43110ce2874633840d0cb6419c5fa8b50881b2d34a9a87cf1b2d0f2661f809b005a167c3aa884910aa123c3df949710b2217418f8f0506460e1c05a80af02d60f2403288bf19ee582c20684190926128c643849d140e4cd432794310336219c0098a2309823bd427a851d0bfe1f2cb50881d0cb60f745a65335a92e53ec3df9335215a12d45188a2f146a13d477a8c8f138e17fcb50948f0d662e045898e291721281e5c18bad1726281c5e55335a15a28bc64789e7291e1f3cb3c4c3f813600b43aa8849091e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x289450e89eb1286054c6cf819117761f34afc419196fe150c4a185ed097212dc25d85ef025a04ac5778ab314e2367c4f58bc1178e1e44396819111aa3fdc47e8275072e0b3c3e9891d1856076c7d68bb283232bbc5598a7116fe150c39686e3204a3e1a0a9cbc101622f244298bc70f22216461c8865143a250c4af8a2513d6288c77a8a2916fe02645ce833514e22acc57781530a4e064418286e304d21e143c487d30bd21bea0c8c64f13d62f2442c8b9d0a862f044298bc70f221cb45388ab315de0f64838812d02521674131826706ea194c0c8437586ea2fac2cf88d1180e1654370844708ce10ea2cec7870f121f4c3e8910087b315f45e48853178e21645ce8a7115662bbc25d84b70bd216749b582ff07b21bee1c0839724be0e64a6d459d8bd212e425d826304ce2fac479925f11a226ec1cc80b90ce2292c35389048a4f054c0588bc910b22e7404c872d0cae06462458ba882a72f040588bc910a62f1c3c888591872219451289eb14463bd45bf8b9d066a0da45388ab315de2eec5e887cd0e5e208c70995f90bd2098c134826702a6061c50493b682a712dc25d854317d6497c4ba88d1017211442b34099978202c45e48853178e1e4442c8b9d066a29c45598aef171e15242ce8c3910ca288c5128a1d13d602645dd87cd0db6208c70995f912423e1c25d826904ce0c1c3338bec81332f040588bc910a62f1c3c8859d10b230e44328a1d1286257c0c88b9d171e1524396833514e22acc577809902a61b8437185270cc6199c37d932916851bee37186e112be0e5437d812d07b5149e2a48a7115662bbc2f785ed025604b425c93292ade0f6a04ccb2b26162f0459580b11792214c5e3859d10b230e45bf8191173a2e3c2a4872d01322c4407d8ef9088a3b3caca95c10a4e0d7c5b64099a69a06440588bc910a61cb44fb84990b3a0cd45e0961b24d208149eb845f1d9e570404c449988ae223a04cc70b10a62f1c3c888591872219451389c7143a250c51289eb14463bd45bf8b9d171e15245388ab315de02643c0832126ea13b42ee8ba9179a19448c984991d92367c4058ccb11271b8c3c245dd915a447a293cbc101622f244298bc70f22167442c8c3910ca288c6968b7f03222e745c785490e5a2c4407d80331df21114aca87050f8a13b49278a03095a56042ee88ad1356224c29381af0d9926ae44c864f1c191e0605a80c901f6292a2cec19101622f24429872d066a0da42ce8bbb13ee1e04a6f846119e65654382888f2b8207f403c8578929701ec74747818b3a2eec0c880b1179221645ce8b8f0e5a252c9e48ba88df7250c4af952d0f0217ca1edc2ff11aa234447e83db0df5252e5118d2d08262c4440fc5d1260916760c880b1179221645ce8b8f0a922f044298bc70f221cb419a836914e22acc57787cd0e6e1b6c595930508c217243828ba91ede080c3288f87143a537a280c1fd00f112663288549135506465c78bc101622f244298bc70f22216419a8bb3152a1b540a98859173a15245e08853178e1e4419a836905fe459449085ff1ede288c2e492a329be15cc5b6845d00f9054e5ce8b8f0a9230e490a40b18e5a0cd45e080b116fe054c5d98bd1152a06445c7854105fe0f7440f8b9d10aa2f1c3e786d506da22120c8c47d19be2fe424587cb041e2ea45fa8a31146a25644e392d901c61664660859d0b3e2c443278e1f021231ec20586b282a702c45bf872d066a2f040a98b2b0e6e2eeca1a819110aa410c5ce814300c212645c7847d2c36284224cc7cf17ea28c469686651c1a2c449eb934c891711f42de8e968593081422f93d683232f1c396888102a62f045958737177602c4a1a8b7f066a0da45388ab315de217c4fb87cf0f220bfc1ee8bf5103a28c451785ff12b241246478d1324c60e1c0c895ff08fa2e3c2a0836d0dc6300c07692be832302040418d8b2ca60a24a9185fc82a702c45bf872d03221a2c5dd86db17821f5419a836914e22acc5778b4305f2054c5e394df0f220e545118a25143a3a9449089eb18ce09a48328e131fd628e428090b082a70be442a8b9d0a8624840a98a310c9e35ec3328daf171e2db42de933d185a050a0c8c2310dca02c45bf88810e5a0cd41b48a7115661c2c0c887290e46083c11287cb17ea0bfc1ee8a31145e256464792d92652038c6c994df2092167442a8b8f173a49ec07686e3180627843a141918e1608c437280b116fe1cb419a8a7115662f043e7847d0e862e3c4f0854108ee0bfc5fa8a31209224843718c0301324da40fb82230916095a058c8810e5a0cd41b48bc10f9e36345c7894b0c9e29ec33285c9173a4c1442a913b0592188c5e88a95178e525c22e8455259602c45b6950d29aa17f403e8499032235d485c4d8d8e5a2f042db930517a2363472c96532bfd252e5e08d03145e279c6478a3112b21f3c396833506d229c45598aef05fe252c5ce8855178e537c3c893ad17663a0c11f88670daa47946138399124209a426895f6a75b1cb498284610ba21c14588820301d22cac95fc23925b1252e6818a310afa22041b485df257e2ecc982859f0ba2252a95fc5492bcd0cd65388ab317822bbc5ac885710b621745e38bc9173a1f3c3c88335257e2e3c2a4921b0cca28c45178c8f13ce4eb439693c1260a2ecc74188670daa479461386110c1e09ec49084bb11e2) (ReplayFast.packedGroup 6 0x42ac6358351007a31224d6c5490c0a26b42c44c3398661b1a418c8ab1061037643080dd068a59d262bc82d139a200a06ec86101ba31aa199c797175d037655a886118ea191c1998c8101ba554c6c98587092e128a06ec86118ea191c1998c81156a1d9c3c682ed117a4c0c62b88352062167c28f8c7b01ba18542c3865521c531d655a8c751d66554a63ac86110b2161c1ca82f91b2631d46404d939b260d546244c7590c221642c38c5d143a250c51186050a9219449b1892086671a7c4308c751c4618142c383430f2e0cca711cab50ece0e543c68e8525161f2caa988bd24e5364e55a88610b8e488445190a10c8d36365528ab48c2f008c1ba433398922ad43c685ff2812174c2b9927500da42ac19986169a8f230460d92051a8d35fe9118ab49aeb0fbc9ce4d479836004c172882c857f0c0415f4d2f83ea34ba2ccc5990b2a03dc70f4cf9983620ba676c797174531d62be8cec98d731d4635917c99db1e5ca054cdf8cde39a2640c797171131ee3cb8b7898eb2cb4635cc7518d6525c1a7941d2ce931d6a60917d0f2e54fa635d36f22fa0d34624c797161531068148898985b1d3c299882a981306bc8e04bf9a7d254448144b4f85d2373202eccf90fd20172526c1b7118232c2405c80b06ea2d641a28351149a51625a5c04310292936598803d15fd202e1ba880a9357119c9e54527817e3b621bac3750ea621245268bf924722d345a789ab16ae149c5a588a7117e2d748038b5097f32d3c52689ab06ea2d6e2e18d0108fa22fc0de802d00652d3e5a495fb149b3a2c1ba49ab86ea26ac2478b30935735fc4d58edb06e926ae2ed8aff06ea1d344d58375091e4c624bec5cb191525c62a48e228a4f28841ba420783a6081a1ecc47d18910dd61ba85271696026c5a7875f07b2182c3008b5b242e2d4248ec6551d6224721ecc3d9169225c4afd43d986ea1d7c8d98527169625c457f8b510b5e0f641ba875f01362d3c5aa95d91aee2d745a68f79222e3e3a4b8d0df06e90f661ba875f0a4e026c5a78b4b149a2b2c5478b571bda0f645ad860b12e2040c2ab941d16ba2af45178d3d013e352cb5749718a4e2d2c57f897d16a216bc04d8b4f1bda2d6c305837507b21d7c5fc85c326e23c244b88b5c97f3149c5a58aff12fa2d442d7809b169e37b45ad837507b21d7c5a692a9135731445a4497d9a960dd2423cced1b4517e63ac8c408b7322fc80643338ba60cca293ca1b06eb149c34383748a4f149c2dc8d6706e916e62dc8b5712fa2d522dccb190a4e0dd404388468a4f149c1ba85b91632211ca0e85f8908f0d3457f45b98b9e4c0c66d95cc892f16e424b45f9868e2d22293cb5521ce2d6c2938855169d149e5aa90e716b6149c5a883750bf222c42e5884716ae2d543b5897c8bf3172c638452796ba2d548738b5b16ae1f545a9872f06ea19544418a311c8a149c45985cf190231aa293cb492bf62d5c5aa8b5d0faa3df4a64443b8caa18042a1872f1f1e28c477a8fdb0ac10dd62fc8aff013626ac5ae8b5516962d3c5a983750876167c2d28b4d227a320c9928b49163251dc5ab443b96aa026c5a789ab16ba17e45a98b4b15fe0dd42a186d3149a2b2c54785271bda488c5ad8b490c1610ec43292b7243a1eac4788c07005628c48b58abd08ca19ac63a452795fe2d745a5854316a61b4c5268acb151e2d5c39787d50a4e2d242329477146228bc5198ef31dea39144908a731d8e338c7b68fa90ac6158405e8053234d149e2ea852686eb2d4430086550b5e2d542a186d3149a2b2c5478bf91f3245ac158813f11fa37b40158b5b14460dd25fcc5af0caa18042a18a31145e28d4015896114e6271c48c915f034602c4097497196a22d2493f8abc8bf326ac5ae8b5516a625c45a485f91efa2c64a3b8d3d0eca2d5a2fccb4d16aa2d4c5a5809b169e26ac5ae85db0cca25c45a485430da634cc4578b3117f22d6c6f68f7d0bf2492a5fccb5d16a6293456590e725ba1d946208b509357026c5a78b5310a626ac778859f0bb6170c5fc85d516a12fe65a68aff16b62d2c501817d16ad280e328860b1b06058a4d5c09b169e2d2c4298b5b0c162d545a98b492a4e2d444d588a316ae429c2b5872f144a289c76389c71406320cabd4a038b3e176c2e18aff169a069c6a349ab9692212c424859f0bb6170c3b28aff169a15ac0d38651211925f65a487cd16a61e3c0488b1892eb176c6384971a83a176c8738c7116b5247632a8e9a920b175c29892e890172d241a58b588f031da473046fb98ce3e6235fc5c3190600cc6808e530ea611f40de86bf2585149e6388ef121ce2d6a223c45112fa14a221dcb4b0c16150c4028a23143a289c77a8d2d1286271c5258561088a11341ec85ef0bda02740a6843b16a24ea4357812f09ee14a44b8891a88774c949148ed516990f663b283d916a24c942ea8b4d1e1219945ae43d98caa19445ae8ee316990dd63058da880430bb429e8769002a20d43d887b9199a362471981b50a36410421182c700410b3e1a88afe81c3473c0708c08833f0f5c78941798fba0f5444241538cc205e435940b18cc2067a04fcc6f013e292a04ccbc10e5a02c45e4809902a60b3c0c8822715290cd66d5914921210b3e3968bd1032316dc982415381322f040588bc910a62f1c3c88859173a0cd45388ab315de2dfc61c854310ca)) (q (ReplayFast.packedGroup 6 0x17fc2e796670ae52a465c18c1f1c462a440df8b2e95232efc42a856d1fda482c1188a909fdb2efc5e2909b16e23fb45db878f01213fb63af8a069c47388c5c14eff98e244aa711c5cf18e2589260fca211705039e07380e517d906ee45983bf083e109c0c6922d03750a361468c1f1dfe388a548cbc515222cba6e3c1bf1b8e44aa77fc1bf23d644aa711cbad178a47bc5e54c1f8aa65934146875f176e2f143c78bad0aa646ec7258bcb0ed62cbc3a98bbf152352ac42b8374851b2a445e2879110c221943058ba110ba56cc146456d8ada549c7d68c1f1c4613045974e238ada549c7d6954f0ada388c8d94e579f5a15b4a938a91a28e2f2a2b6c56d1c563eb45c98e232bb238ac2b68b611c1e38ac77f856d9c46402c430856d1cae15b47d68c1f20162184548941514f24004715870b144208b45548ddd17065084511908d1dea2e846f3885d147e02d487690df259915b660f8a912002402c7158fed1f5a28842b68e23183e2a449268859201640043858fad21c642ac85b456d90b228847e1822d0e163df49ff856d0ca20d245835067888a147c25950019522307c833924d16ca3df4af84a91a016388c54890e32002419caec8b64a1c71e447f650019fda402c4308e2b183e3eb48008a2110b229e455d85df058608b4554885d1bba2e0ca1083751446289417f8e8b1dea34b44f58921162a379cb3d86e30ef61df405b859ca003402c5488e2b183e3eb47119001216f2e84aec8b62a0031c2c2a490011d4e42dc4538e8b14a22c042d4908ca16f15243858a79211a3a2c2d48b14a00319442a48e4b10a2288c17f8d2d06ea216c7459421200142ae2a48a51216e2d7a548d0ab152142de2d0908c8adb15b43c88a41211a2c1a805cfad2016429e42c88551795402e71190a71e7e307c7d68e2323d6402a09cd0db02722692853cfad1796388c60f8a21173e2eac2048e8b2bb22c4c4b88b6ea11b19446cd88511d92288c18183011a5a332c2c44f098e0a074c8104e2b9c4631b260fcfad1fda3aac60f8e231e7e38aa60fcfed1f5a3aac7118f092bb2307a784c7cd1fd9307e7848fed1f5a3aaca938c1f10b242345cc90ab161a429c4b88b8a8e233f8c38850ab9c463482853cf091fda1f346439426a11b307c30287cd173140c63478e589fdb4e847d68bc51c4657647f650258a863ee27f6c34916d53eb671187cf27423c4c5e1834923d64132789c7cf11023eb4789928e9f5b388c7d687cf27424ca47f4c34d16513eb63e793a11fd22e340748fad1fda1694440904f10c2525c711902510ba42dc9038f8b25094096008888106ea578c8d993109fd31f3c00886bf1fc93eb65108fe49f53196c91386b3101238a45118dfa9c8f172c8a04e239c461d4c7f24e239c8e214c7114f1386864e82784cb6b0f9a2da276dd3a106862d0276cc5d326663452755c7cd177d391e39687530ebe1dac7f28fe31c56525c7238bb100224e845e28b29177200cc3f187e110b2549c5cd8ba704323aac42d83751de2167c2e785c32ae608b43288dd89d572e9c30293a115d62abc5b58865034e288c5138ef31a5a39144e386ef0826339c2228b8d08ce10a423785c30956260c28f88dd0cae1ad2723c75f0ea638ac7f2876b0f9a2efc5d788592a4e2e6460f95471de2167c2e785c30bb62decab98a03161938ae5de87cd1785388e5e287cd0ea62efa6e7cbad20ce2fd26c6c7470e0135fe3e78dba85730efc15c831e994f0c8c1028ca70641355e406881504fe0a9c469498b8ca2196c4c54c939f1e391c67147078136156434388448ae3413423243c59926210a192cf0f078a3c3c10283251e1e08143208c9d0ae21c1a290c6530c0614843574cc19982171407b8e2b0b2935565cd93a1231e2d0269ccc69088228ba676c61111e13206032930d0d8e13a42b94c7b8f424a8a63ac0dd10d931260d78012956b0d04aa548ef91022cf45a087a111de34e455a8fe9227a008a55ac8810b7a008a477cb3d16822c5c39e8a23198a23bc2cf88430b862d0a477cfe911022c5c1a38023227a2cca437ca2314623e6447748518c0a1524764877b22c911066678c8f0dde2194222844081bb21846c9967501ba363462440dd81ba0d24aa9409f8c16027a323c86f25f2415c009411188ea11e4022859f0222047408f80c9035a07d46aa8d56866711d475540dd81ba218463a96751bde2ad206ecdcf10c231d4b3a80dd18f6388c04d85870a86182c6bf8ab5117a3f8ca0e8c73189221446408e21235503764308c752cea33b44308c752cea0ccc32390ab01ba3b5642d8374866742ac199886118ea59d4711809b0b0e31ec6bf8fe30fbe150c8754d7f90c231d4b3a8ed519db35fc6764ed590c231d4b3a8ed90c8e2ad445e865b1da93b6655a886118ea59d476c922319d93b6643088590b0e2ad463a9675117a194476acc7319010dbe23a845522e505563288605141a282c50a8c8f1a4a271c434828712c2169c2a4858b02aa20a4a8089670bde05dc0528dc106de4ec274dc8c105da37326e7c8611b9e31aa734d30d24a5373629e8dcc9b9f2ad429e8dce8667388c1994dcf956a0bb44608dce9ca74c348a148318a6a20c2711ce232aa621846c996752cae2ad2711ce23067e42aa711c861156a364c247967492f325e450e4d9398ea0d2caa94d758d0635d263ac861068a) (ReplayFast.packedGroup 6 0x28124bac6d511ea23c449f88d5085636ec3c487d304d5238646d88f11236235421591b0902726f44348bca89f30a5c0b58064842f068c10b88c909f2399c42244f989f2085c47047dd9f5a2404ace47a3a0a615aa27cc1a301363a2c4224217842e3a2c0d18844857b2d8415e95ec898b220c26288848877458c5858e0d1711085e34f81a30afe281c04d92e315d210ec3ee87cf110628c45178a331c8a323c4b08ec712ea29d455b8af3165a2ed45cf8bbd132a5a4416c88cf042e204c3d187a509f2010c4c7899111f2301c306812522bd25d695b8a6312ea2b8c5cb8baf164a299488a923d0c161cdc8dc8813215e17b23eecae9140e026c5cd8bc30c163eb45e18a0712022ec221dc57f140e068c971843b07ab2ca41af93a0842f085c3f583d51e2113363d58be928d910ee2bf8ae9140e068c971809b0d3e28b452393ed164e2e645348ae715562ebc39e866b0cd21e844ba8a23144a287477a8ec71286233c6f887dd11f22fac4c78043089a133483892490875291e2bf8a0703464b8c4a494ac945b15fc50381a3285927e66ae9163236a19944a48b9e834756cc0d1497592921e849f68864887759a42b3809d20d5068e503857f03461d4c04d81bb087610246e28ae90e5a525c7408bb517862e7c5de849128263f6c518443b9b8a372c80586550dce25245cc41bb916625d40dd83bf05720c7c766807f2715068e6368a071f5a15fc8f5843b1d164ffc470885d06ea068ca1889f925b5068e9ff8a07292e3eb45168a31145e28cc51a8d2d1d8e271c4fc8a75156e2cb45da8bc317022e44a7b8bab16261cf482c81a305aa412a4fcc9e7191e525c7d6959d284a21941c395352aba0c8461592bb016a0dac4fc873d181e2c72516c883140d2386503857f08763a2ca4b8fad1ef210247418a468877026c7bc949715d237146ae84090b423a045da8bc3173e10ec5de457f940e1d7c6508f9b21be35dc516857f23663de420488e11e163faa470cb2d17862e045898b9f17222ef43328e0d1dd24de22bfcf9b0afe35dc516855f0ebe586c65090df140e3eb4ad988e108124ffc7bc8a431106119c2438a31145e59646968c8f0b1221945c84a2d8ebe15fc7cd961b1aee328486f8a071f5a026c42e95b311c20dd45218467090e59645168a4797862e045898b91175603a48034a2d945a291c94a8b1d069a2c0a523cb23069a2c22516d281145915fe7cd857f10ba32ac1ba457f9942437c0198f9b0ebe281c7758a470afe56cc7bc84091aaa39fc5be4d559f5a3de46aa88829dd732847758b81173e2ef42a193fa9dd732847cd8eeb117e10245038d772001402e5cd8655174d35565188a2f1dea323c73c8d55174d40067bc8feb146228bc77a8c8f25d639e49d08b7d230e2e32775cca121be00cc5038fad0ebe40ec2bf8eeb166a2ce497e8b370c164e9a775ce0b06ea3fec2af8fad05ee4a0ca538eeb163e477c5c54eeb85ee3bac07485a5010a477c5904ffba7422df45cd9399171932ae01184af19553fb668e92848aff2e7c5e18b8117222c4c90d85a514623bd46968f1f0afe3e54204844523cd291e3af8a46898b4d4c2624f9ba1be2112785ca31145e34b46478e792c4d3bfe29b845f0965388e7cd8b729b8f3c1c2d084450d5e578486d4d8d946a271c5188d2d1dea3c1c2d08cad24863fea653cb29069a2c3a650c75f21be47ac4224c1f983e058a503ca07225521f65c18b9314f226944e0967b208a464c6d286b301c603b483e819d10fa046a613c4eb0955307eb378a22940f281ca0e81be940f2cbc1a68b14933b035c65344a5a36e06fa149d5eb036e109421093eb052601940b7816b0da212944ce44af917e008a15ec66516c50a363c88e80837f2f141468a231de60af45a384af037e2cbc89c8dc7176d274645f8f3a895f12bc15e8b47051a288c7798bc513a20c4445f8b2f194244e45db49d1857a2d1c5b88f0b057a2d1c1a18f7d162912be15e8b47051a28742578b2f0ed627445038a1b176e28fc17b86d5241627f24e8c4af165e0af45a3828d14463bd455489d1176e28fc36a91bb1ae509565c993fd2326111428f825493a3437c6439288895f0af45a38bc5051a288c77a8ef322722edc50d8aa921be35dc94442bd851a28947638a231de62f142b682bd165e12bc5db873d13a22f2c548d29304763aa24e8c9d1057a175471149d194f2215c1ba856d051a28944f58bc5095e2edc615826310aa2e846dd84bb157612dc57b82691fee0af450e8943175a2a44300915f1ef2170c77f44af94360af4597828d144639145e284af26f22efa257cb83057a437c0198b150ebe27448dd8a47051a288c6968ba1178a2e4c2d28e0d01d23de42c685d52cba119c5e584af0c165b4a4e8cb8321be2c544b58b930b4a08b48538855057a00cc3af828d144634b477a8bf327fa11146c695950f8a13b44e884ac857b468c6438a3f17422f145db8b9319061a1c0df8f7d0b3e17545c18bcb162a280c5d6428d851a2e0c60f85cb227a1a1c7f68bcb16e22f1415e8d13073e2edc3c7886502b61b5460f869f051a2bdc53c8abb0ada2cbcb25873d13ea27cc77989e72526521461381dd1b82426425d85e318060c0c4904fed851a2e0c7238c1e9c4744f489542bd851a0af260fc28d1706286c5e2828d15222f2c5d68b83176e1efc0b18da91742))) (q (q (ReplayFast.packedGroup 6 0x40a20ecc5fb03b2323c1ca8dab128a0be44b3877726c117ee0ec8c8f072a21a46d584df10b2209c17c8a5115262d8c4b384958dc61e7c2fd41d9991e0e5443485ff102622a442c894510c20be461393ab16c615242f28b6106fa19f42da8c7d079a125436581d90a6a062c8e54c27991e0e544348859093a309c1ab8c38984f323c1ca88690bfe204c4548c270cfa16d463e86cb03164bfc8cd4c2790b212741ab8b9d0a922e3a5f6c6d317112f8e2e08eae956b2acc5388bec942f35d46a349d18eba49ca409c859093a323c1ca8869068a3dba2fdc94520561ddc2fd47598bca057c0e2952c8bf73fdc1c0449d8eb21a5a0e4c285273e0722138c2710bf6323c1ca849d1742293c5c1449d84e2323c4309527093909c63ac85fb10b2281c28e87590bf621645db8c8f013609c46d587a1067e2f147768b7084e31d642fd8bb7191e204c1388bc49027174c58a8a0706922f8c5b84759902621642fd8759214a21842e78a07155217644e88e9c914b594c8d04813872a17ec3ac88132a4e218485285cf0811204e6478c6f10c22e8440985cb0b7e17645c1860b25111d6642685fb191e0e543ac8761140e21a44258d131149276e1848ab5212d17ee2fd8697991e03746d545fb9436323c1ca82930136285c2fd89db184e1a5c8f988bd253a2e8a613cc8f0dca17ec1ca942493b717ec50b8293191e0e545bb89db0dca50924edcc8f072a026c5bc929d117a43a22fdca17117e0a4c04d8c8f0bf609c44ed874d0eaa4e841ac8b288bf7285c45f829301364a7418491b30e9a1d542fd4a1785260cfc647886106120da4937809b191e0e5492882cd9a262daa149c33f191e218414993ab1d3d0a4e6478a17191e0a4c16688bf072a4a7461382712446323c1ca8b7d0c1637fa613cc8f149e2de2166c8bf191e3234af5929d0e9a2e5c1388b9a85270cfc6478293059a2e5c5cc8b63142e309c646c343160d309e45f95eb1cce1d642af8fa71735285e430849d88123a7a166c293067e323c1ca82f906120da41668b5f16f22dec24e875921422ddc646855f1f711276440886110d253c41888408859b323c1ca8a4e8527323c1ca829316f6293c5cc4293867e0e5417c89490da6259c2af939305262dd45cd82cd093a48d2166c953199e079c39982cd06310a4e647854316fa3a7c45e85430abe25141ca886105f20c241b484090bca170c1be9303079a4ef41498359160526f66478da3128a0f44685815117e2137c17c87fd12ce1a7c2f28620904f209c19f8ace904f0d14577882715d623fe64790e0904f507437bc343157d1ba63a892728db302d418c81db22ad072637481c88d430b9446081b72316109402b9376885f018c02f864a861f10bc2f690db099e10e427f8451203e11c20f4c47d1421060e7598a068267148c32986ae81cb524c5e28bcb09ce1e844138a0d191e03945548ddc81cb2f2c5e284e70f422eb4a498827141a323c6cd8553141634945098ec7199e285c5e4873b15ee29e455d81e906120c3c0c18b930d4220dc41c86d911d2219c2ff861b0c32545c58a89bd0dee3c84222897312f615e448a91bd00aa02d4072839711fe162c0c08132937b0a0c1b291308d432e4c3d085530e760fec57b8a7927c21bbc2229327162a23a4433861b05060d94350418397961e8439d85b70daa1bbc22281830ae50c3e5e48bad0b66428c4da8b1483d32f14a4984e7104e284c7638a0d17922eb45a381e9137a40120f4cbcb178a1e846478b470aa6333c5e4873b15ee29e461381e9061d1a8630c88f11aae3d2c35094ca984f238c37b886510ce1b5c30d861907463d9a187cccf17962f143d08bc90e761b9457b94bb25261b5418749bd84622f2c3d08c8f168e333c5e4873b07f62bdc53c88651f3a4a4c30c86ab1aad209e5e4873b175a210c73285b321462e0c58a89b52941139e5e5941509cd19262db933721f615dc544803300f2019423a8c268a03323c95a44e7976e2f145d68ca109ce14045c18bcb179236dc7328e510e822efc5978eb7293d14062738bb719422f2c5e28bad0a022e846cd8a23144e34b466289c7137a167c85190fb151219246558826937b2eb45e28bc9179614045d08d9b1446331451389c71a5a2edc2738ca117be210c5df87411da25a3c9c18cab00ca0d744de8a88904f2f245d68ed1177e2f7c2d990a3162a4cdc5a388270e0132ae5d08bc9175a13cc27690fb17263de485193cb23f21acc421846702121cb425489bd8ba22c52280cbb709ce32845e58bc9178a26f4280862b10ca15cc511859f0ba2331458a836517be32ba4decbe919e5140665087c517d25652273cbb7194226f45f487011956139c6e58bb719422aa42ff90fb172626f42b9859f17962eb430c860517922f1457b8a791e0614045df873517be1b6c5068a13191e279c60c90dd0f061554739898509fe12f2280cbb717d21c1442e85730ba215e45e4870b111e3554118850129f1372e5548bb7194217fc2b985d1162a2f245e287cd06ca355658a8caf86ba4e0a62fc84318be2052655c7012b2a1f12650cca108c22aa2650cbcb29262f245e28efb088a11846628ef5175a2e0c2d685691cca394405a8741177e2cbc876949e97d31d248e34ae788c20c942bc80d9193a32bc43f4a47a03e113a516c6572751281623784ff0a0a17b23e8c5230fa2) (ReplayFast.packedGroup 6 0x19da37bd5c512922baa34bc5fb158621f46438aee87031a5c44085fb158621f4577875511f62b5c37b8ac7109a123c575875915be0e0444b8d05137d1d6643e8aef0bf6130456146f78bf62b0c43e8aef0eb2145437b4759867e2b3c47d8ad70eb22bcc34b85fb158621f4577875515a629ac56d885d1596127451783431a8a2afcaf58ade94d723ec56b833f159e1d6457986970bf62b0c43e8aef0eaa022c047860b0cca003c55f95eb15be16848c98cdd13861f2c6968f551f2923ee43e8aef0b8621f457785fb005a2b0a3acc6970bf62b0c43e8aef0eaa485c8f5802d15be2b3c2cf885715960f443ac8c8715ad1d66045808f112e23ec67046978bf62b0c43e8aef0eaa2bdc34b8f3f15e51a5e57b887d15de400c57582c310fa2bbc57b952715be18145358acf0bf62b0c3aa875915a631b456b89710d2e2afc3d090df15c51d6643e875894d72bdc43e8aef114e21f457785fb19362b0a503c47d198127ee2db8461151127c629a89cf0d8d271631a9160937b1da429e8e612052005474d82ed0fe6004c0d78c0900ae1b324dbc045036e3d1c93b8197032a394c173963c80433a6c01087b71341254e3e5801491ff28bc62648978ca2196c161487d868a0d441a58ac7157e2b3c2fd803d1585209e3dd90ca90271d7467741f385ce07ca36cc3c1248d17ee2fd86d88f57226c57b45fb8f562bcc6f6856d0f562bcc4138af711360b0c4098adf00ce01a4025806b009201342fd8df51bda2bac39b912713ea27ec72289c710fa3904ae2487d811e403481d8ad323262b5a413c81315be019c034804b00d6012402685fb1bea1eac5798ded15d61cdc11888810faa449c4f88c67104e2b8c2bf85cf21ee2b6c32a8fea904f019c034804b00d6012402685fb1bea1eac5798ded15d61f5439b912713ea391472048138baa1eac8a08af28f57019c034804b00d6012402685fb1bea08c443087ab15d61cdc1a08ac710262b5c413952715ee21b410b482795d6019c034804b00d601240268df515be209c56d82c3013621b64a48a1b15c5209e046808b011e181432887911389204e3d58aeb00ce01a4025806b009201342fd8df51026549c41348138f562bac0338069009601ac024804d0bf637d4409882795ee25246bb8ae290272b7c44082c30c0a1eac575806700d2012c0358049009a17ec6fa8737011e35dcae287a11e4e15b43d5c347159e17ec045808f0eca46cca0e93711dda576456f8abf15ae173c57b865b0136157c98745fb8db23a2c2fd475994422bba36cc34f15dd1a5e2d08615222254022fdc34d157d156e3a48702894b3d7442144958cfe4c4a1c0c59f15be2bdc9f7865b0b862b5a1aec60512e10b7e5cf8f9517210b3653586b284ab0954308860f11e90956434886507421eac47a41d985ce01920dfc065261a331a0a0c4a50281060e4e58a1d255d05060df8141140e4c0cb1281830282281c3b3963323762e846f68aa917064c0c5b88bcb175a29e455d8af7020609545a38d3d28423de40ec809f194621f212ac1830282281c3b38ded15524c0c5b88bcb1b4634f40ecca27138e288c77a8141140e060cb198ba1170637b45e582551759060e5038cdb140e050498196248283176c0a0962482a3123c4648c9a8283060c0df40a18b92491a002c1d9000a12745e48309293d001664781410462028495a800482830b340e483091f0102861668c8f072a07244348dab0f1a25144a982f906d208c4002861b02a218441be835d06ae2d8c5808b5f16ca17348fd82df27e5001664781c91b560e5443484df01420a140138827128a0be446d891b092a0f841e88a9302820e04002939a892b02844a29091038a0e02166cc8f093a07246d5839510d2137c0508285004e209c4a282f915662db41e890911a1607140a888db1b8226dc3bb896720720e0411889bc839312741a28ab3039202844a28c8f072a36ac434855b07ba42440e2838104621ddc0508027191e36ac1ca886909be0a144138dc103b20be4184849512ce008c81c82cc8ab7127447f8bc1128a0e5443082f906120da40a4861b02a22ea41be88c1036e0f34a6e43818142323c6d58285072a21a426f8827004e424a16fc6d92275072624e834527ed05663c68e9a828302846478dab050a0e5443484df004e209c0e48cec826306dc8c58535139a20cc4e78057243102864a982f9072a0c640128827128a323c6d5886909be0564050855b11b6246c488814106ba259c3bb837b070205fc04e82df026105066478dab05f202840ec849d128a2f244b383dd0281156e647879f1b55028634b895305f20e5418c8c8f10d236ac24e88270f3e02842ad81590bfe137c05a802511b62444062835d1fae2dfa16fca4f01890b3634f90988393323c1ca88690c2236ac26f8827128a0be43ac81c883b3323c0ec82df0bf60e541ab82cc839307244b345fb991e0764430849d061252da16fc49d03b20d145e08813072a0da44568859191e2184184879110da17fc61c8343162206dc8a185cd2052225c2ba84250842035416f83ca892b209c64783951b5621a430884952dbd07664098c8f1b561e340ec80dd0bf622a41848f7b05da1d74418882d0fea004c1f7920e892b137c4138945072a0be424a875912cd17ee64781d9072a21a42ff881310b2127461c88a906862c440db91432d2e)) (q (ReplayFast.packedGroup 6 0x1c5e950875d04061a5a384c5ab0b222a2c1ab8ab30e5a1cd439c8731155e2a1c553820325421a5e9ba87b31f4516ae549835706962aca2c8c357068a2aca1b0c03700721cd4aa4435786c22aec1ab8aa70b222abc45e88bb15262a8c3ef86d3006e00e438e8c19146636bc44183750caa217454f459186c22aec1ab8aa7006e25243ea8ce3156e3064459885714662a4c6d78a8e86c30d5c55386d306162a6c01b803910b2226ca9388a3153e2adc5518aaf0e5e058c5118e451c561c5a1abc30b1aee2a6a185c03500720d5c54f854906161a5c55d87090b56549c2c88aa31a5a270c1b0889b1146229c55b8aaf152618143978737154e2a1c86f86871506393c54b43618e120d8442447098d2e2aec1858357153e152401a803915661cd439c8731155e2a1c553876d156e21f438487b5112e44842c893cb0b46193c5518e69152d225e1858ab30e622a9c39a8aaf06ae2a7c34b8abb0e722a1c3b68ab710fa1c243d98549134a3ee444b82f71515225e101926690fb00e445488ab15462a4c9e585a70ca218144d689a51516323c434886d870e4a82384c76d156e0c2c3988aa70e722a1c39a8aaf0d2e2aec1ab8a9f06c21c246798a968e1315f42d1817b0c1626946378c8f1bb6111438482031516368c8c3800515262a0c547927305da0fac20087f32c7a39523b6c69710a62aea37bd08304023c3a34bc357153e152401b80350072199437b859086170d5c54f8549006e00d401c830b156616ac2c889a918322b822d5c6650ca20504a938aa286170d5c54f85490afa00d401c915b152e1a5c2cf85a70b562a8c541876d13ae277466789290b22199455d886d154e1b4c43e933b088a225c55b8c8f10ce259c1c3830b23322a2a44bc6370ae521f66c98853156d21b62cf836126091db62cf8361006e00e46739305154d1a5e1ab8a9f0a9200d401c8bfb0b190d5e34b8ab306ae2a8c2d38859157600e401a865b0b1e00dc37b43578d2e2acc1ab85d70eb30d44541435786ae215455b43578d2e2acc42c8abb0afa00dc01c8357152e168c37b817a86af216455d87df0c461d6455786971566216455d803911d614f4553873119d230645098a331086220c2d5864f15064fa49088a9306ae2a2a3acc6971566216455d857d0e6a25248ad8aa711d62a5a34bc85915760d84385809b0d2e172c3118759155e215455b894917ae2a9a3accfef01351a5e42c8abb006e00e434b86f793523064664469790b22aec551865b0e16026c01a80390b22163c41d85a915061a5ca0e8855155e286c55b8949154d1a5e55d8037006a2a4c69983d31c910d861b08ab30d2e1d945574697807200dc3968759154e339c4ee892906c22acc01a86971546549c55d8949156e215437b4697807200dc3968759154e339c60c8a3313ba24a434b8a8b0da60d84559870b006a1db477b85910b521944541908f153d1db62a48a9f10b23d1455d475986c21d7c559469786c22acc3b586968def2a7c2a486650b211a5e1a08a8686c31cb42be870b006e00d401c883f238e2a7c2a4836115161bdc2cf85a30b4e16ac54b8aa315061a5c5538ce713ba24a42c8864f0cca2aec3ac853d0ed24fa47c04759907e1c2c3b68357152622b44db469786c21a5c54543618dee1c2c41f91c7153e15243968037006a00e42cf85a30b4e16ac54b8aa315061d645538ce713ba24a42c8864f26621db4543853d27d20d8454947598b462a5c2d58a830b3e267237bc70b107e471c54f85490e5a00dc01a80390db6465234bc76306b62a1a33bc30129dd17ee3a7850c898b0124692915d01da319c9aa888705620cdc89b449d8fbe5394218962e87033edc59d42c38ed249ca15dcb9b1bda2e72046c4090abe4ffc0468f1f049a0bdc8e4843a811f058c21d408d86ea2fd4517849d29b1022e57c8b9080d7105c12c825b04464cb2034c2bb10c9019e262885d08c901363d08ba2809718747de404980960124026806700d201ac2fd8ac310fa2bbc1c08df50cee2bcc0468adb0586026c045876b11d61d6437b408b87020234161886d0d2e2b5c0338069009601ac024804d1bea022c0478adf112e16a4acd408d90da1a5c56b808b011e152447d887d15de1754046475990fa3fbc577408d90fa2bbca938af7011a247456987591fde2baa3acc87d15de549c3ac8af6811b21f457785fb15861cb43b3808c923b21b434b8ad70b4a21f4577952715ee03a421f83d319162b3a436cabf10fa2bbc2fd8f7d15851eae3b3966a8eb319dc579806700d2012c0358049009a0e046fa887d10da2bba046c08d15d519de33b885515b519de33b887d15de17ec561875925ee2bda3acc67710fa2bbc6f68aeb00ce01a4025806b009201341c08df50bf62b0c046872f0b9e0a2c571408d8d2e2b5c0338069009601ac024804d070237d4046808f1a6119de43e8aef0bf61d6456788b30cee21f45778759159e0e0404d86970abe2b5c045808f0f5623ee56f8897261d1eae43e8aef0bf60c44561475990fa2bbc1c0809b15b61a5c2af8ad315ae019c034804b00d601240268df510ae2b2c3ac85a50f562b7ca938af70cca1b6c6ec47ab95a61a5c56b875910fa2bbc1c0809b15b618044b8475990fa2bbc42b83fb0702026c56d8ad31bda1a5c56b85fb01161d6456f86010b4224743d586768eb321f457785fb1162) (ReplayFast.packedGroup 6 0x2dd43288b76846b561c5c641f99076196c67083370b1506e626b8042822b0d3c01e8591163a04542cf85a30b5a2c7c59181b703f22cb411a924716520bc4597842f07b219cc59386c9129214dc5929375037110be01e81150b3e164458e85a3163e16b459181b7046a0bc4597924703f22cb442093bd085e1b2428f853726ea16640dc8b248b332ca459696930f9e3c9a217c03d164204542cf8591163a168c58f85ad164606dc11a82f1165e07e4596864f0b3200f42c881150b3e2c742d68b2303f22cb40db8235248e2ca42d18b1f05e22cbc9de864f085e210420e82cb2ba110be1e68e7d110d0bc6456867d0d9508d608a859f007a164458e85ad164607e40db85a3163e129411a8b2f10b23114456842f0a6e4dd41784235807a04542cf8591163a168c58f85ad1646129459481f9165a16941ec8625046a2c9c9ba8949164a16ae102831e8b4b00f408a859f0b222c742d68b2303f22cb42d18b1f094a2ca42ff8e7b007a164458e81150b3e16b459181f9165a168c58f84a516522c842d285ff1082319c46f803d03f22cb42528b29036e16ac44283cd2d1610722d5c03d094a411a2d2c387075a293c58c8bef143916661c383ad149e3f3458c44a58a7a4fa435082098cf619fc00941f9836e00f445c86d90571045601e8591094a04541048599165a35c418f911d016a07e403285ab108628346378855007a17742d284ed09e62c8c45c911e8b5700d418f81f9007a44740328d71016a2c942c88b1d148a1cb439d93490d9e2ca458f913f0f6e452c42a88530bba2c8c7bc8b2f13321bec2624599841200f408a8b25094a164434b85ab134a283451788430e5a1cec59485990e122c822ccc03d163a2c9439d8b290b321922384c03d0d9e2c7c18f81d3055e2cbc903833123f91b3e23e8d530e51192601e8b250e762ca434b8859165e364c4328a1d13de00d458e8a45163e44fc66f84c50c9e196ca268b228b571a5c01e8c8f0b5600d40248103164a192442c8b2f191e218458e8a45107e17fc30f861d0c2a2c8c0db85d72306491c58f913f16525a4c54a912310ce284c5058ec718ce34949aa8cdf1eb223745f58997255a301a34bc03d164a2c740818b271c0228343248859165e25245948599191e16aa324c049006a2c74522809f164108262528209064116ae6c988648413032405a803d022a2c942528591163a20fc18f81db0412389c14885ab164e11dc3248859165e1b5444f8b292d32462c6c3885516462c7c5968c6b22ee0ca460746498bba31bc50688430e5a28422eed23516422c742d28a4b0ac62c8c59685ff219516ae5928e010da61cc450688e318de16ac3c78b288b57462c59185a510aa31aa2d2cb1d164248d480c4115807a12942c88b1d107e0c7c19081fd040a02d406980c927ae462459485ab141a284c5058c6f1832319c2d29459022a2c9c50485dd238e2c8452588571659177622b95cf219a39ca08ac4570e9211dc6c884a9022a12b22d2d1891652169481f8b2e8b574624594884317be1cb45938d91028e04549a545a585fe216491a85a5164e296c5ef45a58e9211dc50844a5807a16441d68b1905fe12949ba845f0dca00f41df8b2d075a2c641de8387061220fc2d28a23143a34b46628c6710861cb4b0d85ab00ae13b43e08b290e6a2c9c5038b1f207e4e0c42c85dd164228444d58b228b573314421872d1e49169622f8b1d10ce21a43c685ff0c2a4ef47678b2317d206dc29b85d728f21b2425486731c5d129601e83bf165a0e1c25245998bfe18548ac8b22894b2c946f086d5094a288c39d934912422ca44f7913e8b2317446b04361a0821b3a0bdc2eb1e1903368c4926b27ad00e63ab803788fa17142cc4035806e00d45558a21019a2a6c01a8aab0072349454b817b0b4a0d8201cc03515561d4c2c88a9323661644549803515561d4caec8aa3006a2aac3a98abb1092288454b80cd1536196c01c85a121b634b45188591152626fc45e88b3155e2adc30a92951c0620249134591806a2aac1a483619d162a0a066cd01019a37b401a8aab0d7e00d47458aaa819b170c0668aaf006a279455540cd806a2aac066802d150d033640280351556033454983578ea60c2e7458b5a819b35dc553873d156e1e8440280cd154600d455583fb1192216454f8d9b144a3b1c46787cb21b1033645f85bf152603341a38a86819b00d40168aaa80b71f2c854403586162a6c01b8035192a2a1c01a830b153600dc733834d150500de5598759068a0d2c1a78a8b152600f45434035806e00d41ab8ab30b222a2c2d5805b019a2a9c32488ad15760d844ef895b069e2a1c7b092d9151d192602d870900722a8cb6b805b0b561644545835715660c2c54d8e51152e26d454185b317bd033602d87090b561644545835715660c2c54d80370072339c60c8a131c0203345518e510b661922066c05b0b5622e44568ab712922aea02dc7090b561644545835715660c2c54d803700722abc4608aa3019a2a9c6738c191426399402d8649952e26d454140cd955e1644545887d0d2e081444b864908ae117c06680648c931644545869703fa08142d5871711822a8c4558abb0e120d5c559830b153600e43248a970db61f7c3b648978b222a2c2d5918926e91db62d68c628d2f16ac2c88a8b0d2e1db243ec75b155d1db62c8831f1515)))) (q (q (q (ReplayFast.packedGroup 6 0x348a320c7630c821bda4fdc76305b627ec37bcc9d0ded2d6e03c857495f34a5c5c647218e422e5a57bc397155d2bce1348a8695df18fc3db845d293128f6666887f1e1e0bac918494f877e059443f863f00f91cf64a7873d1479253e594873317711aae06b93148bf3172c2fc435d961a0d745cc45e180be5b341488c2e8adf080c0168eb70ade0c8a24eca870705100e02b857887af23c489942db88c243ea151c63f22e108de3ad9082837303540b841a183422a2a001c7350006057e36d87d523c6220c5188a2f1c8a279c38984ff1c25000e39a87d5046e0a8c681800313d227ac4f38cc5144a27cc4218865101a1a940dc40038e6a057c201818711ba263447a87d51c2657e40018a231c8a0cbc6f5400390ce21940ad827b09a2178443e800309790a8e39a8a31145e28cc6628c8f13ce3b1c42188651c26203426886ab008508de201873502be1f544c78997054623c44a788831dba505c1eb8a2f046e323c4f382db10ce09ecafc44038e6a057c36d87d5110a2074a72962f146228bc51984d109fe39146628c8f13ce3b1c6f5884310ce57e4407880d0d5609ec20182372db50a8e36d8f2311e2061c33794e5093a11ba0afc6db0faa0a8c5198ea1054a0aac0af8ea885471f547638c19101e0a8c6f54aeb8ada416a571c1f51a1d256e0ad895a94f73804a7543af875e1072502c0dd10c91f663ec82d290e31db4443440b8b2227f216ac79f0f3a202209dcba9171e29ec32888591739039e5ce89e718562ecc4a28c6f0d3e201404c8a7110ae214c6bd8b591792039c5dd88710a4a0b543c68c9d0f0a052441c86e10dc604eca0b8281155904ee543813a85ab2e7434f8ed11d9e2dfc20584450a863c1c16a856090e31a7c6bd88531792039c5dd8b9d13ce30ac5d988050132220c5198a351d8e271c406878d1da22dfc20591930d5e0b565c78a070b01073685d8aa682bf556c4f9413b90120f7447c888b060e28bc4a2838281e717d42f8815f0c0e225a073c8051752026465b8a311c8a39cc2338a331d8e28bc4f389611dba1c2c3e78881173a03cc5d9947d0f1e35fc6158c890fae505c25d81cb04ee2b8c073857d0b2a16dc0e640e79102201438580f328fa215c5ac8ba901323b7465b8a2f13ce1f3c5d98c2b03962e746bf84bb0f1e28c47228a331d8e1f5c5e7896114e22e3c07385490e1242ec2ff840b0276545c5a140f3900a2ea404c8cb7146239147398d2d1dba2e745028b8f01e62cac16a855588262c4216ac7630dca4ca45a1881f17522dfc2058aaa81e72ea465b8a311c8a1f3c4028099171e155436d94cf173a152451a89c714663b1c51789611a5a3bd4440821327c60b54073887116fe2f3420580f31e0e490c8af907f081d21c665b8a2f12c21c2c4028a710ba22f5c2ff85ef0bda12dc5438b5910ae0a345e340e7971e29c45888a5f01ce21c2502c57d039a06443b19520839b32dc5178961173a29c45bf840b22be150c2f68c530976029c0e68a050016260a571c64f175229c442a8857173a1a4c5ac857d08de25fc4688d5b10f90ce619c858c8237038c0ce80b502352b864e38dc695af03a456e88ed087e34b41e9955f14a22b5c2444adf82e604ba56ec34916c52b6e2a480e9069216a48fc8a511a5a122256bc2f720352b4e50d857e959f0cfc57e48d791ae246a565cd2d1c192b1e7c18b7a95872fb45c544899362288c51885ef0bda2ac42444abf8622488c10b4abb91f2202255bcbb11bda2ed255ac8f110111d9e3b38fee93f30d3458b4677964e252459244c59aba19944fc8b9a806b00d433b4255806a1312024c04904a92ace0248ab4955f01247e74975809200d44ba48e1806a01244704aab806a363204fc0350092027a073c0350092039a437c035009221ba554c03500923b121edc03500920f6a2cec049006a1672553c049006a497a070c049006a0382207c0350092103a00fc035003d261e01a8049130d014e0248052871701241c54aa3809200d456e4a9f806a012495e4a7d806a012453e4a9b806a01248d344898092122254bc04922612a5602492629527012401a96b4919b00d44664a8f806a3f82469c04911a500ae01a802a951700d40249240874f01241d34a87806a01247fb4a83806a46f253cc0350092385a535c04925b91aa602480350d51049e01a8049024d296e0249346941301249a249d5809200d44ea49e5806a01247c3415f806a057a4efc035009238c24d6c03520c926ae01a9038872301241c8498b806a0124858495b80924262492c0351249247601a8f6291fb00d47f948d9806a2362005c0350015235e01a88d691a300d446848fb806a012480e48d5806a235247cc035180523d601a804917d523ce01a804911f923c6024803511f1237601a804911b923ae01a804911e501c601a804900e1236e02488da91bf012447a40558092015244bc04911e121f60248c06901301246e0476d806a3f9a3acc0491bf91c2601a80491b3d1bee0248c168db31f2c44546cf869a2c9c592894916510bf65b2898b16c104ee02480350da61f547c78a3114663bcc72289211c0a3b1c09d855505fa322460046978f823972324c74f091517762eb92608b4b00bc5b64599a61a1724136459185fe2d6226bcbc916b22eec5d986d31f9512960db85c5094a491a217c73917710f660648320866f) (ReplayFast.packedGroup 6 0x63e4ba82d91ef2228c09a8ff105fa3df458283550702080c3b0828b2c363dd40c7413585fa25dc3ec81db061217a4458823112ea068c16c8f7911460bf40f786510a92199c3318a61174e1e8465d84491396304c1cf83a1187a289409a886511e2183c40447d98bd222c4118897503460b647bc88a305fa1f6432885490cce198c5308ba71bae112639787a10da6219cabe8a23144a23cc4788ef312423b1c4988035131e404465d824f089209fc5a547d9861207be4ba81a3170e194c32b82d91ef2228c5c687a10bd222c417e872f0dca21841778a251d8e1f6447989311446391460f82312ae63db40f745e985b225d47bc88a312b609e42f48ff084f3080c13c45e992ea3de43cb81a305b2228c2b682fd0dca17a476a42798eaa21347ba909483df07ac0f7839f04f24d424d7c0bb01822aea4bac2d905fa218442c88c912ea123c4bbc33f070125d64ba8687013525d617e83470e99256e1c0833f05f9233e47882d491632e9419b8b8a8e9b2c8c19b8b1e8bd30e3c7f886d5276a17a461242d985b2212219bc65b0ca2050442c81a285b30b647bc864f0e9a0cda16cc2fd05b221640d186510ed6383a16cc2d910b61d3642e8f788bef2e945d38b231d1a534a16cc64f05b23de419bc7530bed0b6617e8375071e0b645d283370db62e9216cc8590e5a1d343aa8747174e2c8c7f882d90ada3ce219bc2fd0eca2e9c5c388590346152439688b1066e56bc97748b185fa1e443e693890d0e2c8a06ac0d509c1161e72c847d0d12387a27ec83f263e161c2d3883f14be2f342cf88b11646011401e84fd2a2d22c6118883f14be0454ab34587907e297c5e6859f068a295c93a8115269e141e02284fda13a3452177cb9117122e346ae816313fd0b4623d853309610aee3e68e132bf232244078aa915b10a4612b829104b10a4e3a787ed0bf60bba0d1c0090346214c5cf41a385762e6c1498b970f42068c4588b210ada0b4459c84fd16c6233c95d89f289fb0aec2b68b9b05262e5c3d080092a4e068c5ca88b1164213f47258a23144a3bcc7638a9089fb0024778883f1b910b4615d8b9b05262e5c3d08009110222c45909139182628946d5897685771d946d8800883470a4c45889af173600245908b970e66400c5cc400980122e6c28391b7172900262838b950012495c15d400991623f7c4028009028222c45908293172e068c5b191ed13b1002642b8507172a002459c82d116c60e9692b8abe85a30a4c5cb86d510ae161c5cf83690a0e2e540a088b1164229745c28b9924a22e6c2b689af05b213f478e8f3913ea27cc1cf83a11de6323c4f3929310ca0774a42895b14e625d2004c507172a322c1498b9710ae2e7c1b4814111622c8452e89af0f9e44e488789cb1826333c6118a2513e630ac6bf8e791a263aa48a684d1074a0b4427b88091272261413580090979141e2838b9b03762dd46f78b631162309a5c2c8b116420a4c9388b9695c32324753450782820a4c5cb8507173e25245cc81bb14422dd2283c1bb16ea20fc15d88b31b92212a15dc8b102822c845b18293233e2e5a0ddc1410a0e2b8442b837507ba20fc15d8ded0d3e22c45908293172e27640dd8b6295c322c47ef450782820a4c5cb85530d3e22c45908b9f08122b845c2855f1ef216846468b9b182e1e844d78b39252a0d4c8fb8e831c12141c00f8fc4991b2b845c2869f1ef2154c20488b11642323459c83531c122d8ca0e8b06991b2b845c2869f1ef205045cf8293172e29742478b9914d634cc0be8b6295c305041498b9711622c845708b6306a62ce460b848f24e22e6260bc5531162085a570c141173e0a4c5cb9371173625241ab8b9895bb3bd46968ae091633df45838add11621dac8f548b1982e22c42048c8d09822e62646cc1711621024a938141173e0a4c5cb8949191746dc5cd48b191622dd460bc83f1b92320a458c8b11efa2c1a458cc8b173e305c5ca88b118ed305e6458b9f182e582456e4c17982e323434f8c8b173e15f47bc889b18ed32366458b9f10ae0dd46f68c8d146231dc44d88b328ae0502646cacb182d322e3b58c8b2bb22b72645c3431672320c2e18b850baa2e5467a8293172e3de46458b99091e2e6c3d08d8310c9322e1a18b391906170c0a085d51ef2154c2af8b9519ea0a4c5cb86d3129238845cd89c11d66393c5b14c39a612221260bcc8717090a4e3728c1718722d8c45388b3117a22fc0a08b9f17362e5450d8b7508120a4c645828b1ec2167c59c90df190e2c1c5c28f79230e2aac4418c6f13823ea2645cc1718722d8c50d88bd114e15fa149c2931aee305c61c8b63116622fc50d8409173e229c0a088bd1ef2068c95083870ada3a12149c375182e30e45b188b3117e286c5ca8b9f114e050459c8293145e322c6a28b8499173f7c2e1828a98d7565438084b31b221f120c7c2030ec242540c74c398692437c58344879dae121c7844c17982e2d8c79d8c27868e2c8260bd46b182e2b245cd4c179e762014806857e8673020c03f8100835b20ec61e8d25067104660d692d702311b0e3618578981325844d24c07934242f2601c9a12835164e8368e5918b21d3c3f785929803522c51d4bfb84ce098c5534bef960e19445844bed8c9e17f47bc4beb91663fd24c0c98111e52fa602a897a9743066494846f78f1e2d9a117c5cf045e)) (q (ReplayFast.packedGroup 6 0x18541468ffa80df0fec2a98861049e558c0378092849f4a8475b845f26e9024e57e8b370d1a2694706406f8dca185403780bf01822c14555868d1c063e6415889c10fb62494359406f8c2a0d0c5828541003e379a018c06f00622cec86f86ba806301bc0188ba70aa6437c04988591f860a4c01984712116093c5c34471852600c4037875f012657645b28ba5174e2c8c39b856d0f2217da149c09310b2154c7e1806f21be00c45d3828b0b863614127c7910525024e037875f0062154c43082171e76080c95088c91f564dd2037c55301261d4c04d81a30a862e8c5d286d31f8600c44308dc5049e229c778885b1a02348c2cf8d8506ea0724037409380622e8c2a988610126026c5d28dc503463f0c2a195d9049f00c45d3872f0da61e845308b6510ca3bf48b28a23144a112c2268301060600d47798e451d8e23e44c987d7125a010c9c2881505ae093a149cb0903924b0470640938aa60a4c7e18c6d03922e1c0188ba71d162c245658092852700c44308859011621640a0885d170e07247608a311a5a38347458b0880631d9463680310aba2eb2018c88100622e9461f80310aa6026c5528b0927fe068c84f8b86806305f40188bad1146335c6b6848d2a3e0a4a018c17d16ca11c45c3848f00622cea238c5530fee07245c3885910ba05042478375167609c44d28a2f0a3a50749ff84708a3b43445b24471a83a55c2018c03103450f2632a8eb115610d5e17c8daf207a28c4517892113ce17ac6bf42df860e0dcc468888d0cd623d202cc4bb096e098c55d4053a28e002600491b705be0164029851d0c9e434ca1842df80a60f244b594f680b30b7c28e8bcb16de0024029848f168a016423842df8012014c24794d680a7014c8db800880a70f245c0851d013600243b28bcb1756102437382df1722591c6288053272e338216fc5c300121d947768d3d2b7d022e1ab8be6801300242e18c830792147416f40098792002428e808b05bf085c7e9408b879201642514053946a271c51883c917021b5c35985db1c522c4a004c51d17962e441e494f7170201645da80090116014c16f876b06222eac20496470f4a38345898e570bb61b5c44147a5934a34b46378a311bb6158c2258a7c8daf28c456e8a3485bf0f2428e821729ee0164ab040538a3a2e441e48b6f05be014c2cf8c83165a085ca9d4471ad1222ba16fc51d00122f2c72b923a80a72f0c28e8059179628c45178d2d13ce0b7c02987db09fe59e2029c059176a0f245c08b910a3a00245188ef512ee53dc5e5808b12ea34b416f8a35138e28cc7638ef316de2f0c53a895b10fa1e9416b80530dae11c4791898f1cae3c744088b2d00861a7c30086b3119234a49c346d79dea3bcc5c883c91702016436b8bb492b701645da83c917022e4428e800914623bd44bb94f71796022c4ba8d2d05be28cc7638ef3178625fc4ad87a500a611c436bc44b0dae376c37784092bde2652029cbc3179629d49d18053192525de22686091bb525d6517896114623bd43068563029a17ba4adcb910a3a00245e58a311a5a481c1e494f700b22ed453a880901da2a0c978466394f22022248ccd311e245b21e4c3c90d0e2cb21e4d3651efa2cb402c8bb50a3a2f2c7458bbd04320f248a78ff5175622f45e18ce3183228cc248855928650f26745966b00b214745e58765285903463af83c901a101666bb80591a96198c02c80ff12ea1b944bb895b283a4dba4adc51d28622eac5a282f717022f2c5c88a7516de34d4011895b0ed925de02c90df1d6656fa02cc51d12ea198c5c8875f179615fc86f8b1301d225dc8d98bab00b226946968c6f146233846fb8f6110ba102478f497784f253624baca210cc5256eabb84088cc7437c5c8875f0a3a2c4c07495bf23662eac2f485cf013601646968a31159212422f4ceed05162b4a28ed52710b2198c589851d0b86173c5c884090bd1147628e884c92631cbc4eb89f319d23db43eb87d991a2435a3b0c72f0da6259c48f8ea3124e45fc4eb89f313d62f3c214892b1eda1f5c88382ba8cc7147469045e98a3a549c5d58859034625c4aec8b6e8a3b1cb43af8765292e1d4c5de8bb50da61dac5968bc326f2275c66786f10ada39144fa907285b301949ba816d0641072628e85e905b2198c0e48381234615fa0e4c6631ef221741ba85e9028207bc09a81c90ccf28bc81f4663826a229c71b82d98bd207bc3c8856d0a3a04d443087bf05b2050442c88a703463f0c3218fb51fe239e436a8a23144a3bcc77a89eb0f0612d4331884b1092167c39693dd14963c9c3788445016a147c0ed84f529a1198e2f482d90282216c1ba81ef10b23fc436a851d1f8639e450e822d2a260e022f4c17d0269147609a8def0a3a050450d82d88a3b597c09a42d9a81622047bc82d910ba0dd216cc1ef129250bc4408f790a3a21840118a21042d063e49d88f4826b0b644ba8f79114607bc09a874d03460bf42b68791031e3fc478e86d513e6323c4f38dbd10c907be57c8ba6831f0bf409a874d031e0cdc86f935e831f437c4ba8b87026a1d3417e835f17dd04d64ba81a305b23de445185e9116204d47f8818f0ca22e9c0f7838104060a2c2cf84491dea0c8c50d80b51f865a82224c79113d2288c9bd41ef85b225d47bc88a30346063c3288ba705fa55642f488b1031e25d40d185491ee1) (ReplayFast.packedGroup 6 0x12c06e80ff011a3a2c2a9829327fe072442c81a30a8600c430a8e4b1446289c77a8d2d138e158435784450a3e4c6c2338483160a463c59b40ff809603fc3a995d881ff123c049808d1d16154c14993ff0392012c42c81a30a8600c430a8a05144628745138ef31dea34b44a189c70ac61584af685ef0a56393c6d2817f013a136c3908a9315f5024e02587470126576407f808d1d16154c14993ff039221640d185430062185413084450ac231bc77a89c1144647bc0bf426190c2154c9ff86150e0a59640fe88651422289c23389c7051a14aa049c29300961d1c74581c910b2068c01886150126098477a8a231d3e3b52130c0930dca154c9ff85430c2a15848c7844505ee2c14767868d0f1a26944e081bb22ed0236745855305264ffc0e4804b10b2068c2a180310c2a1d5404686e50ffe09847c480930a4e368c5828a23144e0bdc77a8d2d138e06ec490426181fe09e2046c04b0eaa3a2c2a9829327fe072442c81a30a8600c430a80dd08760c2424795d90ada28147648a23144a28745138ef51a5a27ac4a189c71932158c2b095ed0bde14ac6d2817f09b610ac046809d0e42242c4888c2b11f2098446d443b9d160a4c0e480310c2a10ec7c48a05144e271c7278ace88774934025429380960a4c179cd010b8611f42ca88910d1d0a4e0258e8b00661d4c68085c308fa228c0de428d8d1a269486d412f8a8618545118a1d1dea34b44a18c990ac615847ff85ed0bde0274267842b08a21b6c0a68a8f12e6248448a82fb060a2bf459b8d6f025d09962a18615149e39dc5118a1d144e3bd44a189c71932158c2b085ed0bde04cc26d809d085605d42288a8f12e62454478806f0fa6099475241bb8b42436c6568e15232505fe9d08e4f16d5029e5b58b67183e2da2046c543144628745138ef51286271c2b185ef1c9e369404e80c280df02740a6812e809700c40a086150aa6023404d81a30caa012c146829300de2ac49458b6116d229445358b6680df0a4c146803100de02340dd88050282154c04d81a30caa150c30a82f3144628745138c671286271c4418887056255a42f685ef2abe140c0bf86d311ea248448b80a7025e01440a584910d690bce14680310c2a2812149c08d00de05f40dd428d80de02340dd8ac9009600c404681410aa6026c0d1865521be4ffc98386150aa628c45178a351dea34b44e38c4b2bda1acc0d3809e809735dc02541f9897600d2025c06f011a07e402580d1964a0d34585404b80de02340fc804b164e0d34586404b806201bc04681f90b8606ec0a085530136068c32a85430c2a1b4c06883091dda0a345288b01163612242d794b31dea012c2b1802b017a225a146c0dd1d11034636985c3006201bc04681bb0282154c04d81a31dda185414980d083f306ec3b28d3c837705042a988610afe085c96889db0022023e1a08676811b2184046808f26e2022a047c08f0282072421d81c9011e023403780310282154c30a848f283a008c9ff837510ba068c06e8a05274a288c50e8d2d18ce220c0fc8850811f02343a9806f006205042a986150afe437c2f4848f26e24ffc0e4956b06ea21742af92a711061f2c2438722811b1d4c03780310282154c30a808d0afe123c04781c91cde2f842d085410d1a217495389a50346220c7b486a2811f1d4c81d847d2152290c39488170e3d02363a98c6d0e1601bc018814110c2154c30a81c9011a1e8c10b885d1cde454c34881a30abe16840b187a114463b2454292951dbe381401280bb1995023638581410aa6185441f848f1cde454c5f085a10a8221740d187a50d4647e466180dd140a3b245428edf144602ec7028cca80df023c179806f1efa0a32037c2f3006205040dd885d03461954037808d087700c430a85530fb9023617980310282154c0dd885d03461954047830900de1dac430861526060bb445e941d0b3e444c3e58883146228bc77a8d2d01190bce018806f0c2a0bcc5178c8f14090bce17985c3006205040dd885d0346195421d42938a8618541498f35160110ee7f59303260d0bce2a981bb10ba068c2a1808f061201bc01881410c2a218401c808b05263acc9c88f008377023c0378031028221842a9837504e228bc179843b0caa128c0dd443b8b86050421d9303157910ee0a0808b027d0bce04781410aa609c451781c91561023e03785530946023a05fcc551c19023e7be806f0ed600c40a081a30caa02fc7598c6d011e3c4c441408f8aa628c45178d2d191e023cb1340bf83463df43b580310282185443080d1109202fc46440d18caa2bf459989c91c9d02fe0188141034619547be806f0ed61854247884d0b3e170c05f8b0115b62d8205fc5430c2a154c1798e19146228bc6968e210da610ea037c0310282154c86f806f1d6602fc068847108be068a238c09b01fe40d222fd0df0c2a195470c8a2f146a323c4e38a4f1c9e0e1c9508afc81a33acc01881410aa618545808b330b5e123c04d8c870abe072456b8b60817f00c40a085530c2a0a3406881a30a8619541498b01257216bc05f899905ee3b7c633914506ab1dbc44142938c2a25e46d1428d86120504018861503920a32037c86100de232463b428d9f12368c1aa8a1d13662c12037d0df0ed600c40a085530c2a17a42cf85c3039201bc04d855f051a4a9c0498f61027d0a362a9809b0282))) (q (q (ReplayFast.packedGroup 6 0x46dc19f95270282019c430807394364b8a034c8bb2441019e0159180809723544c440319fda47f200dc01b17fd00ae0158bf300e600acad9802b2a4e00c41ba814100d2382c01880690056154c03394b903462184a9385d5011a50e40a08a4f143a319c02595270282078c01c864f068638fa034c02b0aa6019c43095270baa0234018814106ea23bc9689037205d019e43085530056549c2ea808d00620dd40a0806900ce2cf45a08b330f423c4c96540678aa600aca93803100d20dd41388a2f00cd01a6ad9802a806300acad988610aa600aca9385d5006246dc046885d0346182c05b8069143a319c033c1410ada019a05bcb8d168200445878b6b108e461a046cc83042d00c60188073a36e00aa025c33f25c500c64308553005600c442e81a30c16150ca9380dd12d61c4496840318baa549c6419325042d00ae01886150096023405b80bb00562ee42e18c83165208640398bb10e7a046e2b69423140901ce0088b0f0b863bc45b581a71772320c5948219006616bc42c81a30a861d7c0de856d08ce1b6c38e89d713ba31bc4e3856120ce1ae2015c073006202ec2be80b7011a012c42c81a30b86320c778802b16d2294458d80930e6e08645b390df0ebe00cc0de84670ada1c6c068ce45089100ae02580bb0b863bc46418f9b0062185402588590346150c08d886914463bd4097802b0176170c0398c830afa02dc04680d10ac602d4a56861510d2288c77987a10e7a0c8c0ed8c3b20f504be01480250acd034630a8869144a3b1c35294ad0f421cf46f880d08237012c1c78ed481a3024c5934073825e01ca049c6d3012501ce01880bb016e00ac184804b10b2068c30a837501a2167c2d78ef102361e843d487a702ee34f403990df0ad501ce2a18a23143a3bcc77a89431a7617b42f790bb025a236c44b89111e96030c039856682ef167c0bb411b809603442cf8ef1006216bc08d81779602320c35e411b809621640d183750a8600c430a85531c9628744a185ef025604b485d8a27138e28947638a231dea3bcc76480d10b5e167c05d802b061234f43968d3b035a077c0bb811b229a1ad440a8a8b054e24920efc615035a133c29285671e4e205406182a7121e23ca0d6c4f70a063c9a0bbc04b1de206b208dc0d100621ab402588590346150c76484f70a4a0dd430a85531c9628744a185ef025604b485d8a231de6167c77892450236202448e8a830fa6279208dc04b10b2068c01885531c96288c77992450dca28a447380bb016e02341cb811b014e30ec545953d080d046e13f8e2b1e5503461ba8031017602dc0158309009621640d185430c2a154c08d810322f634f4068872d0d5e04cc29281f11c963b245118a25143a3bcc77a89eb128632642b185610bde42ec215812d0256030c0bb890b12222a0c47c88db03be1bc20f8c04b017645ec2e387a1035b437c64194be823702ec025811b02ff170c778417788561144547897312f623c402a87d304be1ea4449411b8176321c42240d1a1fe270205dc031009621640d181c9025e0dd430a8553017603449ff811b16c214ac73692ee8237154c06893ff017600c402588590346023405b81c9025e05dc1ba811b02fe575450182ff22f22c320bfc02b011a080c271411b81a202ec42240d1817600c40258859034602dc0e4812f0a8618542ed90df190615ac7ec8a23144e168477a8d2d138e046a05dc04b1de2176c0258ef10b3e5764453803110b2068c04680b7039204bc0bb837518ee1d7c05d80d1161a280c5d740d185fe45e4068417786ea21640d1854317722e340088b0f2bc616846ec95d90da61d7c5d8412f90b6012a08dd1f90ac6046c35940bb971629645c48ac3012502de2ae804a805702dc6bb802a816f02dc0468fe305ee012c42c81a30a8600c430a89211446216c1ba839518e902de015857d011a012c42c81a300622cfc524954d167a024c7718b408127150c30a81630f421cbc64791651dfa0c0c225806f8f9a24c2015c08d009621640d185430062185443081c90126040c05b812f100a05fc2d0806f167e2924aa68b3d02c61e848bc872f1446289450e8ec91a5a00ac5e781ad09fe1974479406f8b42150c30a80bb144628745138ef51a5a250c4e38c990ac62b0483b91f90bda17bc3598c3503e205dc490963100de0bec46b41f18b42436c83b8439037502ee30a8da302c62ebc53280ba82ff2cdc1778ac31ac504be04980110aae012a05dc5a10a86185405d8c6f191e2584280856103e2298c2f6842b01ff2fa422840bb8b42150c30a89a5138202ec2b18ef5017b288c78b81f1150102ee2d0861513821acc4d291f902ee436c23580c101762a040d483a31246099436f88f8816f437c049c1c9009600c430a855327fe024c07f8b3725523e2405b87ff13f102de0258859034600c430a81c90a86024c07f8b371c1a26944b085ed0aa64ffc6378561099e158c05e80b7191e333c9548f891492023459f88612a9a2cf44b38dd902c60c04ab188e11d662bc458b40ff8126154c9ff808d0392012c42c81a30a8600c430a918f133234947af94cc812702340e4804b10b2068c2a180310aa621845868afd05ee024c07f8b0b0da61dac4908a2302c636c4ab140ff81262bf4046855327fe07240258859034600c430a86e50ffe3e240978da28127276c57e408d8126) (ReplayFast.packedGroup 6 0x166e2a48fd48147028c179c02b0269028e051813590ae0022051c0a316be587c2cd8b1d10c2028c5af885d01be123c0168b7d0b3e15ac0a88b771efe288c1798e8b1a5a157c5b98135192d166ead080a381460c2e6808753117a0c2a051c24d10ba037c2af8b730b362cd417b80a31bda46dca0e800916ee3ed49ff8b0317ee23b429389031349028e126859b166a0bdc5b9885d0abe2c7406f8b7d01462de486f95b31606215c5bb841300123e2c7bf459b90ae216c24782168ad7549c0a083d300a600ac2cf85bf0bb22dcc5fb843e8abb2d7c3008b648aab3df47c4452b89e6166a293c5491336162a290ceef1b8911060048ded0e7a2adc5d78737164902363998441011914767be8b26818b031418c451386ea2d62283c1411791140e25d84b715750f6e1ed8521150d1406174829c89ff24e44c2826b03121e1a169c7d305a513e65ff8d6a89cf247455786b689c723ac4dd44db9302160a267d46f17fd131e1d68320894729e45fa4495a01203821ebc3d718bd124e06e92a289134ebc5ad4487888a504a241c53d0eb620ca238c819103623043db8ccd134218f40da84230d9a0b1c0cc851b002511ae4608f9f180d117e176881288a314f43ad882a83b322e44d08a77083e06d40ec44498a6e26821f3c3e71b0110ee46085350a76004c9ba922f07da0b9436040fd81fa05ba21cc0651e1a209a21ace5918b212548cd4403993e2d6a18dc31b0ae90fbe0db85cd138a4dd48cc41a3a24a23c454a40df83462e7406f834f1641037e06f81a3173a0d2c1a88b63007a2c1a1e5c03d055f1744283951681bf037c59c42918b9a06dc022875701aa313c1488064848f0bb48c541d58ec610d20abc157074d064e5098c191ba5043622586eb006a27f206fc1a3068a2e7206ccbbf10b22e62067c0c7022d010600c8ead08c23adc3a493050ba2173c9e481912d1e33cc3c686e501b24cac7eb90b901be0104067885b2b9e050c5f684e7021a05bc1c381d510ce2874633888325e62baa0b7c193070904363a493050b9e118400c8eb72d1e33cc06c932b1fae3ab402080cf0286037cae7885d0dca4f2442d84e70322174485c8bed0f1a0f344438a2f191e536443292f31edd01063a48461003203643828477048e090c02040df80321d2467984612d1e03649958fd71d5a043406f8749114a4c142e8846100323adc679968f01b24cac7eb90b90b9e4f240c8878d2b9e050c2fe885f112a4efc9ab83ef02de3f1a06fc0190e9233cc230968f01b24cac7eb8ead01be043603093b3019e2154086888e81bf1d2498285d108c2006475b8cf32d1e03649958fd72172173c9e481910f1a1b94ae781430796037c42c816f03ab4bcc5e3416f82de288c50c416f9a5a4bcc5c78b9d0aaa2ea206fc85f17da230c27385fd22de2314797928d0842169206cc74919e600643e080d9260a173c2308eb70f62336475685d103225a3c0c98ae502ce05bc0ea8477019e037c7eb80b30c5e397c0ca885f273a4b9a0eac0190e9211843828cf32d72010440c8cfa82df2174086888f019e03f405981950709059e60d9356821b144c26340d982d6015c7eb40198e924c142e885cf27920644230870519e605bc3e080d903fa07540e98019055e4d04201885d021a363c3498137070a059c0cd4403804645ba06cc74919e605bc3e08461204203642014193aca209ba0b7c749260a173c679816f193a1184b478f0f0af20364813416f832605ba123d3c908c21d246798147111e142c65441938e92118438281fd2d1e33cc99593b30af2573c447807882df1d2498285d108c25a3c679902126564ecc361410d9b161d24610818d03262bb416383cd0f961ca423b847d143611843828cf30f1a4f2498288950ba2124c40087b119b21f0440b881b021a096421c816f0af22fb427c8247084e323c2d295bf17e2405a0b7c16f2462231a21cd61b00f2100e201832083ef07dc3a592c88747065c743435b92961aac9b642fb85da107c63c9273031a306a0aaca0d12c2323c3028d9b26c60552178c7c127cd0b66709882309760aea153c9c3144628c478b86af10ca21a447e84d914b50a4e8428bc6851b1b6c85f96b9177503fe8128b7e800f2c8442c8b2e8003001c00080fe84f3273c009427191e20e7c40442658b8206dc178426180563fd45bd41f18ca220a20efc75b08c2172429e81bd0966080401941bd8b924c345eb41ad81a630ba0bbc4b70c1217b20a9ca15138e282c6338152816f3f943e580b7036e175c09740b782ee21d47f288b70f960b0c7f28ded02ee06b43e58875016e077c0de82d9233248920efcfe51bda41744408cbd02ee06b43e58875016e17fc45b863f09d63dcc41585ad0e5a210c5068c6f037a0c8405a85630fbe49220decfe51bda4174864835b220906b643a8fe50f9622041df89a107664414275863b288a52f465e82ed298d05de3ef8fe52a0e37b482e8177219206b4032835b223a2cfa0d6cfe5116e22043db887f077e0ecc8829445298e32f40db85d722c105de7f288b70f960bb4a8c89a10f6e0b0a097c53d248e02ee69f8f0c816f22dc8e3969f1819029e6b38cf680e7019c0158b5f00e6359c4308cf6811b275c517865880e7019c5b2807316e221640d1808d16ce029c0f38b1b00561a1c5af408d8056286c5af407390c200ac0398b5e80cf)) (q (ReplayFast.packedGroup 6 0xb63a98c6d001200ac00c8a2116e5006600c802d001200acb56402d9bda00b43a39043109a050c1e388532542046a016c0191d1654a400c87530afa019c74593ff1bda21840038375005a037c2af808f066e1c2c41f860101b2212472b889b02821e949038883057a330c0768a2f1f96386c4b0830e81b33a2caea402d90b2215400c848f00ce054410b4019891e0064033885910aa2b8200cce8b01be023c00c859f0b5200b45808afb091e01049d081351615006634380070032023c19b95d501be0dd424780d9160205f49d040198ade00620becafb026b001c1ba82ff100a1e3c2b68f1d0b3627d206cc5492d61029e0028a2e811f019cb01808e8147001c30b408f80ce2d94b0280671efa2c22034c12b06fd019e033808f09821754029802b10c2549c034828b15d1023e033805300db00acad14067a36e1a1c02988612a4e050450d8a2125c60f541a38676800f001c0338857001200ac053806d1bde2c72046ca3110de380a036c34100d9019e047806710ae002404680a310b605040e48feb145e323c0c780a705ea2ca45dc873314362ec2047c06710ae002442d808d014605040e48feb145e323c0c78a1b10ae0024051885b028201b4053808e800f029c03680072029029e033806d0612001c046868710ba037c05382fd16ca2d7c2ae8554814f1a1c179824c80cf01b4051805300ce00ac45f80a7226a0932053c85d01be01b404680a70a92404a053c0a300a601b403380a72a4e050417b808d01b23f8c4908a311bde21842628fea81b3028c029806d00ce16e4053c0530056028c036806705ee023442e855f24464a0a036c0d900da014c0158007014e2d7c2e588612a4e0504051876705164b8a06cc007014e01b4029802b16be028c5b4808d16c2549c0a08b1b0432217406f86652b6a1ccc50d8b66814f01b4029802b2a4e050404680a3014e2cdc59f8b350b9625f497a872d162e086476e86650b8d029e02988612a4e0e92036c06d02fa01b46f680090056001c0538b5e80db001c051806d16d62da45998b6510ae0024015879116be1a1c383822b0306037a036c85710b60364687806d0406148451f80de80db002404680a30392216c0a08feb145e323c0c7813500da21320c7c02b10ba16fc5ba406d8146023400481c910b61cb417a856d02823fac5188e45225e534c09a8a331d8e34b4aaa80331436037429087bf25aa203406f806d0b523d347a14135801200ac42d80a3026a173c574413590b6046e2e7857e8227044c76640d9801200ac05192d114362cd2003c2f310ae023400380a316f6295442e80df0abe1764372800901ba03642b68b7d15d21cbca938b7708121d84195811a81b3176400480070146036442e80df011a547c0a08f731c462404204856b00d10366003885d01be176437280a3011a0364a9382f316f62dcc5bb8b1d183a1ccc42b8009081225c408d85571605036600380a30bb20fec0a082f32879001e34380071bda002409a85d90dca037406c83fb1ace0504adb8e890b8d060e9c689d6826b46dc003c687000d02460c7826a800f15b406c85d90dca02440038857292d0246a93805319fa0502003c0a30bb21cf42b680d90daa02342fb8007171a07bc59493a105ea370c2d480e910b2037c7b589dc800f03642a985d90daa0234048874d163e291442b80091292001c2a48163271a3b243028761144a28744f984b909763bf418089eb179e250c95882ba81b3176405182610ada2ee43c78183174a0d7406c86872b6227cc9c6813486bb028c2ec826117720f4c1a489d90a3a2c320c1c5d9014609845dc878f0daa1b941fd95270b96014c7238067028231a49688c672b52060a130d1b7014617646f680090f2e02344588ba504c205041e98e8913460d2406f839d161a156459f42619bda002404680a317162164451826106b9176641f85d910b6141a2ecc1350bb217e450d80dc8bf3037401583d311021e445be80a31ee6217404691b721be4ffc34d45d987f60f4c3048a2f191e28c4722802b014602342ec85f90c7621745ba8a5516f62dcca2d886510ce49ec7b6962f0c220e7c18185028c770fec1e986090bb2028c50d8687291917e60158881014620fc5758f732b1617e465e938d0b8d182601588810146023451c888529e64c1cac585f9039117665178c8f00560f4c44080a3011a2194433815b073e176442e8f7316ea29545b9945b2c5e183c25d927b006a225a2ecc5cf2b5102366bb8c870c1252fc643885b0282028c04690c90c12551442d81410fbe0236304863b1aee17646f6800901ba216c0a08c8701463f8c31e8659011a2c6a32cc63d0bb237b4004863b1aee0374051885b0282321c7f183d324f22074442962f148a17fc5188a2f09a2496c19f8ef3191e279c2228867243a1e1437a815b038a2a5a31ec6090146321caa346098bb222f4304463b9aee17646f6800901ba00ac051885b0282321c42e8f7316ea2de4777943d23862dda304cc730bb304d442d8d7701ba18242ec8c8701463f8c0a0947f0e7a34e2304c5d90ada321c6bb80a305e62df45bd8b1d16f22d7c0b080908bb3215c6bb80a3001200ac2ec885b15d1176692b8d7710b614842e3c85d01bd0b667b682d88a4315b400480dd014614840a045bf96fa3dfc5bb45af81d2149a2d2cafb08262c7a051ca210145) (ReplayFast.packedGroup 6 0x9822ecc67f17c517566a182b48ba733348c24481890207222e7d6870385172e9ad82168b875b8c14545bfad8a144a1f9c3f3038516e6a5a818e8b533d4c0e445a5a93e141a2cdca8d031d16465ed81c2805f00bc145458f9abe0ad22c0c45722e915fe2fe80de8af7115c0638f768adf3624363456d8ed21d8c968456ba7ce11842e88a890f81157e7f282610342063c65b94031855156639a8714888309840d082bd0e6e11022abcbff1815155653d96e6800f001c82e4293800e0a4a146c007051903fe00380fe8a43001c973451d800e409a28ac0070e7d04ee003813a81cf001c073440b800e102a26bc0072925039600380e4898b001c2c844c1800e2aca257c00709ad127e00390be8223001c0884099800e026224bc0071d3103ee00380fa891f001c73a4473800e1602220c00715a910ce0038eba8813001cb3a43d5800e55fa1e3c0072b010ede00389d2874b001c906437f800e45421bac00728f90d7600394de8683001ca404337800e5222188c00729f90c2e0038a5685eb001c52f42f3800e35ea15ec00716550aee0038ba8856b001c538428b800e2db2130c007178108be00388c28457001c5e34217800e2e3a0f7c007179907260038b7e8387001c5a141a5800e2c420d0c0071775063e0038bb28307001c5e8417f8c2a4b4c4344161805229945348a5514b21cc4a2441518bda17cc0c092ce82832d143028b3a826b001c1e58a5e82370e840d28e76814f3e142a480a520fe249c49585ee8137001c9b9408f8a924592045d2a31b362d4200cc0192789021e003949480e7001c5c78b591bb22c42036c00710b2037c5c7854902762f1c7b785ec80cf280400940538fea004a015c00714e22d6409681290a05006699b84ef233237cc9e183b7264500460038b7116da4b8c5e980098d16559a003c0670022001c45395270032014c3a9806d10a63bc469180090b3e00ac0e4807280db00440bf800680cf001c3af8053abb20042003c019002205040298007159215fa003c00706ea0f74008875f2366437c828828b1aee00242cf802b16e62c0c5fb843f0686037c59a824f283d014e00c80670022001c029806d001200ac5bc8087062246dc55f94f0810f00640158a5516e60504003837507ba0bfc0e48b771a8a28c45178ef312b234b46478945000a29bc85a90ef166a225c4048e8b091e3d2c9ff8b0317ee2df42c788ed25b21e842198837119a113c0e186f480db4b1c008405380ce01b402991471fc6026c7bc855f0282001c7e5837480e7026c2af800706ea2dcc5818ac71bb101b6033809b0abe0504008800706ea37b491180091ef200ac5638fca80cf00442e18eed00220c2c2e18c7100a700240158ae880330064033806d028200446f780730b9e014c6388a1b136a4b540048687010e0d3433b4087802237bc03980530b9e31c450d89b525aa1a1c7f440538d0e00446f780730b9e014c00885e925a205040438011000e12bc1ba4087800e41841ba4053800e0dd4430847300a6008a039c0112b663404459808a80db288403385cf002237bc03680110bd23572036cc710021019e2e78ef10021006600c8a210b9e00446f780111a6e3bc44258c71117e371200cc3370022001c1ba8019010e05041ee8887145e323c0088ff5117a59ac5f58009010e1a7c0038e8b0ed6437ca3891990ab20e1c62e80de8033004434385cf18e2173c0088def1442286c778800902821b3c96a4011802240bc7be808f00da01cc020800710b2037c00c801100ce3b6c8e8811b16662d8458d8e1d16cd01ce039801128c501ce008870b10a6002480b811b00e501b6036800910a6023a033c01100ce47fc053411b802247fa053c067163600441a08b3280cf019c440801124fa002401586872c41019e0088067000e0dd40118dad205d028e543802c811f001c1ba80670022008a00cc0192006001c1ba801100ce008c6f6800900560044b1080190a2a05046f68009092e028a00cc0110032023c3d5902e81470044033800706ea072481a80a71561023e033808f0022028a047cd67003337b4004802b0022023c033800706ea20fc59a809b08122d7c06f80190a0e05442ed88a31bda002401592210569006632a928a802304d45528135002208bc08d4011826a006486f8d231fc6023c00383750136037c008802b0a86002444d92010281004600c809b01be04d42ed884d0e5a3df486f8d230ada0044047800706ea2d7c3268b7902c22c7444d81410caa36720bec85901bd04d6422817d0ebe00643438c772542080c04d887b026905f600c95d3031e037c0c1802b001237b42b6854300323f8c003837505fe2484518817d18ee226c5fa814082fb063c06f81830a8600647f1800706ea0bfc4938929123e30644fe89cb124227d401580091bda15b40478033088205f4aa194bf1d4616943c7880d0dde119c2e18f40831f00640338859283e215467b41838bbe00640338007108a1a1c6418c871606167c2af8fb5235105f67f188611bda395c2208dc282a300240159528826b019c0048409005604d4643949c826b019c015800706ea2d7c6518a27138e023c58181a727fe0724359411b81ae174cb3580671db2001c24f919906464c8c2bd40f3834a0682016c0f30c0617c200cc019005a37b474586be81b31e145fd8782803300645b08e8b2b79))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c1e88369057619543cd87990f1e1b5415a888b146e239c11b878b0146099c1348607005a237c1b8894d06f2545c0d281a706be393211bc961128a09cc283828b07a20aec32a879b0daa0ad43bc8407217608dc2f38383060e0c1428142378576141c32a828b07a22514203896106d217bc11b929a85bb0a2c13985070dca086c204879b0f321b5415d82b50f1a215c17986b50a260f4416e887f0bfe0c2c4a2896113ce0fcc05187791f96101e41d85eb0705028e3c585ed04d2153c05143f38fca1f9c3b885f1025604a455a42dd8a0e0a2c42b85130d6a0bcc15d838710ee0de48c882dd05e10fb609588f485bb0f443cd8799056a25141f6880900d20b7444540698ee601a453c42dd946e239c3cd82b50f320f441f688df129a279c3c786d52a2e2bbc0d284b5034e1e2c1af840704ce0b721f6c961128a42ec094968286f3141c145851307a21e6c3cc86d505760ad40e182f9052e0c2c4a2837b1c721dcc2f2929a8617141c145851305e20aea14bc3d1052e0bc65178de2852f0be44a2896106f638e438482690a9e2a1a139c6e510a6102211bc513060a00aa116c961045a12ec2f6422d92c2259c8af8305150d088637b8b6a843709843c7818e84031e4413041f393ce258441d88390f120de42f941df88de25fc4c188d1043623720dec75d05d259fc41681bd040214020dec2c104e505560aa860305e105560ef81bd0f6a08da0a8c961057e3ee4181850302a105062d19287108504ce29081c307da2cec0aa81330b3e0fcc2d68b351ef601140a0885308c21d8c6354141838605541f68b3b168204cc1f9830b0b5a2cd40a0954d167a16447bd80d5008a2cfc323859f149205f47e49593045a119c14b8a99153a13e4032822103e50a5e0aa81c307da2cec5a0813307e60c2c0a0859102fa147c406885313e64e345a2422d9ce6369c4eb8e45199e25844f389f50de21e0c61588231912203c25d8ad9038a1aaa0a0c0391ef504ce1f6815503862cec0a08b4117be2cfc42185cf25e614744408039008208b459a8381166e0d441fd817d0266216c59842798dc61b8463789611bce376c0bb915f013a18e2099c601038609e437086e3026604b407685ef181247e2099c6010386292447c88d1121625fc0998c6f12c2379c85d80c2826726944e093cb0266435213cc2ff0c02259c4fe8527124226944e0899901de26c485d933882ab055445581c325e6147417680450ed235e47318e7125ca0a5c20f41558eb6070c0aa92f30a3a09e417687f5021d09e63ad88ab0a3a0bb44e88d791f1a1ec49728e2c82ab1d6c45583ed0fda47342fe92e504f222620a0c3ed167605f45068c8f02aa122c42d885323a22d140a08d9b140a1e340be91cd27ce2cfc8128b348917283464783ed02fa214c36f415587da05f47ee8b3b0386292459b838102a90fb60e183ed091612669798a4d0a39122e1f688ad03862d0424586c325e61b3c2e081b70bb23104b76801289172d040e1817d11021cb42c885cf0e82214c58b8b450082122c4fb8b35166e08b424c860b0b463be436b92f30d9e11144828f4726d24b5c00943ed83864bcc1f690290dcd1b0e0e186cf20524bcc3738b3703861b3c814851d25e622b436c86c3265e0b9c7298b348dcf241497246cf8a3a22b41f686ce8dbf2d140a092ea8db3214c5068c8f100a05f45a286d9166e19f497585ff0c16099459a919b18fa16d42ca90fb262612141d146d9900a22b41fd817d0a921b6411886d711321f2c36f8b3f0b2220145a28a1318323b1c50689e7191e292497e968525d658acafc8ea902b609ec30788d28dbf2d145068c8f141605f442d92eb23a2182c4fe8b350082478236cd3f903851b5e81483ed115a070c367c2e10d87471497942798386148419c88ab25e614741768ee704f105562a48a0d02aa1e749c646c18a86469452746bf86960a361a382bc8273072410b85490cca07bc15d86011e0e04e46ca899908ce319c36c828c816f068405b8f328b872d842e18b5f0a8247a20ddc65103751aae15086aa8d4b199435246bd8e5e47620a8c83b02a1046e30d811a85f71d4417d41058cb604121adc74b06b51aee3a480cc80071e44001469da6620f2a2efc5df0d391a662ef885e8d27177c34c464b8bbe192a322c5df0c89190e2ef86428993177c26441458bbe0512315c5df0d25037e31580de8c5f18bc06f46338c66037a09ec13d01bd18b631680de8987130c06f46318c62037a344c68901bd19e633c80de8ceb19d406f46738ce6037a314c62901bd189e31380de8c4b189406f46238c46037a342c68501bd1ad642a80de8d5b20140c141bb8c0206ea355c27715511a962a487a481cf2154073443390c210ca351c5d1136d00fe3ab803e8d37150c4ba45878b0e408a098c8c1026100362dd800c8d230a6c8ce468fad4a0722343d1290a2519de2d08c0e8cb34df40c7416182c20ad20dfc5c9037d19363ae8bd8888f135422341778a8605da2eec0631805009601289ae8953177425443c191720f0204ac763012902263ab80888c7b00a454d463b804e2a5a31cc029151d03562e880d485a31d3c1684617915626f2199c5b7066518263f78c2c82d3015c0b446038ba218e2010c8b9004117f63f78a008bf3172462745f78ec659020a3c749028d04d609a81ee8bd31fb497d45db97ca) (ReplayFast.packedGroup 6 0xa5e633835513f9090e3fe80fd80d2063c0d3802303920aec15a878d2dc2070c171820104c208ac3ca879301fa0a2c42b82f30d6a144c3008389052d03f6171878d00d2069c100822b01fa063c3a587030e0211d473596e10386028c12183430e96069402296ee848709847508a311102063c3a58343034a25641fa820f04860cf407184570286033e0d880ce81fb063c23a874b0e0239ac1e6874b08ae050c1e183dd01fa144a171c069031e069c171878d0046028c1d283cd0e960f7428987012312115c9ac846e874b1e340c782252dc2070c0e482bb074a185424b84f985760ad410b813b10e1125e15d861505da063c3c696e103861d2c6a6801300b64b141c383950a260fa4b3b8405868606921d2c2ed031e1d2c11582dd080a22dc38096010fde1ad422284851d2604e2171c78d00d2063c0d3828b2dc20cfc0e142258e961fc411282e30e4e20bc242870086230e941db92c4834f028c01183190b8e01a40c780a30046069c00381a103920aec289849717ea28bc64784f90456080430a87170621125e44082bb09f208ac30a849687bf2374260898d1ba10c660d08319039108f610b813b2189069e0d38513057a068436d800700460724051823d190a0a162a185c6847b01a40c781a70a260af40d0873704c2073615e834d0a3a06948c4918c834f0af40d086db000e008c0e480a305760ad40d383dd0d6a08ac30a8fd1258a2fd4a1b8399146e08f416a81cd1355069e36d82b50a8619543008921107a4a6c0d389b107c20f7c142827d22be17b409684bb09721d6448384c089f30bcc86386b4899f001496d446f8e8a11d43268e6b01f9008e011846f04550aae1c581a481230aac048445b88b61c02011c85700d2063c08d80230d690c961a181c28047008c03480a3057619540c78c530a920b6c10b40238a2601a40c783251102190401144758e965832237c20107e701a41bbc18f0f1a4f9a08dc0410341028e05181a507e60a2c08d835f0579046e034818f09f208043c68d1706ed028e05181c900d2063c3c684c510ae11ba051c5010a0e1e34034818f0236167c2a981ef140e001c0d0883901460de432788831462391423a855708ce332417b821903861a2c15e4475940e068422b84750b021c0415e872d1b850de62cb9057099d028e034818f0a0e1e341bc83f3107217643ad820104c208ac3c980a305e1176638181fd06ed0de608d855303de0fcc034818f0f2a098411c830d85160be629081d50d7d046e15d811b04560be430086b485f3046c11585010a0e0fcc1db82f91332319c179888685f320ec2b1830d038630541dc84c48237140408d83f300d21e7c3ce82f905761854283818f0386281c0d08007076e0de4962886d05790de628383b7060208641bc8c4c8a03216c262411b823613e611584df90ae131226cc2b10921122e26c84df09ba489c67f8f0688d301544f687ae823704ec10b83f305160aec15a87910f3e1e7408d805511b6225c4cb891105ee185408d8103056a0c0c01a80c31bce349c6378469138214a435743f3898a215c17b81c300d2063c1f9918d04564624100446f84564f9c10044078caa0a9a1f9c1a500d2063c26282f703863d841c5c34d05790de641d8a31145e3bd47228c8f0ac61584664886908522a7a034c6e5081201a4178437785ee070a18cc2bb0caa431a139c8b7289508e62a989ef08e501a6372840905e61b94204827300d208e428342f9867e0a2a16ec8b70dd108e636a8fcb03cf150c35a41cd84d2087448341a78a861804490929b13620f7c1f081cd0bd9028e145883b05760ad417986b521a218041168a2e80d31b942048857098a1b9410d81a70392102445b878d04e60de4034887f1e1e17fc42b85130d6a0bcc283879b0f321b5415d82b507ba079c4468a31145e25144b089e7014624843bc840683cf0bac45b878d0f961d3c41640698392215c28986b505e622dc28382bb056a1e341c38877077e070c17c82dd0f961dcc5568965125601a416182bc80d3079c3b887730fce1f9417c879b0f321b541f9860710fa20241ee88f500d204ac4b1802d063208e448442dd83920ddc2a482dc86ef141c3cd8799056a0dda18ccef312aa1bcc87e831886ef0be436a846f24b224841ef83e106ed0de63728409043607240d388570a261ad417982730a0e1e6c3cc86d505760ad43c6800706f20e2c1c383bf1342070c17c846f07be0f84245925912420dde49589e921762a9c3c583770be9122e2a4830a88df223494d8a2f0a9e25141be8af306f50e2e28380070342215c28982f3116e21fc78782eb071601fc62b872d0ed2300415e438b916e21fc78782eb0716020c915438b916e21fc78781a110ae144c35a82f30daa0e2c10b854907db1314955438b8b6e165c2ca838b057a1ccc600438b85862d3c72a84850802484a1bcc6e50812086c0e481a70d6a22dc139878d06f221fc78782eb2aca410434943798dca10240e481a70d6a09cc31582a31341069e3728409034e1ad21b8c5d1198d0c2e1518216834f1b9420481c9034e0bc642b851285bb164c10b41a7857609cc283828b034e0bc211bc37b07060e2c1f641a784e6141c14583d105761e6c3cc82b5034e25844a286550fca1f9c3b9877107e6181c43e88f5025617d441d8382834f0b74372840910e6279c4b082730a0e)) (q (ReplayFast.packedGroup 6 0x26c1aa82010136037400781cc804714f475f400f8146141c10080dd0136008c3c6875d001e085c03480072dc208946a681c300260cfc07e828a80d3003c10b820101ba1d74051850700d20724305809b00461e3405796e1044a3534009831101fb1d7446082ed035e33bc65940af8402028c03481c90c16150c04d836900461e340d08e9b0a0e1e7c15a828b076e4b1444283a1145e0b5448a8150801f080406e80a30a0e01a40e480230f1a199405780fd03421b6c0078d170385003e332860b0a860bdc19f800f25360a2c0d283cd149903f628386650392182c2a1878d2dc2070c17b800f034a03f42f6877525360f3452683b681fb2584517923a815f028c28380690392182c06e85430f1a001c3b787712dc217b40e18d731361028e42d809b80d2072401182b50f1a144c262809b043606f4204822b015e05f4051860b0a86068436d80ff124e275c49580fd034e0bb438b883103860f1c1a18a4d0349069e0e4817d0a86230415e8219190a1c7439684670a7a114425495110fe6111481480131b2a51340d78c45068103f63f087e30ee2090c83840af837a08ac3ce879f098a144c03481c9056a141c1ee80af0c16069c51880fd07322fd45588cbf05aa1f9c33588f0815f141c0de822b0812086c04d84c50a2601a4011878d015e0adc3a28d4704e61b84371876f0eee1d141ee8bf503920ad43c68a31145e3bd44a2838306f6053c431870105aa111447c809d0acd09ce0b982b5107a24844a08a3104e60f741c1837b029e128c16a42b7815e0a5e289850707ba13147e881a0815f141c0de84090136008c10d88c10a2601a40e4878d0a82085c14b86490342001c15b875b08a229fc05742b78f1a1c04396875d286e0af213ed3750a76126a057c67311821c0c15b81b7034a0ba43128cef0afe1054057827d0642070a174c64d07150ade4608c6100ca0bacac4882d058e315a14bc02300d207242a082170ce6026c10d86290a7a38ca142c34d034909f683a85970b8210120dec4c50a2601a40e481bd031e127c35a82850a8609f2142c3dd045109f64908a31107a25043cd8799056a09f41c1837b029e04ac40488530946141a13ec2730453214c28341bd90c2026c011821b100a1314289806903920ad43c686e510a61ad428383dd050a06f40d281b704fa08a426583c1180d09ce4908a3104e509f63c68275050e09f4786837b08d625143279298837b144c04d802310a6141c1ee878d0436218435a86e5100a131403481c9056a06f411482751e1a432c19241bd8f1a008c04d821b1182132c60389a11e1a06f41c5428590a6141c3e580070e8a4b7a139c77317e908a62a184690c1a04a40d3896313620e0c3bc85f28437026c011878d04360804115822921960efc120c5ab1e1908a6289809b0436008c100822b10a6141c1ee806903921ad42a188b904c21e4c3ca84c5056a1e340e1822912a214741398241062a03f449090490dc60092139c513040208ac429850700d21ad413084c5034203fc333424188ea1d2c786870310fe076c91f422992be544c37086e30eee12720d3c5432092248437187770eea2a1c80740fd92c628c407e409b8a42144c14583cf098a01a40e48023056a1e3404d8409031e127c10d88b510a61ad43cc879b0a0e150c4908963146203f41c3887f1e1a1afc1748dcc81fb0df41bd812b02521dcc1338809111a19a4478409b8f1a026c07e8d170579026e289828b079e1314034878d0402098411588530a0e3a84517809b2dc2068407f86b481fb0d1c14540cd888a3ae2051c745142d01a6011878d0b9201a4204821b116a18dc88c853d0ae615d40b5845d037e301c5a7809a80d3008c0aa82011a3608aa011c0230a0e03f415d80230a0e05f41f981c90c02150c11488ab00d2028c0d381a10db6063c3c6875b019a0bb438b9273139a070c3fa8ebd002658f48a281a4819b14743c6818f03421b6c120875b019909063ad82bb02fa0724300847302fa150c1208700848704a409588ce845301a41bb80e78046141c07380a30046141c0d382290386008c283817d034e028c034818f03920a2c0d086db0d820e1c95086be848311146ca422982fa072414581a10db60e74360420783de36520d3c069031e008c283878d0452069c3a28fa50bd21fb438096b9090a17844178241040d08a6034818f0046141c3c681a72dc21d147d285e90fda1c040fe82292d720adcb4d41a78046141c07ec20101cf214c115402380d2063c3c681a70486070c01181fd0ab5008e01181c904e6144c14282bb01fa08041308aeb04560bcc35a854301ce28bc97040e78d6a0ad44b0870901cd03f603480a3004607240d382850f1a063c1d280fd0e8a1c04222838902760a5a1c4c74503d10a5e10b85411bb60a5c4cc42858576185430086b5045509ce01181c905760a14139861506a909ce034818f034e1e341c487450e02111401183a5039215844cc80230392028c15d85c70caa09ca1d2c473140e07ba139c543052d090e121851304e60e26100835590ae08aa139c1a700d2028c01180fd0486144c0e48285057609cc171c6550b8d09ce15e82e303920aec14b899904e6063c0e482bb1b66281c0d242e3900a072415d82b5042e04ec0f7854109160a5c4df827309f21db4357907909b109ce3c685ff0c2a08ac13983530515) (ReplayFast.packedGroup 6 0x6547a3403f819e017c0ec85a50a42070c1a181a5193a06c41e18ca9079a070c1a181a505ee147429080450ec60b54a8485a9002603dc10b813b0a8202dc0fb803e83b3033c2d2852103860d0c0d28c9d03622bac1e187bb04c20bdc15a805f0dca1e3428e823103b2107415d82cb05c2004c16a85a9056628c45178a331a5a4124763880f01ee085c11e90690a821d0c07682bf11f2278207bc0f703350ace81f82f0833717146a440cf90a6148402f83c70a3a033c17687b3115638b2067c5210a3a070c1a181a5019e17dc3e24131835659dc07b829b2aae066a067c78d0a42147402f81c3068606941e380cf057604c465484f1037701143b182b2826308ac0be8d9b144e271c5118d2d1dea18140e18343034a0bdc372851d042e15248b282b7037616a2067c1b7115a10940b482e1002640a49a1405f8f1a1484098805f02660d141a181a510a6033c340890485d30b9c14d8820819f04cc1a2822b04c20aec09983450686069417b817d01060204372851d0ec6207c2d496cb0c02150c0228d9b144e271c5128ec7144634b477a80830342043c8b282cb03761c3410b851f08f21714258405f82621b943c6851d0a42169402f869f019e09840e182f7068606943b1881f0b520ba464e8aeb0362101443c8409042e04ec0f78e110a82401c5558a31145e0afc07180ed0c263bd48248f770c7244b2204c045010600e423c85c50342043c79684b11eca0b2c50f851f0a1620442bf80ff13e510160d883c301060204919842085d31d8c02285f70d3e08ac30a87c505d213b4278920887130f740a3c5c70a25033e02f92f30a420e2428e80d50b5216b43b18045036204c465283450b4a1e349d983c3019e0b2c0a38b3f08f600e40fb8b37200e0404071857b09590e260988ca5068a4bcc2d2851d0a4232745a28003167e1d2c02285f7012a493c032405f8a3a0b5402f413d808a1d8c29885d71e5a3d947c8405f8b52017c1a285210a3a2cec09e8b4525e616940988ca527660e2420292f30a3a0fd62fb8520827b1eec09e405f8b4a04c428e852104c2070c15d8343034a06dc02f8c9d04562bac16a85a907120fd4202c0652b8214b495943f5810602043c6806305ce0a6c1f9841d103a0fe41cec60b0b8d0e0e33283828713193c33a83838c1639fa02fc2bb0a4204c428e806100be1f1409ec083010248dc0ec41318f1a147429082ed0eba1ec43e087b3070604f41c481c305760d0c09881a48713147429082ed25e60d140988b3a827b169428e875d0a420bb4041838925e60d145a2813d1a9a043a09ec521036216940418081166e0e745178c8f10ca219c6fd85ff070e16a40dc841d07f24e3409e439d99c235141e68b3126b210721c4c1c304560bdc1a181a503620e241f9839d0d0a35340d08007189a1b6c40e8a2f2c5e17fc00284b50afe04f428943f3879a0f7420e93590a250e7634f813b042e221c4d18a2f070e0c541ca8c8f0cee144c43281c9027a17fc0dc43898caa3bbc00388511a9a085a1c1c8ab1af1014e45582ed24e62734029411f823e1cac36542db8786050a0efc7d50e6a16b47288c6323d2222450985450a82151c28286611832077a12cc73525e6171428e80450a4217dc3b1809522ea01942598ac508ce13ac00982db05c216a412c884f1ca1006e465801a86fb17146a480f7008a5424087801305ce2b1423c806509d212c20a3c7350faa49745ef40cf8a3a148497980450ec6542406a85a9194a169408781f70072172c0809007028e038c06742c588021da417682c5021e1fbc044435f8ed20bb4041853319f2043a1acc7d919cd047645c8f0d0da1045e979851d0a421264a26801717421002080c5a90a3a4bcc34f85210a3e3ad40808081035614fc2758045022e193c0cb8d49091a128408e89c31462464c0be85a52bfe3faa08ed2f30d3e148408081ab0a3a0204022851f1d6a14fc2758117032e35242508ca50b4e3314421873b06b216e208bc5a925e6169c2be811701c64fc42bf91931d2a227208bc5a9022e047405a8a1f138615fc77a8fb28203040428785a90a3e1a7c75a8ca506fa147497985a7008a04744e18cc51ca2210c39d85b906be560a08ec5a9232605f42d2865b244e1adc2ff819d2b3e15fa080c5a90a3e1a7c75a8ca506fa147497985210b4e15f429f80130202018c275804505c20e0c2dc8e710e761284421811d142a287c4e391930afd0e0e34f851d0a7e1d8c6c8435f994a147497980450a4207dc1be837706bd0df61a280e30266401c5a34377808a115c067809486bf01140fb87630d3e3ad42fb888f019e36440324097808a5bbc22290db08ce12b41ac80810a22025a1acc69f1ff90d5628a834506a2173c1e58b0b22462c3a1a3c5490b4e48ec1588cdf24ca14244c0433f8b6e43ec99b847d1cb200cc25584eb0a1e14fa192c7370e6a0af216ac2b705aa0c46979833685d30984115813b1cfd0b563b1846117b90ade3b1881e83231d8c0c842739d562f12121c1b7068108b61af83590516432c0e142258bfe4774313421b8a860f444468a2f12c205dc11641cd8e8a581c7d241bd80c6017c32541a78c4a18a4032417b835e306a0a8c8c10a7a1d6c8c4883502f6301a07ec8c108bd02be1f384208147230433c81af279d026e29a86750d99003e04d800f0b8d01a614f826a801f))) (q (q (ReplayFast.packedGroup 6 0xd14430851d026600e42b64149868a052459d8861018a04f45068c8f2d0904f61888521036e14741a285a90bae04f459b932f0b2200fc2e7413d836e175c7968f47026600e400d80a9027a4b420a5c3110a420d140a48b3b036e14740998861018a16a44348a231dea175c7a38f2d016a476c2e5803900364b442b6813d0151052628e8345018a32942d483110a421a7c2d6861511d221a42dc8a231dea34b466288430e5a164401c8b370702025c56040c58b5214741a28133168e001418881030a420fec17680c523162cec2d68149168a18544348a23143a289c6628c67138e210c82a872d02962cc40d4841d033a1ae428f82c5105d06a628e8521000a0c441f383e906bd052e4348a1d18ce3e6451389c712be0f7417f8d971e360dec3e582ad105e23c428f89230d72052c0d4414985da462c59d8133168e22dca8c84270bfe067442b86b507922cc2062c5a9068a04cc5a38521022e2cec2d680c5168a26841d98b3107ba0524396941903b3195435a41498a4222dc28e82ed19e103162d48345022e2cec2d6851d02662d1c29082ed000a0c4430a8869144628745138cc518ce271c421872d018a0e044f782c5021e0b0c0418419015103164418df90d5d0016188851d0a42001406282ed029105ae18b86f4811f023c10b4149808a1da4738829904b50316062800510a61efa090c5490c021684822856301c654c2062c51d000a148406285d7019f06dc06787be818b1694062826103860ad400285b90f1a147429082bb0f7e04845758f19093e04c40a485430a92195410b94131a06505c01c8a31145e28cc0d0855f1c8a25844f38ec7179e09dc16c4149808a1e3402581c90ba218b41b8857300ca111417382991572096c12889cb0eae083c61e8ce30341012e15a85410a8e151410b80390342057c4988ccf13ce40443788d7f03c2012c0c4413185ee259c4fe891f22fe27cc51789cb13d6203c6818bf50de21fec3c28d7f054a07844c34121818a026208ec1c305ee446c24f896681ef45dc6678c8f12ce316c43390ef1f3a152c02a831312f6113c37a40c5820600142dc878d0a420fec28e8345194a04cc2e78b47149203145a292d100722cdc07b8b3b09fa0e0489188e9283228345058a150c36186419883e307ca333c6478d25138e139c2c58867050620dc5fe40f7807201140db85d71e8e49dc9f2819701ee015c94f8d0881ef1d5c36586c900d614dc94f87c8818b00141a285cf0a3a04cc6528521251e47840628b3b036e175c067c8b905d21f0c276811c818b14741a28133168e292400285b90f1a1a7c0578369016e3a846818329065e0e0432a80390b8a2cfc67181df13ae16a4667862d22d2375205bca31145e28cc7798cc512c2279c7638dd517fa39946bf8c2b101e2034644842b04fe2b6415081c50a4625cc35584fe815f29248e88b3107ba40fc87a9635146228bc51985230a4a3bcc662892112c2279c7638dd51cca10dc615880f18622b6413486aa80bf14740998b4717ea351483780390b9500fe0228f2d1a9207dc05684770b01001601f851d000a0d140998b4725e6017c290928f0112441201fc51d007e0b542d4403f800a0d14524851d02662d1c979878d0a4202dc01f80af194a20e441d832d06020c0c1958ea12c5e28c46968e450ab22cfc6658039166e168c2c640b78a3a1d8c00283450a3a04cc5a383dd1662154c979805f0a42031465280b70b9602a401c81b7035606c459f82591675031602282ed0f82022408781b10762542205bc0050b460d140998b4707ba2cc419880850b8d02be28e8005068a04cc5a392f300be1e34290803f194a3a845188a331dea25646968ec7008a1d8c05788370db62cfc01c96ef03ee2cdc00988010b4606ac05b80e325ae0cf423b820f1a5502de01c8b370ec63d1c7bb8b3b070202d404b8564815f147465283450ec64bcc0228e45124215042e58a07167e16442ac8f5b101d02a62e28045033603dc0908013003605aca84403f82662d1c3c682ed0f622d14442881d145e18546478b3b10ce0e1c8c5400580be1b9428e852103860bdc1a181a5019e169401f82ed0f621f043d9822b03620fcc0a481a5056a1e3411880af07ce144c00283951b56510419a8a2f1346288c0c0826304d2099c4428cbf12aa23c447a877d121624b449081ed135a02a406240af83620bb43c6841d084a29341c383b1102e219c4d18513143a193c09d833518ce04c412e88850026474c003403f819e16940e18343034a017c3c6851d0a42098401f822b016e0aec11780af0356004c1708aeb1dde076450e8c67207e051a0ecc22b10ce0d741c381b987ce107a057c03f019e02dc117822b0386017c3c68521037228bc647800510ce144c1c380ae837300fc06780b7057608ac13085a50f1a3a845758eef071102de067803f0b4a1e3411580b7070e219c50e8c670536015c0e18343034a148413087c51a0613b432792b2816f148428e805f03860d0c0d280cf0b4a098401f822b016e06dc3c6929f03720194ae084ed03b228bc647835d0b8e4a1416a81c883b340fc68185130c9e171c364921b0b82085a0dcc03f276504de0e18343034a14840db8c8f000a219428985ff026e171c0dc92850b5102de1e683e721e2144a01fc1c30686069402f851d0a4232741e181d9007e22e441082e10026) (ReplayFast.packedGroup 6 0xecc2d2851307ba1be202fc04f0006148428e8311000a011c13080258006068431f85a90c62150c2ff84cb0576070c17b800f0f9a1b6c49089fd136227a470988570976003c3c289990a860ad4289826904c61c2401580250cae158c06c86a707260572027c31106e21484002887f0766018428e8311000609842d4804f088a02542dc805f03421ab4369800304c2070c17b82b5001e1f348bf90110a8e15142a08ccf1261017e2dc85a90006144c290851d0622001402381c305ee00e410b81ef0a82003c24f925913fa23944e5816b0ac9013e02780050a3a0c4402284f500be1d5c256924f08ee132435a405f800a013c27a84b50b52000c28e8311008a09840e182f70342003c36d8e1313d239141ea85c5037612ac35692ec809f1484002851f000621fc1d9851304c2003c429809921ea1692023c8b900364954224911e80070d1402f8b310a3a000c05b838706221484022875700725bbc0278b3b036e3d1c01f80c527e24a7c1c2804704ae088c137404f8a421474188800500060224652834500722cdc0998b471f6e169c02785a9008216e49478ee52245013e1a283110a3a000c01c8b370b4e3edc2908005011232943ab8133168e013c5a28a4902060fec2a0861511d2007c15385b91bb634b404b405f8a3a0d140998b47009e2d140018311020614841fd83dd00be16a405780450eae00e459b85410b46031c59d861502021be400f8da11e0d031e1a283110a3a000c01c8b370eae01140578ca500be16a40998b47009e2d145248521036e175c09e9277141a282c0b98c8f18ce4d540d140c5808a00e42eb93f4807f06dc2eb803e815f1474001800506221484044c08901020d7a02fc51d00060c442908259068a04cc5a383dd00be4a3c442405f862214740018a3100722564188834500be2cec2e68521036e0bfc28e8133168e0f7400180451e8e49dc0718197067a083c148405f8a3a0d1400183110d3e017c5188cc5008200e42e784fd1085017e1a2805f0621013e05b83870a3a0d140998b47000a0c4429083fb003602bc5058c67018a3294027928f17e9013e5a38b3b10c2013c4b48f591f324754475404f8752013c1d540c58a3a14841888005018a000a057c5210a3a0c440028003068a02bc5a080c5858a0b72057c34502662014062928f018e02ba062c805068a148428e8311000a02dc1c3801b167616a4732814b018d006e45c882110fe0b9c7864003816e0e1c28e834502662d1c00283110a422cfc08b8ca50b2241bc00185b925a2032c2d480c522463944997859f1676172c0db88b91e8e3cb443f816d003503165098a0b1832319c0628ce281970d14099811700064b445a3906f0b222cfc06580ae800706440ef80650a3a0d140998b47022e32948378591167e001418885210006032c5a280af108616a42cf84e11ca205b46038b3a83bf14741a28133168e045c652906f0b222cfc188800301962d1405788430b52167c02287631ca23bfc59d41918a3a0fd41884117868a2cfc05b8387000a0c4428e852105da045c39687310b72011416285f7021e542441781b10a72019208bc51d068a04cc5a380b7070e0c4429082ed23162cec59f958d019639942d481ed1085032e5098a0b1832319c67280c5865e221205bc34502662d1c05b9105016e031428e83450622148409980450ba207dc947406ba4ee065c0ca85f900ca1a8c035929e816f03141a280050622147429081910e5a077c05b81170b9d02de2e681b708b639ac05b80cb168a08f42ba4259808a17440fbc2d10111077e1a28b3b02662d1c0ef8a2f17ea220c1718b3083bf0d1459d81df168a03141888c8f10ce03742b5968483bf06441a28133168e077c5178a35138e25144208345149204cc5a386b510ae4744598902b07ba3c6c1bd812b025a098c13483da832307dc29081911416319c5068c8f068a04cc5a38bf51662215c44283cd09325a120fbc1911416319c1a28133168e2fd459881f710ae2d120fbc3450322282c6338133168e2cec5068c8f1492219c434888511063e6430d83e30cbe233a0c8c0c50a3a0d140998311015e210c0fb825909fa00e40c892d084b307dc65280c5015e14741a28133168a210c2cf83110a4206dc11e80451e8e2f5c2dc92d10f4200e479492770a3e0e8a11ec133168e4c3417385ff261a365c9628b31079a0eba0fbc0c51086045c0f6c51d0a420bb418884fd0ed210041b78e6303a62ffc0659636815f147400283110a4202bc0d4c8b702930b1416140b78c6e17342b98463180d02be28e83110a42210c05784fd11721a8a057c3110a3a0d140998b47194a2924002852113f600e415185b92a9a2cfcad281490c6e18b459d8f37015e0da405b4149980e215c0578b3a818b14741a28005062214842d480c502922d140f6814b018e3994421932f1676167c2e581b71e8e3cb400d816d00c2301a063c3110a3a01141a28133168e0014290872d108216442e781a9007217dc0fb82db03622cdc767845706ee031c07193f1010a18cc0b841ed868a0314099928f068a282c6338149168a04cc5a381df97ea215c59841a9868a0c4428e85210b9e17dc0a1414b82664a3a0a4c34502662d1c0628ca50b5229240a5861d0c3e052439681a9166e150499785a3141a282c65a8c8f18ce219c7ac8f150f522ad20d4c1490622)) (q (ReplayFast.packedGroup 6 0x127c4908a310e9e14f4324882b042e1f2c831405f8612000a010c4df0e1600841458f0d0fbe1b6c31386370392150c13a85ff001e24844b189e92bf2215c007878309760ad428983d1043609a4335805e8043068404b8095034a008466681b501420724238812f0b7a085c2a0859f0a7a38cc32786db00c201ca010c021045a0af204bc1a1012a008401982bd0a7a22d43ef8881001e1b6c15a85ff0c4e18dc78692550176072413a82eb0f7247c42a1883502a21cb40c780970d8a02bc401829f05820a740ed8c3b1396319c61e8c2313fa2bd410987832bf2208c21882df05e102be0c7800f0a3212ac2228d1f1571025e0e485430a7a003c15a8423079a4ddc00996ed0b3e16f410b80610cca144c446929b060e0c14517869b0a0607ca04ad159036e0f02046c2610a0e3d3c70840898c7e0dc2035c455111d01860d28337075a2f541c5405f8a26003c3c282670f060ad406c84b900560e3488584c080a71d240f4403f8ed2094a012d36700f1001630584a68007148428e8311000a000c15a81c305ee009401f821700a605f42d28061057601ac04681ef0ad602240a485b9034222dc115800f00be32e2046c003007e018409d82bb00a605f42d2851d0a42009417681c3000a0c4402280890ed20b140878149105e22dc28f85390456001c44184cf146a144c4e393590d6e0674a84406b800600fc030813b00a605f42d2802503860bdc00283110a3a148441b808918a60682030c025000a147474d852080a714742908025000600141888053035208aa029c51d0a42009400180050622014c044806080a7000c0e182f7007e085c2a489210a4214741888005004a014c2d282b51d36023415d405385da22ac773876900a5013e37d88f325b2244c078404b87c61fac10f8c38807f147429080250006070c0028311094a022416282c3057622ac45b85a50456003c0038eef099e051a012c00303860bdc188851d004a08ac01f850702fa012c2d485430c16013c01c8061001e4592030c6db0341013e01285210a3a0c44001803f0a0e012c02782bb02fa08ac2d4860b04c2070c15a810307f6085c09d81ef00c2292c18a88691cee323c0ce89a5024101864cc8c6f1dea34944e080bc809f05f402281b70bae22b4796804f023e49dc0b6864b0d0614dc974404f8bae06dc796809504c9012e001803f0a0e0c4428e852105aa012c0db88ad0d46191c17096948097000c01f850702fa009411582bb0c0a0c4428e804504c2070c17b82b50a4216e43d08163144628947798e451d8e012c2be80390c8e068435682e1183e1b4c80887d703b607848b2842d04a215441078358809705f411582bb0c0a127c047403f8006009411581c305ee0ad4188851d0a4222040078aeb007e16e41ba849f0072085c02581c9009e0aec701805f81ee28ba027c5d101aa00e43ab8045036e01ac7a3404b80060c4428e8025110200fc1ba8039042e127c2dc8aeb001e08ac13081c305ee012c1c189211446171c1ae403f80062bac007802504560984188851d008a070c17b85210bee1d8c16a85a9007e39fc68186150c1628bc15d8c8f036e175c77f805f06ba49dc0329359026d00fe3b181c3009e085c09d83830a8200fc0d08fa7028d013e0e182f7056a00e42e281a100c20aec0db8f2d009e02560b6809480c31b6c8f786150cc2197c511881d22ca282472283e309b6332202fc1b7034e013e20480a8804b01842d48521000a00944d0805f10fe22842d2804f0b7214741888047000609840e1800f093e2bac02580c5016e025c09d404b84c2150c2a0804b042e025e01c818280c3148400280251342017c43f88a10b4a013c2dc851d0622011c00182610ba20bcc04c84870ae5017e02783110a3a0114290805f1e1e0b9c030828f012e1d5c73140618a421474002805f1e1e013c00185dd03b6127c00185210a3a0c4400280470576017c42985a50c5a195402785b904c2018410b85490189018613080390d5a003c623405f809e0094290851d0622001400181c305ee018402f85a480c3011c0be8645036205b47968f770b3e171407182170276127c293405f8b52013c2dc8521004a000c28e8311000a011c13081c305ee1ad42ff82bb0caa150c3228ee1036205b40d08f2d1eee00e42cf80e3042e1a948fc404f8a42000c28e8311000a011c0e18763103e214c2d485a50ec6207c37282bb05ee215c28986b507ba0c64300803909f1009603180610a3a017c3ab81430622000c012851d00be00e410b80af0a420014023813b009e22842d28261018b000c08e40b78b72000c13081c3001e127c575813080bf1484001851d0622001402382f300060684290804f1142169428e826103860bdc02f87630b721ad477085430a920c2c0e440af8a820dc40e4409783ae55d204ac5c5008a3eec0cd405f8d6a000c0d08521009e22842d2806300c214741888005008e011413081c305ee017c2dc8e711dc2105c20d854906fa085a02fc81f06310096290804f11421694001851d0622001402382610bfe18fc31884eb09de009400182bb0caa16a4188851d008a00143ab80391d9e12b410b81ef0b72119c35290da809f000c290851d0622001402382bb008a013c2ff863f09d613bc2d4805f0eae00e4b7784ad249e085c09d81ef08ce004c69381ab016a3ddc0ca842110a6) (ReplayFast.packedGroup 6 0x31bc6678021077e259c60a831f0bfe076ca3d90ca82bb480c75040f59762000c36a80c516fa00841df86b50a86215c5ab82ff069e27f4594899902ca0c8407a90ca8297527c0108131822a501a023c0cf008d04be3c7812e821f150c7d040859a9e02148848cd081cf18dc21a40c5800600841df91991e7a33542cc408596ba2d3491c87cf0109030eb218784815f194c05740a5a3ea0682010c8530041027641d8a670069008608780c30042031404e83a5061a11ca04ec10f014a008406280e703920aec06187b10d6a150c30085070caa0a2c15a83b7110e386c5188a2f146a111477a896113ce0afc4e38eb90ac6457c0bb85ed145a0684003809d081e12e425d86db0f0a234412f88f48077184c01d411f8a8631fc3008e42821f148406180a50f62043c1a78d171635043e08780c305f24db2087c0c30a4202943d896e10175030e061849f0d6a008415d80c50392150c28386551f960bc2078c6d50f3603c2061d491014a201401080c501861ad408f834b14a22d7c5b28b670aba150c4ea85ad1cca1b546ef8b69163614840988c7f146228bc51a869b1dea24844b089e7138e15840878c1522be17b435786b30dda0ee425c852902ea2d244c78a7901b104c69b68331065200e42938b60823f1ad406180a5100a00840628a0d141628544b08c67138e0ac408f8b5f16ca15740bb85ad0d5e054c248411f818637a2078c1e50de1030e06280f10cbe19840618fe3069629445af8b6716d216b43ef87311c0228345098a0b1832319c6728e3501e728244a340c38186047c9b640f180425b02061c021017903062c78a58814b03c405281a1001e0984010828b09ae2bac06080c3145e279cafc8a35138e28c406281c90db60aec15a8a7301e6215c289809504d2098c4d5813105f211ca098cda51012184c86140f38caa197c33088570a261314133904907bd030e6d782f0818303c405281a10db6008426b8aeb001e03140e4826105760a2c15a818f0306057c061857d026228c45178a33146a3bcc72289e71d8e2ae46f286f11ce63014afc8e132b4e203c88381c5082203cc4bf892f127625bc43e839103d60aa40c480c107364552061c183031e068436d800f04c20aec10b813b19723b742af9417282628bc51a81cb05ae271c0a540a5817605740988a35138e28cc7638a311a5a3bd451780a50dca1c2c01084d701e22bac00780c50392098415d828b03de085c09d8541200e490c6d2858902d615044f382b5069203b415f8ccb0f061b84468863911f2278c2b2890b0e860d4c061416b856a441c169880d0cba2472052c70b0042135c0788aeb001e0314130828b093e063c0988a31145e28cc69689e71d8e1e0c3c295a7057a02940aec039010d02960e482bb056a07bc10b813b0a82401c2c48967014a073c665414b83920aec0f78217027615048038da512ce029431e40f180420314078814b2d820d2c5af8b6b1ca22da20a5c4d701e23f945058c6710ae119209bc34b16be16b45b240f18042031442b80f106962d7c5b28b6b026e28c46628e650e8214843458b1a826f15c426b411f807202ea078c8570042135c062811f2d4a03c45288b65209a2dac5b38b490b5a1f4439d8843141a282c4f38c6718563e5c892888506e609a447a89ad2d9103c62ed81370b5a11cc0788ba30072521a09bc0210bb6047c0988a31198a210c1b185150e7600e4585413190ae176c09b84d6823f13f41a58b6b16ce047c26b904d2a4903d605a822480c32e243988b8a804304c407a802f018a0724283828b0262127c0ae81a1000e215c28984c50042085c0a580ff145e0182010c021116a15041a48095034a193c29e96dc82bb00bc24f8507076e03140e4828b0262215c0ae8649042d05762628541107a249c4a0892b0d6a15042628513056a199404a81770fca1f9c11b82630efe1c242fa860d0256198a0a8c7cb20d9052e45a86270ce643e207ac00301ea02ea0a4c003265202ea0a2c6d516f100be1a5802e828716f43a4847d1d2d04c609880030d1602ea09ec31f03fe3c3203bc08700ee1afa098c0c510ae04c4145850704c22bac0c7849f0a2604f40e183570d6904f606288570262141c1458513093e063c57581c904c2003c34f830901320f446d7963513b228c45178a331de6279c7638de5027a1bc2098d49126fa04c439d85da82631a7c1a58b5f209a2dac1108b4908ca28c45178a331de6279c7638de5026235fc615880d101e13dc1338263008608ecb6c413d985620348838934826f1f3c2324133876e2212098c6d517f904be5068a131416333c4f38c431d8e319c3fd809082431cec44f96c9038e024208fc73b1aa104762a08254822f19e4009410f8a86113488640919a063a843e784fb030e0242080c4e30ce103de6998b6081e303c45b240c5818a000a048c091185503c65d683d116a1038e3988bb68197100c03240c7898601e2059c14501650316043869d017502f609d834b05f902ee35f9567051502de0c38806815f195c47a40a18e262eba02cc00f056a1e0c02c8784812f07242a1800f056a247c490929b13d626c41f0878501b21834384409587da144a030c021116a28ec32790f8804300840d08f0d0f7222d403090c10e8a11d475c81fb039a1214508406190ae144c1ee84c50042068431386370392150c78687b9116a)))) (q (q (q (ReplayFast.packedGroup 6 0x63600d8ae8830f006c6e2417f803650c20bac01b2ab905ce00d837e82db006c1ba416b80363ec20b2c01b232d057e00d822e82bb006c115414b80362dba09fc01b162504f600d8bbc8273006c5e5412f80361f1a095c01b1769048665b8edd145e0aa4aad411f80362ed46cd8ba281cf1eb443382830de103862e4874f0a7a0384073930d05360a544198c1b035e0d8208dc01b292d03d63f688ab0dd1039e460874f01c214f4844930c804306d401040e18e9e17248ac952f0066306c1688f3105ca004a06ac53d22cd033600d8507057608ac09d817e815f1874266405d8da60174070405380a6210a050c541210e2b446ca408591521fb43a785d70a7a17ec419882b20520a542b74053813e2832010c3b101cd006e042802100a622e400180a102420214050801b0555028602980030042028404282bd22960a12050c00300a6006c010914b010a3cf204bc2430da102361f38013035e1082029c00300a6214c0428021011a2b9c45b88570036098428982bd0a0e025c81f408d90a61ad4050849f031e003c15d8085057a014c0108003077e141c32a808d04c214546819417233228c44b681a51a5a391411984130882085ca098445067d0236001808d00a502860298003011a006a029c8530d6a02bc0e485430576180442b8513010a0af415a85070caa014c13080a101aa3f2c5178a37025a04ac37086e312c217b438484b9042a1302029c0af10ae131428982bb0caa02241ee80cd000602143d890c11d7207f4222805302710356300865521e6457a066c853015e127c0c78507015e072415d8085057a0ad435a88570c02150c32a84c50a260254490891f0fce1f944d8817721761c242f685ef097604b409584c113be08440e840af90a6000c00d885700421ad404280ad015e1ec41a78b23165e2c7458c86550a860bfc1ee8c53023e033459340af90ae1ad4042834f164a2c8c5978b1d1f822c62056c11508e5025e5188e4526f2046a046c021077e22dc8cc8f49147902260d080070db6025a016c54f0aa2234447d8503015e00b2042c12f003608a404280ad0036085c04481c90a822bac04681a101ea000a046c0ad0036085c36d88570d6a199404a408985aa021600d8229003602140d0818f015a085c00d82610f9a1b4c09e4085803608a400d818f010a003c24f808d0eae0aec056821704c200847088a311de634b409f80450112174406a90cf00ca11141738f510de904fe05682bb042e069420986b4811b006c0568217004208a40e48541057609844409007011a03a40e1803d034902160428002827b1ad42a4866510ae0252098c6650a4d02b6056812f8006008445b83bf1aca31e4916818d199a21fc18f81ff1e1a00f476640e787ce108a056c02100060efc9508003015a006c24f885304c2141c0e488570a26131481f8a3103ce2482042c021077e059409e90ca8037214c00180210262021400d4051a0aa1abc359849100a2249200dcf3d025e006a069c36b1d41013e17f86d31d9647a45398545009d006e00d80858152008200dc01b1e79011e58483f1170d006e42b801b010a11cc6ac8a0b18ce42b40ec8046819f538c52940858036021427e80ad0005021635a8857000602b404240c586aa210a056c021054601f2050d0ad0caa011e6e78b5080370084062859f00362f1402388571a361ad45c185430b62168c58a8b93036e045450391bf177e09cc39a86db1d463ee423389d70b2a156433d821901422cba023c01b018a167c0738b830b622c540238b2f004204547d74047808e008200dc021003602a608a80028037006c79e40a18ec602a200dc12f0006006c01088b902423cf200dc00301ce034c06780c50b3e00841df8857003604f401083bf1fca3f8c0c190cb06421e3478c831f24da54140ed80ad2a56165c233864f027e28c47798e450de20282073c0d301ce000c31b93c51e79039e07380c481e714ac03e40d3818a034c07980e7800618dc2cf8021077e335413640cf819e03140738003004222e407d8121836e0ae2073c0cf01a6000c31b93c501cd034e062802101a60d0408a8f7a81a700847bd83bf23323cf2067c0c501a6000a00dc021019e006a079c59f0042011c1a040d3804222e41df894f02d603ea062c0c501e6215c35a80d302422e0c5e28b5d177e150ca55812f165d048607980d310ae0484097c00300420efc9504121a8b240b40908bdf28c90486884902c81a7000c07980d301ea5472069c0d3028603ca07ad3350041034e07980d3068a03d2069c02101e61ad442b812114623314421872d0006410c9948d710872034c79e4121a15a199481f8b4c81eb00845a083bf01ea090486540f580421ef43dd816527ae329a079c14b018a03d40c18fe31fca04bc4218a0d1426282c6678c1918ce34640908b79175e313465b8c63180a061c28280f2824303d40c180c5025e210c5058c670242215c0f3815c8243057c07a8fe3030604848e891e8824303d40c1812f108628340af8a0b18ce284c763812082bf031407a8183025e210c5058c67141a3f8c35a885702ba150c0af412f80064cfc01040f581ea000a090c9e706d204bc39d928f2b4a227c407827f024103d607a802110ae05b41058a31198a0454668416d818a215c35a80f5224628345058c6702ba150c39d86d502bd05ae0b2801a82bf) (ReplayFast.packedGroup 6 0xf404080c98d16000a040c3510385013e040804f019e559c04380458ea2011406440cf8102524402780032ace052c043803907961a2c05e8abd04a628ba040c003044a020402780cf007a501c09f800304be03740bd8e9b002a0e1c9ba84f30f96306c43380a31a3a079a067c003009e097c0408115280e04fc13980c704e604fc7ab8615280e28145118a1d1a5a319c06780cb86a20942063c00301960bb412f875100f6037403e80030a72117441787cb1dde037c0634081800608940278649010102ce3f7852f105d0206001803d009e501c2c980ad00063d5c23e813f04be53ac06582ed0ea202042fe80b3032a03e40c58db5235a34343e580db070e114ca12888f144a12d420640819a22193c23e875101ba0204059868902a20742059cc1b0419020606e80810fde14cc3428db5105e3b7c0b280b50165032e00182231a5d013e00180cb2ace021c34a9491009e04440ea834b16922da45b387310da60bfc2e141118006021c34e9566809f000c0a580872ace013c2e081110eba080c747926b035a0c9c617878d070e06440d98259134504461a5804f2ace021c11b811116d22d9c7008a0b18ce38d2088c0872ace005e00180170ed20442027c57d029605a40a9804e82970d2c0a541538006021c0ea9566809f04dc347834b06a22d245288b6916ce2d943988e010c2a50645068a0b02a6197c6338957009d05a60018087055e559a0acc2af0005006600c80028197032c054813f86a204fa065c0030196089208bc675022d020e17688c10a7a00543b485c9034e56b44f886c70106200a065c0030e2e0bb40658193118202a4a0381590a7a1da40b480f3068215520d3c00326ea4dfc5ea9475058e3122079c0030b9203cc74d4169941a282c6478c6710ce0e1c0b440cb8006032c11241699066389420f40cb8006064c38b81a7040a501c01f8f5700eb182c46080151d3603743e581d1103a193c1e6816921f100fe00182ed118216d470380cb043600fca3a8075035e271403e4205800617040db8a4d048e08140cc83f926ea14ec3509160834f064c46081a6840b000c13e82468327000c0c98224837b000c06b8323040a06f4001826506420ef411541938006064c27e8717022a08b4167403d807a000a0c9c003044a000c10f81930e2e0454116c555280e28345098a0b1832319c116827386a22c22116c3511f2e323c5378b0d14822c2c4cf8494843f000c0c9821f044b045479e421f800602b42cf800305da04543b4940700fa14e422e852b066620bc87d85770f9617fc01283871b2d064e5ae8003043e2d541168717044a2c640c98842845b087c5aa83fb16a61cc47008a0d199e323c116421f843e16fa137d6e50005038646080e0823304644324265800615e42ba86fd186d097e0018745265108ce308823284bb000c03d80f4845b03746df8a0510ce056c5a986d5290a08b212dcc651b7d07de30581f684b3193c98042578b3206a6031807c81a72814a4781a9281205d406991e48363000c3a48ecf05921c0a097d26b0005020e041807f0bbd0116001853d0bae1a2c0229681096613c409741198362182cb5b40c9800614f43a785d7008a005c9ea82d108ee095c064811884af306c9c080128137000c3a7926b2312019431480030e9e49ac8c48065036a2304051809b1836004c172848284ab1d3c60d8d471e62059417282eb00ca004c278924e82f700540bd8bd481c3000c070807b1d35022e0458d9b16c9094e6478e5a84a32c545848d451609090e00180d70ba24202120ca6d00a62df2026c04d174d08f600188a90a7a1da42eb8017008a1e04259843d2d0240a47348c3284774f340014237a662000a104ca0d191e0822006c00d000508ce1cc886a845f000c2cf82ed115601f4295876927a108b602f8b5301ce0e9a060c0c114a908ae34b8002818f13d40638578845310bc594421180be0842112c00316aa1ce439a8b190e2e2d5a110c0030b76267210fc00316a216cc4da8afe83ff000c2e4848883eb187c49b40978b3e025a0d3c0030ce643e474d8691034d055e02f8a4f02ae292a065c00303fe07d498680ca8437000c17685b526fe3594658853b0c6a14ac18d81af1ad2520c72a803e81c7038c5df4215800601f406f91708427017c5db8ba30b3608463028406841f4aec001420b8da6469463d42099b364a145bb41fd8cde40ca0f8cd0723f23efc0f841fb8c16243443241f78c0a2dda02bc1b7115614f42eb9159289a2fe402b868120523af441241f384f226920f3d23b17ea2d320e8cfed110503f62148cc8804307a407e8021094a00ca010c1e70b7a05543ad853d118212c477f847903a2004c172802083db2304a2681b707ee082207ec1e70b7a055446080fd05da00540e881b52dda00820f4c1af118214f433f8e3a83cf16f429e88c1248e1b1c0da82090f820b9401141e1885618e20efc8c10ce643e40ef86290f81077e460867321f2008c17581a6819b03340e441d9801e001c1db881c82ff04f40bf8cb6837b18bc06f8064830306042f6401b803606f20ebc01b0d31074600d864a839b006c321406d803601b2008c01b0021072e00d8292838f006c17740e5803603920e1c01b25a906ee00d92e2801b006c00641b18036145a0d5c01b1ab906a600d86868337006cae0419780364eca0c8c01b2641)) (q (ReplayFast.packedGroup 6 0x6ac0c685d5292202a40048039265e28346478a63009e168c5668c6f23ae282c6928c670a823b0c9aa8cdf017b05e4138405d804e08dc01c804f001602a40048bc516d62df45368bb9171a08d49978acd141a284c5058387073e0e8460c8c670446067c02e8bb08073002401c8182809f02a4027956680ef002c0048103046a0902027c0c900ed00e606480cb0451002e0549567019202a4ab38039017a0134054800900ee03944328a230d1e150c0c18ef3010228947638e450bb6009c027867d0b8215f41bc81c106962d9c5b486d326761f5c8b2844b06060cac005871913061042072c0a90c161a3a027c0090152013a05ec0270ce6078c054800902fa013e1a581bb2921013601382370159009e05480f7009e039401380e5017a0132013c0270e5a0522072c04f01ee02a4004807701b6009a027c04d0152013c1379566817b02a43c681b32acd013e02680a9001201dc027886514463314056803909fa0392027c009015205f426b80f7281205d439d80f509fa4a048918a0b017a02a46338f150baa506408e804e81eb02a4ab380390099039606d884280ef002408d404d8152559c06480f701ea07dc03b84fd015200240c1884302c2009c5068a0b142a013464789611a4a271c07240f58152559c0be80c9001202a426b80f700ee06340c381ab07fa3b0a072c00900220da430281c71b36341c0f888690ca215240a7891b050e17b426988da80ef02b406480a901ea039407a800902fa06340c386150b5a10ca001c0770005089619f8002804b00940014135826a000a089c1130005088e9508002843f100c001421b898e000a02fc05f054d083621d800284130fbc001420595c6000a101c717000507fe1ec800283fb466400141eb8d76000a0f3c599000501e603c800283ab09b400140fb81f6000a03dc07b000506ceb708002835f123c001407d80fa000a0d6c3b5000506a602f863a83474ca40014195936a000a0c9c05f074d0646aaa800283174f5c001416b9e0a000a0b4d61b000505967a4800282af3d8400141539d6e000a0a5cd0f0005035e06b8002828b0c7c001413780be0d9a08cc05f03d50456193800282230c84001410f8646000a082c3ad000503e61dd80028013004442d800881ef02a4ab3800301520aba07ac0a90032559a072c0dd2d7e009a027c3d316bd0026001804f01520022069c0030c464842056c0a92acd013e054956701be013c06080ad008a02a4b5f40ad80064cc402280a90206034c4218a0d199e346404f96a4809f030405494910152040c02780ad0a864df439896bf007213f4072865501ba4e3476489a5145e12ec1a380f681cb29845b28b87013e19945178d32809f000c05482af03ee040c05681370a86013a06fc0a90295034e00193310152005cb6a40c18b8e0042056c00301520abcb52408ba8121cc40b5408184b629b2037cc6f191e055a00ec00305da0eb41f588ab083d004600e8087003a559c001868b003a559c00e814b002205f403780db0bb619643d08081046e04645118a1d198a210cb6a80390d1e150c40593170da64d72040c003003a052c008817d0796009e09b802680df000c00e814b002205f411e80dd0796022c09b81f71446287477a8d2d128601bc3858039017a043c06085ef010227f40a295030ac241fc1874081802205f400e80bd026e0c741968f8480df0074008817d029603743478fe30696001417f8b4880a72dec3988b78803b0074040404f9da600a4029401d8192000c008817d007a04fc00e8f570c16150c16794eb009e353c47487a110ca03ec5118fe31ff1013e0088617000600f4a75801102fa04fc00e8f570c1611cc4748d4f11560bb406e8a05004e288c39687311dea5b9c52580f50fda02d40b28f8d1af9009e1048842803b0b540018011003a097401e8d4f29d6009c12b804e804f0044113801d846200740c1803d2dce04fc1678d4f29d61b4c013804f00be1e84008817d06a20bfc582854913fa417c8b28a1d0bfe1844307823f03fe070431d404f827e00440be827309fa181447440278006004401388ad0b6a19f470381a91901009e2be813f0f421b4c167801102fa09cc0b18c1f143a323c01382ff13fa15442a7806e803b00441178fe3007a5b9c09f94eb0e6203740018acd254a238a008c01d2ace007404380030d16034c00e804f002202b406dd6ab0bb502b600e96d50296524434a804f0bb6196442194190f4228345098a0b199e323c7638c6704b613ec1a5880b16c202b45af40d38d3a000a008c039003a013c1a5801081971cd49ca40c5963a0d9458140ad83fa068a00ec01d010302a479e401d80060fec0278231015a1a7c040801d007a501c09f8f57059e353c07d826f29d635643d088e90e7628345098a0b159a187c30e8ccf1d8e319c1cb8dbf224a234c43e880f18be26443ed8042803b000c0568237027e013c6a7808106b653ac3d0801d143a319c062401d8006219443385ff070e07fc9c7801d004903160568237280e0b3c1ee8351009e353c5508884815b000c040824f000602b427e804f01ca0fec08a813f04e653ac0628f571ab2185408288e9171903160018115015a13f402780e5018a282c63390ad009e039406594e2815b000c040804f01ca045409f80cf015a35645068a0b191e279c63380d2819f1d5c2c34081809e) (ReplayFast.packedGroup 6 0xfe00481051182141c5ea8a0f1aca001c0da81a5079a0f9c01f81c90096085c33280bf1119012e33d88c11d360cec87c85d302d500fe0d681be8073002401285070a2600fc02582bd0072085c33280090022002c0d0818f0e6607242a1860b0da6141c0078089000e27941838305139628745788ceb046618f201cc00900960af401c804680970024012803f0392011c0d08507009a085c332804a809b00240e488c10a0e012c32780151d3643e427981a6809700242a1818f0da6254c04a403f8012011c10481a50716009401f8083008d00fe00480470412069401f838a808f002c0048025031e141c15d86050caa00a2017d5ab110500a6004800b0a0e001c48040258b8e002401481c9004a06840c786d30a0e131401782bd0e66011c10b8541000e3212023c00900730d3425281a4805f0024283851307ba131401481c90342063c3698231001e001c017821707aa15044f48a310816030c94d87831396098c13482670cda2a8c497896f0232062437a402f804a19cc460801521f218940d340298012009410481a5069a03cc15e40258b8e00240058011057606840c786d30a0e201428984c5004a072401c82bd0e6608640178a31145e29ac7228921191e370c38c854500521fa4b5140398012002c00882bb039218540c7803d034a11cc01c8047146228bc51a8ef5191e271c0fa8dfb21de402402a86ed132e15a408582cc808f0024005861507ba063c7cb899f110a1fac38788dd11e2265c0148a23144e3bd44ac89c725b2041c0848569089a0b32014c0090016063c87780288073002400580110c2a063c369804b015e00bc5188a2f146a39144908c8f138e00a405889ab216623c2017c00b001200440c786d3015e012c1ee8f97133e221c47888dd130600a45118e45124228242c18ce6805300240058011031e07d48048808804b002428982bb031e141c0d08025057a1ccc10c834d034a065410b813b1a8a12bc51889591c8a4b642c28ce6804b002c0088009098a144c15d83fb031e141c0d08231042a085c09a813b1a8a1b742578a31145e15344ac8c8f21de4024537880911be23e44ae821d25b203a409b401180120ad2005c15d0013002c00481ca80170134008885b008e002c012802f0902002401480fb002235645068c8f073a2812017c00b005e0094014872d002204140d68205029601f40b2821b037e01e40af847700d64f6c25f82490371002e0088039005e0044014800b049a041400480fb0182037476f80b50221002e017800b0051011e008803982ae00ba014c02f0052011c01293490306004400e80252692060c0088105009e00e402980dd00de018402e88c11aca0f3403a80110062171a03ac0e3004901be0129349002204140c1800900ba23040f48d6507ce0cec989811080bb0094027803900a600240458473140a32442aa404f804a04ac398813c807300e4023d6bf004900e6012934903061cb40048011035a081403e821b02ca14e403c81bf0666007427e85551416319c01c817f027100e600880252692060c0b281ad040a06fc00e800900fa14e4396821b00f20ccc27e8555141634945068c8f01ba171c6cd8046804b00940178029802200240ab8f3c804b0024012813e804f081403e8635043d0096008885b004e002401280fb108628346478029140a030430580c48053002404380290012009c01280fb10862834667808114263b1c647801106d20fec126948f140a056c30e819305020a0c949904f1d522ec2012c04d0012021c00881ad02ca06fc01c802501ba13f44218a0d191e083c08f40398052009c0048011010e0414102807d0296044403c845908fe110c1258245097e13941f38801043e107403f85b5022500960048f3d004e00240088087020a01f410d8025098601aa014c02f00720134004802701f600441fd824d0052171a01cc02701c2009c00580dd07f600240088369009e13f44218acd141a33146678c8f1b7e28140ad80390181013e2c980268073183c01c821301e2064a005c011020a00243a8820500fa06b4176807b01660bec1f388c1001605ba013c027009b002479e40478012011c5c38665175900e659782111645009e013885b0021009e0178027001200441fd824d009a0d047f180dd00220da44218acd141a333c64789e71a32281430f861d007100a64218a0d191e182c0148864809b03740088027049a0024060860b10ca288c662884308e616c458a8075038500e60c980e704f62ebc5db943f2bf100a62a1860b00220da442183c51da62834143802909ba01ba013c02f01ba0024008820500fa052c0ed8fe329d6238c378859f1826087c5128db8801728ac686400981be02a4005872d0012068cab34009801602a400480da801700e40548027009a002c0a096a4804f1e4401c80270152002403b823728c100e605680390152002413780db004e034c0be80a9009e01740659491001617542d1932f0a822b345068a0b18de323c6338d2526aa475c5318cdf017a002c2d18541265e282c6928c6719be28346478a63159a31bc8eb9355004e1a7c008836903263d6414083d68017002c05496a68197009c06980a92d49017605480090bb5013e004803904de046a01cc0ad0072013c0058027015208dc02e80e510ca5034511405d8192009c11b8039001602a4004817d00ba))) (q (q (ReplayFast.packedGroup 6 0xa400681c90c16150c0c78007093e00e40d280731c1a03a46ec8105134a04c40bd8c6f12c229cc0198a4b013a17bc12a814d12322b7a01cc00b0012127c014853d000e1d3c0098025042e199401b88c1001a072430591590bae006c35080a11b1213143048105011900de0048029118200340e480130a86001c2cf80fb036e491c3a7944d010a006c3278507093e36246a380d503321f2c2108105012900a60058009003a00340e48013005200b642d802b893e131400240298012002c012800d03de04ec15d8217003a0fec0e480130c16150c0c788050a0e00c4352938d016e0f8c70689c1145e0142012c0070c92002c00482bb003a00340e480130c16150c0c78007239a127c283931d000a19547778a1d06060c046a087e70fca319c25d8f9909810056004800d039208e40034013802a004c0434015802a004c00380450175008e24f8513098a469424940158016002415d800d02fa004c14581c90c2a281450e8c67144e271c0108015010d0086005800903920aec30a8507042e04ec06681ef07fd00564f780068027002401081a50716004c003817b002a3a6c07c8c1b1b12028a010c0130a7a51348ac86a1022d007e3248006802700240058011001a072415d861502fa0fec283818f00260694239801f042e04ec7068d2d00bd007e005800902fa141c00681c9057618540038a05143a319c23e874f0b8e144c5fa87cb0e45004e00480110016001c3a7800d03920aec30a817d07f6141c081803d006e085c09d81ef0a82017c00f8d2d1bce162405a84670026041408a872903a62842009c0090016150430a8513098a35148e48a2e801b001c020800d010e001c0708009001a001c009885b098a127c0be91cd0012069410b813b05ea16ba009c009001a069400983490515004e00980e1000d004e0048013057a00341424013801a021c004801300150036010800d0175008611b8159001b002406b818f000e08240c880250fda0974006849f057a008c010872d0e4a0a2408740258012002c0c885130a0e0f74104801d004a04ec4d1838703f900962c98006803b00240074013800e141c06382ba800f0024009828b051a08ec003801d002602ec11e8086803b0024003800f0576004c0be828b10b600240058011034218144328a2513d6208c50e894312be1b6c28984c508160e3c1e793b506f604a4131826904ce00b2009c009003a080c15e8013000e015c14240138012007437283fb000e003c0be88050026009442d8009001600440f781c9042e152409d82bb0c0a068436d8513098a102c6ec9401040e248429386dd143a26fc2368447136203bc119886b0d6205dc57b40258012007410182bd0012090c1424023867248ba00ec009000e007402b86170555007600480070026063c0d086db003a0af4399885b0043002c004817d0576181410b8549001e1314490905f136207940ee8d07005601b200ec009002604ec003817d042e15240d086db003a04d401e80728027002c00481a1000e1b6c007817d10b613140098017800a0722009c009000e216c00681a5115616dc1c582ed0ed201f403195ad03a9001e004800b000e009401481c90c16076428340078016002401285070042085c33281a10db6005c10182bd0052072430585430dca086400387b30f6a062c0d283411c1a26944d48c6f12c20afc5398c190ac205dc07e8638800f002c0048507004a003c0038eef0576005c29e875b0042085c33288c1040600a40e4860b08a2008c8f882e50026146c28c944d095206941a084451c1a304488140218012002c2838025001e001c77782bb002e0084004800b0022009401481c90a86144c28381a1001e001c36d84c5081602544908a1d0cd627a411980d88053002c0048029004a005c283800f1dde055415d40258b8e0024289802500720a2a014c009000e141a012c009004a085c01481c90a820a5a014c009002e080c15e8009069a06f40d240258b8e002401f85c70012009400b85070342144c00780070052077c15d40298012004400586db039218546fd881d144a28744f58c670f0a267c1348373131626b48b240258012005c11081a50012005c101838a802f00240058507031e005c10b804b0cca00940e4860b00510096004800b0022005c10b8507009619942a4804706d2009414581a1031e1b4c2a9800f000e00a465b8c530c22183c5188a2f1de6323c4f3921d00921e143c18055126624fc0e784bb12f60484227873302321bd2025c5c7008d00665188a2f0c22178c4908c8f057e0c0c90e8502802f00940438009004a0a2c0d0818f0a0e012c0058011001200640818047004a0684283823703920edc2e38017013e23fa00cc009004a0a2c0c7850703420064025c2bd000e49e200cc00900160aec0128507076e00640e48615001e001c40e40478012009401fc28b0a2600e6004800b0a0e003c00392ca804b00240c785070342009402388c1007200fc15e87330096072402682170cca001c02781a51c7a3ba4706404f80120af408281b708420f346cc8e3c809b0024012804b008e00e401f85070012002c00881c90a8606840c782bd0e6604141b486d30a7a07a40f685bd0066003c0038e3d190a275c1808ccf13ce2bc46758785088a112c255803508f224f40348012809700240128047007200fc15e82090509) (ReplayFast.packedGroup 6 0x6600180090132007400580070012004400f8023093e063c01281c90a86182c5028f271dfa288c51284d508963bcc76389eb25263aa46158dbb054209fc00c81c509720da4135893f127a00d403888df11b203ac09280b901550066005801f000e007400c80110012063c01281c90c1628145118ef32526008c5128ec71d5209fc4f58c2b0542127c77e844b1e4e13545148a1d0a8615f428989e509f609a40138043020226440c284c5024d009e0058011000e007c32b86a8804b003c00693bb0ff20092011c01f0016003c004801d004600b40e44025801e003400480070016007c24f818f004a487c22282bb0c0a3bf2011c0230012000c04c4023801200740118a231de61f2c0c78ab9088a009400f8009001e127c10b85490a022482012c00f001a000c90f90310449008e0018009000e002c00f800f031e058c6d482bb0bfe216c04c84c50043003c0068009003e007424f818f243e172410b85730a9211148bf401f82fa003a00cc881001f000c0068009000e0074005850715d6003c77782bb003207241c182170286000c0048007003a002c0088507001e2bac00c81c903a219a4305881d07c619ac4799285144a27ac0c7849f1b7607e40024019801a01040018009003a001c0058011001e141c575818f093e007c14583b70266207400c9634803f0024001800b003a001c00f8513031e141c575800f1dde0aec2e48027057a14540108a23144a28747798ec713d6319c078929303ba0242010c003001600340088009000e007400f85130a0e2bac0078eef05761724013851503220fec24f818f1b52523c2ff86110c1e10d40c98217050625b490d401f8006002400e800b000e127c0c7800f0a0e2bac81f83dd06da20742f19634801f003400f800f0e92052200fc5c70016001c0048003001a003c2838513207e28bc6478d13070e032415e8749069a06940d8814502d2065c37f81ff2b9e223a007c009028e002c008801d000e00240068003093e063c2838aeb207e0f74517836d103a58d464789e7086e1344a47900918560e6402a880904d226344dc88cd135612f43108217039213dc34f8e91019e1452006c009001e003400bc0c90579003600580030012001c100800d014a0a2a00ac00b0c16150c0c09070801f0024001816d10b6000c004800b000e00440b6817d031e1e840c1800d0516068428984c518f60e3c1e793b50416288c5128a1d2afa3bcc7228ec712be30ec3eb837b038a23ea006c0090342003400a800700121f3436d817d001e0af41928dc313ae007c41d854901fe085c1108284802b00240d0800d02fa005410b8549003e005c15e401f800e002428091de802f0034118885b000600240058007001a05f400a82170a92060c0c781a10f9a1b6c1008513098a102c49080c320be28744f4826904c608cc70984b703510056001800b000e002400a82bd0306063c0d087cd0db60804006817d1b86275c42d8ccf191e279c28995c9046652ac0ee855100b1005600380030012002c118857d0306063c0d087cd0db60804006817d002a216c28984c5002e072407f854313ae102c061905f22fe3db450e8263089a08cc0d4401780fa018c0f34015801200440058007057618140498f270d7a3bf42918525082210a45234013800e002c004818f0f4205f415d86050a02023a006c0030012001c00581a10a0e1f540b6800d0db6003c15e83251c7a0344017400f80060024005820102ae0b542628016801b000c00481a102da032400380090a0e1f5415e8325286e051a003c00300120982001c0090026001c3a2812f001a0054145918900060192006c00b0012004c00681c9000e0aec30a800f10ca288c696801f0fda5ae42338021042e04ec0f790da8043001c8e6801f80160024003800d002a0a2c00781c9057618544328a1d18ce289c4e380210a0e41b43e58132802b001c0098745002a230400f8d750a7a14340b3401f80160024283801f042e0094332800d0392182c011854100261b9400381eb034a38344d28c6f12c209e415f8a731bb605dc0f085ec804b0054009809b000d008e009800d000e07ac07d401f803e00560058009000e004c372800d03920aec30a801502fa1fb442d8543239a5ae42628217027607bc23389a703e63e4a00ac0090022002c00681c9057618541fd800700261d144028507002a085c09d81ef0a821a3402f92a7134a270477a82b119be489c01d8490802b00240058507001a072415d8615000e004c0118543039a195400a801d1dbe37ec0fd938d016a288c09189c11dea1acc881819d088a3ae43e081d7076205c2011c0090016001c0098507001a072430a85c70a26003c1ee805b1039004e0058009001a0724009854300520a2c012885b00450096004800b00220094014828b002600340e48507076e00c410b91af087e28bc074809e8063002c0048029076e141c00681c90026182c003801d02a22072012c025001a001c07d80850012002c00680290026072428383b70066085c06e80308067003400389ef01f500960058009002200a4145800d0392004c30580070e160aec007849f10ca3a245118a1d0a0e34b44a18015004a085c09d808f00da029ca9c90da802b003400a81ee805300240038029118200cc28387ed1aea08342fd806680670024008800b0026009410b8665006e)) (q (ReplayFast.packedGroup 3 0x7c00180410392182c0b99103115a03ec04b81b10036066a00cc009003e003c003800b001a004c02081c90c16150c3a48a07215211f40d787f90e523be4222815305121c1200ac00f10b60034004800b003a0044003801f00261f2c85480410392182c73c8a1d128628944f58513098a023c371877b0efa0054838812d0b39004e00180090132007c00580070012004400c82170a92008c24f818f002607243058a051dfa288c5128a1d1de63b1c4f592931d5230ac0e2802106d230a4086893c8043002400e800b003e004c01581c88027003c42d801f0012002c00e800f0032085c2a4849f098a004c8b285ff0041) (ReplayFast.packedGroup 2 0x900060264007885b003a001c0058009002a004c289800105164e2400b4001803a003400480070016007c00880130082144c26281c900320014371860b1cf2288c82480151e4e147c10b8a251d8e3bd450e85430dca09bc15e90e50036135431c8a87000203b405c88f68037002c004800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476681 : (runProg 6 (evenMask 217) (s2476681,get4 s2476681 0) p2476681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h53 h58 h59 h61 h64 h91 h100 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476681 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2856 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z3837,Z884,Z884⟩,(R u28 Z1593 28),Z2330⟩,⟨⟨(R u71 Z312 71),Z3211,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z3942,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1789,Z2416⟩,⟨⟨(R Z526 u91 91),Z3388,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4019,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1973 7),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3645,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1453 u61 61),Z4121,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2175,(R u53 Z2719 53)⟩⟩,⟨⟨⟨Z35,Z2896,Z35,Z35⟩,⟨Z925,Z3875,Z925,Z925⟩,(R Z1636 u92 92),Z2351⟩,⟨⟨(R u1 Z377 1),Z3294,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z3962,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1842 100),Z2437⟩,⟨⟨(R Z579 u92 92),Z3458,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4039,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2013,Z2639⟩,⟨⟨Z749,Z3713,Z749,Z749⟩,⟨Z1497,Z4139,Z1497,Z1497⟩,Z2224,Z2764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u28 Z3072 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3903,Z978,Z978⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨Z440,Z3310,Z440,Z440⟩,⟨(R u71 Z1152 71),Z3980,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1880,Z2470⟩,⟨⟨(R Z627 u69 69),Z3531,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u28 (R u27 Z1377 27) 28),Z4059,(R u28 (R u27 Z1377 27) 28),(R u28 (R u27 Z1377 27) 28)⟩,(R u57 Z2067 57),Z2665⟩,⟨⟨Z792,Z3759,Z792,Z792⟩,⟨Z1522,Z4162,Z1522,Z1522⟩,Z2256,(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u53 Z1011 53),Z3923,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u100 Z1733 100),Z2392⟩,⟨⟨Z473,Z3333,Z473,Z473⟩,⟨Z1194,Z4000,Z1194,Z1194⟩,(R u70 Z1935 70),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z664 70),Z3591,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u28 Z1393 28),Z4092,(R u28 Z1393 28),(R u28 Z1393 28)⟩,(R Z2138 u58 58),Z2688⟩,⟨⟨Z854,Z3793,Z854,Z854⟩,Z1550,Z2278,(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3854,Z894,Z894⟩,Z1615,Z2334⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3235 u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1079,Z3946,Z1079,Z1079⟩,(R u100 Z1828 100),Z2421⟩,⟨⟨(R u28 Z533 28),Z3410,(R u28 Z533 28),(R u28 Z533 28)⟩,⟨Z1269,Z4024,Z1269,Z1269⟩,(R u7 Z1978 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3665,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1482,Z4125,Z1482,Z1482⟩,(R Z2191 u59 59),(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2905,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z945 u91 91),Z3879,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1644 1),Z2359⟩,⟨⟨(R u1 Z386 1),Z3298,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),Z3966,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1846 100),Z2444⟩,⟨⟨Z590,Z3483,Z590,Z590⟩,⟨(R u28 (R u27 Z1323 27) 28),Z4044,(R u28 (R u27 Z1323 27) 28),(R u28 (R u27 Z1323 27) 28)⟩,(R Z2034 u36 36),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z760,Z3721,Z760,Z760⟩,⟨Z1503,Z4144,Z1503,Z1503⟩,Z2230,Z2768⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z989,Z3907,Z989,Z989⟩,Z1699,Z2379⟩,⟨⟨Z450,Z3314,Z450,Z450⟩,⟨Z1158,Z3984,Z1158,Z1158⟩,(R (R Z1904 u69 69) u117 117),Z2483⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,⟨(R u28 (R u27 Z1381 27) 28),Z4077,(R u28 (R u27 Z1381 27) 28),(R u28 (R u27 Z1381 27) 28)⟩,(R u57 Z2076 57),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z802 1),Z3763,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1531,Z4166,Z1531,Z1531⟩,(R u100 Z2260 100),Z2805⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u53 Z1022 53),Z3927,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1757,Z2396⟩,⟨⟨(R u27 Z484 27),Z3341,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1202,Z4004,Z1202,Z1202⟩,(R u70 Z1944 70),Z2548⟩,⟨⟨(R u70 Z674 70),Z3602,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1428,Z4096,Z1428,Z1428⟩,(R Z2143 u58 58),(R u100 Z2692 100)⟩,⟨⟨Z863,Z3805,Z863,Z863⟩,Z1563,Z2291,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2883 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z900 27),Z3861,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1622,Z2339⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3245,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z3952,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1833 100),Z2427⟩,⟨⟨Z560,Z3417,Z560,Z560⟩,⟨Z1275,Z4029,Z1275,Z1275⟩,(R u71 Z1994 71),Z2610⟩,⟨⟨(R u71 Z723 71),Z3690,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1486,Z4130,Z1486,Z1486⟩,(R Z2196 u59 59),(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3883,Z951,Z951⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨(R u65 Z405 65),Z3302,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z3972,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1850 100),Z2457⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u28 (R u27 Z1328 27) 28),Z4049,(R u28 (R u27 Z1328 27) 28),(R u28 (R u27 Z1328 27) 28)⟩,(R u100 Z2042 100),Z2649⟩,⟨⟨Z777,Z3737,Z777,Z777⟩,⟨Z1510,Z4149,Z1510,Z1510⟩,Z2239,Z2790⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3104 u92 92) u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z998 u92 92),Z3913,(R Z998 u92 92),(R Z998 u92 92)⟩,(R Z1716 u36 36),Z2383⟩,⟨⟨Z457,Z3319,Z457,Z457⟩,⟨Z1170,Z3990,Z1170,Z1170⟩,(R u6 Z1914 6),Z2487⟩,⟨⟨(R u6 Z642 6),Z3563,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u28 (R u27 Z1385 27) 28),Z4082,(R u28 (R u27 Z1385 27) 28),(R u28 (R u27 Z1385 27) 28)⟩,(R u57 Z2083 57),Z2680⟩,⟨⟨Z814,Z3780,Z814,Z814⟩,Z1538,(R u100 Z2264 100),(R u53 Z2809 53)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3186 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3933,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R Z1769 u36 36),Z2407⟩,⟨⟨Z496,Z3375,Z496,Z496⟩,⟨Z1212,Z4010,Z1212,Z1212⟩,(R u70 Z1950 70),(R Z2563 u58 58)⟩,⟨⟨Z682,Z3627,Z682,Z682⟩,⟨Z1436,Z4101,Z1436,Z1436⟩,Z2161,(R u53 Z2703 53)⟩,⟨⟨Z870,Z3826,Z870,Z870⟩,(R Z1581 u91 91),(R Z2300 u61 61),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z907 27),Z3866,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1629,Z2343⟩,⟨⟨Z368,(R Z3262 u123 123),Z368,Z368⟩,⟨(R u70 Z1102 70),Z3958,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1838 100),Z2432⟩,⟨⟨Z575,Z3445,Z575,Z575⟩,⟨(R Z1294 u58 58),Z4034,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2003 71),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3707,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1491,Z4134,Z1491,Z1491⟩,(R (R Z2220 u105 105) u123 123),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z960 28),Z3896,(R u28 Z960 28),(R u28 Z960 28)⟩,(R u1 Z1659 1),Z2368⟩,⟨⟨Z428,Z3306,Z428,Z428⟩,⟨(R u71 Z1144 71),Z3976,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u53 Z1866 53),(R Z2461 u64 64)⟩,⟨⟨Z610,Z3517,Z610,Z610⟩,⟨(R u27 Z1336 27),Z4054,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u100 Z2049 100),Z2656⟩,⟨⟨Z786,Z3749,Z786,Z786⟩,⟨Z1514,Z4154,Z1514,Z1514⟩,Z2252,Z2794⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 (R u121 Z3143 121) 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1002 u92 92),Z3919,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1724,Z2387⟩,⟨⟨Z466,Z3325,Z466,Z466⟩,⟨Z1181,Z3996,Z1181,Z1181⟩,(R u6 Z1921 6),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z651 6),Z3575,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u28 Z1389 28),Z4087,(R u28 Z1389 28),(R u28 Z1389 28)⟩,Z2122,Z2684⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3787,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1545 27),Z2268,Z2813⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3198,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z3937,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1777 100),Z2412⟩,⟨⟨Z513,Z3382,Z513,Z513⟩,⟨(R u57 Z1223 57),Z4014,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1965 7),Z2579⟩,⟨⟨(R u7 Z694 7),Z3639,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1445,Z4116,Z1445,Z1445⟩,(R (R Z2168 u105 105) u122 122),(R u53 Z2710 53)⟩,⟨⟨Z876,Z3830,Z876,Z876⟩,(R Z1586 u91 91),(R u125 Z2310 125),Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2858 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z886,Z3839,Z886,Z886⟩,(R u28 Z1598 28),Z2331⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z3943,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1798,Z2418⟩,⟨⟨Z527,Z3390,Z527,Z527⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4021,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1974 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3651,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1454 u61 61),Z4122,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2181,(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2899,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3876,Z928,Z928⟩,Z1637,Z2356⟩,⟨⟨(R u1 Z379 1),Z3295,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z3963,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1843 100),Z2439⟩,⟨⟨Z580,Z3469,Z580,Z580⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4040,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,Z2019,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z752,Z3716,Z752,Z752⟩,⟨Z1499,Z4140,Z1499,Z1499⟩,Z2226,Z2765⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3073 u58 58) u59 59) u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z980,Z3904,Z980,Z980⟩,(R (R Z1687 u105 105) u113 113),Z2376⟩,⟨⟨Z442,Z3311,Z442,Z442⟩,⟨(R u71 Z1153 71),Z3981,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2473⟩,⟨⟨(R Z628 u69 69),Z3534,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u28 (R u27 Z1378 27) 28),Z4060,(R u28 (R u27 Z1378 27) 28),(R u28 (R u27 Z1378 27) 28)⟩,(R u57 Z2070 57),(R Z2671 u36 36)⟩,⟨⟨(R u1 Z795 1),Z3760,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1523,Z4163,Z1523,Z1523⟩,(R u100 Z2257 100),(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3178,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u53 Z1013 53),Z3924,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1736,Z2393⟩,⟨⟨Z474,Z3335,Z474,Z474⟩,⟨Z1196,Z4001,Z1196,Z1196⟩,(R u70 Z1938 70),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u70 Z667 70),Z3593,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u28 Z1394 28),Z4093,(R u28 Z1394 28),(R u28 Z1394 28)⟩,(R Z2140 u58 58),(R u100 Z2689 100)⟩,⟨⟨Z856,Z3794,Z856,Z856⟩,(R u27 Z1552 27),Z2281,(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2865,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z3858,Z896,Z896⟩,Z1616,Z2335⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1084,Z3947,Z1084,Z1084⟩,(R u100 Z1829 100),Z2422⟩,⟨⟨(R u28 Z539 28),Z3412,(R u28 Z539 28),(R u28 Z539 28)⟩,⟨(R u28 Z1270 28),Z4025,(R u28 Z1270 28),(R u28 Z1270 28)⟩,(R u71 Z1988 71),Z2594⟩,⟨⟨(R u71 Z717 71),Z3668,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1483,Z4126,Z1483,Z1483⟩,(R Z2193 u59 59),(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z948 u91 91),Z3880,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1647 1),Z2360⟩,⟨⟨Z391,Z3299,Z391,Z391⟩,⟨(R u7 Z1124 7),Z3967,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1847 100),Z2446⟩,⟨⟨Z596,Z3486,Z596,Z596⟩,⟨(R u28 (R u27 Z1324 27) 28),Z4045,(R u28 (R u27 Z1324 27) 28),(R u28 (R u27 Z1324 27) 28)⟩,(R u100 Z2038 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z771,Z3722,Z771,Z771⟩,⟨Z1504,Z4145,Z1504,Z1504⟩,Z2233,Z2770⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z990,Z3908,Z990,Z990⟩,Z1701,Z2380⟩,⟨⟨Z451,Z3316,Z451,Z451⟩,⟨Z1163,Z3987,Z1163,Z1163⟩,Z1905,Z2484⟩,⟨⟨(R u6 Z635 6),Z3547,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u28 (R u27 Z1382 27) 28),Z4079,(R u28 (R u27 Z1382 27) 28),(R u28 (R u27 Z1382 27) 28)⟩,(R u57 Z2078 57),Z2677⟩,⟨⟨(R u1 Z804 1),Z3775,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1532,Z4167,Z1532,Z1532⟩,Z2261,Z2806⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3182 u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3928,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1760,Z2398⟩,⟨⟨(R u27 Z486 27),Z3352,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1204,Z4007,Z1204,Z1204⟩,(R u70 Z1946 70),Z2551⟩,⟨⟨(R u70 Z676 70),Z3613,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1430,Z4098,Z1430,Z1430⟩,Z2154,(R u100 Z2693 100)⟩,⟨⟨Z866,Z3806,Z866,Z866⟩,Z1564,Z2294,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2884 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3862,Z902,Z902⟩,Z1623,Z2340⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u125 Z3251 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z3953,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1834 100),Z2429⟩,⟨⟨Z566,Z3425,Z566,Z566⟩,⟨(R u28 Z1280 28),Z4030,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u71 Z1997 71),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z726 71),Z3691,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1487,Z4131,Z1487,Z1487⟩,Z2214,(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3884,Z952,Z952⟩,(R u1 Z1655 1),Z2365⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3303,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1132,Z3973,Z1132,Z1132⟩,(R u100 Z1851 100),(R Z2458 u64 64)⟩,⟨⟨(R Z604 u5 5),Z3495,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u28 (R u27 Z1330 27) 28),Z4050,(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,(R u100 Z2043 100),Z2651⟩,⟨⟨Z778,Z3739,Z778,Z778⟩,⟨Z1511,Z4150,Z1511,Z1511⟩,Z2242,Z2791⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u125 (R u121 Z3132 121) 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z999 u92 92),Z3914,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u100 Z1720 100),Z2384⟩,⟨⟨Z459,Z3320,Z459,Z459⟩,⟨Z1172,Z3993,Z1172,Z1172⟩,(R u6 Z1915 6),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z644 6),Z3564,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u28 Z1386 28),Z4083,(R u28 Z1386 28),(R u28 Z1386 28)⟩,Z2117,(R u100 Z2681 100)⟩,⟨⟨(R u65 Z821 65),Z3782,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1541 27),Z2265,(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 Z3187 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3934,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1773 100),Z2409⟩,⟨⟨Z501,Z3376,Z501,Z501⟩,⟨Z1213,Z4011,Z1213,Z1213⟩,(R u70 Z1951 70),(R Z2565 u58 58)⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,⟨Z1439,Z4113,Z1439,Z1439⟩,(R (R Z2164 u105 105) u122 122),(R u53 Z2704 53)⟩,⟨⟨Z872,Z3827,Z872,Z872⟩,(R Z1582 u91 91),(R Z2301 u61 61),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2889,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z3868,Z911,Z911⟩,Z1633,Z2345⟩,⟨⟨(R u1 Z370 1),Z3291,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z3959,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1839 100),Z2433⟩,⟨⟨(R Z576 u92 92),Z3446,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1312,Z4035,Z1312,Z1312⟩,(R u71 Z2004 71),(R Z2619 u59 59)⟩,⟨⟨Z735,Z3708,Z735,Z735⟩,⟨Z1493,Z4136,Z1493,Z1493⟩,(R Z2221 u123 123),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z962 28),Z3900,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1661,Z2369⟩,⟨⟨Z431,Z3307,Z431,Z431⟩,⟨(R u71 Z1146 71),Z3977,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u53 Z1869 53),Z2462⟩,⟨⟨Z612,Z3519,Z612,Z612⟩,⟨(R u27 Z1339 27),Z4055,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2051,Z2658⟩,⟨⟨Z787,Z3754,Z787,Z787⟩,⟨Z1518,Z4155,Z1518,Z1518⟩,Z2253,Z2796⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 (R u121 Z3144 121) 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1003 u92 92),Z3920,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1727,Z2388⟩,⟨⟨Z468,Z3327,Z468,Z468⟩,⟨Z1184,Z3997,Z1184,Z1184⟩,(R u6 Z1923 6),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u6 Z653 6),Z3579,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u28 Z1390 28),Z4088,(R u28 Z1390 28),(R u28 Z1390 28)⟩,Z2124,(R u100 Z2685 100)⟩,⟨⟨Z845,Z3789,Z845,Z845⟩,(R u27 Z1546 27),(R u100 Z2269 100),Z2814⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3199,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z3938,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1778 100),Z2413⟩,⟨⟨(R Z521 u91 91),Z3384,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1225 57),Z4015,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1967 7),Z2580⟩,⟨⟨(R u7 Z695 7),Z3641,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1450 u61 61),Z4117,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2169 u122 122),(R u53 Z2712 53)⟩,⟨⟨Z878,Z3831,Z878,Z878⟩,Z1587,(R u125 Z2316 125),(R Z2853 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3840,Z889,Z889⟩,(R u28 Z1599 28),Z2332⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z3944,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1826 100),Z2419⟩,⟨⟨Z528,Z3401,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4022,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3661,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1475 u89 89),Z4123,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2185,(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2902,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3877,Z931,Z931⟩,(R Z1638 u92 92),Z2357⟩,⟨⟨(R u1 Z382 1),Z3296,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z3964,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1844 100),Z2440⟩,⟨⟨Z584,Z3472,Z584,Z584⟩,⟨(R (R Z1320 u89 89) u122 122),Z4041,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2025,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z755,Z3718,Z755,Z755⟩,⟨Z1500,Z4141,Z1500,Z1500⟩,Z2227,Z2766⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3095,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z981,Z3905,Z981,Z981⟩,Z1693,Z2377⟩,⟨⟨Z443,Z3312,Z443,Z443⟩,⟨(R u71 Z1155 71),Z3982,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1901 u69 69) u117 117),Z2474⟩,⟨⟨(R Z630 u69 69),Z3543,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u28 (R u27 Z1379 27) 28),Z4061,(R u28 (R u27 Z1379 27) 28),(R u28 (R u27 Z1379 27) 28)⟩,(R u57 Z2072 57),Z2674⟩,⟨⟨(R u1 Z798 1),Z3761,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1525,Z4164,Z1525,Z1525⟩,(R u100 Z2258 100),(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1015,Z3925,Z1015,Z1015⟩,Z1744,Z2394⟩,⟨⟨Z478,Z3337,Z478,Z478⟩,⟨Z1198,Z4002,Z1198,Z1198⟩,(R u70 Z1940 70),Z2541⟩,⟨⟨(R u70 Z670 70),Z3595,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u28 Z1395 28),Z4094,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R Z2141 u58 58),(R u100 Z2690 100)⟩,⟨⟨Z858,Z3801,Z858,Z858⟩,(R u27 Z1553 27),Z2283,(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2880 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z3859,Z897,Z897⟩,Z1617,Z2336⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z3948,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1830 100),Z2424⟩,⟨⟨Z554,Z3413,Z554,Z554⟩,⟨(R u28 Z1272 28),Z4026,(R u28 Z1272 28),(R u28 Z1272 28)⟩,(R u71 Z1991 71),Z2595⟩,⟨⟨(R u71 Z720 71),Z3670,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1484,Z4128,Z1484,Z1484⟩,(R Z2194 u59 59),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z949 u91 91),Z3881,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1649 1),Z2361⟩,⟨⟨(R u65 Z396 65),Z3300,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),Z3968,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1848 100),Z2453⟩,⟨⟨Z599,Z3488,Z599,Z599⟩,⟨(R u28 (R u27 Z1325 27) 28),Z4046,(R u28 (R u27 Z1325 27) 28),(R u28 (R u27 Z1325 27) 28)⟩,Z2039,Z2647⟩,⟨⟨Z772,Z3733,Z772,Z772⟩,⟨Z1508,Z4146,Z1508,Z1508⟩,Z2235,Z2771⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z993,Z3911,Z993,Z993⟩,Z1710,Z2381⟩,⟨⟨Z453,Z3317,Z453,Z453⟩,⟨Z1164,Z3988,Z1164,Z1164⟩,(R u6 Z1909 6),Z2485⟩,⟨⟨(R u6 Z638 6),Z3550,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u28 (R u27 Z1383 27) 28),Z4080,(R u28 (R u27 Z1383 27) 28),(R u28 (R u27 Z1383 27) 28)⟩,(R u57 Z2080 57),Z2678⟩,⟨⟨(R u1 Z806 1),Z3776,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2262,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3183 u58 58) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1031,Z3931,Z1031,Z1031⟩,Z1763,Z2399⟩,⟨⟨(R u27 Z490 27),Z3372,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1207,Z4008,Z1207,Z1207⟩,(R u70 Z1947 70),Z2553⟩,⟨⟨(R u70 Z677 70),Z3619,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1433,Z4099,Z1433,Z1433⟩,Z2156,Z2695⟩,⟨⟨Z868,Z3817,Z868,Z868⟩,Z1569,(R Z2297 u61 61),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2885 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z903 27),Z3863,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1627,Z2341⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3252 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z3954,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1836 100),Z2430⟩,⟨⟨Z568,Z3441,Z568,Z568⟩,⟨(R u28 Z1281 28),Z4031,(R u28 Z1281 28),(R u28 Z1281 28)⟩,(R u71 Z2000 71),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3692,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1488,Z4132,Z1488,Z1488⟩,(R (R Z2217 u105 105) u123 123),(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z953 28),Z3885,(R u28 Z953 28),(R u28 Z953 28)⟩,(R u1 Z1656 1),Z2366⟩,⟨⟨Z421,Z3304,Z421,Z421⟩,⟨(R u71 Z1139 71),Z3974,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R Z2459 u64 64)⟩,⟨⟨Z607,Z3496,Z607,Z607⟩,⟨(R u27 Z1333 27),Z4052,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2045,Z2652⟩,⟨⟨Z781,Z3742,Z781,Z781⟩,⟨Z1512,Z4151,Z1512,Z1512⟩,Z2250,Z2792⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u125 (R u121 Z3137 121) 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z3917,Z1000,Z1000⟩,(R u100 Z1721 100),Z2385⟩,⟨⟨Z460,Z3321,Z460,Z460⟩,⟨Z1176,Z3994,Z1176,Z1176⟩,(R u6 Z1918 6),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u6 Z647 6),Z3566,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u28 Z1387 28),Z4084,(R u28 Z1387 28),(R u28 Z1387 28)⟩,Z2118,Z2682⟩,⟨⟨(R u65 Z824 65),Z3784,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,(R u100 Z2266 100),Z2811⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u125 Z3192 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z3935,Z1057,Z1057⟩,(R u100 Z1774 100),Z2410⟩,⟨⟨Z504,Z3378,Z504,Z504⟩,⟨Z1215,Z4012,Z1215,Z1215⟩,Z1952,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3633,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1440,Z4114,Z1440,Z1440⟩,(R (R Z2166 u105 105) u122 122),(R u53 Z2706 53)⟩,⟨⟨Z873,Z3828,Z873,Z873⟩,(R Z1583 u91 91),(R Z2302 u61 61),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2890,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z913 27),Z3873,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1634 u92 92),Z2346⟩,⟨⟨(R u1 Z373 1),Z3292,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z3960,Z1105,Z1105⟩,(R u100 Z1840 100),Z2434⟩,⟨⟨(R Z577 u92 92),Z3451,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R (R Z1316 u89 89) u92 92),Z4037,(R (R Z1316 u89 89) u92 92),(R (R Z1316 u89 89) u92 92)⟩,Z2005,(R Z2620 u59 59)⟩,⟨⟨Z739,Z3710,Z739,Z739⟩,⟨Z1494,Z4137,Z1494,Z1494⟩,(R (R Z2222 u105 105) u123 123),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z966 28),Z3901,(R u28 Z966 28),(R u28 Z966 28)⟩,(R u65 Z1670 65),Z2371⟩,⟨⟨Z434,Z3308,Z434,Z434⟩,⟨(R u71 Z1148 71),Z3978,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),Z2464⟩,⟨⟨Z616,Z3521,Z616,Z616⟩,⟨(R (R u27 Z1348 27) u59 59),Z4056,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u100 Z2054 100),Z2660⟩,⟨⟨Z789,Z3756,Z789,Z789⟩,⟨Z1519,Z4156,Z1519,Z1519⟩,(R u100 Z2254 100),Z2797⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 (R u121 Z3150 121) 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,(R u100 Z1730 100),Z2389⟩,⟨⟨Z469,Z3328,Z469,Z469⟩,⟨Z1186,Z3998,Z1186,Z1186⟩,(R u6 Z1924 6),(R u57 Z2502 57)⟩,⟨⟨Z656,Z3586,Z656,Z656⟩,⟨(R u28 Z1391 28),Z4089,(R u28 Z1391 28),(R u28 Z1391 28)⟩,Z2126,Z2686⟩,⟨⟨Z849,Z3791,Z849,Z849⟩,(R u27 Z1547 27),Z2272,Z2815⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3200,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z3940,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1780 100),Z2414⟩,⟨⟨(R Z524 u91 91),Z3385,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1226 57),Z4016,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1968 7),Z2583⟩,⟨⟨(R u7 Z697 7),Z3642,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1451 u61 61),Z4119,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2170,(R u53 Z2713 53)⟩,⟨⟨Z880,Z3833,Z880,Z880⟩,(R u28 Z1588 28),(R Z2324 u105 105),(R Z2854 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3841,Z892,Z892⟩,(R Z1611 u64 64),Z2333⟩,⟨⟨Z315,(R (R (R Z3234 u59 59) u61 61) u64 64),Z315,Z315⟩,⟨(R u6 Z1077 6),Z3945,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1827 100),Z2420⟩,⟨⟨(R u28 Z530 28),Z3405,(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R u57 Z1235 57),Z4023,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3663,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1481,Z4124,Z1481,Z1481⟩,Z2188,(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2903,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z3878,Z937,Z937⟩,(R Z1639 u92 92),Z2358⟩,⟨⟨(R u1 Z385 1),Z3297,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),Z3965,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1845 100),Z2442⟩,⟨⟨Z586,Z3481,Z586,Z586⟩,⟨(R (R Z1321 u92 92) u122 122),Z4042,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R Z2033 u36 36),(R Z2643 u113 113)⟩,⟨⟨Z758,Z3719,Z758,Z758⟩,⟨Z1502,Z4143,Z1502,Z1502⟩,Z2229,Z2767⟩⟩,⟨⟨⟨Z188,(R (R Z3099 u122 122) u123 123),Z188,Z188⟩,⟨Z984,Z3906,Z984,Z984⟩,Z1698,Z2378⟩,⟨⟨Z448,Z3313,Z448,Z448⟩,⟨(R u71 Z1156 71),Z3983,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1902 u69 69) u117 117),Z2482⟩,⟨⟨(R Z631 u69 69),Z3545,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u28 (R u27 Z1380 27) 28),Z4062,(R u28 (R u27 Z1380 27) 28),(R u28 (R u27 Z1380 27) 28)⟩,(R u57 Z2074 57),Z2675⟩,⟨⟨(R u1 Z800 1),Z3762,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1526,Z4165,Z1526,Z1526⟩,Z2259,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u53 Z1019 53),Z3926,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1746,Z2395⟩,⟨⟨Z481,Z3339,Z481,Z481⟩,⟨Z1200,Z4003,Z1200,Z1200⟩,(R u70 Z1941 70),Z2547⟩,⟨⟨(R u70 Z673 70),Z3596,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u28 Z1401 28),Z4095,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R Z2142 u58 58),Z2691⟩,⟨⟨Z860,Z3803,Z860,Z860⟩,Z1562,Z2285,(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2881 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3860,Z898,Z898⟩,Z1621,Z2337⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u125 Z3240 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z3951,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1831 100),Z2425⟩,⟨⟨Z557,Z3415,Z557,Z557⟩,⟨Z1274,Z4028,Z1274,Z1274⟩,(R u71 Z1993 71),Z2601⟩,⟨⟨(R u71 Z721 71),Z3689,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1485,Z4129,Z1485,Z1485⟩,(R Z2195 u59 59),(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z950 u91 91),Z3882,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1650 1),Z2362⟩,⟨⟨(R u65 Z399 65),Z3301,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z3971,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1849 100),(R Z2456 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3489,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u28 (R u27 Z1327 27) 28),Z4047,(R u28 (R u27 Z1327 27) 28),(R u28 (R u27 Z1327 27) 28)⟩,Z2040,Z2648⟩,⟨⟨Z775,Z3735,Z775,Z775⟩,⟨Z1509,Z4147,Z1509,Z1509⟩,Z2236,Z2779⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3103 u92 92) u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z996,Z3912,Z996,Z996⟩,(R Z1715 u36 36),Z2382⟩,⟨⟨Z454,Z3318,Z454,Z454⟩,⟨Z1167,Z3989,Z1167,Z1167⟩,(R u6 Z1912 6),Z2486⟩,⟨⟨(R u6 Z641 6),Z3551,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u28 (R u27 Z1384 27) 28),Z4081,(R u28 (R u27 Z1384 27) 28),(R u28 (R u27 Z1384 27) 28)⟩,(R u57 Z2081 57),(R u100 Z2679 100)⟩,⟨⟨(R u1 Z809 1),Z3778,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1535 27),(R u100 Z2263 100),(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3184 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3932,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R Z1768 u36 36),Z2401⟩,⟨⟨(R u27 Z493 27),Z3373,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1210,Z4009,Z1210,Z1210⟩,(R u70 Z1949 70),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3620,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1434,Z4100,Z1434,Z1434⟩,Z2158,(R u53 Z2701 53)⟩,⟨⟨Z869,Z3823,Z869,Z869⟩,Z1570,(R Z2299 u61 61),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2887,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3864,Z905,Z905⟩,Z1628,Z2342⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3253 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z3957,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1837 100),Z2431⟩,⟨⟨(R Z574 u92 92),Z3443,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u28 Z1283 28),Z4032,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u71 Z2002 71),Z2617⟩,⟨⟨(R u71 Z730 71),Z3696,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1490,Z4133,Z1490,Z1490⟩,(R (R Z2219 u105 105) u123 123),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z956 28),Z3886,(R u28 Z956 28),(R u28 Z956 28)⟩,(R u1 Z1658 1),Z2367⟩,⟨⟨Z425,Z3305,Z425,Z425⟩,⟨(R u71 Z1142 71),Z3975,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u53 Z1860 53),(R Z2460 u64 64)⟩,⟨⟨Z609,Z3510,Z609,Z609⟩,⟨(R u27 Z1334 27),Z4053,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u100 Z2048 100),Z2654⟩,⟨⟨Z784,Z3746,Z784,Z784⟩,⟨Z1513,Z4152,Z1513,Z1513⟩,(R u100 Z2251 100),Z2793⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 (R u121 Z3138 121) 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1001 u92 92),Z3918,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u100 Z1722 100),Z2386⟩,⟨⟨Z463,Z3323,Z463,Z463⟩,⟨Z1178,Z3995,Z1178,Z1178⟩,(R u6 Z1920 6),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z650 6),Z3572,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u28 Z1388 28),Z4086,(R u28 Z1388 28),(R u28 Z1388 28)⟩,Z2119,(R u100 Z2683 100)⟩,⟨⟨(R u65 Z830 65),Z3786,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,(R u100 Z2267 100),Z2812⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u125 Z3194 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z3936,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1775 100),Z2411⟩,⟨⟨Z507,Z3380,Z507,Z507⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4013,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1962 7),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1442,Z4115,Z1442,Z1442⟩,(R (R Z2167 u105 105) u122 122),(R u53 Z2707 53)⟩,⟨⟨Z875,Z3829,Z875,Z875⟩,Z1584,(R u125 Z2305 125),Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2893,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z916 27),Z3874,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1635 u92 92),Z2348⟩,⟨⟨(R u1 Z376 1),Z3293,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z3961,Z1110,Z1110⟩,(R u100 Z1841 100),Z2435⟩,⟨⟨(R Z578 u92 92),Z3456,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4038,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,Z2011,Z2627⟩,⟨⟨Z746,Z3712,Z746,Z746⟩,⟨Z1496,Z4138,Z1496,Z1496⟩,Z2223,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z3902,Z974,Z974⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z437,Z3309,Z437,Z437⟩,⟨(R u71 Z1150 71),Z3979,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1879,Z2469⟩,⟨⟨Z619,Z3524,Z619,Z619⟩,⟨(R u28 (R u27 Z1376 27) 28),Z4057,(R u28 (R u27 Z1376 27) 28),(R u28 (R u27 Z1376 27) 28)⟩,Z2061,Z2662⟩,⟨⟨Z790,Z3758,Z790,Z790⟩,⟨Z1520,Z4157,Z1520,Z1520⟩,Z2255,(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 (R Z3155 u117 117) 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u53 Z1008 53),Z3922,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u100 Z1731 100),Z2390⟩,⟨⟨Z472,Z3331,Z472,Z472⟩,⟨Z1191,Z3999,Z1191,Z1191⟩,(R u6 Z1925 6),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3589,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u28 Z1392 28),Z4091,(R u28 Z1392 28),(R u28 Z1392 28)⟩,Z2135,(R u100 Z2687 100)⟩,⟨⟨Z852,Z3792,Z852,Z852⟩,Z1549,Z2276,(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3210 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z3941,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,Z2415⟩,⟨⟨(R Z525 u91 91),Z3386,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4018,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1971 7),Z2586⟩,⟨⟨(R u7 Z700 7),Z3644,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1452 u61 61),Z4120,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2172,(R u53 Z2716 53)⟩,⟨⟨Z882,Z3835,Z882,Z882⟩,Z1590,Z2329,(R Z2855 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476681 ok2476681)
