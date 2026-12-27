import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2474934 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072757) (lf 155653) (lf 155653)) (node (lf 93469629776035) (lf 16912449553) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472891) (lf 136904298930329)) (node (node (lf 647199) (lf 141303956250849) (lf 647199) (lf 647199)) (node (lf 3154485291) (lf 136354072559706) (lf 3154485291) (lf 3154485291)) (lf 141300197744817) (lf 123710025195727)) (node (node (lf 14429642899) (lf 3178801) (lf 14429642899) (lf 14429642899)) (lf 62126769446953) (lf 6107537483) (lf 131407277777095)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 16174948559) (lf 1957999))) (node (node (node (lf 873787397950718084) (lf 68726725247036) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 810742502000967812) (lf 98967321215016) (lf 810742502000967812) (lf 810742502000967812)) (lf 9298010295745849426076) (lf 122060489179290)) (node (node (lf 401425) (lf 3260675) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 139654620758136) (lf 7315234859) (lf 7315234859)) (lf 5570601027) (lf 8265145767599913156766)) (node (node (lf 3246879176145877762056) (lf 3162439) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 8855301943827497320592) (lf 5436448837) (lf 66527500754985)) (node (node (lf 3468267126628559306774) (lf 10200743943) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1531963) (lf 5973368901) (lf 69826438291503))) (node (node (node (lf 1237127) (lf 8523726942) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 126455917625396) (lf 15503515811) (lf 15503515811)) (lf 12953575599) (lf 8389369885)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 56630687883331) (lf 436900846807679008)) (node (node (lf 7969822190145161560200) (lf 3277149) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 8707854109071898132676) (lf 1117024664621465768)) (node (node (lf 53328528793625) (lf 15435874311) (lf 53328528793625) (lf 53328528793625)) (lf 103916399583387) (lf 52232641372183) (lf 508967238281003056))) (node (node (node (lf 1286289) (lf 141304359002361) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 123158187999296) (lf 97318121824421) (lf 97318121824421)) (lf 35738356162593) (lf 53332690034719)) (node (node (lf 702645114753925252) (lf 3178785) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819243183) (lf 13356277897) (lf 9445746396616225063072)) (node (node (lf 981886983952629915) (lf 1187845) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954029718) (lf 13893198023) (lf 892973)) (node (node (lf 7084274890716363292816) (lf 12482723857) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860077) (lf 8120901719) (lf 132507057856689)))) (node (node (node (node (lf 548883) (lf 17249018073) (lf 548883) (lf 548883)) (node (lf 3557072931) (lf 92369177608216) (lf 3557072931) (lf 3557072931)) (lf 139100906021037) (lf 52233044189259)) (node (node (lf 1433745) (lf 9482770506747171700960) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 131956428636256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 140202833862871)) (node (node (lf 18143619768341) (lf 3326257) (lf 18143619768341) (lf 18143619768341)) (lf 97318524526761) (lf 12175256455500821782594) (lf 130857454854342)) (node (node (lf 14832607389) (lf 15436128358) (lf 14832607389) (lf 14832607389)) (lf 12416524441) (lf 132506252353741) (lf 7584210991))) (node (node (node (lf 303109) (lf 17249050845) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 119858042454056) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 53332555816989)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (lf 4094009381) (lf 13356277955) (lf 9371950412022486253726)) (node (node (lf 101715631349911) (lf 3293511) (lf 101715631349911) (lf 101715631349911)) (lf 3557187619) (lf 7315497029) (lf 66528037642281)) (node (node (lf 14966595743) (lf 12080021511) (lf 14966595743) (lf 14966595743)) (lf 33539064487979) (lf 5570600981) (lf 140203907735759))) (node (node (node (lf 9740061023700435124228) (lf 69826371108926) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 139650057355316) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 123709890977949)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 13893165251) (lf 123710025212065)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (lf 270245118056103956) (lf 6376005711) (lf 7382859850)) (node (node (lf 53330676293661) (lf 16643981319) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637210) (lf 396364601467912214) (lf 508966138500743216))) (node (node (node (lf 1417349) (lf 141304358969585) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 138551351017536) (lf 128105521160359) (lf 128105521160359)) (lf 292768064666533920) (lf 69825498701903)) (node (node (lf 47830433718291) (lf 3195173) (lf 47830433718291) (lf 47830433718291)) (lf 16040452267) (lf 14564253833) (lf 7248609348)) (node (node (lf 2214830101) (lf 10201636888) (lf 2214830101) (lf 2214830101)) (lf 35737953542169) (lf 16040714439) (lf 7584194637)) (node (node (lf 8265006124671490523280) (lf 14362001425) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723839311925) (lf 8120967257) (lf 132506789224625)))) (node (node (node (node (lf 1335429) (lf 16711884985) (lf 1335429) (lf 1335429)) (node (lf 3557138469) (lf 117657945423896) (lf 3557138469) (lf 3557138469)) (lf 139101174472885) (lf 423388398255423514)) (node (node (lf 1695879) (lf 9482770504547611443392) (lf 1695879) (lf 1695879)) (node (lf 95669055742114) (lf 131956831289446) (lf 95669055742114) (lf 95669055742114)) (lf 9445602264933595545776) (lf 122610245099727)) (node (node (lf 31338296188951) (lf 3277107) (lf 31338296188951) (lf 31338296188951)) (lf 132503030849705) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 4228128799) (lf 16644087928) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 745555) (lf 69826572574799))) (node (node (node (lf 1351813) (lf 141304224522429) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 136350717116456) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 68725718605901)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 1613893) (lf 53332690051105)) (node (node (lf 119307817394325) (lf 3244363) (lf 119307817394325) (lf 119307817394325)) (lf 11289668610479358230546) (lf 14832738507) (lf 132506789404841)) (node (node (lf 12819095703) (lf 12885426183) (lf 12819095703) (lf 12819095703)) (lf 34638576050203) (lf 50583441129540) (lf 1144046262788341966))) (node (node (node (lf 368657) (lf 141304358756543) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (lf 140200551866543) (lf 139103322218653)) (node (node (lf 3556941843) (lf 3211543) (lf 3556941843) (lf 3556941843)) (lf 3154468903) (lf 15503843527) (lf 141302345474265)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 7449731147) (lf 7382581290)) (node (node (lf 87046201075363972919820304) (lf 17046683655) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1548349) (lf 122609976533143) (lf 132507192107185))) (node (node (node (lf 1679533) (lf 141304358904001) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 126458199326806) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421881) (lf 52232909938719)) (node (node (lf 10256777031044682629126) (lf 3211559) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8781505959783715651750) (lf 15638143185) (lf 59380607778852)) (node (node (lf 6241361941) (lf 12080685108) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 62127843434573) (lf 8389501005)) (node (node (lf 3422855203) (lf 15033171985) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 15101272279) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597575) (lf 68726792364093) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 131951596797976) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 122060556427466)) (node (node (lf 927837191354318982) (lf 3195139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 9445602263833815416992) (lf 140202699612319)) (node (node (lf 48930482233365) (lf 3162431) (lf 48930482233365) (lf 48930482233365)) (lf 132504104607917) (lf 1679437) (lf 8121032807)) (node (node (lf 6375596059) (lf 17046741118) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 5839151171) (lf 7449927727))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 105565196386356) (lf 127005338443943) (lf 127005338443943)) (lf 12953575611) (lf 6510321693)) (node (node (lf 3422740499) (lf 3326221) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 630853) (lf 436900847076180048)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 15906513101) (lf 16712081641)) (node (node (lf 1318945) (lf 14630469639) (lf 1318945) (lf 1318945)) (lf 279256166205571098) (lf 50583441014804) (lf 1144045712428351662))) (node (node (node (lf 368669) (lf 140754602934462) (lf 368669) (lf 368669)) (node (lf 3837174995301750325284) (lf 138550948364346) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371810785588751483038) (lf 1826911)) (node (node (lf 3557007381) (lf 3162395) (lf 3557007381) (lf 3557007381)) (lf 7449468967) (lf 127008023044291) (lf 8302034753247350751392)) (node (node (lf 120409073901723) (lf 1105925) (lf 120409073901723) (lf 120409073901723)) (lf 12819161239) (lf 14027448523) (lf 7584194637)) (node (node (lf 106113677893785) (lf 11274616849) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 999917878962077846) (lf 141303419363537))) (node (node (node (lf 647185) (lf 141304224751809) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 139652339056726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 69825364418591)) (node (node (lf 10671562903) (lf 3162411) (lf 10671562903) (lf 10671562903)) (lf 62126769446959) (lf 1044953874094915720) (lf 60480119693350)) (node (node (lf 10537361557) (lf 12885991488) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 12396716465226540220432) (lf 138554573168844)) (node (node (lf 225203073663139875) (lf 16107044881) (lf 225203073663139875) (lf 225203073663139875)) (lf 95509714830349899516968988) (lf 14564384921) (lf 679987))))) (node (node (node (node (node (lf 286725) (lf 16913465524) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 16711884953)) (node (node (lf 647215) (lf 141303956250817) (lf 647215) (lf 647215)) (node (lf 3959791659) (lf 138553095848026) (lf 3959791659) (lf 3959791659)) (lf 141300197744801) (lf 140202833862875)) (node (node (lf 14429708439) (lf 3211569) (lf 14429708439) (lf 14429708439)) (lf 91880723694654925561987088) (lf 50033081278531) (lf 131407277777063)) (node (node (lf 14832378013) (lf 15033171973) (lf 14832378013) (lf 14832378013)) (lf 12953526441) (lf 132506252353743) (lf 7584211047))) (node (node (node (lf 1089541) (lf 68726725247036) (lf 1089541) (lf 1089541)) (node (lf 810742502202318980) (lf 102265856147496) (lf 810742502202318980) (lf 810742502202318980)) (lf 9298023808193998979228) (lf 1810525)) (node (node (lf 663569) (lf 3293443) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 5033746499) (lf 9371954918371161194654)) (node (node (lf 88520954929301) (lf 3211591) (lf 88520954929301) (lf 88520954929301)) (lf 8855301943827497287824) (lf 6241787981) (lf 8121098345)) (node (node (lf 10805829787) (lf 10201653272) (lf 10805829787) (lf 10805829787)) (lf 34638710399027) (lf 5973368853) (lf 140203907735783))) (node (node (node (lf 1368199) (lf 8523726910) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 131953475846196) (lf 15503581351) (lf 15503581351)) (lf 12953575583) (lf 105181121531399715726917660)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 56630687948871) (lf 436899747296051232)) (node (node (lf 1269787) (lf 3342685) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 1695823) (lf 7449976907)) (node (node (lf 53330676293663) (lf 15436144742) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 423386749323591750) (lf 4169459615997977296944))) (node (node (node (lf 1417361) (lf 141304359002353) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 126456722931776) (lf 128104447402149) (lf 128104447402149)) (lf 35738222010417) (lf 53332690001999)) (node (node (lf 810733704834072708) (lf 3211553) (lf 810733704834072708) (lf 810733704834072708)) (lf 16040468655) (lf 15638077639) (lf 7315726405)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 12752044182) (lf 14966972619) (lf 8389501005)) (node (node (lf 8264866511433774596240) (lf 12483436602) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860061) (lf 5973401625) (lf 132507057660081)))) (node (node (node (node (lf 548899) (lf 17249018041) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 98966247473176) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 52232909905947)) (node (node (lf 1695889) (lf 9482770506747171700928) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (lf 106115557105825) (lf 123710025162911)) (node (node (lf 13745439023113) (lf 3162419) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783085) (lf 113813212455107) (lf 130857454854310)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 16711622825) (lf 16175079633) (lf 69826572574823))) (node (node (node (lf 565253) (lf 17249050813) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 123156577386536) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956091) (lf 6241869901)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (lf 7315234853) (lf 13624713411) (lf 1843297)) (node (node (lf 119307817394327) (lf 3342663) (lf 119307817394327) (lf 119307817394327)) (lf 3557187603) (lf 7315628109) (lf 13282196226605860044840)) (node (node (lf 10671579287) (lf 12080701492) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 6241853509) (lf 140203907735727))) (node (node (node (lf 11342651529) (lf 69826371108926) (lf 11342651529) (lf 11342651529)) (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (lf 12819325103) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 14430036163) (lf 141302345490649)) (node (node (lf 10404224882845128286226) (lf 3342687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524872212) (lf 7449747535) (lf 7382859818)) (node (node (lf 53330676293657) (lf 16644104312) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 423386749323493398) (lf 132507192107241))) (node (node (node (lf 1679493) (lf 141304358969569) (lf 1679493) (lf 1679493)) (node (lf 97318121808009) (lf 139650862661696) (lf 97318121808009) (lf 97318121808009)) (lf 292768064666468384) (lf 69825498701855)) (node (node (lf 47830836387863) (lf 3227941) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 15638077637) (lf 7248609316)) (node (node (lf 4093911069) (lf 11274616837) (lf 4093911069) (lf 4093911069)) (lf 66524816023605) (lf 16040845519) (lf 7584194605)) (node (node (lf 1335331) (lf 14362484822) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 6510288921) (lf 141303419117745)))) (node (node (node (node (lf 1597573) (lf 141303956185273) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 119856968712216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472877) (lf 122610379350171)) (node (node (lf 1433759) (lf 9482761497348356702400) (lf 1433759) (lf 1433759)) (node (lf 102266259734699) (lf 136354877866086) (lf 102266259734699) (lf 102266259734699)) (lf 9445602264933595545760) (lf 140202699612375)) (node (node (lf 48930482233367) (lf 3309875) (lf 48930482233367) (lf 48930482233367)) (lf 132504104607919) (lf 113263389532354) (lf 130857387475110)) (node (node (lf 6375612447) (lf 16912449541) (lf 6375612447) (lf 6375612447)) (lf 136902151184565) (lf 680003) (lf 69826572574767))) (node (node (node (lf 1613957) (lf 16980484317) (lf 1613957) (lf 1613957)) (node (lf 11342766243) (lf 138549740404776) (lf 11342766243) (lf 11342766243)) (lf 69823216705567) (lf 68725718605853)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 5167947843) (lf 53332690018337)) (node (node (lf 119309428007061) (lf 3293515) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 15906480331) (lf 16712016103)) (node (node (lf 14966579351) (lf 12886007872) (lf 14966579351) (lf 14966579351)) (lf 2287666513556575436826) (lf 50583441129492) (lf 1144046262788341934))) (node (node (node (lf 630801) (lf 140203773386943) (lf 630801) (lf 630801)) (node (lf 57727649128485) (lf 126456320278586) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866527) (lf 1008927827197264028)) (node (node (lf 29139004497941) (lf 3227927) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 15503909063) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 12819308711) (lf 6375989319) (lf 1941613)) (node (node (lf 106113677910169) (lf 17046757502) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 122060287959238) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 141304358772929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 131955757547606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421873) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 1044953874766020804) (lf 1892455)) (node (node (lf 6241624093) (lf 12482723845) (lf 6241624093) (lf 6241624093)) (lf 35737953443865) (lf 62128917192783) (lf 8389500973)) (node (node (lf 2886000675) (lf 15033573472) (lf 2886000675) (lf 2886000675)) (lf 95507501207548606221221916) (lf 136904298930391) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335443) (lf 8389492828) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 136349643374616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697964) (lf 999920078253801626)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 138554572243056) (lf 3288703019) (lf 3288703019)) (lf 1597507) (lf 140202699579599)) (node (node (lf 3246879176145877778452) (lf 3277119) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132504104607913) (lf 5167996997) (lf 7047274537)) (node (node (lf 4228112407) (lf 1187847) (lf 4228112407) (lf 4228112407)) (lf 136902151184537) (lf 5839151123) (lf 8523735119))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 15503532199) (lf 117659824472116) (lf 15503532199) (lf 15503532199)) (lf 106115691405487) (lf 68725987057741)) (node (node (lf 5570224147) (lf 3162383) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 13758931139) (lf 3579091739248066953248)) (node (node (lf 7969822190145161576596) (lf 3244369) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834773) (lf 14832738501) (lf 136905372803241)) (node (node (lf 35736342749213) (lf 14630838362) (lf 35736342749213) (lf 35736342749213)) (lf 270248416591036442) (lf 1761367) (lf 1974385))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 3837174991453258285064) (lf 139650460008506) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1581121) (lf 53332690034775)) (node (node (lf 83417800140907063963435012) (lf 3195163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 127008023109831) (lf 9445746397716005191840)) (node (node (lf 120409073868947) (lf 1089543) (lf 120409073868947) (lf 120409073868947)) (lf 12752191654) (lf 14027448519) (lf 7584194605)) (node (node (lf 123705863938201) (lf 11275477032) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 122060220711062) (lf 132507191877809))) (node (node (node (lf 253959) (lf 141304224686305) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 123159932829786) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389089) (lf 105784551419033653416149022)) (node (node (lf 118208171548823) (lf 3195179) (lf 118208171548823) (lf 118208171548823)) (lf 35737416605737) (lf 1044953874766020744) (lf 57181517430822)) (node (node (lf 12684861595) (lf 14362001413) (lf 12684861595) (lf 12684861595)) (lf 12953526453) (lf 12396716473473078755344) (lf 138554573168812)) (node (node (lf 11208532131) (lf 16107315312) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 136903762043033) (lf 671794))))) (node (node (node (node (node (lf 548869) (lf 2039929) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 17046683665) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 1117015867454570648)) (node (node (lf 9961593105864873607174) (lf 141303956119745) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3959808043) (lf 139652607492186) (lf 3959808043) (lf 3959808043)) (lf 106115557171377) (lf 123710025195679)) (node (node (lf 7895918115861830975622) (lf 3244337) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 91882494582086001678942224) (lf 6107553867) (lf 128108608413863)) (node (node (lf 12684861589) (lf 15033475168) (lf 12684861589) (lf 12684861589)) (lf 12953526425) (lf 15101206733) (lf 8523751535))) (node (node (node (lf 73733) (lf 68726725247036) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 6510321755)) (node (node (lf 1187977) (lf 3326211) (lf 1187977) (lf 1187977)) (lf 4094042157) (lf 5570617411) (lf 9371954918371161129118)) (node (node (lf 119307280507029) (lf 3227975) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827363070096) (lf 7315529805) (lf 7584161833)) (node (node (lf 10805829783) (lf 11274616839) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 6241804357) (lf 132507192058063))) (node (node (node (lf 1630343) (lf 8523595838) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 136351522422836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17114341567) (lf 123709890977997)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 12027664488512300269574) (lf 123710025212121)) (node (node (lf 50031738724379) (lf 3211615) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 5436465227) (lf 7449976875)) (node (node (lf 35736342732825) (lf 16107044871) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844155546) (lf 3468384250458863616022) (lf 508967238280806448))) (node (node (node (lf 1679505) (lf 141304359002337) (lf 1679505) (lf 1679505)) (node (lf 101716705222823) (lf 131954281152576) (lf 101716705222823) (lf 101716705222823)) (lf 35738221944865) (lf 69825498701911)) (node (node (lf 810733705035423876) (lf 3277089) (lf 810733705035423876) (lf 810733705035423876)) (lf 11745452199) (lf 14027382921) (lf 7315726373)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 16040714443) (lf 8389500973)) (node (node (lf 8265006124671624773776) (lf 12885426193) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221977645) (lf 66526963769431) (lf 141303419314385)))) (node (node (node (node (lf 9518817198302440767492) (lf 16712016089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3020234789) (lf 102264782405656) (lf 3020234789) (lf 3020234789)) (lf 106115557138605) (lf 423388948615282762)) (node (node (lf 1302663) (lf 9482770506747171569856) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 138553498501216) (lf 102815948431523) (lf 102815948431523)) (lf 106115288670369) (lf 140202833862863)) (node (node (lf 31337759301653) (lf 3195187) (lf 31337759301653) (lf 31337759301653)) (lf 132503030849709) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 2214846491) (lf 16107217008) (lf 2214846491) (lf 2214846491)) (lf 16711622809) (lf 8855446076609906966672) (lf 62129856897103))) (node (node (node (lf 1122437) (lf 141304224653533) (lf 1122437) (lf 1122437)) (node (lf 10846892702916925472774) (lf 126455112319016) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956079) (lf 8389369947)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 13624729795) (lf 53332690051161)) (node (node (lf 101715094462601) (lf 3162443) (lf 101715094462601) (lf 101715094462601)) (lf 3959840803) (lf 14027432139) (lf 136905372803303)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 5973254165) (lf 140203773452495))) (node (node (node (lf 6198790635083801870468) (lf 141304358887647) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 117660227125306) (lf 26940786663433) (lf 26940786663433)) (lf 12819325087) (lf 139103053766813)) (node (node (lf 1677893651) (lf 3277077) (lf 1677893651) (lf 1677893651)) (lf 4228259887) (lf 15503777987) (lf 123710025179297)) (node (node (lf 10404368998033204142098) (lf 3342697) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685090997) (lf 5302214727) (lf 60480387891242)) (node (node (lf 87045020344130017658339344) (lf 16912449543) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103366643761306) (lf 423386199232135190) (lf 141303419363565))) (node (node (node (lf 1417373) (lf 141304358969537) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 119861129461846) (lf 128104984289445) (lf 128104984289445)) (lf 292768064398032928) (lf 52232909938767)) (node (node (lf 47830836371475) (lf 3309861) (lf 47830836371475) (lf 47830836371475)) (lf 16040452263) (lf 15638143173) (lf 6979878948)) (node (node (lf 6241394717) (lf 11275378728) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 8781650092566125297862) (lf 68727060930637)) (node (node (lf 2617548835) (lf 14630469649) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 8120901657) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204359) (lf 1153058409375531192) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 123155503644696) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 121510733373595)) (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 102266125508770) (lf 138553901154406) (lf 102266125508770) (lf 102266125508770)) (lf 9445602264933595480224) (lf 122610245099679)) (node (node (lf 48932092846103) (lf 3178813) (lf 48932092846103) (lf 48932092846103)) (lf 106114751766697) (lf 119860593524939) (lf 1908841)) (node (node (lf 2080595991) (lf 16912523388) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 679955) (lf 8523735143))) (node (node (node (lf 1105927) (lf 16980484285) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 139649252048936) (lf 127004935774371) (lf 127004935774371)) (lf 11732417495893935505438) (lf 6510321741)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (lf 12684992683) (lf 5167947843) (lf 53332689952801)) (node (node (lf 101715631349897) (lf 3342667) (lf 101715631349897) (lf 101715631349897)) (lf 31339638579237) (lf 14027432133) (lf 136904835915945)) (node (node (lf 14966841503) (lf 14362001415) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 48384015106068) (lf 1080995317645164718))) (node (node (node (lf 237573) (lf 140754603065566) (lf 237573) (lf 237573)) (node (lf 57727649128457) (lf 131953878499386) (lf 57727649128457) (lf 57727649128457)) (lf 17114325167) (lf 1135028616763637916)) (node (node (lf 1946361877) (lf 3277079) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 118211393151171) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 12819308695) (lf 7449731143) (lf 925805)) (node (node (lf 123705863954585) (lf 10200743953) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026797) (lf 122060287959190) (lf 132507192074449))) (node (node (node (lf 253969) (lf 141304224751857) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 136353804124246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 69825364451359)) (node (node (lf 10268893331) (lf 3309863) (lf 10268893331) (lf 10268893331)) (lf 35737416622121) (lf 972891882010476680) (lf 61029808136231)) (node (node (lf 3394471143134332141588) (lf 12483338298) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524816023593) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 3422871587) (lf 15435874321) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 123709622509721) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597587) (lf 8389492796) (lf 1597587) (lf 1597587)) (node (lf 774711505958748292) (lf 138548666662936) (lf 774711505958748292) (lf 774711505958748292)) (lf 9298023808194401697948) (lf 122060556427418)) (node (node (lf 139273) (lf 3227907) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 139654083887216) (lf 3020251173) (lf 3020251173)) (lf 4765294659) (lf 140202699579551)) (node (node (lf 3246879172297385738248) (lf 3309887) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 7084346957107568115856) (lf 6241755211) (lf 66528037642343)) (node (node (lf 6375596055) (lf 1105937) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 6107586627) (lf 8523735087))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 119858847760436) (lf 11745419427) (lf 11745419427)) (lf 106115691405471) (lf 68725987057693)) (node (node (lf 3422773267) (lf 3211535) (lf 3422773267) (lf 3422773267)) (lf 15906250925) (lf 112163408068740) (lf 436900847076180000)) (node (node (lf 7969822186296669536392) (lf 3342673) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140480991253) (lf 15906480325) (lf 16175145129)) (node (node (lf 53328528793629) (lf 15033171975) (lf 53328528793629) (lf 53328528793629)) (lf 279255615845777434) (lf 52232641470535) (lf 62129856946257))) (node (node (node (lf 630829) (lf 1153061708313116862) (lf 630829) (lf 630829)) (node (lf 3837174995301750325256) (lf 117660629778496) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356260913) (lf 53332690034767)) (node (node (lf 99516071190675) (lf 3244315) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 8486466157489704943750) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 1106053) (lf 837756402579759250) (lf 837756402579759250)) (lf 12752191638) (lf 14966989007) (lf 1024109)) (node (node (lf 123708011454621) (lf 12080021521) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504349) (lf 1777753) (lf 141303419347177))) (node (node (node (lf 385031) (lf 141304224686273) (lf 385031) (lf 385031)) (node (lf 8560118009301034107016) (lf 126458467762266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744825) (lf 105785658228184424664121374)) (node (node (lf 14429659287) (lf 3244331) (lf 14429659287) (lf 14429659287)) (lf 62125695672361) (lf 1044953874766004360) (lf 495453140528185382)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 14027448525) (lf 131957301805228)) (node (node (lf 11476967587) (lf 16643981329) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 16711950553) (lf 2072825))))) (node (node (node (node (node (lf 286739) (lf 17249018089) (lf 286739) (lf 286739)) (node (lf 2751766563) (lf 17046839422) (lf 2751766563) (lf 2751766563)) (lf 139100906021045) (lf 1794139)) (node (node (lf 1302673) (lf 141303419248833) (lf 1302673) (lf 1302673)) (node (lf 3959775267) (lf 126458870415456) (lf 3959775267) (lf 3959775267)) (lf 106115557171361) (lf 123710025162959)) (node (node (lf 1253401) (lf 3309873) (lf 1253401) (lf 1253401)) (lf 91882494649641645491191824) (lf 6107521091) (lf 131407143297191)) (node (node (lf 14832345237) (lf 15435874309) (lf 14832345237) (lf 14832345237)) (lf 16711688377) (lf 16174948557) (lf 7584211023))) (node (node (node (lf 172037) (lf 17249050861) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 117659019165736) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244527) (lf 68725987057755)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (lf 7315267629) (lf 369335856072785987) (lf 9371954918370892693662)) (node (node (lf 88520954929289) (lf 3260743) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 6241755205) (lf 8121032745)) (node (node (lf 12819112095) (lf 11275395112) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 6241804309) (lf 132507192058031))) (node (node (node (lf 9739988966106397196292) (lf 69826371108926) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 139103322218715)) (node (node (lf 84672462880915) (lf 3178773) (lf 84672462880915) (lf 84672462880915)) (lf 1433647) (lf 12027736546106338197510) (lf 123710025212113)) (node (node (lf 50031738740763) (lf 3277151) (lf 50031738740763) (lf 50031738740763)) (lf 252230719546621972) (lf 5436465223) (lf 7315480619)) (node (node (lf 53328528777241) (lf 16107233392) (lf 53328528777241) (lf 53328528777241)) (lf 104466222637226) (lf 423386749323591702) (lf 508967238012370992))) (node (node (node (lf 1286277) (lf 141304359002305) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 136352327729216) (lf 128104984289447) (lf 128104984289447)) (lf 292768064666533936) (lf 53332690001951)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 15638143175) (lf 7315431461)) (node (node (lf 6241361947) (lf 10200743941) (lf 6241361947) (lf 6241361947)) (lf 35737953542185) (lf 14966972615) (lf 8389533805)) (node (node (lf 8265006124671624741008) (lf 12886089792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738221977629) (lf 66526426882073) (lf 141303419314353)))) (node (node (node (node (lf 1204357) (lf 16712016057) (lf 1204357) (lf 1204357)) (node (lf 3557105701) (lf 105563317338136) (lf 3557105701) (lf 3557105701)) (lf 106115557138589) (lf 423388948615282714)) (node (node (lf 1433735) (lf 9482770506746634698944) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 139653010145376) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 140202833862815)) (node (node (lf 18143619768329) (lf 3227955) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783081) (lf 120410282221763) (lf 127558852591782)) (node (node (lf 2214846487) (lf 16643981317) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 712787) (lf 62129856897071))) (node (node (node (lf 1220741) (lf 141304224653501) (lf 1220741) (lf 1220741)) (node (lf 10847144907794593103878) (lf 131952670539816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 69823350956063) (lf 6241869853)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (lf 3984766962290204688420) (lf 111063963566275) (lf 53332690051153)) (node (node (lf 119309428007063) (lf 3195211) (lf 119309428007063) (lf 119309428007063)) (lf 3959840787) (lf 13758980293) (lf 16175145191)) (node (node (lf 14966579355) (lf 12483354682) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 6241689621) (lf 140203773452463))) (node (node (node (lf 237585) (lf 141304358887615) (lf 237585) (lf 237585)) (node (lf 31339370061861) (lf 119859250413626) (lf 31339370061861) (lf 31339370061861)) (lf 17114325179) (lf 139103322218701)) (node (node (lf 1946329107) (lf 3162391) (lf 1946329107) (lf 1946329107)) (lf 7449485359) (lf 14430101703) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 6375989323) (lf 7248363562)) (node (node (lf 87046200935750735069642768) (lf 16912539772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466155389082) (lf 122610110881943) (lf 132507192107217))) (node (node (node (lf 1679517) (lf 141304358904033) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 123159664394326) (lf 128105521160357) (lf 128105521160357)) (lf 292766964886405152) (lf 69825364451415)) (node (node (lf 10256524826167014998022) (lf 3162407) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16040583343) (lf 15637979273) (lf 7248314404)) (node (node (lf 4093878293) (lf 12080021509) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 1712209) (lf 68727060930605)) (node (node (lf 2885984291) (lf 14630920282) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 66526963769369) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 126454038577176) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 122610245001371)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 102266259726498) (lf 139653412798566) (lf 102266259726498) (lf 102266259726498)) (lf 9445602264933327044768) (lf 140202699612367)) (node (node (lf 18143619751945) (lf 3277117) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833321) (lf 119860593516738) (lf 7584161895)) (node (node (lf 4228112411) (lf 17046683653) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 6107619411) (lf 7449927759))) (node (node (node (lf 73735) (lf 16980353213) (lf 73735) (lf 73735)) (node (lf 11745435815) (lf 102266661453876) (lf 11745435815) (lf 11745435815)) (lf 11732696719070832476190) (lf 8389402717)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 565315) (lf 53332555735073)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638579221) (lf 14832771277) (lf 15638257833)) (node (node (lf 8191210140627843104918) (lf 14362402902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 50583038361620) (lf 1144046262788145326))) (node (node (node (lf 368645) (lf 140754603065534) (lf 368645) (lf 368645)) (node (lf 2066251531580122365960) (lf 136351925076026) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17114325151) (lf 1135030266232406172)) (node (node (lf 3556974613) (lf 3326231) (lf 3556974613) (lf 3556974613)) (lf 4228243495) (lf 127007486173379) (lf 9445746397716005191888)) (node (node (lf 120407194820755) (lf 57349) (lf 120407194820755) (lf 120407194820755)) (lf 12416508055) (lf 7449862223) (lf 8389533805)) (node (node (lf 123708011454623) (lf 10201735192) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026781) (lf 118761685827734) (lf 132507192074417))) (node (node (node (lf 385041) (lf 141304224751841) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 69825364418639)) (node (node (lf 118207768879251) (lf 3326247) (lf 118207768879251) (lf 118207768879251)) (lf 62125695688745) (lf 1044949476048404616) (lf 60480119693382)) (node (node (lf 10805813403) (lf 12885426181) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 12396644407632502292496) (lf 139104396091565)) (node (node (lf 3422904355) (lf 15436226662) (lf 3422904355) (lf 3422904355)) (lf 95509714816837451367415836) (lf 16711885015) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597603) (lf 8389361724) (lf 1597603) (lf 1597603)) (node (lf 810740302977712260) (lf 139648178307096) (lf 810740302977712260) (lf 810740302977712260)) (lf 9298023808194401632412) (lf 120960977551514)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 138555109113976) (lf 4094009387) (lf 4094009387)) (lf 5033730115) (lf 9371954918371161194702)) (node (node (lf 3246879176145877778440) (lf 3350935) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 8855234388183685070992) (lf 7315497035) (lf 62129454243881)) (node (node (lf 6375858207) (lf 1187975) (lf 6375858207) (lf 6375858207)) (lf 9150449853405299277976) (lf 6107586579) (lf 69826438291535))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 123157382692916) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 8389369933)) (node (node (lf 3025491222364862709779) (lf 3244303) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12684992677) (lf 1630279) (lf 436900847076114464)) (node (node (lf 7969822190145161576584) (lf 3195229) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286613) (lf 15906611405) (lf 16712016041)) (node (node (lf 35736342749209) (lf 15033491552) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559963) (lf 52232641470487) (lf 508967238281003088))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174995301750308872) (lf 119859653066816) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738356260897) (lf 69825498701915)) (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 15637995717) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 139269) (lf 981871590655615122) (lf 981871590655615122)) (lf 12349390998) (lf 16040730831) (lf 893005)) (node (node (lf 123708011454617) (lf 12080783412) (lf 123708011454617) (lf 123708011454617)) (lf 68723570860085) (lf 6510288983) (lf 132507057856721))) (node (node (node (lf 647175) (lf 141304224555201) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 123710025195735)) (node (node (lf 10671546515) (lf 3309867) (lf 10671546515) (lf 10671546515)) (lf 62126769446957) (lf 1663051) (lf 60480052314150)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 15101206735) (lf 138554371571884)) (node (node (lf 11476983971) (lf 16644186232) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 15101272217) (lf 2039989))))))
set_option maxRecDepth 524288 in
private def p2474934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fda5c4c77517112ed62228b489767009c012837702412ec60738003022a178c5ac836516e625dc5d389730ffe25bc5d7c327175b163c3fd4bab8f161bda5d4c78b0e2e1be25d3c43906b922f645e879d01092e6e11d870a9733113c1e4411580060654073800112ae03c4469889f117e04545cd8b9912c225644af895716b20de41b8837712d625bc4bb8b3f047608dc5a48987088a110c4cb80990a8602145d2c7a110852e8e34d8ba18f5a21525ccc4251732000c5ac4b9f89a61c225cec23b167d2e6e2f6811497330d941ae48db844a0d8a08ac98f00aa0654000895701e2234444d88db029a25ec00180e70056009c08a8b5906ca2e5c2f989830c4a16e25cbc96112b217542eb835f06ba06d42b38b9585d602625b9c36916e52d6601380250241045602a81950002255c07888d11136236c0a5811516b12e4e33486c11723152c4204b8f967625fc5c6c67f0ba92cce01480270ffe2cca5c5c5dd16ad2e263bb807296cb1e5437f48d992a623625abc4d30bad2d363cd8842822702140a688bd0223255446d4003832a039c0888003169a044c4bb81b916ae260c5b28425088a2dd44cb4b7d8ece1c5c3754b758cca21125b2c9770052009c0128b65169225bc1a583d1092612541c182f316e92d964bb898316ca050c5be897306ba12241e44b7d96fa264a5c3c665170b1e544204b6582862d945bb896f164e0c9c4b98b8388020f225b2c05512be00a4013800112ae219c43e899713161994422884105b61e4404288bd16922d925abc977037201544af80010d560744470889711b2052c0a68b57088a265c3378b8296b32d644c74b83888a265c5bfc42510892d5e5ab8b7f13252e062e1855510812dfe4bb8b7d80522d24580896e96f71e444204b798cde21125abc9770052009c43f8b5716ef10441bd849296bb0c6c24b4113800604440738b5d02252dd612b896a8227044401480270226263c3fe89930ffe2db44b74b738ffe25ba5adc02b004e2daa089cb5b0396260c001811112c225640898997089e115422b897301322dcc4c983d9103a119c3a982f30eae262c43787a90b061fca5b9c68d10ca2ba442a898b0f021eb44c38b718e3a1be25adc0e7028604440e5898316b6044c4cb4b6f8ffa264c5b6c3e906952dae2c785b48b7f0e041ae4113969a044c0158027108a16fc2da4b6987b2207a5adcb5b12c2256442c88570d1a1a3c04c82ed06c52d6e014802710de21944c5899316b625cc1ae83c907a20d2c233896f06020df44b54b5b80520f64580846712de0c045ad4b678e7e2d0a5b2c96f1136236c0a583af068d2d8e3d1885696c313642ed4b5f8ac2144a5aec4250052009c012846108be0d2c12b896f16b725ac1be835c96b300a401387ff16af25bc5aac327068d2d4e11d835e96a319644224b4f887e2b0a5a6c113032a0154000895701e2234444d88db167605325a5c65f10892d261bd835c968f11141ae4b3b8b222cc601580270b692c6618d8498800704440ca80e716322cc44b5822500aa000c000895705ae08b4478889b11b6052c1d783a700522cfc1a1896e9663039c0ca8b1912d62d1c112805512be00044ab8b3f06c625bc193897302962cc422788db0a86265c44d88bd16752d1e0888b1912d608940738029004e2cfc5994b4587160d7a5a1c5f710292d062098072967f0df41af4b3d8f061f1a59cc78b10852cae34985da963f189c40f4b19844a044c088819501ce2c8c58c8b1f131e2ce42a1822500aa257c0008957165625cc0a588db06c6226c212844f117a265c59dc08505b2210a59ccb31165625ca59bc42506c52c7e38a82250e521c844c589870e161e043d18997163e2cdc16b8842966f257c0018957010a08bc45f8b3592a223ca58fc721130e1ca44c58715044a1c2c3d1899700aa000c0008957010619dc11788f11136236c0a68597163d2c6659182250222065407380550002255c4bd8b19131e03c458388d112de226c46d8b2902952cce1a3896e96331c8458c898696630d8c4b08959089a112c04c4b2f8e5e1e8c3884b2d888a0d8a595cb0712de2ca61938b278052009c1a34b258ff216d2591c02b00521bb2590c4c30b86155c37b4b1f8e2a1c3c58ec4bf0b852c6e014802504bd2c6638a8b1789a61c3a58ac8bf124b25444924b138b2e1fea588c79510852c3e2cb866d0986170a584c37b16112c3625f86f696171e8c3fa4b0988221262583c38106bd2c162698b038e661c3a580c32707be0d0a57fc5910ff52bf6164828895e315a45784afb8f5e15a404c4af98eaa1d2a57bc2350e6a1c3a57ac75d0e912bce3ae8abe95e30bbc04c4aef90d22152576c783150d2bae14583ca95d31ea4573c86310a92b9650a80d7147d2ade55b800c95c7056c30e4ae1897e15b256fc4b70dd12b7644c800c959700341088aca95b7192c0394ad9917a2b5e02f88b1913622c256ac7830df12b4e44b80d115a322540064acf81b22b360068acb80be22544a988ae95931c8c3754ac5958a22ea563c92d158b254c49b4ac387f60f22560c767157f0fa440e4abd89a6174a55dc4c9157314442574ab7810a22644aa88bc956b22f40424ab3871204fa558c0fd0bad2abe2698aad84761c3a555ca410e3a290a554caa915261c5c54c4aa98e321c8c5484aa5954a2a9e2f485e114dd2a9653a85df1515) (q (ReplayFast.packedGroup 6 0x1cf413b87f70406309e3a986ea984b1774365847d13ce307444b89f71002277c3fe89ff06d61c6444f8a0711e6266c4b0809b13f62be413f83c713c60c9c1e9889491e71e043c1885710c627ea44fc5dd0d9620043fe89ff08fa279c60e889713ee1c644cd809b0112018c3ca86f90dee2104421822505ae154c0cf8425085602144f188bf06c60d6c1e3889f025e0a44479839f03d6091c11648978ffa27fc44b87150e4e1c8c4ed89fb1616281c05580a9184a209c43d87f113e61e044208665155e27aa612c0ab01521fdc3fa87530f021d2c421827f084a10ac6134b0b815602a44318b0a912f20044ef80a9014a225c6124c27878e278a612c0ab0152029437586ed0ea61d5425889fb0e5e1fdc27b886310f612fc2698a0713e627ac611c58f0cca170a60ec6cb1002277c3fe89ff015602a441588351842307461186eb0eaa27ec39787f6984702a405288978406083c44b4c1d8d9620044ef809b12c2266c2ee87fd13fe0f4423e89e706d620ac41a8c21183a281c44a80ab0152022c04489f70f721e543f986f9108627ec11284250eaa1f041ad83630dd61184073812f067a046c4eb4c1d8d96200423e806300c210642278c1d13ee1b2c3fe89ff1002277c23e89e706d60f444158835184202ac054808b0112215c3c087b50df21fdc112873d13b6083c1a580d706b60d8c09789d6983b1b2c3fe89ff100211f44f3882b106a30840318061083202a4052844f10ae1e043d189fb0eaa1f0437583010406225e4ed8737047609da23ec6cb1002277c3fe89ff1336258405480a7013611f41e88837105620d420089e3064e308460e889506ca125c2128a071002277c19383b715fe050c4f788450cb2187244ac7fb068a0d0c2ca85930b5203641048211001a1ba444a875f112e22be457805e983b307460fc44510ad307619380a9014e30742128c1e984302ac05487150e46301260ec3270152029c1db8143183a307e24b8365068a0d0c06b820f13ae0e5c4ed4c1d90a6187457f89ee88fb11f43654c138cb21b7223ecc13100211f260dc7150e4e1c6460cc9db17f227da23ec9df0152029c60c847d0932219c43e8a070f0a27ea23ec781015602a423e8c1b140e1e543c289f713f61cbc3fa4c1b887e21544f1832715fe1fec4f7858f0d2627aa60cc425108611145034c138152029c24a882910fe219c43e89f3140e27ec3aa87850e92210427f86590cbe304a60bc439091d30561e8881e98231d5c40d4c0f8b1e3022365ca030eba1b2c4f98c0d8c6e206a603c73706f2276a365cc0d18221c54607880913fe1b2c6038a03015602a403280630efe1c8c4fd886f0fe2281c3c08af5108213fc3378c138c3227ba608cc0f0d96301c50189610136163c3ae86e90dd61fec40d881d09720aa40f8862d0c8227bc02f8619115e13fc44b8af50e9e23e41d482d505112b4644b8ad0981f301c05580a70dba196450180a900ca018c605862d13de1a0c50388410f021e144fd877f0fe530362f889ea98171d7440d4c07940617744cd89610136019403086230cae1b442f885ff13d6275c2c78c070eba16c42d984b9096e035406687fb0dd6208c0f882a91599302606b85b2980f280c05580a90e2a206c3a98757180b1fdc4fd4c038e4627ea600c445092d2ffe1f4881e97fb035c1a24bfb85060a1c307860d028a052428385011599211e2158846925b254c496441d895614bc25e441b883a01b420d4bf987062fde11d827a968310545a04bf58f4e08fc3854bf387060d6a5f8c1dd0ca21b6a5e1c4db17852fbe29f80730ca21dfa5f6c4d90e12176c3d387a5020602625f5c5f70bfa29ba5f4c53b09792f9e3d387f497cb029c05589eb13e617cc36f4be380c60194055877f0fed2b6e3268ada97c315942ac87f490bb111c3d5885c97bf111442c4bdd872e077c09f4bdb8bfe1b7a5ecc4d10e112f5e34386d697ab1cbc3854bd3863612425e8c7f705c61fb25e7c217046209e25e6c4cf0bad2f2e119835e97931a1c5e3c4cf0bb12f162688bc38f4a1c225dcc04b027d2e3e2f08b5a96e7196c35e4b31809604f24afc22506bd246e212835c919f021421a88c1129e246a08ac3d900ab1d5c40e4001800204545ad4003884a2c42000c1150006263c00083710052009c1a387f916610006001898f171e25dc073896f169211144cb837b06be1094000837912d608ec5dc4001971e25dc073896f169211144cb8425022a01544af8027004a00044ab8845024206745b980f103a2233c4a988e0971f000c4c7837712f604540738027004a04840e58b8f13052e462a48b9097830e3c5ae4b19871e2c625dfc4d30bb52e3e2f88b8e97770c3c2474b738056009c35885b8918b252c453c085114e2312599c795130d000e073800316660d945b98977174e2eec4b94bbd884a2dd25ddc7ff12de1ff4193835d132610945d9c3df076d2cce0738b3296df165c32d860e96671ffc4b78b6f12ee0e1c5d38973064e2cca5b7c7ff12de00a40138b6e97631e144204b9787a20f2208ac5e302292e2e0ad83ce822b04542f6898e822b25ec073811496b31e7c42041159716261c2ee8b97071625ac38d8b228007000c07381150bc62ec44c78bb3084a2d641b8837712de2d244bb4bb3976625dc5ac837906e225ac4b78b49167e111411d899717732c444c34bb78eea) (ReplayFast.packedGroup 6 0x27fc4f98aa508fa33ba679c327068533be6778cf3140d33d607385c899e71c64379858f0b7602ac052808700c2267c04585b10962318c27a86fb0b92137411280e7003a12b4310815d19e3113c1b14cef8b1e19942d884b118c6170a676c86110a933ae3a9881a99d30c043e44c63815602946314ce78e2e1ba2672c47d00c201943fe8ce719ca220432b4ce78d8a02ac053806100ca1b7c32b4ce58ffa280c4fd8ce38eae3086311881a97cb30844ff87fd17c93316180846c97cb280c61089ff0d8a188c66286ab17ca22144f387ff17fe277a670c71b193130866108cdd940631a63118c0a984327ac66e8a0718d227ec67084bf19c627dc41488330f2a308437b4ce3815602a441488330fe61c043fb4ce193d61b1466f4cdd98d227ec3628cdd10c631dc66b885513ee1e0437b84bf19bf11f42e94cdd998a31a44fd86c50156029c4378cdb8be21b7a662c06100ca195a661c9e716d2113c4f14c6988fa188c6348c111405323e1cb848e98d331a450386c5198a174c25f8bab191d3306212884298d31b14418864713e6175407e8c6913ad32e600e80c5189531a607385e9196a279c0e583771972046a418c6c50156029c03080650c4627bc23e86530caa1b7c43d8cc110fe20c44fd8a0713ce31a44f58cc3198d336637b84bf0ba5335e43187a310a9335625884fc99a7197c5c24cd18f2a27da667c65f1761333639b8bf899971e044214cc9884a0d6a663c7851085331605580a50e2a1c7464784fa98d319bc2cb8c689987109404380610856278c1e4815f018a1752634c7fb0c1e21140a18425075e31a2660c8650dbd32fe43d86de997b10ac4214cbb8eaa1baa45fc8bf01092c261bb837113ce2c244ef4cb981ae32de40089de98ef02ac054871518ed314e1bc8c5313b532d64338bde9967006c1484cb18ece1ba2657c01d02b6312a656c0e70b9532ae3ab87c0995321b405480a7088a0e1c24b4ca787be207a652c44f10ad328e0ff829099431e2c4204c9f8eae27ea64ec3d1091d326e1ec89e2992f0e3409f4c958f061bda585c9f70e5e2c2a22fc45f0d7931ae2f78c6a98eb083c37546c580ca01843628c750d121a4c3294c7598ea196464a8c9713f5326610786ec992f281c42087810f2a27dc39780ab01521fd441687f0992b281c649c659176132463a986e8991f134c4fb4b15962a0212646c0ab014a134c39985f709f5322e2f58c6a9913035c1a34c87814e0294642c0fd070a04fa641c5ed1811320607e89d698ff03f409f4c7d80c2259407e810101c12c2605480a7161131d6362806500c2195c33f865498d30f244f146c58d8a11f46344c6f87a60eda600c8670152029c60046c593d6163c32c8623015602943628c7513fe17842e18c6f0b6131ee25884f498f3029c052836506ee04fc4eb4c778fea1e8c38c89f698d327ac63a89ff0bc231a432c86230116021c4f986a718f2279c63b89d718ae035c5da89de98ef178405380a518ed31e62f080a7014a31ac4eb8c778272032462b4c7598d227ac31180a7014a01844b287ff18ea275c09c80e3003a31dc05580a500ca259425e84fc98ef02ac052808b133e01944b284bd0e66137427a4c758ffe277c639c5e3181d31c6180825c98df12c46314c6b83961af2634c0e713d6163c32c8c6918d627fa634c65918d2039c4f5858f18de275c2f185c698df029c052806112ca03d41c680e3028131b63ff89fe98d717842e34c6981ce27ac3ff89ff18cf1784632c58f0b8d318e25f84f498c304e41aa814098bf0c043e04c5d8b1e16c262dc0a9014a0e2c5fb4c598f02210262bc58f0b6531560e086c098a702a4052836517ed309638a87230e323092628c2410e25313e120870e989b144c30c4c4b8a261882624c7b90fe9311e3ca86f6988b1e14621c66510812dae05480a516d531063ca86f8987f0dec24c4c3d8482080261dc59915a130e632c8618986f0f446174c358e060d8a619c5930b2a2b32618c75f09721ba2602c0ab01521d4c3aa8c04984b27dc61289fa985f1d7440e4c2d8eaa1c8c3744c2b8eaa27ea069c1c501a6046a56ec00d11e222664aa88989137226c25b8adc9853072456ccad90109309605580a900ca018c3d18b0b0efe1fc260ec2a9054611ba5b5c38b04f9147e3a8874b0a3e142244fc73d0fed225e05480a706d630044f3489581a60d12365c0d716d511f62ee86cb0ffa20044ff89df08fa279c60e889713ee227c5038c25112a276a612c719015602a40438061041e1bac3a9875513f6218c3f9883b0f021be411288f313c6113c1e4885906c60314309815e91e70dac19383d30685225644f8a070bba1b2c23e89e7183a225c4fb80ab015222543c0878313f6218c39e87f4912b23cc44f8a070bba1b2c40089df0ffa27fc23e89e706d6307444b89f70e32266c4b080a9014a026c032806300c21be437b8225097e3094101827704e60d54614865910a21cf44fd877d0eaa20ec3e086230d8a27cc32986bd15f2184c232827f112a0f3419389e2985302a411280a50d96177423e89e7183a225c4fb87fd13fe1c6425f8c25040609cc13b889f140e022c04485db0e7a1ed442a886507121812612c0ab014a1bac3768755096227ec39e84f691e7227c50385dd0d961ff44ff847d13ce307444b89f70e3202ac05480a511e61be41128c2510c6))) (q (q (ReplayFast.packedGroup 6 0x2e4c31a8ad89b6336c41ba836b144136c6512836f147136be1d3860e936f0f4c4db4dad9b5a36bc53d866f14dd36be32f866514d936b65478a790cb62a126d5c69b0d3a00626d4c55d0ace13ea6d3ca250e4a29926d2c98f151627244fe8a9914361af435c81c70382368e2ba857315b136863938a349b3f06a40f14d9d847e1c4a6cdc72f0e1136662b38563095d365e02280410bad36562b384dc9b271e0c3a44d91835e05726a7c75d0dd12eae1ec8c2e8d47024c353469f8d46025434f4b83812202343534b01836604124e9c10106b9273e4c085e51345272e49986271301271e51f8a3b0bca29124e1c06f02b926fe02280430e25086e0fe821a9377083c58049b7864e0d9c10783429367072c1b9846e84370acc10d49af841a1baa4d5c7171755269e38c8b228043263401049a392fa269a4cfc979134526764ca899e930326144ce4959932225624aac99912a9254e4b8895292a325a44a8494f9312253a4a4c96d129124fe4ba893e92672604499496588722e0a04cc965013124be4b2892e9253258c494403f805a00fa01ac95b0069247e011891e92bb00c46a7404d805a0132023c09d008d012604e8048808f00dc0234049806e012204cc95d0131006600c8098802f005c04c4015802a0262010c9c70041269e4db8020934726cc010499f939e00824cec9bf004125664e5802092ab274c0104953935600824a8c9a30041253e4e180209293269c010493f935e0082499c9bb004124be4cf802092532674010408f811e0082046c08d0041011602280208087010c010403f807e008201ac0350041247e4ac80208123024401040418082008202fc91f00bd003648f800c9213247c48448d7923e235a47bc91f11ed02164a48084914725244514927929224ca48cc949125122d64a788b4914b253c45248a1929e2282489c94f124d23064a888c0913b254444e48eb92a223aa469c95111a5232e4a888ca915b2544456490b92aa242a488c955127d243e4aa892e91f7255447d48e992aa23a2464c9551191230e4a988c2921b254c48c48f992a623e2477c95311dd0cc648883309217243419848c392160cc2460c90f066122e64898330810b230c04248b59182021202fc8b900bd22ce459805e914b22d402f400d914a0032451c8a300192286450800c913b22740064bed80322fb2069c36901a52f8e0548be29aa70e746a94d0d808a34326a3c39d1a8d363e1c28cfa9b1b1c6c63a4c7790c631da42ec87110b92fc643f8bf0912f0d9444b4afb808a2bea183c0a1060d0c160508304839b027c0e641d1813e07420e7c09f039d0c0e0508302842700a410940f1807203c2077c03901dd08b601d822c845f00ec11744c5807a1312263c03d098d15de0518576808f00940234579814615e22bdc0a30af50126012804881b7009c06d4d4f8566353a62dc73518b52fa60198be889bb011426e458d81561632070c02f01c1038e01780e2863f02a418f431d81520c72191c0a906450c96054832483c3029c0f041e7814e079a026c03f009907a605381e895fb0a6c57e41e3814e078a578c04515e10416020810481cb00bc072432181520c82111c0310445079605381e4848b010c12244bd806612f2110c03104410876018821c843f00c410f421b8062086a698c0a71a6135460178d5099bb14bc66e441d806610726c5c5f30ba536260e5836908d1361e0c486571b0b01c42114d838f0a33026c0c4db0e2535fe0ee84989afb076424c4d7b8ad615743fa4d798fde157c3fb4d77809613ea6bac4d30be213ca6b9c5f10ba535c602581409adf05dc2494d6d835e0f226b5c5890db922ee45d80849ad30adc1484d678d1a216a6b2c68910b1358e31e83f1103d35863358844916f017c4a488b69abf19bc2cb85c29abb1fbc29c87f49ab706a424b4d5983ba125244cc8990019355e3138c1091630c0c02f88b11205355637b87fb094a13126a9c73f0c0620526a8c0c302f2038a6a7c1fd0441353602581369a971d9c6924d4983fe0f1a6a3c04b0c0604fa6a2c6271035350e02584fc9a831e0442f4d3f8af22b1656280849a7b089456a4d3b8cbe210269cc7550f8134de2c587f69a6b1a4c42f4d33896234a625f8d289a63068c0bb81e29a5f09fc57c4d2d82ee0f22695c4b11a5315bc27a4d278f82080c17982729a4b0f4440e4d23910a348639f88149a3f221c3bdc58b0fe91de63bc80710ef524864a989209a3b08ec1ad4d1b8e4a317a68cc24106c5345e037806d0ef93456268870e9a2718f440f816b0d79344633c88449a1f28ac5448a8f14a20c0421584669a1b11345784d0b85d20a42684c64f0ca201ca683c6250cbe31aa682c6630d82340e2a385c288ef122423b835a883301bc03884189a0306d422c4cff8bbe317267ec7190df533ee22180f906b92e560218b9499f31eac228885699eb0c443d587f499df115c42c4ce59396026245dc9531175337625585128e033374086ccef0d8a3394418864713e627dc5f2858f0b762a9405580a50c4616c467a84b113ae181427a84fd097e1c0439b872f0b6617242e189db13f604240868665140e32d442f89e7084a331267acbe51062163c2dd8ce50c8e2a9405580a7014a188c2d884b10b66032423e84f5027212fc67a4cf7810a03bc460894f11a933be4188ce517ca16ec32386230d8a) (ReplayFast.packedGroup 6 0x3a5e2c9859511313a562fb85d496ab083c06b836d16a93a4e45d8ab5117e22744578e2709653a1e5198e8706de2a7c1b38a6906ca280c7458a7716ea163c2ef8665084a0d74748c0e70b8d3a1e5198e871d1f26dc5344e8d8bf637fa743ce871b813a2e1cd8e8a9d0f181c5198e87153e0e6c501858f14ee3a2e2fd88151b1e03f42ea85d706ba0d7c34887050882005c1224e87940227347438a6908563a2673788f29d0f041c4c98a01139a116c7358cf31326280422d89cd020e39ac1938e870ff539ae6f88e3b040a39bc7358433086220fc5934e878b1e29dc22d8df11c76041c4c98a01139a0c9c46e8425086610c41d28b270cd20e1407e8e6506c208940fc48bd917a36e26d9c0d901a222bc4598ad1115a089c023825a917b22f46d94e8587a6362273fc58f14f136ce51a8e230ffa2a8245ec7fd117a36cc5188e7f1d0a21125abc0fd16ad3a161b88e8394123a0632c86651cae289a73fc371141217a41b2842506ba039c07e8a271cef19946324db3917a0d943fe836f06da36cc50d8e77108939f672a82410bb61a4471a4b578bf22d5a73bc6590cca396272dc7951525395612084db1c6936ce50d84251b6638841ae80e701fa319453a4e4d8f0a2a62710cdf3154936ce3328df314e922f63fe8e4d1cb6388445e4b278bd239540e68db291bb0c9c2f4834701ae03446f88e3b164e210c422866b0cd2237473288bb156a22a44708901115e044471381cd029a1b0c1de857503e6011c183825691bb0b3c16a82d904ae0ef40a688dd115a011a70ac09d0142097a45ece77084a10cc218820f1cfa21043cd820f1cfa21044fe89c9117627f44c78e3b1be222f470a88af14ea12e467f4e7d8cca385453a4e7b8b2a03c408d4e15864e0d1c06b8e149cf319646ff4e77841e21145ba865914ea0c9c1a380d71ceb395c50d4e73859e0b6412c48bd93fa27244c78df1117939962f48e649cdf17a442286690cd6210c71d820500520c9c737820b005222f671388bc9cdf399c73785930ff539be450889d11be22fc0a68e729cb70c9c4ed896d1462396c1a38dc101ae163c2d48a09144e1bb438a87190e4628b451785f909a6366c38785d317861e9c34a80171c69396e2f489a512d627641938607042208247358e6f0cb219ac334883f1cb6188c713861d156a050c739c2d50779396e1048e3b064e399c73883411cb539c62d985b91c1e12e44574e6f93b225ac4d285e9042208247358e3b08b6211421984311b6639540e680d70f3639b645d8ab5115e389c25c85b89cd717a471d8841108619ac33484311ccb22ec45f8ab5115e389c2598e67113939363fe8e4d1cca38845334e698bd237c471d8977136227941938843086222ec45f8ab5115e389c2598e67113a08141a380d71cae283a733c59501a216ca259c593096616c2732c3d319e6083c7264e638bba2a94730c5e91cbf37fc50d4e5d93aa268472dc3b702260ed272cca751caf03f42fc85d49cab238447188bb1c4e394e5c886b89ca3035c727c20f068d3936193860713b22694512842b07a6210c422866b0cd238ec1a283b7076a03440894e4b8f16298a724cbb114c9391e3c28a649c8b0d6c721c225188139062b084ad0a2538fe1e98e3d838611a271dc32707ba38e606c83449c6f06a424a4e35803200540214e338ed215d43df4e318ebe1d2a702c20f1b1a1e847024e2f8f3a3782716c20f19e538ae5d88a989c53083c378411385aa044a70bc56319b936e66dc8a49147e28f431285910cbe183c42283af0ff536e66dc8e0d9b8e29ea6dccdb91b8e2a126dccdb91c1a385a713c6390c6a2b5a712c36f1be30c9c6f84e0d9c1a388e1b78e21864e083c3938dc1068e387e2d486ec9c2f385c5418a9f0cbe2114212842b1c2629a450e83871be5385e70b865f1c3138763ce88429c3708141058c329c2f385c70cc7fd1501385e422842b084a1ff45338e131c2b37d450d4e138c4a38462c88c089c1f164c2ca8ad09c1b0c9c705caff1451382607e813a981317ac6044e0788562112702c6ed156a14a456b4e0388662112700c9f513822b626ffc0fd0ba9167e0e686c28b3b0c9c3fd859f0b3a37f437c8799117e2274143820503f137f61148227156d37ee1e983449bf306e424a4df78602119a6fac3851be703f41ae4df187b637be10583429bdb097c12e81ed045d37ae18089b29bd321045d88de78f2a2a426f2cbb115112fee5fd83b49bc70c041b3846685ef0bdc3e34de18dd62ad43af8ad69bbf10cc2188ad89bab08341ea82fb050637526eec1491599376e5d88a2e9bb30e1c2494b15807a10c44208555162a131a6e1c0a3013e1b020cac1950c1d36e66e18db91b8e37465d78a6c93df27bc00c8015002e24ca6e1cdc3154a37445368dc7147537462c78dd3175e374451e4dd39b8228fa6e1cdc30b1e374c6e08a3c9ba7371c6e94dd18b86171c59d86250b6618342d886b90d7a05a405784a30a36028c01e8dd11b8228826ebcbfb0e9536d66da814a832b171c0ca87fb02960ca444e88dc9bab1d841574dd38ffa291a6e8c7fb065a22746e288b31b9f1c6c6e6c761135d372e3fe8a329b9322944724dc78b2237026e2c03d0a9a131c006892a9b871ff453b4dc1864e1fea6dfc6351b7b12e42d84dbb913a24c26dcca3f1b6f28f432d8a3a9b6b044455a4db38d7a)) (q (ReplayFast.packedGroup 6 0x289443e8a2f198e19a43358431107e3bf445d8da315ae240429483030f89225619383dd112936e630385eb1cb236e4421807d153e3a14533887d1c9901f606b836d0cd219ac1938e5d00fa39bc1a34db986da38ec3358669086239744c789c901ae17ac1b683271cce37c41a382051b71397606b85eb06da0c9c7128b29068e08147588039006e0472129c2a104a628cc741884508563886512887d1bb5094e1508253108a10ac2128e211b862114215859f1c572a7c533887d1c55167e422842b086210cc1b78e251b5e2ca459386bd0d7227344d881cd10fa238c4e2857515ad094e32c82a11cc6167c4218e5904a5167e32c8e630b3e3966051809f0d85094e332865904a636bc679ce591435094e334866b0c0e0c9c1298a1b12ce268473388dd07a63972129c6650cd219ac1938e6107a60d9c23383b705ea181c733814d11be22d4679803b136a094c6208ed89cc3199430383f914ea25ec4da88dd86de39ac46e459f9cc2167a710c5e914ce388450d4e618cca36bc50d83f914e936be1b78e3a8b3f19942cf805700ba36bc53a8aa7136a0dbc7684daf8cb2389473a459f885610c433286690cd636bc53b8a75154e25ec4da8a5d10fa22ec2cf8a729b5f19646d785dd1cc136be6d7802b004e16e26d7c42b086219a43358ec706ca39a41c289a11b5e22ec2cfcda311c2167a734c83f085619a433586591cd2299a763c4251d8e37cc4d04ec7885610c4334866b0cb222ec47081cd0d86368c72b8daf943a283c43e8a1885430a847638daf14910bde3c982f69dfb10cc2188ab49df71dcc4d74ef9908a10c4219881f10361ae445e83e10a4a2b6277bc3b507720cbc0a64ef587c23bce3b2881c9d1737cc4e34daf9d1628f42c88a3f0cbe18dc4228daf103d3bbe1f0881e9ddb072c2344e8b947e3bb45228e8b1dde2112778c9df002a006400b89529ddf3bb45228a3f0cca28ec31b8b6914720e1c6088a430bee3afa745c42b14720e1c2188433084a18dc4ee89a912de207c40d83d107c20f8c24981b91d1617ac3b88ad7156a19a435e4e8b885628e431b89df14163a2c51d86650bbe1af2776ca3f0c6e27744d4896f0bd2207c40d88bd07c20f8c7778843108a19ac3ce8eec9ddf27744d4896f086610c4776cab50ec62b5a775c627194d3ba60cf866315693b9e38d86ec9dcb04440a64ee3802e2522770c01712b13b7e2bc86c08177172c2e180bb01dd3b766f98a26815f02bc2cd85c69db71e6c45d4001804e0094000811c9db32d5c4e04ed781fa04f2768c42b086210cc7684ed5807a00e44e485e50b953b4e1028acc816f166c05b85c69da337c456b8ab50cd2238c55a8b91039a1b02767ce53151d3b360c886bc9d970c9c1ef881d076a1d144214ec981b20d2272fc5dd154a17a42f58e5e9d8f3b0c1504ec5844a2ea2761c3df185d3b0639988149d7f1ce440a4b818cee2e0275ec5550b853aee33b8b589d730dbc19383df194e0d1475bc5a70ff5394e31b8ca69c430e147104db9896622f63348e52896722ec2598ab4854336e445e8a49148e0a843fe8a449d0f035409042a193ba26a44b78a3f144217a47438727108621145ba85570cb219ac51d82a1147236c475b8207041a033c17a846d1cae072c50540cf8bd222ec55a8e271d2e16cc2d884b9096e22bc06788989d6f27744d4896f1ce62ad472b8a0b039611a41eb83d51cda033470f8ea48543288474382a1040e0834422866b1086155c4ee89a912de3a84505879d1d613abe3978b9e9d432dd451d884507f3196472b42a188b628847438b751476211432c860705420de472b8a0a85431c9c5ba8a3b108a19ac32c88430aae27744d4896f1ce60fe472b8a0b0e4e39cc33585570bd239ec1508eae87f3387c45d8ab5122a3a9419780b1019e0fe41db4e878bd227744d4896f084a10cc218842b14723a1c5058eb506f23a84103820d1d613ad63348eb38f362102758c5e911762ad47138eab1d2e16ca755c0d5019a12ce45784b311313aa64878ab49d4310ac51c8727086210cc21285e913ba26a44b786071d423a1c5058ea91aaa21043c08eab1d5e2d643c885551482290c2e1872f173e28ea757cab51d4a3ab619787fa9d57163c37682a10b4a394a6aac431086617a44ee89a912de19643348665107e2ad44538a3b12560a842d98ea50d620cbc08d8d5501ce2efc52042a1917e234c55a81110ff2165437580f10236071c736814d05420eea754c7270bd227744d4896f019a387c7528ab50cd22e4c5ac88410212045c52087810b8e096c51d82251d4f134c3894ea58ff61bb4196889a9d0f0e14743835c9d431c9c2158a39086210cc21285e913ba26a44b783d107463a845058e7b1d461fec37586ed055a169435e86b902d62e447364ea39c3e1fea1fccea307f139ee39385e90cd2199445d8ab5117e24544698ea307f2389c0b5816f1cf616ca751c2ad0dd53a861c2849105e6096411283611d0f039c07e8e77147522f66dc88bd1d0e2a3274fc5270b693a1e5478a2b1d0e3a764db8a609d0f1ff4107832715160dbc71683d1068e035c50a8e87108a19645d68a6f1b1e0e144f9898501fa176c1ae835f097e11041128e7d19fa2a1a74dc78515113a1e5458727084a0e1424882f304b208941b080fd175a29ba45ecdb9117a28cc5518e8716aa287274cce271812) (ReplayFast.packedGroup 6 0x2ec1de8e7b0cb2199451d8883147210ac2fb88430ba6134c7854e7b910635567038a38877b02ec1de88171d9e292451f82a1111e290c6aa86590cca39ec51d4eb18f26210a750c63d1d170f8c40f4e7b8bee174c2ea84d3099e132c520878b108610941c3810302023bc42cf89529aab3b3c5218bb114912fb61f08b158ede207205dc3bd102e3b3c5248a3f0542223444480bb162a19643328a3b10862fb47854b15908a02ee5228a3f086610c405d86590cd2199441f8a3b162a282c5108d5513ba26a44b78bed14823c5431b8eef1d612fb64ef872f17d935564ef8a210e2a1c845208bed89a62fb462785db0202254a05dca211cf621042128a4513ba26a44b78a3f01760d941bc8a0b1d16355205dc431086610943dd845b148a27744d48a3f1e32282c1c28ea10f3e22ec45f88a91202234c02380bb04ba096c15183068177282c11286f506c203f44e380bb14753a8621884330f76116c4ee89a912de1e6c45d88bf1152240459a80471bda0c1c02c805d1d413c664b789dd135217bc6898ef90c761e6c750cef51bbd39ee62c8a21148a1c84520871513ba26a44b78a3f173e271c6aacd130c6e3be21dececf148e1ff41de4d0786e6072c2364b15884a37d21dececf148a28fc52385e91442292415083bd06ca36c41bc887d1416290c6838a0b13ba26a44228841084a10cc218878b0f2222fc6f988d31476319405d80ef00122c521dececf147e291c52482a1077a282c750842b147221f45218bb11a0f19643328e5714750ef67678a45147e29244ee89a912de28841508d55147210ac68381cb1dda21145a6846d07ae0f5433582f51d622ad4003832d0222053414383bc9aab291c510845b10fa290c3948bb10f0a38cc4218f130cd227744d48efd0862197c335896f1d622b5c10380d51cf6355278bc2071d613c5611386f89e270bf43adc75b0f813c464218f0b8f2a2902776c42b1dd93b3e03e8ecf00fa2a8c3fe8f0a999308946644f0f915a22ca786c42708522ada785c07d146a388c5504e9d8aea14a43df4e5d839205c435e4d0f896230b203ec2a100fa39745158d0f11063a72687ce5d1512343c6634f07864e3c0a687c2a100fa39746878a89151a28ac5d88f051e0e2852784c5770f893c1e32c83df13e2260c4de8ca7103a18fc320876f1bbe3a3433b8a6e9e0b0db44dd4d0f94560e8443c887514c20f4c1b38d0e9cbb394c72e4f0386da2ff2780c5990b853bfe17e876f0f813b661ef80549b47028c6d14ed587be329c6b1881d0c761dcc4574ed18ee23b1e3b98ad69d1f04f409f817f03c9397603e8dcb00fa0a843fe8e5d1d1d39a62c785c29cbb39745aa8e6914393a263998b9e9cdf10ac7374e839d2e248c2624c9781fa17ec64b4e818856331a73ac5f7157939be1e98de29cd7156c2c64e698cb219947468a7696bf01bc5af4e5d910638865d88a9a9b4b369430c407d80fa38847298a8a9c4301f47108eb9145538ae3ca8a2c9c43394c03e4e0d89b225626e4c6291c19073635e86b9031e07342ba8dc89c1b05143074de58c1e14743084daf8f2a2a520ccc79b033136960d7861e99e7073445a88e496531b0429186bc964f090c389494781ce04722cfc23d06b5094e3c28a7e8333083c3938e2e80fb0a8403e8a8d15160664422842b14c221f46f2419994560dbc1938e510542383450a865914560dbc4f889bd0c0e167c6d78e2504a6251c4218b4d02260f4c530887d1d35044e1938345076e0ed406881990225251e32c8a2b13e2260c4de842b14c221f4544872911ba19dc72b8a6e91bb3bf4734852315ad167e2ee8dff154d094e51589f1130626f4193825314c221f45448cc70c0e28544f889bd084a0e1425986771be629ba259c431086622d44a38bad0cf5094e7338e251b5e0c9c21583d311e6210c5a683b5076e081416a8199096501f6150825300fa21142158cf30b3e384c5948a808d5b0f741a2459f908a167c31286390c6a25fc4dc89ed15020dbc2f48ed08b3f21142158e2b0bd2370c2cf407d8cbe19ac334897f137227b45148a83150217a403e8e251b5e2374218842b1dfa22d452f8e2711ca21f40e68a7f1b461b0a129c2a104a61ab4422842b164e33ce7108a32964f2c9c422842b1c562ca62f58845086210cc4208dc30f363972593c845085618e47158845085610c4219842506de17a47128b291b862c9c76a8da48d5b188c19386590cd619a435689d912d62694518861d02863a04504837101ae0d141ed8e271dfa210c1de83b7053e0b547138ab48d5b1ab46794e69907e3bf43df8db98a562b5a356c36d0d5a1ac406b8db9013a04826dcc36d0cd219ac303807d153e263c4e48e6910863a14533887d15321e4c6dc8ab49cd301f44e4898f06da19a477e8db99be2389a679c6650cb233cc6dc89d51cc3395c4f44db98cca19a432c860706de38945948e271b7223744d08e57136936e6212842b1dfa36964d889a11bea26d203ec6690cd63974218807c91bb0dbc5948e8911b9094e19382a104a636e44228433086210ac6d28a3313b225ac4d28a31144a0dc42f480d710fa28bc71d83450d720f6c6d14da586da211421584310866398454f8a6710fa37c42f581071b49398e10283469cc317ac72c88bd1cb936e61938db9146627644b589a514620dc42f480d70b7238ec1a283d307b6)))) (q (q (ReplayFast.packedGroup 6 0x3f660098011001e188c32389331faf16442d94fd58bc2315a7e9c46d02d6119a7e8c86510a93f3e290852318b93f367e5846902da05a462b4fcb82e605bc62b4fc98f8e11843614fc78f2219a44204fc5826e25a27e1c68310b13f063d780989f7f0f7c40e4fbd846e11041b04fbb84220f941a14fb992c6256c011863f0c82169437486ed0ee6081c6194fb78b4a1fea7dac3470dce16e27d9c1c70d853ec62228b629f5f25b47d6c73d1f3f00b40188f9e9f57162c27e4fa989a6262263ac72718e93e9e3468ae89f4b1a3c04c4fa38cb2319a7d0c1b9026d3e7e18d827c9f3b319c4be4f9b8f561ea404c4f998e7e3e527cbce0f11ce084a7cac069005a00c413c827d05be0c827c9c30104b13e463c587c09f1f00bc0168ed69f133e240104f8d8e6626227c5c63f15993e267a4894e9cd700cc016806b09f239ac27e4f878bbe303a7c2c45701313e0e04a87b49f0310fc43688589eff0b6c56c4f7d8ece00827bdce67042208247bcc0d91eef12e425b8acc8d9b00bc01681d301f204da0f4c1e903c21b340d388589eeb06a40f24f738ee60fac4124f7184221baa7b7c06f00da1dfa7b6c73909f93dae26084c3156d3da62c785e311b93d9e32c85c29ecb162c27d4f63895213727b0c3c9056a0f3a7afc2d103e60a227aec3010e521f1a7adc3ed038a11ba7acc81d10360fb41f585231e313d5e0d481e09eab113c1e34f5393e6005c00a89809ea3187431081890a6201ca565c209159533265d48cc910853bce1f78ef29e9f0ca43fd4f498e2e1e2c7a486f69e9b0e041ad4f4b807a3d2a7a4c78b1082154c01e88431e92067c38b87671e4e1efc45d88a7126e24ac3748553093a148426286650aed3d2e56b8f389e930b5c5d44f418d361eb442f4f3d90e6359279cc5531e47067c55a4f0584760e2c13c4eb98196388e19583448837388c05d841b1d723c147914f1f802e0064020441b854202ec1d08e23102e3c7c20d888707be10947a08f3d1e713d1e0ef81409e8b19cc5ac4f1f9c460f7c2158425054202ec7828f4314ce221c78f4f419e0a388a79ccf4314353c7e78f8a1a97af160c5eb4e23854202ec79c8e229e0717f44408f029e731ff4440842b14d217f4781c3871d7d388e15080bb1e82388c1e883271e723c0c7914f4386de38b279fc6731081388e79f8e23153d3cfe2158425064e21ec7118f3f14cd3d06215842505420c9c05d8e23132227fc54f8a6710f63d041e88b410c9e162437081df1e06286a7a0c87b1e7f3c7c50d836d1ca13cf60ef8385092e0aec21081891e77162c3704f3986de0f447164f358cb23cd279bc5910c1d3cd62c586d69e670c643f942a1854239bc1ef8055145d3b2e06b811a9cdf0a8405d8e6f1db23b2c212842b14ca0e1c442835b13760db450c81df092e3cae24982df05760c7a737c2a11db239ba791c5ff143539be75c8a989c13190431f8dde9b9718c43198dde932b077c1c28e0885430a844ca8dca9be30be42334ddb86d22ff24cac2a10176376c7378659064e1ff454d85fd041e265453b85d31be23c8c50e4df1910a077c1cd86df09c620524cac8850bfa083c5018993132a28044e686590cf219dc3378a831be20db450e81df0db61924322807305323ccc76487251e5537c63928993140227346f88f33956a3bf47584f318e4a3c72462c8c50cf539be3fe8a9b1cde29a2705cc411521376e1508bb117e31ff454d42a1854228bc5f88e8114492fc61508a33017621fc19383a11bb619645d78a270be22fc47054f2f926e15da796c68b0d0e38d26f8cdf11c763cae74f8ad69e5300dc01d820f04b53c9e05180a10f8d3c962188eb09e43083c70a4f1f83be0e142494e258c8e1b72362cf1f014e02ac36286e08967077c2fa8c84854302ec15084b31c432ec47038a6485430a8419380bb0742388432c8e251e422a7c7928a750be22fc457f8a809e4b19643378a810c8e083c79385ff1e493c9e10786db03be3c9650d8f2386da3222790c36f064e1ca478dc20f1d473a8c1a34bf197e2191c78d861d03ae05740628b8c9e3f029c05586de9e3b083c65d4ea5807a00e42e44e2595320dbc4c589c508b60c9c712820f0e4e0d1c06b8e1f01a23a944558903008e097c12d82cb060d388615080bb1762388278dc6470cfe1b6a78cc5771ddf017c49e4ec9864e0f747644ad3864e37c471d834715a622ba74fc4b90ed238a273dc7550dd1388654c8a9b108a26344fd84251c4228640ef85ff070a124c2098b411a1216143704e2190820dbc44a8df113f2262c4e283270f363bf46ef80d70bda0d1c1028e971d3e16ca2cec62b0b61074647281d0854302ec150859d09652d561b7836714cd12ce7108b55198e19642158a0f0bfe12cc6ff8a5c896710ac4d889e5096539261e98df69c432a641b78a6507a638b22cec87f153e2a6c2ce8cc691bb035c2da459d8cb2167450e85ff11ba37fc53b48dd94022734259c6ab0cde19dc19384b28b3b20fc21884331c4a1ca41b789931402273419386ab112a388454a8e4911ba229c4a58e7b0b3a19ea73dc5e7181d39265c885530f8e1bf41248c889c430dbc44a883f1c4a1ca44c98a01139a196472488dd1bbe38842f38e7b0f7e14a462e4e7b8a423172724c6590cee388653b83bd8be22af2150c8450856392443f8e2081770a847678a49147e) (q (ReplayFast.packedGroup 6 0x12e425b909306560ca4568889d1b660d2c1f283e7116536ce25b84b9041e258c4ad802301ae40746d982a704bd424e107896312b6008c1a38def01ae36ca83fc0130022003c38a907f1e3a252283fc7bb08d6004c008800f0e2a41fc4a79093212f34f41ad50938026003c00887bb20fe253c4bc8069005e00b40188425064209cc1128359175226642278975064e0f4c5fe846912d206e46a6507f80d200b4018907ea11b004c008800f20be42344c28011001e004c3ff895312f2424c440909595820082849c46b211a261484989990bfa400440a50938022003c00987ff12a621ac2db89750bfa20544dd873f12d916de227885706b6216417685b6a1232c0442c508d8022003c009908d20bd423e17c8da2a11b004400780130ffe254c82089789237039c48d508b885e2b62844c44f127d421e4318858a107165c32d85c6a0c3019c09581e5034e0d727ffc0130022003c43c886d133a3d244cc4ff58bf63e3a7d7c43912ea2614008800f0026254c7fa8ece88d70044007801306ca11ac4c887ff12a63ffc4cc8faf133e1114436835d20c225441b6896d210606cc42c506186ca0044009800f1f5e267c222835b10da1b3484188571f8300447e09060a10b1b34222835d10da01a440a812b10ae125c7cd8fe2a1070d940088013001e3ebc4cf844506b621b411b885910ae41f62b580989f5f0044007801306ca1ffc4a9836706d225b44b4873f1f5e354a83cc63718b93ffe008800f00260d9423589910ffe254c033802f005a00c47ff907912f20d9c1b4896d12d21cfc13c8359026e04f40d3860103c941e67ff8011001e004c23589910ffe254c21c89750ffa3b0c4ce4fff8022003c009846b13221ffc4a98fff12920d9c1b6899f12d23e3482f4fff88d626441b280130022003c68e873f129e3ffc0108f4920bf1ff44ce4fff8022003c00983650ffe254c7cf89790ffa2bcc4ce4faf90d2417a782c02d00621cd4782446b86ca00bc0098011001e00c483e846b130a3ffc4b48faf06ca00440078013006200bc1a8895306de25b44b1895b00463fd468e9083129e1fe41958329066a0cdc38c86eb0dda16cc29584b70c6e18e444e899d116640143b580209feb004c008800f084a11144cc8b751086268c07e835f04761e544a74faf9ffe25a41b280130022003c83c895306de25b47d7899d080225d41939083005a00c42398ff506b209ca841c35d01fa2eb44be507987a2004c008800f10023e844ce4fff86ca00bc0098011001e00c41b8897110020d444ce8faf87a23e8631b881e88d70d940098011001e41e44c68fff129e11ac4cf8ffd12a20de47d7446b8e3226341b2802f00620dac1ba837712e225b44b4835107a21cf4019802d006209f413c82f30622089437d84bf08d60d7407c80990b0613da235c02f005a10941ac8fa108d53ffe1b2802d00623ffc4bc837512da1cc411d82789fff0d947ff8441088602643d2908312da1cc47cf50838882110c04c8365005e00c41b7837912e225a4841835106b23fd27ffc365002600440078d1d12920de47ff508386be1c4c07384bf09b625f4840c58f0b9141fe11d8d1d064209ca83cc365005e004c008800f006241e483ec97906d641ee4b8880106a230dc4ce507986ca00bc0098011001e00c47fe895106e225c440083511a96267283bcffd130941d60c88193108941ce2b2851286430b84190507190be1f4c42c506f870a41b607e8ba6971b03f42fa8b8ca0d71d4c55f4fb190e23ec27c2c4551f0941a61b183850209419e0498104a0cb0bac1224ecb83963b2a831c12b020a17cc0f1506185da091282fc86d1f2941761c281df091d416e0738ba6a0b309141b1505786b60d8c07e839ea02b21c460f49cf8bba004c008800f12fa273c2f3901512d14156478822ca0a30b5c828505383ea07b41a150518596119a7d2c6c30a9215e2609c1b9182516de3468fa48233258c4ad80230df61be42aa8ab515ae12e477386e9040e14ac74b85b1023216da827c62d103d41362c8862d0b6537be1f28deea09711441e3504987ca0d0c823c2a308cd411606880bea0870f9c0e48468a08318dc5ff503f8aa61bda7e0c7ad1f8140f63168bfea0770fa4233503985220f32769c20b1da538e61f38e38a06f21bc42a4fab806600b439e8faaa06b258c4ad9033908a2d34462503191323ce2817c423079140b61f48bfca057046c0dc86daa0531d9c41250018026004400787390e663e227c6c39b0026004400786032002409c0108e6b1e923e32813c8831d7d40962fe8814a0471e1457c502189a21c4a80fcb910aed407645480d7008d406e2b087129c531dc471490198a4e206a80bc3ef162940561cb8f46a02700cc016858b0be213f2808c5790d85403e06b85ed00ce01ac7ec8652a01b197c422860f084a050c1e4500b81ae17b44b18023190616d40b9852720130fd4803c8a5122d401643e8bd2a00714ac378500187363d1a7ffc9691ffb17fc7a34ffb8c7e206a7a3c02f005a3d1a7fcc5511fef127c2844ff5805e00b423a8471026d3b363338ecc9fe7229448b83f29fe31a6430c4fef8c6e30427f6c04902393e0e0498f829fd717b44a84fe9887e3f9e20083c69fcb0fec1e34fe385c60c7a7f0c65910bd3f7e39b8b9a9c7f10a471f4f9d81ce03f47ce4fdd886635827edc37117f9) (ReplayFast.packedGroup 6 0x99e3ae899c80d736240098011001e0c1c4cc844506ba0d6c5bf8c9d12b2099c035885710b206cc7e0406b844a1114019802d00260044035800f10e221cc714894f048a33f404b84bf1f1138a67358985006600b403582431c52217c38387ad1f13163427b4e2981ce004c008800f0366173c714809884cf36241838999088a004c008800f16fe32741ae80e706b6099c43888730e822614121870310be06cc04c8f411c531a5c4be90831265099e6c4830713321114008826716fe32741ad8f89131a1cbc7144f89888a0d6c03487bb0ece1d04121831f1c5b34942484c9d802211141ad886d193a1ccc714c24505da215a64ec86d088a0d740079085102a17dc8484b7f8026003c0088d89060e26642228d1d129e3eb40108717212d0c1e1338d89002600440078307193a1cf439b8f888d9b3d24010430784ce36242358069002600440078949060e00843b38f4913121b344c887ff2002254c4dd893f08722e9c1ad8243063e3ea44428c0d13091b360098011001e2524183802104ce1d9c0178031103a0f441a88c7512a50c1e0098011001e25241338d8908b611ac3dd8b7f20021cbc4ac86cd12a626ec63a893f0ea610e41ad8225048a0c1c17682df130a221c2c587f28d9b099c01780310d992dfe3dd82671b12116c23580130022003c7168f8d12b22dfc49f84391c520d6c4a98225060e41da716c7bb04ce362422d846b002600440078b7f127e10e45d3835b01ce089471689590e4e38a44a9820f060e09644c282f32026221c08281d7092d38a6017803107f60d42183c72712c6008c1078e291de6358c12c88b7120e0c1c16782cd108538b681385fd0bee3f144c24b7f84ce11ac0178031137625c4366cc3706a1099e6c4846b00260044007899d1002254c7d7899904ce1b344a88b7f12ea0c9c64e8e511291327601680130022003c01882791f3e08ec1128c9d00412dfe0098011001e36243fe89591f5e2664366806908722e9c4b28401078e0d6c0d582e5044a2dfc6988493091e21f418f8021047632765d4894e84cf099c3fe899084cf36247d789990022003c009880108d61b3471689851fb2099c212843912ea02ec39e873700422ce44a7426780ce078c7d78013001e00444a8880112a60d6c1338c9d12e9099e0348401078e124c24782e510fa099c18f4c9d864e02ec5fe826719393f666c48faf1332110c1ae80e702063f127d7c445196a41ec0d9835c9c5b362443f846b0d9a004400780131002254c5bf844303ae0d6c249849707a2100413389751c5a25225bfc013001e00446c4880112a62dfc2f8897d020a163c5d38dc112e92dfe6c4887f0026003c00889511002254c2358b7f1f5e0d7407380d71fb240aa7d7c87f0022003c009880112a6110404c857f0dae191c8074b7f8cb22dfc019802d001e0d741ad81050ba21a1c27a80990d9e0b7c24b46cd9b121b3483d8ffd1f5d41ee2228cb510ce0d6c42b82ed20f93ebe4c28d89100226647d7835d01ce03f47e250638b2e42a27d4c067001e205424b81a520c53e764ad802306563e161948ad09b1325e40098011001e42344ac907b1b123e544a48f9d13323ea44be858f214a12fc2e4909f01ce26241ae84d11f0942960098011001e42ac0104fa980260044007802106021c8c019802d214a004c008800f097e133c2698f85129e0d6c1128cfc9f3b25e40098011001e42344ac907b1b1200847ca8949215612fc7ce89ab1f52268a855c3010e4600cc01690a589ee15bc84ec7550f913e762c780130022003c6c48021097e26ac2e4898901ce13441ae906121493b2e25f856f09ed36266c4897512f2004400780131f3a254c1e9832708d63b2c852835d06b626dc1a2896d01ae08dc84e8968a14b25d44bc8011001e004c7ce895307a641ec846895908d600b401884251e8625b413e82f308cd3e760348067005e00c41a88801083d3b2e83d80130022003c8468959006600b42c084f7097e133c268897d129e163c84f4d89a0f600cc017802d0026004400780311b120d444a98f9d1346404c4c28ecb20c2160426784f69d9725e42358ecb06b94186226844b01313e760098011001e42344ac858f20f63e7425f85c9213e039c4c4835d06be090c268844d01313e760098011001e25642dd8033005e00b427b84f90b1616043029061130a04dc07380f91f3a39dc04c865913321eac225885ea13f172467e80e712bd36261e8909f1b122664227886306ba215c42c81b31f353626008800f002620044a98d89211a256483d8033005a00c4852875318ea25b42c58279047613dc112894f214f12fc67e50a58022003c009880112a6362443d846b211a256483d8979214a429c1ae8425089a112c233809905e635e2853c0130022003c85589330c8e429a855c0e70b22404c4be90a98cde171a853c00f0c32196433f8f9d16014296009806b0a261594851c5830fd936262358979130a36240738ecb1f8b39dc4be4d89930a25e4033802f005a0d74212844d1b1207947e24ecb8026004400780e701fa3b2c4a850a18396046a84fc3d120ff004c008800f185e267283dc0130022003c017803120fe41ea84ec0f9013141fe235897920fe263484c873d12d9426e4b1895b004616d42dc87f91c1e14ac71c88aea1331c544b1895b00260044011800f041e1cbc4a78d8d1dce))) (q (q (ReplayFast.packedGroup 6 0x33f437c8db30e36258c4ad8023019a3dac17a82db04ba045c236424b840e08344b1895b004608a41258ab51176342c06a8eab0c562b5a085c013001e00445b6895112922dfc4bc806b08d6042c4c883811365378607485c88217004c008800f12923b9c25b84b90e362db44a8806712fa165c5bf897900d611ac4b1895b004620141cf8b21193a378437c8f5b021639cc62b8ab50c5e2b5a6f0c06712fa32742cb80130022003c4a4871b1642258c4ad80231bfa03346d9d04d1fb132760758c9c8217035412d82590216378464ec67118c92db60098011001e252438d8b7f12f201ac2358b6c8233004c008800f12921c6c5bf897900d611ac08c8b6d871a0dfc4ac895318ea083c6d9411980ce25f42c786070d56004c008800f12921c6c5bf897900d611ac4a88b6d070225645908d411cd61be43c0811901d63b1c64e82070dd6096c12c875302160bcc1808de118ae2634320858b0fe621ec4ce4ec78f021e843c78999131a1a0c81b411988d62dfc4bc80130022003c4a4871b00d62db41c089590d56181c4a88e6b1eb6019c4be86f90f0235042c78b2118ca19647638ed1038a04643d0878f133240dc4c64f5b85f6083412c4ed180ce25f40098011001e252438d8b7f12f211ac4b1895b0046046c08f80d5019a3784236825905b6081c7b54de192c6256c01182fb05ea09446f04ec78cb2004c008800f037e19e40cf899908d2217c7e290889cd73504033897d0b1e004c008800f12921c6c5908b7f12f211ac1148227193a319473581bf033e047c126846c9cd708a41138c9d0b1e1c6c4b1895b00462ad47b58911019a315c2da8d0b023612e412581c50c863b1c3754c9d92c6256c0118c9c9a83019c4be858f0026004400789490e362c844b1895b0046172467e86f701d603a46fe84b7094e1d0c3744d0b8b1e16d425b871b12c6256c011811d024203ac07481c51bfa096c12e820d05ea04625b6c46b16fe350204ccd0b12a501a610780130022003c3fe8b6d1339019e0098011001e019c03489990132261433f89490e3617c42e98b97897e311a4d9c9b312a50266034899900260044007894916fe25e4035846b01321e843cf8b9712a639ac4c8838d1a1539ae0098011001e2524034899901321e843cf8b9712a6083c38d8b7f12f211ac63a8db39dce25d429484b71b663e748494b9796fe25e4035896312b6004c0088023001e0e041bf880112b225444ce81cb0c6e31ac361881b1ee6207c335852507da2b6204cc06913320264281c65910810266281806b013241841aa84cf0bb5026603489990026004400789490e362dfc4bc86f308d6258c4ad80230132025c122836301ce03f44a88d41039620044ce86f90dee210c420811f04523ce41268b971eb63b4204cc6f31cd601a44cc80130022003c4a4871b16fe25e4235896312b6008c04c82c71cae25446a081cb1002267437c86f7108621041128f3906c62e5c07387730ee2047c56b824d1eb53506008800f0026254c4a489791a1725444d9c0d712eb083c6c68ee706960d1c15683e71f3d01a6033850300260044007894916fe25e4379846b00d2113c3498e6b10b2217c3c08f9b1f8200841b180fd12a225d44c289b307a2342c7aa497596fe25e40098011001e21944ce87671a35140e03386070b76004c008800f12921c6c5bf89790de601ac23589751f8a35044b8837f12a2403c4cc8693136626142f88502a01f3f142158cbd1dda11a43d081bf20693ff62f889849367004c008800f1292072c4d98469060210944c68e6b1f36217a6a0c97516fe26dc4bc45038ba6175425f83551a821bda033cb7f12f2019c4ba85031f8b0f4c80789708a07004c008800f1292019c4ba8ffd16fe25e44db89710a061dcc7ec45038026004400789491266019c7e289751ffa2dfc4bc86f300d611ac4b1895b006600b4011838106fe25644a88ee7040e16442da85b101aa0334295862515ae22bc4c28ad10be2140c25f84f509f2162c3a0450392c6256c67e84a7045209242818ab50852119a7e2c97516fe25e44db89711f8a0cb457f4fc592ea2dfc4bc806b00260044007837f1f8a25427fecb7f12f236344b88ffd201f004c008800f07b23f627fec0130022003c40e8fd9900226727e2c96312b6008c2c884b9096e1fec197889d116618bc0a28faf838a03540ba4fad8f2a32f2033c00f0026004449989490e362dfc0348067084a113c830844b1332150c18e8fad12a6083c37587530022003c009895312922dfc4bc846b1672263442288430cbe1e044c2858321321fc27d6cb7f12f2258c4ad80130022008c0078801133a211442186750f422ad445d8b970ee61dc44578fa987da3e26319881e972f1c6c5bf897912c6008c40e89af0dd2206c1f6852715ad019e007801300221bcc0338e6b02be3ea47c48971100226745cb881c9f53003c03386f31cd6057c00980111f523e244a94fa9801e004c008880104cd3e260098011001e2524035846b0666083c7c4838d12a2035c5cb834a9f3f258c01185291f1b12dc7ce88ae9f132dfc379801120ae091417283ce9cd70044049810320b138a633a884496ff116c0098011001e01ac1c3895906f6254c1c2895107062524107846b18ea2dfc3ae80d7068e0d2c3fc8327201536260818362993b03ac0748f6a96ff0ab4183c0d70695) (ReplayFast.packedGroup 6 0x9842474fab86361fba7cfc407078d3e763aa87489f370d7c832835c9f3300740704f95880610140394eb1859a3ac27c7c81b103e1db41f188ae9f1b013427b4f7b8a7e06240394f5182ee057a7a3c7a50d0e15b26dac32d0ff534fe32f85e91a7616c425c8f37108a22f435c819705b634fa0b3c6110c1a065c0b38db49e7b1cc4796c2390e15243621a890d115d3c8e22488589e3f219c782c7af1e03111c42b4ed7903e1ac42344ed190862d3483a82cf15693b1e2c588870dc11bc601580290de13a663858e990e113aae26680449d33133412080449cfb177c63b495193ae005c00c801512a131de0e486390d79300e63b8c029ce30bfc56c4e6b893a3c0272ac3d108dd003e0078f509c6b003c7964e1f801e3c7a6f0c00f1ca936ce0078e349b2f003c73e408f801e023a5c1c00f17050236007808c8083003c0204091801e0242021c00f008535060078d96808b003c02249bf801e26fa684c00f1a112fbe0078bee9713003c5c44b41801e2d0256dc00f15b501ce00780729a53035c0e5806b0232048474c88ab0091348e25f858f0bc202ac05285b5182712c423e84f496db06240be83ca95973dec62b49cf8e6e1c3a4ccc17b02b9264629b84f6931b19bc42049898306078a4c2c5491e4525f61b2836092f319e4217884892eb199435c482587d220924b4c4b9096e2b2a4b1c5b70af6258c4b449718b161cbc27b496d8b92154c2e3457b8dd626bc2bd49699bfa2ad412c82a715ad258e1148e730df1256e07585c70326046a4a9c5c71826046a2dbc20d0af7081c566446b8b1e16d4107806b096e0d1c1a5832b1f961bac44e82ad1165099e1c184391a39092e007804300820c9c678893e80d70824194834680d31114019c38306c100be2fe9026805b040c1ae40238716004e39d88148023111479e400f802600440078023006625c4016838106fe3fac4ac402d806625c401185dd005e00b40098011001e1ffc4ac85ed0bc225a476b89a28067008c2ee803306ca01a44c8824b12d201ac4c28f4712f20d9c4b68fab1f31092e12585e312f9092e034899106ca17740098011001e3fd44a8806b06da0da44c2896d1a46267a034c3650bba00bc01680130022003c1b5836f06e2267c4b689691dae273a019c0230bba00cc017802d00260044007806912b217b42f485e112d226144d180fd0272092c4c484d30bb21b3c27a424b80260044007806912b2008c2f689690bba17844d18f8f07122524107802d0bd22614259897912ea16b47734069804617740098011001e01ac4c2806912da3c141c5894f1f561cfc0108f951ffe2052035c0130022003c2f585df12d2268c1c68ff480d3008c2ee80130022003c03487fd133a01ac40a9001133226ec2db893e80d7004c008800f110a220484a897880d3004c008800f071a0e1c4a8897901ae01a2011c0130022003c235806b004625a41c6837f07120e144ac8953129225e4107872718ea1d84376824b1c3e03647cf87fa80cf152c2bb402396da008a018c86310ad008e69480130022003c035803112e20e044ac837d12921c9c1bd897900ce26244b1895b006600b4011899d20fe0fb41338d410c6e3ee431f898515ae22bc6a78939096e15ec3758ce9040e2634568872f0b16404c27b897d097e37826a0c267001e0044009881b133915ee4b180230af63d642a58d1a84cf003c008801304cd34a60098011001e01ac018897106f625e45b6899d1a171dcc5bfc3eb10392db6018880112e126ce4328856926706ac08247e58cde2ec23eac7cf0db91c463988b9a806301ac23580130022003c06b8031133e0e1c1c1895912921c9c107834706961fe419386eb0b660ab440c900a8063035c235811900ce262406b803108b601ac1998107048e0e7c3ea87110b691f560098011001e163c3ea89a28e23035c2358031041e116c0358333020e091c1cf84b9096e1c441a347d58e6600cc01684d30bee13e2388c96300260044011800f0ff23e742d988af0c82417a125c96300460d1c1a587f907ce16d425c8f8c8063019c4c4806b08d6004c008800f12da0e2c4ac896d01ae258c019802d00260044011800f0faa0d1c71c8209006212e425b8ad7049622ac39b89a30092134c09084f903963ff2018c23b006600b40098011001e00c42da909b0b1e1ba44d187150e46134c13b84f7131a1f6c388406780d611ac0098011001e2dfc4bc8067048e0e241be895112a6035c08c87d5068e003c009801100d6019c1be895316fe25e41c5895907122544235824701ae04643ea8e39205a1c644b1895b0046082473887e521361ba23f2c963004612e456b88a511562504024812103962bfc32147d581ae258c01187f90b6a12e425b8f9d115222bc02481c50241092e4b1895b004622bc56b8ad1115603a47f6411987ca08441a541178b2e042e32d85c28133039c1b1406780ce25f40098011001e2dfc4bc8033005a042c4c2858f01322db44a886050396045c2e18d290d81045e009800f0022019c4be809912b22db44a8810b0c0a26143798033005a196433289991a8212fc27a84f90e821f943ea88548133004c008800f12922dfc4bc806b08d60e041c680988217004c008800f023224cc033897d0b2e004c008800f12921c6c5bf897900d611ac5b689510216083c1038971070225645908c9d0496)) (q (ReplayFast.packedGroup 6 0x72c1bb811b125e0d6c66f83c704fe1d4266fc089010e022c1a680d71de124be11286f913ee090449784d919bd1bf62ed8363097e12b411286fd125e34644fb5001827227cc044808701161ff43ff8a0320823bc273bc5df1ced3dfe3138c0a9ce31dac4574e098f0a346a629c0a9014a09f40fd827a980f301c6294cb382da11a2319c6330c622b5a63ec99b0136233a33ec01b02b904e633e85ff0271303e42286c58336171a09cc13913ce303c503867d014a1b1444289ff109212cc4f541398cfa17fc09c483187da0f16320881e8273303c5038e0913fe20c422d867d0156029c052808900c6018442489eb17ca1b6432c8c7d108a109421580fd06fe278c09c84231aa2038c65983c498fb21244f580a7014a050463e813e9c1319f430087ff071a331605380a500c2050409f80c101c5303e33e8831140602ac0538c0f0c4640ac661c5ff0db1326e4cd809b12c2318e17c8e70981f41fc33e8c630b1e21ac4ff8c9b0962303c2ff867c98c727ac2fa8c629937317483f886b13fe17742f08c638156029c4f58be50d121b62607c0a7014a17846318c570b92032407381388cfb20c4501867d1936281c60786590156029c36e862310b211146614c0f9936281c33e8f7f0b1e275c2f18831140602ac05385c701ce331436e8623181e277c42c8bb51985331664d8a0713ae3dfc2f1883114060224043808b0d0640ac4f78c0f1e6e413c4ef814307a22ed45cc9036993719f47bf858f13ae178c4188a03133602ac05480a70136258464d89fb0e021b7432c884510821e0416d87f30fea1d4c38a872f0e7a27dc4ed87fb17021bac77d8d8d103642642e382071c12021407488b8993f10946654c9b9efe19f42c789d70bc602ac0538b81198a277c64d89e7193e42644cd809b108a21042e385c3085610b43c580e9117e021449284c7001622e43fd4cc593ae3dfc2f1858f1062280c84c8b810cfa266c05580a70136258460790170c46190431f8ad70dba2ad432c87931081326e33e80ab014e326c64fc6590e021b7264dc0a9014e2114212837b092d31b607385be983307fc1e7467d8cfa27fc44289e7010e02240458831140630647788abf1062280c4408c9e983319f46364b158eae317a33ec9d70cfa0ddc60c89e68cfb3dfc4188a0313ae178c800863f0c82163c04d89611832279c33e896d1702039c503886f13f6251456b88ab162a01544b680e71d7a0fa440c89df0f8a424c2a485c2962b0c044ed804900aa117423285e3024211a406b83d913be278c1be844f06b919f67bf88311406275c2f18c1913ce4004316863f0c82163c04d8961203e21bc4fd894515ae22ac33e80eb037e171c08f819f198a01224a2c3eb162919f60438089011627bc341883d1062280c355899b013624e44a28ab50aee19f417c85c3097e326c7ae87c713b61c5438e8aad13ed326e3c082db10be119c2278c9aa03f3dfc4eb85e31832279c2c7899b0136281c84c901f2122387455a501f9062280c60c89e7200218fc320809b12c2342c56b4c199062280c800863f0c823dfc2c789d70bc61aac4cd809b12c2221c43989fb140e2e0460c90970f26426455a88bb15ae24dc3b7901f103a0a943e4509981d619e42e350979062280c35588410cf2425c3b7881d054a1f0284bc99b0136258402f8ad7127a2ad480f8eb10f8d42561c18d1c983302a405287150e3a1ca460c50938986151c4fb8f5d173a276a75ec5571d7942464cd809b085a10bc55a50019062302c5014ba5885a2e927bfc0ab014e27ac5f28f7f13fe17cc80086d910d6220432c8a0713f6323465089f69eff275c2f68be513d620c4501899b0156029c04d8089010e258404585f10db21964344867f140e27bc31685910b6603542d8904f10363cdc3068841108a146c7bf494b80be252a7bfc2ad032e15447bf508d87b22072844c3eb08cd31e62a485570f7d20c60538831015641fc432887b18f2196423e86d8a10b0c04237507f88fa1b1263ccc79140d20c63238830a0fb1ca462f4c819736276a63ccbb113f52ff663c837719012c961b88bfd01ae2c9283dc2a708cd09a61b1826906b941de25f8c94a0c3056c1e6505f8eba1baa82bc8cb01b540de4f38b6913c53bbe7778578a06b24e42bc502b8112021c04586370c5a27cc34189eea02718b46084feb8cb2196c7f5500f8c5a206a805c15b0c3d40062f986c49fff10e41e34ffd8bc24202731c3291cc50cc645083309d9b1d4c3f8484990923ff44fb872f13f61c047668bb09ffb02ac05280651fdb13ec27e84a909793b3605580a70cb2199436c89f2909317847f688490c4604344f98ecd14053fb642489f30cca21244f985e50b7620f404580871fd9212642486c49fdb1a9c7f64ff580be2b5c49e8ab520ea3b7a7f6c089010e022c2c785c318c612c420e85b10c4a3fae30c89ee9d9b19944cd809b12c2344c40d8c431d762dd43b987710f423b3456c48498e3220144248a0318d202ac05386d91fb319645c24fc589f63d8c27e48499f8a279c05580a510f627ec5d489ab097e318c25884fb0dda07b44244fc590fe221c5018f4913f52126379899b0156029c04d810d10f61b644fd87410cb21e2c5d489ab048e21244bc84c3085a3f0604288f504593ee621c8fb902f22b0a7dcc06d08720dec1a8835b078e0f240ff8177043a) (ReplayFast.packedGroup 6 0x6562cb8194839b370c0e6441b848e106a592c5ed1649300641e8e6e8b6f00a42db4969805225a25fec03d1ed50a8619982a097f300a470d407d907a01f25f1c03b1bf92f6604f8cf297ab261c7004b9586d240b2585c5e319392c261b38dee95bb1c9474f49af8e3626ba503c4a31b89280e38d8efa93ff1e9c79e4985814626124fdc03d1e7127de1c18fbc93e7018400b80150032253a4f5c56713d526ee1b389ba93d71ccc384499f80c2005c00a8019133d279e5ec89e29267031449949e380c2005400c8017137d277e0d9836293b701845ca49d7802e36ca44bcaa31cee29da380c637181111f61bd844506b50fde31b8cfe860f070c6144141889e0d6a09cc0fd06fe0d7a086c01d02b9029656b8984811719a45ac408985520a9412c406194061ff418389d700c2323423e8cc4810f1794841406583fa0872030c0a500c2281c0328a0310c627ec18389d70112021c045837f07123bc478e89da8157401c1fb40a7961a13d2052c9ff00c23094503406593fe018450380650e2a1c8c60189de80cb280c4ff8801014a276c0458089010e3bc40328f1d13f5029618389d70712200405380a4815308cc1ad40a781920c1c4eb8cc50bf204944f5835f044a08ec4fb8d2319f902960458089010e2004778813913e60c1c4eb80a7014a35340a080e70bba17e44f5858f12da319432c866700c2281c44b813913e601944fd8c0110aa21644f38781084a1d5471987c12086326a032c061140e2c2c09c89f30bd21bcc08680ab01520294044808701160194400847d1de22b7425f870109961bdc25e878109fa1fcc39e875313c52b7605580a509f613d439e84b11932276a4efcbe313f50c16234846f059a0c122e5c43f10ad0c1e501810d13be27ec0308a071406218c2e589f70ffa27fc58487190156029418386e908fa12c427e873d13b6363465b430780c2281c4318089010e022c3a98c0510761cf440083d113b63bc410783069407280c09c8c2a93c736344ed49df8b9627dc38b80ab014a277c3aa8c130dd1277e2e589f70e2e41da380c9eb0b1e12fc09c89f30112021c04589eb09ba170c2568fea8b97277c4f1872f0b961c044ff45cb93c61c142e549e393be27fc0308a07020e02ac05289e30f4627ec23e8cd518592abe00f84bc93c704e405580a500ca1c245cf84cd0c0a12f427e49df81560294032873308fa3fb24cdc1ed0dd5258656e822c921b11145f945cb921a27fc603813913e60184503809b13f624344ff85ef12c2172c0738363084a113c22289e313ce3a140e5846d13be0c0459f89da92c30184503809b0e0327ec05580a508fa31ec61645cb8e0204e44f98089010e022c03284bf09a613344f585cb2106196462689ee921b0184503809b13f632a462d873313ce276c38583010e4a1e0469c46fd8e4632ea04dc7a317a9018660d808b0112021c6468ef100c2276c55789ff0136280c0e0c75d18e9026e37e89e7155e27fc0458089010e32347788139107a018476789e30802276c5fe8c7480c72b4431c88ae80c3022c0448087191a3bc409c89f30dfa279c4cd809b12c207041d08fdd121a2fe40308a031daa337c45d4061870602a40538061108a2104212878b092e21f44fd4061821a04e44f980a9014a0224043806300c2022c32c86650cbe27ac4f7861d02ba006c08082210baa176c273827c97f327dc37e89e701520294666490d827227cc05480a50cd22d6442089f70f222fe439889fa8383022c0448087191a3bc455789ff18fa275c09c89f30bde1bf404d896113c6321c5018d631de607040408083169a22f431d890c982f247421a41c1955e27fc0458089010e3234778813913e631f44eb85ef190e280c7798d630dfa279c4cd809b12c2334460b877100be2b5c49e8383087234744fb8cdf156a07043358ede99bf1e8442182d70df1334650186fd13ce1d9c60bc81d07a2305a643c6fd13ce100460bc0a9014e0e0c60b4c7d99a231f44f586fd13ce17e46434c7d811602240438c8d1de22abc4ff813913e61bf4332858f18ce2dd44208b81175a066c16d832718f9334655789ff0dfa279c09c89f3014e02942ee85e5190a27aa60dcaaf13fe1bf44f380a9014a306a646c1391002280c615c84913e52ff60868753107621f46154aaf827227cc3fe8a0310931d7460646fd90922abc4f58bfd0df932060828f9a98a73db47b184fa97fb323466848498dfa21246684b6b854e0ab4237492f8a56149436148498dfa1e7442489eb16d624bc422865915792f961528304925f21244f589ff16d62ff421786fd0f0224bc5f2813913e61bf43c0892f1336026c4b084d3173e3abc389873713f608944ed87911eb6081c0674be589a62e7c75787130e6e27ec1128f9313b52dae42489eb13fe04e44f986fd0f0224bc4cd809b12c2134c5cf8eaf0bf21c4c39b89fb13ae08944ed87910f260ddc1808d071eb609642178f16925f1c543938c808dfb1bf449789eb155f4004424c9ff08fa2122497c71500c624bc55789ff17ca27dc38d89db07162dac629822097cb2abc64689fe955f1c54393871913b62abc4fb492f8e2a02a405287ff13fe1c9c38c89db13ee0df45fb46fd827227cc6218841027227cc421842b13c640044ff842513d62f9404480870116196432f89ef0c3a18640ad84ff0dfa039c07e89d70bde))))) (q (q (q (ReplayFast.packedGroup 6 0x2da2848c85510e228e44378a3f148e18dc5b4907f889e28da83bc7a910a940de3bd8a450e2a1c648008a409d233a441b1502b861a1fca23ac6c9092911c603084710fb6290423a8659205620ec5c481dd0f2a124c816c425109540ae0308d090d923d9e18c849888eb11c423a8061171220cc0ee86dd0fc6126223ac06108e220ec3238d09147a0c6424c903709221b4c36a842520561e0457885d3147619bc425447180c220dc41a8b410b1211c40eb84750916121c3fb87f3205a1b5c1ad8c070aca3d9a816c56b180e0d6a238c0611682162441a88370ef629143ed8a410e321b7437085dd20ee1fcc3c0856b20fe11c437c902d11b541fe24b903705de3bc283bc0611682162441b86e10dba20d418984851ec63bc42b58563203e3d9e27685408fb701847b387a70f4a3bc40eb907706321f443ed8d0910761b742428f62a0ef3d9c3d387a51de2075c397858b0fee20d44198495036a1b7281bc06103ae126424b8837168206d46b54f678e5e3d9a816c65901ce173c6328a3aa05701844198f331a113d9e030877b148a407c5c4883303ba3abc51d858f0bc2162c38484bf1ece1b7280fc0610fde1fb418c85891a122d0441d4c5398a609c603082710099401e40688070dad3fae0ab8d1901193ef61c38f63836606d41ae4e89846e2fca700c27f0e95308e11a82788ef71ffc3fe8a470eba1dec6068a3e8ef71ffc6118a4311021dec3fe8a470b1617f463486d698471dec3ff87fd148e308c3c08f6298471ffc3fe8a47184629047a48a490ef63ef442a477b8ffe1ff4523877b1ed5308e3ff8c231fd62922611ce010ffe1ccc38484bf1d1228ec3bd8a3f0bbe308a7f5ce011fd6215c3999001836a1c2c384856713b53fae3ff87fd148e3ef64358f6b909228fa700c7ff1ed6292442a885f100e38043844f6b8ffe1ff452387851ec72bd427f8c0b0ffe1ff452386230c5a186451e4f3d94861e145244f39857e0f1a76ac2430e151dee3ff8ed50ef62924435868d0d1e215c78bc4551de11dee32c87ff0ef62e14520477b9daa1ffc78b88810e5a1c2c38485671e721a1477882df0ef53ce63ff87fd148e28f478ec62d18153c5e3ff8c9314853bee11f82009dab19643ff87fd148e316452486831daa28f48098a429de70e2c40a4ed58ad61a3c3d58ef09d9f018439c858b0bfa409c36b839b0732013474fcf6d09f612a45f44e6f8e7217f42794e1f8f561ea422b8ef09c37177c32d86b89c031c2c2688dfd85d6115c4eb4dc594c23fbc5324c2b841e288a407c6210c3205f40ae45178ba6175466a8517101e15846e28c2b10bd37be03686569b8b1ff42e985d519aa145c40784ad0ac221b43ff884f1b8a024c3da4dd98ece29526e2cd2305d2144c03780710a62108c30e83c71b6703140ae4cd580c2216462688548a2f042c2e985170eba335228bc5d30ac212b428b4d2380c2005470f4cd58216203c580881a99a31ed442f4c8794861e0c5204b018c6e18b453d44e189c213942a0480f80c21754403886d0ffa1ffc64d8cc50c4218640d580c502fa361c0ae84fd099e132c6688e1e82171ff4580880f10d2321c546880710122a6c0858a83198a326c66a84f299e714c42894cd5897e2a5438b8c9499a300fc228828f078d331665d86210c3205f429b865699771564296858c99371074310861902fa14ec32b410b8ffa1ffc52386250216174c53b865b0bbe33fc25884f30ade1ae2085c591097e326c53b85df0215326e2c886251bfe32ea643c7fd10162a343ff8a4710a2321c3498a830b2218946f98cba990f19643fe8a8d14ee177c614c35d01ce31925fdc23706b52cc606b83692141079e0f281e702fe2cc2407c7fd16022a3450089cd0ffe291c64d8bfb10ae21642b587ab1852204453b81b303521a640d7858f0bbe2a0c3128c87101e302462b8cff1cce287406480d912d2180c1a183650275203e3fe8811035e06cc3ff8a47064e2964407835d07160f3c0ff8244990f0f441e48a5907a637645344bfb8ffa2a3421287fd140227344c987ff148e115c2228455089e20445348a590f520f4c643832710aa29dc32c86970b1e2a0c3128bfa995306cc6034c298ffa2164614869d1021326e3fe8a9b16022a343ff8a471952215c42c856b0f6a0bb440788590d262a0c2c88625193632ee6048a1c99531ff454d8a9516022a343ff8ca9148d32de17787b4995310943aa8445089e29a452c8d8d1d0a28cc6a98a1c960301843fe8a950ffe291c4358b0119522154177845715e220443d4855f15361d5438b8d8d0dd228cc25885fd0e7e13ca64dcf31193532a63fe868d036a327622a88109937354c5194b0198b621ac42b88590d1a1a3c603880e9023018400b8019002a2672407c06106b60d8c1c58811101e0e340268b01003a1374646c4f909f614d425e4c5b90d6316c6b24c878d361ffc3fe8a47190e37fc63e4c878ffe1ff452385fb18fb3a1450e4c7b899e174a62dc0610be61a242ea88550ba631360d88af09857018422b845513b6005c00c80151a82387c408835e98531a6c42c885f101215a42e94c258ece363260dc04b04f9304e025827a980f0bb44eb4c05820617524ebc06113ad300e030869d1b56005c00a804300820d8a20dc333083530061238c00854320f4150407d866601f23d9c7611ee11ec63d880970f65) (q (ReplayFast.packedGroup 6 0x36065d1869b0f5e214c6014ba39b56360442a87a3174536ae00d911f1b56115422b910c9b57447c42f87071b6536066c0885f227a346489f85da9b03115422b884f1b0244344f18091214a36aa5d1cba317be21648aa8db1084a113c22a84571e2e42ac6c08015133e25247248020a2bf03f42fa85d91aca215422b8af0a2bb23640a5515b81fa0e141b040318f5600c28acc9070609455e11b8362a2ab115422b8018a2a708dc1b05151871245028a7c737218145363468fd0a2971cdc13a5149861e09ca89dd11f0d3a44ea8a3c233227136ae00c84d51b55451622b80ff06c543063d690c0a28708ec58b514188ae03e41b0513f89b2011289ec10321f144ee88f869b002944ae89c83631b6643e48958040a273115c6c4513787d211a289ac4db1a1a112c22689e2a267072c5475131980e1c3a897c10308860d8a88cc4db0886110488c512d924a22ca895c4d90e2544a61c18b52a24f10e41e4512584760e0c3988c4d2129448e17087f2a243005400c89549d0f0714743511f8202176a88ec44313b60dec220911b9a460d7a88cc0172219445e3fa87ed057a0c7288ac8eb1165444e34e81030e0e176a888c7a310e2216a887c37d1a39443626c84db002a01126c0c241002e1eb46c0510b830207824d1c019002a005c4d14d678486275c3d68d66a2130f5c6d1510785620a42285c50b0ada14d4257440f881e078a882c8a90091440e4498858a2030df45fd50ff8e16090c4f350fd8e6e1c3287dc24308aa0d6a87cc7ad0f5e348a87bc89310a936ae6d585daa1eb113c42f50f385be0c7a76dc79d1db543c61c28ba6a1df33e442b87a91a45117e2f286650c6e207c22f8b74a1db17fc09c80fd1be6363c5e489da8fbb1f9c3ee82c4a077103c20680729b730fa481d8469157e2ffc1538ed102da36e2875c38d07160132874c8651ac93d5e3708f570dad439e11d890ca1cb115469f50e38e521efa870cb1114e1372e1808d068c673c943198dcb21bf1e4479f4dcb88662fb46e588bb1f1d18ce7928bed108a2d3433a88bb156a18cc7c750dd836606d468c50db88aa005a86cc7371899435e3d78856a1ab112c00b50d387fe0ff403950d18816102403950cf88720d6a866ca2706ea297283dc2ad20f5411e1549046a197215c42c82e90ad60052864c7190e4e28b27bdc727146501860308f7a9f1b01847c6400f80c2003a71ac0611c6937860308de09b2f01846cb401780c2005a00ac0610029006603080189b5701846d54d0d80c23432684c0611a112fbe0308bee971301845c44b4180c22d0256dc06115b52bee0308afa809b01840264af180c22bc2039c06100e5431e1568ff2a18b1c6410886eb055a0d0a861c72f0f4a4306268870ca17f01844eb80150032005c022870c81371e8c04d870909a2276a85ec7190dd131fe1c48c7ea1770e246f950b986d23ae285bc86f1ac93b8603080191dc1339603086970d323392584c89915ae0ca458450b590ae301c1b14f9580c23e5220fc189083d42ce332858f0bca18dc6218d630d7a320c45e884520ea0b6c5ec4eef8d72397477747d580c21ccc27b84f30c0601323e6c7cd0fa93b8e03080191dc53136030835f0e1e313438550b18aca42be3108b2b0c3242b60be87da9adb06d46b650ab80c2005c00a8019127d232607780db11922342009c3991106004a7a3c01f05212c5e39b8b169b6704041b14d3f8f5e217a5decd3b0c4a16443c58d3e8fb706ac6d94563977a3d1c2b185610fb628ec2ed8565138e29242128b11148242961ac87128fb72ef47a385610aca42942a1877b148a271c524842513ba25bc4d485e11622210c3ce884516ea29043c28679147e1c4c3848a43156a21ec3ed82250e2a1cc451c8db1186228847e68f5b15ad3d1e8528bbd138e29242128f47147a42ac2b386190c8e2c4451f8a4116ea136c51d50ab938e29242128b1110861e1452087811b36290a7a3cbbd138e29242128b791086211451d865f147e2c443c28a411486136c2c18f46a14b1dec4014ea78eae290a64fc42516a12ef65de89c7193e29225dec77b10063a9c51d8bbd147e271c5248425214a2c444218a410f0a290c397858b10f61fb2852c061138e29242128ea714762de451e8bbd147e191c4138843108a1e1432c8a430c3a162c5c4909f82ee1b72788c15307992ef64e38bbd14913a9e7538ef1036a06c42ed84d3213e2902753c9c71492109417782eb1d4e3c4284fc9c70006292283fc71914812f3607e8bcca06f1a1c63d4c138e7a304a70fc1b5035a18724e3c445147241fc70f8f170d2e28f434d8a3b0b2e19643468a3f1b921dec52289c70b86214c81b87fb065a0cbc852909f2153189463550a593ba25bc4d487610ebe22bc568849d0c4a33fa84fc96f13521ba424e88a1119a189406d85b29c3f3c5c3bd8a45213e290470f8ae91486111451c87190f061d54850c6fd0df21f043a5899b05a20bfc68d86f9042608b447788e6a13f387c84f8a3910ce112422388550f5a3bc284fd09f1e2f115c78b509f9c3e335c52184250f5a21544328a3f0ef62914391854308b627744b789a90dfa1d5426887090e261cdc1128db114420c047ad8d1b040e11b43c481c3019d387e5238e1f1486113c2228a37022a28e284dcc111485425e1f582ff08cd42460ef86de9c3f387c84850938c6e) (ReplayFast.packedGroup 6 0x47ac91884ab095213ac258871523d2326c310864902b20f0c1df8073235a1f5a3eeca79243231723ebc7dd058a448c3eb92398ada00628f4d1eb246212ac25484eb247212c48f4523988a2114c00c86970f5215b2658ca9d19622a8a8f8c1b523e148de22685d30d22474600b91d0a46b1a4c9198af110a948ce34985d2a4632fa45c1522f8362348a916c78318bd48ae6218a4ca45302ec52d52278c9201ca912cdd91035488e2c78a76a4431e04389521f85de215290ec0bb237616c290cc5ed0bc22842848c873212148460d881ad018e0232907c3df07b228e2891c2ef224548366a78810a3e302540d68cdd0c4147ae5c184b1083a137c2758be9003a13b4277920d23d618843fe920f036a196456d9211003211642b591f123bb0c648ee52118c8e1c5417782eb05c21c4c908874105d606d404b86a705c2175c1aa91ad04e5484641487f2a3d72e0c5f4841d084a12c438a921123d6486290dd217234547a632c84250e2a47a290ccb83083a2fa400e920d0c41485e8f1881aa42b29dc54f92138b1e17842d85211803a4834310920f8d2e4552906c17d035a05728f3caa1153e479c54951e195c6478430c520394b6480c551520b954a1a04904c5e11345481e3db89e2a40b1e1452a4c0194b22a8c5198c01148d480e54e8ed91491480652682a1147500060008966a3fb1d5c54e4c6f864e31ba8facb1114c5478666e84ab0121475e6158a36a3a31a448dac019002a35026f1c0c5020930f61f48de2970710748da91f523c2201c8da841d23ea475c61e84b1170610e430c91e110a24744448868123f92e0e8da841d23ea18648f08851100230f43f3887b1706187c1e183bf02a612ec39e8073043e0b125c1c41d09da187c0ad8d41170547868f0883aa3ff005401051f5a36a113c20e842509621c548fa51fd803200548f98ee0a3ef25648f9cc2d004147b620e8618a3af112c8dac41d23a213ac25891d723e647b422c91b51386186432c856b23ee1ff48f8c42523e147ee05d91f994ae30b452a51f790fa4774239883aa3db10748e891eca3e710748e8842509621c548f991f5a3d618628f9c41d23db46bc30f89c3803200544e184bca3bb21f43f951d7a3ae1ff4049841d187a187c8eb861923ba13b432c82e105de025c27584df084a12c48f691f1908a47be54e8c2d154147b68e487150fe61cf443d86a70bae0d543ed806d02f608741a88563017630ac37651dd8126111c428810d9076200420c817b021a12f28ebc41d0c3247b48eb51c9818647228ebc41d0c32115432c82e105d60bbc212871523ba1ccc39f884523ad477627784df09621c4c3a091dd1005466e8cd8a9ea3db0b8417784eb09621fcc38a842510a247ae32c91e9908a46c28f3cf49153147761be8273040647728f2ca4714d226dc51951d78882475a8f1c75d23c5477e1478200a36f11442298016987b46dc61e841d23be06d486a51e38eaa2a6a8f0c3bf0c3d477e30d815921a9477638a86eca3b7211442191970f1646828ecca571fb628328dbc01f097a107403791b6a3af28d45518a9714d62a7418087831955475644387f2a3a7423453551b7a36e47460da81ad0c3546de00d91b6a1b7115c86d51cfa38e473605d8a5b14a6472e7a48a54a39305e40ae51c7817629628e2cc2d15352ece1938bb2a38729646e08a4682ff04f409f817f01c547065438a5314c629047428a16a37f29545328a4315123a1450c51bd8b1e29ca87bc44521ed46ee2c78a4ca37313b426f85d2987b30f404a841d0036007c25e806f236f057430f51b5883a187a8d9cb11152546c66a78aa2a35321bc36b4c3d987a1ce461e801f09621c5425e841d00e214d4397873d235146ae8d58a48a34f469c55151af8d2e18628d4c0970c3e18641e186810d2e15ac8d48201235b080c37651a9844a10e48d488010ac646ac6208c99993228b28d5cc99146946a618e888d0fe542ce22f90b2a34f2a8451a875d18ea29228d2caa314ee199454651a1950e19945385197953a29cc3328a889c17382c54e4c3d987a113c00f8715097a1074038853509be1ccc39f91a1232d468e73d8a9aa3431a0430f83c323421ffc11151a18402089421c87fd0ef6461c8cfcaa3233b310454a519b95323fbc54551998c6e16c28cbc7b10ad946563aa8c74a32729d43328a8aa32328bc54c8c75148530f6227841d09be186430f86810ad60f0c1df8c3d232220ec21c8890a3231d048c88217100546461198200987b30f40fd8712a31f2a6c6168a9ea31b29d46168a72a31346248c5c5df0bc628528c4ca6f0bd628428c3c75d230b2afc40d863714c1460e0378071084146064439090a2ff1c6437c517d8bd21784547867f14f145ee3c1871d0ded45e611487990df1448600b9120a2ef1d9c3755175861e45ce2208496a2e32b6c209864d0c8e259421c8159092212541c281e2a2df31742d8859114d945b625d84f70a5a12ba611c21718452f6e2c58bdaa2d7162c36e51698b2e196c2f285c282930524503516784320d428b2c91d086d37760a28ddc9bef0dd46fb50fd89a643f28b1c41d09ed458634e869b13ad443643888569c9303d41cf4d8188ae1a3c42f4b15962a297215ac1af079e35b415a829097472e8c34d8d8110a221346018dab84860d8c89585d11b3936065d1869b0d3a360442b845513c5))) (q (q (ReplayFast.packedGroup 6 0x1d0427684df2466492c34b821e929f47dc03191e10cb2385c805894f12b22e144aa495980c6038c8f08e1720162564048808f0082369425887151706218c85a4959a3c2385c8058959096247ca297c6190c3a14bc0a9807292fb0104021897ca56705641e751f78e5e47da958c6ed0dd21d747f851f780c6466425884bd083a137c03887372016369430c822323ee4abc2b58c50a55f46a411f8016a55b0a3410052ab84c60bc27f8cff1146509ce1c48272a55328cc63a8a46a54b023c048808d240d498e54d8785154548fe5318ac1152148f60e58a16a3332fa43ff9198847b08f41785199a3321cbc9525199900210742588715233248fc30c51ada47a46c28ccc063083a1c542588801201612f428c91ad254a1cf48cc91af24c61bb410192a6a33325644a4808f006a24a44ce8091011a26042f4863723321bb42c985950b6e16e40b7881ea54b2004630c4b118c146b62588715235a12c4031841d10024a9480587150c321a049538d4f13394a9e00b823d23514a960ac86850c354a8e3418618a3bf178453851a9a3be005a8c1c6832351018e03187fd23054a8673b8a70a487490c08246a3812e1a8a94fc08f01220234366523784860d6a612ca35184a29228c1d18300c61ce439f87332542473c03184bd00de10745f480e3253e0e1c91b529f80c613b425e806f083a13ac5f480e3253e48de91b835ca5431ffc031529f90264a761c68f56a307460c3fe8062a53728b453189b71481460e07180631f8612c425e84df00de01c427687390e7e48cc94d886d0ffe216442b91830d323f8c24884950736078a94dcfc325364a663ff929914a233fc5265299a5324a4467f8a76a5373f0c93987ff253218dc8f25299951a28ac51f89bb14c14a5e8ec8a76a52b2a6c31b8a88a4b7496c54a4fc390d63f0a949c78b19794a4640f920f146e2ffc525528fa41e49869308a36a51b03e4691528ba42629da914c81b0eae29545b48a64987348a493c878518722102944c67f0c314a1e7038e4b10814a1665e8a38a507066c55a528182da11ba83cc8410f2a2a545389079150d49fe20d8a44a4f749ec422527d93ae348c1b0527b8f2a49c293cca550542290a93bc0c5008149d605d8a50a4e7296431b8a50a4e3294c2158a62a48706cc921526fa3262a82921c1ab0c3548ae9218cbd24562942185c30b058949b60208043006549ae5288665149949a6524836b14d5392e7258a64a4cf187430f869719b9374e6e98a508d9729bc51f86cb1429486690c8a750bc6286a842ca63210a28b2932ca4d23b2329a931c69901c641c2930c3e9149535be0bd8d6ea3333d4c8cc8810a4bf08f41b151fb95aa2a1a8f6cdc313e1476631b8a6ea22b476451b4d9da22a084a4dfc5b502e216c2192c9e31b3a26fa031cbe900c6025466e8da481830304020406397d2018c07191ed064a1a0433f8cdd0c3e47ec92ec21f0e8147ee25e89c300de1f6c91d432597d247b432c806301c612c41928741083a187c8fd920d9bd247ba8fdc6970d26087a192c325241a018c2588737100247ea192d20d17d247b403180e30d2e337430f84df097a270c03887371e3e1ebc1928d9d052a090c178525b8c6e2a1a366c015102227cc00b86cd2241085610a8200a4b329546538a42a4af055c046520d80c6038c5f49259241a495c34286810cfe337430f821f9bc6087a92bcbe9096212f420e84df100601bc276861f0fb6175c92b4de3846e0d6c1b183891bc5496603184df09da1d0407184b1097a1074401806f0c32187c6d287db0bae495c340923b077d495e8c791e3154a47e4277908d0c6e2d2453052558f5e2c9a925c85f24961862929d1e324a312c4374524f91161b740d181e0a49b3d24532524b8aca3372924c1d71d8d39261b1835b1c920102921ca6b20b329746218a60821b0d741ad8041047a348a031c0e324862fa48f684ed09d612f420e806f0c3e1f6c0d7806310f61b8441d810d090e0d72031cbe923da13b439780630e7a137c0718be9083a187c25e806f1b22006c0d787db0bae1a9c04b9058a48f06bc8e4524380c61c54906872f248549166a78a9ea48712c491fd23f236149060ef8ec6a47f196491ecd4f1b5e210291dc24306c548de3ed861ea4632a2c2f58a1aa41b2fa48f651f1a3ae1bb28f5c7db04d147a652c842b14d13fc61078a469bcf0c4c3f94b838d2e1a6490643bf802a0572031c0e320e21a6434b80630062087e4eb8d2306c5018e071872f0e2a1cf427684df246612c45f484bd083a3fc430c861f00de1464341815d0fb602b41b182251a9e264c4e68a01151a2a5454f8a3314ee1bb467e9213041a081c260806283cb1e146f340e3a3d648c48f884a90956007c0718b830a7613ac39c873f0e6607943d8821f00da1ff432b844b00320c8e340856c843f01cc0a981892071079600f8451087e0794191862102fa0f0c1df8073058a1ffc10f5039889640e2071cb8309da038c91884a923d6188c25891e90c8e112c91b921b954a13ba8f4cb8301c6320631184b10e2a486a630c7150faf478c37444ef98ba46320f2c4510d2e0062071d1e923d62e0c56d84090c9a191c39e872f09de13b42759231095212ac00f91f101c610ec8ee8019100215ac10f862107861f5a071c44b246e007c00e844d03ca20040718c61073e32028f4cb830a76) (ReplayFast.packedGroup 6 0xddc50452ab8f2a294a942d285146d4a6693f8618a5171a1430e527f89fe1d2293dcfa30c39499e320863f115d497607a804089cf176c27385d4a4a70674929525586de0de450552538326047a927c19f17c5492e0f28842a48b0ff415b83c6a487222c36b85ff249d48e6289900aa44f12bc047521d8d2e41da90dc3c90c2641c286ac44d21a948368fb8748a417187430c81530a1e01ca8fbc62323e713fc30c51e186ca0d6a8d6c15b15c63d841e486211b22062429886569dc30564007cf61001d3a0e1fe8d492559003e00783c89c2f1b7427886da95772aec0484def802a3b826c8c645244d255621d895499c31d945664205840a0ca411381f89903144400c452f80e237ba276d0390791126e15f842280c7038c3998062847b00640ac862080c7018c8d6864701c608f431184b109be13b439785d32435038e07187fd1901038e031823d1902191c27684df0c46038c258849b24662a9483884ee89d7484c538449b80c608f4640864709da137c31184b10ba62a942778063047a320424d864709be13b42e986230e7a12c44008aa52439126e20e80630a7612f411e8c810c422b6c27584df01c610240ac849b0e821ec42b680190612385a24dc41d00c614ec25e823d190218840ac8adb0812191c24d84ed09d6137c31180e309621c5439e8d911002174c1e382b105161fcc00c87810a8646ac2978a9314623384522452f954a14bc8d086ed22fe269c37b803b03da484c74185b09b231f4c6c883c69903018c8d68739190146b603191ad23c146e61bf835aa35b08f48dc518f90e62f7a83cc6d5092936962c183229b230a2c91c430d808a01042ec423d861a018c309853b01c6364411e867f0d261a4434a84ed09be1cfc39985d71a4641e43fe8da4a0f341e45758adaa0f3195c0c483c8a057434c1e5423d861a1ff411e80e3061a3f0c6c880630c2614ec31184b10cae01b40c181890e7e41e41e49298847b0c343fe8d91047a0c326c8c7390619326654684ab94a22da4530430d99321a4c2558d91061a12a425891ad0cb247bc4208781164d367e17482e50e2532660318c990c8e2a941868623096213ba186d02b01c6018c3098c9915b612ac8c78d9115d60c34323864d0952196429d86230e2a13b4397873d1b3e47cc3658aa0a3e7196425891f3100214ba8f9c659151e29ac6358ab1143d367e43e8b41092a12446cf81290bad2bae2048aeaa31f40ac0318c990c8e2b6c309862301c6463a815c06319322b6c25586970d32218c27580190f5640aa8c7caa509621cf47b08801243932660318623096232648f1881b231d326632c84b10e2a47cc3498c98a3e7018c8f0c62309621c546a792148fbb1f7455044ab97d2018e03187fd095546ce1c69242a0f321b424a8fe310ad36963ff91ce9b231a4434a801898c315ac3db4c398d021a1400c44ab8956318211ec6590479270e1e382dd092108f639984b10e2a08f2185d0d3061601ca4aac313092912ae39c806380c612ac1e08618911b0c6c83c43c180c612a4255801d01c612c41e08d910c3e36944cc883b100222344aa86970d2621344e18b2724b925562588da50c3e22344aa91b30e6e30e28d9c4b1235b196490649558cb21a0433f91ef24ba1cdc4aa488d8cb21c54431872f111939ee52b91b324fe28c26c8c71524a639ec341806309561a4c1e0801d0c3e36440b1849b09621c5439e86ed0052353c52c89cd14022a7c5198a8d14ee4a2c10682070c6a22bc568832f175939ee25887151cf61f5a83cc383091d39ee32c84b10e2a326639791ac92ab2ec493c46cba4f621021e0c0630956187c0a983c11b4a12a407186cb0d2e006492a80310e8212ec0398409061220ec4268e168d97018c25d80630956187c0a983c11002369432c849b01c612c438a80730532102441d83c7051600642a186910d022a944aa84ef112247bc64c8de90de646348f68b8f18ce163c07385c321e2131c3658e271245326673d8a9892ab1cbc1e088010cb212c438a888d8e7a25521e0c71524a6018c255861f02a60f046d28697003212c438a86ed040612ec039828b061a0b147ca880287830f0463047e787fa0c2e145830a8783018c2558da50c3e3264397815320f20f043f384bb1f291f9e38a84b10fce1f4c071888d0976434a446c88d25621a0400c9199846e0bc283cc0e309621c548d884b10e2a49141e384bb0cb212c4039828b00321a44340920b20f1385e14592ab0589326603184ab0c3e36940a980e3193212ec0398f95078e0a2c15889590031326625887150e7a4ac25c1c2b1078d25662ae856b0fe509be4348cf8847b37a48d8406380c61ff425887150e721f5a031c26f0e7a018c32c91f7047a4664258871512ab14bc8d5494f970a2a4a297c8411e161e5464c406384de47dc11e8063129e466407184b10e2a14bc39e828d078e102415f8955044a4ab24aad1a71882353c54a426fa3ee1d0411e8063129e4664071871512aa385c6d2925304de20ec1e38d4912ba46a43408bf3112109be03180e323ee253c4aa8e170c3e0f043a0823306b609bc10049558a5e0a343a08233042908f64aa806324ce05644a7919901c61c5427589590d2e08f40188016847b499c0a984b117061eac14783c71bce108c186823c9bcf1eac4388de692b3038c925495580c6499c0ac91f701c6)) (q (ReplayFast.packedGroup 6 0x18e4459873d12c729244e88997146a46ac10784b70b5e398c1a3832b1139106e55085e90e2a30c452487b313a2265c50287bb1cce106a3efc87b0fbd106e39e8a352356083c8bc84b726164b244578ad712c62484568893925ee199c20d530b8f2e1bdc2a9930aa36308345518a6b23622eac52d51b1841a4cec551875d103a05cc53583eb152e4cec55183a1132e281438a86070c7e22bc47c892d0e7a28d48bc8aa30c7e1d748d884b70b4a1fec37581f105121d2c3a787970a114cee6058aa2a13f191c86888350b12018c89185410c2e0f3c17482dd0fe538de0da8e368fbf191c41d87df213e2e22788cf1102a60b9e17383c8a13f191c84f861ca6730a2c1e35337841e0dbc1a14f5380323d4a99ad0d308761252999c01b01c1083639e820ca64f1094215932714cd4cc61c180a913a649b2997c3d306d6119a996ca4d064e28ea995ca51064e28fa994c8a712561292993cb4107064012992c16d06094c8e3b986eb26430aa440e4d559aaa28da98fc33d0b694bae77a92eaa63b0c6c1c788872076124298dc63b262f1dc440d440395c601c42018219058a0a341459316a6330b5c2a9819f11894c5e30e861902b2320498ac0910a254c4e4438b18a62329446538a3ea61f0e5c0ef8498a60b294c73dcb6914c5260631b8980929f061c1a8420d841a2a4c3ca8841129e4c143bb8adb1712083432c8e7b02a61872982c20d129e4c1473dc8011cf54c364008a44a60b08345498795260a2102985cc7726131ae456b854712724bda982c94f260a21f4200883b260f2b6c18c9170a60b1964106894f14ce20045229303151649bc72f84e701ce03f45988a1aa607191c43d858b0dba20ec36b81810bfe18740ac81e0929f08344a78a930f2a2a7c32c91f6a603035408d52ff86562b3a97ec42d2115315602f8ad7127a315297dc79f09861bda62acab50af2315297cc44d089637ba97bcab50af2070c35f52f5946e4bce63a8a22a5e340646858cdf25c14bbe04f80a108d93b8e00a8ee2a5db151c37b52eb9d42377a974c9370af147b68f692e78bd227c2972d019211524be0e585ef125e1b0c29090bc9867081c37385b90b6205bc61944eb897218fc27552e386f6133c265911d13a60432970c6690cd62ad456b863d25bf0fb440f52dd84524b6e3d086f8a5b312e490a92d78a561ba2659c3ed1966207a80cc771203242f296ac03d00761bea844c2fb21113246294881a878b0fc41e240e38e2a12c464880e285672b5c0558e3d156901961598064a5a717a460686371a263be4863881ea11720c484549afa0f626ba968c6790bc22ad456b84358c823f2c40f441b8016089c26286fa87e712e43b886e8841b106c38a8435145a4b449698987138227d4199905f1a9e302c617820d0a4e05cc4528917115e2104422879b1db6377c21783f2a5a31c5430392d125a7200454a52d18eba19644c389c113ea417c6a78c0b185e0aa410386230a4e05cc45b805f115e23fc49a92cb15ea1d3c3ce8edb051219e433583d914e22a1c53185f10b16221c36b52cb8a9e3fda21ac41b0e2a1e5421a884110024b2a967c79522fe311c5888553085a067c04288bf11ea249411684a503ea1fea965c9d912d628cc485d05f1a9e302c6178c4719be2c44154852702e63d2a21ac8010f2a2e1432c843523ee280221ac3330c0e10d22d5c5ab181510d65918c41188e2c440cf8553044e08a401d879513f622fc21a88fb124a32f4252890b0ff510d60cf8553045200ec04288bf123a249421a84a525961fea485c90b00ba0a2471844a58aa616f425284c4a59b0dec1ad52cb865e0eb45f184a30ea1242e48788fb12154b0e44392bd83be2f6a95cc40110754a6e1f384688837200c38a92b9145a290463a87530ec21d7c031929b10fa4b0c9658845084a106c529840110764af41e452cb8f0221f44c389c113ea19649658a870c8e162c8ea883b09161b72965c79b0f3a0dbc107866b1c5e033c06c8e62a58721044218659084a106c5298401001e20ec95ec3c702b2056c56d828b051a2aec4f9529b948228b41b7820f2536294c5318987138227d4961879b257a21142178e2f259303641f3834aa57b1e6c3ce8987138227d4303883f259238bc95e85e11f994b2683a866b08d22a1c1e8864710f620ea961ca631082210c32c8425033e10b496191a10c8e21ec2c586d70dba003c963c5ff258b068c0bb81e0a587196430385bb257a19a4543864710f64b062c592bf8be21b5a95ec987138227d44628bd5019e0ca471c52b98e2a181c95e845b257228844d4896f13ba1e5462391791e2a21042a98b11033e27ec0428e97123a1fec21a80bb065e1aac5fe88c4a573181c95c89d9134a25ac3ca8c41044a4afc60bcc1710814afe1b28cc106b5305e623855318821ecc6188b11033e0b5c7a580851c76305a95cc79506de21048bf8c4725722c4295ec71518822c4416b87951082311c2a9803b1b62181c59192bd13ba288451c89fb1e2a10ac61888fb121e3a5c3fd890b9216002428487490ea21d847af52bd85ae067c2a9803b0f664ae44ec88bb010a30c445788f501b201ac11652b98f660b5c2a98f21083631d410792b89c0b1e7c70252bb841e417a95cc9fb0dda1d7c47d890f093a3d7c2848750a3ef302c8fb8af4a56f04042658044a56b44741ae52ad86ea) (ReplayFast.packedGroup 6 0x81454e8b7d0e2a32c43b380a50fbb292440e881b07f30ce47db40a5840a00cc5518a97153a2df438a8cb10ece27444cb8a050666029422d83f3041b207440d82a90c823fcc98188ae814b081433f803315462a743b3888b18421f72019c2050e2a479c0528033041a0fe454a91a519410fe67a48e4a841b27e44c589c515362a44544919714e6179480c8d1326464bec66f8ff480670814052820d23ce1d041fc80328c772a342f78a1c854b2a1c2f78a1680671c542dd863b19922ec4152878b1e922a3450e8a470cd219ac1b885ef22fe26ac50089cd048e210c16b8033117e22b44928049098a129408e849d0ff60cf437643f9840a1d048f3820d014a33242fc83f91f6637fc07e86910d2a27dc4084fb39e92427a664c71519923ecc6f44cc98bf2012c6ff80fd190a06a434885d713ee00542658017008918ee31d8cc91942392a664ca9b1512116c54889c5131627e4199901925a518ee38a83f91f663324152ca95150e1d9c334866b18221abc31d863d0f921efc40e82cf054a2f52664c38f0f1633227d9c9f91316271454d8a9115122864334866b0bde40649918cdf117624dc45785790c7a3eca8a4cf49151113ae2e984cb0706274c054929e814b081427580a5213f2ec454840a5952a2a443b38987138227d438a881b103a07940b987c10f7e210c1528eb10a4602927e0c5af0dd113ae10284eb1f82328454d4033884a08940738032846308c48a44fc1840a13ac54d878b140227343a0824713562ea425f8553213e3f0289bc05f1287250c321509f8cb235ca7e0c41b0b1e19e4485c8430ff60b5c0fa8fc089d708146f482051e92262c4fc871512150836102874123ce083472582470e2a13ac5348a9b0f1628044e6908ba59e2102725ca9118672a5492d8c1089d73d244fc898b138a299454492f116b2392a106c6ab040a479c38a820d0cb219fc8458a91152a298c2758c32a117106c96a92fb1c972c8c42088451c961e2c3d089f915364c8c972420d840a08348458a91152a29045608a62a1170834102888b23ce1c5484f8e17037245c420d92fb25aa2c8c2c787fb21162a6c5008a69148e1e2c4d58f4f0656210c42084c1113210b44fd508ba5aa2c8c7a4901919be4c8c4fc8a651486422c1b59136a2e31c54102909f11161f7284fd1e70c46364414c91710836163c909802b097212dc7ea92d5213e1fec5008a4706524bfa8bec36b141545c62dd86ab0c0e4b5484f8a9b14021e2c4d58ba910864c64420509f9e923a4640f8a6507d2290a106c6ab040a222c8f38715041a2a4454a8a631822188c31f87dd18671d9c4c389c113ea29c42c785e11702342c40e8f590f7e1f243c9845d25a22112106c20d040a222c8f3871516464b544b18f492032337c4fc8a5514ca4a1c77a8cbd16d21e7c31192d10fba106a4b1ca9b14d24a4c52c47dd8be2100e36b84e30ba50c265068a0f16d22872106c20523ce1d043ee820d0836258c30c861d02a6056492185850afe01cc3bc84030a260c2464049638c4619147ea8f9501920df41a8420d8e2a17c410647dd8432085c6c8920b15c64a7a2bdc6450b0a1b5a20dca731e9229da106c1e519b1081639e857b041a2a5c55089d1132e281438a8a35083621f440082051491106e1068a6b15421f742bd8c33151e19648be8c77152e3a445508a35149231d438a91ab0a520dd44cb8a0508361ecc4b188b29d2320042bd4c33946a196454b887b100219fc34086850b16292453c912122fa30cc6c68a6b0ea60c4c8ea91231cfe301c7484c338d021a148908801149221ec3238d8d136e1d4c52d909f107515ee39e857a8fbf165406d457b841a2a8c3ee8aa1146a1f7c52d857b151e296c31b8c33103d15ee38a867f0eba2a5c4e88997140a39fc3fd8a0307e642f4197933f096e208c1f1857a8fbf083455187df15a7212454747df8fbe083455187dd110e1d7451a8a9715a636345244ad38d021a14890843b07f60dec4e147df841a28d455187dd152e2a843dd871514d6280c3ef8a8f0cb2265c502917d07e618dc63b86b915ae24e42bc854b25d91f7e5358aa30cfe29e451a865915421c548be8e7f18ce170c26083f313a2265c502875d10621fec05c857a8fbb1cf41068aa10fba1f7c4008a4910fa2a5c4e88997140a1c5451a8205841e0dbc6c686ed0ea612e425b917114b62b4c1438204a2e3100421c883b078e2b6c15891708fbb08348d38a5b15461f74547863726791f768d8820d234e296c55187df0e7a221c54b8aa113a2265c5028715146a385c2c581df0dae287c2f88a791cfe1fec1f98a03065a4cfc3ee8fd5096e03549a0d33b115d4cfe1f98641115e4c0c6a7533d903e1cf4619ca8f0e2a2a847508a9707e6265c50283e1115e248440d85e913a228d461986ed096e4cec113832d1e2a1bec3fd85550b1e131299dce0f1d5a2b42964c4bf0df5469e964820d0e7a469a964c7df06660e841068aa308b6265c50287150eba0fcc3758c0b185e0aa43208ff2a36308346348aa28fbf08343ef92c914b60f4455091b114923d0c39e8a34a36320048d85303896e16943fd832f065a2b42964c7df2362083454b8aa1080e49a453592c9151e43443ba9302a02322bc56b88bb1272070c80847dfa3621f7c1068a8f14d62a8454b880124d24b2652487150f66265c5028c310836)))) (q (q (q (ReplayFast.packedGroup 6 0x2a342f48c31135e29dc90a858f096e1fec590832d065e1cf499d8899146624dc8bc8dd525ee199c06749af8066218c311886f18161c546188a8d0bd229a454a8a01139a264c3dd9071084a1cf42738a3301ce03f41ba89af22f2287498581cb26024042485c03310c6242c30e8143176629a452c8a4718de10948384bb38c3a050c8388425138e2ecc5798a4a9217188c6058a6914b2291c4db873d146523be0ee86dc90730e5c24b482fa41e2072416c69310a916e6224869910b50a9653b929714ba2da452642058b1e3a9431b927313e24cfa052cad1220900ce10280a5152e1d041238715054a2a3c019845b153a1e0c3aa8aa113a2265c50285e90dfa158c8f787c115aa12dc151830303da24044818ad111d2389c73382128ac71e3c37c82cb0f8109ce3b488af00d60d1c70786e70b6907360e68c64806702941528a8f152e081454e8aa100661d0438a8a6b0eaa1e0c4008a4924d22b248bf8203044a1f0417989d1132e281412385e91a52287c0258272880703444b442a5814a2a5c1028a9d154227444cb8a050066205c3a087150c0e1aac2b1882f10fe200450f8403149229e41b885e71cfe035c639895b00d61d543c18c9515aa0a943e0817305963ae45fe4563814a2a5c1028a9d154200cc3a082470f061d5453586ab0e2a20045248ac9185a45fc3df820909721f0464a82f911dd029e2fc8e791709029638a82050e8200cc0528a991fea29140538a1b0ac6242c2dc8a8b0eaa2a4c3c58f1914ce20e44218425070620b284fcff72063249c48344038c8e17c4201490b814a00cc32382050b722a622b1c205014a2a6454980330e821c5448590310ac62e12818c64b15b62d0418a87550dd62a4c3c5909e9217029438a82050066029c54c8ff5148a242c545875515261e2c50d8a671e323f647db4f1993fa27243118cb18bd60da437486eb1812399c4b489438ff238e2485c6470b732ec454985638f1619647db40e38dd625a437440a5840a1c5430380e30ea602944e08a9103ca1ba43df87c11f3a2ec4421852117223ac47fb890f13090a962f68ac90dd208444a140a58e2a08143a080331fea029c07182a50ea6091c30381e50ac632c448581e5048e16e43df80a50d5e2e12485c71503ca242c2b14cb18e2a08140198ff5014e1d0407182a503ca158c3a982470d5616e448544038cfe100a2dcc5b900b61bac3e087bf13562ea410482cb11df151c2bb893711de08b22dcc78b16461bac85e8f270f7e26ac10885210b71250e25c896900be250c73345b98a8e3c62152c753048e181c3118647014a16e452040a583ca091c05281e51486277451f86e918623e743e089ab1bd22c447e38ff71d62243c4fd40e3814e3fd41028741048e1c540f282a51962038c5484cb183ca158c48581e501c5305e33f8d7292170794658845b182d158e0718a42854b08140f280a71fea00cc3a087150c46192c323856313ea27045488a41142e0a941b88c8323261bf47338c2d0ff2298c71c89688ac707941238563235640c44ee89a91356242c5d4456383ca091c8688563014b029422d8c1720632c8c79392d513562ea48f98a150bd21d546168af9170a2c44733899b096e0b448184c1793f2262c4e28a1906e2305a052c1e5014a32c2921c5ed141d02965918f2725aa26ac05291f386e2035c641806b1d2e2ec449184a4814b029450745638ac6290a2dcca1706e2261c4e089f50c462b6c3238299150e0a9406b8c8300d616e474b8e0f097222ac4578049038e0482485c90b108146c61938fdaa35727e44c589c5148628645448a5506e217b406b83270ff63a8c1a285930b2a082410883dd113a25a445986350b71242e2a98a3f146e19ac79293291215349e51b83711419029e01982050e82029c4178d271bd2196472b926e905b2b6c41683150921349e10287410066029c69381e515220e5c8c980e315b620e4416831509221094925519381c6192c56d8b41062a1bf484fc2031a5e0b12693d09f040a1d04053839700961c545d482250eaa1e2c69386eaa2e3056c048509f840a1d0401980a7105e427c2fc91971bd1427e10287410066029c4178b850cb237fc8cb482f872e012c323887f03be17fc5ee8e170d021a148ba8d22814f0814053882f213e17e48c98de8a13f20bc0538a93170a19646ff926e905f08140538a9914ce2a4c0f28741009600cc32385ff197a2e145888a570cb210945c68d2f078e43442c2857b105e018c2a08fb309e9029e10281e5213e46ac102909f0e2a1d041238cb103ca45c45308755014e17e46218a5ca2e3091c0f2871522e232c28d5c8410cb2395c8d051a78ff216ca8b8d17f00763c9c05245638ac634bc1e3509f8066191c10281e50e82091c38a8cb101c71d5442086592531029e102874100961e2c38a87bf0ade1c543c580e3014d422e531836b14813fd640080329f6f47cc7ce4fb38a1a143c26e4cb183ca27e44e28a9121162992052d2cf170900ce01980a5151e2a8c10287dd9fde2a72106c5e114f102961028033153a2a8c3b38a970e2a32c45be87dd00662a8c54b8205153a2df438a8cb10ece27444cb8a050666029422d881b0a4e0832052c333006602945518a97040a2a745be8767132e28143a082470e2a29ac73f83f31993207441887fb07d622cc0f888eb042502960198a971546) (ReplayFast.packedGroup 6 0x158c10490548527271c273810106b21f6c020806d0526080410192e511e64bc637e8a64a5cb1bf452a52d994e63e7496bca710f0629ca94cc02b14ca26c44f29298a5a7115442f52d189863252967c45710bd4a6694c8a5ca56300ac4d68a5513c228dc526929995961bf269ccc871a72290a4b0c973135a294c52a8a51146e1e0c2f487550dfa158c374820922fe399c25b8960a527149c96b528784261baa7b5c4b71ed54a0e8de8dc11485486e1bf8104a42b317c525520d8ad215942578090a38b21cc79150b194ee163c8e150318ad242c265cc0c519721884298861c9f6f13fc6c94edf899e48ca570c9e11fe523de06780330e2a1d041238ae11dbe2a5442a89af25b223da76fc033019e2b8476f8fb72061464e906881aa0632f7c42c82ef22aa115c8184fb78aca478c8f8881a9dbf00cc570885491ef23dc64e49af935e216247bc7810df22a6c303854323c647142b1899b0e9208b447b8ff6993b21641778ede935f0bbc4d784e715e242c46914ae1a32600cc7db80cf15c21d0490a8a770b1e296464e884f0f6a37048808a46993b217c6c08c9ca42b2a5438a85f1246612fc37b878110be26bc64e519380663edc43980cf232547c63118618a3d749f407c8268a30b040c6915183834e06c409f5031a156267c7be908c9f6f033c3a082470e2a181c449845b23c63edc54d8a9514b21e0c2b191c518621d243a587bf0f8215147fb8283202340c41814fb7819e40443c091e31036188c7db92949efb005400b8f7ca02300cc808885ea20b0c542474ae1819e1d0412387150c0e150c8f1910523062b843c0918515362a548e28ad515f2158c96c8f9d1fee07cc11688f791ee24d28c2c0cf220a00cc439919295c300cc06791050afe21cc8f18715230a2a6c54a87831f3a325427f8ae0a327478c8c2cc690c3213fc8c2881d14c60f6452951858e921e0c52a908d14c9460e2678d72a20b033c3a080332022217c2b28621235e05f48f550f7a1ee217a838c6fd1535404642790f6905b14fc30c42b394ee31cc52341778a621882067c033019e20b4159817719ca3fd6228803082ef218c42c845108a605da159c0cf006620b41598ce508a22a7c4fe87150c0e1f4a159c033056620b60678033105a3fd4838803119c93fd60678033105a218c102482d819e00cc4168ff520e23c046724ff5905a1114019482d819e00cc416868310de0814838482d819e2a2c52b8a9f2126299a3e5c7ab10ad081622b845502ef48746f740cf8066033c0bb88710d062f7a0bbc033019e21c40bb843f040a100490d88570f9620ea102c0cf006605dc21f87150c0e081432c86970d3247b43e98f01102108164388bde82ef1c5401980cf10e220b40bb8801243a1cf41028cb50d323fd47fcd0ab175e3bc27fac447006108165268a271476083c1b783271d4505de01980cf10e244144168177040a29642c787fb064e291c5ef8bb5202a487434c87ab1a45081638a81770eba417c6058c2f0de20aa41024f6b865a4d02780c8711ddf1eac7804cc98c2e1502625c5e114ed0efe29382a902e63fcc2d28cc882ef29bc4248a76819f00cc0bb80cf077e1a5c34c890b889e43bc85a482d8d2620b21dfc033019e0ace227907082ef033c1d080330e2a181c431886f077e1964349885102ee0ccc55291ed0e7a1f4c4c989cd152a29a45468a7725b228cc63b858f18ca0dd48bc8b211b9e2b5c94182b28fa7302c6a78c2f0eba417c015852707a205cc15483c7115e09fc496874b1ff21d3a0bbc033077e1a4c32c886310de1eec38a8aa523da1cf46d881771326273454a8a69151a291c53b92d914664ac42c7846b0f662c842d78eee877f00cc3e990f5019d05de3ae91851ed5033e019890b019e0efc341864702ed0efe019890b019e441439e83bf0cb21a5c34c86930e2a1eec4008c4b1b6247b44b989ad14a6292c5288a4d23764bd45118a3723e231dc6188b210ec245e423585af2021312e6258ef11c2f11540184c4b864e2eb41938a5d144e0f4c99b43bf8066242c1df80ce905b20b4273921d20e21eac91743bf82ee487442a90710f5619343258457077e00646254177a43a215483887cb0f5620ec40084190c32387c6408512819f242c01980cf0d0605dc3118c0b243a3fd20bbc58b0d06385c8c185ff03d205dc30e40cf921600cc38a91051cf2264c4e68a01152a29a452c8a8d23260a942c7873d0ff62c84519832d22f2375490e80cf031620448f9c7ab2357115442b51938d2620b4838921d0f5626bc40851058bba2a94919869319aa17527fac85520e21eac76fc457102126be34981b109cd242e019871510c621bc48586590d262a9473c82a523da264c4e68a9514d22964546858f25b231dc3fd85c30e7a0cb419784c1146622746ea88b2921700cc431886f0f761c5473c8993139a280454a8a6914b22a342f48c3112160a942c787fb16420cb483884250e7a28cc1ba91791baa3f340678ad70cce070c49c8ede921700cc431886f1cf21c546188a8d0bd229645348a95140227344c989af12161eec30e907109ce06b407387db018a47244cc81630e7a28cc07e845506aa0dd48bc8dd5143a20441a881cb0a86080c08d90111e3316bc3764e79981649cc3ae8bb3a11a212453049af8066218c43787bb0e2a188c6058993139a280454a8a6914b2)) (q (ReplayFast.packedGroup 6 0x70c35e422b8f1e08ac37c50518f1e414437c52598f1a2ad2907ca9913fa2724554875501c53c5e5748f17210d45260708a75175e2912839c863040a421a812ccbd1f6f2ebc52e4e9f8bee175495b85d29b17299421591be98a7287c524896314d503863fe80e09877166c61d4c498c020e7440a4b5f88562d7a4b1c3d3064e376a3eec4572155038614980e10fba258c2f98f0b1d3e362c25f85f30baa2a541498c49154626ac54d4c499102162c629881492c7038414989631013221440449638fba2a5407082931f6e2a8c4b18135910217f440a813518913ede3ee810a9e1722144dd4e9f8be617546c5886b19a939ee4428601073620524ddc38710291f7607087dd110a0a4c404c38720491f763ee80e11376294c84f886b0bfa2022612d1bd1e9239fa4ddc7ff241e30ba404c7dd01c20a4c40a87ff071630947e1842513751f7607088811d9e2024070888105261f742f985d50b16314e09a86df0dae060c0d281e08fbb20241c680e1052639ec3ee8c48826b22042c58bdb0dae04d474f4c499102162c36f86d70306078404a809318a6312273dc5fd01c120260708881052640923eec8811f862bbc90e84550fb903860708fb71012042c07048098ffe2022658d0eb09f920264048179151229845608a3e9933115c4d1480981c22bbc3d58869243a21643eec45709d7005400c880f20e601bc298815d0c39038607084eb07262d0c1c0838b184913ae07087eb09d62d0c14980e10fd613ac44788150ffe1f7452c8aa314d247a45238e85101217ec50e47dd81c21f743f5ca8d150e4524547439387260e648e744eb89d6038472544eb81c21ffc8e787eb148e038452c84eb10132ebc53b47eb81c21f763ff87dc89d717dc2ea85d309d6040c26784cb08821b323eec7dd0c6e3d2492c40e181c21fac5468983137a27c45288a8f14c210ac40487ff147e2d7c7468a1496bf0da46dc48098fd62a3c54380e119611fae40487eb0bee17542e9861d0c321f6c2568b5e9687496c73d480981c2202452c8aa3234a381c53448098ffe03840bcc637252103861c387ff02f20384159ca51147e2ebc53740e182f21ffc0708a5314822ebc53841798526220c5a140e185261ffc3bd80e124e62ebc94b40e19106205430182b30ef6038453c8c73143d03860708b8714990386653877a8187030c0bc80e08fd73c2c441862319323c2c3f588090ba6175463d84cb19e6139a7b6c71b20bd1fae78588830a5e188c14988090ffe202c64d930325ea02ec0258f6d09f216043f584dd04fa007c11052f5a5ea291c5b48a389e173c2c3ff92f70526205431192ff26074a4452c52ff871602ea97bc6231cf617dc97b4c7d954629a48f48c7ca5ef1dec3ff862325ee4bfc9888a8ca5ff354c97ad29114ee3e1c50e4f0b85260e1c3ff881525ea0c6c78592f78bee4bdc5268a5b170e294297bc7ff017539ee5298e7b15294bd697a92f70cad4bd629f92f4a5ef06240c18498a5eb14dc3fb52b1947647967988a26a0ab288468d8a389e1702ec52948258eaa317a149c2930ffa0a4c39f88251e162a4482a8a411e6228b2636c42518d930f6691801502fd2096958829320aa3c2c7db88251f86109439f89bb1466291c8f18d8c937726ec96c8a23149630f451b49bb94aa28bc52189b714c9209639f882523ca2962412c73f13761d9c96c92731496209451b52d98ece20ba4ddca55145e290c4dd8a64a5630a4c39f8f0b20aa30969588c011e923092958d27915394a6654d878b15454a1e52c8aa3151a28745348a47242b47a474242b385662872856c01723fd427e8e58a5aa0ab1ffc1494fb790da2f7a785c7390525397e2c78a269b7744740864cb18f2a48aa4d7c79514f125867858a4891ef215447b88588b733e0c2dc48f7a06232da273c619215a1882149c2931526033c7db84e7196a00ca273c293019e2a643aa8a93135e033c1498a9914ae299c47b88010526033c54c8a5714ce23dc019829712c21e0452286070e2a033c54c862315161d5454989c9131e397c2738a7509de12dc25c8c951b262be42618ff7050e399c6dd44e793fa272438a84e701fa32c450d49618526033c0198961196a2a4c7dbca9f15321e0c8fb440381b2100a4b0c0cf05262a643aa8a9312c226be7db861892c30a4c0678a9914ae299c47b80331052215247bc755211a2a7a2d4c447089237ba149c0cf006623dc14b8292858b295490a8a22852f3f44323886505890a4e067874111ee00cc38a82930b52219c4d78aa5052e0b1630c8565196e216214bc86708b6091c3118adb09de104c18a880105323e0c3c08607256225843a98859196e0bbc2b2880f00360a5c16282030dfa4a0a4b0d2830e921d2c3e087bf0a361514142909f060516a606782931f061e043a080330b52187430c8565196e1ed48808de30c3213fc30e84e701fa039c3ed806f0a26132c91985dd1f3a271a2d4c2930f02033c3a0824711ee00cc38a862315b60a6482a8aa509de20040158961250616a452089a90df212dc37e875503da4a1c99d88e68b530c9c6e0929906d60f4c2d48344a0ab20a44d749c7951229945218b3114310a4e01988f710aa20a430c84ff0c3a217c70f8801138e219c0678741048e1c549698c81052641546e0858f25b141564b98a5314aa278452889610eaa1ecc37e8ad51c4e) (ReplayFast.packedGroup 6 0x39474a91c726fa410493a4f3981fa0e349b48df29d2b1ff43ff826f01ca038434a869107163a5411b835f01fa39e49434e9588b249f2746c3110bd708dc13d40e58ffa1ffc3bd937b0e7209bc2fb8e951d1a013479c865923a2112c0729383099613ec2b79187151a29a450e85eb26e94e0e6468d410ba2497a79cc7ff0ffa17dc74f8c7b172a4354953895d1e72088a173c2e707994e063fb87ed05c60c7274ac26f0b9f17dc1c585cf1d2a2fec63d91849d2b3a542e7c38b17f647441c58bfb0b9d4dfe06b81208b1b13ec27c85350b19168e2d18344911f354c3fe888e8b7f2c1c4ed85bea6fb02ec5254cf38c4233cc30e537b8ffa223c13787ff0fd64ddc8f18c0d26f3291c54d8f3114654dde1c58b66a6eb072c36045cf8d221a542e789d7168934a62f58d28a3a31a4434a91d097f7112c5fd53738eaa346a9b8cf31146906163aa8a4281cb056c74681010896031c1e4818501c94dbe225844d0d994db615f8222a6d70b0c2114bcb81fa2f2a746ce8d01fa0e346f9869121aa3e6a9b4c9db06bd362e020804306bd16e624b8491030306040f1426f84de16e444188050f96362c13785b9100a1f2c21c838706ba0d6c9328933001e0f3c7b086a319454d9e3f585df24b6315a2dcc26f100a1f2c2dc87fd23c61fac60687eb04de20143e58387174e4d960738896a6c718dc62b53618cca37a26c5cd8b26c116e6436843f0b72216442b8697180e0e1c0a0426f8ffe09ba9b0d21d26a633c2636cc6d16e948b638f922ca6bf198c33388a7126a4d767fb8748a6b748744084cf193ae348c67853599ec20a429abc4c10ded082e45488af008e082c12f535582a60f3a9a9c69908a621629a8c1c30d8109be3fe826e9b8b0be43e0426f84de371451f8a470c6e426a6e2c26f1b8a2a54085929922a62a8a9a7c0ef0b914d362e4896d098d37161378dc520822b04544534b88060d0a9a2d25b18153d1e5ff877a984b2a8c8208a8e84df1ff4137877b184a3d1c6d79153a34a21027a3cf47252e2ffc52e4f479e8e298c92d8bfe9e8f2e1c5798a60984b2a3c535904115452e5604981590c3a18842988d870a5e0f347a3851284df1dec3fe88050f9609bc434810b243a309434c80150032005c01f824b172a365439c860319193096434826f10b246dc22980150032260460547cba2a61f2c5508a57184a29149378aa515264d149a3c801153d4d1653a858f1d762a2c4e489fd131e21146df92ea8f974d148a98c25148a16a4400919a8b5321c49a3921d19ca16a43e553499fde2a629a3c87110b248742d45345a2a6309452b8a67151629148e5c80121262a7a8a9cc250ef545267ce8c310a1134861c49152984b21d49854bd18732348243ac87514e22ebc5294875a29221d434186810d0a19646128a5b21562f443fe8a59268a472a5e8ca5b0ffa2f44835cca114a92f465258a5920d62f42612c7fd18493cee2fe8f3a984b0c9c8a48875184a4cf65d68a76984b1a043418659267a0c9c61287faa67b4cf49a2d2650e7217f42c58013268701347e2533d975e29e47038a5c97a3220439c858b17a12e564cf8951172a204243ac87514a62a1c72987fd1529409622a8c7c90eb452443a9025267a29543fe933f94b249cc608533d8ffa2ebc53b9297194d40963fe9025237629449398c09141a49961cd8603204d40961999025110602ec18d873b1af63ef435350258d2e1a646c58387088a49f26c5c44718fb21a43e5487590ea499463e4c5392660d7243ad14910ea0ccc99e80bb18a6180c025873f1b521a9c0d981a91a8d314e1998c531b161e2c8124875a4ca21d463ec7fd14b121d68a492650cb20ccc99e80bb18fa4cfc43a8d52a67f29a47038aa298fb1ff463e8a8ca67b042c932c81724ca292c9398bfe81c7399c07152659b82163c9325337902e39e2567c6231b2216cc7338299159d4ca62ff81d50db54c662ab85490f8935de2ff858b1aed08161028858a6174c2c52b4bb78b0e2eda988c0d90c7216ca985cbaf14e94c0e6df8f7115ae389c8f5c0d90b653dc63b58f70a293038452b83332291381638d8e04959717845654f8f97da3e3a8edc83d23b538263aa8e08a08b44048f5447190fe11c26d5c4551b550ad60da82b49f730cac8224405880a3ee277ccdc31df109ce3b582729a530da4694446b96b611aa089c557022507362ef81cc98ab370c62a4e2f8f3638ba565c02b15953d660518f58a45720f49154ed181423b428f5c39523d511c640084709b770dec6dd45638e2e158a570c97315c13e5e0148f96938710ec4e14de38126378a366c0190d9936ae3d78daa856b024c15a4ecf91063b3a28bcc5b0a2d300e34d8c02a5bb1c6466f4f7d80323df2965c71b25b943b61bf90eca2ef1c8c8bb4b318bd62cc270dc6251c3542be34990aea03f221c80f409b8e5e026a822c5952089365e1218d96a38b1a3c8e251dd8eee47728bac38322e926562fa8994a2bf1a248af4bcd8bf22f32737c58b1cdd398e1b78e629bc3090c6f04fd18d063f42829c51b25953fde28d8ff69ea3068c7a840618586018260dc3971835414615182ab183a1ad43e44e3d885238f271fc36b1c7e0c9c38e83d3068a03444da89e912f641446e08c9515aa164c2d390531132248c55a84a50ae61ae297fc0d90c723f5297bc09f014211ba97ac667256f))) (q (q (ReplayFast.packedGroup 6 0x42fa086c10d01c2088c11e872d11021e942c181350fea1fb415e8d910c310f0e73d88850bfa13ec5e8804c847b08f415fc73301c108f63fe80e104461ffc68a81350c32188c11d921726f1088e07082230e5a08f400f8bf5002e0564679423d821a0384111872d02ee17cc91a82bf078608f466e84ad1cdd0f0e396809305162aec1e342bf81c2088c396810d02ee126c2f9923511020aec0308d3683fb07ec0fe870b101a0f1a111c3c3021a0384399801f19e6056400b823f051e4abc3ff87fd0b9e2aec20e82e3078e14dc15f888504460e6413d84e9102914de00f8b950a261864310864902b221d21e1c0e10e6603842e78eab02ef056c0bb8ae2821b0384086872d168a2fd41e180950a6d2fce38387f0978b361c30e4b9580de36125b6ca8d0bbe29da5a2c0e1021a1cb41e187a5026a1c2431084d722e10f0e08683c301c21cb42268aba957314bc32b829103124182086cab901c204341208b6c95730f0c21c83c3021a1ff43ff8ab902b62b8c2978d87207105de0bb8cae821b0f0c070810d087a10ec903410d81c21ccc3fe83c301c22aec3ff810c9577086c4ed8af10e15203617787b687971e147ce43c3878603843968bc5079514de3d289e68797038439683cb0a6e2fd477080168a6f1ff48d680e10e5a17cc24d852f1d2a133410d43cb8ffa038439683cb17ea005c0ac8f6107920f3c0ff85370312187229bcf4d08450f2e3fe91ad01c21cb42f9849b079612b411e86210f4e054c385865705be14fc29b87f08be7010c022870e8937186430e8159043612b402243cb8ffa14bc070872d0e1e1c243d38c07052205643ff8d8707950f0e070849b0ffa46b41e185f309b6174c1c3835b101a090464d920d0e1117ce070849b07861ffc2f9800f02b2481c957828f047e0f1c1fe8b17044517ce07087fd078646b455d43c381c2126c3fe91ad0be60f0c55c8b4516db1ccc68a4b45803e2fa46a4823521a614dc26887d4957303849528c9b0c2b135c55c43c38ffa46b430a83c301c1185607087fd235a4a9439984cd0b9d17ce0708ae30be61ec495284d10c291f9e2b2856118a117ce24d8ae301c2186430e8159240e17cc95285130ffe4abc11f807117e6088a2f9d1d124160ff41e3449b81c21f9c24d87fd235a326c2f984db0ba62d144068c4e968b14bc952913f095e14c432b8b6d1b3e0a4257bc019002e40aa24dcae30c32126c26d87b10aca3144815449b95c618743ff87fd02a6056490391d1078e126c9578abba27e174c40685ce90eb126c95747e78be6025c04a80e10e6613444f3855f0fce1ff48d68875003e2bdc5f487d490eb326c55d47e78be603842688ae30f62185404847b1812e025464086188c2b09046288d1906b615948d945f381c21ff43ff91ad172a1ccc2f98d87078e481c2e7828f1d5517ce0708733001e054c3fe87ff172a46b490385cf23a2133402283c709363bea2e7c70f0e120bb43db4325a2620c922bdce9b151d1076385823f03fe4acc85f43c38e663a641208d1906b61edc1c6906684df0e2c68e421b8e1e301c38441358aca158438440e1826a09bc34180e1042b113c7e1413584de20143bd813510ea19fc07041358ffe1ff413781350cfe17cc2ea821b042a221463d8ecf0af6348c21d83c2842b04d413785f30cfe31ec10a85d4843705640d8800e842b1ffc3fe8e9f0b9e040c86a92a704364d541e34135842a04d21e1d0d3001e46b41e3815902a61ec43bc87e6842b09bc4428439070e2e9c1ad821507861a04342927c87870e1c21c826f110a10740ef85ff0af6434c249421585ca0b7c1e7849703be24ca09ac26f026a1a0410a88810bfa1ce42c5881521d63f12191c323078504d610a826f0e7204d220ecc53001d0f0e6918b448727220439d8c48842b1dec3fe826f042a196434086850d9a0c8c6f4937086470e2c5fd42158f621ff43bd826f07261074212844b26de4da410a924b26e1085613787fd26de15fc2fe873f0c2a056c1e18323253e15841198619042a364230ac61d0c422fa42b084f2883b09bc3fe83930f62003c8d6937d27050c8e2bf85fd0646107430a900709e54e0e3bd87fd26e21ffc9c19374a6e34dc454e538395e641029bad1e326e94df61c5821f1bc602a49b4929ea68722142fe8bd11cf64d0a3f3c95d00e63a0c3f3929f26d21b3288dd11b14394dae9b583c6a6f71c7c62f5375952a291c6c68a32a6d315fc2648c81064548fe91f8a40a6ab086c945d35509354a1e2c186810fea0c6423f8d910db949d618e82b105760f1a926d33900e548d66c8920aa3a32b8c147828b2416023a8e3ca53230f296c52a8f4914b12d161c58b4513b60d7220dc41b14e1446e50b8f49143141069268a628b7341d4234439382b211347b08d91251509be13780e50d2603847c087fd0ffe0e4c08688690bee48d442c4517887e21621c9c6930bee145a086c0951729039613780e5021a0384348869520821ff41c986cd0bee3ce4220835d06b6174411b82df009a163440385b8a083220c1c38f392082275c88d5041862611042dc502b808a01042ed4e95812a024c0ac808d047a0a44298902a821b039421c826f070e2e9c08189d306b63a5434885d124fa043417283c7079e434c30b84bb095d3a560728439070e09bc5d381030bee3a7c63d859f002d03963fe87ff0ef6) (ReplayFast.packedGroup 6 0x44b2627c0ad189e2a2442488011535313e2a68693154a19640568c6701ce39a425f8c2d096211541ae90cb06fe1d04302804d09f1153662780ad0a9a295c53391cb1515313e056854d0d26185c40082a48c2f196430b454d8f5e114442b8801112502b63498aa5015a313c5458a4514ce1f2c55483a10cb21a4c53a8e7d0b1e0b1c30385c3000f2a643aa8a930f0627f44c7920f0f6630c4003805f116e24d447f82890a99313e34980ad0cb2181c6274cc99c4e2b5c7e786b891b7236c56a4c5381ce236c8fd4c4f954a0b1c554823d1872138e8f684e3135225bc51f8c870eaa28e451b8a41147634e437c8e3326ae31dc17f899b2681138e8f687550dfa30b479887b30de2138c4da8a4d14ba100c193836b1bf5138e104858f1d4a2b2c6e98dc11c4e294c478822d15a908f68f682c708a2313c4e2898b151246f45398a6514862a4411e92ff1b7e171c590836b0f664c2462a80e709c628646908a2e989f47b462789a912de28fc64387551472290451d8d390df238cc9ab86f718ee130c63382ff18c6266c45780ed15a1313e8f68755185a1ecc61886f1096e2b1c5388a6f25ae297464a8d5d18ee15cc457892109892b1e37e82090eaa1bc461887b3185a0e842c78ea51cd2319c20184ef25fe25a445780ed11f224b473682890f0e1532277c58f185a12dc6188a8715da2c848a48d5d158e15da056c693015a13bc9858a4489df02b434984ef187346f45218aeb9b822952277c6590f5e13bc51d861798ce039c62744ef9e5a1bf47988c2b1cbe3702056c0ad1532291479887af1e5a28c2056c4510d321a5c0568715187102b63d78693154a0b1c32c91ed015a27144c58a89237a29cc5328a43047a36fc988836b0f6612fc98484e3083a28ba271c20f1e3211aa056c6590d262a948f684510f5e215c44984ef015a3c4220ec73718a502b632c86930c7211443d786990d2e138c20e86a3015a2e2c172870d097e185c734918c8c2f16942e18cc889c730b422887af10ae12c4228882b15d640e427186169e2329bc15b858f0e6e08e42e184bf0e1913be22886990d2e13bc61cc41d18721a8a664c9b5147625a437e44ef8f5e114442b88930d262a9427784b10cb21cdc15b86b90ade2bae57588271056332478842b7947e3cc45154295856e0a522a6c74d0a9a1ba2575cadb0c262baa788d0d11e213a7e08f89d49313262424a43098612302c74f50c18476430285fd0bf0c4145c63d592d2a2af1cbc067513188aa497a88fc38900963a3287dc311233143760258fc4a1af1c9c51750d38dee2a52737ce6f10bd432e22a9156a17f15842568cf2a0cf478c40d8d86a0c33e0c0d6885e97730e5c5dc504b80de143c046815ca073114499c502ba3a2412a2a6c54d1fed401e29385210d713cb639b8f2c9f871c8c5214f8d8e823e32788cf1124993ef65218055148d3e061bf835c9e9b224c47b427d862e086413e4d379a6e291a755c4771ea9185e34b86991d561144173815b07920f1c30b922705213bee18b827d05821fc2755c017051e46dc1e34cc999920f2274fca8d14b229a47428a468fcf1a4c04b84db223e1f9a74dc72315353a6654d8a3318be29a274ac7af1a7e39be42a84471125361e7ce8a9a9b0b21c47824d5d8eaa1efa69bca5918de29a24f1c6970d32278a30ac6150031323e0e98c8e995f1d7454f4c818f5a43d23edc4e70a2633cc03787da98a708e43864c4f88aa48ea624c45521ad1f9e4078c810fce4c525e2c93306c52b8e34b869900312ae600a8019007d21d634b8ba0857f1cb415f481384760e2c3dbcc4d1a39173e09a84ad0435085608682150d32114c0ac93531f023f0c43084e907920f3c5e281ff1e9913a60ac838188a6138215fc7a3217d085608680e10f6e085422784e9057e00740ad85cf17160f2434b90cb19e2218487d838103f913a62278d19048243e40a0870b1026215a15fc2bf021a038427486970d4633c23dbc10d01c221b421f8f8121ae1a5c678441d802e46dc3d7841c8d471ebc04784cd0e11173e070810d0a6e006c0ad8ae3002a18843d6850d19da2ae229bc4511a7d13a608680e10be608fc55d8d3f003108fe3d684d70e11085610a810c83fb2e546c39238821b07f411f8fbd0219138604989ea847f07f4070823f0e5a220c0868b450436138426986a689c32d14270801710e913863d3831317ce35743679334847f043411f81b501c214dc04980950f6e1a8a11fc7fd01c21ccc070810d168a2aec903849b05c6086c0fe87ff09d24abc11f83cf078e184c30b90d30ef24db41cc84e104f513a6070810d168a13a20fec10d01c207f43968b450b9e2fd486e80168b9f038408681fd056a1cb43ff8b450ffa2aec2e785f3002a30e624d8b8a8b9f1cb45a28abb003a00642e787a709360b8c44087ef1ede4daa5a2c5670ad61c220fec7fd03f91a8e399841c847b29cc8de85c283fb08f408680e10ffe14dc39981fd012606d43db841c83fb2aec00b92af051e4a2c0fe453781c21ccc29b45cf8d4e44fc10d45378a6e08f408680e10b9e2d1404986a309362aec5c5913e968b038411e810d240e05640da89eba6b20f3a43ac685187200542f9453781c208f4086868509d32aec10d920709362e2c75542e385c60b7c385449b85ca0ba4385423d81c204342b589ea8447023c04687b70e66)) (q (ReplayFast.packedGroup 6 0x175426587da8957213434b8093012e02b469f87af05d612ac3ed84d31655213634b821f0126025c0568aa514de29cc52690e514e21c7456a822508aa32d452e8e3f0fa628ea34bc0ad22e208f4228821f0126025c05682951a6a216460382e91d56224a11ec451015a21644158696843f02b410f823d22e2466a11ec0ad22e21a4c11e85bb043e2a943038aa91c96163c8f187fb109a30bc40d929524e61e0c1d48af8909b163c8f18ea5058e2a6c5008a8d2386468c4c0878326be2b6a11ec23d015a45c211ec21f015a1a4c30385bb154a0b1c554823d13c6213422d8981958e212454d484d88a2440a11ed3451529087e2dd823d015a214410f84ef909a295210fc5bb154a1a4c11e80ad10a22aa410f85bb0f962d6c16380ad09de260465a8a6289df32d4530423d815a1a4c428821f058e181c11e8b2d14ce29942dd8aa5155213ba596c45111b7219c42c44ef91b613bc563cb5b13031e0c56a8f270dfa1d5461881ed0f82092415183031162240c97f88e90425236e2c78ea516b627d452088db158d2136049809725064b4c22a884c843f16ec10f898115c729544009282958b0d6c90d8362930316ec5528693043e1f2c5548607015a116c4c08ad5044a2b1256dc45b189d2b1605687551b2611541b184ff09cd26062c78ea5058e27d45438a53185a37043aa8a4125a6313c3c0935e843f1a4c2dd8aa5058e02b4303821f151608f45228007953227f44e4898f0b1e2aa400386670cc64c0c55a40078742163c00385c2847b101c34b400795524c44003421f88a2116c2c785bb0d262a941638093012e181c5548b5b1d4a26043c08c0705d23e7c5c5823d11b61bdc25f814106c60f3c082821f025e04b43a0858c957f1bf498190510425278e2778a8891b727d461888da930302b496948db950e290433386630f664bfc56c423d8b7608f2428c7ab15cd213660387d386c60d6c1bf8cb902091a8e65d91628d2f40ac81c8ada8d2702b4872461787aa2b5a255c01d0e260afe256880e815b1a5c34c80ad15c6005400b84ab01c20afc01086171022260460846178ffa12ae34c8697015a2b8c00a8f530956204467890ab2126267c6dd8e531de112ae05686970d3212ac4f98ce5002e2b8c00a8929123e00d47a98d2313ae1a4c4d1865919e242ac4008ef10c2e2cb44cf4617864e177c73e836b07a638f47ed834518ce39a406884c319ee03bc21388d120923322272cef1167e3b8a255c0ad0d321a5c69189e3109a214c85a4221807233da067c6370b1e344c62b8e6918ce3a9435c86bd0a8e2afa056c0ad019e03844368f04819f02b43498221019e1f2c25585a92335033e1108693154a02b4223865909ca29bc35180310f5621c418980cf14ee1fbc3fa87530ade185a351c69309ca29bc1108a71015a116c163860714e64b5c38e8ad5231a1d5437e8d5d096e1f043a58249053a15cc808914889cb02b478084e48c2f207436083d11bf113963498221154a02b4223845b058e19642728617138a2a2494a8a9b15222aa42c78d1318ae2c846338abf0d79185e30b871d1865185e63380e718a63fbc46d8a9489cb19640568c6701ce219c22386990d2e42d2255c867088e10041e382e910ad088634980ad1b0a3c7c110829596d629ca110c0ad1e3e361430b919a83fb12dc39285b720bd02b605687ab03fa038463e872d200107f60568693044207f470b82a483fb07f434982210f962a9432c84e50d460a545a18c6723da13042618b5b007a163c16387fb017212ac3e9863707ee1af440f900710a2344c62b8abf831e04245ec48518c6e31dc97a88bb07d622ba3e9c0b901ce0b1c52c832d08aa2ff41ae80eb06fe2872255ca6114a22a342558bb3065a20c431f8ce08d471394110858f02f3470c0bc8dd289cb385c05642f19496370451c4221815a3fd41108a8b10922a7a110c0ad1fea11440fe86930c0e088453889e9058229da110c0ad1fea1a4c0fe8aa50f761964303822108a2163c5ad8e6918ce3a94178934523da0b02178c0e7058e29a454a8a8d18ee130c38c8c3121960d741b18a3306ca0dfc1128f5b18aa2872160c7190fa5088632c80ad0f761a4c55281fd1fea163c1638b5b1cd2319c75291ed04420b0431b83f70d721af480385470af2063c56242c183fa1a4c0568ff50cb21eec5528b5b1cd2163c75291ed04420b1c5238a69152a39f4261871918621ecc02f8ad7127a2ad42bc93508443163c5438a3f14c22a342608abf0ff60f143b2876306560ca456641fd8d2602b432c81fd1002455c5fa86a304422a941218b2f097e0a5673482a484431eac228815b17160f2416e8f950b0e1fc40308533201507f6056869722ae2fd4351801d03fa088412184551c9109de53a8a3b1a72289a110cbf50f560c4411c841d044209dc272845521f60a543f842218f56257411082f1058221443f741fd803a11440ad803103fa0b9a69cc3d31e8534167988a248a9b0c0451940ad815a03843d787331da902b62a680ad151621249a34b6ba52e304453b42af96d60bec60e82ae989f163c2e380e7058e11541ae836321960d941bf822515aa47ec5318a17145a31dc63581cb01d60c0412c86351a0a42141548bd48a9b1a4c2a68aa50cb22aa48f68c4f14e225ec5378a7325ae29748c68c77192a35747198755096e15cc3e084c505fe) (ReplayFast.packedGroup 6 0x8f452c8a6904ee204422b885910be1f643c0858f05262a940bc8c530c0a0a942588cdd23e23172152ca950e322c342794277952a163c4e6899314022a6c87b87b50f061c742a186f926ae199a11fc23d000e0a94003821f015a08fc13b87a3015a217c162c457013509de4498ba110b2115c1628c110c6e3d4a11fc007047a2a94056827714d21cbc10f80ad0f46217c22b8811047e1a5c2a1842514b22a344e689931402163c5d684e3064e0cbc19686350c72313c7bd8a331baa389c45788b32676232c25b86e90b6a1d4c06d8d0705e60bd43f88ab50ade2cb234bc37706d60dd450e8a4714662e7434b925c89c729a452c8a8d139a264c500858f175a0cb46df8c5d1f9a12dc99d8c4f115e37545194277912643dc5d08c9c847b001c10f80ad21ea113c42c88930f52236a097c15908a60f22096d3530479001e0568cb5025a09dc3e580ad20e620045228aa50c0e2a645498a7515162fd4003412d843e02b4271812d14e6421c5748c98825b09dc2718963025a04ba4c0cc310b1e1fec196832f06ea37547e6805f127a23c48bc8e9291e315e4596412f815a2ba42718ae2825b138c056827712c62ba44788aa521ea1e042b4855f10022aa422786f9044a05041b180e7138e0e24096812f0e8213ea4b1c0ad043e163c48c896310023c5c84384571b8242aa4b1c2c519a1246687a844f210e1ed2478c21f015a24644c044e384ee2a9410f80ad0c0e1eec4b184e314de297496b8a71149a38fc38e8ad511e2150c38e875b136a27a44bd87bb231a1d5437e84b726f6266c7cb866691e31ed496789a289c709dc056896305262a9410f860713021c744f185430b1e2dac5ad84e314961e0c9ab87fb065e0cb444e89312291138e552827712c62604056821f0526278c40086070a86163c38e8b6b16b61e0c56a8f2726ae199c2718a368ccf1fec197832d1e1a23c2271c6070a862afc5ad8b6b25fe1c743c1875b0f761d545c585630cce138a478c32f065a226400688f1126a147c14283a915712afe38e8983137a29445768a610b1e1fec197832d15aa4d5c44c800d11e224d428f828507520eb455ccdf70459278e3dd87b510be115c86d91552156005455c80450b1e3704778858d1b160dfc30249818b1e294c6e088011481258e13b80ad21ea113c3c0880112c628ec5378a5d14e21c7437c822502820d8c0738b3114220e24958496384ee20045528abf13c6258c38e8bf5158d258e5528277043e113c3dd80ad21ea20044f18abf0f021c743da85430aca2b54112814106c60d940738b8f0b1e2604633871d25aa2b54793875526f6158c4cd896315692fd63aa856293c72afc38e87bb0c0e278a55fc7bb043e02b487a87b50aca1e045438a631482260455f87bb15512afe97f89c1130e1d6c5c54981a5ea188c8d749199522218c9a98ae913e523b648c88ec8eb70bfc3ad496391d22afa13bc0ad196a02b466b898104ee2b8a162c45721b645548ff4277930209dc9868a5714ce087c4db8a3114ce08ec6278def22a2258c50d4277930209dc1628a5c965b199c633818f0d810b162c7829590020bc213bc21f015a09dc1bb836b06ea0a5422b88011b62313c778429586ca217c3d6927d052a443c1ae80f914110a566d88b2d141509de4c080ad19ae2a9410f860704ee2fd40c5845710be1e0416282951865314e07c8f8098674bbc62a818b18661c8c6168d5d1f3a2be42b98ff7050a3aa2619cc5514de1c8c159429588ae062c14a4b2d8476454214acc5510be1e046298b2d221e0a546198825144d315601e8039210226d2596cc3312f628ec39183271c722cb24b6c0ef12d9314e5378c338b1e2be45ecc3ad0ff50b168dd8a5112e626b44f087230eaa30c46ae82c50f8215cc8878c63262228da13bc981015a335c37985430f5a217c2128c33100209da159cfcd16b64bbc37e8c2d18622eb48238f6a84ef2a941598bd9189e09da5ecc58f1d4a313c6e08a2117b20c040e1846c989f08ec8a74c33954a4bbc8dd8a5112e626b452691f925ca36fc7e68bd9096e411c02f86671256131c7344bf59346275c00a8d231ea6006400b90ab15b6163c5ad8ea5167e24a44a486fd185a2b146df83011baa081c25b84251fa64d025ecc6fd208e1c8c3aa86f118624bbc2c78fcd17162b5c3c48ebd15692e2e3aa8d5d211e1f025b5c03d00723ff44da4b2d8eaa35743d987c1059a368a56dcff913452606056821f21ea113c3d688db9dc233c2428c2890e9d1a5e11a8d148d270a5486b8a98852b1c943918a30847b1eb4678421f843e1a4c070421f852a2a2c10f8a9f047a16a49a4423d843e02b422a885910be1eac449421f815a087c22388da843f0a5411e8a57015a214410f8a750126025c53392d308aa1ebc60382931b66203c4c08cbb19ba12b459580fd143613dc026910112c62912255c3d31bb50afe2f48a50852b02b48b880ad012e1a5c10f84ab052a024c74a8e6f05263d3465b8c0722b636cc4078cdd057e260604b87db2262023a15fccc5057e13dc486804c909b361c31b9066852b45c414a44ab815a214434b8093012e02b442684ab11ee219c4c092d308aa301c6d9880f1976337456d8a9125a61e0422a8aa90dee12fc59580e701fa271c8808f8c95b7025c04980ad0d2e213422a92d3180e36cc40784ff0f023e724c0c5dd2466)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefe5608c1100aa1d5c39186fd0dd20efc159cf5919d109de0e7846c801f05dc67880070d06003a096c177000e1a0c13b812d1aca21540d6823f089e40c2096c17704ee04b415980070d06463c056935b08450ace003868310ea327442a412d82ee001c3418fd10c8e21641598af1025a2cac94485651a4504b61598177000e1a0c09684e3052e3e9c4008ada89c70acc0bb8cf1000e1a0c3238fd10aca1862096c2b3000e3f440bb868310ea04b427542b3800e1a0c42c86471c3d04b60038fd102ee04b213bc177000e21bc439886515360acc54a878304ee108e54d8a950f061c744e68993140229a43038a770b1e1bdc26184c10df2108c3338a5888472a6c54a87830e3a1be41128a7718961bdc260858f139a264c50080070d06113c87a8141235a1ed47c183630abe2b140828a47071217fc0948a331d321b6478a8759159d0ace00381770d06108c1de800710ca29644378a9b10e629a41598781109e4cf41938a47221e28cc39491e318bd0ace003868314ee312c52c8a9b139a29a46c0885f1022109474d82b306ea313c519442382ee001c4328683089e43d43d68ee1102105de003868302ee107e22a885886ab487c6b2426b8f5e21520bbc00710de21cc4328177153e2a64533875704d60c268468a5684d7001c4328177153e21bc1358a988527001c341861d217e1b442e9417788aa05dc003868325a61e0469f886510de47dc13bc0070d062a6c54a871d0dee12fc6b94177800e2194439886f02ee09dc8588293000e1a0c27742938eae20bc930805484ef001c34192d305da115404980970fa505de003868325a60bb4174878108aa05dc432887310de024c8d68f5506c60f3c56283d101ce050c0a98de308460a6413b8a93153e2a645338a310eae4dea13bc277052629cc5388a270e3a2c52149c5e10b1e172401e8b8f1f7a48fc7dc84c104d61fec40f83c513f20ca47c54277940229dc4c98a9514d22a6c6258a4714661c7437b8fb9098613041528c65249e37da135c0070d06304402a862307a240aa10fc7bf25a23d620bbc0070d0643920aec1d3107102b634c8cee800f05dc0568cef043e213c0ae800710d205dc10a80e1015a326c662809504d61f6c7f58cf284d71ccc26688130fa9087e0bb80ad259d05de0bb8007042a038410f80ad1742006400b823c82ef05dc00380e1043e213c39989e6847b0054679880f002a412c2894177800e038410f80ad10be1eb400a8019002e1ccc2f9415d815a001c430885908ae057400380e1015a21845d0821f13ae2c0a0aec007015a218442c80e119da115c57d400782ba2a2c0038a9f0c6e05dc52b8fef153216a45b48a66800f05740bb8a571516001c056823d206234d442a842510ce299c2678b2b01fa286c742930c847b0574003821f015a37bc0d68d35210e1ed40819113165634648a28e0c82ef05745458007043e02b487a823d153e05dc3d49348847b113c42c90f50d2e43d46f78919030f444c89c415d84ee02b4003823d206234d422284e321ee13a41498425012a087c64d84cf165642bc89d80fd06aa14342ac84f7009a057430e86230a5e107c32b877f030e1fc41358351061105760268143239226640ae8f6f0fe209ac1a88e791a6d13a604a84db0fce1434857427789c608f400380ad089e43d442c8f410f5215942b4855f112618643108b2b02a603f432b853b21ea1e047c68277044a2432271c23d000e02b457484e3196a1f6481888f71a6a109427484ff0ac22cac07e8801237e47043c18f9c8fb302b411e844f21ea216434bc56509d320a430c44e3847a001c7a084db0f5a429459542c58bda17a450a423d800e02b410f823f02062cac25f81ad10b234d411e87b510e20b143c08177099633cc0ab8045228e432437b8b42847b02b4003821f047e06b41628d35047a44f48898bb500d22e8a23bd33f14a906b60d881ad217e2caa162c0ad043e001c11f8d35210e1ed489e9113165634646d9913e847f005457b4177800e087c056817715ee0564274801f19e505e69a585b0825f2fb49338f8e800f05e4003821f015a04bc2228bdf10be21c43c087b50aca08fc13b822509ce0d8a11fc179025e02b45ef8871088a217c7c18007235a08fc112878104ed0a965b88a9a84ef2aa437c8e4a847f11148348140825f05e4003821f015a08fc13b844517be43dc3c087ad025e0a945448a551ca6290c5a484e709fe2132152c00702f202b411f90f70f5a09dc7f7821f015a2f7c09784451ea60a945a481ab19c61872152c75714a23efc51f412f825e33c213bc0ad02f208fc003821f14ee11145ef90f70f5a20440978a59175e291c1bd910f18a60d6c302804d0e061c1c2c6412f888a056409789eb048211da11fc7a310e221520bcc007015a05e411f87cb21ea113c42c88930f52087c0568def001f0564229800e847f02b410f800702f208f422b8def0f5a0b1487b423d90be21643d1889282f305e411e80071cf105e60568607043e001c11f8a77047a2964534827702f21ea442f84250a861eec54a858f151a2a943fd832f065a138c31a86390b1e1fec196832f1b8229a44e6899314021c644c082a5217a1bb43b08d9c854b12dc152800d127a23c2271c9cd1326280462e92f5054b12dc0068899126a2ad47fb82850f321d420bcc607015a087c003823f14ee) (q (ReplayFast.packedGroup 6 0x1a5c39e80f6824b17fc2fc826d0c06012c003803301ee1a8c94f84bb1322186207bc39700960c6c2c38c1309ee12ec02140e581e60e5c025813d17ba03dc5dc80c901ba074c40084ef043208c41868125047214d400380e5006613e211cc125043203cc5dc81d300960e5c39b82390032323229ac56509f33f1427c858d0a6a09f403945658e7a1cfc34b412581e62ee40258397027a037410c81d304620494022430d8bb2132c186421989de03cc5e386a109de012c07980f717ba159400380e50066086418a80730afa143427e853b0c31086635080f300962f741cb813d000e039401980dd01ee09ec60d81fb00860864264916d00e51a8607b804b0e6e134427d857d00e6086418a8c1a8acb0ccc3bd880101e6012c1cb813d01ba03245ee86830d2e0e5c025831b0b0209ec60d84fb03f6132402144ef900203cc0258397027a03245ee84ef1b52159c2ae873d0e6e1cfc01984f50962159434d86968acb479c3f585e90b6a16445428a8314fa3d2453f44ef80960e5c0798bb903a608c45ee826d024a13ba118c2170462005a277c04b072e03cc09e80dd008604e2136c6a1000e1a9a092c9f7003103ce07e80f282471a6c2e940f7872e037c0ec8d7081e703cc277873f00661cf407b839701f209b406480df024620043ea81250aca12c43eb91e70836178432b85b4824b15fc2c28d23088204922b2c04b01ee13bc40087d50e7e1cf407980e709ea12fc2b287d7a122111434690448fab09b406480f309de1cfc34cc0330d071cf434b426d81e613bc39f80330e7a03dc0738397009635c440081b903be2a942f5868304da1a647f78a768d333ff484184bf15062c041fb8d2b0d8500ce00380328d2f2a942f586570d2e16ca341ca81210629d232bc5910b1e29b22f5ca89151a2c0460844ef81f203dc1cb804b0d06195c2f58d23099203d427745eb872e012c2f5468381ee0e5c02580dd01be048c34c80c10d0613e42648d230bd70c3c2f54699803e13ba341c0c1097640ec03983150d0503ce07b839700961cdc11c80f31a46134427d855f173503ce39b83970096308c07b80f30362074c0468d71099a037c27d84f90a6a049681d910500e503de1cb804b01ee1cdc6118125012a1f5c3ec903a824b012c1cb80f70e6e08e40928d2309a21a6481d8ccd0faa0d4234cc0f70e6e012c34c8758847308e4187827a8fb303cc04684cd22d91f5e09280f70e6e0e5c0258c2302560d443338d2301e606c4046848f099a1f56130870e8eb31344368c57d09ed1a6607b8737072e012c61184bb24b909b653f8a89210629ca07bc0f7072e180c2ff81250bf204ac02586990eb2219c3688351000e1114247826d0fa62c0490b47d3953e29dc5468a830eff18941dfc65b077d1d6622284928da321c458c469981ee001c2fc85ff0bba039c1e884110d3229dc546908315051a66580881e81ef0e5c09285f90bfe039c07b869906a20f4420887eb1f42225a34cc0e70bba17fc2fc80f70406200434c40f782560e5c025831b0e7a306c341903b042e080c2fc85ff0bba039c07a8041100212ec34c804b0e7a161c07b84f68d33106c3f5858f0b8e225c73b919716fa2a5a34bcb010c4a2a0a341c27b06b2123a333c09701260c3c13d89db091d195e1cb804b1ae213ec27c81d90a6a17ce81d916700e503de1cb804b0be603dc26784cb01f601045e78d228be70e5c02585f304f6363c07a82371a46132427745f3897e039c3ff831b100215968f38ffd0837106c53c44ef808213a610b823304f11396258853d0fee2aa43eb44e3899a2ab2065c3710656032c1a343bf8bc233fc8b486b909623b2a184c55f0ad61b7a14bc0b302de2b32149c591150909ae070823f8cfe0ef211ec62d18e508165278fbf1479003e2f08a5c800f003c003868310d6038443a826b042a08f20bbc57f1a85055e00c90ac825b348c4eb84e4801f001c341812d02ae003c1028a98801f04b400781570f7608fc54f887502ed08fe43a80070d060a5a0abc12d000e21bc54c8865153e055c0bbc177152507f647f828882ef1e0c3ab823e82af04b40038865153e21bc54c875710e6299c00786830f5a217c2278308815b1d5c61881fd0dd1003e09681771bde02b4096800710e6299c4328a9f10de2a643ab800f061104b60038683231e0a4c003868302ae0efc0968855243a138c311922889c715949518006877f05dc0ab8293047b001c3418859015a455486d823c8527055c0038683035908fe0038683232506b6227885882af0efc0bb84e30526001c437868302ae418411f85f11dbd055e14980070d0613a411f81ad0356055c5958d19227d0efe271800710e621bc09683bf149a297408a8a72877f04b427183bf09dd16a65128379141d13be00388730b1e21bc5328977149627940978a6512ee26c452587fb065e0cb461684b715a10efe09684e3077e001c4378a5507b2205c8f1881c877f05dc09684e309de150c3ab80070d5620741ec897313c20efa277c0070d5617843ab881d128a0fb41ec8973135a278485591bb031613ac45784ef0f0e1c8c297cc791a061efa277c75718c622ec3c48f590f8913ae3b68ffa89c7138c003886f09d62a444fc812d0c0e113c16044eb825a1d5c40e83d109d61e044278e01078d13ae003868321e9138e00780070d063202211c817242d) (ReplayFast.packedGroup 6 0xa5c4f989d7165d055e00a89d7002e0064691829702ae27ca366c63f262d05fe1a3834302de0ab48044157808a05fc3c087850e1a1cbc0ab42979a46275c59b82968b7f401c2d84297806a2c44890424b86520cac44e8be325b622fa01fc43906c500d600389ef0b22092c408812d1dc63db400c8017002a00fc6f7800713de092c40887fb025a3b8c50187210b7e24a448f8035040e18b482683f30b6212dc37382971045092e00c8017002a00fc6f7812d1dc61c844008ef106de092c78d44ab8a0a1832096c4ab2242001c4f78591048e006400b8015025a092c3fd4305838a0c12255cd2313ae2cdc00b8015003212ac66380208957348c4eb8b370956005c00c8015008a275c3988ccb0e1912ae58889f2864b162c39e84fa80d3348c4eb822300d24482111c0170032005402289d7139e27cc00c8017002a088c588423d86361cf468f4223884a49b201fc03f2242005c00a8019064a008469189d70f0a05fe6608362807f088c7a985fd0032005c00a86cd12921dec00c8017002a00fc6918333047a25441ce817e847b001c4f784ab13461ff411e88108d9b1b344cf8017002a006469189d719e22c1c49f89b71de11b3669189d711b623c41118f53110a26ec19287fd0e661b32478c2230bfa3d4a111c0170032005402289d704462c0c4f942238032005c00a86f30446001c25586ab04da0c94478899d0f6a33b2478c019002e00544e58f7d1035088e00b801500320c940109121044627cc3c584ab1346310c89044ab8bee12aa46dc387109f11141b044ab802e46d2192c019002e005419283871b150c9600b8019002a12ac022803f064a268c42780e110ea17dc35285d2909f275c5824325802e006400a884f12a2348c4eb8b071de2011446d872d0649236e46d858f002e006400a8045007e21d46048f5291b703844f7801700320054022803f0c4a3d4c43ac5fd11b512ae69189d7160e3bc44cf884f12a2006400b801510d2242c12584ab127d213e00c8017002a0e346c545bf909e177400b8019002a00fc69188751346178c4a888f10b7e30f2478c84f10ea268c2f1838d12a1236e39c8f6490eb00642ee8015002e3502427c017002a00642ee8d41241237ba426c58b09e920e63378ca0905f062432a482d8c6e2a8a409c5d10366086a407c5f70fcf134c39985d3168a086c0d985d68fb703542d947d987a2413a3ebc7f906e20d12100c353084a23cc1e9832704060ed41a2827f0192080490841e18dae1b7c0c181e08fab03242d947d38a0a1e5c3a447cb910a17f45e846d18e4e417a353c55d0f611a8e4f6800714091a662c8904f103616c4156816f0a522294466869901b61a8619d87fa8d3302cc3fd461787ae185a34bcaa30cbe2a0a341d0c31a45199e2c78a6e8bd739fc2c6c0070cad161e3168a4e8afb1d7455145658eba2a0a29ac589270113e63168a6885c70b8c5f344ef9cee2932272c6890dad13765519299108112b611b890c890729544d58a52869f1da4738430d992e120c6f9427d893a1312124c6eb0f82266c15182491b3908e65808a830c4a2a32118cdff06be0d74345868713b507ee3fd8f4f06960cac0b0cad107ce22ba09bc65b0bbe0e7461485df071a196c3558c6501ce354c3018d47034e120c0f341358e6a204a092c4ad01ef04d428940f3836609b2072c8a71256163c63285c319ee0024263404381e62e7440080e50c0617e411885ff0bba03cc1cb804b01ee03242f98d4d0372074c0218137024a080c0fd831b182608940638239174e058211cc587003a056c3e582390cb2326c27b84dd1f6615a441687f0847309f438c823884fb086411cd25b0d7a2a1a10cc6f90dd61e0476641fb81ee03241cb80f301ca177430185ff0bf2012c6a681b9026e04941018aa903f62a343e980070dda46942d786bc83f70e5c07b80c901ca17fc0798d4d037217e42ee81fb000e1fac31b881b0d7a1d9c8cb41fb81ca17fc098404381e60e5c07b80c91a9a06e407286030bf217fc2ee8043026f1cf401985eb026229dc541862516e504c65808c0a808703cc1cb80f7019235340e982310be6012c0728603024a080c10b804304f60c6c1878aa9026226740488f7d0dd504c625d81370031010e079839701ee03246a681d3046217cc0258043097604c44ed813789921b42098c0f31691049607983971a9a0d442458c1a81ef03942fc85ff0c0617741cb80f7097e049418d8c13044a04c453a8cfd14e104c60988a9f26c62a2a098c58f026216cc38c925a826316cc37d925a824b1a5c003841b0fd6163c2d98e690c6e469207bc0e5024a04c406e82310bf217fc30185dd01e60e5c0258699043209ec60d81fb176a0d3c07b8889187d04961188137024a03942fc85ff0c0617740798397009617cc6a68699043215f427b8b4909061392118c0f3072e037c0ec8d4c826f03cc025839703a604dc07285f90bfe180c2ee86990432306c1a78443191d086634c82f306361a5c554800708361fac2c793670b6a12c42d984f7252a18dc2b792990f8d0496079812513ee0052092c04b072e08c40728603024a0864003803301ee1b34079804b072e04dc1878667069e306a10cc0e50bf217fc301868300960e5c11880e50bf217fc301869701ef0e5c025827d01ee01ca092c04b072e08c407285f90bfe180c09885f3024a))) (q (q (ReplayFast.packedGroup 6 0x1cfc442919715120e6c54e8a73252a0fdc62b84b10192180c3998e771cd2039c25f813b0e1213cc0e9855f0435043653283330e7e2a743fe8a9b207a29fc0868c3d826a49e24e9c38d111d25f621f8492911f180c760473f8c061cfc1c68ec08e7f001c53f8861153621b4532886b1512189c7a3439d871a17ec6ff8ab10e7e274c1ce473f8bf62ac426d8dff036a3ce21ced13f0ba23462186c30d0e7e25f2186c6ab073a223c5b3804b061925f650c897d01c2384c53f4137826e29ca619ca870f2a2a3a386c7a70e1925f64be8b9e985317dc0094c23826a038260dc23b0e19114e22980148817113c0d688570ad63e0c3da90b505d23d541e7840b018a057a609cb0117fd2fd68208a6897cf446c50f4bdd8d3641da5e8ca1d18122a325e7ca611812283a5e3c75515112c5e11a8b16973745846304b259f4e00845924b8b8da611ca5c1c64f16812dce67d801496bb06cc8774b5b812a024c3dc4b459f4e2c948f980209687288c1938a20966f297c2158a4e965f28ac5ba8a26818f031c0464b2580622aec8434b1990ae06d442a417d82fa0f2207fca5b064e2922020c0ff008125f62fb873309a639d4409c56b1025249e43685ca8fb327844d680848d4f153c14488ff124e021433a90528c2b216422480148843077c4438498858304e407e8d8f1b2d0a368f98ac681eb0c4c223849680c710845108371141236c41b287d900c628a407a8a230176111476e8445145616ec7758a3315f632d207ac421145636c421c836514420dc45048df3144e17940318a2921e2039c8414063884228841b88a091b620d9400380bb144610e407a84211456001c51a8db1144202ec511843906ca0dc45048df3144e199430387d916322c9489383c702a605641608b37246e2cbc18c828d002a1e9c4be861500c61a9c3f84b37800e28d45c28a2c858310e44ec8b89248a28cc59782c114592cbe91b835b04820a42592c4211456001c6d880bb14460f442008fa114652c666d884211442001c05d8a2308721f6458c8a3306ca0dc45048df3144e28d451589a521652c6643e93068fb310845158a2106e228246d883650fb22c646f98a27000e28d46228a2e963328843ec8df3145628a4513865b0bca28843ec8b1914662cb405d8a2308022c92596c867196a363c595cabf10ad2c964b28b071ea203d607a835c9633189c35e881f194e06e41e88b07144510865108db106ca0dc4210887f1466221c5178873146a0a8451187d91412077c6a58b07891e2e0c582d0f306b5108650481df144210843ec849709260bcc3ec82bb063e3f8c582885714692c163ec8a2f0542288c2009237146628b438e878b19551f662228439146a0a8451144219412077c586847316062c1400a8583084203f451387d900e201b418c86550932125c0038061084a28d46658f328fb311cc5198d9114522c1c3ec8492962b1ea487a4b07884a11145bc8a3488e72c1c68444219412077c5868623144228cc21084930872329c51144219412077c5818b05002a160c5868061084210942228473146a332c8ea4421831228240ef8421092d2c165048b0d03be110c07c8b050926125c0c48421857643c42104b0d8bfe4902583c4131ecd2c160ef844312a2193c2c48f630db92c0e1899172958f2f7c8e28ac695f740543d480f306b92bde0ef8ae38bfe1b820b0c06b023205841a54adb884e10a41ea9108959f21fc41d4ac78d1a0052562ca3b1b6e19940038a4895771a3455d49bb9376215a55fc56b04d92aee347801489c7159c0d9801484031cc411d87b707160e2450f820106c6039c550870f0e1612fc3d38103035606cc53c85e70b92165c55f420189c62ae43db838314d60e2c5508a4904761cc4387870b1a2a2aec686820114b52afe85f8a8484030d9410047b784761cc43db4ab984761cc41be8c4d221d138e39884e2955b04641a3806b06960cac1f38f7683f70d9c107871b1b1a1bb408c83470a5212dc3fc81fa84e717b406b83710ed62ab42da8b250ff209ca556c0d706e201ac37380cb069605cc7bb49f3834e06941b1478d8e2e1e3497687be93df226425a8ad693c706d400a49cf87062e9a4e5c095012e11624e3c6251509092638b8f710ed609224ddc56b1f0609b234ec69d0029137626e8a9493471e84218884291df221c477499f89b226762e986871027175c40985d2933317b450c480d858a48644cc85dd0bae174c32c81b30cfe1a1c3448015133a367c593872f0f02203491b837b133e2a645508a8114ce1d544238a57201e3e7c54f499f8bda210450f42c5858a48c24cecb450435266626992189323206c551443d887a0052329c0730ca60c5498749818e4629fa13ac6fd14fd0246398831b04e9023e88e910e811b0234048808f002909ce0b982728f4f1e9c3d2801492c708ec887837d21b1254643f8b41092525262688d9a8a47148c674493f8e4a28a2494c7251465247e4398f0492330ac418f48f786fe37ca192c5ff00960c92478ca6b000e297a46dc8991d2e12742da435588aa115c860801483cf012c6ff80fd18fe06a40f3429790820b6c4224157872e2d72096c5e50d79008622b80148033297c4db8a28802f1a241aa401582ae448400389ef002a3c744084015825a3b8c00b8019002a01140108f3110023bc2022c1572242005c00c8015008a) (ReplayFast.packedGroup 6 0x338a683c72d14ae292c0f48a5b083e33ec6838d0d0e424bec6798d118e42091c51b897313c226b48eb92cb1b1a1bb455a852903f6338425b80d9161134363968a57149607a452d8d07146e163c2f08719164233cc7a787fb06562e943ecc97313c21f645fe88f5045a33f2683ca5b12e627844d688011a0e296267dca5b12e627844d6836506d60dd451b8a231002296467d8a531a0f3aec681cd0b106233cc56c4cfba21e08ec3988c4c95b3406496e8ad8883f1cb40f48a4b14ae295420f836506d60ddc1ba8a37141a288c4008a59213e294c5a9910f01ce03e47fe8459097e0bbc593441f94b625cc4f089ad083e28dc4008a59128a13ac4188829161633cc56c441f8b7646ec52d897313c226b402dccf70e4617844148f4f161633cc55a841f00b61da425c89ef01a216d267bc76b04222b22679c42f1a212c2e3c9889b885a210a20fcad71c7226fc195889a83d31cb452b81e9012e024c22a841f216a1964577c0e718cd07a63968a571496223c52a8007149e05ac4b989e1135a2aec42c8855084a115c85585430abe2bbc31186dd0dae06e42ff81e9141a058c1bb862b08da2c2c6314aef94aa27844d692131faa48a452c8801146e100c37e488f82d647cc55d885919ee2152396c16b0ffa1dec396886b111e33cc8128abb10b22bbc67bc4570f5242aa679ca4b19e62962447c86b070e2b1c22291ab05da0d6a396c7fd14b205ac447862d149e03843968cf714960e1c44285fd1d811cb63fe8a590c5a293c07081350c4605ac440872d19f60e34300881499f71cb4440804d10ea17f42c58f3b09a21b5c17181a92155223e3bd888f18e62832447c7fd14b205ac1c68601111e292c67b88811d7d33de3fe8a590ef633ce5608a54911f2214932909f111e294a678cd5714a917ee1c6839d0bf603f46f980e10bae37fc2b381b50d4933be0738e768ba319642e89221108133b633590750d79339640b880282d7300c0b546998d324132601c84914a105ae5288a590ffa200452b8a370bd205ac6018a2323ae1c9c1b78cd11b7e4c44671c36f0e4e33844b989e1135a332466e80d70dd6082e25b8ce119a225cc4f089ad04163d3c7bb420b855a0a9c1a18f85041533761b78e6306963ddc1568c7499931c9c3764c0394aa296452887fd14ae17a44008a371992296c0038863149e16443128cdd0b66035c5068c030e7a012c1df8a4c99bb47cc80a8383088a2f7c3d4835d036601a2664ca5914a22954664838310fa0c6c8928a5319ba293400190bb06ba124424b8103082a078a66ed12519b9332652c8a51048e200451b897313c226b45258cc9149a338c1c48d291419338e73b80e716a633765c38a529993200451b8c039496091c528897313c226b46948a0d122b0e24277c5f903cd05ae52c8a510ffa295c2f48801146e25cc4f089ad0e46332451184ef19ba1fe42c885952376334452782110412001c7078a5b122a05ac5258e3912d20d3c374416b94b21ff44008a3708b60e0c67180e701fa283488a80d707ea05ac08d44ef94a233245118801146e1ff452b8d2706d6292c2778a5b095a11144338bdf18062cb2277c7fd14ae200451b836b1496349c1b28ce301ce03f42774ce3a2520d7c7628a5299bb29644008a3719ba0cac3fd4cdd93c229643fe8a57100228dc2f4931112e6337410882090f7626b47bb91f899c30cac068834699bb29643fe86fd14ad33263fe8a5710023322668c7f91d453336641827318e933268ca8a3693df1bac374820913dd33162f8899c998717d46ff4165804e0592089ce3b0225092602e82489767205c5d9440b800e102a65cc1af20c11c5e3918d5c89c31ff4993415f811a13820aac7171ee102360aa808c8203040404640dd81ba02320adc15b0119007600e815e8037006c0af41058036041265bc3731f25327647b80fd0272115c22a89db22c2326e26785f90bb1326638e8ad4992f17b446e4c8f8c4a4ada646c5910c5614842d84ab380962aca34bca83151a196c53b44dd8d2e1372086c10d1431320606480e7027931fe5468a690396287238fc71f19d12ece5d99272905b20b45474bc98b1e17842e148298b1e17845c0482783be330a1e0c5f1179103160628801148504ae3fc81278bd216ca062c32714aa31f443f84391fce25942008829104e2e9c1ad80c5035635241728015011a0a4403682b102be123c3d88d311b3204ac09383c11b5131f621c8fe70802270c2488919056202a605482908a7f0d6c16f8ac687ef206c2d286e8857b14fc249849103060af403941378b761aac32d8137232d0e6e49084c6819f179414b80ce861b05ac0b9812c846303f41184137800e29fa086c10d026e038453f413787ee0c3409b877a861b0e6c436844506b6216442b8d8f0ad6301a09bc10d152204dc517871b06660fdc1cd87fd15360c348e6843906b60894705430d821a180c1fb8333026e0c34539839b0ffa2a6c548888503be313c84f8439160e0d6c24b83fd21e5313e2cb8dc0861b0e6c3fe80fd174e08c48e7413787ee354c3e5886d15120c3409b4acda09e29fa1fbc3f717e10596307860d02ca127c566473f85421dea086c39d14e6274c0868879153621dc39f487990f20fde3bd833307ed21e608689d3073a29cc442873f8bbe2a221fbca6515e6290a086c77b13a6043443c8a9b073a)) (q (ReplayFast.packedGroup 6 0x1c544b989e106ea3fcc154905e814b00bc02d86f30066293c0528a3710023c7452c40a580b60294511873d14aa00bc3798033149e05ac52d841f06a6293452c8597198905ae02d873d14aa00bc3798033149e20e4241878b149a12fc42086591ae605aa052c333005e016c3798033149e295c1b7816b014a223c52d8f4504163444111c675085e2112105c05b0e2a00bc52b836f014a3634199824723ae1bb429486f30066293c0b5888f14b63d144b989e1135a082c0bf84b7049619d45c2420b80b61c5495d40a580b600bc12386f30e81016e4098a4d05ee294c0178a5712e627844d68cd514b6016c51b880114b23aec681805b146e00bc52b8813149a0bdc529880114b2335452d901902d6427c2c58a4b15c2221c3a98d0d19961fb202dc813149a0bdc529802f14ae27844d691bb0e321784111805b1a2a363410786ed097211ac06c820a80b700bc52b82f714a6335452d8ce514b2204c526822325ba46ec2f087fb06560ca402d8ebb02d6288c05287d90612426469b40a5805e295c4b989ad0372077c50680d7192e048425b80a486130e0c43f9175061242ac7b184430dbe16144a843098afe0c2436f823d0cb241aa111cce514b200bc52b8813149a05ac8dd805b10fe17843fd833319aa296c693836f066e17fc6c781df144616d48ba84b102ee088a672c333005e339266ac813149a001c527859702d60bdc5298b9f146e0d4c52c888f14aa33166ec8cc4958f21cc2568ac6998b1fec5be833910392e7e0038a4f100229643168c1114aa223e437888e9027204c0b5415783be221c0ab4ae1805e295c38c86eb10362074154864115c1238e1c4823090270bdc529841f14b63f642f882f714a6107c52d802f14ae174c25f8719188d107e0178a57083e05ac34485d30baa12fc66a886f22f6295220fc5f102d50bde17b841f02d51f765cf84d310262af220fc4d319890d667ea85b11cce3de217bc16b149a00bc52b85e105ee2964400805b1aba0d648eb8d8f1aca4b9202dc35314b6200451b816b005e295c4b989e1135a292c20f805b10f6295202dc58f06d6016a1a9c01702d50bde526816b05ee107c1a98a5b000e21bc527901314a90d4e20f8a4b102e00bc52b883d111633ec64888290fba210c1a987810e22288a3eec97313c226b468592fc86a705ac0178a570b1e1aac379897313c226b46dc88e285ef05ac40b8a4d1a961f7452d82f70b16221c6b28d0d03ae211432c86de85ef00bc52b816b149a357451187dd14b620a4355897313c226b452a84eb0e520d4c1e2901700be22bc49e857705ee22ec33c8c67033621121a9c02f14ae29342f083531b1e0d623eec8730fb935962c5888705c61e9c4f34353805e295c6ae8a23146e1c9c1bd845b12e6278452a8dd9244a13ac40e900f0c823fcc5278eff06a61e0491b89e69a9705ac52685dd0bfe46ec6a58359949a46ec6ae8a231aca29640178a57141a116c4b989e110060ccc1ac8fd501aa206c40f8c91218d0d66526802f14ae188c3168a4f06a62d24073893324f50d4e0038a5b06f605ac212911d189a0d64421868106a53596506802f14ae27844d68801146e349c68ac72701ae16cc68a8f689abb08ec84a83831899352e0b585ff141a17740178a5712e627844d68a4b083e0ddc6a58a59100221ec4328a3714aa016c52d4d4b805e295c525897313c226b46a58a5b213220a46858ce29a97001c4378a4f0e5b18b4914402f805e1cb44078a4c9a8f06c40824b7b8cee2dea6a1c4d30cfe174a017c16b1a86294c01780e1149e1ff452c87ff0c5a4a42017c3870ffa00bc8c34d438e5a293462d816a9a8317f477941e9841233447a7401790ca35040f48017083e29320f4cd4110ca2aec42c885508ae07a45788d73149935063fe8a571002219467a8a550eaa2b1c51b84ad25e534e60ef8385092d34de2ff8a0c99eb21945a24c498e7a33d23eecc4915762e843ee88589a6b4a4c6de4d2b8bc22932691c23b06c5155e2ab82cf11752f0609c8cc3046e38d2207c31b10e211145da8561178206942074561888a0e0c24840698636162c39e823d0fee1ddc5c48bef11de07742b58e37092a0bbc03444e78f4e3aba1a9c353212a288c0038a5b0f0205ac91d8d1909ce1c2469188872409139e26890ab03ae06dc266925686a71e0422084432156139c2b083532041139e1ac901b09cd158622084432156001c52d878102d60d7c2b0878514aa221c6d28705250d1586855800714b61e042b087851b362952691c7150e5a295c2f0858f083e27844d68b4906ba28dc1b28385141a320c06b85b51a2b149c2354d0d9a1a19dc7594d0d9a2a107c22d89e1135a34344674d158e5a295c0cd867918cd343616d82970cde293c32c91f714b1324631f8c912425107e3968a57149607a452d897313c226b420f880114b220a46858cf319c5238e3938cf31062342c41485e1175a0fcc4578ad711664bf449088bb11c6210c16782d91ce611b412e8207039e230408780091a0f131c2e44ce390621b3445792fd1db6210a20fcd0714a61cb452b8a4b03d2296c20f8cfb02d6338c11d873113fe1c3c68a90ab097e27cc5e488030cb219bc527858b1c49338e51b8a4b0b7625cc4f089ad1446475c3938d0d07ca0f9c8dd85e119c23d3c6718f77200616c2686c727069631d4376852901b2) (ReplayFast.packedGroup 6 0x29ca2a6c7fd0ef615344948ac11b4d15363e388750a9a29a243ac7670f7d202e3fe877b01c233345fa880b153628cc092892906021f1a405c3e915822b32404c3c7089a112c00a473f8e7e344225ec4bd0bfa205487585fd1fd912f62fe8815196201bc2fe88150a764a72254c5fd0e72220440a838d0b16220439c85fd009a21d427e84a915c212f2075c0eb01d22ada3a6cd17153a1d5c40b881b0c5a2a1410a87ff24050d56405874d1012202c4358b5f02be0d5460fc7ff14910d564358cc484df0d54137480b82be202c3ab8c1e90171d345af8c3d02be205c3c0880b17e320b44c8480b9a2a3b544f3880b08ae3d8c42f415f987a1d343c08d3717e21ff4534877b026a1c243858ed513ce28cc4db84cd0482115c0af802e9a870d548874d3796be345e3fe8aa29a2b215c80088549a2333343bd4c3d96be307c65d810b183e1e0c5af8cbb000e29f44358aed1aae307e5af8781153a001c4358a7f15121ff454d86270ffe290c5f88bff14c92fc64368c1e96bf1e145f8810d8f0a1ffc0f28c3d021a0e1c0f28ba708720d6c91b824103ca1d343c089eb0356279a086c785021a20f43ff8f3d13f2262c4e28e4716be0fa452a8215209e094a686cba71266449a3a6c7fd0e9932ee3c18a968e9b1ccc0f2874c900f2a543c18a9a8e9b1d3443580070f021ffc403823910ae111422787332522042a3a6ca9d0f061ccc54b4125a5322a5205fc007097212c43aa87bb08b620141e88a05132e274440b880114920f941f38c75017e2b244578a3509fe25a447c8d0d0e9a2a3c4488cbb152e17a469487371cce287c311804b107613dc2998124817f001c25c87550f76116c40283d1140a265c4e8833307ca0f9c63a88af146a2b241048341067225a47078d11151e22442f48d291cce287c311883b1a2e186430f8f75028635441c480bf01ce3532688c817000e28144cb86070d56191c94491371faa29e2686c6ab0eaa001c502899713a2181c1f388af226e2b2447c820906821d347078fd50b662a5c53c85dd1a851d363aa878322fe3d7c3a64bf78e6e2fda582c445070a077c69c849305762c12681c22311763b6c79f4cfb8f7e1f2415182cf116123c632d866511e119b63368671117d33962f7865b210604240964cd59576114a666caa3198b29ac5608a9c992f408c54d4c5b97962f0260dc78f24b121ae60d886b15761ebc17487ab10a61ff43bd810b23c620741e883df078e00ba435c86b089e1dec0178327107a316c626c5eb0ff521ae435885898570bbc9174c1b90d6305a228c85710aa114455d4c1790aa46ac55d440da29a2c648d58014863f075c2498497081a0c7a607c0d714251cfe39f802e88a7114c42c46998c5a1a62274c42f1ac104f602584e90b1617fc6bb84fd0952037492e813c980b0e240f34bcd8d1630125cfc8190b612d6637d82d90ded16e621785b895c301bc2c4853b1ead1a762fc804b223e32140e98dff1b5200521d5c65b0c4e207c15683aa8d371a6c34e43ab8bca165c2e3830d025a39643fd860f031e02e445783ab22b92b0e443828c93a7221c18d889f8b16227a4a5c86f19f22aec42a467b929619ea4afc731183525263d28948911f22044e948138d2a1a4400a47ef8fde35e43dc4811910e1e9c85187a7002a0c4c3f74091842e02423a0c38901fa2d4a2e5c949002915f65e6879e8acb19e460740f58eba1d042e591e3146603d4523836f24ca32ba07ac7410b960d948f180f510e2221c2be8a8d0aca10945ba8b4b108629dc54182c11b5d159654688f726ca0d7207ad1e306ca172c3a080f50afa15943cf87d9256a03e44089237160636bc0ef91528fb3110422180148f3f447447b456581ea478c2e5874124ca32bc7bd87530aca1e7c09c8c9b044a15ac20f919e8f3f15f48f187d90f3d15968f180f50b961d049328caf1ef603f42b247d994ee02543d3856b152a4af45c38a8c8f3f478c2be83650ea6107c54a895f1881159653b91e30b0215f41b292650ea61f6420f87ed0f3e36bc01982250aca0d6c337902c8fb31e042b592bd22a51e7e8f18753083e467207ad1e306ca172c3a08753088a2ed46c7835b11ee03d43d4910c81eb301c408885b01ea379c36780f28e831d745198a6906ea0d9c3a045cb8eba172a3a0c77b195d172e5198a1d06f232bc1b687ff148d161e443903b092612440ee831900e5120e55d885a88d71d4c20fc72f0b021fb21a9c8710f46172a18bc40506f610e45d38ac306130c240d5801a861349dc0d5801c860f46046f38aba85ef0c5c44f424b8d721af4292830684172d643cf903e82d731341ad40a58bea2ac2044c3850841016e02d80a514a61cbc52a808909a605ac51b880114b211dc6088c170b0d05ae044805b014a294c3978a550e6e288c38a802f14ae25cc4f089ad18560dbc6688ccd16ae2832044c05b014a294c3978a550e6e288c798802f14ae293402d80a514a61cbc52a873714461c544b98a371002296423b8dd909d630443558b9f0c82296c41482b3149605ac1bd8a0d06f202220b5ca4b146e200452c805b014a294c3978a5509d605ac1c88089946e200452c805b014a294c3978dd9103a295439b8a230e2a25cc4f08a4b1fe6022477f82250f021c4c1ad84d1223905ae51b880114b2016c0528a530e5e376440e8a5509d600bc52b87371446)))) (q (q (q (ReplayFast.packedGroup 6 0x35844ea85ed1aa1358609c915b1ac227726a8c07500ee014403c804f00a608fc5ea80a1013a0d9c4fe872104ba089404f8099023d34de35d807500ee014403c804f00a608fc5ea836713fa1c844fc878b1e4d2d766b283671aa227f235dc07500ee014403c804f00a608fc5ea836713fa1c8435d89e506ea2d7479089dc96bb2d7469b46bb96ba280450286a31ae227c4312836713fa17a404f80a30d76196465a4d7196ba280459e89f919ea28125aecb3d13f228141b389fd16ba27746b8837506f227944ea8bb510e203f45ef80e71f4627a26b8cb5d13ba2cf44fc8a0500ea01dc0288079009e014c11f8bd506ce27f439080a1013a027c12e822508fa279497b846d07a20f6421289e106b60d8c5cc837f01ce24cc4ea90b7023e17bc4f84b5d967a27e4502807500ee014403c804f00a608fc5ea836713fa1c84050809d06de3b0c12e89e1044a113c1b18d1713ca21c45ae85169acb20044ee4b3d86ce27f403a807700a201e40278053047e2f5439080a101462cf26a5c65f1bd10d9e6a5836713f201d403b805100f2013c029823f17aa35944358d709acb0d9c4fc807500ee014403c804f00a608fc5ea8d651ae33d245024d6593e220f4351862706ce30444fc4d6193ca345e1f492f686cf08fc1b389e50ef603844f685910c5a49944ea80d70b6617741c3902686cf0d9c3bd423f9a2e27f4393823f040635844ee836f1c29358669b8d1713fa1c9c11f820320bd279e17189e6847f08fc4ee8d1713fa0dbc6a8c20f0e4e385268bcd171a971ff45004d17901e27a46a58d1713e1352e3ae82470142028c2a689f906aa1f1268bc5df0b5718dc72c436787d20d9c97b423f847e1ffc4fe423f8e4e20045008d4b019216ac40280a1013a345c4fc8c0b0c46413442489ed13e2455c11f858b13d235443858d9b044a12fc12e8e6906ea0de432c89e5104e27526a8c7810f4e1a148fb4d4da5ee27926a5cd371a9627541bc85ab013a027c090875d18161c9c7e04d4b9a9a352c4f24d4d86ea4bdc1e8837f06a1352e1c8880106a230dc50045ab8e4e16ac69bc801140116ae3ae85ab0dd1345e05080a30e6934466b7830899f70f4405080a325ee27942088735140133362f089e8998b19dc3398a6c983f3ac4181474d954636bc86945559e2a089c37d855509891c067d286bc897b0e442104023862a01ca009c0130bfa1d3400984bd1102008a009c74d183e1c0425e87fd105a004c5358bff15451c063fe8aa30c06287c2fb85eb151e1ffc3808a488f9b077c21085831af21fd46bd80610f9932c64438d38956f27244c78ab6888f215c42a84471575323e32c861090f3001c40b8239194d1cd63b387c88c030dbc1b889d913aa0c6c2228d388693329c31b862d13e227b464789fd01c20d2406b89d50c020ccc39a89d9136e27943998f0a8e6b1cd41c98e7b25b221e21a4c3df064e0d241078c2313b1323e31689ed0c6e27c41ef83271fb627546e0858f171a27a261ec0071371128625087fa984b0c4c44381df0842125c030912297e301c4036865496bf04e48328df295c308741a849c7871224ca3eacb6914d51abe19d812a85271cc401941c78ae6197435c41bd95422a743918551017e2a3c56486e90d5e06f42b78639138e12c45508a8f140a265c4e8820f041228d425b92ff080616cc733889914f20a4c4558049038e287c0258ae0838f071c5f841bd95422a7431c87230f7e1f2416780591592080c22d8a05132e274436186b9038e06f463c8a1f010a2ad4483830318ea081c524841107220d4474b87d48d5f2a7455087230dd212e45508a9d0e461ba42588ac9017e116c5478a05132e27444e3820f0412084451a8cfb115e22cc2b78573124222b402484b7080625a470785b30d5e1adc5af8a79098a325454b873709a613dc0258a1f17e30dc40904b5f8b86171c07684c70ac639b2570c5f909ea13f42698032938f065c2a8491d8552367445785b7124203a49a64551954647f45f840bf953a02fc551882d182112d62f48a8e817f200405f449f8cc2323a21bc573067b1e1c38b40bf817e2924550926901fe296c53583d3068a03445358a5b154238ec4798a0513a225a48f741758ff20ca47bb85b0817f2a3c05f8aa114d62a740ba8197900229220bac7550e4628144cb89d106d630b45648175074228144cb89d10ff616541b58c2d0e461fec25087551592082410888a311fe065c71c849e832f3a7428d89c682eb0824108875507420cac19e833902ea127c74e84b50a361e2445181fd0e9d05d63aa83a1039211a42378175084a0be40a18197079e10dc13f891d0e9e1d2c2a88084893f22dc45988ff113a127c7ce89c78e9e1e2414440bf95422a741d08a6b140a274440089c7149249a431c91ef0dfa02fc2d78e2312d12b3607e83630486202c00a4929a46e4a341ae480b8bea2f3239fcf4914f912f639f84bd0ffe292468b8a8f01c22a146ab8a9d151e03844e38bff14d60a4c9328701143d1cfe3ff8a49097a1cfc53587fd18491cfe407873f0ffe292425e8a8f143e1ff455185eb0e011cfe932874c86e7072c1b9811e897b1cfc25e87390e9912f62fe8f0b09791cfe440874c8a9b1ccc2fe84a90b1649941e1804d1aca133427e8be9249112f625e856f0bfa12a443587fd10161f7439f82151a222d7c2a68a7f131a) (ReplayFast.packedGroup 6 0x2794131846d084a048411f89d9013a027c1ad836307120862090c121069227e2090c07500ee014403c804f00a608fc4ec823b17aa08940f389e5024227740ae8d171402098443d8b45140a12b638c8c40869301d403b805100f2013c029823f13b208ec5ea822519310a4e1ad89c706c5098e666829304c2079c4f2815d047e276407e880b19861a1c00a8d21084a4bba130c1e7047e27644f882610bba17bc2f289d5180a27a2130c1e713ca04844ee815d047e2764050809d013e370c24189e908da109485d82608433039c74f41e78432079c666823f13b242ec14941e784320144029807500ee01e402781e713e204844ee8425087211143ec89e1140a098c5ea8b3913f2160c6e083490d0e1a044f4859713d90d262ee91810525098e2228a05084a08fc4ec9125198e27e210cc219140a079c4f8812113ba057411f89d9013a027c13184390fb227847618a0110fe0d244fa912901ce047c4ea80fd03be27a483189ed0c8e1a043d886dd24ba157c2ad8c50869304844ee843913c23b0c500887f084a08fc4ec8383167227e418d83490eea2e245a08d7e869308fc4e989d884c704844ee815d04c630dc4fc4263847e276404e809f02ae09869bf89d48433079c4f8823f13b204844ee8873095a2aec28b8cb513c23b0c50041e79566057404e809f0146079c073811f13aa03f44f490830b821a8a0f3c1e7140208fc4ec838300f201dc03a8053009e01445a98bd50e3208645a38a048433204c4fc809f014608644ea8c4316ba1b0210cc12113ba057404e809f0bde4dfa0f3c23f13b20e0c09089dd02ba027404f81e713f208644ea85ef0692278482d811e84332d742d541e78142028c3918734824308fc4ec812103ce010c4f241e7847e27641be81e702421aec4f8815d0142027c05186c108da109447b89e91c36098a090c21913e227540f3815d047e276404e807900ee01d4029809f009e0144090811f019a039c5ce8bd50e3209844f48dc30907196c131c6650d45098603a807700a201e40278053047e27640738b9d17aa0ccc2dd80f1167e234446a822511d2244c37d84c50016127410986ec843327540f3815d013a027c10c80e7023d08664ea81e7047e27641be815d013a01e403b807500a6027c0278051173a2f5438c81210192120c1a8880104062cfc5009177044a098413189f90b160862241c15d0e3208fc4ec837d07a233ec4fc860b1a99079e0f382938bda27520f3cccd047e27641be8c5b25cd057611f89d906ca0a4c4f8815d13ca0ddc4ea84830bba17940f389e8890705744f284ef140a001c3e389f906d627741bb89d505261f344f488f7027211546fe916115d208e424147cd89de1a8c14989f1013e028c32d86c089df0a4c4f8809f014613bc2e089e889df05744f2837713aa0a4c1b2823f09de27623e3c29313e239643e386250d451f1e14989f102ba279404f80a30d820ddc4ea823f13b2204c332871d13d21d044fa415d8f8e27e43e68a0102ba219c5028c378e46204a559c23f13b217742f785e513aa27a40258c8501fa37fc55881d313ee159c00a47cd8f8e27e414989f10e4617a43e688130d4505766b2815d052627c411f89d906e227546218dc30bba17944f480fd217611fc559415d82ba27541b88d6482bb0a4c4f8809f0146310c0ae89e90bca1b02409c7851e4d057672b823f13b20a4c0ae8a0506ca37cc11f89d901fa27dc40989ed13e22cf62128b4a82bb111465a885702ba15ac55f8c0722b51f1e14989f10f8e27741b889d5167a280461b8c438cb232d450286651cc12cf63e389dd06e2275414989f106ca2cf45028c430cca27a48368637194e2782621c29313e21f1c4ee837113aa30de6e18b5d847e276439e823f13b2179434e89e8967b08fc4ec831b107a21c42b086a307a22c7a3e6c6271cb11f1e1498801140227c42f4863709070a4c72c89f085270d9405080a3052627541b8837713ba2794241860b13f21c8c3e3460b890608fc4ec8887051a200450286011401023e3d2808e8c03221c18d8843084a30dc2484483847e27643c08483047a27e2241c23f13b21e0424187851409120e4398445095a120a149c365047e276435d89dd06d627940ef829313f21c8c79387810f0a2814439844522ea120a149c3650d7627741b589e5100a08fc4ec831b110e055c2108601084a10e43ec83d1140a27843e68327052627b46e083b70c16211235dc23f13b2028405186bb16ba1cf459e4b5d847e276405080a3027a2cf684e89f88d7708fc4ec8715027a1c8c4fc4367897e3ff211fc36713fa2d744f485e116ba27a435d809f014608fc4f885c18cca1b0211fc36713fa17041bc89d506ea279435d807500ee014403c804f00a608fc5ea8b3d170a27e432c92c296bb0d9c4fe85c106f227541b789dd0d7601d403b805100f2013c029823f17aa1c8472181388b831aec03a807700a201e40278053047e2f543ca807500ee014403c804f00a608fc5ea80a1013a0d9c4fe87210d7634dc5ae8a0104ba089442188410cb2354462189f10b8227546b092c313c935862128d17237227722e0c07500ee014403c804f00a608fc5ea836713fa1c8435d8d511082027404f85e7023e17046234d518d7601d403b805100f2013c029823f17aa0d9c4fe872116ba280442184250142027412e822513d2)) (q (ReplayFast.packedGroup 6 0x2a024f2cd0b106213ba4f0c6a30bc9277651d85971479276633d84ee923b178c277404f809e2ada01bc037009e24720bac04f006e05d2336c037009e19b234cc04f0d3103ae01b804f01d5275601b804f2065092e01b804f0495274601b804f1a050d66027803706b1273601b804f18352726027803719b9271e027803713dd155e02780370aad233e01b804f119d2716027803715b1059601b804f02c9270601b804f19c51a9e01b804f0d4d0926027824891b700dc46d4617809e185a4dec03715b509ce01b804f04e50d3e027834e81c700dc02780e282c3013c01b81609373013c01b8ed283f700dc02781fa936b013c01b8aac81cb00dc02780e4936300dc0278f7682ff013c0bf49ad809e36720bcc04f006e05e2097c04f025d02b601b804f015908860278220935300dc61d48b1809e22c24d2c037009e318a4d0c03726752616027803725d5100e0278037080525f6027913692d3013c7f94957806e013c69448c5809e00dc462494b806e013c97e4919809e00dc9704913806e013c6ee48f1809e00dc6dc48e9806e013c76d4633809e00dc31948e3809e431a055c04f015522fe0278037161122ee02780371779059e01b804f02cd22de01b804f1bad22d601b8ed08b6f00dc02785b6916700dc0278968915f013c01b8aca914f00dc4c248a5809e27ea451c04f17f922860278f4a913b00dc74b4899806e383a447c04f1c4d21de02780371c5d044e02780370225218602780371c09217601b804f1cc920e602780371cd9204e01b804f1df9202e01b804f17f11f3602780371bbd1f1e01b8da28f6300dc77c4199809e00dc0cc4735806e013c77446ff806e228a006c03700191afe01b88a08d7700dc44c46a3806e227233dc03715a1182e01b804f1569179601b804f117d178e02780371175173601b804f114d171601b804f1169021601b804f0109170602788a48b57013c45b405f809e017a2afc04f1165156e0278ad689df013c4574195806e0652241c04f17c50e4e5168f49145d0dce53088f114b90cfe1c9926509510cc65d9881a85bb00dc19842c18fe6448c18e42a394622a7c7b68a9284bb0d7c6a3835a843b1cf4279407b83be17e403d8ec6807b21c45ee803c83a32abc10e411d90e2001c1c883fb169e10fc08e8d6f0922074c18c801d00360374570412785ba246208ec3fb12f9027e2f08a72813b3f5453b407f8b221894093407b8b16460461280798d0e1a2c00a403d90ba005201bc03d139200dc4d2809d1382450c5b54037807a272439380368077363c01cc7a721fd00de01e89c916d600f44e4809d138200dc1bc8b57134100de01b8f29135100de02780370076096c101825d054600f404e89c100f600e44ab807f135a0cfc4d8837b1002273403c89b9058220344d0811d023e0354064835107a240ec40f85190c6e22940e84079813e274401e809d13821644316904f07a201e41a886590cbe03244de8cc3101a16ca19fc09f13a201fc4d68037007602744e08c710856271411fc8430f023aba03fc04f006e00ec12d820304ba0a8c2dd809f13a200f404e89c100fe01ec01c8957067e23dc40689a1023a047c06a8801139a08fc4d8837308c21194422881d103e413c295867a847f0fec11f433f813a270401d8037084a10e4225844d1362005463884db138a1e9c8528b510bb508fe1bd906d219e101421c835106ba09047cc8100813f027c4da823f135202744e08263137a001c4dc8f7f067d098e34483bc847f08fc04f89b5007a272404e89c106662e8a11fc09f136a02748a189c0813f16ec01e809f1391028e439828d160900f601c803d047e26d413189bd0b1e177c0514263847e26d443589d1013a270401c803d0b1e31542e685e30cde26844dc87ff042a26a44d68135111e0a82051c5c51cee028c61e89d0847f027440789c0813b098c11f809d136a4b5438d937713490e9e3438cc287330e245e54349979a005219fc801139908fe11f8263939200ec01e8cfc84c317c4471423f847e27443ca803b007a1bfa11fc00710c221ac43489b9139a26f46ab89c4813b00e401e809d1372165c11f80a30b9908fe04e89b90b2e27242f08ea484330cfc40f40a38cde196c009886b1379027604e89c90b76027e2f08c54813b1bcc07040798c1e0e9c42240778e5e0b8a03acac5147d014e39e8faa80a318fc6de4025809e00947878048809f02744fe8261009e03844f6404f8432280413189e9013e028c02789f10906189c35f404f813a27f42fe809d13fa21ac502804f013a27f411f89d90e760e62027c09d13fa21ac5028219140201d403b805100f2013c029826117aa08fc4ec838b102a22041a4439993f2098c4f4807500ee014403c804f00a6098441c8bd484c708fc4ec809d13fa0e2c04e89fd04c203844f6839913e2189413189e50ffa1dec5ff8a0087330e6404e89fd00ea01dc0288079009e014c1308bd510d621dc4408a05069228021ccc09d13fa08fc5b389d884c702744fe823f13b20e641318a0510da2d9a1a4cf4913f1098e10c8a01047e276404e89fd04c630a44fc426380ea01dc0288079009e014c1308f4917a9098611f89d9013a04d44fe4219813a1ff44fe41e78f4634520aec71d0f061efa090c62316d10286437894b19f21ea466a406993a601a43ba8b40813b0574050809f03ce) (ReplayFast.packedGroup 6 0x1ce440a8f0306450436070886b0ffe0854017801304d609c451c810d197909c610a8ec3005d09ae070886b042a1f2c3bd802f0542004a10ac0e1042a09ac44283fc84d7038440b838704e21ffc10a81e70c5a3a44070886b002608540f3826b14762b0452e426b8cde09aa138c2150bfa0cfc2c588810ffe0e2c13886d70dbe07845f892c50306069c81742718bfa0cfc4408739102a09c43ff821510d61aa46b681a9172a20bc79d42718b1602540f08d7b04e236a21c5c7390b160e2c76783c30ace4d0a1c3c3ff01c217f439c8881102a4ddc1c384a887ff03842fe87e70ef608540f3862d102e0384435801307fe2ffc5fa43ff81c2221410a83fd870e10e4402835d06b60ff41ff8309079e0b946514453828a036c35f88cc87bf33e45ee869b08a50e766d5869a871b0e741c6885e873b1eb43d78187830e00521c6c02109b60db685285da86ab244c16e426f90b23d8c59540e190920382135c355108103863ff826f0e660384580836d102e09ac3f5426f86da205c13780e10fd62c043ff826b86da2a243b38a3f1582208c53083df04d509be1378b01071a2fac3018a150ffe31cc51f426b84d600ba1c6c26f03ce0db4544880f14de0e343f28012871b0db454487ff147e2b04530838710da20521b6c36d0e7217dc3ee80e116021dec1ce888307190e761b687390bee1f740708b010ef620541c3838d97fe29821b6ca6f04de079c1b6918b0ffe499451f903d14c10db61b68a6104de1ffc6098a3e86db09bc0f392650ffe2b94826426f842a1ffc0178ec3147d09ae493886d070e06b48678ba70ad632a20afc7fb0e921d2c19685070a020a0c4ec407d8ffa01f209ac6a311f9042e2bf801480fb057c135807d026a153203ec26b04de042c09a807c821709ac08586591cea4692137c26b101e488a03ec26f02162a8c546826b0ffe291c379838d14ee01f452c821506da1cfa1c6c26f143a0e74135436d8bbe263414b85651d7a0392137c36d02162a343ff8a4704de1cfc11c8e1086db057c3ff8a4724ca220c50e80d7071a28cc7f8836d068e0c9c52c82150b590e3609a826a87171f2c2a6426b82be1ce413585fd1e1609ac0af88810bfa1ce440a8323871612a2135c10b15462a341358a770646291c6368896864709ac53b80e102162a3411c873f0b222a8c5e8889716ea0e3448d426b8ef6038408582390e7e164408585fb17a1057e085815f0bee09ac54687e701c21372135c15f0bee042c135873f0b222ef43ff8a47179a1fec1938a59206e0c8a5dec15f101e1ffc9ba45ad82161cfc2c88dc1069629641e8880482bf057c10a810b18461ffc600415f82be29da0fdcee70b5a07ea0afc10b0e7e2a8c0af898c977712e43158c5c9767088c14b860a96d72e442f192e896cf110463090a496bb15dc02f893c968f140c6ff48698ace0d7c0da89da84df29a40858aa3042a4854017410b82162d1c13787ff16ba21a49bc4b5d90d62a34003880f047229dc5ae8a1d0ffe3e1c5234b5d968e354c3ff8d150f464de25a3c73302152cfe47d860a966704dc5444b0982f60c22582c0d101b2276244aca13149e0dc444a4adb985a2a72478c36f1c9d1bee1c4925d06bd0ae62d5890684f7234c2f2427989a2160427d41a3834606ac09f425584f20ae413d424d9b5203cc13681a9027d08fe11f81e715020dd4542842f211225fc4188cf30102093431f85c1119a156c491907508d20f642d5846d10861e04422819d0cb223c451e8a6d0df62b6c509825502352b6e2fa837f04611bee2d38cc30236284a126c1e715020dd4217908912fe20c453688f1108a41d423483d90d9a13bc32c846d1086206c37d87f91132330c509925304a209343a281f88df725fc2e088cd0ab6248c2d587810b6609563fd8a6d016622e406d800b03ea494c12a84c50df63abc53e423f8d562a145368adb118a2e94216823f14f92b6e54288450d9a2a144bf8d0b129524fe67989c0827b1cf409e40778e5e1e8c03b91168e77297c1c88a83150a079c5408a5f03be01ec5ed85ff1d8e29b432b86590c4620a42f085650ff6211414b881f0746233a0f3c7ff147a1cec51487fd15064aec39d893f14fe1cfc51488690e2a1c6c0f38a7c900b0e1c5d384391a22449a39fc77b100a2a0c39f8a7b0e7628a456d8a7f25761cec514871b0a9a29f256dc73b15b33cc45144ad78f22182a402c8051c311cfe355801315b21ff454182390ef62b5c1c385f7204e29fc3f3873e95b3004c53686ab0e761ffc3bd87fd150608e405d802f15ae0e1c6778ba68e77201470c8adb15b208e4435801315063d2453f88810e76350256dc13514f92b663fe8c0b15052b5e5ff8a5e95a333142f14acf812e024c1364acb8bca2cd411645578aae13ba562cb41159d2ade3ba883a956b24942f24ab382023e6a458c92d09dd0b2e16588b0955f113c5e28b98826f04dc5394aad921e182a063c357018d008622a8020940b178c7974a0197861e9c76a801493fb355452449bd934a11b428ec9bd08dd03b6076867a800b1c74002829f8f1631e4420400597621c744fd8b39033e173449a860b0f16364c3a5881d103605cc14f851d0c12156c002850893f71e2c75887c093f30d5472649f5812e0e0c3ec8bba93e32ccc4cb49ef812611344f549ed954245fc54b49e9951629d4937865b000e))) (q (q (ReplayFast.packedGroup 6 0x2a042f085ed14da43b450945718d4215c4527846102ae079c54086b106f21acc53f8887051a2a14514846106ca08f4300c7810c011ace19981e7150225fc3dd87230ece304431f864117da0fdc6da89ad04e91ac635088170ae2293c230815703ce2a044bf8a130d6228a40518727150a1acc53f87671e4a04bc1fb90ed14da20a42b285e28d67116c443873a8d63284c350804302ad1a86230815706ca079c5408a5f06ea0ddc5148a130fba1ac22b8c15708c215c41d0833306ca079c540897f0d42284c1bb8a5f07f610e41338a7d0d6629fc4438bd28d671c641f9876718222df440e8641055225a2350c15708c215c41b28c5b0d42297c358c7bd027a29fa350c15708c2010c2b8c1e7150228a41bc8375142617dc52f4461909229ea0abca3d03ce2a041b88a1306d6297c1b2815720da15c210cc0791985055e0f38a8106de28a41b58a5f02ae118453e82670ae1055e1b281e715020dac52f836f14520dc45098a6d02ae29fc7618219149e10e468e8a7d00aa079c540871d03be0f4440c849320ba21cc1798f911509086610c8fd482af055c331c4390ae33b0c527442186361082230ca6d03ce2a041b78a2906d6297c40b8a7b0472304440f8b8714fe0f44542831b10e21582228ca8510de0f7a19ecabb11250be63b381e715021c8c1fb87fa82df05bc4b442c99452303c1c490bb1a3a29b453e878b0df24bec0a6418d96120f1a058c86508a2102c42c87af1575006622d83a11d862a0c0588425166e2a1400c90e91ba105360f68aca80330c9c1e986a10742116c05884270852079c540836b068a25fc53d801908c20c0417f818d14520be4536814d05921f1c48a889485933adc361401994f60f4c35083a108b602c459b8a850cc610940f38a8106d611bc00c86590d661ac435a885f0f023f220c6c46106020bfc0c68a28803329ec05884270852079c540836b064e0f4c1a288f30d42116c4bf8019042206340b484610f8e42720c6ca7b08b625fc0a68e5d0e65053653d81e715022a9c2f78915142502c61e981e715020dac2348327068a05a43508467209225fc1da8c6f031a02c4164814d11be17042e2857106791a861e983a103ce2a041b5845b0d422a1459b8cbd0226381a350ca7f07421cd432c86a08e6b29fc76185231505198e3dd81e713022a0217cc5bb0cb2293c1e981e715020dac53d8aa71b5a38f433187e714fe0be421284270e6a217c3c087fd08de1ac435a89811f911ff6527842703ce2a041b583d314f61f9c53f8e3d0b762a9c17f846125fe29fc4bf87c70767223c36142f983ce2a041b5832707a60d1447990432092119c17c83b3016231ba1d9c5c511be0c9c0f38a8112fe053442e81ef07651f9e35087e703ce2a041b58a4f064e0f4c1a2845b150a2cdc33c846708d231bc0b488b501623b923f3ca4f1d862a0c32c85228d43293c7618a831c0e2a14319ca4f10c647cc291869b14da20045d78a3c8b5b200451e4523a10e2ba4010448d889e1ea455f80f3035e18ca1e2c48b091a0d421a0cec3149e079c5408a85078a0f441f483390682297c21c86a1160218fc2d688191156148c509838503be41b42498a6d0cae221c414856514fe182c38e89fa8a470f141f48a5f0682148c7618a4f101628a40248947139d1a867da881a8b4f3b0c52785a710321a848378c0f234e0d1a350ca6d0cae1a8462b45a799c21f9c54283c512fe207c1a58343160218fc2d680c90b4e035c607832911a226545828a6d098215949a747e787de405c40e881f14fe0aac3118b0106962c3460747dd83ce2a041b2837518b628a23e5c6e7173d1ef60f38a810f7a019e0338c108f7b079c54087670e4629b48468a4f0bc21f2c32b805112fe28a45bf84ef103a206c1f48a3d03ce2a0458087bd150a2c2c67988290bc51f2e3208fcb205114be75e852e8f7b20f4227837d17f60d6c68e8abb044a1ec442f87810df11ec654b800714f91dee2da89bf01b51cfe5c08c911239126e24d82908e7302148b2415f8ff60cbc0af43ab87563512399c7c70d81149668986b91036207c3d8852511c51afe5958bde8c670ad460c83628c57335c3d18b6312be159c01045a9a55a16a2301ca29000e28d22d6c62d12fe18fc2ad419188ce064423744a183ce2a042f680d70b6a16cc320863f12fe128425b80ca8943079c54085ed01ae25fc2da85ad09420ce402a45ad81ae17b42d986410c7e0dc480b84ef0a460d1475c81f10cf5148e19c87fa81970dc406b8c8901960d2c194867b07de13ba040c5f10b59019e1ba86370e520c0458d85230c06020423390971032156c62f8ce91272019a040c37506021ca430180811955180e1f6928081031ca41ba852306022c6c31b86030102064423788190565148e3b685228c070b6c3c385e3128a13ba2fec7bd0a9620742fdc5e307d613ba2fbc1df06fe0fec21c8493110e2c1a2d6c4d30e5e26722a6c99f0a6b04042eb44dd9db218cc51e44a9841e18e466485af139104b632d812c87ff021448343fd8a0218ac3064397872e35f21e1c37b0b12160c3ec85868717477468443238b160c8a1c3c719067f41ec82386ea864721ec2ff86e10372076c5c487f310760bcc72a427184463d142f1426b8d4624c210ac0710a6904fe0ea80f9027d04363378b811766183c088814a81c303842fe810d1102) (ReplayFast.packedGroup 6 0x648808a3c810728a40f38727150100de17789e28007000c54280370196020a001c083011229fc01b878103ce2a040018a3d0d561a2455d8a6d058e1ebc53e871d0dee130c0f38a8108b63cc43aa871d02aa30b46c98ff70a3624d44968909126e0c0c2bb87c28107022453f81e71502020c53e80370f02000c51e845b01d3055438e8f310eaa30b43a487c10f1a158c8088ff68107020c3598a848107022453f80e915061d5c04142cd870a24a2074c0e903ce2a040018a3d10fe0b340ef8a13060e20ec1e884012362293a183c1e71502000c51e82cd03be284c1b881b90c461b4c60785ed0b66195c224811a859b022453f8003147a2b6443f80370f020b346848413062a330424a42cd90fe03a456285850db903a63a9808914fe079c54080370f02000c51e845b13023cc45d88cc70f661f0463c819f059a0ffc60f4083811229fc01b8781000628f422d86ab1036405c40e83f10105022601b81e71502000c51e888701121d4c3e783dd15060c1c311843b0dba075c07487a7103a1bac53e83f9217910ee01b865908762a143d58aba8877316401b43dd8f9e1f44443877517122d0432881dd092a1b7417781b50ad60052183cceb011103a601b81e71502075c3d387c681971e0428140898112188c4e98003147a032c2c580370f024b0c2ff83070cb2210454240cb83ce2a04514836f1426320c3fc8e5081130f7453e843b0b16221c57b80891506274c5148003147a3b0c52780e91426000c51e8c0f019503a62c58887006e1e042f884510a061b5a065c1e7150217b40018a3d06de00dc3c0897f14da195c9ab8fd512a618fc32080e91372032a1eec58b110e00dc3c083dc8877162c44389d3145200dc3c081e715021c8453e83dd8f461e9c54281d70a061b72044c003147a274c514858b110e022441d8af707a210045098f07149d02264e98a290b16221c3118d0908260c643fb8715000628f410781e715020dbc6688c830112284a146c8871ad62b12047c20b118900de146808f14fe00dc5418003147a08f495d8a28851b023c53f81e715021c9c11e8a28806f00dc0478a7f07b6221c1ee843b051a1b3c3f1849488770f740478a7f110e00dc0f38a81000628f41c5883b0ea62e240ee8495063631d451443dd811e29fc44381e71502000c51e83d108022d0452785890eea1fcc18d8f4314510f6e44383db1682193c2c487750dba122c3f943db910e08141468b890fc63562146c589110e407c56287e920f10816443838b107623bc5c4408f83ce2a040018a3d0f7610ec541887f011e0e842238a850eaa094c5648c2d108208241088cc71f3a2be416986a6811f0a3421d8a8310fe08140018a3d03ce2a041b783711452284c0478af6851b000c51e8ad90706000c51e8a4f064e10ec54187bb006e079c540897f00461464146825308f21c5c42083db07ba15243e68cc688f3079c5408755185a100e1a2840315910a3621d8a8310fe0a32041c1e7150225fc42088430c7e156c23c893901063ac4784443b83ce2a043dd8003147a116c4bf87570876094c80b80551822331c5d883f10e960b4c31f8479833e13bc2ad85e31206229c98c90e3183d11864588508887700dc21d8a848893039c2ea4205840a112454281e715022a0c2b787bb000628f422d901708c229f41298757198e2ec43e290e30cb2067c1668c1f077a2b44480446188922a140f38a81040a2a0c2b7878b0e3a21d2224c037087721cc42b4205800628f456c803707061614011c87f1682254424881dd0045023e43f86511a12193c2098652806f00dc230843a806f11142248a85011e29fc541800312fe137401b408f88922a0c047800323aa1d4c1024449888a2a1404784250892118453f91d507162e245a888ee88c311146c18a84889315fc3ec443d8b0a2d0221dc58b14fd042e21d843c811f0b8404784610892042a230ca85011e162c2128732811f1204212808f08c1081621c820488c31ccc146c4471509023e04782e101932aec64f8a84811f11fc23c8481000628f436f86dd1716198c54140378872293a001c6b114fe221c001828d1509000e3588a7f110e1a841e18037063618043fa87350e621cec0018a7c806f00dc53e86a108c203245098a2914064b2c25681e7150225fc5368657213210d439f40378d4211840648a131452079c540808f06661bcc2568a6d0cae10d4648905f12fe30bc10387cb15be00da047c1e71502023c3938a28811f1ac453f81e715020c6c35a808f0f8f1c6453e473b86360e3c2484601871e180239ac3d1207620742c4875323a91b463b8855a8d6b1c543588d1f14fd1ac63588317149d1ac635086b1150a1ad453e87bb0da21cce12988428da30dec4bf8425086648dc5a4812f0a862dec00a810314d91ad635086b11e922a12359c873123e471422387ad00291ac6350875710e60dec222853f1c591a864008a82895b12b42f890370fb112b641e86a114fa0dec0f38a8106b6089425646a186f617c404084d3077a175c03c8b67246d15c60408a7c81931a842b88c1501911a862be86568193079c540846106f628a42b885b301920d4410186d08ae3079c5408461102e25fc3118239014617dc8768b0d150a293c5368a7f10521594097446183ce2a042f486b114f5055e23081570d421ac42b8412f9e4a178c09746b183ce)) (q (ReplayFast.packedGroup 6 0x79c01b839d14da1964540844515de2d22012c003006e0e7402a8a5f088a219c35f8b63035229fc5bb8a3d004a000c433844513be1afa02ac03700060e7456780d300aa0d8c0d984e321f21c4a02ac1e71502000c53d8055006e0e74553865912fe08ec514825304b20dfc50981cb061a0e843198a7f0602372c28e86c0861b000c53d825304b20dfc50981cb066608ec514822501a6079c5408055102e00dc1ce8aa714da19644bf82c914fe1ca41808cb7165211bc60e830d0155096611d8a29044a034c0f38a8100aa28f41648a7f0e520c0410782588593218c5b1425381a6079c5408037073a29b432c817595de0d72069c44f02ea293a02ac037073a000c0f38a8106ca034c514823b03c2297c1bb841314260084429856700aa314437d41e1888a219c42781b30d7d034e00181e715020dd41bc8a5f142611145964037806e293c0698cb514be05d600c85ac81a7000c5418037149e29ec033844522223fbc53f406780062a0c52f823916d101568aa84d70e2500de00181e70a6e113c0d690f50f5a1e8c00a803702820d8c0d58b99091220ac449403783ce2a0487a85370f5a00543d18a7f089e1e0411d8241145227ac39481ab006e28f45a4882514bd00de87a87a314fe009611d8ad88007034c0f38a810006297c0128067147a006452780550f7600dc22780b115060fa46618a13181e1f5c25040d382ea29f402a85f1150a034c01280370f163362033c1e71502000c52f81e1145200944008067150508fe83a846c83c320040ba8a7d03ce2a040018a5f004a00dc54181151e92293c542837d21ea05043c08179844a45fa0bac055006e0ef2069c055004a00dc0f38a810e3a0ef453e405581a62a0c2d681750006297c0f38a8106d601540128a6d0bc23f3406986ab12fe33dc4be9213115e1bf20bac1e71502009453685e10f763f3c4c08add0ed212e451487bf217a1e047ef8a7c81a7000c52f87bd00490156012800314be01543de8a828113066c0cf8c6680ab200451e800314be01544328a85085e10b440b81e71502009453680890bc2195c355897f01a633dc3b482f90ab625f4468860b18e6399c4b640d3900228f4001805510ca2a1452f842f085a079c5408025011210943dd8981059101560448425006e015442c8a8480ab08fc12980551506079c540800314be009453684250bc2195c3dd86ab12fe10b42178b37080e43444c08a3d0a3233dc16482f901a607847ea8e6702ea05e217cc9bf01b21b9c4da42c983ce2a040018a5f004a29b42f0865712fe14bc37585e30bca082410782c901d508fe2128037047d094e212803707a208fe42c8425004a1eec0018a85166e0f1c13f825315f101560018a5f004a109401b897f00aa0fac22e823f0eae18fc17c87810f0e216c4a58a8485f3079c54080250f7626043e0423f9822009202ac0550049032621788c48107342c4e040258106000c0f38a8114be25fc01280c9150a04866858829127d03260018a7f0106297c05082f8804b29fc536857103ce2a0438c8a6d0646284c04180c90006297c3668a7f02ae20c44bf8121107a342c4f2820b174a252c2f1823f108a00949294323806e330a064c0c9147a079c53f8037150217742f085ed14da284c09c80fd010208942ec90a714f903260018a5f15e6020e54180c9010507862d7811912f9034e2d886ed042225f2064c00303ce29fc54080c914bd020e53f887b168a2a1400181e7150200dc52f897f010610b42178801147a078453686570bc220a47a785e50bc6234c069810701d6034407786a30b9212dc260916f14fa188c19193290f4d03ae2f08fd5023216d429384b709de1a8c1958e3881a7079c54085e10006297c4bf8a13181e31cc7b481190a4e12dc27780eb01a507860018083100210940f380371502330c0f0810306c6176c1ae8225097e0e7c67e823b14f9078653f887b000600dc66181998b1617c40f0408394fe21ec5a28a85010629b40cc8b1114f906660408a7e810729fc43d8b45150a210c3ce88010876000c52f81e7150229fc2f08fcd10f62d145428cf310861e044bf8a3d162229f43888a2901063d6c0cc443b8006079c53f8a8110f62d145428b4d14be33cc2f28b350bc23f342c7884312fe200451e8f4f045e2b2c1c388608243162c542886f0006297c2f8845109ca048452743f187121eda10fc58b10de01da064c36506ea0dac1bb8a29147a04f4509403783ce2a041f88a6d0cb22f2425f80c908762a1432c80371b36087a21dc0c910de1a3c346800314be2d144858a8305f32eac52740c987e229b40f38a810bc210ec5428abb14fe00dc0648a7d05f2219454181e71502000c52f86ab12fe1d5c0ae8d930a8a3d6217cd1ab15090326064843b150a2aec1218a7f07e229b432c844710ca2a0c1b180e70b8e1fe417c444788762a1455d8037235510ee6498a7e8827079c540837506d628a48878a3c87ff20241fccb09079d0fc63448a8500f2032432c88410f2a29f4181d23b04861742064c0c908aa0c0a183c1cf08d10c0e0648659150a000c52f844b1c0e293a10fcb8514f902260018a5f03ce2a040ab836b0b5a2a0a01bc56b006e1e040018a5f0d56079c540897f01962a143448abb14da1eac3d78a7f14fa1c740448a830eae087a044ca7f0006297c04480b1149d02263aa8d1b1452) (ReplayFast.packedGroup 6 0xc5c6058a69143a31ac54642698126025c2278007194a42d417483fe831b27ac184818c84cb113c1ae837d139e0d8c119843b04ca09a40508275056a1a6c24683f904d910ee7b78d6926d509d64e780a1089e0d741be83630476001c00190f502f21d7413a417982f22a52209c07d153e355c5454407a1921be454a8f7f150d0fe62ae87f0861327ac148806d06110fbe03e8aa487d301f43c08a9f089e0d8c1128c070f521eb41528a94806f0f1c01b83ce82f301f43c08a9f02f20d8a19ec07d10ae0cf442f43e786ee287a01ac07d153e28745348007000600d45468697215100d64378355152a162c1f38c1718921ea401a43e790de115c34788588307012c39e80070b1617fc55d86df0dae13f40c1853b0ca90d563d1871086a717b42d885b301aa26c205ec0bd0a0e14041aa425386a6094a137c44504de21641f2835b05da1a6a1f2c85523561a6a1c6c00700050d2e1ce838c86472cfc144430d8c4a2982165c1ff07f2352213acd45103a28fc1f48a6081c34a84543407d81c201f2114c02700520d2a0f3c4ff09621502017c02f14ad004e0098aa08263141c28089d881e30dac7dd40258f12371200cc55b2069002638c836b218a0e1c108832b107e1bb435d849d0ded000e0f38a8101e229f438c800314f6009452f8009026228f42748ba50116182c47d8019107a2e143d98c411ebe0b2a0fec22d03e6002c28f4133848e1c841cf8e4481e3002441e800301e236b4536802514be04cc21681e7150229ec0988a3d09d20dac4bf8c670cae20a47a785e30bca03ac46980d101ae03ba078c0f116ae284a078c5bb0012009452f8133085a08a40018a7b026228f4274897f03962e4c30585e511a62cc40ae8e6701e10576598888f01e20f9485c4133800629ec0048131147a00645278b75108a29b432c80c71426009452f800302ae29ea063c0fd1bfe176c26c91351be60d8c68c8133018e02346f041579662039c5df4019804a297c00c8a3d02ae1a82088c42b116a1194088855b05363bda0abc02514be0024215800314f6055c1ec8ed7108902d62af89b111961dea004c009026228f2033c4cf00290156380804708ca097a004ca8500aa019c5418a85001202d43aa8a7e816b009452f8003003202d45274009804a297c0f38a81000629ec00c8a4f12fe002419581fd14fe02d62278863210e0f7c24688568013009452f81e71502000c53d8019149e0dac4bf827514fe1c743fd878302ba07f42ba8573001202d41a28d930eb60f9c230427590c60f7c19141fd8e3a1e0c0ae85750ae6364c3a58c9515aa128c28481f304d5070619586a280cf205c001802500ce297a012c025150604c451e81e7150207f453e8ec3149e099c0e08a288353040c5df402583fa29f4186802514da0d4c0f38a81026228f4001827514fe21f40d486a50f4e0fbc514846b18e90fbe18d87311af506a643e830d036a06a41f7831b0706125a1f7c1fd14fa0c340128a6d06a604c400180bb149e10046b6427583fa29f4186802514da0d4c542827517610d4e78f869a804b0c340fe8a7d000616ec012869e839b4bfc0e64341884a4252186c30d14da07f453e8253150a08a413a8131147a116c0018a7b06821fe41938b75052e15945c088ce86830c34191cbad14d90c360f38a81026228f40fe8a7d04a6000c53d897f061a28a405d8a4f20de303c478832b095204aa186c1fd228629f213ac1fd14fa000c32c82531b5a09d40fe8a7d026228f40f38a8106de0dc45148a13047603f48ad91190bb509d60fe8a7d0cb208a400182531b5a079c5408131147a07f453e800314f625fc13a9143145109d6107872719a21bb467081e90f664c444d8425390ce3c7c5d086148453000c53d81e70bd22a020fec229087207f4541825303ce2a040018a7b04520e84379845b04ea29fc38e87830df20c345428bb12496022c3358226861b219c42b85170d360ba47f4427583fa2a0c12982290802079c540803d04ea0f1c13f871905972a140018a7b0cd21e544218e310ea2311c37c82d70946142448788a484eb094c01e8b851509094e00181fd150608a4129825914da000c53d8b871509096643e8401087e421c42b8d6d157d094e53681fd150608a4379800314f62e1c5428867087e26ec28b4229826228f452783270ff6079c540800314f61c640988a3d149e0c9c4bf86570b2616541148a85007a29fc13a8783086e0824135914884531e543fd86f7170a268c7ee808b156a12920fec131147a000c53d81fd1ca6293a113c2d7119d07f60f38a81000629ec0988a3d02ae18dc11385e903fa29fc40d881f07de1fec32b803d0682079c5408157000629ec2f481310b4e28f2113c6af103d07f60fe824703ce2a040988a3d00061c7422d8a7b12fe2b543c1931b1956405c6b182ca83fb079c5408131147a000c38e83a114f625fc5148253044e08a43c1931b0eae3c4c3a58d630b5607f2129c1e719322a020bdc765264100f6438803d1dde1a6a01ec8711e4600f2098c801000604c454140d3850a1d2a02ac02514f900de0bd801a804b000c012823900aa293c01b835314fe00946088a82806f009452f8037147a000c541806784722ffa01bca5f00aa293c22781e71502000c01b839d004a29b432c8a7b0472319c63580e71f02284a02ac003004a2a0c43c8a3d00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2c605080b084f31cbc13c45378e6e350a293c7371ab914761bd92b4883f1e9420f42bd80c20af21ccc3991781146e1768b9a80d321fc0344517871e17ca118c5f50461145639e911e8a0718ec1a645018be240da206c865081913f64cc83e889f73f0c184400f801e101a15fc2bf005d139684582ca89bb3a6c1a644d99a4e00ba1dfcc4b06990d869348012866f3dec1a643219b42004a178c9a70825018e0318446846f2e3c209400794ca001c25f826122f6422a003c26121161c7464a8db1024628e41b88a0f014a2974130908b046e0b1c1b2832114d6001c00181410b2e0bc2190c4c3170a2c4433c85bd1b82233a130ca3906e2283c0918db106ca093602585ff027e093212ac7a70e21093611d804b09b1048e6d88365036e0dac1b88a0f0066298c09181cd80961cdc12a41239b6206dc1b5803314c60dc450787110e82048c3d341558c36000a019c6f3036e0dac1b88a0f1b62245452e8373049a00cc39e800314ca05545308977061a0732126c1b706d636c41b88a0f122a0dcc52e804b14c209341908a6b000e000c18683be849b09340db8db10b020dac1b88a0f122a29740258373154e163c73484bf09ee12c42da83370ff509361268db1046e09844eb432199422992130cdb1036e0dac1b88a0f122a048e0918a5c849b06dc1b58371141e0d946d8835f122a2a9c073837318ca29720dbcdb106ca28e41bb8a0b064201d412681b700960d8493484d9211609846508a4289b31cdc5a982551d1a1a0a1b0c321000e277451d824d00ea2a9c1b285c701ce0d7a190ca3906ee282c48a8db0849b36c411d8a3906ee282c1308aab148634f484541b786d60ddc50580f906ca45041b0836b089a27f20d1c6210005048e6d8836506d60dc450780f902462d4c531412386d60dc450780f9012a0d94091802106b9048e1b58a61170e49a2022c73d223e012c0228a61122a2a9c52e824d06e6048c2b785810d8200540dc80f92306068c0db412380961cf409184fb012a12fc6568e8e808b1cf488f804b027e162c6bb887b09b20112130cdb10e7a447c025908b06ca00141308321027e162c6bb887b1de213662b485670fda3bec5f786d686430d946d88005211609841909269147e24545c38a3a86431cf488f804b164a2454126852284c336c4025873d0bfe17e451f8a3b04c22924003877f000509862fc85ff00ea2e1212ac23b17ee09541908d1c800b28e41bb8a0b1b621364130800489b328e426c8377141636c40d59269122a13920d5c037035500160028a3906ee282c6d884fd12c2060c643400589b2422c00384dd000a49a227eca3b147213646d88003131a292401b928f06ee282c4c68a491f7a060e39e911f10de060a002ca431d4e001226eca3909b20ddc505908b1b62001c93484dd09ca00cc025858b0bfe13f4258875d2179139651d845f147d13765c6891489b3291c1a6836b14d112b607e8d2089532a6c6508a9482670d6c1bd8383017501f603e8132894b01f472d44a180fa1a4a244c07d13d9120603e89e8817f01f405f404f80fa013a0dec07d0379031603e80c488ff01f440642c580fa0b1223cc07d232111ae03e8cae88cb01f497c403380fa00ca230c07d23cd117603e91f888af01f490c445580fa3922228c07d16a90e7e03e839e889301f4445444780fa28c221dc07d1515104e03e898e880f01f453343ff80fa22421fcc07d0c090fa603e8a98879f01f4444434d80fa2a7a19ec07d11250c5e03e8a74861301f452242e580fa286a165c07d15250ad603e8aa8854712c485e428f89d20a5c2f142758056484c4bd426d948e189c51f426983921af205bc0b70c1d099603e8915058908e64c98a59151a16442f485b10ff612dc25c832f065a245433d8c7f126e1c02119cc6b143a2da450641ab800e000c9478b1f14a221e451f418d9cd616da091c73d21b900de03e880300fa001c227803704720634165814104660c5c1bf834d067a2e6455781ab0d3600540d68569024617c44494239806e113c003809707fe0b940a08239011a0dfc1a68aae847301f40038037089e025c1ff82e505d243d4147827f04d208cc8f1800322561a24449890d062e0a8c95491910e96206c3138aec846701f401b800700060284046823904ca1eac87a8659159e03f41368a9f195e08ca132c44f000e0634165814106fe0d345cc8aaf03561a6c58a8014811b01f44014037889e0d8c01b8d19048602343d190f5056a172a046c07d006e113c1b182431a3227ac11d800723c61a4c18490f5035a1e0438387ad002a023413288731d3230bc1e88f55052201c428a9251095d099603e8309035a00dc227836304ca08ec8f18007000609d4449430980fa00dc22783630486099411d91e31a32001c00182b515761a6c55f833d04eb0c5c8c882b71a8a4aa2132c07d089e0d8c01b823b146232bc54f8265153209d487a81ad0f020a8c4398d1b14cd0a8e03e8a99000e104c001427580fa00dc227836304862a7c65782651532001c0018abb0825099603e800700060284119cd45151500de03e844f06ba0d8c1128007000609940ff8d4904660f3c01b834d035e32e487a80a10f02101c5188a45041e0a8a132c275089e0d8c4f58245139e09948f18cb9067a1e041f48c2f07a238047aa427580fa113c1ae836305ca0f1c1a6880284db) (q (ReplayFast.packedGroup 6 0x3342b8403d807a001440091e282bf28640e58a8882971d54532403d800a045c3ae81f708d607dc01e8a69006e0e340a5802102be23dc85b8a8d0c4a1eac7f0823282970e340fb8591007a29a454a8719006e29644c987bb0a862f744378a8d0bd218943fd82390b6236d41978a3322f2052a0afc69b0042005442f810302f105063aa83e8822f0014400811702822d8c8f1414180421d4c20f91e2822f045c010894923c5045e08b839d1e82217c69f8186822f00dc1c691e30f4621bc42f865908d61d7452c8a7713262a343b0875f0b2e045c55387fb1b9236d408380b5865e02d208bca770b2e46246cd8659163902f63ab83e8814318bc2b84005800a028451f8117148602f41aa821e822f0c2405e8a39014228fc3918755022e288482a8ce90f02152c206896f1eb2291a08bc1170eaa028451f8005061208ec0a0835b0712282c2f38263147505060508a3f000a02f451c844f004228dc3d6815e822f1d5418480bd1472028451f8005022e0d946d8823b1a3a0d7c0a081b1004228dc87c815fa29a42345234117822e028451f8a3b0d120ef400241178eaa045c05e8a39014228fc68d878102be1034523415f817a205c01b82ea822f0e342cb8309017a28e439187bb014228fc4b78185185a1bf43fd852f004a07c4076821302f6411c3ad8a47084a1e044d940ed8b2e239c47585e30cda171c73580ec814300140508309071a1fec2cb8a3b22862e8a05bc5470b2e131c49588d7016e03ba050c117014202f451c838d148613ec3aa86250612009437581f1185a25bc0a580b30255052e2f484b7093e278208bc7f9017a0c2451c800512de0e3403f85e90c4a02cc24f811719ae1964635860d0c1e31dc06d8507118e236433d8db50295045e05e86ab0356291a050c0a10c4a0e32050c38d0cba1fe42554033898a248c49586bb04561732002c0bd14720e340198005148e06843ae881b014209b2002c38d017a28e401980050b2e07dc51d4005800a0c245208719017a28e401988630ff6057c3c087970f32182c2f185e5126e06dc37486eb03e2045c6528a36822f0c244b7838d065e1a8c67a81f7093a28fc5538117147506de1c6896f0ebe1d843a1855b036e28dc0a28c8f0a4506de4b7855b10c61eec05e8a3906120f7c0508a3f154e223c0e4870082bf0c245208719071a1fec00280bd147200cc43187bb12de45fc37b81f502be1d7c3b081b7146e0f7c0508a3b147e2a9c03a8c771c36130c00c41b78612290438c896f071a0cbc2918cf503ee196451f8a3b1b924d5c4ec415f83ea1ba437587d30e961274168829d0c1623ec35d832f051100161848005071a02f451c803310c606ec1ef80a1147e2a9c24f40338612290438c8a43190e061485040058612290438c80bd147200cc0028db106ee06dc4328cf51416290c64381850bfe457c0258a3b0b1a057c2f086f7137e34cc38b41f790c6148c8f9869a836f02f41848005016206da0ddc0bd147228dc1c6814712de06ec2c880bd147228dc1eb83d503420e344b787fb1b6a0cbc1d481310ea218443c08c870cb22b9a0ddc429028e0ee41db846708d20a6c14387f9065e06ec0c981310c2106861758a4682bf0e3451b896f0b22057a05ec38d034202f452181f7148e00f451f830912de0c9451d41f7834202f45218a3f06120e3465a803d07de28ec19a862518ae0e146728a0a83432b0c0d08a42817b1eec1c680bd148e09b484d41a1817a291c809838c817b0eac65a8867088a215c2b587810cb21fe43dd84fb12de0e343aa874b1f3a1bac13f81f7053a141428380bd1fd2183c51b832f02be0eb414286a302da17940d0818b01ce16f21d5caff07190cd62228afa864b0eac3b18d4485d74a3c6174261864e0d120b5c24102d504fe2808014814b04e417588f6808b145410c4007824636c41308a6314720dc4507800706ca17fc022818314d61c645078c47097e0c92003ca3906e2283c6d8826102460d940528007027e086452e413f8bfe012c09f80150b760cd425884c9001e3ff464085b4899316ec31e43358b7615fc27a85690992365419a863d8ff218f219ac33514d643d46e08a4a866b298c4d58a64814b29940918a3906e2283c19a84bf014a18f219aca39066a1bf231ecbad14b9015e02c80568aab1c6c2aa453f86f614fa134c63d04d1033e33280ce8be710e42f9464b89ba468a315c8630c55096601e82588163113c05846078c0e1aa230fc6070ca9006e303801a803b181c00e40038c3e000a30cc6190005187630e800282b7056c00145118a22000a324c64d000505460a880028c27184c001415382a6000a0acc1590005143e28780028c8f192c00146458d2a000a31dc685000518ce34080028c4319fc001461b8c92000a30ac6470005181632280028c031a44001450d8a1a000a124c965006d015e02b82488aab002c2aa431f81260c7a2fac6f1138d17ce1c28b068bb300ac4da40ad8e4a02b22ead31b1309172e22286be813b02741a6403b8e5e00ea0c4c38516e505f60c4817c854b0a941a645c9a0e20d322dec021216909d613a841284cb09941f743fd8b220ff22d6c7190dd5169e0138b048aeb0dfc5af413d86fe04f22b9c73d0d39103e561840e88e721fc2394571805626c2014c029135905de2ff81768a8b1104744425981420962166c7d90599) (ReplayFast.packedGroup 6 0x1cf418e4245821611ac3a98179007e04a643d858b2246091444f87f305da04a2122c87b0b16448c18882df0253162c43d880106c60d6c1cf812915c506960d2846a840b00543d38b26834b05e43a9810b10f620ec01f81a50812105c15d802f06120a140d3c9b7080d0696085858b0ea605e4085887b034a1fcc3fb87a70e0627cc36e81b513bd06963a9810b007e21ec0bc883b037608141888015034a06d40d98d22834b1b740d281a71a4508163a9810b007e21ec39793808377025c2c187a50fe61fb415d8731063905e608587530376091443d841f0216091430a8d0910f60a2c00981bb007e101c2528179068e19bc1028316868f164414c85430ff6211c400830906560ca4425842d085e013c19185070ea105e608582450c2a342414c887b0376188c3a9865912b20ac415d875f0b22104c0bc8f37005e050c1e6424583762524165828b00260d343b18765007e06ec2a1840708261232102c095078203f40cc41bb821606ec32c862308260914310859108d634243af876104090a2e0858cf508d501c66da89a080db01c4036861e84c30a5c4e841bb8376091618b858f0c46042c209846b19ea1854684875f0ec2004c3378205840a05e4017420588ca3d840a18f36837700fc085846b028e330c43d8198828f17c45e6403f83761d4c0858887007e20ec235403f8376051c085888708d618546848651063209840eb81df0daa0b9410287a7071612441b2838306f6111c18480d7041e0d1c193802f12ca3f9c00d801d0516091493b803e871733d4009843908f600bc6e3847084c3042c2358d09063218542c881bb110e125461f84390612370401741c38c0a186c03941bb821606ec5c1846a805b00b400a41bb8376051c085888708d62d042c492be83770c5c2c781bb0612104423541bb862e051c0858dc1005e4b0c17284ab0c4631ca0a3c10b08261d4c2358cf50ebe1d8400988010612110418b858f07160f44200802f064e12740a380151b1e3d8c172836501ae09820a3c6590a8618cc0e18147076206ea1c5c8871076342436486c707160c642b587d909291106443807908820c4c24e847510751276400830908820c4c65882e501ae221c1e88401168200bc2c4849d23c20982255c75304c611aa251c50d0c31127618982ed0fe50ba618982e90fe50ede443863b03ae45aa1dac5830c661b7209ac5950b26186427f87511ebe07cc09a4285913e111a0a3c3b7076a051c0a28745050a13bc42586730bc50f964338cb5088a0f9428d915a8437086c081851c81ef068c30e853101ed0c8e1698322878f14641e38e30891b252c58843bb8c920eea1e3c27f21a20f1a206c8630a461234652428f97020a3a1efc5790d710a6e05280fd0f3e0b4464d422b8cbe14920b2c4ff0c31042e21d875308d60504115802f02161fe40b2887d1002100413183090c4606841c28c0905c9068621c83c7219e270c2488d49220d059608581650026050423587610ebe10ec14d83df06662c440d082ca87bf07ac23543a990861e741d443bb8c8e01ca1dcc01d003603721d4c4e9169a182a185c5dd1bfe0fba14dc013053607ac203842f085a10943fc843b08260ca4195830b07de42ec2238eb5041e013c25b8b571dce0b2a185c42f085a3ad42f1931109dd0a6e3fc843b05ca0b14400830901ae0ca41958c090c7215c42da410b88d608ac0178165002605043b0875f08261d4c08582cb094a2bfc3fd858f062e0ea4212830b080e0ee417282c5053607aa1dcc0fd21760d8c22382250e361be2185c87d100210041318fe707921924323895d02b2184c039830b1d060c6400a815b0922125426a81e30252176a1d4c1650026042c58882ca873b182c48787510a3e002c2518c4716ca1c6c565410b95fe042a1c0cb5705ca035c0f5410b84da11ac115802f02822d5c0854157818e03f491d82d082171d4c40083090216101c1aa82d102ad0d564ff844b04860e7c1ad41a1880e0c242098843169a0cd43c0879d035613bc0d0929a866b13a4192c8e91085042e43e84011d5e107c3d3810b05d705641e4429b81ae0da471c8c8900d613bc37388990b69098e43e92b884732d5c16241578876055c172422b82ca004c0a0846b087608ac240865f100206a424080130596129411c8b1104c602ea11cccbd080d08ae2358141045608e414d81ea85a319143008014853709b421d81a905132d5c70982e483531cbc5008645035109b65d68316847311ac0b28013028212941658801061208e46e084130ec21d7c2c7831705122264277829b04da111a14dc20f1d910a2613684470e363c52136c84b04c70e0c18d887d084a138424b806f21760d7408181e28473004c1d086ca846718e43ed422b864e07ae400830883870eec1da81450f9906ee1dd87470c2106de30c9247000506ae0e481c31239068618484510e22111a0b2c46b028206840b281aa8343218c0d0865910a906ae0fb8316834310ec1c686250b22218c3b0875f0826215c0bc844f005d059621d838d0c4a177c0a087610ebe16ec24087ab0f5200541c6859708261fec0bc8c570b623cdc01780b302ca050c0f5838082f305e4283860c830f1d740c3880114ed061e3ae838d10022a34312838d0eba2a3432d803714b21d843af89930b2e484c25b817882f7130473441798ff63cdc1968912819b))) (q (q (ReplayFast.packedGroup 6 0x1c5c258856f1aea4dcc39b8a3487172a7453586ab0f0232ec3c3838b146a2a743918755132e2b6c56484b70972081c20e8ce88717134c1c5441d8aee268449b438b883a01e41de43058be20c1438a82b50942267c2698b170a690c161828e4714ca052c52586ab198e3c942198644860b1aac18287550f0a1932182ca55197a079452a8e210cb20ef2064c0d10d56205c40080c90bd60be607f87fa81930324122c40713f20912064c2f909f60ad4391836b14ca29cc064830485f330e43aa82f884271f2467482ff04250be63c28841185a1efc2a485210aee24dc1e5849d125a414a108ca6506ca0ddc1268a1883db21143fd86790cee0cb419786e9197a03a625b879d13c1034635582110b7603440098a9d0e461d544008a4918ea2b6c51a84b9071632ec54b87bf0dee1e3417c4057952e2a7465d875500261c8c5648adb091207b402b93730dee1e3410988ed04f9034610888010c7203440a0814b030a0dac3aa82b503ca2a443158e0b108607a45d28247041610bc56540d18422200431c82b5074218f4074830905960a7c203841303ca16ec355884317622c2c21788c50bca164406840e9856a07943288a63147203a42c883388ca31aac0f2864d90862c2c21786458f7e30b45c884b9140918f61d081e5056a0fa45328a4315220dac42081e9217a1ecc3a58749174a1a9a31cc3a1071618a40a0814b030a36c43aa862b894228bc3b0820f03d23384376857101b21762314c4a108f215a62b484070beb382422345699b621e1482a87c11a0a0bfc2a6c1e90a290e2e26985f1162e1cdc2a642f984fa15dc492893a84231aac400802504c208443aa8a9c84c31d5453942119002205c3558025028206141b5814b0193050411b858f0bc21d843af8f4f06b20be4277897d0cde0982012c3a1004a0ad4064840700260c5c184858f07d227e4165829f082625e458585e501a31fec37484b70381032615a80c9132e29ac54e85eb14f232ec54b8a4906c2178456d917f159214bc0f682110ac60e2a064c2b503ca034452e8a7314e228ec14f8339167221044fd8591019103462b481e5131a034453180e9147115a60f28a9114863aec5d685ad10820ca410886790e960c8c588402587420094203801307d227e418b83091c12111c2b481cd08ad15a6223858f00260fa42038979039a15a417284b711b915a63798cc716162dec21285e51a4624940738d0686733d3c3d98514804b0ce44cb8a6b153a17ac53c8a4906c217843918adb159214bc1088209004a0e2e3fd84b70bc20cac0e085710bca02247e64339867229cc51d87230ad10ce618283391472163c3fd92f10e460ca4108851486730c14068c72301a2163c3e082ff0e461bf43fd81f10a29034611b8f3d06d61c8c67b858f0f261e440f48cf3071617942f180eb01b203442fa430594ca262c23c8a43048e0dac5d6832b039a28647b480d7096e176408c81c1067222cc48283048bbf24dc2ef434f934a0d3c3e046138c7600522efc34f0b8d16762c884b90b39171e2bb89a50f9116f64df86428b1b2684277418f8ce2063c63344ff89fe0aee31082ba8ad32b2410882090a2915760cf88c48aa7426417245159762331c3c28c79033e14520e0c329038114e6172862b039901de2138df08043148c3158b630042157403b412d839218a409645319abe418c25f80e701de257c1ae8107073d146e7a7851b02cd14963a082e48a3f0b5c244451b8a0e1aea284c50914c10e26003837722f907361c481cc86d70dac003451586462be2284ca8f08562942282ce6b016d1386000846708d213848998a1e89c321144218b4d20ea0b3c46281cb0392044450641b5865e0eb43a885070a0a27820d9c4e108ce11a417981b90fee1fcc36e856b0c0e2d6c0da81b3186913d654e842b14a913865358b7914b913564c688410cbe29ba264c65b0cbe29e2262ca510af632f224ec49d14ba1f94532449d893a29cc255ce81149912763378e070fca295223dcb4b16f229ba23ad0bd152d11ce5358375146910f60cf86c484bb090412e441f8cc2182a17bc14b0dd10b7e3fc83af0c1d0ac617b82cb0e5e162c158802f05ee0b2c68487770c2a21ec3fb87ed06321e04203808105be0c5a158c2f71a121ddc43d864f21a20b2c397858b083e1fdc158880885ef34243bb887b0b160bdc2238141087911ae193802e88830b2c0a08069088e10f64008d8d0611105e58681df070a11ca20ac4391fcd10466638b32820b10e4120835b06c60e1408243f5869a01fc54643cd8e9e1d2c3cd8508836f06dc1a840fb83a603ea18ac87f062a2e0c21e8af6876318e431a83f50b82245a1cbc63b0c310e2e3c98ad6862b21fc987883b062a34221b7c87f0c2a20ea18ec31b171221f41b742c383be0b0c3bc426b84d63fda161c87f05861df429c831c81f703ec2fc8bb885870c54161930e86df10541cb43478f161c7437b87fb1942164c2c785950aa619ac019431d90fe34243704311806626aa176c33306de018a0bcccbb153905060bc814085bf19bc42342bb8c2a1862145c6231fae1852016d2370059091665e802e834b129465e417982f200fc085875308d621ec41d81a5012e09142b58284848b160c04a887b0dba1b5c2ff910a834b06943a9810b007e11ac43d81791076091467a87b9050b162c3f987ed0576) (ReplayFast.packedGroup 6 0xc5a0bbc4a502822004184817124fe0aea0b8c32704d903a600380ff005e03a46e3800703d503a6003802f00260324158887b1002106400380c910020c2407481a7088d03fe0038013019203fc16584a5039e0a9c2c8880106120ac40a0887b0b1605c441d90d10252079c3a4417190020c245c4883502c605042c8841315fe3d3c0948d8d0e961f4c19584b1096e15c4223827f05021aec39e88090c1605dc18240ff800e0324400830900260ac40a0887b0102095407f84471076083c86882150e2a1baa094c7fb263e1bba07fc83510020c241588141080e21ec12a844708a2083c37586ef0e2a17642c5894901ae0b8c00a82e51ada4ca204cc43d0e720b6c28f4007800e29ac06480990bba178453c812914b620041b080ff14920f4c2d187fa8133001c04c8a97032e20040dd41319b9e1c64618859103da1bb42da85b102e216dc09884c1094d07b625b85710d46244c317866d1e6d06ee52d8719132e0d8407f8a490ff607a40dacc310f6638ec44c84ee832f001c04c8a970e3220041b08a490f6609ec2c887fb059e07a40b3c32b0ae24c7c3764099800e29ac0648201146a026452d89b7032d04463a98b890dd2058c2b840998192001c04c8201146a0c840dd880100fa292204cc5e1010229e203ec20f0b221fec194832b0f661bb41678570808b03f403e400783da001c0228591052902263ca866f0ff636d44258431086606d2022c00703da026406488010112432483f81110bc217b438c8a71008a285a088c36b0b22370459d838914a502262c88089022217742f681670f2a311c65e84bf156228320b3ca411b82294a088cb2302221e540b392848223139459192710222294a044c6cb0cde29347d68a70800f07b404c80c907422004044897714c628e400382c105160e263ca87190b221fec0f487b3059e0d6c1958c41026223e47af875085831c642c8897714ba003c6af84c10ff61ecc61882cf0382157a044c0c901120a9e2f8812885171774094cbcd10f6162c280801508960a2c3708129171220d4696428b9a1220dc99c416784460d6c1cb88e91135022640081ed013202241b584e5147619bc5c24089813207b440083a10112059c2f081b38e3229c20b3d07f0b221fec59d832906561c6453882a70cde357c414842d140e059a044c1ed0132032440085910b160e843fd8b2305820ca419582930366178453882a7071226bc12380888367032440082c10b2221ec2ce828b10760f440d9842d072f27441adc2cf0b3a0d663d984ee859f164431791ea858328ec4b0898c854f2de4870428b8c46342414585b1053212dc2d342938ea62e2437586e902c622ca0f6c0c910f6185425c880104f607b413d80990c2a200436586590c3a016c0a1842b197a31bc4b0427b8192073e30a887b01a220ec8688589039e12743198129002902660648081013104462c882230b3a02866da8b4d10861e7447487fb0bca182c19786a30c2e12dc23389bf0dd20a9c2774099819204440508801013228e46e38a4a8133044405080991b6209ec2158389146d026611d827b084a10ac526866f0132319a13dc59116f228ec6e08a4c840b10cc21887270b221fec196832f075e184479b8de5036a1d0c283862f0b6e1baa088c0a110f6200430a84190222188415d8cc30c3a390496285db076a040c10241118142200408881ed94723edc5254111900221ec0508615083203a46d886ab00b610ac08883d3064e32f49978469059e41d45d689d4822310ac51d896f03da17843a9875f108a20ec33c83d11f9a11a4088846683db28ec4b78a371442163c39381ec81d31854398823b0e221c3c3d38e41072d02860dd80e90102200451c89770b2229740078255144a1c9c10787fb06520cac3d986ed01420d6212ac711052611343d340e98376200443d80e9084a0954160827b073e0d541ad802d00f249d412085830f4a27ac3f992c510661b7213dc3a71599095640081bb01d210b4217842504aa0e84149827b07130e24393820f18ea1d843af81e90dda12dc2d385d8871310b42c88a2712d62eb4337832b1052146c5d9427b947617845d6866f18ce210405c88290f0209ec298429390f61cc4388823b13fe1e9c3878363052627cc2718f611a1245aa074c255010203a212ac365071236c45a980f904a903a65bc897b147610245138727041e07a43768ce10446210c5a680e88813332c38842c18e6208ec6c48a008377200443d8615039e1e9c38880d11076102486881bb26da162410a92a7040a0b0438284df08aa143c2a040d1839e18545c4883502a60b9c068861c8833106455b44b98c424b0224ec6d70dba4b1c30e448990f6177422b81d5197e1b8441b8d6c839f18540b4c1590c761872089c3d30225043e3108cc28113210433986750ff60ca46208ba5159501763c785e1161e1c7418081690112178c4708937091201741ea85c708de0aac0e7825f196e043c37a8ffc891313bc20e82450e3d10767e78b5c844f067c11344038c42174a0fdc20f03f50e2e2368be508d1063e2a38549179105a61eb846f02d205b47ea40898112063c2364305862e163c22b8552848b14a42958c5c845b07d411640d18c660052064c0d10192015c122801280af0c145358a9d14b61d541c5805701fe29241b083d308062b6a02bca6b06662a742dd8adb00ae)) (q (ReplayFast.packedGroup 6 0x57c7a7832b011f1ecc10785710dd9011606c804500121eec0038297011e298418683fd0bd21ae46768b6a811f03640228007052e210400487bb170a27443cd893707fa031c0478a86818f18942f483de811f001c420879b052e27443c08983011e031c400823906b628fa06cc04501b203845c28a6281c3001c02280d9021200243dd80e081e313a407887fa81c317a463b8b85108a210414b84e9130e10943cd88e90b8a182c46a80e10b76200452080ff02ba432485d8a1681c321043cd8b8509d20a5c2f48a7101c2163c08f4109970a2a1a06cc0d9000e29844bb804500121eec42288410f3603bc0d38a5c81df0a5c2f4858f0aca39dc73487fb1b7e182c467832f065a088446d8b6b02121b0206cc0d901de069e0228009108a1094089830305a103be02280490bd231dc004884510820a5c27484250f021e6c47485c50c16235440081a7020e03bc51d80ff0e4e1c4451340ef9cee2eb405c80ee834f01240d38a3b02ba28420d3ce771cd2039c25f835d12be0e7a0aec15d1915047e3fd8dbf01e302e411081cb16d61b0206cc0451082001c00480450f021e6c3ce808f108a109428488010226055c1aa82d0811f001c553866714de00243fd8cf3108a3194734842501ce02e425f835d0442257c0838801073d0116003808f0cbe19cc337867514c229bc2c880d9150e30cc38c87fb0df22c445d2822503ea109456583631002011206cc08f0cbe001c337819314dd031e3938a2b047643f2047c08f0cd219ac0d380c712ee298c3ca87190dee1be48fa82d7114a233c1ce83ad050e047a063c00700121eec04781a71002048c334866b01b2031c65e8843085a02142e688f511fe24d407881bb22fd03c621685e5084a17a44c392711482057c1e380f117a9031e091866b0cd227c441f87950f3a23a406383a8837707f41ce8dcf1ebd06ae09c80fd044a4b242ed40c7920217a406390c90e4e245491e838a834f03640c9c6590012044e5df810309cd03fe618835881b3023c3358669000e0dcc06c91a10f2a1c6437b86f916222e9465e88a5010a0e7447d890f11ea3d7c6e781fc81b319944bd800706e62a9c335866900122004091807502be036465e884324d6109421685e50bc60f1c27780f181e21d843fc81c101d712dc09440d986e6048c332897b154e19ac33487bb0f021e7441f88e90c16031c3938711165d031e49b8c31067e15e407f408f800e298406c85bb018e2a1c38c8b11085e10b404740c781b2001c5308801024628fc0638a510a12044c65e40c7824616ec530865901d6210c212842f085a23142a180c7005a450c1cf40eb8b7619643cd879d118a064c0ce80c7142a0b14572811a81b3001c53780d910024cac5d640d9800e29bc33c86770cce29844c18817034e20040918a3f175a0ca44218425085a0f1c2e285e50bc625040e080eb096e03643219212834f001c53786790cee199c5538a6113061e74474883f0bca23844008123147e2eb419480eb1f9a035c19d8306832f10ec31283ef062e163c60480e4831f2ea4335866910860d1c16b8327119d057e4a1931081ff06ac1d94049846e25ea004c007017e002420380ff02be0fa421d89f90596050415a829f197a2c2c27485e3100222a41848e090ad2012448a82e5058a072c1b4937e82bf0b2c0a5c43b170e0c5a07fc00907d2001c21d80bf080e311418b80ff005e10ac5ab82e51d0a07aa07fc009000e10ec1f480bf188a0c5c0a083a12286200431440258bd22982004c025056a001c05f81e5001229940a58a6305ee057c6f48af91f3a4bc44fd8b71074207cc14e86a68013001c05f8025001203fc0f28d3b09d22c2c7e3860b02ef243c086c10d185903fe0f28cbd056a2f1c8fd875b13361452004c1e5197a0ad45918a891c162a445c2884305ae22ec10584e90c160e7440088fb03e6290c0048f5e804b009400380bf01fe057e4bb8a611c8e2994525843715f23f747928843075a0a1c305811f913a1fea07fc007004a03fc05f84c51f8e13a4585860b121e1e145d88cbd0cbe1174086cff7079503fe05f80e9151213d452a85e909d2211442183350cb224043ce898b1512134c2e985db0bf2039c50c815f06ee3bb4236838b023e0f5c1ea872704a221da074c0e9017e131407f8c45095503fe5998e2114a903266678a3e804b001c01288010192048c0c287550296450c31540c9874202fc8a18628804b05dc2c88007017e2a9c1d080250c4620040648e670b6611ec07480d9085e043413080fe82ef001c01286230c92191c039829910022a9c05f80c90de603fc5e38261048a33fc4ba823725fe199425b818f09de0e6c5e44025800e0ffc0bb880110760f448688519154e048c07480bf019208a40128bc704c2163c97f86650ec20a3c2774177800e1d4c40080ff804a03a605f8e4720b1009605f812301922a9c1d08629048e00940e6800112ae28646228a1081933cf403a8840800f001c0098407019221ec15880e90bba03fc2528177005e3cd4423417781920a9c0648007002603fc0bb80e90bba0ac443d84570b161b5c370848903b6181c5c480970ad60a1441d417782ee073c01740ff81d2001c00980c9056202042ee887b08ae162c39786e103aa076c3d38b890fd903a6003801301920ac4203887b01fe00bc07484a502ee211c32c866f2582) (ReplayFast.packedGroup 6 0x5e448780c88153001c1c18401087225946988fe713ea4414054410d858a1c8c1338fc7031e3c947ee860b0bc6243c064817906e2259c1ad810c82f31c8c591817881930324086418f89b2055c51b4177858a1c8c4c18a15147e05dc1b88178825704d48eb8a23141a28dc64480d7025506161d28cc682f338ec07041778e4615ec5e38a3f0f662be456481ef0a29059e2c88625201904ae095827318e905860bb881282af1d543d9854c8233001c22d8a55146e294c3c5818e80eb28642f78a88804b01d454e8025000e17b42f08a1f14f243b452484b30096465451a409b8bba02c422b4075800e21fc03a81190136077c1c280fd07821f6469c8f2b22b502c65e6813e8137009427e85dd00ea046404d800708b6055c0f288010162492c86f88410742067c4678501058e0d220abc0250bba01d408c800710fe11fc26980b118fa175c1ab85d1157902c627e80b10bda0a845054119804a001c43f8457070a200463e85e1240101d601285dd00ea008e0ab8007070621fc08c86d70c9e008c63d87d882af001c2a280788233001c1c1857f0b0a046209ad25500c504663ec802281ff149c00340b1946e117439185a10161026e003887f0c2a0aec31084030dae14b472040758bba001c04d8456804b01d4003887f004a2a7407f8179100229240ab859109fe3e7207fc02500ea001c43f8801149205840ab4025804a04643c286fd185a0f2c6638bb115f21fec0f782d3053a0eb4353402580ea001c43f898b02ce0ad40f288011486061401287f90b22164c0f486150c4230c43d988991c16169c07f86ad026906161b882ed1432077c8ba821882cf200401281618b22057e31083bc80eb001c43f80750bd620045248157953a001c6e08f3114b628d41c18c7c8233164408c409b85860c5203ac0750b22200404d8025800e290c01286230ff603141c28c831431048e488832f1a6a1aec25b85bd242501d6400807502331854089cbb1079619640b2409b9002026c3fd8723064e02c63aa833881371c8c79e818514761bf43fd8cc715f214bc2b281ef075a0a7419140758c2a46f45218025800e21fc3fd80c5064e0e0c52a84a1145e10041078c271075008625086e8800f001c40080b1004200941f7834b05960fbc16284070826001448a81fb088d00960108007004a02c44008005071a07dc206846b15fd0096003838d1002001401080b10876009415a8625059e05040714025800e00842038801000a009422883690a72018a012c007016200844008005004a218c16487a31632026a012c3e9071a10ec3128591080e104c167859d1c26399c2d882e5116612dc0e6844709420c0445f88ab008e097a010c0b1000e200401083ef004a09945d190c9164617a403a4021816220040918021000e00141c68113000e2004002838d059e2cec2c881f70a46103432c87fb064e4cac195932d14a618940bd819482270ad40944021800e2004058802102460014089838d02320c345328d05039a2f3a08cc38d02321c8c094c2cf1676038208cc6f3071a2a2424f834b016e29ca089c83d069617aa058c007100200140588017064e0eaa085c65d083d00864318020815f196c043812d19ca02bc46440b78c4a16c42d9865b22d2021c70d8ce50a0900ce2c88db5038e16c425b85b31676167424f80b713421fec19786bb0c1627345ac834f025a00ca05bca710cb645a40438e1b19ca02da02ec72301d6339c376876b083a00a402e8f5c81d712dc2b8867b05fe0f540c885de819b08cc066408f926e15dc1094075947e28ac0fd8a8680d7178c46385e905e21c6441c84ef1a6a24bc3ef404f83920f5c23440458c6a16fa004ca6114ba2e1c5314007800e011421d80090026013c66982ca809f001c21d86250b22004c20386f310020c2460482e516ae10ec32f84e910820a5c3cd819680130114009800700120b2c02782c51fb20c2a027c0450026002416580070876101c03a87f90b26165413688010612023c5d28b850cd219ac06b836900d6013a053c2d11cad01d6022801300120b2c003810b0876101c40080750611023e05382e480eb1fec5c2866b0cd22e94194832b01d6013a004c0070012003611c83ee801301140048007080e00342c78317100201d401781130c020b44232811880eb0c24009843b085602ec7428524801b01d40228007021610ec203800d1002023c184411982ae0d52047c7fb1e9e04a45ab9311065615c4172838106d20462006c6f30026001c00487bb10020c2418b8407087639f420987fb1e9e04a46df832b096e22cc2b881c1001a1bfc33d86eb1262253447a872b079a114417d828102c208bc80e825680eb01140038193090101160228007151e17a4535899700ea31dc40081231492023c54b871901c303fc3d981e901c1023e02288011492001c0918a6b151e17a403a8c770012057c04785e918ee265c3fc8b57143e072c64489571652202a0afc045100229240038a6b151e17a403a8c77001217ac047cf4f0ff60cac1008321011e28d20aec1ab014a0b4208fc88f0e0101d60228075152e1c640038a8f0bd229ac4cb8801024629240f4815f0f6603fc070c89902ce1fea06cc4ef1242155444c40ab815616ac8ac40c78ec2307437540758cb201145358009000e08042398113040228d41908a8f0bd217ac3fd880100ea)))) (q (q (q (ReplayFast.packedGroup 6 0x14524403183ae124a00ec01d0047006c20b8006803b006c00b8007003a28842c887fb168610e44b2801714120134018401d8036008c00e8a0b1b8e283200ec01b004617b400d858b0e4e001c43f8dcd1646007451b85910ff636d4197811106a6188c029883a80d319bc1028b7880a71c9c5918007003621fc23884870dba196410288448063162c2f680d7000e100443f8c830c46098c1ee8b890b6a0f6c0ee814f0962255424a80150fc2159c27b4023814e001c200887f0b16008c04d895505d207745c440238b16029c13f8007087220f443f801d00621d2c4c6875314760ba40114031800e10043c0896107b602044a48d6d0c0d0076393807c80372004003801d10fa005c01881f700d2100421c8965014e41bc0298d3112ba255424a83190522352489791a9003605f413187530fc22f0c03a8a4902ce28fa03ac07502ce28d46c68a9680eb28ac6c68a8680d3007401881f7002e01a201fc5dd058a0c2c55880fd070a21a46fa4031800e007443e8031080210e44b280a7018a0e144998d3106c6255424a81ff06320a42018c075007e2a9c003801d10fa005c05d84450062405400285cb16c616443c087a9031643240c480e105e21fec9968b4306564d5c37c8b21090502ee07180bb01fe29e2071ca6f26562c4a05dcaa7002e001c22d84c9017629342cb84d5108a1e743cd843d119d01d600e8017071a014c034c0bb00b500fe184801d087601d40718007007e005c223828900d1038e03a800708760c5c071802f12ca050c3128b6e81c701d4627831680eb0074003803f002e111c029802f02e206a4034cd8d0595014e003887d080210e44b280c502a605641c28b8903c6098c24a83190775007640080118022005c22383e91e620c2200bc01d000e01a40298007003a0c6c00b838301f629e40298017003a001c18d838301f6038c400801d00ea03fe2cb82f881f7001c43e8523088a356c2e540e3803a03fc1c680e281a3001c20080d106dd009631d802480a7001c00e8069003a03fc0038383063621f407d8053150e1cf45db8b41167a401207fd125000d03ee41e8007224a038a029c01d01f6007403a801710021bcc02940fb8de620f4071c0070a8a0e0c18d887d0e7a2edc3f78b41063a401424c87d91a6235ec054cbe1034501d60038383080210e48024053907a014c53789af1a75014e41e859700a64aac6e0896080a7165c69d89830112294200ec011000e007403a8012803b004407f82cb002e052c0088017062e163c003838310fe31f401788011b820c2200bc801000e019c00e9143002e07dc003845b102e0b1402987531712058c0548a8f0026265c5248a1f152e0dc406b871901c603ec85e87b3068a16946e083b08153005c0fb9143003a014c3bb800706361cf443e8bb7168202a41dd83830a8a12641688d310c39014e003831b0e7a21f45db8b4100a61fbc41d8b5b05de2622054c017000e0c6c39e887d176e2d0400e8017000e16441c180a9200a10945a58dd281f70cac14940c5800e10040d040b78882001a058c1d70886125a012c00703ae185430e828d02a22e2200bc801002d008e2f880b0802f005c00ec5f10045005e012801107d2004c21d85bb0612104c003914300ce0b2c15a80a9005e0c9c3fd85950b26022c7ee83108023200400e8007000a219c41e80b7081603140088017064e3132062c007003a219c05b844510ae3e0c65a80c5000a0e3455f83e509420bb4162812881c32a1c50b8625190502de003801d196a219c22288570ad600141c68f1f04a600540d78249016e29cc2cb8aea816f007400280c5000e1acc1298aa7196a219c22288570ad63c7c00a818b0de60e3415b91e50b2e02da062c007003a01d65638025800e32d4433844510ae15ac0128f830f6a2afc256830f22ea06042b04025800e0e0c65a82530476078200ec01d004a2a7425a8755037900b63ec802c803b2004003801d00ea0e1406280251512262c22d8817148603842508a2f24f202ec176820f080241bc2f98aa7026e06e4594817f0dd50386003801d00ea0094544824701c203ec1338c3881c3091c544874101f501d64008025003a01d450c8a891316001c22d881714860dc408684a1145e02ec10784790ebe05fc3fc837104660382086c025003a2a24003824701f6450c09b8341108903ee15a81e51522382c6a5924b1bd2022c16b819f073a07cc565401d90020072064c7d91251029e20a8006803b03ec0648025000e007405d8247021a07940538d3b1e4a3f747e38de90bca17348d08b35126a07f45d440a781fa27dc69d80a6821b1d041a08411108900760648007021a046421c801d1fce07946974119a3ae1bf200ec007070a10044b285f3059a43c48678d8f03b2090492e801d09ae144468784ae821b001c0648025021a079408c88410cb2395c935411983ca001c21c8d2f1fcd0436133874124d62ec207dc0c9004a15ec5e38a3f01f62944995810d0bf22d1a086c98314de1bf43fd82090b32166c35d8b7b1026210a07dc007087238047f3406781fa043407d89f700cd04362fc8ab081930094003872302ee032405d8b23025610e47f3827f021a3cf457c410d8e4604d40ab40c9804a05dc003810d1a9602a47e3924b0192058426c40c9804a0b14391800702ee04340548de924963f1c59181191026) (ReplayFast.packedGroup 6 0x92c0dd810d0232008c07f80350e32031c10c80fb01a20e3401e90bd0b2207cc6da80cc84a708ac1258023071a012e07d873d00961dfc48a80e08497008c56180230493001c438837b04dd08e60118199993a001a0a3c86f0d12051c0cc4131a2f204c20d7d08d035d08ae01182298eba089e807838c841f08640fbd32312d107761e089da82df17b450b4165a58a1b7206dc795245503660718cd301f502ee04a86330cfa0552037c007110e0dec03781dd0c36161c1da87d8813743b4003408d843208a2011c08d01fe008c07080e301a204dc0d3817f003b1fec6da8719065e159400e408d8046016c0468987152e29c464885e10b1e2e0477a8164811b1c6459180bb00b501ee3208e8a809f0864827816f2099008e02780e301a2008c11c800701fe038c03d812522fe210c1128425259901ee003837b01fe1c6410589a3026e01ec08685ed0be2075c03592e30b22083c2ce809b0c16013442684b10dda42f44df82ab0ab5013e0278a97132e036a027c1f7009e261c5298a6324e20f645b48cb30c7e3bd47038cbd0b72155c233404f8e324064591808d0eba013a046c21903ee1c6410592dd26462c8c80c80230d5616ec5258227011a252c418810f108a27542af85ab01b228340df819d124a1fec2f6811b0aaa02cc45c41f780461d74807806a82af0ad486481338a8a075c09f40db94b602ee3ae871907e6013a035c0070be22f349718402809f1c64991881d217a0f8c25b84ef07ee01c2011c219004604dc07f80d101c603ec4d18fdd0116182c05d811902a2013c1c3888f00d502ee07f822b01c5008e01190c9164602ec0fc8245000e0cc43b887730b764b7410580db03ee02dc530850902ba0f6416284e081b70cc4528815714960afc48c824a8177086401190c9164616ec05d8a97151e296c25a8a350382280c1f98ea10b8203644668db50ff616cc2d8832f019a036a05dc023219204ca011c247004607e438c83310ece07e459180bb048b296c0e087d481771dcc05d41f9950e18dc98240bb8176292c0fb8a608047001c12282b50046010c11780010e32294c5438ef5181a18dc7508fdd117a4c6c2ad84ef0dc61b9430585d50b62210c3fc889905aa0b640fc424595a604ce6018b230266212454341339dea04cc0fb8c32847304640b88cbc845f1c6454b422b82e204ce8bf8843044a109409942298c4e08aa113c1e714a625cc52d87bb017508765318977149629ac53087191dea07da10cc333000d0856012802e842715fc413420f886638a2104c205025d018e86f80631239081633c8e02840333c452841ffa6c2068a0fdc4cb099e1f6499841f79d423f7400b41f5820611341ae41d783ae221c2c5868b19b5059621a85650e7e1f3470e414b90361d24311816481ef221c1da87d9092d03c60678a5c803f05644f7801f01ed01160458179034e052c02280f080db2c445c2822718810016002806c83e700141fa4183800a060a0f5c0050c3d07a600284a883cf00148e341e1800a140a01ac0050069076e002855083b300143a6409d800a02720e7c005192d03d600280f4839700149314125800a04920e4c005100d0706002882c837b00145f341bb800a31fa0dcc00517e906d60028990835f001427c41a7800a488a0d1c0050835065e00282a4832b00145b64193800a434a0c8c00508ed063e00285c88317001474c4189800a13720c0c0050fd505fe00283be82fb00147254179800a46920bbc005252905c60028dae82cf00142304163800a192a0b0c005252d055e002927282a7001492d4151800a47a20a7c005066d052e0028896828700147b74137800a264a09ac005089104ae00283ce825300141a64119800a29a2088c005067904360028a1c820b001454d40ff800a2a5207dc0051519038e0028aa281c3001453b40d7800a28ca068c00514b1032e3b986d0818b001454a820b0bca2cd42e689351b5e334c0fe8c4081771c6466f9019264602ec83a842f19660ae41c540bb8e32082c66f8017010a0fb44839325103d02de05383e31f11029e77a8719041640644e287cd1c51026e2c589d3043a1d4c151408d84e23ea4277407d800a478a03ac0050f76192c64b83cb1762331c169854f20a6067c55640638eda18c440d4053844623a444d89d0806f09fc4044025800a00da011c2c50ae60fba00ecc4718822c4416b88a2803718842f8858b25821b6430e88872589005e10589c48023159439f4007811a00164008011000a0c24003801b004a02dc3d380d1005e37042c78eaf062d001e1848017000e004a00bccf50035001e2c88007003602dc1588dc1005e098c003840110fe2e240ee895507ba10e44b280a701020f6c0d781051ad10016003801b10fe005c00e80d100b6009403e800500c625ac0298a20800b006c00e8017000e008c00282ed18ea01d43a9836e80fb1c5486487a70b16279a029c1e9036a3702011c01b003a014c01140758036034402d800707a22d0428c83271c760d0c40587fa80a7005c003836505da11c2011c7270036034402d8023064e3c6a011c7270036034402d800712de11c46e68c3100461d4c5c486e90dd6058c25b82070b19008e30a800706de2b1424284870b124754065828c803b005c003801d004628d412c859116861fea011c01d0e4e001400d807d0bda008c67a8a1e800b)) (q (ReplayFast.packedGroup 6 0x640548365004203dc081807908ae02d400380f700de221c189831901a6070c039916b076e122c00a850d02aa02ec0618ae0816b08648648b23110e00641b2875d103620740b983d109220fdc31f84251086016c71593230ff636d41bc80b481ef001c1e1888703be2c0c06986dd0c0a070c81d83190979034e319861281531d74807800700320d9401080d3063601bc443873d13a603dc3028061057a145c98987d901861b2405440f7804203dc00c836513a61d7406980750a66001c54b801906ca16b4617820307a206da07bc01906ca1d74443823d13a61e0407b8cc1057903de00380d3110e349439d87d90c66023203ac00700de4c7403a86330fb1034e003831b03be108407b8605207501e6069802100320d940358005800e026c02685f103ae4b8c4268079000a14ec81d81eb03a2253a03cc0070be2075c971809b009a213444392c117ae01e43ec859f0b0e12ec5594103946a0de450f40d386360084443801906ca02c4053c545027d023603784a300eb001c28b80c30c39019e77a8016804300844248a87151e29444c18a6f0e323bd4102807b002d00fe0218006804300fc010845b0032019c05390c9164601d4083869880eb432459180c100ea02341bc8a34814f019c00c80a71092030651583791429029e14d800680cf3c740334087800e461428e406780ce07ec39e854505a2176c08180150a86160404387810b7621245438a8f02124b742ae8842810f001c18d87f10ada050c29985110a2e4ccc060407592ce285c50f8a151d42029a011c57d000d0086529845b0e32034a00cc02101a200640118219000e045c1c681370de614dc06b814f069603842cb8db500ea0414043811903160c04674854b0246119c2368fd307aa05fc20e85970cb645a435b860f02921832091c54b060210a421380850b9a179447a893d115a30b46f687fb0a42011c1d18deb0aed021e003838d176a0514073808701f501d610c8007071a03842cb8537029e035c08b8fb10dd21fec3758119043e0cbc07d81950cb604b4803818c804701d4010802301c603442c880a1820a073c5ec8cc680eb0084011810500d301d407140238042038c011815101a20064034812316f2020604080e080d30084071802302a2034400c806902be05fc0d3815f01c20464679813700ee053c69a80a080d30084011811901c6034400c8cbd1c0e1e0475781788047008407180d10032008c09181370102149c070806901ad048e2c880fb0cbe18945a582df0ff5008e071813700461aac0af80e102fe069c5d6832d10520814293814f0246204c70e860a804703ec22d87bb01c604dc01180e102f22dd441480ee828f163c0084145800e21cc1bd844508fa0c7c6b34121800e0dec1af8b490bb6110c6f040eba2320db2069c75d0de2302c40e81732526083a056c7670de100c600388f7027209044ed80dd24210086018838d004203aa02bc963000d00c6010803101a6003c5d58d2a806300c40108057266d008600c802104320e3408b900e80433c7400c803102421d746058c2f02e6149c02d83e1004204c451a85eb1d5a02b2098c785198e0e943a54021a37a00843fd8db5065e15c2090c15f01e7076c049cc0b185e06440bb8185204501663008e568063001c00c80590062024c29b821e81d71d7402d81af1815024e003803100320164049847f0102034e3ae8c0b01a6474c52d40d3903a05cc02480eb211a0f8452e82050b1e1cfc3ce80d281d7292c0908a4c8127001c00c803100b2162c39785ff0072024c0ea8c531a0202be63486d880ef2ae4003405d8e5e1e9c4088d1f02860c4c18c8073002a14f43ac403180b20064003888706f61cbc3ae881d07a200e4221803080b34cdc00c803d800e00ec01183f90e5e302c3ae8623201e357402682790a3a24cc079861c80471cbc26980071786086a00cc22b00ba043401e80e10bce008c1c68019020a03fc0688137015e1aac0988059023100f6115805d021a006408280d1015e1aac011838d026204642f6807704320e342c880ff0e3a04dc2ce8db5007a1fec85e878d065e03aa03bc1450c5e0f5c7d7405d845608e40708019004602bc07f80d1028e046408281370d560e340bf805984322c3c2cb8bbb1b6a2eb4197805d00b20f5c4df807703d9051e0038043014502be00c8023071a02bc115813701a2041407d810d03c204c408c81bb0b22189424f8233038e1b0c64689bc8263001c07f847d044a07240cb40af804608ac0988219023203ec1c685e90c4a07cc0cc80e1093e02ba019c11901fe1c7407d80d1071a17a43128199006504c611580fb004617a400380fb071a2ed40cc80e7022b420c070410b93161a6201ad2290402189c544811514c100661158131006a0064125802301a2043407f80d70e4204dc1c6814701c2165c2f3810b0ff504c611580ff006a035c00c802301a21c844378137071a457c0bf80e115fe042e196832f026100d600c822b0496008c08581470069042e00c81830045033609e8006803308ac125802301a203fc1c680cd01ae1c840c3917903c206ec08680fb02321eec09b85910c4a08cc63586c30cba042c64680190c2e0a0c1574187819a092c11581190046066400380d701f603fc1c680e1032a061c2cb865b210604b485e85ad0ff639ac80380b90b6d0336115825303c2) (ReplayFast.packedGroup 6 0xee0788a60806b001c1bf8034801b001c1bf8019154e003401acdf30aea016486a40098012033407d80210bd2038c08c87bb07e2245407f803382f2211421680448013001c09e8021122a099403b80090047302c38c81528013086401081071646002453c81c10bd606d421a87730ff6315c028855f0166415a004cb230012302c31f815302c24c8c97d848c8043001c00c8021007e008c003839107f60e345a7843f1fca01940938351091e037c0e983b8804717dc0114031815a262a011c021007e0064095800707220fec21c8491024e3ffa010c03f0042001c00c811d01c6116c1d0906f007617dc070817901fe3aec6338841108a066c3d088ce804300fc22d803b2192007610c8b2300320e843ae8c0b103a4a4c0b981f68033008c00e8021003204641bb810c803b00640108031003a03d411380888063001c10c8031003a0e341cc85910d56008429b8183056a00cc09b80d1023204140bf80e101fe16746da8b2100fa42f43758563096e03b4038808e8067008400e803103061cb41c64031800e008400e838d0a6e00c401a8033020900c600e8021071a012c99b8021800e00740108019006211140218365009221cc29f80f51c59012600c80210062007402180c11efe0e32018c007004200741c68023176a028c07380fd01f605fc08a402384520072010c007003a439c01f840f056a11f4112802101fe072437c4021800e007401f840f071a18b4211401d800e006400e802308e616a40108365009200c400c8021003a008c239807b011202dc86682370b1e2e042b2812f00b501ee5328375145d012604481b906ea0e4a011c0070032007401180210092443c5ce81b108b20b844e58c2b04760d9487e914b01d2080c37e82108093029c0dc83770379008e00e8021039a001c123802103ce008c1cc81a3046e178404a402380420ad40f3801d017e06e421588450cb202948ed401d810e008400c801d0206010c02d80230ece04c440e402394320de4517401d80320d9400e80230042032404b804901c62a743b3900f1822034c31182128093008c04d8021009203440d380a08093008c04d81070126012434c8023003a00641b280c9012e077c2ff857f00f5024e00e801906ca0324011809b0afe008404f85dd012e077c809807b81a602ba00ec00700461aac04380210032079c00e90ed0345007625082370b1e178400e80e3152e28d454e807b16fa280c3b3824f1642019e20e87c8803b17842c78067003a03fa033c07b00cd008e01080870032076c01180930085008e010819103b6116c00c8365020e008c55380a90de603242a180bb01f604140bc80e11fba3c9407240bb804203ca054c1db0302068c33280cf03d102960038021035605f2043c527014a091c01081e7056a00fc0de85ed1646021c0d180958b1e025407f801d01c5025610c858f056a10d40338a97153a2df402893231b6a00a2033c2b5164620a4102812f00ce2a42043c545010e025409f40a58a4e00840ed818103fe00840ed8181056a2c8c0f38fdd048e16ec2a280870a8605f44d185cd0c1624ac0528105024a064c5d4827d029a1bb2052cea101963032048c007046a0242010c0190152008403b80a50b5211cc00383650e5e17fc4a4803902d624a40ea80f9084a04ec06e84cd19961c22052c0a5003202a4010807701124334239808b06ea033c53040a5800e02a4010801906ca01dc2d480319be602944e58d0101fa2d8401840a9804200641b280a9005a449405d804184ba0134003805d012a110c28e8587008212ec2668970805b001c01687a509b61a1c628812101d604042858586815300848928019015200f401040bb80760082054c03b0087035c1bc810c8043008400c8365008602a42d484730462433405b80890032031411b80ba818b28b41ba8a628177006475d80bb06ea33cc5d28a230c16423421a80ca81773aec5258ef51346081480c8435123902de2f090cc8153001c0218021003202a408c8377027a0432054c021003202a405d8073014e1c640248457003202dc1bb8a4b14ba3bd410280c4816f012422b8a0d1422283c77a80b6818b10d400b40bb800e04f402140b7886a02d667980168153001c00c802100860e640398719000e006401080430732029c03980b5016e2c8c0548698816f0064053924306ee3eb450640b5800e00641cc80730be22e5c20140a986ee02dc52540a787ce29aa039ca1706ee298a021c0210032010c039808982320dd406b407380320084021847300e60222045ca2508be28aa044c0db03f101ce00380190b52029447b8d011cad010e010804301c605440398179108901ce0218019004204641bb89150219010e021802103f2036c122404380420064021821d06ee28348498a1480872454010c02101fe0064021810d06f2035c38c831b01c6034409b836500e6221c05889d3047a1d4c3c085ed014e03840d3808900f3022c33b8adf00f1022e2e184c3098201e63fd86e90e920cbc196826a80e7008407f8019008604341bc871901c6034407d8cdf1fba0312021c02101a200641b28007020e03fc09b87bb008643b49618b0d01ee03840bf81a70cb2188c0bd82190ff63f5479b832f065a114a021c00701fe010c86480e3026e116c07d88bb02ba022c070817901de2dd2010c0210152006407a900e8043))) (q (q (ReplayFast.packedGroup 6 0x5e00c804500120124686400b981618b4014875d001200743788c0b103a002c31f817300320e8400b802b003e0fac277804d006229e46a785eb0ff6417c25881f1009625c405c836680631d7440e8c0b0c7e05cc378801d103a0fac277892d0012013400c83d10dd212c425b8971079a134401b4029803a057c005c0090eba0074043881d181605cc378801907420704005905f0dd23734103929300b613bc49681a923b233cc4d488e917024d72005c1730eba1bc40e0905f05524a4c2778029125a002c0f783cc803f007c512402b80ee007200bc01d0012116c0438017001200ac026801d1816188c01883b700b900c601e801c8057002400e80870eba207460581730de20064022845b07421cc401a8091002e18fc02d829909da05640ad87a70e12126c38584d713b60222010c1590e5e430c38692af099a056a00fcdcd00b50076007802100320e843ae801d185e206c0b98b2326461ba4949805b09de24b400f81e51bd2014c8298af4803f28d454b922d1539007678e875d00420024018801f0b52007440d881d07d605cc591802b007628d454b8a1f08ea17ac53c863f22f216bc590855b12b6182a01dc02b004200fa015c75d10364a4c015803b038100ae3ae8009005500ee591875d103a00741f5881b0076054a018c009058a115c015cc210035009e004816e80431d741238021103a2c8c6058173003a18b431f83eb00be24d401386e9096e1bac1e681ef0051009e2f586eb01361fea010c75d0012006401981f517f6005440e83d11816188c31682d10c32187428880c302b6010c023401f88b6007200bc62d1036164431680190742207c2d882ad005614a4027400f804a0062004c01f001e006400b802501c60024070866f108a10940ba4009801e0064004802501c6007c0828df3084a2ce45ab80fe802f003c0048105071a01a2008c42500a9003e04c8009001e12840078027071a005c3558021001201f4008803114d6180c53c89970bd60c042f087c90a5e3d62018c011001e00c411b85e10b1e20744148fcb09d6159404e80310bc200842c7856509d620747e58829004e1aac00c83a1144a016c17e8eff0f921e4c5024031802e008452e897b219a289c60883010c7e1904685907d19d22c2c3c885fd129608fa008c00f004e0e3400b86ab004200240838a9d14ca28bc03d898b14e6027c40d8c91103a19041f58829028e17044a58cf305ea01c2007c011001e009c010824c80230264033807f0062005c01386ab004200241c681a3046e025c0088a6b0f62018c301406780ce0266018900e80cf0e3404b8027048e01fc01880170d56008400481a3046e178440e8fcb0132004453587b10f1a0fac2318066813b2c2c2fd40998042002403f838d002e068c27580310bc220747e5858f00320e84297801114d61ec404c8b7d070e2eb404dc1f10051004601880210012178440e8fcb0b1e0044820409780fe00c400b802100122a74532898b152229cc40e83eb07da02d203fc009056901c64728276802f009c00b80188063002403e40278032009c010807f16ae00240888071017e2a9c250803100fa207440d817723b205cc6068a610cce004658583eb002101fe013802100120732038c44f035a32940388abe80c71e3415940278032025c012862d0012008408380bf0302410432f85e900fe2114134810b19da403c013842d0ede018a04bc009071a21240c04095843202aa003c3c5000d024e39d8006811f0f0c003408b8bee001a044cfe5000d021e23f80068107145c0034029843200a2038cc53000d016e10c896880b34c4c0034055a21e001a028c405000d012e10c88c280930dec003404786a2001a022c3fb000d010e10b8006806b0e3c003403386fa001a00fc37f000d003e1ca8006801300640128008801b29c42c78b810105002600680210012022406b80e3029e003c0108119020e00641d0801f002e03fc0bf81a701c22e945c085650bc6179469a87fb1152011c01a803320c602e41104035843203840bf8137013a317405984b7090623040f8825a806703fc5d2860b122223ec35580190742190c0b9816d02e211bc78a8afd0739003e003800d01f617a4010800901c6053c08c87bb0032007c07f80d902ba00ca006c035001a00240838019003e005c0078a79132e178434c400f8042041c3168275001e1a6200bc00706fe04e46f980fd03ea0772007c62d2192003c8ef82751036207c1f682ad0446005a01ac035003200340048021021e007c8648b23007e28d453585eb14f22a5c41880511406017c2d58b21126a23fc501801907421d746a786eb22f23fdc1038850807f302c3ae881d02e618fc10c90c90eba2074591801907421bac1fb86e926461fec25b89690abe07c449282dd017200fc4148cf31ffa005c263403f94e200ee105848c806b006400680090042043c007801f006a083200fc01f000d00d68648b2323be1d7440e820b16220fac21789c0801b002401087bb020e00341908a3514d611cc547931b132e070425a81b51ee6207c41880cb09de22ac49c80550dce081c44c85b0801b3c74006401f8e5e007a006c009000e006400687152192007e01c844d18a500360068019181630bc1e880350e5e00e46b6801e806b00640108b23006a00ec418803f07d647640a9858f2596004201fc08b144d) (ReplayFast.packedGroup 5 0x1418b866f0002002c00485910c5a004c0a084a5116d00160088003001a012400240118002002c00480030b2218b4017800d002604cc18b866f0eba08f43c088b6800700340018045110e01240d0400380160004017800d0596004c02480f70282129400184470e3601ac18b84570b1e01e2001c00b0002012407b802f00d60c5c22b858f00f21c544e9801100ea14cc00b89f71266000a00bc88700920c6c05880f701a6023400a401193a608f44438049063602c407b808f00de181415e806101062bc402c8f9917d21b4c279400d80020024424843a80170004209400982520006005800903120024000800b00ee053a004c009001612843ae8c0d18160034311862d0002002c38a801902d200e2006c00b0e4e28aa004c05700030074114800b0e32007c00e8017002200940058023056a302c31180090eba403c00d81b30b1e1594000800d14c5008e00e80230015007e0058719004d005e00f8016804b08bc005401f8016432401a8019008a0ad40048051087207d40ab81e311190076005871901fd004600580090e3201ca005c019004a002c00c83a101c6007408c8037002204140c781cb02c6073c1e58bb10eb6007a008c00b0012043461885ed026e1eec00880d71b9a00c427780d50052164401540318f7600fc018803b0016038c00e8119006e23a42f188410cee0202014c0090f760044026800b01ae00c401d810d003a04641bb85ed1d0e071406a811b01ce1cbc0af858b01c2069c0148fcd137e0bcc128842509621bac4b8875317e60d8a01fc00b006200ec00e811901c6088c679815f01c1004601d800b01c6007408c8009021a00dc61883770bda04dc00c83a1048e00445a68845067e00fc2f1890109de07141c5403f826e06fc0ce9301012900ee00580e3003a0464004810d006e30c42f6813700320e8407f81d902e231041058b85162222940cf88fb0076373478a88a11ebe227406a839d0ea218242d9403b8016007408c80e301fe082c01b8b851622067c04288f503b222944878c4102e208b457f81fc8063002c071801d02320024086803718620ddc2f6813701f606ec2748eb5018e00c201bc42d1c3900c62f1860b126e047a015c62f0b6500a60e28fcb08dd007e0f786a6803b007400c804504ce007a00ec45b001603fc00580e300320e84105806c801f10e4049400b801e302c316801d1816002c61783d10062006400b8623001200a40b48037126600ac069824308960d8a015d2c5026a186401586db0a5a156427885cf0a2500de17380d30c3900c60af8028805704d40b240298c46076c0898176803f002400c91271ffe01240618065008d)) (q (ReplayFast.packedGroup 4 0x17d4001800f0002004c4fc8cc100a900160028009201e003c00180490016433c120843900a201141338fff224e0684093806502b604ac82e8f99008d002e0028009201e0004017800d0002001c004800b00260c5c5bd8208801b0034007c00f0002000c00480bd044d003e001800102cd001e001800107d1000e0028003201e0022001c001071a004c007840700220c5c6798003064a00240058d0b10621b342774003800200240058425071a004c00784070006001c00b802f0282342c40e86cd12960f442a1880907920bac03280210486005200bcbab00110046001800d82be0032007c0030092003c01680f7224a0102007c009007a000a003c0770005001600081408007000c0028001071a101c0a08215001218b41ec8820800b000c561824900070004165801300060014203831719e63aec0038ba50c15001e004800718160024005863f0c82156a003c0090002342c20340058002000c20382cb0026001c00284470016002438d862d07e64b2c501801104e213ba002c00d001e0012008d2df0011003e2f88033179a2fec09f40078012000400680130c420504252814a800b00040018407005e00040d28012800700344438003000a0114024843901163ffc8938491092601940618006800b0114443800e800700040018013005e) (ReplayFast.packedGroup 0 0x2478e838d0002001c00284070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474934 : (runProg 6 (evenMask 217) (s2474934,get4 s2474934 0) p2474934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h50 h53 h58 h59 h61 h64 h91 h100 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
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
  have u49 := (R u57 (R u53 (R u50 Z2493 50) 53) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474934 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4011,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1511,Z2268⟩,⟨⟨(R u7 Z296 7),Z3307,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u53 Z1008 53),Z4137,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1622,Z2410⟩,⟨⟨(R u91 Z516 91),Z3545,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1181,(R u53 Z1860 53),Z2626⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1405 91),(R u100 Z2043 100),Z2806⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3182 u61 61) u64 64) u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z896 u114 114),Z4032,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1532,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3323,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z4166,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1649 1),Z2430⟩,⟨⟨(R Z553 u140 140),Z3642,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1213,(R u6 Z1918 6),Z2656⟩,⟨⟨(R Z709 u143 143),Z3943,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1428,(R u42 Z2119 42),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z939 91),Z4057,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1565 91),(R u42 Z2348 42)⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1760,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z579,Z3746,Z579,Z579⟩,Z1286,Z1952,(R Z2695 u114 114)⟩,⟨⟨Z746,Z3967,Z746,Z746⟩,Z1462,Z2188,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3291,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z4094,Z978,Z978⟩,Z1595,Z2386⟩,⟨⟨(R Z469 u106 106),Z3469,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u71 Z1144 71),(R u100 Z1829 100),Z2487⟩,⟨⟨(R Z630 u69 69),Z3900,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1373 91) u123 123),(R u71 Z1997 71),(R u53 (R u50 Z2760 50) 53)⟩,⟨⟨Z786,Z3987,Z786,Z786⟩,Z1490,(R u42 Z2226 42),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u122 Z3090 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u50 Z854 50),Z4015,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1516,Z2278⟩,⟨⟨(R u71 Z302 71),Z3311,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4143,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,Z2414⟩,⟨⟨Z528,Z3551,Z528,Z528⟩,Z1190,(R Z1874 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3928,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1409 91),Z2051,(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 Z3196 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z4039,Z905,Z905⟩,Z1537,Z2333⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1074 6),(R u65 Z1670 65),Z2434⟩,⟨⟨Z559,Z3649,Z559,Z559⟩,(R u57 Z1225 57),(R u6 Z1924 6),Z2665⟩,⟨⟨(R u71 Z721 71),Z3947,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1433,(R u42 Z2126 42),Z2840⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z952,Z4062,Z952,Z952⟩,Z1570,Z2359⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,(R u7 Z1113 7),(R u100 Z1773 100),Z2465⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1967 7),(R (R (R u53 (R Z2721 u49 49) 53) u61 61) u181 181)⟩,⟨⟨Z755,Z3973,Z755,Z755⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2194 u59 59) u171 171),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3295,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z4100,Z986,Z986⟩,(R (R Z1610 u64 64) u160 160),Z2390⟩,⟨⟨Z478,Z3489,Z478,Z478⟩,(R u71 Z1152 71),(R u100 Z1834 100),(R (R (R u50 (R Z2562 u49 49) 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3904,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1387,(R u71 Z2003 71),(R u50 Z2765 50)⟩,⟨⟨Z791,Z3995,Z791,Z791⟩,Z1494,(R u42 Z2235 42),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3094 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z863 50),Z4022,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1520,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z310 71),Z3315,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4154,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1635,Z2419⟩,⟨⟨Z533,Z3559,Z533,Z533⟩,Z1196,Z1889,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3934,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,(R u57 (R u42 Z2070 42) 57),Z2814⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3200,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z4045,Z925,Z925⟩,Z1549,Z2337⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),Z1693,Z2439⟩,⟨⟨Z566,Z3665,Z566,Z566⟩,(R Z1237 u27 27),(R u70 Z1940 70),Z2680⟩,⟨⟨(R u71 Z729 71),Z3953,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1442,(R (R (R u42 Z2138 42) u58 58) u170 170),(R Z2853 u117 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3247,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z4082,Z963,Z963⟩,Z1575,Z2371⟩,⟨⟨(R u42 Z431 42),Z3424,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u7 Z1122 7),(R u100 Z1778 100),Z2473⟩,⟨⟨Z610,Z3854,Z610,Z610⟩,(R Z1316 u89 89),(R u7 Z1974 7),(R (R (R u53 (R Z2726 u49 49) 53) u61 61) u181 181)⟩,⟨⟨Z763,Z3977,Z763,Z763⟩,Z1481,Z2214,Z2889⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3299,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z4126,Z994,Z994⟩,Z1614,Z2395⟩,⟨⟨(R Z500 u27 27),Z3500,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1158,(R u100 Z1842 100),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3908,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,Z2014,(R u50 Z2770 50)⟩,⟨⟨(R u1 Z800 1),Z3999,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,(R u100 Z2254 100),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3178,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4028,Z882,Z882⟩,Z1528,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3319,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4162,Z1057,Z1057⟩,Z1639,Z2424⟩,⟨⟨Z540,Z3606,Z540,Z540⟩,Z1204,Z1905,(R u50 Z2649 50)⟩,⟨⟨(R u7 Z701 7),Z3938,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,(R u57 Z2078 57),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4050,Z931,Z931⟩,(R u91 Z1561 91),(R u42 Z2342 42)⟩,⟨⟨(R u1 Z382 1),Z3380,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),(R u50 (R u42 Z1710 42) 50),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,Z1274,(R u70 Z1947 70),(R u100 Z2690 100)⟩,⟨⟨Z739,Z3961,Z739,Z739⟩,(R (R Z1452 u61 61) u157 157),(R (R (R u42 Z2143 42) u58 58) u170 170),(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3260 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u148 148),Z4088,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1584,Z2382⟩,⟨⟨(R u42 Z440 42),Z3441,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u7 Z1129 7),Z1786,Z2483⟩,⟨⟨Z622,Z3896,Z622,Z622⟩,(R u91 Z1365 91),(R u71 Z1988 71),(R u53 Z2756 53)⟩,⟨⟨Z777,Z3981,Z777,Z777⟩,Z1485,(R Z2221 u123 123),Z2893⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3303,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,Z1618,Z2401⟩,⟨⟨(R u91 Z506 91),Z3517,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1172,(R u100 Z1849 100),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3914,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R Z2034 u36 36),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨(R (R Z814 u49 49) u145 145),Z4007,(R (R Z814 u49 49) u145 145),(R (R Z814 u49 49) u145 145)⟩,Z1507,(R u100 Z2258 100),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z4012,Z845,Z845⟩,Z1512,(R u100 Z2269 100)⟩,⟨⟨(R u7 Z297 7),Z3308,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u53 Z1013 53),Z4138,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1623,Z2411⟩,⟨⟨(R u91 Z519 91),Z3546,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1184,Z1863,Z2627⟩,⟨⟨(R u70 Z674 70),Z3923,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1406 91),Z2045,(R u53 Z2807 53)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3183 u58 58) u61 61) u190 190),Z35,Z35⟩,⟨(R Z897 u114 114),Z4034,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1533,Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3325,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4167,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1653 1),Z2431⟩,⟨⟨Z554,Z3644,Z554,Z554⟩,Z1214,(R u6 Z1920 6),(R u50 Z2658 50)⟩,⟨⟨(R u71 Z714 71),Z3944,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1429,(R u42 Z2121 42),Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z942 91),Z4059,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1566 91),Z2353⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),Z1763,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z580,Z3749,Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),Z1958,(R u53 Z2703 53)⟩,⟨⟨Z749,Z3968,Z749,Z749⟩,Z1468,(R (R Z2191 u59 59) u171 171),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3292,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4096,Z981,Z981⟩,Z1598,Z2387⟩,⟨⟨(R Z472 u106 106),Z3470,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u71 Z1146 71),(R u100 Z1831 100),(R u50 Z2553 50)⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u71 Z1999 71),(R u53 Z2761 53)⟩,⟨⟨Z787,Z3988,Z787,Z787⟩,Z1491,(R u42 Z2227 42),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u122 Z3091 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z4016,Z856,Z856⟩,Z1517,Z2289⟩,⟨⟨(R u71 Z303 71),Z3312,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z4144,Z1032,Z1032⟩,Z1627,Z2415⟩,⟨⟨Z529,Z3553,Z529,Z529⟩,Z1191,Z1879,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,(R u91 Z1410 91),(R u100 Z2054 100),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 Z3197 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z4040,Z911,Z911⟩,Z1538,(R u42 Z2334 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1076 6),(R u65 Z1673 65),Z2435⟩,⟨⟨Z560,Z3651,Z560,Z560⟩,(R u57 Z1226 57),(R u6 Z1925 6),(R Z2672 u36 36)⟩,⟨⟨(R u71 Z723 71),Z3948,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,(R u42 Z2128 42),Z2841⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z954,Z4077,Z954,Z954⟩,(R u91 Z1571 91),Z2363⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,(R u7 Z1116 7),(R u100 Z1774 100),Z2467⟩,⟨⟨(R Z601 u5 5),Z3757,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1968 7),(R (R (R u53 (R Z2722 u49 49) 53) u61 61) u181 181)⟩,⟨⟨Z758,Z3974,Z758,Z758⟩,(R Z1478 u125 125),(R (R Z2195 u59 59) u171 171),Z2886⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3296,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z989,Z4101,Z989,Z989⟩,(R (R Z1611 u64 64) u160 160),Z2392⟩,⟨⟨Z481,Z3491,Z481,Z481⟩,(R u71 Z1153 71),(R u100 Z1837 100),(R (R (R u50 (R Z2563 u49 49) 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3905,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1388,(R u71 Z2004 71),(R u50 Z2766 50)⟩,⟨⟨Z792,Z3996,Z792,Z792⟩,Z1496,(R u42 Z2236 42),Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z4023,Z866,Z866⟩,Z1522,Z2306⟩,⟨⟨(R u71 Z311 71),Z3316,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4155,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1636,Z2420⟩,⟨⟨Z534,Z3560,Z534,Z534⟩,Z1198,(R (R Z1901 u69 69) u117 117),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3935,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1414,(R u57 (R u42 Z2072 42) 57),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3201 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z926 91),Z4046,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1550,Z2339⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),(R u42 Z1698 42),Z2442⟩,⟨⟨Z569,Z3668,Z569,Z569⟩,Z1269,(R u70 Z1941 70),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z730 71),Z3954,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1449 u157 157),(R (R (R u42 Z2140 42) u58 58) u170 170),(R Z2854 u117 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3257,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z964,Z4084,Z964,Z964⟩,Z1576,(R Z2377 u106 106)⟩,⟨⟨Z433,Z3425,Z433,Z433⟩,(R u7 Z1124 7),(R u100 Z1780 100),Z2474⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,(R u91 Z1353 91),(R u7 Z1976 7),Z2753⟩,⟨⟨Z771,Z3978,Z771,Z771⟩,Z1482,(R (R Z2217 u105 105) u123 123),Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3300,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4128,Z998,Z998⟩,Z1615,Z2396⟩,⟨⟨Z501,Z3501,Z501,Z501⟩,Z1163,(R u100 Z1846 100),Z2594⟩,⟨⟨(R u6 Z653 6),Z3911,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1392,Z2019,(R u50 Z2771 50)⟩,⟨⟨(R u1 Z804 1),Z4000,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1502,Z2255,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z4029,Z892,Z892⟩,Z1529,(R Z2324 u105 105)⟩,⟨⟨Z315,Z3320,Z315,Z315⟩,⟨(R u6 Z1060 6),Z4163,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1640,Z2425⟩,⟨⟨(R Z550 u140 140),Z3610,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1207,(R u6 Z1912 6),(R u50 Z2651 50)⟩,⟨⟨(R u7 Z703 7),Z3940,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1420,(R u57 Z2080 57),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z933 91),Z4053,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1562,Z2343⟩,⟨⟨(R u1 Z383 1),Z3382,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),(R u100 Z1720 100),(R Z2457 u176 176)⟩,⟨⟨Z576,Z3691,Z576,Z576⟩,Z1275,(R u70 Z1949 70),Z2691⟩,⟨⟨Z742,Z3962,Z742,Z742⟩,(R (R Z1453 u61 61) u157 157),Z2170,Z2859⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3261 u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u148 148),Z4089,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1587,Z2383⟩,⟨⟨Z442,Z3443,Z442,Z442⟩,(R u7 Z1130 7),Z1789,Z2484⟩,⟨⟨Z625,Z3897,Z625,Z625⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u71 Z1991 71),(R u53 Z2757 53)⟩,⟨⟨Z778,Z3982,Z778,Z778⟩,Z1486,(R (R Z2222 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3304,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z4132,Z1002,Z1002⟩,Z1619,Z2404⟩,⟨⟨Z507,Z3519,Z507,Z507⟩,Z1174,(R u100 Z1850 100),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3919,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1402 91),(R Z2037 u36 36),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨(R u65 Z821 65),Z4008,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,Z2259,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3052,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z4013,Z847,Z847⟩,Z1513,(R Z2272 u106 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3309,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u53 Z1019 53),Z4139,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1624,Z2412⟩,⟨⟨Z522,Z3547,Z522,Z522⟩,Z1186,(R u53 Z1866 53),Z2630⟩,⟨⟨(R u70 Z676 70),Z3924,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1407 91),(R u100 Z2048 100),(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z4035,Z898,Z898⟩,Z1534,(R u42 Z2330 42)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3327,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1071 6),(R u1 Z1655 1),Z2432⟩,⟨⟨Z557,Z3645,Z557,Z557⟩,Z1215,(R u6 Z1921 6),(R u50 Z2660 50)⟩,⟨⟨(R u71 Z717 71),Z3945,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,(R u42 Z2122 42),Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z4060,Z947,Z947⟩,(R u91 Z1567 91),Z2357⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1105,(R Z1768 u36 36),Z2462⟩,⟨⟨Z590,Z3752,Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1962 7),(R u53 Z2704 53)⟩,⟨⟨Z751,Z3971,Z751,Z751⟩,(R Z1475 u89 89),(R Z2192 u171 171),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3293,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z982,Z4098,Z982,Z982⟩,Z1601,Z2388⟩,⟨⟨(R Z473 u106 106),Z3472,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u71 Z1148 71),(R u100 Z1832 100),(R u50 Z2554 50)⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,(R u71 Z2000 71),(R u53 Z2762 53)⟩,⟨⟨Z789,Z3989,Z789,Z789⟩,Z1492,Z2229,Z2902⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 Z3092 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u50 Z858 50),Z4018,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1518,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3313,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4145,Z1035,Z1035⟩,Z1630,Z2416⟩,⟨⟨Z530,Z3555,Z530,Z530⟩,Z1193,Z1880,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z688 7),Z3932,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1411 91),Z2061,Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3198,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z919 u27 27),Z4042,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1543,(R u42 Z2335 42)⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,(R u6 Z1077 6),(R u65 Z1679 65),Z2436⟩,⟨⟨Z561,Z3661,Z561,Z561⟩,(R u57 Z1234 57),(R u70 Z1935 70),Z2678⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R u42 Z2132 42),Z2849⟩⟩,⟨⟨⟨Z188,Z3245,Z188,Z188⟩,⟨Z957,Z4080,Z957,Z957⟩,(R u91 Z1572 91),Z2365⟩,⟨⟨(R u42 Z425 42),Z3417,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1118 7),(R u100 Z1775 100),Z2468⟩,⟨⟨(R Z602 u5 5),Z3800,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u122 Z1308 122),(R u7 Z1971 7),(R (R (R u53 Z2724 53) u61 61) u181 181)⟩,⟨⟨Z760,Z3975,Z760,Z760⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2196 u59 59) u171 171),Z2887⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3297,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z4123,Z990,Z990⟩,(R (R Z1612 u64 64) u160 160),Z2393⟩,⟨⟨Z487,Z3495,Z487,Z487⟩,(R u71 Z1155 71),(R u100 Z1839 100),(R (R (R u50 (R Z2565 u49 49) 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3906,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,Z2005,Z2767⟩,⟨⟨(R u1 Z795 1),Z3997,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,(R u42 Z2239 42),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3103 u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z4024,Z872,Z872⟩,Z1523,Z2311⟩,⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4156,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1637,Z2421⟩,⟨⟨Z537,Z3598,Z537,Z537⟩,Z1200,(R (R Z1902 u69 69) u117 117),Z2647⟩,⟨⟨(R u7 Z697 7),Z3936,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,(R u57 (R u42 Z2074 42) 57),(R u53 Z2817 53)⟩⟩,⟨⟨⟨Z88,(R u122 Z3202 122),Z88,Z88⟩,⟨Z928,Z4047,Z928,Z928⟩,(R Z1555 u27 27),(R u42 Z2340 42)⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1091 70),(R u50 Z1699 50),Z2444⟩,⟨⟨Z570,Z3670,Z570,Z570⟩,Z1271,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u71 Z732 71),Z3959,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R u42 Z2141 42) u58 58) u170 170),(R Z2855 u117 117)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3258 u123 123) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z970,Z4086,Z970,Z970⟩,(R u91 Z1578 91),(R Z2380 u106 106)⟩,⟨⟨(R u42 Z434 42),Z3427,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1126 7),Z1783,Z2476⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,(R u91 Z1354 91),(R u7 Z1977 7),(R u53 (R u50 Z2754 50) 53)⟩,⟨⟨Z772,Z3979,Z772,Z772⟩,Z1483,(R (R Z2219 u105 105) u123 123),Z2891⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3301,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4129,Z999,Z999⟩,Z1616,Z2398⟩,⟨⟨(R u91 Z503 91),Z3505,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1168,(R u100 Z1847 100),Z2613⟩,⟨⟨(R Z656 u142 142),Z3912,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1393,Z2025,Z2793⟩,⟨⟨(R u1 Z806 1),Z4003,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,Z2256,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z894 u114 114),Z4030,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1530,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3321,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4164,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1644 1),Z2427⟩,⟨⟨(R Z551 u140 140),Z3611,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1210,(R u6 Z1914 6),Z2652⟩,⟨⟨(R u7 Z704 7),Z3941,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,(R u57 Z2081 57),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z935 91),Z4054,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1563,Z2345⟩,⟨⟨(R u1 Z385 1),Z3384,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1099 70),(R (R Z1744 u106 106) u114 114),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z577,Z3696,Z577,Z577⟩,Z1277,(R u70 Z1950 70),(R u100 Z2692 100)⟩,⟨⟨Z743,Z3963,Z743,Z743⟩,(R (R Z1454 u61 61) u157 157),Z2181,Z2862⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3262 u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u148 148),Z4092,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1589,Z2384⟩,⟨⟨Z450,Z3445,Z450,Z450⟩,(R u71 Z1139 71),Z1798,Z2485⟩,⟨⟨(R Z627 u69 69),Z3898,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u71 Z1993 71),(R u53 (R u50 Z2758 50) 53)⟩,⟨⟨Z781,Z3983,Z781,Z781⟩,Z1487,Z2223,Z2896⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3305,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1003,Z4134,Z1003,Z1003⟩,Z1620,Z2406⟩,⟨⟨(R u91 Z510 91),Z3521,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1176,(R u100 Z1851 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1403 91),(R u100 Z2038 100),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u65 Z824 65),Z4009,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R u100 Z2266 100),(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 Z3089 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z849 50),Z4014,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1514,Z2276⟩,⟨⟨(R u71 Z301 71),Z3310,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u53 Z1022 53),Z4141,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1625,Z2413⟩,⟨⟨Z527,Z3550,Z527,Z527⟩,Z1187,(R u53 Z1869 53),Z2639⟩,⟨⟨(R u70 Z677 70),Z3927,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1408 91),(R u100 Z2049 100),(R u53 Z2809 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 Z3195 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z4038,Z902,Z902⟩,Z1536,Z2332⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1073 6),(R (R Z1661 u49 49) u161 161),Z2433⟩,⟨⟨Z558,Z3647,Z558,Z558⟩,(R u57 Z1223 57),(R u6 Z1923 6),(R u50 Z2662 50)⟩,⟨⟨(R u71 Z720 71),Z3946,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,(R u42 Z2124 42),Z2839⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z951,Z4061,Z951,Z951⟩,Z1569,Z2358⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3412,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1110,(R Z1769 u36 36),Z2463⟩,⟨⟨Z596,Z3754,Z596,Z596⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1965 7),(R u53 Z2710 53)⟩,⟨⟨Z752,Z3972,Z752,Z752⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2193 u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3294,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z4099,Z984,Z984⟩,(R (R Z1609 u64 64) u160 160),Z2389⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,(R u71 Z1150 71),(R u100 Z1833 100),(R u50 Z2560 50)⟩,⟨⟨(R u6 Z642 6),Z3903,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1386,(R u71 Z2002 71),(R u50 Z2764 50)⟩,⟨⟨Z790,Z3990,Z790,Z790⟩,Z1493,Z2233,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3093 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z860 50),Z4019,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1519,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),Z3314,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4146,Z1041,Z1041⟩,Z1634,Z2418⟩,⟨⟨Z532,Z3557,Z532,Z532⟩,Z1194,Z1883,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3933,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,(R u57 (R u42 Z2067 42) 57),Z2813⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3199,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z924 u27 27),Z4044,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1544,(R u42 Z2336 42)⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1079 u150 150),(R (R Z1687 u105 105) u113 113),Z2437⟩,⟨⟨Z563,Z3663,Z563,Z563⟩,(R u57 Z1235 57),(R u70 Z1938 70),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z727 71),Z3952,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R u42 Z2135 42),Z2850⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3246,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z962,Z4081,Z962,Z962⟩,(R u91 Z1573 91),Z2369⟩,⟨⟨(R u42 Z428 42),Z3422,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1120 7),(R u100 Z1777 100),Z2470⟩,⟨⟨Z609,Z3823,Z609,Z609⟩,Z1312,(R u7 Z1973 7),(R (R (R u53 (R Z2725 u49 49) 53) u61 61) u181 181)⟩,⟨⟨Z761,Z3976,Z761,Z761⟩,(R (R Z1480 u89 89) u125 125),Z2203,Z2888⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3298,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z4124,Z992,Z992⟩,(R (R Z1613 u64 64) u160 160),Z2394⟩,⟨⟨(R Z495 u27 27),Z3498,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u71 Z1156 71),(R u100 Z1841 100),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3907,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2011,Z2768⟩,⟨⟨(R u1 Z798 1),Z3998,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2242,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z4026,Z873,Z873⟩,Z1525,Z2317⟩,⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4157,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1638,Z2422⟩,⟨⟨Z538,Z3602,Z538,Z538⟩,Z1202,(R (R Z1904 u69 69) u117 117),(R u50 Z2648 50)⟩,⟨⟨(R u7 Z700 7),Z3937,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R u57 Z2076 57),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 Z3203 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z929 91),Z4049,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1560 u27 27),(R u42 Z2341 42)⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),(R u50 (R u42 Z1701 42) 50),Z2450⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,Z1272,(R u70 Z1946 70),(R u100 Z2683 100)⟩,⟨⟨Z735,Z3960,Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),(R (R (R u42 Z2142 42) u58 58) u170 170),(R Z2856 u117 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3259 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z972 u148 148),Z4087,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u91 Z1579 91),(R Z2381 u106 106)⟩,⟨⟨(R u42 Z437 42),Z3430,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u7 Z1127 7),Z1784,Z2482⟩,⟨⟨Z619,Z3895,Z619,Z619⟩,(R u91 Z1356 91),(R u7 Z1978 7),(R u53 Z2755 53)⟩,⟨⟨Z775,Z3980,Z775,Z775⟩,Z1484,(R (R Z2220 u105 105) u123 123),Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3302,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,Z1617,Z2399⟩,⟨⟨Z504,Z3506,Z504,Z504⟩,Z1170,(R u100 Z1848 100),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3913,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,(R Z2033 u36 36),Z2794⟩,⟨⟨(R u1 Z809 1),Z4004,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1506,(R u100 Z2257 100),Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z895 u114 114),Z4031,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1531,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3322,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4165,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1647 1),Z2429⟩,⟨⟨(R Z552 u140 140),Z3613,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1212,(R u6 Z1915 6),Z2654⟩,⟨⟨(R u7 Z706 7),Z3942,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1427,(R u57 Z2083 57),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4055,Z937,Z937⟩,Z1564,(R u42 Z2346 42)⟩,⟨⟨(R Z391 u137 137),Z3385,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1100 70),Z1746,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z578,Z3743,Z578,Z578⟩,Z1281,(R u70 Z1951 70),(R u100 Z2693 100)⟩,⟨⟨Z745,Z3964,Z745,Z745⟩,Z1457,Z2183,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u148 148),Z4093,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1590,Z2385⟩,⟨⟨Z459,Z3446,Z459,Z459⟩,(R u71 Z1142 71),(R u100 Z1828 100),Z2486⟩,⟨⟨(R Z628 u69 69),Z3899,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u71 Z1994 71),(R u53 (R u50 Z2759 50) 53)⟩,⟨⟨Z784,Z3984,Z784,Z784⟩,Z1488,(R u42 Z2224 42),Z2897⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3306,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z4136,Z1004,Z1004⟩,Z1621,Z2409⟩,⟨⟨(R u91 Z512 91),Z3524,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1178,Z1852,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1404 91),(R u100 Z2042 100),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R u65 Z830 65),Z4010,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R u100 Z2267 100),(R u122 (R u121 Z2976 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474934 ok2474934)
