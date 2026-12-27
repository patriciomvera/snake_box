import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (lf 100617059377319) (lf 15369543875) (lf 130307766132901)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (lf 12684992683) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579666835849238) (lf 48934106603545) (lf 62129856716849)) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 1826911) (lf 3178765))) (node (node (node (lf 565253) (lf 3424599) (lf 565253) (lf 565253)) (lf 89464347826477860678582280) (lf 15503909063) (lf 1071984270166999238)) (node (node (lf 46730922074131) (lf 2064389) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 14027448523) (lf 139104127639781)) (node (node (lf 10404224882845128286226) (lf 116559507521576) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655861) (lf 136903762026649) (lf 1859763)) (node (node (lf 1306066984232058915) (lf 139652339056726) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1135011022429847708) (lf 123710025162959) (lf 3408153))) (node (node (node (lf 11342651529) (lf 3375461) (lf 11342651529) (lf 11342651529)) (lf 8560118009301034107016) (lf 15638143173) (lf 132506789404841)) (node (node (lf 6641530511650192507012) (lf 15436144742) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849709) (lf 16174948559) (lf 1957999)) (node (node (lf 1946378261) (lf 125356405981236) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 122060556427466) (lf 2089087)) (node (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 106389051217826615441096736) (lf 3408169))) (node (node (node (lf 385055) (lf 3309933) (lf 385055) (lf 385055)) (lf 129205167055019) (lf 120410282221763) (lf 1630363545496281162)) (node (node (lf 100615985488019) (lf 14362001425) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 118761551593620) (lf 140203907735727)) (node (node (lf 14832345237) (lf 16644489270) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 123709890977949) (lf 139654890127584)) (node (node (lf 8412490009117514285188) (lf 16913399920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 15504007331) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (lf 127005338427555) (lf 15369609413) (lf 1062977070778040484)) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 13758980293) (lf 62129722712165)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 14564384981) (lf 13577312605488510992432)) (node (node (lf 2214846489) (lf 131955623329876) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 53332690034719) (lf 3293453))) (node (node (node (lf 1613957) (lf 3440987) (lf 1613957) (lf 1613957)) (lf 101716168335497) (lf 127008023109831) (lf 1071983720075411622)) (node (node (lf 46731190542357) (lf 10200743943) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 13893198023) (lf 139104127639725)) (node (node (lf 120407060603027) (lf 126455112319016) (lf 120407060603027) (lf 120407060603027)) (lf 3825655833) (lf 1794139) (lf 1040439)) (node (node (lf 15235063971) (lf 128657491050586) (lf 15235063971) (lf 15235063971)) (lf 4228341807) (lf 140202699612375) (lf 3162395))) (node (node (node (lf 630801) (lf 3506533) (lf 630801) (lf 630801)) (lf 58827026554915) (lf 972891882010476680) (lf 16175145189)) (node (node (lf 1237015) (lf 2031751) (lf 1237015) (lf 1237015)) (lf 1080961229026295952) (lf 1744981) (lf 62129856929839)) (node (node (lf 6241394717) (lf 16644472884) (lf 6241394717) (lf 6241394717)) (lf 1116994424628740264) (lf 122060489179290) (lf 17114587327)) (node (node (lf 88255274378863047984037892) (lf 16913301604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 860289795624386718) (lf 12986944727638820388896) (lf 3522857))) (node (node (node (lf 1302663) (lf 3375473) (lf 1302663) (lf 1302663)) (lf 1053944579064430763) (lf 129206509461699) (lf 1630362445917274154)) (node (node (lf 6715326495144419672198) (lf 15301640209) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387141674337476628) (lf 6376054807) (lf 140203773485263)) (node (node (lf 2214846487) (lf 117660227125306) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 139103053766861) (lf 3187075)) (node (node (lf 1368103) (lf 17047715966) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 1876069) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 1630279) (lf 1892455)) (node (node (lf 10403094675) (lf 14630469637) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 14832771277) (lf 59930565189677)) (node (node (lf 7969822190145161560200) (lf 126454038577176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100617327796375) (lf 136904298930391) (lf 13577312604388730732592)) (node (node (lf 6509830173) (lf 119861129461846) (lf 6509830173) (lf 6509830173)) (lf 139100906021045) (lf 69825498701855) (lf 3244303))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (lf 128105521160357) (lf 15637995717) (lf 62129454243881)) (node (node (lf 117108257235091) (lf 12214919222) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 16040714439) (lf 139104396091565)) (node (node (lf 120409073901723) (lf 16912810024) (lf 120409073901723) (lf 120409073901723)) (lf 3825541145) (lf 1558297154291458074) (lf 16712016089)) (node (node (lf 12013887651) (lf 139652607492186) (lf 12013887651) (lf 12013887651)) (lf 4228309023) (lf 140202699579599) (lf 3359007))) (node (node (node (lf 1679493) (lf 3457383) (lf 1679493) (lf 1679493)) (lf 96218878664867) (lf 1044953874766004360) (lf 16712081641)) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148170915) (lf 1531274456747122708) (lf 69826438324327)) (node (node (lf 85837127663781805736280084) (lf 116560447045686) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638710399019) (lf 53332555816989) (lf 17114833121)) (node (node (lf 99517413499043) (lf 16644882534) (lf 99517413499043) (lf 99517413499043)) (lf 1144019320927797406) (lf 15101321377) (lf 3457325))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 7896026205551422750854) (lf 16107044881) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916265447573) (lf 122609976533143) (lf 9372026984762366017742)) (node (node (lf 10805829787) (lf 126456320278586) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 123709890928797) (lf 3350935)) (node (lf 56628003282983) (lf 1613893) (lf 13134568226422339960868) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 14430036163) (lf 131407143526599)) (node (node (lf 12013756563) (lf 15704342533) (lf 12013756563) (lf 12013756563)) (lf 4228243495) (lf 15906611405) (lf 13429734148748914294828)) (node (node (lf 50031738724379) (lf 139648178307096) (lf 50031738724379) (lf 50031738724379)) (lf 828762948696850582) (lf 15101272277) (lf 16175194289)) (node (node (lf 1008894837821472912) (lf 128657222615126) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139100905971869) (lf 123710025195735) (lf 3424531))) (node (node (node (lf 1630343) (lf 3473761) (lf 1630343) (lf 1630343)) (lf 8560118009301034123428) (lf 14564253833) (lf 15638257893)) (node (node (lf 99516339658901) (lf 14630469639) (lf 99516339658901) (lf 99516339658901)) (lf 7583703085) (lf 62128917192783) (lf 9298240007368016167084)) (node (node (lf 981886983952629915) (lf 116560312827956) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107875993) (lf 122610379350219) (lf 16980484317)) (node (node (lf 29139809902627) (lf 131956428636256) (lf 29139809902627) (lf 29139809902627)) (lf 96114251522628260181950494) (lf 9371954918370892693662) (lf 3522851))) (node (node (node (lf 918828892453732484) (lf 3441003) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204227498147) (lf 58829979607107) (lf 1925227)) (node (node (lf 118207768879251) (lf 12214255633) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 121510599237781) (lf 132507192090855)) (node (node (lf 10805813397) (lf 125356540198966) (lf 10805813397) (lf 10805813397)) (lf 1414164371881811994) (lf 53332555767837) (lf 16980582625)) (node (node (lf 125905692598437) (lf 16644915306) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969646010400) (lf 15369789635) (lf 3424565))) (node (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (lf 7315365933) (lf 7315497035) (lf 131407411765419)) (node (node (lf 84628054252200188107194376) (lf 2064529) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 828761849185206420) (lf 999917878962077846) (lf 9372026984762097385646)) (node (node (lf 10671579287) (lf 16912957498) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 8265136760400524181660) (lf 3383707)) (node (lf 88859811120685952352403462) (lf 55531042086981) (lf 128108474425509) (lf 3473729))))) (node (node (node (node (node (lf 548883) (lf 3342661) (lf 548883) (lf 548883)) (lf 127005338443943) (lf 125907840311491) (lf 128108474179749)) (node (node (lf 1450129) (lf 3408255) (lf 1450129) (lf 1450129)) (lf 15906218155) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 101715631349909) (lf 100065759117336) (lf 101715631349909) (lf 101715631349909)) (lf 101717107957927) (lf 53332287348761) (lf 62129722695761)) (node (node (lf 14966841503) (lf 125358553464916) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 53332690034775) (lf 3195149))) (node (node (node (lf 1122437) (lf 3539287) (lf 1122437) (lf 1122437)) (lf 89464347826477860678565896) (lf 118211393151171) (lf 1071984270166999206)) (node (node (lf 46731190509587) (lf 2064517) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 14027448519) (lf 130307900350669)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 16711950553) (lf 1851570)) (node (node (lf 11208532131) (lf 123159932829786) (lf 11208532131) (lf 11208532131)) (lf 1135011022027194524) (lf 140202833862871) (lf 3424537))) (node (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1400875) (lf 14564237449) (lf 16712016103)) (node (node (lf 7822122132367603810436) (lf 15704342535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849705) (lf 15101206733) (lf 62129856929895)) (node (node (lf 4093878299) (lf 126455917625396) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 122060556427418) (lf 1720444884026638398)) (node (node (lf 55528357437477) (lf 128658162139236) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 12986944728738600517664) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3342701) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 129206375243971) (lf 1630363545496281130)) (node (node (lf 118208171532435) (lf 14362484822) (lf 118208171532435) (lf 118208171532435)) (lf 33538661720085) (lf 120960574849172) (lf 140203773485287)) (node (node (lf 14832607389) (lf 16912924726) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 121510733455565) (lf 139654621692128)) (node (node (lf 8412526037914533249156) (lf 139654083887216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13356277955) (lf 15772442819) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 15369674949) (lf 1044961022799544484)) (node (node (lf 1812127763) (lf 12214255621) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 14832738507) (lf 62129722712141)) (node (node (lf 7969714099905612644488) (lf 119856968712216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 136903762043093) (lf 111225344864161882050265136)) (node (node (lf 6509830175) (lf 16644735060) (lf 6509830175) (lf 6509830175)) (lf 11658617006051033448476) (lf 69825498701911) (lf 3326221))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (lf 128105521160359) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 46732801155093) (lf 11274616839) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 14966972619) (lf 139104396091621)) (node (node (lf 120409073885339) (lf 128654135607336) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 51133398212635) (lf 843863)) (node (node (lf 11476983971) (lf 131956025983066) (lf 11476983971) (lf 11476983971)) (lf 4228341791) (lf 122610245099679) (lf 3244315))) (node (node (node (lf 9887797121271134814212) (lf 3539301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831894059) (lf 1044949476048404616) (lf 16712016101)) (node (node (lf 47830836387863) (lf 2064391) (lf 47830836387863) (lf 47830836387863)) (lf 1080961228892078224) (lf 48933972254741) (lf 69826572574823)) (node (node (lf 4093878293) (lf 16912908340) (lf 4093878293) (lf 4093878293)) (lf 1116994424628641944) (lf 1810525) (lf 140203706269886)) (node (node (lf 95119098552483) (lf 139653278580836) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196298414) (lf 15101321437) (lf 3195179))) (node (node (node (lf 1433735) (lf 3408241) (lf 1433735) (lf 1433735)) (lf 1053944578930204834) (lf 129207314800843) (lf 1630363545428901930)) (node (node (lf 7895918115861830975622) (lf 15435874321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387139475112755220) (lf 12617996333166656798742) (lf 140203773485231)) (node (node (lf 4228112411) (lf 119859250413626) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 139103053766813) (lf 3195139)) (node (lf 30239321546787) (lf 15235342531) (lf 59930162274341) (lf 3522875)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (lf 8486322024707362447494) (lf 12027664488512300269574) (lf 13208364209916567142438)) (node (node (lf 12013707411) (lf 15301640197) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 15906513101) (lf 62129722662989)) (node (node (lf 1269787) (lf 128653061865496) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 16711885015) (lf 16175194345)) (node (node (lf 6509830169) (lf 123159664394326) (lf 6509830169) (lf 6509830169)) (lf 139100906021037) (lf 69825364451415) (lf 3293455))) (node (node (node (lf 1122439) (lf 3375457) (lf 1122439) (lf 1122439)) (lf 101716705222793) (lf 13356277897) (lf 62129454227497)) (node (node (lf 99516339626131) (lf 14227767303) (lf 99516339626131) (lf 99516339626131)) (lf 3288719401) (lf 16040845519) (lf 139104127590605)) (node (node (lf 120409073868947) (lf 139649252048936) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 12765570287955624935450) (lf 16712016057)) (node (node (lf 15235113123) (lf 125359358771296) (lf 15235113123) (lf 15235113123)) (lf 8523341879) (lf 140202699579551) (lf 3408159))) (node (node (node (lf 1417373) (lf 3539303) (lf 1417373) (lf 1417373)) (lf 102816082665643) (lf 1663051) (lf 16175145129)) (node (node (lf 84023517438318590189256710) (lf 10200743953) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170899) (lf 1531272257522401300) (lf 69826438324303)) (node (node (lf 10537361557) (lf 117659958689846) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 51133398294605) (lf 17114800369)) (node (node (lf 125905692565667) (lf 16913317990) (lf 125905692565667) (lf 125905692565667)) (lf 4228325425) (lf 8302034753247350751392) (lf 3309873))) (node (node (node (lf 1695919) (lf 3539313) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 1253401) (lf 2031633) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 122060287959238) (lf 9372026984762366017710)) (node (node (lf 10805829783) (lf 128655343566906) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 139103053717709) (lf 3482023)) (node (lf 56628540153895) (lf 46734412128323) (lf 1603338648727093284) (lf 3375425)))) (node (node (node (node (lf 73733) (lf 3539285) (lf 73733) (lf 73733)) (lf 57727112241189) (lf 15503777987) (lf 131407143526567)) (node (node (lf 801725406134829203) (lf 15704563818) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702699) (lf 8707854109071898132676) (lf 132507057873125)) (node (node (lf 32437673615379) (lf 98967321215016) (lf 32437673615379) (lf 32437673615379)) (lf 855785096552431766) (lf 136904298930389) (lf 16175177961)) (node (node (lf 1008894837687255184) (lf 131955757547606) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 851282596235411612) (lf 123710025195727) (lf 3162391))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 15637995657) (lf 128108608659625)) (node (node (lf 117108525703317) (lf 15033171975) (lf 117108525703317) (lf 117108525703317)) (lf 7583703081) (lf 62128917192781) (lf 8855504637150434525356)) (node (node (lf 981886983818403986) (lf 117659824472116) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297257) (lf 122610379350171) (lf 16980484285)) (node (node (lf 55528088969251) (lf 16644833376) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 1843297) (lf 3309861))) (node (node (node (lf 253969) (lf 3457387) (lf 253969) (lf 253969)) (lf 129205167038635) (lf 113813212455107) (lf 61030211084363)) (node (node (lf 100615985504407) (lf 12215001142) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 12684894365) (lf 126456051843126) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 123709890978005) (lf 16980517089)) (node (node (lf 125906229469349) (lf 16913350762) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969377509408) (lf 15369789603) (lf 3473717))) (node (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (lf 90673421238059478307651620) (lf 5436448837) (lf 129207851638955)) (node (node (lf 84122774184073) (lf 17046683665) (lf 84122774184073) (lf 84122774184073)) (lf 846776247694688404) (lf 122060220711062) (lf 1974385)) (node (node (lf 12819095707) (lf 139650460008506) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 9298167940976811344028) (lf 3178761)) (node (lf 96218610196643) (lf 11953940561512599404548) (lf 130307497681061) (lf 3506497))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162439) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 125908377182403) (lf 130307497435301)) (node (node (lf 1712273) (lf 3441023) (lf 1712273) (lf 1712273)) (lf 11879686309) (lf 100344827939109294114947140) (lf 1071985919098699946)) (node (node (lf 101715094446217) (lf 102264782405656) (lf 101715094446217) (lf 101715094446217)) (lf 101717107957911) (lf 53332287332377) (lf 62129722499121)) (node (node (lf 8191210140627843104918) (lf 126458065109076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 53332690034767) (lf 3244301))) (node (node (node (lf 1220741) (lf 3359067) (lf 1220741) (lf 1220741)) (lf 97318121824421) (lf 127007486173379) (lf 1044962122311188646)) (node (node (lf 46732801122323) (lf 17046683653) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 14966989007) (lf 130307900350637)) (node (node (lf 120407194837147) (lf 119858042454056) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 16711884953) (lf 1040487)) (node (node (lf 11476967587) (lf 125358956118106) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 237585) (lf 3424613) (lf 237585) (lf 237585)) (lf 32438613270563) (lf 15637979273) (lf 136904835915945)) (node (node (lf 7822230220957683957892) (lf 15704580202) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 797232803100295312) (lf 16174948557) (lf 69826572574827)) (node (node (lf 2214830101) (lf 128654940913716) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 999920078253801626) (lf 17114718431)) (node (node (lf 55528894308389) (lf 131956697071716) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 12986944728738600452128) (lf 3457321))) (node (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 129207314784459) (lf 13355938164705535279146)) (node (node (lf 118209782145171) (lf 14630469649) (lf 118209782145171) (lf 118209782145171)) (lf 11363464596172608667668) (lf 990910679573102740) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 139650191573046) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 139103053766869) (lf 138555110064352)) (node (node (lf 8412526040113556504708) (lf 2064632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 15772442787) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 125908377247941) (lf 1062975421309026468)) (node (node (lf 1234000593027235859) (lf 12214902838) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 15906218149) (lf 15906480331) (lf 62129722712109)) (node (node (lf 7969822186296669536392) (lf 123155503644696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841255) (lf 119311441764505) (lf 13577312605488510795824)) (node (node (lf 2214830105) (lf 16913170516) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 53332690001951) (lf 3162383))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (lf 101716705222821) (lf 14027382981) (lf 62129454243941)) (node (node (lf 46732801187861) (lf 12080021511) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 16040714443) (lf 132507057823949)) (node (node (lf 102815008776339) (lf 131952670539816) (lf 102815008776339) (lf 102815008776339)) (lf 3825639449) (lf 52232909840411) (lf 843831)) (node (node (lf 12013854883) (lf 16644784218) (lf 12013854883) (lf 12013854883)) (lf 8523341883) (lf 140202699612367) (lf 3277083))) (node (node (node (lf 1286289) (lf 3359079) (lf 1286289) (lf 1286289)) (lf 58827831861283) (lf 1044953874094915720) (lf 136904835899561)) (node (node (lf 47832447000599) (lf 2064519) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 51132995510293) (lf 62129856897103)) (node (node (lf 6241361941) (lf 139650057355316) (lf 6241361941) (lf 6241361941)) (lf 1116994424494424216) (lf 53332555817045) (lf 17114833145)) (node (node (lf 99517145063587) (lf 128658296356966) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196298398) (lf 15101321433) (lf 3391789))) (node (node (node (lf 1695879) (lf 3441009) (lf 1695879) (lf 1695879)) (lf 1417261) (lf 129207314768067) (lf 131407546245323)) (node (node (lf 7896026202252887867526) (lf 15436226662) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103915996995749) (lf 122610110881991) (lf 140203773452495)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 123709890928845) (lf 3219847)) (node (lf 56627600613411) (lf 15235375299) (lf 1603340847951945796) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 12027736546106338197510) (lf 128108608643271)) (node (node (lf 10403111059) (lf 15435874309) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 14832738501) (lf 62129722662957)) (node (node (lf 50029859676187) (lf 16644243480) (lf 50029859676187) (lf 50029859676187)) (lf 855785096552530086) (lf 14564384921) (lf 132507192074417)) (node (node (lf 725166411895472272) (lf 125358687682646) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 52232909938719) (lf 3326223))) (node (node (node (lf 1237127) (lf 3408225) (lf 1237127) (lf 1237127)) (lf 128105521225897) (lf 14027382921) (lf 132506789404901)) (node (node (lf 117108525670547) (lf 14362001415) (lf 117108525670547) (lf 117108525670547)) (lf 7583703087) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 837756402579759250) (lf 100067638165556) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 1558296054712582170) (lf 16711884985)) (node (node (lf 8338730055520019054755) (lf 126458870415456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341871) (lf 8265145767599913156766) (lf 3359011))) (node (node (node (lf 1679517) (lf 3359083) (lf 1679517) (lf 1679517)) (lf 129204361732267) (lf 58829979623499) (lf 16712016041)) (node (node (lf 84023517546408279781031942) (lf 11274616849) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550856883) (lf 1531274456545656852) (lf 69826438324271)) (node (node (lf 12684861595) (lf 119858981978166) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 51133398294557) (lf 17114800353)) (node (node (lf 125906229436579) (lf 139653412798566) (lf 125906229436579) (lf 125906229436579)) (lf 4094042145) (lf 15504023779) (lf 3375413))) (node (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009381) (lf 1053962173398212802) (lf 131407411962059)) (node (node (lf 84628054252200188107210772) (lf 2031761) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 846777897163571364) (lf 122060287959190) (lf 8855513644349823500462)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 139103053717661) (lf 3514795)) (node (lf 30239724199971) (lf 55530505150531) (lf 130307766132963) (lf 3408193)))) (node (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (lf 89462576903014139050622984) (lf 14430101703) (lf 127008828350631)) (node (node (lf 1220629) (lf 2031621) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 1695823) (lf 132507057873101)) (node (node (lf 50031738740763) (lf 100066832859176) (lf 50031738740763) (lf 50031738740763)) (lf 855784546461073558) (lf 16711885013) (lf 16175145137)) (node (node (lf 1335331) (lf 16644751446) (lf 1335331) (lf 1335331)) (lf 1135011022429913260) (lf 140202833862875) (lf 3211543))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8560118005452542083208) (lf 14564335813) (lf 136905372803303)) (node (node (lf 117110136316053) (lf 15301640199) (lf 117110136316053) (lf 117110136316053)) (lf 91882494582086001678942224) (lf 12396716465226540220432) (lf 9298240007368015970476)) (node (node (lf 1286173) (lf 119858847760436) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 121510733373595) (lf 16980353213)) (node (node (lf 29140078338083) (lf 16913268832) (lf 29140078338083) (lf 29140078338083)) (lf 105015911309471) (lf 53332689952801) (lf 3227943))) (node (node (node (lf 385041) (lf 3506539) (lf 385041) (lf 385041)) (lf 102816082649251) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 118208171548823) (lf 12482723857) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 120960776315076) (lf 132507192058031)) (node (node (lf 14832378013) (lf 128655075131446) (lf 14832378013) (lf 14832378013)) (lf 1414164371814563866) (lf 123709890977997) (lf 16712081633)) (node (node (lf 125906229502117) (lf 139653681234026) (lf 125906229502117) (lf 125906229502117)) (lf 1441184869865881632) (lf 15772475619) (lf 3506485))) (node (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (lf 11879686315) (lf 7315529805) (lf 1071986469458690250)) (node (node (lf 101715094462613) (lf 17046839422) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 1777753) (lf 62129856946225)) (node (node (lf 14966579355) (lf 117661971955796) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 9298167940976811278492) (lf 3211529)) (node (lf 100616656707747) (lf 13758931139) (lf 125909316706469) (lf 3522881))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (lf 100617059360931) (lf 14295867589) (lf 1062977070778040516)) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 14027432139) (lf 1941613)) (node (node (lf 119309428007061) (lf 116558433779736) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 123709622509781) (lf 13577312605488510992464)) (node (node (lf 1318945) (lf 128657088397396) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 69825498701915) (lf 3260685))) (node (node (node (lf 1351813) (lf 3391835) (lf 1351813) (lf 1351813)) (lf 92919941079177) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 29139004497941) (lf 17046741118) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 16040730831) (lf 139104127639757)) (node (node (lf 102814874558611) (lf 123156577386536) (lf 102814874558611) (lf 102814874558611)) (lf 3825655849) (lf 9150593986187843240088) (lf 1040471)) (node (node (lf 12013838499) (lf 126458467762266) (lf 12013838499) (lf 12013838499)) (lf 4228341815) (lf 122610245099727) (lf 3522841))) (node (node (node (lf 368657) (lf 3457381) (lf 368657) (lf 368657)) (lf 58827831877675) (lf 1044953874766020804) (lf 15638257833)) (node (node (lf 7822230220957885309060) (lf 2031623) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1080961229026328720) (lf 8855446076609906966672) (lf 62129856929871)) (node (node (lf 4093911069) (lf 131953475846196) (lf 4093911069) (lf 4093911069)) (lf 833265998702641304) (lf 120960977551514) (lf 17114718399)) (node (node (lf 55528894341157) (lf 16644866148) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 12986944728738332016672) (lf 3506473))) (node (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (lf 1053937981860438178) (lf 120410416439491) (lf 13355938164705535279146)) (node (node (lf 118209782210711) (lf 15033171985) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674337476644) (lf 1761367) (lf 131407411994799)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 121510733455517) (lf 3162371)) (node (node (lf 8412526040113757855876) (lf 17047683198) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235326147) (lf 8634112179769926238370) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 10134659219) (lf 14362386518) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 14027432133) (lf 59930565189709)) (node (node (lf 7969822190145161576584) (lf 125354526933016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642841239) (lf 15101272279) (lf 13577312605488242360368)) (node (node (lf 53328528777241) (lf 139652204838996) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 69825498701903) (lf 3211535))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (lf 101716168319113) (lf 14564253893) (lf 57731273498665)) (node (node (lf 99516071190675) (lf 12214255623) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 14966972615) (lf 139104396091597)) (node (node (lf 120407194820755) (lf 16644374568) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 1558297154291458122) (lf 712759)) (node (node (lf 15235080355) (lf 16913219674) (lf 15235080355) (lf 15235080355)) (lf 4228309039) (lf 140202699612319) (lf 3440925))) (node (node (node (lf 1679505) (lf 3408231) (lf 1679505) (lf 1679505)) (lf 10994520702001000833058) (lf 1044953874766020744) (lf 15638241449)) (node (node (lf 47830836371475) (lf 17046683655) (lf 47830836371475) (lf 47830836371475)) (lf 12550840499) (lf 1531274456747122756) (lf 62129856897071)) (node (node (lf 6241624093) (lf 102266795671606) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 53332555817037) (lf 17114833137)) (node (node (lf 125905424130211) (lf 131956831289446) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 15101321425) (lf 3440941))) (node (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 981897982156300482) (lf 130307900334283)) (node (node (lf 7896026205551489900678) (lf 15704342545) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103916265447589) (lf 122610110881943) (lf 140203773452463)) (node (node (lf 86441664369572614550798358) (lf 125356808634426) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 139103322218709) (lf 3227907)) (node (lf 30239724216359) (lf 1017924579749298371) (lf 1603340847951945764) (lf 3309887)))) (node (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (lf 1384489) (lf 13893165251) (lf 128108608643239)) (node (node (lf 12013723795) (lf 15436128358) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 32437539397651) (lf 16912678936) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552530070) (lf 136903762043033) (lf 16175194321)) (node (node (lf 1008894837821505680) (lf 126458199326806) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971885) (lf 69825364451359) (lf 3391763))) (node (node (node (lf 1368199) (lf 3440993) (lf 1368199) (lf 1368199)) (lf 6789194545579406164104) (lf 15638143175) (lf 136904835916005)) (node (node (lf 117110136283283) (lf 14362402902) (lf 117110136283283) (lf 117110136283283)) (lf 3288703017) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 981871590655615122) (lf 102266661453876) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 1558297154224209946) (lf 136904768684216)) (node (node (lf 1351717) (lf 128657893703776) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 9371954918371161129118) (lf 3391779))) (node (node (node (lf 1679533) (lf 3391851) (lf 1679533) (lf 1679533)) (lf 102815948431523) (lf 58829979639883) (lf 9150666052579048063144)) (node (node (lf 100615582834835) (lf 12080021521) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 121510599237829) (lf 110621361574202983892762670)) (node (node (lf 14832345243) (lf 123157516910646) (lf 14832345243) (lf 14832345243)) (lf 1414164371881812010) (lf 53332555767885) (lf 16980582641)) (node (node (lf 99517413531813) (lf 131957099724906) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969646010416) (lf 15772459235) (lf 3391797))) (node (node (node (lf 139273) (lf 3449251) (lf 139273) (lf 139273)) (lf 7315234853) (lf 5167996997) (lf 131407411962027)) (node (node (lf 84628054252200188107210760) (lf 2064401) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 846777897163571348) (lf 118761685827734) (lf 9372026984762365821102)) (node (node (lf 14966595743) (lf 16644522042) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3547567)) (node (lf 56628003266595) (lf 55531042021443) (lf 128108474425541) (lf 3440961)))) (node (node (node (node (lf 303109) (lf 3408215) (lf 303109) (lf 303109)) (lf 89464347826477860678582308) (lf 15503843527) (lf 131407143297191)) (node (node (lf 29138736029715) (lf 2031749) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 6375989323) (lf 132507057873069)) (node (node (lf 50031738707987) (lf 102265856147496) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 14564368537) (lf 8892402629997261095088)) (node (node (lf 2617548835) (lf 16913186902) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 123710025195679) (lf 3375385))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8560118009301034123400) (lf 15638077637) (lf 16175145191)) (node (node (lf 117110136348821) (lf 15435874311) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 15101206735) (lf 9298240007367613317292)) (node (node (lf 2214830107) (lf 123157382692916) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 122610245001371) (lf 139104060407996)) (node (node (lf 55528894275619) (lf 139653010145376) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 12986944728738600517712) (lf 3375401))) (node (node (node (lf 647185) (lf 3539307) (lf 647185) (lf 647185)) (lf 129204361715875) (lf 129206509478091) (lf 59930564976683)) (node (node (lf 118209782161559) (lf 14227767313) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 120960776315028) (lf 140203907735759)) (node (node (lf 12684861589) (lf 131953610063926) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 139103322218715) (lf 139654890193120)) (node (node (lf 6641602578041397330052) (lf 16644964464) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1597507) (lf 15504007363) (lf 3522869))) (node (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (lf 11611234469) (lf 6241755205) (lf 1071986469458690218)) (node (node (lf 101715094462601) (lf 92369177608216) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 53332287348821) (lf 62129856913457)) (node (node (lf 12819095703) (lf 119860995244116) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 9298167940976408625308) (lf 3227913)) (node (lf 127004935774371) (lf 14295802051) (lf 130307766132933) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143c22346738ce6151a3ecc8770fb1215e43e885696ef10243074b7582fa0dca34ec69d0d3e01625b9c25b06e11e363c6806296e30a0c1334789809620c43c4486f90de21c441c476b8ed6001254dca9b06e1200643a880096df09841b84b6d834a0792084c04102112dae0d681ab06e12da60208525021d2d9e13f837096cb1b043a54b6384c60dc247ac2dd11e92d8620c84f296bf16a43a54b5d87e2104425b844889831304225478f8812181a35cc37906e205543c746b78d6e015c35c480590f220125adc20506292d663198aec96ab2d543948b578e5e26825aac9530e4e25925a9c9d50e4e265a5a8c20b06392d3e02a80530d752d3620f8624879b05fc0c18a3687970f3403783ca95c717845714b4b877a28b25a4c5750ae60162118c231045e11425a3c05500ae0e6a5a1c33d01be2d0c0878b45887613da5a1c159032e05dc27a4b4183060f3a59fc4ff099d2cf617c82f502be030a59dc1cf0c112a0601b8a8096730a1c1cd4b3795060ba259ac50b09bd2cce0e28b2b15dd2cc64648074965f05fc27d4b2d802a005c47c478d90f21e32595ca4905cd2ca61f28470964f133c42385f2964b0efc18e4b2385761c42590c62d0bd9205643b8814963f0b54391484590ee21123d1c8770f452c7633d8548963714244fe4b19802a02545704b178cf60de258ac09902692b6e2ea88fd859a1c8a47ac09506e501fe03f88f491f30b7c39148e396221fe203fc8f90e9a23f456d807f11c52c4e3218736962321c44374b0f859e1c8a528c2d30e45206640c8a5105d12c3634485ee95cf18ec30347918f22018a476c6350c0d20ee41e883a80cf00540998ae080cb11b4505836f0a91013647c804d11da019c03285650ade16d2026c04d15ce23e243fc87f110221a2585c6f90cf92c26167837296030cf40874ae791da019c03285650ade16da027c09d16010136026804f0b4616a4573857c960f1f0c41b4b05816e0bea581c0df155d0d261a480bd06952c061f884e095ff2bcc3914aef838a17ba476c04f009a2bbc47685a30b5215e2476caef11ea23f403fc07f0e4a23b203fc08500fe2bf621086430a26113a57dc50515f3064c2e14af781560baa57ac0df021d2bce00980150bcd2bc61f583e708952bbe47a806700ca013c02685cb0b721d342bf4aed85761c22575c1a90e452ba61bd873e95cf1d3447a4ae5841618a2571c20b0c492b86238854895bf179c39147fd91120f643bbc7770ff92b76238854695b723e43a6872711f92b6619b82cd05e9063634783f90bd9029e0c680a701e91dae43d876a95af06443c1c78300c52b5613a827107b92b4e0c583b107b52b4605382e8959f191c31047818f02012a3b4c0ab09a11d9e3b48766959b02ac1744acb848e0934298852f0232047c22c845514112b260e28ac5149217ba563c3ad0e852b1605581c5065e0baa1cfc3e50912103a1cec39f00a60e72561c09701d12b06102823e957f1b7455ec2090c452aae2148aaa9577005c21386210c4a1b741074ab9892a103a55bc5d50c152ad64d0850b131d2ace2a4854109f602542b58134941b15ac5064ab1883e1882557c50d09ed2ab6200860a95571b6c3104aa98b06170a553c1e90c452a9629287369547145c39b4aa18d0e1c3254fc64b0e6d208643b8820903b220440e4a9d86861cda3cac5d70e451dc603187710f292a6e390867e953304cc2a44813902621f441a4a97866e1cda54ac13306f11f263bb87c88f8721dc3e14a9383062a4615483ce951f0cec546c6550e6d2a2e20586068d631abc3584a89840a188a543c2d5077e0dca542c4210c412a0e3eb87a095030aa403a4a7f8fea1f5e43e87d6908721f442146b18d6201623d2c83d0f4929f620384dc8f5321e43d44a7b88da151a53cc39106e529de179860c8f8b0b3419b83168ee71dcc3e24a758b4e11ac2a44a738d6a0162538c41909ed29be21384fa94db175431b862094d7142c39b4a69884213e2533c6370e6d299621084f694c719545264a618caa292a52fc5ab09f52976360862294b711b42a449ff883627fa3efc7770fbd296643e87d705d5295e166833306311dd63ba8818908f211c438881694ab0bac529c81914a320f43ee4a4f90fa204a526c5130e6d292e1a08736949328543ed4a47910221fa3f1c5a909f51ef643a87bc8ef31de43f14a4588422902521c4210c49290628484f6947f18e43124a3d859a0cdc18c4a3b8842144c27b4a398faa2136440884c946f142c27a4a2d896228b251ac6ef096201d2519c2630d0928c63448662945f07fc322862490ab220442a4a2d855a01d2515c48d05060162514c48d0a8d289e42688810f7d28961b285429447094c1ba4a218bc21c8a50fc5db0e452146438885093f327e40024a1d813a134250dc3c30b661d2a50cc1830a85285e0998542942b1dcc4234a1389fa13cc4f54a1186d21c8a507c5dd0e45281e00281c7140d28362b480588f1f19fc342828f091a01623c1c78f0edb012c3b687828ecf1d9c0024a0b8bc611b43414a09800a281e025876710f21e02502c6a90d4e0162501c46b140316b42a049ff8e4227c24fec42109e5105e20b89fb88ce0fba4fcc0630ed621ec3c749f78f1e018a4fac3e707ca19f24f9c0df09ed27c6102862493df02f427049ed938e274431689de93d7262c4ce84ff1375) (q (ReplayFast.packedGroup 6 0x144c4fe4c5d8f6e20ca62dc3ad177f0df45df4c598946021262bcb8f0a8d315628e8c1a98a712a42384c3d987a1502628c4270f9d313e25d85be989b0b643914c4b8c6a17543558608987f154461f4c49875a311e1be8b86988b12bc2db4c4385ae31062f28722987f04642984c3d82fa151a61dc20d0c5130e61038314986f054c0488024986b1ee43fa4c338c722a12618c6a10e7d30be350860c95a30e145684c2d89fa27ac5e389149857064c1ec4c2982ba0442613c62f0be5309600787ce98471ee41ac4c1f8a1a307a610c6d113a1307e06f8317155e0c6c16b82d909ba0f8c01b4c1d8816183a60dc40b09b930660dc8a08982f145c5e34c15814a1342609c5dd0c5125164a286c5128d30462ea8608981f18fc5424c0d93721b144db4c0b979e2f2a604c51309e9301e2eb8608980b1e344fb8791000a1e045e78bf0980706ac1324c018f82087a5ffc37d17d12ff61d38964903320642684bfb85ae0b6414d4bf981be299628a8a6497ef082c2148bdc97eb17745214bf380ee01ec1114bf187e6133a5f7c51509e9270e4e286c513850e0e1c18bed83820b9a5f5c51308a12fa60558b8714fe0ba25f3c5e504b219fa5f2c37d17c7062c1ec4be1870a2f7e05682e897bb0044006803697b7175c352860c97b31a4c25d870697af07142f84bd589562ca25e9c5650a3a137a5e8c6d90c412f3e2ac85570ed92f360558a55179714143b448eb91d622fc3c1404f90861f5c2f9804f05d52f262868bc781be13d25e2c60b0c0e0a340ef419f81be0c5a017c2230442067c0174bc38576202a5e0c9df0d8a27625dfc2bb06560f5a5dec0bb09c92eee20283ee977317545454bb78e420c5a13dc1c306fe0adc123827a82d3047c504413f8f6e21545658662811705a4045813f02412ed64c7872712f909ee348827a9767155c1fc84ce976326044bf858312f92ebe1be886493472ebc5d889a30b26264a5d8c5870b1626425d7c9bf1342160c4d84bad84aa1a025d5c5b10b6600425d4c4a5095e113a5d3cb9907d613da35cc2630d712e9625d84b90f0510f621e84410e3d2e8e15382ab03692e861048628973f1a7433e4b9d80e612ac5cdc685104a09925ccc039006a13da5cbc18101dd2e5625780c097271ca4392895a97231b0c3304b8f82fa04d25c6c729129d2db625986f916d301bc2dc4b518bca2cce1688722957701b403485b891a31c4c38d867c919b178c39148c9830203aa462c3ff089123062ef8620916f18cc4e348b185ee0bf416881e090f313840b084dc809b01342b188789147039418b487780260b4c43b489f8c4610dc314489b937626742818914912f0b7c01a80370635223602a8134910300e401b862890fb19f441286be90130694404487b92020cf449a48798a72159c412805890ef02dc43ac2f905ee0a2c0f048718a3a2c4a432c32b107b07141734831874e0c9c1eb482d88da0fba413c51d153d209633e82830d09202e0c9833107b9202613f81de8fff070c2f747f18c5e2cca3f5c5df1575006644780188fcb22343ff47d191461fc23e7c89f0fd50a6e45387e484fb226c3e84083912e1f3a019c0230065009e013827c80eb0a6c04140438046010a01ec077007900fe03b803e807b00ac01e403f805600fa008c01100e9003e0078074801b003403a4019916e00623ffc8b100311fc646680188fd7232400c47e591a200623e8c8c500311f3e460801880d701ac00c406980d2006201cc039003100de01b8018806700cc00c406d80da006201ac0350031012e3f8804a80c720c4031476f90ca1dba002c87500091dfe43a877e8f9721ec3e5479b90f21e6a3c3c8770f0d121643e84848f5f21f43d741a190fa0682046c87d01191f3643e88268f7321f43f2479391021e4a0b7c88102dd1ede44088248f2f1ffc3cb47b58ffe1faa3d3c7ff0f4d1ece41e882c84f721c413d4485901212123d8c80b090909ee3e8827a8f5f1f3413d47998f9e09ea0d0c7b703411e5e3dc81a08f271ed40d0416f8f6205ba3c5c7b302dd05463d78150811b1e5c04647878f320232031c79300c5012e3c5804a8f0b1e14025476f8f0e012a002c76f000928ce2f28a329577004455d4aff81322bfa053c32d014d2d2e01c8b4a95870b5c5a84abf868a2da253cc2cf14f12ae63178aee946b178455f42bd807228d2069c02d01a507e603d82bc8393007c0e440d5805a0352068c02d01a100be01781f8882700c42094415806210521fdc02107f528be2f08a2e807b006c01e44bd80fa12f201fc01b007d131e3258a4c84fb09fc5b64083810609f2215c02915710b2e01a8ac2818300e42154085810a131a012c0250181030e01280c2818b009406242c581060b12164c0830591065604182ca810302040ca419981020662021c0330085066e040819a945b00e451640e9806a03a2075c03501d503be01a80ee81db00d40764213806e084a107c037041d03c601a80f0818f009406342c781060b1a0f3c02703cd065e0408196842b00dc10a4211806e0842207c029081d079601381e483c3009c0f041e3804e078a0efc02703bd2ca62448b28873f00a41cf4b8b8c9a1cda13ec27d058d2e2616a8b5a970f064c19683d8970b058c2bf8b8380ae0e8a5c0c46b0a812dfe235867c96fb11ac2ee86e50cf92dee23584b490b721c442d4b798842) (ReplayFast.packedGroup 6 0x368e3718c129943141c6444c0385aa32825ddc5d91775229e1518c02836306c44534d03834a340a64cc095193109f62ee827c9b431134251845095632ac46cf4cf9812a33e247ac373063a05e447a80ea9b3f01fc0068011001e22026cec92f040a2742540c07f15012f760078bdc9b3727a46ccc727133d365e0ef860c9b2b1f5c3fa880a9b271e9c40d4d91867a31ba6c7c01303aa2cf26c6c32105cd362e16d872295af062c56b4a9d8a2e2a726c4c2d5077e0c526c3c2cd01be0cd418c4d85802600926c1c2cd167a356c0098d409b0314542284d7f835a083a52ec1e914b92e6e1f48b9a9afb06940f0438b87221cfa004c009071535ee28f84de8ee3293c26746d78ee21b5a6bcc015004935de39a83169aeb120c23e85c89ae71db43be803c9ae30cdc5264c9d859a32726b7c54d0b8535b634a87809ad702542a14d698df219fa6b3c343162532de15a8cb69acb28f41e84d6383aa0bea6b0c1b70bdd357e236854093e318ec4f84d5d85760f7266fccdf0b8d356e17c808f167903061f580c084570c7411583169ab304cc1bb4d578b6e13d26aac3e7081d354e09985469aa318c45764d4f96d6083a6a6c0970e45352e088810f011e03c26a4c0bd09bd351e35184030cfa12c41f74d4587220b3c1b84d438d1219826a0c31919c60c5a418c3a7106234fe61a83569a7b098c341486785f20bd40af88669a770b3c17a8d39871a0e3c02c4d3785a2176c17c82f50c12182c0af849710cf0a3c02c47718ee2219a3f2c2db05ba1f9269ac3c10dd61d2a699c3410686010a698c043089534be2ed860c9a5b142c26e4d2b8932058c02c4d29859e32e2693c24b0cd534963208d238406188a690c41b0c49236e46d800f001a00443f24d1f963629140c080e88be3008400f85f09a3b188c310841b041600e268dc0b7017e04da660ccc10a85346627f80ad1a2a345e40984d09a2b06442ac85c29a27057c0124cf78e5e1cb44cb4cb785721e0a003c007196d325e0038c9694e7001c5394c1f800e307a5fbc00717ed2f760038bdc8d73001c35c406b800e01aa55dc00715752e7e0038b9e809b001c0264069800e01a201ac0070069225e003889680db001c0364037800e00da5ccc007173100e600380389103001c4404ba7800e2e9a5a4c00716911a76003869c967b001c59e46b1800e1ac2506c007141928ae0038a2a80b3001c02c4a05800e2812605c0ab032633dc07c8c0b0efa00fa688c16302ae0dd251fc721147d343e28f80249a17147c0854d09800e3422682c0071a0a00d401c87cf0e9a1d6414d8d0b09f61c9c00c4d0d891211ba453c281114d0b1e14382c69a17001c034806d0ec616e4684c50b1731341e0aa81349a0b1d5c3e74d0384fe0992680c157026d33ee3e7874d19f533fe17b82fb0682078267ec085089133ee003829b006a00dc51e87290fc9281e1fc83f7140d28260e181bb1411033606680f4911f1774373888e99f305e40754cf7870e071c17242b7856e070c10f4cf58e661142679c41d09f529660e28a588fe30df43f84cf181ce0c72669c2110556334a677c19301e933b62a08ceb896619f2674c6e90b5a1d2a673c29f058d3396389874a99c70aa41084ce18556084214cc6c30e110a5614c829507ad30be2eb8c2e99bf1c141ee4cdd87220bea5f6c38717d9336e1e0837099b309c41eb4cd78a1a138266ac26106f1334e151867e99a30ab41e84ccf84c20f041bc4c1984ce0dda5f2c1c118312f7e1c48bde8fdb191439b414f841e18a20a5c6d30f19008e04481208017159427140098ede1fb2003c00b0012001c01187ce82930eac5f2414787b6051c1eb414582960f640a4814509a1052e0a7814b09a1229e1b18264911f098433f40838db2303a011c88f0a26001c004800b0fa21d643ab8023000e002400587d10e9a229c32187250105333615d821e82e70aec4184051838a18cc15d8c8b0fee0f5a014c111021a05cc0cb40238052008c0288c59889a31642284ccb89fe1da60c987691993204c2e14cc78e9a1f42186c30d0c5133163218622911f002c0048007111e1f42529ca53099d330e1fc83f71411223e447874d0e4e229a660c4ab0a8d32fe0bd83c8997b05dc0cb4cbb868632e605e82f6996f0e5c1cc8058996b04ac2a34cb387c60302658c28306ed32be1b9828106f132b60b885d299572c241bb82a516e132a60ed8608994f18cc36285ed194b2d64651c84310d521fe563887f16b132861df8370940f06fc5034c9f878e03aa5e8c5dd17a1327619b8314993716c4376874a993305e4074427d8bbe178413e409f813e0ba25cdc7211735325e007801100693256047802499270ad41eb4acd865a2b32648c55b09bd2c3631981c51619323e03e807b0e1d29ce3598a72991b2fcc0e288e8991721142f74c898ade137a643c77b00792f5e1fc869317ad321634485ec986717546194c838aa6133a4fec50f13f9320631e873698730b5c61c4c7f8662064c1ed4c2b875a30aa5dcc6391771319e28e8c6698fb1a5463dc77f0f0931e62b284dc98ef1ddc41f4c758816138a0a6c191029a170a639c50909b931c62b284de98df149454f4c6d8912151a635c64b0c1131a61978acc98cf102c2704ba580fa2e925ffc32d17fd31963218a8498c70cf4589c52516252c0606f85171601318639c854098bf))) (q (q (ReplayFast.packedGroup 6 0x1c6a770c39f0a813b7e76f8ee1120e140c4c04ee189fe14044864edf932625f428289089dbb1ddc4254cf799ee254c395895a9db73b6c22e8e3a9db715141b0873e9db300346124ed7893219f25cfc05908ca2e7a6eccd391bb13b560bf817906f13a1e0078e8699bb0b3c66e4ed399822ca42a34ed18a323ada767c6e30e953b3639182d105a600e2765c72105f13b262ea86210c5218ec1074ec790aa1e7a3f7c1d705f90ee63f783b89d8b02f466b4dcf9b9e0f6a761c5d50c76188a0b4c11902d139962108e649d830aa41074ebf873e112a75dc5b31d753af658d8a450b6616c46dd4ebb8b622f7271ec5d51c793ae616c82d71a093ade2ea86391bd93ad616b820b15860c5406d834c9d672c343448ca49d6305f416a837916ea0a041334e938b6616c4757820d1d261c8416b8e990c513a4e106831d1d2613c45d04eaf85b200341068de49d5b0b5c03447998fb21e62755c54d17953aa604e82e9150603d26ebc5091bad3a9e100831c9d4b0f141e380109d47138443c80249d43080418d49ff8c8e27fa74dc3391d353a7e3238e2c9d2b06cc5b84bab9d0616cc74a44238022108c5d54e9d878e038418e4e2d8dda38b274dc3c701b60c6a74cc42700713a5e0738e609d2b3a0c2d8800c9d2733c418e8de51cc239ac747803499e30f1c678461588522d2c1dd83bd0c293a466d2862493e317544f84e8f884e18a2746ca451d1703947354e899636142425288c4999333242684e87801a004414d4e858966060c156800e9d07039427d4e819cd618a273fc6e70dca36ea73ec6db0dba36ea30fc5b301ce187c27d4e7b81522e9273cc2cd06662d6a00cc011001a003c00c4e77859a0ccc38e46159c52367c30a84fa9ceb08345fb84fa9ce70e045d24e7182c2030a737cdbb078a36943a54e6d8dd21d2a6dac2cd066636d2735c5e10bbe00d2734cb3d1ccf030c02981e09ccb191c3134e63841a0f1418a4e618dda1bbc6dd4bab975613ea72fc3bf0e9539760d681a70475396e340867d036609920a5c6d502951c7610283188e3701cc0388059026e11ac38d82c90d6e0a4238dc71d0e360a4272cc5430a8204ac23280589caf0f5c53f82e69cab0cf419d80429ca7142c2794b7387262dca728c6550a3a0cec39b4e4f933a3936397896084d30a041344e4b878a3782724cad31749391e0e7860a9c8b0aec63f4e43839a0bd2720c0430891097e12f800e9c7f0ddc0bd81369c7b18e45584e3b8e7e38e61ca8e378726016271ac39514e5336622a878284eb09d466c4e33826e01640bd83931c63095c1b84d2b816235ea03fc07f1a5534ce03f8d329a7701fc69d4d3180fe34c269bc07f1a6d001e03f8006992f01fc64b4a7380fe29ca5fbc07f17ed1ae603f86b8973f01fc5cf400f80fe003a006c07f0019004603f8010975701fc5d54b4380fe2d0a5a4c07f16912d2e03f8b4a8d3b01fc34e46b180fe1ac2506c07f14190af603f82bc945701fc515404380fe010a516c07f1459016603f8058940b01fc5024d0186ee0dc40bd8d009c5f18fc36d8e2d883e189a715c72713d138a603f8bdd001a004400780390c4d2bd619c8af49c4f01fc2b3856300b1389605e8e2382ba137a710c339033d387e196809e9c3b17842ef87ce9c3717642ed87ce9c330a3417d4c2580fe00446124b3180fe16b42d78b309c2b01fc70a85b30b62003270bcbed0ed9385603f85b30b62003c5d587ce9c2701fc5a486bc90cf01fc0ed8ca90c16125c4334d3980fe34e2708c1630741383e147828d05f9383603f86430896111c29280429c1701fc502867e9c1313cc27d851501d1381e03f8059141a11842a04da980fe0c643128da90c4538162568e038a921f8c2a08e0182ae36f26ffc4f51bfb023c0744dfb87820dc4153874a96eb060c5ba4df98e4218944608df78556083a2b8c51909bd15b603f856d0ae201626fac2d9002628f419b808f10e937ce341867d054e09926f8c67d0d02179415282649bdf058417b4ded80fe102c60d86070c1621e424c828d00b137ae25483e908dd37a600b846904cd379e32286229487191c5214de581ca0c726f1c01501d53786377874a9b7b05e46de408182b202026efc1831bb5377631c86229bb705ec2a14dd982560dda6ebc41d09e505b60208526804714d4297816d0045375607180689ba705fc04d423380fe08cc0214dd1825e2b0c0344dcf83162e926e6c51109e5372e10686229b93122c2384dc789fe160c2df4dc592de071448f4dc382fe0f226e0c5490a82055c09a4dbf80a615fa6dec095026936ee03f800d192d36e624385490a82055c248857e890f128424380849b6f0e7c2a4854102ae12542bf47698a0a1da26dac201062933be055832d19dd36ce0cb819902b201040864db182be0e8a6d7c33b06f206ac1084dad80fe003c008800d0fa136ae226844f091e103a6d4c17f1459369e0e28bcc9b4b0aac5ee4d4781ce13d25eec07f17b9329e03f85b31756003c00688db006e00d418e4c2d8d12329a451c4c91859116e2f1845a8de70b6445146f180fe054c02c457b8de201cc37945778aee01542bd405186560142504c01f1411281e00f8a06985b1414616445b88b6351a475c89511d51fc619587f097db0cac5f64bd78c662f5a3ffc62f0ffd2e762598b9c9a4b1b746924ba18bc22e8269ec5e51a79) (ReplayFast.packedGroup 6 0x6cc0d480eb052228f41ce4f6185ae0b640364f5f9e1e2ca40068f1786be1522787c07102f62ca42a443cb84d20d842b285670ab601cc0378b290a9204d457f86430c7e1d921b0c269092a0e7c218842b1aaa0054220835f06c20f2c2a44ee580e60f3a1e5c74903060f3c0c1855f00e616e41e58723061e13da6edc8490eea133c4c54d098e4a24a477289c086c30fc4134839f08560d844f286510caa3c5a1b0c01506be1d242a4435f82ae05ec09a42699a12376c1b085f704d230c41c9839506be0164244868284d334241b085f71e06376c1348f0f03063d6420087d09e1f376c68482691abe3c1650b87d098db34e417d43619bb63c1439f8393072a0d8463680589e0b3c146ef8ddb1e1e3d7c7ac82691ec53d7e7828ddb1a1209a415682a507763c0c4478f5f1ec21c84099846506ee110426f80b500b20e4c77a4f0f9bbe376c68482691abe285c2a1806b00da0d8439f8dac9e0b376c6848269073e3c146a985411ebe3d8425980111e1e1f427b0c68106da151a7afc2ad13ea01aa6edcd091ebe17dc7818ddb03063d926edcd091ebe17dc78182691abe192c6ed87cf17032e040064f5f9a1209a47af8ddf1ec23b9c7b2c749079d3d8e1ff87d09dcf3b9c2a14f6184d234247af8ddf055a3c0c4fa85dd00d6110421884df1e02023c2a18a410e9230827afc39f1e0a3b847a68541173a12cc6aa80571be13d361cf888d0a8d3b861568bad1be134266848ee11e9a1cfc7aec393072a102402c4f5b942e3d142a04f59801a12ac6a94f579aa61f3a582c2d316093d5627d84f30a2e32627a9cf1113cd3d4637b8d9e928b25144a64f478b5a36b2770cf471a1217dc77083cb079e01cc5948f4d0e7e151c0aa8c4d02693d3e1ac89769e9b342432589e49e97252c5ff89169e930b346ad83189dc31d247704f4780e22ca47824f3b86fa0d62184c10b06120442798c9e91e471c944e94f0980e60f22770cd090bee09a439185430a8202647a24d099dc23c241348ed302663d142a083610e7e0dac6ef8d091e623c8c1e84f3187823cc2684c3bb077e3cec4f2872307ce342455d4f4596520f940364f43888231c27a0c977137624541ac8c3518553cfe16682f89b8b371449b4f3d8a8a3c0426f4f3b8b3636b279cc5a7002200345cc4f37812a03aa784cee11da605ec773cf011dcd3b86784839f1e1e3b82799c54702663cbe5cc8aba9dc33cbc784839f1e0a09a47998ee107a1053e322814e9dc33ccc4f28ee1073e3c1479b80110b4e366a79bc6430bce2c7a79ac36b0e453cce1cf8f051e6328046d64f2f9e120e7c134854702660dac791cf2300d53cae19089609e470f9c3914f09873e3c1479183cf073e3c145008f09111b0044006888d081d3c8e1cf85471e4601bc795864315fe3cb6683873e9e5701bc1cf85471e4615043a4844100e610c47958f2507e23c363238f0c9e4f3c9c4f34f2b8eb616e427b8dbd02aa1cfa792c9d10e4a279a791cf231e493c060488f009d0313dc04a8e809e4b0e7c2a08f2513ca190c3b08f298b323082793c72713393c961e289e50c863bd2791c65113c93c5678a89c89e4313dc2dc4c5780aa015c1d0426998ae09a46ef800f07820b6c1dd8a211e3f2e4c78ec9650e5a275262bc2691bbe315c0074f139e262722788c72912c1315e62b85e51e05315e0378c5700263b4c7808ee698af09a462b8f110bb6180c78c8f1d001e04c40c185451652098c33f86390c921be278ec2db05523c6e12e81b49e330f041e1800e9e23315c13483f1073e34f42a08183001e0f0478886550ca23c3c78bc9e91392276c4988c2d13c13c562f68f1393b61a244f04f1193ca3c3e39f83610a8d3c364f389df138e24bc61689d89e171c944e04ee5939e30b44e64c57802e004c77285f7081e0e7c02a8c570a813b961348f0b0c963b945948f03001e060c7818ddb001d3c0e15682a50cfd3b967818ee50a8d3c2e00b840f073e01547814f098e921512783c7771c893c0e7818f05830605ec2a24f03802604d42a3471b878e0f1400742698e3609a422080710026330426f8f0182a604d277fc5db05ae1c8a773c44109bd3b6e31481ad0e4509a638d807300e23b9c2ed86031db611742358c6b088211141e782691dfb1d444f24efb925225c45df894284d3004c1d289e50e7e001c1e482d704d206d41898307018a3bec4c540c5821a043c0ac80c49df725dc4dd891517fe2522623c9b512e2250c62389109df33bb44ce4edb8e3601c40398edb079d3b960aa8ee49def110421884f29db73b9c30185db0e3601c40098edb026a055439f8c6b13c93bb639589d09dcf1c6c0398071002e004c207839f00aa04d41e78edb8b5a151238dc71b0ca23b9a610ceed16a62682575cc2113b11c6e16d8edb0e3633041b0812b06da19542038aeb00b1390e1a08e429ddf0d0417a4aeb95d63bba77ac9d31de71cb44b14ef193d2267c2c589bc9ddf01cc775c2c905211c6e76d864b0e35084e10981b48e373b6c38d8017081e0e7c24784310c863bbc7754b538e4a2d4a777c59b0a8e0d8439f87609ddb1cac5a94eeb9a7a15ec25a4ee9933a162c4dd4ee79dce330276dc71b1db6166c3b14edb9db62792773c3611dcb1cfc4f24ee38716279238dc5ad1db6279432585ad1db6279416d801319820db41b0812b0a821c8c22e81a90caa)) (q (ReplayFast.packedGroup 6 0x11ac676425f84be10fa4ebc46b19d52236166833305e910fe33f8da51dc21be20d8c1710bee09a44f2873f0e9e06c421f871302aa2c5439147138a86151c2d68b28836305c44f2873f0bee280c38985af0b521d143918fad0cfe06c403582d91c9d1c4e501817113ca1cfc2fb85430a82055424480591f7e275c3918ead1dee393a2e8c9d10e5a25822e6c90717862482280c99d1316140448a443f8b5e01bc038874b0c721bd2140cd9f174222020b8c9e51e1e1c4c0b88441087e0a043b1859f195a150a140c9e51e1e05c461e844100e22ca421882691f7608ae7bf8ef882e32794787822b02e20a0477385991e4d0a062e6822b13ca3c3c3898269081e0e7c7db80550a82151c32b8b150b361664132cc971c9d08ae2e689e51e1e1c4c13485d10cae110421882650e7e101c6388ee7000e3c040af8763073633042d4874505023eb470587210c2e08ac7274617811e00d2132cf0f081e0e7c02a85410a8e2c5413285ad0b523d343758f9f1c9d17462e689e51e1e09a45be8fb71dce11042188fb91f7616e22e6c9e51e1e09a47ca86170b362ca42a38fa50b9a103c2e880551ec117362e68f9a8ba3103c02a8057088211143238b15026a36f4009873f1f2e17441cd810b069621d230bc9e51e1e3e5430b84411f36103c1cf80551ec2151a30bc6170e261d8a30bc9e51e1e3e5438982690b5a2ca42a38fa51e8610c4207888d00aa015c32386ef162a06545d0826b055e185c3914b8f8b3e3ed22cec67d054e1a0a0b8c36d0b3a15042a18441087e0e7c2e981711dcd0996215840f073e015402b8547187a36f45c7801309ee2db42dc868100e609925d6c6eb17593e8e2a0846b09be3b9c7d1806f0df13efe37582550cfd3ef609780689d5b0b647564fbb9d9e17745be85af0e8a368c33f82a31b3d3ee62ee8b7d09e629142d58dbb1cfe19fc3148255114d3ede2ee8b7d0856103c1cf80570d0630f412f8df29f6b15142e981710269325e64b8201062a0c7419c8f369f671d2c57f85409f63075c17a4e5b9e5625221b0c3611da63e6426f4aff895a2ca2389caff086211044f28f0f0e9e1cfc389875b1cb6101c638800702be0e6c5f38faf1e4d3c861d9894e9cb73c3c207839f00aa015c2a08547187a396c5c7809500e63c82774cee913cd3ebe27b808f17313eb62f2825f0cfd3eae2f282590d051d7e61e84651f42150c2cf875e9f4304940978fa100b13ea639488da9f4f13dc39180e50bca00d27d2c5411f32151a7d1c5431dce1bc40488fa197ce01a27cfc39f1e9a1a042a382a31b7a0c727cec72713312bfe4f28f0f1f2a11047cd840f073e151c02a8b8f0c7e2bfa7cdced318e23e660be8f009f2f1c8c30b831c9f2b15041b0839e9f27083418e4c97801a325c5ee831c9f23169c2d584f70de636ec61c8b989f1f26ec48a850513153e26394896292e70eb44b94f87838a252a79ac74f13c93c3e2b2842a942316b42d78dac93af003409a436d8ab610aa1b0c5411dce0c260388b2884d30c241b68a1107ca0f9c1b08f0f04d218dc58f8f351e3d1b4636886cb0d8a2732368c9cf0da2275a134c30914220d8478783e707ca0db413484950caa190c00b8f351f0e3cc458f839307a20a7c4fa87229f0f01640958163096a3c7a79acf8f1e6930661de83bb1b592a6654c806c94230db450885f70c0631aa508c269092a0db422083090862103c2b2864314220efc77a4a119dea0eec7c38c2093eb0b3c7c4436d942210041b6429f854a0a7c14844b587760b5460c436d861228441b082691ebe12d21b0c3e707ca1a0c78189f506da15240c18360896b09a422084b514220f8c2a583f10c5627942af8f471efe376e4f58c859bb6271c4ec8c8513bd3e3e1e085ad00213cd679a8548896b28441f383e5061209a44f28a0d096a1b7e12d8682896b0c2421f8a1107ce0f8c1f28f0f096a1b7c58f83d08dbf0eec7a944b587820f0c00885ad0dbe12d27c6c3d11e1f060c7874f8b8e460b7416d8b989f130b6c0f14f87877a13cc2d38f85801e3ce27c1c99f1f031cbc4b14a1184d23d7c5084f7f8b5213ca636c2cf18d92846134842b0c9228447b24f7d84ae1f427bdcf0304b619fc341846b0df13de60bf8dba942309a421586490c9e180c2fb8a1106113dde12b87ce94230f0416489e5141a0e4c50882909eeb16a477b4f738a7219f425986f89ee31c8c5a882d300d13c5e00a846d1e2d3dbe499894d18d224625cec9bf131e25343b489188ac3158402c4309973a09a418486030bee31ac32487491ec93db616882d317313dae0b0816305f53da61998f3e973b0c2430185f7088210c431c8b9c9ecb27947a3c55f0ec53b860da806a973b31ac2798ef896f70cd479f436189660042184c30904d20d8429c8ee103062dec1e7856503063d1a5bdc4950856355400b8b9d00210d8613483610ab615945bd87610ca23d7a5bdc26906120d8421f84310aca2dec7af86430aca3bd25bdc3c7078a2dec3748dac96f72dec6d64361873e10ac00a8f1686130c2413483610aca156c7b28f678ca21d827b2c26906c23d7e2b289e486131d2418443cb8e5a274a184c269061200541f28f1686130d8478782691c4e159426b84db0ace156c222843109e60f2c7af89e50ca2195432183089ec32bfc09a43098792065c16483091ec21c8c2f38af3035e) (ReplayFast.packedGroup 6 0x1d7e46885af0b5a10fc3aa8653042614e424a854b07e218ac508857f00a605840b1875f1aaa103c32a80110b3a272478985ed10921dd459388b10686263476f84ce942323441098e2704d214ec5088a2387fe3eda508ccaf072a0b747b148d1887e190c610475f8c9610fa329c651087f10fc3af85a90ca623441f884011e1a3c924ebc2a7054618a23afc21313ca157c33c89eb11a210fc2a583f10c561d7c64248d19e6a18fc792475f8802194a38ac393144510fe32983e7042614e44eb859d087e00442d788d10ec519e67af82128ca7084c1348171092a194c2078fc305ba3df2329c53b1c4e0e547e78cae872b0b6c12b83788427084c00a83e507ce0e5439f8547187a1c8c1b28d068a7f12cc37b443f8b36167c008439584260f9421f83e704be0e5432a840107e218ac3218f14887f19441ca43fd85aa3bd21cac21307ca00541ca89e50a8e30f4796439584260ff410983e50a8e04ac4f28e370e7d0d8e69c837086c30ecc4b042658e52257212fcc3d17421674008421384ca05c41b0826904be0e541b18a170a82150c7ad8fdd144a2ca41b38a2107260a2c039853f073e110432a84df0426344c0d7843e8a7f17dc326821286c70e5412f826502e209a45ea8d530a8e0d941b1874d0e621ccc3ac87231e5e28840d783151e3d0d8e0b8839504be2f542a383650256354c1b0826906c628847e18723035e14fc5c1840e8a7f110426f8d13087f3b8477a4213963e084a1cac25f02e209a439f83951eb63f7416d8e30872b0d8c16d837103661c8a1b1cbd5087d097e132817104d214fc1b18a170a82150c72c8fd7144a04c4145825f1f821d2a12fc65108d605c43e885e51e36097a1b1c53f04ca05c4134875f06c60e541c980590e9a1cc43ac84891e650d8e13481710ebe19e429f865304d205c43af843f04d205c43af826509561b8432183630e4519e632882648a7f05c41348a9b0e7e14fc78246538ca61f4229fc26902e22a6c21f853f06e60b743e8443f9aa61f42132c71504d205c4132843f0cf21d7e69e853f06d919e633c8f570dc31c8429f8b168cf31b842448e3914221b8429f8fcf06f2098433c87cf0ebe3d6238ac26502e209a438a8a9b85b62d8a38ac43f02e209a438a436385ba0d8c0358d689423194c3e747159eae14fc7e783728dc3151c1b3868286db0b6c1b646538b5e0b740998ccf1eb110fe1328fcd02e209a450b85410a8639647eb846b04b61b843298a1104b604c450b8a2505161c5421f85e50fa11c560988d3518491b86370826502e2396412d8543026215042358fcd04d2195c7c48371153627d438a82909f13285c512828b0f9e179435c8ba3001d1b860b882651cb2096c50b82690dc228467be83708dc309940b8854108d6150c0988e5904b617dc33f8da50c06285c5128f890f9d0b060fd82ae84cb3f34792826502e23f4c7e6836104d23ecc3a7871302560b6c50886e104ba0dc41d182c1055e081c77a4fb384d23eca132c1710e2604c47e982db1fbe3f341348657088210c47bf8fdb0b5a09927edc2db1fb63f727efc1710bee362c7e94fdd8a82150c244812b00b13f6e12b8371072627927e9c1711eb62f547ab4fcd82e209a47e68b7d111e3f4c16d8263001e3f6609883789faf05c472c8fd587261cfa7e9cfcd02e217743e78fd185ba1c8a7e7c2dd0f9d3f360b88ed302663e8c3e74fc9895e12cc3144fa38bc2362a7cac2db1e37178478d8209001d3e2612b81b49f0f0b6c5b34f7d85b61f3a5b6cf8712612d9e035806d00d23d421b6c26306f10d860b88269059e0d841b6849509b6389c69c8b6718d90db6220836109be02dc05f826902e20e2c16784071a7201647be837086c305c41348361092a10ac69c864b161204cc1b6436182e209a41b08d5307160fc43158f8916da194432a86430fa234f478acf131e293e46098859f0a893e263258b6c9e373c6c0074f779a7a01b4771c67d0b3a1be25b6cee302e10db630182cf081234e4636837116123ddc3784361859e12241cf8d390c060dc45848c6d02661bc412d82571e8905c613481711f6e3d341b68f0f0e7e1cc439987570eb23e245a38431081e31c41b086550c863e940af8fa30956016478f8f9116da16e45f38ead030235027c4c36d1e9a3c3c0b8873f0732001c24481b10e6619543918fa51f2a3b2a1b6c1710ca20db25b4c07316d13ca67d284de86db3edc1b6876099233e244f4436d82e2190c0b886511e9a05c47e4851b19220db47e38fb71e9a05c47e484070a360db47948fa29f97185c6a04fc982e23d34321840f00aa0e7c2158fb704d23c7c39981b1062e36f42a34fc79f4a3b4c5948fc580e23c02585c59d17422c2a7e1c5f70e453ede0b88fc30c863eda7e1c74d02e13f0633a87229f7727044948baf12853ee60d387229f6f11042188f7f1f6b274c7cfc72b133d3e5e16683371e7e1c8c7cac1a910e93dd629c874b15fe1bac33c8eea9ec30e9c4ad4b27931a26f44e48931133e252c0e284ff164d3c564e989e11262276c78a82bb0d86210c43587089e9b192c0b84f4385f60bd41a180c28363151c61e8b1482e305c40d889e50c923d1c0b886391eea3be20d8c17103623d0a75cceb90e453d0e31c8f249dc30c5407e831c99db2f746dd831a99d7025401a4bfd97fa25ea656c3ad12e1325e05d84de9743)))) (q (q (q (ReplayFast.packedGroup 6 0x3c947f689f501ba1d442b280e7122a26ec4c58961074e2ffa084cf251fc204244f2835f1e123be2570c39703ae22342e84a57874a1d2a1afcf25021227942b4856b06be295c77c8fdb15c10d7e3158fe113be04244f2856b138e276434489d11e4a400c1af8ef916be27d458c830f0e450d7e50686c315e6179c3a5835f036606a439c873d0a920a4422982b117223e863848be790aa21a2084cf250212280c2e88a57a00a401c76c410993ca28343548f2502123fcc7df8ed9200a1742084c9e5141a1aa45f3856b1e4a3e844c58fe10cae178c3a587cf074a17443a889bb12ee295c802900712923b640cb8bff08d624542a4833901ae3c04084501b8d6a074c3064d07941a1ce40ee860c8c0315042a18d0720120b343005015895a11c2300c73f14e6180480a4a7789c617fc5398a770e7d4066539873f0c1a0a2c1cd501780aa11c280ac15305f5404e4db8193122540460ed8f68a01f3c945af8fdb2022150c2a089f5201e2c6480450119e4a3f6c5af85690ad627d46de8549201e2c64570500f96be401c072830f0c92287c01a500d8aca3f8a805ce0515c140264fa8dbd012a0154704841908e13c262a189f51fb636f46838b4f0e7d2c660388f0895c327d45708515163203a2803c3c50e953f6e7ed8b5ea00b0f1c3a5500380e2005423381350a91400661885431fff0a2c0aa80589def3bdc26e4fab9ee219d47d5482d882220b252bcffd0e96280c1e283c7150236ec52b4ffd941a1cf47fdc1d711193e862b285431dce357c2a0812508ca28147d04ff9896212b41f7806c9fef01c403786f49f5715247d58fbc96ff1ba45bf4e05896238127fac0951632152424585429c83149c7204bdb83b22f6a7f9c46b10493fc6235887c9fdf05d40bf810e9fdb150c0bc89f49daf119476b4feb8dea1d2a570c9f51efe36f420c8ae09dcf3b9c7f14fe9893215027f3c3c31e3601a21d0c15507413f9624585489fc7150c78084e29e2b11ac78a4fe19e6a3c927efc6c11cbd07b629d81ec9fb716a40bf89f49faf0f0435c806a84bf178c236825e963b04cc58e8b628bff014c2ff4fd381b200d27e7c0bb1af53f3670f8559140d3f2e5278bca9f8717bc50385ec9f6f137c7db84dc9f8330dc26f4fb7986e3b4a683c54313ea02546834fb384b62d8a7c4c13300d93df60fe82368ce704ac339880e9eeb0b345e38d87033e169c2d58a809e2b209478a4e0f9c1e389a7b6cdd91c4d06d613181b49ecb05640ad82f696c32d847b64f638a3e35227acc2db06ed0a9615283729eaf094c1b84f4d8026030a7a3caf31fa13cde50685390a760e4c12d86df0e420dda6ecc38d03ae0b3c17a4dd380da11c212cc1cb04b20a423c9c2dd0f26374c006480f859e376402c44bd901e12f2799c13305ba1e4c53a83791e5b16ac130800c8d73179416d86b89e370b743c944bd93ee12f40c585c49e2b389c72c48d18bc611b44684f0d807a088a262c07900f60f6a24dc4c509353c16003873e901b203425e482d8bc620b2781ca0d1cb12f8e3b6800917c627da6bec27f1af93bde271851f186d3bae072841900713b8605b84e29c6f38dc0ee8a0d186138de14586a10bae075400384651be538c6394895e9bb7147c4f74dbf81ae00d26b4c4fd13d627bc44d4d59859a183417c85d90bb63f2a6aac0b905f927d627d843709e917fe05f89f4845717fc1154a3994720ba21b0c36113cd34d671385429a1311c46a94ce582560e8a65ecf59142d194e3298a00990b0dac2338548984b202433f4ba1877a0eec0074b6f85b60de41578131001d2d8e16e8d58964f0e2c0ee8a0c962f11b41f7867d09623b8a511cd3d04c606d4235867f05561be24face2709c5234620c83ee8fcb150c2a0812b08c201623c9c133142e32bc1b985491c4e15840b1848b0afd105e20b806c8ebf0b543f246799e062dba2b0c55d0ac10dbe741836e83db32bc71341b9837207b43c9465388ce01b2324c4670021180e02b8dbe86df084c27d436596120ddc152826684d30a2c1d142138bb2176c01a41718456190c11581710426152c13483f10c560dbc7678ce513ca157c2b283651dee376a2fbc011026215221b7c22b0426279431f8f4686cb18e4115c36504561d340b88ef7184108ae220843104563c921b2c36506de05c44f28f310eaa36da1b7c36f08023d3226bc3ad17f90dbe325836f0c92180c2fb821304d2279450683930c9e135c7ba86de89af09a410989e5141a05c4207853d06de1004324817104d215240998fc305b61d2c036806b0de90dbe325836e87fb34e41678f4286df19247b2821286cb1d7c511867902e2084c32984311ca61d7c134873319ca156c2b28e2709b6159c26b844507fe19541fe81330262065c0888f3706ca0c5c77a436593ea0b6c1b2836f00d63baa1fec3fd195d1d7e33c81710862394c61046538c9619e21b1cc6d059e09fc1b1443f807200d427c440f8a920e5465782dd1e8905c621f82130a7614e42c084950a9609a41f886530ebe16642d485a70b5605c422084450862192c32a864309ee35542078dbb1dc6005400b88d11e6215ac3918cbd162e0b3478f4b1785be2c046848b9c91a3234438a8a0c91a318ac78a41718ebe16a42cc82130a7609a426b8e2707fe05c4657839505ba3cba3afc43f11a21d343af4a119242261c4c18eb31271) (ReplayFast.packedGroup 6 0x17ee3ac894a842b076c69b8214848317ec3914215848208f414e82149fdb2d440f04fe18caa0cec39b874919da1494100831b062a0b640754fdb9f863be2750c3391d4105964e586a113b904a609481649faf1d644bc4fcf959a24627e1cfc318423f1e3a689d29f8730843958faa9f7f1d344bc4fbd8a4a010432a8ba90b7206040bb8abe9f571d344cf4f9b8e9a26327c8c75712f13e1e60a8fc29eeb124c0424f3f974a171a79cc3ab1e753c5e056855909a13c0605684d09cdf1a540e385ee9c67039c7374d07802638ca2fac0130be929de6838a769dd70b747754ee78aca3b9a77dc5ab1e713a4e1e28e929d63060c75845f98df617e274ec2d91d39379616c8de498170cb46054be3898a2f8a339c67300b11e4e0998792971f3e445c74be9865a2fa25a1c52516851c1e01987069c6738cc09d4ef785a228821d0c4ff074117d616c85f49de3159477b4eeb8e423e1a1b2c2cf06c93b9e7cd8c789d271bbc7494edb8bc23b6a758c06f1d61329e2d88ca69a33156468c4cab859e32aa1b1c05706c53a9626d8fc69d1310747444cef8a0a33ba6fcc0171bf1371e2a68dc69c0716a470145678ace3f3a721c3351ee9384e3758fd68bf318442fc4de99e2e357a6eec2d11c852b962f08ae49a9b17546ee4d0d8932384a5fbc20d17ed135e1a784d698d7176c80d4c0780e637a25a9c74116a5260e1f28d0c80ff0a3c03f482d80f201ec1ee443f8d42301a1d0c0ad0ab22062182c58d04b3062c2e142338d9a27da118c1090742260c41687591dce08c4724851309ea1cdc0e78d33090e0e7c228423182120e844c1882d1dce1d6428984f509e61cdc0e78419090e0c141cf8beb1caa03fc1a38c99046608c42a18a0d0e7a1ce412c8291087e19ec6a643058bae1a846358723012e0c140d382de9c93175c3508e370c1123463978964905b20b44688ee7182e3c7a468c8d11d4a3b9c2a18e49181202541098723060a131a5bbc73b16ee001a752c8d11d4a3b9c2a185411c02392419b82cd1f2e3cfc39181cd07da179a752c8d10742260c77385430a823a940298dbd18113b9e4168c209d4b397439f81550735397624686ba9ae330846b88f1e9c23144c27a8eeb09e523461d08569105a384461084f511a213ca708c513184137be48c8bff1299260e3ab83a0905b1d341d043cb930624ea1d0c82d1bde3ed41d08109079634cc39a84f509e638446dc81cf17d62d8420e8795165138466f783cb066e1d4c78f43cb9bde3a944c683cb129537be7da84c7074134de0ea8d369abb12543034d038b3a340c3414c6f868631ba62bcba50b91225e58c874a90a3176430343a1874220b63aa8f3087433a944e9898d07420f2c4a583371de50f2e4f089bd12f20f2c48b833d1de90f2e1be831f03262ffc05583a705d2258c3eb833b0fea357449843a19e623a94084873709fa149448b882d07960e844b1482d92f2252c1be89c913a6278431689bd131a04245ff80ab03260cb41d283a705d21d2c4b187db0fba1f5c36088510f4a1fd467780f907ba032401d82b105760c5c18d89310e42397416c81e9040236dc7fc88970c2620b437a43a1859a0e8462b85490c06122c7088def0afd3a963a98f309c93144c64c84f498af380417b82f918ae3ffa1d0c2cd0a861c8c7008ecb05ee3e5c0eb83a09c0302440a980c29be70d1439b4a1d943a0bda6c7c94b133e3bc4665891695c3162c665498392d225f44c98bff121104260848ae10e9a260a6accefb14fe3eea4ccc9951276248c759899893eb0cdc6c145cd8eee17322fac0e51a8108ae11585f4930727d478f490f92de25044e589831366243c651c3ad17fd27d60848ae1184227d428980e5039e13cc1f484a900720b5c39185e508e201542b48dbd0a8531a64ee8c398d122d6465185ee97c3144c2794bdb8e52255a5bfce4916452b8657089d28beb193419b85f511f92cce15d8e5695c33bd47988f9f021227d428980e501ce13cc20e84191b7610fc39983c51871234620e841908e2073a365c9e10d9627a2451c4990d7d1ed62ed8b328e0f00e40368cfc8bf31b4436189dc8beb17e42fa8d588ab70b34391900307da3a940e787c48a37156c28d84dc8c030b446c743d38c2e21d21afc33716a20b347cb87231a82178c30b427188ba1502084c10913c9073e2a08e010a910426084864f02123c947f081cf0ea226ec11589d112ee277c49782711fee40344c58ef91c0a27d47fa8e1b06be2524683860086bf0aec1be872d12c2037c48a880b14fe31a2138c109039e403c77c41cf821208ac4e88f250bae27943508b7f0c1a38dc0e788090e5a282c33f89610dd63b647568722839f175c350860d17b6073c5068df308ca4002084cf251fc20d7c31589df12ee195c4f287511376271c4ec868902123fdc36089d1118e227445185430a823b9c0898f0108a612b44c58b910dea216442f8857052621143ec87b510d617bc3848707036e09c41e989491ed2402477c43d39e760eac1e98be11749228e7f0865713ca28345708fe106be27942b585691e4a1d440848ff71292228c8058ef8914727942b2898b0a9626ec4518ef913ea032406f89151f961e84677435f93ca042479286eb0dd23b641af8b511e12283439c8fab02e2234477c4f099abe3ef42a1435f82123c9437586e91db227944a48ef912ee)) (q (ReplayFast.packedGroup 6 0x167420e84190bea15ec7a3803905b61c8c0d981af1daa36ec14383bb01d22a34813428785b62dbc1b88379050e33922facc191e3d16762cc8dcd0a222c5c2fa84191c2216744778038a063274c4e489e1129632944984b21908e2c820cac1951391409e4e489e90da20652805c5d90bb601aa7faca9500d53ea6593828e952b0b7454a4f858c162f1440482db06e13dfe18e8cf906f1079614681e49edf01bc03982a71b4a0de41b8823b025609a279bc72f133d3cb650b825d04a61f940354f239df6181c24680589e17158472c4c1985aa233462087d102663c6c2a4846b18313bee305828d0c0d23be16e8794918722f40988f1b06da01a245ec06f00e2401244ccfdb018a16a411885131efe13d420e84190e9a1d4c6dc88991b760f045af8f1b1b4a399c16d8b171b6e3bd42898e43151e3624021873317d522660388a1b0786402c7fb47839132230c47787829127224c45e88e90f051af624c86bc9ccf00e401a84fa9c87037c19e8cb5033d37be1618201047d3726390831c9a7b1d5c6484bdd88022f1258bc5db1b150a9615283768beb13d427980d90832084c6c58b9885370b3c391829b066e17d46c181a917ba17647cb8d7d1c022c5a062cd3d018a36563ab89e89a7b03143ab8f2294e32e640748a7098830b6c62049f5922e33bc4a5459d89e613d42ce841d13e92a0e0c98916891f113c226848f010903160628f1e930325ec5fe898f1bde26fa115c96d1302243449f837d1599031e1a28aa2818b031c7ed8d3d0a26031454182cd066e360c11587230bea3e5c0d48e6695072a0c4bd898f137e278c4998919129a0aec1be8d951edd356639283ad1ab1031628980df067a2a8c5a280c484570cdc1158736818b390c06f833d0bea031269ecfdb18d3144c5474c178e4a26d2541cba70e4a2a0c4da4ba78e4a2612541ccad1222250c5ff89709447099c1ba49f599321b2e2a48dc90a85097e2828c0a818f031c3b0419593b6252c4f08eb31261031e12f8fdb018e3d1c2898f1f0d96031c12f857b1fb60b5458f8a8f032a288c1dd8ba709e22a0c4fa4a11942226224fac9d51396278c49989dd0bf218b47598c69129a06dc4fa4a839fb6288c0218b1f15061ccc58e4ba7974e06bc18e4b1d889a0f9c6d54a838776409c1518d451e161b4454187251286273c759892895071c944e64195963e0b5427983eb173206bc0d9841d17422dbc1b882870329288e2d385ab1f091b2e7ed86cb05363c7a451c9cf1252203e3448b588d972a347ed40c7818e144c7ed40c78d96176c2ec8721101e097c7ed8b990266288c2d385ab001a2c7406388a30bb2176c5cc81331446169c2d5800d0e42036404d84c70c9604145418d531652121c5f540c782660a6c07283bb01360dcc0af80c6963b2e2c19d8f1e9507283439e825316c529d65418cee944713cc27a8ff509521522451c347153d1b2e58f8f1e8d7f15ac5068a730cf30764304459d89e613d41f48c990a91097e7ed825f059e2d443ca8723119a19cc3e88f330266228c53a85ab18320034668826116c634e41c684650d7e1a0222dc28b03cd0a3e14783a284bf116c7ed8f3704be27244e9894b13c2324449886cb194a1a1c2ce85e30bca2c722cec2d51fb6167458e8263144634f433f81e708d61be41458678963b144c3e88e111df60eec799429b85aa305c06f833d033e169c5d08d4084bf097c390829b026640c453a83771e5a2c7214dc5e50bc61c845cc8037053601b401a806b00d21cd418c8fa89e6f1d847ed8f3704be1c842f185e50a262e64099903116c62c741b982610b560f42818c73d1c7211946a9425f8e46144c12f4f3785aa2c7c19d88cd0bca2f74379813301ca0ef453a8cb595020c625eec035006e0c62546c3450a2e2a3212fc2db05ba2e64236825f140a1ce465a425f84be3cdc032445b8ec2116c2eb86a11c722f7439f502f964a1b7a7c6c9331b4e24627bbc1db1ddd3dce3a68ef49dc706bc3914d658d86276a58bc2f306ed2c2e78589ca914704cc58e88a30a9128a66be81e105162d8a339c2cf072219cc7d98b73006e01ac03480351ac9228e2328d388d7f1afc4518a288b3b11b45858b170b3a3dcc6db4673941a0e2c3538672964f015459343fd8c12182c24b83fd164f014c35e4a198bae2c7a22dc5d70d4611942ce8ee316163dcc22d854902663dda407c2cf07221d34816902f101e1ce42b4856b141a2c9c7a18d3b02662d8c3998a7904a63e34307480f87220e2c53986b30d6a04ac4078a791956097450c83d0a05f40b41c882cf066e08ac69b82f5164e29cc0958caaa05b175c3508b271ef718340b8860897bb283412d86df1ef62c9629e83748ebf2f740088dbb11b61d7c592502b995e099a814c3af056a0f6a813c2d5062940966c88962a04736444b250218ef61e0401e81c10445407e4dc87571379407638488e307b9063e0c785c2994b329455c501b95e63132605c8150f461f64605500f856a1c22806c3c32015384e70982dd0266333a805c13106da3f9e03785af200a3f9a804c5251be719546f9500588da17da709c6eb04c2384c2f1846d0d09400630188a29b630b745ba8caf1b62026a6d7c2d5062e36bc18e4aa58ca22a923c9c06f0262150c2a4848b170a180c2bf837702c21e4c8008471002e099a800c46d04c601a27ffc523153d) (ReplayFast.packedGroup 6 0x15760c081831b6112662d5846d187a152c4c68fbd1b1e26f220bc2ef01da01941188f0f082e01bc5b4822f053a2a5474c4417846203b40328f510262060c20d8eeb07fb40ac1bc438f8dce09843428a9508da00e2177cb1f00ca16645aa422f85460a9c31140ed80ca08c40398fc9095e12cc31086450e462c7c6bf4065846203b42ee80650eb217842ef822f00ce1f42117c0650eb208c41178d9a81db01943ae80ec854326644cd40ed913203b2143c987131108be2148dcc81db08c40768065045e1d6414386370d6e05c420b88ee850f01943ac823101da01cc5a68b250a9204cc3528287163e083a143c2051f0509a64f1893316b2272a117c46b0dca3fcc2b0854081db03b43ae806482b7096c34f867e81db08c4321849905b603b4118815b045e3e5403781310dee0ddc0d58622845f0b6c0d181a50c460a6c1b8415b8462019424c80ed1e1e148c39b80130eb2056c1178d39071e0bbc699855d09863e545c78b2908a108be1bd831f05b608bc22d8f9500de1bdc7ae83a5050d08be16d81ff1bce1bdc1508ba3053608bc7b7415b80ca148c00b80130eb208c41fe8fa90c12181c0e98269085a15840ad85d289330194076823100ce1264352ce991b99126639182d516a90dae4e189ca850f2784498894b13922db45994163885a174a076c8990462058c31b80650eb20a1c78580ed06d6285c7d9800d00fe223a1b5cce5110211b443e416380ca1d6411882871e1603b414e8f1b11862e24352846d00221b9c43e40ed917a3f440344065846201943ab80ed0bc217741d18133142e019c2a4860300e611740b140678266019c50b40ed8462019431e8a2f146a03b4038849881db08c4032863d145e0b6c3ab80ed06d60a7252fcb850a85296e02a8b82945f08c4032863d145e1b6c59286210a9210947c44a2f80ca1d5c07682310c7a0a740bf83bd02620dac2a482dd00d20fa452f8b54881f180c0b1c57f04ce058c5b1406580ca103c11885e10bbe01b40998549095212b424385d5142e10ac039807101da0f4432189fb8c4e0814706489985b61a765108230881f03b4207823100ca01cc03883d1041622622a2c69d0a891e4e25684a915c91a7616d8569141a38e42fbc25706ed103e07680651fa21c8c642806c80cf3f94033406580ca1d821b5cb0f0f250da63218230853b2dbc5408a2d0c4501961188643046201942ea85dd0bc2177c207856908563b52032c0ed04623e8c032429b855a1bda032cfd105361c8c58f836b0a8615242b5806516ce0fa47c282ad055218a2032c36900ca382c0348cd085372e243918a5b06d615ac2a4806507d23c3a076c231053618f43ab8f1b01da28bc5558fa3053903b614d87571e3608c431e83a301da01c403984998db62ac21d1c5df0bc21f42076c7571e3608c431e829d05b628d40078131195e0dcc1bc81a5035603b40b1854281db0e8c64e8499068603b40cd818489332a9459e429d8eae3c6c118863d0d3a2e2452d89fb07d217dc2a486dd0256188c2bf829d0932124438f4b89806e00e43124a5b8a82150c0988b6f07d200e234ecf1b11861b6434e88810256296a4fdc7570c0608c431e86250c421b746d2826702622c3c5c283749133190c5a6453d883e383220bc42513f5103e11885df0bc2177481386451c690a6e118829b082e2e242078f1b200236dc5178c1916fa362c3018b671d320fbc245857f1a22275c133440f8462105c5c4840f08522f82207c569081e17740338a2e881f28342b48e59163e1c8c03382db1dd6226474c840f0a7a3c3a5c4ca170a862264517c5df0bc2399a44cc723163e0b6c74c8f54882f08c460c84170e42177c2f0806d02663c6c50b8caf1419105e60c807300e20a6c1188643083e2ac4253902f11323c6c20b8017145e10ac70644179b6e105a44cd02f046230640398643169a22645c48b54a05f30641188643164a1502816c07300e219242a04e919d66272a461cf1b1186223c008800f00723a4260ccc190ec13c3e312862105561bda748ce91050133963738dac98330a6c1188ce51832177c2f085dd204e15a4787808500ce00e47065027846217742f085df142e15047ad8039090e383260ccce50462306472c8b1f0e463bac3218fd9883637e229eca0d1cb20fbc29e87151f0b1bdc0a749878d8a261a606cc0d137d30661188a250c8630627aec623041206ac7ec8e2899cb0a6c118864519ca177c2f085dd1c6a15a47878ed5810a019c01c8033089538d650b85411eb600e401984870895339611886451c6a1c8c72c8eeb0836339431282030bed39662b48e39141a15ac502825b205d38d61188645144a306221cc737087208fa60cc7230a82150c60c8eea944b1c8c7818a251a9f1aa439f4b8986762e22672ca0d07d214f431087150ded0196502806498330fa40988b6f8c4a3694310429b85361d821fec6370baa0ff40ea8b66964b12b42548620913315a471c8b1f1a9d16767c28e350c0d0a6e11886370baa22642ce902d0535167631b85d50b3a283477d840111df3bac391429b8d4210fc14d873d10122c9434148998baa17d635f859d8536150c0958a730c0e2c5c7ad429b8d4230c47ae8606846308c43aa8898850f015c2ae8e58846322646108599046214443ac875d050e298414d8c90850f2264610859904621d6428884f51b9a))) (q (q (ReplayFast.packedGroup 6 0x16bc3a28e2901de0ffc440806b0bc228840d686229103147432188711d6e03bc75284df0a7605644408e51152e278449889db139225e44a58a23975e292458648818a3a3adc3218871063e2204390809b172e359c6f989e112c625e41d388ee910338a43918b6f0c46294404b84330406342c1a340ef8a3a13742b1808508a239547c140398a3a013432187550ea621c47d1888114460b1401c80710dda107c7168ab11cbe230410787211c6a01b46f98229026603bc22684db013500e6033803395e60ffc0198039091d2bce26e85630e0e021420d8446944722040268fa30a3a190c2d685af0e921d14714849905ba04cc0f68ed309b9073e0e784710d9601546de4881809a283c37185dd1882384c16e8a23110229ec8024add8406189a46dc8db0e5e006255dc2dd03d92a961678c6d071a09fc1bb4a9f8e9605ec365854914bf0fa446049ef80de1d2c0bd86cb0a92005c2ef83e9029d1e4e37688968e37177c391464982b2352a1f6c3c51f2506ce16b8a2082e3370432487931ba501363a687531ee601342d48a371bae3844728871b1c663bfc6218b5f193a3c4c3609030809b3dcc3a9874d0eaa147472883ed036627bc1af804d063e1ccc72a8171073a33a41d289e111df24c44e4897912960aec35bc1c50cf70df472b439d9966123a0b8cf73009a3954399833d0eaa1d4c1f68e5103660d7c62181e30a3a3a8c1ce844d002a2e52026c74d0eaa1d4c7b983ed1ca206cc1af8c4313de147439b867b0b5a16bc3a4874502b233b402686b702e21a1c52f46b789c23a8c16c808f062d013602683ff088a01ac0588110809b13742708563009a02c42f1870687db147454f864b081639546d088ee83673dcc72887530e9a3c4c35b833d066e0fb41ff81b314bf274c49889c912f21fc44a541b3877e2c7c16a85e7036606bc7bf498799f20c7235bc7530e9a1adc7898f731ca2147439b817107da261c4e989e113b61b0c81843ed9ee6406c28e83ed1d4528d616a81ec8cf7042472f8b1f1b1206bc670439d93861d347b989ef073a1d4c2708ea3186e31342a486750cde19ec3a58291078a0b224f7c2ff077e384c6208ce913dd156e19588fe87db3dcc16683370e462bcc51a81af006e0fb452f820107ce17fc53d855b1eda150253dc5ad0b5e004252fc2110556338c6a088c90e9528d619b82cd147a327c18a4a2f90d63542511c5ad0dd211ac78a85490bc63e224fdc00d002200ca0acc19702b2388a4f7cfe70ebd270e69a8e271f81266612a82bf055d261e2908d49017a0d0c7078521068627bc0b8873691df147462a840b1bda158c06088c3810a111a44cc51d14c121f61a08dd8804b138c7d2802507da405a3e8cfbb12e11d7668983748dcb1b9c69146d98dca3fc234fc205067636a45ad44b5964a0fa45b743a39cd221d20adc72f129d01fe118806500fe16bc1e18ecf0eaa1d347d18131078616bc03783fd059e150c52f8603144501fe032875300ca08c403f815b05fe0b541df86d9096a005409983a306e616b43af874d1cc6384c19b869e8db30efc2f08ac3041639846c487330c4512d61b484b482b701940ad86a58b5215863a68f8288730d0421c455d8bc20b6c0078f190dde3d7225ac06502b616b411884990e8a38a224cc6ef00d6106c460415b80fe019411882c50746190c0ad440f9eca065a1d1c23100ca0b140098133142e00342a4846b08ba1d3420742c5878237820adc23102b61784032800f0dda2ac20adc07f00ca08c40ad85df0bba175401c803300da38d4215844b092202120adcb8901da0a746f0801081db1bb4212862080ff1d54032c23100ca03b42ef85e10bba01fc0988183082d01fe2ae849902b61d5c118863d01da17742f085df0e42019403f85a7074600341dd8eae80ff16e45b48abb095e12942598133197a189c1fe8603040a0b1425a807f0e3d12662ae815b0eae08c431e80ed0bba17842ef872100ca0e8c099849900e61b745b482a50d3e1a943138a810ac11a9627884ed01360bc439b469f94b62e1468446198baa10842898b1d09ee1cdc07f80428abb1d740adc2310c86056a24cc3d107f9056e118806509321574257815a8b3f1a24028455d846203b42ea85dd0bc2177c39080650aba01cc25284b300da04cc65e83fd085627ec1e8455d8aba2a0414d86268abb1574714862700d615861518a948abb14fc1538ff4893308c403280ed0b9e172c2cd85d50bba17842ef87210a461cdc3ac84990c3200e471481331aa60a945ea847108a234cc52d4499889e111c019839f1aa5105e037806905ba0ff21c7ca35001d056e21085b881db019411880ed0c7a1d5c177815b002e0b6c51a800f0b3e04c40c18b7506da2c3c5c28a5b15b9056e118806501da18f41778757161e105c36c8bd102b62e7c095838f0aba106c5c4438f853a0e3c71444178462019407684170b563ac45aa44178c7a0bbc14e8417171200341178a94882f18f417780150eba1262177c4af09661882076c2311f4608c41778fd101da01942b08131030601a434f8643082d1a7e72c8a7a8ac308c40328fd106d21d6424c42ef84623e8c118864305dd12662dc8e9916dd0bbe17780ed00ca08c420b84990b722dbc14e8f331d31126620b82ef04622c3c0328131030615745c4846d187a2e141b982d50462106c11884991bf1) (ReplayFast.packedGroup 6 0x2d8c76785dd0dc6280c6ef829d08620a020d6c0330b52009400583ff009b393c62187ce80172c7400580251406357c2a181ad0bfe3b84100804d1fc62d44034404d80660132100c06f1c2604d20d6c00b045903363278e46806f0f14753400b835a16bc2d685a9004a00cc2b28c790016147c5e88fa508da119401b80cd0bfe281478240cd819a175c80c815f1861033623f848719c2393c62180cd0e4619d4337873f02be344c1cd8749001a08044cc40cd8126341201bca0f0bba1b8c0498d051b3e0a0421b8abc804b2e8c0198025006e0974066840b080e0c244f240cd806600dc012826b1ebe0332135c25d00660d2416687231c3a09ac2b28ee0869300cc0128b1b1c9d0c2675285650a8615041848b14819b150c0668fe284bb00cc4f28033006e25dc4a489bb04ba3a9401285650a8615046bd811315fe24541be8a57173d0c9631c85d51df509760198f5f04b90b7e25483e90d950976012822d8066150c77889e4819b3fdc6424037806600dc066840b0bfe08b44f2423583aa34ba116c56514e60e2a066c037004a00cc11689e5080e0fc401989d9138e277c34489bb059e15942a08f631eb63f7457f8b29122a0d9c5ca8dd70952258404e899d11363b6c06689ed0f42210c2f6422d806600dc01289e50066376c2b28c7306ce393a0f6c3c11ead06ce7968cda806f009401989e5006615942a18ef10a822ca457f8dd71cbe393a012c033072a00947af8033006d009601981b3072a3d7c019840b0b5a138c7d28025002a11c411a89e4804b102c2718fa508a600cc60d851f13b216a44ce89df166216b465e802505be344c238873f002e0fa43a487450d0e23e4397872313a2258411686c31722080442b8a2f125d06ce0198395081606cc26c8037806e2792066c193065203320d9c03316620f041ca840b04ba19240f682dd03660d24751425d8066252459883c11376277c4ec83950816306c271875d09fa147c04e8c3704860a8c48a854708a6097416e808f113e0a944e8837b0d8600cc2d4899d0b020cb40c9831d12c203343d087a310ae1fdc41b8cdf0ccd097660d851f0816138c61b854708a600cc48a8b3107821d74151825d0486027427e89490b5226744dd89df13b232bc65e87cf1a262e5c1f48a87147e25844e883250d8609ac39f86870326199476380cc89b314ec2b18e27059e2a94183838d054a13642d785ad14f6003c38341b38a72389c20583c1201606cc77d8437177519261df8a348693102c28f84e1016214e42d785a900660f0480581b31bda2eec327843b0692192244fc5d50e4500de2d48c1b0a3e102c77088c90b5e16b453b87490e42176c2ec900b006e0c7446d42df8816138c60d851f186e151c6578cbd004a014c59384711516183400b864f03bd09ae0198764846b1acc672422d8816138c60d851f186e151c3908093203232f4464805308e2005c16f826b06360abc1a68235045a182a3aeca950eb90e560198f5f113e2f5420383ff072a00cc2d78ed3166e3a944f28b159e0a2d3c35d8b151729227e0198f5f072a376c01985a91ad22cc44ce89bb1dc21374271889f1a163e94243847f19c200cc2d4899d16621d246da8e4c9a1700cc4ec89df13a21b0c271809d0b52376c77088c9122a271c34489e5059e00cc59883c10b5226746a2824305460c740c98961065203343d088570cc5227e3778e1d113e0834726439580663d7c01985a91df200cc1ca83ff080e2f5459b89bb13ca00cc59886ef12ee3a94769811312923b9c6bd842f08822454313837d173e08341d38960966f16bc2d68d530f9e2e3c71c89e4872b00cc7af8033138e25244ec89df0d1226ec1ca89e5006627644bb85811dce002c27e851f013a3e9448a845306fa0cb40c982e90fb61f743eb885b10761fd433085c70e020f721cac033137627940198b31078225242d4899d18f2002c77884fd0a3e02742a38715122a397419681930e7e0dec6898a9505ba023c151831d12c22cdc06641b38a76389c1ca81b28ebb1374271851f186e1d7255eccb315792e5678280071c3111fe1f48b9488f711fc23d85be9a13191c10184990bc2188a676c4870a8d33a620d83ee99cb2d1c39f4ce18cae34c247ccc3b11f132f602a8407195d32ce2ef85e100d532be26e8d0f09c5327e3238238990b05ec3a54c35a01a3b62097c12f0a9130662b286a91fa92f8619a831697a315942d78e13197a310453d8d0497471d440d64b9f92923d3c61a8b8686cf15942a0854302560d9c72f83bf1a8a2bfc61b800a83a7176c0e98608945729cc02c873f051618221b3c36714561cfa5cbc5ad0256057c2a382a514f611c25c7c2db001e097478c8370970b0cfc4334b83878a3a820b8c5a900e610a43c98e8302e12d8e01985650ec92cce2ea8b251652181c5938f22963b15940d64af38bbe17840344abb93b2271c524c92f1d662522440c0331e690c1e05b8aa483670f0455d806a835b00cc4f240ef8dda3b62076c5df01d901360988ed8807321142f781c5129100ce02680330b522c6a019c04d0c861d3443880330bba1b8c507862306063e0a019c039009a21c432181ad00661bb43c98e2d060e1d2a019c1ad009a190c3a687530eaa21c407783ff0d9600cc097800d1c963e0a019c51d0c8600cc0d98f82835b0134321874d0ea600e43aa88710b5a)) (q (ReplayFast.packedGroup 6 0x1465f1800905660f5a01cc74f02ba0f0c07683a5035a26ec4ec89c70d921a2401c82cf07222c3c70e85e11452337417a80af069500e649782bb12c20c9c463889d129200e402887f710da0e1c1c48b7e81db035c013800b0c8e38a4076841f047605b454c423b8bc207fc5a641b393be06b645b892e82bb009c3a586ed00ce057458b86390baa2c3c0d68b89080216720aec0270e961bb403386c10e9e002c06b80ef02622bcc2a48a790d960b7c39181b302ba277a0d9c16d1bf105763238aba81af035c013815d0016317c118415d8016035c11880271bc21d341e28f8281af27940d98977004e1d3c0ae899d0016262c4dd806f00e6035c80383c50dd61bbc6d281091bca370411d848716520fa43f180c901be245422580431b6a25241be8a751599035e0ae899d01ae17443758b5f055210846d140d78366009c0ae899d01ae1742103c015040d035e03780731bc21bbc21082a90fc6035c0e741b3804e1d3c4ef815d133a002c4c589bb11e6231c03780731c260b141e08067036627643a589491b4a0a9c12e82d518060c741bd80c901be2c7c48a8e1b19de271c4f687a10d12210c3eb8fcb0bda3f342f7425d804e0b142e8423b80e6073c026806a82db0e7c243820302da111a104ca0d0fc9081e20c8e0882bb057477641b3859e0e440d94203890e3afa0d9c1b303da28320d6c64f0be9057627380271bc20f147274129898a32dc3b6837f07ad03ae1bf876c81af00542ef862907d23702019c2bb1e19009e2d685af004e36b43a6803280eb18dc2ea8b6e80672cc4013c027006601d400582310bba1bac1068cc480eb1a94019c5a91fb63cd44f280270bba1bac4ef80330c561b94117892f0cfe1a8445b40338016262c2d4899d13be009c7098977137623cc44e85dd0dd6160406b820d1a9a271c03a892f057623f44a48d1906fa0cac5d781c50fb61f5c50a87730fea2f5c111880b007a31f4019407580ea009a06bc5a91c9d01d62ee86470dc9009e01387531e6a009e0138075012f1d344f040758016009c03f809700ea16a42d685af046209ac11d8f9b01ae18ac2c081ad01d63b7c631825c81d71bbc10340d792de04a4319891e80eb009c04b800b00fe08c42d785ad0b5203ac4cd897502ba01d406b415d938a251c0ae892d038a2ebc3ed8a150e9a3c4c2f7415d93363f8406bc72f12bd025e00582310dde18dc2ea8a6d01ae188c106820304121d345e28433085e1c8c24c840914ce025c04c8093068e1c4c085815d0afd03ae01380eb04771d344ed40eb804e002c11885a90b5a16bc03f80eb047609ae03a856084771bbc11d84fd1dbe190c6f9825d041a0cf431187211cc5097612e826b12762654491895306fa1a241d3805084d713fc397895684bb25b427f896884771bbc2c086431f7e06b4103c207041a0f1431186270e9a1c842088e63063a0cf4064899f09d6207c41188430f4e27d41004207840e0e9c397893b132a248c1be859e840f256449a8a23123906b67f0900902b60e9c39783ca82b71d344b1412992d23f840ad40eb80163e6c01340d78016035c1184075866e0b34731402780ea009c2d489df01ae271c0758633125e06b472740d78b5e16b406b40eb8016262c2d4899d1376277c4ec88f3118e009c4f585af0b02271c3448e4f059a08341e28315025236d43b28335019233e4075892f122a021c04781930476104410384ea8477010c2d4800b0a4e27ac2c0823b109220ec2e185c70a9612dc3898e40847717bc2f681b707e20bec224873d19d9081e40f8821108620dc0c685ef0bda345410341ad878a39e2094c2cd07d9035e2ea863916de106c76640278b52009c7ed40758b523f6a013c00b0b5227ac2c086ef004e27644ef89bb129225dc4ce898b06fa346403a89c71a9a08347274075933a1bbc3448e4f041a01d43ed87d5142a20745868033125e18ac684862705b2104401b80c909d501d61e286ef10ca2b3449789151a12035c750403391e6231c3778aef0bde17b44978a07010e3422013c00b0b5227ac2c083c10eca06b411d89d913be26ec4a4899d138e262c68c8027116e0972013c9df138e1a24005898b129223cc44e83c10dde24bc3238d09040604cc16e8a951aa60a941218075004e114c1bd803302520c7c48a8c0b03261fdc41b88590b8e0f74380866684bb1a24479889d161a071419582bb1092212c3ba87c90fbe2ecc1118ac917da35ca11dc5af0b5a18e42ae849905ba227a116c64715b9081e1fb8a08840326dc4d9893f161a249a0d6ca0d0a761c520ccc2051c5904d616f85488253080c020823a809b0f1410382d7063900ce11c8027055d009646b8c8d11a9002e4408ba3004a00cc0058407009a04d40cc89e5002615947848128833300cc005804d080e0ffc01289e50066159478280071ec6281467d80bf05a2310c17d82f7039a0d2a09ac04d0016101c01280330b5e06b43b28129816e159478280071a5606640948a04809b00cc4f28135009a004c01280330aca150c7848091170231c43758509200e393a09ac03313ca00cc2d48025001601342d685af001a1bac77c85dd141e024c638842f08821882026c03313ca00cc00581ad04020ffc012804d00d2310c2e8404d835a15942a1800b080e0ffc0128033026a014c2b389c30a12013209ac059183204d2100c3ff004a) (ReplayFast.packedGroup 6 0x1b6203ac00b005e08c408486370ea6175406b8125189a34743768074824b002c0178231004e1d4c08480d7025e01d609285d50c6e2ac415e8074824b002c017823100a2042431b8b330baa009c2a085490c061af40928d5d00b104be005807f0f2608c2084c00b005e08c40138c5f025e1d1c028802f0ea60424005807f0462009c6db8db9035a01c40e68209039e374436542098c86106c2ef869f1c19073675689ff083638320d6c0511f0504be0178109004e04ba0b8cf6b1e8504be3a583c700e2002c11889ef153d04260848051005e002c03f823101ae009c3a987470792190c71481991b6e36e429e4109805e002c03f823101ae009c3a587530dda0af4006800f13f6190c1018dc080a31d34017403991c63912017c9e5007200bc028810908d61074701410980a200e401780d7004e3b640b880e704ba0f1c3f184f502122d7c11d812f0bae10bc303412f878e2d7c36080e70fc610444e8874f12ee002c4c589ed04e2106448a8ead025e33c418b894903d20c7c1be80ab1472184a0b8c5d11db23b3c0bf84210fc5014601c89770016262c4dd802f01ae009c02880710e9e38145af83a505be05c4084841d0fc62acc5d5830f01be119c3e78915143e2ffc1018949039a010a09ac7b91e75014601780d7004e3b6409a8b5f0e9e1bd402880e70c3e1f8c5618e9d18a10146013802f01ae3b6409a8b5f0e9e1bd44ef86c113b200e44dd8051138e10843f18e0301ba32645948543064a2832028c96102ce002c4c588c7113a09c421089150fc6380c28283290326032464c84530a86350c2a58a0d10b2217442f826d0f4620ec3bb80f50b9240a473d4039937600bc06b802700a227941df8e5f0016262c01c81ad095a12c42a085490fc6152c50680c901be2454700836306cd06b616a8e5f1db206b4033c61f19e101464f289bb005e035c013874f05022c5c02882c70ba1014658b802701ae1d3c01c8ed900ce014409887cf0a9208245948324850300e44ec89c713be1a2418487e306920a7476c80c90016262c1408915193237f42a4854308ba152c5068aa506cf25246778fcb0f410d26064800b13160f0c50d813101ba1b042a4854314f22454229873d12920dd467782430f42215c333430980720c2420e8050861310a42138ed902621b2a182c5d50c6a18820b8c071085205c422e8ab285bf381458c8b5e858f10a43768ec8853b3d1c704428188521454279412f9ee22d4433a812f1ccd09c606e8bee847719b4630413582fe05ec09a87e2805f00bc11d8fdb0dc61774138846b1fe61a14453841f0c5109c601780271fb6035c12e8e4e84d706ac107425d9d9e1b8c2ee83c71b3d08ee01780d7004e002c01c8c350dd211ac5198a010a92180c095813300b209ac3e7403984763b6445e83c304ba00e2135c5e31dad08ee374823a84bb04c41b6825d00d219dc54a425d9cb2289211dc46b14023c0c39c825b0d0100be01789e4847302bc80841fd8bc221d20e6c3331ffa194c0e681fd111a0b1c11c41ad9cbe1d3c37a4129828e373a076c1db16ee223206dc27f04cd00be0178fda80a31bd476c803987861d2a017c74f13be393c01c8027001627ac06b89bb131626744ec8977005e08ec4a4805106fa24bc19583a10252036c76c86ed1c79036e4a4892f0656175462683c70e961b0475a80db0c5603b2094c37d0752092c69f8bbe81db2f743e740db82ce0aec1be88c7113a036c3fb87f90fb22c441c18ba50e1d036e0b382bb0baa231c44e83dd1016061c48a80db158606143e781251c0e29cc1368ba50e1e21b43ec82e7036e3dea017c00b131625dc4dd88f3118e227417f80270c22035c4e3825d129203b40d6892f04d63b6424e86ed14ae033c017831f0662245409480070e7a09c2094c2cd05ee02bc70e88fc819f1a24364824b15da2f9c518402f8d120aec067811b13ee1e443bf87bd02521fdc3fc88150f8609ec017876d179e00f413ac0a909a104a60a3812884d70aec34483c70e961b04576886b10e6215c3bb8a31028a2454722835110150516166814482372ecc423818c819f16340c583db0fee1fec422883b031a17b42f783051a2a0fdc2668a090236033c3c340ed9cf20f1c076425d92ee002c4c5861101ae009c511892f1b3a097419689151d3603bc76c425d86fa26ec1d088c7113a08140778ed902ce0f1c74d874b122a1b040c98bff159a0ea43ed87dd10b61e9441d8a3119de091c2748f3e80a327c40ae8051057908ee56d8e4e82db27c4102815d1d360af20aec2051d8503b673b80ed1b75051606d8be081db1d3c0058e771ffa03b481681cd1ad601b2077c2051d3d03b61668e77040a3da444683331ab603ec163823680a3175431d86bf0a8604945398ce5145500e6013874f0016035c01c82ff1cbe0efc16a86c10dda1d7c0988a79150e0de41fe8e390e76090c0d281ab0bc22b0c2a284891b12036c306834d13be085c22989eb113a23cc4dd898b13b2271c4a489150d12302c42c86668073035c0ae83c300721d1c71e403982ba0f0c06b80ef0e9e277c01c874f02ba0f0c076800b01ae262c0d6816d138e0b841e183a5069e27ac44e88c711e626ec76c89d912c224bc24e8689064e2d644368873108a20543bb818d0bde051413a805082db271c01c874f02ba0f0c0768a4913b100e63a7803913bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d44d3854b032614142c38cc8888f015c141857907150f36097800d00261d64167839119fe015c029857917290d8e061800d025e1d343ac82cf072202dc582850b018e0f347cb8d7d07a20ddc03980951aad0586097800d0e9a1d640ba82cf0722058422380b706c5111e4c8899313463b7c4be854d088e20dc40a84d1013a0d8e5aa827f866e0bda120c00d059e0e4405b8b0505ee077439a8b4909bd05863ac874d025e268c0068175059e0e4439389bf136224640c9850302c2263c2a6872f0b86259441b8337102a28720b0c0b705ee0cdc468412f801a0054009874d00ca199450b8d531dc219cc5ea40c3801a004c167839114f202441b18cfe801b1d5c0ba82cf072200341c5812f02c2090417b80c31c022d3c1bb86710e4509060b0812f00fe00341c587570e9a0b3c1c88341066e09047a1805500a614e43914241859e0e441468d7d03c235141bb84650c06005c0d4817b00aa2d3c1e8868500e611ba0b0c161001a0e2c35a86a107220b3c09781751c02287c1b24161859e00341c5824119b904be006838b0722058453986b3017e04bc66e87350c0a13920b0c161001a0e2c3ab82cf072209fc28e849300b21aec05f826319fd124e0ba8497092631e42ff804319ea192213fc161001a0e2c16783911a8a0ddc0bd827f05ee04bc68d849707d7147463c427f859e0ddc39a817189ba137c24b86f082c300341c5874d059e0e4402b8053050604bc6a283770c060cdc09883d10e4632cc78f400d8eae1d343ac8175059e0e4439c86651a0205845a4857510fa15cc13f825700860bd426c800d066e1cd4329872300e20fac67e416182e2069413f800d0cce05842ec87228ccf0034061805905ee33fc24a873310a119962b2806482c3014c0b08cfe82eb0b3c1c8834305ee02e4694807f015e180c17a81a504fe1d340ba865300de099c502800d0bc60164038875708c619f437c85250fda299c6be4653859e04dc15283d116110036036806b00d20032301c2cf0722180a0bac74d059e0e441a182f7015e02e4694807f05ea0bfc32981752012408c6be4653859e0e446a28377077a04da0bac74d0eb2194c0ba8d6716a5194e6b38f1e82eb145c54e817501be2d12324c2cf07220bd417b88771afa02fc301ce3f1a8917fe1678391068237747d882f7025e02dc05f86a7195604dc037817b04ce35122fbc50b0842190c58d85f59752123a2dcc33710e116d654e851702ea037c21d84f888f711ec26745958d8635420c4c63b0baa189209aca050e7d00662a68bcc8023003476c400f823a06241d58595019604d43c5400d8022003c0068cc7003116be0e2804e803316bc7438727003116be2898011001a003c5cc45ad8a3215bc60d408b811614c22d4c05304b6382a2cfc753192116762878a688b1b123c253844e8aff0b34433456789e206045b745638b0e1da2207c4b1066e34f20bac343059a2c040cf8175081d15864d7874d1361157632282cd1cee3a2c34f454588422bf463284a71e1d14ee6fb86248a731c8469c8c6d0de20ddc15286711d2913a65328c0f01ba39f226cc49505f63dac26d857889af2d5c4b244cd91ca002c47d41438322050c1ee40eb870203aa258c4b10eae3204289899e89631d5c3a98e2a895f0e9458444998bc22bcc659806d1c510e8e43a808f074511fe166833716d22d0464e87c504160f4c00a88c888d71c742a1854709de12ac18744679e8a3cbc0348f5b1e7911961bb837102f6334222ecbfd09ae3c82225c3b312a9111e4848af9132503e66c980f888830cf45e48c1f01be2c0c16b84af079a32d2071c9570b0e2552063c50b0e9a1d6432a8737018e0cec07186550a161cdc19d874d1e3d10de4ab8935120631244a7443385b617da071cd1f148a2c6c04780e318e216dc5d484b304523992218c6931ad90fb60ee805887cb081452143a18fb22b344c7418f8aa2063a1cac9af137a15344c64383997602f439e800706db101c27243678bba191434f4349812e278a194cb2508e10c3e0c0828086130b1c4f242df8836100422542c780b229cc3c7429d931a267c4d7854d15510a062da800b0b71097615983a918fd08ee2ea86390c0d082605f83430a42389408841cf868a0cec1a081cf00ca260419d81cf12ca1cbc4d082310b3227f20e7c341067625941a2831f136206b44df81cd8eb227a20d6c94d1232263c46788a50b76064c2a68eab0a0a27a45ce8bcd1036293c3ab85890fbe1ddc41a89e317be40a456a8c56830b0614064894d12f60df448c85bb0462263c7e787d70fea1d5c4c0832d0326278c5f483dd074a0aec18d8205126506164a6897b06fa06144c78565035a268455a8d2d166a1cdc7948ea507ca10c44388faf18863c720d6c94d12f60df448c832d0326140c754894d12f60df40c28bd3131d061648c8a751f9d04be16782f71a7602fc1468058824b281c26941098e8a1d1c0c240278016169c2108f0e8017002c3aa802681af0ca448a407583ba1822028c6eb200d00be31d8ca8804f3bf4005c00b004e035c017823100fe014403a8ecf0dc617741d28de9021229b4092825d1b8606b476684f50a2e26344de8f4b12f10496005841f04610426005802f00fe035c013823100ea3b3c37180510ea6042465f85dd0c86188c2a186032002229c33f41098bba09742358b7d1fd2) (ReplayFast.packedGroup 6 0x2bb443688450bde06dc394872710d6215c51882430e82070c100824f12ee1d644b6424f859e0e4466e83770122054c301420193ca258c798899f137a14443218a96838718cc3448aed10d6215c518824310da21cc3bb88451d6617a44a489370bf60e941d981c3127a08041f88c2c83873acc49b85fb076a0edc45688d70c661a24576886b10ae28c46a1845713ee1f2c61c81c30376093a100c93505aa196415d8741042e019428d837104020dec393880b1276240443d819e8bf718cc3448aed10da3acc4a48869148e21143a082170e4a1d0c4a185810e4e24ec2fd893d163601922fdc6590bd2161c2fd8200904701a40088e3d08023fe2410c3a907560dfc739453b8a76188240fc33f1aa91fee3d9885c8fcb18e478747e38d8230ca3eec0b918511f3e2fa84f2894f144c3258afd084230cc253848e8f7b100c30647a59a062c944c147938bb6077a046c0c901191e462ea88ec8f1f0b4416980688c9b02e419a82f689b3136439f40b3816601a203ac6b500e910be217862487db0fb417a444385be106c04284a714d9085632682151716110c30541ad8f1e175c03f8e3908de30c425681ad18491e3e2eb86831a06202471c81ad186110d632582c685bb18dc79142c38f661fa20f2c2dd00d105fe102864116b61c740bf8da91cfa178410286410c4e38bc00882c31bde327c21a81e50e3d17f62fe84e282cb17a432c81648f17175c30386091a0620243c3c983095a19fa0b2c16513d11d7e7b387368ebb0cac52c473583d207cc4b2833d01be0c645fd841913e51c56166833d033e361c54985b48a47148c3b047138e4e266a1fac76b07ea1db236ec2cf06ed1b2e33f8685091a11ba2c6c3bb19a915de15d8633043d10e6499894d001a25ec48c84c90b7610e426b8337059a0d4c3918adb14423e5c2ef85dd08fe0e8c70086cb0f8a112e0388ee486a70aec0c985050b7626c44d185c3106a20fc3e687770a62202c1a98e448873253426486fb0b7606143218d670a26108402186190b1a18820e7c54d136106160c2898f1ca2031c5aa41858992073c26484390eb226fc225823100ca2c4c0c2444b94c610e43ac89a30aed10e621c8899131d10e61a084c90872112c4ea4577899215dc1188759201226c44df854d09922e722bbc4c916261d644df8439173a15344d88065030910e6531800d09ae0f3e2588d670caa0b3473b8e79040a356c0bf81d7079e339c15684390c4d112e308874d09921c940e78a63184106b603f854b0aee00343ab874d0e7a06b449c893f127a25342c3844b106a20cc3e68a470a621ca4089893505aa0dcc39283a512861d0c1b389448897402457d8900835b01fc0d685770e9a26fc5ed8c690e2506b603f854b0aee00343ab87130e2a1cd43a681ad0896144c54787290db906b64d88919065a06b463489648897161c4d5890b0156161c19681930a0a22e444885910a262a3c071844b17d20e241c384d11036293c3bb88352052315a39aca8d0e251c5603f85770e9a263c389872918d22542389c07f0aee1d34006854b134640245ce87018de22ed44d187010e0f1c9c4c947018e4e1be63b489088de31c9c49d43d186ee0dc40bd83d08dcb122c6f546dd926a1da448146d99086293c7c346bd87860f0400846a58dd6058205ac0b500d11a7e6af8a1700d119de16683371a8201bc0bf8211193919d61318f58819b102c06646738bbe109c27985a10cdf13dc2b384f28ca7246436289128a0305fc3a543d39f1e140432984fd09ee13cc2c081810cda16842d183d3002239ac074866713ae0f9461d863f0d821b9c14d89df138e279c49789d90d1221fc4bb8d4513c90f4e337864709fa194c28084f309ee060400a80e505a6004c336834b07a519c6008820f1f9119be27e86530a0213cc27b8181002a03943368dab008619c4113866e8ce30054329850109fa13cc27b81810cda36ac02180e505a6356c114866f9cca39847a9466d8baa18e4333c2ef16dd199648c872712110c1e2ee86e3060e368a329c4210a0101b674c862900da2a02324c9550a9a255a2ffc42109f501b60c18b2e80d71c8416882d316cd01a6034806d00d6004229cc6dd0db60042257c9c90c6624c2249c7371caa2ea2232c5b10b6610841168010888f37c43a543cd866a067a1cec0bf00b10d8e0d1820e83330f141e3819900210c1e453868484830cfc020864f03b62e1469b8215156e0b4c2008b8882eb01045e380df15ea05dc6d941618b6616c400840c38c9e2a2a047c3c7002100361c882cf0eb21d343ab800d0026058430882410186023c05b836305ee33fc19b8d330e661cd402b84e1060e04b41ce807307a1023e12080c302c200343a68175059e0e441e68e01011e0a94232844707a22dd4604444782ea1d643a6800d025e058412083cd00263804223861108ca0cdc531835e88cb1844610424182ea0e441678f7700860904097800d00261d643918795088e049c0488a7305ee33741c587330e6a17f42bc849108a1111e167839106ee0d94029844682c304bc3ab874d0eb205d416783910e46058412085d50f2a24444ea8985136a269c36881930a0a15342c385c3106a20cc3e68a470a621d0c08984ae82c30584167800d0e4604bc009874d0eb205d41c88363079a027470080b306ee111c1b28a050bba0e2c48889d5130a)) (q (ReplayFast.packedGroup 6 0x153412c435980e601bc1408050842b1a8477a82150bae192c77f8bc50802313403442d3950626f210ac3590eaa1e5416685d7042a31bc350879505a20b4c03482cf059a0d64351869b00863e0c1cd864b08022faa1d1c99f137a160c4d7439b810a129458c8e6c86d318c459142158682076c10a43598d421a6c1ac8fff0ec10d6619b8ef4865331346218068816702cc17b41e585b60792183c5dd104a0c1a17ec721063206bc6a042f3817a2dea127c3230c5e16ba086c0df067a0b544f9810d08762a8a101cbb9032f102c39c8bbd14e5043e1cc88b0821b0c5c087810d1fde02ec0cb41b18c86299403580d981b239aa095c643150a1d543a6824e80db0cf428b8bc713e610a4095818300da1c84721412b8de604aa036c51713e610a45e381831c8628b416b82d900d904ae74c84f11585025e4ef809713c61c943938729139e266c4af86430a2610840958a4101ca06c4035412b93be1ca40958a8f12bd025e04b89de8257277c3928727139e266c078c643018b18640354099818e1d82032c02700c900a605e8028812b14e4313406b86b22a12032c00b13d1009e0788095141a04ac04c82f3072e009c0eb83411dde0bf41698e70804f03c411886430256010c078809501320bcc2af87570462002c032802700d61c8c0d880c51f2e11fc6fa8e010c3a080c2a440c5801603120e9c439137d01ae005872105a201ac166841b0a7504c639082d10b2d026609580950ad2157c2b58a0d0eae03c4118800b00ca18dc2ea86b50c0e074c09880430e46026425383688133002c04c83e320063c3a04cc32900d202642a4436996d20bbc008853f1e1e188c1f18ead041d0bce1798369001606121b4c2f3012a157c095800b0eae03c4032856907360da413e439b85e602542af812b00161d5c07880650ad20eb41b4872707950da6118864510ca317c21085130856169c46142f3812a157c095800b01e20194487854b0ab6009c23b414f8c6e01d2098c5d50d7d025604a812b81e208c40058b1320120cf4062cb55004f1d5c07882310c86317c30c8026812b1d5c0788231001604ac00a8759018a04c40358095029e0d045318b5484fb1c9c4b4414f81e21d5c118812b0eb20314098800b002a01ac04a8a51001603c411886430c322d5204ac0130016019419b814f07460254322846b1495053e00587c5147a377c54841318eb204ac0788231001601940a78547187a150404c8095026209f216ec33b0fd904c60058643147604c41408b411aee124a13ec0f10462002c51d8b54829f1d6400580f100ca031409580150eae08c41cf8487029e405423884ab0952150c04a84fb0a7a1914313820516a9053e2468ce4818b1d6409580f10462002c03285d5189a294439180990a8e150c0628bd500aa0b72095c0f1046204ac0a781b101e208c431b8603187a150417787590501053e3ab812b029e2d3c39f81550a8d06c62ef85e100d1053e09580f10462002c03281b1029e1c6c034414f8256002c078806503621a72098c00b16d21502095c757001603c4118814f0256118403481310e7e01945a3806b1441053e078836882631d5c078823100161234321812b8256297c24c8328825f109c460412b895a1bdc80a806f196612d207dc15f05160bcc1cd40f181e20fac7528bd281e31d642b2800b01e22774095852109ba31c476980bb0262065c097826501be03ea097c0f1001627745a985650256148426e8ed3026231c405880f10eb21d5c0058fa304fa01a47ad8b1f07c62da4333853f029d04ae097812a81e304bc078812b8a3a1112078c0f10eae002c4f185650a42137463880b108ce110403483e7025511067d18441139e1cb44af446780161d5c078871313c511162b28fb682572c7c71840f18a3a1d642b2812f001613746388ed3025604c461b819708ce03c478f80fb867a1cdc222810e81e3002c1a7812f0eb221f42b284dd1da604cc0988c71186e04ac0cb887b08ce03c436280fb1d662c2a07dcc71025e159426e8ed3186e03ec07e875910fa04c4095819708ce22045808b529103352c0638729123903c63628941038603c448d44678aca137476987590266002c7d183ff08cd21f609785650016253428e84dd1da604ac099887b139606144998eb30bf20ffc4ea8fa300d103c60638abf151e03c243dc40d14e638ea2adc87b0ab6240243dc32d0662246a43bc917137a2f2c4c648678dd21bac00841cf839e263a432c017002a298c2898419067613cc27b818114e121462c381931add20f6634860317261f2e3a681848cdf24444d389b51d56250a0ffc1ff1485180e2ea842106b229b22fdc96b12ce241475589368be33aec29f4597859a0b4c74c853a8a37115c66c4511975e29fc6244437875a25aa04dc09b00d1031606285470a8612ac23885df1659038621b8964806b038401a447788ee1c1c4df4477976a127c23b87271276369c484449f9f1a253223bc91b123e23fc6518920876724d44ac883d12390d6628986430842317c259866e849f144c32184210ec21d1439b84f91d2e398406e834684031a243198aed10da21142f781b710d6215c6a18c2d08ee1ca44348a470e86127c51885f10f723acc29485970b0e14b4100824b06b20dec1d9851115b2235c456824e8a2323cc463824e87672364457824f81d627da100c6890c66) (ReplayFast.packedGroup 6 0x61449981d3099226fc0e789e30aba268c78f8d9112322e741a9836a8abb061449989bf0992278c28982bb1e3e2a5c6c8894d12322e745e58581103638443d3877705ae33bc4058e4501920dec1be83a501662dac18e41d384ca278c4ee84c9137e073c2ae89cb0baa06140e985b50a4a36445898b551866129c21080ff1e1e12cc27c45b5937e073c0218b9d094e268a2aec1851266074c249ceb31299074e0c282e11ace074a134c66d13ba0734325826513d2195413486431e390dae00680b284d313244e589e30d1218ac32189d504d20d264a6800d01660cdc49989bf039e26c44f1868911f622944678b5910da21a4422813f0bde16044d181b70b6a360a134c93313962ae4421886b04d1099613282090eaa0732104c55d04ca08247d589a0858b066419d813716b50a76039806f05020b12104c55d0bf20d2413282090d82019434f836b0e9a276c3a68c6305a609fc438851d1ca20c7c19b8e551262252c29e89c9161a0714511884b01661f2472f82d5077e15dc24981e9061e0c7213fc9bd18c6245c28183a3131a0e5414e8ccb106e20fc4a588150eee134404e827f06f62f0c4988439833239e21b5c26500ca1a7c2ae85f9069230344f489a3030a318c48c836b131e073c665843886d709942fc81851266318c48c833106920aec0218c0d13ba15744388337128a14f41b58b0d038a288c42580b30f921ddc16a8577101639140f4837b074a23d2351c74d135d1a7e7c0855d0d3b1d345aa469b8a3a3ada23bc33d08ed15762ae85f90d821a6c2328c5e8d371a6c2ae87550bf2082402184210a2617d462f46278842189a2aec55d04ca27a22aec69b0bf2099410486c10eb21f2c542855d0c311a6e0d885f9869209942fc874d0d350d2613283488ca7044c04d455d808617da132c0970d8a09944ed42878bbe178403442658d8a0a1c1328e510d8a0a1c36887590aba010c2fb8f9c8abb082414386c508ee0cf413242878d8a3e7436881b1004e1a7414386c50da21d043298759181a404c2c3854d0a0a170c3b4883f128a1ddc006826512e63e742ae8e4512551a764d586c51351082610486430da1082634e874d0411042e29081590162042a104c9e30c8617e2014c3430a42082401445f98bf2275234ec6430d37274c6b289e08cdb009c4f442d985aa233458f8c430d3e04cc16c8547198200446ef86e085fb0b5406f819f1a820bf41318ba107363a1425586848ccf191c560464d822614d229ec40b0c961474228844d094614f22feca450842113c18587170c4d09fe166827e83bb2d241cb81dc8933176c24c41dd8aea2d2453981dd0bfa0bec390878f080a18322fecb4903ba15d453984db0c99136616785fd1692159439c81dd09b20bec326c60d18d612622fec2cf071629cc35980bf18da17f4391461d80ae1acc6cb460394ca145406e866d09e508ce36782328c030ab47bc45fb8eae258a2d9c5dd163d16be0b08dd704e200422b1c33f0051156e2d28d46896b0cd465c431395ca039418985df0c51129632082050c4d0c36390830c891b08346e48c3a88fb0cdc25840d989ee13cc06e80d90ccd05e621380b6802b00540bc8238802b33ac0bc801483a3074417d44678b7e170c23e8ad6885736a418a427d92ee02ce4bc8467094a253c6318905091a259c215875912da02cc4b5800b004e25ec2ee8a0f0b1a0b344b48ae1126d02ce233864312da09f4246896708ce12944a78c63120a14a4059831f066e0cec49b8dc50bf6053e0558a54816712944a78f91091a259c21584670baa364448289790e9a1d644bd896d016624dc2ad856312d502ce6c88637029e0b3419b857f086a34dc02180550732110c059427d8e6e1d344bd851304f912364bc84b5018e25a4397848c8653177419444b5896a010c4bc87590eae119c2fb874d12d21c9c4bd44b588ce12d42cbc33d10e1080e290820288573f5c215447f96a201a2215c42b1f7e25ec23f89670b2e16bc48f8e51171916be37d8467042e010c2fb827c8b2f119c23f89670b5e21c223fc47f0a9a25e42cb896a8b5f0cf45c64597801625ec23380270bba09f42c6c64300d50d9e09b83668ab7119c005897b0c0609f229fc78f0e4514f62058f75010a2a2c30780570f2512d64a784a58e523efc4bd44998bb201a2246ce51129d119e4b88fbf08cd11fe7eb896c885710ac4bc44778a421cda235c0b70f29119e392897a88c3081409b831c888b1e3c17d44418a2629840218afd0c8610843e785cf1b9905d619c851502e910c605282ea88571d5c4ba41478c660aec569814702521e342188b228847177c2f0861681f303e426843cf9ca20f3a20bc0b71f4d08063628200819f18cc06743078dc60c1a1f5c12d082d0f363168e6e86df0b3432642d985aa163209dc2cd079904de4ff80b785ae04da034c0b700d1049e0938068825b04b403440e581ca01a2058c0b100d102be0578068826704cc0344093812601a2048c09100d104de16c8068810f021c0344015802a04da009c013027508e6009813681d3004c0744213859a08e42d985b11502084a11cc2cd04720dbc109c3170de6084c47e43c7866233321b7c3c7150108e611c8601059a01c4039841d06de3a0c4118b3d03b6084211cc2cd079a037c6c383c7078a108c75d8e750f6a084411c80688737107428a84f884b3))) (q (q (ReplayFast.packedGroup 6 0x9410b842107b610bc47988df11e2238403d807900fa042c13287410eaa1334473854d0b0613fc2e088371072205458884cf07e22a8411d442f87b618e42ea802508162ee477d8d0d18aa23ca207c8fb0e9a23da1edc42f11e5073647988f70eae23c401281cd11ae011c02f804900ba011402d878307b621b44228b0d11d218dc2078ab6887f1d3447d440f8eae085c20582218e9a042a0e6c22111a623dc47980250eae003447888dd07b60cc44398777098a0734207443591e210be3ab88f687b7011c02f804900ba011402d87830df6099403d807d0e1a323c34386890c56304447442219ace23ca0e6c37b1059009647b802511d210d410b88f3035b1a8421f85dd0eae1d643a683db039a20241108a0b035a042a1edc5dd0d42181c21f800d1c921e92110c6a1087e17740e688090cfe282c373822108d60d8a110c5dd0d4210bc3034025886a23cc012831f06621cdc29288d2804b23cc22188f10c6601ec03c8025001a1d6446e88e704420f6c41683ad06f612442664221886a177403d80770fee1fe43e18b11044229746474491801a237403d807900fa1244343871110da21cc3e1877717e60f6c0db840f874e103a248c00d11ba01e403e873f0a961d340148587075a171463b84c4804b10d422188f10c6617a42ee821700f601f446b80250f821dcc3e187d70ff221b45d7882d0e22323c46e837b0d0e1b042d4873f0c4219f450686e488871d5c47944358c8623ca207cad911b10f860738e7e87970ffc27040838bba020a032c0590ada29f2014c06500510e86207876086a7039404d4323918e22744fc4303801622e2177c2cd1b0e338c0cf42e587fe35e42704259897216142df40e9963629140c080e8849f14247628c7309c221e4021806900b2106417742158b1209620f9c76f0f0a1eb400283e1004500ce3c2877f0065073e05884e0835b002c39181a7012631c43b0410b8c96073c10a81ad0bae01ac08541ad820a08540d68043049e3cc20e7c1cf0c9604140f981ad0086085478f824f8c9617542a24215805204146cc41cf8c9604140f981cf07061e520f9c523152d073e0828ef4835b36440828c908217175c3258215046206b430441058c9600a4048810b039a073c08287590086129c5d387590086129c60b81f3102a1c9433741f3906e1c9448889a70a0a21420e7c0290122042c3ac81cf0e021c1c5da854d03ab1c9c4c841cf9b222d520e6c5d7087e1a840d6c8090c0e1e1c34141658df224ea085c09100521d64118807f0baa163405983ad0e4e2d546c883ca8123192c04885d51ae1024632580910c16100429f40918c9601d421a805518de010c0ea853f0eb2110c04882cd152e0cdc33b8d410a26378a048c7590c9631bc0218b550a2610643e74029926607344df80910c9636544f180290bae042c4c781650c0e182420489e9035a31bc0068e37008624640598d03039e0d4c6f585130f9d06b64998d9513c60244325802913d20aec2eb81650c1206dc303840108120734085894d035a0cac059878b06fa395c118845d18c616341d04165812236540b280288217175c32587610d422a2a048cd95092214744e5830313aa24cc3178323129a07144f1802913d20aec085884b184e0fc40f980b30122093c4b2409189ba2d241c9809083e70c8c4a6893306560734248851d060627544e581c5137e0df45d78c210fb61f5c3b987f50aee2f0c249409185aa096c4668b1f06ee179404884e0821724cc4e58323129a0c0c4ea8491005227a44f182bb065618bc0e281cd137e1f243ef87770aee088c5d781f3007602cc4b282d5119a0b945a4873d04b62dcc58f8377074a0ef42f28ceb1c8a042c48c42e58a3a127c1bd8e3905ca101c04e84e4893f0b544668135188602d426f449192660c8c4a6832b0921124e39a8918892324cc4e58323129a0c0c4c78231039a27a43ab89e31e3e00a44df81cf13aa18bc0e2849f0a4a0cf415d8c210e6a0bf410f80b30f821f5c5d743039b2a190c01485dd13d21244438858d0e462d5475c83031a41124601485dd0b1a073419189330742318c5aa43a193c625344df8919092201fc059837d07421fdc5e14491937e268c0e78b9c88fb106c0f24323864611f46b38d95088111f619184d708fa09a40144383859a3f643c74323839a3c7c61083370a261d7c3ab835f00510bbe248844884d3177447e424f83e60c8c0e2824f180104462ee85171f1631042138e53155e14ec0c0873302b219c4088888f0176281207bc193066203da0e9c371030b0ef41dd8010820b36440148b930a4a192c2ea8a6716aa10842a28f0f01fe0bbc1cd4065830a27a2014c1cd00ca27a44c781d304d200a40c28932805327544ee826513c600a41c189cb104e041463343838a421a24652872d129a25941b5c2cd07050d26325840b14d6041466b4029842e278c014836a84d3263c0e989d504ca278c4ee8919030a24cc134872b156a010c1a4836b929a14f4748434993aa278c4998631137e27741328f1f0662064c54b864b13961a24384901d10da0dec4228d6115b109a615d89e283a7263c32189dd04ca06144f1893303a6147475b8a970926272a0e9c4d714d6074c69985f683a729ac0d8834680cb0734134806513d213240e9818506d6272c4ee89e30d122754499863104ca3c7c652834886d7) (ReplayFast.packedGroup 6 0xeac3b987f508d6088c5e18c8685fb1954498894b0656192c4e48b6d0e661cc432889e10576190c4e9862b0eaa26f445090310d2a0bf405988ef06fa2ebc1d583a90fb61f5c58887f50e1e0f740c884a685fb0aec17e8d89008607a42bb87c10f7e1f0c421884d10da17cc3098b5d0e1d162e13281948b071754812812b1e6d158e5e28fb9156d00fe19682170eaa26f40058091072a2634282876901563aac1d185850b1203e440d8a63007e1ddc19d877b12c640a42354425802e109476444378bb22c3a168c2d11ac50dae3568d5c850b0e941ab423f936a265c2c585830052002c048423d8ae62d242b28e391a0e10ca0eac3391b7e0c620c0c041067e1f742b14171847a0a1411f40918d4605c44d7802903aa25fc2b0895506d610dc1a7800d012216cc2dc40918df606044928091134a26a413281c28b731be4014436b83022494198832b121624f4290836a886f00a42b089550df200a421b80b30302249415d8091134a16e435b893c8b7307542dc897e8ac31ca4014412982522c8a0eac02903020754264872501e2269a114c727005107560ea802883031a8c01489af0ac21c4c32287570e4e26442898a63084213dc3e784f3030208a42db84b31cc91c4e4d389af0e171d34384c725005115863ac89ae812302442b040c19caa0302048c091135d1be639289a68123075437c8741107a1d5c048470183ba315237cc74103aa1bde41e87570692042a0b8c171135d1b6e364851a831f30fc62e818e8acf303c58d8a450c7e1b6c2b344a38496091c28d44518096200a226c0b701ca3502060c40b089a114425180c11bd91bce3a680288d2f111443086968dcb04fc4344349818e1d5c3ac853d0692010a33bc0b70639103e327867680f7193c336807b14e6103a370cf63017a2d2439e86e08b6316c46eb44b5859a12d2370c33f0fdd182e2b9860a8db30efc4c38a868daf01a426f46d18e72325c50246bf880e138a357c50909bd1a7e20380068cef1ce4207429f853e3d5a1a4c3490a7919c62ef8ce8893715cc357840709350c2e05b830b0135023e1e2808e8cdf076c3278c1c8c1b175c681860c8cdb102c639463781f61832317caab0a72372c00842cb83020b2a30dc18b0a2d139628f84e48c17101c63946038bca1a0a2fcc8fd176e1d2c18e83330c3608422e0c265178116d62ec85db015d16a6327840f18e9164e16a8011077a0ff22c6c51d13c915c606f8b831c29124e4dd899d1dd2160c00589ac8647124c21741f388d610ba012c025064500ae015802503e500ce012803288cf00ac0128466846700ac01282328a370094015851a828f0094015814681d70094075456d805620822aec02b004a1b621fac02500560fd22a2c02500562f9229fc02500561b5a29dc02b004a330a092c02500560492292c02b004a3012094c02b0251148e012902084bf009412f45178056009465b44bd8056009425e4169805600940b4414b805600940a54009804a002227fc0251c2d04fe0158025027d13a60158025141113360158025140d13160128bce894f00ac5d2449f80561daa002c02b0009124e0158766892300ac01289f688d70094015878c80c700ac012806288c700943b74445804a1e22025c0250095110e0128784887f00943b6442f804a1e021edc02b004a2b2a1e8c6c10e850e762b6839d0ae10f2e2fd895e8743177c2f08dd48607005427b40f78a2a13a421087eb09ee17847e940d98f1e147c05e83ca806316842d28010805700ac463402d8c8e108428a80d8805700b4018843f116a00ac40e83d1117603dc45984ff060503de1e888bb0056207421788bf0c8610fc45a802d00620e84467800b11720f6c27585030e5e03dc45443a1887e1c9c45a40f788ee22ba015c43f116a00ac39788ae80570f4422188b30f3e10bc45f8643087e22d4015802d117613fc22288ad1ace0cdc45480f711560b141d0800d079d111622188b30f3e10bc45f802d19de318c45444438f3e10bc45f8643087e22d4015802d1ca211dc45588a907a222ec28180f6860713ac39383db0606233a21fc8cb0e9a233c3ab83d1085e22fc2898643149a1ca445782dd00d639542fb8618885f231c392842f119d10d61098f48885f1d34465440f983a07645a443db8b26160c014875511750f463ac88ca8787176c2ec81ce86e725f42a68992843b0b341028e79066639dc6d4842305ed07361e1837315362334096412384c6096c096812308c601620bbc06f00e2074c1e8417193561d5c4d64159804a006c63d803e804b05c40ac80250e4e2382012c02511aa298c479417182b2009446a88f306761ca446c4159881e23ca03ec4210c0501ee284840b10f101e60ee84e3081a1014003844480bf193c0ed82f50e422ab43c7405d824e016202dc28302e101265cd80b6808f01dc05b4025804a23ca022c52117922c040bb8158804b23dc21f805b00ba011c02f80450092009439288ea80ef0ffc26e402591e60094023804900b6017402f804500ee224c0e681b700f201ec319843480f7011c02f804900ba011402d878300f601f45f987c310da23dc3ab88f104ca1a243854079863e2c4c19888d280ef073403c83db0c7217540db821700f601dc03e88f314da189415581e90d360d8c46f810b00d636443a0875511c2234c26688e70662371c583821c80f3)) (q (ReplayFast.packedGroup 6 0x2f1c27d84270c2a067c18e8ac3020e0c2c0968bf684830cd4166800706de0fb2057c20b10ea29bc057423d8e421e3c17687bc845f10dc6754015859e0cd41df836f150e005418b4207840e3f4a113c51f00ed0256214809481c715d411e4091812226b203bc07701c5076632781d8842f01dc36b4203866a29e47008cdc836b07142bb4183855a060c2598010824733ac18e405d84c2096c091801108be301c02e41818a3e06047b141b18c9e076c20f857f048105361d884908133053404c418985b606d20adc7470c721754542810b0e9a393a085c03f13c902d631c85d5151602d435081b0816b0444066840b0c7217546f6851d064a2a2c0858d0d18ea056c05a830882b718e4205811102162adc20d815b044e06220d8c58d1bd9065e1178266822318e42ea811107061c8a0adced1081618e42ea8a8b05be33a42508f74822318e42ea840b0ac5042e31c85d515161aac34d89e4819b176c06640e389ba137c20380b500b1018e03183b881c300cc4b04099894e171a035c0f10eae1c0429e403b86fe129c2e440338066256c4b187250e9a2592019c5fb006600ec321806b149a11041a3406b82b62d5201dc9630d3a00ec03583a312c901ae1e5874100761bec019806b088224d2035c0f10df60264170895112c620f44ac80f112ae00ec10b80331206222c289842104be13cc3fb88370b02038457d807f0c9100ee4b1803b018e33da01dc03312062544118895512c603c44ab8649007624d43b485870f9500ee32a896312b6292c289874d0e4a135a019c0330076258a019c0330a4201ac39b403b8e661d345898f1e8067258c3a68f1f1626258c3a6895102162554078864912c61d5c4af8345123a0aec1a18935063e255c079888b12ca038c0828959038a18cc088803b069e10c40cb838707120bac0d884cb07f210bc01987a90f821f1c3e6883b0a62085409041b192c61d5c1a28343021604144ac895f123a24d40e286330be62544078864912ae21243ba8f1f167e06c44a9419792c61d5c08283b2807703c41a2891d068624d418f803b12c5044649a894f08ba19ea085c23103620442035c96302161d344b28343126a0d1448e875712b2065c34e8f1f0bba01aa0cbc95f12ba1704759410b8a42065c290874d0bf60d14085411180162d52085c10b1516102c1e1403b8e821d5c4af8f1f0fb61dcc3eb87f518b602cc3218a15042e00ec0828959161a15dc393895d03d22fd44a9403b8e823c7c01d820312b100ee3ab895f05761d0478f82170c662c34111895d007604445aa40898a6214bc044845908aa1512257c5dd161d123e0ed8a73000e207a00dc01b003e088a20fc5b51d950f1e22a85530a5d07660ec8c1c83fb17842ef80af03f90e8e289842109e60cf63a2846486273a4c0b041798dda1bbc74b80110c3e33c40bc84fa85f3023c16ec429062613ea135ca470e85053e04481410241049e22c8455048e0c8a078c759007f049c289803f151e053a01fc127007e03c41354195984e132c3ae40e987f2320a01fc03f1e620654074893085a7052c217428f87d600420cace51051d03a6074863d032a085c02182d312c6049c28585fd14d50b5e235880c85a70bfc147c59f01d3065401f826b024e142c147864505ba1d8433980e91636291430b85cb09bd0a3e093826b032a09fe02185f71636173c57e40699dee01a20cac19504d700fc79841958b2e053e01f8c90824f366c01fc27f007e0be43aa89bd001602446c8891705a61d4c4f0826b149a0c7c19d8e55066e24c44a5853d072a263428287691d5602ac2c0881b1c221e9c3bb82d701ea39145e180c9074a0dec1be831d16d625e201fc753032a272401f89d305f21d544de800b13c218b40a786c10d9a1b3c13f82ff04d62934289833b1caa0cdc2dc8979077e0b5434a8e5f194e2ea42fa8261199e1064601812714b60a3c2378680829f053c13fc03f1de9053e01f89d31f3e0be401f89c913a6278431681950eaa002c526831f067a0cec19b89171262252c5b682bb04fe0e544c6814f10ed09fe5268e55063e144c3aa85b11886023c2478e110822106427880b7063a07a410f8a270c2509ae01f8fb4832b00fc4e981950a263e7a0cac03f13a60be439b819506763bca0cac03f05f21d4c13289d3032a2a5c779403f807e359c3a982f918c6402413585830b1509ae00585dd0dc6188c310841f08361b2c095c2a304d500fe3a982f9007e1104095851d152e3e0a095c75505f21d4c01f8441133e0b4c4f0800b04fe3e0a01fc75505a6245c3a989e105f2252c1d183c7007e186409543c788421d4c3aa8e531d7a17dc3a2822d00850e8e3aa800b133e0e8c2a583950a3a1d4c17c869b0e5e258c1628047141e162a1d1c755137a245c4cf850300160e8c169875313c20be42e18f83106e0b1413f87c31262010c29e89c90b1612bc5b685dd0dc62a9c1e342f98c86274c779864313a60be47cf42fd8346084217cc2fd0e66194432189d30c9627244f08655126218ac3aa89bd13b63c4c2c58595059a21b443988450eee17bc0db8ad905f20dec5e18b43122d0bf632186550c960d7c17e4695877e1ae217ec7330ca2278432189d30caa192c3158755137a0bf436086cd0d9e16e44bc83bf05aa1ae4466844c8b7324c44a5832b13922db415d834f06fa2ebc47787db0fae) (ReplayFast.packedGroup 6 0x1720ffc5e103fd0c2603682ac805f1754017418381be060a09bc0410c8e04da0c1c2050e3a0c6c39080b7084e3a3c0c184fa82e315240484137840a04dc333817119ce2d6a181c641040a3b0c544872102fd0be639085e1041a177c072831c801b003457542ed801a396a0d9c00d03650b66006849285a300342b84025801a0092165c00d14250b2600683d2858b00347c742a1801a174214fc00d06c10a460068f1084ff00347a94265801a3caa12dc00d1e49094e0068f26847f00347a74231801a3d02114c00d1c9d08860068d9c83cf003444d41d7801a0d2a0d6c00d069906a6006892e834b003444e4189801a1d8a0b2c00d0a4d04b600689d8822300343b2410f801a2672082c00d13d503ce006898a81e300344a440d7801a2452063c00d138d03160068656818300344f640b3883a1064047867680ff00344dd406d801a3cd2035c00d13a1017e00680d712c101161ff83ee807f2a1c70082d08067003444e897713b2047c08c82668053003427082f705f60f9c0d481d71fa603941a54027871a094c36e400d818204b403f8033001a02cc013803f008a144c54780c100521bdc6ac8096808b009c02284c901890116013825b008a03144c24045804e01140bc804504b63f1a022c25b004e0034014805f195a0114019807f01e2003462387f70fb200fc06380430a7a1f4202fc02700fe01b4728827e808b009c0788477008a10ec58140279f86190c631806b0122002c01f802706ce06b402f406b8a5201ac07880f3072a079c1b940f380d603c46318edf0a52190c082807f01e60034059810f131225f45d8890706fa064c39385c3055a20fc16285cc821f318c01f80f10a5200cc079874d0052268c3938164820b00fc3a68033020901ae72880c100d63082086c1690a6d017e0068033005203cc02f80b280d70304014803301e600340598c630222017e114893b1212248c28889948067043c019403980160242019c0390066192c1a0805f03b62ddc01f403980fe010c019803f00d60882019c189021a03cc00680b304b6270448881a500663d84118892900fe273413289cf0072203a118c34114c61cbc4cb41a5821a062412d89cd1222270444a80f301e200340598337034a22645318231130a08fc048803f0a9a2bec3ab883304ca273c344813e834b04344e0803f021a24a40c489cd01e61d5c13289cf034a228a12dc0c10e11069647181a483130624086803f05da043419b8a63098e0d7a115c78f16c210641658a4082130424433410f8182043a104c1910c35043e0868323001a00a4078810d0e2a2e4a05cc0530172043a086c10d007e1d5c6b38440821b00fc08686f283c7198c2518660821b078c086892301e600fc3ab899b01e200340598741075a08ac1668d671212082472289a30fe6291c5638a0f04c908ae3a08b54821b00fc00683410e9a00a41e7810c83fb1c840fe420984d2009a079c0f101e6264c0f1c0c1045103ce01f80f301e2096a079c291041203cc0f180f1127e249c03f89b9001a02cc14f802918b61fdc3ec8baf045600fc1a489b2853f0a7c148820901e6078c1a38179862605e417c874a83c7078c14f833702190a7e060802901e21c1c26380f1018200a460b80f11366003405980c100520eb41048291124e0cc414f893f06fa071472b82bb203d0a7e10480f309621102148c29114c600fc3a6833b02590a4606080f10452264a104c0f1007e082412dc70b13690826078890d007e0624036899303cf1d3411441a5801a02cc72283ad03c5036e0d280da83c703041564189806603042b0415b82b610040f28370801b003401f412d805204363948032820b1bc4014400d801a00cc3a6856081c7096c1b883750e42079436f8a0b07d20c0a03fc757007d003603f800d01c60b642b2803e81c70034013803e801b0034060c74d007d003603f8e51007e1d5c00680c1020a16cc13280e304520a82071c07f05aa038c39181050bbe16cc078850b01ca28dc27b8eb11889041601f80f101c6030403f82d50e4600343ab8e510a3a078c03b8053020a179c172810d05d904161c986a904b60a4414f82c8818300fc03f82d50e4600342ea8349104e147432580c081c70b5450f8fa300fe3944082807f05aa00fc071800d00520d3c096870913820624494412d825a116c6a781e6831300fc3ab89cf04ca070c4e6412d8bca0622082c2d51dc501fe01f83090eae03c4104800d064201fc508874d0eae0c84082407f825a0bb403f874d061600a2184c12d0b660bb2096c74d025a003437b412d81e200343ab832100fe0244062812d04121d340148309142104b628980c500fe2c7c62085e31c22039420b841d064a01bc1de812d1b5d0c96078874d0b6d0c8619d8a63007e0c84176432396a600a2190c33b00fe31a41028d8900521c9c185897c86131c94184430b807e003407880910992318c06289a30e4e19944c9893b06e61da2062c64318d20312184c03f0eae099407889b5128627342c3854d0ed224446c880f1136a15343b48911007e1d5c4e789c11d66402449442ed8e9a308216fc51706420f74814838703e50b6e24c8078855b00a44f3426788b211541914077969201da130c6c9201d01e62718079081a181478240a78712029c70f80d484bf0b5458f8a0f0bc2177c1f580e51cea0c72083c0df05aa)))) (q (q (q (ReplayFast.packedGroup 6 0xe14169411781e20d3c264807f025a0694125824d0922131421f80ad070a08fc0898117069205c4012834307be11c480a8429059607e440c417b86ba19ac089845302e1025612d827f059a025204dc12d0d1e1a442f4810b076204e4006834f04be09fc14080f104a6026c73c8e770c82081422580e70c020e3c15580e48137132415683ad059a0d3c03f81a50d0e06a405782c901ae0cc40bd87231dee177c07285ff0022083418c826b0a961cfc1bd82f11856026c3fa8113184509ae57d8837106a20cc40a87b9148e1d0c32e84d106ba0274329417b8a9a2bec41a883302f609aa008c34104560042159c54d1a2e2bea057c2cd066a04ec1548d8701be2d04057428184fe0ab41408253075a0a3c3ea877906fa0d5a0cfc31f065e067c06b4281855a0eb432e827f04a60ab4140828f80fe2ffc5d780d7030606a2140c26b0fa909d607b82c484bf04e412d42318ab209d204ac58105b21c8c77b80698bbe03942ff400d8bd2042c079813907621a1c006809500d2096a0aac72500d501a615683450e7e05540af809102fa137411883491b7a062c28684fb186e109c0344231855a12ac11885390502004428684ef09da0a44246820d187612941868319050e06b2118c34104a502461a58f99012105f65ea8b291f8a0d220aac2ad04fa0eb41a2873f06f6138c26f815506960244089817d0a72094c13f850d09da035c11884a5066206a20aacbd509122bfc1a48f05087a055459c4095868a1cfc04a8e3883e717842ef80b08337147c53e418b8e4e043a08acb1f04be178417c85df045604cc2c94095855a01e6393860b021d00362f480f302720ab41d8807f0b0e01e413e800d022a0ed43a188890eee0ab41da825304b609fc0c580710852025458181a901ae0acc63f411581e601e413e8139022a12740c5c25304b609fc58f81850bbe178417c828e808b1c840f284190089045600680f30272045412d41678322062c0f941158bd2042c03c827d00fe04e4156812d07621a4434786890d0e059c0cd8115053e052c129411580fe064415685870e86220c44387cd1076171416b807f055a161c08a853083371a1c0b38587034a10fc24883b70e86221c41d84bc82cf161c0d2854b0aa21cfc1c5843f06f612440b383b7031614e43a181f90ff9003609c82ad001a03cc03c827d033603ca0fcc0f1063e099419583030351066e129827f02973a3458f407980fe04e41568587025a1a4434781a5075a01e444187430da61b5432e865b033604361ab835d01d6052a03cc139055a0eb41a7807f0b0e17a4085812d07621a4434387b90f9a01e432f872901c20434298811300660d5c393819d06fa043c12d82c301e20a1c39085df06a504362a5852b0e7e0dec1ad407982720ab403f8587034a04b4347869102f6215c3e6834f0bd2042c1d886870cd614bc125824d0a96154408685370e7e10fc1ef811d06aa124403c849d000e0d3424d417b8f9a161c36986d50cb607e42a8817a85870ab4393810f0ace096a0fcc6d30daa196c299811d023207ca0cdc7e90f6630fc0bdc537087e052e08e849080f30ab413e83ad0d221a3c34485e900fe06940788727021e05142a88445085e1f4c0a587d70f722ebc1ab8f3b0352092c32e824d03f21d0c0b4888907be096c13f877700f20c7c1eb414b855a09f41d6807f0fea220c62482910e86035c12d8bc902962c0c0b3842906e105161d6814511061d0c32e865b06ae0b0c29741458f721f341ed8356827317a403683b080a30e34036868701e20514028807307610446050832080e70f146da806f00e60b3401c86eb1f5a1c8c2f180e5089a0c741518d450d020d7c02a848b02721cfc178809a80a33c4c02885a302210516036838d01e2042c34383b100270584166803900262334621847f01ca026c2fc84fb02f6023c1df8747095204e4029844680271d44166803906261ba4433874719e20514073831706660bf41088203002e17940d5868306be01540cd801302110c4e0b0874b011e0b3462187230bc6039467942dd811e1bb418982dc871b042c1c683a30e9e0ec609680970d12031a1d1cadb01e10e564098afa83fb17842ef82cd066a36fc38e81fc80cf0c4c64d874b1bc2019c008438d84d203c2107c12b041e19fc34280170d4e12ac1af4255807216c43058509011e01dc3a586a902c22eb412a835f0bc619fa193c0e1064e06a207bc63f01ed07f62ea81fc84171784105842a812b190410280948553361c154813a81b3142406c40f797f203da1bac05717290c96376832486e714a42be43718a5216da1b3c5290af1004e2948012847314a411c43618a5211ca1afc52908dd0d362948474827314a409c40918a8e02421a5c54101210d262a18090826704cc04843478ad602421a2c56501210d0e2b48090868316ac048433f8b36024219dc59901210cde2af80908457169c048414788da0242015c327028d007600e802a81130074044401b8036148a0e1c6c50385036606c822a82ff0b5436c40f7805a03da03cc0b702fd019628c8064802b077403c400b80160052192c0730849075605b81d485df0cd4177432387221362010c02107e9007e00f85448643008429d431b80ae2a92185c64708710aae2ef8e8e83a70b540e94263855617c20ccc6470331060e19c818283630cfc0d8405d84c6) (ReplayFast.packedGroup 6 0x175431a862e806f0fa4629403582161d6c001400d8ea209fa001c687001a031c02582ad006a042c001803705410226396806a80af1cbc087403788160134327866f03b2033420785a90186093c307873f044e30dc390861701f600dc1df80db06f101367ed840b0072142402b8eff10f201340d682e5089901362848b030832073a004c2d11791000e006804b055a00e4096803500d604c404b868d0d163f6c03f80f30a9a1b0c0d282a10e5a002400f80d7058a01340c985890b0a022405384d11022205c40d8a4f109a1dcc3d387df0eee20d400185c8814f00e42c2858901ae03cc2a681a50152065c21784430fea1ea4235880110ae053c1fd84590a69022601c80f30a9a20a441788150eee065c268404d80fe03cc2a681a500c60acc41a87cd0281007e03f80390a9a04b403580970d86145406f818b0b02058416882a9009a0f140d480f10c6213dc20884190166021c05b81e9033e184c427885305761f5c3e687c917be14bc10f8459003d002601a82a100960ab401c812d00d604c404b8fdb00fe03cc2a68009014e062c06f851500721b0c0b082d105520f140d480f10c6213dc2088419016602dc0f4819f0c26213c42982bb149e1f5c3e687c909aa2f7c044821e814f01fc01c80f30a9a035c16284cf149e20d4031cafb00fd002601a806b0e5a0a84006804b055a00e40968131012e1a343458fdb00fe03cc2a681a50b0216242c2818b01ae0b140c984cf1022205c40d8a4f0ee61e9c3ef8777106a17240cb884d00071c143818003022a00241c48acc8013035c0c9806b0e5a0a8415680c701e204e416681a906622f0c72280f506f60e041d28063019209f418e8293007e0842001c2c501ae139c085812d0d86031c03f879b08d6000c05380f102720b340d4825d066239140f8827d043e0e940fc81b70405000e23588050f36065c06b819309ce00e4079854d001233bc1968af701aa03e400181590432104c309400981ae069409c80090351065e06b80f3034a02ac0548139085e06a4235800984ba00245e1418b8a2a037c099839b009a1bd4047874a82bb18c40d4414f8a5a349c0a741418a5e14c422c83fb028211420adc52f18ba170a098c04b061104be01c854d0b020584298852f187e0a4c08e851a806b04c400680c700960ab4343810b025e08ec31c803480cf0b740334035806a175401c8609113e02dc0d384050806077c0298367145500d62ea863b04be057410289f10c0e1bb41f182bd011e02dc01a831c825f012c156810b026203c400680c70baa00e403f8687025e18ec12f821d0c12181c0cb81b707e20bb40ad827d06fa02d4079820705ce1534529415b8c76175430384091c72056a097c0e100960ab4085813101e2003406385d5007201fc34380b50c7208ec07982070c120fc42a681b7099e206c3ef8d8d06f60df439f812f04f904c600680c70d0e04c43c78401047504c600682248097098c0068155009603c406381d5031618e40984263801a0554112c89f018d082e167889e840f0b1403e810482af0b3c1c8838b012a0dac0ab8366828b1d040c4412f8c12181c40484950e7a0d9c029815703be069c1bb404b801a031c3a0804b04fa05542ea8b1f04fd01c603e80d68097075400680c702aa081c079874100fe04b40d2825304fe05140388483009501c600680c702aa18e43a0812f001a031c0aa85d50d0e082c3038071113d082e3a08253018e09fc2ea862f01ce0d042ff414585c21754136827304ee09e4346810b012e312c31a862f03be039c0d3820b15860c7c1d28e56825f0694096807f0b0e0512038c27f04a602dc1f1812f1e1e18941318071062239d20eac74103aa06220a2c37d028907560aa800d018e18ec2ea81d50e32188c1128c4b02150756343800d018e081c0aa802f01e218ec2ea80f300fe09ac29c825f0c0e0a4410289f107c602dc01a81d5063a035c1d28b4b17fe09f2135c63b0baa1c7c303842d0609097e2ed8b3a849f17642028606843b175431d8678840f003406380b502a9041e1ca84ce80971564083804a83f30c8c1c8817185ee0bd470080948273031c07881db066610d203dc07b0215015e284840b18e608d443c81dd049e015c1b94133978e13d41388206822b1a34345842e8097012c4318698820f1bec0c440958dba0a9406d406f80de036c0bb40278722351453c8e0105ee0bec1998d7c801b04e412d85e902160254006812d02720ec40138253022e094c03f854d055a161c34881a5020e20445278a470f6e20d4297865b08ae1d0c1da8466820f153413e85e909a2133c1f8827f084218fc04e8bf901ae02ac078839119ba08746be80430982074a013c13904a6042c04a827d02721a1c0138107074a045414f402787160b3c77b8723068e0d0c2ef805902660c6c0138423002217fa083c5e907620034085809504fa04e403f868701e205c43fb883703f2152c08380d715d22e1a106c2d51a4a0eec10681ad0629041e13f810700220eec08a41f980fe05ec06b8afb0b022f2c6c9809a82f72fe413f4171822e20543ec80f701ae02ac1968af70bd6134a08bc4c904e9026e03f80d70bfe032467740958bd200340968139055a0ec408586910d1e01fc04d858105b2161c2c8858f012a03c412d83ad022e1f64147827e822f03c409681a50fce216408b835702f6)) (q (ReplayFast.packedGroup 6 0xcc3fa837d01c20e9c0b98b8701ae06a403bc02d045100ce3088007002a03c4022827d018e00343eb87cd10ae2ebc0d4803302f208843a7800f00e705e437185dd06b200a60148da280c3090c142400f8072043c03f82d9187e0694001812d006e066407780d708c2003c1878b6503c5013e03086c903c500ce003801501e2031c022827d06fa1f5c17381bf038e0ba404e874f012e1ee4003801501e2011413e837d007203841d38357048608fc006807f018e08a401086e30bba19fc39c86ae804309f408c811f023a215c0d28003025a00cc1258115094e1b1c2488021087e153c2424045802a013c30585090b62011471c86bd188201dc02986a901c501163058e390b6214243a7803901260d84022814c80b70b54033404f800e0054087804f0e56015a027c00d002a3f6c3a78097018e001c0788611053a016c11482d5163e0efc2f085df07fa33ac18e8bb708c207a411081ad0366071428f804f0f8215da032c5c30b7e096425d816680b7016c23e8a0e80b70a7401c805b0b661b8c2ee8da3159e083a02dca0f1d9e079406a84690d79015e078831f05da0cac1108d88802b0ab402b800d000e03c4063827d00fe0eb412980150b0e016c44288890fb21ddc5d78c490352035c0ba827e80b70a443a1825b0d82019200ac2530a12015c1a280150522016c12d4065948a2c6c2108bf91d1a039c5728acf06e203940218e8880b7283c05b814701a9015e15682530e521c94070814b00d5012622c8457004900a662180490e4500363a8875b001a094c014804797f2096a014c5ad04a6328400685070ab60204003856f09ba0fc404e8029008e1604156809701e2031c06b827d065a0df41d682e90fb61f543eb8a15148e1fd43a183d70dfa1bfc2f6404782c613ca01bc339026d00a62b7851909ba0ffc2038c890b5a011c71c873f00ae01cc05d80b100f20194049805b00520a3414484bf067e0d2c2e98037020604042278f7d0189015e26e83ff080e015c61b8064810b175458f407983e62c7a02dc73f00b6074a039c19b0da238ea032ce3903ca024c658873e80af30dc02b815f0726361403b4057826a19d40298076802b005426f404180720d8425584ad112d00a612b843302ee08e200ac09102fa1372003c057059a00a400a80070e7a101c466847f09c5005602b8029059a010400a80650e72283c7ed801380e6004a032c2cd0e7e04d435480bf05f60bdc1998fec8083015c014826904b500a602b82cd034a04e409680030082152c2b78345169215cc0ee807f04da0e5c7fd84b50352035c0c98065012e06cc15d80290e4601e416c81e70b86056c41a8839107e1f3458887770a620984722816b0286146a03cc4b51ff6010c16685090b62019c04280c518b22bc426d81d10bcd00a6020805716920e5c032809703ba3fec0d480c7068a04b416682ad04020eb412d825304fa00a458f40658e9e094c02b82cd00822d241cb874f04b600a42b340418082015c03c8065012e1d442d68253018e1d44156812d0c1631cc1ce83f11ff630b40d440798eb6010602b8041017a036425a404180fe000c09681a501ae064c03c809700820dec1c8800704fa03ec30582ad021e0b640f38039002a031c0c7814f035206cc0678bc303021fe43f9819704f6129c08e80cb02dd010603c809700fe035c0c98003025a015c0d28139031200e400a873f018e010408782d903ce051413e818f029e06a40d980cf02fe02740c081971c8a1fdc3fc87a304f603d406584a6832f0eac2b684a7178609ec3fc41818b8e21bc591417f8e7e0b341ba86bf0d75053e02b807903120ccc0a7414582fe300c1df8b6b05462dc2020c2cd0c1616c439185090d76023c26f821705060a2402081af0e8a0abc0b040798e9e0ab40a28079000d05163a7873f0d6202fc357825280cb0e5c1cc806481b30514003405780ae2d241cb80e10e5e043c06c8723054200a62848029148905362d881ed0d7a058475e8fea80af038402b8509042e3bdc1504029850e00a200ac1dd0ea2005416d8323017e29cc782873f081a18da0a2c40709c904e609c814503520cc406b82f3017a12d428f828b000e2d241b64145863e04e40a782ad028a2d24166814d017e01e402c414f828a2d24166814d017e0164305830b1fb5053617b869f09c505161cb8ffa8273017c3708326826316242484127875e0532049c6bb024d010630587510b621d3c0428509163613d427984190c2e024c02081cb0302001c4468dff1fee1402049c50909ea13cc20c86170e9e2c6c06087510c1616c403f80c7012e04b4001806b03521b0c5768ca505761cb4435887301e2038442b8777017a001c0738a3101ae2e3c722880b06a209f2020c0530262024c27a8c950c2e01042d780fd039607ec15f82368263106417280411189024e3a28161057e11940988251012504c60b087490e8a0b04232809381262b7a093c0591692137c0af873e822b196400181a50cc2049c33140fb8b76051206ac3ff0ce103362ea8ae680f701043278d80806b02d403d8fda8007000c01a82528007042c3a8800281870cdc1a54035800600d420e85a10a1e13ca01ac10b0006030c001803502161d441d880cd0baa1f92066c0350006042c3a8857b0006042c3a88035076230cc12d40c38ea20ab42108154814f177c21383ee8097) (ReplayFast.packedGroup 6 0x3840048039000e03cc041807f0a9a031c01881a5005601b425786e30bba025c13e83a7009e0c9c0d481b305761084026830703d204ac2298e0b0cfe015434380171d9e16040b0852f052620a4415882f0f862c443bb82b70251005e58c8ec1002e0d7a027c5dd0dc61084567402b80121d3c096800301c2002401c800701e6020c03f854d018e00c40d28097008609f41d3804f035206cc067811b00420dfc075807500ca20e4419883f162204fc3bb86c7005501d62c2813080430aec13e83a7025a05cc41887f5049a091c0108c22809f038413e83a7007215340d2802d01ae064c03a8107031e2bec0ad83f9106a115c3dc87cd10ae0f6c027810c80eb00b402f8421007216042c485ff019201d41d08acf14861b040f483010fc2293c42b823103c501d6730874b045a0f22021c4210012001c1c882cf008601d428a809502c20f0415286ef1a8a04ac74040958a2a0b3c1c88421007237ec09984f90bc20374730862902560d8c36e8cdd02a608e203ac2cf03ae05c2021c2cf084200b40ff87230bbe010c19e84fa8087326430b831b06c900c611482cd01060254021879500d6001c07982d9001200e403f854d006206a40d2800b000604b413e80470e9e025a023c6c30dca1652021c047001208a400380f3010600e403f854d012a175407982d9006201fc31c8075058e015412080d702ca010c08383f118b102567ed8229004e09f40048007010601fc16c8269025a0c2c3a781a905c20e34063803901e606cc08d809501ae07f447e40958a9a041c1fb854d0566063c57d80a109d2322c41b4093813a06dc26888470bdd021e0d886390706227a041c751001100fe19981db0426361c7a4400b859a00243a8800707220efc0058c03150e00fc0fc820301b60a8c117831c8103175c371802f0cfe04ac6a64079805e1acc24740418416002426783f1113e1e3c05380410d66122c11e873e808f1d3c0044027859a00240038391077e002c013401184620442004c00900f2096c0418252801b06441c083d88013003400380110012081c12d400984b6003403f800701e6011c2a682ad0b0e01e400886ab04fe0204078876901ae312c31a8791036e0fc42678a4f106a16fc25b8727021e060c0d4832b0012021413e4081855a096c079807f0a9a161c09681a50d56312c31a85d50f22055c1f8827d099e0eb44088a470ef21edc3a183c707b61b54369810c808f01e4008827f04b6011c129404b8aae11ea023c89f009602dc1a080e714dd00460068007055a00441628105008e0a42008c00d00fe001c07980110a9a0ab42c3827f02aa094c04080f10ed205ec06b4081801a01fc156858700f2001c166808101ae07f40c18b1f015d020603f80f30a9a064c1598063020e056c04e883507e2114c3e680a70c7e10842988ae302260d4a008c01104b501a60ba81a88023001c0798079001a004408b8104802301e4006800701e60ab403f829104a601a407880810f421fd45fc80f100fe035c04d8c490456004413e818505f20832040c0c701e6293c3eb80f71e2e035c19680ab158a2bdc0d4812503fe0f942ef808680d301a4040822b06822a0429c863f0c4d020616680690e460be400840699dee0b34034872280f300340c4406f9a2a10bc2ab8c4e801b1d6c00640598aaa3c02006c00d04a609fc12d850f0c7219cc05b889e808b090417786b3081208d2018c64f01d9003e350823b08020ca2006c00d04a609fc12d800f008a1b9c018404d8842304a022c00f07c21672007c5dd084230ec0074035838a0652019c32d04ca0cac06b80370351003600682530a1e04b41568097018e09f401980f1144606a4148825b07ca10840ff85df01ca13da019c00d04a6031c156827d0b82025c001829104b600cc0d4887f0b0227f2019ce790066112c14d4033884208b4007c03113f900361568253001a096c1a7800f012e04b406381c30351003e210850f13fa07fc32385a5006219cc27b822d03ca33ac07282a719a20de2006c00704a6096c1c882cf00662d3c0078cdd05ea003407e8a64801f00cc5a78391059e0254146806f00b239742618497001e2de411c864703c100ce1c585cb13f90056066861c801f0cec061400d9e9a38046554007801e003400380b500d600d439680e1009a1ad45a4866d1fb5003e00380b504b500261d6837d05ce395c3ea82b1148e0f4438f4007802a1d3c019800f000e0054078804506560cb40d480d700123f6a039c1a5000604b436181e2808b003c0198015008a3f6c621850904aa1a946a3886680a7047479c4045812e003c0608033018e01ac003801501e2011413e837d0072003403f81a5000604b43f886c303523f6c00480d70326182c284901d01260ae402982e5016e1c8c2f3819d1b0a13841f885ed1082212c42a87df17222b4404f826680670a84007c007002a03c4007802985da0cac19681a901ae1d3c01b400f802a1d3c0068007002a03c4022827d00661fd441a87c1018e025c03c817901021f6c3ea87b7001e1b8c2ee8359013201cc0d4857703d200a2039c20500e5026630881c5044201ca007c85b018e025c0968a23001e06a2040c27d06fa025c0488179010102461d48c928103031c1be82e7038e2ebc0d482e905b2025c03f8149034a00dc06b81e70326026203cc00d00fe001c078804504fa))) (q (q (ReplayFast.packedGroup 6 0x600082a1004208a2000c009001603c401c800701e6038417680270a9a004c04b85bb034a04b4000827d06fa0e9c40c8be9014a035c00287f5106a05240b9809107ae09640d4846b057201bc16c802d054100161be854d149e1ee43e6805306ae091c126824b07b6161429240018012002c0788039000e03cc17680270a9a003415082290002206405580708003001c0048039001603c400680f305da009c11482a10a9a0e1c00a87e10fea20d44358215012e00e42a68259070e03841a7872f04520a840018013034a001444f81e5064a1af400084bb0b9216fc1ea858116ca1c32000c001087e0b7c3ce81270922064c06981f50601001609680030a9a004c0d2802304ce001401584bb07e62fc440a87b0805710fc23184910f5a1b2409086610ff614d2011c12d0006153400981a50bd23054408881b10aa1edc3ef8431004611543f18660804710fc22284630a2e0b7c09384910f761eb4364826103921c3410d85bd01160c02002c12d00060694002802508860ad436484bb0e19005600685d5069e04b4004800b01e200e400380f305da004c0d28a4f099e0fc400e819d113e079419280a706c21acc00a401d949e13442678c150f9a008c5f8801c8047293c3e68c1509a2001413387ab004500a62a684d10b76069416c804b0281009e004875100fd003e007800c8043003400486e318650036004800b000e020c006874f00fe03cc08282c509fa031c07880970042030401387c1054205d406f81a90656071415d821f03d202cc27b402780d603cc08282c501e2210c1508175006a06a2010c0970a0a031c0bc8033005a108407081a90366071415d80210f821fd4435821f04462b4c0f481ef007a368c3bd800308d612e45914021838a210c3eb82eb099617ca006c0090e9e0032008c32b065a06a400d80d6801b002c0788011065a035c19581a901060034150801b82ea3f6a008c007001200e400580f1018e020c03f800d01820a84079854d00221f043fa88351fb6004c03f80970072153412c821500d6009c0d285170042006c22180d70efe00f40ba81a9038a088a013c69307f22c840744021879a071c1c38b2a803715340c980ab003203e456a81c502b1005e00182990259004600480070072002c07880c7010601fc006809701820a8403580f30a9a210c52787d7079a016460a84cf0aba1334190868700060b9c0ce837b06fa09f416a83bf150e300c0e6805d0486219c33e81a10bc607a4091400d8012002c07880290012020c003800b01e21d3c01c807f01e61534063800d0f421f043fa883510d600440bc810f05b23464665801701ae00dc0d9401780fe025c2a68259042a069408782d91996371c2e180d70976082401b81a9038a088c00d821f007a11ac14a877d070e10fa008c03900fe03cc2a68013002206cc114802d01ae026c2c08062802702b41c488188023038403f8097007203cc2a68259042a184406387410452004432c86e3002612ec3498bd90e220a5c29f4013834a0b7c0c980d7009a00b40f481b5035100460d28003025a046c130851705be11ac0c9801b01ae00b40d4400d812e184401c807f0a9a031c0d28a4f0fae01640748eab182a133c06b84cd07ee003417f8037035206cc5d782bb09fe09f43be879d100e016c01e810f05b2088c3df87c7103a20ec10a825901a21054275400d818e13343eb884301c2003419080110bde01dc0d940118d0e000c37185dd0cfe090c0d081e903d6188c32381a8801b071c1c38d8c801700240058007001a1d441628105010e06c402282a0801b002c0038009001a020c162810501be04ec154808f02c20e6a006c2a10016001c004800d0ea20414162806d09fa12bc37185dd084200b4026830709ee04ac243839f1c16112407f80b8801b0a84070800b000e03cc00482c9001a020c082807f084200b4193874f035209f41d3812d0006031c0d28039012e06cc01082bb019e0e041bf80110fea21ac094401189fa00e442187cd0bda17bc0c6812f09960fdc0dd84e909f205a4046400d8016001c004875100860412005c0090062004400682cd00ce002c35080128017001c00480310022003401f81a9059a019c035874f012e00e4079875100fe15340d28003025a002c361859504fa21b44358047102a215c2c2858909a2198c3308073049a092c22c80a3004900361508011001200343508080801b0024008801701c200e400380f30ea201fc2a680310082204440d8a4f004e21543bb8835064e085413e83a7001a04b400181a50fc6078a013c00701e60024008875100fe00e45278835042a206c3bb80e1002e09f41d3854d034a00bc03c874f14e6035c02f8097027a064c1ec90290075005e070801104160222008c031001200e400380f3034a0b84063808300fe153400b82cd0e9e019c0288027012e0304035827d009e004c502873b027a0dbc01580d7035201d441b8835108a20543b887ff0bde13440dd801080eb0cc415d81930a9a08542e4807515da4074439856d1e0d01d625d86cf0466129c07587ff1dba2f0a027c03900fe01ac04b81a5025a1b0c08d804f03220e0403a80d7055205840c5404f8a9a013c41a883310ae04fc2c481e2809f153410a8259009d01d62a68119046202a402ac81502a1013e0f185171f4100ae19982cd05ee024c44640178542) (ReplayFast.packedGroup 5 0x1064059841d19a606ac0d18603185e12241af4003854200040038083020a0b1403e800c800300243a7800701e600342f48009001603c404b80010106000c35085d7001e001400987c10fea20d44358015004609dc1378011057201fc01c854d04b209f4010837d00d6206404883d700320b9c05283a501ae1f5400e81b9003606a2011c097000e0024005800d0bd2000404180030d42175c007807f000a004c3fa883510d6005401c80f30f8203c413e806b00220ae42a6825900420df440c809107ae02ac05283a501ae00741228026803b0ae401283df016e1cac08780df1c420c740d4815d03d2070410f4015807203c4079807f04fa00541be86590a9a025c0d2801d0d2e12ec24084791aea371c2df84cf030e064c08785811022035c06f87790f6e14d408981090cfe01843a5401d81e601fc13e801500d6025c008807f0a9a00841be81a51032024405584a700ca035c1b4806905b100561be854d03220164056811900a9004e004800b01e20004041807f0006001413e837d00720034350800701e6153452787d70f9a133c75583f101ae18346178453090e06dc29782e705b20cac03d81a8800b28640064003801200e400380f30002020c03f854d012e0694006800b01e2000c096801304fa0df401080050572091c01187f5106a21ac00a83dd04b2206404883d70326124405283a501ae007424f8027837a1e64173401d807204b400183df08b202dc33488590fb22fb400e816d0351008e12382b906fa293c3dc88570f5e30541ab81bd075201243344021842a014c3bc8832800b002400580f1002609f41be812d000600e400380f30002020c03f854d012e069400680050fea20d400a8819012202ac03280d70b020b640bc818a802b03c4195832d0352035c0b6801a800b00e403f854d034a293c3e6885700b2305400283a90a362e44297806b02f20b62009c009000e0004041807f012e003400580f1002a21ac00983bf05aa03c402b832d0c22007406b4013800e002401c800b01e203cc04b8001010601fc006801510d615342f48013077e0b5440c80ab01ae021400ec12d000601ac7ed85951c4206a200ac5e901e600e45278eab01ae00543eb83bf05aa2fb40d4816d1c423f6a00ac0390a9a293c26884cf00b2215c3e683bf05aa0d3c0968003034a007400a8589078e050200ac039002a090c12483790a361932009c039025a000c2a681a506f60e241c38a871806044c1218013106a085400a885910ba217c40a87b3182a133c26880290a6a008417181790a361e5c0fb806a8043099c29a87fb0cd1005633186db0cd1004e01c87cd10ae14c42c08fdf0cc5)) (q (ReplayFast.packedGroup 1 0x5d400586a10bae0012005c0970002001c04182c5020a000c079817503520aec004817900d6057401c812d0316005c2c0801f10d61f341e3400589ee) (ReplayFast.packedGroup 0 0x8580090e9e000427e800d001200e4003800301060b14082817901be))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  intro h32 h59 h60 h62 h100 h105 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,Z929,(R u100 Z1722 100),Z2580⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3881,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1091 70),(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨Z564,Z4016,Z564,Z564⟩,(R Z1343 u25 25),Z2227,Z2869⟩,⟨⟨(R u71 Z730 71),Z4115,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1484 32),Z2382,Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3719,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z976,(R u100 Z1780 100),(R Z2641 u123 123)⟩,⟨⟨Z425,(R Z3935 u62 62),Z425,Z425⟩,(R u71 Z1146 71),(R u71 Z1988 71),Z2784⟩,⟨⟨(R Z601 u5 5),Z4037,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1376 32),Z2265,(R u121 Z2943 121)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4131,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R Z1531 u96 96),Z2413,Z3433⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3775,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1003,(R u100 Z1839 100),Z2680⟩,⟨⟨Z468,Z3968,Z468,Z468⟩,Z1193,(R u100 Z2043 100),Z2806⟩,⟨⟨(R u6 Z638 6),Z4056,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R (R Z2323 u105 105) u125 125),Z3211⟩,⟨⟨Z856,Z4147,Z856,Z856⟩,Z1575,Z2457,Z3509⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3816,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1045,Z1883,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z512,Z3995,Z512,Z512⟩,Z1269,(R (R Z2167 u105 105) u122 122),Z2841⟩,⟨⟨(R u70 Z677 70),(R Z4074 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2359,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z894,(R Z4163 u62 62),Z894,Z894⟩,(R u1 Z1647 1),(R u121 Z2529 121),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,Z937,(R u100 Z1731 100),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z373 1),Z3886,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),(R u70 Z1938 70),Z2754⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,Z1354,(R u100 Z2251 100),(R Z2881 u64 64)⟩,⟨⟨(R u32 Z745 32),Z4119,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1493 32),Z2386,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3737,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z985,Z1789,(R Z2646 u123 123)⟩,⟨⟨Z434,Z3943,Z434,Z434⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z2788⟩,⟨⟨Z613,Z4042,Z613,Z613⟩,(R u32 Z1381 32),Z2276,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u65 Z828 65),Z4135,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1536 32),Z2420,Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3782,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1017,(R u100 Z1847 100),(R u100 Z2685 100)⟩,⟨⟨Z474,(R Z3974 u60 60),Z474,Z474⟩,(R Z1214 u96 96),Z2117,Z2810⟩,⟨⟨(R u6 Z648 6),(R Z4060 u60 60),(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1423 u96 96),(R (R Z2328 u105 105) u125 125),(R u128 Z3247 128)⟩,⟨⟨Z868,(R Z4151 u62 62),Z868,Z868⟩,(R Z1581 u96 96),(R Z2461 u64 64),Z3515⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3826,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1054 u69 69),Z1890,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z521,Z4001,Z521,Z521⟩,(R (R Z1292 u25 25) u58 58),(R u59 Z2189 59),Z2846⟩,⟨⟨(R u7 Z691 7),Z4080,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,Z2363,Z3318⟩,⟨⟨Z898,(R Z4167 u62 62),Z898,Z898⟩,(R u65 Z1679 65),Z2541,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,Z947,Z1746,Z2594⟩,⟨⟨(R u65 Z399 65),Z3921,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R u70 Z1946 70),Z2760⟩,⟨⟨Z579,Z4026,Z579,Z579⟩,Z1362,Z2255,(R Z2885 u64 64)⟩,⟨⟨(R u32 Z755 32),Z4123,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1514,Z2392,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,(R u100 Z1828 100),Z2654⟩,⟨⟨Z451,Z3950,Z451,Z451⟩,Z1163,(R u71 Z2003 71),Z2794⟩,⟨⟨Z622,(R Z4046 u62 62),Z622,Z622⟩,(R u32 Z1392 32),(R (R Z2299 u41 41) u61 61),(R u128 Z3095 128)⟩,⟨⟨(R u65 Z835 65),Z4139,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1540 32),Z2425,Z3460⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3789,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1031,(R u100 Z1851 100),(R u100 Z2690 100)⟩,⟨⟨Z495,Z3978,Z495,Z495⟩,(R u121 Z1251 121),(R (R Z2140 u41 41) u58 58),Z2817⟩,⟨⟨Z656,Z4066,Z656,Z656⟩,Z1430,Z2333,(R u128 Z3293 128)⟩,⟨⟨Z876,(R Z4155 u60 60),Z876,Z876⟩,(R Z1585 u96 96),(R u128 Z2471 128),Z3531⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3830,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),(R Z1901 u69 69),Z2733⟩,⟨⟨Z526,Z4007,Z526,Z526⟩,Z1307,Z2214,Z2853⟩,⟨⟨(R u71 Z714 71),Z4084,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2368,Z3328⟩,⟨Z905,Z1693,(R Z2564 u49 49),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R u100 Z1774 100),Z2632⟩,⟨⟨(R u65 Z411 65),Z3929,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R Z2779 u62 62)⟩,⟨⟨Z590,Z4031,Z590,Z590⟩,(R Z1372 u123 123),(R u100 Z2260 100),(R u128 Z2894 128)⟩,⟨⟨(R Z790 u96 96),Z4127,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1526,Z2409,Z3405⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3761,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,(R u100 Z1834 100),(R u100 Z2676 100)⟩,⟨⟨Z459,Z3961,Z459,Z459⟩,(R u32 Z1178 32),Z2019,Z2801⟩,⟨⟨(R Z630 u69 69),Z4052,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1409,Z2304,(R u128 Z3198 128)⟩,⟨⟨Z847,Z4143,Z847,Z847⟩,Z1560,Z2433,Z3486⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3805,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1037,Z1869,Z2700⟩,⟨⟨Z504,Z3985,Z504,Z504⟩,(R u121 Z1258 121),Z2156,Z2833⟩,⟨⟨(R u70 Z670 70),Z4070,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1451 u25 25) u61 61),Z2342,(R u128 Z3302 128)⟩,⟨⟨Z884,(R Z4159 u60 60),Z884,Z884⟩,(R (R u32 Z1610 32) u64 64),(R u121 Z2522 121),Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3866,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2742⟩,⟨⟨Z553,(R Z4012 u62 62),Z553,Z553⟩,(R Z1319 u122 122),(R Z2221 u123 123),Z2857⟩,⟨⟨(R u71 Z723 71),(R Z4088 u62 62),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2377,Z3341⟩,⟨Z924,Z1710,Z2571,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R u1 Z16 1),(R u1 Z16 1)⟩,Z931,Z1725,Z2583⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3882,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1093 70),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨Z565,Z4017,Z565,Z565⟩,Z1350,Z2230,Z2871⟩,⟨⟨(R u71 Z732 71),Z4116,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2383,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3724,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z977,Z1783,(R Z2642 u123 123)⟩,⟨⟨Z428,(R Z3936 u62 62),Z428,Z428⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z2785⟩,⟨⟨Z609,Z4038,Z609,Z609⟩,Z1377,(R u100 Z2266 100),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4132,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1533 u96 96),Z2414,Z3434⟩⟩,⟨⟨⟨Z188,Z3776,Z188,Z188⟩,Z1004,(R u100 Z1840 100),(R u100 Z2681 100)⟩,⟨⟨Z469,Z3969,Z469,Z469⟩,Z1196,(R u100 Z2048 100),Z2807⟩,⟨⟨(R u6 Z641 6),Z4057,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R (R Z2325 u105 105) u125 125),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z858,Z4148,Z858,Z858⟩,Z1576,(R Z2458 u64 64),Z3510⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3817,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1048,Z1884,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z513,Z3996,Z513,Z513⟩,Z1286,(R (R Z2168 u105 105) u122 122),Z2843⟩,⟨⟨(R u70 Z679 70),(R Z4075 u62 62),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,Z2360,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨Z895,Z4164,Z895,Z895⟩,(R u65 Z1670 65),(R u121 Z2531 121),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R u65 Z23 65),(R u65 Z23 65)⟩,Z939,(R u100 Z1733 100),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3909,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),(R u70 Z1940 70),Z2756⟩,⟨⟨Z575,Z4023,Z575,Z575⟩,Z1356,Z2252,Z2882⟩,⟨⟨(R u32 Z749 32),(R Z4120 u60 60),(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1506 u62 62),Z2388,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z986,Z1798,Z2647⟩,⟨⟨Z437,Z3945,Z437,Z437⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z2790⟩,⟨⟨Z616,Z4043,Z616,Z616⟩,(R u32 Z1386 32),Z2285,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u65 Z830 65),Z4136,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1537 32),Z2421,Z3445⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1019,(R u100 Z1848 100),(R u100 Z2687 100)⟩,⟨⟨Z481,(R Z3975 u62 62),Z481,Z481⟩,(R Z1215 u96 96),Z2132,Z2811⟩,⟨⟨(R u6 Z650 6),(R Z4061 u62 62),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1426 u96 96),Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z872,Z4152,Z872,Z872⟩,(R Z1582 u96 96),(R u128 Z2464 128),Z3519⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3827,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1055 u69 69),Z1892,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z522,Z4003,Z522,Z522⟩,(R (R Z1293 u25 25) u58 58),(R Z2192 u41 41),Z2847⟩,⟨⟨(R u7 Z700 7),Z4081,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,Z2365,Z3319⟩,⟨Z900,(R u65 Z1682 65),Z2560,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,Z949,(R Z1768 u36 36),(R Z2617 u49 49)⟩,⟨⟨(R u65 Z402 65),Z3925,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1110,(R u70 Z1947 70),Z2765⟩,⟨⟨Z580,Z4027,Z580,Z580⟩,Z1365,(R u100 Z2257 100),(R u128 Z2890 128)⟩,⟨⟨(R u32 Z758 32),Z4124,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1516,Z2394,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3758,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z994,(R u100 Z1829 100),Z2660⟩,⟨⟨Z453,Z3957,Z453,Z453⟩,(R u32 Z1168 32),(R u71 Z2004 71),Z2796⟩,⟨⟨Z625,Z4047,Z625,Z625⟩,Z1403,(R Z2300 u61 61),(R u128 Z3096 128)⟩,⟨⟨(R u65 Z837 65),Z4140,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1541 32),Z2427,Z3462⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3792,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1032,Z1852,(R u100 Z2692 100)⟩,⟨⟨Z496,Z3979,Z496,Z496⟩,(R u121 Z1252 121),(R (R Z2141 u41 41) u58 58),Z2820⟩,⟨⟨(R u70 Z664 70),Z4067,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,Z2334,(R u128 Z3295 128)⟩,⟨⟨Z878,(R Z4156 u62 62),Z878,Z878⟩,(R u32 Z1592 32),Z2483,Z3550⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3832,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),(R Z1902 u69 69),Z2736⟩,⟨⟨Z527,(R Z4009 u60 60),Z527,Z527⟩,Z1312,(R (R Z2217 u105 105) u123 123),Z2854⟩,⟨⟨(R u71 Z717 71),Z4085,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2372,Z3335⟩,⟨Z907,Z1698,(R (R Z2565 u49 49) u58 58),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3715,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z955,(R u100 Z1775 100),Z2633⟩,⟨⟨(R Z417 u105 105),Z3930,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1139 71),Z1952,Z2780⟩,⟨⟨Z592,Z4032,Z592,Z592⟩,(R Z1373 u123 123),Z2261,(R u128 Z2896 128)⟩,⟨⟨(R Z791 u96 96),Z4128,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1528 u96 96),Z2410,Z3422⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,Z1000,(R u100 Z1835 100),Z2677⟩,⟨⟨Z460,Z3963,Z460,Z460⟩,(R u32 Z1181 32),Z2025,Z2802⟩,⟨⟨(R Z631 u69 69),Z4053,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1410,Z2306,(R u128 Z3199 128)⟩,⟨⟨Z849,(R Z4144 u60 60),Z849,Z849⟩,Z1571,Z2435,Z3495⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3806,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1039,Z1879,Z2703⟩,⟨⟨Z506,Z3986,Z506,Z506⟩,(R u121 Z1260 121),Z2161,Z2838⟩,⟨⟨(R u70 Z673 70),Z4071,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1452 u61 61),Z2356,(R u128 Z3304 128)⟩,⟨⟨Z886,(R Z4160 u62 62),Z886,Z886⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2523 121),Z3568⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3868,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1079,(R u6 Z1918 6),Z2745⟩,⟨⟨Z555,Z4013,Z555,Z555⟩,(R Z1320 u122 122),(R (R Z2222 u105 105) u123 123),Z2859⟩,⟨⟨(R u71 Z726 71),Z4089,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2378,Z3351⟩,⟨Z925,(R Z1716 u36 36),Z2574,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3642,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z933,Z1727,Z2586⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3883,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1095 70),Z1926,(R Z2752 u125 125)⟩,⟨⟨Z567,Z4018,Z567,Z567⟩,Z1351,Z2236,Z2875⟩,⟨⟨Z735,Z4117,Z735,Z735⟩,Z1487,Z2384,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3733,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z978,Z1784,(R Z2644 u123 123)⟩,⟨⟨Z431,Z3937,Z431,Z431⟩,(R u71 Z1150 71),(R u71 Z1993 71),Z2786⟩,⟨⟨Z610,Z4039,Z610,Z610⟩,Z1378,(R u100 Z2269 100),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u65 Z824 65),Z4133,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2415,Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3778,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1009,(R u100 Z1841 100),Z2682⟩,⟨⟨Z472,Z3970,Z472,Z472⟩,(R Z1210 u96 96),(R u100 Z2049 100),Z2808⟩,⟨⟨(R u6 Z644 6),Z4058,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,(R Z2326 u125 125),(R u128 Z3245 128)⟩,⟨⟨Z860,Z4149,Z860,Z860⟩,Z1578,(R Z2459 u64 64),Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3823,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),Z1886,(R Z2723 u49 49)⟩,⟨⟨Z516,Z3997,Z516,Z516⟩,(R Z1290 u25 25),(R Z2169 u122 122),Z2844⟩,⟨⟨Z682,Z4076,Z682,Z682⟩,Z1460,Z2361,(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨Z896,(R (R Z4165 u60 60) u62 62),Z896,Z896⟩,(R u65 Z1673 65),(R u121 Z2532 121),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,Z942,Z1736,(R Z2592 u122 122)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3910,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u70 Z1102 70),(R u70 Z1941 70),Z2757⟩,⟨⟨Z577,Z4024,Z577,Z577⟩,Z1359,Z2253,(R Z2883 u64 64)⟩,⟨⟨(R u32 Z751 32),(R Z4121 u62 62),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1512,Z2389,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z988,(R u100 Z1826 100),Z2648⟩,⟨⟨Z440,Z3947,Z440,Z440⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z2791⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,(R u32 Z1387 32),Z2291,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u65 Z832 65),(R Z4137 u60 60),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1538 32),Z2422,Z3446⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3784,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1022,(R u100 Z1849 100),Z2688⟩,⟨⟨Z484,(R Z3976 u62 62),Z484,Z484⟩,(R u121 Z1246 121),Z2135,Z2812⟩,⟨⟨(R u6 Z651 6),Z4062,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1427 u96 96),Z2330,(R u128 Z3291 128)⟩,⟨⟨Z873,Z4153,Z873,Z873⟩,(R Z1583 u96 96),(R u128 Z2467 128),Z3528⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3828,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1057,Z1895,Z2729⟩,⟨⟨Z524,Z4004,Z524,Z524⟩,Z1300,Z2201,Z2849⟩,⟨⟨(R u7 Z701 7),Z4082,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,Z2366,Z3320⟩,⟨Z902,(R u65 Z1685 65),(R (R Z2562 u49 49) u58 58),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R Z1769 u36 36),Z2623⟩,⟨⟨(R u65 Z405 65),Z3927,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R u70 Z1949 70),Z2766⟩,⟨⟨Z584,(R Z4029 u60 60),Z584,Z584⟩,(R Z1370 u123 123),(R u100 Z2258 100),Z2892⟩,⟨⟨(R Z786 u96 96),Z4125,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1517,Z2395,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z995,(R u100 Z1832 100),Z2674⟩,⟨⟨Z454,Z3959,Z454,Z454⟩,(R u32 Z1172 32),Z2005,Z2797⟩,⟨⟨(R Z627 u69 69),Z4048,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,(R (R Z2301 u41 41) u61 61),(R u128 Z3097 128)⟩,⟨⟨Z840,Z4141,Z840,Z840⟩,(R u32 Z1543 32),Z2430,Z3477⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3801,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1034,Z1860,(R u100 Z2693 100)⟩,⟨⟨Z500,Z3981,Z500,Z500⟩,(R u121 Z1255 121),(R (R Z2142 u41 41) u58 58),Z2821⟩,⟨⟨(R u70 Z667 70),Z4068,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,Z2336,(R u128 Z3296 128)⟩,⟨⟨Z880,Z4157,Z880,Z880⟩,(R u32 Z1601 32),(R u121 Z2516 121),Z3563⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3854,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1074 6),(R Z1904 u69 69),Z2738⟩,⟨⟨Z550,(R Z4010 u60 60),Z550,Z550⟩,(R Z1317 u122 122),(R (R Z2219 u105 105) u123 123),Z2855⟩,⟨⟨(R u71 Z720 71),Z4086,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2374,Z3337⟩,⟨Z909,Z1699,Z2568,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3716,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z972,(R u100 Z1777 100),Z2636⟩,⟨⟨Z421,(R Z3933 u60 60),Z421,Z421⟩,(R u71 Z1142 71),Z1958,Z2782⟩,⟨⟨Z596,Z4033,Z596,Z596⟩,(R Z1374 u123 123),(R u100 Z2263 100),(R u128 Z2903 128)⟩,⟨⟨Z792,(R Z4129 u60 60),Z792,Z792⟩,(R Z1529 u96 96),Z2411,Z3424⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1001,(R u100 Z1836 100),Z2678⟩,⟨⟨Z463,Z3965,Z463,Z463⟩,Z1186,(R Z2034 u36 36),Z2803⟩,⟨⟨Z633,Z4054,Z633,Z633⟩,Z1411,Z2311,(R u128 Z3200 128)⟩,⟨⟨Z850,(R Z4145 u62 62),Z850,Z850⟩,Z1572,Z2444,Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3808,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1041,Z1880,Z2704⟩,⟨⟨Z507,Z3987,Z507,Z507⟩,(R u121 Z1261 121),(R (R Z2164 u105 105) u122 122),Z2839⟩,⟨⟨(R u70 Z674 70),Z4072,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1454 u25 25) u61 61),Z2357,(R u128 Z3307 128)⟩,⟨⟨Z889,Z4161,Z889,Z889⟩,(R (R u32 Z1613 32) u64 64),(R u121 Z2525 121),Z3569⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3875,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1086 70),(R u6 Z1921 6),(R Z2747 u125 125)⟩,⟨⟨Z556,Z4014,Z556,Z556⟩,(R Z1321 u122 122),Z2223,Z2863⟩,⟨⟨(R u71 Z727 71),Z4113,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1482 32),Z2379,Z3352⟩,⟨Z926,(R u100 Z1720 100),Z2577,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,(R u100 Z1730 100),(R Z2588 u122 122)⟩,⟨⟨Z368,Z3885,Z368,Z368⟩,(R u70 Z1097 70),(R u70 Z1935 70),Z2753⟩,⟨⟨Z569,Z4021,Z569,Z569⟩,Z1353,Z2250,(R Z2880 u64 64)⟩,⟨⟨Z739,Z4118,Z739,Z739⟩,(R u32 Z1492 32),Z2385,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3735,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z980,Z1786,(R Z2645 u123 123)⟩,⟨⟨Z433,Z3938,Z433,Z433⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z2787⟩,⟨⟨Z612,Z4040,Z612,Z612⟩,(R u32 Z1380 32),Z2272,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u65 Z826 65),Z4134,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1535 32),Z2419,Z3439⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3780,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1013,(R u100 Z1846 100),(R u100 Z2683 100)⟩,⟨⟨Z473,(R Z3973 u60 60),Z473,Z473⟩,(R Z1213 u96 96),Z2061,Z2809⟩,⟨⟨(R u6 Z647 6),Z4059,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1422 u96 96),(R (R Z2327 u105 105) u125 125),(R u128 Z3246 128)⟩,⟨⟨Z863,(R Z4150 u60 60),Z863,Z863⟩,Z1579,(R Z2460 u64 64),Z3514⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3825,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1053 u69 69),Z1889,(R Z2724 u61 61)⟩,⟨⟨Z519,Z3999,Z519,Z519⟩,(R (R Z1291 u25 25) u58 58),Z2170,Z2845⟩,⟨⟨Z686,Z4079,Z686,Z686⟩,Z1462,Z2362,Z3317⟩,⟨⟨Z897,(R Z4166 u60 60),Z897,Z897⟩,(R u65 Z1676 65),Z2537,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,Z1744,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3920,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2759⟩,⟨⟨Z578,Z4025,Z578,Z578⟩,Z1360,(R u100 Z2254 100),(R Z2884 u64 64)⟩,⟨⟨Z752,Z4122,Z752,Z752⟩,Z1513,Z2390,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z991,(R u100 Z1827 100),Z2651⟩,⟨⟨Z450,Z3949,Z450,Z450⟩,Z1158,(R u71 Z2002 71),Z2793⟩,⟨⟨Z619,(R Z4045 u60 60),Z619,Z619⟩,Z1389,(R (R Z2297 u41 41) u61 61),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u65 Z834 65),(R Z4138 u62 62),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1539 32),Z2424,Z3454⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3786,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1025 u5 5),(R u100 Z1850 100),(R u100 Z2689 100)⟩,⟨⟨Z487,Z3977,Z487,Z487⟩,(R u121 Z1249 121),(R (R Z2138 u41 41) u58 58),Z2813⟩,⟨⟨(R u6 Z653 6),Z4063,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2331,(R u128 Z3292 128)⟩,⟨⟨Z875,Z4154,Z875,Z875⟩,(R Z1584 u96 96),(R u128 Z2469 128),Z3530⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3829,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),(R Z1900 u69 69),Z2732⟩,⟨⟨Z525,Z4005,Z525,Z525⟩,Z1306,Z2203,Z2850⟩,⟨⟨Z709,Z4083,Z709,Z709⟩,Z1471,Z2367,Z3321⟩,⟨Z903,(R Z1687 u105 105),(R (R Z2563 u49 49) u58 58),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,Z951,(R u100 Z1773 100),Z2624⟩,⟨⟨(R u65 Z408 65),Z3928,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1120 7),(R u70 Z1950 70),(R Z2778 u62 62)⟩,⟨⟨Z586,(R Z4030 u62 62),Z586,Z586⟩,(R Z1371 u123 123),Z2259,(R u128 Z2893 128)⟩,⟨⟨(R Z789 u96 96),Z4126,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1525,Z2398,Z3403⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z998,(R u100 Z1833 100),Z2675⟩,⟨⟨Z457,Z3960,Z457,Z457⟩,(R u32 Z1174 32),Z2011,Z2800⟩,⟨⟨(R Z628 u69 69),Z4049,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R (R Z2302 u41 41) u61 61),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z845,Z4142,Z845,Z845⟩,(R u32 Z1544 32),Z2432,Z3479⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3803,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1035,Z1866,Z2695⟩,⟨⟨Z503,Z3983,Z503,Z503⟩,(R u121 Z1257 121),Z2154,Z2832⟩,⟨⟨(R u70 Z668 70),Z4069,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1450 u25 25) u61 61),Z2340,(R u128 Z3301 128)⟩,⟨⟨Z882,Z4158,Z882,Z882⟩,(R (R u32 Z1609 32) u64 64),(R u121 Z2519 121),Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3861,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),(R u6 Z1912 6),Z2739⟩,⟨⟨Z552,(R Z4011 u62 62),Z552,Z552⟩,(R Z1318 u122 122),(R (R Z2220 u105 105) u123 123),Z2856⟩,⟨⟨(R u71 Z721 71),(R Z4087 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2376,Z3339⟩,⟨Z911,Z1701,Z2570,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3718,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z973,(R u100 Z1778 100),Z2639⟩,⟨⟨Z424,(R Z3934 u60 60),Z424,Z424⟩,(R u71 Z1144 71),(R u7 Z1973 7),Z2783⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,Z1375,(R u100 Z2264 100),Z2908⟩,⟨⟨(R u1 Z795 1),(R Z4130 u62 62),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),Z2412,Z3432⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3764,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1002,(R u100 Z1837 100),(R u100 Z2679 100)⟩,⟨⟨Z466,Z3967,Z466,Z466⟩,Z1190,(R u100 Z2042 100),Z2805⟩,⟨⟨(R u6 Z635 6),Z4055,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2317,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z854,Z4146,Z854,Z854⟩,Z1573,(R Z2456 u64 64),Z3508⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3809,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1043,Z1881,Z2710⟩,⟨⟨Z510,Z3993,Z510,Z510⟩,Z1263,(R (R Z2166 u105 105) u122 122),Z2840⟩,⟨⟨(R u70 Z676 70),Z4073,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2358,(R u128 (R Z3313 u96 96) 128)⟩,⟨⟨Z892,(R Z4162 u60 60),Z892,Z892⟩,Z1640,(R u121 Z2528 121),Z3570⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3880,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1089 70),(R u6 Z1923 6),(R Z2748 u125 125)⟩,⟨⟨Z561,Z4015,Z561,Z561⟩,Z1322,Z2224,Z2866⟩,⟨⟨(R u71 Z729 71),Z4114,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),Z2381,Z3353⟩,⟨Z928,(R u100 Z1721 100),Z2579,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
