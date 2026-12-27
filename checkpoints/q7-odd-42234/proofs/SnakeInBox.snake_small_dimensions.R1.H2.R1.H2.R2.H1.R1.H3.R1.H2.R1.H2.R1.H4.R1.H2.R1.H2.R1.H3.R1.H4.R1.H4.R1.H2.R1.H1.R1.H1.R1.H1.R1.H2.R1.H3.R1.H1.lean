import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175177957) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 102264782405656) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472885) (lf 52232641470487)) (node (node (lf 47830836371475) (lf 141303419314353) (lf 47830836371475) (lf 47830836371475)) (node (lf 7315234853) (lf 138550948364346) (lf 7315234853) (lf 7315234853)) (lf 106115691389089) (lf 68725718605853)) (node (node (lf 120409073901723) (lf 141304358969537) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959873587) (lf 139654620758136) (lf 3959873587) (lf 3959873587)) (lf 127008023060679) (lf 436900847076180048)) (node (node (lf 123708011454623) (lf 3211559) (lf 123708011454623) (lf 123708011454623)) (lf 101717107875993) (lf 14027432139) (lf 62129454243941))) (node (node (node (lf 368669) (lf 62129856897103) (lf 368669) (lf 368669)) (node (lf 3837174995301750325284) (lf 105564391079976) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823350956087) (lf 66526963769431)) (node (node (lf 819742003801809042) (lf 2072757) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 9445602264933595545760) (lf 1135030266232520860)) (node (node (lf 6241624093) (lf 9482770506746634698944) (lf 6241624093) (lf 6241624093)) (lf 846777897163456660) (lf 3837283095438648967176) (lf 141302345474209)) (node (node (lf 6644097059) (lf 3178813) (lf 6644097059) (lf 6644097059)) (lf 9150449853405299277976) (lf 6375989319) (lf 66528037642313))) (node (node (node (lf 1204243) (lf 140203907735759) (lf 1204243) (lf 1204243)) (node (lf 128104447385737) (lf 1474612) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117051) (lf 123709622395033)) (node (node (lf 119307280507029) (lf 68726725247036) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 1613893) (lf 69825364451407)) (node (node (lf 6375612447) (lf 3178765) (lf 6375612447) (lf 6375612447)) (lf 855785096552431766) (lf 128107668906121) (lf 59930162520101)) (node (node (lf 10773348923201055662114) (lf 3227975) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103366643761306) (lf 53331750412361) (lf 132506789388457))) (node (node (node (lf 1243008891927830546) (lf 508967238281003088) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11611234467) (lf 123157516910646) (lf 11611234467) (lf 11611234467)) (lf 9371810785588751483038) (lf 414381199000682522)) (node (node (lf 1269787) (lf 141304358887647) (lf 1269787) (lf 1269787)) (node (lf 132503030849709) (lf 136354475212896) (lf 132503030849709) (lf 132503030849709)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 14966841503) (lf 3162391) (lf 14966841503) (lf 14966841503)) (lf 31339638497305) (lf 14698520779) (lf 61029942616103)) (node (node (lf 1368103) (lf 3342687) (lf 1368103) (lf 1368103)) (lf 68723839311901) (lf 132505178579145) (lf 15973843146)))) (node (node (node (node (lf 1597587) (lf 16980484325) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 117657945423896) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697964) (lf 423386749323591702)) (node (node (lf 10256777031044749778962) (lf 8892402629997261095088) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12684992683) (lf 117660629778496) (lf 12684992683) (lf 12684992683)) (lf 141300197744801) (lf 12839492374438441861148)) (node (node (lf 981886983952629915) (lf 141304224751857) (lf 981886983952629915) (lf 981886983952629915)) (lf 3959840787) (lf 127008023109831) (lf 436899747296051232)) (node (node (lf 123708011454617) (lf 3195179) (lf 123708011454617) (lf 123708011454617)) (lf 106115288703129) (lf 14027432133) (lf 66528037642343))) (node (node (node (lf 1417373) (lf 69826438291535) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 119858042454056) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148511) (lf 66526426882073)) (node (node (lf 963870386419851410) (lf 17249018089) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 1597507) (lf 53332690034775)) (node (node (lf 14832345243) (lf 3187075) (lf 14832345243) (lf 14832345243)) (lf 30239992635415) (lf 114912455614661) (lf 8302034753247350751392)) (node (node (lf 11476967587) (lf 3211583) (lf 11476967587) (lf 11476967587)) (lf 33539064487963) (lf 14027448519) (lf 132506789404901))) (node (node (node (lf 5570207763) (lf 16040911023) (lf 5570207763) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 125356405981236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 1117015867454570648)) (node (node (lf 88520954912905) (lf 141304224653533) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 136353804124246) (lf 62125695688745) (lf 62125695688745)) (lf 1459208065542299714) (lf 105784551419033653416149022)) (node (node (lf 4228112407) (lf 3293453) (lf 4228112407) (lf 4228112407)) (lf 31339772813353) (lf 8560262138234951729288) (lf 486445941139456036)) (node (node (lf 99517413499043) (lf 3342667) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026797) (lf 62127843418185) (lf 136905372803241))) (node (node (node (lf 99516339626131) (lf 141303419363565) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550791339) (lf 136351656640566) (lf 12550791339) (lf 12550791339)) (lf 35738356260897) (lf 121510733373595)) (node (node (lf 50031738740763) (lf 140754603065566) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751766697) (lf 131956697071716) (lf 106114751766697) (lf 106114751766697)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 53328528793625) (lf 3162395) (lf 53328528793625) (lf 53328528793625)) (lf 66524816023593) (lf 14698504387) (lf 495453140528414758)) (node (node (lf 56628003282983) (lf 3342701) (lf 56628003282983) (lf 56628003282983)) (lf 95509714830349899919622172) (lf 1080978823360118984) (lf 15839346858)))) (node (node (node (node (lf 40134926082057) (lf 16980484269) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035923583082487970) (lf 126454038577176) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9298023808193998979228) (lf 122609976533143)) (node (node (lf 118207768879251) (lf 811091) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906250925) (lf 126456722931776) (lf 15906250925) (lf 15906250925)) (lf 106115557105825) (lf 139103322218715)) (node (node (lf 1946378261) (lf 141304224555201) (lf 1946378261) (lf 1946378261)) (lf 33538661720085) (lf 1035945575865450695) (lf 141302345490641)) (node (node (lf 1008911880453079192) (lf 3178801) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115288604825) (lf 15906480325) (lf 66527500754985))) (node (node (node (lf 385055) (lf 13503584176538181550126) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 131952670539816) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672815) (lf 66526426767385)) (node (node (lf 18143619751945) (lf 16712016057) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702695) (lf 1835104) (lf 11879702695) (lf 11879702695)) (lf 5033746499) (lf 53332690001999)) (node (node (lf 12684861589) (lf 3260675) (lf 12684861589) (lf 12684861589)) (lf 252231819058266134) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 29139809902627) (lf 3350935) (lf 29139809902627) (lf 29139809902627)) (lf 270248416591036442) (lf 14966972619) (lf 136905372803303))) (node (node (node (lf 5570256915) (lf 140203773452463) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866551) (lf 52233044189267)) (node (node (lf 119309428007061) (lf 1153060608667254972) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446957) (lf 125358956118106) (lf 62126769446957) (lf 62126769446957)) (lf 125907840311491) (lf 123710025195679)) (node (node (lf 10805829783) (lf 3244303) (lf 10805829783) (lf 10805829783)) (lf 35737953558553) (lf 1486230763086635074) (lf 130307766132933)) (node (node (lf 125905692598437) (lf 3342673) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504349) (lf 12396716465226540220488) (lf 9150666052579048063144))) (node (node (node (lf 98966516703378) (lf 141303419363537) (lf 98966516703378) (lf 98966516703378)) (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 292768064666533936) (lf 999920078253801626)) (node (node (lf 87421711769747) (lf 1153061708313116862) (lf 87421711769747) (lf 87421711769747)) (node (lf 864788446912544936) (lf 131956831289446) (lf 864788446912544936) (lf 864788446912544936)) (lf 12027664488512367419458) (lf 9371954918371161129118)) (node (node (lf 53330676293661) (lf 3178785) (lf 53330676293661) (lf 53330676293661)) (lf 94300641436780481776779288) (lf 7315497035) (lf 131407143297191)) (node (node (lf 56628540137507) (lf 3309935) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472891) (lf 5839151171) (lf 62129722662989)))) (node (node (node (node (lf 110512261243017) (lf 139104396091565) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 139648178307096) (lf 1384489) (lf 1384489)) (lf 35738356244511) (lf 999917878962077846)) (node (node (lf 100615985488019) (lf 2072825) (lf 100615985488019) (lf 100615985488019)) (node (lf 8707709976289488486564) (lf 139650862661696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197695649) (lf 139103322218701)) (node (node (lf 4093911069) (lf 141303419248833) (lf 4093911069) (lf 4093911069)) (lf 270245118056103956) (lf 40136939708425) (lf 141302345474265)) (node (node (lf 3422855203) (lf 3178809) (lf 3422855203) (lf 3422855203)) (lf 9150449853405433594024) (lf 5436465223) (lf 62129454227497))) (node (node (node (lf 1433759) (lf 16175194287) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 100067638165556) (lf 128105521160359) (lf 128105521160359)) (lf 96114251522628260181950494) (lf 136903762043081)) (node (node (lf 3246879176145877762056) (lf 68726792364093) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 12819226795) (lf 2031736) (lf 12819226795) (lf 12819226795)) (lf 13356277955) (lf 69825498701855)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (lf 105015642742935) (lf 128107132035269) (lf 6913024067)) (node (node (lf 55528357437477) (lf 3293509) (lf 55528357437477) (lf 55528357437477)) (lf 105015911211163) (lf 16040845519) (lf 136904835915945))) (node (node (node (lf 84672462880915) (lf 62129856946257) (lf 84672462880915) (lf 84672462880915)) (node (lf 1342104577880981547) (lf 109963377180726) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 140200551833759) (lf 52232909905947)) (node (node (lf 7969822190145161576596) (lf 8523726910) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11216124835161333678124) (lf 139652607492186) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 125357748953282) (lf 140202833862863)) (node (node (lf 12819095707) (lf 3178773) (lf 12819095707) (lf 12819095707)) (lf 66524279136281) (lf 120410416455883) (lf 15906676901)) (node (node (lf 1026915284316102818) (lf 3342685) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738221977645) (lf 123709085573321) (lf 16040960203))) (node (node (node (lf 47830433718291) (lf 132507057856689) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703013) (lf 125356808634426) (lf 3288703013) (lf 3288703013)) (lf 292766964886405152) (lf 53332555817037)) (node (node (lf 120407060603027) (lf 141304359002337) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691421747) (lf 136355548954736) (lf 3691421747) (lf 3691421747)) (lf 118210990497987) (lf 53332690051153)) (node (node (lf 10625756967207516225564) (lf 3195173) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 136901614297269) (lf 6241755205) (lf 127558852591782)) (node (node (lf 10847144912193109418018) (lf 3219847) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 139100906021037) (lf 12470404365078690807826) (lf 68726792429645))))) (node (node (node (node (node (lf 548883) (lf 16980517101) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 105563317338136) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472877) (lf 47834326425623)) (node (node (lf 47832446984211) (lf 132506789224625) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315365933) (lf 139650460008506) (lf 7315365933) (lf 7315365933)) (lf 141300197744825) (lf 68725987057741)) (node (node (lf 120409073868947) (lf 141304358904033) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405347) (lf 139654889193596) (lf 3691405347) (lf 3691405347)) (lf 118211393151171) (lf 436900847076180000)) (node (node (lf 106113677893785) (lf 3227943) (lf 106113677893785) (lf 106113677893785)) (lf 136901614297257) (lf 13758980293) (lf 66527500755045))) (node (node (node (lf 630813) (lf 62129856897071) (lf 630813) (lf 630813)) (node (lf 3837174991453258285064) (lf 109962437656616) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 69823350956079) (lf 53332287348761)) (node (node (lf 963857191877664914) (lf 1876149) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 9445602264933595480224) (lf 1135028616763637916)) (node (node (lf 10805813403) (lf 9482770504547611443392) (lf 10805813403) (lf 10805813403)) (lf 1499191) (lf 3837319124235667931144) (lf 123709622460577)) (node (node (lf 6644129827) (lf 3195197) (lf 6644129827) (lf 6644129827)) (lf 1531963) (lf 7449731143) (lf 66528037642281))) (node (node (node (lf 1543675923) (lf 140203907735727) (lf 1543675923) (lf 1543675923)) (node (lf 128105521225897) (lf 117659824472116) (lf 128105521225897) (lf 128105521225897)) (lf 106115691372719) (lf 136904298930329)) (node (node (lf 88520954929289) (lf 17249050861) (lf 88520954929289) (lf 88520954929289)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 55530236715075) (lf 69825364451359)) (node (node (lf 2080595991) (lf 3195149) (lf 2080595991) (lf 2080595991)) (lf 104465886920854) (lf 8560262142083443769540) (lf 55531981545509)) (node (node (lf 95119098552483) (lf 3342663) (lf 95119098552483) (lf 95119098552483)) (lf 104466155389082) (lf 62127843434569) (lf 136904835899561))) (node (node (node (lf 1243022086335799314) (lf 508967238281003056) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 12550774955) (lf 125356540198966) (lf 12550774955) (lf 12550774955)) (lf 9371810785588483047582) (lf 423388398255423514)) (node (node (lf 32437539397651) (lf 141304358887615) (lf 32437539397651) (lf 32437539397651)) (node (lf 106114751783081) (lf 138553498501216) (lf 106114751783081) (lf 106114751783081)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 8191210140627843104918) (lf 3211543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279119913) (lf 120410416439491) (lf 61029808365607)) (node (node (lf 30239321546787) (lf 3195235) (lf 30239321546787) (lf 30239321546787)) (lf 68723570810925) (lf 132506252353741) (lf 15973843114)))) (node (node (node (node (lf 1597603) (lf 15906676941) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 119856968712216) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401697948) (lf 396364601467912214)) (node (node (lf 10256777044239291965458) (lf 9445818464107209818288) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 15906218155) (lf 119859653066816) (lf 15906218155) (lf 15906218155)) (lf 106115557171377) (lf 12839492372788972978204)) (node (node (lf 981886983952621714) (lf 141304224751809) (lf 981886983952621714) (lf 981886983952621714)) (lf 1482805) (lf 963883583378350274) (lf 123710025212113)) (node (node (lf 864779649745649816) (lf 3244331) (lf 864779649745649816) (lf 864779649745649816)) (lf 136902151184565) (lf 14832771277) (lf 62129454243913))) (node (node (node (lf 1679517) (lf 69826438291503) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 123156577386536) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705591) (lf 66526963769417)) (node (node (lf 1253401) (lf 17249018073) (lf 1253401) (lf 1253401)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (lf 4765294659) (lf 53332690034767)) (node (node (lf 10805813397) (lf 3195139) (lf 10805813397) (lf 10805813397)) (lf 34638307581975) (lf 119310502125765) (lf 9445746397716005191840)) (node (node (lf 11476983971) (lf 3244351) (lf 11476983971) (lf 11476983971)) (lf 2287666513556575436826) (lf 14966989007) (lf 136904835916005))) (node (node (node (lf 1812127763) (lf 17114718415) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117023) (lf 1117012018962432152)) (node (node (lf 119307817394325) (lf 16980484317) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446959) (lf 138552827412566) (lf 62126769446959) (lf 62126769446959)) (lf 1459221259950268482) (lf 123710025195735)) (node (node (lf 6375596055) (lf 3326221) (lf 6375596055) (lf 6375596055)) (lf 31339772813337) (lf 8560262142083443769480) (lf 468429893160960036)) (node (node (lf 125905692565667) (lf 3178833) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026781) (lf 62128917192781) (lf 132506789159081))) (node (node (node (lf 99516339658901) (lf 141303419363561) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550758563) (lf 138550679928886) (lf 12550758563) (lf 12550758563)) (lf 35738356228129) (lf 122610245001371)) (node (node (lf 50031738707987) (lf 140754603065534) (lf 50031738707987) (lf 50031738707987)) (node (lf 132503030833321) (lf 136354743648356) (lf 132503030833321) (lf 132503030833321)) (lf 56630151012419) (lf 9371954918371161194702)) (node (node (lf 53330676293663) (lf 3195163) (lf 53330676293663) (lf 53330676293663)) (lf 66524816023577) (lf 981897982156300482) (lf 468430992672604198)) (node (node (lf 56628540153895) (lf 3162479) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187765) (lf 1080987069898670284) (lf 15973564586)))) (node (node (node (node (lf 145138219417609) (lf 132507057823949) (lf 145138219417609) (lf 145138219417609)) (node (lf 1035927981128999074) (lf 131951596797976) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1564735) (lf 122060287959238)) (node (node (lf 100615985504407) (lf 811059) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992677) (lf 131954281152576) (lf 12684992677) (lf 12684992677)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 4093878299) (lf 141303956250849) (lf 4093878299) (lf 4093878299)) (lf 270246767524986916) (lf 1035945575865442498) (lf 123710025113761)) (node (node (lf 1008911880453062808) (lf 3211569) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 136902151184553) (lf 15906611405) (lf 57731273269289))) (node (node (node (lf 647199) (lf 16175194343) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 136350717116456) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672799) (lf 123709622509769)) (node (node (lf 3246879176145877778452) (lf 141303956185305) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12819243183) (lf 1867876) (lf 12819243183) (lf 12819243183)) (lf 5570617411) (lf 69825498701911)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (lf 279253966913847318) (lf 114912455614601) (lf 6913040483)) (node (node (lf 55528088969251) (lf 3178821) (lf 55528088969251) (lf 55528088969251)) (lf 279255615845777434) (lf 16040714443) (lf 132506789404873))) (node (node (node (lf 10134659219) (lf 9372026984762097385646) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 52233044189211)) (node (node (lf 101715631349897) (lf 2089087) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446953) (lf 131956025983066) (lf 62126769446953) (lf 62126769446953)) (lf 125907840344261) (lf 123710025162959)) (node (node (lf 12819112095) (lf 3260687) (lf 12819112095) (lf 12819112095)) (lf 66524816023607) (lf 1486237360290627659) (lf 15638241477)) (node (node (lf 125906229469349) (lf 3277139) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860085) (lf 12396716473473078771788) (lf 9150634525732254580904))) (node (node (node (lf 98966516727957) (lf 132507191877809) (lf 98966516727957) (lf 98966516727957)) (node (lf 3020251173) (lf 1523770) (lf 3020251173) (lf 3020251173)) (lf 292768064666533920) (lf 120960977551514)) (node (node (lf 102815008792731) (lf 140203706269886) (lf 102815008792731) (lf 102815008792731)) (node (lf 1080961229026328744) (lf 136354877866086) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12027736546106405347394) (lf 9371954918370892693662)) (node (node (lf 53330676293657) (lf 3211553) (lf 53330676293657) (lf 53330676293657)) (lf 106115288719541) (lf 5436448837) (lf 130857454854342)) (node (node (lf 56628540203047) (lf 3342703) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665325) (lf 5839151123) (lf 62129722662957)))) (node (node (node (node (lf 11275534473) (lf 9298240007367613317292) (lf 11275534473) (lf 11275534473)) (node (lf 26940786663461) (lf 98967321215016) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956091) (lf 122060220711062)) (node (node (lf 118208171532435) (lf 2040037) (lf 118208171532435) (lf 118208171532435)) (node (lf 1433647) (lf 1638472) (lf 1433647) (lf 1433647)) (lf 141300197630113) (lf 139103322218653)) (node (node (lf 6241394717) (lf 9482770506747171700960) (lf 6241394717) (lf 6241394717)) (lf 270246767524872212) (lf 44535120453641) (lf 123709890961569)) (node (node (lf 6644080675) (lf 3211577) (lf 6644080675) (lf 6644080675)) (lf 9150449853405433594008) (lf 6376005711) (lf 66527500738633))) (node (node (node (lf 1695903) (lf 140203907735783) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 102266661453876) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405495) (lf 119311441666201)) (node (node (lf 88520954929301) (lf 8389492828) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452267) (lf 2064508) (lf 16040452267) (lf 16040452267)) (lf 13624713411) (lf 52232909938767)) (node (node (lf 2214846491) (lf 3178761) (lf 2214846491) (lf 2214846491)) (lf 104465954168998) (lf 128107668906181) (lf 6913024035)) (node (node (lf 55528894308389) (lf 3342661) (lf 55528894308389) (lf 55528894308389)) (lf 104466222637226) (lf 8781650092566125297862) (lf 128108608430249))) (node (node (node (lf 1220629) (lf 62129856946225) (lf 1220629) (lf 1220629)) (node (lf 102816082665643) (lf 1490998) (lf 102816082665643) (lf 102816082665643)) (lf 7084410014100092207262) (lf 423388948615282762)) (node (node (lf 7969822186296669536392) (lf 8523595838) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11216124835161333661736) (lf 125359358771296) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 125358017388738) (lf 140202833862815)) (node (node (lf 14966579355) (lf 3195157) (lf 14966579355) (lf 14966579355)) (lf 35737953542185) (lf 13893214411) (lf 15369543845)) (node (node (lf 1026919682362613922) (lf 3211615) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738221977629) (lf 132505178595529) (lf 16040960171))) (node (node (node (lf 30238650343447) (lf 141303419347153) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094042157) (lf 126456320278586) (lf 4094042157) (lf 4094042157)) (lf 106115691421873) (lf 68725987057755)) (node (node (lf 120409073885339) (lf 141304359002305) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 127007083520195) (lf 53332690051105)) (node (node (lf 106113677910173) (lf 3227941) (lf 106113677910173) (lf 106113677910173)) (lf 106115288719529) (lf 7315497029) (lf 1071984270166769830)) (node (node (lf 96218610196643) (lf 92369177608216) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021021) (lf 1761367) (lf 68726792429613))))) (node (node (node (node (node (lf 141841429446674) (lf 16175177933) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005875314855) (lf 109961363914776) (lf 127005875314855) (lf 127005875314855)) (lf 139101174472861) (lf 52232641372183)) (node (node (lf 47832447049751) (lf 9445818464107210014928) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686315) (lf 109964048269376) (lf 11879686315) (lf 11879686315)) (lf 106115691323553) (lf 68725987057693)) (node (node (lf 837756402579759250) (lf 141304358904001) (lf 837756402579759250) (lf 837756402579759250)) (lf 3691405331) (lf 127007486173379) (lf 436900847076114464)) (node (node (lf 123705863938201) (lf 3309863) (lf 123705863938201) (lf 123705863938201)) (lf 136901614297241) (lf 14832738507) (lf 57731273498697))) (node (node (node (lf 630829) (lf 69826572574799) (lf 630829) (lf 630829)) (node (lf 3837174995301750325256) (lf 1376296) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823350956063) (lf 66526426882121)) (node (node (lf 963870386017198226) (lf 138555109966004) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228243499) (lf 131954818023496) (lf 4228243499) (lf 4228243499)) (lf 9445602264933327044768) (lf 1135030266232406172)) (node (node (lf 10537361557) (lf 9482761497348356702400) (lf 10537361557) (lf 10537361557)) (lf 34638441930775) (lf 3837319128084159971336) (lf 141302345441441)) (node (node (lf 3615787041520735256611) (lf 3277117) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 34638710399019) (lf 7449862223) (lf 62129453998121))) (node (node (node (lf 1812111379) (lf 17114718439) (lf 1812111379) (lf 1812111379)) (node (lf 128104984289417) (lf 119858847760436) (lf 128104984289417) (lf 128104984289417)) (lf 106115691372703) (lf 136903761928345)) (node (node (lf 119307817394327) (lf 17249050845) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (lf 55530505150531) (lf 69825364418639)) (node (node (lf 4228112411) (lf 3244301) (lf 4228112411) (lf 4228112411)) (lf 1515577) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 99517145063587) (lf 3162443) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 62128917192783) (lf 128108474212521))) (node (node (node (lf 86321931657363) (lf 508967238012370992) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816082649251) (lf 126456051843126) (lf 102816082649251) (lf 102816082649251)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 50031738724379) (lf 141304358756543) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 139653010145376) (lf 132503030849705) (lf 132503030849705)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 1318945) (lf 3227927) (lf 1318945) (lf 1318945)) (lf 66524279119897) (lf 13893198019) (lf 61029808136231)) (node (node (lf 56627600613411) (lf 3195245) (lf 56627600613411) (lf 56627600613411)) (lf 68723570810909) (lf 132506252353737) (lf 130857723052202)))) (node (node (node (node (lf 13020446866) (lf 15906676909) (lf 13020446866) (lf 13020446866)) (node (lf 127005875364007) (lf 123155503644696) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401632412) (lf 423386749323493398)) (node (node (lf 87421443301523) (lf 9445818464106941382832) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879686309) (lf 123158187999296) (lf 11879686309) (lf 11879686309)) (lf 106115557171361) (lf 12839492374438441746460)) (node (node (lf 1286173) (lf 141304224686305) (lf 1286173) (lf 1286173)) (lf 33538661834789) (lf 1035941177416278210) (lf 123710025212065)) (node (node (lf 1008894837821505688) (lf 3260715) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 101716973658265) (lf 15906513101) (lf 62129454243881))) (node (node (node (lf 1679533) (lf 13503521126143398363182) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 125355600674856) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705583) (lf 53332287234073)) (node (node (lf 13745439023113) (lf 17249018041) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449600047) (lf 1753174) (lf 7449600047) (lf 7449600047)) (lf 5033730115) (lf 69825498701915)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 279253966913945638) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 93469629776035) (lf 3277119) (lf 93469629776035) (lf 93469629776035)) (lf 279256166205636650) (lf 16040730831) (lf 128108608659657))) (node (node (node (lf 3422740499) (lf 17114718383) (lf 3422740499) (lf 3422740499)) (node (lf 8560081976655523119240) (lf 131953475846196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 1117015867454455960)) (node (node (lf 101715094446217) (lf 16980484285) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416605737) (lf 139652339056726) (lf 35737416605737) (lf 35737416605737)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 6375858207) (lf 3162383) (lf 6375858207) (lf 6375858207)) (lf 66524279136309) (lf 8560262142083443753096) (lf 486445941139210276)) (node (node (lf 125906229436579) (lf 3211601) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311931) (lf 62128917192777) (lf 136904835670185))) (node (node (node (lf 85772108734610) (lf 132507192074449) (lf 85772108734610) (lf 85772108734610)) (node (lf 837765199746654370) (lf 139650191573046) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356162593) (lf 122060556427466)) (node (node (lf 10404224882845128286226) (lf 140754602934462) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132504104607917) (lf 138553766936676) (lf 132504104607917) (lf 132504104607917)) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 35736342732825) (lf 3244315) (lf 35736342732825) (lf 35736342732825)) (lf 66524279021593) (lf 1679437) (lf 495453140528185382)) (node (node (lf 30239724199971) (lf 3211631) (lf 30239724199971) (lf 30239724199971)) (lf 106115557187757) (lf 1080987069898670280) (lf 1941613)))) (node (node (node (node (lf 145140366901257) (lf 132507057823917) (lf 145140366901257) (lf 145140366901257)) (node (lf 1035927981531660455) (lf 136349643374616) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738356244535) (lf 122060287959190)) (node (node (lf 118208171548823) (lf 679987) (lf 118208171548823) (lf 118208171548823)) (node (lf 15906218149) (lf 136352327729216) (lf 15906218149) (lf 15906218149)) (lf 141300197728417) (lf 139103053766861)) (node (node (lf 6241361947) (lf 141303956250817) (lf 6241361947) (lf 6241361947)) (lf 270246767524986900) (lf 1646665) (lf 141302345490593)) (node (node (lf 2617548835) (lf 3244337) (lf 2617548835) (lf 2617548835)) (lf 136902151184537) (lf 8707854109071898132676) (lf 66528037642341))) (node (node (node (lf 647215) (lf 17114734831) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 138549740404776) (lf 128104984289447) (lf 128104984289447)) (lf 96111964126363120197550110) (lf 136904298930391)) (node (node (lf 3246879172297385738248) (lf 1153058409375531192) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 16040468655) (lf 1884262) (lf 16040468655) (lf 16040468655)) (lf 6644359235) (lf 53332690001951)) (node (node (lf 14832607389) (lf 3293443) (lf 14832607389) (lf 14832607389)) (lf 279253416822489110) (lf 128107668906183) (lf 6778806339)) (node (node (lf 55528894275619) (lf 3195205) (lf 55528894275619) (lf 55528894275619)) (lf 105016045559979) (lf 14966972615) (lf 132506789404841))) (node (node (node (lf 10403094675) (lf 1974385) (lf 10403094675) (lf 10403094675)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 51133398278219)) (node (node (lf 6789122479188201341064) (lf 69826438225983) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11215908654132681343016) (lf 136354072559706) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 112163609419970) (lf 140202833862871)) (node (node (lf 14966595743) (lf 3293455) (lf 14966595743) (lf 14966595743)) (lf 31339772715033) (lf 1486237360290619458) (lf 15638241445)) (node (node (lf 125906229502117) (lf 3195229) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860077) (lf 114912858317001) (lf 9150666052579047833768))) (node (node (node (lf 1237015) (lf 141303419347177) (lf 1237015) (lf 1237015)) (node (lf 4094009387) (lf 117660227125306) (lf 4094009387) (lf 4094009387)) (lf 292768064666468384) (lf 122060489179290)) (node (node (lf 120407194837147) (lf 141304359002361) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080969475564880044) (lf 138553901154406) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12027736550504854511682) (lf 9371950412022486253726)) (node (node (lf 10625612834976808796184) (lf 3277089) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 101717107974313) (lf 6241787981) (lf 130857454854310)) (node (node (lf 10846928735012546469922) (lf 3252619) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 103916399665309) (lf 6107586627) (lf 68727060930637)))) (node (node (node (node (lf 13423018121) (lf 1957999) (lf 13423018121) (lf 13423018121)) (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (lf 35738356211759) (lf 1777753)) (node (node (lf 118209782145171) (lf 2039989) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719403) (lf 117661166649416) (lf 3288719403) (lf 3288719403)) (lf 7121298999747529801888) (lf 1135030266232520908)) (node (node (lf 4093878293) (lf 9482770506747171700928) (lf 4093878293) (lf 4093878293)) (lf 103915996881045) (lf 44535120437257) (lf 141302345474257)) (node (node (lf 2886000675) (lf 3277113) (lf 2886000675) (lf 2886000675)) (lf 9150418326558640242840) (lf 7449747535) (lf 66527500738601))) (node (node (node (lf 1695919) (lf 132507192058063) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 105565196386356) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405487) (lf 136903762043033)) (node (node (lf 84122774184073) (lf 8389492796) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226791) (lf 2080894) (lf 12819226791) (lf 12819226791)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 2214846487) (lf 3211529) (lf 2214846487) (lf 2214846487)) (lf 104465954168982) (lf 128107668971721) (lf 13060754226330580041762)) (node (node (lf 55528894341157) (lf 3162439) (lf 55528894341157) (lf 55528894341157)) (lf 104466222637210) (lf 1712209) (lf 136905372803301))) (node (node (node (lf 29138736029715) (lf 62129856716849) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745468587) (lf 117659958689846) (lf 11745468587) (lf 11745468587)) (lf 9371810785588751548590) (lf 423388948615282714)) (node (node (lf 7969822190145161576584) (lf 69826371108926) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97318524526761) (lf 126458870415456) (lf 97318524526761) (lf 97318524526761)) (lf 125358017413317) (lf 122610245099727)) (node (node (lf 12819095703) (lf 3227925) (lf 12819095703) (lf 12819095703)) (lf 35737953542169) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 1026919682631049378) (lf 3277151) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723839311925) (lf 132506252353743) (lf 15906463915))) (node (node (node (lf 47830836387863) (lf 141303419347121) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315267629) (lf 131953878499386) (lf 7315267629) (lf 7315267629)) (lf 106115691421857) (lf 53332555816989)) (node (node (lf 102815008776339) (lf 141304358969585) (lf 102815008776339) (lf 102815008776339)) (node (lf 3557187619) (lf 139654083887216) (lf 3557187619) (lf 3557187619)) (lf 118211393167559) (lf 53332690018385)) (node (node (lf 106113677910169) (lf 3309861) (lf 106113677910169) (lf 106113677910169)) (lf 106115288719513) (lf 7315628109) (lf 130857387475110)) (node (node (lf 100616656707747) (lf 98966247473176) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138605) (lf 52232775721031) (lf 13429734148748914294828))))) (node (node (node (node (node (lf 1335443) (lf 16175177901) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 1245208) (lf 100617059360931) (lf 100617059360931)) (lf 7084401006900703232156) (lf 423386749323591750)) (node (node (lf 10256632915856673923090) (lf 9445818464107210014896) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11611234469) (lf 1572928) (lf 11611234469) (lf 11611234469)) (lf 141300197744817) (lf 12839366271999406604316)) (node (node (lf 981871590655615122) (lf 141304358772929) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959840803) (lf 127008023044291) (lf 436900846807679008)) (node (node (lf 123708011454621) (lf 3162411) (lf 123708011454621) (lf 123708011454621)) (lf 106115288703145) (lf 15906480331) (lf 57731273498665))) (node (node (node (lf 147339658756124) (lf 69826572574767) (lf 147339658756124) (lf 147339658756124)) (node (lf 3837174995301750308872) (lf 117659019165736) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34638576148527) (lf 48934106505241)) (node (node (lf 963870386419859607) (lf 2039929) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 9445602263833815416992) (lf 1826911)) (node (node (lf 12684861595) (lf 3162371) (lf 12684861595) (lf 12684861595)) (lf 34638307680295) (lf 3837319128084159954952) (lf 9445746397716005191888)) (node (node (lf 11208532131) (lf 3162431) (lf 11208532131) (lf 11208532131)) (lf 34638710399003) (lf 14027448523) (lf 66527500509225))) (node (node (node (lf 3422724115) (lf 16040911055) (lf 3422724115) (lf 3422724115)) (node (lf 128105521160329) (lf 123157382692916) (lf 128105521160329) (lf 128105521160329)) (lf 140200686117047) (lf 1117015867454570696)) (node (node (lf 101715094462601) (lf 17249050813) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737416622121) (lf 131955757547606) (lf 35737416622121) (lf 35737416622121)) (lf 55530505183301) (lf 69825364418591)) (node (node (lf 6375596059) (lf 3260685) (lf 6375596059) (lf 6375596059)) (lf 35737953558581) (lf 8560226109437932765320) (lf 486445941139456068)) (node (node (lf 125905424130211) (lf 3195211) (lf 125905424130211) (lf 125905424130211)) (lf 35738222026805) (lf 53331750395977) (lf 136905372803273))) (node (node (node (lf 99516071190675) (lf 508966138500743216) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452195) (lf 131953610063926) (lf 11745452195) (lf 11745452195)) (lf 1581121) (lf 122610379350171)) (node (node (lf 50029859659795) (lf 140203773386943) (lf 50029859659795) (lf 50029859659795)) (node (lf 132504104607919) (lf 126459138850916) (lf 132504104607919) (lf 132504104607919)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 35736342749209) (lf 3277079) (lf 35736342749209) (lf 35736342749209)) (lf 35737953443865) (lf 14698537163) (lf 495453140528414790)) (node (node (lf 30239724216359) (lf 3309933) (lf 30239724216359) (lf 30239724216359)) (lf 95507501207548606221221916) (lf 1008921229322191048) (lf 130857723052202)))) (node (node (node (node (lf 1122313) (lf 16980484301) (lf 1122313) (lf 1122313)) (node (lf 819750800968704162) (lf 125354526933016) (lf 819750800968704162) (lf 819750800968704162)) (lf 9298010295745849426076) (lf 119311441649815)) (node (node (lf 100615582834835) (lf 9445818463007429755056) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685025453) (lf 125357211287616) (lf 12685025453) (lf 12685025453)) (lf 141300197728441) (lf 123709890977997)) (node (node (lf 2214830107) (lf 141304224686273) (lf 2214830107) (lf 2214830107)) (lf 29140480991253) (lf 1035945575462789314) (lf 123710025179297)) (node (node (lf 1008911880453079196) (lf 3309867) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 136901614280857) (lf 14832738501) (lf 66527500755017))) (node (node (node (lf 13691617436) (lf 13503584177088541343790) (lf 13691617436) (lf 13691617436)) (node (lf 128104447402149) (lf 126455112319016) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705567) (lf 66526963769369)) (node (node (lf 18143619768329) (lf 16712016089) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702699) (lf 1785946) (lf 11879702699) (lf 11879702699)) (lf 5570601027) (lf 53332690034719)) (node (node (lf 14832378013) (lf 3227907) (lf 14832378013) (lf 14832378013)) (lf 279253966913945622) (lf 119311039013063) (lf 9445746397715736690848)) (node (node (lf 1351717) (lf 3309887) (lf 1351717) (lf 1351717)) (lf 279256166205636634) (lf 13893198023) (lf 128108608659625))) (node (node (node (lf 5570224147) (lf 140203773452495) (lf 5570224147) (lf 5570224147)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 1794139)) (node (node (lf 119307280490633) (lf 16980353213) (lf 119307280490633) (lf 119307280490633)) (node (lf 62125695672361) (lf 123159932829786) (lf 62125695672361) (lf 62125695672361)) (lf 125907571876035) (lf 140202833862875)) (node (node (lf 10805829787) (lf 3211535) (lf 10805829787) (lf 10805829787)) (lf 35737953558569) (lf 1663051) (lf 15906709733)) (node (node (lf 99517413531813) (lf 3293521) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504365) (lf 12396644407632502292552) (lf 9150666052579048063176))) (node (node (node (lf 98966248267922) (lf 132507192074417) (lf 98966248267922) (lf 98966248267922)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (lf 35738221944865) (lf 122060556427418)) (node (node (lf 10404368998033204142098) (lf 1153061708313116862) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607913) (lf 139653278580836) (lf 132504104607913) (lf 132504104607913)) (lf 56630687948871) (lf 9371954918371161194654)) (node (node (lf 53328528777241) (lf 3277083) (lf 53328528777241) (lf 53328528777241)) (lf 94298575369917379513745432) (lf 5167996997) (lf 131407277777095)) (node (node (lf 56628003266595) (lf 3285391) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187741) (lf 6107619411) (lf 68727060930661)))) (node (node (node (node (lf 145140367032329) (lf 139104396091597) (lf 145140367032329) (lf 145140367032329)) (node (lf 1035927981531652258) (lf 138548666662936) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 35738356244527) (lf 118761685827734)) (node (node (lf 118209782161559) (lf 6577340466) (lf 118209782161559) (lf 118209782161559)) (node (lf 15906349229) (lf 138551351017536) (lf 15906349229) (lf 15906349229)) (lf 141300197695665) (lf 139103053766813)) (node (node (lf 2214830101) (lf 141303956119745) (lf 2214830101) (lf 2214830101)) (lf 252230719546621972) (lf 44535120453701) (lf 123709890961617)) (node (node (lf 2885984291) (lf 3309873) (lf 2885984291) (lf 2885984291)) (lf 136901614182553) (lf 1695823) (lf 62129454227529))) (node (node (node (lf 148439304618014) (lf 16175194319) (lf 148439304618014) (lf 148439304618014)) (node (lf 101716168335497) (lf 139649252048936) (lf 101716168335497) (lf 101716168335497)) (lf 96114251527134608856825886) (lf 123709622509721)) (node (node (lf 3246879176145877778440) (lf 2072701) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 11745452199) (lf 1966192) (lf 11745452199) (lf 11745452199)) (lf 3615931174303144902723) (lf 69825498701903)) (node (node (lf 8117414157133615939732) (lf 3326211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107859607) (lf 128106595147913) (lf 6778806307)) (node (node (lf 29140078370853) (lf 3227973) (lf 29140078370853) (lf 29140078370853)) (lf 103916399583387) (lf 16040714439) (lf 136904835915977))) (node (node (node (lf 10403111059) (lf 62129856946281) (lf 10403111059) (lf 10403111059)) (node (lf 1342097980676988962) (lf 105565330604086) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 140200551833775) (lf 51133398278171)) (node (node (lf 7969714099905612644488) (lf 8523726942) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11216124826914795126824) (lf 138553095848026) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1026932878649893058) (lf 123710025162911)) (node (node (lf 10671579287) (lf 3326223) (lf 10671579287) (lf 10671579287)) (lf 66524279136297) (lf 113813212455107) (lf 15906676933)) (node (node (lf 810742502202319010) (lf 3277149) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570860061) (lf 123709085573325) (lf 9150666052578913616040))) (node (node (node (lf 30238247673875) (lf 132507057856721) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234859) (lf 123157785346106) (lf 7315234859) (lf 7315234859)) (lf 292768064398032928) (lf 1810525)) (node (node (lf 102814874558611) (lf 141304359002353) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080969475564880040) (lf 139653412798566) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 113812943986883) (lf 1843297)) (node (node (lf 10625756950164884652056) (lf 3293473) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 101717107974297) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 10847144907794660253730) (lf 3187075) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 139100906021045) (lf 6107586579) (lf 68727060930605)))) (node (node (node (node (lf 13423149193) (lf 69826572574823) (lf 13423149193) (lf 13423149193)) (node (lf 26940786663433) (lf 102265856147496) (lf 26940786663433) (lf 26940786663433)) (lf 35738356211743) (lf 53332287348809)) (node (node (lf 118209782210711) (lf 2072805) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719399) (lf 123158724870216) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595545776) (lf 1008927827197264028)) (node (node (lf 6241361941) (lf 9482770506747171569856) (lf 6241361941) (lf 6241361941)) (lf 12148056213) (lf 3837319128084159971396) (lf 123709890896033)) (node (node (lf 3422871587) (lf 3309881) (lf 3422871587) (lf 3422871587)) (lf 9150449853405433495704) (lf 7449731147) (lf 57731139051561))) (node (node (node (lf 13825851550) (lf 132507192058031) (lf 13825851550) (lf 13825851550)) (node (lf 128105521160357) (lf 109963242962996) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405471) (lf 136904298930377)) (node (node (lf 101715094462613) (lf 8389361724) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 111063963566275) (lf 52232909938719)) (node (node (lf 4228128799) (lf 3227913) (lf 4228128799) (lf 4228128799)) (lf 101167352037526) (lf 128107132035209) (lf 1876069)) (node (node (lf 10773132750418941878306) (lf 3211591) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 855787295844155546) (lf 53331750412365) (lf 132506789388489))) (node (node (node (lf 29139004497941) (lf 62129722499121) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 119858981978166) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548574) (lf 423388948615217178)) (node (node (lf 7969822190145161560200) (lf 69826371108926) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 140202699612375)) (node (node (lf 14966579351) (lf 3277077) (lf 14966579351) (lf 14966579351)) (lf 66524816023605) (lf 13758980291) (lf 1892455)) (node (node (lf 1026919682631073957) (lf 3318163) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723839311917) (lf 123709085556937) (lf 16040681643))) (node (node (node (lf 47832447000599) (lf 141303419314385) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009381) (lf 136351925076026) (lf 4094009381) (lf 4094009381)) (lf 141300197744829) (lf 68725718605901)) (node (node (lf 120407194820755) (lf 141304358969569) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 123705863954585) (lf 3162407) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184567) (lf 3984911095072614334532) (lf 1908841)) (node (node (lf 127004935774371) (lf 100065759117336) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138589) (lf 52232641470535) (lf 13429788193594314162220))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ac3804d2785f20c4a692c4df19ed348e4318d21903a23aa68fc62f1a0934760dd8ba09a3706ec3a54d198fda1d1a68bc5cd0e0134560dd83129a27200c4474d11812e0df406e4d0f903a1f82686c09701b9342e03980589a130f1445f4d0783760c5a682c1730e05340e42288ea9a0301fc3044cff85a6218a67ec81d111133ee1e2831299f319dc3964cf7903a1d9a67ac1690e0d33ce105877c99e3082c3bc4cef8d66235a676c301065d33ae2e6886699d30dcc2534ce7898e1d1a672c4c309c2148a671c5f11251338603f8415065d337e0f5876a99bb05b402f80b2925727e44954cdb82e22d4e5a9803699b309fc13c847899af01fc1984cd58b9a2182669c16b083e11da668c05f0629333e0b98706999b0d7c17d83c70625332e3dd8772999308141a14b4d9282009a593cb27128524a64948b4c998f13a43034cc5888e1292661c3dd117d330601b882d12aa277c4f84cbf8cfe1a0401349c593ee2712205c4bb0b06136a204c40b00521022620c5e3188132f61bd8cbb840a09425e0c405178132e641f82090ee932de1bd833a996b061c34d872a98fb142463e4cb38b1e1352657c507195e1dcc30d883f107a32c604f803e995f002c2838cad8ee61de441f820e9957163c26d4ca9907e2232653c361194b004405c452f8c2a14bc30d4ca382a205742514b678d2e2d9a650c5b30b4e2232478c449108623c264fc8410bb6223264ec44711d9326e1c8818901b93266320872e992f13fc3b94c958da61c9a649c8330ee5324641f8b96991f1ecc3ba4c8d85de127a645c2bf04a1322644782b51109321e0e28c8583f6093a641c4fd0c2d32060fe833e98ff1b4c27e861898fb20f43b94c7b903a235a63cc1e10ef931de105833e98eb137c3be4c7383c20cb2638c42b17f931be41a8b9098db1acc6334c6b903e235a634c3dd176d319e21088da98cb00dc21a89ad92a627bc4d64c6383c21db24d1c9f913453186274876698bf1fb462ec2550fc5306e2cd8c1a97970e1c5e54c5b870e0bbc24e49e193c224e601b893912ad316623b885d0e0d315e2098bfc98ab0f4c1d74c538b9a1c1a628c5ef0d521972627c4b90a19313635387069897040c1e14813902600ba624c82911ad302e03a8c0a988f0f742394c458d6e2372621c5010c2d205e40b888e9883204c4474c13902e304a61fc447179d30f639988969877207c61cc7330ecd30de399876a986b1ccc619c81f0f021da2618c43b067930be1028774985b11441de4c2b90562362614c6e7184f213c4744c258a021dca5dfc205177d308e0f0834298430af401f4c1f89be1d9a60ec6b70e0e306e2ce88d698332f8430a4c178c66185260ac6cb0c29304e40c802e98231b544764c0f8a021862606c301065925a64fb896898172f4446d4c0982c2118a603c8db0b4a2362602c6e7007d25ae4fc896a980723ac4768c018dd22d625ffc7ef0f022e825fec6b311b52fee2b4867297f3104c46d4bf78c0e168c46b4bf5904a235a5f9c2ef09490fde1fb83bc97e31b645f7c84b11d12fb61e688be97d723b44758be98db62d625f3c6dd17cb159c33a4be387e20ef25f0c6a711ad2f7e41d88ea97bb2d644794bdb840a0cfa5ecc6a711b52f5e17c831697ab110459d4bd38d5a236a5e8c6a70c292f3e1b9833c979b1b8430d4bcb85de129a5e4c81d0ee92f1e1e383ac978b20d44744bc387060cfa5e0c403005d2efe1ba833e977b137c30b4bbb903e23625dcc6df0c3524ce49980ee976f19ec45f4bb589ce1d9a5d9c929130e095a5d8c9f513052ebe4198774975b00dc2cb803e975714043bc4ba993ea2702496c037125a253a5d3c5ef0d7613bc303492d925a262412b498d920e18cc36a872e926725bc499898d04ad2e9617d83d306252e8e39c85f1112d2e863998748973f1fd43fb8026973b16dc5c94b9b8b6e00fa5ccc26b0fd52e5e41e803e972b20cc3f54b93858200fa5c8c8fd11d1157607d810302021574006825f04ca00bc2ac803e8abb03ec080855d0ac600bc12d803e971f15a4135800c971b161c3394b8b83d61da25c4c45508a600fa5c3c841170b23dc4744b83810a020c5954b8181e60ef25bfc4550dd223ca5bec05b062d2dee081866e96f32db44794b77887e0ef25bac07f065d2dce0f5832c96e3164c3f04b6f8c3a184c58348e791ce0ef25b6c6e50dc600fa5b5c8f716d320d44754b678d2a00ba5b2c45307852d8e1fd8b4096c31f8c3f582970b0e00ba5afc63b0c2d2d7615e81ac96b721343f14b59909a2d5e425803e96ab250c4fc897296a7253c5a8c027169f24b44a14b4d924e00125a5c5690fd12d260028027124e27dc4a04b478f2a1d225a2c94d13ee272a5a1c93913a12d06408880f005d2cfe2b38b3d8dc619b259dc3eb07792ce621588d8966f1fbc59ac3dd11792cce2808612966313dc597c563097d2cb646288ec965707c40f98b29800a00dc49589f9129d2c9e4968b25929e00da591c05b00b12c8625d87e0963f152c2a485890bd52c7604b8616963708143bc4b1994961e245264b1786be295a58aca5706d22872589cab50f122ada588cb11158218ac54e4b118c42189454f4b0f94b2189452e4b0d9616295c1af8a3896170d341a98a3c96132c245758af30f022be2584cb0915ce1e245744b098f061e545784b0795722c1655686211561) (q (ReplayFast.packedGroup 6 0x22cc11a8df1894a127c096818c9bdf37c445a8915113637ba6f8c7c30f9237be5598dc1156d2cc628187cd0c722cc26ebc61d0c46189c5588a9b122e32863e688b4986724046f64b319bea22d448a889b156e30cc559475b86f60cec0fe82011862229c3ad861d16622ab458386250c522a6c503808f003236640c4800d01be00fc27b85d90a9608d424e8b5587d60fbc0384b318c3a025c04f809d140e00fc006862f0a062ac436986128eb72cc4556837b06760804618809f007e07f404e800d0a06025c5038205156a229c0f0807508ce328454d801d0f1e37bc55e8dd7103a16cc2dc876d0ed2184c399864d11b2235c25f8ab30dee053426888a3106e290444f87530eb62adc1b28abb04a60b14174886310ca00bc28d810d016e2e7c5aa81789baf0dec19d81e1040a2ad4618809f040200fc6f78abd03fa02740068503114e375c3b48733156615943f08757097d375e1bd833b03fa30c404e800d0402027c01f8205156a207c55b82ef0aca375c3f0880110062292650cb31155a0dec19d82011862027c01f81fd013a00342818205156a37c43bf8b130f060bbc2ed8ab3099e12fc2a185b31942158c3198889121e2abc55887ed157637de33d88ba9be30dec19d8205156a07f45988aad040230c404f803f013a00342818df5114e07846f78abd0ed220746f84df58e662acc2678df38aca12fa6f8c37b06760804618809f007e07f41028ab5103e2adc17787cb0bb6375c4468889121e20044524def8dce2f726f6c8eb11da37ae2dc8c9f82be00fa598cb31157a0dec19d8205156a07846188075193e2a6c3c784e91b661a9c479881d0ed9327e5988abd06f60cec1028201186237ac3bf8b13120a0bbc2528c9f02a200fa6f5cb31157a0dec19d8205156a07f410081e1186201d46f4815702be026461688f3001a0fbc1f6881d005e1db42af84cd09be12fa6f4c03f17ba1a9c37186091bcb17bc5574b3186f60cec1028ab51bca1e3c5988a9a9bcb0dec19d8205156a0784618807516622a6c274876b1bbf22443054b3186f630c419d820103fa2cc440e8205156a207c55b82ef1bae29042fd88a700ea1f2c6ef8a071bce2ac432483651bc9379e48c85e511193796359860d09be37840b280b70e0e003c6f1c5bd0a953786252849d121e0f141f783ed157622f401787ed0bc222226efc7cb06f630c419d820103fa0bbc6eb808f003236640068253007e13dc6ea85db0a8e098c26781dc9baf0fac59d849d0776055c0918263007e376401788050fc12cc61bd833b040a2ad40fe820118622cc43bf8b130f061e3c1778ab31536235c3598dd71562061c48c85e51bbb204c4474ddb899e1522598c33b03c2235c35386bd155e1da43b6873309d22acc54d8b31007e040404c83c3171e19d2598c5670cea040c00684cf166137662ad8565005e00341f780f70779375e35386b30d7a2ac4557891909420fbc1f6802f0bc61a3c3964dd587860eec0938b609ba70ac415b849d07de2d826e8c345069a29041f5849c9af328941018ab5056e0afc6bc8abd103e37426bcca2504062ad415b82bf053607846e888211af22ab4274876b0a4a2244449860b1b4e0cb40a48013006e361c49d4d79857e0af447986d5156218ac3d085cd103a1ba4373803f057a23ac15b829b0dbe2abc3538d290e0e19f433d8679157623ec543816b02e6374c0138941128627dc4fc894d127a00dc2d18525002635e43f14dd385a2373c4334dd190c2373e3f687e28c0b1da43b688930c0a0cc2409c8151025373644c8aba9b970d7c1a68a870876296a6e3ca8711f62aec4828ab7103a2a6c3bf8dc7144a1eec3e28ab515661ccc3f787490e8e1d9c43088630956166413c82d509e226446e4c9f71379371e0f58dc5908a2ad26e1c7490e9a1cd42644dc18e66207c3b44dbf922a245c4808ab715622af46778bfd103e104c55a8dbd840a0cea6ddc79919fd36e6180842b075d36de59c88d91b6b106c52b445f84160d0a22ec45f007211726d9c4e90c1936c64a389ef12ea25044fb894d11b6235c1568433006e30742d181751b5f01fc3064dad8d0a22fc08c87029b5710cc6d4c6c711b5369e03f86270c1536965158adf15ca29dc169841b08e1368e2278b9c9b431a6434d802e9b3f1ab468f4d9d82c211826cdc7830ed5366622280930679365e2c685e69b2b0c0420a832c9b27210c22988ea9b2311644764d8f85f60be452a4d8b807e2e246c54d8d88b2362e37488ec9b13057430d4d8793ee25326c2c8f311d2110449249eb93ee27aa6bfc4df1afd360e01b808712a627bc4b34d8185f60c4a6bfc0750c1535f622883429af723d44744d798fda35de16988669aeb1e043a34d7391ea352a6b8c2f9069a0cba6b7c0750c3535b620984a29ad720743f14d69872212726b3c0a11acb015c1de4d6389be184a6b0c8f7107623a26afc7811875345e30f8d169abb20cc4444d5b83fe1dd26acc0110445355e20d88d89aab0cac3b64d53865e2e0c1964d5192a200da6a7c83511dd3536274860a9a9721144744d4991ee2f126a3c4b10aa1351640e888a9a8723ec64e4d4184d60f0a69fc7ef0e8d34f633a87df078534ee41a89249a7317bc6804d3787a622fa69acd09093934ce22888ea99bf1ccc66f4d3190a61f82697c7ed117534b63f788ba9a5721643804d298b9a) (ReplayFast.packedGroup 6 0x126c17187c51c961fb460288e116b2186c30a816301fa13e4295800d038e1d726edc7c5114629043ad8a5b05f2226c55c834d1bb6397c7308ab71232387c1e283ef07da0c4c409802f035e134c3ae4e619136227c55e881f10aa246c46b86a7182d397e3e2889b15721d6c52d88a314820d3417c88fb120e2aec70f83c507de0fb41898e5d805e06bc26988bd1cb71fb43ae4e599042208c4d6c037135a10da6edc63b0032036c06e805b09360c5c0d7825296fb2ab45598ddb16fa392455e8e55156e0bbc3e5849f1caf0f141f883ef07da2aec01785e1117a1fb44474e55903e38b455d83f1093e128416282e910c61fb44688da11c9f37e41de4e4991d623b42dc86e90daa362c171849f094a0fbc0c64c198f9a18e445a4b7d9bb60c9c5568c1916fa393c55e8e49156e0bbc55b89191562243c55d8e1f078a0fbc24a83ed117e00bc6f086770cf620745578be10ac219b25a2cb45006d39267248ab29ca72acc12581af0e921fbc55d8e5187e2244470f4e4f9566241447d8ab715761fbc7258e289c9b00e410b4e4b858a0b8c431881d180b2dfc60288f296fb2acc3e58ab716fa2af4724c81f1876391e26f8e4597c2186a721c6ad11ad390613583ba9c7f16e401f4b7d8f962adc55988fb120e2aec5588b7d1c5323ec4838e1f1c4b0fac4524e1f877a37e424e4b7d848a2df260ccaad0c72240448a8abd156e207c60c4ddb95660c9c556863b0032377c06e8ab102fa376c7128abb1c522ab470f8b7d1579376e31d801901ba1d6c3af849b092a376c3e5825104a6069c10b8e3d856e0eea6edc63b0032037424d8ddf15621d6c52d8467156e376c7198abc9c7722845204e398b1a1512719c81f0e66145410c8e130fe21fcc6e08c3b03c207cc26f8249035e1d2c26084ab099215144db85bd13ea21944ca82d49bb723ec55d8b7d8fde34b4709867b103a385455747e580aa0ef2193c75b14b62ab410c8075064e1cfc3e288a314820be43f28abd11362ae45be834d065e0cc4219843103c207c46ed8a071c5e2aec71982c51c6e0bbc55b4e37903e218c43287f7183600dc4a789f91c6b250c4bc8b9f0382017c18b4e33893e092c718c3c51c5706bc1894ddb8f8a025431d80190122094412782e3038e00fc00684fd1bb52df63e2875b14b6228c52082f900ea2df4503834b066207847154b7d914629043e2863b0032226c55c834d05f20cc40f08251049e126c0d78b7d01bd1f963e287e511d623b437486d50dce362c17182bf093e129412883ef018606323f2c75b14b6228c52082f90f8a01d44808907120a2ae41a6833103c21f94715ce0b1c4735940508e1982ae0ef2705c3c50926388a5eec269007d1f9604a863b00322f743738611163d0c9e3ad8a5b15661ccc7058ab91c322af43f28e2b140e0d647178abb1c622adc17787cb064e127c0a883c507de22f40c687ed0bca223a718c81f1c5938be1f884a11aca05440504e2d8fde218c45e82c5078a127a715c7e51566386455e8aad012a00647128abb1c3e38a655b82ef0f96127c129825107d60fb4713c1a703b9389600c863b07e2127c25082e305d2060c01f802f09fa17542a284cd195616444684e1f903e1fbc70947e58eb6296c5598e0b1572386455e8733155a1f9450383591c3e2adc6b383278f960bbc3ad8a5b1bc2127440e83c507d61da446c8a4103c20c9c711c313035e092a6b3c151092a359a70fcabd10aa207c61d84df1c3e244455883f10eb63594050815702be054446b849d0d5a0ba4710caaf16ce19ba70fc91b1c3b235c3198e098d4e184a3f2c75b0ebe2ab431d80190122382455b82ef0f96094c12881a7001a085c27c82b7057e15242a5840b10f61f92704cab31c32382270dcdd90fc1382655e8aad0c76382270ccaad18061d6c52d8733155a1454233890511f62adc55d87ef0e9206bc70b881d10c61da4162829f03c2371c1254e179c1e23ca709c7330e92218c3b481af1c25385636f88f29c270b14708c1e10491383e47d8abb120a2adc4838ab10dbe2abc706c67b1a59382e55687cd0c7222d448a8901156e2af4704c81f1c0f235c3538e058c26137c61d4dfd8bca061c6ee4df9829e048c0c64df189a600ba6efc0190312190406e4dbf95722ab430e8b070c52281c00c8c9a9867377c3b34b318e8e218426085bd0a891d6e1bd833b040a2ad43ad8ab91bfa2cc43bf8c33113622d455987850f022a6c55b863f0c8a0bbc6f84c3396620dec19d8205156a1d6c6ff8ab8966337f45988aad06f630c43ad8ab9067607f46df8df9113630cc55b87c905de22d424f80c5113a04b41f6818d03ba18fc00e825298670dec618833b03c2081455a875b157208046198abd1b822aca701c3c5117938063f788bc9bfb0dec618875b15720cec1028ab502a237e46ff84a505de37f26ffc9151bfb2adc6fdc7811be937e65988aad06f630c43ad8ab9067608046198abd040a2ad46df84a509420b141778ab707e2207c55d889b1bdf2acc3f788629b7f0dec6df4b3186f630c419d82010eb62ae46198abd040a2ad40fe81e1013e027401f800d16622a6c6f787851beb226c5594def86f630c404b833b03c2081455a875b157208046198abd03fa027c01f809d001a2cc400e8def0c6a37d4455889b113a2acc3998769103a207c55b82ef110e094c40381dc9beb))) (q (ReplayFast.packedGroup 6 0xbbc55b82e3058a02943ad8a5b064e17ec28a8e1916fa36fc5fd8a0700fe2de455e8e3d0dee244455d87ef1a5a219c4318dab0aea306c2e78827168938f66f4881f1ce62ad25bcc90716f22ac25fdc75b14b60c9c05289571c322df41778ab70926126c17482e3058a00646ef80d515622de455e891b1c7a07846e08ab503fe1f9427d8773103a211c721803f155e2d9c0808bfa8fcb1f940064e7395621acc6f4860d103a137c3b94e3d96f22af43598e3d156a31ec3ba4b7d85de2adc24d8901122e2af45588b7d156a39745038e6f179233ba737c07f03c2227452082f91cdb0d2c1984e5d8032191406e4e1992ae0bbc55b82e3058a0c9c3dd8245156a38f455889071c3138f670c8b7991f62aec3f78863103a23cc5b68df7155d255e3ad8a5b064e255c3e288a314820be471e83c5092a226c5bc4e4585f238ac1294e3d8eb6296c4ab88a314820be43e280a5064e17ec24e816511362ae46df834d1c26094c12881af03a2078418983170662047403f8083140e01840c1895d005e27d42b68945004e0f8c72e4e0b8ef62ad24abc75b14b60c9c5598e3d12ae0f141f583f1092a290455d82f9137a2de655c8dd10626382c0d781e104a60cc400c8b4380fe281a4decab3122a380455b4957956638f4052875b14b60c9c2fd8515093a05947228ab91b7e384c1298251035e2de455e89bd156e243c48c8abb156233bc3598c1d1b562ff415687070e0600dc3418957168617424dec1e102ca145410c8dc1156a080c7268a0700fe0d6405b8331002e224c44a893b0e96182430589f70d8a12ac4de84f29c9b05f4645c03f09fe211c3b94b79920a23ec4838ab715762ac464587ef156a080c45d867b108a2de45574e45956638f448b8e6b1c3d38f63e58ab71c7a0f141f88e01157538f63ad8a5b064e1f3455c85fb014a36fc3e58ab70f762ad424e81651c26322c70cce451579322e24e816511f6241c55d8c8b1561384e0078019140e01fc1ac80b699171fbc5d081af0492384c40e88f30d4e1c0c33d8aaf1c7a2db2052c75b064e17ec0528493191502963ad8a5b014a228c52082f90f8a01d419385fb11362ae41a6833103c209447058019093a054405340a5814a124c19385fb0eb6322e6b28e19015102965598c8b064e17ec0528e6f157a1d6c19385fb191639b455b89191c9a37a2736c75b064e17ec7398abb10aa1fbc48d8e6d003219040c480df093a2d560298b549ce70fc4738c49d1aca05440544e6f95661d6c48a890b156e2aec3f78e6b1cdb029c0a88e03093939ae00c825304a222747354dd79bae2274503801904a60944735c1a703ba0a4c14383ba9c9b20746f08151092a35940544b7d903e245c6f440a59566322c03a875b14b60c9c2fd8901120a23ec4838ab9156e2aec58387ef16fa2ad47268749035e092c12981e10032281c052835900ae0cc459d8e5385f22902726c8910c121a9c719c84511e52df63ad8327120217ec4838b071566241455b88fb15761fbc645875f0e662df400c80a5014e394c0038e4c99170c9c2fd87bb0f962ad455b8c8b092609147228e331579391640f8de91222384c3f78aba9c671d6c47d8d65157602a43f7815f1c2620744794c8b9c66322c55e4e338f962adc3dd8ab50eb60c9c2fd881f1bd2244455d8e330fde029c0af81511a5a384c33b853f0a821ca2719c7cb156e1eec55a875b14b6119c00c86411c6537a66778ab099171f343e58ab70f762ad43ad83270bf623ec4838abb160e1fbc5be8019014a380c6b24b7d8e661d240d780750bf6384c124881d11e6057c0548de900ae0adc1e143278eb6296c5568327156a14043dd8b7d1146226c3bc877314822ae40f08203103a0be41a68e6719162af419880751c89399e19880750c36399c717cbe115792df65568327156a14043dd8b7d19162af47178e6b0c35399624f84a507de39460aa818c9c5f2ab45be8327156a1eec3ad8ab30a02399417782e3156e39447178abb1cd238b2732c5010f76127c2528ddb07d60fbc1f6815101420634003863303ba184c12586d3040600fa5becaad064e2ad428087bb16fa0b8c732861b1cce2af4735cbe11cd320743b94e6791c23012732cb7d09260b8c5568327156a1eec280875b1ca2388a731c1e10661394631d8019012a152c01f8e298b56184a5becab3155a0c9c55a87bb0a022df46ed8e291cc239447328ab71232387c24a8e629ccb215455d891b0fde18cc45e8619078a1c5424e4e618c72185a714caad064e2ad46ed875b0f7638a47308ab71ace398e4198de09c530fc47144e6195761fbc45e83c51c53359c24e4deb8f76140431c87790ee6184c1018dea9bb71eec280863b003209442a582030c2e184c04a85ab007d2df65568327156a240471487bb0a0218ec00c8251040630144708612864f2ab43ad8a5b04320c9c5be873f0f8a228c44d8a4115720be41a68ddb19162af4724849f09420b1417782e9156e207c43285bd1be2281c71b8e5d913e2aea71bc34d103e392c17c88d9086610c471b4e4b83e21cec3b44df18f8a18ec00c81831be21532724c3c507e20fbc1f683131cba2aea645c8eb11da392437380191b160b8c6454ddb91361d6c52d85151bb60b141778ab71c962af440f886310ca15dc44f8e5f957a246c37b88d711b2306c2e7814d08622d12725c2ef156e) (q (ReplayFast.packedGroup 6 0x218470788ba9c6b0cc43b68e1780ea137c30c49ab88ce241447d8907156e2aec4d58ab0980b1f14280877903c2080c73349ab85f2392c4d581e103e6301472d87f716b204e46f689f9129e264c01b82d50b8a21926f6c7f71c6930166028dc784d20b0a4d5ce4b11a60e8c1988769065a1db40a480770e72137c002892f13ea399c4d5829b086d34ae4e08abd1bda2adc5c0c81d10021f8c131888904d217842ed802f170200fa4e0c81d120a23ec48388f3156e2aec55886a70dbe18bc557867b1a5622ea123c0a5068a0e4c55c875b14b60e1c52082f90722281c28a8219048e2704314807f06620cbc1548dc71d0e2af46f489191222385c55b4e8788ce241447d8907156e2aec55887ef1cb7218c43088bd0b960f941f18e3d85aa2d3e0138b4f1325371e0f0807f103a371c55e8e0b91aa183426f87651c15371e48288fb120e23cc55b8abb15621a9c3f78d01112212ba4e0c247014a0d143ad8a5b070e2904247849705f214545568e5b156e24144878919157a2aec5588dc711b2235c21884330d4e1adc01b895113ea27047438ab50a02186c03a8e3d06613a1e3998767112e3a1625984f09b8f20746e3881d0a2a1ccc414882b112e12bc3f687f90ff622242f085db077609a4131803f005e04e40868b52895f22f445d874707ca0f8c34184af004e13244a289b793ea26da72dcaad048e02941c9875b14b6123c28a8b31157a37b470b89111c322ac271ec1e10ef138667218aaf0776098c5f08b670cda15743374e1790aa2aec3f788611a5a383e2ba8e5e9bdb207440f8dc7984a2ad2598c3450eb6296c1c38a4105f2119c10c88fb120e2aec55887ef1c2e207445e886310c20f941f185cb004e250c4fc899305aa1c3e150829f0659091e052834507261d6c52d838714820be41c88a0707461eec3e58247156a2adc399870f00fe0cc41978b31157a30ec40f88d70bfe225a598ca07157218a42fd873308ce234c47d890717f62aec3248c330fde137c598470f8f962adc3dd8ab5014a1d6c2478391155a1c3c55e8c3b103e137c5f08e230c35348e13483ba975b09a414c470f955a1eec55a87330eb6296c28a84670e1e301440e876903e6371a387caad0f762ad4399875b14b61454233829b1c1e23cc40e8dc70ed10c9e0d78e5a814b1d6c52d8d23114629046f68a0706960be43e280a5064e226c55c870f1c26059472484a08e1f145410c8ded140e0c9c69180a511362ae4314875b14b6228c520834b00fe0be43e2833103c2093c0d78313078a12840b280b7002e24ec4fb894d065e0aa474282ef156e0b8c16284670e1e2af471e843303022eb2387ca0711362ae431485fb11da386438786489d0b1d6c52d8d23114629046f68a0706960c9c3e280a5093e12941e281651c8a384c44d8ab89c2718a47094ded814a2d5455880190eb6296c69188a314820be43e2832711362ae41a68e3105de0b8c1748ab71bda3a140c1817d005e00fc26985d50a8e13fc2db8ab511d62af440f8cee9d0b12845a283c500b60c52718c49f1c62094a741c6c711aa00dc199832f12a20c0c73dc9f5130607da708c8951a01377e4fc89b49b83393c2504b5580322d546ef4d23956602943ad8a5b064e3704503807f1c220b1417782e305d22adc6918ab90c520d6473d8ab50f76340c55e8e3d1cfe38b44318abb0fda3a061f88da111a139fe40e87750ee6078426f8331112a182a73dca07157218a43ad8a5b1cf6395455e8e6f91d623b436d8e3e9a470bbc55b82c50eb6296c19380a50f9a22d444c863f15762ac43f78e6f1a462af2737c2ef156e39bc677881d103e39f63ba8ab49c231d6c52d83271b82281c03f80a5093e12941e283eb02ca290417c834b1bae2ae431483130662384c0d78e109baf1d6c52d8a07093e0fac520834b094a05941e2807f0f9a375c7228e4d801e02da6e0cab3014a1d6c52d83270bf6370416282ef05c62adc73c8ded1bbe36fc73d8ab50f76393425083eb07e2229273dcab10e6639ec55e881f1bd139ee47588ed103a1a9c5b688650ed21d9c55785c509da17bc5c186089bdb029473c8019064e17ec03a8ded157a2d545838de91c7a207c3dd8ab496ab19040c480df16aa128273cc7cd0c8a22d26e0c019156602943ad8a5b064e119c1d1849f078a0fac52082f91cd62ae41a68313035e094c12487bb0f96078455a8ab7066237041968733010a39643b44e6b8f9a39aa73ac81d11aa39d273bc055024a01c273ac60d09be1dda5bec1a903b92d1600c80d492af059424e40a5814a1d6c52d83270bf6145410c8957058a0bbc171849b09262adc5a28ab30f8a228c52082f911362ae46df834d1cea2af45be8a0700fe38f4198891103c22aec71b8ab50eea207443188650fea397a5bec8a314821d6c52d8ab9069a377c5be4e758eb6296c19380a512ae2d1455982e30926226c55c85fb1b7e228c520834d05f20bbc55b849b058a119c1d188d311f6241c55d8ab116fa281c324807f06620cbc1548e191c2605bc0b48437135226bc4fc89df128625545cf803710c616744334e1983c2234c3e283a31c3239ce55a88450ee938665fd8865186616f426f854a97f739643b2814d0c192df652d8a4105f21f1400c80d500b60c5c0d7824f16f2085c3f28009099e13ec03885470ee600ac2d685ea96f306ac1dd4b4592ae) (ReplayFast.packedGroup 6 0x86447986a71a521c1c33d8165155e2db41718dd11af2371a3f2c75b14b6091c55c80a515362ac431585cd04321f0c479881d10c221943f787f70fea0b14559884516b2228c55a8a411c960be41a687e5078a0c4c18a81c112fa277c4a480270d0a045c38447e5893a05f40a8864d0c291f0e35386df1a52183e33d8aae848f0e4c12387e50f8630ec55e860f156e0bbc24f84a507de0fb401782ef155a0e4c45a8e07103a235c67786a70d7a2ac4557871b0e4619b42c3888e9c131c8c4474e07910e16344464e05914629026f6c863117a0f8c16a460f87261f9444c8abb18762af43e1875b14b6091c55680a5113622d4559889d0fde29043078cef1562190c503801d069637b41e28863058a39126f6cc03093d183e3ad8a5b0f860e4c3f2889d1482226455d889b15661fbc45a8c3b157a091c55680a51536207440f8ab50eea07843078ab10c8637066b78a068c1f1734701860f093d30ee3f28247155a029454d889b18762aca67bc155094930ee4758cf71b891f0e3f28247155a029454d87c30f721f245598ab5156e13a467b8c3b157933de274873319ee23aa3f2c247155a240448b8abd15621f946774d0b8fde37d23f2c901157a091c55680a51536245455b875b14b60e4c40e881f156a1ee43b9877503c2080c0ff889d148235bc5038d0b0fc935be17c807f1cd9342e48a8ab712162aec1e2889b1c022aca3f2c901157a245c55886b3122a2adc2e6861f1a1600343f28d65115603640b287069a17141425e803f0fc205f43f6849d0c1f0b14433424787260294307889b048e2adc3e482ef116a127c25286350c7a22741f68df9172f00741e18b7d04a5091e1c9860f11362acc44c8abb048e029454d87ef172e22d431a8cd515612e5e0528a9b048e183c5cb8abd0726226455d889b15661fbc3dc8ab51a162ac431a8e03093e12841718181007e1b4c7024d0b8b9a12ca601c2c510c52e5e601860f848e029454d89151216245c55b8abb156217346fa84b38fde2182123c393103a091c1958ab70f920bbc443849f111a0fbc1f6858d005d0cae40e88eb157a0e4c40f8ab50f7222d444e87730eea18d431e860f1baa141c0ff8dc1076e00341f78d0a848f2074480891512162af455b8abb103e2ad43dc87730eea1424283820303fe00fc00680fd11360ef455983c51c010296052839315720e44503838714821d6c52d82f9048e08642338515068a12cc55e832b00fe18a4197833103c210c42198c05172e235a602c6b30d8a00dc4a9894d13de27dc4ba893b002e02d405b805f02f12e5e31484af156a1eec73a432b814a0e44123832b156a1eec6028ab705de395c25189b90bca379c0c08ca9172d30160528345070e29041c98ab90eb6296c17c82190a2a0e44503824709662af47048aad06562ad43dd8501180a35bc70e89b89adf08c43bc4bfb9ade0cc2195caad180a08643ad8a5b014a0d141c98ab907220e1c520824706562adc17787cb0a2a281c2598abd1cae26e431985e517f6223a6f1c3f11826061c2514bfb8fda2fec695c3c507e222f455d4bfb8946378c0c38767102626ae3998ab286572ab460282190eb6296c28a80a5068a0e4c55c8391140e0e1c520824709662af417c8e4b1bda38244d586331a56378c703876715661ce446c832b113e2fec55d81651c6e0b1425149ab940e12cc55e8aad05f226ac7444e09878a0fc455d88bd0fde2acc3e28e48935707cc2338a0709662af455889ab1566227c55d8e37058a26e24d5c733187626ac70c8aba9bdb1d6c52d80a5068a0e4c55c838714820be410c85150722281c12384b3157a301430e8e0715661f1472488d70d4e388c30a4de389be382446b49ab8fde22f43a383e3095626aa695cbe11c69301610c875b14b61454052834507262ae41c88a07070e290412384b3157a0be440e84af156a249e2808cca895f207428a881f156e0bbc3e58de7110e2ac43f6880110062acc55d8733095e225a259c2f91a4212cc314807f0662249c1974bfb816e02cc00b805d127a24ae49580049373393c25149ab90c6218416a8573132e13244ef89b8924f01fc47588ed0d4e340430685f10be617bc5578b6d10a22ad472584ef000a2cac493813f13ee02dc49d80168967300c55642478eb6296c052838714820be41c98ab90722281c1a2851508ce08641238ab30f8a12cc314807f06620cbc15489ab157a10cc5fd88d71bd21b1448c8911006e2adc55d894d1c1e27dc3fb87f51322397c16a886497f7078440e8e0a935702941a2875b14b60e4c55c838714820be41c88a07096601fc19783310c5217ec1238ab308ce0e8c48288fb120e2adc55d8ab10c9226ac17c807f0662078455987c51ce60be403f832f06620aa43148ab30f8a08647258c3309be13b42778bfb1a0217cc595813f1c26378c3834bfb91a61ad421b8e5b135227e46f649ab920a2adc46981e10f8a119c40e8bfb1cf912ce052839315720e44503875b14b60e1c5208497091e0d141238ab30f8a2ab469582f90a2a08646028ab513562af47438ab712322ac431788d711b21ae435b8431006e3a244a6832b13ee24ec00b80b500ba2cac39c87670966225a743cab30a2a119c44f8e869d130cc4723c76d00ea391a743cabd1572392c17c8abb1c6e23641508e0f0fee399e6f682d513f2264a707cabb10aa)))) (q (q (ReplayFast.packedGroup 6 0x20743e18a4105f20d3463a8e19015a059424e83c5117a22fc18a83130d061bfc14080271282251c4fb89ef129a25d401b81750b4602c429240ad8c56386417c834d18ea20744ee8219183a00dc4a7894d13f227dc4a189b5127635943f68e1b15661f0444485bd0e0e1c2446a86831172132c1978315015a004a265c5250a4e12ac2654e1b8ff21fec0134e198d0a37a61f288be9acb22f445d83e507c61a0c0134c75855a0aac19649dd8866254635c88da8f870bbc1f58c5b0f861fb41dd8e1f04c609ac134817d1c3600fa3e1c3eb156222ec33b867b155e387c59d83bb02fa157433686dd17b918163ad8a5b048e2ae40528a9b08ce0864302834507220e1c5038a4105f21f0c4a88aad00fe0cbc1988431086607844ee86f712222aec02f8b3111ae35943628c3b964e2e7a598c433086201fc3188219103e209455a80371cea254c3d789ef156625d43f781790a31277603f8ab90c622ac46f486b3103a207c3068c75156925463e18247014a2a6c3028391140e1d6c52d838714820be4247834508ce08644a88911157626b44e0c8d9086210cc6b287f700be2e7c4a0894313ee27e44a68993006e0b542e1886480bf017c1f28314935b0e1c40f80fd156a1ebc452495191a62ae431888551562246c4a88e1893070744131829892af10c45a949518b9a0be41a2881d104e207c4128ab51bda05a401b895113ea260c4ab87750ee6078426f8331015e14924abcab505f20d1410c82390f5e1df455984df0a4a02bc0588331062e06d40fb47c3848e2ae40528a9b0c0a0e4450386310eb6296c1c38a4105f20d1423383a3157a241c55885cd0f862ab403f832f06620aa44ab86b50d6226b24abc7070c1a05a427289ac8f87029454d8907156217343028391048e193447d8abb1572281c3ad8a5b070e290417c834508ce086459889c10f86219443088f304fa211455a8e351c9607cc73346058eb6296c1238ab9014a2a6c233821918762af44ee8aad0c0a255c4888abb1b56236446b84310d8a00dc4a7894d13f227dc4a189911c3a1fbc5cf8ab3114629046e9c2f9069a32fe1f28dd9117d255e55c8625157a2154558891b0b9a1acc1f888650e0e0b144ab46058eb6296c1238ab9014a2a6c4ee8aad0c4a30ec55e8605103a209c4128cbf0dee244455d8dab006e253c4fc894313aa374c16282e91cae1fb43f78b9f0fc22acc08688a3005e29042c182f9069a0f94715ce2b0eb9395e45e8867117604842e48687004e1af42f7827f07c6181c520851711461d345594dd3904a209c3ad8a5b048e2ae40528dab006e253c4fc8943103e374c0c4849d1ba20f141f588bd117e29045cf82f91bb3047c18a4dd39536189410c8a07003a01fc1ac82511d0607846808895066132fe61d8abd103e2ad440e82471572029454d89dd155a189430288551562246c2e686b307e21c1c0b2849d058a0ba443387ed07761f8413587731bb2388a4eecc3b157a18141238ab9014a2a6c4ee8abb07e22444558862b0b9a386440e881f156a1dcc6f687750a12141c0b28b791ba6300e709803e93bb181461d8abd10aa091c45b891b01fa1bdc2fd8ab90eb6296c0528a9b0432300c3f787f71566228c52082f9069a236446b84310866395c39282c510ca170c01b894f12a627e44f7894313ba2e7c36483e5197e22fa72bc6a70fde2acc3f683c507de0fb445f8949062600bc33b819b035e225c3ae86510b0638de3368aae9807181461d8abd10aa091c45b891b01fa1d6c6018e030e4903f640e881f156a1dcc3ba85090a0e080c0ff803f001a1b5c0c080fd1c17026c0b1460598762af43028abb07e224445588e19048e2ae40528a9b0c5617341f8881d103e2ad47058aad0d661c1c0b2849d058a0ba411a88670fda0eec3f0826b1bb21df4711c4bd0a15382e40f8ab5103a091c55c80a5153618ac2e68ded02ca382c24e4e139b8e0ef26f6c7070e121a9c3568677155e19b4337855d1ba925263fb88bf06260c540e0811f12fa25245cf4d65917a21846f683e507c617245a74ba3804e25264ef89488c0b21541238c3b116e246c55e8ab90eb6296c0528a9b08ce08646b28aad0c4a36ac70988d911ae10c43628037129a27dc4c88e1d0fde2acc45187af14822ad417c834d09d22e8c3028b831865387645e886304f60b52709c6251b561bdc2338219103a209c40f8825156a00dc3d7894f12a62acc4fc89ef0fde27544ba88bd11760f1409081790a32281c0c4849d058a08d4433877d0b92137c3438e0f8d7a37be2f786068a33189403f8359016e3a0c30686090a3222443a34d65848e30ec55e88b710aa246c7078e13058a126c24982451aca1ebc6f74d65848e2ae442a875b14b6029410c8ab50f9e1cfc4518a411c6e281c31b8c9b01be359443288d700e216f435381330e51384e1238c3b157a22dc42a891b1c1e2ae43ad8a5b04321c941e283eb092a29046e882f9117a22fc18983150fde1fdc08f8ab3173e1ebc4a28ab513ea392c4bd81c09c1f1d6c40e881f156a1ebc71287251c170b8c11a877d0a12141c01f8dd5077a09ac6e3c0fd00191c9624e87150e4a06246b386149877091c55c875b14b6029454d88fb120e2aec558862b0fca2ab461d8d79903a211455a84e90eda1d9c61988910e72181c3588b8298771d6c52d82471572029454d862b0b9a) (q (ReplayFast.packedGroup 6 0x2aec1f884a31372378c445871f11a102b640e85d7156e0bbc1238ab9014a2a6c28c8391140e0e1c520875b14b60d143e18605015a0f141f783ed117a00bc3f6882d1116178c55840ad903a175c55b82ef0a320e1c52087c30c0a091c55c80a515361d6c52d84a302ca02b455881870d36222c1dd85e30d3f098c017469b900a201c01745d7814a2a6c28c8391140e0e1c520875b14b60d143e1860508ce08642eb869f15760fc469a8ab11282061c34d84a311a20b143f6886292832d044688da10fcb098c1dd469f85f227022ebc51907221f0c302881d103e2ad42eb8abb0d3e090c11887748d3f0fc425189b9030e2d043f188d104c636822ebc7c3048e2ae40528a9b0a320e44503838714821d6c52d82f9068a119c45b805f0b862ac42eb89ad1559175e03f832f0662078459845c3904a209c61d89dd164e359228cc6050eb6296c1238ab9014a1a7c5588519156e0bbc24f84a5078a0fac1f883ef07da06245208abb005e007417c834d0bc622f41898e310fda06bc3e087b5111609245598ab5103a07843a087688a331a7c558824715721f0c302875b14b6029454d85d7148214643f282c505d2219443185c30fda25044abc34d05f223642188433006e253c4fc8943197e2e7a4a4c11f117d1f9628c875b14b6091c55c85d714820d3417c869f156218140528219093e12941e283f103122aec00e8e2d1c6222f455989490f5e392c55a45198bae290434f8ab10c0a1f94174851915760fc46d084a111a225360c38b408a331a7c55885d714821f9417482e3058a1f0c40f8ab5104a209c3ad8a5b048e2ae41a682f90c0a029454d82190a3221643f787f515661ebc07e8aad0c4a36ac01b894f129a27e44fb8943136a24ec62680130995146640f881d10ce22f41e284a102ca061c0c08189005e00fc503855b0a321f844058ab28fcb1f0c40f8ab50eb6296c1238ab9069a1814052849f0fca0fc455680fd0f5e38922ebc69f1562091c55c87c30c0a1d6c52d80a5153608641f588a3093e128455982e305d205940c38181031200fc0178a071caa348428c8e2d11422aea28ccab50bae165c40e882710b214642ad8aad0da614242dd469f848e2ae43e186050eb6296c0528a9b0c561a7c55b82ef093e12941e283eb07e20fbc1f6816514822aec01782f9069a02b418988bd0ada0a044ee8e1911b230744ab4d799b0e00da34fc75b14b6091c55c80a5153618ac3e186050b9a348452082f9069a1a7c4308865058a1c3c24f84a507e2059455d87070d6e30ea34fc75b14b6091c55c80a5153618ac2e68d2114821bdc3e18605103a209c4128d79058a0ba443387ed0fc230ec55d83f111a21284097858516ce1a7a61dc9dd1c3230ea6bcc4a502ca37b2690c60507d6127c25082c505c60ba44328867167620743f6814f024600fc017855b0fc11f0e55e86050eb6296c1238ab9014a2a6c3e18391140e18c46908ab118222ab46bc85ef155e36c636788ec9af3340435388ec9a43091c55c80a515362af43e18391140e18c41c38a410eb6296c1a2860505f2348400e82190dee34d455b82ef1af22ab403f833103c226e41e28313035e09343da8ab5186713a46194d7991da364c3738d8a9a6b1bdc17c8a0708ce17344308865058a09f438782d5132627e44a18c4d15760fc44dc4c4d80be2e7a3e1c6050f862fac55849419d022aea3f2c2f9093e12941e281890626281c00e81af00fe398c12447c3848e2ae430280a5153618ac4a087ed0f862adc17784a502ca20d4477888b0d4e16f438347c3814a2a6c1238ab90eb6296c30287c307e22aec31586f70fca2ab46bc88ea8f87127c25082c505de05943e18ab69283029454d8247157218ac302894116d22ada4a0c5cd19d62184162881d094a23bc0b28c4c8f8718ac2e688650e0e207435388ee8c0b1d6c52d82471572029454d8605156e0bbc482890f12322af455d8ab10f860d141c88387140e290437fc6ff105b18ac70c82f913ba086441688d911ae10c435b8037129e27e44a189791c36395c45f83e3004e15dc2bd87090a4e02bc0588331062e06540e0482d85f218ac4ee8ab7015a20b435b859d0b461c0429288b901620c52416c2f918ea20743f68e19156e00dc4a7895513f2277c4a189f11c36395c55988bf0f820f8c44480270b7a15ec380851f105a23543b2832c8dff27746b2894113ee253437f88d911ae10c435b80368dff18ac6b2894113ee253445d82f913ba20740568c750dfe00dc41485a3156a14943da80af1cc61dd23e1c75b14b6091c55c8605156e243c55d80a515362464558862b120a2af417784670f862ab467786b31b5a36c470e8a4105f20d340568d6502ca395c69a4e1d8c0a2adc4828abd0eb6296c4878abb048e2ae40528a9b12322ac431587c3155a2ff421886b31b5a119c6d88cef13ba0fac62d88a302ca2acc60e87071c3600dc2e388bd12aa009c4ef827f13e22e8441647c38eb6296c1238ab90c0a2adc4828abd12322ac44878abb014a2a6c31589dd05de387446c88d708621adc01b894f13f2250c3e18a4105f20d3470c8d651cae22fc1f18027078a15dc24e81650e11395e34188b9004e0a0418947c387d6316c3e18b3b07760aec0a78e35906e00fa70ec75b14b6091c55c8605156e241455e89191562243c55d80a5153618ac4ee82ef08ce) (ReplayFast.packedGroup 6 0x241c55e887115721d6c52d894101fa228c24e8a410312281c6b38725166314542338219155a36fc03f88d70d8e3014593c43111b126e60e382290f861de24a1c8711572029455b87951566250c4abc5d7108a123a4a1c89f123521c64808917157a03f455885d70656253a434c01901bd181631c894e8baf02943bf8ab50bae18141f783ed005e21a455c8b130f060bbc2f08ddd156521a63bf8dfb156e0bbc2f08805111d18162eb8ab5014a1dfc3028ab916261e0c1778ab3094637f4391c49f072226e2302c3931286127a2ebc75b14b62ad424780a50efe175c55c8b130f0621a455989410c0a0f141f583ef07da290401782f909a638aa302c0fd014a175c55c8b131232241455e8ab50f062acc4de848f10e20bbc3ad8ab1091e03f4052877f077a0eec15d86050722235c35386ad155e040c08080a1007e16dc30d4605893a387c00c8df103a2094a2ebcab51bfe0292247c0fd014a1dfc24785d71536181455a88eb157a1c8c55c87a10f362adc55982ef110e223440983ef0946061c4de8c7d1b2d1c8e54d877f0726226c45a8ab30ee61e5c55b82ef110e223425287230b52365a302c0a50efe1e2c3c78785156e2ae455982ef110e0e4c40983ef093d175e24780fd014a1dfc3ad8a5b0c0a0f141f583f114822aec59382ef09162adc2eb88eb157a2cc455c8c25155a235c362895711792cc660c8e79155a281c3ba81e11add2c9e30283ed07de00bc24780fd014a1dfc7038ab70bae23ac55e882d15721e545598c25137a134c3ba8773040613fc01f8181094a08ac405875c937b2ac44a7ccef155920b61c98c19164d1816052877f0c0a0bbc69585d68c0b123c052877f093e0e4c55c86051759123e052848f05de0b8c2498ab7129e26f454d87a1105a2ae24dec0a50efe253c24784930c09253e247894385de175e55b80a5156a2c4c3c088568a331f74339448f81fa02943bf85d71572123c54d87a10f1e2adc55a890512322af455888d719de1a9c3568aad155e31f43ba87730a32080c0ff8507092a00fc00681011c1525061a68e048a33235c67786ad155a2abc63e8775040600fc08083bc891f1d6c52d85d7157202943bf851907d60fbc247849507da29046e8802f1bc22ae44a0877f156e1e5455984d3078a202c3ae8775045a39124a0c77f156a2c4c3c185e11566204c44446058eea080c4a04519814a14643bf8b308abb1af455745198a322af43ad8a5b0bae2ae407e80a51626243c48c8abb156218141c38a4111b2235c4ee84310d6e1ab401b8aaf129e27e44a18d650fda0eec3f0855d077918160528ab50f062acc24e8b130efe20041dd87e1111209a413185a70bc200fc0bd802e8a33175c55c80a50efe1d6c52d890511f62adc55d85190f2a0f141f583ef092a0fb45598a41005e374445e82f909a61fb471545d7814a245455b860512162aec1c98917113639ac70f83c513790cae6f585011cc103f6052877f103a175c07e82ef05d22adc1958ab916261e843ca8a9b156634ac1f7802f09a6202c3ae8d3584521dd2695c2e31281348609184a086572074052877f0eb6296c1c9832b11d62ab455e881f156a226c3ba889d156607845208797153639e46e04c4d8f421e5c42bcdf5157103f605285d7103a1dfc07e83ef07da00bc7038ab710ae34aa593caad113639e46eb40fd8bae2074052877f093e0e4c55c80fd15361e843cd8b27156d03f6052877f103a175c24f839101fa26e46f38ab681fb02942eb849f07262ae440e839111d62af461d838714821d6c52d82f9140e0d143bf89b901fa2ab4314807f06620cbc0f08e74987720745d6c77f156a2c4c3c18b27910e200455945d7903a02943bf875b14b6175c55b82ef122a2ae459383c507d60fbc24a83ed1482374401782f9175a2a6c3cd8ab3102622242c48e2a975b20742f0869b11112c9e2eb8ab7122a2ae448c82ef103a02943bf8b270a2a1e6c5598b9f90021f844448b818b4e2de62c085e6964f2a6c40e80a50efe2c9c55a8b31877609a44a04b278bae2adc48a8ab905de02943bf878317022aca2ebc81d014a1dfc2eb82e30926146455e881f156a20b455c87a112822a6a4e0c4cf097d25061dd826b0f861dca416c77f0eea1dcc5bc86050f8713fc27d8c028baf029442b8d2b103a02943bf875b14b6146455e881f156a175c07e8917155a2ae441683450722281c31487c2905b029440e8519157a207c55a85d7122e2ae43ca8ab30f422a6c3bf80fd155a1d6c52d849d114639c40c48a411b7e281c1a687c380fe39fa2ebc51910aa02942eb8ab912361e5437fc89f1565175e052877f072612743ba87730406175c302ca9b0f2e37d22ebc4ff007e053c1de451990aa02943bf890115722c4c3d08a9b11e61dd43b9820309fe00fc123c15b077902b62f78aac814b181428c83910bae2adc17780a515760fc425189b9030e2502052c0ad0bae2adc17782471572029454d85190722281c1c38a410eb6296c1a287c30c0a235c35386ff156220b41e283ef091a0fb445f802f0cee26d62f1872c905b1d6c52d80a51536091c55c87c30a320d141c88a07070e29042eb8ab705de1bfc55886050946061c0c089ad0d3620b2059c05d016526b641c8e34905b222c44385e30bba08fc0178bad007d1bfe37f8ab6815b175c55b82ef0a320e44302881d015a))) (q (q (ReplayFast.packedGroup 6 0x25140134937928e009a002c937000924d649a8004926324c4002492f925e00126b3c81f1cb135963128db29a571ccc6cd4cdd86ba337268ec3971cf132d61cb8e5c989b0df46cc4c3b8f0e3472478c90511e130664888cb496fb0a1c5be4c058c6a184a4abc6291a0120b64498303037e1d222e1c28505e912be0b9835d08e5125609a86a5091f00b4208434b80320372195c5d50a890296052843d087e00fc195834b091e0bbc64887b5111a16a43b9448f956e0d2c19580a50876296c2208abd087a10fc01f8413091e0d141c9839109020e1c52082f9092a2ac446c8345103a255c3dd82390efa16a428485b50c961cba24ac2f90826170c55d84af046d123e55b834b014a10ec52d8441157a10f421f803f0826125455c848f156220b44508a4105f20d3446c84af882620742578aaf11b60cb435e81e1155a215e284877c905b02942208abd082623640528441157a2aec55c834b065610ec52d843d087e00fc209881d105a290417c834d12ae1eec3d78ab30fde34b433b88bd11b60f143538c0510ad20b61a580a508822af440e8abb065610ec21e843f007e104c1f588a315661fbc41688bb11b619dc3538c0510ae39a2602c5a90a122d5639687270312192a257c5670fc21fac5a083b90d2e19ca24ac34b0656029421d8a5b08822af420987b91132227445a8a4105f2125455886430c6a281c0538aac892b2aec55b84130b850d2e1a5832b014a10ec52d8441157a10f421f803f0b2e104c2478ab10bba125455c8c0516aa0e441c38a071482236417c82ef156a207461d84af111a222c54d87c10fda2acc399874711b60cb419784c302962eb603b8b2a96ab029421e843f007e17741778441157a104c5aa8bad11b13016052843b14b6372c1ac8a41140e0fac0c48bca975b20745cbc69b11152d561f78187094d1256177839311361f2445a8495113a190c31f801d04a6094414a8e269663159c3f0448f814a110455e8413091e23624dcc183094d25062dc85ab1119125644385ad111d11fe20980fc865702942208abd0656246455884950f6a10fc21e803f082631f42eb432b814a0cac55c849508822af421d8a5b082611fc3d788a31282290417c88d912af2074302cc730ee911fe55b80a508822af42098ab30c0a2ac446c80a5082610f421f803f08822af424a8ab312222aec3f7881d08fe22ec46d8e690cee1a9c4ab447f892a02942208abd12222aec241832b08fe10ec21e843f007e104c45d88db0cee1a9c42b89578b5e14243f58aad07721af439248578d4e1df41178857155a1af44a1caaf10e3159c33648578c26186c31b80a100a60c84452482d89fe1eec73488d88c0b0cac55c8ab70f2a029424a8441157a10f421f803f0826181454d85cd091e390c4308aaf0fda1d6e2b388470fc1123e0528441157a10f421f803f0826123a302c4ff0f7639a446e86b3155a211c612432b91360caa2e1c5c311b10cae48b8ab1014a110455e8915156e242c55d84950f7210f421f803f08262acc3f7832b15361e5c2e686048e4b19c4557460590c22ff4734850915590cae209832b0baf2ff455640fd81fa2ad224ac0a508822af421e843f007e104c1a5891915622364247cbfd11b6207455686ad155e159c5f383b90fd5123600c854a8917159c2dd434b956a02942208abd156e207c11bc41311b103f65dd8ab6814f0d2c5ba40a5814a029c54d80fd05de313455b40fd814e2a6c07e8ab5091e02942458237014e2a6c07e8ab5091e02943bf8393093e129444d889d07da2acc3cb8ab71922053c0be8b96846f029c54d80fd156a123c052823709172ae43d08c04846f029c54d80a51bea1e6c3cb8ab9122a2ada07ec0a50f1e1e1442b40a78e4a0fac520875b14b60be41f683ef005e0f14052877f014e2acc44d84d315720d344058e2a814f029c1778ab70e4a122c24a85d7091e03f4052877f0f2a2ae445a863f156218144228abc814f12542eb848f014a20b455c80a718322aca053c4950bae20b44ab8abd0e4a0fb41f7802f07d6290424780fd014a1dfc3ad84d3014e12341c88a0714b62ae41a68943046e16dc280803f155a26f459885df02be235c39686bd0f871a3c557423789a61de411582370eba16342a340a7892a20b425287c30e4a255c55e83eb14821d6c52d8ab9069a0fb41f7802f092a175c07e80a50efe2d540c085df014e140431985428f87125425285d712ae2af439283ef01fa26f42808ddb031a39940a8861a8e4b02943bf848f0bae12543e1872515720bbc55b8795175a2aca3e1c48f0bae12542518871014a1dfc39289b910661f0a438c85110e126e624785d7092a127c17180a50efe1c9455c82ef156e1e544dc8ab290e3213c01f815511d91c961c984a1116a39e431f8e4e892b1c94052848f0bae124c438875b14b62ae424a8dd11a562acc1f58a4105f21dfc7244d2b957230663ca8c0590662ada392c5d7091e20cc3924943870e29041c88039057e2eac053ca07014e296a392c5d710e22ae40528ab70f2a2acc247877f1286241c3e18725175b0b8c4dcc9b9077a0eec3ed884704d61d7401f84cf1b8d1f0e55e875b14b62ae40528ab70f2a2acc4a0848f175a0ef43e183ba814f029c59847c3870e29041c88a070bae123c07e875b14b6211c135803f0f86056c0ab861b16612eb615d83ba8e4b) (ReplayFast.packedGroup 6 0x3cec30e8e9b116a37d43bf87c70f6e06ec55b8ab50fde2e827a8c0430be618227a4cb511e922c9279dc6b3083610b421783d31a6e386445e86831ea22d4479d4f518ff637d27a7cecf1e6e3d361b18ab89e9706c412b4f498d6e3bdc60d8f478d0639c438340b3885a10ac21782fb0d6e1acc37d8947164a25bc4b38b5104ee0ec40778f1701653cce52d8a071e662ab279bc64f1a6e1a0c70c842d085e0bec1e98d811d463cfc0d88ba31e6e0ec27a2cd811d463d0e0d88b489e8317cc02586089e7f0bec7518315126e01144b780ee9e7b3a8c5a84f3b92e62c9460d81750e0d3ce646c82fb07a60a9c1d64f37931e095a79ac3d3117a0eb446c87ed1ad709546b54f338c7a3ad2798c1e118693cbe44d8ada9e5b1f1c45a4bf78d8a2fda795c5a30c0d3ca63628c489e4f3a945134f2584ae0ec277bc6b71ded3b3e7678a409e4738943804f21949a207c5254f1f8f66309278ec5010c353c6e280877c9e331cdc39a892a9d9f3b3c5584f178096022a78ac2c509493c4e0d5826c9817302c1974bd180ea2f42788c3950c7a313404b8615067a1b74787c443007d3c361e384ae9e172a6420a8a6c9e13025c621c63b18853c1e284803e9e0b03843374f0385460aac1104f01854e2d4a77fc8d10cde3bf61e28efb81c20eba77cc32f18ea39cc0444ef798361c0277ac81f15213bce31c854c8593218c43082c91c493bc613087e29ddf0f1c770c16b08e53b3e7678dcd1dc22aea776c15509453bae00882249dcb00442934ee1957a0bec5128ab906c6227c55981bb0f3a3b741e283c707a20f3c543831700b63b8435386b90d6e3b7c46c8b39082610b452d8b251af22d444c88ee9156e200c46886971dca2d9a774c7f11dcf172c4304ee590aa0bb416c84a3093e08841be81e1031a328c1a14edf944a227c559881d1d7a2ad476f88d10cde19b44088b4101ea03e42b387dd0ad2077c00681ad1dc7082401f4ebd83761ccc61d882b1d793b861b1889f156606ec17d879d062e016c76e83c7150e0f3c1e883c511b6235c217842d103a3b7c46887ed10061d343a48ab70e6a1cdc4128b251af22d4449589710b9615e402e81750e093b7e4658b670fc21f8c33485670ad20a1412e8261001a00fc65180589daf0bec20d83c71dad3b760dd8d809db706ec3a64ed995f6207c57a4ed7862a0ebc23884af08e6011408782c700c225746a84ecf94823b3c5584ed58a021ecc6494ecf957a3b2c7678ed38d5a2aba768c3631d470bec7514ecf944a0d8c5578abb11b6235c217842d103a227c55981bb0f3a36041e283d1079e0e9c75b87ed10061d2455b8891104a19745928ecd8cf22d4275bc7e11d6e2342765cec515753b2640f8b389d8f137c6af4ec591322ae2761c5cd0c5a1c02760c5f7125d3afe20d88da9d6f153c75b4ebd8e962c942bd8b509d771ffc01389e89d731e9c5504eb78cee197a75ac0970c293ace2fa88969d6307a40f28b289d5f19e4756c5c70e013aae0b284a29d530b4c2384ea786fa3a9604b833c9d470f3c750c1b706253a7e1138225032a07e274ecab11d37187c54d4e9985a60d6c2384e9788560cba74ac7ab0ee53a4e2d485e69d230b244324e8f885e10b45a94e8d80c224c44af4e8b80ea0cf2744c0eb16913a1e4ae89449d070d846c04e818096198a568cadb15861aa45684dc58e66371273fc8db157939f617d88969cc7398c0764e79827a012c08780ec9ce725946a84e7182ea39b649b89749cd729143548a429cd32ac4733caaf0d522ab2732c97102e9398e4b58b249cc317bc3044e5f9cbe0da41af8a1a9cbf28841b18a3c9cbb236c72dc41b150d396672c835706c628e272cca1b069a287272bcddd14b527d61e389f495b32b6472b8acf0d7a2b0272bc6ad0d662afa56ccae5159a1aa456c4e5584ba1f9a727cae10cf62b52724c6e71c8b1ba401f4e318b5616d42a54e2d882a38ae1e684709c4f09ac6ea4e258b9617145a94e1f9c3e28741b689fe9c3f0d641ab89fa9c3b12ec3394e1b86da00441134e0b85760afc0d64dff84121df26feca6914fe37745804dfb8d361f826f8c03d0b621fac4f1826c9bdb1ecc3b94de18b6a144a6dacdb51bc137ae20d842b14ad36d646d8ddd1b69378e0ad81049bc329bc6338a549bbb10ac46d4cdf94f62994180842b07591bbe5778a3715ee337c53646eb8dde00ec3754ddb90d621d43f04dd79bae376c31586311419376e54f862f1409375e5708a150c5a2a9a6e8c7990f462baa6e5cadb0c5e283a6e0cadb0cf62b426dfc09d067936ce17982911b370a143f14d998fde29226c3c603066127e63f089e3103527560d489d493ef06ec5d249f585f60d6c68a49ef882a0d3c23849e58ad212fa4f1c7e105161faa4efc17306ce11e24eac28703ad274e1808415069e2dca4e7c1b9174120b617c882c936310ec5f145c3855e170a013c9b1004d00164d88004806f277c01b493593be24d24e3c9df139d25de4ef8976928f27bc4a3493793de24da498c9ef126124be4fa892e92f727d44bd496593ea25924aec9f512b924fe4fa893e8e7b27e439e49a793f227924c4c9f913a9261e4fc89c692ff27e44c4497993f225e24adc9f912b525864fb89a692ab27dc4c3495393ee25fa4a5c9f712c11cf64f1873c8bf3274c2fc403792aa00da4a3c953006d009e4a58026928b)) (q (ReplayFast.packedGroup 6 0x3e6457687ad0eea1dcc0f084df074a045c56543a586c60bec31486070c1a224478481b1034a0e941894f9983761fc418b874900ba3c627cbcebf14793e563b388910c0d3e4e41388d89f233e3c7568b4d1d871a0c3fa88ba9d5b1a141eb88be82d317343168ec31d5a1c1c34281689f1f0f547c6c7f711793e2e15182ab04493e2640e88d89f0f0f5445e4f85813a00327c1c42d085e3302799cf3314813c3e2228f0e98c7137c6314f798c763ad27a7c73b03ca1da226bc4bb0b06135a79fcddf16a206e46e14f39927e2512799c0b315793cbe38081410e11369607086749217172c2bd886089c313847c149098e662bda2ebc2a1044902ce2eb80b31e6628ac4848915151a27d479749099e662b7c79980b30bae242457183d3117a1fbc79741a39746263c1e982fb0345242651583a31216242454683c706b63692496cc0711b206c40a382a712593cce5128f790166175c79f8f3911b61acc3538f3306923d3a79cc8db06c23ce279fc41b150e2454685c3d3117a342c55b41a3974a3cfc0d14f838be2181a7c0c2cf0fee218a7bfcba303763df64f387fc9ef7137c0434f799b9a02ca7b7c7e1119219b27adc63916653cf61b08cd11e793d661e38e9882d305a45a94f378b5217aa793cf6f0cd902ce0598ab89e0325740304a29989a00fa059cab10166043e1b18a248167043c7938a290c9e02cc46d8c070d7238647804f27821e3cdc7ac8f269e6f3cdc7ad4f778b961c02736c7030e0204f40ba85cb1cd93dd630f85cd1a2e046c3834f7388562dd2653c011194e02dc02e808a9ee315443314f6f82b619ca7b6c175128e25d27b2c7070aea1c0a7a5c7a700223d92791c20d0ef93c2603c892b0be2225c25ac4b50c0d3b5e2a787e09da7081c19d4ecd885637660f58c0c8df3000c27a431185f61be20d1cf4b0761043e0878ab0822f1eb4612410f8bae043c7698a2511b6106c216842f11ae045c1b08abb15722abc543862f121e3b4455b882519a23da45a88e250cf21c0208bc8db0836235c55d8ab9155e2a1c1b1890f156e20947b48ed1022e19f476641179bba296c46b881f156a281c55c8d291536045c7848b06822f236c216842f11ae20944a3897508360bec188811707a20c52087c5d7021e068c51288db083610b421788d71bb20d8455d8ab9150e3b444878ab70f4620946688b2516a215f42bc889f1db62aca6ecc8db083610b4217841311ae377417d8abb1572281c52d8a8706c6243c1be8ab7104a251c4ba8ea5160e3b4418886f987a23762188c1751c4a1c1a0d1ca250df21adc35c86a70cee0bec188836115762ae47688ed70cde2a1c0708cd1121e2adc3d18f2311b20ecc40e882704aa2c944bf8b510fc6095c2bc88090362068c3a58ab29e4723547b4886118bb15f45a843118d661adc35c86a70cee0bec55c8a07155a0d8c7688ed70cde2a1c0708e770622296c2158b39181a31d41d981e312590c4604b86150c76007c188473d878e0eba188c09706fa03542448ea4821f043c72b8a250d6e1ae432782fb06220d8455c8a5b1da210ac59c8cd1065e303463a807703c62c944b5897f01de3db2188c6b30d6e1ae417d8ab914b60d8c2158b391df20cbc6068c750002000c021804f03d62c9418b889703761cf2087c5d7021e0c4451288db083610b4217836115762ae4543862f1da2243c55b8cd11e450c4651286b70d72193c17d836115762ae43178ed11dae2a1c4878ab70f46334462e88d9104e2c94712896b12fe1c24188831703761bfa188c36105f6017405880ef075e0ecc1888257033a088a62ec6b70d7210b446a8d7918b9334617d83d119a1317655c87a3169a3ba437f410f944a175c7b788db11ae10bc216841b103a2aec55c8a07150e243c55b8d29104a207c54d8d79156a3c244b88b0705f61c0c0ba810d07a2043c5a08c5d07613dbe2eb86a70d721adc3598abb1572281c5568363012e185476b861d0c762a1c00f8a9b06fa243c55b85cd0e12059406a8e77118a19ba2ebc5d714813db612b83b29ed70f5445e827707593a464138e909ed310bc2168b249ecf170427285249ecb306c2d185249ec71fec4e74e9786023a5a7b0c8db085a10bc45f88bb0e023bdc1ea857716a53d7e1e68ecf82e611ca514cf591451175e2eb8ab09ccb0ebc32988da8baf175c7ad8ece822f3bdc3818d79022e39927aecab5103e2ada7adcaaf1eb319ec69b45d78bae2af27abc143009603ba7aac149027e02da7a9c7330f0e1d2a79fc1451e7d3cee15282568baf175c5584f1185f60f4c69b88bd0afa3a8c02f8e9b8d0e275e49b89d693b315f434389d91d46009a2ebcecf1d36175c5124f0187a634dc45e868305f636041d688d905023c022ebcf3b1e9e0d241ad836114b62a1c5038f110bad3d3e46d8f399c321adc35c8d370d063a8c5a88f3916493a1e74380609e77193c793cab906c60bec1e98d371c320ebc46d86830d723cfa74dce9b14493ab63418eac84e7065c1398256810f1834303804f010d02ce2158a1d083610b4217841305f60f4c793862f1a6e386445e8d81062a1a0c140805d01662d4449b8b4d1746235c592896f12aa279c41280ef0ffa0ec40da82569e4f28844fd837d1e7618847934f3b87a634dc70c88bd1b021a0c1408f489d373b3c7a78f3706c20d1420d842b14b62a1c5038f11155a) (ReplayFast.packedGroup 6 0xb4c3d188648b9f173c79f89cc9fb30cbc768841f1af13f5e45e88bb07c20f7c2ba8fac9fab224c1894fd382aa062a7e8c45107753f3e3378675026a16140174fcd87c61fec45e4fc38e6e0bf444b45178e661e0440f8767103e235c2d0851711b23f0c0a687810e661fbc4308d791272272c4e187470b4212ac2b984f10d66173a7e3cb511e21145e40f87810e661fbc43085170e8d3f0e1548c349f6b1b9c42788f29f47241c6084f8382ae0282788c5a11e1305345924ed1865e0aa41984eb780ba0bfc18a49d99d6e3eec42a8f331e123e8c7688ab91e222762768c3a3116e102448c8ab910aa3f0c4ecc3631a6e0c441e988bd1da21bdc7e28a070c6e2ab454d89d91f6a3e0a7e2c641140d3f0e1e988bd0fda3b4437b8fc70bca1efc442881d1f6a235a7d1ceb707a63e8c76e8ab89f472acc7d18fbb1e660e8c75b88b71e12102448c842b08263f0c00f8fc49f97062406f4fc58812296c503837d0312129406f828f0262103a7e1cfbb1e660e8c45b84091232179452d8a0706fa06242528731051e04d42074fa39f462ae27d4c6c118913e8e79983a31d6e22dc78484090dee3f1c055801b1f763f147994f099d6e3eec7998f091f453b761b18edc9e230f4c1b08fc29e13106c543842b082624647d483d305f61bdc1b08ab91da23ed478886331a6e22f46688ba511ae2ab44ec81b11e113f262f8892a9f47106c5438eb7116e3eec79988a5123210ac20986f71572296c7d48fa300363f147e3ced11e213f1648c85e50f7e15343ab84d3111e0bb401781871f661cc27e1cedd15653ea67d48a5a992b177464a4f4b8c62189c5644f1186c22ae454d86311f6a235c69b8f111e963e8275bcdcd074f3eec79983a71f862aec55c83c506c63ada7e1cabb121a106c2098a871006234438d84a305da36821e7c5e30e610e9e55c841b1f763ccc1b183a70d4e2aec5438c1918260f3c75bcedd0dfd0f3e55d890d06c6106c215841305f60f141e883cf1d6e227c55981bb0f3a0c5c02e88d10d222abc3608f691d1e3c643a4857b0e953f063188ee4874f0d8c7dd8f33074e3b747df4fbd85da222a784c6290bde18243038f090b463da275bcabb140e296c543890d1f450e9e7de88d7103a0e9c1e28abb121a200c75b4f158d963c527dfc6ff15753ef61e28abb155e2434348880311a13eee0d18a249f7309cc1d64d0b8f2a28b21d2c19b0381068e1d28d0b03453d361b08a069e4b0a3c17941a3874a3d3455b8ab907a60bec1b18d37117a3e3c1898fab0fda1fd40d881a31ad70eb46b588d883470c4417d83d3169a068c4aa86531e493ed669b83d3117a15f41b183111d1e1b044ec4fa58afa3df65d18f7c9e9b0e9455b88db1e9a3e9446b4fb38cee34da7d2c8251d460f4c69b88bd06221fd47474fa18cfe1a047474f9f81d603940304f838bde189430388d709d213947c14f7b859611c21d2cdcd074927864f086c89dbf12f42d7850a9cb713a454d43a5874a28926fec6d7125b1b4c01f43a59e660e946fe8fa5125a3b7a6fec3a51f3e2adc55d8f331ef62ae400f8dfd113e1f5c3d1889f15363ecc46c8b391cb61b041b18b3911b21e8c5598e5b155e3b7460d8691078a3e844304fb38f463eac40e85a5103e3ecc3618fb49f6f06ec1114fb586c61e8c7688ab31dba2c941e88b510fe2131c76d4fb386c61a9c1d18aad15662ad455781bb1e2a1dd431b81e11f6335645034fab885a3e4a7d4ca071f4706241be84a09f431fb44684f7b9e662ae446d8ddd11ae20947bd801f113e1e8c72dcaad1566296c72d8d11140d3dee44f88d7104a207c40e88db085a10bc6ee87a315362ad45598d510c4a3ea472d89651ef534460c486371a210e961d28fa51f423b7e57d8fa3152d0e967cf83a5156e2ae476f8aba9f3315ac4fc4edf9e6637f476f4f1598321a447d7866f0302041402b8c149dbf1a9c37f8aad0c66184c26f85011abe2ad26fec6a70d8e1b1435e8dfc9d3f24ec00a4dfd86c63b4417d87a3113e2abc559869103763b7418b83c507a2016c4688edf0fda236476d88610ae63a3a1d2c5151f3e3ccc55b8dfd15fe0d8c3d188db1bba235c209842f085a29ac40e881f104a35445928af5127e2ec41d28a17002a06241be8f151d3d37f679983a31f323eac50a81891bf93ebe34886cb0e5537f646d88d71bfa104c40e837d094212942028b61055e36ca7d6c5cf004e27427d5c8db1bba104c1b18a07113e296c0c48ab306fa3b741e284a09f332ae43d188db11ae209437f8e5b86c2334417d8ea31ed23e647474ca78302128a496cfa5194e396c4964fa78c6e3ad2496cfa505f62be4549841b078e3a8c4968ccc994f3e9437b83a31f4e3e8c54a8a85194e280c46d8ddd11ae36d4209842f085a207440f88251522251c4b38fa909be021c5448637012e0d0c10686150dae3c1a043c625010d3ea63b9889f0fad3e8e20d8fa2994f3afc54288db1bba235c217842d104a3da44a3896712ea329a7d3cebf15253cf660d85a10a49329e3d1836305f600443188cd11e7a05e42e480b7194e149478486030362225c0d082229f3f3ccc7cf891d1f433e847d2c36306b62a527d0cfa11cb7396c7d18a86925b0ebc49683ac9f470f1c7544fa195f20d8c54983c71dba227c5744f9f92222aea7cec63316653e6e27d800c874b1e8c1b182fb1e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x15c7c1519b8b621faa8ccc5490b52153264bcc97007d42ae02b90aaa32f111c47d8d02a32b10ac606519387ba349e1a38d26a3230f1485f4cdb82d6336a8c7c31306360bfc030518d80ba0c5a8a2cf932289462e0088367044d4626228833aa30f025c1bb833ea30b1adc6245183884243428c0c07522ff1884845517d835207628bdc93b002a089260fcc1f0a8945e64af8060a2ef09ac3f1517581060cc28b9c1fd067545c6003807099db1054676516f8fde30ea8b6c66b07790a86239847905420b5a8b5c835120a45a622088eaa2cf002c26d516585f20cc28b1c07b016d45861ef88bca2931cdc8a449f393e620c28afc447196d323e41d8c8ea2bb20ac46c82a922a1029e17c80a6a2b709f41418478a2b315f42bb8708a2af09ec16b51558d72454e21288daa2a31ccc3b4514f8fe62d328a6c6ad18cd452e25e850ca29306543a45147884223628a2c82710c9450e08d8472a2830f7417c8314a27f17bc35e8cc6a27b1a0433f8b50a277001c08251398fda380a89bc8db226b05243045133903a08da898c3df117a09f423c512f86a60cca866c2cb219944b63fb82d110c544ae2a79122964f209c593512980fa1b1c304512786f636f2795c5a51e55449645187d0a2471fb43f05121879a22f22cdc59b0b4a218288fc42116e944762b4866c96371ebc58d511b8efa1dcc11c87d699ff1e8c67f485f90be1c1a88cc27d08e1445e1a182390679445608183c092930f944a4831aa22727342e85111820619ca887c431104e2372886c0df01ba014c0544d0786c6341a7f0c54b1fc21532885c037130a07d2268c80b09a21f842db84bea21310ec884812516754426451802908760dcc190833b07760ef40d5812303b208a424e5107879a2952882c2ef110d440e2028b409b0f22546c35101867e41cc19e50ff801201b287ec26b0fd143ee1f983f5005d27ce49c89f289e71acc46b86070b4613ca5aec7d9052a2d746ea50f988a643de42688f29f270a847c950f5917622fc3fa83d716993fce7ca86070c1a20a444885f10be63fca879c7410ff943c62c98135005d3b062fa8ec0a1df048c0834307860e225a731c6630cb6051408a8e62a1db1ed4875c2030ee943a63fc8ce6a1cf13ec3bc50e5889623b2871c8fb21c3214486fc44911d5437648782ef111d436e45f86fb08e5436646c8c0721020a8c59250d78bca246439850d58e823f52869c42b16720cb440e8c78a1a30be41a3832ca19f2b146ec8a74a19b0b445a950cb8d7a235a864c5830ad53b3e1b58ecea18f049c08250c5850e09b2861c12b09454306097818ca17f0d346934f098b363c22781c19d03ed273e363842511b9230635987008aa70f7446044b78aa612da0dcc7330372273c78190bea17b182c2d08608939f2e844e790bca17f3ac4592822104fa2d42781c1e91e061da20dcc1b9217b06cc5a450bb86f610ec6de50b9836a0bf418b50b7870642d63e488b4a01f212480750b38d7a3afa858c8f711d542be0088ee520d6148a856c8330fc142ae0ab80a2a1531ed461750a787b206f418d50a583c201d41a150498d9e4122851c2cd03720882850c0971d6a186c31d850ca13f0f8484ec681117d426e36188daa133027c1a1509793761322849c5ef2125425626187350e95424e35e8608a12324ec009508f8d7a236a846c8f711d9422e2f786a90c1142262b388370fc1421e33690858b721f82841c84b0dc623ca840c13f0282236a83fc4df20fb21143be505384220afc829507b91e621ac476507986fa025c6185077812e18dc60a507588a223ca839c2bd042141c6482844711d541b6154906ca0df067c0ca8312a0db0a7c238506b8b32174a834c7090b36174242fc85f08f1419e33587e6a0cb0b4c831c5cd10c93a861ec8ea0a0c30f64189905f84f211c23bdc2030ef541761ed817108e5416e79c8012a0b325ec0e050578b421d9a82ac2f9068e0cba829c2b70fc54146160846296cb09a45b2504f87ba11c2826c2f9068e107c042832e9e8706dc7a1504b8db2412648188e8a08f1b142728606a08b236c60389e0a08709a41e150418c6a1852796c9151e5940fe1078774a07b083c3be503b8cee22fa81cc433065e052c46d50378af222ea81ac04501d93e361f18f8ca06710cc03d832e8a43147c2908631002540c635688db0cba104c07083bc934b0fa449b89a4991b243c646502f862215f474d4fcb8c863f2a816c66b0fd538061e98e00a05702143045029926e26941f34d3d820234f2813c3f1077540961f583baa0470ad41794eef88323bba4a8c42f12a131164128c44a04311dc08c8470a03f23e4474501d8c76185280dc8250d6e235a80cc2cb18ea218a5fac6c517e9405e1e988bca02b08042218340a02706f41ec8312a02310c463a88d8a01f09a43f1500d85721faa805c421065940260b78708a00f1e740dd8748a00b1b645c3500382ca11ca800c7350e6e24a27ffc81f10c527be16989ee9ffb1dcc3bc8849041d3fee35e8c669ff3200c3f04f378a923cdc2a64ff78f6e142a7fac441120223b27f9c76b00fa3ac27f8c1570cdd3fbe0ac845a9fdb21344754feb901a202c0174fe983d61ce41988083125d369e2748da69fcf1f1c2a64fe589da13bc5944fe38bca152a7f0c4b90a253f7e2f287309fbb188c3588dae9fb70ef414483c29e7f) (q (ReplayFast.packedGroup 6 0x2eaa984c09306814c1e283800ca60b027c9635303a132491c9639301a5ee003284cc45921314bfe28492fd889a113c01f52fba33e1de297cc44508863c1a97bc5070ef94bd61bd8bdaa5e710ec1de52f1840a0dec3da91a9224d4bbe04f92e4a5db0acc44552eb82be4b925c9c5b902c22e4a974c09d0c354b9e3be92e59092211c01f52e3911a221414882f0a5c325ec4a252df8ad2495296ec3751b794b6e105803f109e215a96cc20d1e0e186a2abc5570b76162425f52d78dce4b4296ac92511d93c165f683af0cee3c12835c52320d6149a969c251049e0a3417a52d1909623ca967c375238935661b68d58a59b1dd41068c96a5970a3417952c9841a115c19d52c7909e214401f52c5924a23a2961ce490c35492e368924aa58320e495fc2e511114af615882f2a5770df461852b9889623aa95bcd9311d64ad6420803ea567220443a829887fb0ffc1fe802ea56307840f5918714c54abe337866d01f6413e2b0802e98bb0f748278473166a330c13e90d902363172956c9e31e254aae1fc87e4a27b23e460850f5a1ea280c1a989fea1eb0dac1ac8a569fa71cc47e987269f433eac89e8fa10d83209436088d69f4310bc7c78fa11af243d289ecfab1f1e236c60386c31af22c9489e90f4a553006c2a252a7882a49aa952c267007d4a8e3be87750f5a142a950c41b07594a7e43f872aa53b0fbc1f6802ea5371eb464b529987f60fe4017529784d606b294ac43b06754a4e46c8c07198144661419118a0bf09fc82f5291907200fa71ac7e10fd20aec71a528fa51e28b43c88ae6a51f1e0c3ce8a2ea51b0a0c814528ba3de293c4518aeaa5130eec1de928784c64a1607d802ea5071e0c0de8ba105060c4a940c7b3107a49fe27f8776a4fb1ccc3c187469a1b0e046864d4d8c4a353293dc29303b949e61c08ea4a4ef0d7475b52758dca00fa939c92b16a20bf4750527195fa1084549526f8f26224c198526d94c207ac56e526b86a62eca934c72b0e5e162c2f45267852e0a54190526592b625ca931cb410fc54986309861b0c7602828d4c33f0ef246a43ba525f8b66497633a8bb90cda496e09491daa4b3014c050424782c2091a92bc42111b949563f487e1057609b2929c41506a6354a928c2b904d91e4e0f587930ed542d61c989152169493e2d784bd0ad54936349866ea49715840178693249303d43374bab8f762eaa923c09d068549160e38e0aa4870024051524190a223ca8edc15723b548fe16082b90fc548f63d48774a4771eb43ba523981f60f0291bc2630fc548d65dd8a4c9907025c64152338da646c28d0c7cb234148c62c0858d0fc148be1ac8a38a45b0584915c1590cdd48a60f581f1037d489e2e484c70a3d48967eb8d76a44706243974bb3879a0c045f691211f1e30341d783ad0afa04545a6906d033a2eca81ac6610cb6051c81a5221908223a290fc7cb111d4876225921b889200fa90cc2ed094d485e4658fbd1b4148565e088d0a427026c006521182ba0162907c42d185548361808896a4172e044425209811a0032903c8af11521c9a902c37f2401480e28b8a4ca403057c0b0833ca3ff0a141784b978e26061c5cb51fd840232da8fdc639229547e60ff824ea3ef08343ba51f582c21dd43b985b5184147ce14983baa3e315a42b080fb020600bc5ae800ca3df227452051ed9fee1dd28f5c5690a1547a63e385e50c7e3cb439383950726006c8f3cfe70a9612e4655478589d21e1461c51e38f8e478a8f2c44b16ad478e31f8542a3c328ec1808a38a3af29f453c8a1f22de29ea8e9ca790376287a8e7c15d08b5366633a866d025204125cdc89b11322274309861523b222a48e991c7239a2e6c2d7914b097a15346cc88f302ba30848d3803f05720acc8e78091003200340d681df052a475a8e7c613097a16bc30a91d9115a22a444d8899113a473c00d8f83000e092c33781dd0b0a477601486a49b33226c309861523b2474c5cd85af1b9a227447191dd02ae19bc3ef8677078622ec8f08d991499478644d8d3723bf29f43f78a78a3bb213401f51db80ae04128ecc8ed235223a28e9cdcd0c1e226c44e890123a5475e47987e302ba0ae401f51d39176474c8eac7ef1492330c54751d3949a330c54951d18f0a1e04552500da01a23ca6bac7331ae9183e3078ab0a39f00fc00680a1234e3b4a5cdc615113219d4336815700ae04a435281050b261f8487c8b9aa39b472433a866d0252472e2c586a4a393169c2c085eaa38f102c33a866d0252163c35251c584020cea0c7c18f032204ac00c80daa38709a46ea51c1826210428dfc383078606ac10851bd82be467a8ddc1e122a146e622b8feca36f112c22a8a97078e2a028dac6e717dd46ce37391b189fa184a8d7c513235b15242a5858909b546ae47f8c110c6a1b5430a88e90c2646a60ae8b9ca34f11648d2c457007d468e00c8252a3430064128519f857e00fa88fc09f0c29434e18090d2874f0c2c1d349d9861627620d1c21903453eee4698fba81670c2c05946a186a2447a34ec69d00561a821d3c8d3074d276610c89d88347234c0d1519d8f222e2a7ddc30b1f7502ce46980b289a3155c2684ea186b63a827b3c61f1ecd37c62dc8df09c371e9c70d4f638f0e3d8a876c83f21d940561bd90149e2f050c78b4f13856e3c4a8a5c5af229543160d490c49f07) (ReplayFast.packedGroup 6 0x235aa38cd5714794ff644184a4817f0cec05f83429e974ff47a58629153951be08d8478a8db29f47dd8a4ca8d7015c0064f0b9e162a0aa34ca7b08362a42a17c15f285d519e2108a6ea6df4dbc580542f82ae19c2a03d42f11ad4ce699c87e2a7ab501c6ab93d514ed421e2b39086a8cb097416f8298a8c74a94a2a5461a54a06b2a2fca770d6629d277acef515255176147840ea7271b2c33793930c31516e01d94270dc219baa2cd4570da2509c33754578ace1b3433654558fc6467c9e15453875a0514077439b8736092213ec86504fa2182a28cab9155a18a45034f3b87623cec1d7544f89d21db2a18c03f01f250c2a26c3dd14dd138672f93bd117a22fc1d6857d082a28f45108a8509c23d12690c1271a41512e11a849c976729cc55b8a5b150e50ec5d950c38262430aa24c0f90019511e4e98a68a88b127c25183911bf1510e97081bea8832a4c20a8a66a87750ec52d543f860229a2a1ec03f1bfe0032029c0530019378e655840b1bc619b2a1dc415150d50565599415157550e63f082bb0fd150de15b877ca86b0d341b289fea86729e459c8a62a863508c017542f9a7e207c533942d9bba29f269fca7b1bba2992484caef121234fa6f1ccab09b6102c015802d1bc539564268e54a85707ec0d65429838606b2a13c03910a65012a12ca7d1a6e2932a11c84d284309743f1541f81fe0032a0ec03f272f080419d834307024e5aa0dc85104061df2a0cce0b1bfd505e28b8a92a82b2adc28b8ab4a82729bc2108a54a823060486b540f87a60ec2a06d2a50fc5502e13087e89bc719cc6f19409800e4952a02c0f501fe5014017530586860cec982800ca80f2a645448cef151942b633693ff0ce5135e26b90ad0fa55016778800ca3c32b2c57a8cc71551363e6c791e0a8070cec0068207007d50062158a5aa7ff056c9bf53fd9412189450253fb907e0b9c9c353f9841a0d0a585cb0b162e28e29fbca710c5629da9faca81085629aa9f9ca7908362a3a9f8c58f0cd94fbe540841b152d4fb60dd8a50a7d70b9c44553e995022bfc51a8a6b152e0d5c20a93b8a777105454753838d9a16ea71fd3bb1c7e4e0a9f3c2b905660a6271fc4bb0fd248fc59083b90cea058471f53e594c60d3452453e384c61fa269fcaef15fa34fc58153e18dbe4f7c5ce88e889171b8c425848aa7bf1b7c3095383a7064f763a98caaa7b748fc13187e30fd2159c42953d982ba00fa9ddc75327754e869d08acca7af19943f085b910a54f566778a74a7a734dc52053d197da2a1a9e7cbe5007d4f361ab8b72a76300242b493b0a7971a4c01753c994e62af47dd8a40a76b00ec9da53c794ea01fc50053c59e6629ca240c48109061cba9e1c1ad0019488e4839222a7774e0c9dd866527120584655800b1be200fa9ddd3bb27054f060ae8159277f016400653bd87a60f3451e53bb881632ac00493b0a7732a045358af51bb228d29dbca7917da2a3a976c2c125d94ed601e8464a7634ec433a53b385da4e529d8c12902b20412438c871007d4ebe17d8314a75b298c1ac8a0ea75700fc2d89110a753186c309863d1f054e9e3128a9aa74b160c25d84d4a747476c33850cf94ba433c51353a194ea3eec521473d85f61cf29cfc03d08b54e7648f888b0f9d4e6e2748c38a733140c006539780ae028a81ec7b920792c5e58b8a69068e2a5258bcb0b162d4e56487888aa727049c8ed537f80aa4dfa29cc5390b121372206c02b005a10329c8c1c905314e0e9c1922d247e00fa9c7c26503594e3622a803ea717236c46c9371103e4dca9c4c2c10fc14e1e48c888aa70b448454c53838ace1f845c9866ca7033ccc540537f824a04129bec5b12109187e5888aa71592187c570537b85f631529bccadd14f62a445258f0d142149b69368a2aa58b111c962537785e2247c445537596062b2c3598ae2a6db4db4561537395ba1acc562537195fa2b1c3598adea6df2b243598ae0a6db1acc56d536b955a281c3118ab0a6d30be45b95367966a2a1a9b2c3fb005d4d8e2c484d4a6c315d474d535f81f604c41e0535d805e4d6e2b08dfaa6b31f8c402869b26af43ec91c535582ba055c1e15353857a118a9a8c15700ae02a29a7c02b005a103a9a6c1bb06b6088a9a5c91924454d263c19150a68f109c2148b24a68b074c1c383208297052c05b43cf92320f3a9a1c5890b1e1cc29a0c7ef0e914cfe171933d8886129299dc2ef0f6a094299cc88b110a0abc14287c105e14cde2668547266b160425f51f9838a47e264cc5e519314cce2f786a90c42181a998c7730efa1ebc107532f8f762114612532d908a045a995c7a105a633aa994c1cf06414c9e30986150a124c9604a803ea0b705c40b9905a887326bc21c512ba256196a991c7af0ee93a260728e889d530da47545321857a083a98fc40b0a8d4c6e0338058a61f24144755305811e0e8296dc4590db623ca722d2db0dce4c1447288e11c8a08341a193030c2237fa982d2db0dce1ba442291a511d54b6e98292db26354c16974930508ae11647835305a5d223cc3b89246a5b74b6c479930508be4c1c30d52db88ae116447192db1e0e0034987931d86721df298dcc29234e23b298cc101007d4c5e4b480eca163210c858531588b200fa989c6d9203d4c461718248a61f00fc28192c2a61b116404c8342a4ff213c93f530b840a))) (q (q (ReplayFast.packedGroup 6 0x34dc80b83631d4501e6191864f00f228d45118a1b144e0f4c69b82fb1e520d0440e87e304aa337c1d888d51ed204546b2896b1ead0d0627488d918c21db4216842f0e76442a03cc079103a1f8c12a83411482337c55d4e478356414a66fc3d305f60eb21a0c9d9148101e646c8413085e106c4ec8a3f147a290c274862518c23ca4619876d0e7201d40f08eb1068201e41be89fc96e7541440e87e304aa2dcc57a8a4b07a6337a5b9ca251cb2363c7238b73075a28e41e993b89c8f10aca8143a78e763fa20a5c64f0bf6391c57a8a81146a2aa45289381074e0d8c37b93b920ee285c318801111b2236c603882b13c242040a54e478c9e391c5178a4b14f60d8c79986f71a6e405c751cea3205d391e72385fb0c9e29cc79986f70d9641dc5129507103a1f842b4914b25d2186c04f940d0019541e46c89d92a0e28faa84c36306da27f2a83c42d085e27644fe86310022235c4f08c1b09ce14922ebc1e90bad391ea838e4714f5541e72c8f330d96541440e87e12296184c30d863700ea3e0c74b866f1f6628e2a82c8d916722874a81c9d91471391e6c78e590bf6287c52a81eb16e640e4198843100ea391c40e88290fc2251c2b4914b12ce185c5e6861b281a1b2c006864d008202ac04445238a4614942b985d2aa0305b45a947518ea214e20e5c74f039553fe94e92f2a9fb1f741e054eb91b6235c938881f292552be1f6828b0775528e48d84a6960352bc58053aba7562dea9bbc84305ce0b0a8b6c6e32441072e44f84d726ee072ca7d800d22da53aa0e5d0fd04d653e42b085670fc6072c017885301f648fc6a0516da6fa45b491f8161007d45b69be94910ad219942b094a322d953ae08194f116f619d49ed923f0ac2159c01794eb007d53ee2b484bf0fc216dca4854f9a1fa09ac0d685670fc60afc42954f78ad20032a7ac4f9097d53c60818b7b1fb60ef433a93cb026a1614352548f9fb6523aa71d3cb0a79523e7e783bc8a7b1cb429e872aa6ef2af4a7187bf0f821a9ca78826329ea1b441238abb078a537c84488bf11ae19dc40e948f26ba15841f785e726ed53d684494f3a9be00faa78c7e329df20745f054eb82ba53aaa76c1350781538e45194e2a9d704cc02c54e3a9be4224a71803f020219bc33a8561157619dc08088bf078a4a241e08413148210fc13188db19862ab49e586b3151953a69e592aea9cf48fc69153cb8d1e4f2aa72c6372695538e3df94d92112537c01f81010cea452c30994e18c36025432654dfa47e535a8f9d1f303ad536684494d9082648fc46c803f103a05743f094dda296186aa6cd4d7007e040469e924d1fb64d72a6bc839238552de21e94b6a99b0f8c45f54c79af2264416c41b183620bf40f281a4a987158c01f51dd805a47729b4cfbd005d38fe14984109c5f0d5c9b44de38cea040c12f825b001a140c3a944d78a72135c6f1858f298d135e29c8e2f1c7e38cc26b4753807e040433a44d78a72378c26b858f0ea613743dd8691299a530aa6acb3914b553366f184d716ce53546f184d716ce14e43d694cc89af14e46f186770ea6135c596cabb0a772adc6968ab28a73378c71785391c7e2cb43a9840b1bc6163c26d8e2f0a7219d434b80090a76041401d94910ea6378c2c785390a761a4426e87cb298514ee3a9840b1bc614e49f18b668a731d4c6f1858f09b6002426e853b0a72102c7178677238e19d434994d929ae04140a7872f120e536ea688abaa9b3378c2c7875309b638bc8e38693081619d400484dd0a7614e4a6b81050076053c3978ddb2921535e6f1858f0ea638bc8e38693005e535620593e29bd737ac78554d3917e2aeaa68d3d114e5533e55885cd15354f7e608871927bd53369d293e2a99728940f58a5aa99320d459054c78f561edc26e54c5a53a0efaa1bca7717da2a329eec2bb286d38be9ee8de30cca2c849be9439103a38bc01f54c391424f12717c6e51c5d530646b8abca97f1b74370803ea97b1b34a5dc6d1007d52e61dd82af093d52de17384a2a8970deca258cb6a53f4a7c39454b586ae296aa59ca9b0c562ac26f1cde30976529a66bca5b19ae281a9ddd3bb14f152c652081bb144952be5348421152952b65478c6714c552ae10082c2962b2c541a98357144152a62d585b91115529e7939087287200faa52c8fd1b25528ea47866b1a820f0c1318269005e04c400694a3275545b68b69490a91f523c33954a382be01629f5c843120a4faa942c66d0cde160c94254a1807e04041e144d78f66135aa4fcb7b00193f2659285f31f9152761a48cd6a93716d42dc877c9dc73b8c9c753eda7da28d2938d27114cd2d5648c8b54a9272a442108a64a91b097c01744d78f6a135a9eed3dd1bc5081e01f8207271d378e6f1948d2222524aa4cd15d16a54e3e9c7803ea92f2a8c3128ac4a92b20d49ae5493a1fa0032a48c7e12872214aa47c3b70fd152363a9840aa9173c4c3f15489a85e028aa43c51714f15216106833aa3af521ca4291d6a90f2a0457a8afb1d9229aaa42cfbb149a292c7648a389a6350e48438d30a7474e8c30a51d7a3ae28eaa41c7ef22415206548841514c93a7674e8aac9b6323fc6d84de38ea6378aa3fc8231af151f651289d314b551ee45f93bd1476330c5375479a7be38542db850ca89b4ef4a268a3aa8ef024c01f54758d9619b2a39cebf1dea) (ReplayFast.packedGroup 6 0x54e648c8181179554ce5388bed1509543e07f9532a3771a9c8dd880715761fb4a8751bb80f246ec55955378ac243f2a76ce19293146ee3bf821b0d4e54dc8dd92af0d4e5504a76826b04d254e435285610cea550e081800caa7304cc07d86750ace0034908d4f1242200faa76d4ed2a721a92a76c0fb29d955062b4908929be1d4aa9fc02b26b954f60998320aa7703ec33a539d80f2159c3ef85e7273954e62b087e8a6af4d5c01751bba3ba44745bd8ab504c600347789429103a46eaa9bc6a700f2086c452953529d108762f1821caa6b0fcc1758263039e0a62a94c9cd2a5154ce844803eaa63040ca788be707861b845ee49d1a1fa39042b0929c8ba3009c5a889d10ba133d641484ef0ecd174659285d119e9086e10d8ab8aa5f0dcc19d552d887a54ae21f803eaa532c942e8816b0e09549e5f68a7ea72309849c855198ad253d29b2ca3b200e287a90ad07914753af694e928893bf277c0304d19a06e0b648ae951684372ad410d80790fa6346475e880309ae4852948c5990ecd485690a880325222a1c4878bc1114223447998b6714e6098c9f1866907814a4675f8a7311b6104c7a95215900615842f086950b29419e48792149f8b15842f085949ea74a2495593649d7b200c348890d0bca546446891610da21b345e0929111161f8c157828f05e1346603c8ab3144a3f147a9821b00f21f4c55d8a870a2a21543bf88d7103a4c6455888d7105240dc7b188db2a2629cc209882b20ce290470c8ebd1a3210cc583862f14b63a9c50355139d5a3a3a9b4c9cb0ba14d6e94e8d22a63300ac9ad4fc59ea6086c03c87d30a2a21543bf94e315762ac416c90371892236c2128b251af2272ca894f5380f21f4c2f2916104361dfca718f530d963f1446b8c4911b6207455d8a87206e3d8c48c9287021a3a3c5a88a73164a03ec21994ff14b54a1e34d9368a0cf0ff49438b3a9f8b3afca718abb155a29cc81b8f631e52235c46d881d082610945928b51021a1a6c017826320ce3f6a7a9c0790fa617948b0821b1ea62a1c63d8fc4a50f4a1c1dd4f538efe3afca7185e522c22aec53990371ec6235c62488db103a104c2128b2516a2043434d802f1de23f6c13181031696003210dc0790fa61a9ca8f821b2a323d4c98c951d14f53d4e35395191ea64c64a8e8a1ea633200ca8d826307f24224a73931907813d4e3bf94e30e661a9ca8c88b710aa2ac435b86b9164a269c4508f33148252c453990071ea6546c2bd826f0ffd5496209841b14e64aaca8d552382e618bc8ac87090ae649f2a90d2ab16cd086e10d8ab4a2c3201426b821c8437086c51242d98ff6458210dc21b2a3e01e43e982d906ae0db43538ab114b6281c3598f7915590b6642a952115763d8c81b877f29c61a9c28a8ab10d661adc35c8aad164a35e45a8893b1322272c34282d90ba222fc08c87090c3a18bc00a8a07044a3ad4a654f3586e613f427c8f0f1e69548655d8f63206e1dfca718ab12a2f1adc35c8b2516a21a141f088beaa1f22ec33b92ae843701e43e9951f0e6614e410d8abaa9c707a44159150a8c743ec94451438afa1d1a10dc77f04353f162f289191f8a201c7de4fc5805e061ca71421d900a15843478594843740dc8ae8f630bca1bdc39986a70a2a193c10d821d06d20db45438a071f8a4d2a10ec8d9103a301c2f2821d155a1b1c5928b51021a1a6c7888a8712323ef49e595169e230f848a188be843b236440e8c070dee1a9c32785fb0c66518c4f0950f150e04e48408a5b08e6184c1e283cd182a13f427c8a73013a003401f844d1c81086e39988d5029a45445c58f4f0ece168478889e1006e377c2768fe50bfe26bc26488971ea60c2410e821b086940de3fc903724f9086e7b18fc709920f847a994d3043651baa8fc079156554764508f32aa372d9c957551990061a4448685e511a214f4393812d0c8219bc336814f0ac22f040c55517805e54562b08594a8c724642f2863328c61c9c40393ca9a33009c5a889d1164a174484087068a731dfc2608d190a71544e5a885d10d0a05c43825511850e45f2a87c1eb0ed6385c1994e858b4217fc742550d9232542e0c48c98aa0f0fc446855058246062aa81c5e50c661c9aa38cddf0991518e48c85e50c661b2c7de93cb0e4d3af64148ebca84f10ec1dd541d813a500e27c800ca773281c3188a9aa7033c3c19e537d8bc600ba974c36906d627ea03cc89f00f141de5398d57150d40bea388a3a9fd329f459c8a6680f301e455e4f698836317279acdbf28053a8e33a81291fd50d06047800c80f3228c03c41cb8e721d9a03cc1cb00f20d043e293c89aab3cd4630c61b0a6a18521a0c07903961d446308a730e9e1d54a7d87d50efe355420991171e6a3d7410c83230682355420988d71d461a9c69b86770cda421c3378561284e507279ac09d013e0034a31856726fa36621a0caf515522bec565881f1e520d026aac8d91aaa0bec7904ea3949628fc7518a429db304a433a4c6180f2072c6308d8f28023552751c6c50681355646c8f211e6a3b62630c1cb14e52dce31284e91aaa30ca291ca41069a296a03ccabd114601e20a5c0f90cdd01e60e588010f8201e40a58afe885b24e44e885228297293c53f82fb07a628cc4ec8d6a80f3072c40090890f7e1f043bf864f029629cc79986f716e601e457a8a2f1496)) (q (ReplayFast.packedGroup 6 0xf1c9d74853830a037c09280290fc61fa492685b310a6492c3658b931da6443277acb41210e498c40e885329ce55ca46ed56f2aa601e410d87cf0fa22d9c34b957511ba0fe414792a107023bd4ab852a18032092455b8ef51e622a446ab8a7a9deb3bd455b48ddaaea086caa98b6710221a5c03c87cf0fa20064ab78f532af23bd416e95390532237412483812ae1237610d95531ea62d9c40884d729f61a4403c87cf0fa21dfc0f0800d056e085c9eb8d55011e445c209915126e6237216ec8110b860b7493187e90b66214a77ac81d1dea207c790926314f609541e382fb254155e65498a4d2aef35ac53e4f5396ce204434a93db1ea535ae20d83c705f635aaabac21b2aa62d9c40886972ade01e43e88b7d045e08fc14992630fd220742d9866910a60f04ab9d23f067655c66db8a72aadf2284aa9556d8c820e34035818510d155ae2ef9514aad317ac2a25567917a22ecab2c27f024215e474d5557aaae1ca2aa9d5531579558e6358af4aac32adc6358ab4aabf1b2caac531188864e5a0fdc1fb262155765be8248aab71a0c45d554faa9e2acaaa9d553156955663198612aaaf14c430955559402280c5f68a16aaa701e4559821b2a9d55463f693daaa9f2adc28b8abaaa7f2b1c28b8aca8e470fc421e8722aa6b225ca92c3152a2701240304b7991162de43f354d98fda537aa68c90f11a2129c0c18c12a933137c61b5475900a54daa04c25f03924aca10dc21b15794c6613183c0a0cf0abc4454eed82c23bb272ed23901f60ae41de4b9785ce20e45cb481984b60eea2fcc8190806234211cd29d087a128a10ec387039e092210dc239043a086c72e85f911ae207498c880314e63afc8338a869cbb235c46d881d08263d4c955953e90db4a6446845f996ce199446b881d13c5086e11c821d04361f2c43688db08265024336856114e654946ee85f890db502446b881d10da397211cc239157121b63488b670d2a200c436423980f2087410d823915654f56070873ca7670dec692d1731b7e0032436d3b32112179a261c3c706be11c211cc6a71006135c3e5877f04724f543bf87cb1006135c11c86a7098621b49b944c389863492a32ca9d0d662a7a692c6a728123492261c6a710da200c26b87cb0efe130c8b0c6b3156121b64018691121a458446890890cde049c017828916c221b441c94458e5a053c01f53d58c3a3d2c30f8691121a458494f8727030a05fc43685dd1dff00bc01f825d24c508e655a86a7281208e42fd93d5098634963368561288a1a9c40188a12812235433780e114e6290417d873d1dfe243c54344c395361a9c39994090d2a1a5c69284c3288b23642098a732a4a2ce42fcca87288a296a261cb67100620742d2882b1de22ac435c8b6704de1ccc45b88550c9e251c49c89e914e6003402088a114820bec44b85f90986138c3a3851f0b8e1ffaa22cbc106f63232a04c8032a82546c1fc82eb04c654e488a800ca7ab200c348890d28ae234488e866f0a1a049c30d94d923b508e630e94b30d2208e2924c11b05413e5e3fd874904fe22f27c3cf971475087655c8079114a2aec03c8ab3156a3e1c10e8c49249240dc46d8ab114e64e761ea9512a4933e1c10e821b22c2236c20991bb1cbb397453951bb85de0e1c48c83fd093d45862f191609f0f086c62d821d11ae236c40e84132a7e518a68cc6830ff222ea10ec21d1571316e403953487ab1fec7c34239a8ea452c309421d80f22acc10e869b100e21dc43a87ed23761dfc08686a704722aec53988bd11760f5455886b70d721a0ca4c8ab484734f2c39681230cdd087603c8ab3157646eca3282430d4e1dfc11c821d18b619dc5398d19001a4b7c09c8ab10d6e3ab43418ab5148245746bc904f9f9a2d3262dc8bf11760a0ca68421d8486135c353821d279600bc0a586a72492003211cd46523761a9c10d954f0472316c68cc66f0cda03e48274c5b8efe090c3538ab1001a2ad496f8d190cde19b45438159029e15841fe8c5aa493492496fd0892a3d08e610d87cb23765194aa782430d4e1dfc33b8239117e22ec14187f914e60f5c55886b70d7250242b0914b0cd200bc099805925be52649b952df81221934309424380164b7a11cd1bb0cee22fc10d87cb28ca553c1e286a7001a0714844850d27aa00ac0948133064219d41c3823904864e740d653d5a11200bc2b0935d0fd2376c40e886f254a236433a841323b651145e693d4aa9f135c353821d279600bc0a586a72796447426b821d005e1f2caa7800d2aa221ac43687270e5a06143255551a112447426b821d281a5014926554fa7964474a3a945724960034a8fc03f10725032a76c91917955196a32951e9a4b15a425f8d251bf5534645f88bb0ff253b435b86b929a234dc1eb9499149553b653b8d37148d534651d94ed14f551968dd86a728ca086c8ee911d29a2003433780ff135a508443854d184c23bc440e8a731672296c0fe9428a8cb53448dd80790436519445255398386098414c54658d4e553c0e7802d07fa54e4a328870aa9f1a9c88e877f2a9e00341308ef1285220740f088d922a251a2aa7c66f28ae03fc01f89ad2841534603c867729a22292aa6c0130a4d552e1c88189094d55262b489e2aa8f00340488614a9a3086c8dd8abb039e0bac684829904ba422401f953929a1551653d8bed1521) (ReplayFast.packedGroup 6 0x199c482895325be15043e582ef1116248c0158b3f0bcd254e22586e511dd150602d829f0cce135c16e87d31f8a0ff45f08953003645ac0148243106a15043f1495380520e24035818312a52f8633384d705ba1f4c7e2805b120a20d494385db120a4ae44ded21b11d5199e16e829f00b620d433389bd005600a41218be10f9652cc60f8d31801a01a4a24800d0cde016435386df00ea2ab43068e5b15692f8602d88350fc6199c4de8029048600ac16e84d7053e2f8460f801b0fa600a42a0d2510a812f864de802900b620d4333824300560b745f08c1fa5be1b94a02866e97c301aca24800d00b2023c55a8b83950e51f4539454180b641ec4758e151bc221fc2a049bd85ba016c491d495106a3bc484487e1284615a4006950f007e1b94337466785ba016c41a8667005600a407d946326ae2d9422a87e104d64eaca7b466780b620d4a4a826326b10b7614f805b114220d416e91dd120a199c3f187e10cca23bc491925092a724145e5832109420764491c44b25bd199e22088ef0cce2cea16eca8715760a7c33b805b17da29cc16e802b025204d49448b6521124e32466d53315511666048800c8a8319242a2453d94ae29bc6ec8a2085bb4774a4a429f80b609e641a90488437208c8a8829f10c501e641188591e5e2c9202dcabd00f22acc55c8ab50efe01e410d87cf0a2a554cab7805b0fda2d040868a4104f2207c16e8ba124fa242c6af81bd004e12ac84b42dd903e2e8493e88611abe06f42b985991f5902063178ab080b72ad426b807904361f3c16e853d00f2086c3e795532ade135c16e805b01022f0446889110a810206040853d8ac214f4a8a40818102248c4688ab72532254a040c8cd253202044a9c81f20ed02060408a4c919b1ccc4669579103e357c81788d714e639f46b585ff15112336a7d9459210e539c01f405b85ba016caa9807904361f3c3e888cd12a61584698495389ae254ca8c945b17822adc40f8be1210e19bc6308df91f0600fc91f944a92a72444ab5863311a24a6478a48cd80f2086c3e784d72a32554c16e805b119a248c4688ab71a62207c2b0945b25322f843378c6100ae431a466c4d72a3255ac365863328b219bca82955685bb554c10d869105ba15064a98ab685bb554c5b3807904361f3c3e8877f0bf60b7417488cd0a822adc40f80a511ae30d40f0881f137a06bc124837b29aa29ca4decd5f0b421ccc28a8ba10e961fc425584f128e226fa46ec567007d0e6e131911485bb554c02d956f00f2086c3e795751ea62adc4668541186a078416e86a728e629ca16ec21b2aa63d4c03c87cf09ae546434b8b670fa2355416e839a919b086c46686dd0cca5242466c21b00f21f3c46685370c25233603c821b0f9e554c55b86910d2a2332093c2b70356085a02dcab504f201e410d87d10f9e554c02d812711ba18ec4a9c81f1379237613c807904361f443e7801911ba1fb49eb48dd91ba09e403c821b0fa21f3caa9805b024e006426b8d3123923b1c2a248dd84f201e410d87d10f9e554c02d812707220064ab7869516ce20441748c35183e07848e485eb049216b45be87e6919b357c60f84df1c5217aa29ec5d52921049e1c880190d2224440c486410a7a3ebc36686d1221a4cfc01f405baaa601e410d87cf00b62bcc57c8a95024e23345b188dc919b207c46648dd89ae4a6434a85612a6e545488885310a3312fc00641278436016c57c8af3103e2a54aa98127124623745a086970a32233246ec21b15f22bcc40f8a952aa623447a988cc824f086c57c8af3103e554c34881271682204495088cd9aae29fa429c03f080f09a41e04127aaa61a44ab78a4f043601e43e784d72ad653eca2b9459007e539c6b58a7e80b7554c02d88cd0436214c13c805b11ba01e43e787d1003255bcaa990871a6247242b09299156a254c7988b83080e04b409381311f9e21a45a2815f0c761bca5c1c293051e09224a9c81f00320e0460f8db70c7629bc53b8a5514ea1acc92b485380b6554c466807904361f3c320827900b623743e880192ade554c3bf84d72ad64a6455a881f10a6101c0c2813101be035c1c080751b6e29bc51d8efb14a9214e40f8733051e0a4c61a8d5f03c2137c1249393070236dc5378a3b14ea295467a84ed08422e0c6b8427984362ada040ca932ad64a64abb405b91ba55bcaa9821b10a6248c46887ed1682043428c8ab701022a44525946914f6016c1af83c72005020603c821b0f9e14543e882190efe1ccc40f874924fa218c4308c351abe09e414f8573229216642558b4d128a2d444a98dc9125235e44bd899303ea13c404081bf05aa3bee2108d708a3303ec28c923890a72374ab7955300f2086c3e787d1156e214c926818526be1fb49d7945500b72a44525946914f60d7c1e382fb062a016c77d8136a8ab01e410d87cf0c821f4400c93d7903e1dfc43085bd183d4ebe01492a1a55e1b3436892a0983f1dfc399881f0a72307a9afd24d030a00ac320801909ae53eca2b945925424d7c1c093af1522292c6b58a7aa75f207cab8535f81ba037c01f806500a6099ca2a52a19cba00fa926cb4109ae53eca2b8d310ac200bca2c82dd05323bd612e803e90a701e410d87d12aa655bc46e87cf0c8200643bf81af16fa08bc11f8ef5005206140ee80df00b64d7c42987ed17422a445258a7b06be)))) (q (q (ReplayFast.packedGroup 6 0x4b6c5858bb29663212c5984ea3a796492c33642418b6e497a04dd0c7047e1d440ed805b1096213412087c50eaa228c8e6809b1d46144c8be8abb109a212c01f91a5042a445c33b866d0cde1f7c07f93c2a34b116462692d4a2fb1924954409baa32318401f81570136027c0068675042a1f7c0d64ea3a23a1f568ee8ea284832aec11f8751218e016c425884d03b61f54120851113ca228c3a7877f0bda207401f8aad222e19dc54d8ab50cda19bca8a84e90fbe03d407f876d005e00340f09428a22f4f4c5394241a22e00fc8ee866d0cde055c120511780b600fc4918ea30a1a5384a3c4ea38ad244747518242a18f08fc0ed805b218e1d3c47488f3247e3cbc49250c78ace1d3c3f04fc58ace278a471d2c511e508fe11f8aba8a77159c4fc423f847e076c02d88ed11d2104c160884b262a3cbc55b8a7314b649ac543423f847e2aea270c30124a508fe02d853b120e076c11f8af115ce2a44a418a7a847f016c29d890709c2076c3e890c711c608fa29cc03f0126445a11fc6f70c9e3f14559884d103a1dfc39991510a721d9c0f084df13ca00fc19d9117261a08fc00681ad0fbe09849e5942e9f8b3f145748a79151e4a9c53150c780b614ec48384e103b6431a888c15302ba0372863c8f30dee431c5748a79151e4a9c53190f9a5b64692863c64f1f8b3f1484bcab70fde307a7e2cfc514fa477c5ff88bd2aca49f2843d3b71f8b22ec45f91df0fde0f34549453b9576076c270805b1f8a213440e877f0c9e2ad401f813914e614ec55b8ab31f1e1fbc5ff88bd24fa086c43095670242389283dcab320931fbc55b502f870e07141904fc583b613847e24b718ac22dc27e2c05b1f8a23ca816c00d0812070e0e181ad046a54e2801c2e909393f260a8833c9f8b48744924f2f889600fa698ca7d22422a4a270c1db00b6212c2b384e113f22db62c9866c89c3159c02d884b0fc1076e0ed8ab884f3511c57941db83b6016c13c889f16da076c13c805b106a200487c95410fc64224135803f05131154a78800c84f3076c3df805b1e5e1b8c37286cf051223dc13c428980b63cbc36781db0f7e1b9437184e104f320d4400827905121f8ca0693391f7a4fac13644e180b63cbc0ed87bf0f8221d4482886b11ca1b3c36f8b110dca1b8c35387e30fc2503412a8e470ad219940068041007e09745568a73292a2aec0868d31260a363c2708a5a9e5f016c6a48f2e9f5f51143374f2f80b641ec02d8f2f17893d4e53994cb181a296a798cab52996335a797c1db0f82016c43a890510d6104c844923f0fc609544518a411e5e4c549f44f2f99be29ca5b6cb6d29be1a6c07d8b649db3159c72d8ed9167d3c561f994089df7200c91f4ec7908623aa72dc69b2111076e0ed8ab898bf0f348908c5f075938a620988ee9b93114495b4d6b8ed60ca444b4be593ea28925f0cab5155a4e6c54d4b7988ae23aa5a4c2fb06be0f1c777889720de3f22491c6df02ba056433a824198c253720edc05b106a076c43a8923048126f60c3872c9247016c4a988e90dc626f2120c05b03b621d4120869b01f62d9441a8b6d11d1187e229853d9c4e0032120c53d03b61a6c086805b106a21d46db88030fda09043bf8b3f11d21a9c37286cf0c3e1f2c49188770a824fa2491ca7914f61ccc9b2461f8c3e199c57a8aed152e2a045548a5123c22b2c399874924fa0d7c17d92830be217cc0da84c71691199e3338877a77a22f2333ca3b166a29ba29ec1db1006090433b853c8a8346e401f453da8f62aea14fc3d31db90416a24810485132f1437185e684f300ac016949483b7016c41a829f03b61f2c13c8bc50dc61b9401f82e511162de42f3825d051109e602d8835053e09e2287c569294d0a7e02d824111ee229213cc6cf11d1076e02d81db106a241414f41db8482016c41a81db04f2143c5b38b6b0fc648b496f92508a1f090445242798482076c02d949501f6016c13c86e50dc620d45ee87e285bb2f741dd42898056525213cc05b20f62f945c441db80b620d401481db11ee45b447488eb0dca09e433288d105122d8213cd389007d076e02d82dd106a3bc40ed840904f245b447488eb0dca4f9c01f427980b609e48ee82dd081220d477881db256609745b6907b245621c216ec05b106a48da120c05b05ba21d41208835053d122e2249376853f254c475916d2435090602d88a1053e20d416e88751b6e2014403869b10ee1fb429e87cb0c8e15043338a9b157622f41e2824100160714287848b11d623a43728c2128c109064918db7155a23ac47492510d4e1b945f0807504820644816813684830e3412080da97c3359455a492380d253dc8564667900e21d441a88eb11d245b437286650fd64a94928424184820c8229ec77f00b6228414f883505ba21d46db8805100e1a6c43b87ed0fa6199c4918d6b0016136c5f093e9117a0f1429e801b0c9238a229ec06b1b920c841a2837727d223ac5398413224214f45484dc9835e45f43f5856711d6469c9f48a73156644845d08a909ad736dc6b5801b0c92372426d8e298a8a2cfc2894d6b9ad637262b487eb24a223aa6dbc6df11d135ae035800d01f2016404793e91aab29cc60fd121150d248e45088350cee248c5f0d1b911d645b498a492391764fa2333c8050d36150607d946316ca11548b6803e85bb0a7c02d883505ba) (q (ReplayFast.packedGroup 6 0x18548fd861aa3cf18e430a941d0c252d0e5a18aac80db226c03651e191d223b48b688432499445e8cf825099c717cc671502d957a3ece5588c7114b53ebe3218fae871f190c1c788b49f5f0e5c45a4f69820a23ca778c12f02c53766a1d8a5b150e281c1a88b2395622a1c7af8a0680db01b455d4755922617946ec88b487172274528406d80da026c3aa838b0c6a2c8c7788917113a22d41a2837f0726445a591c6350c2a301447f91d887171d54036809b1de2245c8168ae715d229e41c58f69113a47bc5918fb31f5e48aa7b4cae91d0648721c5cae9122e18fc7b488b515de0e2c1c991e0a05b40b455a51d7922e190c1ca88b4a05b3bc43aa91d7164640b28ebc06d1de21d548eb91d1122e2adc28b8abd11d220745f051d780da3bc448b8755013618fc45a838b0726475c7b4c9170c7e22d46d88923089212042ec803e99c30c041a88ce09de3425c3aac06d0eaa492a6eccdd90e5e1c9c09781510315376648985e519321c9c06991e68eab244c55a8dd906fe47a41c58393072a363c7788755155937665398345150e37648f791ab1ed22af26ecca731566494c5398b75156629cc1c783971bb1494e1bc83831bb1492e539806d0136244c45a924b0c8618fc00e889d1c122acc44e8e469c130bbc1288253034e49ec0ee84a7052a3822925c06d0136244c45a864323de31bc5438a07157a0d747b44b75950e281ca1d8a5b155a0c041a88b7480db01b47418dcd113a492c5598a8714822cdc55b524d8c7200fc0ac815d29ba19d2925cc6f00db2ad455d806d113a233c9258afd15de3804529524b80da553a62bc34718b931561ae8c5c80db2274036924b18aa2a045818a9727de29449ea866e98ab2af444e806d249629cc5438a4105f6106c33780e118a904963598ebe80db22749268ab12496049403648dd903a33ba092c09b122a22d431c866f0cda3fc48a5861b013e476c690844311b901b604d8915116a492c44e866f0cda2ab403686451bf22af49e282ef18ae1292036d3c505de15842b385e7111e1f64446405580aa0494036524ba4962454929524ba496494e33b94daa497227404d924b249b0e4c9e2524ba46e0bbc5855239952e3c34528521b8b26486a91bd237026a04bc25352378d361a9490dc58b111d1ef67868a0e8137026c44c87bc92673ccc53d47bd956a026c44d87bc90ef290461d8a248f7b2aec55989330f7a486c43b8ab6a437486c741809a90ef21dc5395097a12e2aca43bc7ef10ed425e84b8a729f6747bc7d988cea05b40b455b521b8f7a486a8ebd1d7119d48ae9158a2d03462bba915c5170fde30ec51b521da05a2bbc8e694329fe319bc336914b27513ebe7f8866f28ae17a47d780392621486eaa78abca3af475c5778a3714da294c1a489f6a3cb51b457e51e18a2e3eec52451cd95d2207c57751b795022c0c5718a17152e29449f78f0ca34b2bec5768aa916062b2c40f939aa287164c40d5117a3ae294c8eb8b0315062bbc4fb8a36a1f32bb49f68ba0a18f50cc577502d8a2e2af27f8c5610d1e19b2467c8cf15053a0e48088ed11d211248f24b2392023272467d48714f91ef655a809b18de2af455d809b0f7a2acc04d8b23119e24cc53987c91bb3289452089f5150d233e539809b0f8e1d5444e87c91bb2363c7418ff1144e29744678a089fe31f24778ca2514b6532c520949d140d3a0e48987c70f92007c1ca81890c860374397910d02ba4ff26eccdd90f92391e5128a412962281c1e98e829bb30dfc3e387c9003e062432180dd01be4a7c047869300e136963138a069867069c0064c1198e2289a1d5c3ab0c292c8e04d8c6f0f922c2e44e93c49267227404d48cf88560d546ec48cd80120282463d40114e51d5631a8c150757184c8a583aa8ea3178c1fe474f8692293a1d5c66d24b619d214ec8fb11d90a6620a8f0c8137026c55c410580764e7a07fc45711e5026e04d81db01fe227c3e840ff8136016c082884b109a03fc47d81c39e5e23b207fc05b020a2134425809b053219bc88e866d0ac21f643ef803f245a03fc46388ec81ff03d407f802f0386003214cc09b1142016c426884b16ce231446588cf11da104c52083ab1b1e29cc14c8a86827711c4239829d027624ca1d5d31511d90a6626183c7199a0b140d7829904aa1f7c6d283aa8e3323ec47441058136016c47488f3118a230c7b7866f223a2cfc91685612862503408245198af2450a17bca490e66292a11fc5b70b66146204dc09b047e076c02d87190ea21d3c3aa88a316162aec426803f1d46248c17b840905321f7c723866d164619d49d8815706862332491c90721c9233672c8bb28ea3212c2b387219f8a4f2c33647199576016c585884d047e1d3c59888a30f8a076c04d8751007e3a8c01685e90e3214444f28b230fbe1c843378faf01fe241c81647219616016c11f874f0efe026c3e288a31662213401f8ea30ea21c6428889e516461f7c40e87550cee248c47689070e421024334829902c608d403a9429001a0234a2888cd2a8a22fc61993bd14e92c8e33a940b283d248e225947a8e33248c6088b23229619d433681570e323052591c61b27be3fc2585c05b047e1d3c59888a3013623a447987e1120e48fc52085610ad2431c540803f21f20beca028ea302ba46dc5858ef1062a2c8c00650c780b623a448381db007e) (ReplayFast.packedGroup 6 0x4f5c7e793a98dba1b8401f843d29ad4d6637086dd2a623fc621e803e9f9f31bc7f891dd28525054005826b26b2396c0ef850d035a4ea410a8fcf080d5056a0a88052a820032a0acc6f282a3fc2a23c0a51cb950a6a988103087e10f45f3803ea82b1a948dbc0fb29ee19d287ece5d087631bc1bf8c31013e0cec87e86dd007e467c8e150fd9cba10ec8db837f06763af40168561255e164c87e9052a36f31bc72e837f1862027c21d8dbf282a47148b9803f001a158c28186750cda03ec44c86a50b1e279272ecc6f1cba01b43538899236e47bc37093d728524d9c3f68a731bd6337c12a89ad0fc550a66da8b02a36f227472e91b727893cc604b83851e6146de44c889d23de31bc72e806d0dc21b741c1803f04020cec01f9429236e47ec91f544585ca50c61008250a853025c798cf311d4930ee61d803ea83b1134a6b488f911e221415a82f0978718e41c19415178647148d88cb09cbb227472e5417a75219d29ccc2e504a139769eb889918de47bc72e86dd0dc22aec01f94df23f71fb49b34e5d9cba505a5e1d41507062f0c30d91fb067a07f433a844f1842040c9cc54179cb649d401f541587064714a5f54098c2618548a59408a81f0cbc74b9466a38b11348e2434f868e0d3c50d41d183a21d72a05c6130c2a12f4a04cf830ce95006a7c94e727fb0a4c0ef53ed852a077a9f5c613229619b2208c297082148de14b8b8c9903025c64050898b221372798cc21067d31be55693eb114e33dc637889b21124fac4538cf727da2ad48f78f311132245417787c90726250491b8e5b255e19bc403810129e53cc65598a2514b60d2417c93fd1e5a3cc29feca5b0e662a6c2748792a7db42244538cf708760dfc19d8ebd005600b4402953726ba414c4d687c9128234f29f5c89b2112229c67b889927ae24049c5939f8c3e4e7a9ebc89911364e229acc26b27ae4d6441b803f02020f04a3a90faa7bf019c0468058a7af20e41349358971b206c8a18b8ca113227484450638f16418a9e1c41d059611da9dec5cd219a21920e5c4ed039524ee49d8b4d002a06dc11353b181f60f0a9d7c45511d9422644d90889dcf1fd4773539f971200fc37288eca73705ac3834e4d82e63932844c89921114e5e165886285131154144461f8c3e040c5b242898202350401c86e505124e4e2b487528c3f2134134861f0ad21faa9c5c6e32106159c4258b3d0cea47748a1935f87721f9a844d08926be4e26a0a8abca6bf42244538cf726ca4d7c59f8b3126ef47748a1535fa6be00fa9b2c453109a470a9afc6e524e94d5e26f8542a683091c7ed91c100b146fe19e91bf068545b646d88d7082620747135089913247bc8b690890fda4d9c55d4e5b8ace54ec72d516da2da22644538cf726821bcc123815b02be058424a83c31fb619cc208813100b22e3a9a0c8a719ee226493a803f1cbb537c403869b255e125472e4c3b95de2bdc51b94d9187549d601c81010cde19d42c284950d4a0f040999211171d45b64538cf718df529447e916d24ea31ba99fc4a70566128299cd53f15854c4634d9386a58b190c886502da82e2a3a72ac253049e0ac410b46658cca2d9c4648e5499ef2ae467b91ee9fbf283c6808a629c8f115c7634cf78a822ae2650c3931941150655a8a73113215025c1c63f1fbd150696285410d9e1b3436886a7061633dc5c14e0980363f8267bc03f15762af467b889b2a9d33de6fa82e7122e33dc70491d703120e5432187c9094a007c221910c9c131cfc00e8e470f920e4c70490b499ef0b9c3e388391bcd322648987c70bca32224a0c91507260bbc4a086f302c233da6cbc88d1b2e221a2a0cab5258a1504988902d0d4e2adc6358abca6231b8c3728901007e3fb62248feca05b40b45394f2d872a1914796502d86164c4448a8aad205a3ccc17787c91282481437953118dc61b9401f84491d8f23f47634efb868e349c18a81b51d193766400923e8a834b142a08dcc9a3b3bec85845418a822adc5438b371be9150653985410d4e2e0e54388779d7e2af22a0c6e30dca0c2c47e883511d615046ec845b0566226c55988770f922e0a43bc887111a1fb46cb8d1d10ed4c3617481d123454c16320817f0e55123632085e509194b5620c873ca58b01b455c48178bc2205a95bc7f3037a2e825b9c78f16e54aa6469938a8a734b3c29c4d598f4e3562884c3f5221130a64228db71a0630a447486e925514ace42288ff11d21b3c36c88eb02c24aa6610877d007e0ae43f5923f0b0e493a0dcc787037113ce31084f298af108462b4e0992323822908c10324211c8e171872293b3234c4ec421b8f02086a950c43d29714a1e01c9396a4f71e8467551f18fba47c290bc919242d47a648a91e8973746ac5cd526f83d649ba5aec26b16b92e5e3c1915c83470c2c0d141ef8e7607ba38ac715172d3b663718ed8a4d71e1ca71525f8f2a4d02913c797244d497636f925c8c3f213430f49238db6248a10ec2e9043906c639d81b0a4b70beca0751e3a7624472641c63b190543be2f291e2a19308347834deb874637aa2fcc90f0bf1407e367901e962f0c2c58b4f4b914e3d2a0a7c14f21dd12ee25d90c8a1e30a5c87851a38722468a770c4191dc107be41181ef0ed1495e411906d0ed1494e4108b24a49730f4547522b9002422290ec0451e7501b644c806ca3f7))) (q (q (ReplayFast.packedGroup 6 0xe6e13188070fc50a4e104806d07360a4c3db8899082253a445488af24d2054c01f8ee3052a403a208cdb70a210a4e1cd826b0412226403694e9005247bc20884130a8210fc08083c1078a2d84149881d035a07fc5c744119b6e274414a8ee2873701b420887b70f56082444c92af29d217a429e839b090220321cdcb7b073600fc878900e901b00342b489f88a7b53a4014889d113200e46379339001a48440a980731152190c39744118412226403692af29d22274014853d007231bc99c800d2422057421f8073082218f460a453d8a8253c44e8800d101a15a401f884913f11046036820911324abc44e94e900521044131803918de4ce40069211082605740a9839b00e60f145b091ef103a14f43bc850b196a2e3e46c8afd15323a6451b453da3de078446c8a9921a229b2208c53d0a82274420892888a7b113c99c448f8056123a104c53d171e226403687b1041220cc1358c3b0eea1f8c2a081ff100210fc5e1453d971e082444c806d0f62396c0368541087e14f261dc567108e2e62602c5b30b5e33ca12fc25f07812e3e5c7889900da226c3ad856726ee19b25c7c2092a5a01b460287ab0f722e3c44c8bc380da22745e1803f1dc64fb48074c05841222640368541087e2f0e44e9274971f08240368b8f087e2f0c2a04b8f971e2f0e03687ab113208245e181030772003488e937716952f0e03687ab1132082433a866f0b0a15a49bb86a5247e04cc908800c971f2264104806d0a8214f6080853c8a830d3c6108b9d0ee914f644e866f0cea12542c285690d4a00340998407242108262a0889929e201b43d88209107a1dcc282853c841301b43d88b8f106608225c7c89900da53c44e891b70d352d76454849e965f141459745418a82226c0368b5d0eb654849bb4b5d8a8201b45bd8847223a14f22a0c89911362d7444c854096bb4ddc03689d19b6e1d56807803e8a8353c40368db7223a0034288ce270903212401f42098eea08240d594a0869f1de48cf8772847f16cc2d78772840f1dd42db877880db081c5cd86cf11fe23a40368db110962e22103cb9b114e47bc10385410d9601b2103cb9b047e1b2c31a8c050c2a12041038917069e46c401f843d13a10d3e365861509024fac8a5868f27964a746f183bb087610f4a04803f031216a43974207973608fc36586350c2a226c1a782070f8e1d52103c23f173618d4365834f23621854240803f040e226c44e88990a22414495794e927b627e401484111c7d14463658510890304040ae948e840f227444c91e71786027c97e820713aa4e4c1dd434f973608fc3658c05229619d4080863527d64f2c6f1869327622e6c11f86cb180a452c33a81010c6a4fac9e5834f173a278a1a7c8990d962274288423f97360d3c11f86cd0da23fc444d88992712535c01f423f869e2e6c48b889b113a226411f863f194247a44e8843f087a00fc2ec84810e4e22d433b90f9279508fe1a78b9b047e396ca74880713a2537ca9549d1a55e3af211fc89b069e22645cd823f16ba10fc4e84b5d847e2d721a7cb9b069e1b4436686a727ae226c8f78b8f297a30ec5fc94d6971f2e3c5cd834f0da21b3435393d7113a1f2401f94d70826236c9d44b8f97360d3c9eb941d29790d3e9eb889b113a22645cd8e5b171e53a4131880729be1f8c40e8ea30f922aec1a7803f046e36da3e4c9130f923eba751ce5b007e36dc751841304c6201c3f18f8927512e3e44c8b9b283a2e3c01f4e3fa3e2101a288d2af291e53c407d92890a22104471f94f900194abe016868f255d4ec64d6869b0fcd43e63bf955121f1382648b863f1942475c7045117a22e285a87cc8bb21f22bd2926d051249a118a9d4cacd14da294c0538a18971f1b445c7539393aa4ec471f53398da236da68ac25505850d3e54c8aef14da294c51b83dd069e0be468a52c585e20a1414783baa49b0acc44651e194f229ec5418a7d0a2e2a028d2cdb3093d44e61ca8189258940b61318feb0fd108fe347929d047e10fc21e803f082614ec40e88d9205908fe9e5839b1c8208fa72ed339158927465bd911d001a39744e891391c81445e5088a130a2e283a5aecb7b0cda515c957823f007e2d74a73829329f114462b4911d279643c49f1423f801a15a488e868f09ba27e44f2823f0a2140b657b8acd15561e145774ff5a05a2a427e7d08108e5397657a8aed23a2469457a4db798de0404a788d41001931be01c803b27252e3e0808039089e46fc1e18fdb29e2024c9e58b8f29112e6e63783930dbe01b47fa8899113a2e6c72e88fd23c24f844764d97888223b25cdc6df11322e6c7e788ab1b6e23b42298451173a365c9264fcf80760a2272ec03b24e9365e2d99416872731bc72e8fcf113a0e4c31c93d7216a4f121c9c89d18de3f3c03686e10dba39749eb93c5122a0e4c85a82ef0f9218f46cb801d222d480e5258a5314a2480c524538f805600a440d5359857e1faa87ed4c30ce93f3e44c90fd1cba31bc7e7863926b23cb49d486152362502c7c19415291e001c21f80a0a6b331bc7e78899288e3974a0086dd0dc24d6444e889b007e10f413491c31d7a467c016856103be1fa49c785912a320032a00c6390c26185427e84f9282a09ac9aa889d113600fc21e9401238652bc0ef8e0aa82b00340299531087a48427e7c899288e43f472e8c6f1136) (ReplayFast.packedGroup 6 0x312a2e8c61f14e61b7c556884d05361b9437186a714b60c0420784df20fa506c0f082b7144a1f8c3f583570fda15a433584810662405ca1e807526362902207c60d1b5e02147368e251e8d090e47d8fec83731b7c583861f0dca1b8c353824319ee103c37f81db0c9e1a9c36f861f19ee067422b885505361b945588aad150e2ad455d8a73079a202433284ef09da13a46d68bed224219dc34187ed0a1e4b7c00680410ba2290496788a3144a2acc1b48ee1037117461e682fb06be0c545d282810ba120263c787830f222a6c5598a25100245e49608a070b7a333a332c6df155a115c3538607112219920cecaad150e2aec5398a5b079a50ec1a983011e223dac1d683af181a06747a0813a8dff2c1c14d892523723a8c14bcaad156e2c4c14b8a72881f347430f86df048633dc5838ab1156e2ad4589840e8ccb1834852876a881f1a9c14d86df155a187c5398a871142103c520835f078e0bec66683151dde3d447f281b50dfd103e55686a71f2a181c41088910ed62d2471d4297950e296ca1d83530602303419781f1010602147f28f950c0e20842f884e084870a5c55c8d1d109a187c37186df150e2aec53983cd117a1fb4a1187e30cca090c15b8c8f0a150a5e30f8297124a340c91f87ed150e2aec8908a72852f2ae455b88090c3e29cc55886df160e213437286e30cca137c2078457057215049318697052d20263bf87a3171a2892332ca87109a41f479181e114b650ec1a98c0c881f187c5398a870dbe2ab455888b7160e2134353864f081e10443ba87e3041a1fb44048a5b000a2aca207c6a70dbe2c1c556860d00ea340c3328ab1109a187c625829794e62a1c36f8aad116e1b8c353864f14b650ec1a98c0d03c241f414b8ab3000a1fb428788a10a161eec9a04297901248ec287850a800b181c2f888910c1a1d1c00285731376275c264412d893e129494e83fd052e04b42074eab917a1c1c1e28eaaa7272b743c78a9ea6bb3af4551879b15cd4d0655c8a8714e62acc52092c9944a3b761e38edc86f30de4964400586a60c0420a8083065a452400249d79a523dd4675868b05a2275a68ac2c51a291dee3dd877aa673533c55b4faf9f5e2a8c3d08af0928300e401e8940a1a321f486852af8f66076a8bcc381003251122e8c11f1d3624dc2e8917885cb0b94a5552758f3a28c291cca350fde28c26d8c03b0ace366258bcdb111e52c3658b8b0d149d48de10091b922be2492917d435245e27f21a5c3910695206622988188ae715e42b98700a1d71eec875521189f612fa902c449109a23ba8f8ca7114f21e1453a51e7a23a19b4337856101ea1a6ca0251c7a23a19bc2868157177146de560878515b543e66bc8f90a1a30abc3f1503f8fda48fa751caf114f600fc75191b914c93fc61bb833c9f5f1e243c78aa49f1307c46714f6985d6073c1294cfd8b7a33f275ec7830f1e2a82751ca91254e2bd274cc4a128ba129274ad55528f62b8c91c8a809bb721146ed85690a1641f461082b71a0621d43f14ddb876e376c15c8d029cb71e845504e3f8f2e2baa6f1c851248236c64748449124935a648290e099af05f46b44cb98f361e745114cb589f6150a427c84f1ed131be41d8b909897115c9fc4c3b840a4b4a5e1d0ab06852e3e3718c26971b21248754b7b908e14ea1c1c20507062d768d48dbc965f08fc25e834e8e4315a46cc43b790921faa104c06d04120edc37284551c651c4e48084411a050ede10483b70dc6187c01f43b7841201b44e88b5d0e261c8403687ab076e2d74036820913a200fc104806d109e00345978d7b238d2d76036820913a2040c9e749d188a64902389c713007e30ec0364713841201b4006871312831504920803e8e27213c2828772876f0824149d2b300d9082610487130da201b41db87b105261b844a08161020200e490288331a8240fa389c06d04120edc3d884d70e26203665c803e8e270a4c03683b70f62245410484d7069e1c4c37985070a8227445e1800c8e27135ca5d883f05ce32a4703871304710ede44d8209076e0a4c0b0810111321a9c75e8fdb0ac22e343f0881d298112562c784dc876f2264104806d092a1eac5c783b70e4330ec01f43b780da08241498899092a1eac5c7803f11321eac5c787b9293616c42dc875b1f8a083c3f58db3171a10ec1bf83b716b9125626b889b10190a4e104806d05261ec426b849519722dec01f449580da082414987b109ae226444e883307364d7407d87210da2125260aca97084229aa390c5410e4200fa5e1c4111895135e2da85b90ee50a4e44c806d04120a4c26b889b101a2dee08081611a8120365c7803e89af01b444e8293041220343d58bc3171e00fc0808b7b001a15a479393770fc2135c3b789e4978701b440687ab05260824a5d8b8fa01e212413487eb0cd648dc203480d901a0a4c104806d171e1bcc1a785412a624c1a5c7c80d113a0824080849582c22dec00685691e4e12541de4b7b82be05849a049d18de63c1c1a7480d80da0a4c10486d10a8252ec390c84904d21fac62594f68a7b0ad4158877488230adc15d8774852722640368c3b00da08242da85b91d2a16c4366803d00761d6c4fc93770b224eac597800c841301b41048411052514468eb89170c7e152c650801a8903335c55644118ace211c3904293841201b4149883329d2)) (q (ReplayFast.packedGroup 6 0x2f8235ac40f03623524584819d1c2a207414e8005052e00fc26f86b50e420bde45082f68e43025480e42f78f562ac446287670e660bdc54787210f792316a4093788f5729e461c8a7a8d6b103c0ce81b111da001401f88c5238d1ac655a8c391565103e0d88005033a00fc7198c5f18510a5ea8d881104c60fe488a8b4b271a3904006419d957206c44dd819d1096420c2b38fc50fd649440038db0833b0a5c4dd80050362103c0ce84ef0d62111c30188f3103a2ac45568abb14e600fc55a8b13156e3ab47c881cb1c0a25a409c864f05f60f4c6268a0706ca3adc5d2892901de065c1d846b183620014358819d852e26ec58380050362067435a842795622ab455d8a7314b600fc55a81390896180c5898ab71f22109c410947e884f0c0472581cb19c61eac49481f3084e020c19a46b59e5e38ca0cec29713762c1c327819c881f0a5c4dd80050362103c27786b5088e180c47982c9903a2c2455a8ab1157629cc01f8ab3156e3ab409c91511dd23e3c3f78bff2292405c16494428d6b06c4002840f0d630a5c98a84a991e634ec476440f89520a5c32789bb0d6a2c1c2074603920a353a207c467000a2ac45568abb14e6296c01f8ab515660c0409c87830e66225c75686b10ed61da430185ff103a0cd44a98427120a103c55b46b18be617c40f981f11656338c7f286b11fba25c43b381750b3a1c1a35acb07033b2ac455d819d14e6296c543943b079a1ad2254c297137600140d88e33108a00fc209844b0951312e0d5820e852f0a5c42581b10ace3dbc4744be195622a1c5208f0d140d0a5e556889f160e06c46a48005052e13bc58489bb1896207404d8d43156200fc55a8ab3150e11648a88dc517c207843b384df19c20d0c19d807501260d143248a071c9a46b2670c8ed118a4472625c1b1000a4c5447944efa62a38ca14bc89f189621140d88d49137600145848845103a29cc52d803f156a2acc6e2876709de0a5c543844b0539312e62581b10e3200144dd845b199f23a462fc8c52459312e0d888f2967b11448418db7007d26ee4dd81b1167a212c76c8d84967b2e2459e4b9196e21a9259ec9bb036236dc0029083007d232642588e90ace2cf4a8d88c904c61f9a4ddc005036226ec4258b891a7a00fa4ddc1b1000a26ec47988e9007e159c59e867511924d7a5a4d1a3034e085a58bc945169a24bc3d580831da127de41d890511d1275e55b908d170e4c524ddc45511e52506102932290a3024c7f847ab9af224a404190bc8e434eec53146e38f421e8c51144e189c22be493a8ae889c337446858a3283b7076c57c8ae90f362a920edc6e31c7e2a9a002c1b1000a01b4104924110a20ae45c88d7b11d2076c4a0923f0fd61eac45993770b0e206c30a866f0052476a0edc1b10072001403688510412490415e81db007a25047fb907c8297112487b40ff80121382002c1b10c3e052c42680ff0e4223c40028aad1c2a202620986ff957629cc5438a5b06021bfa390c1b1109a052c58b46ff879a3c120a5c1b10c3e2134474814b007200f4461940c82971bfc42688f311d20ae40a5923e8dff00e4390800c8dc71e5472d44e189f24982002c5fb09c2001430f8cf68dbf228c52846658e664832002c1b10c3e17ec0028b070c9e2ac455d8a730cca210c47880ff150e296ca1d83cd033a1ad61a990da8ccb00140d8884d162d183635a902a89c300142fd81b11bc6490415e8039007a25046478dda89532aec5398a8714b60c0462f424392f206fa002c243036200144218b84800b227c002429783961382002cab9000a2c4c30f8a730362026c2338ab1052e1ac414d86b51aa224fc55a85fb160e00f4559884d01fe296c5ba943b06a6274c67084e11ea6004c2548ce50a262a6c00c900d0853472498f4297852e090e1218a86852f187c0028ab5157217ec583829b0362119c21482970ba3213407f4429836235221bcd0cd16a20f2423841e587922d420edc00903b61df20a5d2631192052a0edc4bd1b3100162fd81b12482115c15c82bd0826438c6b0885113a21d7c45b8b07053600f4469864f15722ac45398ab7150e296c1a981db00124a8c55987951b9e001435a86b11aa200dc6068bb113e245240fb88311b7500163ca8dcf20fe00120edc5fb10a2490415e877d21c6274401c803d1b3212f428590eb247622849a041b18dca1b8c0d8803e836734b454741b1836201b40dc81b31a0623d4480884d0c3e29cc5438abb144a076c10683790eea29043d5835b13ee2aca0edc1b100da06cc6818901150e3b1c55b81b9144a187c53988f515760f344f78a5a83731ee45c641b380da213437286e30dbe0af415c854120fa1fac3db91ea8363187c36f85d119ee06e4121844908ce2c1c14d86a70c9e2ac45568ab5157629cc0ed8ab71626103c52d8dad1f2225a40f284ef1af210a4304889119c606c452092cf1146289455981b324bd06c630f8a731576213480b87ed0fc6095491b81b1144910a603a8f57029230fc9bd8a4083cb181c306889119c601d43b5901503ca28920edc1b904862aec2e88ab10dbe1124583884d0d4e241417381db110e22343f685bd1d55103e1808dad1f1e3e4420784ef1af2021421486091f120cd22e8cab9037235a412184670dbe2c1c426861f0d4e2ac45568ab7157629cc6d68f8f0ba23c8c26f860d00ea) (ReplayFast.packedGroup 6 0xc7c72a408f811a074c1c88019015221a442788a308f600fc27e8e3109ee16dc3d58007011e228410b825105de126c24288ef271111ee0e9884f011a0e4400c82e3234609440e282010dfe0244a0140a9811a074c1c8801900ce01ac05d88c500a611ec2a484f709f200fc05482e32861231600581c51146321401f87ab09fa46b223dc053099a0ff401782e9118902360e9839100321eec510808d007e13fc427854b00ce16b46178c25015102363dd8391003247e40e9808d02ba05f4006886909f601ac2a585490b1210061fe9003005d074e1c8801903a61eec8fc8401007626ec4eb83fc880300641c881d30f76288420080c1018a18ec3208645007e13fc23d83fd162623241904b1387fa1eec510803f09fe228c65e80a90012228426d84a70a8e176c48d447b83a61eec00c847b0a55288610182e304a1275e046800d09f64cda4ddc0c103a61eec1c8801923f2031419088b3007e02340ae800d093a13ec464c2290ef114ae27f85d50a8d11ee06081d3114610043dd8391003247e4062863b0c821914266852b0b1e003435a8057114211ec19088b3007e081c3b98229107a528a23dc40b0c3a0f1403a8673101110060e987bb01820e442008321234611ec2498d028803074c3dd8391003247e446482e304521002464c7bb04a2080c425844b02be38ca425d2c7192d100693f803f011a439c00641d383a60e4432080c10c7603144518401109623ec464800512a72aec3078b2c8a6b14d4017855b0b75212e19081cf205e001425384a105c611042258447007e4d44450869d026e00bc2ea8df11096156c8ec85ba919324145e5440183a6001431d86410c3a01d41e28401101320245658ae321162b5a404c60f117d074e1c880c1114620240e9832108024e220e9c80903a622849c44809818a0e4400c82ef0f9646848d181a7118a0ff40e281d31192003445084cd271200643e585e11012151a464c1d30722006404788a127121f2c2f08809038a074c2a3859111424e24177888904a20afc10b48c59166094424e8339042d22ce01e803905c60944610849c909f0e4400c88690a9615240c18589102b0ff4994802e90130e4400c8809012213f427c8095001a321c01f48098722006440482512346069c37f8c4d011e080401f84f70f551bfe10b803d00721bfa404c2ef11421f5645193888f7b397456647ab801a02a43bbc1c503fa093a38cc40b0dc91bfe289800901511b962c892548d9f057423246b5811a05f45a2461f9b7a08148d4460386ca0bfc8c644ef8b5a16e4397449981224c021d5d3250c290a4e0f08776848304fc09e832e820718ac5524005800a0a4c0818ab8833b0d4450a4103800a1b3c0ce8bef033a040c00286cf178a2ada0d8c8071b36221a081c19d000a4e7c1208499020606c47f683aa893309049cf84670362040e8dc810284830014367824111da00fc002869124590a263f688bc833b00144838a87033a0a2424c91210fda2cc224cc19d14e6159c42580050d9e2e64a7486752a92550a0cec00512062adc0028907150e00140ce88f9093229cc14480050d9e174401f845909de0d7c1b58a4110a2281a277c0050dee193c5f691211f1e15f43f78e9b15660c447024499800a1b3c30f8b3c83632aec0d88a868513001447c8aba833b001448388f912060a240ce8aba8513187c144803e8207040c01f43ab807e248c54342f788a223b214bca2106da280a120c0050d9e407c16088ec836329cc9538a5a833b29cc52d8a87254e2ada081c6e51b21026e4218b78800b026c44d809b036201b442288e9120238cc6378103041200141208fef239e06743378615052e22cc3ba419d8136082400281b100da38cc42288e91202040c63782411fde06743db87750cde0a5e8ee93772915090627785670eb62db45bd419d813606c4036884511d2082471991e3033a142c4548772833b08240368b8f1202213a081c09b00da06c46b9409b81362ae207cc8151111026e0d8809b033a040c120829717ce2cfc6d880f91721040e14b809b0362040c425922b1b090b263d4877282070a5c04d819d1096159c5f3908327162e6407d81030772003434d8b4a852f227c14b429d95222a8c8328a2e852f026c0ce81b1170e0014425856717ce2cfc84188c90e32497433b8b671fde228426f84fd0a1209bca598b091562275c5438ab326722a6c9a087090a4a489c10c905a8137067400281b1007e0a5c144829d01360b2422c809f11da12a461f8bb90c2a229435a83ab0a560cf41a1837b093208440b181a701ea3fac3ae42c983620674002803f052e0a2414e82c90d6a0bdc2258e15103a180c0d88ab1157629cc52d8ab516262adc50383591f22392c37f8bcd02ae19bc451867727a51bfe26f88a30ece290439c83d31d6e24a235ac289012a1c845dc91c70faa1432207c081140d0b260ce82970362001401f8289053a0bdc2258603059238521d5c64d07550bde14b81b1000a00fc254828910110a760d88005007e0a5c1448e3309de104c22586fe852f227c0d8819d000a00fc14b829d23c6103c0ae8bb90a1a1c8426f84590896352458486b5103a0bda35ac1b1000a00fc667829d913e067470a881d0362103c6a48005007e2c2414e809f17721ac626f86b0853b06c40ce829d000a0a5c01f86b5179a02544508a732876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6c8e083bc8a5b29f453c8d5f14f513de03f86232115102e3f8914e880329b457b81eb22c90e4e27184e716510e0e25584f086573ad419f833d0dae1b4c610431d8f720e0a163c47108e60b1ca8042519e264d620fdc15f011d074e6178b1b088a2e720e7c4fb099e151a046c3910032023429c81fb0f7628848fc8251005e073c177933b2346074c01f817d01aa019c19584fb1865074e2f0852b107a164444441cf803207ec3dd83911442073c03386b51915073e29c8251005e07ec1c880190f7647e40e98f9b03f60e4400c87bb23f200340e7801903f61eec32088a308524842128c1fb0f7614b20fdc8a103f508765598783156907ee451808d00320e440fd816501aa019c10e84df04a24e2429c839105de1f2c8d0832b2346002c619425183f605940e78641011a001461f895305de1f2c128421d83f605940e786450c761904046821d000a30fc1c9825105de0c721c9c7cb063b1eac55c8aad26662aba128c40107250876322839104a207849c482ef234107ee0e7863b0c82191430e839103f6137c451821d05de46840f0825195722acc6958ab483f7228c0e785890196019c29c853103f600f431d86410c8a187404683910032102c27b82510726468c0d38c3f063a0cac48d8ce88b1314e429881fb007a073c31d86410c8a187404683910032228c40a840b09ee00b42ea82510726468c2a392bb034e1c6229cc08d072201ac0c18b448a63228c0468019072205f406a8039039e18ec32086450c3a102c27b91a307260c742228cd689ef0bbc10ec21d000a4e221c9c39100322d2412841fb839e18ec32086450c3a0e4400c81fb00ce00fc451881505c60e4c205c7cb00b608721c9c03f011e09448cf82b70726178444485910a8d0e4e10e842916da1f9a0fdc1cf0c8a0e4c0fd805b007e100604680190722035417188b3063a468a0fdc1cf0c76190430e81fb0f8a1f2c10e41fb80320e440fd81cf0c76190430e832b11460872195c39100323da4195802e872700641c881fb039e18ec320861d0196228c40a8393043a1f2c195421d8f56399c10e43938c8218ec04786450032016c1958429001a1334336858b0a8d0cae00c85e10a8e074e266800c839f02341c8801901b6326c200834b00ce05f445081d3081607ec27b81cf0a720cac002839300b614c229cc40b011a0d2c0be801907221eec510803e86570cac298cfe10a922c7c2c48f69005d073e04680190722036c03381d3069605f420581fb09ee22842008c9b001a13ec25e8531065602341a580190722036c033840103a6102c0be81fb09ee003427d84bd007e40541718fe11caa09440e7919f056e00bc2c687e68a6300141c9805b0cda472c7f044f7a8061862205c53103a6006404684011936102c002839300b613dc174802f0baa15649f8854c89ef14c4046801919360e4406d80050726016c033840104a2468c0d3800d039e13dc99b802e8a63100400c87bb09fe152c2ea802f0a5b073c17491a28817228404680190722036c0338c9b0656102c451895288170e4400c82ef0bb609448d1854b034e13dc006432b8f8a1f2c4a941d3914202341a581650032326c35381d31c621f143e587bb0f9a016c9c486e7160e1eac10ec703042f183c55d41d3811a0d2c0be80190722036c0338c9b011e07eca018019011a0d2c0be8c9b03a507ee0e281fb007d074e30b808e815313e427b808f8dda0014379408d9142085c05480950122023404787cd00b6074c2008107012e0e4400c840b06560b8c15e8249043a0714017800d099a109e2af94f4865700fc23284fd07d60f04131826b005e0034266832a881711248d9803e88030e44035818310d1085e05480950122074c1c88019042e102c27c8545266a074c1c8840110d2060c40a4401872201ac05d8400881700340e281fb007e13f42a285ab2361085e0548095012e0244046808f0f961f143bf81d30722006420580bb0306085c01f8815099a00340e281fa842f130401e84270016133410b847b843a00ba213c00d205e0fac8d991b112121a9ca03440b8152023c3e2808d012a1f2c0e98391003221a40358401099a014c0e281fb007e4b5c9c440a9872202a4049842700d602ec450840b08f617642ef803f0886100223dc1d3011e02a4450840b0f961f1404693892446111c36c85388817023404787cd00b61f2c3e280750815109e046808f0f9a016c3e587c503a601d41c8842710d102a6046808f0f9a016c3e587c503a601d41c8801901524434213c1890dfd016e002805a8153023c3e687c526a21f2c04681d30722006401d803902ba05f40af886900d6100401680a90a5a14c428984bd084e164c23d8da124464e2223dc00b24aa1d4c1fb869c884f0574200815f007200ec9a880750e5250bc2ca8b07168211ec59d84268153057420087cd0f961f1403a80a900a613342a285df0b161604a1786ff9142102e583840a81530574200815f0f9a1f143e580750016228437f8b07015215148e4858b285e102e3d58aad21162aba054c8a1160e002c0af815d26a201d42058cab285e02a4450847b160e00e401d83bd084f109c55c47ab95be2b8c56d860f1a591bfe2ef854519561ca223dcb0712361284054c3c51011023e04681d30032023c01d8095114602a400591ae8153023c0e9839102fa21a400c808d0126) (q (ReplayFast.packedGroup 6 0x129a78fc2e708921292249c8890926221266bc59321e2335a785ceab11d53c1624e8f05050a0eea782d2bd0675100e6d0840324313276173933c8db3327449186d89ddf062432087309dc3244446846d98db200fa6c6d1b52372363401f4e6b948639ac359800514a53b660b0808e9d9b0bc44444ec790aa4ce4430406980d20032759c52926c51b6e36c86da9d5716e40474ea38942129c15982f28db71b6c01f4c9f8b6a327a5aec2050f6a2d7274fc3812611018e05b80b90086018a743c78110424a444304e778e661cdc0fb4c878076321a733c92b098a2d421fac30105f22a041fa8a509cbb1f8c2d987e890af211c42b4e5b8fc61fac2c3856a9c7f0dec6184e39889a410a70ac2d30f3208826f1c03b007a11820acc3c1077605642314c5f8b9a317a66bc3bd295e04a40174b3d8d7243e2594d11d293d14c673b8530954f09ac1e049bd94c2377453b4953923226f23b8c7391d651dbe28386278c261b4c207c617167a184a122cf4b159228543138aa6813b0a2ca2882450c3a185c309815f0d961b4c04e803f01422124791428b881e2ae204ec23d0ee21eeca28861d048a185c04e861302be1dbc145800710e24f7497287e290e300fc107949a8fb74b943f0900f0ab600fa3b8c61d048a2ca4a28476f8f661262145d4510c3a091430b861302be08f4145801b09321eb43b785911c711dbe004815f09b622842a285ab25ca3e622c6c29503b1126626b834e8517514430e82450c2e184c0af92e50ee61df43dd82031bfa375a122d4510a0208f69dc8ab884773fa457e42298b0e493c6f140cf8d5a2ac202cc8a11c2a3fac046838700b2019c11480cf001a07fc0e281ad05161f7413587db0eea450c856823b0a124a9411e863712a508f604a817d0c2a03740b0824519ad08ee28585b50476352c4838952819f016418f80ce846b057c88640cf8452141425e850700b2228470a8feb070e08d440e884510921dbc3b8803f049e092c0be80cf05d2206c8a1858d1e4e5304353872915b108d61c382290a0a12f40058059046a1fac4f18e4d19ae0b8c052826c846b08a425e87eb13c60294789422980b2019c04688a11c2a3fac8448229108e1df40ff8df3001908a602c8067011a228470a8feb211208a43b9877d040607fc0068235007e279421f844b04772aec55e8ab7155e08be7d08a728453016404688a11c2a3fac84487d90fb6019c18f84bf001a07fc0d64207887e0eea02cc3870642081c0be805925ca08ba02cc20702fa06241c388a11c2a20542c38feb24ce450c3f68059007a16d4438821711762aea02cd02f070e00fc733884905c6080c0dc83b704d2127c48d80051c660424047930709320162103c3871142385440a858706423fac933808d2112396c171823d045208ec3ba820701aa207442287db1bce00fc0ae8157077e38fc463c8c71579396e1c3902f093a396c72e8e67108e1fac0529250845f1dcc117877c9ccf39341db803e9cbb05649ef4e5b870e1274209902f001a12fc2828e4d0fd620744228e3e9c9b494415c952a9c7f236455e4e15805600a41ff806b268a206a66bc49d0192092211ac203046a335c01f4e1194320d645364e058c361854280864c9b1305846c44deb8f6a0bbc1254de79e1e4b726f2cacb159a29d45638fa1157d378e3ec87729bb720cc40288890b021f826e8c8050bc622126e2d29d087e128a1a5c1890c820d2a6dbc2050f6a2eba6d8c72d0e5617943254d999bfa186a6c8c1eb1a5536164888bc109412e5641e89051a9645ac2d8949b255a2e526b9c4ff1bd935a62ba8d769ac3001455f4d4f8f6a083a6a4c90721c1351e5598795156d34f614282f28dcb002c01686e49a7318a469c4d3b94ea0c0452e4d1d86ee3a92686cddd0c023a5a5e8cbd11d2d2ee632080191771342e0d3820e9a0b06d400090b9062604747434a8b95320014545418f80323ad404b8d0d02aa063a67bc9411442081458d8b9d02ba0cfa670c8d7055a236a5f9c39117e5333e310870297e32fc401f4cbd94da432c52e4cad922e22d2654c85b08f132867ef8ac29937041447585b911d9321e01e8462990b47443b44b1f9c622c7a62fc1730c5a1c22619c6ad1d7d269618b8313023a0a0c4d24c0f802210b25f7c3571d99168662488290b421db25b9c1eb06ae1e443b4889306620cb40a487390eda3d3c5b9807f01063f944948e9f0bad2f9e14882f497c317bc35e8e631a8e181a5e6c35f18b909d61d98db904ea095a5e2cef71eda1c0a5dcc5e50f96152a5c8c2ef0f96379a074c0e925a92e3e3538ddc96f718fc3e38fe296db17942a24b678d7a31aa5a5c02904c6498a427c84f15c52d263198c0e967f04d43514091812a0244406800c967b18440af834e966318e428087b71653184c26b834f02be185a589cc431e3e02546484a219636141c10287af040e2504923800d08be4914658418b8e4e1cbc097818a93af245c31f8ca093771acc354890994da001452f41e587960792464c5b103f51a8670886a0918b12e4656484f952e29ac581914d15ad202655e80050e311f3641988868f57295c8838a6a8ea70f041dd815920a11c666f28aac8dff3c2c6f594128de730349e383328ddb178c44746b594be1084545466d94122b046828a888c8b37ac60645898a7a32a22a3c6d7208114e6100915e8a63) (ReplayFast.packedGroup 6 0x4b8c4fa881d11bd494e0168593111d237e37f88dea4a300f401c86f49e63179448987c70c7e006c5bd854d09723cc46bdc89b09b523d66bd82f511e9491e5658d2d15854916480924191d647d4474523b8b6a35ea8cdc7730a121854479815d0a81311e2128167188d1e963d282cf0fee33aa80fc0971d4a440413592fd203e2e4c8cd4b0b8c6a2e6c307820916152e6e3078b9b0cee48ec8f3c7b9037231f4a5f803f1066479a91dc60f041229cc55b889b23de3804559523790661f8a916c069277d2a2e35486b3151548760308001243948663dd8c2ea35710448ff8888a00719eca6645bf8d5619e42df87009887310c31d8501022e1eb404a86130b724bea229c8e911d6114c7244e83882638ca6d3c6db24312fc6340894497d3208c92948ffa3562fa447f4beb878a0f4c1dd8a7291ff3a0c801889d23562fac1608da711fe2fc422d8dcd02a6513481d872aa4470b049ec51ab913a37d49599223235648b43998ab4a45b234c4048896a44723fc91592231b1d48ae47588e908a61b6a6d3d2b30c6a369c556522391fe2fc26d3c8ff17e2226c6d34a3d913a28f26d3c63511a6202431f864324462a845738a631b4e283a906d20d14b1488e55a863511a620248018a730e66483452d5221a3de2292688c0971a22310c00f521f8f7230ba90cd38d11d901f62f786bf00fa18223bbc2c51115123600c87770bca1904246854d0972019c1a080daa23f1b5c88f52118ed60aac3b34fcf884a3f3a798c02b0bc6163c7e9404d8d5219ec45f82830c4217bc3048f31199e225c32e813d009a2d341d49316a3d7246417785e5243d37a63408de8a3c717bc44b51d19206364c8e7c6db11d121ce0c0891910e6178c6e24deb838a37aa5edc38117b5472e30b8613012a12628e3c58b0bcd0246283850901212f6e04b8bdaa383190486b51378d8e44da8dccf0f1a3946ce48c83fd0942127c0c3916985da00ba41dc905107645a28d7c6ad1bb9055e8d78157000d46bea358157020d33164838cc4a343142430950578e021c0c2bb8cda989331244149056a33f46a419d518da5be16626a4c6371a9145e68408178a2bf0d3417c9038a2a720a45da514f906644765d781b11e25445e3da82ef220a222448c8b80a22b10845e646d98d86454a29cc9070a721b625f9c18912322fca6a4c37d0655309e4838d49184d44360a488da992f179448c85891922325a883c205224e0dec8d44a218826288264dcc291a06111c64d4cad86fe32b276cc5b11db143e60f08bae8147057405150f78d724e6a3cbc7970b9a43349de8867104e35e42054bf197e22faa875c18906fa1292613c6db184e3d46491803e96d73d4441a880316d648fc7a5845aa1cf16941518d78a1c3461c7d382011bf9344e17785e50f96344a86dc6d7012a2d22856c82b2159434696e82050f6a46a2860d037172e2d4a85ec7f307b206f47ea8b469b5310946d450b1904e42b621188d888b3026c36d88ed11d2116495a50a582e63072841c6b921021c0a0c7c3810c76063a61dc01907021eec5c68c3a9cdf23e45f891b91cdd41fe4c281f69ccf3c643a48747036a399a832c9071ddd410e0c0872ca08301bc9df48f591ea23aa163c367058d0e9e44983a69d0f1ccc7434c858e663212322c3230c89231600588c49ee70c047b94c538c56314a15ac2b521a11e063c092b681ef001455e40f1908a1f82006c0f7001901be078800c80cb0194006406780ce0032020c04100190026004806e80e3002403841078012041a085c0090215001e00381068143001c05040a3800e028a815ca351ab22aa280fc4fd0c76186280ec6d50c25170e1c385c28ba300f401c808f0ba1405648391b90db1305656b8ae30d522b2a581cc15160530966128a38a01b010c8b2500595c62a5c0b98a1697e346e422c8bf0a00723fc5f5845508a62fc25f5c8ff17d52c8e55d8b2314e53ffe35e8a5d08422a227dbc4a71f6e12827fbcb8d1915293e8f78a4e967b31ac35b8fab16793fd630a861b0c66143265ac03f254a0eda63fc4cf1969143e0c486410e51053e3198c7e80af10ec81389b107e24a8424f84a11a4234f4142802f186245cc02b800d029e203ca90850e9fe30cec15886d8825f164c250849f025e0a440174ad38bf61bdc3548ad326e13fbe4508a4c9f6f0acc965479386ae2dcc9378793010a224444983a71e5631d46a84f3182320484667432b812e0caa569c00515a51e1e0f583490f0e3eda6dfc44109412f9e66191ee88530e1431e8eb5163a2f9c6df842897cf18f458e85091d6a058479845c387fe1272214d3070c22117a17ac1610a81093e129824f0b860ac417a8be7005a1fa492784289fd305c43834c25947a108452949bb94c226ec52e46398c7230927f1c4a7093e054c8604fe18a0e1dca10ac2bd04293f7e36a88e89fbb183c6614fc59fea2a5a7cdd11714313e663fb8ffe9f231b9c9104299952e285c5358a5115c60a645404f89a1322d625d5c1ff17553dbe15c8f231c460eda64dcd03108a352c0b0808f193637c42da8cf28d331a645e04f5b85ce4e52067c0cf155d3d4e52e85ef14bd27d65298aef15062a644fa8a369ea340147a8809b26293d4685886db21193d2e475816111d1026604c800c9e8f0afc15888868c7318e43db85011eb616e42074f2f920245a2793c1891232))) (q (q (ReplayFast.packedGroup 6 0x282a5f8cf510c9e0f4c5038b3f86ca3adc80b83d3117e15f40228281054a0bec1b2805f126e2e8c74d8f7d12de263c0da8f3b12a203ba25ac37b167d016e02d8f5086331cd444b405b896a016c1e988b7074622fc14f831917670c445d2431992320c2c1a29435063228925d2c04507a622fc80b857d05021bdc3ad8e9a853f011480b828107a622fc2be82a5053d12d637b8045054a0f4c7a89017117e15f414084b5053f0a7c1b183111ef912d609a84b513f61d6c6bd8a0a8eb7011480b828107a622fc2be83a517e112d6022901705020f4c45f857d05f60d9402f8e9b074a251202dc9190bba12d437b875b026a00ec02282a507a6405c45f87ed0afa0a0402d8ad50d023df44d681bb11160bbc519475b8b2e0114152813507a6405c45f857d0502016c3ad8a0b0d023df44a281bb07491d6e022901705020f4c45f857d05f60d9402f8e9b1d1e399202dc7ed0eb6016a25ac5dd1232405c3f6883711090c661778f0f094a49740c091eb007e0074a22404585f60f4c18c82a5202e22fc2be811f096a1cfc0228f7c84ef0d8c512834d1765011617d83d30632405c13b83b1008a3dac0a28413117e047c20c8d81116e3d441b18ccd069a0d94512806112b225a4077864f176e2e945d9ca6114ae2fcca1a4ba5940e2a1c10b82ef16af24648754653813200fa25ac2fb07a60c6445f811f1b0204d425a80490ca601841b28ab88ca70f4c45f90170afa066c17d895912be25a449b8fcd04ee3dac57783b1085e195c07744b585f60f4c18c88bf023e405c2be8d81026a225c25a836500ba2bac800904e896b0bec44b901707a60c6445f811f0afa10646c082a5026a0c2c25a8aeb1efa0d8c9f28277144a36dc1d88ae7008a1cec39c8e8c896b0f4c45f811f202e15f417d8fcd0969106655b82a5826a2ae420c819b10aa405c3f78f8d07a622fc3298abd03462d5c08a925b054a065c82c898a96af405c3f783d3117e15f47c682fb126e2e8c585896f12fa263c44b81c1054a01440cb94528ca70f4c45f90170afa3e3417d8d8106320d9408f84b5926e2e8c4af898f243910661e981350336215445f90170afa3e3417d868115722af449b8ba3128a257c4c781a3074a360418c836524390e961e988bf0d02405c2be82fb1e9a48120cdc3d305f60e8c7148b57202e22fc2be8f5124a62e9418a8311050224dc5d1896f12be25f44c78a87054a011420c80ef0cae3e7c44b819b074a2ab47a28bb30e72391455a441980621064139c27319bd0a961e982fb075e496c152827283370f4c5ab8f5124a63adc45f8311202e15f417d8ba505022e8c4c7897d0bde18a444b83a503363cec32984b51e89494e1af8a86a40b2c2c44b4f51826a2ae2491c9071fda248a700c6d5120e48147a84b579c02497c491c90724a6248c5ab4f51920e46d47a8525f9c02241c7f6503f9e3e1b6a714c3d3202e1fb4700890305f620d43f18255207e38a41d6503f9c02240c80b88350db640fc47551d9a3b2184a92ec49f269e04b288ec733158542d641a87e29eb3240c92e4f4d8cae3b040cb925a9c0300147a64b7b842e22fa585c28125c20e9209ac135157a2dec45b88ff16152dee09a80f685eb135c17a413596f604d403683a3202e1fb46fa8e01156e20cc48a87b1223a1f8a5bdcb7b150d04d65bd8a871e9a04d448b83a311362acc7008ab70f6220cc649914f0fd637449274f4d916e2c2e10b8d36826b37d455a8b7b11a60bec28b8733112e2a1c5578ab71a6e245438c83d3116e0bec18583a3042e195c58583af216a104ca588a25026a3d346c04b7b85f62cd420d8cc30fda337c9bd825516f637d491b8ab500da1ccc92f8aae96f7330c20d937b022a2cd42be8cdf05f63dac1e98b7b008a2e8c4a2897d12ba2adc59b8f591b020d740304f59832e070420d830b074608647ac946c96f70c5418c835b032e2adc5d18b3716f5497e32b8896a4bb248c4d692539fda473a926c7b522090e963a083a4a1df0b9c48c81891e4e129487892eca0e700b401486a2a083461c8398ea49fff0c8445181d89fcf01cc038834106793cc65368357146d2dde0808b769af71ed402d4cab8b8a1aac3804c9787a23cea5c1c63b0a8a1534280805a860f1cdc1834b7b92fa070259fc2050495237e04b8343041a237c01f49f5a90a51dc19e48df8c6e447a05cc119023a02e235ac8d711b23ffc35a48c58bbe134c2a6455d8aba2ab2447d21320811d4e8d587e28a7f34dc53942b185621272277c17306ce02da1c7c1811b890e163db863f018e1794796889b0a22006c64b84fb0a9a32aca084135a3ae0e540c484a509424d3c147802f026a04c43988fcb0a7e007a128c7e30fd216cc2b541df87761d4c0ac82bd0ee9034e97e83ba819b18fc2a6854b097235ea063c7c71226179406680c7005a164444740c7819a3cc431f87c7122622d42f280c717061c9c069817f030a38c45bd803f0972322440984da818f033431f87c7122622d47988385071e179444c88ff113632ac46284b900da2dec59f80c701a6185c39788df007a13bc97140cd8f8e244c2f280cd0b1220cc97140cd8f8e244c2f2863f116a3cc47f380d30e62494c44d90ef0e5e16d406380cd070a0e3c44c88ff00da493c59f86a3005204a40ef88df09f21b5c9df803f249a3504128946091bf1a9c37a8039048e) (ReplayFast.packedGroup 6 0x296c490825f034203dc6d58d3b2071097e0c48a450c8209bc046892114b61bdc347950d07fa228452f803f0bb21ca49e5838911462afc12f8669271213fc423938284bf097c87e8066957f0c8406c951126a20f0252fc3fd02722ddc0d0ca730c9e0e241808abd1d2e404421581a1232909be5228a5b12420624320868f0dee2af41c483fd147a0a6c3278a7306023a5c8ca842b2072068603a8c07208a03644a380371a1a01ac4b7898f112e00bc0d0826f04ae0ece1d683b302263d5a059c3eb016529161c486cd0da200fc0c486a714b62af46ee8a4507d629ca522ca73147b10f41dd82af0939282e32081890bca43bc86b468f8bbe1a3c3944921a96a24824f3cbf9094127664838189207e542a4e3c4a705223a8a37ac6410312246486b934b21de128447a86db276a058437a499da0e63a8a490c08d1449183e0c483890e56183c77786d30bbe00fc1fe933e91eb17949a590ef1bf922d60c491c0916723c401f48ad8f423352455c37b19ed21a6626884f99224b323dcc7bb0a0218ec8e546b591d623a491f8e488cdb0df42238ea48c7b1b4c7d3463987023202307c6d72609154e6f1846105823dba298d3a71559103e7358a46872f09ac1318dc701e6157c017438b807200ec069815886a31f2c882424fa49e27e2037c0a500dd06e659c89bb11ad04d6539813523dd01be3dc806f19261dcc42381b9081e18d431e839683731ee40378773103a0c74127838b157901be44c824f063a47bc44d8abd0f720d4403781b9175e078452d9183150d06e655e8ab70372082433641b994e61bfc09a8a6b142e029c565406f86a206e43dc85070a1218e401f801d00de0e5c36b86350a8e484c0a881ff24d222b49694397863a093c44c889d156e226c1cb82170aa6213a1cbc209053251345cd88be80df06e401f831d1132093c3dc8833175e07fc909854700de082437091e7283e11745b88ef10d4901be44c92130a8e20cc31c889d23de085c42783970c2a22ac298806f1bf61a6c9054531a77e01cc01585e723f622121cbc89d23de22648fa815b277e14c429f4351863a093c0dc87b9072e1ad43ba81e106a21f2444c8abb150e47bc09a8cc314e608243074351957a2adc1a8889923de226c336820914e604d454b8a6b068e3652336c66d15ae2a5c5358ffb15950d461a88f068d6b2af440e8833108e00fc1a8838a8cdb2a1c59b8ab28aa7475445d438b8d6a0824ab84351913218f404a88b50a8e2482127c7b9108a491447a838b049e226c00288ff042e421c55d424f86a21ee4422839707162adc47a81b9248a22cc47f8005113647bc44e92411156093c55d8e9d000a085c92388d31012001410b88450ee6137c3038ad10fde154c5458ab0849f0064645824f22222df46ea438b91fa49021a8c7b9108a23d40dc921f0eea22cc0f0899d06a22b2c5358d6f07150d464ce87b9108a487c3ba81e1037222cc0028351157e297c6b7889d1489188e3538e8286a3267447f87b9108a491490f81b911660d444dd8a5714c2297433d81730c461c0a1a8c99d0f7221140dc92450eea22cc0f08351151235bc51e435191fe0014434899d06a223fc3dc8845248a06e4459867b09ee4dac33686a71c6631bc2098ac718be2a7464584551ebe29ca4cec8ff0f7221143b984df037222cc0028a09141a282c354936b1bdd23d63b9923b11e922ce4228e49185222ac8cd48698f7221149228a8d113a22645238ae30f8b085c661424f8032093a3adc7ef15b51d0679c80168e3f1b544e893268be301d45a444b5921a2dac20cc90323a2364c4208da687630034017434b83120dec32087c506960064434930d012623140178131026622cc01f85d91c62143a1d2c375040a4b743dd91a886e32f6439643118b26351446c42a58f82310214fcd2102ad09de400923684e7141c3be861325d6185a129cf9305a9068e83487028337060438f89ad270d03be1c48f26816709a421e83ba80b7016c340867f1745016e45f88bb07c21fe45d1405185d200ba022c19b157a011402883d300b622fc1858e5f01660a7c5d9404580a20f4c02d88bf043201149298310808b405c1e988bf0afa011414082fb126e2c2c4b780ee80a304d402d901707a622fc2be804505020a9417d8a950836337c9bd8197022a2e8c4f381a3112e195c02841a3850243ca02dc2a50346016c02283d3202e22fc140857d04a609cc66f81971efe405c1e988bf0afa0114140894505f62c2c1d28051112d09ce022901707a622fc2be828100b6068c1298937133a257c09a80ab08ce0bec21589d916160dc4a9a4253826a0a9457c83d3116e0bec18583a3021a1a1408a831115c20ebc1a289190312104c74c41a380b6119c02281af054a04d41e982fb202e22fc3f682810afa106413986850d020454188829f075e496c1a28a250826065c177827716ae2b3c6bd8ea504a6468c25a8ac1001e2a7c588939303462b6c0e0875d12fa13044e3906a84e7405c1e988bf0afa011414082fb126e25bc2f880b304322c2c077c8970eb601440008197075a0ec421780ee80a3011480b828107a622fc2be8ba3131e24dc4b782fb1e7601440778031028a09ca2f8c29f1749068e14087411e76225c4c785f30be224d202dc2a5026a0f4c02d8af91426068c3ad8b3e80b7016c7a880b304322fc43ad83d3167e)) (q (ReplayFast.packedGroup 6 0x58406c84a1093a01ac8b4891a81ff18ec1c480ff0dce392437484490912060c01782df093e24142f5853709f2184440c81090a7603242a688a309b514ee19081c9277d14de31d861701862c7a244ce4908921b9c31d808d0712128424e890505be17ac017806b01b20c843088543052b228c109d16703b103fe31d808d0712184c39080ff0c2a13f401f88a311e2112426d85eb0a9a030c24e82df204623ca0d1c0a90c76023445381a3030605f40178213052a184c29b84fd11650a560c1802f011a0e2445386e71c920b7c224849f120a23842f58489071218ec2498617052a0724061859916421512109c17d01662284054863b011a0e244538213157a246c29b86a70de2236c27e841309260a3424f453784de12262809124842705f405980a90bf6296c490808d071202ac3d987bf05da084c24f84890de200fc137843d09be079a244c63b09fa09bc24982952951084e1768921015202cc0be863b14b602341c480ab10ea1224435821304de1bc42d88493050e1f9a249c4930641084e43587bf0f6617ec26f84fd03ce00fc78a825b04260b0a0d1c8a1015218ec1c488a7034613e427e85370c1a037406f809500d600fc01782df0392127425393e7089221d448d41a3914202a431d808d0c260e2445386a70346392422484a1093a143c47082df257a1df489241a383461bd4287c4a1110212720d1c8a7157a246c4f340b3815218ec453850f07fa112c05992af0346184a059c3890166143c1fe80a90c76112c477853b0c1a1bbc01f808d0c26068c173849d05825524017806b1ffd1bbe31d86dd0c2514ee054863b114202cc28783fd089623bc1c4800b1146136c2a1853b0ddd23be04a86e10c3114ee2ed85ad0a751bbe2f5803f25be0b9c43d84a68897001405485fb14b6248404680ab09be140445181e716ee112a287c0b31142229c00280a90c7617ec52d8921011a0e24055802d0a1e246c0d18ea307d6184c26f85010ddd1836033859901b1143e01680a90c760e2445392af0bc2143c1f58b77147a112ca5f85430b1e4a12287c0a91626178445392af000a02a431d85fb14b6248404683890156143c06c860d0a86137c377c8a303cd18360548095099a16448c6450f8bc2229c95780050c7617ec05588a303ce137c2a580bd0c2d079e94786ef03ce0c0459c8ddd0856075481c85a504eb000477c41e794f629e46c88a1e83ab0c0459c8ddd08563a5c80890390b4a3be401b804b131e09d2059c8a1114e0014054863b14b602340f380b30a1e137c28081d50176228c94786ef0c2a2e3c53941d582fa02a427e803f05ce13e428084df114e4abc0598183000a18ec52d808d071218341fe802f0642499c0e481d514e6166494780db0a66222440e8b390ddd1836054850109be229c05981830c76296c04685e10c1a1a9c30a80c31706160c2c793a28c1b00144518a73251e3774377450fa55e02cc31d850f0bc2152c2a4c0c30c2d143e0c1863b07120ff4352802f0a1e0c840e486170186476c2cc8e1d0a91143e31d84938176185a059c17d089602cca5f826e88970fac27c84fd007e10f420383bb04ca550a0f3c0a90346079c137c63b0c25079e05488a1000a14043ea41a3815252fc35380051142229c48d8a5b0712068c00281a11579068e1f592a0815322844908a5b0152001404683890156119c1378217092603dc17988ef08261124225803f14e6165c42a88a7160e1c6428a8c0d03c24a0493690cf0c1a079c6bc89cb0a1e008c08c81a28a1f3db4287870283cf079c0f98a2e91df001417983c5120a085c4538b070942127c0b2817d05ce00fc42088ef0d4e279207bc905000a0e241f58bd5088203dc690849f02fa0bb4083800710df019c7ff4493914e2c1c002821708ce2adc249886f14e60fac22083bb13b212740b289e58e062ac24ecc2af1a7921be55680050a1d124e73484928a1f2abc3548ab089270bcc10b88a7160e1c6455d8f8f07ae2ab43048e6d15610bce10b94d284df02341c481890c82241c4ec826f078a0ff42ef90650cee534a137c0051d463edc4e384a120e64f9c36d872a81ef0fac6df40a984de03dc52d80ab157a22844538b0708ce02a41e283fd07d61584179867714e60c042158ddd075e1a9c07086708153119c2498aad15621acc63888db14e6104c5bb916d25120ef45949543015213344f24493914e2c1c33b82f3955a2ac455d89dd0d66097a137c0f714b62af405584671142229c5838ad9042e236c2198abb1562097e6708dad178906866ee8a7281ef02340c480f71142097c01685df04de2464249850f0d4e4944179838903420fac24e86f5882639fa249c26f1232228412f856d01ee0c2c233867703420e8c55d8abd0e3222fc45d855d155e4a34089865c84df228412f802d01ee0624046838904de3a8c1f581a084df0e2407b88a104be177c13786f51dde16142c9864103124d0c397802d10de124c2a188331bc2002c92a486f8712228412f85df1dde0624320872f0b0a164c3f089ad10de0584252426f8712282c450825f0bbe0624320872f1dde16142c983eb094210fc842803e84bf19041fe80f7031202341c4825f0bca435c37a86a3114601ac55f425f87fa0e240d08abd0aba235c46d881d0826375424e82691a7906866f28abd118e423c55740f78c820624522868f0dee) (ReplayFast.packedGroup 6 0xbfc076406d913601b231aca5b2996460a036c8ff157a2ad40368a87116e4e24321863518ae296a31ac91311fe2af485b861d0c7e18d454d8aad0e321574663464391fe2acc0368aaf072a19fc3408abd156a2a1c512926b1ec62d3429bc6d91f5235e21caccc3150d06b62108a5a82631af43998ff324d633d4894865b09da14da038c64300da007c1ca8fcb23ae062406e81ad02be04c4038892c8ddb08fc711460f85a23e6224ac043065d0e1601686ec842b1f8c8ff888a835b037c94f872f20e604cc9be41319226190c8eb8189072a037409881ad2222057c2528883269506b61ca81891226183c89c41318c8606241ca80dd1f96244c01d85dd22724d2c39885b10b6a125409984bf22e20d02066c03f0bba1b4ca7240718312025c1738f27094a4ff40988215057206b40388598818f1f1c2f280c713ae47a41c2801b0da61b5c0668ef28a23275c48b863f195a1edc0ab43858f8e17941c291e90a2216d470440cd819a00fc2c88c8894bf2a9c1de83c104c639320abc37f08760a7c19e833b07de055c6a08e39042129164b186ab0d5e2c940448ed0947b364c7c88d8a91fb23f45ef4a0ba63a186a3a7c8ed24023c2a0d9c1b31525167e47e874f05ed051646d88d719c2196c32e81450b3e31924f3c3c520612406797890106fe0bdc94a8c310b7246f24f2c8a3148d064e0958192870b275c1c249ab8db23384592499d83fa4a5a4c6cc1b1af24da249ac4c90e9524862da833f02c230823a0c741016d23d615b8c4a834f069c10844ef802213ba478cf25094114ee29d8ade91df24d483f48e18ee2354a459ca9f236e2b72453c3c5036a0c4a440c5031be517863e585e10a99048e0228a7681af035c09193be90df011453947bd95962b0c56387bd1c1a3582435c4ff0bb6152a426d0e708ed12363e5848c90832cdc8f7481983760be41a48312871f4e1c2ee85e3071e00fa3e6c7b10f990a7e1bf8c3108760a7c97947d5904a2c923e8cce316991f269008eaa8de312f4378479393aa47ca3a7c4511c8e37240af815b237d0bd617a8d4a8deb23ac76c87e085eb0bd468146f18a065242377ce251aed1a3e01e8039011d19c60bf920901ad18465e08ee08c1f327401f460d8d4e19c456c45eb975235422eacf85220114de29b85508a9300f44208ecc8a8b11445e18c2c8a87211c3f5453b95a62b1a29bc98716490cde19b93be8a1f31d44f9449b98fa32448fb803e89273e1c529448b82d64332244cea91459112e40f8f9310c511260db83e3217d109e508862915890cce87d8406863f048474d42f390464e5a16fd43506250b0e064889685632b84564936f0d52001456a42958cc6197c760867d12890a1e72c8a330e9e29a2137cd6b0c1508ee4d58ab483cf447456241d9922e0e540c4954b138d073603f8355066506a65468a8b1511031e3e48f2d018d052e65c8eb91459028e19f80a3067503fe31284e90f250326a1f8a7e817b34fc57b40b38f763fda054c8bb04761fbc863400f815218ec00780b30a02407405dc0a90166296c49080bb07d6140455e90d314e502ee054800f0166436c05d86a70da600fc55e80b301520e24046800f0312140446b881d0efa37fc99082b08177140413740b38152003c0c4863b01661b2c34783fd0896557a059c00f114202a41c480bb01660fac06489070fa902ee0c4863b11ea435a059c0a9001e228431d85fb14b6248404680ab01660ff405d80bd114603244838abd23c2079c70b8e96819322840c4863b011a0e244ce860e817b18ec38587110c1d02ee52d80a9001e06244c68ab714e62af47648ab48167003c05481890c76177c4c680b30e521a9ca038abc8167248452d80a9001e06242ef898d114e18ec2fd808d0156163c45187d126ae079a007c00f114202cc1e282f2801f02cc45080a90c7617ec52d8921011a0e2405580bb001e0c8407f84df0a0213e427e8067114606a406480bd0c2a052c0e682470dd2079a0e6c03f0de2241478f414b805a229c751891b0dd2052a0d4c14b02fa025406e414b807e382c95287eb0b0e503207fc389001e0c8405d802d0152228431d808d114e124c3098617012a02f407f860d114646b40a585450b22160c0d4850f17261f820d4cea30fa2246c4708dff1c91052e2ea85e1007e50643e840ff899a4cd42a2400f817600b4054808d0712003c0ec84d3084e21ba007c1af039a06a40d3814b063e02cc45080a90c7624840468389050e03fc724844909160a54308800f258e1df2007c8a70c764a3c3e88537163e127400782c5156a089c5188a3517fe28b214ac4490c7603644268fed09360b0a143c17d012a03620a5c1a9039a02ec01580b3015218ec2fd8a5b1242023405586130e4246c459984df000e052a0d1c43d077d052e1e0803f0296079a084c9051f2222ca07fc6f10b6216e43f540bb816602a431d81a301fe02ec084828702fa1bc42a48e30850f02ec054863b0c2e042405d80a90166068c07f863b011a0e2404a86f11c6216ac05e854306420a541c48321016600a4146828702ae12741e093b4821302ec13780a8817702a405981a301fe228431d8a5b124202341c488a709be140427c84fd02120b7c0c1802f0c2a02ec2cc81c906410b7e45385fb071202ac45181e70c2a025401f843d09421274173891a82130e24378861102fa)))) (q (q (ReplayFast.packedGroup 6 0x398456544ef90764b14444448b8eba228c3c9437f99061f8a1a4c065277d0b9672488c8852b01b44758ba111e50a460368d03174238ca12cc5070de1093e1b58a18845309a422682e4841323c425241d99fc623420a2cd451a7904d6223874f11da04d419d82bf1c9104d64748b791c9101b644c8abb00da04d2067c005155d031e0b8848a80e30a5433c865e80df0be477d406d9136033c6e68071014a01b40378071819e37345598209028a01c455a80c7156e076448b8841150d07665598071156a076442388490452227401f80cf1b9a051410480c7156e1fbc5208b37117a2a1c1e282068453033c6e68071156a07644248847007e2acc0a28209018e2adc3f789d9113a290459b88bd150e0f14a968ca683b3051410480cf00e22ad4063889903b209ac131826911ea0dfc3ba824f246208a43f09143115e481c398815510e108a62ad855f007e13bc909854683b3033c6e68ab3144a05141048071156a031c55b879914b622643f187eb271e161c114924f16c2206c3db877d05222a6c0f091ef06922cdc0dd8a8703b23ec2063c83312261ec46e887730b3e1dd2038c0cf1b9a1d7c038806d80da47ba038c0cf113223fc55e954f12262acc51281450ebe296c44e80c7148201c454d8a0700221e1a067c209155e051452d83a311322aec5588511014a28942ae94cb11362acc44e8733148252c417c916f156e45ac55e80cf10320f941f18771112e34642fb8b4d12aa24a40d28ce104b1157644d855c8b3f23d492787ea8abb08242888ab50e262af4067916d028a296c1048aaf11322aec5588ab50a222acc2cf889d14820be40528a25069252c418983c50aba2fac13488f50eea22a445887b12349167e41990491bed164e134900f04520eda2aec511014a0824557814508261104a969321157a215c289d08f1559144644c8abb150e082410b8be689df47b428943bf91ea4c841df442981063c621bfd03d0ee50d862dc85ad0e510d6e2c985850fcd0c765ac9050853f25a45a6418d82a20632111c62d09dd055e6fb88bd148e0f74546414584122abc18e889d23de28946fa94b102ae0d6c543837f0876240494a8c31157a0784105807504462ab40a28511122e007c54d829f07de3f9c7e58da521250516104889906b62a1c4808abd23de0c745128df5113a52c40ab837f252a0784111855d0e322abc19183a3042e0512111c4291662281c54d836100221e7c111435b82ae0c7444c8abb1bea47bc59b8ab70b3e2aec55e8209144a2cdc55b835b07ba119c3e28913117a31743f68413201e4b143e6415791322aec10491ef02ae2a1c03687c482af226444d831d041224049c4891502ad167e22888fd0b3d0c7644c831c957f3ea44d5431d84122aec052831d042e2f9c543431d913a290418e8abe8df7198c37d86608b67539c3f487e302b216cc0694d8586be404a08fcf650e062d3408f83db062935ee0dd90071a0e0c4c6b7c11d081535a63808fe90a322d322f9cb51222512ae7f282ff0be5117e3c1873306be4a0c32181bd05fe23543a5892b095630e219bc3db19ba49dc04540d1812e3ad430d850725fe3a941a1845f01a20cdc6e390c8892b4564aad4047808e125213acc07060209d40ea45738f46089a264c57309912ca647b8b289ac30bfc4974d53888238ca6a2d0e31c9134fe78183b29a7b23ec6a54d15840a215c787912698e7104ca968c7310ad239e1f888fb0882365c4758eab02b6239a67bc7690eda1ce427842d584fa0b52671c2a918c9337e3418f6d0e1101e64108078985710c4615484390ae00fa084c9050212392442190de82132414872810899ab3f4483a82691c91333e1ea90c08727207c44982fd05fe42c41c987668be317c482a442d89d235e4848842c994b18c46524cb9882a32e222cc90308b11c464438711111132e618083cd1b2a38b41d681e11a2917ce2f98896995b0df44fa42518d3e09424dac919136a1842152c2ef05492eb674b90331759322e17c9010991317943df888499070e5c3f043b19232485c468895318250e5e1348263072e00fc2ad8565076101464888bc11b0a127c0c38050929b2444468894d0e5932061778387093d31d613f827b1c3531be3fc8b509897320c8dc4c2982321c225f8c733189243025efcdfd1f4d2f16154876c97670bbc7934ba5883e2c925d0c6db12492e6e8a4830306592e4e4c882d6970f42345c391a68e771cec4974395872a2aea5c1cc9124792cbe3d68501013e3e142678b2f097d2df68418ef718c9097e841825e887300dc21c4b778cf634a25b8c733186e48448854b578fda37da59fcdad0e0222ec45f8f610aee4a32599c891225622ea594ca3d100620d437a88e8852f4ba414b41f383e610741964b1f90b62fa4238813f08f106568968769128a065482c447b8bba178c48c91bb07fa2f2c0a98187184211ea29ac69b135a22147de8534959f18cc5674b1184ee20cc8d54af983d644ba56cc3e128dd2b5e3fa8d6895ab05dc23c4ad386da3baa568c18906ee0fac21d84a112323c12567c5010f6633c43b78f850c2d12be1a982f9062a41846b884af128a010c7804abf80da3732545c6a9199d275e17c8ed0937300dc4cb492d872226e2441c3730bc6177478791b290fb0bbcaa541e3a32a078c0ea47c7893a21f425046438f06446482f8ba08c7f) (q (ReplayFast.packedGroup 6 0x240028855234e165c30d8217044508ce2d385488447104c03a8097053e088c30e86128447088c12888bf1501088e233955514e6119c5f683c907962b8c5768af5146a4014a9182230be61c220aac06d106a3924479841311d2050c1db82b90192054c233800910fe1f4c0aa91770466318404b829f25d22c8a14fc06d146628541b3840884a3119c9748bed200a11ca119ce4911e608c66c4845a82ab01b43e98e4911e6104c233800518c2184c6c480750c76064401f82170d3a16ec2b28f8528d6014c22d823102aa2bd451a8af914d505562b2855b02a908c603685650ab62bfc0aac8bf078a09420a1c3b7106a001422a9177201e050c5bf8e491e0e0ea483a8d4f20f9050e1db80f10a9e0ae4064859f106a11541db80f102aa3b7c83e900f22ee11643da820f20ea07843bf83a30a9e0ae40648153001200145578b05096a2b8c5768acb182a2aa451a85ef06d2196c33190a30a223abc33e81431e820a7c076415580da0edc22a900f106a45dc078815308ce0ae406480051ae6323c3d98ded109613ec5c484bb249e384c4798ddb091e16042778c9f02aa08cc11885e10c92019c5a244b581920edc41a845522ee0dfc80780f10572001422c87b51dbe41f41078c2d078a2dea22cc6ed0ee5115615c80c902a62aec002821717da29ca213c06d114910660368069114910260368ae115fe29fc7af8a14876f1fb415c80c9000a0edc15c8aba87730d4c3c1927d0e661d2417c9007036a06f444b877103e617dc760892b12da26544a282d70cf2548c2b78cd3148a03b432f43b7842e22ea1d4c59318fa00fa19ace4911ca348a0a9c06d05720324002815315fe0cd43f6806d1c9e22ea19ac06d0572054c54a8109106a032476b859e8573200c47b80c9106a2e1435a86f482a72a1c8b58152851337dc3fc804c82a700240648835000a2abc5439071021204140a98add14c22b0456d853514ed054e543810501920424582883520e200240028aaf02a62a0453a8a5514f629e42f786a90e66225c6fb8dad05f22edc3fc928c82a70414084883520e200240028aaf11a621540a988950bde17dc2fa8f5315962b1456187831bee3ab45db87f905062d345a8894b13d624a40f88e4b186e168c9a3882f066a303401883590111054e08280c9021220d48388009000a2abc144815313761aa418083b885132bd4535866515d9054e41a8005155e19ec32e8b33176e0ea444b410582122414064883513ee2e5495c808e819320d44818105019223aa082cf590969032620c80c91eb2240c22c8835020a0504548806d000a2abc064883512063f7c7ac8459020a050456285ef14f629941808af300122b9c57a8413079a0d4c14486db007e04e40a982b9117a3c443fd87f9112e0ca639a8737162d0ae60368af3084e3264a4b4289819220d44818f5908b204140a08a7b15ea0f340648af5051248fa0a0c0051a96058436d8c21057241f41db84bd1cb503262048b8914e620d44818fdf155a20d4004845912063d64209840917122dac0648fdf000a2abc2f781410cee2dd42f289030c821cc439381850db609be34d92ec82830504180924b06022fb461e8aec828329ac3d588be81933f7c0368005155e234c19480c902823af422a880904dd11563af889303ce1ccc550862505872e9c470426f858609bc9068a70858734ec44b426f8c4a13a4137414180da0b0c0558a6314d2295c3d58f53161e295452c8a5d0e6611cc27491e308aa3534695814106121aec8368d828653296c0028aaf06520d4c5378a8f151214d61808306865301b40028aaf019303245648aeb060f17bc61e42c38586067603690f514d2067454a42c380da14d412282c30652298c5348a570f5629544ff8a590e663af423984e908aa478c6a68141015e34ac18386bb06122dc46728eb0858729741618ac28a6b22542f78acb14ea2a241e688bf0cae0eba194c06d048a0b0c6508a7915861aec18088e085871ccc036889705861bcc69d8301065235345384455912e48346638d3a881320d482543b983ce225a14cc5dd0e4e254c29a425d80da2ae2004c009120620d412e8dd9239d0976004890316d10026004916b00122ca412e4251826e094212ec8a3000a085c1ca8a408013002441a80051146227c4748217148224141ca4009801220d440087e10b62023c0b0889f261e0972004c83510021f842a381090d6a23dc004810b04bb001410b94da82172dfc8bb8269007e39242c34009900220d435a88f702121f842a38005001223cc6ec810b08a211541dc83b5007e06442b285af0ab6186c34e825124b204da085c835001223cc20988010d6a23dc08480051146085c74a4009900220d435a88f7021216b43f08547000a2abc35386e91c921b9c472819104d20ad412e82b705321efc444869d0b02228c2b5802f081200240858136853301b42a788551bae2e0444487c10532171c50b8a0114061bc45f6429980da0c2c1d08a730676085c69b82988b8f1b7c39f86f1117e22ec32f94370c5a0a0c0898701150a171c7be46f18cf62792316cd1f286d16b603688350b5a042454a88010d6a01b447b8aff0e7e00147ee928a8b5b20d440087e10a9e227c2cfc06d000a2abc56485ef05622bfc727865a8b0f15942d7855d8b32186a2a3c801216914460368aff000a2abc3538e49160a) (ReplayFast.packedGroup 6 0x309c0a092db0db60a4401f9075082616bc3be8205114629cc55d81b3156e1fbc547848902ad06ce1e688b90365050642288f926260504681420f91ea083c3f187eb0016203c2d8856a90e301d404a8331258e31e2165d27b115a0b2c4f944e7a042139a28fc5cd0c56314c4388fe902d6147a43fc82310421e0c5f48d791bbe132493e87f310b235a2292c4f1137e270c49581ef1271147e6bc84e7881633aa04dc8f701362e1a063c5cd0c563cfc43088650596147c27388710d5e354449f8525018e05cc485954c8a4b1c248ac867d2199147e2e68865059609f479f862b0a4a147c485905b18a61c2435786ab0cfa2d4a438c5cd0e0e3abc063486b86ca29cc0228a1690d330845c1484b8f66467a420c20b233d20ee431857710c920d633a803e857b461c15e8d1c905f0614349872890571b1c8868d648f171b344a1439384d2034a194c89106510b6e3c5839284a7094c16d481986e63fc240ac2fd1a09042e342810a8f8b1ea43e247b788761eda1bfd17706fd1a8e014902c8c9f193c35140078c9e001a083c64f020d1a76327869c8ad7193c2b546eb8c9e1baa339c673155d19be3378aae8faf507c55747d3aa862aba3e7d449155d158e2b18aae8d2f1a5c55746698cd22aba335c66b155d03d607a8aae81f703ec557410182022aba34ac695155d1b863708aae8da31b4455746cd8d9a2aba365c6cb155d1a4e3498aae8d231a4455745678ace2aba36ec6dd155d15662ac8aae8ad315a455745618ac22aba3e6c00b0a0e3ff2194c89306510c462c58310869b0d3464547c590022c423dbc37d1e091ec668c939c8f3f0e8ca0347998f6621a21aec35d188d0a7e815829e8f270d7c85e4231846208ca3c3c7a715a51da61b68ca48e9f1e9c7e0438b86ee4102103c207071512361bb848c880724442014719888647f2389cf0f19591bd63d9886a8de31eec8834347868e4502376c373270104be878812e8dd31eb463f46e79222344a372c83d1ae51b7e2c186e48d6b0e1c40a41cf8f5a073a195c6370655074e3d781d28ceb18cc919439784d60e5a332c0051579198e6a3825c8a47148c12e465f9b96055a326cb0f06cd192e58c8a4e897312e475946498d4e01d47304647992242a2316cd2918a61a143418f8d19c242047a4409b813639222f9cd0f11ad17869298a408b8f31ac52645ad8cea2aba043c78f09d23e540438829105639ca2d1c44f0679164ea748aae84033e9c6fe82010b25167e30d85a90a5e14322c9c09707020cfa2c3c7890ed115beab18afa8a9f16645af43498b320d222a4c33b06e60dec799406d80da2c32143c06d050d138603684e0856301b4158454780da3812288c06d1b61076e03681da89df01b45b7424580da091204ec06d013908f6036823c851701b414544a980da12a213cc06d04f112f603688e2897701b48be44b580da2c0222dc06d16a911560369450881301b488d43cb80da375a1e4c06d0c8d0e7e036839e874301b41d043b980da24721dbc06d14650ed60368a94875301b4324439980da0e621cec06d07390d9e0368a6885af01b448d42b980da247a14fc06d15fd0a26036892484a301b4564423380da2c1a114c06d0c95088e036864c842f01b450a419180da1f3a0abc06d15d5055603687d682a701b43e9414380da2c22064c1c52855016e04f8c76801345546708d78800b002406482b90286016c12e8005155e2aec5588aad04760a24559410b82e21c0a02dc835076e115451e82b90192042c02d94c91101042e0028217171223cc1118aba80b720d4064815308ce0edc22a805b02aa316c00282b90d3a1b9c4798b7f22ee1f8c3f0837f076a156c085802f032201a409b405b88aa08a41d1825d02aa08642fd8143057203240a98009000a2abc42a823300da119c5868005155e055c02d8add18d2292a0abca3918d2298202dc467000a2abc0ab88d3053e22fc33d86810cfe370452387fb21aa0be402d894513e2094214fc3dd148109463c1889703e63b040f88e4b1a56168c417423380da119c5868ae315da2bd45358a510f061ccc17c88970ee24a0c2fb81f304660f6c1dc8ebb0cf2548c2b8857b0e9606d4760892b12da265452282d700e2334c07642338bee0be485f81b51d822654150817102e63bea118c06d0516063ca59422982aa20d483a82291c91088e684833482ab20d40aa82232386054c15c80c9046608c45718bed14ed08c6036822310aa001455788350012032415c81530286055447986a7046208cc1288d1d053e549c57f429f9a3e285c5f68a0084a309445288bed14750946233947b00da2bfc5408aed1dba28d2119c0c90572001410b423180da0a6c23393e90462393c33d8b1514ee32e4530423184662fb445d823114ee29e453d8a1f14aa1fec0f58d2b2692168c82b423380da29fc13c8a3284632fb445d93f714ee29e453d8a1f14aa22fc3fd87f90a2a07ac1f08b511a564d242d19528844705541db923e82ab01b40a18009106a39244798155044600fc0ae823118c21f4a118c83502aa0edc0a98467000a08c4927802d0b023b32118c835076e1f82111c06d02860edc0a98467001220d427e85af0b521f4c3f38889050a15220aac8351c9223cc0aa822317120edc0a98467106a1f841cd8232844720d472488f302a6119c118883511e6050c15c80c902a6))) (q (q (ReplayFast.packedGroup 6 0x18c49138b088233207c55a85fb15662a6c4138825103a076c5a58b311aa235e45d88b37168a181444885f71d822ca477c8b9b02da216c205811908ed2d1617c8e3a8c0b0cb444b86051cee08640aa4b378d9623f2599c353103e2ad440e8531155a423c5998a7306023a5c6868da9112e020c78c87d496671a445a588fd0d4e1b4436686a1007e281c134900f24c62d8c0c2825291fb1a4447e85610ad24a6401788f101f62a9a261c2a309863fba598c1390db21b2c348898b0cde250c2b080fb1dfd2c260f2816c95f33c6444b498b8d9623f22d7c5af266124c617e8d6090bf105c7bd41979cce2c92072c3c705f61dc444b8ccd062a1cf41d685f70cb2039432b81971a3e24c44af951290470bec7608e891316325c4a240c78e6618ac06388230b9a2ca457c885e95ff2b1c5788a6716120b0a57ac6791eed17062e68173278617043a5487fa0fa21140ff81550ee5217e66d87090e0e19f442f474b8e961c1c42fcb51107d1d2e33e9008861b1e543a58747061a217a264c7950f260be40f988970ee221fc33c867d0caa195c4a28071136e06d4264874a90ff1c0c3808cab0b96336a303c60709da21fc57a816b18b114963ca82f90ee2225c2fb852515fd2cae1ed840a96531fc46734b2382e219f45454b1981560e82255cfc30955000e00184b11cc52c5e0da8ec08abf157c3f04a438ac22794339449394861af42494b11947e18c44fe4b0f889e058a159c6d5056517062e086ab0e0d1aee57e841b14f905b6238847302ce05b2272c6c115562b3427286bb1bdd2c3657e908f158d2c26a208a7c960f280427b8a748a8730142a14b01a196235c3568ac08acb26b46fd92630aca3bd257fcb2b1a552bee35486ad15991f9e2b187e6849b2f4c8478ac0824f0644093824c8567476430a4249838a0922092c3691456289c0928a1e83fb2a641b48a36814707f4051424983fa45cc19f824902ba0acc23049bb91a61bfc46d82b103520d4c4dd4af98e6620845da4af5829a44d2579c20b014505b60b690cc95db011c030483f8d5e2c9220ec41d174912be1af905d095d153e2808633107e1ecc2f28fe10ef637fc2a5854f00352bae3d685011ff92b8e559823b0e912b860c3848526212b4e3e1870d07fa0bb4403819b094d092e124824b0f9600723f4c5610fd121d643c8875093d12f61f584bc95931af46ee4ab98ad21f82557cc931bb63a4c6ae4aa18a121dca23ec90f08fa4ed423288d1238e4bb254ace5d0cd12a16093955c93ef24444fb86991dde177c5e04a818f1a158492a86731c6e056c65a466984c64f8ca968669298929fe1f884bd946a403c423952d09791a76067869d0b2929be1348b5a94d718dc80783aa920b1dd40ff890494d318dc1d54a51964e235c78488d8838f071c0ff824a948b07fc94b49058c6e37f4482954693070ba41f689829217159c351890a8d9300d43644a3da01e28d4423952d007e05f404a810102c528d680791770fc2159c2b485612a5a00fc94e8e128fab209c3ea4a33964e27743ea88d6942f32443b9478d908e1e3250ac25f0e121c1c33b86a71c6d27c64f887e093ef2444aa588d105d236824f9c7e1073627c62b0802e93d7445c3f043ab9bfa0eaa4f2c101135a0dfa16ac5cd05aa418a4dcc9110d2223424cac8d719fa1c024c9c7470e9a1cdc13f944292db472c0488614923f0bbc609890f123d255636991a092a706d43a44235831224445a09103125a232c60c82e31bfa08d2129c0fb154e04dc03285690ce5090e13d8e3d04a643a426389930e6e090c3a648ad8b9a22b443388271a5a1a143418e3d04f622f225ec4bd007d252e6fb8ab0924b19dc3c5491f880a24b248ecb810fc1246e876803e922f156471b491586ce31142e6862b121238647c688d90d72209c66f8f48922711644f1870d1c6d24261b3862b16ee18b4484490b8e1a1e2a3f3c6cd1c6d0d8639485e90b4e0d843f349058c6e1dba13ec6b90d6e2354432827d1f2626e4129425f8d5a19ec12f49038ac238da480d01b12a23eac7b6423581ba08d4395478d8ace1f82310c9111b421cc22f5c0fb0ce513ce2f786212196338489b84f31e5617aa1dbc78d0f120eda128c25106ca282247fce8b212523f63488e3691ef5214658833c91e31f4c33748ed8bca222c442828f0f960bc2164c03f19223c8a146c03d007620f43d4929b05922504444850505e20a34659875c91d300b4014864e91cb141c25f48e38f52126a386c7c30d2600ba385c91911a23684386870b242e0bb42dc8f0f09450a9648c82a486ab00441aa822491c30404368866e850b1774366872c82b30a141708158919352dc01f48b18f822464177818118823712457c3fd0bc65392454cefd0cdd227601f880d08222272452c7cd195e1b8424d48998d2e226244ec7d30785226e3568b3e91331a540174007820e001c033480fa2aa1b8e6038b248b63187475a8232897b04041de4489921e541a22bc2230c250fde37086dd007d0b9604f8546853f38dc9ff867284cf1b8c51887a715490836506917f141106ce14f8a1682af1fb452088d3108a1f8c0ab820d08ae5214791826726060d0c1bb84df00ea1154404860b1559055e3f680f1108a00140ab82e51a6611441bf83f703650b9642280f1000a326c45081b3851212f41728c3e82af1fb442280f1000a) (ReplayFast.packedGroup 6 0x3afc39e905f0091044654388a10bc2227c088861d10062434a6f857f08264aac6d088d125320fec2f18fd30e621c9c0bf8dfd135a23b4298413b913e2acc4508a41150e187c6db92c914e504464508a410bc22a1c5598763156a08ec1508a7308360bec1e38ccd1d7e39f4321873d00930eb418a81b500921964088813a85432acc4508a410bc22a1c3b18ab50f0608ec401890d07461a34a6f86d91f5242b42bf8d79164a35442098991130e4aac6d088d1078a4a641508897162e0c4a150c5e30ada2acc543885505fe24c45f08aad1bfa540c3968a9b070a059484a821919b20a823b1c8a114822a1c30f8db717ca29ca1c2c15307091d860088f8a8d1329cc8598aac860f2af454380b5060e1a2435d88a10a4621543bb86ff1b1e296c3b79571180e1b64856940f065a35440f887650ec61d847608d6a8eef296c4508523084215fe401890d11b220741cd8da10afd1dbe36c86f9a0224a4a35dc90d0d221b2c4c5866f2a06452c15d861b0c6e3e0a183c89f060e2af405a88a11b1e1bfc46d86a70a26200c486869111a222a45394307860e2af2346c803121a1a44521886c860f02d4401890d11421a243468413292630949558da111a24a645218a5b08420be4547830715111a3605a88db11b21a9c40e839b0a2623f2344c0b51142200c41987e304aa187c37f8a871b1e189e5398bc71481187e4198803121a403c1cd8da111a24a642f18dd10be31ed410a457f91a20f1494c84710bc61dda296c35314d902d644f80b4895749c45338a311c5e2bc21c1d279089a2f7a1bcceb10b0d02d676280b511421782100ca1f0402280205ac0b5150d0b6e1d182db0d82236446b814d19c502d605a8abc85771b2c30941f986f212ac4248dfc833f1b2c30a40b5833e02d40fc82bb0c660e0c6ab88d70d4e12ac6b1852c89570de49778b48870720741bc8f5c857736d4ab886a71f3a3d720cfcabd03f20b6c05a84f5156e0aec2bf8ab3064642c436086d90bf614547ae88a11aa22ea45d8823b156a29042c38d5f09560e0c68d819e8aff3d7431342bb83f202d445082bb06f2207411b857e86f314047918378857707e445080b5057652b45248a630d4e10842f842bb816a07e415d88a10a022adc30f881d0c4f06b446c461f8efa17fe0f083f889eb18cc3bf81430a02189a16dcb3710220b6a261c47722ae11ca0fcc1f9157910a63dd861e83f33b140fc907715662a1c7ae81f9155a36a440e80b509861f5471d830b0bc229cc9e484292432296a214c3011a1a33b42148896898736a43af8a7d0d76130c94944c78d4e250a204c83b09e907e676281f9150d07d62b08594833f067c0fa41f983f22adc3318ab3155a228452090cb139e046411d8ab508121d9a255cd791af6442c8a48b2b20dd102646b90b10bfe12aa0fccab7016a207440f8825104e22845598aad14822ad42f081190d7a17bc7e186d918ce00dc52d898503f248641fcca25296238521bccdfd1f390aee28086331f3a2eac3dd86d71bfa1dbc30b877b28d63e1415d9051078502d605a825c85b71a444c58b370d9619bc4a1856907f2098c080803f0fa60eec160940c82331a4408c40b5816a2af208cc3791696131c2aa86d1023102d6543889f016a106c55b868914e6102421084230836109420982da866f03ec01742db94b6228452085e105b615fc6ea833704d2187411e8dfd1d690b6e55987931536076c55a823b22a6321416d8b29164a35e46bd8b5122160f6c837457f9092211c47b803f11be0e8404f8cc8866f296c55992ab114229043c98a9b0bf6076c59b86c111ae251c6a88b251af21a9c4b38ba91f4e15fc5038733066e2ca45a64689956e02d4209842508361084204881d103e20943ea84231af2251c4b38d51175215fe2fd81db15362acc5398a5b1baa09a44508dfd14823e9c3c9823d140e0cdc2058b4d1cce1be491344098842106c20985310a4210221bcc849108e154c1bc440995362acc55690770f0a432c2048ab5098e212442385538da200fa290c5310826207440f8409955a29cc52d8ab51612383c84984df00ea102419e40b5913e02d446c44f59f5a2192263c69106f22d2c47e43799092211c1afc03f020219ba05ac0b5156d05b637b9044828f4b745df815d0aa5046636683fb01f6214a071c8a10a4502d60ed8a9b1566046452d80e3016a29cc0a3816d06d207961b5835e828f3afc0a3873d1c7505b62fd8827104a207c3ea8d51127e2ea40b685c90fe22ca42638d770e6a13d4290416d83ca3aa40b6835f944a080450340b5903a207c55a8a5b16120e8c2fd8a9b104e209437b88b71662236c3ea89471aa235e4353898712ce2ec45d480d1047a281c1b5835f11221cdc39a81f909ea489c0b68551016a04840898660816b0dac4c4896b0d1a102c5a890cd206a19843c990a310ce3c5c4c9851d01690d7e1b58b2902da0d7c1ed8e3a86bf102c5a8905f168d038e40f8ab51536209440e86f7116e2ab48478b0914e636a43ea89e30aaa0434071835f1c75038e0718b2906f115565a089f081c726244c388930e6a3c642aa80e3004617243f884c70d1215fa071c1e506f2038c1d749e393c6228476f93c9040a1df2584cb4b11fa1b44366803f04d218162268dd48233207c55a8ab3153620941a98b330bf60464539830121a640e426f87d504ea)) (q (ReplayFast.packedGroup 6 0x21c430b4009800a178452080cf0012010a0d2c7710e76225a021c14315622a1c52d8ab304762ad455b82f9037a031c44b84c90bde1aac3578524802711b423784ae801317840028a41019e234c3af884500122ac45438a5b1566198c55b801302e219f482e86230e05004e2fa85f7112a22440218cab0026172c77487010d5e143a009c1bd169a2d4401389291fb210744f48815036a01ec0098b9a808706f42fa88910ca2195c32a851900e2251440a81b5136e170449a40138fda1ffc3f18cab04aa35e40f681a4801317840028a8714b62acc3318a4105f2001455b875f019e225c7e18735002600245394013819e29045588005156e0be46c28221155a21144698b7f05664ce400981710cfa1c22009ca9b26722ac455b82f91b0a0884556804300261abc75742b3816617fc78d404395622adc17c8d8504422ab43af93391536004c3f885bf0595004e17c8d85169a25142e09001127e004c02380430826459471381e125ee0102009c2f91a0e2f5c00987430a4d0886354904d16462bd419441e7878e29ca0a0c14104b906f60de83d91a4d05060018e6f000623e44508a4111a605040f3861d04420acc40482b1847639f453941e7828222840018a410bc223e406788d3000a050c1108d8f03ce44f47ef831d103a1ac46c441e790122bfc44b81e70562298c57393bb05850ac639b87350e662a445328a7b00130f1c20a80091b2909c611d8896844323e49b2922b0db64ebc5ac41418282000a075c6ab107d013e5598a251b762ada024c247011d0026180885f13de0ebc07588ee800709744508271009e00240248003296608cc55e8ed5113e0a2c1198097296614541188a8701024a3c36c8ab10d5a2f4c7218ce1082629045598a25156a20a46a88343127e078400a934c80072af402480091006013c13888a1113e17845588a870d5a235c6708bd310aa1b646198a411566000c77b8d1f0e0626ac660817108d225ac4ad873304422254a9242218cba18fc44b400395662904356867d0cf2000c44a86570caa36140388b51102a42944d540038cf219f46198a731566290436c86ad11ae33845e9832304422ad411d8fa9157e225c4ad8b5105fe429c1ec8003059a277a110c41310aa1d7c6db900f19822894a58859717ee30743ce803f155a11b404f8c2304410a9e4b3808884e3013c024827084f3296c1a98a8684e30c5455e404f913e013a088c27721da4312027c009009e0ed40888271060e21dc5394271809e01245588abd076a0024088830714e6106c4508a4f1e1a085c35382b1012e3ad430d863b060e29cc55e841b04e2452c9ea85ac84e30c1c22f8a728223013c55e84b511b6013c1b388a1149e0be429184b5157a012455883b50012215435382b10d7204441fd847514e609e41e383ad08e2355c153827121ce2e4a23ac80313ca4a6498c8e2087f70024401804910660fec76a87e30fc229cc5c08f330f6a43b46ad888905d609b2088c6a70541013e5438abd0012013c0888307083629ca088c009009e0c1c0248ab114e6117c55a88db0d6e1ae48568037131e044471d445f9b6e5472183c80313ca0c1c34a8a42860f38e494c83bd0782113c131803f005e159c34b85ea809f2af400488550092117c1838a870012200c4f2845f009222842f08ab122aa2acc52d8ab5047629042108c6d18ce42b4321918505f2415482e889711b21a9c407804f0cde2d4477c86772a45117e4508009100620cc3f1825507f62a1c52d8a4108420be431343fb8012200c41987e10ac22ae44f2900f22ee27cc94c83bd18121a5c478430795622a1c52d8ab508420d4c53990771bba274c638920f12a2169413a8d79060d0e161e086970d2a1a7a18acab1150e453452d430782e6264426142e5a30e025c0f094990c350b4674b827500ea02ac2a342a18d2a240a004c0091d8904eea7e85ea8013227c54380090286012455e88a1156204ec55b85e115662ad4520894f228e3ba43c98d5f14b6137c46b86a70d6e1ae430d84ef00ea025c503817319ba43345a9842308ed04ee55e8f5d0013227c0048a8681a32d2c2aa869707f603ec337840707ed02d613488490c09002655b80b500922af4331800920ee451c52d894f1c8604ec3f6900f0f1a0fdc01f80d105c904ee67f82d11d8d00263318ab3156e02d40248abd001204ec1508a5a85a34c2c51242a1904e209440e88b7054252cc54d933905a243dc3f987f110b61e5c66d8fe90e122354090847485434c2c78d8a2503c20da415042d1904e209440e85cd0c564cac67590f7144a0b443ea820517b626243be8a0709be05cc62f922718a61d2c34588d502423b3a09dc049157a02d40048827104a20743af842106a60c1ca598a9b267243dc6bc84e710b62e6c09d43078a023c6c66581e1054322841fc413b86a6209c41285cd0c564cac67590f705a21f5401b8979130a20b40fb900a8013209c412881d160a2ab43598ebf14e631b452d813b1536486451288a1148252c43c980090fe2216466d8706801335dc2e58dc3001226ca09dc81d16961acc41388251a2e314c28f867702ca05cc2aa8a0707f6094a05acab10093097455e80b500920c1a088c2fb078e3ee466640039aa22c947e187831b0a117c5b880031261012644f88a1150e29042f08ab3027608ec0888a7308360bec1e38ccd1cfa) (ReplayFast.packedGroup 6 0x77472a8497024d012600183f1005203ec2f58e210ace0122044c1710006230c5a08723011217ac2b3803e82e3000c34b8695168200bc1318a9481a3000c06886970d2a232c017878d0cd103460018a7f1186022497280d082d72ac40528141918e2f4a03bca130c5e2b7a02bcb01049a207c46a89bd00ae298c52e85ef063213ca02bcddd160d0146533853b2859010655e889f00ee010400188a100a2015c6a4823d0cea0502028c0030c3a1c640b581891a9214c44fb88cb00a105ae30e8455047a04ee88f883480af0104001891108aa0df4450805727910466a848a2480a3000c1bd89110e561cc42ef85ab1e1e014203bc119028601da08cc0410c3a0464450813b12aa050603793c88277000c45080410c3a14c422a81892792000c03788470bb22d2c3104119808218744508523023225540378d8f023f231c6058a5a80df000c488952d2556409c6d0806e8233000c30e853108aa00644fb83910469010644f804081db0aa43c34041957a0104559406f81122f72020c00300de010407683231142119c55b8ab51eba2eec9a4841303c20b6c65b93c881db047c03bc003156e08ec52d8ab51eba2e2c76480ec80832acc0378003008234540fc815503f2000c68a8d49064622842338ab7140e2894a588a9b1ab24f240f08bc905b5010655b81191142148c3608a5b14822c9c17c915f1aa235e402088911d8206d485c83131ade2d1a020cab70232000c45085230d82296c520915f164e2c9417c85fb1f86225c78c807714e60fc40528c7302760eec72088f50c6609cc02040779d2e01dc0ea413b94b6000c1f880a518e639040aa87cd0081047e27a81da8233000c348898b0d9604ec2b08f9d0bd22f044a6406f957a01bc08c80031222047c539816b114205020b5c003114202b45208691010204ec7dd8719007d0506520823b1cf904ee348878a823f000c1f8843b1362015c8138e4106fa0dec1348211178504660018ab702322b0c573881f16ce50cc348811e8233000c4508ab70a461bdc08c889514b602b404d869114e6047e1f889b9168203ec09d411980062284520823b14b62ad47ae8e7d233a03b653980a5144901be0378abc81cb2fe4893406f81ca01bc4508003015a2adc3608a41155a03a619184670d7a44dc8478ce1082631948938fba81cb1a4403788a10006046404093c900e3081497a91270e324b9c7878c9f128501be55e806f0d2236844508a5b00e22b0c35e908f1bba104c9558a7880e301c455b406f80de2af2040c0810005031e67d88d080df2adc03788a11566000c23380c70d8202b40388a5d147232f489b908f1c1e20744138c6509be332c7dd4071815a1b045938a4105f2457c44b80711649031e29186f70232363c5398a5b01373eac81c842b1bba2ce474b90450faa020c3008af88113000c1f8843f11a20ef40798b4081031b44150866f0c2203d45a0406f957a228455b806f010229cc52d842b0a2502060ed852309ca000c48883a307e223443f6808901022aca044ca5d197a14848474081964e394c81c8d51164a0204760889112a62902040c89700e33c645568083212501be2918119008729cc011ca5b1bba434c3538edf1c6d005e2c1856a801324ac00440138d5e0904381400992c62c9404489d68007227c12e81410006228452085e10012004c1458233150e08c404d8097156652c45128ab7199a385453981e11af9004e0a088a10bc2004c00483230006290406788d315622a1c559823b156a1e0c0118895101217dc2fa8d8501362adc0638043002e05c433e905d07b61c0c6559257062619640758439036a25fc79d4043819e04e4357816b01d22d6408f8a7319aa229c49440178006033c54388a11482234c40488951b0a17d43c1801714e633340728417036a3b0441185bf1aa1005e001809b156e22840218b51002d008e00180051566004c55a8783047605045438ab11142178400483230006290406788d3156e008c0b8867d20ba0f6c3818cab24ae1abc73e84388047000c4508a410282178400480131562008c54340438ada3ba494c881d19a9005e2288a87127a2fa48a881e123120d0c03a8097140e0e840b980b70432005a011cab71566033c55a87830f26031c0118aad04763f0c15888971cfa0bfc0218139006200cc357816b16b20c347b28cd5169a0f144948473095a398a021cfc300861fc42df82f3032d010e5a68b5112d224a45f480ed22a230e427584b1219a35e437d82a908ed008e5598793156a1e0c11d80cf0d524ccc591860709da3ba44a2893104e1004e0048141156622842f08a870006004c0028ab680272ac4067801320fa137c9998e451559004e0f0820507f100264508141000622dc0048a5b14820be404094b3150e08cc145861d000a17840678ab11566198c55b8793008608ec55a81f3044217dc2fa8071037a004c0118171102a3b044958d5101d607b2009c081296608cc145861d0026079c03740718ca2195c32a8519102a01c2110c5e114820be430e828b046652cc021827083db171438241bd819e1abc0b5841f19a61c1482a885d00ea2ef43b3401385f207cc55b8793156214542fd80130ada1fc47748b471d0e49f45f481af2962354426084c51cce00645d484f10ed6078494b804109f22204ab440139c4a2d440758be90e0a004c43240438a02))))) (q (q (q (ReplayFast.packedGroup 6 0x1243328134823f047c5314049826a051455a8197000604d44508145100605ac0248081037201be03784890bba20dc90b41b9815a06e2040c00310061a444dc85f9010210144d685548093000c450819702d6012405680a51b1e30f40ee404982d6065c0248a731f662ab20cbc13500060dec177890f032e26b42228fc90949065e0f9880300060bbc487888b06a22e047fc416b9142227c09a8109157a04d40e181e702d6065c0018391123e0424177890f156202943568e4311b6207420988c71a4a127c2af8bc0832f065c0018391123e0424177890f009207641fb82a11782534449684a7191a22640be847d0aca26b404b859f272905ae09a816b032f000c17787cb121e205c5e0880306a243744d68ca31dda14ba0b5c13502122af40f38223038604d40b581d907ee18543098197013e452c4d68ff883b3200c001883928722e047ad416b826a000c40181e702120bbc487816b06f607645e08ab10d5a390c46d881d0826157c69241e7826a079c0018189123e0e4431b8403079e1842084c1090005079e09a80030dce070c1778f5903e61aec0f38abc83e7000c40182ef121e0dec38c81ed135a00fc2ee939483db060422284a483cf000c762935d100608ec0f389ad272a1f842f185dd0ad6452c30888cd0e2e185a0f3c0030a46200c487803b03021b5c03789b51b1e29cc34c8897094617d42098a9b14b62ad45038c0d22a62eb20eecadb14c646bc53c41c3828a04d20ded52d094506861bd8bdb003a32ea0a2c003121e20cc401924c827718cc09d41359d8a2284020c89f026a06840018041028a350c47d844711d616e440e90151b1a07ec55984e1156a308c8a841a1800601048cb8145808206f40d08041026a000c69e90e311f6033c4228f4b041e526c01f4135800601040a28539000623ec1bd8134828b01040a281a1037b248c00141a18082000c47d88d30342202447381b99b1e09c20d0d1b51fda39240e141458082000c69e814521c6309c47d884505ea239c7a587bb007e16d443f8df081bf0e240c1806b01bd01060208abc82e306e43dd85010dc21262020c89f0081050678788f681cb19a42b386a280832adc450804080af015c044cf0f13e9015ea888e5d0a861632020cab30112015c02080030282039479981710432119c520901b1f5625446a88ba91af226443ca8f5d156a08ec46b8d5f05aa3a1473e417186fa02ac2338bdb08522ab454d86b318a63dd448040e58082015c044814114e60c8c0018467074610ec4d8907901ca409c5828e430d5a1bac1348397103a209c412881f11b6319409c9081029200fc629870722fe2a742de8ac509fe16ea0a0c041156102260448ab281cb000c21d89b12556409c13483970281022602080570006022455893c9087626c4955902701ca09a41cb81411eba390a0a0c10101f600fc5a0802f0fc216e415040e58082000c1f8843b136237e481389d90946050435680e4828303ec0ee40e5800626c446b881d11860dfa044c089140e0d9452040898082015c0018ab10112039410c832314e6281c5208ab519a20502072cd15034203920a0cfab0f2a1e043998bbb186a3124747842f22161fc48a4405780ae2ada08fd36d1bb9015e450805681c7298453b830102e1015e52d80e327920104071852300ae02ac6c781710282086480d8b2720722c946a8896b1762047c539417194c229dc0b8903908562ce42fd827482e326f456086bd0379038e0718ab6823b173413e40e39566038c4508a5b0082015c0448171074602ac80d811c83bb2d0453f8002823b289408e8a4082e31e541d180ab0006119c45b8a611456228452382f9037604744128c1b10c21fc44d2411d964e1e540018467116e0be48af81bb1a0e35e485f811d13420fa413d840b004a089c4338edb0a3a24ea024c00307e20122068c3f7024d015e0688057008205c4a8e8a7c82e3034402b80411142387c6c78f3314ee29e451d8a55143e28048e990330c06406c5938d7902e22c92068ca5b03ba010455886b3155a0774020805715621ab451280d11eba2ad411d919c83bb228455b804100ae387c5588a5b221e2acc5208a25140e52c417c86032072406c5198d7902e33c646bd416f80fa319208fcec9232a3a5c180842b1a7d015e45080410a46047c0448d8f00ae06f40b7817103431acc55641718342296a0b7c0410a4602246c7811f00ae06f40b786b902e106e65d58f1d01663e0c90981918ad216b20b8cab714b629cc7648191156905be044816f023d015e6c7851515621ab40b78057156d05bea0388d7103a249a044c0a5000501260b8808929ce049c1fb82471d5601245a58554824f250c1af411f91420104145801d03b60864001852302d6049c6c7811f156e07740f3867714e606e47d581bd2036420c42c8d7911821c245618a0902de102a0f3c041003a000c0b58127023e079c53981b90f3e235495441dd94b6077440f8ec923e1079e020811f003a000c0b581270a46010a0eecd8f0a46296c0d0936d28be166c7d59195207235448a48e7a837b2b6c56f8a61013629da0dac56904b212fa0cbc6130c2a452c7c185ac823f000c020816b003a049c6c785230446047a0c8c5fb1bba2ce421586a705a1049e00183f102e202244688a7f024e120c243952d150a3972093c19100060fc472092ab204e) (q (ReplayFast.packedGroup 6 0x1e3c5114235808a2a0a0ded29d005e096c06941b192320a1478784a48223200411340af84ba0fe405781bd02220ae40cb87a914824d9c3f68833036106f655e80af148206f423a411195620fe40cb80af022208d400bc7a9106609dc4008a350fc2275411f875d1642005a11ac111278905ce33d86ad11ae33848418ef7198104460578665032e08cc17787a9046a0bbc3d48833100235740b98a3502221d742948cca846708cca598c43051505ce3d48833173d02be12e8abd015e065c39f885502e62ac2057cabd09e63ccc233819710aa29041fc8ab1156a29cc51287911c32461427a84ef14b6532c615915f089245946bc8b4d298e25c4341822511764564057817489df119c191838f09dd13d65589185144a1e441fc846704660a2c317862b20f2296ca658c2b22be11246bc94c722f513ce55e8ab110aa065c278873f02e729041fc8ab5150e0e549b38e19230a0f7485691550d0635e47be895922620a040b9918e89e3029423a44ef900210ec0ec84ed078620743ef83d111ad13b60ec8d410fc61f844f98ab904d2159c1f78c0289a30dec21d84b729fe134469244eb8d4e139e0ec84c98b5a159c52f4475948229cc02283f8809b01346fb438f8d5a19ec5e98ce116f900f601e8837071d114e8da84531712300423a42af9066403c3f082af170217c2251c43b20f24bcc1dd8df913b2128a179c2f3098b22ec6fb84c38cee034225bce3f0e3232c2259c69b222d0efe97983bf0efa215c97b8f072a5a384a001c0030d3912c600188e88367000c0d944af8006193a256c00310d512a6001856e8833000c20c429580060a52148c00305210e5600183948933000c9c7449780061ef2247c003244112260018f9a890f000c581448380063f121fac00307e911f600187aa825b000c096447980062cb223ac0030951117e00192388873000c247442980064dda213c0032405107e0019388882f000c8ee441580064dd2206c00327e9102e00193ee880b000c2064403800627e21dcc00307710b5e00182d68573000c15c43fb80062a5a144c00305110fe60018aba87e3000c55443e980062b2a1f3c0030d490f6e001881a87b31fec63742dd96fe0b720f9c9451f260aa45d481f28043330c59a857d008a2f347948da9215a2c946bc89871312269c4b887fd0042456c140868702ee180c3148be0870b24641c242358d5a08d21e8c6a70b590f1e0ec83bd080e54b41fb83b38ace16b21d8c62b00290ebe228928716c90e5e3c1915d206e1ccc7cb8037210210947888b4f098500de3c18733189245745f8803707c2265c92488be870b4e1c1c785e326b50d7e194835187ae4272194c3d50f061ccc624903721823a3c84d431d8c4a44fa113c919135a221444385dd044d0c6629b909f169905be0b7908e8613225418491371fca24e45928e0f139212dc495430d840a46241c08544860f41f4a0d81e11c922fea17dcf1b02a90bd60a4843685e7212421e91c285b7294443242d594ea42ec52e42d18fea19fc45d42cd88562f4446d42cb8d7a34e2161c8e105671e343aa42b1808a29f2157c91d11090ab65468a6108423172150c4590bd508563f688330fc61f840d887b31702419c10a41b18fc606c444382af05e109ee2b487ea84af1fb455742359bee19ec3f68994836f17bc35e90cb17ee44dc6708cc080c300840db82cd1d420c6c23c82ff02ee499403041f9917240d20fbcd2d0fde22f40908b270f2a1b0433f823516a207dc36c81f8846b34b433f8b270fde1e5413f827b168e218c44888930e6a40e40fc8d51130e3c645d885511cee0cb419888d51d0102060c3808083ef2d448148981060210ac8ca9011173607da012c1210fde08d44498737207207e44b5897f13462624343802504ae0f9c21583b31d2d09ce21590390df1088631880110441096669687ef117a04843608fa11c1a19fc12c9029169a42c436c8d7884b31e5413f82cf0e9a219c2b9851d0b9d090641985e50f661d4a11ac1210e92146413f8e9a844f0b9c01f422196a225144b9895d22f2018a107c6250bde423c8659137208e0ab466041fb8bca1ecc44241f9964a1f5460d84b283e7418c67b41e7806a3e4c20441dd868a148c214810e83b303ec34d89e4838718cc2f295030e621c546fe41bd80062aec6db80a50377296c88a8a86837320cc3da8b8d1209066e3cd8a9a832f000c21341459c6e15a447841358ad22392063c6cb1f3902061f781bc80df251484a892e80932464177837b03da191a023c101008323847ed870c8007227c45081350092289476281451566000c020806f14e602044018f591222012471d81bb018e1a646d082ed0336129c2518413247e065c52d93b5073a29a405580ad05f6360418b83d1008e01844ac90011cf9065e0018da105da1a6448888030336128c0cb870b088a1c5c4d683b0818f000c0378a7305f606ec4018911018d01be001880300dd065e00189110e161cbc2ee8f0e828b01240878e3a808322840204109851602eca59404184ba01040248109019e4f14401800307e227941c28488821301040028abd156204240568041000605141f88803091219dc81841098082042455e8ab10082042400180490d5a3ccc5e988d7082620744018ff90fc629cc1cb8be282d7187414585b1163a025c1be89211d4d05169e28049913e) (ReplayFast.packedGroup 6 0x3ab44a88bf0801b001400640218cf62ac200bc4f91381003655e825d002e00f4006804100420fa4243908e804306ec5204017957a0034010875f008221540238029004202bc0cb82a5002d00a601e800d008200a437f8abd09e60122023c45500c900f600680210082065c01e8061008e1154556807307422af4847841311fd01ce05687a9185e081458d8da31afe0d0a023c061007a00840068197008202bc0238abd04ba1d7c42a853100cb06dc55640478f52011c6178b1b0702368c6de4061801a00f455e8041092629cc02280f88093423c1f440478bca1f1201ec197015e008402480170053065c0578277004100360cb8021015e00f40068047005201841d081cf148201cc25a80651d9501ce0cb80af004200f4006804700c200a41d086d70f5232bc0e78a411f3a00e455e80b1103a1dd40f088f500e61fb440981df078a22f41fd8a5b07ea402a058c8d90376121a039c7a911ea342c3ae84d50872077a032cabd076a315410b4061832e02bc0108041007a00340238029100220cc3d48c7d1fc2356c6e39213277e01cc015856b0fc100a60cb80af004200f400680470f521b5c7ce8abd14e6018465783a100ca00a43f6866707f1019691e881d2ae2027c19f402980c20e840f0864514b6027c105833d278201cc015802909aa075c3ae4061957a018440e957114422362030c775185e078437f8d8f065a296a023c0390f5231f4534400d832e1ea463e8c91007e238c1a78541101a045c7f0877521da14f420881e1003e0e64023806100ca204c00683c280cb1ea444484b90915018652080610fda29cc80b83f880c3363c52081970f52222425c875d035e09740d9944d05bd011e3d48fe10c6e024406d861500ca204c388403d815e00840cb803d06ce22c400b403d92321ea463e8c91007e238c1a78541101a045c7f087750b120b9c8768f470bc6007c409812d21860e7431b809101ad008612e8047007a02bc0cb8a41157a0fe40108ab4808f2af45208ab500c202c401e8475008202bc1fc86f7022206ec0238b19039d044601c803b032e1f040dd8a87013e113c59a833d06861fb41158d99189e1d72030cab507f229040578197016200f423a8041150e01840ac83a10222073e04f85a282b31b5c0ac40618c661efc2f2806082b3025460b40b1957a290455a80b102b200f402080af07f208fc37b8855039e37a47d4823d144a011c5438a9b072a0f7485686d9181e19fc93b8b2509c649ca0e7c6f70156011a058cab502b200f423a8041015e0fe437b81970e7e21540e7823d1f52281c5438a9b072a0d741ee8b35215a1e3c33f8d79063226cc4e591310502174c18d80b10995073e1c181ba822318d454340619bd2330c59a90ad0a6e19dc33f87ed169a456c96081651bfa1ca2023ca87144a0f7445f867f215a1b640308318807b2af45208041008e00f4040cab5155a0c7454d403d808e11d402080af007a10fc36b808107f2065c458818112321cfc42a8de9156a20040e7811119f1073e11e8a9b144a281c3c788bf11760f8c7be857b0aee3b92088c43f030224642f18873253a0dfc25094ff0739020636b8181123218dc04a94e50e56058c2f18129095d00f61fc804708ea02bc0e78ab5032e029448c8111135a020440087e10efe0dfc01e855b29fe0b1454d8a2514b6532c1aa8a06810326b448c803f2a5a0b9c04088130709073e48c86370312033417394b704720f1481d83ce808f02bc0cb8041008e02bc0bf819712322ab435e880118f632220bfc1811232179436b86330e5d056605781970f7e179440089ad1912222433a82b5007d040653d8a75063a29c207cc3e90816423a023c7bf022101060cb80410f5202bc23a81d101f21b44080817f032e011c2f288e10d261c3440982410f520bac6ae40f982b21ea464880f9039e1a4c3868813051a0a8401f41cf81f232440e7828e85c3080c9cc41cf83a21ea436684f481f3324402387a90bca073c38680f905c20bac96286e510d1073e2f284ed0036073c1f744ed92364a0436687e703fe23c20acc04703a21ea427686d1020205640bfc5ad1dbe324a0acc17f02021b443d485e50c8220bc39488130e1a3f6c22781591ab913b63d48c9109da0a3401f828f0d261c3440982a185c2221c38e8888851f32443d4803f03a213d415087a9102614f4388428d808e07443d485dd0d9a13d4349870d102603e41468159851e056227ac4591c6d13b62f286410dd20fbe37284ec808f0fbc21f804687df24643d48c9107de061c27a43ef92321ea464883ef09eb204c44288870bc645a21f7c9190d260fbc14288c8854b2464152929d10f907463d48c7d03a2229427688e10d2620cc40089f289db1ea4434889c83a31ea463e86cb018e43b401f810111c216b4349870d274a204c0e84367832e09de48c87a9229e09da020c0af032e11d427a8ecb149e2af427683b518ae0d9c40081d91216537c97e8041007d134e26984cf253a53fca1380fb291a1f4a27acabd14822ad4057819708ea13b427a83f900431cfc37b8855150e008455640939c7200fc368817f01262c3a27ac80112160764365866f0b5a1a4c386856913e6098c4d693551fe913b623a80af032e2004485952d09da26b447087c301ca1c32279c86f148113be365878b1c6e452c2b4861b013e547c7c2423f8f22))) (q (q (ReplayFast.packedGroup 6 0x3192013c81f11ae05344d480f9086a0aa4a2781e68013000c08880fb0012009c53284f302762bdc01ac2f905a21b0465f8f8d164e457c5a94009800613cc09d80fb004e17ec1d181110dee119c3c482d11f1a37a40528159146e100453681eb16a20be419689a9137e052421b8d67006a1c3c2eb876d001233da0accde91f1a0b4440f86c111ae1b0c0ac8c2b16a5056650e8b511352035a09dc4411f4503ee55a8003019e009c08880e1157a1e242fd86f7103e2eec46b814d2996296c2d0843113c1038605284f2804f2ad427990790006065c80a832307461cfc08886f708ce3e3405280271bd20b4455e8789103e2eec7d488d70d8631940f782a90b0e1ce45a6896101ae004c4fd40278006044427980a5202a009c55e404b8d9619bc07d80d112061e2c0de40278d961e2483c843b103e2eec46b8a25004e41e419183a308ce012c07040f9829a26a44ed86c9086903860a68a07153600442eb8f3d18c9009e36580270479035e3c4881f1776235c3618435228a07a40f385d70a361db2069d015150501e6470878b007d012e21d8027982e556433a813b09be13e48e182691f0a207470580d30ece06bc1e28fd4802f1b1c21788da80272e8c4a2897d01ad000e1fc8ab114822ad42338003002e13c407080cf0cf6044491783b705a222ec45f87f707ca0f4c07c8cab004e25145a889c900f2296c17c8e4b0ee2004c760804b125d03e61db84670c5e0562070c111245e2af479981d100ee0edc40f8c6b17760be435c86b7086232fc5928f8d1dce2d4206bc1c10c0624ba03dc1f11c960cc403d8be8815f1e2440f8bbb01ae3b9c21880ae816315b4341929d11761fb42bb89830e0200bc35380fb0991005e00180171482111c0588ab1019e003433d80f926d601148018e191bee22fc1e280e1023b1fd45a68969155a041e628908b1cf22a2a070c0cf0cf60ac45638c2d01c2314207cc0cf0cf622ec45f87ed078a03e47208cd520a63e22058c0171482033c001800d08ce02c41b28a13141a19ec083936b04a21aa46d68df70fee39b410641079482000c08e84ac8163086400b8a41019e000c23380b1020e2b7450682d1008a3e346f48a7716a238fc4b98075023a4dac56085ef00fa35340bc8740823b0dec8e28447096e39249684107802e290406780030cf6041c02288bf078a29cc71f90ab1859041e00b8447019e19ec45f83c5020e12dc6c6833525a1041e52080f9819e19ec29f40b1802e033c0068adf0cf60294a1240178006003455e82d7002e109c7908a47149629347218c6b167a1a9c7358a3b0162128c1e2929d117e19dc4814017957a005c7998111020e2ac40068467064603e403bc81f19de01da083cab10bf6005c0888f33157a0c8c2338ab500ef0edc40f8bbb11ae1ae435b8f8d1c323b9c0f98c64802f086455e8077002e2ac400692a91f1a119c02283231c32035c07ccac501e73d7467740d7a0361e2440f8c6b1dce33bc35c811d16a231944df82a919ed005e0068abd00ee065c1bd82d70006005c56e8bbb082601149d98a77016213440e78d21020d005e03b81970646000c2338017142218bc022838f016229ea00bc1970432119c3c4881f1776390c46b8413008a02c408e93b314e215a400b4077832e0c8c001800d08ce2b7c03b8045071e29f4058853b2ac102c621d84b727661b742b18503002e115a001c3f900062ac2004c51b10c9000e23380ab09e2035c07c8a41019e0a1c0cb800d0cf604440048a65145e0be40228cbf11760b442248a7b0fda000c5828ac5002639c4545400394de110472488f325a22d640be80950e42058c961914b0bda313c00180f30d4600ba004c46709e2035c05580f914820444067867b11a60a1c45d88bf05a21fdc1f283d300122c145d1802716a226bc4e18079016232ac1db8a5d144e0be40f593cd002633dc21b870f20c5002627880d7050e119c05580f91482033c33d8111076e22fc1e983e511761fdc16885fb02b232ac013894516a2272403c8a5b05f2392c3b880131d820024025c551164a19840258ed082b3234c3158a5b05f22e8c4a289af127e005451281eb279a175c17a833081f33ccc55e8ab1001a03e4790864b149628e45268a1b19de235c5dd81eb0d721adc2188d51164a2ea47c08ee702b233dc5a885cd0d0a30a445f40f9850e03e40e8881f19de06ca0e8ca65145e0be45938cbf089227740ddd01b1d862d4a0d9c3b7103e2eec46b86b90d6e38647c68ee702b207cc7a441598d6e1ae440f862b0dfa451413e8d5118ca07ac5d48cf681f30a1c0068af114ce28c43c882f903d64f342248cbf086610c42d08d511eda2c94a63893f16a208941d8849481af13c406b8a4102b203e40914159888e0df483c91890ba231341088b591c4d03e606b8a41088e033c1be866d008a29d48c0833c81af2ac40068abd01ae41e407c812d881e171c52540f9a0f22c1427880ab08ce38640888f8d01f22ad2088c00d156d03e680d83b7103e31ac6778ee70d72289c7a480271d2207a44e185cd19ed035e0068abd09e251b4499881f177633bc2098ea7274102c63548e6d22fd02be5a88e3d05b5021e20a84a880e713a45e24061866e53fa020c6250081003612e8a41001a17841fc810f009302944374047960a29d4a2f8a71008320ac043403d89f213f478793b28053) (ReplayFast.packedGroup 6 0x142404a8599075601740138a53143628e40f1808b1475009e00180010026030c0228a83004e29b2061c013001a000c00081970c6e0aec283819f0b3214241d5805d012a3eec06180272791030e15d850914aa022e7718759056501761c887af05c6071a013c6370576067c2838509012a16641d5952d04ca3b8c1dd81af2321004e52080010006065c042811111560c8c2fd86f708ce004c5038abd144a009c168823d153600447c68de9128a24dc4b2897522f21da405b805d01160286361804a8027003400081971156000c00993c8810b22ac68840138876004a025cf5511b5009e08b94ef0095000e1fc80010006033c52080a1032e1cfc04283cb004e2ac4000800314820114067867b117e0f1453984411f6a211416e4085832e033c006828b008a4cb404240a18006290406780a1032e1cfc0618b05004f03140138ab0818b00346f48b0515be2a9429d90031bee3abc7be40c3818602840558003296604445588a411f1a033c6f480450002119c33d8df70fea2d44062829b0062392473887090b9a354c53840c58cf632ac59280eb0e062ddc736813f1ae22962061c001000639145828a41019e00340228ab7004e29dc56092bb0c92354a013c0cf008a009a050c0031482033c0068001032e310c5828045010b2adc55880279bd219ec801811d1bed000e52080270a46000408790bb024600040138523021e42ec1b281dd00062af42338111008a0212013ca41004e2ac40068abd01422ada03ac001001a17bc0744027956201d4000800d157a000c0cb8b05008a009c00d832308ce0e3c0618267018a3e3480d80d301ae02c467091450b9a519206bc0310d7205a454d40d3940a2824359862c818b284c5528a310a762b1c00888db19c23d9c7aa8c6481871eb443783a909a63cdc2a691992392162c71b867302b6023a03acabd00ea2ac408880a181ca296a03ac003160a01140008197157a0df40508a77158230c494a871300ea082c84983410a0a158c25f87570f1902860068001157a0b5c001819700920284055804508ce0444042800d157a000c582811108ce02ac12f837d00020b5c21d8c31252a1c4ca42820b04120d040b28563299e2852050c37d0f5a21bc21d8c310e26521442083410412133c06280c30a563cda042cb0528be18b45384027864642ec4a082d511ba29da001c0031e66009c291810f242a0462013ca41004e000c0068abd010a099c06980d715620284072cb2722be02c2050d01b1f1a27fc50e80a114b1035e013800301a60e7404283cb001a00040cb873f05ae2af43af8adf23ca299c5188e1905f240448af84492526104c17987ed1efa403c24a81650411034e5588027010a0f2c0888323001a000c1338001032e3ccc16b8abd08ce0e3c06984a3078a4a7445f880b201e130a069d01b1f1a280450f8a710143173474880b10d7205a2042c0270002065c001800d05ae2af43d681170a0220743bc88d911ae0afc20986a700960e7457582090a8e0544050404b8a021eb46788b2f0c35009e0018f33157a02ac0008197001a119c0258c4304ce009c0428a61143a29642e68909122a3a440a680b0804f003456f8a67004e28c470c82f9089227748088f490d06125477b8f6c809741e4539400394822af400181970222012c042d15f010902c67c68e19037502165938f8d1ba606ec558404b9f1a011400088ab08ce298452a89ff1c32406c317838f009629643d085cd228a05a435c8b2501622d42025c8ab02e1000e0018abc804f040c56f400380021ee40cb88ab0f5e119c02280031f1a009c3d08a9f14b229c480d8e1913ba0d345928b51171a1fd426240278f7202ac10c802722be0d3402540838d820b445a9404b9ba63e3405582331562406c7a48f6d0929009e5308a590b9a242413e8914800700040cb80450f721ebc006875f15be2a9453e862b02e62e3426283f70fda28f2000c3f9156a290400080830002009c2918003008a034a013c02700020d941b185230006012c042810f008a12b41a58100810b0114100404b91a6003402540278002009c041c0a5021d009e0678027046901ce3658fa6804f033c00081110f12148c001800d103e009c025808318d61b1c362810f0646119c02284ad06962364538807318c9020e0228a748097011446740278a46000c3658fa7095900060008a408027012c38687c319ae0392000c00115690026131870c8003002427983a3032e1cfc08880030dee119c3c48f8d004e0b446f480d701ce2d344a28085138a03e42f781cb1262069444b8033014a00041d38923197900060008945126224dc4af8ba312fa2d444d48a1d0382004c04180fb17ad03e623386f70746035c07c40fb95da3b4421b4085804e000c279800908ce1bdc08881970e7e0e8c06b80f901ce37a41688f8d16a22fa4070892314da28dc042840081f3248c56640e788ce1bdc0cb873f0746035c80a8abc806717bc01986bf01ce3dc206bcde90f120b447c6881f17761b0446b814d16a22d345d1894513522c944b489c512fa2c9c22581ef0552035c76085870382224c39c8313062e15440fc4027819e2af40708111001213cc001881f1776009c5128b731559009e1d186f708ce289440f88d7029a1e240138cbf155a224c17f8f2903960de2013c81f11ae05347c6802716a22ab43fa8f290896)) (q (ReplayFast.packedGroup 6 0x2de81c89e081170fe45598abd156a02dc0458a7306be01cc399878318923e5c81b8517150e281c1e6841b072e3f3c16340b7956602dc55a40d382fe20d205bc0b715790316000888312320dcc0f680c38fda26b444540b781161bdc81b8a7306be02bc053841e81630004319911f1e6a0aea053c00106e624640538ad3038502be3c187331f2e22ec18f88bc814f000448c83730fda2b4c277408b81160fe2050c00106e62ae42ea87e10fc6159c0d58f0f0a91022e10e8abd156629cc55a83d5010f00a455840858ace16ea041c03506be3ea453190c7060210ac8ca82750ee22eb203bc3d5005228ac5f78a6080db0d7c56e86ad0179018608a8db880bf00345778adb0cbe011633d889a80670f54014400d8616000612e8a4107f2003402f80610002065c0198b350fda01b4022847480db01b455e4061806601b423a8abd08a22114030406d822201b402f83dd0002178445f86811f1a3f3c03ad0b1010501b60678abd08ea00042f0805f02220f7445f8b350fda19dc0198fcf216202c41618ab0808b03c45378845052245dc2d78b88806709741fc8ab5008a290402f83dd000200cc03681970e7e033c088878905a222fc3408a5b1f1a2cd48c9834705f2022c03a87711e8607ac806407596160652019c03304b90186000800d00bb470c14a403387f2017c02e8ab5001a01140678a41156e234c40483dd000217843c482d1117e19ec3408aad1f1a2cd45a88b4d128a022c4b989c5039624c444b8313034a2c2c93b803305a62b5202ecab502220114520805f07ba00042f080cf0f120b4445f867b08ea2ac47c68b3508a21b5404588f316b2426404f8084808b097455e8001150e018403b808700ea011437b805d222a2992030c077000201b4043806100e901761ee800100da1e243078bbb117e108402e407780ee2af2045cca9163e046c5a8407787f200042f083231482044402286f7156a3e3402f8cc300bb2cd42be805c80bf0004543405d87ba3f3c858881f0f120c6402e8e9b05a62b6202ec3191d3632fc44982fd0b0e3124885404584ba2af400085e100ba01d404382ad157a00042f0805d00ea021c52d807704320114030911500be2a42043c001001a121c07e4077801a2af400085e100ba01d42558f8d29d60ab470c86b903762c9c8588a5680eb00040068a4b184a48d2030c001001a49c462e8a9280bb017455e806107f2086423a83a3156a1e44520800107421784191811126ce3e3440f8bbb18d61fd4209833b03c2161c3b68893197e3f1c85880771519018655e83f908ea0e8c55a8a4102222ac402fcbbb18d605347c68e19015e42c4058405d957a017402f800d010e2af202ec05d157a025c03a8111156200340008faf00c20a7446c88d708261a9c1a1808598c6186a03ac06111ae1a9c7bc4061801a3d7202ec00d157a0174043805f801a04b4006805f01e62ac202fc00d158e00047c68ac1151238648589155037501760068abd08fe49e2000c00104b9012e1f687e4804f1b2c2c94013877e09a40d14003846e04ba000c0130006309c000401387f2290400985230002043c85d84ad004e065a01ac42f2135004e55e8a4100ba038400081970026003400186f708ce012c01a8455155a02b455b8bf700ea017a01ac04b0026038402e800d1f76119c1228de900c213941688f8d006a2d4403a8a09144e2a7400880a1011501865638a13161a17bc35e807d05962fdc042404b8002000c37b801301c20174061819708ce11540888f8d00c22ab402f8a251536012c6e98a5a80bf2fd47c684550a2a1eb452d82f922be2c9c6bc8971140e28945a18481014e017c3d181e122f239d405b821f0811018600681111f1a11547dd8001032e000c37b8aad00c2289454d804b07ca32fc4a488bf140e0c3c069404b940e2fd400880c500962d4404540619f1a1eb426980e500c21e8c51240618a2a035c03040e587ca252419388bc80c32fd4030882703cd018621d832308ce319459288d916a220742b68a35295e018206bc1390d8e31ec96640d382361da2045c7d5164a23647c980ec80971b1c025405d94822af4045811100ba003407080030312000406187b7189a0f1494e88bd0fda1f6a045ca41157a0444045800303120384000819700263e3452d82f922be2c9c0618aad17ea2c9451287a3197e2d442b687f5253a22ec33b857510c2207451a82531fd5022e00680e11f760004001808b14e5030e00693c881170df40c48c310e261edc94a929d04161f0c3f38340810b33846324049958e284c1658a66806b00d41688a5d0c9a17bc7c68de9197a44dc5a887d4804f08144a081d31d3e4b92009c0030002004c2918027021e0464042848e804f000445581968027000c00081970026044401380490116294c51c89fd01ca006c50d8fa114762c9c0738b11147e004406980c301061a0406b40e78c661eb408b8aeb118a4b94135929d040d03967d080a51475022e04580498092290206bc0b9117d034e3fb82cf117a09fc70d40c3a102458a024c0010006009c063801302222af47c6800d0092099c52d915f164e374c11e8a07144a2a6c00880c316a203163fa85c9117615e43a740c38faa2c9479e88d6804f2904013808b8222004c55e805d9f1a37a452d8b2722be020a013c0030c6e02ac0098001032e17ec15d819f0a0e) (ReplayFast.packedGroup 6 0x3f604c800f00c2010c41987e10fc601fc76f80eb91ea1df2021c099001e01846db866501ae1fb445d8677001e010c03040d7906627aa04cc0610132018442a80cf018f1d7c5398a5b157a02f618082728167296c11182cc81330004067837300fe1fb440288bb07fa19dc55e808310ea31f447b407f80020dcc04c878d011101f641987b521da356c6498fe107ee3c1c90987d7277e16b420c84b2801f0004451800e80a71fb48ef88b90fde1f8ca208a6704aa0c041d6400f80fa003c84b4051874a0002007c08b0002018403e805100a6003c06780b3184e252c03f80fc8167140499780cf184e211483e894b11ea373a03fc0fb0fde283c56184f714c5014e00680cf02ae40544a5405180fa040c00088a30002119c029800f00a203ac37b80bc80a3018403e80c702e213840284053800201f403f849900c21fb41b986f1117619dc45e83c500ae02cc579858d064243fc14f80530ace1bb2059c0010de20dcc0638abd05ae020c4e3818d179d015e000837300ae02241908567053d0096593802480ff000408d807d023a02cc06b8ab7114601f45398fa100fd035e03e80610a022af40308a7321a6035a03fca83159a2bbc57e8a1914da17bc69682d10c5201fc1808d390c161a04768832f1f1e3f1a059c0011146046c030807d023a119c05984e100a21bdc06380bd94e62af405e8a5b1ee6281a028c06100fa2af453980510a02434c52d40b380fa018408d811d02e203ac03080b30da203b408fc67708f103b6000866f1c6e015407a85610d6903ae539810f01d9014655e8051023e22ec45e8121024629dc500945f14aa29d453c8d1912ae2244075412381da03c47c78fab002e3dcc0dd8a60823f477c3f7811e823b018408d809900fa040a04cc00106e61e3478786ed2a5e521447b90ab041600fc04c815f0321046e000806101760e24044806100fa1e34081cab7045e2af203ec005020604b43f6806100fa046c45e847d0dfe1ecc76a90f90de501f609680610206046c03e85e51626190408e869b0fda20bc3538db5024504b6030812d0206090403e412d800204bc3f6810302361bfc03e885500c21d7c76a86650d3655b445e957108fa1bcc15592931b562ab200cc0010bca1ecc320838d00322ee48fc86f509f604b40338670825f01f42f280610f66357417588330fc63c4c5d7412d99224afc01f411b8206018408d807c82474e14541411b959e046c08eca870d122af208dc7b3175e082c4278c9309f6026408886d10fae090433793bf02661a6a08cc4fb19250446000820506ea212a081c07d00c2309c000806100fa040c0078110822f24640c086d10a2104460888919106607ec3f6869b1176061c33b8511157a29cc5c78a5a82233e742a78dfc820703e4030407d800a01843d9807d0222040c08acd550fda045437f82b900c220cc4438665058a36d471581a8822b2a0ca2f8db4822301f415c80611aaa1fb43d988331b6e47dc4438d9b05e101f600080610f6603e40078109020601f4076808b021f03c455e8f7314b5040e76a806081f300043d983731082324c372884f09f6026437640f1959a2b045618a5d1a760f544a88d191d5a10ac8088b510dc503b650c8a0d13fe31c4504407d95062804a2f8a5514ea235c6808daf103a137c1498d8680c30fe400088a301e2425c07c8061019e119c03e846701e203e403088d301da2adc0818e011012296c180827081db00040c48389120e111c40c8cc480fb405407682d10206380455a8f8f08aa2acc03e8a0681db03c455b407d801a1fbc6968bff1d0e086c3408b4d16a225146bc897b00fa29749a380ec820703c40a18061019e0b4453d8a7923be1ccc69688bd0d0203aa07ec53b158e299c69c8a1281e7252c07980fa81f30fe400088a301e20184067894b01f203ee3ad8ade81f303c403080cf01e719ec23c40f1800a0182076d2290de503ae0068a791f2e40a2074c14f1841018600088a300c1039e0008189071218dc06e403b80761b3489d87248057000448c83730056061c34991b3050a3c3a072c23f15461e9c51740d79f42299a022c00d0089022e451800080db19dc697406187f22af4030806d15ce4fcc5dd93f314f22a3c06b93b7224244647d2406d80c201b453d8a9128d20f3423988bd01ae0f6486c847080db018403687330f063e5c5cb8a7306be00a4045801717e22a1c06bc41b1e21022e5448ac1079a106c7e7816c80c30fe45598abd011601b403080d714f629945648ac481af01841af8a7280c32ad4045806d0e661e0c7cb8c4901ae1bdc53980bd002e43041eb88bf00c2296a06bc7830e663e5c043c08714e502f605b8a5c815f4dcc05e408b95662ad455e8a7300da107c00087830e663e5c0148ab1206e0d7c0578373018a246444182ef05da2b4c1af8783206e1ccc7cb8029015e1fb46248b97155a289400b90c1164a04341eb897f005e22fc2b081150b2a1f84260881d1872235c7a785fd06123cea041c4131e1e131c46d406d87f2022c2fd806d0dee035c5738aef14f2298c04180b788560c0405b8ddc81af2af406b8ab4816f404460380b681af01b437b808b0bf62e5c539835f01ad03860008919070e0bbc23d8ad32086030a06bca5b118e0c0481c904480db2acc55e8ab5011617ec3998783172e3e5c6248a7300da00a453089bd0602)))) (q (q (ReplayFast.packedGroup 6 0xc946b240338052119c019808b160a00f457d867b1bee01143808af7159a2bbc2bb8733009900f656d8a7706a202ca019cabd011600f4007928f00c2021453980d506da28bc0198a2c80c32ac401e8029160a003c1a280610ac220146268e3480c301842b4856700023c3c51486ed1da60d02030c00107fa119c030829f010638dc190952f0d1e069a01ecab1157a000401488a3007a003c1a2809b0ac200b440280a324a9026e0008029114600f40078345013615a42b380010e32028c32986ec81370004051809b0ce638dc8558df10dd9026e38c841707ce04a413685ad0f921faa030c00d0cee0f9c09483d1167d00f6006821906462c14233800f01560dbc4cc899b133e25dc53989511d5a05d460e84951af22d4490783d515cd00a6233800f013600a40308e1f01563cc4050825f00790286515835714c100f6045800100c200a40078e1f01760394539803d15ba2b6c03b8ae4807b00040308029001e387c05d80e5068a29cc55e8e570d4e00f440e80a0807b431c01e88d88143000405080b70016143402f86130c36158404a80c107fa503419087ed035e2b8a05bc0b700bd0186000802914e6003c45180c7017a2af44638060818f38440638a6106b22832063cead12a203541ac8a65018e298a06ac9511d5a284450780c7a30a333a05ecab1157a00044518029017629cc72b86a70d6e02f4063881d218e1ec446c40c78002002c050805f0a1a1584309861b07fa030481740bd816e16b471b841702521a6c92a40b78ad2452c2ae405f8b5a017c71b40a18dba159c2d6894300bf04a46fd403d8d6e1ec2014c001013629cc233800f005200f4451800100be34742098abd00c32f4c558405f80be0214030804506da28da01ec02914e6003c1a28001007a1b7441b85670142250c2d681290d350216515836d141900f6787809f2a5e0adc76982bf04f61752014c00114e6228c01e935d00520212059cadd06522b92014c94b156a2acc55e8ab10ff600a2042c001001e00f438c809f05de0d141fb80850446184c30a85031a4a3e1419c81c504950216000871907ee027c8c380970c72186c28185b700ce4efc3e786b5005a3c4c1ad8902807b1c6404f82ef0f9600f45588b570109027e0008cb10dd902162ed8837111100f601e871907ee186c04f803f0bb620dc042409b82d604240004061942228645068ead065100c601882ab0f0e05da029c00106ea08145df8bdb25ee00741248f84801f003c1fc404980922bf2007c08b001d010e0008373067e2f3c30d8445219100d60008919071203bc0c482e705da0a14250803f02ba1b4406a845b00d64df2011d2f91415003e030800f006a008c0218a73150e520c5594043801a21148438ae91a62055c0294023806a040c0114035800a2af4011800f14e6307c42a80610ebe4f4401a8a87117241dc20d8ebf08e216941518cc0801f003c030802314e6010c55b8fa11579010e61380f2801f010c030810510aa008c007875f01332a6c55e820f1559010e030810510aa010c04c405b80021a6c41987b521da31f46ad8fe1007e01a444740438002016c40283fd0d360184082885500460dcc0218919030e46cc674844510f2126a02dc85500c2041402d8099818e018202dc00100c20414419885500460dcc021891911063ef49fd87e10fc609b402d8c052819010e00780610ebe52cc55e81731561008e0218023212d01c60a380008047033c021800f00c21d7c04c80230fda22f445d83c50cee01c40aa809b00020dcc420858d06420a7c3ec845880e3033c02180230fda22ec33b809900c21d7c04d800125ba1114038409b81661bdc5398abd016e2acc52d8301013502de05e8a668047010c08f80cf0132018403f800f14e6008c55e40b3957a29cc52d80f1021e31c407140998002010c04c87ed093222ec33b8a7301661b2c3c5866f016e476c37640b38002010c0078061019e02643f688bb0cee422409a8a730166055455e80ed06e6020c19e88411f0902ce00080cf0fda22ec33b88bd078a126468a805901661b2c337890301fb015435a409980c2033c021807f013229cc07680b78dee17ec0678a5b016e2af2076c5fb001e076c55e80b30156296c55981e30856075422f8b9a81330184021800f013229cc08f84d900fe1e3406780f501661b2c076866f12064b9408a87e2816702cc55e40f58f1a03d43658a690c6e06243378903109204541b040f58002033c16b85ed03ea0ff4075892d030601ac171813701ea00fa075c00107fa00bc35a82e92722019a04cc0cf036a1b7c26e4043808602643f68d548133048c0308099001e20cc3f087e31dbe03ac03088330246003c3f08edf0ac21f8c3c68043013203f41648a73022a1b4408e4123808629cc09187ed183d048e0308043013203f453986cb10661e343f087e30ac2045408ec66f0cee4f4208acab9022a00bca1082610fae00fa08acab901ea50343e740fd819e0ae410a8d548133010c0308833019e003c6db87b50cca117404c81151b6a1a9c48940cb90661ed448940998f6a20cc3b98fe121da356c78383f724261f5c30a8163277e19bc065871b0325010e067800f00c2026402180fd02362af442a80610ebe296c05e8a728237000440283fd100e1a6c3f6801f019e0dcc01583c9157a22ec06f867715e63ffc041812b0f8d) (q (ReplayFast.packedGroup 6 0x178c703921b1922058422d4041801e008c03b80230066000c020800f068a0f2400082ef0f6a035c34d806b0306170c06c8b8d0d9d00ee55e840d0075010600080030066008c007834501760ea441987b5009a046400082ef0f6a376c1fe80411bda2ebc299822d11120c84034869a809b000417787b51bb60ff4045933b05c23da437a8f13007e00bc0bd8bcb009a13ec3f184db10f61532026c54b10f648da023d22d000100ce007802300660116a5a8a248067003c01180770006008c0078345009a19943da8033012a024450b40338002023400783450082022c0198ab1081a2f4c03e4041800207fc6f5403380020bbc04687b504ae00cc0208b8d007d010602085071fc253bc30d40418002019c9df894b0fad00ce3da8c7c8047003c011834500062d7400d40238006003c978800b0006003c1a2804100461e64019804380061d7c42a8098804700040a0883d0a121b4c679804300463e142ab91b280832af404583f9000601049788b0508ce003c023808501f2011408d807e808f000c0208b0508ce003c1a2879900c2011c46d86a725e21e6400f83c9011220f40438c0500bd021e00086a701be3134044808701b60d048ed85630b59021e00086a700ce4dfc28285630aae0f9c30640478002003c1a28089082654bc5e7820b008e0d02030c0451561011e2828563097e422403f4041957a000c00783450082002c0008ea5189a461c04b841311b61a9c96c40418f6a4c2c17781a0801728941b68a068007000c0058279001d00f61fd835314b500ae2968a988017000c005800f00372a1c1b48a248017000c00d800100560864005800310aa02ac246808b26ba2ad455e8a87156642b4298873318922a6c55686f71b5210b2015c0030056002a00dc00f00362a1a015c00f043207945434029849e2a62005c00f000600a40fe800b001e0494543400b8002003c14b838b057a34740058de31b3a4282014c00300522af4205802b0077105446d402b800200a4007800307f60dac5038ab5031e0af48c38d1d07e20784230878f1b12137c61b8fbe805300a4045821c805300040018ab5157a00a44518ab2805335543fd808680370dac503400387f20004007801b000600ac0148e1f1e6202ec0404029801e000c01480a70056022c503836d145e28b41af8a1e80530c8c015801b015600a455e8ab5155a2a6c35e8040805300ac0148003157a22d433b808b0312246464c86a7001e22ec1a287ed007616142f9403b80020ff48d984af1e1e01ac72e9511064100ae0008003003600a448c800f068a00ac70f8f310176062400f8035803a3c9c25283fd08260c442f18370803b000417382ed003a1c3401a875108b500ae0008003003600a400783450066029c01d802b11460004441891902a6031404d403b801e000c1a28029003600f4015c001006600ac48c82e705da0074386802f0a22045c248803f0ab21c9401d80551ffd00f648c800f068a03140f688bb117a19dc1e2849f08863c3c00e82988067000444189190312327400e872d0f861c341fe82ed01dd007636685528007000400d8029001e228c001801d0066384403093ad008e47ac3f6803c808f0d7c08040338002007400188a3003600a45f984130a262bdc5418a6d159a14d4577401d80060bbc0148919001e0d140198e11008e00742f287cb01350186508835914c9007600080290066011c0018919003a11ec45e83c500c253b2023c00105de24643f691eb003a11ec07086d1018500ce0008003003600a448c800f068a02ec5f98bb307fe0ff43e185e308b61b441378464800700a40018abd0002228c17780c50079000e014801b157a0004007834505de03144418919000622ec45e8677078a116c04f8c80800724645c891eb103a000c00080331232380c6408f0f0d9a011a04dc8bd078a026a04fc6cd1e1d00ce00082ef03122ecc0d887c307f9006e00080291232003c1a280330036387c79880bb0c6e062400f80dd012a033417384a7094a0ff42098311079d006e00080330052246400783451106352405380a30116006c0a9803d0fda031444282e7106e027a00dc0011a92006c319817f1e6a2db405784b10b1e0ff425782132a7902be000863302fe3cd46a4801b16da2464a818c951bfa3c3c76991b3099a1752053ca3706da2862051c0010116029c05881530d9600ac4418919001e0d1445d88bd0cee0f14396809b05ce0bb4242809f005e54bc2ac803b0421026e4469133093d00ce014800f068a00cc026807794b60d64503404d800218dc0c48bf3176601340b0846507fa178c87783ce80c332040c0846505822b82026c001115e2eca019c0331579011e015891700021ad402a866e8067000401482ef11460314019803d91761a045398ab306522ad2019c719013e0bbc0628925117500a642a80290066011c0458001001e3cc470f80bb01ca02bc539803d06ae01dc5314047800200cc01488550432228c02380bb26ba00f45558af715062b945368acd15de13a475683010e661dac44b8f9721d207c43e8403d80022c1405d935d015600f456e8adb14c226f45608a9f116645746d585a50859011e00780c714020d6452a403d800200340579185160a119c00780ab017600f4756920f12a235e47b68999092a0dbc7a4830108563daa01ec00f28be29d40238a7111b6) (ReplayFast.packedGroup 6 0x5dc4264009800600ec00488be8057005400e801910aa011c55e800106ee00ac3af832b013100ae00083770006016c31b838b1d4a025c15e81cf1bfa18648a58b9d1731005600c804d00562af4003851510aa00545898059950e296c7fd8aac802b00040038b1501564a3c02b805b117617ec00a8a8f145a2b9c53192b10db230ac7d48421201644bc4a38305054d00560038b15117e0a0c0558a870db20f841ec8bf1127a524c5179293002a3e2c46c402b809a007400c80030056016455e805ba51e001c02b88bf0a262a1c5598ab507be109401e405980020ddc8c38ea5012e073c0744057950e19fc5128ab3156a3d8c9358318809b000400e800303b200dc3e1870d21f64c62004c3c503b2002401b403b8076000a01bc0370001011e001801d03b2024c36683b2808b28943ce8ab28077000433b803783b20132015c0370001002600483c0803b001c00182b9003a01144a587ed00562af200ecabd003200ec00e8007062900f61f08bf0803b0004001801d006f1ecc01b401d800e4a3c00e800106ee000c80f8b048077001c0128034806f213c2278850803b2a1c5128ab315622ad48aa926b1ec6346401d8bf080330fe402b801d00322af410c8855007a00dc3da8007150e296c2108c67211e1a9c556863712d900f600090e1008e020200cc01d00ae2af40008019091a086442a8037800e2a1c5598a5b156a1b6416c8353006d007655e801d00ae001c15c800312961fb4015c2af0079007600e8abd10aa00aa02bc04507f1014e0cd8ab2809b19cc03c85610665012e3658e36808f00041c690d0808b001c021c043157a00d6001801f006700040ec8032803f000c0ec801f0782101c1de84131812118c46c85ad02ba207401a4043804a2af2020c001038a2672012c00303b238e4012403da6ba52cc5438ab315362ac411d8ab505b234648a9915522ba430401dd517021500d62b487dd008e27ca019c26b154e43ec40287e88057001c10c8a8715662ac452d8353072e2ad43dc8c6d155900760038515043221540c7823102220072012c01f000607641de8413089e236c01f86a70765007e0008003078a43ec45f88050cee290a00eca87157a2acc5588aad156a1acc1cb88db206e11ac2128423131a1c1a003c0011146000c00e8023000e007c1fc400780020e241f580cf17aa1104812951113b20c8424e806b02fa001a00fc001003a008c001801f15a2009455b8029801a289455e8ab3008a0962012c0010046000c00f8ad10dee007423384e1157a2acc0228ab714b634b43f788bd001a009200fc001003a008c001846705ae007c05d800d00060e8c5128ab315362ac423c8ab70f4a1fbc68c8685205222f200fc00107120fac21d849f13b2509a00ec3f90002000c01180f707120fac014801f005600cc0c4891901de52dc2508413087e033400e8513157900ce2338017005b018455e402b8002000c1f594b30a62062448c80e7296e025406640298002000c01180f707120fac05d843b22121e640258e410d363ffc82980be8047029400140178002000c1f581d916762af420984eb11b5003e00083eb078d000e00088a3001e0fe484b800111460fe400780031246000c07980ce801f0014001c00f002e006c00088a30002003c00b8023033a000c014820525ba2efc0288de32446057402992430a164b9a014c02909060dac24440238002228c0078017004600f400190968047005c001802b17b630ec03880178002228c00b800f0016005c007804507f2000c081802d0006008c00783450112249423c402d802e003c00583f9001e00b40018a73002e01341a2841f0112040c2b3807f108e448c21488bd078a015a016c017001e0114001802d002e055455e84e1001e0d14752841311b62364353881d00664be43b940338002000c55e800f068a3a9420988d9156a0b948e6402d8002312c05d4017801e005c03b8001005a1bdc10c8467011a022c1fc800314e62af455b800d1f423eac7c781db08f22a6c55987ef117a0f5c121936110cd005e1fc8abd0002005c0158003005a4b7453984131bce236c3538ab71f4200ca00bc001001a00ac6f38597064600b410c8467001e02ac6a4836f1332000c5398abd156e3eac6bc8017155900ce000878b0ace1a4c3e180fd0b5900b600088a308ce0864019802d006a000c0ed803b157a29cc52d8ddd0a7651949b687ef115a2ac2016c033001e01dc1fc8001000600d401580330206010401687ed1c060162016c561005a2a043f08677103a02a2020c00107fa137402c813501ea03ac0998129205e0d2201ac0010066003c05d8076806700040158003157a228c96e92f50826236c46c881d0066105429d936d049a34b433b808280674be498e402b8002228c011c41f0007003c019802300061bfc015803500822c540ce80190086236c35380ca8083003c58a81b903390066000956d0d36006201ac00f004600cc0158003057226ec01a800f162a06740078345106600043da8fe11ab6019c02084051c0e34d419040418f6a010402d888480832a842f34035801e2c540ce87b9137500ce00080330046003c0208e1f0176017c0c48919003e3cc41a280430069017e0208023001e29cc019804d81423cc452d83571821010601980230006003c1a2804100ee000448c82ef0f6a02345f98bb307fa))) (q (q (ReplayFast.packedGroup 6 0x21543af82191b6e19940ce801515662a1c52d801900b20b64788876f1daa224c1818305153643a4038806e802b0024009c6651b6e00d2007c007001201dc42a875f000620cc1cd800f002600540328abc8027119c0148016801f008c0048833000e119c001800f1daa00a454d86f700162af45038a2500261fb434d88bd1176043433f8c750105004e01e837f22ee004a004c02d0042033c004800700720a5c83d88bb117a37dc33f8681150e2adc5038ab3156a28941ef8e871aea35dc10d8b51128a489428e8b2512ba18c40b380628073033c49180f2805b0014010c41f0012001c0108455005a02b455e8039140e2acc55a8a25155a119c81b803b026100e6003845500060e8c5038abd156608ec55a8aad19ea4574165816e805b010c00181d9000e0084004803d09ce4bcc03e86a70826236c52d8a3715ee286456681eb039900860048021005a00ec45d88bf05062a1c1f08ab3156a00e455e403b80ae2af2016c0430043000c0048467001e00a4010801b117622fc3f6828301a600242338029000e08f40a98a07044e002c55e8ab3156a289454d81391f52004405c90c08053001c145802c8043000c0078467000e19dc010867b0cfe1a04503800b157a2acc55a8a251232070c0148a9a80731b645f840299ec6020a004c009004600140678219000e000c5438a07156e41ec559823b156a0dac1688d2d168e1a0410d88bd1f2e3a1c1e28b4d16a201c46bc81990272225c03d8b59015a335452d4009883e21540118219000e281c5438abd1566002455a401d800e281c0108a871562367c55e401b887a09a403f400986d60e5a003c3f90116001c0048662800f001c0458ab2800f00ec0038029008e2a1c00d8a5b06a622ec340804105a222f41ef893712ea25145d8897b16a22d3400e80ad00721bdc055802f19fe0b4c6bb859d0b9e1074312847702ee04f435f8608805f22f41ef8353105a225c80c90011cee45d200dc0070012000c0258abd011600ec0208007008e1af4559802f003600360068a24805f00bc5fc8066808f0074556403b801200ec023808b09c1011e01d80390dee001c0208047117622f40908a87144a2b5c1ef8e9a808f010400e80070076011c58a80cf0fee1fd45438aad157a296c21090b117ea36a47888b52808f022c001802f012e026c020803b00721bdc0038a87144a2acc45d88bd05b22b5c18f403b8012022c3318041005200ec04582190072033c00e86f7000e2a1c5568ab3157a296c00c835311762e6c45e82d911b236a418f87d50af225e4026874c807700bc001803900ce1134227809b117619dc03c402f811600ec0238029003a00e437b80070012000c04380410112012c45d802f0cfe1a0454382d3009e2ab455a8ab314b6219c41080ff0b9d012e228806b16b2017201dc0290432022c025803b0131012e00e8009000e000c04a8451075e01ac5ac8294808f002404581428083002455b402981160242013c6d900e9007604580390c6e00240018027003a01040238ab70e3e00a2023c027001201040038ab704321d7c00e80390c6e000c5438a5b15660d4c042871f1579010600e802700721bdc0038009028602440208b1511762a1c0178ab7156608ec55a82d31aee1d1ca658e87044a14747eb4041812200740138219007722ec017c0090286001c33f8681150e2adc52d8ab304762ad41a98b471f2e3a1c5a88071083a2e6a00ec0390006007402f8ea5039e18f461040278006001c01c80271176002401c8073019e001c1dc86cb000618dc33b804b11c21cac39381850b02169c02d802f007e096c1dd9353028a00ec94b4027819e1fb40138263008e16ca01cc08b001203cc04580911176033c55e804100722ab48b080070032236a01cc0090cee024400380cf000601040468093117a0f14068803904d221248e181df26a60bea049c6770122000c04680d1117a09a442483c5010209ec3e983c08123002483d4041811602340488041015a0084004800700060a240498abd129622fc4f380fa8083022c001808d012e001c020809100120a240498abd144a138404d88bd11762adc55681211562001c3598bfd150e338421283df0ddd026e3f682b2812f113c0354091803a000c02f8ea5012e073c864841308a2186c5ec8abc8083023400e800300ce01a48e28205082611442278abd007e236440e877d0a0a01041a0408d811602640468b050012252c04880fa8133033c04ac08b0111024e22882f71a6601ac75540918012000c1d1867b092e37dc6288107117e1aa42f7811312de0a0c32d8571126d0236045800700120a2400184530113002420f40878012033c20f4009800a0022006c00d04b1021600681f6810700341104001897a0002040c0c9000101fe812800080fb2cec0004063801a018a03bc09d000101c6006944280d721440004069977e0002033d2dd00010186933800080bf461c000405ba1f60002026c00d037d011e1f98000807b0fac000403b8392000201bc1c5000100ae1ba8000803b0ddc0004019835a2a1a00ac70d006d002604583f9157a001c00c8015029600ac58a801d0dee000c004803b117e22ec1e287ed050600f4419837f077a104c643908f14d62ab201ecab3000e2a1c55a86d9007900ee00380ab0d022a1c33f8ab314b60b6436c8937169a1084633897511b2) (ReplayFast.packedGroup 4 0x560018007048e023c75582b30ace16ac2da84030b2212ea000c01700060044004800f007a006c00087ed117619dc03c8abd05ae005200bc00900060044003800f0032005c83d88bd11760f1433b80d1109209a420387eb03be3e0c3358c6102a9005e001800920f622ec33b80b501a1004601180070012003c00b83b9003a007c83d8049002222f484f83df004e2af200fc0030012007c007800700ee005c01183b9003a008445d8677028a00963538a87157a2ab452d86a1140d0086007907a803f00dc522401d840a000c003802b00d2019c22791c5007e42ac02892e725ca526c1148edf0b52448c2d6818b1295005e00b80070046067410c800f00121d7c00e8abd15662adc0428a5a803b0024001907b117a22ec1e2867701a2212410182690102101c97b87d28033006c000806d01a1005e0048003005608148e281cf1085005600180070036000409384990d4e091c7558e5111b636cc6b64011800e2a645018a5705962a22007c00f10aa00243af800700ee005414b8017003a281c37b8abd1566289454381b705b21b645568ed51536004484f8019117622f433f8b51128a25cc4ae806308d211bc46c8031252500663fc801107b225144e6895d215e018c3a2918b08da436200bc003001e00cc55e8025003d00560038009001e)) (q (ReplayFast.packedGroup 3 0x2c00380090002033c469875f007241ec5438a0715662adc23c88bd07c20f7c1b582d10cf62d444f68003144a35dc6dd859d10621d849124003800e22f41f08a0706d6033c16883df128a25ec5a88981169a0f144a58003043200340568aad061a00bc52d400d8006086442286d516fe33544e88a5b1e0e20b4183400b800a0006008800f000e00040058abd1566003455b40018022001c004800f002e000400a839f004222ec33b800700ee009400180070cde049c71b8055201e158403083da802b000c004907b117a22ec1e28677003200543c5839300f100560018247011e00540aa84d6803305144a192fd1c81) (ReplayFast.packedGroup 1 0x9741fc808b0006011400040038116000c33180008007022c00280070046000c00086651b6e016476a8052800f008c009800381160874000c08b07f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h42 h58 h59 h61 h64 h106 h117 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2780 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z4018,Z929,Z929⟩,Z1520,Z2183⟩,⟨⟨Z487,Z2903,Z487,Z487⟩,⟨(R u6 Z1076 6),Z4088,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1619,Z2339⟩,⟨⟨Z622,Z3297,Z622,Z622⟩,⟨(R u57 Z1229 57),Z4166,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1780,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z775,Z3500,Z775,Z775⟩,Z1409,(R u70 Z1935 70),Z2648⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2812,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z973 u148 148),Z4035,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1541,Z2229⟩,⟨⟨(R Z521 u67 67),(R u122 (R u121 Z2979 121) 122),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1636,(R Z2378 u106 106)⟩,⟨⟨(R u6 Z653 6),Z3314,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1316 u89 89),(R Z1822 u164 164),Z2477⟩,⟨⟨(R u1 Z808 1),Z3598,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1427,(R u7 Z1976 7),Z2664⟩⟩,⟨⟨⟨Z368,Z2840,Z368,Z368⟩,⟨Z993,(R (R Z4052 u42 42) u106 106),Z993,Z993⟩,Z1564,Z2267⟩,⟨⟨Z557,(R (R (R Z3184 u58 58) u64 64) u190 190),Z557,Z557⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1693,Z2396⟩,⟨⟨(R u7 Z695 7),Z3372,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1373 u123 123),Z1845,Z2548⟩,⟨⟨(R Z868 u2 2),Z3645,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R Z1479 u89 89) u125 125),Z2016,Z2686⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R (R Z2880 u64 64) u184 184),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u117 Z1037 117),Z4069,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1584,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z580,Z3245,Z580,Z580⟩,⟨Z1193,Z4144,Z1193,Z1193⟩,Z1748,Z2421⟩,⟨⟨(R u71 Z732 71),Z3422,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1389,(R u117 Z1886 117),Z2601⟩,⟨⟨Z898,Z3757,Z898,Z898⟩,Z1497,Z2049,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2784 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z4022,Z937,Z937⟩,Z1529,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R Z496 u3 3),Z2908,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1091 70),Z4092,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1623,(R Z2352 u42 42)⟩,⟨⟨(R Z630 u69 69),Z3301,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u57 Z1235 57),Z1789,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z784,Z3519,Z784,Z784⟩,Z1413,(R u70 Z1944 70),Z2652⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2823,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z4039,Z978,Z978⟩,Z1546,Z2233⟩,⟨⟨(R Z526 u67 67),(R u122 Z3089 122),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1640,Z2383⟩,⟨⟨(R u70 Z668 70),Z3318,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1336,Z1826,Z2483⟩,⟨⟨(R u65 Z824 65),Z3608,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1434,(R u71 Z1991 71),Z2674⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u117 Z2845 117),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z998,Z4056,Z998,Z998⟩,Z1569,(R Z2272 u106 106)⟩,⟨⟨Z564,Z3198,Z564,Z564⟩,⟨Z1170,Z4129,Z1170,Z1170⟩,(R (R Z1715 u2 2) u42 42),Z2404⟩,⟨⟨(R u7 Z703 7),Z3378,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1377,Z1849,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z876,Z3670,Z876,Z876⟩,Z1483,Z2023,Z2691⟩⟩,⟨⟨⟨Z453,Z2887,Z453,Z453⟩,⟨(R u117 Z1045 117),Z4074,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1590,Z2311⟩,⟨⟨Z596,(R (R Z3258 u123 123) u125 125),Z596,Z596⟩,⟨Z1200,Z4149,Z1200,Z1200⟩,Z1754,Z2427⟩,⟨⟨Z746,Z3441,Z746,Z746⟩,Z1393,(R u117 Z1895 117),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z905,Z3817,Z905,Z905⟩,Z1505,(R Z2060 u72 72),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u117 Z2788 117),Z161,Z161⟩,⟨(R Z947 u67 67),Z4026,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1533,Z2214⟩,⟨⟨Z504,(R u57 Z2926 57),Z504,Z504⟩,⟨(R u70 Z1099 70),Z4096,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1627,Z2358⟩,⟨⟨(R u6 Z638 6),Z3306,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1286,(R Z1797 u67 67),Z2469⟩,⟨⟨(R Z790 u72 72),Z3545,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1418,(R u70 Z1950 70),Z2656⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2832 u53 53),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z4044,Z982,Z982⟩,Z1552,Z2243⟩,⟨⟨Z538,(R u122 Z3093 122),Z538,Z538⟩,⟨(R u71 Z1142 71),(R (R Z4115 u42 42) u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u1 Z1653 1),Z2387⟩,⟨⟨(R u70 Z676 70),Z3323,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1346 u59 59) u155 155),Z1831,Z2487⟩,⟨⟨Z847,Z3613,Z847,Z847⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z1999 71),Z2678⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2850,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,Z1573,Z2277⟩,⟨⟨Z569,(R Z3208 u125 125),Z569,Z569⟩,⟨Z1178,Z4133,Z1178,Z1178⟩,Z1725,Z2412⟩,⟨⟨(R u71 Z717 71),Z3385,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1381,(R (R Z1875 u5 5) u53 53),Z2579⟩,⟨⟨Z884,Z3696,Z884,Z884⟩,Z1487,(R Z2034 u8 8),Z2695⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z2893,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1609 u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨Z607,(R Z3262 u123 123),Z607,Z607⟩,⟨(R Z1210 u72 72),Z4154,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1768 u3 3),Z2432⟩,⟨⟨Z755,Z3469,Z755,Z755⟩,Z1400,(R u6 Z1915 6),Z2639⟩,⟨⟨Z913,Z3824,Z913,Z913⟩,Z1511,(R u57 Z2078 57),Z2765⟩⟩⟩,⟨⟨⟨⟨Z187,Z2794,Z187,Z187⟩,⟨Z951,Z4031,Z951,Z951⟩,Z1537,(R Z2221 u123 123)⟩,⟨⟨Z512,(R u122 (R u121 Z2973 121) 122),Z512,Z512⟩,⟨Z1105,Z4101,Z1105,Z1105⟩,Z1632,Z2369⟩,⟨⟨(R u6 Z647 6),Z3310,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1294 u58 58) u154 154),Z1803,Z2473⟩,⟨⟨(R u1 Z800 1),Z3581,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1423,(R u7 Z1965 7),Z2660⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u117 Z2836 117),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z4048,Z986,Z986⟩,Z1560,Z2257⟩,⟨⟨(R Z553 u140 140),Z3178,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1150 71),(R (R Z4120 u42 42) u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1670 65),Z2392⟩,⟨⟨Z686,Z3328,Z686,Z686⟩,Z1365,Z1837,(R u57 Z2502 57)⟩,⟨⟨Z858,Z3639,Z858,Z858⟩,Z1468,(R u71 Z2004 71),Z2682⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2862,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4065,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1579,Z2289⟩,⟨⟨Z576,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z576,Z576⟩,⟨(R Z1187 u8 8),Z4139,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1743 u66 66) u106 106),Z2416⟩,⟨⟨(R u71 Z726 71),Z3412,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1385,Z1880,(R u122 Z2585 122)⟩,⟨⟨(R Z894 u66 66),Z3749,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1492,Z2042,(R u117 Z2729 117)⟩⟩,⟨⟨⟨Z478,Z2898,Z478,Z478⟩,⟨(R u6 Z1069 6),Z4083,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1613 u64 64) u160 160),Z2331⟩,⟨⟨Z613,Z3293,Z613,Z613⟩,⟨(R u57 Z1220 57),Z4162,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1774,Z2437⟩,⟨⟨(R Z763 u8 8),Z3489,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1405,(R u6 Z1923 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z924 u3 3),Z3868,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1516,(R Z2086 u42 42),Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2781 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z4019,Z931,Z931⟩,Z1522,Z2185⟩,⟨⟨Z490,Z2904,Z490,Z490⟩,⟨(R u6 Z1077 6),Z4089,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1620,Z2343⟩,⟨⟨Z625,Z3298,Z625,Z625⟩,⟨(R u57 Z1231 57),Z4167,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1783,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z777,Z3501,Z777,Z777⟩,Z1410,(R u70 Z1938 70),Z2649⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2813,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u148 148),Z4036,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1543,Z2230⟩,⟨⟨(R Z522 u67 67),(R u122 (R u121 Z2981 121) 122),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1637,(R Z2380 u106 106)⟩,⟨⟨(R u70 Z661 70),Z3315,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1322,(R Z1823 u164 164),Z2479⟩,⟨⟨(R u1 Z811 1),Z3599,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1428,(R u7 Z1977 7),Z2665⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2841,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z995,Z4053,Z995,Z995⟩,Z1565,Z2268⟩,⟨⟨Z558,(R u122 Z3195 122),Z558,Z558⟩,⟨Z1158,Z4125,Z1158,Z1158⟩,Z1696,Z2398⟩,⟨⟨(R u7 Z697 7),Z3373,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1374 u89 89) u123 123),Z1846,Z2551⟩,⟨⟨Z872,Z3651,Z872,Z872⟩,(R (R Z1480 u89 89) u125 125),Z2017,Z2688⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),(R (R Z2881 u64 64) u184 184),(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,⟨(R u117 Z1039 117),Z4070,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1585,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z586,Z3246,Z586,Z586⟩,⟨Z1194,Z4145,Z1194,Z1194⟩,Z1749,Z2422⟩,⟨⟨Z735,Z3424,Z735,Z735⟩,Z1390,Z1889,Z2607⟩,⟨⟨Z900,Z3767,Z900,Z900⟩,Z1499,Z2051,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2785 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z4023,Z939,Z939⟩,Z1530,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R Z500 u3 3),Z2909,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u70 Z1093 70),Z4093,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1624,(R Z2354 u42 42)⟩,⟨⟨(R Z632 u69 69),Z3303,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1269,(R Z1794 u67 67),Z2463⟩,⟨⟨(R Z786 u72 72),Z3521,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1414,(R u70 Z1946 70),Z2653⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2824,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z4040,Z979,Z979⟩,Z1547,Z2240⟩,⟨⟨Z527,(R u122 Z3090 122),Z527,Z527⟩,⟨(R u7 Z1129 7),Z4112,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1644 1),Z2384⟩,⟨⟨(R u70 Z670 70),Z3319,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1339,Z1827,Z2484⟩,⟨⟨(R u65 Z830 65),Z3609,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1449 u157 157),(R u71 Z1993 71),Z2675⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u117 Z2846 117),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z999,Z4057,Z999,Z999⟩,Z1570,(R Z2273 u106 106)⟩,⟨⟨Z566,(R u122 Z3201 122),Z566,Z566⟩,⟨Z1172,Z4130,Z1172,Z1172⟩,(R (R Z1718 u2 2) u42 42),Z2409⟩,⟨⟨(R u7 Z704 7),Z3380,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1378,Z1850,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z878,Z3689,Z878,Z878⟩,Z1484,Z2025,Z2692⟩⟩,⟨⟨⟨Z459,Z2890,Z459,Z459⟩,⟨(R u117 Z1048 117),Z4075,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1593,Z2317⟩,⟨⟨Z599,(R (R Z3259 u123 123) u125 125),Z599,Z599⟩,⟨Z1202,Z4150,Z1202,Z1202⟩,Z1758,Z2429⟩,⟨⟨Z749,Z3443,Z749,Z749⟩,Z1394,(R Z1900 u69 69),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z907,Z3818,Z907,Z907⟩,Z1508,(R Z2061 u72 72),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2791,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z948 u67 67),Z4028,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1534,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z506,(R u57 Z2927 57),Z506,Z506⟩,⟨(R u70 Z1100 70),Z4098,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1628,Z2359⟩,⟨⟨(R u6 Z641 6),Z3307,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1291 u58 58) u154 154),(R Z1798 u67 67),Z2470⟩,⟨⟨(R Z791 u72 72),Z3546,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1419,(R u70 Z1951 70),Z2657⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u117 Z2833 117),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z983,Z4045,Z983,Z983⟩,Z1553,Z2254⟩,⟨⟨(R Z550 u140 140),Z3095,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1144 71),(R (R Z4116 u42 42) u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1655 1),Z2388⟩,⟨⟨(R u70 Z677 70),Z3324,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1347 u59 59) u155 155),Z1832,(R u57 Z2490 57)⟩,⟨⟨Z849,Z3632,Z849,Z849⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2000 71),Z2679⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2857,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,Z1575,Z2280⟩,⟨⟨Z570,Z3211,Z570,Z570⟩,⟨Z1181,Z4136,Z1181,Z1181⟩,Z1731,Z2413⟩,⟨⟨(R u71 Z720 71),Z3386,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1382,(R (R Z1876 u5 5) u53 53),(R u122 Z2581 122)⟩,⟨⟨Z886,Z3703,Z886,Z886⟩,Z1488,(R Z2035 u8 8),Z2697⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z2895,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R u6 Z1063 6),(R (R Z4079 u42 42) u106 106),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z609,(R (R Z3263 u123 123) u125 125),Z609,Z609⟩,⟨(R Z1212 u72 72),Z4155,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R Z1769 u3 3),Z2433⟩,⟨⟨Z758,Z3470,Z758,Z758⟩,Z1402,(R u6 Z1918 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z916,Z3825,Z916,Z916⟩,Z1512,(R u57 Z2080 57),Z2766⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2805,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z952,Z4032,Z952,Z952⟩,Z1538,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z513,(R u122 (R u121 Z2974 121) 122),Z513,Z513⟩,⟨Z1110,(R (R Z4102 u42 42) u106 106),Z1110,Z1110⟩,Z1633,Z2371⟩,⟨⟨(R u6 Z648 6),Z3311,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1295 u58 58) u154 154),Z1806,Z2474⟩,⟨⟨(R u1 Z802 1),Z3582,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1424,(R u7 Z1967 7),Z2661⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2837,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,Z4049,Z989,Z989⟩,Z1561,Z2258⟩,⟨⟨Z554,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z554,Z554⟩,⟨(R u71 Z1152 71),(R (R Z4121 u42 42) u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1673 65),Z2393⟩,⟨⟨(R u7 Z688 7),Z3351,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1370 u89 89) u123 123),Z1839,(R u57 Z2503 57)⟩,⟨⟨Z860,Z3641,Z860,Z860⟩,(R (R Z1476 u89 89) u125 125),Z2005,Z2683⟩⟩,⟨⟨⟨Z421,Z2863,Z421,Z421⟩,⟨Z1032,(R (R Z4066 u42 42) u106 106),Z1032,Z1032⟩,Z1581,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z577,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z577,Z577⟩,⟨(R Z1189 u8 8),Z4140,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R (R Z1744 u66 66) u106 106),Z2418⟩,⟨⟨(R u71 Z727 71),Z3413,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1386,(R u117 Z1881 117),(R u122 Z2587 122)⟩,⟨⟨(R Z895 u66 66),Z3752,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1493,Z2043,(R u117 Z2730 117)⟩⟩,⟨⟨⟨Z480,Z2899,Z480,Z480⟩,⟨(R u6 Z1071 6),Z4084,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1615,Z2332⟩,⟨⟨Z616,Z3294,Z616,Z616⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1775,Z2439⟩,⟨⟨Z768,Z3491,Z768,Z768⟩,Z1406,(R u6 Z1924 6),(R Z2645 u123 123)⟩,⟨⟨Z925,Z4015,Z925,Z925⟩,Z1517,Z2170,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u117 Z2782 117),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z933,Z4020,Z933,Z933⟩,Z1523,Z2188⟩,⟨⟨Z493,Z2906,Z493,Z493⟩,⟨(R u70 Z1086 70),Z4090,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1621,Z2345⟩,⟨⟨(R Z627 u69 69),Z3299,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u57 Z1232 57),Z1784,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z778,Z3505,Z778,Z778⟩,Z1411,(R u70 Z1940 70),Z2650⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2814,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u148 148),(R (R Z4037 u42 42) u106 106),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1544,Z2231⟩,⟨⟨(R Z524 u67 67),(R u122 (R Z2998 u106 106) 122),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u7 Z1124 7),Z4109,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1638,(R Z2381 u106 106)⟩,⟨⟨(R u70 Z664 70),Z3316,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1328,(R Z1824 u164 164),Z2480⟩,⟨⟨(R Z814 u145 145),Z3602,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1430,(R u7 Z1978 7),Z2666⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u117 Z2843 117),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z996,Z4054,Z996,Z996⟩,Z1566,Z2269⟩,⟨⟨Z560,(R u122 Z3196 122),Z560,Z560⟩,⟨Z1163,Z4126,Z1163,Z1163⟩,Z1699,Z2399⟩,⟨⟨(R u7 Z700 7),Z3375,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1375,Z1847,Z2560⟩,⟨⟨Z873,Z3661,Z873,Z873⟩,Z1481,Z2019,Z2689⟩⟩,⟨⟨⟨Z448,(R (R Z2884 u64 64) u184 184),Z448,Z448⟩,⟨Z1041,Z4071,Z1041,Z1041⟩,Z1586,Z2304⟩,⟨⟨Z590,Z3247,Z590,Z590⟩,⟨Z1196,Z4146,Z1196,Z1196⟩,Z1751,Z2424⟩,⟨⟨Z739,Z3425,Z739,Z739⟩,Z1391,(R u117 Z1890 117),Z2613⟩,⟨⟨Z902,Z3811,Z902,Z902⟩,Z1500,Z2054,(R u117 (R Z2749 u113 113) 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u117 Z2786 117),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z942,Z4024,Z942,Z942⟩,Z1531,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨Z501,Z2910,Z501,Z501⟩,⟨(R u70 Z1095 70),Z4094,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1625,(R Z2355 u42 42)⟩,⟨⟨Z633,Z3304,Z633,Z633⟩,Z1274,(R Z1795 u67 67),Z2465⟩,⟨⟨(R Z787 u72 72),Z3522,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1415,(R u70 Z1947 70),Z2654⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2829 u53 53),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z4041,Z980,Z980⟩,Z1549,Z2241⟩,⟨⟨Z529,(R u122 Z3091 122),Z529,Z529⟩,⟨(R u7 Z1130 7),(R (R Z4113 u42 42) u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1647 1),Z2385⟩,⟨⟨(R u70 Z673 70),Z3320,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1344 u59 59) u155 155),Z1828,Z2485⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3610,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1994 71),Z2676⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u117 Z2847 117),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1000,Z4059,Z1000,Z1000⟩,Z1571,(R Z2275 u106 106)⟩,⟨⟨Z567,(R u122 Z3202 122),Z567,Z567⟩,⟨Z1174,Z4131,Z1174,Z1174⟩,Z1720,Z2410⟩,⟨⟨(R u7 Z706 7),Z3382,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1379,Z1851,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z880,Z3690,Z880,Z880⟩,Z1485,Z2028,Z2693⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z2891,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R Z1051 u69 69),Z4076,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1595,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z601 u5 5),(R (R Z3260 u123 123) u125 125),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1204,Z4151,Z1204,Z1204⟩,Z1760,Z2430⟩,⟨⟨Z751,Z3445,Z751,Z751⟩,Z1395,Z1905,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z909,Z3820,Z909,Z909⟩,Z1509,(R Z2062 u72 72),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2792,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z949 u67 67),Z4029,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1535,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z507,(R u57 Z2928 57),Z507,Z507⟩,⟨(R u70 Z1102 70),Z4099,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1629,Z2363⟩,⟨⟨(R u6 Z642 6),Z3308,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1292 u58 58) u154 154),Z1799,Z2471⟩,⟨⟨(R u1 Z795 1),Z3547,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1420,Z1952,Z2658⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u117 Z2834 117),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z4046,Z984,Z984⟩,Z1555,Z2255⟩,⟨⟨(R Z551 u140 140),(R Z3103 u123 123),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1146 71),(R (R Z4117 u42 42) u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1656 1),Z2389⟩,⟨⟨(R u70 Z679 70),Z3325,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1348 u59 59) u155 155),Z1833,(R u57 Z2496 57)⟩,⟨⟨Z854,Z3633,Z854,Z854⟩,Z1456,(R u71 Z2002 71),Z2680⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2859,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1004,Z4063,Z1004,Z1004⟩,Z1576,Z2281⟩,⟨⟨Z574,Z3231,Z574,Z574⟩,⟨(R Z1184 u8 8),Z4137,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R (R Z1741 u66 66) u106 106),Z2414⟩,⟨⟨(R u71 Z721 71),Z3388,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1383,(R (R Z1878 u5 5) u53 53),(R u122 Z2582 122)⟩,⟨⟨Z889,Z3743,Z889,Z889⟩,Z1490,Z2038,Z2698⟩⟩,⟨⟨⟨Z474,Z2896,Z474,Z474⟩,⟨(R u6 Z1065 6),Z4080,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z610,Z3291,Z610,Z610⟩,⟨(R Z1213 u72 72),Z4156,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1772 u3 3),Z2434⟩,⟨⟨(R Z760 u8 8),Z3472,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1403,(R u6 Z1920 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z919 u3 3),Z3854,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1513,(R u57 Z2081 57),Z2767⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2806,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z953,Z4033,Z953,Z953⟩,Z1539,Z2223⟩,⟨⟨Z516,(R u122 (R u121 Z2976 121) 122),Z516,Z516⟩,⟨(R u7 Z1113 7),Z4103,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1634,(R Z2376 u106 106)⟩,⟨⟨(R u6 Z650 6),Z3312,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1312,Z1812,Z2475⟩,⟨⟨(R u1 Z804 1),Z3585,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1425,(R u7 Z1968 7),Z2662⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2838,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z4050,Z990,Z990⟩,Z1562,Z2259⟩,⟨⟨Z555,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z555,Z555⟩,⟨(R u71 Z1153 71),(R (R Z4122 u42 42) u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨(R u7 Z691 7),Z3352,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1371 u89 89) u123 123),Z1842,(R Z2511 u53 53)⟩,⟨⟨Z863,Z3642,Z863,Z863⟩,(R (R Z1477 u89 89) u125 125),Z2011,Z2684⟩⟩,⟨⟨⟨Z424,Z2869,Z424,Z424⟩,⟨(R u117 Z1034 117),Z4067,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1582,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z578,(R (R (R Z3236 u59 59) u64 64) u191 191),Z578,Z578⟩,⟨Z1190,Z4141,Z1190,Z1190⟩,(R (R Z1745 u66 66) u106 106),Z2419⟩,⟨⟨(R u71 Z729 71),Z3415,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1387,Z1883,(R Z2590 u113 113)⟩,⟨⟨(R Z896 u66 66),Z3754,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1494,Z2045,(R u117 Z2736 117)⟩⟩,⟨⟨⟨Z481,Z2900,Z481,Z481⟩,⟨(R u6 Z1073 6),Z4086,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1616,Z2333⟩,⟨⟨Z618,Z3295,Z618,Z618⟩,⟨(R u57 Z1225 57),Z4164,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1777,Z2440⟩,⟨⟨Z771,Z3495,Z771,Z771⟩,Z1407,(R u6 Z1925 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z926,Z4016,Z926,Z926⟩,Z1518,Z2175,(R Z2776 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2783 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z4021 u42 42) u106 106),Z935,Z935⟩,Z1528,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R Z495 u3 3),Z2907,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1089 70),(R (R Z4091 u42 42) u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1622,(R Z2351 u42 42)⟩,⟨⟨(R Z628 u69 69),Z3300,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u57 Z1234 57),Z1786,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z781,Z3517,Z781,Z781⟩,Z1412,(R u70 Z1941 70),Z2651⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2815,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z977 u148 148),Z4038,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1545,Z2232⟩,⟨⟨(R Z525 u67 67),Z3052,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1639,Z2382⟩,⟨⟨(R u70 Z667 70),Z3317,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1333,(R Z1825 u164 164),Z2482⟩,⟨⟨(R u65 Z821 65),Z3606,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1431,(R u71 Z1988 71),Z2667⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u117 Z2844 117),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z997,Z4055,Z997,Z997⟩,Z1567,(R Z2270 u106 106)⟩,⟨⟨Z561,(R u122 Z3197 122),Z561,Z561⟩,⟨Z1168,Z4128,Z1168,Z1168⟩,Z1705,Z2401⟩,⟨⟨(R u7 Z701 7),Z3376,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1376,Z1848,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z875,Z3663,Z875,Z875⟩,Z1482,Z2022,Z2690⟩⟩,⟨⟨⟨Z450,(R (R Z2885 u64 64) u184 184),Z450,Z450⟩,⟨(R u117 Z1043 117),Z4073,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1587,Z2306⟩,⟨⟨Z593,Z3257,Z593,Z593⟩,⟨Z1198,Z4147,Z1198,Z1198⟩,Z1752,Z2425⟩,⟨⟨Z745,Z3427,Z745,Z745⟩,Z1392,(R u117 Z1892 117),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z903,Z3816,Z903,Z903⟩,Z1502,(R Z2059 u72 72),(R (R u117 Z2750 117) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u117 Z2787 117),Z141,Z141⟩,⟨(R Z945 u67 67),Z4025,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1532,Z2205⟩,⟨⟨Z503,Z2911,Z503,Z503⟩,⟨(R u70 Z1097 70),Z4095,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1626,Z2357⟩,⟨⟨(R u6 Z635 6),Z3305,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1277,(R Z1796 u67 67),Z2468⟩,⟨⟨(R Z789 u72 72),Z3524,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1417,(R u70 Z1949 70),Z2655⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2830 u53 53),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z981,Z4042,Z981,Z981⟩,Z1550,Z2242⟩,⟨⟨Z532,(R u122 Z3092 122),Z532,Z532⟩,⟨(R u71 Z1139 71),(R (R Z4114 u42 42) u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u1 Z1649 1),Z2386⟩,⟨⟨(R u70 Z674 70),Z3321,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1345 u59 59) u155 155),Z1830,Z2486⟩,⟨⟨Z845,Z3611,Z845,Z845⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z1997 71),Z2677⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2849,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,Z1572,Z2276⟩,⟨⟨Z568,(R u122 Z3203 122),Z568,Z568⟩,⟨Z1176,Z4132,Z1176,Z1176⟩,Z1722,Z2411⟩,⟨⟨(R u71 Z714 71),Z3384,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1380,Z1852,(R u122 Z2578 122)⟩,⟨⟨Z882,Z3694,Z882,Z882⟩,Z1486,(R Z2033 u8 8),Z2694⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z2892,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,⟨Z1057,Z4077,Z1057,Z1057⟩,Z1601,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z602 u5 5),(R Z3261 u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1207,Z4152,Z1207,Z1207⟩,Z1763,Z2431⟩,⟨⟨Z752,Z3446,Z752,Z752⟩,Z1396,(R u6 Z1912 6),Z2626⟩,⟨⟨Z911,Z3823,Z911,Z911⟩,Z1510,(R u57 Z2076 57),Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2793,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z950 u67 67),Z4030,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1536,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z510,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z510,Z510⟩,⟨(R u70 Z1103 70),Z4100,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1631,Z2365⟩,⟨⟨(R u6 Z644 6),Z3309,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1293 u58 58) u154 154),Z1800,Z2472⟩,⟨⟨(R u1 Z798 1),Z3550,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1421,Z1958,Z2659⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u117 Z2835 117),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z985,Z4047,Z985,Z985⟩,Z1558,Z2256⟩,⟨⟨(R Z552 u140 140),Z3158,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1148 71),(R (R Z4119 u42 42) u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1661 u161 161),Z2390⟩,⟨⟨Z682,Z3327,Z682,Z682⟩,Z1356,Z1835,(R u57 Z2497 57)⟩,⟨⟨Z856,Z3635,Z856,Z856⟩,Z1462,(R u71 Z2003 71),Z2681⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2860,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4064,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1578,Z2283⟩,⟨⟨Z575,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z575,Z575⟩,⟨(R Z1186 u8 8),Z4138,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R Z1742 u66 66),Z2415⟩,⟨⟨(R u71 Z723 71),Z3390,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1384,Z1879,(R u122 Z2584 122)⟩,⟨⟨(R Z892 u66 66),Z3746,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1491,Z2039,Z2699⟩⟩,⟨⟨⟨Z477,Z2897,Z477,Z477⟩,⟨(R u6 Z1067 6),Z4082,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1612 u64 64) u160 160),Z2329⟩,⟨⟨Z612,Z3292,Z612,Z612⟩,⟨(R Z1214 u72 72),Z4157,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1773,Z2435⟩,⟨⟨(R Z761 u8 8),Z3473,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1404,(R u6 Z1921 6),(R Z2643 u113 113)⟩,⟨⟨(R Z921 u3 3),Z3866,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1514,(R u57 Z2083 57),Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2811,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z957,Z4034,Z957,Z957⟩,Z1540,Z2228⟩,⟨⟨Z519,(R u122 (R u121 Z2977 121) 122),Z519,Z519⟩,⟨(R u7 Z1116 7),Z4105,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1635,(R Z2377 u106 106)⟩,⟨⟨(R u6 Z651 6),Z3313,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u122 Z1315 122),(R Z1820 u164 164),Z2476⟩,⟨⟨(R u1 Z806 1),Z3586,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1426,(R u7 Z1974 7),Z2663⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2839,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z992,Z4051,Z992,Z992⟩,Z1563,Z2266⟩,⟨⟨Z556,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z556,Z556⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1687 u105 105) u113 113),Z2395⟩,⟨⟨(R u7 Z694 7),Z3353,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1372 u89 89) u123 123),Z1844,Z2541⟩,⟨⟨(R Z866 u2 2),Z3644,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1478 u125 125),Z2013,Z2685⟩⟩,⟨⟨⟨Z433,Z2875,Z433,Z433⟩,⟨Z1035,Z4068,Z1035,Z1035⟩,Z1583,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z579,(R (R (R Z3237 u59 59) u61 61) u191 191),Z579,Z579⟩,⟨Z1191,Z4143,Z1191,Z1191⟩,Z1746,Z2420⟩,⟨⟨(R u71 Z730 71),Z3417,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1388,(R u117 Z1884 117),Z2594⟩,⟨⟨(R Z897 u66 66),Z3756,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1496,Z2048,(R u117 Z2742 117)⟩⟩,⟨⟨⟨Z484,Z2902,Z484,Z484⟩,⟨(R u6 Z1074 6),Z4087,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1617,Z2337⟩,⟨⟨Z619,Z3296,Z619,Z619⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1778,Z2450⟩,⟨⟨Z772,Z3498,Z772,Z772⟩,Z1408,(R Z1926 u166 166),Z2647⟩,⟨⟨Z928,Z4017,Z928,Z928⟩,Z1519,Z2181,(R Z2777 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
