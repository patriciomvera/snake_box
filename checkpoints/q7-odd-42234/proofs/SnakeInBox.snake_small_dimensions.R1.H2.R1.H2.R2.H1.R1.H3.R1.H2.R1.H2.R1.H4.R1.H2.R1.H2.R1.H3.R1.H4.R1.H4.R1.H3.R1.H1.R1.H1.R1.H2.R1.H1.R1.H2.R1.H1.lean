import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2040023) (lf 286739) (lf 286739)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 140202699612367)) (node (node (lf 963857191877664914) (lf 141303956119745) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 62126769446959) (lf 128656283091016) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035271) (lf 61029808136231)) (node (node (lf 2214846487) (lf 3309867) (lf 2214846487) (lf 2214846487)) (lf 35737953542185) (lf 7449862223) (lf 59930565173291)) (node (node (lf 125905424130211) (lf 3195235) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 1794139) (lf 69826572574767))) (node (node (node (lf 147339658756124) (lf 208915598639164) (lf 147339658756124) (lf 147339658756124)) (node (lf 1053944579064422562) (lf 131952670539816) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 12986944728738600452128)) (node (node (lf 828750302635278484) (lf 3449251) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132504104607917) (lf 123159664394326) (lf 132504104607917) (lf 132504104607917)) (lf 58829979639883) (lf 66527500755045)) (node (node (lf 12819095703) (lf 3522871) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 62128917192777) (lf 130857655943338)) (node (node (lf 3154452519) (lf 3195245) (lf 3154452519) (lf 3154452519)) (lf 35738356244511) (lf 999920078253801626) (lf 140203907735759))) (node (node (node (lf 3422724115) (lf 210015244632126) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 1026932878649893058) (lf 1153045214430625952)) (node (node (lf 120407060603027) (lf 3260687) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 126458870415456) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 66528037642281)) (node (node (lf 123708011454617) (lf 3547567) (lf 123708011454617) (lf 123708011454617)) (lf 103916399583387) (lf 6107619411) (lf 68726792429613)) (node (node (lf 31338833174565) (lf 3375481) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405471) (lf 139103322218653) (lf 13577312605488510992432))) (node (node (node (lf 99516339658901) (lf 141304359002361) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 117660629778496) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 13134568224772871192612)) (node (node (lf 4093878293) (lf 3522851) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820838) (lf 139653412798566) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14027432133) (lf 132506789388457)) (node (node (lf 11476967587) (lf 3244369) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 14967038151) (lf 139104396091565)) (node (node (lf 97318121808009) (lf 3383707) (lf 97318121808009) (lf 97318121808009)) (lf 96716463925156082222497824) (lf 69825364451359) (lf 132507057660081)))) (node (node (node (node (lf 1597587) (lf 139654621610198) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 139648178307096) (lf 129204361732267) (lf 129204361732267)) (lf 106115288670369) (lf 9371954918371161129118)) (node (node (lf 1253401) (lf 9482770506747171569856) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681343016) (lf 139651399532616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 114912455598217) (lf 13208364209916567142438)) (node (node (lf 4228112411) (lf 3309873) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 99517413531813) (lf 3457381) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 51133398278171) (lf 69826438324271))) (node (node (node (lf 13691617436) (lf 141304224653501) (lf 13691617436) (lf 13691617436)) (node (lf 4094009387) (lf 102266661453876) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 1269787) (lf 3178761) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880044) (lf 131955757547606) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 113813212455107) (lf 62129454243913)) (node (node (lf 1318945) (lf 3522875) (lf 1318945) (lf 1318945)) (lf 1116998273120764072) (lf 132505178595533) (lf 62129722712141)) (node (node (lf 6912598055) (lf 3309935) (lf 6912598055) (lf 6912598055)) (lf 8523358271) (lf 68725987057755) (lf 140203773485263))) (node (node (node (lf 5570256915) (lf 1720444884026638398) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 1523770) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 6778806307)) (node (node (lf 120409073901723) (lf 3277077) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 138553498501216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 132506789404901)) (node (node (lf 1008911880453079192) (lf 3293509) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 855787295844155546) (lf 6107586579) (lf 139104396091627)) (node (node (lf 57727649128485) (lf 3473785) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866543) (lf 1135028616763637916) (lf 132507192107241))) (node (node (node (lf 1237015) (lf 141304358969537) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 1035945575462789314) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (node (lf 1396149972701069334) (lf 139653681234026) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 15906480325) (lf 136905372803273)) (node (node (lf 24741763391523) (lf 3490135) (lf 24741763391523) (lf 24741763391523)) (lf 68723570810925) (lf 122060220711062) (lf 9298240007368016167084)) (node (node (lf 101716705222793) (lf 3539327) (lf 101716705222793) (lf 101716705222793)) (lf 11806208974138999439392) (lf 123710025195735) (lf 9445818464107210014928)))) (node (node (node (node (lf 145140366901257) (lf 17249018041) (lf 145140366901257) (lf 145140366901257)) (node (lf 102816082649251) (lf 109962437656616) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 6510338141)) (node (node (lf 101715094462613) (lf 3187075) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 1867876) (lf 97318524526761) (lf 97318524526761)) (lf 936859236700815496) (lf 15638257831)) (node (node (lf 6375858207) (lf 3424565) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 16040714439) (lf 131407546245291)) (node (node (lf 810742502202319010) (lf 3424615) (lf 810742502202319010) (lf 810742502202319010)) (lf 7084401006900703232156) (lf 12765570287405265141786) (lf 110621361578709332567638062))) (node (node (node (lf 148439304618014) (lf 140754468831420) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315267629) (lf 117659824472116) (lf 7315267629) (lf 7315267629)) (lf 55530236715075) (lf 123709890896033)) (node (node (lf 50031738740763) (lf 3195149) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959857203) (lf 123159932829786) (lf 3959857203) (lf 3959857203)) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 10625756950164884652056) (lf 3309885) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1531963) (lf 123709085556937) (lf 68726792478797)) (node (node (lf 127005338443943) (lf 3457393) (lf 127005338443943) (lf 127005338443943)) (lf 4228341791) (lf 68725987057693) (lf 8855513644349823500462))) (node (node (node (lf 84672462880915) (lf 141304358887647) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 7181459523)) (node (node (lf 1286173) (lf 3162395) (lf 1286173) (lf 1286173)) (node (lf 103366442524836) (lf 131956697071716) (lf 103366442524836) (lf 103366442524836)) (lf 7315529805) (lf 136905372803303)) (node (node (lf 6644080675) (lf 3227975) (lf 6644080675) (lf 6644080675)) (lf 35738222026805) (lf 6376054855) (lf 130307900350669)) (node (node (lf 89464347826477860678565896) (lf 3219847) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1144019871287689374) (lf 69825498701915) (lf 141303419363561))) (node (node (node (lf 5838659603) (lf 141304224751857) (lf 5838659603) (lf 5838659603)) (node (lf 16040452267) (lf 138551351017536) (lf 16040452267) (lf 16040452267)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (node (lf 3825639449) (lf 138555109113976) (lf 3825639449) (lf 3825639449)) (lf 5436465227) (lf 9150666052579048063176)) (node (node (lf 29140078370853) (lf 3195229) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 8120885321) (lf 9298240007367613317292)) (node (node (lf 8560118009301034123428) (lf 105563317338136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 123710025162959) (lf 9445818464106941382832)))) (node (node (node (node (lf 13423149193) (lf 2072701) (lf 13423149193) (lf 13423149193)) (node (lf 837765199746654370) (lf 123156577386536) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602263833815416992) (lf 53332689952801)) (node (node (lf 101715631349909) (lf 3260675) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 2031736) (lf 132503030849705) (lf 132503030849705)) (lf 1044949476249731208) (lf 15503777959)) (node (node (lf 14966595743) (lf 3408183) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 62127843434569) (lf 130857723322538)) (node (node (lf 1026919682631073957) (lf 3359083) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9298010295745849426076) (lf 122610245001371) (lf 132507192090799))) (node (node (node (lf 13825851550) (lf 1153060608667254972) (lf 13825851550) (lf 13825851550)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 125907571876035) (lf 1013431976714698912)) (node (node (lf 87421711769747) (lf 3326221) (lf 87421711769747) (lf 87421711769747)) (node (lf 417827) (lf 131956025983066) (lf 417827) (lf 417827)) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 123708011454623) (lf 3375425) (lf 123708011454623) (lf 123708011454623)) (lf 11584825526706189451290) (lf 1008921229322191048) (lf 62129722662957)) (node (node (lf 126455515512999) (lf 3424627) (lf 126455515512999) (lf 126455515512999)) (lf 8523341871) (lf 123709890977949) (lf 62129856946281))) (node (node (node (lf 1243008891927830546) (lf 17114718399) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 118210990497987) (lf 59930162520101)) (node (node (lf 6241361947) (lf 3178785) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 128658296356966) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 3422904355) (lf 3293515) (lf 3422904355) (lf 3422904355)) (lf 68723570860085) (lf 52232641470487) (lf 139104396091621)) (node (node (lf 101716705222823) (lf 3441021) (lf 101716705222823) (lf 101716705222823)) (lf 1581121) (lf 52232909938767) (lf 132507057856721))) (node (node (node (lf 118207768879251) (lf 141304224686273) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 119860189937736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 61029942616103)) (node (node (lf 14832607389) (lf 3522857) (lf 14832607389) (lf 14832607389)) (lf 8120705081) (lf 5302214727) (lf 9150666052579047833768)) (node (node (lf 10773132750418941878306) (lf 3318163) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103916399665325) (lf 6510157849) (lf 69826572574823)) (node (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744817) (lf 140202833862815) (lf 679987))))) (node (node (node (node (node (lf 548883) (lf 2089191) (lf 548883) (lf 548883)) (node (lf 10994736874783114616866) (lf 131951596797976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 140202699612319)) (node (node (lf 117657945956498) (lf 141303419248833) (lf 117657945956498) (lf 117657945956498)) (node (lf 62125695672361) (lf 131954818023496) (lf 62125695672361) (lf 62125695672361)) (lf 114912455614601) (lf 13208364209916567371846)) (node (node (lf 4228128799) (lf 3178801) (lf 4228128799) (lf 4228128799)) (lf 35737953542169) (lf 14027448523) (lf 61030076801099)) (node (node (lf 99517413499043) (lf 3375461) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 52233044189267) (lf 69826438324327))) (node (node (node (lf 1417373) (lf 1711436585126035516) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 123710025212113)) (node (node (lf 828746454143238280) (lf 3482023) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132504104607913) (lf 125358687682646) (lf 132504104607913) (lf 132504104607913)) (lf 58829979607107) (lf 57731273498697)) (node (node (lf 14966579351) (lf 3359035) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 12396644407632502292552) (lf 1941613)) (node (node (lf 56628003282983) (lf 3309933) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956091) (lf 120960977551514) (lf 140203907735727))) (node (node (node (lf 5570207763) (lf 210015244501054) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 125357748953282) (lf 6913040483)) (node (node (lf 120409073885339) (lf 3293455) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 128657893703776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173398212802) (lf 62129453998121)) (node (node (lf 864779649745649816) (lf 3178821) (lf 864779649745649816) (lf 864779649745649816)) (lf 105015911211163) (lf 5839151171) (lf 110016382146554406048989228)) (node (node (lf 31339370061863) (lf 3408249) (lf 31339370061863) (lf 31339370061863)) (lf 140200686117051) (lf 1135030266232520908) (lf 13577312605488510795824))) (node (node (node (lf 85772108734610) (lf 141304359002353) (lf 85772108734610) (lf 85772108734610)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 13134568226422339960868)) (node (node (lf 6241361941) (lf 3178789) (lf 6241361941) (lf 6241361941)) (node (lf 1396149973103820822) (lf 131957099724906) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14832771277) (lf 136904835899593)) (node (node (lf 11476983971) (lf 3342673) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 122609976533143) (lf 139104127590605)) (node (node (lf 128104984289445) (lf 3408255) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238779568176) (lf 69825364418639) (lf 141303419314385)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 141300197695665) (lf 9371954918370892693662)) (node (node (lf 18143619768341) (lf 9482770506746634698944) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124826914795126824) (lf 1753174) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128106595131529) (lf 13208364209366475784230)) (node (node (lf 6375596059) (lf 3326257) (lf 6375596059) (lf 6375596059)) (lf 35737953443865) (lf 14966972619) (lf 13355929156955920744490)) (node (node (lf 125905692598437) (lf 3539301) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 52232909905947) (lf 69826438291535))) (node (node (node (lf 385055) (lf 141304224522429) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 105565196386356) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 50031738724379) (lf 3211529) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080969475564880040) (lf 136353804124246) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 120410416455883) (lf 62129454243881)) (node (node (lf 53330676293663) (lf 3178813) (lf 53330676293663) (lf 53330676293663)) (lf 1116998273120764056) (lf 123709085573321) (lf 68726792478821)) (node (node (lf 10847144907794660253730) (lf 3375473) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823350956079) (lf 68725718605901) (lf 140203773485231))) (node (node (node (lf 10134659219) (lf 17249067247) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 117660227125306) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 7181492323)) (node (node (lf 120409073868947) (lf 3211543) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 136904835916005)) (node (node (lf 1335331) (lf 3342661) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 1761367) (lf 132507057873101)) (node (node (lf 89464347826477860678582308) (lf 3506553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866527) (lf 1135030266232406172) (lf 141303419363565))) (node (node (node (lf 1677910035) (lf 141304358904033) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 1035945575865450695) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3326245) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 136905372803241)) (node (node (lf 29139809902627) (lf 3178841) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 6510272585) (lf 8855504637150434525356)) (node (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (lf 106115691421881) (lf 123710025195727) (lf 9445818464107210014896)))) (node (node (node (node (lf 110512261243017) (lf 16712016057) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361715875) (lf 1376296) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 53332690051153)) (node (node (lf 88520954929289) (lf 3195139) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 1884262) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 10805829787) (lf 3473717) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 16040845519) (lf 130307900137643)) (node (node (lf 1026915284316102818) (lf 3457383) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808194401697964) (lf 122610379350219) (lf 132507192090855))) (node (node (node (lf 1433759) (lf 140754468700348) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 119858847760436) (lf 4094009381) (lf 4094009381)) (lf 55530505183301) (lf 141302345474209)) (node (node (lf 50031738707987) (lf 3244301) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557187619) (lf 125358956118106) (lf 3557187619) (lf 3557187619)) (lf 129207314784459) (lf 66528037642341)) (node (node (lf 123705863954589) (lf 3211583) (lf 123705863954589) (lf 123705863954589)) (lf 11584834534455804051498) (lf 132505178579145) (lf 68726792478765)) (node (node (lf 127005338427555) (lf 3482023) (lf 127005338427555) (lf 127005338427555)) (lf 8523341883) (lf 12839366271999406604316) (lf 9372026984762097385646))) (node (node (node (lf 1220629) (lf 141304358887615) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 7181459491)) (node (node (lf 2214830107) (lf 3195163) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524820) (lf 136354743648356) (lf 103366442524820) (lf 103366442524820)) (lf 6241755205) (lf 132506789404873)) (node (node (lf 2886000675) (lf 3342663) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 6376054807) (lf 130307900350637)) (node (node (lf 97318121824421) (lf 3375485) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751483038) (lf 69825498701911) (lf 132507192074449))) (node (node (node (lf 5838725143) (lf 141304224751841) (lf 5838725143) (lf 5838725143)) (node (lf 12819226791) (lf 139650862661696) (lf 12819226791) (lf 12819226791)) (lf 5436416071) (lf 127558718357668)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 8120639541) (lf 139654620758136) (lf 8120639541) (lf 8120639541)) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 55528357437477) (lf 3277149) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 5839069209) (lf 1957999)) (node (node (lf 8560081976655523119240) (lf 109961363914776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 140202833862871) (lf 9445818463007429755056)))) (node (node (node (node (lf 368669) (lf 68726792364093) (lf 368669) (lf 368669)) (node (lf 1053937981860438178) (lf 125355600674856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 6510321745)) (node (node (lf 101715631349897) (lf 3293443) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607919) (lf 2064508) (lf 132504104607919) (lf 132504104607919)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 3424567) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 1368103) (lf 3391851) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 122060556427466) (lf 140203907735783))) (node (node (node (lf 1204243) (lf 2089087) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 128654940913716) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 1153045214564941984)) (node (node (lf 102815008792731) (lf 3162383) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 136354072559706) (lf 417811) (lf 417811)) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 3408193) (lf 106113677893785) (lf 106113677893785)) (lf 11584834533905444192282) (lf 1080978823360118984) (lf 68727060930637)) (node (node (lf 126455515504802) (lf 3473779) (lf 126455515504802) (lf 126455515504802)) (lf 8523341855) (lf 139103053766861) (lf 62129856946225))) (node (node (node (lf 86321931657363) (lf 17114587327) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 139650460008506) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 13134568226422340206660)) (node (node (lf 2214830101) (lf 3244321) (lf 2214830101) (lf 2214830101)) (node (lf 4228325415) (lf 131956831289446) (lf 4228325415) (lf 4228325415)) (lf 13758980293) (lf 128108608430249)) (node (node (lf 6644129827) (lf 3342667) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 47834326425623) (lf 132507057823949)) (node (node (lf 128105521160359) (lf 3473789) (lf 128105521160359) (lf 128105521160359)) (lf 35738356260913) (lf 69825364451415) (lf 132507057856689))) (node (node (node (lf 118208171548823) (lf 141304224555201) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 4899512329) (lf 61029808365639)) (node (node (lf 8117414157133615939732) (lf 3162411) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825541145) (lf 7449731147) (lf 1925227)) (node (node (lf 10773348923201055662114) (lf 3342687) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665309) (lf 8120967193) (lf 62129856897103)) (node (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (lf 141300197744801) (lf 122610245099727) (lf 203416228479026))))) (node (node (node (node (node (lf 141841429446674) (lf 2089175) (lf 141841429446674) (lf 141841429446674)) (node (lf 96218878664867) (lf 136349643374616) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728433) (lf 140202699579599)) (node (node (lf 117658348617879) (lf 9482770506747171700960) (lf 117658348617879) (lf 117658348617879)) (node (lf 62126769446957) (lf 136352864600136) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147913) (lf 13208364209916567371814)) (node (node (lf 6375612447) (lf 3211569) (lf 6375612447) (lf 6375612447)) (lf 66524816023605) (lf 14966989007) (lf 61030076801067)) (node (node (lf 125905692565667) (lf 3391845) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 52233044189259) (lf 61030076833871))) (node (node (node (lf 1679517) (lf 1711436585126035516) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 138549740404776) (lf 3288703019) (lf 3288703019)) (lf 5570617411) (lf 141302345490653)) (node (node (lf 828750302635278472) (lf 3547567) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864788446912544936) (lf 126458199326806) (lf 864788446912544936) (lf 864788446912544936)) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 14966841503) (lf 3391803) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 12396716465226540220488) (lf 62129722712165)) (node (node (lf 6912548903) (lf 3342701) (lf 6912548903) (lf 6912548903)) (lf 4362592303) (lf 122060489179290) (lf 131407411994831))) (node (node (node (lf 1812127763) (lf 1720444884026638398) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 105565599039546) (lf 15906250925) (lf 15906250925)) (lf 125358017388738) (lf 7181475939)) (node (node (lf 102815008776339) (lf 3326223) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 131956428636256) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 66527500509225)) (node (node (lf 1008894837821505688) (lf 3195205) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 104466222637226) (lf 5839151123) (lf 110016824881924623630434348)) (node (node (lf 57727649128487) (lf 3424633) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117039) (lf 1008927827197264028) (lf 13577312605488242360368))) (node (node (node (lf 98966516703378) (lf 141304359002337) (lf 98966516703378) (lf 98966516703378)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (lf 963883583378350274) (lf 130307766132933)) (node (node (lf 6241624093) (lf 3195173) (lf 6241624093) (lf 6241624093)) (node (lf 1396146674166186006) (lf 136355146301546) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 15906513101) (lf 136904835899561)) (node (node (lf 93469629776035) (lf 3408215) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311917) (lf 14967038103) (lf 139104127590573)) (node (node (lf 101716168319113) (lf 3441023) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238779568160) (lf 69825364418591) (lf 141303419314353)))) (node (node (node (node (lf 13020446866) (lf 206716307046456) (lf 13020446866) (lf 13020446866)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 141300197630113) (lf 9371950412022486253726)) (node (node (lf 88520954929301) (lf 9482770504547611443392) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124835161333678124) (lf 1785946) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 128107132035209) (lf 16040927463)) (node (node (lf 4228112407) (lf 3375413) (lf 4228112407) (lf 4228112407)) (lf 66524816023593) (lf 16040714443) (lf 13355938164155175485482)) (node (node (lf 125906229469349) (lf 3359079) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 12765570287955625001034) (lf 69826438291503))) (node (node (node (lf 647199) (lf 139104127525053) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 109963242962996) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 141302345490593)) (node (node (lf 32437673615379) (lf 3227913) (lf 32437673615379) (lf 32437673615379)) (node (lf 1080969475564863656) (lf 138552827412566) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 129206509478091) (lf 66527500755017)) (node (node (lf 53330676293661) (lf 3195197) (lf 53330676293661) (lf 53330676293661)) (lf 1116994424494424216) (lf 132505178595529) (lf 59930565189709)) (node (node (lf 96218610196643) (lf 3408241) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956063) (lf 68725718605853) (lf 9372026984762366017742))) (node (node (node (lf 10403094675) (lf 17249067231) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 6913024067)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 126459138850916) (lf 101716973625493) (lf 101716973625493)) (lf 5436448837) (lf 128108608659657)) (node (node (lf 2617548835) (lf 3162439) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 6376054867) (lf 132507057873069)) (node (node (lf 89464347826474012186542088) (lf 3539321) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 864796144299262110) (lf 1826911) (lf 132507192107217))) (node (node (node (lf 2080579607) (lf 141304358904001) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 1035945575865442498) (lf 129757943210180)) (node (node (lf 14832345243) (lf 3162407) (lf 14832345243) (lf 14832345243)) (node (lf 4362543157) (lf 138554572243056) (lf 4362543157) (lf 4362543157)) (lf 8707854109071898132676) (lf 132506789159081)) (node (node (lf 55528088969251) (lf 3359067) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 8120967255) (lf 9298240007368015970476)) (node (node (lf 128105521160329) (lf 98966247473176) (lf 128105521160329) (lf 128105521160329)) (lf 106115691421857) (lf 140202833862875) (lf 8892402629997261095088)))) (node (node (node (node (lf 11275534473) (lf 141303956185273) (lf 11275534473) (lf 11275534473)) (node (lf 129205167055019) (lf 117659019165736) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 6510338129)) (node (node (lf 101715631349911) (lf 3219847) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 1917034) (lf 132503030849709) (lf 132503030849709)) (lf 1044945627757707400) (lf 16040911047)) (node (node (lf 10805829783) (lf 3522869) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 1026919682362613922) (lf 3539303) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808194401697948) (lf 122610379350171) (lf 140203907735787))) (node (node (node (lf 1695903) (lf 1153060608667254972) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 123157382692916) (lf 7315234853) (lf 7315234853)) (lf 1459208065542299714) (lf 141302345375905)) (node (node (lf 10404224882845128286226) (lf 3260685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187603) (lf 126458467762266) (lf 3557187603) (lf 3557187603)) (lf 120410416439491) (lf 62129454227529)) (node (node (lf 106113677910169) (lf 3277119) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051482) (lf 132506252353741) (lf 68727060930661)) (node (node (lf 95668787273890) (lf 3359091) (lf 95668787273890) (lf 95668787273890)) (lf 69823216705583) (lf 123709890977997) (lf 9372022478413690945710))) (node (node (node (lf 29138736029715) (lf 141304358756543) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 131953878499386) (lf 4228259887) (lf 4228259887)) (lf 12027664488512367419458) (lf 106993846205060452603936802)) (node (node (lf 1946378261) (lf 3244315) (lf 1946378261) (lf 1946378261)) (node (lf 101167217803412) (lf 138553766936676) (lf 101167217803412) (lf 101167217803412)) (lf 7315497029) (lf 132506789404841)) (node (node (lf 3422871587) (lf 3162443) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 5839052823) (lf 139104127639757)) (node (node (lf 101716168335525) (lf 3391869) (lf 101716168335525) (lf 101716168335525)) (lf 1144019871287591070) (lf 69825498701903) (lf 132507192074417))) (node (node (node (lf 10256777031044749778962) (lf 141304224751809) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040452263) (lf 1638472) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 129757741613220)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 4362543145) (lf 139654889193596) (lf 4362543145) (lf 4362543145)) (lf 6376005711) (lf 8855486620552901755048)) (node (node (lf 55528894308389) (lf 3342685) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 8120885273) (lf 62129856929895)) (node (node (lf 8560118005452542083208) (lf 1245208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 123710025162911) (lf 811091)))) (node (node (node (node (lf 630813) (lf 208915598770268) (lf 630813) (lf 630813)) (node (lf 1053944579064430763) (lf 126455112319016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 6510321697)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 2080894) (lf 106114751766697) (lf 106114751766697)) (lf 50033081294923) (lf 1908841)) (node (node (lf 12819095707) (lf 3473719) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 62127843418185) (lf 1071986469458493610)) (node (node (lf 2751782947) (lf 3441003) (lf 2751782947) (lf 2751782947)) (lf 1564735) (lf 999920078253801626) (lf 132507192058063))) (node (node (node (lf 1543675923) (lf 69826438225983) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 131953475846196) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 9445746397716005126304)) (node (node (lf 120407194837147) (lf 3211535) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 123705863938201) (lf 3440961) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559979) (lf 1080987069898670284) (lf 68727060930605)) (node (node (lf 1384489) (lf 3539315) (lf 1384489) (lf 1384489)) (lf 96114251527134608856825886) (lf 139103053766813) (lf 62129856913457))) (node (node (node (lf 99516071190675) (lf 140203773386943) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 109964048269376) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 13134568226422340206628)) (node (node (lf 4093911069) (lf 3277089) (lf 4093911069) (lf 4093911069)) (node (lf 4228276263) (lf 136354877866086) (lf 4228276263) (lf 4228276263)) (lf 14832738507) (lf 136905372803301)) (node (node (lf 87650737709102135901454371) (lf 3178833) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 52232641372183) (lf 132507057823917)) (node (node (lf 128104447402121) (lf 3539325) (lf 128104447402121) (lf 128104447402121)) (lf 35738222010417) (lf 52232909938719) (lf 141303419347153))) (node (node (node (lf 118208171532435) (lf 141303956250849) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (lf 8120639529) (lf 6375989319) (lf 61030211084331)) (node (node (lf 95119098552483) (lf 3490145) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 8120770585) (lf 62129856897071)) (node (node (lf 58827831894059) (lf 125354526933016) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171377) (lf 140202699612375) (lf 2089209))))) (node (node (node (node (node (lf 1335443) (lf 1892567) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 138548666662936) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728417) (lf 8265145767599913156766)) (node (node (lf 117658348609682) (lf 9482770506747171700928) (lf 117658348609682) (lf 117658348609682)) (node (lf 62126769446953) (lf 138551887888456) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 13208337187768711561254)) (node (node (lf 2080595991) (lf 3244337) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 125906229436579) (lf 3424613) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 52233044189211) (lf 61030076833839))) (node (node (node (lf 1679533) (lf 141304224653533) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 139649252048936) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 123710025212065)) (node (node (lf 828750302635262088) (lf 3383707) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1080961229026328744) (lf 128657222615126) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12175328513094859710530) (lf 66528037642343)) (node (node (lf 8191210140627843104918) (lf 3440955) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864792845361676440) (lf 114912858317001) (lf 68727060930667)) (node (node (lf 6912532515) (lf 3285391) (lf 6912532515) (lf 6912532515)) (lf 4362592287) (lf 1810525) (lf 131407411994799))) (node (node (node (lf 5570224147) (lf 1720444884026638398) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 109963645616186) (lf 12684992677) (lf 12684992677)) (lf 125358017413317) (lf 6778806339)) (node (node (lf 120407194820755) (lf 3227925) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 136354475212896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 108807751488355205353373736)) (node (node (lf 1008911880453079196) (lf 3227973) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 104466222637210) (lf 6107586627) (lf 132507057873125)) (node (node (lf 31339370061861) (lf 3449251) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117023) (lf 1135030266232520860) (lf 13577312604388730732592))) (node (node (node (lf 98966516727957) (lf 141304359002305) (lf 98966516727957) (lf 98966516727957)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 1035941177416278210) (lf 130307766132901)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 1396149973103722518) (lf 138554169589866) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14832738501) (lf 128108474212521)) (node (node (lf 1351717) (lf 3424599) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 14430036119) (lf 9298240007368016167116)) (node (node (lf 128104447385737) (lf 3473791) (lf 128104447385737) (lf 128104447385737)) (lf 11806208975238511067168) (lf 105784551419033653416149022) (lf 132506789224625)))) (node (node (node (node (lf 40134926082057) (lf 17249018089) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 1843297)) (node (node (lf 84122774184073) (lf 3162371) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124835161333661736) (lf 1835104) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1044949476249747652) (lf 131407277777063)) (node (node (lf 6375596055) (lf 3391797) (lf 6375596055) (lf 6375596055)) (lf 66524816023577) (lf 14966972615) (lf 131407546245323)) (node (node (lf 125906229502117) (lf 3408231) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 12765570287955625000986) (lf 110620845065368920025317422))) (node (node (node (lf 647215) (lf 140754468831452) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 1474612) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 141302345474257)) (node (node (lf 50029859659795) (lf 3178765) (lf 50029859659795) (lf 50029859659795)) (node (lf 434227) (lf 139652339056726) (lf 434227) (lf 434227)) (lf 120410282221763) (lf 66527500754985)) (node (node (lf 53330676293657) (lf 3277117) (lf 53330676293657) (lf 53330676293657)) (lf 1116998273120665752) (lf 132506252353743) (lf 59930565189677)) (node (node (lf 127004935774371) (lf 3441009) (lf 127004935774371) (lf 127004935774371)) (lf 4228341807) (lf 68725987057741) (lf 9372026984762366017710))) (node (node (node (lf 10403111059) (lf 17249067199) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 6913024035)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 128658162139236) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 128108608659625)) (node (node (lf 2885984291) (lf 3211591) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 5839151127) (lf 139104127639781)) (node (node (lf 89464347826477860678582280) (lf 3187075) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1144019871287689390) (lf 53332690034775) (lf 132507192107185))) (node (node (node (lf 5838675991) (lf 141304358772929) (lf 5838675991) (lf 5838675991)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 129757943210148)) (node (node (lf 10805813397) (lf 3227943) (lf 10805813397) (lf 10805813397)) (node (lf 3825639465) (lf 139654083887216) (lf 3825639465) (lf 3825639465)) (lf 1695823) (lf 136904835670185)) (node (node (lf 55528894275619) (lf 3391835) (lf 55528894275619) (lf 55528894275619)) (lf 95509714830349899919622172) (lf 6510272537) (lf 9298226494919463764140)) (node (node (lf 6789194545579406164104) (lf 102264782405656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 123710025195679) (lf 9445818464107209818288)))) (node (node (node (node (lf 13423018121) (lf 140754200363192) (lf 13423018121) (lf 13423018121)) (node (lf 129205167022243) (lf 119858042454056) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 6510338081)) (node (node (lf 88520954912905) (lf 3227907) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783081) (lf 1966192) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249747592) (lf 131407143297191)) (node (node (lf 12819112095) (lf 3359031) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 1712209) (lf 130857723322570)) (node (node (lf 1026919682631049378) (lf 3211625) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808194401632412) (lf 121510733373595) (lf 132507192090831))) (node (node (node (lf 1695919) (lf 139104060407996) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 125356405981236) (lf 7315365933) (lf 7315365933)) (lf 112713432342723) (lf 1153045214564942032)) (node (node (lf 10404368998033204142098) (lf 3293453) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 483379) (lf 128657491050586) (lf 483379) (lf 483379)) (lf 129206509461699) (lf 62129454227497)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (lf 11584834534455803985946) (lf 132506252353737) (lf 62129722662989)) (node (node (lf 126455112851618) (lf 3391859) (lf 126455112851618) (lf 126455112851618)) (lf 69823216705567) (lf 139103322218715) (lf 1974385))) (node (node (node (lf 29139004497941) (lf 17114718431) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 1876069)) (node (node (lf 4093878299) (lf 3277083) (lf 4093878299) (lf 4093878299)) (node (lf 103366241058964) (lf 139653278580836) (lf 103366241058964) (lf 103366241058964)) (lf 7315628109) (lf 136904835915977)) (node (node (lf 6644097059) (lf 3195211) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 52232641470535) (lf 139104127639725)) (node (node (lf 128104447402149) (lf 3416479) (lf 128104447402149) (lf 128104447402149)) (lf 1144019321196232862) (lf 69825498701855) (lf 141303419347177))) (node (node (node (lf 87421443301523) (lf 141304224686305) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (lf 5436416069) (lf 1892455)) (node (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (lf 4362543129) (lf 7449747535) (lf 9150634525732254580904)) (node (node (lf 55528894341157) (lf 3277151) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 8120967241) (lf 69826572574827)) (node (node (lf 8560118009301034123400) (lf 117657945423896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 140202833862863) (lf 811059)))) (node (node (node (node (lf 630829) (lf 208915598770236) (lf 630829) (lf 630829)) (node (lf 1053944578930204834) (lf 128654135607336) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 53332555735073)) (node (node (lf 720660063086346376) (lf 3416479) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030833321) (lf 119861129461846) (lf 132503030833321) (lf 132503030833321)) (lf 58829979623499) (lf 62129454243941)) (node (node (lf 14966579355) (lf 3506487) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 62128917192781) (lf 129758144315562)) (node (node (lf 56627600613411) (lf 3457387) (lf 56627600613411) (lf 56627600613411)) (lf 4362592315) (lf 122060556427418) (lf 132507192058031))) (node (node (node (lf 1812111379) (lf 210015244632158) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 112163609419970) (lf 1153045214564843680)) (node (node (lf 102814874558611) (lf 3244303) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 66528037642313)) (node (node (lf 123708011454621) (lf 3522881) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559963) (lf 1080987069898653896) (lf 68726792429645)) (node (node (lf 26940786663461) (lf 3252619) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 139103322218701) (lf 13577312605488510992464))) (node (node (node (lf 99516339626131) (lf 1153061708313116862) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 1572928) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 13134550210374361710628)) (node (node (lf 6241394717) (lf 3359011) (lf 6241394717) (lf 6241394717)) (node (lf 3422871575) (lf 138553901154406) (lf 3422871575) (lf 3422871575)) (lf 15906480331) (lf 132506789388489)) (node (node (lf 11208532131) (lf 3211601) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 12617996332616565440534) (lf 139104396091597)) (node (node (lf 101716705222821) (lf 3359103) (lf 101716705222821) (lf 101716705222821)) (lf 35738221944865) (lf 69825364451407) (lf 141303419347121))) (node (node (node (lf 86871620378770) (lf 141303956250817) (lf 86871620378770) (lf 86871620378770)) (node (lf 62125695688745) (lf 126457259802696) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 56631493189671)) (node (node (lf 2214846491) (lf 3244331) (lf 2214846491) (lf 2214846491)) (lf 8120639513) (lf 7449731143) (lf 59930565173323)) (node (node (lf 99517145063587) (lf 3514795) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 1549291054145536024) (lf 69826572574799)) (node (node (lf 58827831861283) (lf 126454038577176) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171361) (lf 122610245099679) (lf 2040039))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33963918830998b11246624ce382ea2e4a625cc4b122d33860df87c099bf1c8c32d4cdd88aa2e8c0184cdb834a1a1244fc1a50ff61a1444f89b699b30ea46248cd785c233564f28cd3938e246a668c9e5199f271c4c84ccd834a0a1c0e74ccb8096021a664c2870f81331e3b987ec998b1dcc3414cc38eee20fa619c6450e4a1ddc619865c99832dcc32e4cbf8b6e20ca65ec4bf0b4932ee43188309973218c4174cb793d224fe1f288a5914a24fa65ac7830d0532ce2e9883e996301bc657c2b705c52c465888986995b1e0c3424cab8866196a654c543111d329e2e6859a994b01bc651c39f05c53286395881e993f06943434c9d903e0d3c1684c9b8c8a1c94359865a912727444494b3b967600c264cc06f05c9325e15782e2992b1c3438484cb0949324e3c18c5a99230d441f24c8f860a0ac41a882c2991b17342cf4c8b915e0082644cb13138922461ce8344911f22444474c8786c620823c7c0310f1e230c4bc89a88947128c24f8b32908b0e8c4224955939e25521cac42909b611121c9c39500460e4a642c82113a6229e45389df163d308629a8c20977b0e2c5de4c8389ca13843364c7f98fe16fc3b1882e98ff2f6463f4c81827e170431d4c7f905e20c42e08bbc98fb13ac01485c10edd31ee273843e98f3139c2224c7598e21d8c3b28c7498ef31c43b0875f18eb2d2c0148c73871620ca638c82f10620e245a546bd98de29fc35e8a1c98df1a8c3528a10969716f45a54c6d8a1a140c3f84c6b863e31a60a080a498cf0e1c1694b878f3e2e1a61cc91518722032602c0f309d63012632c7f318c709ac3f44c61835a07d262fc3b3182d3176123802898b70ea44204c5993061de445389df1091315e1a281f903ee058462ac26d0375314e40e8c519766274a627c7230f8531362e98c48989727844c14c498752210a4b3c9c712cd311e5cb8982926b23044d38934988b0634370866e925b27444964c438ec20e344184c41889e1a0a61fc18d0dc230f63a3866e981f13d46074c3b88c2125a5e3c313178d30e645289cc986f0dc4168497b86260a8c20748c592f62276018889d118930d61ac83349867309441f4c318f1620fa617c37d106d30b6065834c98570ddc4194c298eb600a2613c5cd0ad123e645288f8984b2ecc4c14c23870e0b42610c75b0fe5307e3af8c04983b2c444884c1b8ef2190c3414c198c861a1a60bc5d3108530561398038982711243414c11981624ea607c4f7107d3036495836e9817275c4874c0997662102603c9d7130930163b0802891e72cb44794c03974a2102600c77910812ffe1a783468d171e0c3454bfd922e278449c4bfb961a228645089c497f3240c468c9cf11a12fde4e289c712792fd609283d497e7210c280884097e300c405b88bd11a727444694bef976a210a5f6c38710652fae3bf883e97d3229c4ef884297cf0a8c20b4be586fa0d1a5f1c7a10a5e1fba5f0c9c916d61a1247bc3531041228e45188f697bf1fec48689e113692f762fd84b90b492f6e2f4859e97b31d940144bd790422f564e18bd393ae27525e8cbb312192f3e596890c979b0f0c590489f913e263a5e5c5d110852f2629b863e978f0a8c20c4bc586260b425e1c35106652f0625d85a4977f229448a4bbd871200a25ddc9c313ae243c1634bb99312244a5dbc841176b27045d9c9e113bd2ec621c800c975f2e5c4e04bad938a271c4d74bab889a1a0a477c9bf11dd2ea61998923914e248a5d3c74f10612e964e389e4974722fc4a8c9bf12a12e8643b882e973f21bc2f9863e96e32dc44874b9d90ce0e1c4184b9b85620d641614b998c9a150c3fd4b9793c226325cac4e700512e4e321865c97231cec39e802096ef13745bb408b855e277c4f288a71142243449c891b058a0f9404582e2971f19cc33784e90eba00a25c6c6730cde13a421f4b8b842e1c825c4c6450e4a1c225c3c79d00712e16322872b0e0d2e0e4e9899993c226625c0c0c3019603245c0800d0416084401484ab00712e0606180c9095e12d4014820700712dfe322870c96fb137c11f802896f7137c2d14b798b362dde26f882e96eb081c1a44b73930a2dc64eb89c296df01cc0388b6896db24745b5c9b313252da60d381a9162f2c5c0024b67868616925b2c0bb068d2d8e0b3867496c3014c1634b5f81f20d1a5aec1250b3d2d6e065859e9313228c4c44b5980de0b8a5abc1a505c12d56275871696a7212c4184b518ffa2d3e4028afa969b19d433686e503212d2e2dd802896930f241a64b4787022c9a5a2c7190e42092c5a1c4df00512d061398164967f059c0b24b3d8f561c6259dc8bd1673008444ac89511612cde3ba8684911f223c0024b3589761c7a599c0050042223c4e788ae96630b84597c9c1165b278448b4b2b9176273c4ae4b29847e0d12593c7570eaa00a2592c4b9164718042cd4b2186e20d1a58fc3b310812c7639a8b1b86c6207a58cc457096a10b258bc0311126274445e4b15917a00c2589c81d162322844ec4b0f88521c5a586c6a710192c2e359880c961328e43538a3c960b2c1457f4b0795261a9c54b4b0596020bf417c818d141d2c0e5818aa10aee29da581c56d0ae229ea580c2eb05a22bfe17982f914552bf657e8ad315ba1a7c5754afd95fa2b343538ad095fb1a843598ada95f72a6457cca8b0ada2a3a57bc0e90051) (q (ReplayFast.packedGroup 6 0x1341a34145951606f403481450cae1b9c6dc8a2f055e201454e880115322d84179880d138627244e289c113ae26cc4e389e1121e26c44f2891705c60b941dd83b90336069c6de89f51bfe2a6c701827b1c0e0a8c54b4e078ef21f043e2873d181e00c445e89d11c0b22c44728b9102f6015c1634e03882207c46fcc34f1bef059c1614dbd8dce01ec009807903ee07d414b81810072003422e8dbc96c31b9c4008a991b7228bc157806916c227d4178880d138627044eb89e1121e245c172819b05ba352403f8df182360d1a5b0cdb9145e1b9c009880115320bcc40682af138627044eb89e1121e245c172819b03ee07d4206816716c2029a38dc4390cd90b761a784051bed05165488643129a2a646f88a9d0e3637e44fa82ff101a270c4e489d7136627544d88dff1536380454b82a30dda0b742088115069e0dd440f81450e4614dc3f94e018ef237f26ffc3770826352408a807e9bfb1cd43e0881f04f637ee1a784109bf31c6c5488df1153a253454c8a8b08de01ec0098dcd1536370c6e7ca9705461bb420881f903ee0dc41b9815f032d373600983770822104c14b829d027600e4014845d0a4e124421b8c7909d220d26e1c7790e6a37bc6e68b0b151e0bcc0a08a2f06e2104a38dca91129a2a646f88a9d0c862a2c38d89f505fe373c54b8df505bb1bb4151880d138a271c4f289c91366264c4e189d7121e27546e1840f0ee60d3c1b88685108228bc0cd82dd1bef0b0c0b381f09beb04542038d4a9b9f2a6454e89f505fe20344e289c713ca27244d989931386275c4db89d50c861de46d2884105ba373c54d87351912207c3fd883f0b4e160c1a78565151a0d141a38b810b35373e43d8a8f06ee352403f811b0246045441f840f0ba20a745468b4b0b3d1c6e5488df1153a190c33b8a8b002601e46e78a9705461bb40fc81f702ce066c0af800d037611641368275092a125c21783950fba197c38d8983152a27843c1898d0d09373e5458079002601ec548894d153237c454e846f1b9e2a6c1bb887b068a0d1c5478dcd0e461c9441b8a9501da083c5a580ce9b9b1de44a18def108220fc58582db0c2a37326e7ca9d0ef21edc54c86430cee206439a8885128637bc0a0884116160b6c6148da5052e10146e783451be7058c0dd4df1900a2a2a6f7c643138627244eb89b3130a26c44c98ded8cba1f04342816704f6066c0f7494d90022a2a4a1c7790c8627944f38deb138e26cc4a18987132226c44e7865b18361efc4a6841d09e611526e8c4491ba137ae3bc864313ca279c4e389b3130e26444d8865b18361efc266841d086937a629b813f1b7d379e08980e70289379621e80289bc704e4064812698d3004c6344de195322a2c57d857513ea004c6354ddf951637762ba89f49bb72a5c6ecc88315f5375e07383469bab169c6874dd383022ec26e8c5170921373e4c7898d13ae27844c289ab0cba1f040b3827b03dd37366d287bf19ef33dc4c64dcb86e20dd40324dc98a822a326e3c8831b8b14dc3f84dc3882e103c43c834f06ea0dcc54d881f00521c8c29987ec9b831d2c38b4dbf8ed21fca6dec439092936ee5178db9831a30da6dbc4ad096e00a400683751b6b02fc1a34db38f8236c640f8daf97a626b26d6c43d0cd936ae1a6834501d62d12614c2eb05e628bc1b8840e8ed31d7461447678ece009c3b44da9939e25326d3c65d0cc6191c21a4da58c861de43424da3938e26443424da18d6e33226cfc2b707660cd26cec02500461daa6cdc59f0b36092c6ccc0eb07a32ddc01443cf87a200cc1e74d97877636562f2884299f733ec58f4d938fee35444204d918d12363e60189909b1b09c410d4d8b96e20b0a6c4c5bf0b8200a26c3c025004e0e426c2c5210eea1aa439387be9b071a844068baf0d0d360616a82d101ea018a6bfc64b0ff535f6529835314d535ee17a8d79856e0e7c1704d77936e1fea6bac1810cdd35ce0d28d610d0535c614c87a30fe135be1218390977305d45dc8ce29adb190c3228ad89177273c45d4bb997720b0a6b5c429097d35a63418c470cb5359e2db8afa9acb0bac16a4d6385620b0a665c0a51996029a6b0cb6d05c1357e395881c9abb0a1c3e34b138cb62c4c4c34d5b938e261a6a8cd5113cd35661d482af190e0bb46a94d578e6a306c67f881c9aab192c3c18cda9aa7276466982e2924325044904d5196d61a0a6a7c18d0ce935363b987189a9701fc6a4c04f068d351e4208d4593ca271c4e28d4385f220326a0cbb5107d34fe6988842974b1fec41f8ba5137134f634f8c1b19a2210a69dccd1107d34e647b8d3797aa203269ac773108134ce4208d31976a2032697c9e70f8a34b64d989b09a571aa46204d29901e20c2693c7ff0f65349625e871e9a4721dc31f4d218746210268fc7251a35347636f87f29a37191432e4d198fee0b8268bc2e316de0b8245fc8bf00613456364866c9a271d6465d4d118ee61fba4bec97f12f9343e393881c997b00240658cbc97072e0c3844d0d82ce1972685c7230cdd342620a8d07869e2082682c3591041340e42b87169a0306941724c8996161cd46444c9f8c86327a67fcb9713a533f64ee8bbf058533ee3df8cf993be33de4f089aa99eb1ecc38b4cf398a22082678c81d19df314441f4ced991220325fdcbfb13b133ae3ba8ce98c961a0a673c2af0585) (ReplayFast.packedGroup 6 0xc4c517840108160c7c4fa846f07b206f45458b65100e20145498e091c1a2a7454c880d139226cc4c98e15138a271c4f289b11386275c48789d5055e2a6c703884104aa2cac39e8ba3051227444824b2b95361edc3df8b2b10392e8e39e8e0496cb201c4028a93153a1de454b87730f062a543a384258e32083c3f682150a6614b40148b65007110860a2832115320c7c4fa8575028a0bac1908a99062628bc40689c5138e27944e489b313260abc18f89f508de2a2c403880515262a7432184210d0a06a471d8a9711062a3c41f85d70baa00c45d184249c772a6440689c5138e27944e489b31362382471d4421900a2a744038a93028a0bac1908a99062628bc40689c313ae26dc4ea89850802102c1578779152e1bb443c8883153610845474e3f851222560108895120910964e489b31326270c4eb89b70c861a0c3fd842508a910863b9846f0c861e2c3c687830ff62a5421087230e7e1d043f685330a5a0d1410a820f007200a407e80d11675108640f881d0cb60dac1b485af0842008421a88b31c7b26fc4a34e3b8f6e2a6454d87350f7e3224595c4cf165537e612a825305c1372e21e867298af10446fc81f8828b05146e589f518ae15d454c494593a2251262bcc571c65372e62b81450a9638cc71d4c698026372c6344e3b80262bec6e58de09c731c8c39a8a9b1c6f0ddc4184e3582822bea719c6ef102d20d61bb8d891069386e3928a949b9705040538dcb0825315e0a2854b18ae386c6f04d0b9a161f02718c04d01d20192717c161032d38b6009809c9c5700a43a88dac9c37315c0a2846f037a1ffc3fe880f10fe22045498a9d152e2a3c3bc8cb313ca278c4e389d71222275470d8a9116c21034711856f13e92d866dc8a2f055e22045b089f51b860bc46724b619b72004c0518e2303f203bc203818100ca00245b04e1b90fe386c54b4e2982c60d12713c21b06892d865b0800c9c4b33e43e04e238026029270ec5a9103937c600989f49bdf01bc4fa4c57828a152c62b8df11b7228bc15786e71bde2a6c08a834f06ea0dcc014843d190619b4339872302ce207c4ec89c712220b0c17889f5002612626edc7791525373e628881e98af05142a58df11b9e2a7462b8a930ffe05142a58ddb153205142a58def0f6e221470e8ddc9c430d3c70fc9d713aa207a70ec0130282029c2078dcb8096372a6f7c377022b103c6a48115010d376611d83449b9f05142a588691b9d315e0a2854b18ae2a5c43f8dd898af2a440a2846f037a1de470d8a9918ae21ec54d87351bba004c0a08def18522c2a70dc77907b221d44408a9b151e1cd465989e513c6279c6f589c713ae26cc4a38987132227544d889bf1726369440f87c1120e06a411982889be310146a48df1010d373e4378afa98af152c57d414595160514613c8071525051654581bd028a309c32b86e71b7220045178a99055e0bcc62b8805153a20344e189c913ae26cc4ea890f13623394208841304f60a8c14e8a970ef21f043e287230a2e373c4fa8e0710622a6a703c2f3101a27244d989930ef238544e289c713ca26c44e189d7121e0abc42083bb0772381a70ac1a70c9e1a126e7c6e7002604ec6f2849899cb0d3c1bb837506e60b0c6728a9a98af1b9c4008a991b7228bc17982af08de20344e189c9138a275c4d989c7121e26c44f28c5713ea373c13d82a3152e201454e87790f821f142688e0916572a74442860f107e2104607852302220ee45954dcf8dce36e451782af10022a64179880d1386275c4878c57138a271c4f289c91366264c4ea8e151b9e2a5c4418dc3069e0dd41b982c30ed200a40b38e19887a19c26e7c8011b9e2a743bc87b71536221441f85cd1c320d3c1ba840706e6208401485a70a6218e270cc40f0272385e1a285690892117434180390c96085454a4e158dce200454c8db9145e0bcc40689c313ae243c4ea82af10ce21bc54d8dc3069e0dd41b982c319cb00a40b3843d103e1c8c33849358ef61df401889350779315e00980a3014a014c20682c702ce07e2613ca8b1522315c4fa8c2710022a6417f8805153a33944068a9713860a8c37689d708222754709c34f06ee0dd41b98a9b005214cc40f87230fe533964fa82ff0ef220344e189c913ae26cc4ea89b11bfa2a6c1bb841104f633943e04e0f9bce0d1a613cc57028a2a2c4a68a99184e201454e8dff1c1d38463c1883e9c1f27d4706ca971106380a705c4b30b352cae59580309bff27d417f880d139226cc4c989b11386275c4c28a910c861de46d2819b1bfe09ec3e087351536382643d8e038af62a3a6ffca9103e2059c32e87351536373e1bb887b1b85309e54c89f505fe20344e489b313262a443768a97100a2a743bc8c1b0892309a6e6c2170689309e54e8a9913ea0bfc40689c5138e2794613883e9b870d1c6f3840e98af2a440a28a8b08de004c052813518ae373454d88011532373c5458dc31b7b201454e4c578026029433b840d080e36f43768c569b7b004c05180a501de101c4008a99081a04d463483d9152e201454e88851b7a2c2c1798a2f164201741a280cf186e058411d8b4b001a00a441b8459086e13942484dbd8ef2190c23781bd138627246f789d713661cdc39c89851362264c6d28c1b033606a422481ef02ce197c217841d086a12444a38517137e1f14483828896c3))) (q (q (ReplayFast.packedGroup 6 0x220c547887f153221b454e82a30ee6051434e8425152a1e0c5498e7509061fb473b8e29036239741a24e7783ee004c6e14483854614b42078b9103621a6c24181f69cdf081c13c44259bfa2a5c43f8a9911062a3c1518773028a1a7421285831cde39d618f8e738af627d2738c81d0b522a3406183469cdf103c736c13b1b8537f63b981450d3a37f414b829d080a264c54e87790eee2a4c54a87ff15321afc3598a75152239ae733875100520d1c1a280bf042e1c4c0068e43087210b2733c3450cde085c0e9869b1c87117c22d8c549bfb05143dc869d1bfa0d3c1b8837706ea101c1b98a2f153600a41578993153a1ddc54a881f13b2271c4888e430d7e1acc61482c314ea2a440b387511c31390e4c98e431539398e3a8871709b619b2721c7791c3f2a4c703c7ff153137fe70f89c29bfb1dcc4c98a9d0ef21ddc5498a9518ae392c4408a8b153237f418f8ddc9bfb05143b98993153a1de45498777152a315c4408a990d7e29d472581151bc1315e4c987b7028a1ffc54c88850d662a443a78837068a1c5c26e820f180b00a40768346972300e4089834693271edc4c6c14510d22a644018b06921f047c1a348bd8a822a2a45bc831180a20ca2c1c74b0e9a00a20a2c98d1532051453a8e430b0522c65938830906b083c1a245838b06263454c81451cce2a3c41a8a970546104420b834f06e20ddc1ba8373028228bc54d8029002e0abc179880d0a6a270c4e489d7136627544878993103e0b0c62b872302ce1b8436a87ef03de2a4454987730336196434248359cce2a3c4c68a991cc6160c0a28a751c0e28bc179880d138627244e289d71366271c4ea890f1362279473588b704f60a743e287c10a321c8c41a82f3055e21041dc83bb006222f44e888b11bfe2e4245bce6b131a2a647038a2f05e620344e489b3132626c44e189d7121e27541578e67151e160c0a281bd0822105c1a7837702822a6c00b8dfd18ae207c54888b70d9e38545494e6b9cc6263454c81451cd329d47258e449c0f399c547898d1532160c0a28a7506e2104c0a08e069ccf263454c81451ccb15dc53a48bb917600c2731c98d15320514730ca75153a20147224e5f88220c7c7024e5d847e086a41ac835153533a62278ce89cb71d2c25987168b07263454c814514ea160c72cca971106390272bc5b11cab0dac4104e53903e20741b583690b5e0082131c26304c20b82728c3bb1c9b175c4214583931a2a640a28a750b06390e18f8e078afa27d202bc05706d60b122c1c98d1532051453a85831c8937fe1b588211a97038c1624583931a2a640a28a750b06393262ace490071160e7218a9d1a96263454c81bd1c96201c549858304f610342028347136e1f043918735152236e43378a2f1c62078470380a713e926de4d789ab138e27844c889c513be203442082f305b628bc6d28db91521160e6a58e43153a26347258a99037a31541a78371080e28bc61482af101a27144e189c713ae27644f2890f136e207c2c1883e98ab201c54987b7131a390c40c8885153a352c54c8145081e0d140a0801703f207dc6ff818118a9160e2e6873515221c8c1a7837506e6208445b82c30052169c0a881670ff619c42c184db1c9f166c5464d4b931a2a640a28a751a96393654d887b1c81392e3bc8c269c9303141a34d4b931a2a640a28a751a9639162b88a8a9a971edc4c68e431032221454e8a99028a29d41ec81bd100e2a4c37887790cae36e451782af05e620344e189c9138a275c4d989c713aa243c4d8899313ca3854420883f077217346a587230e4e2a5445b834f1c9209ec20681eb1c8922de39e882105860b140bd80e311d222dc5c84e49881e0d140a08139042a37d401c85690a22142438b4d4b903e1efc6a5836b06d2147444a4e47804222de4bc88b69c8b263454c87b7028a06f454986f10cae36e451782f31c0e20344fa89c9138a26cc4e38c6b014e26c44f28d490f8a20fc03285170b9a03dc31c40c5818a0032721c98d1532051453a886f1c8315dc5474e178e4619d2706c727103d38062d48a8c9b630c8440b4d0b8fd613943f8498d8642342c4c688169a971f0440f836905112d9608c8416931b0c846858b6515362004545814514ea1b9436c86eb15222a4c54b844f0ffa2a7460d898f131a275c4f089d513563802685c8011516051453a88810ad62a3a672c77917471ffc5494b6586ee20c4419841108260914275842181e600a20efcdb10f7d05160a28321063e2a644fa85751516309c5458e0d028a0bac1908a99063e27d42108b65153a077c54b82a30dda20344e189c9138a275c4d989c713aa264c4f28e131a15077e70681bd08de0514175832115320c7c4fa8313145e10845b28a9d055e20344e189c9138a275c4d989c7130a275448789b1132627946728ba315221b9c0ef8d0b882a352c70241df84f6077c6854d4b827220fc2e68d4b1c2d2e8e3218c1b1b4a38e40d4865b083a2e8a71dc13f0829383e3218a9099cb0d3c1bb8a9b103e1cd454886e719c9252620e89489c1b05141908a99063e27d45b28a9d184e38263b98779152e0a8c3768dc71c05224e44980049c0b383c20a4ba387b238e45c9865b02ee25263e087bf05121334484843512f225225b2c805165715d45454421828a0c8454c831f13ea15d42108a910dce051417583211532) (ReplayFast.packedGroup 6 0x21a41b9837500520b7408a81450d3a31a409c85311cf236c2457c803022921a608a87ff1a92051434e811505ba1ffc54c841108260a8c14b829d152e1acc5488cfd027e04e40148039087a14c422f848e89071ffc4cd42dd822a07640a2869d09060ddc1ba8373005221a44578a91087a0b744c987cb0cd90b76241837506e600a40a2842503b204541a78401080a0ddc54d88691532101c61488af152210f41b88a2f055e1a744378531153a33944a0891505ba1a5c2474ce593ba27a4410883f0b4e173431c4993969e2212457ca990d662a5c441899a890721a4241888319c9120e08a88691532051454b86b31522076434e8cfd10f635246bf8297053a120c45783451326060472e48af8906264c4574d49822a0c7c4038de11a92020a6d8c0851bc1264e3a987110ea21e944c983489aff21a408a840f028237d44038de099fb21a4672c99b022922be24188af0ce52e46061859e90d31ffc08a46338026029a08ac1450d3a2a4c08a863306ea0dcc014886915322c1c35082a30a6636fc548486986421a7440b4633822a2a4c0a2869d0c662a6458386a105462a4420a8de91cbd18ce1908411054618ca08aca9303b210940a2869d022a2a6458386a110da21e444187cb15222a7454d8a8f131a21a41a7837106ea0dcc5178029055e10f43388167058624544a089dd13d22084308883e90d32a4c0a2811515321a8454881d9160e1f2c34e84838cda19bc5c8843d0817062c0144115952607640a2869d10d221fc54b869f1522045414b84050f661ebc2838511092e07841a287110cdd07660a2869d0816076453a848315261ffc54c86bf0d722a5c54882a30fd61da41ba8415027e266e4038afa8907051434e86a90d5a1a8c54b8a9915220a8c3f583210ed20dd420841d9881607644cd82a307fa120c3ff8a99100e2a2c57d8c691bb9266e0ec837715360dc451782af06e60dd4014834f0816051434e8d0b152e120c3ff8a990d660bcc548843d0cda19cc391816719fa207a241c40b0c65076620581450d3a120c1518297053a2a5c3198347068a1ffc54c86b31522076410d81af03021a6c339845f087a264e01c80bb005118ce0a2869d160e36c454c4483881605142088321063e2a644fa8b2b082a1a745498b070d42371c3f58a911bfa2a3a205c14509060a8c54b840b0c6629d435f8e06915f10f43b64633915e2a6424182a3152e05143598a9108161a74202829d052e0d1c1a2880715f621ec735821b0c6606046e548af8ffe102e241840505462a5c4c98a9d08160a7413d8425028a1a745498b070d521a7c54c8a75152221d444088011b722a6c5478a8b145e32cc15789e513c6279c4e389d7136626e44ea899b13622e646728a950e4e192c6bf8d0f1ca61f0c38385410b5e22bc28d895509493396731802917221c8c7384c578e26168a5c8c66d0cde10e40c08b619b6a0032241c14516c22a642418a750d7e39624c6c2eb05e636ea241cb61153210940a2869d131a120c1b8837706ea101c1b98a2f185200a45c88ce518ad370e1618911938e2442672c8830a661fb42748e7915f5315e54c8a9d15360abc1a7869d152e22143598531152210f47318a950e4e207c4ec89d3138e278448889df058620fc0b385cd0ce213ac31c4b918d3a2a4c58386a10a662a44261c7690fd9120e5b08a9919ca130c4418a8f028a1a7473a8345068e103c73b848301ce06c40d787ed0b063972261cb611532130c18f89f519ca2cae4038b2a8c6700a43b680bf0cda374c33744c396c22a640a28a970d662a442078ce50d3a0d1c1a280e718ae21ec31686330c6a05046fa8b91098608fc3b6843d091e11846f04b818bb62a32261c345068e36dc014843d09da123c2848b8108b6130a6dbc18b0cdd2e461a28217042a083c7218b911b6e145262bc1450d3a0d1462b8dc31cee004c0d881af03f2062c10d4ce596c22a640a28b0711062a3c73a814515261a84548840f151e2c1c34e8dfd0fda14cc6724dfd8ed204ec7394df793ae266a672c40f0fda33940c58e6d005133960fc84890ce12636436898c96c3051443f8a9716c229d43548ba296c321fc54b8145022a2a4434f8ba2822b21a454e8875153622045478425028a1a744008a8b196627944f189c713ae24444ea8115069e0dd41b9881f00521c8c6d641158642051434e8801022a2d82212c1450d3a1dcc2128df705460a7454b8ce515322c1c35f86b3100629d45488a9d0eee2a540ec83751c5507666d58217053a0a5c72183471cce1a6c3a881d90052039c2094df7884a1dcc0a2869d1bfa0dd41b980291a162a5c6fb8a750d521afc70f4df7828a10943b9869d1bfa0dd41b980291a162a5c3dc8371145e0ddc54d82af069e339454c82f3160e1acc548843d10062a743bb881f152a27643a889c70ce224446fb4ce58ffa339454e4dfd884a1044190831f153227d46fe8e058afa29d26fec1450d3a1dcc2128411063e37f47028dc7152d37f60a2842508220c8454c8773063e37f454e89f51c962caa73dc7730d3a2a4c58387830d421fac54a8747152137f620a869d068e200c6f38dc7160d10960a2869d1bfa2a5c151886d10fe220c54e8a99151e10941ba8373005239943b985330fda160c2748a950f062bec5498e7988c2123a212cdfd152e21fc54c8883151e15dc53a8dfd152e)) (q (ReplayFast.packedGroup 6 0x1c62672c56d0af627da671cac7155615bc5024c7f804a033260dc643034a2ee64b686870ab7156c17249e18e2e26e43b849d78e3219d44dac16113692746360880c939f05d45cd49c785aa0b4c1238192937f0ac41808175058526f61cf82f507c526ee25d842c93731c5c11f8720936b08ec0c849a7856e0e7c17a81a505c226865fe83e2930305cc5c948af855e22ba4bfc6a5177125e643d8c7e926f1a7c60d469584ca1a52010c9370041242e49b890a91d724dc475403192f200c2002c979000925664bc8958916b269c45a489b934e226a44cc9a71131225e4df889691cf26fc47348cd937e2332463c9bf118d22b64df88ac8cab274432a497193a226824b7c9d112e1255e4e8895691fb274447e48e593a2239247dc9cf11f523b64e788ec91bf271c46f496d93ae35da4b4c9d712dd24964eb89249187278446148b993c222e24a0c9e112d905764a0815c9253250449448e192fe25a23fdc9bd0ff5237e4dc87fa918726d43fd48c193761fea32ac9810ca90576470815c9173237c0ae4031918600c245ac8c10061008645c8020916722cc010489b916a0082002c89b0009226644c8004912f225c0024c818d3e355a045c2f1011524d63bc893498ef190c6b44c6990f231da614c6431b051a2e325868a98070c947194b998d3e3692595c3251c45267e3528ce2932321ec6404987847638ba4c2c8751c6d251e18b8c36922f0c4c6dc48b789b635aa457c7f7057205e432e469584720aa2212c7510cdd0796097830307c9051607c85cb004e0e6a08ac115028a2a640f28425063e0fd41f589f50d2a2a6c4198831183e17047014695884a04541fa81e505460f0c54e83bf078200e41ce8695100e2e1c36a88af15151a5608a83c3153a051454c8425062628bc157831f13ea0fcc1fa82eb03ca0efc1e0803909de0e742bd8a8f0a5e245c6018984884b07941518425153621e445b442583ca0a8c08a83c3153a0efc1e08039073a10945498807170e1b545458695115f1fac3f88c6d12c21c8c2978991151d1a562128a93100e04540a28a9907820fec4574425822a051454c81e5077e0f0401c8695133e109234ac115028a07941df83c10072220c212c425151d07960a28a99022a0f0c54e839d03ca0bac18f89f516561a5248ac779130d07960a28a99022a0f040f28807151624545478a8b0aea22bc0a089f4922b05142b68a9883cb07940a28947153107960a28a99022a0f041fa83fb03ca201c457ca8b0ae215d453a89f50026332a1ffc4b90b3507961ff8a8f10f62a6c54b814515322a4c48a8a9103ca1cd445743ff828a183c4cd811507860514307888515322a5c54e839d1526202458389150ef22a442bb83ff145e0bcc4c3cbb71619250e25c871e87ff04541df83c1007229d422e86430a960f0c54e8779028a2a641fa83ef07f20e7461b82d302ce062442089e51286271c391898707fe20dc32f81e701ee10bc01489d58a4e12424d9c5fb0b3505161908145136321fc3758816916f0ddc45b84189323305c4f189d713aa20742d385a91c9d246e1bb8cbe828b051454788810ffe2a4c08a83c3153a2a5c3bc880115160c841ce884113ca271c4c88e3314ea205c354844f0dca306c5484145952e05144008a8b064215ac7198a74828b04541e18a9d073a1ffc549877910022a2c2e9884713ce26cc4d889e313ae27544f289c71372264448d898706420efc1e0803909de0f640de83fb10ea2a6c0a28a911b7228bc1578b991a2e0bc44fa8ccb0026277e2b58a74938b0504320498592360b8c0378a8b0be218fa48bc2af05462a4c3b98e7b1c121fc43f7880d14ea1b8439189c3138a270454889d7138e2784321898513ca245c32d884305c20b8c218810f136f01ac5b4499f93be04541df83c1007214bc15183c3153a0e744cf89b71a661a7435089490ed22a424efc2f305fe28bc4fa837102822f1a4dbc7730f061fbc2c18a94933f0dd409f841893271d24418498d82761062212ca990c1e109473249618a2614143f849498fd6141c3f94947960e2a4c08a83c3153a2a5c3bc839d122a2a44321884113ca271c4c389c5161a0bcc5178e391a1a30da48ac11507862a741ce898d0d2922be321869f022a0f0c54e8779073a21044f289e7138e26cc4c389911362196c60d847188e21efa434c4b90f4a1c5a34aca93152e2c1c3bc8d32884b2a3c54c86ed0a5a2bec2bd845d13ea004c24b43ff8d4226444e28da5161a066c17f8df103ed079608a83c3153a2a5c3bc864315321a841fa83bf078200e4277839d10321cd44428841136e1efc6f5860f13ca278c4a389c713ae26fc4c389d512c2196c40e84d30a4507661788b58828b1de434f8da50c861cd45c98c1b03521efc32d881f046614844a44115822a29d40a28a930ffe201c7228a98828b051434e86a90d5a1a8c54b8a9915220a8c190887f08220dd41b980290ed2320c3f9411583b2051434e811510d20dd41b9802903ca0a8c54b87ff100e1a5454c86b315f62a44298843d0926078433942dd9366267a0f2c86906e60dd401482dd022a10940a2869d0ffe2a644578a9d03ca2a443598a971c2614cc4e987f313c213a427589df122a20fc1ff85cd0c7639d454741e5822a21a41b98375005207640a2869d087a245434a867319060794249491585ba04543ff84171336) (ReplayFast.packedGroup 6 0x22d446e4f35924a24ea799c1a515b93cc635781a5101a2cbc7254f2d85623cb2001c003151d3cbe3a788369e5b0d5c6a54eb989ae2ce232ac8fd0405000e46a8db114263cb4001427d84060cea001c5d30baa175c1588a9b15322a2c18383b3163e3ae44e189c104fa302c5968a5f1cce0b8c725826310f20004001803d008e069458a8a97058e25b43bb81750ca93cb62bd8a989e571d3c33a4f2983f61c62793c35b103e08ac1994f25876e0ed458a49818e822602740c2b71d013c8e1d18f2091ab235451743378af627b215ec333066e0af405b4b318d5e0694598880c9e430d4c09783e491ab235454e4f1f87663c7246ac8d5151d3c0640085ce91ab3c0446a83b3151a3c762d485d11a0a31444214f1b95263c663bc8a969e2f041c02280b69e033c0454e4f158c861a9432f4f019e022a3a5d4c2b106b2341440f84d717523c4406c80e3066a0b14789c911124d3c462d9889b12e53c0646a83b31e02284a775c2b11386270460589251766358c1998841046a3baa769c2b106b23b4a780cf0f1b370bbc15883591b363b4e72b89d913a624444918ed29b37160415883591b36210c4f289e31222334c5e9892505c6341419a81070b5e3c025d4c2b117513c3e2c08f0b95320c1c7858f0d901a3adc57d4f0b85620d644e189c117a6302c4928bb31a0a395c19a88430b5e175c7804f0985421fca783c70104053c166b183551e0705ac5994f0185620d54162889b007e235c05b4ba986aa08ac5d4890c8e0b1c141014eff96d6230246ac8d5145d3bf651e877914713bee41988310eca2d2a77cc6490c8e224a46ac8d5151d3bde562877715853bd63bc8e89834a3a244204ef382c60862778c801155a174c73a4eef80e2223a776c25704c2072a775c25d16753ba605483349dcf228449346178c2e0f92733c2e304c6399c03a4ee590022a9a771c3350152167a770cbb31b713b7e3bc8a689dbb20045544edb95a21ddc5674ed98c8a2a9a76bc8011545146e3e087bf04fe146a762c3e31ac606fc7254e5f841a1c6246ace5f1d8a235454d4ed582321052769c2c501aa0cd2768c00f039d3b3e46988fd04060ce401f80b69d9b1d1c7544ecb8ea619d2754c6c90cdd09f64e189cd18162494452827c91ab2a7446a8a9897a305d4321899f0f1a3aa246aca13060e23542e685d70baa174c5458eb91866270c4e68b4b180e302c49288a504fa297c1c48c7510622a44391875702ea1aec5e8427d85620e8c1a8827c987305d435d8c391ac53b1e0ba86629d8b397c7628af51d8e174c4008aac9d932bb43bc8ade9d8f39d45124ec5953a3b14509427d858a0cd41f181e507ca00fc069827d00b2231c45f4ec591aa366e2e9894c986720cc6cd882e97a3346c54a48d5856216045e88a9118ea297c1d18351060223544214bd182ea2f4452f8c69152e1adc6198a951ce339b42dd85bd1ce13b0e28588b69d833af419a4e5f9cbe28ba66cc1a519b1397e72f8a8e9d7f1ddc58f4ebd925227a275dcac10ef22b1272fce5f15393ac613d87c49cbf397c7588ebb0ba22a321aac2b106a93aee50983071d4e3ae64068eb78d5e309a75ac779163d3ace22489369d63200454c4eaf94ce1b2c5344ead9d4225b4755c549112d34fe1d1830d1a7d3aa632f8b1509aa2ce23a2c74500422692753cbb51b613a964038acc9d471b1453e4e9d8cde3a745324ea18ca23a7e2a3896c9d3b059c6474d419a82203274dc6730cda09240c84e9994463a1c5754e97850e0f8a1aac3551d2b05c41614e9192aa322a72fce5f15362bec54e8a8b1d2228bc74985cf05621ffc5468a93152a15045d24e938e9e20bc418866d09ce03e42e24e918dc6277e4ef8a8e9ceb3a3473a4e8f914a27a2746cdb107660bbc0d28e889d17334c7254e8999aa392a743c28706020f8a742c323102d3a0e1778b5691ab27944f189e91222249445282c5066a07941f280d3007e03fc05b8059118e2352740c3b305c52e963258783174939fe36e866e9cbf0cc472f4e7d876e0ed459d4e7b80b222644644e798ffe29a273bc0b3166539d63ff8ade9ce70e7c5394e71964e2ef441849a7850e269a72fcafb0ffa292451782b10b9e2a745488a8d151615043ff8e5f152539b641788331cd70e2c5934e67919a22fa72fc6431b6239664b689e29ca7190c4b64bd1874626fc5e88842957b2af4186830514152af6507830714552a8617e82f3141526fe1a889be8b9f173c55e8ab10bb62a8255ec5d10ba62a7a2e7cacb155e173c55e4e4b856e0b82721c5050a1e125a71cc39f06a60f8a717c2171b55146e28f851b167538ae17f82fd13d5387e56585a91579384e138827502c9382610b85830e31381e2c187169bfb00dc2858721137208626fac50f0a1610b26f8c50f08d932b63258cac9b7336c46dc4dcb9b9637ae574872b15ad37a65748aef15c237863ba87069ba7047c0664dcb95d236d456b4dbf9ada36ee395865a9b7331245224db58c8a196a699cd3315c61cac5684db18766210a6d2ca51056e0ecc1994c9f95ae289c64f8ae09b07144c3d98d7f8066182a6bbc7d10fae1c5a6b5cd6b1aee15dc2be89fa9aef29ec2bd89f29ad72b1c50285791509338e6728ce29ad3048c0434d578d6e1b045694d4985ea0bdc4f54d338e4e1cd45674ce599ca2a842ba89fa9a1b0a9c1228cfd8472)))) (q (q (ReplayFast.packedGroup 6 0x1acc50d435582a205ea130c2611e723ab454b83b306a924a660489d286ab0bbc1aa465581b23c421aac3590562183c7ad892913b2274c488892317662e6c1aa8333066a3a64420816b02161952494c92917513d6e2ef8bf318a22ea237ec92713ca1bf2756c35905623ab41d9884313ca278c5e989251a0a207c1ad8333066a1cec39382ef12222e6c0b580d919a6391c480820304b2392a77ac64d11bd3ab61ac82b10c1e0ecc42189e513c62f4c4928d05103e3c9c199833505de036426b8e47134622cc48882b1139e2e6c3a1816b0e023ab478849298bc2177c1ac82b11a0a0d6c2c385ab0b5a0cd459c8929162a27a474c4edd8e6a1efa37ec3330dfa210276bc5ab0b5a39f24a0c9d31282163273cc92913b939d605980ab00b12356450880c84c3284c13082b11e7239d473c8ed715da29c41d183510602235276bced705de1ffc52f8a9307463d6c3bc8c0912713b5e43985cd06623b5c55c85db1db93b5e2db863b105e20cc078824b072139e673c8ed715d93b9623f842708813b5e3ff8adf07660bbc77a4e79952e0bbc4408f651cf23dec4f28d5b1dca3b5c68fc6b71a3d3dee4408f651cf22c7c3bb8ee591023dc47724f63918a179a73cc2b10bca178c2ed83b31ef627944888cd305c6392c2ac80710342067446f8e790ca22c5a73cce791ec605d41a78d629ef70ecc2ed85e30bca0ac474c8b1f0eee39e40ba8f63069e358c4868b2d05c62c542ac80711df2230a7b1cf71197e2ada73ccf71159d39d61308e751cf11196215850908c93a362e088329cf339e47464ec58c761904282853a9cf339e41808f629d1b29b41d183510602210c4f289e91222334c4528ec49ceb098479c8a971d1a39d268fc1751a3d3a3644087ff1eee3dec0ba86b71ee23de46b689e51ab619743928e8d15b13dee7468acc9ef320fc661877915b13dde4408f7592f217046394ee786663b9c406426184c2284a7b8ce6d0b823dc2753cc9b184a330a46ac8d51eb509861308a971d4e2a627b9c98911813c8e69687be9d4f2fdc18389d113822ecc58f8779184e2a2a74cc3b518731e044204bd98ec62f625fbc57114e909861308f611d322bb45388f2307462fdc7ad426184c23a9c54b8a99153630e479c4f719cda22c47b7c3891b113db62db8c3298730c1c4e889c3180e1b042e68f6d02ea30e41a789911162347c54a4f6d95223d962e68f649ed722a40084f6980223d9e0e881cd04a60a327b2c99112f13d76325896c9d4f3a9c54b4f598b6e17a431d4ea79d4e2a627abc5230042258a753c3071d4e2742770c7250cb509f609c841484c30ac479c8f5704c23d8413e8ee11eb229bc1d18f5c9eb327444e089cd176622941d98f5b108229743bc8a690ae23d62770cf6105622bac5368a8307460d44362880d13862704605892517660d5464782c5066a0ccc5f9884102d6042c01f80d504ba00c445a8b151126240446b82031d4202da13ecf61066209f47b18a6f13a23b844e04f6387463d6c7afce8f108509f65758a6d15061b1469f4261856221ec5788aed1e462a1c18389c31382302c4928b2d17660d547af857d1ec60ecc1718e4b163e06745f9810f04c21ddc0188e671202011413e4f638ae22a1a7afcea71e453d5e79c8f57110e3a6654b83b31ec23d7c5df8c0b139a24ec74c4f61860e0c045374f5f952e0ecc7af884113ca27a445088a51d33274474c4f5f952e0ecc3b987770ef23d7c4e88a6f15ca2b744df8f3d15a53d7e4e688a51eb6297a7aece9906a2235649e893b127224444928bb306aa358c19a88d506653d6e1a88e969eb3201c5304f5790f62a6a74cca6f06a23a62791caf115da0c1c4e8430b86163c8a7aac35b1ea2322c7a9c5af0e7620727a8c5b106ba20821adc35b1e9f1cf440f4ce197321cd46708b929e9b08d440f4f4b86b6207a697cd2f10813d26185812f07cd3ce679c8a2e9e8f0694725419f8c9e067c3424f3d8e9e1b3479e87189e8b10a426d84409b4f251459c81731b4d3d0e2bb8a2c9e73000c54e451f8a3e13543df4f3796c60b1a799c03d00e93c7612a81ce9e0f3cdc098400380062a3a0adc15b1e0d366e48882c491ab2fcc420816b0216097432acb150eee1952001ca1311aa000c1d98f1d1b362a32787c66f0cea1b8c21f4c1d983a3412778cc1d058935463c5844d1aa230c2767c2830e7a1f0246aca13000623547678ef09e1b14843bc87be9d9f0ac443a8871152e297c1d1835106020a1c1f1893d127624e4488892517660b146b18355066a210c4208bf301aa05ac08585d10f021ddc7678b149e170e8c743c3511d0d39e67468e789dd70e8c4214ed38a1212fa74ecf390b35000e0018a989d171d1c3364003951e2a8450980031d16278c5e98d0507663c3c7004e8b80063a741d98c171082210c5f98a150bae3b4c4068611100e341450e89d90cf23a2a769ced306b2270c5e98d05103e16bc7754e9d80060ecc78e8f0a8007235400189e5122222847868ac914322b1c183880d0d3a1aec3608abf158a1d6443c8e9c9e1b000c7868a2305de3cca7a0c6751e7f26d438f4f3d936a19ba799c00313ca3c345118cd305623cf42e98aab100e0ecc79982e09e7b288c4cd8e8d15b93c364f288a114260c1c786472991f6080a0f2c3a306a2079228ec51d0e521efa79dc4a70b213ce608f85a29e6f) (q (ReplayFast.packedGroup 6 0x433e395865c96271cd458950cda08a0f92865c0cb0b4543264b6891916b1431e2a08e592099431639187eca187125c7e68498a18311b42158716a17f1d4421d87170a2210b285ec2a30fd542ee1be8344a1731c94383455b8ff2156a85bca5b1aaa294a79ac00900c526f61cf82b7137a3cd419950b5842e1c7a856c2d505a203d485650b385a242c61bc837b005142be16a82d10cde19cc07a84e9215b092c0144b418e1e09245a08daa967b085459e50ab842a0d1413b87189873095461c50a9903a208439d835d1915429e1a3834d01f208f401450a586360c7400a50a389d603e40144eab8a8e3aaa850d09d0b82362460f909f86fe20c284ec833105e0e0460f509b964e0e3c41950999ab624447d1865ea12f14dc31b4cab8e7e32aa30bc6170c22208230bc9dd114a185a84ac84117e6041412b8b14a12714dc4418640934b00844d28742a12319647d1508f96162dcc64d4fe99fd2167a846c2af05da0b82845d08905c20b8c0d2806f13fd42265528f471495421e07c80ed06913ef61778fbca10b176c41f508389b612f2840c243055141fe07580cca0fb1cd45c9507b8ad2202283cc23b043141de0778414a0eb03b4067507385e60abc6c5cd8b10193e6627a8f98a0e303dc837c2d305ae0c6c0c9506d81ee0b4a835c153035541a62f283ad108d419e432882e904b0d8c4125065828618f27b8c1a31dda1a12599c87b1ee105b60b9816d1665307660e8b9aa0c71e9c7fd50618bb634fa82fc5db198541763e6863ca0b7178442150598bc630c282bc139082d4156209840f0fca2212829c783108110c621886470cbd41460cd81f4a09f14bc3f4504d8bb6210a825c59b2093144c38b4105820604144215047850e0d8c6d9504597a624ea821c25f208505560aa814d0585410e12983e2a08300f4599503f93ca01bc66982e6a07b166438e4e9593ca31321afc35f1d2940ee1af82c3207308b41f145638ac6124281bc8e702f540d627e8682a06724ec5e98c86a06309dc1ea4b49842a2d22817c5a70c7540b61b183a9055e0bb44f289e92057244466988a505860b840df902986c60f8a813c2af05da0e9c03982e29e0705c47814c9185da0e7c64850258eee2102811c84317e63d8a810c87f0dd2205a778cef1103d407e1dd82e3021f043c421501d8e7e3b1c80dc4d310393d3e1b48f4ea0330eec03682e2a02f1744421858f073a02a41a3492f86de226c497501580d2027a1f5c2d507d60b5a27dc4fb2027107c2525011913624bc1b6500f8c06166a806c3230139402e4069009918627025f0c1a505fa2f844e8500786ee0d12802c7bf08e61a0a801c371068940063ba864b113d3ffe13582a69c9b0edc72640dd87ce03741f142638502098c3e04ffd8772098c4204ffb842a1c627fcc3a905c13fde35d8175198333044064ff5824a047c1a44ff38c8e19244474ff18ef236ca7f7c28713793fb62278cea9fd7230c4e94fe98a16168a7f3c119028d3f963a083651049346e0bb8d1a9fc71d4c3a880289fc3069432682e500e2225a7efc02500461dba7eec6e909313f6e2288453162d3f661c6838f00512e56418882f071a0e3c5ca4c5d906220bc33780f918b93f5e1cf8fc905c53f5602d800c9fa715cc5044fd193b2207a7e7c537092d3f36213846c9f9714dc3204fc992da24627e3c7730fd53f16076834a9f8708fc1a54fc1868e0d3411e839a9f7f0d1c11e834c9f7b0abc34f8643133e25fc0d2898306c62e5c596868505ca3eee170810d12693ee61a989a6975b1efc5d6880c9f6f044c31c4fb584b2054c1004fb3868e0d2c1378e5c9f6306343374faf850e1b043e24fad86c60c040ba8fa49aa70ea41578d5316353eae35b86450eee196c7d4cda11b4f301c4d6495f8a46369c4af4fa7903e20741b38365099e3d5a7d2cd5b122219747d1c7f705853e7e4228cf91b413dce08c814299c3131c21a4c819ee6196a4a9c18d128b1d4c3a882d105aa24c607a8028913b0da43a0881e8aa31924159896c88e31cd4321869f0ef233844208f9f08e21a0c63b8c81131e333c2698c0717a626bc5c9881f0f8203941198e4707b624244988289133e0ecc1b644718ef2338441f869f0c861cd423884fd113a26bc4d68d5b17a6196c40e841d128a253c2a88454928b134c4a28434913b1de4670883f09fa11c44208f9f02221a7c32187350f7e22ec44e895d12a63e8c32d898913b62074309c4cf0c26148a7d1c4fd083a133422a85d30a4533863bc869f0c861cd44f289e313ce356c6678bd31a5a2e4c32d8b9919c2207440f87c104660534269825301ca2ce4723890511d20a2458d817888e31de434f86430e6a3e8c41f89e513ce356c69684710cb53e8e3bc869f0e6a3e8c23987be9f471de434f86430e6a26bc4d689ab1ab62f4c5d98b930cb6207440f8841046610cc0728f9f1f432ce47cd4f9f8ef21a7c39a825f04aa2e6467b87c0986f0c5461b4f9d823601fa7cdc4fd1f33044458a4f9785c6097c1724f9580aa0ad41624f938dce004c24a4f9195d22b8459bc64b166d3e3e333866909d93e3635d880c9f17173431b4f898bbe30c27c3c6c5101915f62be857315553e162ba8a769f07177c41f4f818bb62a8a7bfc5350c813df615084149ef7270c4064f6585421fba7adc26114252dc65b882c49d5b053c11382029753) (ReplayFast.packedGroup 6 0x345a608c3e318220b0a911c37f1069488617f82f913e13dce3208f730c6d41061b182ed055e21044f289e313d224446698bd3114a0b841718c87163640ec162815501c6135c820521f847a087290ec6c1175943ce1c382d110622fb412484eb0ed542a63c18d3b19593d261438f489f0705fc1684ed7906620bc3af8fd897bf26fc3218bde9d33270c4e08bd317663a648798ed70efe3e0a76bc3b706b63b5c45d90a8a1e727045d98e9913862f4c1ad884317e6178445d8b1521e642a290dc7a1007141761cf905ca433084c01c50098c964022773c3a31dcd485e3f1863aa42b0d2c08e80cea4270dd41b98028a4230e041bf8028a41f20cc417838117b1127e24f8b3aa41b218c84e50a190ee4282905c44f0bb629e23c7c84117e61e3a869c23721a540e61199038a4130bd415c819d1ff1481e4f19205924a367a901c20b0689480617582d5154147fe3cb91fd8f3200e28fdc797007147e68fc8a1b0d5e2b328fcc6a10d7628728fbc237202141d61a58345023a41d28fac6a102ee2e4c11b82c2a3e71b4c3ce845f0d3547c632186a10cb547be31285c2a3db0c1458651eb85620c14804d0091619433e32290cea3d33f6441891e784920b5a8f2c18d1f6219cc27490aca3c72bbc1d48a6ca3c32e5c59691cb0fee0b928efc1a51581417617c905ca3bb18ec31f84e30a754176394880ca08b41148714f7180c236be18a82d2981b2c9c38c47cb8f9641725dfcfd90eb236b24c5cdaf0f7d243e092890e91f30ea41d98a71128e29621edc2ef034a1a9432181750cbe260c4c58b97165a23e45df91090d0e0b841728f7103960b0c16384ff021a08bc1ed80e1117630328edc5cd0c02445457a51d9908e334488451158ef244545cc51d78752211a660c6b31981475638f871704e208628e9c8590e2d47461378218a39f16ec2de91cd9fb222c284dd09b105d39c643a8e70a3970694358868693630c844d844b7801612dc10d51c9896600a42dc80bd0b3d471e0c08e12a2d3046c8b451c58c761f7431c51c38e4e28ea8e0c125237f04742cf51bd81860d2a8ddc20f0e3146e63c18a3aa36f1bb483e51b5824a4612476c6452011238e47688e2a367192c383428586ca0a141f151b1828218fa394c9cd114a270459689c3124a2f4c1a982b711ee438c1ad8e4b066a0ccc26b80d90e4e322c82181530e5146be37687f2a35b004c24851ab852a1fba8d4c2a10831469e0908050a22344440f48014a34b0c9431951a393c62c7a8d0c3b3056e0ba28cfc0770019467629d8636a3373ce45145199903a3144624519788e228f28cac7eb232708e415251918c5604fc2c187eea31f348462890e2a31b06bc0fa518b92da278c4244cef99de357a8c4c50f1829461e2278c778f0631da5a0c4bb0966030c0658029168200328c2c5eb0071460e871918198a23baa8bfc783220136ee3228dbaa2fb1ba429b90210c6e0c8c190801522f73f748bcc497084e31e28bbc6e9091d45d615b8a2899470bb46514feb9fd620728b9ca4f02ea28328b8c121079945be2d2859b01da03328b6c0230b9545ae52a8735149d45a602780cc9c0338045475167a2ca16942cd80ed09c6172a8b2c50309b214f28b1c3950b4a166c07684e70b9545860948b2a8293051c0a480ef0026028a8afc46d22bb125424b84e10889456e1e28038a2b3004c0fc507d802607da800c2750071306e3528c1a9f7b1cd47de4fab8d564002130c1bd04c13d6e3928faa9b7f20ec7ad4003857e000a68dc6fb1b7d1ebe34f907c8f5b1cbc68d45c78f5a00dc3d745c38b8600942e342619076098285fc7351b652f863578be09eb70afc7ad40039076000a254c4a9217d354e1768d529fef0c1c7fb50b98c8a42e21afc30106bd37f62898dfc996b192c65a49818d4a26028abc6a91fd9338620f8ce084571ff454e415b8456056a779c26d1de5119e2848466a0f3058483c4f9d809e3e728aac1910ce9454e1ce8840a2a30ecc725514f800e061c6c0514d86c6339e1768ce6a2970d3c839514985d60b4202ac055058d43ee61c90faa28f22dc2cd5145936a0d128a1c5d3198545062ea8beaa27f0024066467b8cf632ca89ec3531fdd44ee2ea8c30a2730c6416a513786b2207a5e2c18d178944d61d4908ca26708cc11781caa26321fc742512f97a62c6a896c161032544ae0b3837d05a144a64548011039d304e6098490a24f085c38c4fd180e20b927d6c3631f5a3f42892c39f195d448e1f283e904aa0a2a890c86717d9447e0058444a23b0abc172511b8c92053432e51198f1a210412f9108a22f03342cf48f385ca23cc0e641d9855e076288accd1108d444e6798840a2233f747e68496a21f08c411b83e8a21b08bc145510b91560042884c6430d09441e0cc8164a20b1cac3228ca10cba0d3c0b382d0a2070c347c647398e72322a880c3a90c861a940d28d8f0d09368e0d28da2a1ff174462444678856119a87ec749105d43ee3c087c4a1f306ec0f74b638e462d8a87bc0df07c943d61b182af058943ce2d685ab167143c600380cca1df0be417350ed8e7a0a143e0501580a64052875c78121d30ee442050e7830e0b5a872c9e5107d438e1a9881ea1c3018c16b50df89ea14043df50dd82ce2e4a86dc4bb0b35436624d859aa1af1b0466450d593822ecc62450d384620f8a868c0cb0695))) (q (q (ReplayFast.packedGroup 6 0x4bda85fca2715ea2b5c5708a5b15d229cc57782870eea0d4c85f532391061fba990c5cd0cbe260c5d9931f90862a7298ed2db15e54c6e6b685cd0d3a2a4432f898313122ecc4e48843144e29cc8818af2a633260c4c48bb31392210c4068af2a5ef4bdc98bc125023a167297bc00725ed4b7e0018a59141a293c96f8a52a62b03a4066531396062a14555856b158d4c465d99052a60705fc0b252f995ea2b9c8548ade986b0ac461a468f947228c451d9157145908763478037006a002c97c8669260612ac25c850b087e1b34373821ca61f2b745118a6f15ca2bc414387750e4e36ca986c0a3014a03bc032530b8c961a1210ec1b90439445e54a864b152508760038165043a008c88b530995e22bb45738a2515be4c1e3ba93058c962f828efd1df14314c0e3478037006a2c8c1eb5301948e292c2b989eea5ff2a548548a92a5fb2ef441b52fb8cb62a4297cc68f006a0e54003800b088a009497bc0cd0b454bd630085a0a5e735b46ad8ccf0cbe4bb28f0ca89144e2ba457a8ad7155e2b84504844f1a36069403782fb23c2260a978cd5b199e4bb4977cd6d25d14bb65678aa3159a29f4975c44f19694ba632f8d1b147605d450f52e795422032972cae515a636ec57852e387ea0fc43f752e195e6289c5748af515ae290c96fc72b1fed4b6e5728ad315ba2bc48298c251a354b665b98dcaa58f2b3c3c18acc8d2721ac31b468f8d1e002c34992b58dd21b742214693a5521a3c96c92df00161b7c21f84db216a1b24334839d0d3a4ad42d0869306861dcc0b2819b153a4b6c5b592c715254b7e36f86010f424ad434952d98d1e002c1ca84430da64b6296ed0a915b94b6e4f38840a5b3166c2fd860110114b5e15288890fdd4b5601b803505ae018c61b83d4a5a71b9495d52d1834a42a27c1c31b1f054b169628a86a59f35b46998c771b4e3de44f28d5b199e196c5678aa3159a455c53e52b786360b426d3cacb15122ba45708dcb1b4e361263bcd3315de2b6c5718ad115524adc63b52cd95aa2b7c5128a4107b70abc1ed52cb95ea2ab42e98ac8a5934a6423892ada55a2a8a94ccac10ba62a927deca2715ae2b847de8a42a3b72bbc55485d315891a3e34780370016476c37186690d961b9421f84db25314b1e65686891502113c5534fd39fa62aba962caad0ad62b22961caef15b642a457152c1950e2ab42b98a06a56f2b6c2278a829fa73f4c54452998b460d0c95d51db8d1e4a64005842f0d3a11141ca8443004e138423f86d70dde476c95b52bd95da2bd45568ae715aa2b24392865b228730948a14d6d9ada2b3c3258acca3b7173485a839d0b460d0c95f8167033230bc95e8aed15aa2b7c51281a523b54af66998a9d108627946ad8ccf0cc64af295fc03725754af65678acd1aaa286a95dc1b902c94ae67bc8a9ca5570a7437c468fa55619a494c868f0bf6142c40485a30d220d0c0b2468fa5564a6495a868f0d9a202295bd0b50b8e1452347d2b50cd24a64005843f0d26136c85a85a10b8e0d0c3478164a56b19a401b800b0b36167c40384ab068610fc0b286e703714ace55585d3158d4ac6612865aa5570e5495552af906e20bc1bb888ca55b174c55f52ab8b364aa62fd92a78bd62bea952c2d105ae0c6403152a395da2bd45788ae71d4e2b52950ca91153a2a5454b8ea715314a7e68f8a12a533180494f87fd253115be54589f50ade2a3a94fc59b0956484441b5299a53219a4300803710064a7c37381b902ca0d0c2cf529f801610fc26d859aa53b28c451f857114593d0e51a8f43147d4a6e1578b308d2719a4005843f09b613842d08515068611a43498164a533180442788030de2121c31b9162a52f2c6c52f5293a52628fa94acaed14e22b9c56a8305211d4a4e51e8a3b146e2bfc8475291870200a2947c4e1087d4a361178f10a517133c78852898bfe00e2943c0290966381a942c7190e96160c8ded0b123794a0e090811b06994a0613983d4a4ff046c0278086a4fb220c8d8527b8d4244245d7880ca4f30ebc1d88b149d1b063418982d892f321ec74689789eff220c7bf527789c2139c320527585461b540fb4fe99fd222dc2d152738fde1fa413282390dc20a92938c43709261364216526f805248ac91a526d82fe4632935c18905b139de0558e769d2f0c3474b52699a3e1c947d4526794321b04562526586b244dc73cce790669498e1ac8e0ca4c32424891525f852e07ba92ec36307c9496e13487eea4b3144c092925784ee00e292ac7a70f4a00e2929c7f10fd20914152525191ce22ca3cdc79b10da217a927c2871b6549360788142a4971b0450e5249802a125a154c1f703ea0904154524794fa2a1c6508a80a48b360403180230325490e12082a6a483061c16a523f97aa23da91ec18f215a19d291dc45d0ad147262f791c8a4731e64471c2990fd909660a68259044e238a91bc267054d30162758875180a10540798b2900513016275824518091086190841108260a74210523580c20b4a919c2f914cd48c6179880ca45f1d9c126522d8fca1f5c126522b870a0e0c014522989d200a2821c59f0b36030c2598028837f0d8c82183e3058640ec0df88e38356238c0bd5041875219f432690409d730d8c49e89d913ca40a41f28b1b190e08c484a80df1d71489e1b1893d13b20f946438129205d489666988df0c9a) (ReplayFast.packedGroup 6 0x35ca9dbd3b7277728bc9dccdbf14914ede52d8af514864e24932c2b124c94ec69ce937f07ae00dc45b9377010219a41ce869d0b36168c2e692df07d64ec49cf93b50d9e20242f49328a76b4b9c996539f938627045e98bb31086296c9cf8af4a6531a7499486e727673d0c9d7884313ca22849188a98a763173434e86e10d924ea454c935110854ca69948f39055e28a29d7caf3275b2a249d5c577159542de52890b714194ea652d82b7265546168c28afaa65b295c579932d144539167228a74a74f136c214843ea74b29443bc8a54a747296457a8a2504c229029d0c9c313822f4c5d9884114b64e7e5748aef24c6290a9cec8050ffa216c427859b116e140c31b8afaa113422450a539ba4560b5a9bbd377079d4e6655e880ca72f295c51f82b106694e561268028a7270c1452f53918b9a2a745248a5f1a7e284a9c7caf315ca2a145558add20a6113c9c6ccd119694e2e529872714a94e26574872715dd4dde42d9376a70f2a2c53a93858ae627d29c1ca4b0aea27ba9c0ca6114ba29a48ab8a6ca6ff00d445b9316a6fb0ac41a88334a6f7192c72c9052a6f329ac8298a68a6ef167c2cd811d116e00dc1e65375885200329b9caaf151215c45794da795ea369c5775173a2e628a2753ca53149e292c52b8a4d14aa174c75351b9a37228e29b8cad315ca2bc45428aab15ba461e3959186a6df2b9c5208aad15be281c3c181d919aa21229b4c2f314850c2e1858eeaa6cb2b9c971c78315bd478618c82d292ff121c2708538810302041ca897f0b460cfc41b497f92fe0e74217869d26d24dbc8f0936b0b9a1ffc9b251e1843a02044bf936f26d20cc41ca931726b60e74217869d0dd21bac3688447003200e401385a30b3617ec28981930b9a203c3f782a507ee251c971927f1c624b3404e91e125e22794421536f872a4c5c2cd936da55200e29b5c3950b354da61ca931726b94d9e0d28b3692ff02041988395262e08741ce8277077e0f2413782690b46166c065833f0186003441b897ea5e72bfc1768a6e92ff4d6c217869d12fe10dc014824d02ce4bcc98d86d70dde4d0a98dc5cd25414bce37486d30dda4c6a4bfc5cd0d3a2fa49b392a10ffe1a749b486f512fe210c95b89e502ce4bca9b4cae915de4d7c5578ae11512260c5cb9156a6cf1734403936497d3173434e87ef101e22242f4862d25ca2fa436a931d26330be452f4be985d600646658d4917d229ba972d31926be210c4f288a1101a4b92040c081072a4c5c1eb839526bb2c8c01c485595aa2b9c32292bc8103020442a8c7107df0fbc41b535990f21fba42ac3950b36020442a83cea68303ac8b44c9b95ae2ba45778c9b15e5215642a882e810300cc1ca821d0b4631fc2cd85cd073a10bc34e808110b64d1c36b86ef26814d1e2e6842f25414c56579934714854b7e0269314810300cc63f848b04d209dc9ad839d085e1a743f788550da61bb43748d6d263a020499183ef26b24b8479c92df1451020634e839d10aa4c742e6935d25b2222498d88430bd218b40b389e5114220341758081014a271c0268d808103013c0409315014d4d966b68a9d108627946ad8ee11a664bea770cad515ce3b8457653639a66207a9b0c47115d54d7e6e58af4a6bb4c746b68abd25c220344e189c1180e302c5d98841258e4bbc52c8a4114e226fc5124c7f8886111c0048c7ea6b7121c2708446a6b335b41ce842f0d3a1bdc24392e305a2059c99a9321266d4d5e27087eea6ab00940138396a69f11fc213844292ff35b434e897f0dd64d3c56a8af515ce2bb4421872525614d3e699934f108627944f18d5b17a6196c40f935394ce0d8c51b534f95ae290c5778a731b962c4458e497fa59a25fc421933713ca356c977497f95ae290c5138ae114e637ac15782ef06c625fa5f4cbe9269e2bd25f4d221267a4c644e08be91b954d464f288a125cd4d3e5f7933ca69b2a14555857314094ca69958843176a4ca29a5ca87269315c4556534795ae2ba457782f3211d4cfe565857b14110c2e747830aa5ef2a242b88aae967f34cc99f8ad4843b087400592f7167e19a4883934500720324092859d116e12cc10b843f0e321b3436f87b2a68b09cc99cc21102c9441e1e483cb00712cfe97b821d00160e74217869d088a0e542218027216a166c0928039182a08441e49339167e1bbc3749343185e441a9a1c5cd268335b49999337108627946ad865b1a664cfe573872515d92cfe092803907920efc1088c15167d4cf6910880ca67735b44e189c1180e2ecc32f92c7108d4c969928af2967f42d42e68b3f0dda4a82992cad715d229cc57782f9211d2cfe1ce90b5167e4c6a96ccaf515ae4b6499253398b9a1b4c36b92a0a66b2b5c574864526414c466b693370cbe4cd44c18ae726222b7a99bca1b159a2b3c8298cd11aa94cd632f898317664cd47ad8a1ca66b11c48298ae29eb72b6c56c8f5b14d14cce5138af515c22ba45778dcb034a260c5cb8b36a6632a5452f8a91152e2a4c509877722014cbe50a910314c14c96513910314e54bde10e93250cd24bdc45b93270072049499391bf00714ca679c92e714ad476e421884123b61de494c532784ee09bc38c52f7a5ee4ca40929326a65b098451f532b944e2bcc5218307144e2b845988af2a653167405e9327807230541378164a64b002c2228395004a)) (q (ReplayFast.packedGroup 6 0x4a498483eb15424b9c4e189cd17a62294a00925d10bb29ac6878a6c87d72b945118add15d629bc51f87270eea411a1e9c3c3216242cc16b832f109e0f3e04c863e843b0204273821d0cd20f3c99383d31e1e0faa1e9c00b26fe0f4a1f5c08107d60f3c10e932718f61b3436f885d19c7164c38b85130f65217663d847f0d9a0f5c090907a87d70f3c040885d0ffa0faa42ec59310ba1c5a1f5c3cf043a19a404084e70b4e1a741e983eb0b6e31ec24584870d9a1b9c993839d19c64f440908117078e0ca405293e11e623d1c4ec8a491a0a28ba9f4ca571a0a28fa9e8d32722e2474a671cce3079a48ac9f982d099c7045c427863e87d702041e783d3100a0f3c10e86690102139c63d848b0dce0fac99384e719c60f1c9f485cb01da16948b8c4b90071338e19483cd22e2045c0528ce2a6770bf459843eb909e4fb48e785ca87a7002425d93d0879f0874334808109ce0fac092940b07a61b743728801267617ac2dc8039005209bc134824d27de48ac1e7533b824a4cea9cfc87518e94ca679c8a5a87a7502c10e939f0872002c1f58125010219a4273940f265250145a585b70c1600dc1e9822118ea2ef41fc824ca80b04942d3839d28121be4a0283cf07ae4c4c189922b04d218943138418a82317ac312862324b600e2a04c125079e4cd41eb860b04ee09a43119322a653502c10e83eb024a020433484e728120fac2f4940b281e08742e6839d2652020410e84e707d617a42e5866927d9503ea05821d273e10e404083eb0cd2139c36486cf100e4ffc09283cf266a0f5c915860b04de09a4126940d8b7200a2a05c85b07d54e2ea01938b10394e7e1f581250102087433484e718f63c3c36686e70dbe216c9cf940996960f3c1eb8c75177a0fe4137824ca73f17341ce869d280e4e7c9da540790124d662f493ed0b950fae040935907d550169fc8a491536500e6829401947a343c51d53ffa65a4eec97b53fd8eee2a5a9fdc31505a14fe64e993f797664fd654e8a9520a62a4a9f6c0f727d94cd601a9334a7ab1a3c51e53a995ce2a1c5568adf22ae2bb2746d22b1d193596402931287d70874334808109ce1a7463d8f0f08fe121c36686e70dbe35941f585b70b7a4f5457d43eb89ce0e741e783eb01ee172c9f993a924560b429f9c3f307ea18fa1f5c3cf073a0fac9d4d3bb27514fc60b2800ca7df292454e8dbf145d4fb607c82d69acb139c78788051ace35929f4c86718e935962738f0f100a2bec2dc93e91ac94fae1a98a6ea36321bc8d853e998b24b7c2d288b7006e0f34437863f02820fcc1f682d100cd3596273880515f616e401485a718b20e749848d65079a21bc31f83f302820fb416c8a9924024b9c4e08b2d1bba42226b2c39d04de09a41e2824d069e0e4c6b2882127a73d1c4ec421d843a02049e9859307de049463c800b1bfa00e29f3c23d0e3d250e106894300714f961ac835314552c4e3218b12a7c7014400653e1957a352453753df96622832798ca5915be2bc47988a24a7bb293c47b8a669e8f334c450880d14ae288c7a38adca7b74c9c1eb525b84ee496a9ecd22b05a54f5e43f8f64a7ab4e542b488b702424cd29cac56922d216929acc00908524f421ffcb3f07fd316601a811d116e169242acad315e22c4c575421d8102139c217839526b631e4004821d10aa16dc2d2812510b63164400933b8c164cd601b83d698b3216c0928c5907ad4c86150935898b304942db8b4b0d3a00dc13b82690c16201c62c86f30b9a049401b860b100e35b4134826f073a0f3c5de824d02ce062499a933b108627946ad865f15a63d6e9188a3698b34d641e748558102139c223848b18f24d6c1ca85a7073a10bc34e939527a6049462c8039255217ac2fd86e90dae215459f93c098b317342d3839d0d3a070437486ef0dae4ccc6b68f5b15da3b8462c8ade9eb72cfc1ce93c09a6728747ad8acc838317341ce869d1a662b545738af52546191436986ed15be289485492e503824c82699c26904ee00dc09285cd1a66182c31287ef254134ce2e685a7073a1a742f488070b9603dc07993c1263a4b9469982eb0dda029c71553d381020e5463c800927a308742d253c19ada20744ec89d31ab62ecc9af865b258e21029cac009043a216c2d243ff980e2f4c40e8ee0843b03b408e80cc810302049e09327272a08741ff812527622ec41ff812501024c9c9d38717279f144c01c53cda1b62d6c00653cba1620b5a9e4cfbd15dd4f1e10788590e314f069ca8081072a1c7c1a185a2a72b0204993821d07fe4dfe6fe91bf824a00e21ffc081264e46fc1ff8038a6bb4e9c9ae843ea6c32b4c5798af126c22b729aec02723a90fbe13b871681030874040866907de4e549bf93c10dca1b8c00c93a721964d741ea894700724ddc2d185eb0bf635a47188813014615ba9e2d3672787334482953c1843a020433483ef272a4dfc9e0918526ed4f069bb93b78bf600e29cac03704de09a445b90cb0b46003419f80c308764e529d8c0390a16432a9cec5ed0bfa2bea9bbcb5b26ea166a0aac155037d0fbe9bb939d07de20ba931ca5715ca2bc45759263147d4da6579936910191bf68298a5105620d6437e9136a73b4e749bb937f010219a41ce83d7006e22dc9d886dd0dca168c05492df07d64eda9dfcae715be355451253bd952a383454b4d7385de) (ReplayFast.packedGroup 6 0x942d193252852374c8b4880d009a0bac051542d9a360bf450f533fa8564cfc579542ba64a50a4715880ca853270c4e08c071766506c6dd8842a84f291c2bb8a4ca8470ecc52c4dbb876636eaa10cad715d22bd49af8b111abd50762438636a837296456f8ae7282f1e0c58f4dbb949e36ec52953fd98f24daa7a2ca4f0746299a220cf450882139c2cd53d194b20e8c538531d94ae29bc1d1931ca783294c1d18a6aa64b295c1d9931ca3f705d45204f318886121c7988b4ea01b0a6c3f74f318bda21ac62ccc790c6d217652c8af1144a29c417e839f1e610fe63f28278843b0e7c53341c1a7ba20846af8d7c81031a741ce808109ce08740e083f9001210a42138b0f18b2217433484390dba1b2c37287fd0b8e403401191fb00720f544c28373128e172c2f585a50a2a0d0c28b824d04f620049928852a7672a0c554857314054c9696a884119a24c9296ad2d50ef21ddc56c53259082279c69687c515b62a0c5548ce915c54b5656d878315c5489e9ea8cff2801214e4298a42a3f700642d3839d0d3a0efca08834f067e42c41bf85a5028a200440985cd0c4e021c05292c1104227644e98ccf17664f544218852a01b006400485a7073a2d2c01480c301ee03cc2dc85a527962a742e6884313ca278c6678bd3277e50046438a5f077e00e42fd8087201a15ba694c31705a5217610e83f9161e10a40e0808109ce10bc22386e90dde1b5c34e87fd10ba169c1ce8c011a5135ce2f585149a534ccc59f8d6d27820ffc4c793be98030dfc694485d873a2d2c01480c3268616921fcc08109ce07041fc86691e1d214e5708a8915de2abc5748a270c96113c3ba82af1ae50fe663c8080879f1b7437484408383087404084e7079e10a42138b0f18b20704334843910ba2d2c2db837f1df6504401c8c010a7e214c44683f9049a0d0c8fd85a490a75074429851498030f3c10e8b0f18b20704334808110ba2d2c1bf9411007216dc21c8427085247ec992485d879e070421c8669043a2c3c62c842708520204273869d18024ecc2dc802910ba489c54c8809001216e4014839d0d3a1b3c9fe941100724b549e8541184de09a412653fd873a0cfc85885a525ce17345f7cbef15394f469738a9d13822ecc42092aba7fa2a52913c5e90b4a0d0c19f824d04d2201c95583d490bb16e400485a7073a1a741e483c3283a00e42d28343067e093440182ab03d6213c42c8805254a1454043929d00ca18c404f92f316ce4cf44e189c911422f4c5b593a9244e21729e7c72714d94ece1ce85cb018603dc2d293cb0b9a50749d94c01838219a410e83cf161e316421384290102139c60085b900525044992c5a506860cfc12687e7283530060e0808109ce08741e78429084e2c3c62c8c010872172c06185a527a20efc01c91fb8bf64c4a600c3c9282e00e4282852f0b4a03b42e541c1843a0f3c0e08b0f88521c7c9938b0f0686169409293ce838302049ad91fb079e109c214821d18b207045a585b706fe266c99285c715f630041df80390bf61452600cb4b06fe16dc6005325879200e4300851510a620c2600c88d1061070610e83cf18b20204273844709164d6c8fd84270852169c1ce842f0d3a2cfc0e091630b7200a4a1093251ada4f041ff8adf15da2bd44f18c00a64b1a74a1085a5067e0d0c36d9325077e00e43468514a64b21541ce932507aa09a41268167284521565698ae50c8a2152a11cb3f28463b6c331898913b6509640e8a9aa8474b6442089e51ab6198c5485421879200e442c8514a83f196c4c48c0713b626b43e08aed1abe2b8a0e0c1c1283b0f2430080389eb7356c450865f1eb550261798a36a7a32224a0483d4a3f70f3c214821d010247ec5a593d127ef083c38f53d1a3f608740408b4b0b6e139c22386ed0da64d6c1e78427085210bc634837f282e1a749fb93d115f54fde1ce826f04d209340b393f6a80f2b4c5798ae514462b748bf8a6ea7ef35b454e93370cbe4fdc4c151fb8102139c22386d3043a0f3c214842726b6505c37685a7085e1a748fd91630b4a16e41a18029166a501a623cc471aa9506e916824d24b61f54a0cc5150071501e19f8343283249f4a038808a8330e7498e880925b235b41ce93d1266e09a412681670cbe260c4c48bb3172e27244ed9379277e440c6af8a1ea3f708741e78429084e4d6ca0b808109ce111c245842f024a070499391fb161d070609292a9038200e2a0bc3c9079600e430087a10a29505637086ed0881504e4039312a81f0f5462cc12518b13b6676c8aa2a8172b6494d8a1ea657290c157932aa81300dc4bf925aa5df270c60392eea80f3e742b453d187aa0484092856896cf2b945428add15d62aac5788d0f19fe455a1e9c20f0f2a1c621e7c081043a139c34e8c7918f619a423f84870d9a1b9c36f83d316ce16e401483cf278f4c9c10787190e3e12e43d943cf873a0f3c9e3525d87d62bc21e7c5b7216242cca0382d727e6221c1e7832e96cf49749e8932719c6502425c8b670e3d502699388090ad250160908038a7a30e749e3d3c7278b2bcc5728a2315ba4f1457553c7a5ce4dfe9fb89c0a4bb139c9f690b30b962e541fa888ca08f2d2c1bf8efa87a7020463c8c7b0dbe1b9c36684870cd20874273869d100a0f4c57d85b9278e00a21e9c4e70b4e2bec2f685b707860e741e9884f0c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x343c3bb87c10f7e0394267928ca7d7294c6df8a3a809f013c00651c3a38628f2987d30f14ae4fac5784baf975e42da739ce7314b5528652883a314d1523e4d9948ea5674acc579549b94b62bd4539938921c5526652b83b3271d451e2f791470b39525ea35883ea91f00d445b8e9ca8af330c52a542d8182167a4d9c3f913661b7c9d3935d0e2e1c7c3cb8e9d243126ce1fc94a113654e9655e8f39149a28a452d8a4529320d8c1d48616a28f044c31e49b38e2a26cc2d0504ba892167a4d9c9b31a1b12e482549b381020fe43348715228e1b9c4d9942d110a10f468693a50c161594a47803928e21664028948d0052515c02d80ef065a4152a46c20928c30a4c126543b856e0bf4a1d4d0d806a00cca3087b31a1a105408c859ea85b1c54a249491274b0fe438a94a5101126cea4b8afb274a12e44d953a58e2a0fe421e869d0dce525c57d949b228e19a4a5285cd291a4ca479c93a52859523616882d7065e018402e802900720824a4654a5887a526c23f86690b3e15a4027948ea92f1c544439496a09312e48244edf9dbe29b28a3c3f9228e528636694a0a84f509c99654a190d25282a51c243073152869d38e9d2865451e38a91470b41527e7968f108b434e9c21f935d0e2e1c7ca388025000e168401a87b2a28f451c38a949507f152762f49340a28f0fe49aa91470d9a10faa4ccdb914b652645775147a6aa451c21f5499a0ba29ca8a3d3550e2a221c1a783f90cd21a7423f86e710ba526457d949b2682451c2fd8393291e159401c94710b32014402e949ca28f295c5118add228e2baaa4ed33d1c561ca29a0c59f268215a2a4dc03528c217fc2cf54998e2a525ea24941ca92b1b9c21e922b27dd524ea4885ef28c2167aa48c4b90bd6166aa47d48d24320032a46c71920024fc238ac71520ce2d3aa45c59f0b46180445b54898666042405b5147934e29ba118c7c504621efa807cddf15312c9619c833504b6080a38acb250c060fe4a439147100600cc01a8669201e167c26d8113018e45d40068715100a212c95d86e70a7618f498951478c0600d48a354878c0600d4807859f09b622dc3ca9174a90b0d8c52254838f2a217aa40c44f239551f65258a61073e4222592cb4f0bda0fe4334869d1006166c2cf93a725be122c24386e70dbe507431c886f01ce050c8b480a305d62c94984832905ae0d3ca3e947f901a1ca65248a9714be3a9c394547da61e2baaa3dc9df151541de07a9076a8af017c9cd4b25964a50cc21e859f28ae212ca3cd43928ea00a4a3bd45b007151d6060800ca8e7295c5118add15d63ee45375457964a020442f94478f5600e2681cd030b3550ce9d3942ba8e200e29fec411082a0c7c6f35383869e4d5421f86e7277a4c229b5d25102f10fe663c943307f14c560388fda96e32dc440652079532481c4e0933ca40f2ecc9c18fb79b622a721fccfb707f13fa6025800c9f6f31e4a154ea7873e297a1fccfb718f24dac1fc85ed0bd617a445b85a3190220242228443004a009c24586db019a45a4003882f106e21ec3168391013e0cbc4e343f99f6e31e49b583f9010210bc34e8ea7088a0e5401280270b460334003821f1fd22bec2e380a91ada17342fd8039105e20dc446834f080a0e1c13c931503364b5441f89e513c6333c49286851b3e29427f4c84d105d3a9e7db8c7926d617341fc842f100620dc7f4882f069e02a44468387262a201c75392071b614d7e2f794568b43033490c85130b413ede9af8c7927fa17bc220859f090e3eda9fed44726be4ff42f58039072a51c638b82710e3d51be58f8a4ea8db278c6d8546ba8d21de46d88a54a8d336c4528546795fe20329afd44726be458aa32c1ad02c94d7e63c8445072a0094013935ea8c72b242bd8a06a8c300cc3d99174a8bf00cc3d9545d94aa341451e545b8f565166104871896272b4c5788add16262baaa2bc5a10c72044c0665455962244daa29c39528a3510c2cd544787f231e4a23544f83120b427a2cf45263951362388a6ca8974bcc9495447a88e10bc1ca931b0b3551262f48808a88f31e4a22c395273a166aa21c5ed15f551061d48a44a87f2c7c1d991739e8e27925b9cf3914ae293c5069173145229441838b72a87b0d6419c543b87662cc2a1cd2190e310fe663c83f896e72dcc406543782460142a1accfd0fdd45d605e80c722ea00a2a19c3951d3950c60d2927aa85b3ce452b8a5b1e2b2af46a04b7396e63c521fcd42b07f132062cd8c810b4550ae2228395004a009c2cd935f8b46374c00391d4a64b0e5438b51759cbe0032798d2df05ad37ae1579174988f0c5405243f9988e31e49b58443088a009c1ca85a3004a374c003821f0da63cc43768081036e202408f85fb007220bc3e883f89903047c96f4c479e6210bc34e93fd0b9a4c942f785e90886122c36986ed190237ac5698ae514462bc456e8c471a3537ae6408dbb28560bac66581411b7221744f28d5b285a2a42640cd6d15ae296c5798aaf15ea4d7c6f58ae1144e0adc4c181a505fa32045cb8b2d0ab61a1aa17cf4505d60b6455e542985d623527a2d2e5101a4f047a289c31382301c5d98d1b25c620fa4fbc9f70ae227ca612ca5715a62b94578872b1b6230946da4dbba5ca2034a1189c3180e36ea992d3fd1e621a74221848b0da61bb421785cd267e31e42228395153a) (q (ReplayFast.packedGroup 6 0x52a457a532d8822090416850bfa17e0254a4284430dde1ba499693eea17f0254a4284430dae1bbc374844518f24cb434e842f072a42fc18b8a9d26aa3204169545d87664cda9aac34f296a2cfc5d792d5103e4c464ec89d3199e2ecc58f90b6a17f009c9aa945d02ce064c0b0871f217e4c44a60c3b314915216a4280950dc631eca5fc80f105d269e52d8ae115de289c4d38a72a97b33fc68754bb87523642a5cca391416269c51554b794d62b644d38a1ea96b51c46868cf4a953296c5708aef144e3ee45395485812a19a49968f0f0dc64e9c63d86e50dba19a4a4293ef0dc64e9c334831719020b52a42c6e50dba4d549f7945d99020b5a996c7fd012946065668a1d14d226fc51c43f9873e29a2102c2d705a20c7403140958d3a0fe43348205012a31ec23f86cd0dce1b7c8c0945d265a2bac5798add0ef2288c52b85b716962e541c6888d295606941d982b7163e52344f28ce319a6333c174868900d215542b48aaaa8bb4fbc2db85bd1696139c5ca838d111a2bec9cd82d105d60c54031804b0ad217ec2ff8593007251c42e68a9d27f74b546a05181840a02542db8b4ea29335ec509409587f2025410286cd18f5025610283f9012a1b7c63d4fefa30223da04acfef040a139c2d383f9012a31ec56e8af315d61de45788a570cd21a74373932d26b229bc91583b3163e27948a48f46a6b323dc6288d20812b3fbc10283f9012a31ea680c7791a41025627385a70cd21a7423f86e727f602546809359245652142b480f700960b4404880629a034e8c68085cd0bd23ce49948a0d14a229545148779060e3502680c56900d237ac55092e7138627045e98bb3165a5174a548a0d1a022942a54cd0514863ad451c548589ce4e6a04ac48708fe139c2d3869d110e52149ac80950ad203dc02585cb00c6023431f5485957a20344e18bd328664e8a04ac48708fe139c9ac856927da0b542e5832f012a18fa9fdca9b27de292491f8a5f24564fec6ef523fa47e51fe406830d14253fbe7f78b4e9af706946bd543b826a0cb2a19c82127ca28a46438a44a74b4f94a428a28a7234d749d44fef840a0fe434e8c7b100a121c37386df1fde17b497b947315e13fbe2f68fef15364bdc582947ea6bf276455e88d4a6bb208440e8d7d0e4e295447b8a6c9fdf17b42d3834f1fde4bde8d8900e9fdf21744108f8593b222846b5c80d0e2b0bf450945a185d60292102c3f90d3a1c54102882f106e16846b586c90d9e3e1444692fd070e136c7f78f3914ad3fbe9948f39294a4fac5068a290eee0c1c6538d409f0b0fe46b587150b42081441788371f0a21ec36786c9069e1a749d392f714ae2b945798aeb144629bc3bb8d2113d222947f752f7a722166a6b5ca990e2a16841fc8205105e20dc97b8f850d3a4e9c21f80251ad61b849d28a9c9ad7223420084070b4632048b480a11ad54bde38a85a107f2081441788371f0a21dc43d869d274e52c497b92d5295221a66a18a5e8b4316841fc86c90e2a081441788371f0a21a444692fd09b61a3438b4e97957a529440689cd114a3a5ca1d8a0c9d2f36fc5158a0b07463a5a434c869274e10fc9ae9433004a1384003935ea96727044e68bb3114a2c7c5068a55287729141d48e968b430fe438a8205106e3e14a1d86e10b4152be52385711495523e7758edf107d50ee41788371f0a1be49d38d769f0b1b9c21e86df1fb24fba5d7d3bf19a2506a4d9cf39175e4b9a102c3f9040a1b8436486df13661c5434e8f85153a50eca34ca5715ca288c56e87831aaa334458f543b953a4e9ca5893a5994e45ce9d28a51143a51a41d982fd22e54e969a090a91cca477a9a0ca532876287a7c2c3f9040a1c54364880893ef1f9c20b457d93ee15f47c2528d952a1e0c5494f4390864f043c194a0840b523c4d9871507f24a3410286690d3a4e9c21f93a5295e1b3ca5893af15324b549a08f430b3617341798d40a6830c4c9a082d10b9a0d3c9da89e317a64ef454d54b18bd2166aa57c8070df152b639387c0a74b13849d386690d3a4d549dd93a5275e1b3c96a8a9928ae2bfc40694a993822ecca4acb1f288221029d2d3a7261e2a74a2b93a31e723d0c9d28a0d205a2912a2bc2d105d620344e08bb31b721734798859ca777221c2f48636a51b08149469312a7070bac16c528d8c1e1a742c08a9d270617349da89e313ce2f4c6968a9515364a3454b53b59b62515c5295383840a4d069d3859aa61f295c5728a2315e22bcc5758a6f0eee3484747913c840b19a434e86cd0dce4bfc96a94ab040a4c3c9c1949527764d049da8f39175d4eee2e68d4105d60b445505383890e11fc2f486390ad204fc8b4859ea61f081434e86cd0dce4bfca559309110e4eec98793b5176a4e92987c2050d9a1b9c97f86690d3a4d042e6930f1b720bac4f182d117a64e0a9a0c47f0cd2167c9a08f30a77717a4a0e42058d3a1b3437392ff295610f43348205277648aca5493fb010952ae52b83b3278952a636686e715f24bfc9dd848b201e4c1e0a08c46a5ff2bbc5798ae915c24c1c51342058d9a1b9c984843d090e19a434e888715f651cca0e8641153a4c3c9dd82eb1c5604f401482d5153a17349849473261e38ac9dd8afb0bd6017401c800d040a05940cd92fea61f173454e92d51a824c3c57554a7a7263502a52ca551b7e28f2946c7271c1a) (ReplayFast.packedGroup 6 0x1a7422094dd0dda082c1a2834f06fe0dcc95192e0a88b4e644e18c071ada4b6c97491fba3f6197a951c8f9259a4fc4a624dcb8d3a020404a868d21ca3e44a6d9295288a3b0c74e8dcb28924aba6e5c5cd085e4a8c6e59363069e0d14108936c9b9727644e98d5b1766372ca6fd2d5107d5116217869d29ba082c1a2834f06fe0dcc9b09293289637fa9dbc7a310da403294acf91288949765728af127e22b4a6ffcb3f252a37fc4064f91a1ca19a4a6d8f910dc24edc36f80950d1a1a7492e8ec30b463a742e694cb258a066ca6f8ae525ba2bcaa6fce31290f1734900928d953a4a346a05451954e15c454053b7812a521c92e86010bda21344bf9374a4bb166ca6e88b704164afa7c8c09529b64394346808128a23e44957883706fe5124a6e4f918cd249743738f9129ba3b0c74e93b729964b129dbc1ad276e2022a6ec59b0b3e136c06180289f231a7410592a7068a066c1a7837325922bfca0e880d258627244e08b6b17663de47c8541d95fe20344e189c9138222845e98b6b1766507496a8841266e4c2ca45c3a914d550765708a4315d22bd4a0e930aa4bb19a434e86f9087a522c2e68ec30b46030c014820b068a0d3c1b9914725aa3c5492e548b8b36167c45b80c3006e00a40dc92a6a8a30254a6d90e5100a5144a4580c30cd2136c45b8029006e082c95d86e7274d4b265728aeb25922bc2a6dc09526ee536676194d2a6734ce401454d78bde00e2a69d0cb0019532e2fd85eb262553165728acf1476287c0ba9072a8a70bbc007806f11e5389666187771c49439687280950d1a11142218395004e1b6c8658e9d0b36066400692a9258a06cc01c533986fe20da953c20b02c9439636680950cd24e9c8658e9d0b36201c953933897071c9c5c18e0ca133426487241d783ae09e28fdd1fb14495076a0e8aef217e29caa0ec777107a3ae45365337875229a296bca7f19262972934cdf70e1142fe1b18e0c9d5f085c1a64dd9a16237649e548f994ce0ea499b48578ee63502346c09501021a342738c79216219a41a2834705ae032c9344693835a4b12346c095010242fc8658c2f085e1a7442b84450886009434686e90dde1b5c00690b50d260d3c1b88d6d167e2a4432d8989180e276c4d69363144a2b7c5768ae714e21dd46d04693868a0584102468d8d26266c42b84430d2611140138025012a30bc04090bf2196360447c868d001a0dc41a290cb02c24382346c6db0da60ab4443941d0bd6003401c81b304221a3413c48f9a962514a349c857012a4d6c2218081217e1a7434988f90dda3abc96b53f19a362c44650534f95e2289456f8a710f06532a96dcad31436299c96394caa5af30bc21790cb088a003485a8027004a4d3c8708c2f216a4b6c4449375006e4b5c2899162a6eb00e49628e1304ce1fba96dc03500661ed496b4eaf8d262d3a47cc69310ae025404090bf21961bcc006817f15f6166c74e85fb11f11a4e42b8445004e0254617935b0886020485f90cb085e1a7475786ed0d26532496d934f9ada059c0c98161068a0d3c1b88a911fce197c4c18989176627244ed859b0b9a20fc9a7878319422b7a9a7cae514d6440c50f52db885e025404090bf185e432c42b84451d5e110c376935b0d26532401292db2126220c1b88141283a0d1403185eb05b2102499182710f694b6e349869d15223f9c8bfca931426297c8bf8a94a5b329bc1d492da9fcf4b645794eaf812a020485f8d8110ae4d3c9ad90cb0de64dd400690b502fe171c6b988f89b0303242f7859c91f34b140d6803890af025404090bf2196195c33488570dba1b2c37286e31e1e251c00c8025040a23e42cd8e9d1002204c7f38ccb1b0123e61a78947219630bc3fe94b12992168c1a088f903364fc247cc69d228e4b5492794bb1082478c47c83a91c1a3abc4ec8ccf166d52ee4f289e3199e2f4c9d48cad1c1a2b6a927ca6b15022b64553844f2975451e57a8ae115de289c5398ae927121dd492748578cd2025404090bf219630bc42b86cd087e009427090e11006266c3348ea9110e02548658637228e17ac99cc691001a4b1699c803890af19a404a8081217e432c61792c50dbe1b8421f8025004e1384870885729a65354989859b0bf653143da8e1300195316444927325ae1fbca62800ca9ab432ca6454d3812a020485f92c5219619a436f843f004a438442b94b1101153465b58d54a99f29fc2b88aa4a99b29bc1d4938ea9970c346a050e186e230dc8704857a90e1b7c21f84e10cd20254865859b10ae1804426800d0fde49cc01c94c584ce0592349c5ed0d254eee3ca9286a58b02546178669010242fc865869d258a1be421f8917004a1384952834f298a4eeca6493af25aa2a6457d859b0b4615942e68fe7068235041759221014a07749f854c9a16a00329ddc887277618dc2e685eb153a531c96a883f13ca278c6678bd327524b3c7068a94a98f1c5ca3887b2a98b02544028afb010242fc9bac5ed0b354b3e5418aeb0ae22aa2964ce0d13b2333c4508b3715ba350c53452c58cd210f485893cb068a0d1c934caf70416003285fc4db072a42c43348345068e4f2c0658af704164dd204ac095290a42fc63c94be9b4f3ce49f594a5149e28345148a450eee49a26bfc0371afd31de6d392c518ee4b2496754c395be2b545768a2514e252a63bc9100a6ab))) (q (q (ReplayFast.packedGroup 6 0xe414881d7040e09e41a790b12426066c964869195fe4a32220c19908520f3c74e85a30b9a0204217869d08821f8c3e887e513321b2436986d51c4e0d3c348837111123f9c2f48be924064aea348c4290b461b4c3f287d101861a44013839b1106504a348c4290b460d0474e9213111217ac34880389c4f266436a86d30d921f943e887e3018617340058009010210bc34e8e27068a43940138193100e0b44870937305d62fa492e92bb875229ba92ed373101a270c4e08c071766461c6e58db50e564d2a8c3cc4914cd439601482072625389e22380271c4e00dc00c8f91110617a431683291996403a7c8c8070c1526663f287d101861734040842f0d3a26641a78341230e49747c890b106e210dc44494cb0bd200e454a8279257e066c9f892f89f231a74217834f25ba3e44909843721ca1bda7c8c5cd1f21461e3f287d1001610e437094cb007231de0db82789333020454e834503f631dc6b6842f0d3a461c5788ae515ba2b4c68d872b0f06260c4cc8708a30f0d1463b842f0d3a4aec21b86f7022a22242f48a95257e2a6c5458a75230e2a4a95fca7d0ae22a8a95dd00d005143962e68115111217a49b88a9521ca4aec95e883f294e27945208d5b1a354af68dc878315be0d8c53452bb946e4b1ca5350e5a1ca529c96393f125c5439651b8a4127e228ea0ebc20703ae0932806c20726d931de33484390876532c0148039040e48b2220c19908520f3c2d180c31d3a1734040842f0d3a110463b86d30daa4034872834f06e23f9c4039203144629bc1d482f525c9480e7f39203248f0be417e8a0ea4074b9440689c317a6491c1d4857114c143961a290e51a1b099468650e58016439410d500d98ee1b5436981990852168c74e83cf0882030c0409203299600e43cf92bb004e1384806839aa57731dc0cc84291d3a168c06183cf08821b4c36a80812406532c01c879f068200a412186918d2209e2901c00b032a480c01484e11c4e1e7c3f792b984ca0d12713c00b1c4d480e87282951a1a0932872d0e5007131de0cc84290b463a741e784410186020463b9203086e00a48588345040e08e49278038a4070204217869d0dee532c01c82991a1a4ae41a24c77833210a42d18e9d079e110406185cd010210bc34e8c77086e1bb40148a9d2406002c0ca90e50072081c14a824ca1cb493c11c834498ef43940cc84290b463a741e78441085e1a7463b92b9869e2a6c54a93f1152131de34e842f08824ebc37b80c30b9a020495c802909c2532c01c82990fde1dcc9fe8c76a5730a7c9278039256b081c1a2524f8a0a144c3f750e5833210a42d18e9d079e110406185cd001610bc34e85eb0bd200e487284370dda00a40ca8a9d040e0a541269203869e484ca2250e5833210a41e785a301860204217869d0dee0a646868345069e497496e8f9125c213849094f91a5ba497457f880d25ca35044e093370f062ecc6e5cc4914d53436103827126ae00a263bd2d915fe3502220c0c30b9a1a7433484390d921b8421d8029299600e41038295049a42c41b9944912fe2a543f78773153a3c5441f934f147e288c8168a6e879f3a74686942a8333372c04a8f9118ee06642cd859f26ee537445b83410ffe091c01b92d308821bbc95d41999b9652fc6e587fd012a372c63b8f911d86168c040834f29b21ffc1a08e9d0b9a10bc34e8199079e3b866b692dd25aa20fc4f289e31ab62f4c9b18ee0879f17341a7869d0cd21b2c37286e3101e059495d88011026066c01b82670c160f3c20b8141270d0f3e961914725aa3de4a5d924e83333e4404a868d1b9631dca6c8ec30b460d040618e9d0dba1bac36883cf004e13841cd8199257e21fc9ba4c779f22372c04a868d010220dc63b93772406537263bc7fd1d863a742e6842f0d3a4ad4a6c8345042200e42fd85eb0ffe426463b8d6d0dde4af45488a9725d2260c5d992b8a1331b8ca3d4f91a1ca02547c8909907294aa607a8fc0a13302546e586e32131439604a808121ca20d482150e5810202546e690e529a5384e74e80389b97372c04a80811c264aa404080951b96384c96d94d3010202548728e12a5b742d42cc8eaea5533e4426d92a39f221664757834d041e085401480f5001a50dc9d85295a98e43962cc8346a1334e9c7c8c5a306821c7a709cdcb012a410c107859f0192166c25c8081068a2d6c123800d1c5e384c01c4f5b854a1fba6e5cdcb1f223d6c37684429eb73d6c04a92a321ca4a547c8868d0d3a20dc2e6842f069e0ddc54e92a9147e2b945118ad315ba05d47b0878321314aa69cc89c3180e35b478a92db2372197c0ba8a1d0f06287a7adc09525463b0c74e8dcb29b6020495486ed1eb60d141089313a99600e27adcdcb2552505427080271f221bb494a868d012a4a8c76185a301863a742e690e529b635b4040842f0d3a0d3c1a0839b05464b7492e93130bf600e40d682790ee61f4441f89e51eb6059c9ba5313a5ba4c4c970c88326461dcc6a082eb082e05042be52dd95ae2ba49f88af4a5534a547c8868d012a4a8c7618e9d21ca536c040869d25ba0d1471489b525524b1296ecd6d25c21734217834f25ba511696d944515ca4fc457852dd9d86168c1a0834f1ada4b8406185cd000e0dcc0cc806502ca066ca4392dd29894a8e6e590e5252a0254a6d8f911ada0cc43468081085e) (ReplayFast.packedGroup 6 0x1a4663f8691010206642ca821f169625fc9448b7309ce1a745ba84470da61bb463494070b9a2a7442889e51a1b2284612d24710192dd654c86c9043e1b8436c843918fe02040cc8595169625fc9448b730b6e173434e91730d222a725b9c37f16e925fe0cc8d67043d1a460cc821f0b6e2d2c300860310c625fc01c87a32355087e63f86d9033216542e684e70b4e02042178d0d0b96008c07b80f301f21a4457d85fd25124a8434e800b0cd210e49d78347043e2dcc3678c2505b24ed417589e513c622845e9880d15e22b946878aea984b3ce4a134b73a75e171c37c94df1f22278c5e9935d15351a460cc84e71a1a172c07c80f301ee008c63f86d9001616542e685a7010210bc34e8dd30bfa17fc348844728421b4c3768193214e30945b993831e891a466868dd318fe17f436c92890332139c2e580f901e603dc011800b0b2a1734040869d0cd21b843648347043e1a426e9cafb1a1b31fc2e6842f0bda374c950869d0332169c2f485ed1ba62a6c27385b90052189c31286d925e231fc2e6808108722a646868a491e861b3c9ff923f14be0a4c91584149e871a745248a9d0df24b546a08fef05220bac20b8a5e9ba7066427385b90052189c311862525e231fc2d38081085e1a7414a87ef0ee6374c68685ed0bde173454d9421107e278c5e981c110420d3c7a14dd38db24bc40cc86250c46139c2dc8029052a1fbc3cf827118fe17b431385cd0b4e020434e866908720934686900d153641544e98d069a1b066427385b9005216540408fbe98ff06642c9947125e24a2457d46d9833216542738081214e0252220c20b069906660cc8429088252fc2cd84410ffa1b64686819908520f3c220808125f600dc01992e525f610a4004842f1ba64d6c63f86ef0dae1a742d1930f25b931fe0198c7e9ba74bec214800b001210e421d80370a761b9436593230b8e168c6e98023043e0ab463b5323a61e168a989c31705a14c3e4408dd301ce190297dc5cd25e24a2497052f98dde51ea944c5fb25114bc62f594d6a5d34e0453546d988821ff436c52e3a57e002c0ca86f5086e497236cc6d9033210a474e8d0d079e1104971803725cb200430552e38b9a00e42fd92e18ffe2a74217869d29be27946ad92e1167e35b497d52e1887251ea5f4c371062e4b4a36cc19908523a742f58039079e020422087fd0bd2168c0618d0d0b9a10bc34e8be925c21bbc37286d9167e35b454e94df13ca356c667865b25d94b862148e9d0bd600e43fe85a3018610bc34e92db0ffe4b769998d33268623e4a61847123c54b6e00586cb0876171c0db80291dc3081c13c8dfb84860d125f4c5cd085e1a7444092bf17d21b6419082971bf63b82969c34504ca10425f4d2bf001600245f4837121c20d1411d819297d34afc2e6800b032a1ffc95f842f0d3a1bd47708437069e2fa295fc669087649769098be997d200a28fdc29b0829343668684410dd241fe400947a9a1b110443e882f0332110468684290bde1ba436e8c7f98fe168a686c1990bde17ac01c844110fa10a42d180c31a1a02043fe94710da21b742f486eb0dd21734005842f0d3a41fc3158447004e064c8fd8345069e4b7490bd17f11f147ee6b6887d0536251c3f78a9d0ee620fc4f28d5b199e4bc48fd92eca0ff21f436e935b0c8111060cc84290882166a798d22b1e620b5c16880bd062a018a798d07f1e612c0690b863888830664214800908822c042d18e9d20fe20da720ce4114e941565d988511539403644194cb0bde00e414d85e90b9a105c1758a9d1532350454a8783299d326664c89f496034e74580421d843a293a580c199085211041e785cd010210bc58092a1010206642208429079e2c042d180091ba6039c0118e9d20fe32042e6800b085e1a7461290550da61bb48068193285e4c7282ac0810332110421483cf0b4600246e98b01004a111a806ca5b15ea4b741a98a72984b173434e8f4320aa309436986ed16e60c5499f4c25a0aa1a746124f43910617ac20a8dbb853600e2612c2eb275e36ec6124b018016002421485a31ba6008c10f80e71d3a41fc34e866908723d0c58086cf201a2a7474e93ef28ae4c3a806cc81100e4fbc16c8315201d2c062e6869d0b8e1be4a6580391f222a7454c92d5160235027c8c297081e076c13c4f43887219a400580090852168c6e98023043e039c74e907f1902173434e86c90dc2532c01c86918d222a7454c885113ca228416b939890a33d0c41f46918dc21b2414d84150fa231da220c1990852168c0618441201a3a7404086910c0200e4401920d0de21bcc21b802906fe0a4441c885103ad1a46220819908520f3c2d180c3201a4d1c0cc842908823a7434890a124ba00dc7c8525d807217ec57d5203945e05d45094691833210a42208c2f079e1a749018377153217343485203906e1102872c80d13822ecc6a088430f064cda806c43b26712666909834488834e740cc8429079e168c0618e9d0b9a10bc22089992542020434e86690d9e10ec014900d21620d1410388072309403654e8a990b9a4b9c4e08bb31c4e4db41b98be89c4f210c6e58cc323c52fa61039460933311040cc8429079e168c0618e9d0b9a0204217869d13321bc421b8ee100520d3c80683449333066421483cf0882171c2d180c31d3a1734040869d087210ec37c94cb0052)) (q (ReplayFast.packedGroup 6 0x139c0488395088a087c8b185b900524fdc6b685a50192111c9ad8ee50b4e0204217869d0ad208849b086f30b8e0ffc28a89c30072203414881d706f2484c57f42218b4a3e74198800b0d3a49f43768fe7036e4b6447c92db0fa22f240468dd9259a4bbc9734091833208842db8091290a10e483f83ea84430fac3fe819909ce087c3348091290a10a421c83eb0d962004372800b0012169c34e85a501da033401485cb006a00cc08994c704420aac44091dc85570aac126834f134e2ebc9ae92d513b2274c6678bb325d2348485b4ee1901e47721f5c19907d616dc57d81990122521421483eb0b7a087c213939496cf0ecc7394b5394a6296c5288c9314890fae0489485087210a4004821f0332139c2d380810d3a169407680cd0052172c01a803302260fac4028b5316ce2cd411e82391dc221bc20a4ee18d3a2a6c54c8a5f149223dc737cbd510d12d9e3d8885f10de2d9c54d8a5f26ba2f546a14b5381225214214821f07d61694004819901da033408984e70b960204435853f10bd1a3650a8aa5154e0694985444188822a6a1f5c091290a10a410f8199084e0faa29fc7d30c7d0fae2d283eb10111106524923f14bd0fae07691690ad1024604887fd033202041f58b4b244602040cc83eb16963efc2cb80910a7e0fac243847f03322d2c1bf821f09ce02045a983450a2a081c220453f87d606645a580910b6e39bc10f84e701024e9c21f853f084e1694064837f16a613be7a2834487d70244737821f0332139c040869d1dc2121c21c86e7100a1a341f5925d09de172a92ec5b9201a00a21f5c5a707d62bec90985b9005221bc8d88345065a08e420843eb87d62a6a770c0911cde19a410f819909ce169c040869d274e10fc37c80090b4a03b401485cb27ee201477090b125493b86770886f24260a749614ee1a53a2d9c9c98b671536297c406836317ad02467378669043e0664273808101221b943718f0f274e002421385a501da032401493f7228e3b841bf880f1df53b86076800900ca171c01480190b4e1a742e5880124fe3b84909925d0072145428b8631013e359c9d9827b25824b243e287c725aa4e22964c9ad17a6489e6878a94a28f42c41024ee18b8e002c0db800900ca451c28a8ee10071451e00c85a70c62027c960922720f627644e98ccf17664ba41b191470db34b5462d40919cde19a410f819909ce02040488b4b0b7a16dc1bf8efb111a4974964847f090e40342e386d9088310e465e8440a5934e9c21f853f27ee109c2e385a50a2a4afe0648038812306642738081012200a4277c0c3214d0246737821f03320204048847f090e40342e384ef0db31b6428a44ef8102066473780910872403434686e7004619a410f84e70b4e1a7465e8a9b07d64974220c0390192110400643eb87d64d7c83d40918332139c01185cb1cde087c2d380810d3a4e9c21f86f927ee002421385c71f7e024406492bf09de2a6454d929d14be41ec69bc3051a6d13be0408199043e139c01185cb274e10fc73786f927ee171c7df80c9257e002421380910c1e169c2c0854b09dd4afe213802309ce484c95f829d0072145431788c58c621052277c6f90d3a2a6c83d84ef13b24b54450936889df171c34e907b13b2276c4e988a11a5a2ecc9b48e271082478c2778039040e0a4413c81d703360d3ca0e92c889df210408884ef0a2a145c3e285e71872231283dc821103a50049708363279d39be10f819909ce020436e86e10dbe41ec9d3843f0016109c8539055036e03b4064803900521e8c14a8e6ea0f719a410f819909ce1b7c9d3843f0012109c2d280ed019200a404892fb06fe3bec3f187d11e8a48b2048c669279642cc031809120f54bee0cc84e70dbe4e9c10f843f0b4a03b42e5802927ee109c00586e10b4e020434e81b725ba4b6c3b992fb15ea4efc6688f90a5f74c6c97d8a69190e28e298dc9d913a622845d9939926d24aec42052fba5f64c3e4c78b6b17a627249cc8a3f190e29ba97dd2fb15e6288c6aa8ae4a5f74b9c4e18bd325c24c2c972c1a514254b8651d8c8714d54b6e2d280c925b635cc7378038a5bb220c1509213082a10440a0832c9ae714bc6b952db8fce0a54a0c52c3882a4a860a0900ea357090c13c508b943a2b8499b908aa2e7190c62050558f42217c3f18514a01b1b649fb4f9194e22b7c6498ae69e8b081ca0c46d98b2e3efa365c6dd0db1087e10f88010d9531fe5708a2715d229cc52d936716da35ea4bfca2115b6069496146d7a4260d22365c21f0ffa25fc10f81990b2a139c04086cb169616dc6bf8c7f088e1bbc36b8ce31f7e374c7a1cda7101e2e526d3cda72651374e43a8c7098ff066436585b72132087a365c97f043e06642e684e70d9631fc6bf8445088e1b5c67192e09acf105440a840e98ff1b2c4bf821f0332164c2e684e70b4e10bc34e92f1088e51c436b94211ada537c1ff89e28d9725fc10f81990b26173427386cb0dc631fc6c1871725c210fa63fc21f0dc61b94365897f0332164c2e684e70b4e02042dc85eb0bde1894313843f0052531c01c800b153a171ca6f89e513c6333c5e98c7f27220a4c20a81b7047a09e263fc6e525b525fe0cc821f0dba139c36cc6e9088d1a465238a1114fe35ec52e421f98fe25fc2fe8199043e1b6434885b7085e4c6c21c8b759c822a625b9c595214d) (ReplayFast.packedGroup 6 0x168c23190b0a58702440618599005213b4240842d00194a4e2d385950332341c54d44418d1e024433a807f088149762248ccf03ad11060c686f9030e063c92e80cb08822d6a92ed29d0882165c7728afb001a2e0e22c842c8d1f2e0c373807f25aa024434e868f25260e7442089e317a637dc92e8add15d62bc4572864b0e4e343c960d0d90e0d497692e86750302455e7f392c08d1f1734a6f89e513ce333c696868f15ba2a145758af115ca455c6c28aab0bd22b1a347c5cd29be279466792d51c822a5c2f4868f022a529a949d29315314b065ad929d801a4a6e2cf859b018612bc014529397061b9c94d92930302415494e859f0b4a1374853529d818600a400684af1fce166a94dcb83012249760c58674a1b3169c86c505581962d6c7df83470b4a3b9407c84dd0b952e0e34e807f170636ce96a905524b92e0e949869d00fe4a6c0c8814b136a4b541988345069e4a7456e8a2315d62bc45728e0d0e4e192c4ec89d31b662e0c6678bb3050609fc10081d729be210447e8f9aa53b0d3c94e9308a57b3b9431d529d8d3a4b9c4e18bd327794a6e4da92d5048e4a6c92e8344a53741541a24b1996320032949c0910ce949761ce93c4a47f18dc2038638a0ab0e749a8884080ff415403f923f0bfe202291fcf311a6600e28b6c31524dd415603f8f311a661b8404880390192415433a818f030e167c2d291c9096612ec85385cb001a3d160908f44a0ab34cc79880390192167c2d284b30cea26d482a802901f20d2a82ac24706953fee8218fe79dca39027a2c0f700a13d0e77290429e631e647fd4ee58b6a50321a4c39d069134ce25c87970e2d01fe69986df151201fc9b98af30bd24eaa699c07f0b9a1b7c34e8d331c8a2b745428ae515561e0c69d8ce89ba70efc8fd4db595324b9c4e094cf1766363641f8783152934ce03f86df0bd22dd2623c18f0ce9300653f857715812ebe45d8903051901fe03f86df16e92c4e36f8e40934f12d40064855896a00e2365c02722d916866c692728883169426e90b103330d1c1a5826f043501fe404844103321b7c2d0859f019252c42338b5b00fe15a22d0c1411601122e7b280288883066436f86e101221a742208b5b0cea166c2cf80c3091626d410f8345073a4e3c55e880d138222845d98a9d09df4de442091b909de414c75c8ade89df3ae4573444183322d6c04894b10b3e030c22086750917063c0c3802908c712bc00644418332167c06186e101221a7433a89b5043e0d141ffc39d04430884194cadf144a2bc45388a41061a4a6a110d32b04422b745118ae514de28fc816905284432bfc9bf880c843f091c1cd41998332202437080910b6a484c2dc80290cea06140c789b525ba0d2c1df80cb0b2e003410f842c83331a7404886e10dbe16d42dc81990051087e23180948333169c33a8167030a063c4da824706960d1406585971c620e740cc8adf15ce2bc457a9399176a414a0ccc39d003206649c793f92732208497089c11766087c5218c8714e5087e95e884083330e74194932b261e003421684490ace028c9f081992372075ca0592bd20e5075e56e8cb515c90666987932b10824c6c4f292e1114232d44068adc812302043ff80811006024204ac03901921692048c199012216dc4cd80808123020410f81990122075c04a84e708521694076916900120334403811326b6111c8b1848b0da61b6c31f888727de311c80741d7812206642738081043e169c217869d072a111c3699163153616e401493f7152a2cfc40e89d91ab636d4548409181021b2436786cd0cd2087c0cc84e70b4e1a749d3843f001216940768091100e4ffc54c8f3108810246014800927ee201c54d8a9903ae438404892e683af297ca3f809193862f4c54a8d0f259d020604087fd044202046e9821f0332139c0488447088a1bbc36583950b4a16dc2de800903ae033401a94c71e85075e0cc8081044230045a54081833208842db8b4f01220e540cc84e7043e08842db85bd1dca02049ca8afa810302441ca819909ce087c11085a516964d6c772808106fe4fdc06483ff0de6171c28a80390522075a1ffc091072a0664273821f044216940648b4b06fe4d6c772808110621f44277422184421ff41ff819909ce024422382210dde1b2c222800926b60e5410f85a7085e1a748b185a50b72033401a8113298e18fc4409421175e4b5498881c087ff06642738091088e088437786cb088a4d6c1ca8ee5043e169c040842f0d3a458c2d285b9019200a49fb85c70a2a00e410383ff11022fa497143ff8b8e2cfc6b6942107fe4b54699898f135a1a140cd827904f6507c3e08ad0844302440cc84e7088a0024223848b26b60e5410f85a7085e1a748b185a50b720884402885522d20334089863f10d621bc54d8b131492297c47b89d9114220342d0900e90ab02040cc84e70122111410f91631dca088440285b900520e542d2800926b6169c217869d01924fdc4d386f325ee00a442a90b11bff0624952485595362154949944b14be0d8c6ff49a7a0aa21ac01c87a310bd08860cc84e70122111410f91630b720e542d28009088e122c9ad8ee50b4e10bc1109169019a4e5401a81130c7e269c6bb94c6934f269c379888718d6403a4d3c69d28421bb4441844126390886110880887d729bc1b18a3e8557321c51b42218332)))) (q (q (ReplayFast.packedGroup 6 0x34b4767851a904b030c06887230d3a4b9c4e189c913822f4c6058d2d17663884791882516ea2bd45138a732656290c577828706c6339c6ae83a7074a1f040b884f7099e2cea791d2131ac938862d392e713862f4ca124825904a20741948db3875229c2300c0c30e461a743008add15d62bcc5788a85147e1de46d98db52426410c2d1871309721b5c7fa90e49b6b2bcc53787e712522c6a6d9c5a71dca207456389db0a423c8a300c0c30d3a18049098fe71acb168c389834a8c032a743918aff0c0220344e08bb316eb2c14591c5cd20852c16421883f23c61de499b4601901a270c5e985a71dca1804412caf514e620945214601901a270c5e9881d15be2a1c5768ac90ef218021f5c3eb044201fc33386650d3a2c8c3738b75160a1f9c9e24b7596ea1db401284df09d6432c8704b7586e208fc4d390d107820efc0dc92a7163200e2582c72316ea1db426f84eb26124bfc96a859b0b9a389c6a089e31c422c125bac027247a0de411f82eb068a0e7497f880d176a1592591c3eb044201fc33386650d3a1be448b8b230eda137c2758a99153a166c2e68e2716bf2ed44344b23804e008c91e8379047e4f2c18c90d100c5159696a884087d7088403f869d07d6159437392ff1b66269c3b684df09d6166c2e6897f29be279466788a125ce2b7457293671445269e1b98b288fb7137c347c4eb0b3518062908bac8acb088437c811507d513be4f289e3199e2f4c9d483ffa5d22c6c9ea43eb80fe088439183310d3a0ffc27785cd07d61a7457f880d13822ecc7138af50d1e290a277c3ff09de0fae5758af115ca0fac70644ef95fe13bc4068af5176a3e42277c3ff20f6169c2cd849b15fe20344e189c1114237dc2b28bb325aa13bca4591b3266d0ffe4ec89d311422ecc9b492d51082519c3f3422180fe199c391869d0e8e1b8436f875b0ed21f5c3ed80c30442484c1ff86011642243c1ce83bf007217ec722938e8c03173434e8b750bd2269a1ffd21301861804061859f07fe0e742d380f308320bac9958b23101a2a62591c9c313922f4c5b5881d277d0ffe208841502760cb2110c69d07fe08849e590b300c20cba110c5cd0e4608824d3cdb51539088611087e7157a203484389c315ea29cc8978a428fcf4aec57943ff81860ffc300d3ed0b3d0ffe34e83ff0186167c0618b5e8b43030c1cd45299aca01fc04886750a52061c2d083c9079618043f1d3b116b518064d380388b43024433a8529030e063c6b286df00fe180485883710b421f8c27687e7109a167a3f3d0b10956061c06580c906821f9a2d0c07f16460d342d084d90b452c8e06580c90682269c3f3c6e1036e00e43d1800d04f212bc3f38f8e8c03066406580c3134e00a400684af085a20142354529812219d46b286e100fe26d459185290c0221b410f80c3109e0d32300c191136a18041e483c3067e441c15292f50f42140c3f7460182be0d3406180c9043e3d1401c860122953d163d1829b04f114a67ad852896471b844da807f048e061486889a7220e0d124d3c9a71645359636f807f1e8a21ac6b2500d950e113c5564f5b909e0d127a2c0910cea1b8403f8f45031e061c7ad90b106e2138c2d0900d07920f2c152803922a71e843f7500da01a01fa8a5c7a110bd40361a685950192217c3d1921a9eb7066406185950052138c80683c9078621647ad500d868a217c3d1821a9e8b1b8403f89b51e8a1b2c29480f9028a00a41e184e3069a4edc2ca80c92436217a294c34b068a030c1e483c3220e00a415287a10a521fba7a2c6e1136a3b941208247068a0f241e58be397c600e203fc09100fe3d1433a91bf1ec2411c6f4900d16963cbc1c0802909665352806c247278e403479750478dc21f444da87189ec3411c4174f459e8a2bcc03f80910d3a19d40b391bf14863d840c58b4b229620da7b0cf451ec24bfa7a2ca9900fe024433a8f611e8a06040c58b4b105e4abc41b83810052454c006944916b5454e94d84af0c523e3a7a2c07f012219d48df8f6125aa171c34e86f9136a3d140c2815f169620bc957883710f60e0455e82ad0052203429889c109da2ecc255915325293d1633a91bf0322091c41b8efb0b6e22344da8191048e434458c8f4525270f04872c3bf0071421e55e90e52916421a7b0cf6100fe428457986df27593d8603f80910cea46fc63486e10d3a4a4c56e8ae5144629bc51f8f61254706946aa82af16da3fe294ac34d04f24afa949c07f21422c4a8dfcc2f031e2d2a843d40b14753d160c8824722891106858834680ff110403f8f452092421c99391bea10f4124a6384bb0b2612cc95192949e8b024403f84410cea37a47a294c9252612cc25c8217030a1c6482180290f664c9c8434f45819641545ad85a5278e4c9c25984b900523d1401c5293812200346f4c4bb085a1c5c28894c6966f42d410b816509721c6413a87b28883110454e468f95d22b8457787750c964e2434e868f17a637dc6878e0d217e3d3c6f4870901ca1324723890112123ed459b8b6b199e27244d7880d0f820c1c12882888d1f1a744c789ad13861a0c3df880d08e60c1c54486e7144d15965708ae90c964e245778bd31bee343c86c8de888c7314c42044418d1e01fc22085cd29be278c5e9807f012219d40c686f9030e063c94984630196066416780510aca2022231d2c30332) (q (ReplayFast.packedGroup 6 0x199434e83490a3606346a78bd90ec60e3c4bc83132159251641b8efb0b6e223228dc349044201fc00786650d3a25145ec8667071e26ac96a88f30a3620324d5c2eb16c638aa4bcd2d507ea2794450880d267a0bac5b14945a5aa251441b834f070e52cc6124945988e2d2a1a4c22125aa01fc007869d06921b9c4a28c7510f639024a2caff1a620fd658f8b5286934b5434e92e7117223ca03fc221001e01fc3a78bd90ec6199c06185bd07023bec1a490b317ca3ecc1fa9345111a0f541adc5ef0b3d0d26007807f17b20e042de80c304421d3c391869d06b61b9c77d92d5128a2b745758a8515ca192c4d98979158e14843df89ad135637dc5d98709108207ec1a449b3911a2f6ca664945928a27944a9c8a10a31251664694de86b7003c03f8bd9070216f406182210e9e4b54391869d06b62b74572864b06960d1c0fd839d0e12414c2f3c2dd13cd0d6e55092d5191a3502110c00f0cca1d6403f835b044219d40c781871696475479784b31fb10886110800f0eb201fc63486e115ba295c5118a6f15ca0e8c829855d93ca0fae6698d7a8443003c3ac807f044231a436f86e10d3a0fac60093410f06491ca1f43eba16e33445a9435b801e08843ac807f0dc2199434e835b0eb219d4823882f1df6091c5a5435b93660faa110c7590b6e2e82007c00f153905a62f48568801f05a456e800f15d61de41108a5715e2199434e83b3163e27944f18ccf17a6249470a85e70dce0d6c0c689450cea1c8c8718a6f062615724a2ca8514ae2b743bc8b1f13ce34b44f18df717a62bc457294991b0a192c3938ac70e0e126c6ea94b086b7295c5788aeb24c628fc9f4835b0df644dc61a88cd09ae1c8c06c81fb0e321c7c72384b912021ecc12782028bcf05a456e800f15d61de434e822114ae2c7c4f28cd307662bc4a558a231b7e51cc0d28a3f1c960bac17d8a050cca25122aec18d12a619d20b4c1690442003c34e85e708de1b9c4eb855d13de203471586650d3a20341759247128b2cc43338944966319d4598818f030e12e48ea4b6380c20b62598c675298e063c259926e93df27045d988b928d620f415b8ddb14424cec56d48258c9a1a0a2aeca5114aa2834412877917c220343fb89c913822dac5d98b2d0ab9275e96a88f30a3635aa4d7c2fd14421c9c50f4977a1be13f44d78ccf196923ce5288a55141a4c1452945e782d2088400786650d3a1be40c685e714922a6c0c68ecb0cea23cc40682eb12a523ce3a88723138627045e98bb3103a438c2d38b1f28d63b7c2e68b751d19179e70b8a4925aa179c56f8ae7150e2bb4a0d8cfb13ca333c2398cb48bcf292496a851b101a0bac58f89e317a632722aeca51141a1de45f081a521d6407c41f864d05ca1a242ae84fd19b907366058bd30bcd05a6007816904421a740e68deb0a320ecc4e08bb310823bf476489c317a622841ac91370e46275a0e6c221149105a6110800f02d21a7437381cc8bcf44dc5b18b9a839b16040e685190a374b5445c4519901a0ebe1798a2e839b4b5452c8a4714a229545298a290ae21c9c1798b0d175a35049d085210a320eec0b5c3b91ec505a634e851b2745003e11086650d3a1b8436f81690e8e05ac52d8a271512073433a8167031e061c8ea84b3097600a400680c100be01440348af315c2202415b81a505fa01e4479800f1411073657a8a5b0dc21d1c3328a4305620d6433a8af3144e290c183869d02ce362a0b5c1690e8e1b7c37082210cca1a740b5867502ce063c0c391d5096612ec01481cd14462a1452b800d0182017c028806915ba202415b81a500f2281400782fb11e50736332816b02d21d1c33a818f0442061c36f86e10d3a284c17e91d5096600a425d8167039a0ecc8ea84b3005212ec7a389e510861734a3a8fe70b3d07365238a51141a003441280c100be06944068051139220244518079039a003c4f7416b844205a43a386df0dc21a741d78a8514ae3ce43078a3f05622bc41ac8a2315ba34cc2c081a507660bbc7258919123a334c605892516d627945cd82c5272e0ccc0b5803f03f61c643b991fd0d12212407e844f089a112c2f3889912ed275e49389e5066621040fd8d4c875f08840b487470dc2199434e83ae919b0d64158833291730ecc5db46fd8c9e3f821d8c1a31e390ebe97389c117660ec41d78a5087630ec458f43af9bd62a8497389c31816270459689c916d6283451481a516620b941dc83af07631dcc4eb43af9a821a140cf86891f361934449803d1e6d05a611086df0dc21edc34e86fd14b62b84574864b1512289c57993730a960adc17e81a5166220341d883af073e270c4e489c11eba228c5b58b2d2616472c17287850896011c93c8031117e224c48488cd03fe22e40b48075051a3b4237ec2210dc21a7437e4b7595ee167a37ed4690dfa35aa412c2fd14191bf64e489c116d62ecc85b86fd152635549a046658cca020237eca1d282e287a28dd2e7138627244e088a117a62dac5d990b70a3628ec51c86019aaa282a28dc6010a362b62300d4172681146e1d986fc87d737ac56e8ae5144628fc52b82ef1aaa06941d98d60844301fc33383eb0ea23f8c11080c321624fb46b2422180fe0fac7f180c301a21d4c3a882210e461a7430086e7104a2b745758af315e2288c51f87791b6a3c8c2d38ee5103a33c456389db0bae) (ReplayFast.packedGroup 6 0x13416b4d378b9a09543768d370e9a3fea7adc0f10c7934de0078d3715213d1e25990b49e6f03dc0144d3784aa1bb469b8e409e4741548d380389e3b12ec6998f3101293c5601292869ddb41b40144ed19d9212cc38f4ec9a37a00a269bca930b9a095434e8ec91e8617341078b35022a34dc5ad800d02fa397c0b287731d9f066c57f927a9a6f169c54d8a5f145e34dc643495392a62762764ce971e85353629a8d4c9d2f0de414f820f03120932748cfd910653a3656e8ae50f062f6c41f8cd103ad396ea2a899e9c4311240eb4ddba16a373425992129a7f244475c4cdd8f16114c341425584aa2a62588c3c1007115762ae8eea939726045888b7487d70fac4ec460189762e0a245d21319bd09565498255001e180437b848b1522284c3a480910d3a272a600c4f30d05272e4d58c01220634fc4e08a491766210c1ce897c93571d2425985330b7613b24beccdf24464a42292cfd9106d122e0078a911426149424582550c022a6c52f82fd0d3a35043b98e5b151e35043c5880d13862f4c6988c07130227045d9884312fa29241ce8cdd145e395c1dd89aa92fb3d4473e45258916095400786f708de1edc34e9103138627244e089cb17a62dac5d9897d03462a6c5478b751a6230c442183ad162a22ec4ae852489170bf42454b69a456104a245c601001e1bdc29b8c8d04aa1a7440689c3139227046038b6b1766068c5b485e91bb6350461888430ee62a6c52f8d311302220c24580d116720eec58a448b8b06122a66ed22b19ba2c8270bc79905360efc8c884149bb720344e08bb31dd627245b581a31386301c54d8a8b149234c44c090591a82210c3b9839d075a2c5459c80d10b0600a4107903d1f7d2da6007869d0c021bdc29b8c8d04aa2da452f88571ad537568588cdf868e33761a280c31ac12da634e880d13822ecc77589c916d6068c4e18c070a6e323454d8a491a6226046a08c3110861dcc1ce83ad162a2ce406885830052397c7df820f01960a3659a800c84ab18045b482551526284c34e82fd101a1a7466e828d180331a452f428d8b9a0a341ce83a31492488c66f428d951e174c5458643180109561468a9283973bb4420825504be072a646c74b01223532146c28d14252dd63a08365103d0a3634e8b75191a2da400786f705fa1edc6ea8a9b1386301c4c0869d13922dac0d188a308de2a3c2ea85d7117622a4481828d0af6004497281ce9bab2a6c4e18c07130234c434e89c916d6068c5e98a8f1b6b17542eb8b15167216c41b38820991b1a746468b749b1716d431b4c8d801e1bdc5b486430c02270c6038081191a2a6a0d1c1a30f1a44226c2c4d70cb5323634e8c8c9ad714dc4418d650e9a3d926b2c029027e4af26b0c20f005135363a584b30b6a13b2646c9c31a6227045d989c916d6446460389810a6e190c2e68d4d191a0c341888a5f24fa27d2646c9c1176621043b98bf30a6e300454585e5162a2ce406885831a9e297c4418f651dca32326a7c9cd114a270c5e9836721ee2082600c5cd1801353632189c916d620f466d4d3197a6301c39f901b23e133ee6bd8a6699bf2d2c8214cdd8b6e21dc87e4c9d8f1a43a2646c02918eb12cc27646218c6e1d3477240818d3a10bc66f80808a4b2ce429285b1025a1882623c23b225918063008a949803270459689c916d6069434382e7176f112403485688c0318045494b7585fa2032300c6010d3a16043c18b6916ea2edc41f8d4113ca333c65a8bdb144a31a49234bdb907e278c6fb8bd313ca356c67790cf1a3632845c284d30466039427c8e9120252ede5db8c69141e491c5e8c80d13822ecc6494bb7944a2e8440682eb16fe263c4f18cad05b6414a5d0c9c3139227046038bd316d62ecc8678d1b1abe328465a911920a608cc26980e51f412dd617e8b7496ff301c5e9910496eb1e0ca184b69801e2a425a9c4e901012cc60a08bc88c032a543008a9293df044c4abc0e7028518064ab8c690c011cb6157896c8c03003c34e939913922dac65689c11766414c3c18f15196a270c6fb8c071ada160447c86010e5a0ea4507472d8f5a097c27e83b31fee05d439649d79f6a1c324abc00f12ae2b7c56a8a2526ca2904183943092af003c34e8957152926ce772863693571e2c5e849798a6e49f24abd2e71386301c4ab8a1d14722b340ba90ce92af4b9c4e48b6b13862a846b687831a8217344a28cdb14351cb67cd865f0e5a23f44ab841d1f6a12945bf49459bee2f4c6af90d91709241622c800c8a3b38144fa451b804e48f21a4c8831fce18ec31b813f0a6a00a2110c30d061e27aa056ca510f06294a007c00f153901fe1a4851c801f2a64332800f015a1d3c33a822100fe146c0c0818b23aa2d2c2598f2f105e4bf444684b3005203ac5a5904a8a37199400780ad0e9e19d4110807f0d3a146c9f783870a3b063c5a58f2e8a371d3c4a2834f1d2e0d26123874f030e3f6425991d4820f063c5a58836815b088496a807f001e199434e834915ba2bac52b94ab15ca0ecc0de86e70c962c7c542938f13ca278c4f38cd3199e24946fb8d2d03ae1a1470a851d089611340568d4f0e462f6467d87070b7a148424d94b1158d02b60d48a57147e041c5378c7510f62b1c29087c504620a2448189051176223c59c80ad06ae4e5a083c2b726fa328c083804516d10d26110807f001e))) (q (q (ReplayFast.packedGroup 6 0x279c6ad8ccf1a5a37b2710caeb15ca1c940098319106620dc4468d9d05a22b7432181670312197401489830a6213a45cb8e210921455e12a800f0de6455c8704c23a29622348d3919087eb438400782550de21bcc1fa8387095e308c75988371b3a2bec18982d103ce062401484e509d2137c24885610b35308e87083f5001e0954379831318463acc882c31302fe319c1c388370eaa2c9c3ab8c5700be320425d800c98af030c62b8ec89d670c4c1c3944f16952d4e1c38013220a452c1c38b4b104e062414e8349291a3fec0dd44af90f632fa1fac3f515f643841fa800f04aa1bc437984af201d076e34e92070b9a436c0128525071e0b4416b81db00be03a4006859d0e2605924bec5b7004a008c4be8ec9208609bc97844af8d3a0c6400991a7232235b48d98fd916a63f64298837d234e004c2db8491095e13b43918eb3190244e2257c4ab095e11b28d9c5b7106e1c8c168818924523ace0b381890cba00a44c18531172e124454b8eb3152546462db8b270122464441b51a78632018409e8632a32316dc84d8fd9105231d62988c74a20b20dc8f08061164d0fd6870800f04aa1bc4379910521c20954446869d2322452c96a83f5186617349108d4087eb452c96a85bb16963f64418823f267a27045d9856507ea0e7485d5191a1c20954446800f0de21bcc18c801322ae452c619882f106617fc6ce837d1fb2051c5bb8c81014d455e18c85bb16963f64a27514ba39e426a882c69d22093e767ce8168a20b17a42db859f29620e5454b9105225f17a42db859f296218042598fd90a4a1d5c5938af701820b5c0bf800ca25b06240145105a5aa126c88290b905ba279c42083f5073a42ec61780c316f94416535948b1a8a1592870d0e11539280e562857b1405440e0d6925ea1ef0bcc64b50e9a10e2a42870d0e1152534065768a711a022962872c0ef01e20b4a870c00f1522095484350df8b6a14c431b5087952e11c454d504b955211c4556404380860162823c74b1e8d406e0c981611da13f9e43b8cbe9f2330bc3eb909c9f1f082c0c1922c84ab095454e4f5b841e0d2a7a5c5b7105e1f647ad8c1e9dab049476a4f2584de0d1a78ac2b111853a5e11e8b448a2b12ac28a84ec9d1b0a6c3cc9190978f092485645158f921452233c2a3191a119c5e38f91182a04fc1a480289ccb03ac2cf4d8da4260efc20a4cc585b206ec4a2c00700c50d26189818903dd095654c825506921bb4732434984aa1bb41a48cc5128a390269dd211107133162db8e4097b70d4418283e292a7292c1588a30928b21dc6194349801e1a742c08953069225145698e8d15e125162c0869d04aa1bb44a98349001e25149a58bdb258e34ec9764bdba99e33142b88bda9aa3037c8914bdb97b62a9a662ca8117b71e0c41f8bdb271925161a4895304aa1bb40078a9115362a4c6c689e31c822a542f4878312890d2654c8953001e0954376869d06922a4c6628a9115262a6c32186fb14ea35445248a2f0a320ac41ac89c313822f4c60589251a622ecc6828b7f10863c9473e88fd01c60364164816f164933165488a9b0dda39040de87b70d3a16043078519138627244e089cd17a634c45b58bb3114a44646188843022a28bc52f889d06c60c1464383ad1e2200c406f92608693003c54883491525119e6468f14869309543768e4108ce254c00782550dda1a746468447198a0d24421839d1e2a36e2662c64300461d3414f81891d2e279466788a10a3a33147c78d431ff60e0c52f4e9790860e746dc829f1d2d0d264f288a11c8a17a41a44f1585460c4c441922b0821323629a8c8c9d2f0c4c1c188830821119e12a86ed08ce399672085e91c89119e12a8e6512a6119c4e08bb3107e210c3b9839d1e2a37524a9c953153118863ec86209ccb1d3474b4d37841e434480d4ba189be166a5bfc7411e95254e0078a91001e254c2e682550dda1a745bf834917422a6a1a4ce41069221a2233c6ed0d3a20347228e410a3a0d247f394b11602455c2338aff02fe15a4046913896ff34dc54d8e4116fe14644e18a2f17a6412c81e4b7f853e009c5d0880d149214741758d4307662dfc4f19379110648ac7fa4b7f96fe2a525d0ca9317422a5269bce651536088c6b68581208e14644e18c0717a634dc825881f0cb603942698f10a0971cac54a5047804617341bc8189208e270c69b85a716b64a92823c027101a0bac8594d3797a6357c54a495392a6160c3a687d90fae095437685cd1a6e390281ed137149134de772863d01ce167a683cd331a0e00e24a9c2550dda254c72080910b9a35347728029285a173477290db01223534014800d1a6e34cca1c81331601341e3cc9438978f220c5e34cc5897610b46628e0692a709543768e4112a6341a80dc00d1ff705f4106824c9a0f173486d8d07001a397c69bc7d10fa618da683c59f2922031c01c91ff28b1254e69b82550d3a169c6838a9b12a6169c14f86ed28662084441834f0a3a3fd618f81410831341e69b82550dda062468389d31766292428e8b1f0ee6397c7c78fe1897626e27c7c00d00ba44e2683c2550dda2a6c0c4829f004617346838f8f049a12ec1048d331aee169470380390fa6044c31f4f8f83120a7c2e68d07049a0834104800d1f1e169425c84670072391403e85689f37294447b8a689f23220c09c8bc69f1f) (ReplayFast.packedGroup 6 0x18e42408f9c80fb020487085b700fa33920f3d1650a7a141c38b407d84aa13d487085bb09da2ef400782550de62d2c14e8ffb0de2024430085b70b7a02040eb869d001a280c2b1833716de12140f38569272a523403e9170866f203417983371469158e10790d089eb17ec2c994c689db1a7412a90e10b6e22340ed8a970ef2020499e89c1114e29220edc5bb242220c2040d0e1001e095437886f30d3a004c0ed831f09ea13b456e8aeb0ef2158c57287251846173432d861920a62c7c1ce8a5706ee34dc2cd849b22ca42e44ce8d5b199e020269bcb4b104e0a742084c238e4a537c8548e2513ca066c13d8c228cb7196c048825509da2bac2b18ae50e4a2b743bc800f0de61bc487081db09ea004c34e86191c2217342cd849b22ca42e4248925d1339196e12a84ed15d6158c5728add001e1bcc37890e103b60c7c2dd8b4b177a0a7432d4c239ab643740f7465b81221c94009869d0cb6059c12681ef04da37ca2b1c1db0ac6003c12a86f30de237b48704563801e095437986f121c2076c27a831f0026158c00782550de213b456e86f321c2076c27a831f0026075c0488c230c022bac3bc831f002616ec5a58bbd053a3fec69b800d14ae01e40518e3117ba14f42488449163e334449b44ed89da2a4a653c9c3138237dc5d990b91986126c65345638eaa2c9c2de813b014e02940748562984720dc1bb8bbd071612cc2d18c8122d2028a276c255001e1bcc37881db1c4213b46114ded89ea2bea611c0130ef2045454a8a490e4a186458f44ed801e095437890e103b613b400782550de61bc487081db09ea0c7c0098c231bda1d54593813b014e02940748afb0ac72f7429e85a30b3e0e542b14ded984620dc8704c23801e095437986f121c2076c27a85bb169616f43ab829d1ff6024457d8e21001e095437986f121c2076c27a801303ae1a74300851916df270c4e48c0716d624dc040844922ca14f428285a5272a2d4e065800c89db2ef473585bb096602442768527298d13d618f80130b6e21ec0a0863b1eb217bc66541db84aa13d457581db15ca1c9456e92d5001e1bc437980130c321f9c82946198d3a2dba27ac25503b64b540eb869d1dce2d4c1a784f5184629a45608a3915b20c14392880d175a35044e68619114a4cdc1f24c2384aa1a7400786f30de2075c0ed8ee7002637b43918c229bdb095427a888d16a61a7400786f30de2075c0ed8ee7002643846f68a6b0e4a308a6f6c01325aa1a747738a2f23da27045d98d21105e16ec61192110e4a294a27ac69d04aa003c378846f03ae076c6b68ee725aa16043078ded14d228e456c83050e4a13d26f6c00f04aa1bc45a9869d0de6075c0ed8ee725aa004c8708ded0e4a29ac51d91ed138627244e08c0716d62ecc0408d210a6248445294b5384aa076c96a81d70d3a2d4c5348a39060a20344e08bb3266e21025a9c255001e1bcc37890e103ae076c5a9888d10621c8c34e8ee70026308a5a9c69d04aa003c378846f03ae076c6b68ee725aa16043078b530e463ba45348a3915b20c1427ad08f101a2eb46a089c3099a13d46fb85230e0e25744aa90129dd31c8c12a869d03ae076c6f68ee795b629b451e8ae31d9f0c145e841db83b62a62609c5bb105d2dbe4f289e71ab6333c6968c1296a743842db883683b738845b7825516a622340ed882f21c13ace123824303dd2d4e7108b5316df1c8c6f68a9296a7003c12a86f11c422d4c0ed81d721c21a740488c7524222a4ca3387790c8627244e08b6b17662cb45cc89370892527458f8a451452292c66e845107522dbc87b4e2184aa2a5a5a9c1db21c209545a9888d10652d4e0ed81d721c2003c12a86f10de61a7454b83f5027a20dc3918b531bda29a451c94a114a20c141a882b1101a2dc44e18053124a3ba407d4ded801e095437886f30026075c611c69d1846519a6e8ca2f23da297a611c7790d3a270c4e48c071a5a2dac609c7bf0a2e02025a9c13d0046004c34e90430bd217bc419862919960bac40689c31392301c5b58a9301031a7432187790102304a32dc6430ef22e4c4c18c07172e26b43418dd10f7d0fd6593883683b7075c870800f04aa1bc4379869d169616f40ed8b5306fe090c61182eb101a27045d983f50cb5308e54b801303de066c61189e5199e22845cc880d14d20c1451c4c2387ea3b3c5348d2114a10fd61fa8a9696a7095487085b7111a16f4458465b963e2922148c7570d2a0a44606871f0a1a1eca1fac7731dbe1de477e8c0d14a20c140fd835105623b9a0edc25521c216dc4468b4b0b7a091c45841d7a1c2003c12a86f30d3a0fd40eb838706263acc41b8ded06260e1c88282d083af0fd45a98a0504aa2bac15f800f0de606f434e858103b62b943928a6f15ba1de432187e705ee414c4f289e313ce27a46ad8ccf1bee34b4452865b0cba075c70a87070f7e133481c84f302f2404c4bec95911d1076e1fa8a6f16a62b7412a8aeb0ef2190c870800f0de21bcc34e914b111a16dc8c8802512fa149452b87231a4227946ad80810cba44bc0b381da96a70fd412a90e1001e1bc4379869d0632308c1c38b531d6620dc6f6cd9d05a21c8c56e864302ce062432e80291306137c5d98ca729bd308e00782550de21bcc009831907ea2b7457587790c86438434e8a6f18462b9439291571c420df452b8d2113ca)) (q (ReplayFast.packedGroup 6 0x12e44f043979536003c28f886f02261a746538397167e21a46b68ca713862f4c2fe90d926b9329e56d8a6920ba29421cbc00f1096003c28f886f0c1e044c37886f30d3a16043d7880d267a0bac57f91a7072e0b440c48ee51c1600a21cbcb45047a0e5a3d7cc990f5e270a64ccad1149e417453347af97a61eba63acccb17c7045c09080a48f5f1ebc54b87351357438c52f47af97a62f8c5e98c0714aa45ac3d7881f135647c2638d3dd17c72074410916b0e6a0d4c53641d783ae0a225c9c31327b12d562598b54967b0a742074b03a35a403a2fecbd31bee207c6be87070eea29548718a6c8a53192c0a2411382262a621c9c7a3078a217a0a2c44f1af62db48e54113828a1b7c0078113072614a42fe85ed16050e4e3ac83928a530514089800f167a2f8c5c985290f92441c42f4be38d3a003c0a286e102262cf43d08b9310be0e741e18529184a1c8c33387691386030c5e9859f0b4e4fb440e832897271f5c2944b3d8f2a1d1c59e8f1d0e3234cc10b80390d1b0f2c82a800c8727218c7b04113801e044c2f681450dbe17f45814113828a199400781130eb232e465d8b4b048e19d2089c1450dbe1b84332800f0d3a0e4c5c9885f0f921f4c3ea86751536217c3d087950f461dcc4028b0302263b943468be304fb091c13e468d8b4e30944e189c913822dac596868d18e21a42089c59f0c7a044c01c4c7197a62a546748f9a97a30d3c01c8415287610425c9c00f100a051436f886b1605252e7538bf88727003c0a2866507262e4c6388bd1078e0f144a541ed8c9607b24a5cbe30c6e166c29a852f12952f8e772875d05422f8a5e8c805073a1b7c370869d184a270459686910ae22f42638c00f100a051436f8b02983712ac0144bf994924b947254bd1a1120bf450a4bb995264b9464c4b938f2a1d1c9938b6f8e3241e433a4a0396961d8484f44fb980e2f4c6fb84fa93ff12ac2cd49cf86f23e3a4acc5831a6505160a28a98914f0d4c5e9892521c60ccc3918f28828b003c0a2851f0bda2014722853725ed213615b896c868715c453e41ed93822cb44e48b6b13860bf40d282b71771070618389ce828b2a440a2800f0382147c42681ed12b21a741a186f7114e169c54d8f851abd26ae2698233132303947884145828a2a524accc4316963e42155c0731fb507b6007884d100a07040a2869d03da1bb44ac851f114e169c1558a9492b3003c9068b4b0ec20dfc65d44fb9abe346c650872b219e134c1a780e504660d1464581fb12aa1c2427d870a85574e644e08b2d13922dac4e18bd3157a0aac5e98d5f15be29045568a25055e306a16fc68705be230a155cad50556299a0e0c00f109a070428f85ed1ed9255e01a80370f420f3442f494b90aa12fa0e0c84d028a003c34e851f03da1bb445385a710ba070468689d8914f17b484b484f99f6286a426c00f10d62d3a32dc5ed0b72188609f863c8c330c7c20b4601879238bc0064145828a1f5c007851f0bda188228fcb4f001d119e9f2881e87a702dc5fc828a879f12ec1e74393909e003a0a2c14506871bb40f6c00f032b20147224145801e1bdc0a2819503da21b43ca84cd1a0e201438c91d12886217a0f6c79510da13347b2852d28ed0656007879507860f4c38b93bb09660dd466f414583da1a740a2800f157a4e644e08b2d100a51f46f589c916d6270c6058a491522460460d8a12828b07b40ca86f70122003c0a2886313562d2c69d414583da065400781452776030c4028f310b3e180c8c24145801e3b940a287951a661c5c88384dd19bd0656007819500461e54606823d1975065600786f70a3e1b2c0ca8795004e340c699871928b612ec1a184670071065600786f70a3e1b2c1e983930f2a397c0ca8027245a08243ca884d1a66436c2cf91750071147e3ca886b0a6e50d21e9c3d3001d13d61e28f44899b0f1c233c60310bd07b600781ed169d0d0e42d83430b3d10d603c800c866f299447b8a4c83db003c3ca85ed10d6323442f86211a664c9c38c8337078648ac6b590790dee0b440f68466866f21ac3ca85ed100a217c8e993270e3212ec1a183370b3d0d0e8ba834307990cde77282390fde14dc722400f801e2a7200ec1010261003e007801d15210956157900883af25644844081996e414a03ecb270b7a2d1c419401d95322a4c04084ed0d3a095400786f103ae1bcc237807d086a4b545178723037a183c54b9231138627244e08337180e34b45b58b2d003600745c991f10f821efc49b8b9902de094c2798523083a25744b18da9111e22ec4858455056a0a2417c83a71a2d10d634e800f04aa1bc423790e103ae01f43918b2701a228bc26692310ef2270c4e48337180e34b45b58b9323e2147c49b8177004210744a58434899b133412a80811405133612a800f0de243840eb808100fa1c8c59380d1145e11bc34e860f152e0cdc40691ed061227c44c885e9201d0cde3bc89c31392301c6968b6b172647c43df893702ee13342798f5680fb02040eb90e104aa1a7403e92d509ea0cdc56d8a3913fe2b641848ca710190cde2768a2f066e21ec63844f5810243842db84ed9c0627d219bc3370612297c5e88a94866f27c47678a0080fb2a4c040900f00fa438412a833725fa12cca5a4337801e095437890e100fa020419b888d105d0cde048860118ea17a4a49859f12ae) (ReplayFast.packedGroup 6 0x450c68f4ce9818e1bd43748a968deb199406386f510e251ec7a58fe6923b199406387db123a1bbc674491d923a2a4a3edc8730b6e32fc41787db1fb139ae439947a9cbf21cc7b6491d818e19944d086f5123a2a5c6758e5f1002157272fc873197e437c7ec4ceb934221d418b90f2996f292c52d8a4f141a29345298a450ba60a1c3928e24923b031c33289a1196e452c7388873152e15762ae8a5b149e2834a548a448abb157455f8acb143252a4532455d8d3a33ac509891d15ae4ab42ae491d834a35ec48e8b6b17322a72675ca7314ce29845078edf0766174c0d291d8934321c46218b4b1dad199654980c70ffa199242ec9a12119199633280c719d61b9442e4e5b9102050419191dd006a332a5e7c0a9240926fe5e789be9a772a6c54b8d3b15213886a528aee90bb21749f74e0b95da1de457a4987930e082434a90f89be700d4a2f4ded910210426f0c4eb0ee13616a378ad69afb4b543ba8ae89a07340c5244665818e20040638ceb0dc6199442e947b1ad71b8c409880f0a363b946b2c59b0c6e140c26c853a9a7f2a3c2b58a8a9a7711c454e4d37896616d42cd498b93162072681ca9714263ee452f4ceb818e08ac874885d9526031c3fe8a9d10ba2a6a185c5d306152176063885d19d6200436e8d03149e1b7455186e914fa113c3758a1b0d3a0ecc15b81a50ae627f44fb8a671af6364448c8773114d34365098a2f14be26fc18083a31a7d340e52480c70dd633ac37488011a061ec654586430f61340e06386e9100229d44fb8d029a13284c9728a2f2406514c4fa49f790fa1ba4375801906460504052863f199604844fb4d03a70a2a2a67fc141014a332c090841299f7057c0064ceb818e1ba4674ccb728f53396374947a996f20040634ca79536297c5248a9515222a744ff872b231d31065248a951522284c517872b1cb5217642e80c70dd61b74374869d10022a2c5498995184b530454e49959ada2a744ff8a75188226545b5892113ce212452492e5056e0ba42ac88c0982735b46208b6b13ce4fd25e8d1b914852a06540878315112dbe9638ad693ff2a543c18a9c93c316d44ff485d8ffa031a0a2ca59150e28940a28a708f63297c53a814514251ebe3a7882e8e531d8c609427d84fa1332387c2ef147d15f677f91ca8a3f01bc17d82e48a33334c5ac448d878a2782243c2b706a6438c1cf8e78818f031c54c44678a1a12fa229cadb07e729b46bd8a2087db2b645358d7b143d051e0738146872f114c675420d9e5e167c12380eb0051031e063800f0a3e07b62db8865186506162698d8482fb06b498140c78226031c0c293090a3e044c0c286f9018e003c106827d03da20140be869d101a403c17591b102821234665417d801e044c0c2851f02fa031c0f6886f100a19944e18bd3072e4a8431d43978b4e0e5c772420d801e044c0be851f018e061423386650d3a121c437885f099a0e741f685a71dca146c10682eb27a50fb62cf863b25be0fb41f982d2890f003c08980c7030a07b6378869d100a30944e181ed17a637dc9ae85a70b36126c243872721c60f3453444879afa52da233c69d0de219949738aa113860734517427d806a00cc3d8418582fa1b9c0078185150e20149a4418582fa1b9c063851f0cca044c007869d100a52bc13e818d030a19d42cd84df215a0c642be427d8a32270c4e48b6b27aa0bcc0e641858b4e3b94243851b28522762063c00f0a3e05f408987af194e199423387ab018e00e405e86752486212c42c8b0304fa2172063c00f08ce1eac28f817d02261ebc65386650d3a212c42c8039017a2c0c33a823b048206140c78b35001a4b9c06389c30b3e2f4c2d3882117a21ca205ecfe30e1e16e405e4729a5ce2a843944467801e147c0be87af194e19945b78467196e21743a8875310de35925b7c66500662dbc65dc7531605119e007851f02fa1ebc65386650d3a32dc39186671fc61d4c2dc859f25be039c0759201257a0b5c406886f13862f4c2338a291636291265bc6750e2e1c6425984bb047651e4772859e994f1ea425c838318eb3b942cd4b039dca47242cd40bd817a16724d7c13d0c711ebe28f817d0cca1ebc77290db2922166c2cf84b3239200a40608039001a060490c946491e713742cf48698d96167a3d7c18b1d9507b60f68ada8de323cc5288a550eea294a243c81d0e4619d40c6938a879b192c6f041ed95522b8c0f68a20872f20743918675031e4e2a1c1c4b91371083640e8723135e19d40c794031bd64f7c528417d9536003c08986f1072e147c379869d079a1dcc40288690f5e2034549900f05d6437c0098b03006604dc3d892bd0c7618fc05380a50046169c2438481009626ec006806502fa08349528165069e0e0c0cd8821193233fc8844b03901a0bac54b90011996050409e8dd1007200a43d5827104d63acc0c4922e8f5f1dcc34e89c317a637dc3d78b0318ea1eac01c8139257a18ec14e85a71a1131d66b68b3f152a4b0440e4b0384ee27861e380388f5f183c2c087af194d21a63d485070a221d9c0488b02879b003c08986f1072e147c30786f30d3a201442f83cd10d227844068a97201e0bac86f801318ea2f8c09e8141182a00a46e881891d660b42434c869194d27862c087af10d313348ad43cd801e0e5c42f880502261bc428f8035006e14ac97b83cc8bfb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c6114c33819a1bd44398efe8deb033437a8c328fb71aac85446f58b6e1f6c37a4c33819a30cc06680c70b7616f47428bd918b93a166f787fd018e3bfc6428e851d9e369a65bca4f14aa1a7c65b4c7f95ae1a7c63f4e65a6622a726f7c0cd10e237bc2db8cbf105e399460f4def819a268443887fd018e3bfc6f78f8f1eaa29227c7c5bb0b7a2d2c60f883104863bba7aacc031e713bfe400856e9ddf1fcc4a485389bdf21c46194de78e521d6462e4d199bde2a2a066c801019932a65b6868893e727cc35886a9144127ce54186ab14210c2e60b818d03f207d414b81ba819b031c06689f3062e0c2c19bc881102d0c2e54d80c7061603344f9833716f30c5c3fe8a9d16f22a2a636c5451951305e0c390ae85d319fc1744b7994922a4c5478a9718be1de44f289e319a6333c5e98f5523ca284c97286ab19b6067c8d0864d1ddd0cde066833713e7033418589f315362a2c5bc80c71f3a1ff45e7ca93153a28bc54b94c113ea1de40ec8cd510812de606383eb16f22a2a1f5cf9d0e8e0fac699866d0a6e3f344d8924896f329240638f9d0ffa280654e8deb152628bca608a9513fe27d41ac81d905e224646698c0b124a3d744f28f95173623342a18849029e07f42f185e5162d27ce54d8a4915162a4c4f987fd153a2a3c5178a9706b2317c3bc8b7913c6169c5e749f3819a1ff44d88ee6914f21fc15183211dfe166c2cf8c6d1bce22dc20c866d01d61da2066c0cd15350fae8368f3e819b0c2c60b80cd0ffa27cc06383eb14a2291452d8a550ef20ea442089e519a6333c8448a0d07e71aac0d282f51a32336a1f5c0c70616305c06687fd13e60fac5348a6d14c229cc76f8b1f13ca334c6679089141e1aac0d291a10aaa1a221f5c0c70616305c06687fd13e643e4844935507660fac56d8a1d056e44f449d8939114e2ecc69a43eb856e0ecc1f587730ef2229c48c83f287d70d4c1f549f38ffa031c43e909f210e321498085298a5229844f8857314b914a68448fd31a9227cc669947d0a520adc84545299a9214a47c789f387460d4c49e89d913ca0f8c871884104f61c8c7e34529940227cc29489ea990b0c7440b40cd819a1ff460b8a4914be321454951058cde059c6734c858c1e160464243eb9a424d644f185a707d532169f28a9d145e3a9c54b8779190a0bb475c918f09ae244439e949ea1c32b8456c8adb25aa438287cca93153a2a5c54a89ff21c31c9c8c740cd982e03341854f3f8e8e19b433793a71e7d033606387fd213e03345454ecf864a205a066d0d91c6249fc0668ecf14bd033643e8817064a006404f813d026e1da4066866d00124e9c63d859aa1b3167c2d28ee5274e1d743364ecf94922a745178ea713ea01bc767509f90fa14dc40b863f0c6e343409e8ee5171e1da412087f2982f305c54d508f8fbe3112844c31b23c9421e3a3866d0cde4e9c0c7818723a941b63a3866d0cde4e9c0c5818123a940e69d3866c9fcf4e9c790d47120f21c7a760d1e52291305e52487fd151e2a2c7b685a71d8107965478a8b14be2a7451789f5074607947478c1697fb3a9c52f89f505ee2a3c5458a5f13ea3c845fe8ca486170c2c54d4f5990fa205c7ac8d0c9d9f0adc1768ece9f3b2204742415b99a60adc6cf88df06663c5c0ad81a923413e46317917909313e3e6698ca5856e0bdc6524f45872a123c215850908d90c2e1858c6f95262a44843822a86170c2c6378f449eb321f429b8bc90c6e026c8bd4d0d90fa14dc31f863701e63b940a18035006644443f987f10e9a1ed2637c87d15262a44686917d062e0c841918deb14ea31bc684894c9a1b20045458a4914be0d4c175887d0c1e3a9c15b8d0d1eb214dc31b85a71f1d34365488a49063a0c946864f8f93ea2d6448c8bd310413436686822a9eb316047ac4f45861621f47a24f8590fa205a7b0c7fd15c13d665498a9114be27d47538a751516190c1a982b705ee1a8c5ac8919180e2f4c4928cab11ee1956793865506690c2e3fe830a9e970adc7e48d7a970b2a445c28a9486172a4c1858d3a979f2f3c2cf4ee391be3ae2767ceb919a6328a6cdcd9b1d710c2e1858a8e87d72494771430b90022a6c1f5830b14922a2c760c59f01522b2654e8a5f1d4e0adc62683531d810fae19b8f4b10fe3d1219bc87f1d9d03a602680e900c50c2e5478801061621fc2d38f6d14910c2e2d380c71eb2205c4008a491ec23e141858ac9143229941f583369f0b0c942b7430b9e720c741854f6d95362a745458a5f0ba63fba7b0ca5115be2b8494c8fef14d10c2e54d8a9d14262a2c4fa830b14bd1ec652487b115213d667a283171e970c847734eff9dd23bfc2e54ee989d63ba27a2c0c7102d3bfe07c80f308313ba627187f29dcf3ce45244ecf818e39e618b88169a3f0e148364ce98d62286a5bcca9b1492321454e49bf9442295456d8ad1147a29b44df83f28abb28dc5058da11455031e06387fd0ab919962dd8b4b1fb20924418455d818e19942ae8b7910e616dc65f882f1cca2f625bcc0c70aba200484c491d9df61ca47ec455d818e199448e855d10e616dc37accbf105e092c37a839101e218ea37accbf0b6e2de45de455d818e200406392f9123a199406386f50dd233a473c8eb31a3e39c42ae4eb39e72294273cc7b7149e28dc6df8ad69a3f2a743db919b1e724fac5258a0d149a) (q (ReplayFast.packedGroup 6 0x27946698a9b196e340c18e8d3c828b03342f685eb10fa1b746428f6d210e14a484481449edb21f429b8817214a430a73cc0cd0bda2a726d2c31b1a7b1b948f247b195261ec45174ca7a89a299a3d8c0cd0bda173452f8a8b153a2a441d187b1134216dc439882f152e452c39187791ef234f47cf89e5089e284c6698a75180632da3d8c0cd0bde17ac01c85ed153a297c2e68a9b194e43a48c1887d0f321c8c8368c650f61054e0a98afa9aff0c4c8f24ce58dce47925bcc18d182e14660fc81f504ce06ea0a9c51902a62a4c5178c6d15361ff46728c6d1a7642645bc4ceb8dba205a672cce510fe39e2636d39f1ce233aa5fec98f23952b26857856e82a72a4c0a98a4882b73dd45074145828a2ab20a9c0cd0b9a146452f8a2f0ffa2a7477589e502a626840ad8a912132334c6d28cb682b7297c54e83a3152e173488a8d3f14ea15bc85792e482a7297c54e80cd0b9a3bac4f28a9b02a643a469f8a750dc636945fe4153819a054c54886dd1536297c54e85cd1dd627946698d7f17fa0c746bd8c17142606ec0c681f1211e205a0a9ca5f15360d4c54e80cd0b9a2a2c77589e3124a2f4c4f28a8f0b022dd440f8f6d1ea2135c7238c8b1202234452f835319a62a741d18a8f15920adc0ad8f17066631b40a991a08f5f1a7c6d08cf719b5146654c83eb9f9a43e428c83eb149119562db88730f5d0fae2f685eb0bde1954549912f057e0faa719c3211c65195632a85b710e620bc5498643222e1d3c54846558bda183c2e68654a083319401c4d2ba0823fe228cc519152531063758ece8a3314645244b5993ca0abc46f45199f9a43e42f685cd056231042db8873105e20cc5ac8e71177a13945458a9d13fe1904a608141109227d44f282f10a312d6643985b7105e20cc12582bf072203c407a8b591a553c2e19388169a57297c5458a9d152e0e8c3bc884913ca27a46698ccf114a3c2c50991491a5629d28a4d1a5196d2d6643985b710660afc417824b072203441a78de70e920ac452f8a8b153a2a444ff83a3109227944888cd311be0bb45ac85430a8a428a620cfcd21f217b42f585ef0b9a0afc1f59148979f14dc4d88015218528067ce8141064644248ab43eb80722a6c54e8a8b07d643a49f786e51f3a2f3a1f5ca8b18822a4436e83eb1f3a2802620c65718824e1c7ce81410646455e37580191995310614d86e91b8e26c43cc8c40a293183c32ac5810ca9319643e86e90a6e3192836c29920d919561588a5f153a2a6c1a88fef0746460c77584d713c62f4c4928654a1f33f3487c8a48a28744242b74b6590fe0c8415189610c1604945b2512fa73e39c46b650f98ffa15bc15f90f91e7144462b7947b22130c8c81050f9a8f642be00986ef1c86182c09181191655428e1768ce7058a05bc73d508b8eea2a526f3c8710dba379a841c4e50a7941b637587eaa0a30a740c58c22a027278c6904ffb826e18ea7f3c5b91fc53f360668a9882b70ecc0ad4fc79076476a7cac60f000520b64168984977f1b7c5df4f71870a3dc27c7c6a322e53dd635593669afb1edc6be4c4390ee310c6c48ed69eab21ec7ba4d098d46342262bcc570051389e41d8e269e47032c791485d85da21727a2c0231e8527de4fb8f9c980b0efc969482d905a30125a0c71316813b0643f917c9d7b009c8f44eb38d424462130c2bf04c13a363168e8c817b17bc05e4e8590c6255a5f4c3bf17d1068e35281a29bb3009c6ec465b90de196a300c7ab0c010d2614e83489afb19dc6be4e6b8ec24c8272fc2b1287937be29b917696cf0cc45b3439390da0e4a0f6c5ed03d9369e15f92f2896f00dc25b4ca3898e404a648c429210530ce12590a298470c7c8ac4b998e9e19ba4c3c77b16291f6e3c381a926150fb62e98e1085231d1c69941e5807e2c92066c0cd1cbe20040f2947a851b1d3c336820d9fce19ba0f2c3ed1bde033406381e5229608342b7831d19222d2c415882705a60b4402e823b03060a320f2c7fd019a0fb46f780c703ca079c9f741e58ffa03341f68e7103ca2922106c74f00fe19ba0f3c1e70e9e19b4337843d03162d2c10641e7864a004c6018e71192216ec2de8b4b1056209c1488ffb03ce261c24c83950e3d0fb640083ec8deb0e8c6908ebd26f90fb65498def018e03343fe86f510ea21cc6198c23153a4b5418e8b99152e328c6d391e507da29345258a53141a174c0d287da87db2c7c4f289e319a637dc1f64da7819a39ac37a43ed863a166c8f2849b07da0f343918dad0a493696669831d1d82297a651c0c7019a37bc37a8873173251ec648c59b22ca3d12611ca491bde1ff437a80cd10ea21cc54e92d51866308c5b38b1f0cae27944f189e91222334c49288a5192229a451c835104c2423467382591b4932466698deb14be28bc7428d3f1946324453a806922c132de5458a5f194a27d263fc4df0ed52e6606686f510e621d46f787fd018e2d2c41588271b4e30cc4008db7063a2e64528944f196d2e6618e8c7f152e4b5458f89e5199e2a4c548947b26622e640c4801320a131fe18e8ae115de0b440c48c7e9b6f063c3374da7819a2d2c37a882710e621d46f787fd018e30cc6d38db7265238849f58f391d6629145148a0d05da1aac9514e8594be28bc1768bf89b4f200454e8c239b4e0c94611801328f5308e54b8a93151e2a2c54a8a910d3e) (ReplayFast.packedGroup 6 0x202c0a9837d256e06245a58f49033230bc27484df0192166c671800c812b202c0a981e7067a1d543fe80948eab085c4ac92850f2e00e4064834b208e42c204ac1e7067a202c0a9809512b21f8a04ac0951016054c0f3833d12b2268440a800d09761d5474e86cb03264fb494387731526297c5488a9d2202284a04ac80b02a6079c19e8959012a1f8e06587e3159215ba3f1c0cb07aa00e43f18347186634ca564c05d00ee014204ac80b02a6079c19e8959012a00324acc799042a4a1204ac4bb03ce0cf440581530eaa00d474e8095121e42c427389bb159211aa3aac03907aa25640128dd4867b1ff440a880b02a6079c19e82170eaa2cdc0b28b45037209cc13a8daa968b202c0a992b706f20dec6198b551689315e69d8a928eab202c0a981e7102a0cf43aa821702fe060c80d8ec91bc2137c5c58b559b06410a3d9d4c315e91d5610b800706fa42ec7c1834b01862c9c10293c720350cf6405815303ce1d5419e8eed05a20b5c18e80e906960d1c107821507aa315c01a800d23821ecc02f8b5500513bb685883790966315c00680cb1dda169482494c6867b202c0a9833d0326311c1248247278e0d1219ec80b02a60c6c0c48c57001a032c7768ed1067a412430594c7121e12cc8584eed8ee237845bd433d8196410c82a85a5067a12cc7764c578976315c3b88de109d2436c74e8ce39bea182a62bc4bb296a37a4a388ce322c51d561be914b0eaa204640882d08eab1d540c98249278e488a3aac189169630bc3aa8c56902b1ff440a4b0f8eb636b2445c02500461db240ac80b02a6079c58788150dba3d7c445800b030e2e3c01293ed06f6030c764834704220f5401a84bf262d222e7af888b1e913d7e011818f171d3d2685880290186066269ed0b121660b4c0c780e90331222e3ad866d087a51ea40ac80b02a6079c40a888a95d329cc57a8aef15d2289c9c48d7d0d563dd467b8cc8911715bc445831d1a0651ea587c80b02a6079c40a8d3d0dba0a445a487471e6219bc0c3818f1e9237548588029161e0f54487800d00be3c8a7a4c4b30876139ca694d3d83ce202c0a98da51df637541ce8fa91a7a0bac7da8a5f152e2a7450989f50ba63d7c7a44fb59596477c4fd903f1f8d34f685890b305a6063c0748ec9005203dc02f8d3d0b453ea618e8c949df71d442599471298e52d467184a90b4a032ca644c95a16242cc169818f00c200a248ec7511d91205648e837d192a3a545ae88270b7616f45a591bf040a42cc06590d1102a2f94103940f0ce12d761be8c2f17b21d8c3b280c31d922f947d9821116ba0f5274ac74f237e379e33a80910cdd34fe4e98c4f9766316a0f3c1e71515187e2d383e307ce0d3c30f8c4f106d34ae1d2828107cd20962288824915322a4645801102e207425a4c6dd1d15280e061834c8d8f0abc1768d2b1cf1079e501880b02a62a4c36381e713ca2d2452f8a8f1d2a08aa0f3c80b02a6280c54986c703ce2d263bc822a83cf2444405815314062a4c3638a5f0ffa34fc53a8de716922a3c5498a9d0d56284c74a89e31a7e29d466987b7153a28bc2b781e7222e0abc1d482ed12da153c1714e958ba6475a5a4ca930ffa2a746698a5f145e2d2466eca1306024b941578ff89693280c405815315261b1c48887fd1a7e29d46f387b714be15bc54e8ccf19a62a4c51781e7222e33745a486829bcf1b8c54e8a5f151e28bc54d83631966278c5e98b1b0e46441264ac861132f3bec394c72924211b1e5178a5f151e1ff454e8e95152e1ff46f38a9b06c61b7448886c713fe1d1c88246c7951e2a5c3fe8a9d1bce2a6c65986c712b740b450946c7952e379c54d87fd153a32cc4f18bd3190e16bc72b8b1b1222195c4ad86c706c63252363c1bd10162ce44cb856b0d8d256e54b8de715361ff454e8cb313c62f4c64385af1cae2c6c6fb8ccf1222174c1b18657066216044ad8c95846a339a4adce47004224044d1895b0e86192c8548cb519ba3ed42288c949407280c5174d17914a0f9a0f3c6ef215e079a501ca030ffa2a2c5498a8f1522345c54e4f9f9f52267a68bca970ef2174c34f864314be475c4f28cd3199e24dc66e8b4988a21a3615783a905da345a0edc1db105d180e1e586028c0318040658b488c07032475780330c061a347bcc4bb012918063d582150c0212ec3904a039016054c7bc8871140642727bcca2f15363de45454f858892123a7bcc7fd153a2a4c548864314be0d8c5478c51055e31341d48e79011616c44f285430a8a24448514ee38ee638ba73cc2af07520bb47714c1395162a4c52f8a9113fe29d41d486a3182534f625d8217001931465458a8f14be2a6c54e8c4d18a2321a681c6e3102d1ec618b888119d514a606685ed0a521ec45494c6d883209a42094995a0962a8a3d8cc6d1a7514a654980cd0bde17ac2f68529062e00e45488a750d462a7454594c11f0a1bac4ca938700323a346654145828a2922294c6e91ed9051606685ed0bd6173451787b11a0605145348ae115be0e8c7f791831086169c39189e9114a14a456d90e1079e531c2598f0f031a44f450e45299a06051453480cd0bda2b842e68adf23061c8c2f785eb007221f436e8d3d18ca321437d85289a0721cc48e4145828a192c6818d3d819a17b42f5887d0dba32147b690870a522b9a0a2c1451a0703342e68e79291e))) (q (q (ReplayFast.packedGroup 6 0x34f46718187031e4a726b2cb5b0422081c94e4d3da1620dec29a906499ff2d545c8c6dd10fa3c2a5aac0190dba428443e8c8521b2030c93f8e310ed22e3c04f866d043e26d49d383450b3640c41ea82690c621fc25a6c0950dba21f4767801700720a646108b4d0b722e425a6c2990dba1da4014906d031640040f9462790fa2d243a38f1d18f610fc29a863683bb1b7404a80c921b1033604a880b03ba0fac0a28a2f019a14a2190ca4f14a2296c52a847114b1033604a880b07d605145a680cc83bb025419085eb0bde07744408b550c4e16d47728039197f0a4c6c64b55812a07744408c2b18ae02540ee8321169b17bc9c389299f3a0c8c0a08ccb0dca0062429c3230282332a1ffc881064633fa0eec09503ba16dc62b809503ba16dc77283210b7216d42c985950bde17ac2e6865703d62a741ff90b109df338401c41eb841e3f8c38f41dd89de315c19088530b8e13bc04a85eb10e620cc417838106fa484426f90cb1ad201949c385a3067e0d047328325102e028c0f581dd2529214e27780950e53315c2ccc87300f913be19085cd012a195c21084ef16aa2a7496a8b0507fe27944f38da5199e34b4361897f25d22a543938cc914250ffe5aa8b051ce20ffc4f289e909ae470c40d891119a622947bc83a9205a42341768ce7029a0f94869817b01be4942277c09508420c842f785cd1df620549d38599169a0f549938ce10e460d3c54e8b0513c62f4c40f8a9a87ff537c4f289e3199e2f4c1ff442190e61ca44194321812a32fc62b8d6b012a13bc4408cbf1aca16d477283210032396c49483210b4e10841ce885286430c84372829d03163e7400b81f88843484c4408421134e0d1411c89b51bda204c3374b439d3a2d0c3364929862e453c69e48538d862a6c42992d51252489c54b4d6b812a32fc6b58c56932b26545524d6b812a13bc4408efb1ad6079c25c919c83cf436c5ad94c903ce16726b5cefb0b723b947f1820f278e4fdc2cb86d689df025465f8c571dda025465f903f09de0024065905516b616941ea85b5006e12fa277c095197e3bb481f904b0b364e9c8238d6b09de2a726b5c00b030e35ac5c644efa74e126c5aa8e71210e13bc2b287231036279433a8f791222333c0b38ce727a9421e96a933723c6522c32587270e0e267416e8ccf13b60ffa823c095197e3bb481f904b010e411c006504b812a169c2da85b91dca3ed47388a9c9f6b063c8a34e7196aa3ed42b291e3291639c468750478b3e166c9bb929b018612d474e86e51dc235ac4098019028638c40514b55955a2b7c57a8aed150e29c45aa8ae6a07f025481f83d5264e1d4c7a1503f9df6025482a8cdf1baa406c0068eaf01863f8c10f8f0ea03712ec86d8ee518664fda7e6d33723c60ea47e64ca7994e29a27e6c47114cd3ed64f289e3199e2f4c97493a9190e4f52277d2d509de21027bcca6d14d639c47064b55889e1aa45aa4f25820a0f925a6ceaf1baa3efc1a6871316993bb604a8cbf006a03242cf85a50b6a3b9485393a7022e3b8462b8e9d8ce609243364e7193b2274c6678bb30db24ba21adc0c906b538f66ed80c920aa3abc0064ddb806600d47bc4dcb9f7e3b941ad4cbf90e616dc65f81db2422139431b4da1a8ba293a6c1ca39148629048cb8a3693ff27fc5494d3b89d61db2699c1bb03ed0cf643a833c812b200404a4cef949a29946bd8a1899d729645388d7b1449338e10280c319c33c941a54cd78fe61fa413582a4992f325c99b8842996727d454d8a2f06c6022a2bcca750af227d264bce111b952e9624b849509c214f2229c45314a92e161718e8128812d96372831b16f127ce52f89a1145d1b0e4f98adb143a1b0c53f4b5587522d169e18cb4966f2b6c50e87251b412ba656c9101143d2b2617682f5141526861768c9680cf03d403347e38fc64cdc3f18e112915229e5348a0f25a229aa43fccf3160920b6125839a888f13a4223407d80fa076a40ad4b503ce168a330c43b0cd9025604a8a8a8ab7335c4204153988e0d1204ac153222202520a9c7fd02a50cf64168c2a82a72a3c04a880b02a6156c19e8a93022a2a4454b8a95153a4b9434f85d32151156e3fe80951ce2315c19ec095067a0c5c2ad887f19d5156e3fe8095067a202c0a98947031e245c2ad86611525156e77d916d0add0fb625c85a2867b1ff404a833d1016054c40a88a715262a3c5178a9514262a7497282af07da0bbc2e989e5174a334c667855b0d15229e04a86dd273e2d9489888a6902b1b741488b490e8e3cc433789b11e7e26d458784392426434401c800d0782376a330ca8f152e2a545098a9d0d56174c97290a8867b1ff44058153012a2a4c08a8a8f145e2a5c5098a9d25ca1de417786ab055e32cc19e89e507760ee46698ccf223a067c98a8688867b335c7e341e781863f8a04aca8b102a02540f38a910ffa45fc54e41e7902a079c19e89a1012a35b43fe8a93151e297c5488a9d13fe2a5454d85d319661cac67789e513c616bc2d88d5b199e2f4c6fb8f8f103e2dd45c2834f11664adc71e816719c2198219ec7fd102a315c40a833d03ce202c0a9837d1f060254732433d902a0cf462b481195d22b8219ec80b02a6079c1be8095067a032c86881991f6608ec4088830867b079c04a8815067a399247ccacd15a22b5c50d86ab11f11f8e96a8846867b) (ReplayFast.packedGroup 6 0x3a41a589b1188d0ffe7ce83ff0dd60062048c87d062e02441e08371128e24a40c3818f01d23b940cc85a3274e2d22048c3711642104c0a080e880cb018c066809500ca0f041df848b012a21f436e80390bd6020c286809112921d743b48ee5027e1f2a041c52f0bd61fc415083f71dca18f2032c0cd012a018c0418033140201944d88468822f1af408b8a7c868307ec13c41dd8682168a032c29b012a21f436e8065184209c44cc4083819a0254031808303ba122e4d88019095611a651782af08d1110e5518a7d159a520450d41dd812a21f436e89b11e7e1ed42f5850d012230844a492131c761da2048c2a118e9020e06680952142018c03289b10032077424584ab25e241540418de3007202447ef8b0108862662234ca8b152629d46848a908887009c2da8442812314bc43e93d701223b9494d863d08d204fc28a8028895727dc2f788528917323424541dd812a0194850887d1f3a4bc482a81dd0106378c01c852f0fe21fa41508ee50ede110e94d84ab13dd07769788e3d007214bc22187e880cb025443e86dd1362019429a921303ba451473f41dd8a6a484c3ae87690fc23b9409f80c320ee03ea032c7f10fd20a843b48ee5027e1902031c0cd00c601940ee89590c611f661a383450186032c6238204822f33a4566406580c603340ee80650f3218c2032cb5500ca173408b839d153a210c3e4c9e519a62a4c52f8cdd145d1e5e1a787559b9e210a0a9c2151b55045e03180cd03ba18c410a81170e3104ce7ef8b90822f280c2c1406580c6033404a81dd10fa0194099826f153a045c3ec87191825045e54e811724b504ce0328063006e11ac06680952142077482a815326b604cc318cc131539054e43e86371dca081c14a87ef18660d12032c06316aa0064066809503ba21f454e806504d21fac08bc4431825019604a81170a6a00cc850887d20aa021c0a985b90c62019404f8f0a82a735942cf80c300520a543f58279105a38a40db41339c5e26ec006411790fa1fc414a89b280c72d540ee80cd012a428443e92f100c604cc3cb87d3022e0f5482a86370b6a16e48588153228d045e3e480910fa600d46ac846b0f6a045c3aa8c8d137618e4858800d0ac63b923cbc095019a07745aa813325e21e5c29a852f007242c4064835b069616e47728c47041e32f41024797a14221f43cb83d520aa338c31b87ef0b6a16e47728b7d8492451a3cbc87d1966032467183471f7e0d343f7837b1dca2df46c04133812a0334978806310fa04cc3cb87d307aa32ce08b863e8f2f04cc04a80cd25e20f5408b879703ba033404a92f100c62a7409983d50fb20d6c77291bb18251e5e04a887d0c7d04ce04a80cd2142077497881331ab22a7401c8797182504ce04a80cd214207745aa813319c60254659852f007132ce04a92f110fa1fbc2218fdf105a0d14580ce5d16fa002c01c89ef88d235ca221cf450b0504ce066809521424bc482a8063019204cc04a80c9026e2c042da90a680c72d540ee80cd012a428443e8cb300c60f5401a80c913de1ed46ed8755088647040068d4d1dca42c42b149efa4a614d4858834b232a08fc6b44063812a033443e8cb3190a2d540ee90a120aa338c6f68d59007214bc4a4879713de3f7c77280631bb137b668587eb216237543b78fdf04920812659cb55019a025443e8f0b16aa00640668095214221f454d8cb3073a0f5401a80c9026e04842cf809f0b4e16d42dc8ee500ca32f42b18583069e090c3f58773222608aa659ccb319c7338c1524cb39966356401c852f129218dc7728c331651356601a8e3d0f6932ce9298d0b0a5e4afc67f4b55819a025443e86eb18c6033404a90a110fa1bac7678b550bd617bc01c801703ba32cc818906d0e462a7452f8a9b145e34f668c8d529967428443e82990dd632cc8368d0b1a7a3f041a682151fbd2d5604a80cd10fa1bac767801721422d5401982991ab20c6c0fb81f9250206b40c49055001a35ae772929a9ab303345aa82990066025443e86eb1d9e005c0ee90a11ab240c4940906d1a1607cc1248d699dca410c3b74d59819a2d5404a887d0dd63b3c00b90a105321bac659906d1a1633fc69ec0c3005220b495a4cffa14e167a659c033006e09c4800834d068a07cc061821e96ab0254066887d0dd62d54631c31b102d2d5604a80cd10fa1bac76790a116aa0f5401c852f13de16e4772829f129208fc5c8c82d06892d5604a80cd019221f43758ecf2142167c2d3822b1536297c5178d191ab12d3682a81338106049c0998fc083bb0254066887d0dba07742f585ef169a2d5401c8b9118c640c4134826f18421fac3ae8ec898c732cc06180e90ed23764014853518c63082659c347069a42c41328c2096cb09a43f84b55969a02540ee85ef0bd6033436e887d190a3cfc01c8b55206209a43f88c210fd6188c3b480c30b464e9c25f800b1d352d568508b5501862e3c10f914496ab3f041a685b90422168c9d38e9a969b033404a90a103ba173443e86dd1d9e005c5b28a9d14be0ea46598c488c4f29c41d4936e83bb033436e809510fa077431380370a5e0f545a68b5513de16e477287691292338e11c8dfa969b14bc36e887d1d9e27bc2dc8ee50ed20a7c4a449ef8c7a27bc2cf4627812a03340ee8627169a2d5467f803919c616d42dc8ee5197a3ed2671c87d16b6)) (q (ReplayFast.packedGroup 6 0x2b2a0f4c3a90ab5079e22d84391375077621e921080cf1ff403341458dde0c9483e4133950229fa048c87d188101f610f935280cf20040314065a52a0d141a682430b41018e04a880b00c601941f58145145e220418b8d030a51019604a806300ca01f481091090dd214dc18b8bcf0bd63b049f9806680fb0254032888100c638cc03e894706e20c5c5f492431a0610641698c47028203a41a5407d812a0194440891b00c601f462b83bf1102340c8da83bf07824fcc295803880fb019419e8c57012a019444080631c661b8c7ce801500ce17ac2f790c30a6218ac9098415068a099401c406791021b8c71990df242633fc2558345018610e44da8029134e3c3a032c09500c6019443e86e90a6e205c03e80671eda32142f58d0c80fb02442f78cb280cf019c04a806300ca1ba443e8817214214dc03e8f590bd617bc86181dd0dd207a401c87f10fe609c4099407d8dd221f484f85eb0bde41043ae87691dca030c7e580f1068d019e04a806300ca1ba443e853700fa019c7ac85ef012340c45b283d480cf1ba484f85ef00cd01f604a806300ca1ba443e8817214214dc04880671eb217ac861807d03bb3c2c04d8fcb0b6a2dca03ec6e903d200e43cc87f080cf0a443a3904080cb025403281dd00ce0e7403e81e7055a0cfc40888f925aa159410f89e715d234b459b847122022882156c8730b6e0df441941e780ca019c03e8063012a1084156888b03ce42c43b68fb5047e43420f3c09500c601940ee806700fa0ab4391842110221b8c1ce85b50a6210f426f848f0892166c2e681e6855b1b8c2ae41e78aca27944f38ccf1a5a2a4c96a8a13034a079c3458ae283cf1aac1ff88a680fb02542cc81e700fa0ab485887710046158c5be42ad8b6a12cc6c0903107aa09bc39041e79df601f43a98ee51d9208543898d8107a9019e0ee8065012a079c3ec834f06fa42c41bc87b300ce23e49b189d31766204436c821e80cf16d43d984b321960ab4391806715c22bbc5398ad7144e190c3d787731c5e003486d815325e1019e7e68067103e17344e9929b176600347718840855b12cc8658f47079e00320f3c1dd00ca025403186e30842079c2e3855d0c4e14c421e8499002a0ab44084627a1622ca43b6455d8cde19b40c3818f087a3d22156d2d50dc602547d4831d004a009c2da843d182e0ab45a1866d036e166c39185cd25e220fc13c89e303f637dc2ae8adb08d22b8a2aed2d5107e278c4f38d2d1bee2a4c2348a6b07fe287a234c64b0e110ffe3558cc8867f2b7c57a8aed14e2289457386d919a23dd20f3cefb1ba90776032809500c61bbc18d88171b4a21cc62b407da64e4f1c1ea8ee50bde410a033cfcd0ea901961988063012a01941ce806703ba079c1ff833f06b601f49e4433f90e616dc419882f24220cfc5bd43ff812a019c39441dd80ce018c0ee809480cf01941ce80950842019c1ad846907fe1f242b2446995c22bbc5398a43144e0d8c14381a510b90ffe1ce83ff264e1c8c3a98fe31dca030c670834f16461d521adcadf15ea29c45208a251c162b2415781ad834a156a033c0950842018c3718065073a079c54d8469153a15742d3835b07aa021413781ad0196434403380508abb15944f18bd320f511a604a8065073a108454d8469264e1c8c3a98fe31dca030c2cf85cd19c20d3c245c755153911a604a806507ff0f542f78cbb278e3b941ad41e780260c945f183d5006e079a03ecb3f25aa01f442089e313ce2f4c696881f26a6087c1b1855d1479087ea268a6880fb2b7c56a8aed14e229047cf8a2480cb019404a806300fa07760ee8c5680fb019403e8c5683cf1bbc0098ecf064a430c31a8cca80fb019404a806310e601f46018e6483bb21cc2db8833070248442988f7280cb025403186e30842019423480151e16077401b90c30c5e18a45ad83fe83bb11a403280950842018c37181dd0372079c01c85eb20aa087a0eec09508420772234c065012a108403186e308d200cc042848b035a032c028806719c106b601980370c4e00340d681812589189e3078581087219b474e87231dca4a6c3b685cd098a2a74582862713c62f4c40f881d01ca297c28ac3651e21122e10a848b0a2a30b40064515897610e46f48fe71029122e8e38e2e88d3018c04a806508421b8c0ee81e7007217ac82a84690a2a0604445848b0ce638a421e92a7005114566ba84688917222c416446997622c620f3c4210bde03245a641dd812200e42f581e6812317bc71e4065812a108403186e300ca0244234803709160ffc00480cb19c23efc1a6839b004a3b9425f81dc87ff14541088345069a0ffc061882d0cdd122e01b821502a609d42458c2d0a29122e2458dcc8a2b2ec474d448b87fe4b12234c6e3084202440dc80390bd64154234821e884316dc21044698caa3bec01c8cdf0bd612e4a48901b18664154a6441e78972079c2dc81eb1dc9087e10f848b095610e421e866b08d20032255d1450ce5122e8a2866e843f122c339866d1116087a245c439087a00341ff866f08d34a9c3b643ff936a280c10f42a9834a03363bc855a812303246e540658dc602540098ecf064a21cc0328033199618b482a80872619019615481bb030238a484081f880c7025440580cd00c60fac0a28a2f0f6214a2031c095019a018c032894706e20c5c169809107fe) (ReplayFast.packedGroup 6 0xbdc661877713ca35046ad82eb15fe44ac32e41db83b6180403285cd083e12965698ad70aba09f4533441f80ca173426682bf152a2a6439286450b9a160417b93b50eee07b471289e513c6279c6a08d5b1bee34b432e87070e121efc11681c71492131c20f81ff09e205e44be84a485ef019454e41db80ca22342e681db05ee20cc1be84cd0c032a442f6c6b31531133654a84cd15a62b5c2ae94091a81133654c8aff161627045d9839799862a7217bc595169630cc7e1427d9a862ed48eb41ed8c8a1c949588cc281a72bd45788ae714e2330c3d88d4480cb1ff40328a98818f0bdc502406580ca2d442f6839700ca09f40f68b510bda200c06980c7152e1e541e48ee52776167c073863a87931d3467e87ea83e30914125841483db019413e81ed099a21645a885ed0f6e200c06981f1125234dc54980390272180458688a113b20f22300c2eb16d20eba1e4c06504fa07b45a885ed0f6e200c06980c703e224a401c8b0316f20f2430085a71a0a20746448a2f0e4636dc548460180ca09f40f68b510bda1edc40180d303e224a401c81390c7513365a885ed0f6e200c06981ed03e224a4266803887932924069c1ed01a509f60328b510bda09f41cbc0370f52086425c87a916a217b45c58f430b4a3f845a9427d96a221ac0328803152e2d44435886f10ca034c0f8ca9b16ca297a089c6cf1f61034e3008602810703fc0698f0680cb2a644028a951516044c5a885ed133209f440180c7072e01943d0808310bd01961cb899904fa200c5bc811300ca2a4c3258b510bda200c06389e1152e1c9c3ba85710d7a2f8453a922b142614ac189865b00520a740c48ff5198a07c21cbc11316a217b44cc827d10062de4307881912ae212a13ec8051516266403283971006297c5a885ed007209f46ef8571166229d21cbcb7902262664032880315162d4430785ed10320f6442580391bbe15c409b8bc914e9044e4028a9500ca2de44cc839710060f2401c8a9716a217b4089852f0f421fa43f882451dca18f42cd859f01ce306a5c8c7310e6622ca1cbc80316a217b41e4860f0e4e00e41cb83c310be1dcc286859b0b4e16d47728d0f2426269c4ed834505ba07ec11d84691712379c56643978f6e20641cb8a8a933320144cc4311941e0c444f84b7d8e020cca4ccc80316f22a2c5a8886f10d620644cc4b7b9f4e35721e4cb510bda0f2c0648cff0b6a167a032c80515322d442f680650792200c0638b7b15162a5c3d1885f04d215c43f8853714e92dee54a806516a217b4307880316f220641e487b710960f1442f827504d6031c5498b7b0c961dcc545857117c229d4509831303ee004c8074b7b8e4e1af65248a2f075e2fec89b43c9953201945a885ed0792217c13883450d7a484c2da859b09b248fa35ec06516a217b41e4885f0f462de454b8b510bda0f2442f8271068a200c5498a950d4e0d3c5a885ed0e4e383435e89d90a2e22846e88d8b21612de654d81ed83da2d425b9c5230512242c4b14065900a01925b2ca49160e4172032ca9910062d44432886f10d6183c032884b872e292c5548a61155a2a9427dc6a720b9019642583c910062d44432886f10d616040328d6d15fa2d945538a6115462ab455284fb1386350a5b2c80316a221ac432886f1333183c1cb406587922d442f6886520aa21ac032826d068a26646f38c3304962e843b6499996a217b467d89991ad501961e48b510bda219482a886f006e2d944cc8d6b1dca00346b2818700c92666123899896cb0f245a885ed006600dc962800d1ad6266410391aa872f2a6c54a8a9314be2c1c54b872705f220342b88775138627245d68bd316d60e5c7d34619826a18625adc6df0a7108169f6820494031d743f6438399de2b0210cc4b907061c84500800704312ba6436948282c7058c0da4a839846057c0dd47b3831a0c64168425986a2323c743825906651ae635c8aeb15d22b4235ccd571752288a35ac6b515d62b4435c8a828d6b1ecc35a8a8496ab2a4c52f8a910d42350a3d9c6b30f652d360098b7896932b043538ac48817102c5c743998822105c909922b049603c41cc44fb8d4213ea59bc81514fe1ae4566434184f60d02394c6db0e512ca642e8a7f0d7e2b6a47cca8b152e29d47f68a928fbf1f7c47c4099882a02642084b23a3f220320f9c01303e52c8636981129633213c5274b018026430a574c6bb14412a06196840e940730cc8f34a01806a12e48b7432b865607c24f7cda715fe28fa4f6c2f305fe27b24ddc097092126ce18f8e2293330f2495a4959a5520d1a200c401080e332a494c3c50f56217a301c6030071246e0c78eca91f3099438c48a7902a1ab435787471f62284242ec6a70d5a2a0a42ac7690fda09045c7482d853e06240fc4017802e07ca40ac6a10d5a29f23ecc31923c91f2620994a3082d1ece35f8a7c8d6b1ad456947b195da1acc56a41d5853a103c0ea824c8f5f1ae435d8a108f33116c247472983621a6a36cc12d07c91af63ba81de8d1746045284655a48a271a31ac7a70e4118c6271853c8c57334c4d0462799e620fa2e3c7ff00cd168651b8aa303b227f22ccc09b0029158e107874d0e31157676d8ad68a531a5c3f644df84160d2a255cce11e45108638385e710810fae43a8c2a867b00dc01a88550b350ab61578a3685233144517421f9dee)))) (q (q (ReplayFast.packedGroup 6 0x182e6e48a8a8c0f39cc5b394408c0b0ea45314567806e0a92294c5f30c6d149e62483a90c56279228cd211068d130652a8a4f126e2942249c7370e71120641987571b11113657086ab034a0bbc157881d131627646698fbb08972b840d2911c880305d435b87351f490dfe225844d162d0c2e7008a9a852f17c491d41ef90e6078e418882f06fe36220eac65312d9065e1b18d9a828b41446f240f588b610e4249409980522f646d6405b80260c7c35e82a324ea308c01c813500b6092411d824717c6075202dc013001e0a8c18f9275184606bc04c81350052065c02d8cfb08b610e424981450c32106409080f5013905163ee860280b70c7c02d862c813300940138533032e10f43b48529092501de18f8013150607da007c077063e004c0518c6b0f6226cc02e8135001e05140f781e301320a5c0a28077136604d4009831f0db61af401c42978e4a430c24a8ba509c220b4014409980ee004c18f80a300ba003c4d98135028a07bc0f18c6b0e4a01dc4d98013063e028c02e8c6b0f6202640078145026a07bc0f1800d08b6430c28c830b031200a4299856683c724142b44145801e01dc91d81450f62004c36d845f092e149c0148189053a308a0a2c03700ee26cc09a831f002605143778c03080210347c18d32828b01dc0098c6b15f5003e04c8077002631ac0078e430dce1bb436d86ef18ae181457d400f80ee26cc09a8013063e028c02e8c6b028a07bc4828013063e01dc4d9813503de31ac3d8800f03c507be0bf91030071078e009831f00ee028c0e9c05d0019003e0a2800b100e20144008609001e1464938912c828b181c032860a8133074c03b8013063e028c02e87b10e1600344d9813508ae00e414b845908b602641e28c15028a202204cc0771366004c18f80a300ba1ec4385800d026a115c01c829708b2116c1c3809910ce21d440441d380260c7c03b80a300ba1ec4385800d070e31ac0e98dff0051074e21b849509221bb4293908309c620da03bc31f002601dc0e986e70dde1afc24080790f621d341c3870b001a116463382d1011a06240f18029081e10dc0f784c109210d2627585c483df120403d807900ee074c37786bf0f62033c18f8013100a1f8c14b827303de0d240bf8029001a10dc2588b828fc700e41eb845d06e20d2c10782170052003421b89d48f630c7c03087ad827618ca260d35b085a136428184c08e9b12040e986e700ee1bb44028c568e4b1bbc57d448183a61bbc18f8013090238d466546bf80ca003a240c1d30dde1b9c3768077063e004c0908135024618cc03086bf004e1c94240874d15f636248d88c568e9b048c31c8afa8e4b048435f86ef0e4a3fa421b84910a622bea392c1210d7e048c37786e700162bec298849118f218e2385c17f070e4a920e9c077063e004c0e9803500f60c2c385800b22bd1c2e18f81d3026a18cc030807b00ee004c18580352186048428c8189059e00a44bd853109c6139441b856798de2bea0e9c1d300ee0c7c009805d00c2023434c8fe90ace125422c80868d33002c0bf8c1718c200e4043845d22b9159e7f48437245600a414e869880ef0c7c00986db0d7a01dc01c845f0ace0174403808680ef1b6c18f801324da01dc0908135001a18cc22d8061092e125427086bfa4562cf401446bd83620a5c0fb46999a6600dc019829703ee30542074567863e004c3198497092a04ec270922b24d600a2201c995155d074e18f801305a6074c0fb84030c65074e18f8633063e0b540e9817f05a62e4c0098141026a101c05180130ace06c434c80390a4e125a2b3c1bb006e09d46858ba50ace11b432dc009010d18b603b81351c59015618482b500a90b0660390cf02de1eb45e986451abe32840c282c106d625b44598eab1e21180e366866c8c03141c289863e8bdb0a941328269068913c61c38875106113364398831105e131e2df8fd8894b0d8c143903307c50e5e1b183a9190e3ae481589dc845b334c75c41d79fc619d40c7818723aa137401441c78752351a069ca99038e034c0eb8f551535075e0e381d715f607b64038b0683af173403281d705ee2bec403800f27f6380c72082eb05fa27d45a68a1283af173417b83af25563502080c10302020b8a0e3ca99152e034c2e682f715220f642c086b3152a1ddc66181ed0c8a1c946a089e513c6279c7128d5b1bee34b432e90b917121efc0e3822d09e2328c12881d684b3080438540d395322a5c06982590d4e2a4a12cc5cd05ee2d7c3f141f593ca076e4508b5481a72a5c54d80d303b62a641cb869d0d821afc4cd85e90bd617bc2e682f7276a297c1d48ddf05f227a445289e3124a279466989110cae19dc01c8a49142629d40d882b71c96004c12c8a2f031a0c640fa4397872e2a6223bc31919c9107e36791e4872f173417b8b5f2769076e0698065132e223431686290c4a17a45ae81db15321a742e686c10d7e0bdc1cb89e519862a521cbc2f71bbe334c52f8a2f142629d41d48013134212640348ec3013e38c42d141db95322a5457f880d13822ecc2e68065072d034e54b85cd00ca034c54885ed03b62a44307841f15322a542e686450e4a0bdc9da877703da38944f289e313ce35046ad8df71a5a369c32e87070e121efc0e3822d098e053c23b84f10a4605e44758962883f173403284a515322a542e686450e4a) (q (ReplayFast.packedGroup 6 0x31f460f875f10e20484384947a864f200430587ff1ada1ff41938419040a429c6f5899f15390c9e3ff88010c161ff42e78d6d04560c9c1918205214e37ac4cfc6070bcf396424443278ffa08ac3ff8327152a10541ce9335069607ec54987831092179c2344709802e1d845a588011a161d2463e87ff183e03b4619872310e214b40a3870904363324005801508da1252384c8010c161ff42e787ff03760d1c1a58ce1073a07ec01c83c10e12267c52147098ffe35b43fe848913ca278c46f8df7055e28ec5e8870889e31ffc1578a3889131ff440085cf0ffe2124244878314d22b0487f8ab4891329ac56190ff156d06ee6b68deb11be1fec4f289210ade4424303884318e9051e601856e824320043058c7d0ffa173c3ff80f701e603b4619844718f21224004800b102e086c1159143024231042b741219ada0c9c04f80870242429c6f5860704ce230c4f2890d10922a543c1868a802f21c44178831002e009c77485bf09c6051c2788c6319ad051e438814707fa205a0a3c0f919ae051c1c8401790021ffc3fe8871105e20c407c8d0b00523f645de9211047a091c12186071bd61fcc3f589490ee634342db85370c16205c175822b0376005c13389e510922c6468786430ff625b4490898f0d223e3ca3e4d0f954a176c55a4b199f022aca133cdeb12222c6434540178122005a0ddc26703761ed40058d249a1b17143ff80949a171d6436e887116c92d7e5af882e84cf09d413387ea9a1305044418418961f1b7c5874cff85360f1420b44058fda10143f449a789d630cc4d34cfda5720a9a67dcd89071246a2679c5db1dd532e643d8838869320cc1a48830871f0e3c65c4b7790ea0e1c7368b77116133c684d8b4718661332674ca65159634845264ce58cda300621d802896c71b8c6658c01071e3322414c18d02262f644148b628e9b35243a64cdf90e6133466c838f17b133763fe8aee972b0a943f6438d972a0e341c78bd915fd2e564328cd895ff362483341d795fe1d3c84d8ba7172a03e40eb4cd9906220cc3b28d8899a3017c0064ccb8eca36da641cc8319ad11f623e928e997717dc65d4cc9863a48d2662c7471cfd32f6209841904d20a9a18dc31b05a52dde18b8d1e833f2ddc273819e997717e401c4cb38a1e048c01c4c4b8cda19bc79089b50a4332442868718889b14842264c018dc602624a0c94110392e9634f877b18021efa595c6430c9206aa102c0350409267e56b8ae1144e0bbc157899f18962d5a430c2b71f92392a377c7190a1a1c7a318cb591891052600986ef261a2cac0048149006a11b45d24147900215bc3ff85c70b8632cc415886110e204540a3947a823b0d2c1a2811d07a9051e19286ef002618c401a803707aa332c0a383468c6318c48614cb99b3a20c2659d07f18063bfa651c5d119e1269e1a389a701da00a203ec36300f93236718895898eb2b845398a271af6296a637c21706950ed63c683b510811886441862098d7193474f4c519c8a4d32276c4ed153130b692a871720c612b401c4c238492064a28ec51d1531306e56b8abf0ba22aca609ca991c822fdca588a8a981b048c6654b1187820d12137d1d104de2c425fdc7ff100e403a54fcaad155e292c5548e99153d2fa63a585350fd12f9e90983c108292f7e0d28c2897af133c6ae432b95221acc54b41f383e60caa5e7c239054d2ea615b8a4a97432ecc5968db10ab23a024ccc01313312e4e2d58822836b057c0da4b89826e18e203cc45900f12db66aa8b6d13c12e0e18f8be696f323f444980b316492da60f18bd90b820e044194337862e0cda5b3c74f16cb20bc3368b5f89ce31725aec7bb07d12d1e41985c111612cf6400860a9633334c46f864316312c5e8458a96840b00dc1ea405d840a21cc02e8efe840b2c5c2e38204962f0df4418883309d62bfc003821b116200a47d9804d1d79086e0119070840b0df4418883309d62bfc83a823f0052081407b816120dd01761be831d05a20b4c2e3806100ba2c5c11d8029043620c4275883284370df418e82d300c2171c02e8b1705a2058411d887510c22cf4019821b164e0034014803510e212c46938716967b033c67083d5068d2c5e1be921521752c0e7218ba495ff0df44188833174e2f643b280ed27da061c0cc4ae78e6a3872541ce1b152124be3998369103d0b0e16382c301c208dc49749f78e8e1c624f0c2fd034a454227ecc310f1613f434449d590ca419c2638830833f1d3c7a0406f93822cb40d282fd13922dac35786850fee0b94170810d0c9a1a240cf88a30ae201bc0388fdb111e3dac1d844818902078a4d0c3051d71266629b86ed092d265e15186ed1b8d12065a3848093270694420855b131727943fb8da283df1b943a781ef051925f61588bde92f717346d8419787520bb41578196926f1ba47e749298eb232e2482c023041e3032475c8791325150e2a1865112d9216622485688d3303e42e4407980260c6403d80790d320032425d0451c711f8e4008f9d028227dc42980351dc11ec64f288488e9b0adc5098cd91525050e86180351c8618dc31f80f302851ce625087850e0d1c964408e328e172f5c40646bd986603e433a84e708524f9c01446b7824602920fec1fd0665195670f8af48097271c02586548c5b2a74032860a8c570d2c1a2811d206118661ce83450c0d) (ReplayFast.packedGroup 6 0x30204ac74f00a23f8c3a387231002369404a85a7186603dc16983170c0e4d5454b80bd05ee118c3bc8d0e812b01443a98fe30ea21d3c3a3872303be42b48728da510020254915916d07da22042b743ed8832214c20943999f8e0c2c62940959002181c9aa80bd05ee173468785cf0c72145c54b80950ef252544f189e717a634b440f87bf0f861aac1ee8a0e85ef525c4f1821997a626ac52441df9b4a20043a780510e8e1c8c17583170c0e4d5454b8095017b2b7c6758cd50da1025604a8a511a1e460c53440958ef252544f28cd317f1014602880bd012a1ffc05e40cb873a104a05ec0bd00ca1d1c02880cb0ea61d441f681df0d7e2a6410c84ed15262a5c3ec916d248e2c3210cc72313862f4c40e89c1165a079c2768a930c221f648b68cee83cf27045d99497153902f60f380bd0e9e086417b87ff15e10bde03282f70b8e2bca17bc7230196014481e89d317661ffc52b8db100ca201c95942198ffe28fa0f3c0bd1016077e028899a817b01943a7874700a2032c7f18751017a2a5c40584ed15262a7454d86a71016221439181df04320e740f3831f27dd08663bc884113c629245e99137145d077e3bc86a7274a207c0ef89d3176620fc30a8ce883cf1c8c09d8399082609ec1a78ff0817b019c54c40518e8e2a5c2e38a99017a171c028874f01963f8c3a9875115263b9417b87230432079c54d42198ef21a9c4ed89d31a5a2ecc3df883f201e145c2e689ae83cf29243918779231e44dc52f8a2f22da403a05ec7531dca3f8ca5885e9017a167c25d94748373305c66882d2836713cc34440cd8ef222e458640c194922a5c54e8c2515260adc06640bd8b8e01443a98ee5019601947f187510e9e1d1ca5885e929224724389859f00722bdc07580e70c76221c05e80c10366061c9f741b382ca4e6c0dc9237150103060c09464817b18ec443916d0c7214ec9f7831f0c6501463a380cb00a202f425c8713018200e40d9806502ca061c0c093ee818302f43a991c8817b01443a98ee50196030405e8e130bd6086205ec7a5017a00e2060c2130c6901462e387531dca014400684bb03ce304a028c7531fc61d3c06587510e460304772859f0bde01942f485cd0952017c0288085027a45b407d8607069e1734032848b153512a654d81b5949228bc54e8c2506b21d52065c5c700ca2a7406581b51fc6030c3a98ee50b461d3c2e684a9153506d654c87470ea23f8c3a981b5019617343a78065110a0fb406180650e462a5c54e84a90e220e743cb881f13a62ecc41f87730e420854547839d00ca2a742bd89f5123a2f061d48a5e923b484c08a813b054e10523cbc0c317fd1c460328a9d145e1d54421836313ca297c450811525ce12ae3608a1289531c8c389834d06960e743cb43ed8e9e2a6a065cfe30186032c63780f90b3d032e7f180c317821d4c3a793cd0196003461980f7095506d67f180c30ea6247438985a50ea624743888fe301861d448588ce100ca243c01c8bdd09520fb428789171a3e4fb40da83170cce1a6c404491d923a3b42254c06520921d441028dd481974f3425c85a501da032c01484a900191e6621c879896ef050431c4665870e2fb441880f70cca2f641248b2709d631f42e24b19a24213ac418485384d2490a3f1c44f0a82192c7ae8bfc8d6f2004191814110a61adc3f14a3b8b52328a2aacb7721e50b9e2aa8c1882bf057c0db422d845a4232155c643209a431c4f282b90576334c66782e7055630624c9c2f5055e264a4cfccd516ad264e0ba8eb906c6370a03ecfcd00fa1d524bfcb870d3525f651583a9148509ce4398b68837309cc0dc41e98ef207a2490c6771456282c5218efd0752264a438c2af072f0c041cb440186022c741b1840113b11f866df8a508dd7329c53846d19a022b7a2b5c7a9288d128655c85d112fd127e54b8a13152a3eac54943278942127a0a3ca170bb6289a00bc1470fc20c9c00b86e90da21bac6858801152229d45098a8b0c86113c8e5898f0ad62a3c8508b33188637ac2f647e1802e1b445494709873e21820a3c147002e1ba44008c4328f50c9e1938b3c8bdb35b44b64147900217b400b86e9028d17b668580170dd61b44193860b07e1179e5218ad714b629cc513897d15c112265518a4b1462298450a897d15490fc65488a4914262a4c517897d14bd0c9e00b86d100cd06ee2b58690828f4284a3d4121806a00cc3da4117943e28449758a14802f051c00b8c1f10e2048441980f107163b5c84e87490e46342c6f587ff1ada1ff4303880100c6182c46f87fb12da23044f28921131e262463a84891f96045c22192030cb9051e4388c41002e1d244388121213a1ff476b8deb1a1620cc3ff8d6d1002018c30587fb1242307c1c58cb7149104863fe80170ec2342c3a48c7d1002051c68580170e921d8463e8b4b100204843f08c1f01ee03b4619875f10e21ffc0dd82d3214a0c5c1528037218651ea0ddc5cf0c160c9c0dd947a864f429c2f683f1102d0c6e1e384148243005c60f80f70ec2342c3a48c7d18661d7c4008121064e086c664831b28f6002c00a84451fb90c9e43881210fe2005c3b08b4b1002342c3a48c7d183e03cc0768c330ebe1c8c0a388010c161ffc6b687fd064e1ed413b827119c2105430c8deb0bce2a720a3c871028e51ea090c0170ec22d2c4008d0b0e92))) (q (q (ReplayFast.packedGroup 6 0x5c3fe87ff1002019c34c85c9004604f466b863f0bce1d1c60a92530c021ed22f3c02319ae11147ef85e7001637f401b8961040a338a2f3c5cd0c161834019890f24a6179c3b982668f63009c2758cd68a1f37bc43e85370dd2205c6098fdd013618fc28785cd0c8232143fe87ff1002019c6f8822b0c1618340058033024a047c74d92530ee61ed41338a3b0e96429a133c60704ce1ec260ac03700661832609c53710fa1ba45ffc0150ffe20040a14a3b8a6e21f46328ce30fe5267e41d8a39146228cc4be8a0b133e41320acca9b0dc628ec5478f9d153a2a5c5f58a9514be1c9c1d4884113c605645d14a3b953a2a5c5f585c715362a3454a872714752ff63ff92d497d71ffc5f58bfd25aa3d825fec7fd1af92fae96a8cdc95b3382c56f44c1939227045b58bb3193e2c7c260499394d24cdc4c94ac990e61202349c0370d2524861b48f4d1f4520461c383ed05a1079602c800103c91a963bf85df1a811616013876322a911c651c8a0b107628f4355892085571a940d281a305551006238840114390fce40892d502b6284c52f8a93050e0fcc88b92e5152a0ea485487270b0a10821f9cab7295a33dc6aa415b87e64cdc1d4948b297a056a1f9d2d50aca118c4f2872719a6333c5358ad907e6287a490ca2b14722b24490435b8a760d6a5eeca2b1472282c56481a503d12f565249355274636fc9f294b8930f16b4459477d8efa261a4f5c541219123e639a90e288a70d4c4ec89dd19a6229422983e3050e32c44f5470995262a5453a86a911f11c0e0d2870882ff33e484240a38e063faa03cc45908ba004c03c80a3014a074c09b817f18c200e25e8c5110f692ec61d68f248da31e343684ba5a19a20825c1c883054614dc8d74b6d8b5a395257bd3b70f4614dc37b87ea951314bc544493f86ce210488989e901be24fa3cdc5f90f352bce1e080c9068d2b2e5c38c150d352a26436915295031fac4a487b494f3220c5c3904f14f11e6e1e3879a94f32e1c01c829b0fd5075615c81d48e572a543958a9093e30a8401447079976217a100c6d30a5a1fa208dc2010236001a100c04f023600220acc8010ffe019c30587fd17a637dc40f881d152a0d3c07287830c9611a47ae82b7055e1c1c0fd822902b229242648e47202224041ec8201049e047218dc139063526be93e93b719751e2e618878b206926ae17982af203d26863c58baa93370abc179836b1a961c2a4a3c3a9134124762f083ad108523c60a08883170522e62f18bea914f1aac5ab87f719b5224e1548c4a90ff1de443f467f8fee19fc172487f86020abc1d481ac90bb14dc429c6ed1ae1203e3ca90fd0b82362474b8b468fbf1de462d47c38a02095c45d4621854614dc37689970fe61d243ac8761183e31f4310813f0a263b5492b84148f2f062c6c447399a623acc59d4711875a365237ec7810da30eac4204667860a2c2c5ea8b1c835723c40d5465590de27120fec2b7112e224c45f927903f908b6176822c8c6b20ec43f4555802e15522bcc83b160912963fb86fc889b190c5d243998602129217dc6af16d90bde3258738819f09ac3ef40bf914e2172031c06500c5003605f800c817302e4006404d809a003201dc03b0019002600480ce800f001c0674087800e021a148c1290c7106d6586880d0d5e288202fc52b08ba123a028c0510e9e1d1c391805f055220040da87fd15361b941488a971f3a28bc54e8a930ef20bdc52f4291a70e1c941488a2e85ef34fc58d4291953a34f452f41b5836a1ff41858290836b1ff42e78a9b022a06d2073c0f101ce31ba154c7fd153a1c8c3a3805100be1d3c3fe82f705f611342bc82a910020e62154c6e311023e744008d0305d62a5c51782af055218d454542a9942e0aa455a4635a09a27946698bb8889b0bec17b87fd0e9e017c7f187510e8e1c8c2268a9d152615e478c888108c6169c31a444d85f61ff43a7805f0e8e11342bccaf514822b7c5128e0b0af111363fe874f0e8e1b0c17d82f707b2014402f87231e72113432a884313ca278c4f38cd317a634b43338a35158228641578e828ccf387455c8ab51e1a29e232ac0511e010bee32a86670da20bea226c44d15e91b463688655073a0bdc3fe805f1fc6220409f8c250ea61d443a392131b9a105474d82a71ffe09949d387208da30e7417b87fd00be1d4c7f187510e8e4fbc9098cfd1bae359a333c74705ee1ff402f87531fc61d4409d866727de0c8c909880f1979199e17b86551f3a41fa32ac39d05ee1ff402f86e3184a3f8c3a892131b9a0d1c74d80bf176118d609f8ec4889b2bbc5218a27151219542268aca8af30abc17781ac85ef1ff427982f68a7736cc57a44f397822a72245c03d22390bde3a387fd152e1c8c17b42fb8af22a3a137caa50d5628520efcd4913e20bec5074095955a2a945258a151f72298202fc7fd00be02546d287511f52005485880510ea63f8c3a387231002077c22b839d0c320d1c10a8af7017600e49e5866b0cce122c7e9860504de12a62ed83a914c109be22b91e315261de41378b04891714ac24c4457952e0bde54e8a930ef22104137c9e71a5a284c1ff8a5e83bf02543a88fa91dfd017e04a8da50ea23ea485887531fc61d1c18b894721ca453c169866b07da017c57b8881001a0d2c1a3871304de2004216845728f503061758a9325ca) (ReplayFast.packedGroup 6 0x3312139c83b103220849f7830b0e4a1b944008f9d270d019e54982b10c862cf44b64021924a2f4c15883a3190e30d401087ff1526019c32183ff151900865e98b1b04e61edc158892507463c9c64384d7186a036460582ed1c8e268c3a18b9b119a1c04474814f02f606f4010897506032f4c6438925074630d406c8b1b09ae0ac4001896d0c1e16242d9427397a6321c49283a3186a036458d84d7119a0ac47938c0b06b209cc01f8e471166322c4748901118e234454b8b1d0602358c18180588603053c0bd8c8701b20e8c15f8331037a529485f8e871d5a24e40158781176602dc2c3884484e70b141648301029e2a5c7238b1d04e50ffe2c4896c86ab19641aa43f38b5a1c2a1ccc29b1106050468484171866496a1afc027004617221adc42d27c50cfe8318038867b0bf451343378d960cf2193c4910932118435f42cda48210d2154c6cd0d7d09ce474817a84df1d3c5d38b671e5620bc35e86e718f5099e123893083bf1ffc0ef421b875241320bfc83f02fe21020efc07d18ad05660d1878d0756363a060c07d01821ffc62b40c1862e21d42aa407d8dc601f404a80c102b2077c40083370add077e2e387ff01822004517860b028f0abc24f40c18b8e02540a386e3062e305c3ff82a90cde19b40c7843d087248ac0608028828f1ffc37182a9028d025604a86e30b8e077c0a387ff00a1077e03e87ff03bd02562e388010129077e19f8a9714262a4c35583f2812b01f454d8a97153a02f404a417f8952181204ac095153a389c52f8a951426279c6968bfd0e4e0ffc5d140958ffe02520adc531087a126205ecb811515025615486e30cde19b40c7818702b610f40148439040a02548588b60812b025403e82a90dc619b40ad8015017a1c642888507092d056e0338c91298d02f65248a9d03f6077c05e860702fe056c54b417f941e29a476f8e8882b70d4c50982871379025603e86e302b2056c3ff82a900ce19bc336843d08723ea404a8f2120f200dc648415b8ffe01f40ac86e30552019c0a3c66f0cda26d421e8439012901f640085c700fa173c54e86e3028e086c5fe815b152e389c4f389e91a5a22940bf8a8f14be284c51783a905de0a1c30f417f80fa056c37181470b8e086c2e78a9d1c4e27a445289e312d22794669891102fe2a5a10dcb990e9e26d433685210e3d05fe3058a5f152a284c5178a8b151a0ea417782af211a409c143858d06be068406e832682b7056c03e8875130a0ddc1f588010eca2f640798cbd064615ba0adc07d028e29240ad8efe80fb1b8c4398f7700f9056e3718f391f3a21cc03e414799be2d8c77f414397321d3c790866d192210f421c803720f20252060ccd11a51026e46d8130812b1c6438f850d097901f6287809b0a6201f43ff809503c6133462e8a491bd626fc1158dbf17b902563ff80670ffa2a742878a970a1e1ff440087ff00fa026c2958817012a1dcc5fe8ad91dbe1de48608717156a4cdc5528a1d192241343368495205a42946c140958ffe026c28b809514c6285c55a8605050e1aac697409590021ffc04d8517012a29c45128adf155a0a1c35580c0812b1ff428788010ffe01f404d852b0a62205c0a18471028e265404a826f0cda42c41f98c91215633d20a3c50f0ffa176c52f831d0e9a29248588c570cde19b40c3818f059a10e4014800d08823384a0293e282872004545908512b6297a060c17f0f8901f628780c1102e3214391809b0a620bac3fe87ff100208ac0a1814706b6360c20186eb16360abc03e83a91aa6276454985e30ab248920a3c8010ffa019c31a8ac9242235b43b58471047e182c30c8b590ac9050e3fe850f05520564238827327710306391809b0a62205c175850f0ffa050c3ff8f0b10023a440a382a90eda030422b823f049622420a3c7230ece1dc42018023049208fc12582d70c32051c1a2862b023a0d2c9a289b9006601345a08008828f29249aa80bd0dd6114c87141439866005404d852b0a1e1ffc78588010286125423681471d3a0aa466c8d3a828f002c61981468287050c619800b0872051e10d8c231e6a0b5a0a1c7ff0286337c63c41438a6231e415480671116172204dcbff0ffe143c54b8c850286051c2d387fd01360d6c0ad80511b062f541988fbd0dd610041d483991435056e0ac8766828f051c40b409b902e026c0a3c6370c82166434c409b8ffa205c642822b1002143c0a182eb186636242db85c11162336411f860b17d618640a3811d006e00cc2f3860d013618fa0a3cd6d149212241338861028e06946874143902e143c3fe84250b7e18dc31f85a70b32126424b84270ffe179c40085090a22050c6428a9702b6317463c415b82b60d6a2dfc8170d320054852809b0c821ffc28785bf03c608ac31aca491b7e11c22dfc50f0ffa169c54b835b0b7e142c300815b84561c5c0ad45bf86b6169c2e6822b160a278c5e994331042056c1a790ab121e00e2212c8170a1e1ff43da8499002a429404d8a970c8218fc2d385bf09ba17343ff8bd506b608ac013863502b611c41b190b50dd6064421247b5804a205c27392770c6e3dcc04d86999c86179e3ff88012185143e374887d0a6e143c2f3802709d2335a2f3c50f18261ba443e88170a6e179c7e58637013604dc09e8e43126e00e42138c650ed211122f3c50f0dd221f46098c850a6e)) (q (ReplayFast.packedGroup 6 0x21945b44235801a00a20f1c87b06ee078c4d38832844f169c2758d11222507f63708c2083cb33ec84941cd8d5e20320e0c3872625050e1838f8c80ff2e6403f874f0cda3c840a193a680ff3a5403f41778f261d2438c87170fd61fa41e4826509b20a945de88ea821308f46c440d998720a22033c02b060e3dea02bc4bb079e4fdc7724049809216b42d58e468093208440e83670e7e391a015c067153a01240158bd306b2015c4108c0b057e3e5455e800303820bc2024c02b17a60d6402b8821181606f402493931e5901265e9913706b2208426b8227046a2494158889b0456235c024402b97a6008402b913706b2208426b8227046a073449282b114de0e8c4668c35029e0364723889b134625cc084896d0b1200ac0de8300821308d432c87010e8502de2fa803880af073405b8057044e24945e98359226e208411a84d702120ecc466814f02ee06f40ba89a5044e2f4c89b83591042135c11a8067057e07f40f28f3882ef2f4c89b83591042135c113823511660ac41158177005625b2084c021039a2bac4928c0b06b2206415882bf066203442d880d91e5a2b1c19a82eb110605041ce87c8816f302c5e98359104202dc1798f2c816f2f4c89b83591042135c1138235124a0ac444d88d704c2000c0de822b009325b41d0802b0002053c1998339076e02da015c22717a644dc11a83591042135c72389011166239c44d88d7124a0ac40bd8ca1164a012405b802b02120ffa130c60f0382098202bc4010726000c0de8057074227e42bd8ab080af16041c989f517a644dc1ac882109ae089c11a8c0b05620c2402b857b1e2110060108a990c1e302c5e983591042070417982f19e5a09861138bd306b2208489b84d7046a183c1d08f108383089c5e99137046a0d6441084d7039a249460581c107660c1c61a8f2d134a0bc413043a1844e2f4c89b823506b2208426b8177130d0d563c989f6859305041648d0885e3162478842c98a5e25243f8896118661f2a130cbd3226e2494158896d07661c04466422798160d646b182f3072507963078f10839b008454c81cd17a6019c3db91370e6a3d3c1ac8e0d104224940f28a9d04c2089c06c8e5f05e2053c81b88fe844f2f4c89b873506b2208426b8f4f1c1a2494158889b1c8e08ac46b88e9120225b40bd82f10092053ca4441e597a60d64410913709ae3d3c706892518160ac46b182c90612038c44d8e47119224040f241cd97a60d6401080670f6e208489b84d71e9e38344928c0b056216b454c8a9d1136391c45988c9120209840bb8d6305920c240f2417797a60d6441085ad226e135c49282b108020732033c92518162f4c1ac82b102ee019c89b882109ae0e4c9c98b9b058a3cb411a889b1c8e235c46488e91202297c54b8e0d05e200fc1d080b70b1239d44b6822706aa2a2c782864d184d0e8601583a107ff3ab446642f186b20ac419a8e5f04b63ab2113c57507250736115896c82a332ec31d40678726019c437817700ca25a44928c0b17a60d6415882f105e62e6c0e68cbb0806200c402842515722b6c5548c6b0a8225b40a8864315a2114c3d4885f073a0ffc4668c350e46089c5c98e7688a72ae42a08167007204e481788230e4608d433a8b7919221c7c0fd8333067249e473b85d9093a1632212cbd31e9e0d64410913709ae302c1588f2d1c8e240444d88c9058a008449281e50112403a201c2f1152907361788a95006e0bcc3d5817700ca2f4c89b87230e2e32440e683c7952e1cd454842f186b22f4c7068177152d07f65e98359226e20842d682f1172105de033806518162f4c1ac913710421c8c0fe81770df61cac1c983c717363cb45c882f115190f1e43582bf05d62a8415186e115121fac3d18039078e415a178c4d7124a0d6415882f1080225b21c9c02115310c0e67f8cba83fb2f4c89b872300ca008452f839306061cac57287330042249460583590562339c1cf8167119a30d475481ff03f90c0e52f8bd3226e1c8c3ca83028727297c1c98bd306b2208489b84d70f6e249460582b1060a323c4b682c51e5a24848488151116626943288701067200fc44b42f18ca61ccc178439380ca0e4c5318541100a29821c9cbd306b2208489b84d700ce183c010892518162a641828c8f1e5a08d4788840111650bde3218aa283fb37dc4928abb15ba3a8405880b31cee07f439882f6860724941cf830282ef019c0328021124a302c5e9835905620e4c2018ae50e562adc56784250382208c5cd8a1f0b5616b40bb88b3080217b436a879b14f1100e033886b004224943ca83ff100620143838403276e0a6c29b8af708830c7c62844038f2a21ac57487071d1a33fa1c9c06710d600846058359057e0e4c0b38d63080610961798ae48727019c4358393078e0f1401c8cbb151214bc1fbc3f70c7d0e4e033886b084a0e4c42f87a1007219bc43581390a7d109603385f30bee32ec3d193b70a6e19d4032802119221c5ca288ae488071e5438c89b50dc242f2033c06517a6019a178c9251d421c0417844018b123aac0a78e5e87ff0e74181cf2911990bc673b8338845708d4928835480430084115427396ae069465440218b8e1ffc0108a8c80cf20641858d048043019c0108c0b17a60d6415882bf0662297c5488a9304e61b7478f8a8f1f3a20044fa860b05e23d745cd8a9502ce) (ReplayFast.packedGroup 6 0xa40c182d082bf0c549ec813500ae202c59081510276003c18a845d00720a6c1698561161e271c20390f11dd2167a049cb2102a204d418a80930536057c2998497091e025c27487f3080e0b4a0afc13b062a48ac2e5802905a6025c24a8f5f072a3202046c569011a0b4a0a8c135020e0544049d289007214b4049415186e20c541df8ce1068a081c10a82111e920b4c5a9809724e1041e1b8845908ba00e41df8ce1068a08445a940d380ae031440580d722ce034c049c8070ad21afc049849681a70c5402b80c51016019406980d70276118435f8c5705a648ac21e8b430d1e19b206bc0572512173403280c51016221417e831501ae019454e8807292e27944508b071019034e032880b062a025c04688070d7e034c581845903a6305c62b40d786e23012069c8070d7e15a48b38459064e074c60b9162818b015c17e800f062a202c1c380c500ca31a4069813b026a319c04b808d100e1afc06b923b0ad20b4401c84490cca041c0af83fb081a311c8fc8345043d035e2b08b0281a70c546338c6900ae0e1c17e83151016018406982d1020e035c41b81650b36092463f40d7870e0c54168800f00c2041c6238c69102201944058b4b104e09040c1840f03a60e7422c8b35100e15a435f91f9011e1254406842f138627046038bb30aca326a069cc69070e206418a80d3251205945938b4b0b260a4c1f7840e818b0e1c06b80c5070e015c00783151016319c1688097011a054422e923b1c861414248866908090546062831518ce02341c382d1026a04ec007805702a20bf430480390ad20d24224846108b20fec206815f03a6061c0b091f92176087e13c880d0ee61302062c0c5001e0c54408882702ca1c8c02b8151070e0bf463382d100c209245ec916d18fe13a4272880702ce202c8fc8d6d08da203422489c3139227046038b6b1766197464f8c1b29bd0316007805702a20e1c18a880b106e319c16880610b8a138c27384dd048a201ca6380c514322b045628ac3043e4c12062c38700ae0bf4007831510160314a63880d139227046968b6b176611b4224845903a6061c64f84a129be159430a851688db123c3798187085a074a122c45d091e1244047923b048a101640386f2848b061c6fa81d282a30e1c18a824480af003c18a805700ca05441c381e5048b219c06b8349106204ec122415185fa015c405815115f50c0e0e982d2855309945e74151801e0c540a0886f060614340a889c3069e48ac5e985310caa169c111c821153505460328cbd07da0914209835f282205420b2c3871ee20fd206bc8791ee20d2202bcaf905fa003c0a0805703ca0aa4013853102ca220c06b8b770b9a305415383150a1a27041118bb306e2103c167c39d263d035e0b2888303ca0aa4262805705fa003c15f83d90b4e14344e1822317a625a41988a9b099a035a100ca150d822aa206bca9d0c161c2c40e80bd151a47dc06b858e82cb0794154802700ae050417e800f062a059465e850d06e2088a0b2c31500ae07941548531040211b425489c509ba13ac0a092770c7e009c2578405091e1804659860d014205943c98df1001647520b2c2cf243e048422d869702ca074a257c31503ca0aa429889c5028218fc2e684dd09d60bf434e86d3251a1c5c8ff87d5024a105a100c315095207941548531028218fc4e284eb10160dc420983c10072144c10088088553015c0a082fd001e0aa4849835f22d90aa691583150a1a088c54e8a8b0a1a27045d98a97017a2a3482f883f10862a543b9839d1b56103c10a8bce844727045d98a9f153a30948268a8c80af0504154848912f2183c17e800f0a1a27045d98b2d00ae088c54e8d971752407a02bc141055214fc00782fd0c1e12244bc922b095e155401c852b0c7214344e18bd3062a325454d8ee50b4e00e440e87230e5612e44a1805716a616922aad22b01fa2bcc111c50d1382270c5248b2d176624942c08315056e2a747408ffd076645441118b1e8a7f0aa417e8141091225e4307800f153a0c5491584b1049e14344e08b2d1766270c492858114920adc740915107662c7c80f822380d22fcc81180a1116a00c45d0806111ae2404461802902ae088c382852186660cec06b8f168a2f0e7441e8eb1081d0aa618a880b0bd617bc01c84a90552034c5998a9a85530c542f585ef007212a40a085cd05fa003c4058a9d0a1a270c4e08bd3176636c441f87730a2e0d3c9158371103e45ac9da82a91cc5145e2588a488a1b2034266ca130d822a5a258c3bf068a099420744a9828214dc1cc9092893b060c0e9410797b2041a212c8070d7d0bf617e8424891314c42da8638886f050418a82d105a6063c0c381d322da10dc22c8531085a137431c430390de05041818b30848b10641228cbc88db0504441909324fa0e64209842319764cd422bc1250c19114e1af8cbc884b003c50943ff82820c5431d83ff138a17c42988039245631b2211c53724fa0e6405bc5f1016d07960a0800f062a21ec0f2881088071dcc58f44018282424a1ffc5f51ff50f3e3c18b4508461082062c69d0cda2bf205dc217041e031405d84b100510e86019811c87271bb485e431b8dda14dc6b88cbb132e2e0c15187a1007204e418d8c330c790c06151830086731b846bf4309970618843af8bbc86030c7c8db42f186ee30ac4d3883084c3))))) (q (q (q (ReplayFast.packedGroup 6 0x17a435f8489245610dc083816905a60b4404783ed092a3e441ca94b0808f0c5402b804f012e07940a082fd001e202c023837102a221bc04985a706be189421b91f90de62a746f0880d13822ecc06290ab054e103c1ce83c1108200e43b9932500bd03168fc880b0235024e0278057062a025c023837102a221bc0a082fd001e032c29880930c7220344e08bb3018a2a72065c04f03ca015c18a8097008e0dc40a8886f192a315a062c5cd0bea17c4a6f88430072085444840978282108c849404780ae013c0f2854b05fa003c044809724560314065880d13822cb40a5843702a221bc54e8321008e2edc740415183ca0504007831508a60ffa0a5c6230c520ffa065d22b0282003c18a869d23f2305c10884391d3a0cda062c2fd00ae013c0a08b9f152e292454e80cd1525025e027805702820bf400783150a622e7c04b86390b9a024c0f3880c812747e421e8092812f0bf402b804f03ca05042988b9f012e009c405854b001e0c5404485a709ce024c385834f197a47bc21b86f31f0a011a04bcaed14b22b7c0668af481271a748fc8c17091e1164108404f85fa0314049804f069e025c027922b001e0bf402b80c50126032c58781ed00ad035e3578ada812f0c2c04b40cb869e201c18591f9012f20344e18bd30445013e18a804f05a102364368cfe809f013c01380c500ae003c18a880b011a064c21e830308b210b458784d909220b4c04b83ed100a2212046c167009e015c062809305fa003c18a818702c202346d788070ac247e42e6830b1016201440689c11766035c06586f302a214cc4dd40cb892a123c04b85330195035e40689c3180e10bc27484db0e3e35b4a10865f16de3502046c31505a605840c38057100a052c005804f004a024c02b854b05fa003c18a808902be201c003834b01ae011c224808c81af202c2a58089043e011c2248569011e457437980d70e964f6a0afc54b011201ec588856908921184023411ba6122cfc676404f8126015c18a815f100a063c02781350c12390c04b82d2809f063c02b8093100a0c5402780a100c20b4401482410476060c2078211024a002413c8608809f063c0b280570126057c40280c50b86003c18a807b0c12390c282808f091e0b6408d8029048a03ec60b8439009d046e18a82d90126008c120823b0236103c13cc34b2669063e0b280c500ae024c0af880506160bf40078315011a201c2b4807b05a60b448b68061011e059c11d8249031e090408d849523f2103c1a5842f072a20341eb83ef138635b4a108c070cbe36820b2c05702be201406282fd001e0c54224846108b211740b2813b00520b4c24e82d082cb202c2a583150112084460b804702ca01ec01c83bf0826103c14d888482cb02840308164848b447c0c9415f80ae057c09d8029100a1a74062805705fa003c18a880b101a27045d98245153a221413c85cd10860e749964279811a118423f851b0de5091609a809300ae152c17e800f062a022436986df0542091420882790c1200e404683bf0892011a13cc45d011a0b44124924e848b0a8436982fd00ae1a7440689c1176627245b58093026a003c18a80890fae0fec3e88245011a1734304850b05a208ec38e8fb7068a42da122c7d10dbe1b4c2a5844908ba011c01c89cf040e31da0afc0c500ae0c54405815f08b211742428211014a029c03d8061007200a41498183081e1064a0883c50fae22120afc69d0126031402b82fd001e0c54405880d139227045b58bb3165a057c40288070ad201a416982d122da018411d8249031e090408d86f3081e10641a5839d0fa20b8c38c82b7216d057e18a85cd100a054606582cf01af104c3f2840e8197202c54e88850196210a049c0571016109418a809302a248ac02b80c5020e0b340af8211048a00e425882fd001e09e42e680d7100e0a6c207839d04ee0c9c19bd23500510c9e03280230d963f8489f85a3116e146c8fc8bef101909e6166922b062a0b4c8b692df10d109162fd833722d9057e02b80c500ca024c0a8922b020e0b342a582fd001e0c54044800b0296305c4038445091e057c10f827904890b3603d85ff0ad109e629685070bf9091629e80391a0e0a6c3ee8418843f47e440689c1165a2ecc4e48b6b138642dc0228a9c82bf2bcc2589289007214b48b3410780ca015c2a582fd001e0c54044880b0892118422c86bf0422305c0238af3020d054604980c51016019402b854b05fa003c18a8089004e054444280d7197a0dc40af844908c2116402382110d7e305a108c1d3086a02820afc0250ad24e548b488f282a3009c02b831510162c84299815106e22bcc25881072512123c27394dc82a3015c403853310162c8403280570a960bf4007831501120544050815f091e112422c82cd008d057e012916909b6139c2d141518a66202c59080650a96022458780470892123c26d84e71901011e8fc880d138627244e08b6b17662cb464f8047056e2c7c6d883b3008a407c28080d38002399a023ca51149e2f7c5064045924a0adc58f8db107663a047fe901f0a02399c0188047008a24044b68d9f067608a43824093818a202c032805705fa003c18a813b026a034c590815101261124230845908ba00e414d815f012e074c60b91f9101a27244e08b6b1766327c1088533064e13a468387ed080642da108d22b02cb) (q (ReplayFast.packedGroup 6 0xbc200bc01715360084547805d14be1ff454e894d189a278c5e98021002e171c40085cf06163fbc8cc882106ca0d9c54680210ffa005c02e85c713c62f4c1858821069e2924400860b12d2173c2c7858d0152132c1a38ce107aa03f403180b51136235a031c0210b8e005c18588010c16278c4a687ff057601c44b68063152501764a6801700ba2a6a031c5410ffa20042e380210b9e2a74031896513c619ec2af40638a821ff42e388010042173c54e8bd312d220842c7834f0152405c1a389e5073a334c4b380c080bb00844ef80211002450c00b87fd0ffe017432b8c5680bb1ffc549805d0ffa2a742e38801152e008400b830b0b9e1de4313835914922a4408a807c80bb28bc3fe801700420174400947b0ade003c0ef405d862e4084400802128f5005e00b82b7149201741578a2e802f005c3fe88010b8e00842e78a9d0ffe018c2bc89e50c16237c065856f153a173c2bc89e519a6182c08d806911be51ec54b8a9d020e025404386431525046e52f83a913e5041e19281488197200454587ff1526005c02e80cb0ffa2a7401085c71002173c3ff857913ca334c3218a911b4a2d8c0dd83828197292440085c70ffa00842e78a9d0ffe15e44f28cd3196d0306174855e817b0d8436c40639002171c30580bd002e1ff454e87ff1e36018a05ec8750ffa2a741ce83b305e22922031c7fd1002171c01085cf153a462c3ff80630123383c549406390ea20042e380210ffe51ec88b86e31d25014617b8aa48043171c40087ff0c16014401080171666018c392849f0042005c02880630e4a1ff40608b3317d63d542e38a9d10020abc27882ad1bd628c45198a0b147a1a7c0f185db034a0e748ec40638ffe01440108f55166635b400b88811002171c30580631b120e244188249152e070451782af11822dac38440638ffe01440108f55166635b400b8beb110220042e3860b0ffa2a741f58bed149237ac1d980bd2315008601081bd1746018c3fe85c700a22204400860b153a1ffc54580bd145e024415782ef0196346400a8bb91232247c4b688e10c86157c5488449126e01f2065c3232212340c874402180c6014440085c70ffa2a7405e8a9b145e284c08a8a49004251b2031c7fd00a2018c3ff80911b4a26c462b409180a2200400c86b7270d018e18b87252042077a028c8010b8e182c3fe8a9d00a22e8c52f83a900c62a6c0628a2f0122077c6d290e880c71ff454e85c7151a297c1d48801017a2e8c028801710e6018c54b8a2f10fe149c5098c031a3103161768eb919a61b1a048c87d0dd2318c287406390e6005c3fe8a9d1002171c30587ff19be01746788a4917d635b415b918b11be176c4f28aa91d7e2a9a028c05110024e1a028c801151601440488a970ffa2a745d187791002171c3058a5f151a29d41d490850d52113c4f28b451b26334c54a806303de369454d86c7145d01462e387fd153a20043ff8051063a031443e881715261ff454e8bc114be200454588010ffa2a742e38a1305ea1ffc54686dd209a27946698ccf16ae0aac3fb8442818b2a5c3618a9314be0ea43bc80c5142a069417a81e913162102062ca130ef2069417a8d912416475c4f28cd3199e229a049c12907cd01463fe8a9d10021ffc0288a970d8611c454982af153a1de4279809314c2283c52e844f05de09ca049c87f1425021e5668a67143621fc51b40519002171c30587fd153a1ffc00b8051010e024c5488a2f055e182c321896d13c602f44214093875225f45308a67141e29741578150810f046c56640639c1e431a028c87d002e00642e387fd153a20043ff86dd102e0bac0288b8d171e3314337841b0e46021c30380631bd60312043c13d002e171c3fe8801010e027c07b8c8d238a081422b40878016200432d80331cba4a0a031ca2f153a29249d280211232278c5f9875528fa4de43468d0e80a321f436e881705d61ff400b8a9d10021ffc4da80630e4601443ad808704ce014c7188619069637ac06293a51de228ba031c6dd10fa19b4031824119ae064429a800b087d021e4da816710fa1b7440b82eb002e00642e387fd153a20043ff80510ed21d7409e8191013e021c09192830c7629246f586070b4e024c062d3650189018e43e86dd184226d440b82eb002e1ff440087ff0cda1fac21f877300c6002c0c88247020e18646f580cb0189054622786430af9052e855811c823f009c5e341078ffa1ffc12382410c560d141df8a8080c71ffc03191fe81972a746f586071492032c5058a0f0042404a065c1ad147229a48168d20818b289456f8a87201a1ac4139409385d630744cf406380321adc43e8801002e1ff43b98035024204dc062809305d6204c065863f0f9a018c0838cc50cda26d4648871e820f005c3fe8a9d10fa18ec2d3811f100205440a58773020d05465188a1514c221c4556414b945a2a1c508887114b9047e51b82ad14ce286c1cb8ad4820f041c08dca39143a264c56f41079f1e2dac4f3817e8197202400c86b7026e2a742e685ef024a048c08f809f12b2181c524884913ca24446698ccf28fa1a44449868b1f1e213a049c13710fa02940498816818b04dc43e831d190a0294049c7d3024618fa047c7af1d46286a02fc2f91a71015e56e8a5714de3d2c511404f856e295a023c057100e0c5402b804f012e0504007880b008e) (ReplayFast.packedGroup 6 0x1c8c13d82f91095017e3ca837f10d602141ce808d220e203c0288537100a0194546805f14b2292c5228a4f0a820be43218d431a9e270c4e489c117a625b45b582b9057602d440e8fe50e461cfc64587e9111e1bb42288a0d05be09e205ac39d011a441c042805f10d62014525880f06fe02d4028405f86fe21ac042839d011a441c40780510a6e20140758ba900be4cec2d38a15212e214c65d40eb86fe21ac042839d011a441c4078051100a01945468541035202d62d38225002e031c0328a8d0a8214dc1ce886b0c8218dc7b98119249a32ec077885324b60cbc39180b5065a270c0758c0721ba0b62196c6771645089629b886b0c8218dc09e8cbb0b06496a0d4ca5f056e14dc33b82f91a722b54321870321922894503818f8dda2c02028c8050df6014202fcaad00be2982028c01700ca2a349c380890c1e20ec0c78051009e2aac5428a6f14ae2bc456985410d460d4c321886106b225b446188df0352069c03980711276260c4938cab06660cd4055832d11b2322c098822507c10cb647d888f1d5a10c2028c81500a218b40db40518cee01443218342836f06dc2b88a47109a3dea0dbcba92015063e98c82bc818f005c91080c714dd023643585f70a5e18dc042886b0bee255c850852f011a03cc31f408d8f2a01940c785c8810b005c042885b011a25e4402900e81d7270459689c31bd6394c2d0408d802e02340428803091a14bc3ca886b10b60dfc37b83f70fe10236042848d0a5e21ac42d82a31512160c09f863e810b005c1bf886b0f2a200c4028ae90e0e3a342fb85f90536023420a81b70e421c5c703821318660e1483b80eb010a0d6c1c4832c86b710042234085802e0214196840106d10216435831f06360214235835a836f005c43587950e0e2ba4746808d0bee0dfc401880500ca0e0c3a58713097a13d400581b7063e0e2618d8c508707005c14d886b276e1fac29b84410ded0dfe00b8b5110d61e543a3880505de0da67228a98817702ec38c43619faa4f8a1afc86b03250d6615b8fd686930194546415f82be28521a0c0711df10c162b59030857b005c54c424d853e093212dc84104b6444a020cfdb056a0c1201ec0410079034e1d1909507be234c59c8225057901165f982b701a6011219bc3a304b6184477543278d820742192c2b5112d0c8e8358520863b1a14344864d08a90c5e4038af886230dfc343430b8d4233b20cdc9cd114a270459689c3124a0e7c0cd422d8fd618a43f6419b856e0d4c6bc8e390666066c1a0415586c608b41578154860b15144b643038056468a17ec7cd0f9e220c3af8c1f177a170409f841524b218f20b8cf7f02e107f615181fc85ef3a0480c89b685e3044412f8f6285df14dc36f87e8846b1abc6aa40bb8e2e085410780bb007212b425b823485130a2464542e9976a2c2a173c53113890b76321878b0e710b6e1518d0884bb3d7c66b4251874e2c520e4d11b05720b82085c3190dce2d3207fc80515f103561a882b1127a24ec4888925058a0ccc9be825d021600fc06a8bf081b70d44158830513ca278c4f48911114224944528c8f058a2034199937d07ca40ec1f181c901b6094407f803f07a50b4e44c88dc859f193c44b42cd9566019456b409d863e3f5404e418183021b3c8c642ada09a28c2155c7930fd908861108310854f06a41d282e08203273445289c1165a0e9c08083e485271eec3be810387c6040c1f4414da1da1a14459814d206d0a264d588ba84f30c3435781a5101a2cbc87742738e762f5a136c13107d1099e17c83a904b61844624425b93d2229430e83e484a7005c56e424980622422122d2111e5e1e5c5cc4241863e263211dc537212639ac6c4422985463fd2111d2e5043f0ea411641ef923a3e2445d403d807a0b8a0f6c71923261fba0f4c0390a5e17c493e41a18f0206842ad416384da058a0f3d2470a1906ae214866c800b00140d541e585f229b20f1ce47167224244558f6883bf0c1c0ba8bbb1f19070e18f87ac83830b9c17241bb88be14b424b41ad8f860f9a0c9c1530e0d06463bf8b14831f13747034183a136131c458417f826e467c04f4171977a32e20b4c125231105968cf93e282c3335c77785670a71057e53b86b11549054687f8cd51ff1052600b8af08247008c42a411b918e22ca083c6af1421032e43d8bec80c71a9c083864b0ef2032c08d8cc300c626746fb8ccf135a401208dc6a713ca279c6678d2d2009041e325877912ee20fc4f289e3199e37dc34184f90799032e35387790196046c661806305ba37dc4ed89ad103a184c3df40638d4e018c0838111162a1de41e684690246276466788a1195a0b6c4064123903e2074072822909922ce208dc6a713c6279c5e98df71a5a20741e687bf0992186c29140cb820e1a9c031877912ba258c06588bb121620fc6a090a91c4a0eb44f181c317a637dc144881f045211a2083c6a700c6192c3bc884108c62d1448a842113ca278c4f384c909f2333c5e98df71a5a32b440f84690f821efc30d822907ba070c2398b728197192c6d488bb022217945a283cf08a9018e32587790196279c8128c3904b6018ca5640cb8ef234b45b587c104a632b2060c17106d241ca05ac9fd0aea2a8a054d0b119c102568fc8cec810f1cac40e407d8e661cc46454063a4d226b202ecaa10e1e288a010c8670786))) (q (q (ReplayFast.packedGroup 6 0x17446a04059855e0b1a01ec03d00b109461d28250866b254c19a8a4a849720bc419824b1c9e366422740e78a5e38245c5821701ce0dd42858fc50c790cee205871e83ff249475085ab0a921624459889703fe0cea275c02b28d91396206871689c7201c02b429d90f60a747b789c50a622ef221fc20f27ee4a4c21f86d689bb104c94944db9d563bd444b44d9a072393a268d0eb107e3e6442044cba8e200e42168e4e897b104c0f584bc8993418c89387170826103420592930072484c72441918f02064213ac7a504e90e4e1c98716830305040c0429d90f63fd441c829d1b11131e38b85630727102c01440bb819247fc05d407780ee0e4a259c87b084220e2120c2a3183e21e4120438b82821d9c43d838b0ed61394259439f818631bc07d8fd5081a11420c0c0130c6626cc0c08fe908b60e7a260c0130dce12621c5c29d04963fd2120c38b048112f62568249882608c62148e4e81b3175c2ea883d0f8a08c461c824901b112ee2058e4e897317349da44b7814a303431d44b58716026213ac4130e2d01de18086ed054609d403b879d00b512ce43d8d890c8112c60618450874f1aac35382b8860f0afc18383a6895f108472743ab8892113a12ecc450a6e1b7c12e426984d209dc116402787563d8a011c0270046115a256c41b084600a2254c4970a22430a0fec88303f90136004804c8943106c21189f1110625243f992931189127e9d38b42893b0324216844e893714bc214863c892b30042244239884230ba08ec239052a0472248cdd30071119e29b8d1c88ab1b8444182a3027230845f34437a45614d493e442b88563b4a1e2c66f0cda26d45af84e710563f1422a42718d922d9204ec439013204ec04e424d8d9e1e7c0d882990d361fb41e2866c840f1b8454087eb04ee09c41a241ab8c9620ec24481c10dc235d40d585cd02de384414c89e31bee10dc2338441086220ac014818b040e0932233c83708a2484424d84d90e1a1fb40fd8277069910de21b8449106e198490841ab8dc235d423380c3089206ac336840309ce393a233c6e1089e0e242208431035612fc23380290a06123e14f8a008913483c4188431242112160d2851e885f1104217447f802e042c17a447d928a439a217c43100511046004800703a505be217841100710576418882f08622ef2096c64503fe05bc0d3815c825704b40958b3a88e72a0c54b446d8e56438a235c64b0f0a2eaa234c66d0cea1b9c4da42f585f20bd415c44618f8213443e2428f827a108c31c40d981b20a3a05dd1270175018e393806287d7219c1f541eb804607aa22cc5810c19115e2c085c888ab16042e240078b02001a004c5810011114e2c084bc88a3168c546444f8b3e2a32224cb531519111ea3a8a8c888712d454644418b7a2a3221fc597151910de2ca8a8c8187030c54640c981922a32218c5bb151910be2ff8a8c885b17bc54644298bd62a32212c5e91519108e2dc8a8c884316dc546441b8b6a2a32209c4b9151910462fd8a8c881b12ec546440b89662a32113c4e3044d03161d480c480f30c6403c42df972e0b7a0d0c3b90341101e03993148593220c164440596aa0af202fcc9900bd100e370840a87432c441d043ff89c61ec21fdc87b19f50fde18c8828828b1b9c0a2405b8db6016a1f7d32f01d506ee36981ba85db0bb487a431b90da0c6a1f6c0330d250fae1c38b1887d31b343cc430990f60c221f0c6e720a103d636680f487bf009c65f40bf8d3a02fa1eed463029107960f281a88403080407543d58ea636da195c32b0579093e5a4824e875f0ebc15e43d3a4ce093a1e7cb0705790f3658480b4878b109c23e43a795420ae21cfc4391f250e5e2ce8a8c8713169454643859e862a321b0c43506c1005e00b89ee80bb005c02e4383802e1ae20f9c01703e50dfe00b86b486d3005c28e435f802e13b2194c01706510d6e00b87e686b3005c8074343802e4aba197c017065d0cb600b88868573005c511424f802e2b1a112c01714dd070600b888c836f005c57241a9802e2baa0cdc0171111046600b8a8481d7005c55540b5802e28fa046c0171409021600b880880cb005c37c405f802e2b4a02bc01715f9014600b8afa8093005c0248b4e809f2b0456f85a91f35012600b837f0f2a0194546886b100a021402f804f06be1c1c401808d009229bc5228a6714c20adc32186a10a8225b42b88919131e297429b8853248e283c0d281c080931e541bf886b100a021402f804f06be200c046870700ca2a3402b804914b22ab456a839f0a820be432180510e0614dc4298a248093012402bc0170f2a0dfc4358805010a017c027835f100602343838065151a2aac52b8ad30a820e7c321805110ba015a024c79506fe2014042805f009e0d7c401808d0df621ac383824f00ca2a3441d87b705f202d44e189c90336301c5e98b6b1496293c2a086430d4206dc29b8853141a069466d8981185213fc3c88049135102d617c8b231a860a6434e8dc51029023600b886b0e0e2b7456f8a6914a20be40cd8b2310ba533a02fc86b101d013e02788031525013e00b839d010a21ac402837f00ca2a3433b808d220e203c028853700be013c5558a6f14ae2b4c2a0864312da015c48c8ca5031e281202fc79506fe21ac042839d011a441c40780510a6e017c34e86a10fd21fc456a8a4f14ce) (ReplayFast.packedGroup 6 0x2be2084c37d106103c6907848908822f6204dd4a114a228e43c7884104ae2f6a049c30d039901065248a2f13fe0e8c06d9494803b2a445248a8b14261aec830400b857a002c049801d03da026c0208a9c8137310c3a4887721422e9c417809b1b0e05dc6c440ab8e3e114c12386bc8083297c0058093024207b400e8c43075e1bec3db90a10c0e37ac02089c1080901065d98b2d008252545f9891d0da22e1417088bf034e1a0433e86791d560b7a04dc87721fa04245a3404197662cb448e8ffd0f1d007654e8a5f001603c4049812103da0104303860f003a37ac54a8a49152628bc4ff93f506a21bd4045855b13ca020405580b10166069c26d809a83db21dc2108425049504864038093801621dc0498749188604848508ba7105e361c6c48421047a05de12386ef0e3e1af422941218016024c62183af0e9221dc090817700822a74005860713822ecc0f6904d151507b643b842121f905de591880d06b2391434e8537002612a43f441218016024c62183af0e921e4c38c81fb0242181c0f68877101a39140fb869d02ed07b64e1892514be37ac5248bc3145d04863c9874910ee418c2b18d891072484429a8be90daa07b2049c00b01e2024c54e40f198860eba049c1f9001603c485086070eb221dc72285370dbe0bbc3f98773024209ec1359495007227a428988a514be024c69141f9801603c43ac887704e103c654e800b1c8a14dc43b80f1080a27040fc8bb3084201047c5885083f327045d98c9703bb176c54540f1803a391400580410c0e37ac0fc80f103ba08e48638245952a1914548423987de2a8a078c4210a6e21dc419882f01e2307a0fcce45001607de369853710ee0d640fb801313322e1c24c845b0fd21d7c22241dd938627044928bb303ba36e20fbc6d30a6e0d640098999026e126422d8c790c8107765d9833505590106850800a803b310c005c2bd003a002c303880703ba37ac0208e2103ee2b8499d8a2683ef0ebc23889150fc101060ee83af003a140c020800b0472201c3a786e7048a2e641a7816714922a5c5498b0d0d4e27048398bb31d6a290a0eec5030082002c00e8239100e01fc34e86e705ea20344e08bb3165a31d478d9494803b010428182390e9e07e428381dd1be60c1400e84cb05a207dc79742d1a4220e0421e8585000e3aba11cca9d14be08e40ec4245906e1e5c3374239900e002a00ec74f0dce36b4122400b8082140c00583af018e11dc17a400b857a2a7400e8607001601042818a5f152e292448a82b715261b3403f8b99145e059c1a88c8f20e6304448687bd1811007600e8a9c83bb1d3c48287191b1211a40ee8f2e803b297c0058041003a140a102c3a9122907e6020874f0a0e140c3668603173210f49088245136a052a00ec4cb0e9e2a5c54585db0752210c48a89e51526228436686030a1a10f4122400b94be0104281860f00162a743038a95152e4aac5249025122a071c4f2801d0d82334c5098477196d002e54e800b03b34b541e781c6801701045b4860f0cee2a5c005844313ca2284286835907ee0762005c50300821b340058a970cee183c0ecd2ab003b2a545458a2f055e0ea40e3855b10821b044f289e313d2334c2a188a503b243dc038854f03aa001444b88db0039002e210837d199613cc11c8be5033233843b18bf5040a002c25f839680830af452f82f9008106260c482d08083297c54e804109c607e440689c117660d0678d8c5a85030f9c88683e483f3201c020c041153906260c48d8883ef488c6c4404180820af206ec69503ee07e40c48ef2803b0a0469580dd00390106020834114be0e4ca4a43419522297c0208a8b06820e4e4f288a10656350a1a0ca970e22064452482f91616270c4e08b2d056e2e84892834112d9082e230850e80830af40208a5e81d3313c4e040418a162a5c074832b15222a2c1058a2f002e2c2c4e189c913822dac5d9908520d20e4c0488a930d0620fc37e85570081142e54b80e90ef2082c5488a8b1526005c1c98b0b095f176c86a420b81d2082c1958a8b1a8a086a105c37d084208e41fa8757018612bc670890f085200e2074c2bd153a142c52f400986fa36242108a03041600240e980e88a174aac19581c68a0f0df46178d89041e052a281c50305790e4e21083928a07140c54e44ef85f235e21c9c507120a142c1c9842d08520e0406184ee8a07297c1d485028a0f1e9c3d285070a3710b401c4503952e39a442089e5114239142818d428a2f111c227450f9eae1f12285c4210a0e241425745078f4e1e9401c80c9089d0e4e59383928a0b201c72244af884212bc205840d242200a41d580c318dd132e3a784bd08421414265840b2421141621088368a07201c59444f389e608e2276ca95152e417c54540e9928a03a47d9433394ce2b3c56b84ed15a103c60788640864b0acc192414f86a20ac4605892518d625b464782c526fa0ccc2a480ab029e15ec44c88c9008513fe4768b0a8083154402044f98aee29f227ac40b0176114219ac5db14c2292c76c835107463c542c5833489e7030c5ec42ad92fa0ab2278caef0746295226fca731412296c6528aae87431144761844e8417082c26f83a1000d110e27984f114c100260058fb3001200cc72e83a08463110c11844f38bb6389a278caa7155213b61d4902485eb0bd49238224874b)) (q (ReplayFast.packedGroup 6 0x3dd475240bd829e03e40038003021204bc359800325ce270c60380bc829f2a4407c8109029e05441d7414f821203e40a7815180063dc461b8b27188e400c3779292829f001c07c810902a20cc40448b0b13822ecc8a08a13029e28ba0a8cb0b13822ecc4e18c0b0d660cc4044800307b2206450c8151146a0abc0ba814f0efe303c5d68737058505460978002829f2c2c4e08bb321d62cb44e488a31a5a270c60386b300060f6440c82af135605d40ef88bb20e60384495836f045e124c00f81d10f8e3b1c23c88a8825f011c7204109822a000a07cc00706bd03c62d3844e81573ad48a88e81056e0ecc191400980060ddc41b83f50962104c3899293200d001e54e80031eaa000c59980f900ae000c0038a97075e20344e18c07017a02aa003c00701f2000c43d80090de203c40958e2b0155001e00383af152e000c08a80aa800f000c1c383130312001a07cc003166603e44038108817b02f4548412b862a050440841098706000c43d8e4506b2050402392e713822ecc2768421021212e431d410980060ddc0a0887b084212cc17389c50ed614ac94981f081f3000c599880700e902ae54882e9015501d60018e4500ea0d62078cae315b60bec51040cb863e060205eca95145e045494f40ab952a30948124009800621ec0048c2a80eb0e2c14e40419666000a004c5c100062ccc43d80090211001e06580038006001c15e400396a2000a003c041000601d4689892901f21d644318007214235bc233819480eb0af40018b5101e2010400380030692219466c8d87015601d40018007075e28bc41d80bc81e3000c5a8804104c2000a055c74f03f2419c57f87a9047a02aa020c00300822d42074cc6b059e25b2020c041057901fe29b818e8083000c0038a2f107601d4020804900fe201452f862d01222a4c54b91eb14910106001880500ea03a40038003145e005c41d8e450c5a0d64020853701e2063c1f840f1800617dc74240e9800e000c51780171076428405ec805008318b40204099812225b203fc8650901010654a8a9304aa2a5a003c2bd0006001c5a88865008101365498a13152e445c58b8be0800f0134001883b00a2297c316886518860e3417c838f000e292415b8a95152213fc54b40759006000a026c805000501060c185c12135001e4ea886506920df44198d89047e280c85d834b0796001c026400380060af2005c8cf00e9000e54e8a5f00fe0ebc02080f1000603a43a4800b1c82380c0288a2f100e1b7c5cc866d02ce10e415783a9151e06ac549815113ca278c4f48c6b25ca069c48888a51aea016405e803b1cf501fe15e809901d20104078800b06622c4c03f4099808203c4074874900160d7c720805114921b7c5df8c2f02960f543368099042e10e4076836081e30af454e80030016014440381f50355000e020812b01d21d24005814f025e075c05a83af044a2a74524835100061b846ba828d173219b45878167031610e42018d63088e24340788bb312f5075e52f80e900821d24095814f025e002c5248f390dc22e646ba818b051a19b421c8b0f0806111c07885cd0c0e2a743db8db101b628ba097c74903ae01fc36f8d7708164e9c292891b025d04ae09582bc829f03a40208749029e01040748749017607dc28c932717e907de3a480bb24223d6c078414f886213d2078c0f1089e04be2208028825703a43db800b00a22a744038a5f025e2a741d4800b01d201040a780170e9202ec0288807153a0d7c3db8a8f15222a4c2028a2f138627041578c0718162ecc59682a705c62d5c8fa812b108e1dcc272912706c2131a095c9cd114a17342ea85d30bae04ac45a84c50af6233c9088075071231bc206803a825717542eb812a838f407c811412f951e297c549840507520be44e189c1139a2ecc59688a5149252546d88d7b18be0ed47268501008a22ec097414f8e9202ec1be8c2f069611042188d608083010415e4121951e284c4ff8a930d5e0e92020c0410242002c1af8e4100a22a7454a8807151e297c54991170356071c23f82fb0752278c509814f08ee28ba0e3ca9d06be01447208807152a2a3c52f89ff1526445c0d585d108fe071c35783a913ca278c4f48a131222334c6fb88a508ee28bc89a82af0c6202f481d81a70a923aac25188ff13ad06ae54790ff14bd01060058a9d152a03a4090835f00a2390440387b70356292452f8a9300820bec23b8a12835703a40908759001601444038a5f13fe2a4c0e381ab03db1abc509412f825e240c14041d9a9a22722090c121057907060e982d48243048454e41738c8a1cbc0b9865c8243297c09081c0825700c40958909050107065488a9313fe1a840e340e981d20af2078c431097503a60ec800b03822a74074874f03ae2e9c5b3882f002e03e434e81f90ee607b45328a2b074a03c452283911f2a091c13741ed801607040ec80e903f21dcc5b3869d03ae005c40689c11766048454e81ed074a07da0fcc74f105e2e9c07c87190e2e08f41e841ed9d76316a074ca5f0242015c54e81ed03f2005c074880c83f32a740908f1a83db048402b81d90016070454e81f903da174478d827c83db002c0908a9d1d7603a40f641f9a136110421891cc83ef34840788a4883b3076415e41ed94ca093c6a141d98242297c0ec8a9c839b1b041d24177a5565252090c8070016) (ReplayFast.packedGroup 6 0x4fc020405b81ca1cd405d87f70c8a192480f805b11a623f4496896f0b66007c101836d0766148474040e199121cd458589c317a6207c07289c117661acc3528e9915ce16ac070901119161bf448e88ba81c32c2c4e488a31a5a270c60386b304660a0c33187c7064e11e44af40bb81ca19740c282331e21027629b86d30fd1016e58a8191181e3b7201fc2bd0006016c01f809d151e2a4454d8a9718ae0d242d483af19110276241803f8006016c5178a9115362a5c333873514be00fc0488c571fee0d24509811514920ac489b89d911be201445e403f952228bc02d8a9706560bcc0018a9b145e199c52f87350c1e322458589c3139227046038bd312d200ac16088a31766227440f8a4906d604544018a1324062a7480e8ff703963c4459c8c8b0fea1fdc3238ff30d4a2c544aa81df094e00fc2f0859080b70af41d7800300b62a3c5178a911536014404e8a9d0692012440385a90e560c2c549409d80062a6c547848315261a8440689c3139227045e98b6b17662cb444e8e572276027202dc05b0579026665a8cad20a6097c7ed405b80b62a4404880991cc22a4c5178e45075e000c54d86a10c1e20344e1802b14920b0454a89c916d627045d9878b17a62274596809d01a22db41b58583084a1c2c05d80f081332a4402d8a93012228bc04c8109153a20140018a2f00b6024404c8a911526042454e8a9b00921cac43585370d420d6407085a7080218dc52f8cbb1f5a214c509410980061a8454d880d138627244e08bd316d62ecc596889d0f1604243fc80f901390426350880d0e5a270a04cca2f013227b207cc36b0e16038c5b840e180921cac5178359013233b2053c0c30b0602ea04ec9ab0e71026600b830712f22664180816911e101de0018a9a80eb14dc84b86411d1a02da02dc2bd1006201c51783af153a2a445fd80891c8a1b4c29b805b0f2601d4001846f153628bc3db8a1324061aec0a189c3139222846038bd31816228c44e901d1336251c0f1405b80062a2c7228a9b152209143958ff71426004c0dd805b14be0d8c1d48e790a9a1d5203ac0131332126422d83951b821112029c80506b1010e727840d075501061ba809c8043032424e80079f7e12b2001c00300823d5415e80410042310c003402180ea000c0208b33057a029c03b8a911426010c5178a95055e1aec03b83070006191454e88050042200c3168a8b14922a4c04c87fb034a04b444f8919131e44743438787080d010e03b8a13152201048508a951bd6010400180e10282022435d83af0f6e01dc1ec8645145e05d452482fb152603e400c8a750212010c47a891922a23a040ce80691d56027c483805300b2244c4c481730cbe11ec7b3404382ea19146038c0b02e6197c6b182c708660d5c08d8042821325b44618919121a3a0480a82c681f3000c0a0887b080214dc369823b1b120bf478440e180822a548508deb00ee00541d7883b008219145248c2513ea0bec4f5836915262a2c29b86d31875010615e8003008202ae097835e80830af4001804110f203843ac80f9021201dc0288a2f152a29244028807153a02ac50c82fb1581038602080a715f2201c02088050f6e0ebc03b881923f2047c37d8a2f1522284c0488a93055e3ce45918ff7240606941ed81df139241cc26a88a3226603843a2411f80ee048454e4109800621e403b8ba721fa067c5de40ab81562a7207cce37000502ae7ca8a48814f000c43c80a680ef000c03a887901f2090403b80ab1c820af207cc35f015701d405580030282090418f83fb02e102ae03a800306120da2053c15d0ec2307c2178c72813b4a4c20a4075857a001e001800710ce010403a809d014e04ac1ac40758006001c02083eb173a0c4c03a811f005101d60018007008244841898d1e8083000c0208f5501390106003809d1006010403a8a2f1076029c3168146814f20140034075800e0274020880500e9027607f800680130c5409d8061014d001e54e80f900060544003809d00120144026c8070099027600483af013a03e405580070006053c1f0842f021205144f288a1101a014440383ce828b4ed42e6844f1c9e38c48b281c3028a1302004c0ab013a002407c800702ce3b9a004c74f0006002421784310301059e0018e4107c21b9c0b3409d952e062404e83af03062a543bb81cd14250626003809d01560ebc0c48e4103a20f3c78d83a483a31d3c3668f3d0c062e643d2843d087226d4229871e83130ebc055874f000e027479c8a3514320f4c52682af034227443528343139227041e28b6b17662cb480f88bf12a2053c23786cd1582477c75d806f0639027604e8007075e060c18b92d5160e0e920c1c007151d0276055874f000603e4003814f07c21b9c0098d750cda027421c843515f1059e2178166830310fc20981ea82cf12d479740bd885612c2055ca970156001c55f80f9000602f402384f8817b02ac05e8a4f0766001c1d78915062e2b32055c00301f202ac0a8c047029f001c72040ab800e02f47738007017a0ebc58580f9011237ac4e189c117662cb40a78151037a2c2c4e189c1165a2ecc492914121d6407c58a88bf11a623bc0558a4882a327045d98c251795053e5268af9203e0ecc58f854b008902f654b800301f2001c097814f017a2b3c003855d075e04241c18a1b25ce35044e492ad16d6)))) (q (q (ReplayFast.packedGroup 6 0x1b2401c809900fe201c083815d018612c4232869b1596058c1a6415d8d921da41168269052a09940ae834482971b242978429020e047609184ac822f090c08e4107889e393c061849e81332e1c40386c9013200e40d8824d12fe1da4232842309610266364852f0852026424784ac81331b2426c844f01861da2040cb8700fe1b2429b83e901022c3c09181fb095a00a414784b1010710a425f40818a6e1b244cc801308be126401c81b1049a0a6433581f280ff01fc010c3c1004101fe44186c9170e020409f807e8103220c3648b87008201fe3b487e90fd614d44f840419106108c1ba849b092100ae44181fd242608a2011ca9d145e01dc02081cb0036008c01f93a506b2391404486c90c1e14dc015874704ea033c155824d053e00e4256842d171100ae524802b1276278c52f8a9507462f6c1f28d210f122fcc13d80830ee643149324041900e006a011c02300ed00c62b881688047201c01f82030046391200dc01b0579007e157848480372a7451781cb007e010400d801f152601dc30787b714be2a2c54a803101260d645098bf70a6e1b7c03f8999002610a4288815b051e123c014403186c6270c4e489c1139a2f4c6058b6b1766229458d8c87125e4164368871109ae00c4788890901c6037c162912305660ad43578098803f2a4c03b81cb003601042a5860f14be27fc88b8a9506c6007c53a86ad101a35044e489c1139a2dac5d988a513421b445d88f62803f109429b83a90102444a00dca93039600fc00f8041020e01dc32b86fb097a183c3db8a5f1516006c049835917ee01fc509401b8036270a083c747014e109422785a70836108c25684c7041e1dcc0a5834d069e0e748898403033d0106549803f0396007c0c0804103c607e408389c916d6045c11a9450822f057c08b41f9803e072c0f18359110625e40a08401085210b425683df007107d65098a950d5e07d440641818e8e12f494981f923fe127420d81810959078e00f81cb007e08ec0f18368808307f437080412426108c3b484a083c71094441814124fa18ec29a852f095a484c9498f7c803f2a7415e801f1c8a007c0e5803f0a6e1b7c0f18077145e4e9401f8a49005624ec4f1835914be0e8c7758d2107c617343b9827b051e130a0f1c077007e008c1018a2e8047220c29b89e306b225e420085cd084612b441f87690ee63d9200fc7b703c6008c0ba801f037a067a011c023145d0206040809b8b4e0a42011c02303c6072c2a5860f149200ac4f188510056278c48c82b10c0e2fcc7fe89ab1ec5008e0f1820d101a1bec3db8a490056246449d89e3004629a44d5809a841b270c450802b128e29120f1ca2f00ee00fc0e5823b041a220c212823d047e203434e836914920504015863b13c6108c25682a107661da40f1423f938627240158b6b14a2283411a8a52847b072c01f823d0ed2108c09f91c4847b0a8c01f86e10396220c85e8a8104ee23c41b4423b9106109484b823b08461da2106c1cb007e1d1c11d823d147228a451686ad101a2704596820d13c2282a106c6e1041908f603b803f03961d1c11d820d0d3a203410189c2841b1d1c1068e8a8477220c212909708ce0a8425642078d5e057e3568a1081df1da407791c4820f20340af8a930ae2041a020c2a303fa220c90982070ed204fc24d8040825b1d1c09641cb8906072a119c5ab103907ee1aa89b51d99072e15e8a9d0f6e00fc32b81fb046608ea0cfc1cb033d08ee5178077151e2a4c52f8a1306c6024c35789c3138227343858bd3176622942d885af0c22187494b8e11221e2692119ca9d03f61edc5178a9314261abc40689c91382228c5d98b2d151e44ec50986af00ee0f642bd857725ca32744d580c111762ebc89441fb857a2a7454781fb14be28bc03b8a9306c60ea410f826704b619e4385422f80ee080e0158a4883f704540fb41f9814e3abc38c8717098e139410a841306ea31520fbca2f149201dc0158a931386008c40641f593922dac11a41f1a10a365c0c841e39a6a1faa011c02b12320c0c33c91508007000c01141df8006115a0ebc0030641013e001804e83a3000c1ee41cd80062b620e5c0030a75070e0018c56833f000c194419d80064b2a0cdc003293506260019422830b000c19641838006066a0a4c003029105d60018a4082e7000c576417180062b7a0b7c00315e905a60018a8682cf000c556415d80060e6a0a8c0030edd053e0018a248207040c136401b97a6321c58d84d7138227345d988a520b21c443688b15117625c446c87430036443c2ba8130828f1cfc0a2c5af19d9050e053834719c24a4c0b78413071100462bb8010820b1a8440689c1176627245b59119138634c43218c0717a604ec4e688a5028604141d68d4f112a0a020a1c6a10c861e2c88c82dd00620d9c4848d510e1504ee3a0881f04661972097c6a1101a27045d989c916d6270c097835d07e504be5e98b7f0d42190c3c58d310e7239f482d412d910647fc3f487eb0a5e36ea095c80d13822ecc0f78c8b02430d9c1f9411f9916128c47d825881b71cec2d58cec81ab1274069c275067d007e0018a7114b24f44158835101b634847758bf301aa2f6c5d883e504ae1f0c481828b0036007c81d8f1301a5046e38c83c90fd6099415240cf8f261c643698537013a1fb406791928213220c70b80b681e3) (q (ReplayFast.packedGroup 6 0xa22033c099100a027c2a5833100aa0f643538b0d01b6270c4e489c117a634b44518b6b165a3d3c5b680670146289c22581a516720abc1708933129e04341de8935005e37e41d88689011a0c72051cb0d13862f4c5b68f4f13822ecc35380db0ef21a9441f85e1193a2cea033c80500ce2a72049c2af16721a9c049801e80cf06f458689c317a62db435380db07b22c344e18bd31e9e27045d989c91a5a019a04fca930022109404c8349066201541ec86a7161a27244e08b6b165a027404f8a2708960694157933b00d2043449a88590d11027e58689c1176627245b586a70a96183c3bc89151a82044497284fd02d5027608a809980aa2a4c586807d80fa270a036c9d1161a2872033c6a70ef243ac015405d893a092401c405580062a5a008c05d0022074200fce47116623a402a401180ba000c1ec89ed003e004451a8ac1158a093c50c91df13f62c34157806701824cec4e189c9138203e45e98b6b165a0b94036806b126a336c70a864d112e22cc39d881d099e4872008c3d9003e03fc2bd801080ab05ec02a88968127069c70a82e500da1df202ecaf900ba007c4028175060e053c0018171036a27245b58173055e270459681a505ca01a41d38a9d039a350434485cd10b20672046c4750f89017657c801f07b20224402801180ba000c54e8011146a3aec5608ac5049e28648ef8d41036a245415780c100de04444e489c1077203e45b58bb30d1213f47d080db1ec5004602e800300223bf41e68a39147a15b46a092e7122a272404689c08023017400880990ada024a04cca1d055e274436081a101f227040608bb31ca2450459d873b0289024e02e8003074e06d43bc8915139227046a0808d9a5a2dac5d985d50bae1de42bb861521f6036445f81a512a20c72008c05d00062b6c51081b50d5e0abc0d2933b1392270406083bb0772228c5b58bb309fa22fc5d788ad0022073a00fc0ff003d00ae59c8e3f09a21f1200fc11500062a741d7802b003e06240b8891502e500ae1d78003147228f40668a28803f000c54e8a491e360c0a001c3af0005006e5e98f511c9a0b72001c2bd0006200c00d8359003639140018349009228bc00f801b011a00ac049803e811b297c45e8a95055e02344e18f5d1525024e587853710d6063c20185f7027a18fa046ca930107024c50940518b522a3a01ac7691c3200a200fc003145e00fc00d809901d6014440183490a8201240db82af04a63d7448c8035011a15cc00f811906360ae201ac253009206dc1a4808302321f8c15c86e100690266015801b0006022e1ac8e45010705044368537080225e44d78c330bee32ec24691fa806b0a8c478831f05921232015caf900372014001ca9d057a00ac01a8003003601dc33b803f0cae020645e8a2f1516297c04182af0bb6087c73c83a9122231240ab8e8f037d00ae54e803506b2020400d80350006072c01f802b03f60af403b81411106391454a909312f2169c2e688bd145e2a2c157808b13c642143b9809d0e46028c4a0408b97a625a44b6881d0dfe1632040c03500362a7403b81dd145e13ac524407d845e28ba01ac80700070af40018081003628bc54e80771526297c45e80c480072a745178a9301322a4c03b8a2f039600fc01a80810036297c05e86df0a6e000c03e836313ea087c1d486790116210203ec07d1019000e2fa813700f6004c31c800302b63cdc04f4035953a00d451740f194ba283c53586ad03b23e1a01aca93006a0266040807714ea020c35688d4806b28bc0e5803f010202645498035033e02f61118a5e806b01dc01a8a5f13ea2a541b183a90116324a01ac6df0a6e1d1c01a91ff24721c5c3f680390a12078424b407d938627044e68bd3176622945b68c8716361b440f785a70b561c8c03e8c8b152a443c91c8129016e18e204cc1cb00360204044846f0a96183c549807714be15fc062821f12d615242a381a7111d020e4a38a5e81032a740418e450106020400d81cb01320f041b485f50272220c03d927d0c76049c29a80ed03bd026603b80830102072c01f8369110605040f4829b1ba636341a78c211efe1a742d3870a812f01fc04b4083839600fc040801b01062a4c0e5807f007e11544418a8b03ea284c2ed87470d5e215c177408395261b7c0968082812f1b7c4418023013203c400a8097017a484c1fe8ee881e3008c36f85371106125c0ad845d03be00e414d80f0817b220c4bc81411ba602da04cc023110607f4151899703be04fc30080f0810704540fa4081857a07dc54e407f8272220c29b85f50c7d00d636f8c3c804714dc44190930c6e04fc05b87690536119a00dc2bd007e006c36481cb00460204041842d0192057c064842d006a00fc03f8537093a106c21184ad0ed20e2404c8015019e03d425f40998d920a7c0c582ab116e19c2041c0810d922e1c0418099084612b43b4814b02ba00e204cc08301321b24214810681072e1c3648537023a14dc5c386c9017a005407a8b0f03f6048c01480c30962020c22740bd970e045c01c824d0e521d1c3b4875b0179045e8f98429046206bc1d5408180fe1b24040842d0192045c0afc49d0712108c24f4117826e032421680350d9214dc1f4828f0c721da420d84ad022e0aac25f838881031b245c38081029600e404c8423095a1da40aec2950fd618bc3f64099970e) (ReplayFast.packedGroup 6 0x278c0ff937a805b000452f87b70cae1bec61f80670105007e1d189c31382273400f8bd31766229487188f71f1200b41da90d309ae2cea033c3a31386273400f8bd3114a438c03388f68037005400d807d15c2296c53984fb15dd01f6549801b00e300543038a5f002e195c48a8a55079e01c200dca9d1526021400a86070102183c2a5842500fa0234356809913a624e453a80150c0e14dc5248a5f06a6006c47b409997662cb4a4a93790cf213bc056407d8002020400a8607002e1d1c61f809913ca334c03e4099884a152c30794951b722fcc3b9878d09ca1c6438b8f630816104c07e80392432082425685170051023600a80170cae20344e489c116d62ecc428808d0c9632b4829878b05e102369e08a5300e229aa040ca9d002a0204303809d0d5e023404c8a12813b390440689c1165a01f404cc001002e042c1af408d8002005404086ad14ba291c53d80bf06a604cc12d408194a229a4a508ac106a60cdc30b8fee802b005454e4073800248ac5e24023a60e000200ac0151c8a000400a804706b100560468b0700020264046869d002e0ce40498047002a0114011853700e6056c24c808103be19ac07b939a8133023404c8b068137035c51040998002023400b8339012608ec0554093840e29fc3628a1c811b292440689c11766023478d8b1e811b000440689c1165a005c19c807c8103220c36f853708ce0bbc24b829b17a101f65498c2517f101ce36f807f025901c648a880d1a72270c4e089cd003e2f4c5d988a521c6414c033d0d309ae269202ac353101a34e44e189c1003e0cdc5e98bb316fe438c826873f1e21007e1d18d4e802f02145488a9d002e2a4a00dc09b07c9005e03b8055002e152c350880d138627244e08bd316d62ecc5968b7f003e006c01f40178c0e294452286a1002e20344e58279138627244e08d4f16d62ecc08782dc80ab0154548403f87660adc5d98b2d007e36c202aca9d00aa2a4a01fcffd17e600fa02ac0450c1e152c350880d139227045b58bb3165a3acc524812f184a0adc0e340458156000201fd01f1ec500ae391872b23fe1fba00fc02d025e3e246c282b7076645440228c6b05ed005e0eb8a5114b6293c3db810480070afc000c3af000201c454e4001807e195c00b808d01d620ec00181a90002089405a814900ce19dc1ad81971d7224446698155204e24ec49c8bd317662c6c6438f4f11721bf439d80e31675005e517807700ce200c54e80730002005c02a801f005624ec4f183a910821ef4814402b803e023402a80730002005c01f865700ce19dc5e98c8716363d3c39d87b901020d8c1d48267127e3c4200fc055005601cc1b18001002e203438589c3138227342d68bd3176622947a78bb10dfa007a015c07d0002005c40689c317a601cc02a90bf06c61c2c58d8723139a22944e08bb30b4e019c5d886fd00562a5406a8a8e80fb000400b807d10190236403806680e3200c033c2bd00ee2a4c0388a2f00e60d8c0008017007e195c1a480550d4e47b406d870b138627244e089cd0b5a2f4c6058d2d16d62cb44528f4f1636453417682af00ce02346358f03034a122a046c22b029901ce0008a5e80e30af40018001002e00fc32b807102de290c5708aef14e61a9c8f68363055e270c4e489c1139a0404385907301f22f4c6968b6b165a22947a78b1b054e1cec03388b3167238544738b1502f606940d98fae80e3000452f80551526000400b820480cf2d7414980df1671000600082bc807b00bc01e84dd03d500f60178373106900be2128384800300f403b83af000100b61db905a800300b41ac8a2f153a0004033802d0006015428689c313822f4c5d98f4f16da027c0388200800328bc54e8055005e05040338001007e00b4001850d138627244e08bd31a5a2ecc5968f4f055e26ac8758073151622e458a8a130d8203e459c84c50e76484c67685a7099e1efc3b992ab09920e7c7f1407380064fba033c067005a0d62033c02d00cd01c684281f10f7208cc59c4067800200fc01780cb1c89016670e8a8e807b200c000402f95f200b6403800080573d3c72b9141162a3d4c59c401f8d4a036c59d400180ee0ebc51780011525004602e820f095900060338099066200fc32b805500220f643538b0d138627244e08bd3181625a45b58b2d1e9e00ac06d8b6d0146322c459807312aa00bc2a08825064a03a4804896d005a129400088b3064a226c4648e4711d22ce4499817b003e01c401e8058805f2c344e18bd31e9e1a9c06d8b6d18162ce449988b307b2183c19880a313822cb44e48b6b114634b455782af1c2a31ac7559009017a2a9c2b580fd012606944538689077a00bc6fc83b1011a02ba049c2af1136232472388e9167224cc465817b01260164799803d807a3e5c1de40738056004404c806700aa028c3b98775017a150458689c317a62db435380db1e9e27045968b3911661df404e807310de0f0c3838153143e0abc252896c80e7289c039844a817b2abc553886f0786064a057cb1504fe082a016c541005a17740578f3a80570d2454e802b00aa2c340338779142601bc545402b8692004402a8a9d037a2c344e18bd31e9e27045d989c91a5a302c353860f07b21de464e899b00561cec676928b0f7d019e0338a92813f0abc40680db0d4a03e44e189c117a62ecc5968f4f21d6))) (q (q (ReplayFast.packedGroup 6 0x13a44cc8427007e002402a931914be37c4254880d0c720ea43f689cd025209ec68b40479522091405d404588a2017420580a8804b00fc01640198002029c00c400f953a003c241802c801f1edc0074019842e31bc858874b0675003e00481bd14be2a4454782f91a8604144e08a931766201c6268a8a80130004002837100b61ecc0078045008e00640a083151c8a0294026800100f60dc43d98019062a325401280091fc630b4032405b800a003c011805f00b601da02fc001062a0dc41a48bcd0786400c62382a905b2103c03081350821016e007802300b62a5c0018a13153a2a4438a80e080b7008c022860f001e0f641c18a13153a2a4438a8a9713a2322439a89c3139227046038bd3124a34b45d98b2d103e000c875805a80470454002400f801e019c00c8001000a0dc47208e450282220c0118dd300f607a2007c001000a0c541b8800f05b6390200ec00106e2050a002c0052632017c00e80530002003c0ca801c80e707943599232803b001400e931880d31a9c925401d803a017e38a8004801300040a083d5182e00241088fe319c9007600e8bfb0002003c7228807003b01a402f807706d201a402f8e45000a011403482eb00e62a7400e8a93152e018e0318a9480e700040c6814100e61d4433a84e109ce10ec31c81c1016e084c0be4069803a070a02fc0010dce35fa01fc0010daa469c04585830139007600e803e80ab00044cc86ed00f100fe98c8004806f1c5c38c811b0816104c5ad9272803b01dc0008005003a00dc01f8e2a809f10a428d4037803a00dc1ac403f808e391201bc001003a003c722401d80020114441800505d60074715833d008e050400c80a500f607a414d8419082e0d3c915839d044e3dfa00ec045000a0bac00e82ff13e90076000814111e20b6c00e812507ae48ac29a83991efd0076000843705b5006e36f871a800b001403b40158306320c0b04005800a005200bca970e4e2a5200ac01b1c89001600a8803000a013c01b850d13822ecc00b89c317a605dc0cd4017800a007401b80170a1900760008015003a1b341ea8005009e181c01b850d13822cb401f872300a900fe0008015003a1b34301866f087a10e40c3802919a2111c9f18a4900d232ba01bc001002a007423b8bfa803b00544018005009e0074395803e803b013c002801b011a27045d9807d00360014027808d013200741c1805f0e6a00da04cc005009e00fe01f808d8656203200ec00522d61c8c00d804f030a00544e189c117a62cb463885a715f2183c046801d09bd023600086db00260c6406e84b70e3204dc92a4055800a013c286803f8432270a01bc00514aa00140278aef15a229b455484f100a900ce23e8000802f2a7400b8a48803b377401f40179d322a5a002c015100600545fd80330e460054046804f0c0e005c29b8807003a00dc45e80150cee297c54a8a4921c60adc425848713b2274c46180b319a6228432886531c9637e440681c5000900de00b8537009e023400a8033100e1c8c01b80990ed100de52f8a49006e438c4ec8cd3114244942a98238803b1d1c00e85830e46026614785cd006f297c5249183153900ce00a8bfb002a005c027808d019e14dc3698807006600ec00e803680773d7c00040378c0e1cac52f80991492169c4258a9d04f6331c23140338002005c00a88070112013c04680cf0c0e14dc30786d3013e2c3c68a8ea907d200a40c380d10076028c45e80330b4e297c54a8a49006e0d4c15b8487174a3fac05886510ca60b4c098403794be2a545248353056e23dc4ec89d311be248c5be4033800204f40e9863900660a943f68b87233e02e405082cb01f500ce01b803308b1028e25684470741027e00e872b095a026600a8a5f013e18e409b8098813f10b404ccb870fda09ec4258a48811b005c00a86d3011a02645fd809d800214dc23b8319002620b424c84e902a10266000808d002e00542c191a717f5023600b801517f6022e00085370da60c64009899924da06ec22d808b03a605fa045cb8711c600e203eca5f153a29246798a8a803b297c00e8a9c809f000400a804717f5006e4038014802f0c5c00ac077002a005c000807d003611dc524804f1525020e59c910a8037006c02b807d101a270c5e98a5f14922a4447c8a9680fb01f400ac195002901f600a806700a5007e43585370dda266400988530932109c65d8c58803701dc00b800100361a7400f807d0002007c00d8477010307b4549407d8fb2024a00dc01b002d01c600086e10fb1013e5098ea7056e4cea00dc015032a000400d801f002a012436f8477009e01c45498015069222f454a8a5f1a86270c7ae82b7149101c629b886b069217cc2948bc907fe03cc0ef404f8002007c23b801b002a0d2440689c317a6013c4e08b2d12962922033c0470001007e00a80490e56006c00f886b00ce1a748fc8b370a6e35c465d80710d42294453490e306a62774452863f02520fe41f240718a6e21ac024872b149e299c871835313ba229431f8129043a0f92033cf7b002a012400d872b0431007e00a8349003e00b654886a11525007e395880d19da270c2d48bd314ca11b4526401b802a0114402808a802f0d64402801580ee2a745498071153a2a4c00a86070036005c52f8a49005a007c406809913a624e487188f7152a4fd486985ad056e) (ReplayFast.packedGroup 6 0x11cc01880d501922f8c0034037802e01c4001801100fa06f400683490016183c0048a5f15162a4454e8bc105f2350c67689c31382301c5e98bb3165a072440f8b7510821c444c8819109a6239401b86628007002c006860f0012000402b804d0006005c52f92471516284c549850d138627245e98d2d00de15c43bd8b7a80bb2a4c0318a9c807715c44af400380ae013400481bd00da00ec001931919d900ee036803a80af00040338056809b00240008071248e01e4026870b0016079c4e488a301122a2c2b8805c80f30004004807103ce0d245098a9d001600045458a931e3601ba038c04900db002c0438e44802f000454b400b900e002c000801700cf2ca40438068802f00040048017248e20344e08bb3152e20140334017802e002c004808b069e39bc40f4017900e000400b806d00d301a404d406d900a00240008a97002e491c40689c11766019e52f8a930fbe2a7202ec23714be2a5c5098a9306ce1cec0418ccc809b0024923800d0c1e000404485ab0b5a297c40d8a9714260f3c6a1873d050e273444d88a511ba040a00bc0050002002c3918011002a021c033804d0cea10ec9d3805d216a005a005c8070015000e0008057001216ac2d68a5f152e2a44202809115260be44e189c9138233046038bd31a5a2dac596813b089a2ce400182510391012600083c6807700041a481c2801b0c5c00640318e46034c239400d95f236f40068009248e000401889e5114201b454b403180120004007c34114bd003600580871c81002e40281c300030024002800b0092003401d800f10d620140b38001006100ee002800d00e2002c0248009001e21ac401800101260262000c53700022c3c3b48045007604f403c864101da3eca04cc00b1076003c43588050c5a200c0248009001a01c49238349101a270c4e48b6b1bee2f4c00283311c8a297c5498a9500021f6c0ea864b1eba1c8c3b482bb103a207c06885ab06ca047a007c00f15f1000612e8000811f30fc000408b8f660002043c477000101f620f800080f7400c0004079a1ce0002033cc95000101960dc800080c30f54000405f99a2000202ec1d30001016e08980008097012c000400380064daa02cc7d90001013689c8000808f49b40004045a162000201fc917000100ee0308000806f000c0bc402785ae0002012c3790001007e1bd800080330dc40004015831a0002008c3190001003603b800b10762014316880300920d24004800d248e47e43958d6d164602544e189c90b5616b4603896d16d6284c5488a93152a4b948678d1b0576306420e816c801b002c0068805003e3912006c00d00ed003e402800a801b002c401800b009200241a4872b00b2076c4ec400b953a002c0078071001a1414049400d80161414006800b001e01c40049247101a27045968bb313922dac52f8a1314ea2a4c5e0891d193a06949048b570fee0aec188400d8002002c002800f00e2002400686c91ebe00447548d15002a061c25693a7008a0e842588494802300043a3876906f6030c03090e71f6500360058e45000a002c00780710012491c40689c11766003400888410ee627fc2b1802e8023183c923880d13822ecc4e48b6b0a9600141ce93370022522c64b80f125ae11ac08880268023029c7df802e801b3904005ca9d00020014004800f003214dc00684770102002a006c0010dbe11dc01d83e9161e42c4014806121ce00340088793033100460008b0f21621b7c01d819900021d1c79883d51729002e0008011001e11dc0049247101a27045d9800b14be086c545400b800200240078477248e20344e08b2d17660044044854b100e297c509800b1525004600c8005001e1b7c01d8011095a011200cca9d15f2000400c800f08ee3adc50940198002003c0028009003211dc923880d13822ecc0d540198002060c23b80110e8e0064053801b006e074c0b291fe8023000436f8b0f1ebe42c401480c300c2439c0cc400f80ee2a74004800f009a023c923880d139a22944e08bb313922dac4e18bd3004a183c00880470e1633b411b85051522002452f8a93123a00fa023c009011216b452f85ab15222dd448e889b19160ea462488dd108204c40d64011811e0024923880d13862f4c002804700221c2a023c08f0012491c40689c317a6301c30780050b4e01143958047103d0136007804d153a002402d8807248e297c5098a91151612bc7c6400b834a247464e8f8907523fe487788b50576002a02dc00900aa47e49238a5f15262c8c676870b06ce270c4e489c1046e2dac5d9891d05ba2a4202ad1f914be16ac5098a91248e2a4c4e58159025501160228000809b00940078a9d0012491c02686d300b601546768723019e1caa02dca130d762a4202ac5a70012297c1d485370c1e20344e189c1139a301c5d988a5189221042e687730c720a3c09483e507ce206c13d87ed0b06011a026d247000a47e459189c317a601344108011810e0d3c0538ce100220d2a026c0010b4e485c022c0a7008900960128a9c807f0d9c16e40258012003c2419247164627045d98a5f189247e459189c313922dac5e98a1315222a3c54989cb028e068c6da400f80ee003c54e81bd0f6e0024722931914be201c54881051525003e0078025153a1bb429b8013093226642138c7900021bb418c8013105a469c01485370932)) (q (ReplayFast.packedGroup 5 0x2c0028015001a009c008800100061a742d389f50aea2a2c0078d7507da02dc077400f80160054001869d001a19cc21c843d004e017c201400d80061a740028025003e00d2003c0010006002c002803f012601a40088007012e0d62003c0050032000c34e8001004200343b48033003612842248006801b04fc020400b805a000e00480770016000c00080c70002001401f8e2a801700045fd800f00160032007ca9d010a002c40689cd114a27045d9800f002615e42f085df152e036c52f81210dfa005c5e08914802f4cdc1428b3a8027003c0058003000a00fc40689c117662a5c5498f1b0d4a245487583bb002622fa007c00b101a27045d9800f000a000c01e80108027284c00089f5101a270459689c916d64b945f08e150d12193444b806b0cfd003602e8a9680170034005880d13822ecc54e8bc127e9003600580010006023c3a38005065e0da436f8b0f0036018402280650051002e0018005007e002c000800506be0da41ac80970301000e03b800117f6000a003cce1009e113a001c00100a6001c001800b800238ac54e81f51525001e0e1800106b2001c006800300020884009870b012a08dc59189c313822ecc4e48b6b14be0d9c5488a9300162a72009c0551539003600280a7002200bc0128f5a800f000c00380011c562c8a003c0050032000c008810911060034003800113862f4c40e801300fe14dc8ff8039005618fc07382970812012a009c00106d10046000835e801b001400e80010b4e01444fa888300ea3812005c91d05b9000e00180098002014a001c1c3004606f43db800113ea297c54e8a9100062a4a003c3bf042a01ea001c30f0209000603b800100061a74003800300020caa003c0590999000e006860f0012000c00b801114be350c4e189c917a634b440f834f000e2a440458a1321ae357427b85711f4d001e00380090006004452f82f919da16b400b80db1a86270c5e9881f06ca22cc47788e7191627246968c07001622f4006860f0026435c6ae84f70075004e6a189c317a6207c1b289c1165a27246968c0705f222bc80582631fe62cac7e8401180162a2a001c0030022200c54e4011802e1c8c001800b0012000441d804900b6491c00881e6800f001c00984ab002d004e003800d0c1e0024000924703ce270c4e48bd31a5a005c0098ced103e039452f8a1304e61452009c01700160004004800703ce491c1a480118e7a1cec4e08bb314be2a2c54e83a90dfa22e43888d4f1675001e0068349000600240008005002201f401b869d06fe01cc009808d008e270c4e08bd31766001c40e85a7002e1acc1668333230e173402140078e46) (ReplayFast.packedGroup 1 0x15e800300022fea001c00900ee00145838002800b00140408002800b00041b480050016001c04780030d3a2a744ff8bc108c61c8c6ba800e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  intro h27 h42 h44 h58 h61 h64 h106 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u123 (R u121 Z3028 121) 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,Z2422⟩,⟨⟨(R Z522 u67 67),Z3309,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1172,Z4108,Z1172,Z1172⟩,Z1831,Z2613⟩,⟨⟨(R u7 Z691 7),Z3524,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1386,(R u7 Z1978 7),Z2707⟩,⟨⟨Z875,Z3767,Z875,Z875⟩,Z1517,Z2276,Z2815⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1056 u69 69),Z4044,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),(R Z2459 u64 64)⟩,⟨⟨(R Z576 u108 108),Z3333,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1204,Z4124,Z1204,Z1204⟩,Z1866,Z2649⟩,⟨⟨(R u71 Z729 71),Z3579,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,Z2028,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u27 Z903 27),Z3811,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1537,(R Z2326 u125 125),Z2840⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1742 u66 66),(R Z2487 u108 108)⟩,⟨⟨Z613,Z3386,Z613,Z613⟩,⟨Z1274,Z4141,Z1274,Z1274⟩,(R Z1902 u69 69),Z2665⟩,⟨⟨Z784,Z3620,Z784,Z784⟩,Z1462,(R u57 Z2076 57),Z2771⟩,⟨⟨Z953,Z3858,Z953,Z953⟩,Z1563,Z2371,(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z459,Z3291,Z459,Z459⟩,⟨(R u7 Z1129 7),Z4092,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3486,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4157,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1944 70),Z2686⟩,⟨⟨(R u65 Z824 65),Z3691,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,(R u123 Z2213 123),Z2794⟩,⟨⟨Z989,Z3881,Z989,Z989⟩,Z1608,Z2398,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 (R Z3050 u91 91) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z4031,Z1034,Z1034⟩,Z1630,Z2432⟩,⟨⟨Z527,Z3313,Z527,Z527⟩,⟨(R Z1184 u8 8),Z4112,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1838,(R Z2619 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3550,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨Z882,Z3780,Z882,Z882⟩,Z1522,Z2283,Z2821⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3199,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1065 6),Z4049,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨Z580,Z3351,Z580,Z580⟩,⟨(R Z1213 u72 72),Z4128,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1879,Z2653⟩,⟨⟨Z739,Z3596,Z739,Z739⟩,(R Z1423 u91 91),Z2040,Z2756⟩,⟨⟨(R u27 Z916 27),Z3824,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u27 Z1541 27),Z2332,Z2846⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3237 u59 59) u61 61),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),(R (R Z4079 u42 42) u106 106),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨Z622,Z3417,Z622,Z622⟩,⟨(R Z1294 u58 58),Z4145,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),Z2674⟩,⟨⟨(R Z790 u72 72),Z3639,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1478 u125 125),(R u57 Z2083 57),Z2781⟩,⟨⟨Z964,Z3862,Z964,Z964⟩,Z1575,(R Z2380 u106 106),Z2886⟩⟩,⟨⟨⟨Z474,Z3297,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1796 u67 67),Z2583⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4161,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1950 70),Z2690⟩,⟨⟨Z846,Z3722,Z846,Z846⟩,Z1499,(R (R Z2218 u105 105) u108 108),Z2801⟩,⟨⟨Z994,Z3886,Z994,Z994⟩,(R Z1613 u64 64),Z2409,Z2906⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u123 Z3085 123),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1041,Z4036,Z1041,Z1041⟩,Z1635,(R u44 Z2436 44)⟩,⟨⟨Z556,Z3318,Z556,Z556⟩,⟨Z1190,(R (R Z4116 u42 42) u106 106),Z1190,Z1190⟩,(R Z1847 u108 108),(R u123 Z2629 123)⟩,⟨⟨(R u7 Z706 7),Z3566,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R u71 Z2003 71),Z2730⟩,⟨⟨(R Z892 u66 66),Z3787,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1528,(R Z2302 u61 61),Z2830⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3206 u122 122) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1073 6),Z4053,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1696,Z2476⟩,⟨⟨Z596,Z3373,Z596,Z596⟩,⟨(R u57 Z1223 57),Z4132,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1884,Z2657⟩,⟨⟨(R Z761 u8 8),Z3603,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1428,Z2048,Z2761⟩,⟨⟨Z931,Z3829,Z931,Z931⟩,(R u27 Z1546 27),Z2345,Z2855⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3245,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,(R u57 Z2505 57)⟩,⟨⟨Z633,Z3441,Z633,Z633⟩,⟨(R (R Z1317 u89 89) u122 122),Z4149,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2678⟩,⟨⟨(R u1 Z802 1),Z3645,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1482,(R u44 Z2175 44),Z2785⟩,⟨⟨Z977,Z3868,Z977,Z977⟩,(R Z1583 u91 91),Z2385,Z2890⟩⟩,⟨⟨⟨(R u27 Z490 27),Z3301,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1152 71),Z4100,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1800,(R Z2590 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1378 27),Z4165,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1962 7),Z2694⟩,⟨⟨Z856,Z3743,Z856,Z856⟩,Z1508,(R u44 Z2231 44),Z2805⟩,⟨⟨Z999,Z4019,Z999,Z999⟩,Z1618,Z2413,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3158,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z1051 u69 69),Z4040,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1639,Z2444⟩,⟨⟨Z565,Z3323,Z565,Z565⟩,⟨Z1196,(R (R Z4120 u42 42) u106 106),Z1196,Z1196⟩,(R Z1851 u108 108),(R u123 Z2640 123)⟩,⟨⟨(R u71 Z721 71),Z3574,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,Z2017,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z897 u66 66),Z3801,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1532,Z2317,Z2836⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3210 u122 122),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1722,(R Z2483 u108 108)⟩,⟨⟨Z607,Z3380,Z607,Z607⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4136,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1892,Z2661⟩,⟨⟨Z775,Z3614,Z775,Z775⟩,(R Z1453 u61 61),(R Z2059 u72 72),Z2766⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3837,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u27 Z1552 27),Z2359,Z2860⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R u123 Z3255 123),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1774,Z2548⟩,⟨⟨(R u6 Z642 6),Z3469,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4153,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨(R u1 Z809 1),Z3668,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1488,Z2183,Z2790⟩,⟨⟨Z982,Z3876,Z982,Z982⟩,Z1587,Z2393,Z2897⟩⟩,⟨⟨⟨Z504,Z3305,Z504,Z504⟩,⟨Z1158,Z4104,Z1158,Z1158⟩,Z1812,Z2601⟩,⟨⟨(R u70 Z679 70),Z3515,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1382 27),(R u7 Z1971 7),Z2698⟩,⟨⟨(R Z866 u2 2),Z3756,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1512,(R u44 Z2241 44),Z2811⟩,⟨⟨Z1003,Z4023,Z1003,Z1003⟩,Z1622,Z2418,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u123 (R u121 Z3036 121) 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1027 u5 5),Z4028,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,Z2424⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3310,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1176,Z4109,Z1176,Z1176⟩,Z1832,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3545,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1387,(R u71 Z1988 71),Z2712⟩,⟨⟨Z876,Z3775,Z876,Z876⟩,Z1518,Z2277,Z2817⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3183 u58 58) u61 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,(R u1 Z1653 1),Z2463⟩,⟨⟨(R Z577 u108 108),Z3335,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1207,Z4125,Z1207,Z1207⟩,Z1869,Z2650⟩,⟨⟨(R u71 Z730 71),Z3589,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,(R Z2033 u8 8),Z2753⟩,⟨⟨Z905,Z3816,Z905,Z905⟩,Z1538,(R (R Z2327 u105 105) u125 125),Z2841⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1743 u66 66) u106 106),(R u57 Z2490 57)⟩,⟨⟨Z616,Z3388,Z616,Z616⟩,⟨(R Z1291 u58 58),Z4142,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1904 u69 69),Z2666⟩,⟨⟨(R Z786 u72 72),Z3632,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1468,(R u57 Z2078 57),Z2776⟩,⟨⟨Z956,Z3859,Z956,Z956⟩,Z1564,(R Z2376 u106 106),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3292,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u7 Z1130 7),Z4093,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3488,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4158,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u70 Z1946 70),Z2687⟩,⟨⟨(R u65 Z830 65),Z3696,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,Z2214,Z2796⟩,⟨⟨Z990,Z3882,Z990,Z990⟩,(R Z1609 u64 64),Z2399,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,Z1631,Z2433⟩,⟨⟨Z528,Z3314,Z528,Z528⟩,⟨(R Z1186 u8 8),(R (R Z4113 u42 42) u106 106),(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1841,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3551,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1392,(R u71 Z1999 71),(R Z2725 u61 61)⟩,⟨⟨Z884,Z3783,Z884,Z884⟩,Z1523,Z2289,Z2823⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3200,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z4050,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨Z590,Z3352,Z590,Z590⟩,⟨(R Z1214 u72 72),Z4129,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1880,Z2654⟩,⟨⟨Z749,Z3598,Z749,Z749⟩,(R Z1424 u91 91),Z2042,Z2758⟩,⟨⟨(R Z921 u3 3),Z3826,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1543,Z2337,Z2847⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u123 Z3242 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z4080,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,(R u57 Z2499 57)⟩,⟨⟨Z625,Z3424,Z625,Z625⟩,⟨Z1306,Z4146,Z1306,Z1306⟩,(R u6 Z1915 6),Z2675⟩,⟨⟨Z792,Z3641,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),Z2170,Z2782⟩,⟨⟨Z973,Z3863,Z973,Z973⟩,Z1576,(R Z2381 u106 106),Z2887⟩⟩,⟨⟨⟨(R u27 Z477 27),Z3298,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1797 u67 67),Z2586⟩,⟨⟨(R u70 Z667 70),Z3496,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4162,Z1375,Z1375⟩,(R u70 Z1951 70),Z2691⟩,⟨⟨Z847,Z3725,Z847,Z847⟩,Z1500,(R u44 Z2228 44),Z2802⟩,⟨⟨Z996,Z4015,Z996,Z996⟩,Z1614,Z2410,Z2907⟩⟩⟩,⟨⟨⟨⟨Z187,(R u123 Z3087 123),Z187,Z187⟩,⟨Z1043,(R (R Z4037 u42 42) u106 106),Z1043,Z1043⟩,Z1636,Z2437⟩,⟨⟨Z558,Z3319,Z558,Z558⟩,⟨Z1191,(R (R Z4117 u42 42) u106 106),Z1191,Z1191⟩,Z1848,Z2630⟩,⟨⟨(R u71 Z714 71),Z3568,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u71 Z2004 71),Z2736⟩,⟨⟨(R Z894 u66 66),Z3789,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1529,Z2304,Z2833⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3207 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4054,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1705,Z2477⟩,⟨⟨Z599,Z3375,Z599,Z599⟩,⟨(R u57 Z1225 57),Z4133,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1886,Z2658⟩,⟨⟨Z769,Z3608,Z769,Z769⟩,(R Z1450 u61 61),Z2049,Z2762⟩,⟨⟨Z937,Z3830,Z937,Z937⟩,(R u27 Z1547 27),(R Z2351 u42 42),Z2857⟩⟩,⟨⟨⟨Z421,Z3246,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3443,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4150,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2679⟩,⟨⟨(R u1 Z804 1),Z3651,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,(R u44 Z2177 44),Z2786⟩,⟨⟨Z978,Z3873,Z978,Z978⟩,Z1584,Z2388,Z2891⟩⟩,⟨⟨⟨(R u27 Z493 27),Z3302,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1153 71),Z4101,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u44 Z1804 44),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1379 27),Z4166,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1965 7),Z2695⟩,⟨⟨Z858,Z3746,Z858,Z858⟩,Z1509,(R u44 Z2232 44),Z2806⟩,⟨⟨Z1000,Z4020,Z1000,Z1000⟩,Z1619,Z2414,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3178,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1053 u69 69),Z4041,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,(R u44 Z2446 44)⟩,⟨⟨Z570,Z3325,Z570,Z570⟩,⟨Z1198,(R (R Z4121 u42 42) u106 106),Z1198,Z1198⟩,Z1852,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3575,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,Z2019,(R Z2749 u113 113)⟩,⟨⟨Z898,Z3803,Z898,Z898⟩,Z1533,(R (R Z2323 u105 105) u125 125),Z2837⟩⟩,⟨⟨⟨Z368,Z3211,Z368,Z368⟩,⟨(R u70 Z1089 70),Z4058,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,(R Z2484 u108 108)⟩,⟨⟨Z609,Z3382,Z609,Z609⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4137,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1895,Z2662⟩,⟨⟨Z777,Z3615,Z777,Z777⟩,(R Z1454 u61 61),(R Z2060 u72 72),Z2767⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3839,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u27 Z1553 27),Z2363,Z2863⟩⟩,⟨⟨⟨Z448,(R u123 Z3256 123),Z448,Z448⟩,⟨(R u7 Z1124 7),Z4089,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,(R Z2562 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3471,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1327 27),Z4154,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u70 Z1938 70),Z2683⟩,⟨⟨(R u1 Z811 1),Z3670,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,Z2185,Z2791⟩,⟨⟨Z986,Z3877,Z986,Z986⟩,Z1589,Z2394,Z2898⟩⟩,⟨⟨⟨Z507,Z3306,Z507,Z507⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,(R u44 Z1814 44),Z2606⟩,⟨⟨Z682,Z3517,Z682,Z682⟩,(R u27 Z1383 27),(R u7 Z1974 7),Z2700⟩,⟨⟨(R Z868 u2 2),Z3757,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1513,(R u44 Z2242 44),Z2812⟩,⟨⟨Z1004,Z4024,Z1004,Z1004⟩,Z1623,Z2419,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u123 (R u121 Z3037 121) 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1031,Z4029,Z1031,Z1031⟩,Z1628,Z2425⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3311,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1178,Z4110,Z1178,Z1178⟩,Z1835,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3546,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1388,(R u71 Z1993 71),Z2713⟩,⟨⟨Z878,Z3776,Z878,Z878⟩,Z1519,Z2278,Z2818⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3184 u58 58) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4046,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1655 1),Z2464⟩,⟨⟨(R Z578 u108 108),Z3339,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1210 u72 72),Z4126,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R Z1874 u5 5),Z2651⟩,⟨⟨(R u71 Z732 71),Z3591,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,(R Z2034 u8 8),Z2754⟩,⟨⟨(R u27 Z907 27),Z3817,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1539 27),(R (R Z2328 u105 105) u125 125),Z2844⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3235 u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4077,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1744 u66 66) u106 106),(R u57 Z2493 57)⟩,⟨⟨Z618,Z3390,Z618,Z618⟩,⟨(R Z1292 u58 58),Z4143,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,Z2667⟩,⟨⟨(R Z787 u72 72),Z3633,(R Z787 u72 72),(R Z787 u72 72)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),Z2777⟩,⟨⟨Z958,Z3860,Z958,Z958⟩,Z1569,(R Z2377 u106 106),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3293,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨(R u71 Z1139 71),Z4094,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1794 u67 67),Z2579⟩,⟨⟨(R u6 Z653 6),Z3489,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4159,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u70 Z1947 70),Z2688⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3718,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1496,(R u123 Z2215 123),Z2797⟩,⟨⟨Z991,Z3883,Z991,Z991⟩,(R Z1610 u64 64),Z2401,Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,Z1633,Z2434⟩,⟨⟨Z554,Z3315,Z554,Z554⟩,⟨(R Z1187 u8 8),(R (R Z4114 u42 42) u106 106),(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1844,(R u123 Z2625 123)⟩,⟨⟨(R u7 Z703 7),Z3563,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1393,(R u71 Z2000 71),(R Z2726 u61 61)⟩,⟨⟨Z886,Z3784,Z886,Z886⟩,Z1525,(R Z2297 u61 61),Z2824⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3204,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z4051,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),Z2471⟩,⟨⟨Z592,Z3353,Z592,Z592⟩,⟨(R Z1215 u72 72),Z4130,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1881,Z2655⟩,⟨⟨Z755,Z3599,Z755,Z755⟩,(R Z1425 u91 91),Z2043,Z2759⟩,⟨⟨Z925,Z3827,Z925,Z925⟩,Z1544,Z2339,Z2853⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u123 Z3243 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,Z1752,(R u57 Z2502 57)⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,Z4147,Z1309,Z1309⟩,(R u6 Z1918 6),Z2676⟩,⟨⟨(R u1 Z795 1),Z3642,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2171 44),Z2783⟩,⟨⟨Z975,Z3864,Z975,Z975⟩,(R Z1581 u91 91),Z2382,Z2888⟩⟩,⟨⟨⟨(R u27 Z480 27),Z3299,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1798 u67 67),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3498,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1376 27),Z4163,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z1952,Z2692⟩,⟨⟨Z849,Z3733,Z849,Z849⟩,Z1502,(R u44 Z2229 44),Z2803⟩,⟨⟨Z997,Z4016,Z997,Z997⟩,Z1616,Z2411,Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3096,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1045,Z4038,Z1045,Z1045⟩,Z1637,(R u44 Z2440 44)⟩,⟨⟨Z559,Z3320,Z559,Z559⟩,⟨Z1193,(R (R Z4118 u42 42) u106 106),Z1193,Z1193⟩,(R Z1849 u108 108),(R u123 Z2637 123)⟩,⟨⟨(R u71 Z717 71),Z3570,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,Z2005,Z2742⟩,⟨⟨(R Z895 u66 66),Z3792,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1530,Z2306,Z2834⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3208 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4055,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1715 u2 2) u42 42),Z2481⟩,⟨⟨(R Z601 u5 5),Z3376,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1226 57),Z4134,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1889,Z2659⟩,⟨⟨Z771,Z3610,Z771,Z771⟩,(R Z1451 u61 61),Z2051,Z2764⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3833,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1549,Z2357,Z2858⟩⟩,⟨⟨⟨Z424,Z3247,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4086,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1768 u3 3),Z2511⟩,⟨⟨(R u6 Z638 6),Z3445,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4151,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2680⟩,⟨⟨(R u1 Z806 1),Z3661,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R u44 Z2179 44),Z2787⟩,⟨⟨Z979,Z3874,Z979,Z979⟩,(R Z1585 u91 91),Z2390,Z2892⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3303,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1155 71),(R (R Z4102 u42 42) u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1380 27),Z4167,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1967 7),Z2696⟩,⟨⟨Z860,Z3749,Z860,Z860⟩,Z1510,(R u44 Z2233 44),Z2807⟩,⟨⟨Z1001,(R (R Z4021 u42 42) u106 106),Z1001,Z1001⟩,Z1620,Z2415,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1054 u69 69),Z4042,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),(R u44 Z2448 44)⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨Z1200,(R (R Z4122 u42 42) u106 106),Z1200,Z1200⟩,Z1854,Z2647⟩,⟨⟨(R u71 Z726 71),Z3577,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2023,(R Z2750 u125 125)⟩,⟨⟨(R u27 Z900 27),Z3805,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1534,(R Z2324 u105 105),Z2838⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3231,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4059,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,Z2485⟩,⟨⟨Z610,Z3384,Z610,Z610⟩,⟨(R u57 Z1235 57),Z4139,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),Z2663⟩,⟨⟨Z778,Z3616,Z778,Z778⟩,Z1456,(R Z2061 u72 72),Z2768⟩,⟨⟨Z951,Z3841,Z951,Z951⟩,Z1558,Z2365,Z2866⟩⟩,⟨⟨⟨Z450,Z3257,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4090,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3472,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1333 27),Z4155,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1940 70),Z2684⟩,⟨⟨Z814,Z3689,Z814,Z814⟩,Z1491,Z2188,Z2792⟩,⟨⟨Z987,Z3879,Z987,Z987⟩,Z1598,Z2395,Z2899⟩⟩,⟨⟨⟨Z513,Z3307,Z513,Z513⟩,⟨Z1168,Z4106,Z1168,Z1168⟩,Z1826,Z2607⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,(R u27 Z1384 27),(R u7 Z1976 7),Z2704⟩,⟨⟨Z872,Z3762,Z872,Z872⟩,Z1514,(R u44 Z2243 44),Z2813⟩,⟨⟨Z1019,Z4025,Z1019,Z1019⟩,Z1624,Z2420,(R u123 (R u121 Z3026 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3039 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z4030,Z1032,Z1032⟩,Z1629,Z2430⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3312,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1181,Z4111,Z1181,Z1181⟩,Z1837,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3547,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨Z880,Z3778,Z880,Z880⟩,Z1520,Z2280,Z2819⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3198,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z4047,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2465⟩,⟨⟨(R Z579 u108 108),Z3341,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1212 u72 72),Z4127,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R Z1875 u5 5),Z2652⟩,⟨⟨Z735,Z3593,Z735,Z735⟩,(R Z1422 u91 91),Z2038,Z2755⟩,⟨⟨(R u27 Z913 27),Z3823,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1540 27),Z2329,Z2845⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3236 u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4078,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1745 u66 66) u106 106),(R u57 Z2496 57)⟩,⟨⟨Z619,Z3415,Z619,Z619⟩,⟨(R Z1293 u58 58),Z4144,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),Z2673⟩,⟨⟨(R Z789 u72 72),Z3635,(R Z789 u72 72),(R Z789 u72 72)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2081 57),Z2780⟩,⟨⟨Z962,Z3861,Z962,Z962⟩,Z1570,(R Z2378 u106 106),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3294,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1795 u67 67),Z2580⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4160,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u70 Z1949 70),Z2689⟩,⟨⟨Z845,Z3719,Z845,Z845⟩,Z1497,(R u123 Z2216 123),Z2800⟩,⟨⟨Z993,Z3884,Z993,Z993⟩,(R Z1612 u64 64),Z2404,Z2904⟩⟩⟩,⟨⟨⟨⟨Z161,(R u123 Z3083 123),Z161,Z161⟩,⟨Z1039,Z4035,Z1039,Z1039⟩,Z1634,Z2435⟩,⟨⟨Z555,Z3317,Z555,Z555⟩,⟨(R Z1189 u8 8),(R (R Z4115 u42 42) u106 106),(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R Z1846 u108 108),Z2627⟩,⟨⟨(R u7 Z704 7),Z3564,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1394,(R u71 Z2002 71),Z2729⟩,⟨⟨Z889,Z3786,Z889,Z889⟩,Z1526,(R Z2299 u61 61),Z2829⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3205 u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),(R (R Z4052 u42 42) u106 106),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,Z2475⟩,⟨⟨Z593,Z3372,Z593,Z593⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4131,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1883,Z2656⟩,⟨⟨Z758,Z3602,Z758,Z758⟩,(R Z1426 u91 91),Z2045,Z2760⟩,⟨⟨Z928,Z3828,Z928,Z928⟩,(R u27 Z1545 27),Z2343,Z2854⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u123 Z3244 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,Z1754,(R u57 Z2503 57)⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4148,Z1312,Z1312⟩,(R u6 Z1920 6),Z2677⟩,⟨⟨(R u1 Z798 1),Z3644,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R u44 Z2174 44),Z2784⟩,⟨⟨Z976,Z3866,Z976,Z976⟩,(R Z1582 u91 91),Z2383,Z2889⟩⟩,⟨⟨⟨(R u27 Z484 27),Z3300,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1150 71),Z4099,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3501,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1377 27),Z4164,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z1958,Z2693⟩,⟨⟨Z854,Z3735,Z854,Z854⟩,Z1505,(R u44 Z2230 44),Z2804⟩,⟨⟨Z998,Z4018,Z998,Z998⟩,Z1617,Z2412,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3104 u108 108) u122 122),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1048,Z4039,Z1048,Z1048⟩,Z1638,(R u44 Z2442 44)⟩,⟨⟨Z564,Z3321,Z564,Z564⟩,⟨Z1194,(R (R Z4119 u42 42) u106 106),Z1194,Z1194⟩,(R Z1850 u108 108),Z2639⟩,⟨⟨(R u71 Z720 71),Z3572,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,Z2011,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z896 u66 66),Z3794,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1531,Z2311,Z2835⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3209 u122 122) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4056,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1720,(R Z2482 u108 108)⟩,⟨⟨(R Z602 u5 5),Z3378,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4135,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1890,Z2660⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,(R Z1452 u61 61),Z2054,Z2765⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3835,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1550,Z2358,Z2859⟩⟩,⟨⟨⟨Z433,(R u123 Z3254 123),Z433,Z433⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,Z2541⟩,⟨⟨(R u6 Z641 6),Z3446,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4152,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2681⟩,⟨⟨(R u1 Z808 1),Z3663,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,Z2181,Z2788⟩,⟨⟨Z981,Z3875,Z981,Z981⟩,(R Z1586 u91 91),Z2392,Z2896⟩⟩,⟨⟨⟨Z501,Z3304,Z501,Z501⟩,⟨(R u71 Z1156 71),Z4103,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1810 44),Z2594⟩,⟨⟨(R u70 Z677 70),Z3512,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1381 27),(R u7 Z1968 7),Z2697⟩,⟨⟨Z863,Z3754,Z863,Z863⟩,Z1511,(R u44 Z2240 44),Z2808⟩,⟨⟨Z1002,Z4022,Z1002,Z1002⟩,Z1621,Z2416,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1055 u69 69),Z4043,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),Z2450⟩,⟨⟨(R Z575 u108 108),Z3331,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1202,Z4123,Z1202,Z1202⟩,Z1860,Z2648⟩,⟨⟨(R u71 Z727 71),Z3578,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2025,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z902,Z3806,Z902,Z902⟩,(R u27 Z1535 27),(R (R Z2325 u105 105) u125 125),Z2839⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1741 u66 66) u106 106),(R Z2486 u108 108)⟩,⟨⟨Z612,Z3385,Z612,Z612⟩,⟨Z1269,Z4140,Z1269,Z1269⟩,(R Z1901 u69 69),Z2664⟩,⟨⟨Z781,Z3619,Z781,Z781⟩,Z1457,(R Z2063 u72 72),Z2770⟩,⟨⟨Z952,Z3854,Z952,Z952⟩,Z1562,Z2369,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z453,(R Z3261 u125 125),Z453,Z453⟩,⟨(R u7 Z1127 7),(R (R Z4091 u42 42) u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3477,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1336 27),Z4156,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1941 70),Z2685⟩,⟨⟨(R u65 Z821 65),Z3690,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,(R Z2196 u59 59),Z2793⟩,⟨⟨Z988,Z3880,Z988,Z988⟩,Z1601,Z2396,Z2900⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z3308,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1170,Z4107,Z1170,Z1170⟩,Z1828,Z2610⟩,⟨⟨(R u7 Z688 7),Z3521,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1385 27),(R u7 Z1977 7),Z2706⟩,⟨⟨Z873,Z3763,Z873,Z873⟩,Z1516,(R u44 (R Z2245 u42 42) 44),Z2814⟩,⟨⟨Z1022,Z4026,Z1022,Z1022⟩,Z1625,Z2421,(R u123 (R u121 Z3027 121) 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
