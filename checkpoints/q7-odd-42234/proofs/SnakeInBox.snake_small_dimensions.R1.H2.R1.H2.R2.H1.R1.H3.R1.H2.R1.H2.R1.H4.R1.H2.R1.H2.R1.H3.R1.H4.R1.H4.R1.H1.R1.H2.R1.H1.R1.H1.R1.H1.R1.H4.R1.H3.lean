import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2450514 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 128655343566906) (lf 22542605918217) (lf 22542605918217)) (lf 99135754491495030974873608) (lf 13134550210374361710628)) (node (node (lf 1695903) (lf 3309935) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 14966989007) (lf 109412288167125515646877738)) (node (node (lf 10330428900450345598996) (lf 17046683653) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8120639529) (lf 136904298930389) (lf 130857723298000)) (node (node (lf 14966579351) (lf 16912621692) (lf 14966579351) (lf 14966579351)) (lf 105015911309487) (lf 9298167940976811278492) (lf 3162371))) (node (node (node (lf 565253) (lf 3490115) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 123159530176596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560262142083443769480) (lf 13208364209916567371814)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 14027432137) (lf 13429788191944845393964)) (node (node (lf 1269787) (lf 13422878792) (lf 1269787) (lf 1269787)) (lf 1116994424628641944) (lf 104576584825608357357961290) (lf 2089175)) (node (node (lf 2886000675) (lf 138548666662936) (lf 2886000675) (lf 2886000675)) (lf 516129) (lf 69825364418591) (lf 3227913))) (node (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 837765199746654370) (lf 125358956118106) (lf 837765199746654370) (lf 837765199746654370)) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 83418980840616371454885892) (lf 1187845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 101167217803412) (lf 1531270608053633044) (lf 139104127590605)) (node (node (lf 981871590655615122) (lf 16644104312) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124085) (lf 53332555817045) (lf 8389615675)) (node (node (lf 99517145063587) (lf 100067638165556) (lf 99517145063587) (lf 99517145063587)) (lf 55531042086981) (lf 1843297) (lf 3375385))) (node (node (node (lf 1679493) (lf 3424613) (lf 1679493) (lf 1679493)) (node (lf 15906250925) (lf 139653278580836) (lf 15906250925) (lf 15906250925)) (lf 14832771277) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 14362001413) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 1540282755446358086) (lf 17114718439)) (node (node (lf 14832345237) (lf 14228267092) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 123709890977949) (lf 2089087)) (node (node (lf 56628003282983) (lf 117659958689846) (lf 56628003282983) (lf 56628003282983)) (lf 47833655337027) (lf 1013430876934635680) (lf 3375401)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 116561655005256) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 139273) (lf 3391859) (lf 139273) (lf 139273)) (lf 16040583343) (lf 14966972615) (lf 130857723322538)) (node (node (lf 119307817394327) (lf 1187975) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 136903762026649) (lf 129757943038128)) (node (node (lf 2214846489) (lf 98966247473176) (lf 2214846489) (lf 2214846489)) (lf 140200551833775) (lf 53332690034775) (lf 3227907))) (node (node (node (lf 1613957) (lf 3490121) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 136353669906516) (lf 58827831861283) (lf 58827831861283)) (lf 58829979639883) (lf 13208364209366475784230)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 5839167571) (lf 15906726093)) (node (node (lf 10404224882845128286226) (lf 14362402902) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550600218) (lf 104576584825607806998102042) (lf 1761463)) (node (node (lf 93469629776035) (lf 102265856147496) (lf 93469629776035) (lf 93469629776035)) (lf 97322144410151951708749891) (lf 123710025195679) (lf 3260685))) (node (node (node (lf 6198790635083801870468) (lf 3539287) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 15638257893)) (node (node (lf 117108525670547) (lf 10201636888) (lf 117108525670547) (lf 117108525670547)) (lf 31339772698647) (lf 121510599237781) (lf 69826438324327)) (node (node (lf 2214830101) (lf 17046757502) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 51133398294557) (lf 8255266907)) (node (node (lf 125906229436579) (lf 117659824472116) (lf 125906229436579) (lf 125906229436579)) (lf 117111747289283) (lf 12986944728738600452128) (lf 3244315))) (node (node (node (lf 918828892453732484) (lf 3359079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8707709976289488486564) (lf 139653412798566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906611405) (lf 136904835670185)) (node (node (lf 47832447049751) (lf 15033171973) (lf 47832447049751) (lf 47832447049751)) (lf 3825655833) (lf 12617996332616565440534) (lf 17114718383)) (node (node (lf 6375596059) (lf 14630920282) (lf 6375596059) (lf 6375596059)) (lf 1135011022429847708) (lf 139103053766861) (lf 17114587327)) (node (node (lf 88858040197222780681601030) (lf 126456051843126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630687899719) (lf 6778806307) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 125357748158536) (lf 97318121808009) (lf 97318121808009)) (lf 128107668906181) (lf 129757741613220)) (node (node (lf 1187977) (lf 3539315) (lf 1187977) (lf 1187977)) (lf 3288703017) (lf 1712209) (lf 1941613)) (node (node (lf 119309428007061) (lf 11275395112) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297241) (lf 136903761928345) (lf 811059)) (node (node (lf 123705863954589) (lf 116558433779736) (lf 123705863954589) (lf 123705863954589)) (lf 1144019321196298398) (lf 69825498701911) (lf 3416479))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 123159664394326) (lf 129204361732267) (lf 129204361732267)) (lf 12175328519692063703115) (lf 1071984270166769830)) (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (lf 31339638579237) (lf 6107619411) (lf 130307900350637)) (node (node (lf 102814874558611) (lf 15033491552) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 122610245001371) (lf 16712016089)) (node (node (lf 29140078338083) (lf 119858042454056) (lf 29140078338083) (lf 29140078338083)) (lf 1613893) (lf 122610245099727) (lf 3244303))) (node (node (node (lf 368657) (lf 3490139) (lf 368657) (lf 368657)) (node (lf 7315234853) (lf 128657893703776) (lf 7315234853) (lf 7315234853)) (lf 6241755205) (lf 15638257833)) (node (node (lf 117110136316053) (lf 12080685108) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835947558) (lf 990910679573102740) (lf 69826438324271)) (node (node (lf 10805813403) (lf 12080021521) (lf 10805813403) (lf 10805813403)) (lf 8389107765) (lf 68725987057749) (lf 8389501021)) (node (node (lf 125906229502117) (lf 126455917625396) (lf 125906229502117) (lf 125906229502117)) (lf 125908377215173) (lf 123710025113761) (lf 3178785))) (node (node (node (lf 9961593105864873607174) (lf 3506535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449468971) (lf 138555109113976) (lf 7449468971) (lf 7449468971)) (lf 7449747535) (lf 61030211084363)) (node (node (lf 118207768879251) (lf 15435874309) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136281) (lf 119311441764505) (lf 16040960209)) (node (node (lf 10805829787) (lf 15302008932) (lf 10805829787) (lf 10805829787)) (lf 4228341807) (lf 123709890928797) (lf 8523849825)) (node (node (lf 100617059377319) (lf 139650191573046) (lf 100617059377319) (lf 100617059377319)) (lf 113812943986883) (lf 7181459523) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 138551887888456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560262142083443769540) (lf 57731273252903)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 123709085573321) (lf 68726792478797)) (node (node (lf 7969714099905612644488) (lf 12214919222) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 1794139) (lf 2040039)) (node (node (lf 1008894837821505680) (lf 125354526933016) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228358177) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 136353804124246) (lf 102816082649251) (lf 102816082649251)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 1744981) (lf 15906676941)) (node (node (lf 120407194820755) (lf 15436144742) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637210) (lf 999920078253801626) (lf 136904768684216)) (node (node (lf 55528894308389) (lf 128654135607336) (lf 55528894308389) (lf 55528894308389)) (lf 55531042021443) (lf 8265145767599913156766) (lf 3227925))) (node (node (node (lf 1417361) (lf 3408225) (lf 1417361) (lf 1417361)) (node (lf 12684992683) (lf 126459138850916) (lf 12684992683) (lf 12684992683)) (lf 13758980293) (lf 15638241481)) (node (node (lf 7822230220957683957892) (lf 13422362629) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579116744491030) (lf 990910679573102740) (lf 16040943847)) (node (node (lf 10805813397) (lf 12482723857) (lf 10805813397) (lf 10805813397)) (lf 103916399665325) (lf 105181121531399715726917660) (lf 16980476092)) (node (node (lf 8412526040113556504708) (lf 139650057355316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412670170696942895236) (lf 1013431976714764496) (lf 3260709))) (node (node (node (lf 1302663) (lf 3441003) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 7449731143) (lf 59930564976683)) (node (node (lf 7896026205551489900678) (lf 16643981317) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339638497305) (lf 136903762043081) (lf 16040730801)) (node (node (lf 10671579287) (lf 15704662122) (lf 10671579287) (lf 10671579287)) (lf 4228309023) (lf 139103053717661) (lf 8389599329)) (node (node (lf 8486322021408760414342) (lf 119859250413626) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8486466157489704943750) (lf 57731139018789) (lf 3506485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727112241189) (lf 136351925076026) (lf 57727112241189) (lf 57727112241189)) (lf 12101532526851584983048) (lf 13134568224772871192612)) (node (node (lf 1695919) (lf 3342703) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 16040730831) (lf 130307900137643)) (node (node (lf 10330428896601853558792) (lf 17046741118) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639513) (lf 123709622493337) (lf 130857723297968)) (node (node (lf 14966841503) (lf 17046683665) (lf 14966841503) (lf 14966841503)) (lf 140200551866551) (lf 9298154428528259072156) (lf 3187075))) (node (node (node (lf 1122437) (lf 3342661) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 8560262142083443753096) (lf 108202919607636519910162470)) (node (node (lf 3422740499) (lf 3219847) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 15101206733) (lf 13429788191944442740780)) (node (node (lf 50031738724379) (lf 14227767303) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 104576584825608357357961242) (lf 2089143)) (node (node (lf 3422871587) (lf 139648178307096) (lf 3422871587) (lf 3422871587)) (lf 11806195463340117327904) (lf 123710025195735) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 86321931657363) (lf 1089553) (lf 86321931657363) (lf 86321931657363)) (lf 103366241058964) (lf 12544200348022960848916) (lf 139104127590573)) (node (node (lf 981886983952629915) (lf 16912449543) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124077) (lf 53332555816989) (lf 8523833451)) (node (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (lf 97926681079912863791333380) (lf 53332690051153) (lf 3408153))) (node (node (node (lf 1417373) (lf 3457381) (lf 1417373) (lf 1417373)) (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (lf 15906513101) (lf 16712016073)) (node (node (lf 47832447000599) (lf 14362386518) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 1540282755446358038) (lf 16040911055)) (node (node (lf 14832607389) (lf 14362001425) (lf 14832607389) (lf 14832607389)) (lf 139100905971885) (lf 121510733455565) (lf 8523735135)) (node (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (lf 56629748359235) (lf 6913040483) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 117661166649416) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 119311039013061) (lf 129757943210180)) (node (node (lf 270353) (lf 3424627) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 101715094462601) (lf 10200743943) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 136904298930377) (lf 1007699)) (node (node (lf 2214830105) (lf 100065759117336) (lf 2214830105) (lf 2214830105)) (lf 140200551833759) (lf 53332690034767) (lf 3260675))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833058) (lf 138552693194836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 58829979607107) (lf 16040927463)) (node (node (lf 84672462880915) (lf 3441021) (lf 84672462880915) (lf 84672462880915)) (lf 3959840803) (lf 6107603027) (lf 15906726061)) (node (node (lf 10404368998033204142098) (lf 14630469639) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178115550791936065562) (lf 122610379350219) (lf 1144050660230742198)) (node (node (lf 1351717) (lf 109962437656616) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 140202833862871) (lf 3326221))) (node (node (node (lf 7379382255801213173892) (lf 3359067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703019) (lf 139652607492186) (lf 3288703019) (lf 3288703019)) (lf 5167996997) (lf 128108608659625)) (node (node (lf 117110136283283) (lf 11274616837) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680295) (lf 119311307415701) (lf 61030076833871)) (node (node (lf 4093878293) (lf 10200743953) (lf 4093878293) (lf 4093878293)) (lf 68723570860085) (lf 68725718605901) (lf 8255266875)) (node (node (lf 99517413531813) (lf 119858847760436) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182403) (lf 123710025212121) (lf 3277083))) (node (node (node (lf 253969) (lf 3408231) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 136355146301546) (lf 1433647) (lf 1433647)) (lf 8707854109071898132676) (lf 9150634525732254580904)) (node (node (lf 84022336846697872777953286) (lf 15033475168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8120639543) (lf 14967054551) (lf 140203773485231)) (node (node (lf 6375596055) (lf 15033171985) (lf 6375596055) (lf 6375596055)) (lf 1135011022027194524) (lf 139103053766813) (lf 140203773386943)) (node (node (lf 88859811084653856798556166) (lf 128655075131446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630151012419) (lf 7181492323) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 126457259802696) (lf 128104984289445) (lf 128104984289445)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 1319057) (lf 3252619) (lf 1319057) (lf 1319057)) (lf 11215841098488869093392) (lf 12396576851988690042896) (lf 68726792478821)) (node (node (lf 101715631349897) (lf 12080021511) (lf 101715631349897) (lf 101715631349897)) (lf 101716973658265) (lf 9150593986187843240136) (lf 679987)) (node (node (lf 123705863954585) (lf 117657945423896) (lf 123705863954585) (lf 123705863954585)) (lf 1144019321196232862) (lf 53332690001951) (lf 3449251))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 125358687682646) (lf 102815948431523) (lf 102815948431523)) (lf 120410416455883) (lf 1908841)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608782372) (lf 5839151171) (lf 139104127639757)) (node (node (lf 120407060603027) (lf 15301640199) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 122060556427466) (lf 16712016057)) (node (node (lf 55528894275619) (lf 123156577386536) (lf 55528894275619) (lf 55528894275619)) (lf 46734143692867) (lf 140202699612375) (lf 3260687))) (node (node (node (lf 630801) (lf 3539291) (lf 630801) (lf 630801)) (node (lf 90673421238059478307651620) (lf 136354475212896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315497029) (lf 136904835915945)) (node (node (lf 117110136348821) (lf 12214255621) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835947542) (lf 120960776315028) (lf 69826438291535)) (node (node (lf 10537361557) (lf 12080783412) (lf 10537361557) (lf 10537361557)) (lf 8389107757) (lf 53332555767837) (lf 8389500989)) (node (node (lf 6641602578041397330052) (lf 128654940913716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377247941) (lf 123709890961617) (lf 3178789))) (node (node (node (lf 1302673) (lf 3539303) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 6375989323) (lf 61030211084331)) (node (node (lf 100615985504407) (lf 15436128358) (lf 100615985504407) (lf 100615985504407)) (lf 3825639465) (lf 123709622509769) (lf 16040960177)) (node (node (lf 10805829783) (lf 15435874321) (lf 10805829783) (lf 10805829783)) (lf 4228341791) (lf 139103322218701) (lf 1040509)) (node (node (lf 127005875314855) (lf 109963645616186) (lf 127005875314855) (lf 127005875314855)) (lf 127007083520195) (lf 7181459491) (lf 3391797)))) (node (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 139651399532616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 14027448521) (lf 68726792478765)) (node (node (lf 7969822186296669536392) (lf 12482723847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 833265998702641304) (lf 52233044189259) (lf 2040023)) (node (node (lf 1008894837687255184) (lf 126454038577176) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 516157) (lf 69825364451407) (lf 3383707))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 138552827412566) (lf 129204361715875) (lf 129204361715875)) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 46732801187861) (lf 1105925) (lf 46732801187861) (lf 46732801187861)) (lf 101716973625493) (lf 46734814781461) (lf 15906676909)) (node (node (lf 120409073901723) (lf 15704342535) (lf 120409073901723) (lf 120409073901723)) (lf 103366643761306) (lf 120960977551514) (lf 8523849851)) (node (node (lf 55528894341157) (lf 136350717116456) (lf 55528894341157) (lf 55528894341157)) (lf 46734412161093) (lf 9371954918371161129118) (lf 3277077))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (node (lf 15906218155) (lf 128658162139236) (lf 15906218155) (lf 15906218155)) (lf 14832738507) (lf 15638241449)) (node (node (lf 1237015) (lf 13422862408) (lf 1237015) (lf 1237015)) (lf 12819292327) (lf 1761367) (lf 17114718443)) (node (node (lf 12684894365) (lf 12483436602) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 123709890978005) (lf 16980345020)) (node (node (lf 8412526040113757855876) (lf 102266795671606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8412670172895966150788) (lf 1013431976714764448) (lf 3162407))) (node (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 7449862223) (lf 61030076604459)) (node (node (lf 7896026205551422750854) (lf 16644087928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279119913) (lf 119311441666201) (lf 15906709713)) (node (node (lf 12819095707) (lf 16643981329) (lf 12819095707) (lf 12819095707)) (lf 8523341879) (lf 9298167940976811344076) (lf 1024121)) (node (node (lf 8486322024707362447494) (lf 123157785346106) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1646665) (lf 59930162274341) (lf 3522869))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 138550948364346) (lf 57727112241161) (lf 57727112241161)) (lf 12101532530700077023240) (lf 13134568226422339960868)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 14966972619) (lf 131407411765419)) (node (node (lf 10330428900450345598984) (lf 1187847) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279021593) (lf 136903762026697) (lf 130857723101360)) (node (node (lf 8191210140627843104918) (lf 17046839422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 9298167940976408625308) (lf 3195139))) (node (node (node (lf 1220741) (lf 3375433) (lf 1220741) (lf 1220741)) (node (lf 58827831877675) (lf 126458065109076) (lf 58827831877675) (lf 58827831877675)) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 15101206729) (lf 15906726117)) (node (node (lf 50031738740763) (lf 14228185172) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124558541550665770) (lf 104576584825608357357895706) (lf 1892567)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 123710025195727) (lf 3195149))) (node (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064430763) (lf 128657491050586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 99516071190675) (lf 1187973) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 1531274456545656852) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 4094124061) (lf 51133398294605) (lf 8523833435)) (node (node (lf 99517413499043) (lf 109963242962996) (lf 99517413499043) (lf 99517413499043)) (lf 117111478853827) (lf 6510338141) (lf 3490073))) (node (node (node (lf 1679517) (lf 3506533) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 136354877866086) (lf 15906218149) (lf 15906218149)) (lf 14832738501) (lf 16712016041)) (node (node (lf 30238650327059) (lf 14630469637) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136309) (lf 1540278906820018198) (lf 16040911023)) (node (node (lf 1302559) (lf 14362484822) (lf 1302559) (lf 1302559)) (lf 139100905971869) (lf 139103053766869) (lf 14093884496544365527102)) (node (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (lf 47834058006599) (lf 7181475939) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 119860189937736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 128107132035269) (lf 129757943210148)) (node (node (lf 401425) (lf 3473779) (lf 401425) (lf 401425)) (lf 1450033) (lf 16040845519) (lf 129758144315562)) (node (node (lf 119307817394325) (lf 10201653272) (lf 119307817394325) (lf 119307817394325)) (lf 101717107875993) (lf 123709622395033) (lf 1007667)) (node (node (lf 6509830169) (lf 102264782405656) (lf 6509830169) (lf 6509830169)) (lf 860289795624386718) (lf 69825498701915) (lf 3326211))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 139652204838996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12175256455500821782594) (lf 15638257831)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 5704933443) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 14630838362) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124557991190806554) (lf 122610379350171) (lf 2039929)) (node (node (lf 29139809902627) (lf 116559507521576) (lf 29139809902627) (lf 29139809902627)) (lf 13624713411) (lf 140202833862863) (lf 3162383))) (node (node (node (lf 7379454313395251101828) (lf 3391835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3020251173) (lf 125359358771296) (lf 3020251173) (lf 3020251173)) (lf 5436448837) (lf 16712016103)) (node (node (lf 99516339658901) (lf 11275378728) (lf 99516339658901) (lf 99516339658901)) (lf 34638307680279) (lf 121510330671253) (lf 61030076833839)) (node (node (lf 6241361941) (lf 10201735192) (lf 6241361941) (lf 6241361941)) (lf 4094074925) (lf 68725718605853) (lf 8255135803)) (node (node (lf 125905692598437) (lf 123157382692916) (lf 125905692598437) (lf 125905692598437)) (lf 117111747322053) (lf 123710025212113) (lf 3440925))) (node (node (node (lf 385041) (lf 3424615) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 138554169589866) (lf 7449485359) (lf 7449485359)) (lf 1695823) (lf 1925227)) (node (node (lf 84023517438318590189256710) (lf 15301640197) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772715033) (lf 123709622509781) (lf 9372022478413690945710)) (node (node (lf 6375858207) (lf 15033573472) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 123709890928845) (lf 140203706269886)) (node (node (lf 96218610196643) (lf 136351656640566) (lf 96218610196643) (lf 96218610196643)) (lf 56630687883331) (lf 6913024067) (lf 3522861)))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 101716705222793) (lf 128656283091016) (lf 101716705222793) (lf 101716705222793)) (lf 128107668971721) (lf 1892455)) (node (node (lf 1450129) (lf 3375481) (lf 1450129) (lf 1450129)) (lf 11879702701) (lf 12396644407632502292496) (lf 59930565189709)) (node (node (lf 119309428072601) (lf 12080701492) (lf 119309428072601) (lf 119309428072601)) (lf 136901614280873) (lf 8265118743802991411352) (lf 1666398938913718322)) (node (node (lf 123705863938201) (lf 119856968712216) (lf 123705863938201) (lf 123705863938201)) (lf 1144019320927797406) (lf 52232909938767) (lf 3482023))) (node (node (node (lf 1122439) (lf 3391829) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 126458199326806) (lf 129204227498147) (lf 129204227498147)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782356) (lf 5839151123) (lf 139104127639725)) (node (node (lf 120409073885339) (lf 15301927012) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 999920078253801626) (lf 16711884985)) (node (node (lf 29140078370853) (lf 125355600674856) (lf 29140078370853) (lf 29140078370853)) (lf 55530236715075) (lf 140202699612367) (lf 3293455))) (node (node (node (lf 9887797121271134814212) (lf 3342685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 138553498501216) (lf 11879686315) (lf 11879686315)) (lf 7315628109) (lf 128108608430249)) (node (node (lf 6641530511650192507012) (lf 12214902838) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437233557518980268054) (lf 118761551593620) (lf 13503584176538449985582)) (node (node (lf 12684861595) (lf 12214255633) (lf 12684861595) (lf 12684861595)) (lf 8389107741) (lf 68725718556749) (lf 14020088513050138345532)) (node (node (lf 8412490009117514285188) (lf 136351522422836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7822338331541218279556) (lf 123709890961569) (lf 3195173))) (node (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 139654889193596) (lf 7449468967) (lf 7449468967)) (lf 7449731147) (lf 59930565173323)) (node (node (lf 7895918115861830975622) (lf 15704342533) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825639449) (lf 136904298930391) (lf 16040927441)) (node (node (lf 12819112095) (lf 15436226662) (lf 12819112095) (lf 12819112095)) (lf 8523341883) (lf 139103322218653) (lf 1040505)) (node (node (lf 100617059360931) (lf 116560715481146) (lf 100617059360931) (lf 100617059360931)) (lf 8486466154191170060422) (lf 1876069) (lf 3424565)))) (node (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 117661971955796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 15101206735) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 12483354682) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116994424628740264) (lf 51133398212635) (lf 2039991)) (node (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (lf 4228259873) (lf 69825364451359) (lf 3178761))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 139652339056726) (lf 129205167055019) (lf 129205167055019)) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 83417800140907063963435012) (lf 1089543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366442524836) (lf 1531274456545771588) (lf 16980484301)) (node (node (lf 120409073868947) (lf 15704580202) (lf 120409073868947) (lf 120409073868947)) (lf 104466155389082) (lf 122060489179290) (lf 8389615723)) (node (node (lf 88253503491431971867082756) (lf 138549740404776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55530505183301) (lf 9371954918370892693662) (lf 3211543))) (node (node (node (lf 1286277) (lf 3375461) (lf 1286277) (lf 1286277)) (node (lf 11879686309) (lf 136354743648356) (lf 11879686309) (lf 11879686309)) (lf 15906480331) (lf 136904835899593)) (node (node (lf 47830433718291) (lf 14227767301) (lf 47830433718291) (lf 47830433718291)) (lf 1515577) (lf 52232641470535) (lf 16040943823)) (node (node (lf 14832378013) (lf 13422362641) (lf 14832378013) (lf 14832378013)) (lf 139100906021045) (lf 123709890977997) (lf 139104060407996)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 8412670172896167501956) (lf 1013431976714698912) (lf 3211559))) (node (node (node (lf 1695879) (lf 3342701) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 14027448523) (lf 109412288176133265261609034)) (node (node (lf 1253401) (lf 16912449541) (lf 1253401) (lf 1253401)) (lf 66524279119897) (lf 136903762043033) (lf 15906513073)) (node (node (lf 14966579355) (lf 16644186232) (lf 14966579355) (lf 14966579355)) (lf 34638576148511) (lf 8265136760400524181660) (lf 1024097)) (node (node (lf 8486322024707295297670) (lf 125356808634426) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 40136939708425) (lf 13134568226422340206660) (lf 3359031))))) (node (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 139650460008506) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12101532530700077006856) (lf 130307766132933)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 16040714443) (lf 130857723322570)) (node (node (lf 10330428900450345582600) (lf 1105937) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101717107974313) (lf 119311307448473) (lf 130857454665904)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 1826911) (lf 3219847))) (node (node (node (lf 1351813) (lf 3457353) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 128657088397396) (lf 58827831894059) (lf 58827831894059)) (lf 58829979623499) (lf 13208364209916567142438)) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 8265082710607389065360) (lf 16980484331)) (node (node (lf 50031738707987) (lf 14362001415) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550665754) (lf 104576584816600607743361050) (lf 1892535)) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 140202833862875) (lf 3244301))) (node (node (node (lf 110512261243017) (lf 3490135) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944579064422562) (lf 136354072559706) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 117108257235091) (lf 10200743941) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 121510599237829) (lf 1957999)) (node (node (lf 1946378261) (lf 17046683655) (lf 1946378261) (lf 1946378261)) (lf 8389107771) (lf 68725718605909) (lf 8523833403)) (node (node (lf 125905692565667) (lf 116560312827956) (lf 125905692565667) (lf 125905692565667)) (lf 125907571876035) (lf 6510321745) (lf 3522841))) (node (node (node (lf 1679533) (lf 3539301) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 138553901154406) (lf 15906349229) (lf 15906349229)) (lf 15906480325) (lf 15638012073)) (node (node (lf 47832446984211) (lf 14630821978) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 1540282755446259734) (lf 17114718415)) (node (node (lf 2080595991) (lf 14630469649) (lf 2080595991) (lf 2080595991)) (lf 851282596235411612) (lf 121510733455517) (lf 17114718399)) (node (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (lf 56630151028807) (lf 6778806339) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 123158724870216) (lf 101716705222821) (lf 101716705222821)) (lf 114912455598217) (lf 127558718357668)) (node (node (lf 663569) (lf 3506547) (lf 663569) (lf 663569)) (lf 3288719401) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 101715094446217) (lf 11274616839) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297257) (lf 136904298930329) (lf 811091)) (node (node (lf 87046200935750735069642768) (lf 109961363914776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1144019321196298414) (lf 53332690001999) (lf 3350935))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 119861129461846) (lf 102816082665643) (lf 102816082665643)) (lf 12175328513094859710530) (lf 128108608413863)) (node (node (lf 29138736029715) (lf 3506557) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 5704933395) (lf 130307900350669)) (node (node (lf 120407194837147) (lf 15033171975) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559979) (lf 121510733373595) (lf 206716307046456)) (node (node (lf 55528088969251) (lf 117659019165736) (lf 55528088969251) (lf 55528088969251)) (lf 111063963566275) (lf 140202833862815) (lf 3211535))) (node (node (node (lf 237585) (lf 3440987) (lf 237585) (lf 237585)) (node (lf 3288703013) (lf 126458870415456) (lf 3288703013) (lf 3288703013)) (lf 6241787981) (lf 15638257865)) (node (node (lf 117108525703317) (lf 12080021509) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 120960776315076) (lf 69826438324303)) (node (node (lf 85837127663781805736280084) (lf 11275477032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094074909) (lf 53332555767885) (lf 2072701)) (node (node (lf 125906229469349) (lf 125356405981236) (lf 125906229469349) (lf 125906229469349)) (lf 125907840344261) (lf 123710025179345) (lf 3522847))) (node (node (node (lf 647185) (lf 3457383) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (lf 6376005711) (lf 67627415085163)) (node (node (lf 100615582834835) (lf 15301910628) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 136903762043093) (lf 16040960233)) (node (node (lf 86441664369572614550798358) (lf 15301640209) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228341815) (lf 139103322218709) (lf 8523849849)) (node (node (lf 100616656707747) (lf 138550679928886) (lf 100616656707747) (lf 100616656707747)) (lf 56630687948871) (lf 6913024035) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119311039013001) (lf 61029942616103)) (node (node (lf 1712273) (lf 3408249) (lf 1712273) (lf 1712273)) (lf 11879702697) (lf 114912858317001) (lf 59930565189677)) (node (node (lf 6789122479188201341064) (lf 12214255623) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 9150562459341049888920) (lf 2089209)) (node (node (lf 725166411895472272) (lf 123155503644696) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228358193) (lf 69825364451415) (lf 3514795))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 128657222615126) (lf 129205167038635) (lf 129205167038635)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (lf 11363446580124630417428) (lf 6107586627) (lf 16980484325)) (node (node (lf 102815008776339) (lf 15435874311) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637226) (lf 122060556427418) (lf 136904835801273)) (node (node (lf 55528357437477) (lf 126455112319016) (lf 55528357437477) (lf 55528357437477)) (lf 46734412128323) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 1286289) (lf 3318163) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 139653010145376) (lf 11611234469) (lf 11611234469)) (lf 14027432139) (lf 16712016101)) (node (node (lf 7822122132367603810436) (lf 12483338298) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579666835849238) (lf 120960574849172) (lf 13503584176538181550126)) (node (node (lf 14832345243) (lf 12215001142) (lf 14832345243) (lf 14832345243)) (lf 68723570810909) (lf 68725718556701) (lf 16980476124)) (node (node (lf 8412526037914533249156) (lf 138550545711156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8412634141899923931268) (lf 123709890896033) (lf 3227941))) (node (node (node (lf 1695889) (lf 3391851) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 6375989319) (lf 59930565173291)) (node (node (lf 7896026202252887867526) (lf 15704563818) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120639541) (lf 123709622509721) (lf 16040927409)) (node (node (lf 14966595743) (lf 15704342545) (lf 14966595743) (lf 14966595743)) (lf 4228309039) (lf 139103053717709) (lf 1040481)) (node (node (lf 127005338427555) (lf 117660227125306) (lf 127005338427555) (lf 127005338427555)) (lf 8486466157489772093574) (lf 59930430971941) (lf 3473717)))) (node (node (node (node (lf 303109) (lf 3457347) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560262138234951729288) (lf 13208364209916567371846)) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 13422362631) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424628740248) (lf 52232909905995) (lf 2089191)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 516145) (lf 69825364418639) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 123159932829786) (lf 129205167022243) (lf 129205167022243)) (lf 129206509461699) (lf 57731273269289)) (node (node (lf 83418980732527781374738436) (lf 1106053) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366442524820) (lf 1531274456545771540) (lf 16980484269)) (node (node (lf 837756402579759250) (lf 16643981319) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 1810525) (lf 8389615707)) (node (node (lf 88255274378863047984037892) (lf 139649252048936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042054213) (lf 9371950412022486253726) (lf 3277079))) (node (node (node (lf 1417349) (lf 3391845) (lf 1417349) (lf 1417349)) (node (lf 12685025453) (lf 138553766936676) (lf 12685025453) (lf 12685025453)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 30238650343447) (lf 14228168788) (lf 30238650343447) (lf 30238650343447)) (lf 3825655861) (lf 47834326425623) (lf 16040943791)) (node (node (lf 12684861589) (lf 13422960712) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 139103322218715) (lf 139104060407996)) (node (node (lf 56627600613411) (lf 116560447045686) (lf 56627600613411) (lf 56627600613411)) (lf 1630279) (lf 1013431976446263456) (lf 3227943))) (node (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 14027448519) (lf 109412288176133265261609002)) (node (node (lf 84626873552489231146975240) (lf 16912523388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3825541145) (lf 123709622493385) (lf 15638077617)) (node (node (lf 12819095703) (lf 16912449553) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 9298167940976811344028) (lf 991329)) (node (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 12101532530700077023300) (lf 13134568226422340206628) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p2450514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25842548964856314fc4448835035612f44b0856512d22e7c3a4895305621c525ccc97d106a17e42f282dd0e5e22543cd88690c3e257c1f4872112c917e60d58095012218cc31a86370bf208844be895f062a141427c851112a625844b2894d164b02e4592430f90be06ac4bc85e50bfa0ec45cc895f077e2584187897d173a2e7c17b8952973f0b7416080d1060625325cec9790bca06ac1d88b9912be0efc4b0830f12fa0254048872f112a1e6c4348b9f042e07745ce4b9f92f217940d583b11732257c1df8961061e25f439788950f3621a441f87fd076a17d404b809500b601645cf86c70e0a1b145d08b9d973a18925d0c6c9130a1b2c0d5872312ae2e8430e86c9130a1b2c36389051182021c3b687210b0e259456484e6974301d4039836d071a2e844a9835d0eb613241614ba192ae24144608087055e0a7418f82d309e22b244b24b9f8c3e2e761f48965173713b4311c77f12d90c3e04b8095012213bc284866512ca2534383821b04420fa436381dd05ba0c3c18a862312ae254c437829d01c61e5440182d49733185404b8095012201dc03a89090cce1c1c10d841d04421b1c0ee83df05ba188c434879b112a1cbc4be830f09f207f400a83f8972f0bdc14f834105652bbe04b809515dd2e563d180549727161c2ee4b9189522e3e05c84be8cab1954182894e971b19041df85fc9717257c31d8aef12e92a6e3c18a9a97130fa42704b85970a22725c3c6910e112e1658c84be970702e415a4b81877e17f45bfcb1509792df611282290a46148409181270856109c54b4b7b961a17fa5bcc3ad08b20f6a5bbc75b0eb215e45484b4589462d125bacad108892dce23480690aea1b125b8c46507a92dbe52684f514652db623283da96d7024c04b896512da13d42ef4b6980b2016c04b86c50e112d9e35b897096c718cc013802911b6191459fc60f11dd2cbe5978a130c8a26da597c6370c7226aa554c56b15512c76373849b0e0d2c2628685de95fb12942f04acb95961cba474c4a50841238638488d384fe1c02465c885104d218e13180688fe723e43f98afd0c661c7438d871911a6238447882c911d2233c17088cb0cbe19a443188ec95fb0b7457e8b2f118d218e46c85e307d22c245b086248fe723e447488cf15fa231c00f801d0e36238458e871d0e32234c478829d056e1fcc3fb87f90f221e543cb87e310c620ec59f87390c662c24476865d0cbe23645b188ca963b0c4418c88d311961c6438b88f11202078c1bd8b1c967f142459f4b65916621725b1c01f0036078c31f820a908722644214b4d955a1382573c8b3107d23a65a688e90e2e2402474cafd118e0c5c597877711d2143c57388dd165620e43ca886316bd2cbe39c87170a1e2cbc4804ae7918200640688ae7057e098c1604b6195d221725afc6330c9a195c5aec8f1161223b25adc1cf16b3196c3064b578d7e2d561b18758951f0d941b18a8e96a70fa430f47b780e21e3c3db4b5186960c9a5a7c869116620925a6c71b11c12d2e35c80688fcf1e643f34b49962e2b8a584c021003e2c225a3c3d10c152d1635c870895231af45484a8395061fd25a1ca83106d2d062f18624967f2cac46e4b3d850a021259dc8a90fe52ce631d872e966f22a442f47e195261f8259ac85b0f892cce3648628966315b41e684ce965f1ddc4744b2d86ba0ce2595c021003a2c92594c49d0e092c9e1e98068964b12a426047e58f2a1f92591c7150fe222cc4434b218d8601a258fc8a9114d2c7600f801d053a0adc1688b1b95261fc2582c79110d52c0e1ae875895fb2c0c07188d315fa234c3918b049617156c29b47fb8f321fea581c8e116162c0a58cc79710752c5e2608b1590c6221441c4b1390762c4642d87f8961f22a441a4b0d957a1fda585c8e10e422c121f3c3e70c3d2c262f18600960f209c442889a960b1dd448047df91261f7a581c71b11f120263cd88089603007c00e82b690531e5c4144aff8d5a1d6257ec71d11f12bee1f784e108f6187a57cc5eb0e292bde258859507de138257ac8270f2a226c3974af38f362bc644a872e95df1b843834aed95961fca575c3ef0bd61b2c30f47eb90fe1faa574c8b310d12b9e26984d5057e058c572c46500d12b8e1df860095c3178c2ff4adf8e9212ac38a4ad188b62b4256ec60f0c1a119c35d806895b7183c306846707a92b6611f868e95af20d442f84c10c0202b40d582c295ab1794349867c90eb22cc43a4ad388ba096c0344ad188ba1d5a567c35f0d7e1d62566c85f159722a444b4ac981d2039c5604ac785a21884562c803158722144374ac183ca079c543ca8700052afe09e8536957b1e544314abb81c60b4a55cc70b156f0efc25e4ab583c60b42559c4e3097e2ab6556883e95631a9c3434aaf8f221fcc15a4aad8f3620ca555c00303762a52554c56900d12a9e1c2833c954b0d843594aa386c20d7c0344aa18d121a3c133845d00d12a7e3598758953b1b6c34447af835606a23d2c7af0f0f01543c387a495371e040014a9988861a3254bc003152b01543c088a10f452a4e45987fc95231afc0344a8f8d7a01a2546c8690c3d1ace35a86b300d12a2e2208a898b6a14ca543c0710f0a228c3d74a858f5e01c2541c79311552a0644388b3112929fe1d6868694fb034426a4a7b81a20b0253cc301134d29de17582f71381) (ReplayFast.packedGroup 6 0x6ac02c87910f860ac44be878309ee253c0dc89530f020b0415e80ad067e0d74083898112ca1cf434987a309fa25323e2c77313091e8e284850f0a2225844b6895f09520efc2a884c10f2b2d0c3aa47818bca06ac27b894f0372254c4ad8795015a041c4b28781129a1424288896112be12a41df84c110661e6c4438ba88f03253c3ca80ad020e259427ec2ff0f0213e60718ba6820f13d427c84fd12da257c4a6818d007e0bfc083479583560b023c1c2b10e6a25f23c0c103020200fc0c6895f0a1625b2329c2a505a513de04a80910cca0882158c0590f2221ac44b81ab12f2179404a8091056225d431a872f05ba0c0c180877f129a253c4b6821709ee14340ee896512be10b61f48624856310b439782dd05d60c041588956885b18cc5d042b1929e025404881f3042d0446364862080b325e4158894f00b225f4088842d0ca606e44a982b90c86217c2f2877b13021dfc4b6856f0eae1a442fe83b109ad194e158894f022206e44a981ab0ca6253406882c28ca70ac44a781b912a606ac161805912fa2e1c158894f0c8610b416e872f113a1e5c3e2889b0f2a209c08881af036e217c4bc85e5120a230404380ad0ca603744538107031a062c4b684ff12be29ec00187810f061e8c02a8695077b0ef42fe4a7b876a0f8420148a78562253c02c897d022200fc4af84ff0c451e4e2598a9a8ca70b740818101007e257c27f818d12d910b6158894f0372254c0d582bd02222e1c02c897d0562253c453888912f20cfc3c9842d13021cf43498754885b190c0d581b912a629ec4a683050e5e22743cb87c511361e5441385e506ba256c3a586530efe25b427f895f007e0b04056810301c6255c21683e90e4e25d2216c03f0c86100c202844d08592b5e0718a9586de0b4a3c9c2b1129e06e44a98b87022201644be86431112217c4bc85e50a7e13241ae895b06021d2c397889d0f2e1f143298ba50372254c0d58451058202b4068842d1299194e25a82ad0e2913263bd8980885b0c140d781b7120a2304043877f12da13fc4af803f076a041c001818b1529044602c897d170e0ac44a786430372254c42f8835035625e402b88c512c212a42778b9b12da04443c982c1077e02b44af84bf0a1a035c04c8652822325e441a88890562253c0db81af0372254c02c8b8710be25f4321896109de179425481ab120a2304043807700b6015c462877b130204444a6842d0a7e2eac1618ad701ae0ee40098099014e000c22387810f061e8c02a85490a7625a2216c4ef099212fc1dc842c975725e442f82b1129e06e44a9805912fa190c5c385e51112258425484ef17361dec4c0835d12b61d2c38a82ad12da14fc3298ba58bfa2e8e34887568ca714fc0d781b7120a230404b8093010e0ee400187810f061e8c02a854912d21dd42ee85a71309044608883090586194c4ab4b8780b225f44b28b8709ee188a5c3c85f00b20ac44a781b7035e25945c38961106a2e945d1896c974b25344a7897d0c8625e404b809309e6257c1df84c90a7e13ac2ee4ba380b22e6e3bf897c970f25945cd897c8a3f078c31244ef8bca1a541e085fc899317942fe84c5097a1a545c340598562253c0dc8953035e06dc444885f106a06ac4bc85e500b2147c264896509f213f4277895f129a258432285fd0d221a4c34a89810eae14fc26284bd170f12b421644c98f262584282895f0c8a13225b4c7fd11661f02264c9790bca17f4348869313021d5c26482c08f2712a426085fb815a0b0228fc9790bca1cdc18589570bf617f4322895f0a0a13e44b089650952147a2fdc097012a2e1a28fc9790bca17d404a84c1015a0b0c28f895b06ba2da202cc2b1129e06e44a981af036e222441a81ab12f2179448288c1010e015c462879312ca01644af85050a1614444b0896d129a0f041dc84a9085a12fc2a88553130201543d187830f02000c04c80d705820b0c185835d12ae256c154874b0e2910b648288c1010e02c405b8a9680b31e4c4b285fb07620ac44a781b912a606bc4448877035625e42f289051182025c04a83bf077a0ed44b085010a1225b44a6803f00b20b7439b830b0e0e255c36380e3031a04143e0879b0ffa20fc5d1870d0e260aa433e84e3000611cc2c4842d0f192e8e16a82d303c60dec4ba8aef13090166280896d12ca17d403b807300b6016402b8ba309622e944b486c50aca1d6c26b835d019604fc29b87170b792e8e2fa89790bca016c02c8ba30d8a0af41ae895b17531d2c38a82a5174f1c744ab4ba5896225a43be89810aca1d5a5d1c50112da0b0426487570efa2602329c35d12b6147e3a582a50e290ac60d5809501220ac44ba8ba312fa194c10d822103ba07cc16e831512ae254c14e851e8f2713e4277895f077e258228fc88910ee25e42f285f5012e02545778b690e0e1c244c286c70d221d0c1bd867d0e2a0b4421288010f2622dc3b285870a3e1ddc4b4896d0abe14ca5d1c2b112ea19445d0caef17312e7e27283fd02052e760c580b502011e1645187848f4b1e94038478f81c61392216c42d0f1e20b25ccc775130917e607182d4861f0a7416942b18c2a20d40d589790bca025c04a809100ee01d42fc830f0d221a4c2fd87050e12260436386ed0cca199c4be87571732085c0ee862110d21e6c44a872f05620bdc4a983030efe25344b68b9f09ee)) (q (ReplayFast.packedGroup 6 0x2fce33485110e712fc6053815301b12fbe023811697db038c4c84beb84ae0cda5f4c23f066d2f9e2588a1e97cb12943834be3879e182a5f0c33d066e05545504bdf8d221a225a5c6bb16952f762b2875b072314dc299826702aa2b44034438f872201fc1c74bdb8af215dc0344bd98ae615d40344bd780ca019c1b34bd585820af40af80d695b72b6c014860e97a7118c2534b818bc62e025e8c2e7179f0a941b782d0979b222438a4ac78bd62b1a5e5c1c30c192cf601c8b3c97930a5c3748706978f009401484d4956f12ac55b4bc583722eb61df88609753097c1b34b8b853e0a744ed4adf877e2b7c2fe8abd11192c460dc8b1116c92dae4a08084969b1c5c5a3c72114712cb62f185e514c52c560aa853a8f5f1ebc57047ad91421eb2588cb0d05652bce1d684469597187c5b085fc951f00940af8a908f231c543c884e0951b23bc54789ce8f67009401484d681d701c407587b310fe1efa4adc29f0565218625e8b150c0120fe4598a8c906f22cc41f84e4900f226441b45819132218202dc96500b62ea2264c5eb0d922eca043c81d100d016e02b84c90abe188a02bc0f5012e024c02b805b010e16042ef857c929f0fa4482c4e10c3e2306561884490d3187c57988688b0323044be85810ade188a460c8c10e2e2612460c5810ade2a022c0c08701ea025c049805700b6177c2c0486f888a1a3242fc659168d041e35b8097012a195c384408781ea041c2e0808712ca2dac4be8721173120ee41d8b11056920d61d884bc904f2b2c41a441b81c60ba45d3837b0f360b4a043c08712fa016c02b81070a02160c287894d12c225a4258807500e614fc41389850e8a165c20d89530e3a255c1ca80e305d22e9c1bd8841108e22a442d884d100a148c1698121054a2cb44ad4827810e1c5c4be408792d2041c02b805b0a7e2e2c2cb85950b3226145e280870b051ec619f8758856317942ff4087810e1c8c38f895712ea2acc158478185a62b2416842b1812e02545d2870512f21a4435b85eb12e20ac42ff885f1152225c2ddc2eb0e5d021e4b084b101260244043850d12be1e042dd82dd0dc2209c4ba886b10de0fa44548885106a21144538bad09c916ee4af87810e5e226c442886f104d0e963d88070810f1b1c4b0872d0962136c48280970122021c460894d0a2e0c0c5a6889711362e9455986e10b7622a4442897912ea20d4444886f114e12f456f861f0c4202c41d883a507be068c001841d0f12199c449894f0f6207840384bc5820e15bc26448278d8e1b842dd882697870fa42724baf8c92182a5c5cb8b17312eb605680db022d2e2e0838097012a015c02d8bad175e18cc559858309fe2e2a5d6c2eb17592ebe083896909621cbc44a88b3107e13845e1895f0a1a2eba5e1c3e90e3e25d2083c96d0c4625f438b810695df1adc3ac4ab3812e025455947fd95e61ff23c0c6330c762bbc4ba45b9802604f43c040f581ea26042dc87978ef625f22ddc6e10db625d42f589788b731c5c2dd40f58f2e03d403b80730aca15bc2dc47978e4216ee4c285bb0f2d147e2f1851e9783034408f45bb81ea01dc03985650ade16ea5dfc5eb0c3d2ef614e82b2976302b45d84bbb863a03441904bb1876213525b2c1b915c116ce5b287fc81eb016c02b80f5176216ac2d9857c97731a442fe4bb7897a2ba44194bb58bc62ece0f18620976303d45cc8ba98e3625f2582c1e30e2a18845828888973722dc400c899100121b644c886c970b06e41598b0d15c5242605c8b850e5d03d603b8073121203d44b68717173529ee35b860c8f37211c42d88048f23210445488888b9712a41f483bf09c22ab425e40f592c2259425485870a7e024c04885cb01ea29ec4be8ba9169a225444b879b0f2220fc41a88a7015a04645d7c94d174e2eb63918956969b1dd43bd8985169a26025d4c09301220b74181811d12992d3604b80950e5e2ace31987070e121b8435b89750c6a25c253dc07700e61c5c484c9850b7a16fc2af87978ee6260232acb4d114d106e05c88a710661e6c41f84f881eb036c4b089650952161c29f8097012a024c04880f512a6106c4be84e3175a20fc05680b90f3625344198895023e12f416e83b10e5e18cc211895f0c7625d438386e11731106e4b0853f0b0e03d44a980db12ca12a420d894d01722aca20dc9530126024402b88c5083603bc18880d9023d106e06d896112ca12a4049809100e624244ab80fb053a029408f82dd0632253c20d88050f2e211c271441b85aa078c53d40f5812602440398909175e03d44be871d01f20c5c08f40f581b62594254809701260244039890909c620fc3cd8833112a12f41d880f501f2047c16e8313176103d61d880f5002603bc4a68bb30836257c1df89710582073c4a78305860a2ea220dc097012201dc4848423083618cc1fc86550e5d2ece04b809105ba0c1c5d8c72f129e18cc323842312bd03d6049809100e6242407a80fb0612047a5d7c0db12ca02b45d6c4a915652eae57388949753191c3974ba781c6138a5a1cb4305692e9604b80950db61a9c38244f989f2138a5d0c5a70bb92e1e25484bc96872b9c3f84a818eee25b253dc71912e9229e25484be904f2d4c4ba481b912e1cba3d1c6350f331c54540872e8f07157c3ad4781888e14f227ec799103513de364861e820f1ddc4c2405992f2) (ReplayFast.packedGroup 6 0x17c43e64235846a1a2262cc4a909c5315e25487cc86930a7c1a48c5581760ad201cc00f001600e2629c03f080d3146324860c8c0b06e43024bdd81c626821c8c75b07221d5a49ec5650eb61d5c13387b317ba24f435686c100d205540af853b09ae2c562428af2927b15943ad875704ce1ecc5ee8b1502be01a4568853b014e24f258ac2670aca1ecc26984d70a0a119c1eb8069075a2c52417c3bf1389124e4178492985b151461644bb856e1c3c25d8600989f2c6c47f4c4d895a12bc54d46a18d42015443e4c4b92e624dc3d24c4983722ec659b8b3b0c022ec415b44b7896e211a623c1e103be2a1a622c60f0c1609940e94c43836a0aca5bac6ad16ea2f6c3ab4b758d861d6413182590c221a2434683cb090e2dd2620c2b5067e1d7a61fc80d109e2df41924c3d82c615f23ddc6ad0c1a1d5c3ac826317b51e2e32b860c817f02fc3c587ba9877049c54b4c3986de27c24b4c6a70ead208e23687ac878725a4007800b001a2132001c3c30006208a61bc08705a130d614f88469867207443a8b7d0cfd30c63a3874d149530be42388b4875f2b441d7846708ca1d5a616c3c1097930ae2178789105530a618082f7134923fe1a088fe984f1d1c3a289f88b1b309c2c68a3f0b2e28c22c6c58d0b2228ba613ca57147a16245254c25854a0b42611c48109121082610c23f17c1307e07184e6983b298432189be98372d2c03483d30c213066141828703512fce11f8bff0d112f365ff8686917f020c242868f117e0902588c7410e7a28024a4c48907f1251639f873d148904462f58110927324e44a0ca6f0d26298249ec17d027d24e6537893114c124d659686930bf924c62f285fc8a3f29844df8a690a3e27c2496c027004a0b02494c7410e76281a048c18101f50136048804c85ff0bfc4d382e9130d0bfe17f82e71315249626a8161099d248639f874113f1247612a868892230044488491980ca04fa48ac8470c4a137c16a48bb834e22ea488c0cb121b0b0415f826303a9241e221843b0a560f5c26748ff853e0bcc47bc1b90565239e22183ae917f1a1c12d868e9177095c0e948b3836e2b82454c6391621005e47180169147237c45148a191aa228244cc8ff1131224e4758892912323ec448488f9206223a446c8f71119222e46d888a910f234444348859192221243fc8f310fd216e477885a90af233442b485191ae2142426c8e71099021646280849097230c4254035804600d2015c8bd0055204e00c8812809b008c026404980460122025c0230095010e044804280830224020404581120112021c02d008501060168040808b00b40224085917e0212007c00f0109003600680848017002c04240179252005a451c925002d228648c80169133251400b48939262005a448c941002d223e4a48016911b24f400b488b9242005a443c915002d2216486801690ff24e400b485b926a005a42bc911002d214648e8016909b24b400b484b920e005a03dc07b002d01e603c8016807700ec00b40398072005a01ac035002d00ae0158016902722ec00b407d80fa005a01bc037002d015640980548007204c001407190ae01c23c6c87f0f191e2e43f878a8fb321fc3ec478991261e223ebc8930fad1ee644987b88f43224c3d047d591461f523f4c8a10fd11f6e45087da8f9b22643e6484791522f32410c8a91099202e454880a8f6b22cc3da481d9166212a129c81d04a505be40e816e9023207440847c7903a1f1a3d4c85b0f51207e42d88508fdb216c42343a9910a0ea238ac8910e291f3e44787148f9b222c38a47b5910e1c523d5c88d0e290ea640f83a88f5320841d442538fda094a0b7c7cf02dd053e3e6814e80e31ed403840558f5601523d3c7a700a91e363d4805480071e34001478b8f16000a3c4c789000513e625484f896fb1d2c5be4adf8bca2b7a5c2c64517092b2e2f18aca970318dc5c04ac9805e2b22560c0311581242617e8908951b1adc5464b9d85ea2e72599c5eb16652f4e18c8bf296cb18e45b240ed805e03b2149c08d0525063e045818e817f007405f40c1803a03020dec01f037906fe00f81be83d700c40f541e9806207a21e1c0210785010e00d80428083006c0204495811e1252249c08f0925011600d8044817b007405e4ad58e7a2b525b8c09717a52db60148b70894f00a45b643f980760fe21fac03b07e90fde01d83f687b300a41ec404d806a013214dc097094d035601280d481af009406b40d9804a036204ac0950535065e0498196809300d4024419b8126066a025c035009503e601b80f881ef00dc07b41fb807207ea07dc03701f50f5601483d483b7009c0ed4199812606620fcc03903f107f601c81fc87b700a41ed43d780520f5a1eec02907b9076601381d883ab009c0ea41d7804e075a0e9c02703a52fc60128bf095e711645794b7980522de257cc4410a652226454888915f1305e24684810e0d305638184830e11304e0238420982311042474c0f85c62aea43dc88510f53036023811e8feb22643fa4c0b8b2e287a43bc8a910ed3026117828a980f0f3c3094c058d5e1a1c22c860a980705f419c4c01896228725ffc6a90d5601a23d6c7ad00e12ff612d8242977f0fa45df427784ee09d41684bfb89621382231c70308c61c1a5fcc29d01c60b8c16a879b09cd1e163c2800297ef0cfc5fac0ad0569))) (q (q (ReplayFast.packedGroup 6 0x286c2398045007a1e7466d846d0d3e20b44748a56829f29d416e871d0e321c6c51e8ab90762010c4f883191346038c14e83510e6a29a407f83a9056a1fc454982d306de281c1b687f9166a2b9c3fa81bb0366260c4a389010d3a053c0228a1b07d21e3c5ce84b50315011616e871d0e321c6c51e8ab90762010c0ff83fb008a11ca416c3ab07f111ce38e89f105ba1c6438d8a3d15720ec402183191346038c14e835118fe0ad21d4c1bb0366038c1a885e3053a260c4a38901015a02e405a80af145a134c23988af100a21c4218827305a61a742fb83790f4e1e1c3c48a8509660fb430f847508f60ea442284e888e7038c2f18983128e24043f6818b086222ac2c088010bfa0b54169861906f211cc34f8a57198e292c39f84b10f991a7e2c78c1e88e71fb40718ac109661392218c53f0eaa1cfc3be8a4b0ab6295a0c5c7ed0bc61a4c34e80550f4e2e54416878909660fb427487a908e6336c21887ff0e7e211a07fca3d01c629d41a881ff14d2178c1d8829d05ba260c4a3890105661fdc3f887f90fea2af45498ae7166a180c30082d504e60b4c34f869d0c6e18640f2836d06de0de4503814f008a03fc3c38b95150a062c0578a9b09660ea423984e883170b7408140ff816a062c07f414f86a20abc3cf8787028a02d40c58cef02421d440a7404394d2178c2fa89f1053a260c4a389bf03c606e431c8c8910ba219c5748a930fce147c31082d504160fa41f7827701d2038c0214ab98e3a27c414e82af0e3229a439982dd157229d46768319137e078c672835105661fdc3f887e515862a4c168836d06de281c6708a610bc622a431c86910412188414686c70e0533863078c45038e22ec19b833d18d305541b54ab98e3a27c414e871914d21c6c51e87330e6a0b7467089bf1572281c63486910d6e29841a088a898d326fc6728a6913e2078c14e87590c160cfc53082b30c721fdc3f28ac3041633a428f4ab98e6633844df8ce50e3229a438e89f103c60a74157871b147a0b744c28983128e240c4808ab90eb21d5c305833f06be0d8429f831b14c20acc5548bd917b601a407e86390fee1fe42c68a2d08921f9458c8b870b96082445383b9052231a255ccce1137e1c744f8829d0e3229a416e898512061a4455c833f06c222a45908a609573338439a87330e321c6c51e871d05ba2614481875b15722ddc5164ce18e3229a438e89f10e3628f4399873505ba0c646704ab98a7e1a4425489f1053a0abc5348985120626fc0f18ce519e229842f1863916ca2174432886715d21ed458c87e70a3e2ae410583df19cd33c63078b21117633ae0ab833a99cb06ac0dc8cf099c30a7415789851206268c0718ce119ea281c67b87c30ffe0b4c1b68ce5145a33ac0808399056933de4d18ce1055e26144818b0f16760ad419f87590eb614fc67b8b91145933de26a8bdb01aa096c19d4cf5853a0dbc1a08cf385a62abe55787fe99e3183c5304ced8e6a268c670871b147a1c744f880e3053a0abc38c8a690e660b7453a8ced0fe233ac5498a2d05a61354492836d01aa33bc1b78a0699df0ce419e825906d533b638e89f1053a0b741a882b499d712a43f887f915ce2cd4272810319d30f7c1f48ce7807a107c50d4ce589aa133c06a8bdb19c70ce412c833c99c302b405c84d51459337e19c833b05022ff266ec1cf0c19336e169827306f21eb266cc7110565241e663855b01aa14dc483853a82ef05dc0cb4b13998617f24b6c96d001a002c4494aab83662aaa150c5e90542211a0b6c0330f0e05b223bc2b5162612fa0b6c47702da2a12139c2d304e60b5266bc4b307c2139266ac0af05460ad2593c4d309aa058c5934cd38b0e1762668c3d3175d333e2cb8a32918f12ac29147f395da0ad2116c19f049a08b200dc01d00361fcc5808c7f118d333608287c71091332e58c87ce97070bd45c14cc9895226b2204c40907560f5a663c55b09a5331658984c099872af43d5405b8126025c02d85dc96431b045904cbd87760ffa07ac0f519793306012802911be15bc26c40f58126025c07a85e0997f15bc2694cbd8126025c2ef4cbb806600bc27240438f5a1e740214cb9855a0c9a65bc1e31849326664c8688996b0eb4659c45907ad32c653f83d4995f12ac25e4ca787c2329a04dc09b01d932b62b284d29957116429d4ca98c1a184432e83d4994f12cc2704ca58e321c744f44ca38bc61f3264bcc970a653286352860a993f22ec3464c999176183253dc64914f5150e2a18c98993b29ac2f28a5c9937088c1924c998246148a64bc17d0a7503560a980a701a93256356875c99270d041934c9180821012647c6590c19254e22b829a880f0eec203488792a6002c007800d110d32360b380a10255322e0b6858f150932262f186390c01321e0068856990b00344484c838d922992640c3d10c2531fe3fc8b35020531f61e884ce98f706b454b4c798796133a5facbf509a531de25780b3097d31d656187aa98e7178c5c2447988f213821dbc7ad076e2a12638c5e513a531be3ad87590d862aa21dbcb95076e1e12636c5e90bce1e12635c59118b131a605d80b3172a1e9c54d81df8f42077c021820a98cf12a451e4c659076229a631c7b510ba17fa630cabd0bfd09b6136827504110ede25683b70979317e25e83b10c21317619f875a98b71adc47745f1895a) (ReplayFast.packedGroup 6 0x240c44c8c5d19ca135c46f80b90fe61cba0b6c009000e00140a7889111aa0abc07e831f053a0b7c01180270732237c05c816d109a12ac48484bf0c6620cc41e8a930ff60ad415b839b05a20774101821d119905b600280070012235416f829d029e22441cc88df0ef622640b688eb0eea240c3c1833f1076153e3908016873305b44758009000e00140a78891196215bc3d9416d8012001c0028c7f029f0014003800902da22640a78b1e82db0024003800502da1c6c00b416d829e23ac46a829d0012001c002816d114633dc42684b10b12106c0c6c717120505b646a80e3031a0a7416f88c3003202e425481010f861f045878b3b15262b9c5c882b505a609cc62c84e50a9e154c1a6816c829f235414e82df0012001c002871b11c6038c5cf8cc101720e645a1883b056a053c2c3853f0ff2222c59a850b1a0d0e6638d88e3173e330405c88d501c60a7416f8d05073233825cfc8d50e36238c071829d05be0024003800511320d4468485010a16237c46d814f817212a40a782b50fe21fe45738b35173d34260028007001222641a888d50e36238c14e82df00520094684853f10761354451483b817220ec5c84d0986a2235438d88e301c60a7416f8029004a136446f80b916860ad42c387f9166a341e08081870bb534160048007000a340e19f83510eb62262680c10316d20b525fcc3e917f131a60dc864518d133fe0da878699fb1b3c3d64cfb8052009c319860e813b02740944cf98cb6184a67bc029004a159426b4b638052008c3198ca916c533d62cb88050fda2e9a678c5e30f2133060048007000a228c2808cc099db021c16a4ce981d2138a672c009000e001438f8ce510fd339e2db853299cb00a401386330c6a2cfa670c009000e001429f855f109a12ac25f4cd7889a113c5c34cc583760d341594cb18ef62262656c37b05a132a6252842299331dd44814c8b8eea224263fc77f11212d3e3748b4e98d30efc57182b70e1e3312262c83b098930162f385e9152d2fde3e787ed0f1d2d0e25480b916862e9a5fac71911e52e7662d8ca8969f1b9c0424b1f8efa23aa572c3c107722a5a55cc4a915472e9c5568b8e91831ddc48148af8bd62412431c4850a751ac627684d2856306ec15846af8d621abc03447c783c617b416a80e70f111eee18b869f81a20afa30cc06500c61b122e1c4e50aa32304312439d87d218fc01f8625041b2d3c202410583c6038c1f4863f007e1e3c42288490fca1f1c043820d020a0e7416b44318cc6108a07fc3ed07de2a1a022c36306ca01a2021c7590eae0d8c1b28ae4807b1c64534871d13e21c6c51e87330e6a0b744c2890315720ec401e804513460c644df81e301fe010c530843114360f3c35b84738eb21d5c306816310c510c651683b107f60fa431f84310c4a189c2f586c714de30143568cb0886312a44358871161e20a43f68b8707fe138429f84910b8610c207fca6913e226fc0f183b1053a261448180ff149612c40218a610f760f445378a1b0bd61d241f4863f108e21ac3124045807a2ae438c8a690e3a27c438d8a3d0e661cd416e80e307620a740228473145a12a405c814f09820e66419883d15261f1c1698399020111ce53085e3130a240c07f8a4b096211cc5038b77040f0d7c1b0820688e70dbc61882d30753021c38a420797b601a4233875681ff24f42b2875b0eae0d7c1b0846700d1011607183b1053a26144818045145a1eec1e883d314de286c2f583e901fe12c4525893d154631ba07fc985120613944208b3b108e1d245258c6f17ee32b2022c0e3053a261448184a90172053c260833f068220cc3ac875b140e2a4c590815705a60db419c403d95721c7438c8a690e3628f4399873514ea0114530803d0d22183407f89a303560ec44f8829d055e0b744c2890306360d440e181cd029e0acc51687f107a20f4c1e58ae7143601a444783e90f1e032425884d30ace292a07fc04514c21ccc01e86910c1a06ac53a871d13e20a74157871914d20b7418c89bf1176078c1a882b30fe22a4c168836d06de281c19e833704c631a201ec04514c229d455c83b10e3a27c414e82af0e3229a438d8a3d0e661cd416e803d14360fa41038319137e078c31f83a910d621c458780ff10521fb451684a9170e0ffc270853f0aa21244218c5870bb2295a1d4c6270c4a1b1c2f58a6f0d4a3262103c35107d20a741578983128e24044d180e3029e28b407f87ff10820b5413982d309ca335c60f81e5096212d43c285871496322c52b8cc70ab6035429b40ff86a22c7c59d843117e900f638d8a3d1572011453083d1145a12a41e78a7507621c744f8829d055e1c6453487330e6a0b744c2890306a2053c4d18319137e078c07f80ad017611cc0d588bb05661fdc3f883a90fca2a4c124829105aa0b44034820701b60db41b7803d140e04640a8833c88e72614481860d15ba1a94537873d0bd61f3445587550efa14fc52b84a5032a17821d4c4a91306251c48087f10ff22a4c5738b1905aa0b440748377097a14fc2aa85510f0e295c54284a507de17642c384e083171a9438040ff85ba28f425480fe829f12a405c80ff90761302022ca7515720ec438e89f1053a1c64534871b147a1ccc39a82dd1306251c2f180430632268c1a880e301fe0ea415a87f70fe22af45498ae705aa053c2fe86370c32)) (q (ReplayFast.packedGroup 6 0x160028042840f00141034045800a0112554c00516411abe00286ae953f001454f4473800a11ca553c005164d0e460028390954b00146374039800a00e2550c00518352a460028b74951b00145f9492d800a308203dc00500f5240e0028bcc80f3001403c4037800a00da03ec00500f900ee002803a91f700145ed48f3800a2d2a477c00517b123ae0028be091c700145ff48df800a2f5246dc00516ed235e0028b7291ab001454848d1800a2aa2466c00515a523260028adc80d3001403448c5800a2a82359c0050d65230e0028aa49183025c0498ba0917b119c1eb48a98a0e046244fc4590889208e2b787568fe7095c12047ef82ae05023e1c2bf05860c540ea47b38952106a0dbc3c107722aaa0c3c1970bb904062718187020100960db81af152d0066252841c80130a74003c7231141001600c8009000e001401288910e4632623d0c0b909fb19141df8b1709f9179e1f484b10b1213822cfc0e10b3d05be092837302dd167e2cc8c5885230a440db82088a9f0d0414f88a8835b12c40d644fd837231a43888ae2889f0ed42f38600869f157c3ab41ad8b2e138a0c6c4b10b12138a014c4a909c9009e299848d0d0d009638e80188047068c0ce82b2803300240038005089e224400c88ef0052009c3bd88990d6e184200cc18d11aa00240038005089e22441a784fd0032234401280270ef61dfc3ba82c1113223ac481859f11ae008c46483130a1a215c0d6872f112a1c7c5498cb710fd008e46a801911a200140038009089e22443bd88990b3e235c15287751206063427e802311b6190439788951526153c1694023889e0094013801911a20b0407e832111aa0014003800911221dec44c859f11ae0a943bf88eb031a0d3c27e8029004613cc25284ff0cce238c20e88df01c60f7c254879f85a61e6c27244af855212bc423418d8012001c002818c8bab038c62c444f869e0094013801911a21cd41604187830e2e4a1a7c01911a223540048007000a113c15288510b3e22643b9877b069e240a2cfc025004e0d74161444f8012001c002844f031b063444888d506de214400c88d1004a009c161835d196113c639e8888831b23541bd818c889f00240038005089e23ec27888990ee60632278c44f11f613c44758777031913c622788fb198200644688025004e13f4161835d11ae0024002800705820c5442b88d50e3213c45b1887f11de078c2f182d10ffe200c5618717120604443a3888d108e1a9c25587570abe2132227c01911a2009401384fd058623140148009000e00143bf877b11d622642cf872f0c66113c46687f311de2a34309459f89fa001400380090eea240c01280270032234416088d5112a2a4c16982d10e3e21fc0f188cd062622142a7c0e30a9d13f600c88d105ba24b2278c029004e195c307444f8c8633ec47743998956151c25f4019803223ac1cc88c0880f0d346214399803223ac3bf834f8e2e23ea149c4f109a9018638a81e3186d00660308903000a00240038019002e1c6c64541b58fbe07aa0d8c289072901860028009000e153c00cc01900c206320a7c23d154d01860048007000a01843b9889880c323541bd8009000e00140a788c90032136c28783990632215c3d988df09520a7416f8061004e06c442687450e3221fc0f182d10ffe211c2f18b9d11dd06c600c88d506f600240038005029e232426d850f07320c6442b829d05be06c416881e317e906c62af87571a0a1ffc59d82b30372316a02ec2430675006646a814f11920a7416f8009000e0014448805d0a1a0a4c48181ad0e5e2254549805f00320ddc16881e70e3e23ca02fc29d05be0de407482d28033235416f829d0f66237c0048007000a22440a788c900ba14340d6872f112e2cec048889515ce226c46588db09520abc46188bd004a008c02f879f150a0f9427084e508de036c07383ff080a0eec1d9804103fe0c7408b85d50032340c1594019918622f400c81b518f5017e46a82df053a1ecc46f8009000e0014448814f1192017428681ad0e5e225c59d8091112a2b9c44d88cb11b612a446188bd0032017c3ce87a10f5a0f9427084e508de039c1ff83bb07661e9c3c2834d03620aca048c34f18a9017e3978897161e230c00480070032001402f833f06a20d3444c80910f0d06b646d8029004e18cc3208b3e80bf1cbc44b889b1676232c15a82b30166230c45e8019080e1e140d681b10082017a203c8c300320ecc1f08b8707fe100c2278cff00810a4e0048007000a322a048c3bb170e14fc3ad40858b3e0f94270405f8f0e335c203405d855e053c46484db07320c740ff87b311be00240038005112212a446a829d05be1dd43bd890311321f0c46d8091030e064c5a78b1f06da1c7c43f8ce50e5e225c44a889f16762a4c27e82d305a203a40f3805d0eb61d6429f86910d6e2e04477405d86da0abc46188bd00be017419f836705660e8c1c2824f0526021441187ee963f002400380050eda1c7c672858710fe24263978bab171102460128023000e0014013811901f6024403f817f0e3e177c3b681fd0dea1be410d47f38012001c002864111161f0e01480230cce32a23d9c14f1192140c5e34399804a008c002811b023e080e0b980fa82db0ee43c4414f800a002400388d505be053c448816d0a7e0a7401480250012001c00287750ef6) (ReplayFast.packedGroup 6 0x34aa69ac2230d1134ce3ad87571a631af40224d2f91fe178c5914d2d8ef628ea11dc23b001934ae40683249a531d74693c36106be01a2692c75b0eae0d845544d23884e1e92690cb2711b60d7c47d4d1f857a2eec1614d1d9a3a26d431e8a589a3b18d432189b6969f294c2a08a4680af015c5a74b6380ae2d8a5b9c05716e52dd602b8b74973b015c5ce4b4b80ae2d2a593c057164d2dde02b8b76800b015c002420780ae081a022c05700892aa602b8aa88d5f015c3574a9f80ae2a7a239c05708e52a9e02b8aa68723015c1c84aa580ae2a9249ec05712792a8602b8aa09523015c5484a8d80ae2a32496c0571259240e02b8902801b015c006400b80ae002a007c057001d23ee02b88fa91e7015c47948ef80ae23ba475c05711d5238e02b88e2951f015c54748db80ae236a46bc05711ad235602b88d491a3015c46848cd80ae2332464c0571191012602b80488097015c025406980ae01a2462c0571189230e02b88c28fdf0cec19b817b0fdd00e602b80390016003c006803b0c61346e2f186350bf9158e02b85670ac601a268cc15b0d3d2fce2f28bf299ab0bd466a4d1780ae01143ac8d1584ca0b0a642c057001e32125b5c0570b6a16dc5b54d138b122d32307c057039e3374307846716e934465748a9319c21c4416a4d0f93ca078c5274b9380ae2e4a1b4c26302c60da2359c0570d661a22643c057001e321a601c1831805219e17081e30c72178c0dc860110ba219c54987e70ff60b4410483970565343626984d709fe0f5a685c0570ada15c40344d098ac614ea683c591083534166828a750e7e292a682c73b0e8a2922681c68d0d0e0a0c1204cff85d61e0267dc28104812c7e02b8b1f0ead33de3ba8a6a95bb2b745384cf18eea280a676c0570d6e2f8c2394ce580ae0f4463e860b0c1e2494234826500d133860f1863f0c49336600a843f0485334602b843b00d215840978536977b05e45de4cc182b2065a65bc135067532ce14c821e8fb7199c21047d38d92274a0b4c7db0fa50276293852102d20272658c6670e1132a614a8704993317943cc4c918d221244380447988f2322e02b82150091254e23e895298ff0dfc15282d898f71c0c637c255012931a61bf8c5d908e22d43b24c5b84c60cda62ac3e90d922b2a623c3bf0952178c5c48c471081312e1df84a90bc60fa431b8c47108221ac5c487630c3d311e59b8b0f0bfa1d4425e4c438756129a61bc3bf07d218dc5654c3389522e0220cc6630a161062610c9c3054a270254ac2df1529306e4fe81b91351303e16f82f3134d2ffe0bf838c977b02a409f4ba596f214f4299815708ca16125ccc3b90f012e360af836a966b12a43c8871507de0fb4043878082030a7425480e301720b8c55d87ff100a2c3c59a87ed097e14fc0804aaf955e2aea5b3c057001a003c0058898967b0a1c01cc0570071016e174805a926b0a7459e457f8cda24d2158c697056115ee02b815300d100962bd80650afd007e00f8024836f007c0db410585ce041207fc03301fd2d0e0188c46967b0b8c5a148f191e2312a2a7c2f30a9d101e1798406961b1ae466845438e9a150a459c639116522fe24688be89ef17ac27b4ab389da32fa01ec71700791fce0d387f288ff107c23f84229503015c006800b001e21fa4c2c057167900e60068038930300540e9497d854a0b524bccbd5170d25d61a8897185be2ef24b2c8bb066d258605c82e30569257e068894d86260b02484c37b155513e6676887280af13e44c2871700ad230617081b90c0a2c344ad47e1834e07523e2c35d0eb9015e02b897c8ca70dbc3294623853a0b522f4c5e9033a17fa02bc0570c451e5e16a87e10415155614e8c0e89f3015c5404479886220b421043bb8bc618820d2c221043e06940ec410786a20a7415a40f58962165c5c440978aaa0eec25e40938f3a324202bc05713021e5c02b89810e2e1f1203bc2e901720d4414e8aaf00b501d623d847880e70724161405b86f62aea02cc4430a65015e02b8107173225f202bc71f17fe2d9c083897d12ea2acc02d807300ea01dc02b88c1078612c404b80930bba161c07a80590a0613fc4a6895f0606242202cc9750bc6016c039807500ee015c46083c30962041c4be8bff0d22025c04985dd0b0e03d44b080590a1a257c5c48bdb171901664ba810712fa2acc5ff869101ea2534181872f112e2cdc5708ba500b1041e07a850112c213d44b2850f129a142c4af8bff012e024c02b85dd0b0e041c3538971077e1a444bc80590bca180c42e8ae709f12ffe3ab80578abe015a5fac13d06752fce34985fe929f12a44a74be1827a14ea5edcb371081016e4b285ab00b52f6642387ff15752f561d8860a814b047c08e80a501f52f3606884d2978f1084416842296f719140dc8b7b11fd2e8653f8cb2973f08fc3464b7585820af40af8b74973b0af45c9c35906b601a25bbc2c1057a1834307815f08ce2dd6133806896e70ce419e816304b201a25b1c315062e01225a7c46902c601a25a5cb270aea23bc46a8b3f86be1d62593c75b0eae0d8446a4b2189561e6258fc6b306ca1d6a58bccd90c011a7625284ff0bb10ef634e83bc92af1d2461948a192ae0034005800f11412b763bd877514e9218e4318536910b2534006800f00162212569c29d19e12aae14e82df05a1010e51a8cb713ed)))) (q (q (q (ReplayFast.packedGroup 6 0x34a40eb8d9915162d9c16d81d7123236646948a8b001e002c6c5876b0b4e2e846e38dc98cc622426e3c00f0ef225b25d0cba10d0d362e2998537196a14e46c54d2983ae0a246888d97174124665bc8d291a22246445f853292332de448c4d1185121a1a0ebc75703ad1eee32b8da883af075c32b82db1a221eea6e2cabf1b6614ca688cd1115b93706005848517c1344668883851b8216d45b58dc38ef62d9a6e0c3851a222afc6d98a8916ce1dec6424dbf8ce60c921ceca6b142e29944dd89ed1472267c2f5839c9b5336142d28d4b001e002c6d48b669b7b11641d683d48087278402189ae8f771d5c3dd4db59406275414f83268f77075c32b8add0ed21eea6d3cd8713ee2e9c4c64d7d9132224c3bc88909a2302045798d2899270a7c64947bb8e4614dc299817b15e60e0e041838c83af35f46d382db1ac204f46d9853306621d7409a83351b320ec41c18db5072a06c4041827d00f60f141e4806904d236ac56e8719165a18cc332870503ae12443dd8d110ee628ec4f78a1914ce26f44d0839d83c60e726ddc6c90ec936ae2d18daa9b6b14cc1c28a890b4e003c5b3877d11250e0e1c083831b6a16946dccd4b0ee62d9a6dac71d1b0936ce57983ad00f9369e3ab8da69837306c4e147d38fa6274262ac69318a92e6e53689ef13ae28ec53389a10d9215545cd87649597298453a8a3d1436250453483e91595369e6be8d991b4e0e4c6d9827d0512020c6d58db509a614e46b04db78ee629826dac5cf0e0936ce0418af30a6a35f403f853909a609f414480831b4e36ac2808adc9b6329b43648a669b5736b43824da79afa35840bd85391b5616d43b585a71b5a353c007800b027e01946d34daf86260afa6d6c40d08be0a6a6d5cd7d1ac205ec29c853308b20eb46d3cd8b07ad35f63ab8d7c9b3f1b244a74d7d9b3e369c5bc8d291b2a198c33283d907ba003c0338533091a35f26d4c76f1121369e56e8b791a522a24007800b16ce0f643bd86631909369617b82df13d9246629d800f001624641ed4da39b461d1c3a18a009b47281c3a58a6e8a73029c29c4b11962228143a58a6c9b4329845168a1b14d2311c51e4d9f851209f46ca87049b3b0f641ee801312313656206845f07b9364e3318d9485b70b6c6cc800d1b2618244c2800d050206a26cdc29b0e0936660c1817b0a6d364e6c98d97881a36026cac3d708be1c126c9c01507ae117c6c04d8d847206a26bccd791b19364649487471409363e14482810d11363639d8a749b0309f414487049a53060c0bd85349273020c1c9453982a604fa16dc08105b6020c29c8392885b28f4534842d1435218e49c8d290ee2293229cc53905b6020c04080110b6a2a2c2998863086604fc0318153048a36046c5c41109a52d4614f8b509b0300541eb86090cb61924317c1a90e4607ea29cc0150c5e14e42198d809b1317ac3104d0f9a1e26ca6c3c9f7095227d229cc08105b6020c1c9862f05b6020400a80110a7204fc0328d818cb20f52317c2db0c5d14e62da85388c5f2de4041808115120e4a16dc08310c60cd431786090cb619240d482db03f518be00a862f0cc60f5c033845908be3602688ca1b137e29bc53a8a61147a29a44f889a307d215fc0f180e305da344442e4d818a6612343328d7e9a532cb46944d7794b628cc52c8a1107d213da694c6010afe274c0dc89b8977716946c2473b8e761d0c536462f8c5e218c1988bbb0eba2b72641cc8314d52eee4318135010200542da8a89086611f41eb84110826199c39085d9070601a40cc84d31776029406a81c5173918be00a862f0cc6195c1ec462f802a361c32c865b07aa019c22f8d811b0e18bc6948add9aae2b72317c6590b6a1b9c6bb862e9b0f00541ed83d900ce117c3338d81002a2de454483db08be0f642088d290bb236166ab8d8394e21dfc52a4d81891a35fe0418d7d812a1c126bdca5f14ce26f44f789d710cf0a7443348af8d9222ba596cb2d14b617ac52c4d798e761cf45374d778c12020c00a87290a6614dc3928433066a0f540d4866103f535d651c859114a518b631681a89ae70af4161831301ad34a66b984331a5135ce29c83310eb918be304801507aa116422f8539091e0cd41fa862f035135c609a815f067535be56082d09adb01a421d89029ad71a2435488e3196f2e4c65b417982fe05e419e4285850a0e52054c179015203ea6b4ca670a8e290a6b3c3e909520ffc41487ce9acb06e4179820a9ac721dc43542fd85fa2ce20f0c1e10d9a18826a5c00d1a9535864318af30a75357e2b28aa50eae1ab4554815502be3576431853b15e6135a6adc7050e0209e412a865b0129356648188e31741355e3bd8d558ee629ca6a9cb87097a12ac5174b09894a2c226a8c65b0c1d0a4e06882929877048c61d4d4f84fa1c126a6c4250a41352e005800f111d0986383870104c202526a4c7d70f4d351e007800b001a005a6a2c77f146133463bd8a6684e301a41e984ce84df140c68584d2833b16a46684169833a09bc1268168834309c40d0861703d533f631a82e50e5d335e3688cfc997b335c65e4d43819a0afa6a0c5470a4d34fe29b8533026a10ec034416983d605a40df478190021f342f687809a7b15bc3ad4d3b86060bac4c541778bc205dc2ec4d398e961d244fc4d3191b634c43ac87571a6f15dc0224d2b8446) (ReplayFast.packedGroup 6 0xfa44344e0b8a062f3261ccc39140d10b6561842c9aeb35d45394c6798ce28b2580cb0115b938266ad86889c0f033c13740278882009a702c2f713b1380e13783209c0311042d2853296031d5c5804dff8a6e14ec2da8af29bfb293c5a98a0e9bf728d45d3899a9bf328dc5d3899c99cf16dc0408ce70a6e116457986db1bb52c0602e8d830b4e2c042994d49801604cc68480689603169c6a486db0ed9233e58088ce9bef2b0c6704df5940629ac50b89bb14ca28e44f682a50bd60fa41b78ce1064e20444394df387d23382021c9f713c20dbc0214df193ba2e244f44def854a1e426f6ca25143a2e245044d4995e6378c2da876c837b35240de4deb86de277a6f4c2a513d9379e0f380e701fd369e6d389da9bcb1a1c141868c9a131bac1188688827304e403c42db85b6358468484d29bc7121c5794de186f6276a11dc23b0d11376e09781391bb601a26efc5331a1214ea6eeccb50cd61b643434ddb846a01e26ecca3b14ce2e2450c4dd586de27ba610cb8b1841374e1bf89de9a1305f429c41d79a12075a488c2eb1b4a2702101c11f1222080c08d4dd1882210342ec41d783ae2b726c5ccb507ae119429941d783ae34263ab8c118aca129a0ebc1d7082210341c98d82923316d42db89189743002c09f43938b4e1764197c55b094d0b6e2998d8b01022bca0ebc71f196a0f5c1ec866b00ca117c2328d091512339c09f800b0dd20a5c382405d80ba195c16d805d1822075c6e8871d0ab60e4c19787171741374602e81d708ca373e33183dc992b16942474c1180ba075c232876b8cae325202ec2db1baa075c3b5805c87030a0413e826880bb375430482db18220e4c19783ab075a075c232805d0ac201a46e7853d066a0cc413486ff1ba501766ea81d708ca0b6c60883ad07560e4c19783cb1ba200542c28063026a058c5d0838100b937461c28dd1001e120424e853d02ae16121c9c3ad0d1a363c53f83350a7a060c1c94dd7871e35126eac1d71b9637525d0cba1072937566ea82db03ae2cfc4684dd585b630441d683ab1b2a374456e4dd384d2360437b848f001d37461c28387001e16d4373848e865f060c1974c1183ae30446e5c55b0aca360e6a78d829b5728ec4eb89ef0aaa26826a7c77b0efa294a608c1d712731024253476b91a214ae1af8aa485b7075c16d89391b1e1dac32b852a97f327ec4ed89a9140e270c4f989ff13ee26340f1859117f11dae00a8241117e060c007452b83ae30442ad852b05b6075c6a784088a5724e40eb8dab0a561dac3434dab92720b6c0eb82411b5637262ad84089b57075c49c824105b630441e885631272075c23286db0d0e1a2422082551b3533ee180838e8483004c221824092730b6c32b8dc91b9633ec0c181d71b5637442af89389ba3060c6c28dcf8b4a17346c0800e9b57372c67d81830b6236ac0074dcd8ac201a26e5cdc903ae30442ad8cfb030624e46e481d71822156c67d85b11b5a060c6e54dc98ed233ea6cbca2b095228ea67dccfb075a365c0eb4dc19452280c5358a3914ca27542548b870bd60a7c66544c59452280c4dd899f13aa02e417c829f098934460b08163058533ee68881d718220b6c32b8cfa9a9f15946c24d2993ee038c4c64d1183ae3044391832f0ab634441c18dac9a230cbc6c0838c98230b6c0eb84098cb22db21c7c827170d0e2e18482c085b7075c16d838f030614ac688838b14fe0e4e246800e87170b6c0eb838f0a5634440c184090aca156c23283d70306198c1c981830b6a0e2c1c64409894e005445f800e871f075c6e08409071e15942ad86631b0910265bc8d97094d0e3e0eb82db1b82103423284090db629fc1ed855b099a15942b18c11046a1c5c1c5838f071a2ffc0bd80ab00f10e3e36d8d4e87170e2c1c48b67001625b43bc8c8485b7075c16d855b071e37240c18d29127324e42de4d298e3634a26d5c27d051236aa6e5cd8107253726694866303ae37062328cb507ae365e009824094ab1dcc3bb8a549a530e3c0eb82db19f71594655c55b1b092e860418dad1b010e3e0eb82db0aca156c232838f03061dac2da8dad1742353c0078c958cc60f5a5d0c5b50ed6060c6a7891996ce371c5b5438f83ae0e3c00983ad04810e3e19781d708ca0f5c6cb872307190906120853c865f02040bd8af30a790b6e0eb8b791b2a129c0098241065e14f416d81830726060c2af80830b7a1ca41c747bb9a8a1cbc44b8b37161e18045c38a22865f075c2328b791b2a129c1ee866315ba004c120853d05b7060c3b585b51a9e003a120c15702f604fa0ebc2db03ae090448c86091b1e0cbc6cc8ba10f7634fc29b823706621a2437b826897431da469f82370ece1a22197cc9506be0d84197806908b21a3257ccb930585246612089190eba0d7c1b08331195601a248cccfb1b32090457c8ba103ae0b6c48c8cb50a760cd43464cfb9b32090457c8ba11b82075c16d876b0b6a169c53f8687196a1d5c6e48dc716cd2e866c781d695f3366412081d705b6016455f85370a6601ec03e8331196a1d745b38af9111e198c3b78c8495f3075c1208d3f046e2a7248cc6631b5109063ab891905b636640eb8d8f15f21eec6cc81d71b1e0b6c57c88bf0ed6169c3448dad048209543824af99b1e14dc57c813f00c633ec34486db07252be657c800a92331d5c6948d990726)) (q (ReplayFast.packedGroup 6 0x14ac56e490d935a078c4ef476b893a3252296c52d0ed5224e2f18b52911f375450248638db629fa3bcc6e70ed91dae6e580268dff17ac31241d7804e11940eb86ff0ebb195c6e746ff83ae14b638b80270ab6159422c428b93e626ac5098bd113b9075e013828b0abe0ccc013828b0abe23440eb85b50b6e36b400786e91951075e013805d03ae119416dc52d16e5009e01382db075a14ca345c0d7121918be596858110da17f46bb462d8c5a24c44e9462d926218144dc42db8eae0b6c58085f98e2e116652a8a7507931df452b42db8eae009c1d685a90b4a003c6f28b010cc6195c1e482db1b3a14ea16dc6570a020b6a1e4c027075a16a42d2800f1bca168c02e8b010e2e193433286630cae161c319853b026a11642e883c90b6316c46d08a748b632cb43b98a6d143228ac5338d9f14750f261d883c90e3a01a414a81970e0a382c3638d7b0ee62b2a22cc3ad0a7604d42d485a5001e195c22c8d950e621782298c7731af511663268665002a14041e4871d0bc201a40fc86ff0dea3022206c9df0bf226421ebcabd12610e4e1b789fc866708cc539877714a508ce3ba877f14ad085e4e381b9135907de1a88b8483eb12a45c441db85d629e2013c02703b6009c38b81d7004e0ec410b875703ea2c545f081f70e3214ec09a8c9700ba18cc32b86630cca1dac033823306d60cda119c239001a1c742d885a51af6218c42e8ae9046629a450d8a3d07d2147a119c77114a2343c0888a4e83ef18cc4468899111e1dc444986570cc619342d1885b111621fc62a801683eb009c38b805d03ae07d401386570cc632d45f088990ee6223a0edc53308b21daa013c1db03ae017411980270a6e07dc1998a9d15b9009e02e81d703b608cc0fa802707262f8429d8c9700f60ccc34587570db636a21c9cb79040e0a2e56e85a71b05009e0ed8757004e2b72119cbe90ebe08cc55f8d3f1122226411b876f153a223a119cbe904662f8464b8891113201ec3bc8da90b4e224a119c531067107d65cf853109d5009e01386db0b4e36b470441db8eae2b741eb81f503ae01746ff813b03b6199c65a8a89001a1ba411c81ed052e0a2a0edc1d707ae07d40ed821700ba19ac208840d04661d5c1c98dff026a24643748239066e32a41b5423383ae0174316823318b618ba0fac75703b618241eb865b0c5e075c02e8bbb162a14ec64b8bcd04660cdc12f875d0e5607d4240c481091a1c123aece0d0b621d725e6c13500d2117c7118d84977714cc3168af31bc608cc23e833704be1c12317c1d719ce18bc2da85a70ebb36b460c462f8a6618b45798233010618ba316c5330a6e116409a806887af075c6e28b1517c2325c03d83d70eae36a21ebc891164e169c71041db83b6192432786511bb907de0eb8d3f06be1d720edc1d7042e1924327865107b232d41eb8d8b1ac22f8464b806703b61c7c5e681f70eba0ccc31641f78c92075c3278d8b196a325c10b865107b22f8438f8bcd07ae019c0ed8bbb03ed2f3603d8da9040e1d7a0fbcd8d03ee003249cc233035118ae53489bf143628f44f88105134516f66f889e089d708fc19e421783ae0174275821708ca13342b184cb97262fac57c4217842e1c6c10b81d709d6132c31586631b1632d438b83d700ce325c2de8083091a199404a8d928c5713ac10b8501198e034c70581d70996198c70c44cb8c120f4c3998b9c842f075c3e28d8309d6075c10b8411099618ac65a8e248c5718241e98af8842f075c3e284eb00ba134c06980cb1272085c3248bcd196a0f5c6c58c9700ce117c328871f0e4a18ac6bf85bc979b0f345c98069066e0ce4119822f0276224444c807d1b8d085e49c84eb09a6032c0eb87c51afa075c275805d0f8a2f3426980d3019624e470f8db308b20f34025866b192e085c5448d849b672e4c6d980689c3f18241e98aa1172636ce19b82331af924e627584d301a62f340eb87c500ba24e46d9864f1c330f5c22f81769b67134c49c80cb179a36cc65a866b0096362c64b8e1f0b4a085c03d8da8842f0704006823903da0a5c19b82b9042d36ce26980d3081a0f347078b9300d20cdc19c8237045e08cc09d8da91b8924e606983d3172601a419b8339046e08bc119813b1b8a169c6d444eb9272075c02e8db31c3210441ec84eb1c4e195c28944eb89d614ca713ce1908220f6430481d700ba36cc5f08e270e6e143c46f4e2780ba075c6d98e258f8a387c56e4e238b4a306270fc5a70a65386670c83d90cc6387a60cc00d1b1a306413d870483eb00340fa8d8c9c3f075c3e28e1f1b05388644c87791125387e0eb87c51c3236547078adc9c3b0dec4f64e1b827616a429a4e198cae38626c6cd8d001938660eb87c515ba19641ea845f1b06383e2d385d89adb1b6c6b64db388b22de45c98609066e0ce457c813d0af608dc1198db29bbf27f44d489ff10ce276a0ebc1d71c1e3724331876b196a11943988ddf09a5385e3998e1704c60afa70bc733058138566ef8d6115e6020429c4e1394b226dc47f89d09c230dbc4f44e0f83ae372433183d89b93195c0eb440985860af418b80d683af075c5808dc90aca10226e4cdc91b0521a65078a31149e29444d9886913992f460f18bd09b932c046e481d69c1b168c2994b018eae2c02216ca0714de29a44df89f118ce0a940f185eb085a1eaa434c5eb05f6) (ReplayFast.packedGroup 6 0x28e453285eb14e2280c31986670cb6285c52e86931c5a28a46c1855b1616358c29986c7196a3722716c4a9077e2c4c152872313d938ae07182ed05a935ce05d8d7299e7039c0598cf29c5320341934c5798ae28e2713c9b7137217ac4d689af137226942548d8c94c7298c4f58bd11371389651b8abb13390e0e04083829ba305540344c1993be27045c7898a88a3114460c4d49939e178c4e846f786de2282268c55b16290676262819d0a6508ee11d8d4900f505c62ad8b0b1ba21bdc0b884d08a7328145158a3b13de12a415287b489a3156c58584ff0a721342706ce0d14c9388e1f48e2197a22b146704e1f870e161403c4e1d8a6e17745d0c17102a22e8270cc55b1616135c2ee81710a71370621980689b0b27d44868c2513bd2e6636d86a5159d1f1e3a087c6962b14dc26b817b0a712b3e6c786890fe61842545cacf11a111062208e19162a2a2a310cd5d145212a43108dc710d61c8c53589ed0e96361257dcbbb0e4627b41b687211aba18cc6e383910a7e23445ab89d51b4a29942f18a39145212a450182a514d61d2c423886b10821ffc4bd893f11f2370457d8b989b8f1a9c6e34e1991c610f26e4c76d02f63722706cbd113d91886319876d0d8e1c8c5a9862113da285c0f18667137536363a58d8c9b0b0a944234915912a2a4c44d8ac3112e0bbc0f182a5122925ce4b98d8512b937fe006800f10b522ce34b88b29bb7376c5084df58c4a0b3c3da4de38abe0e426eec7231ba9376e52c8a2303ea28ca6ebc9ff13ee27cc6c38b889b37234435f8d9a9bab020404186e71b9f0e343b64dcd936a2f444f34dcb870a24b403d4dc98a6e14e426b4d9b91a215a414c8d9a9b8f371c46887569b8f018c36d86b304b21d626d6c6db094a247438240f18ed21c8c19a8536806f03c401b4da983aa34426bbc6fb11c61aac6bb43359bb60cd41c64d73816606da6b8c5e315c206dc2fe4c35846e2fd242ac7471869156602a88550ab133de0ac815b057d30266b98d7105852eee56e8d5d19ee2eec3338a1b15ba36a45348a730c660ccc51685871812168c7028a3d0e5e2eac0fa4bbb99ee2eec5398add066626fc53086331812276417d872f1b5a225a6e2ca8f0ead36b660489d9167623fc6d68a0699cf1aa46734cf797761dd45328a5d15ba36a42c386330666157c60485a313aa28e46d68a030e8e0dd44b48cf70d921d9445b87f510da23fc5df89bb0cce285a6d4cda915ba0ccc6d9c55f0eae33ee37d8cfb11a936b62af8b269b5336a456e44c9853a1d0c2f181b905c2132425d886a9b531e0c1994da185020ce26c6c29f0f69358e50b855b14ba29942f185331b1a109451c867d1ac62efa6cfc08705ad3676117833680c30a940304d958ffe0b426aec56511b625a43ab88d5151e05546ae4d938952277a4b6c00f12d912ee59b8b3b0976211a6c6c55b1c1a32d42ad8bcc9b0b023c044896307d210126bfc3e9183d35f6189899e98ab128c62a4d77898a17740a885369a1f131469f4cfb82b61772673c43b173d32de221843d0a260362655ccb700d111ae251846a990f158c69f4c5b9726316a642c00b190d316e19c8337026a2ee262ac6a9004e11aa60cc4550bf92ee611b806888d71aa421d855d08d5017631983b1177201723f0c2570fc130262af8d3297d705c45f4c151032d13ce25284f30bb12f862ad869c979b13b42674bbd93fe1b245004bbb95ba2de41994ba58b5214da5bcc6b7069d03be0778036962b055c29e44038f6e20c420147c786960a7c192444d8bde1f1a201c403080a113424a4b018ab6382a565c60700b92a2612d833694f338745394a55826a075a431c4a902091eee50c83e914751de60f184c9053a2b14656475d97260ce221bc5370a6604d421b80688b0b04f455f8ce3067214f42b184c502c6116c2c246f78bba10542ed452d80163212289c6df047a1a22262c55d1b9910f622086dd0d0d104e0e88af888231b24482431d887a003a17fc33906760a0412141f98ee629b20ebc26306d5009e02e864d00ba1c7c01340d9801e04ec29e4027804e07e42b2805d08ca03640eb41f983f232ac01341f981b2009c232805d03af193c1ee40d98c9201760fc852d01b22de4013846507b6075c02e853d11a2157c2b580130a7e144c3908b3f177a04fc0b883dd082610441ed83b10c66218c3338759165a1c8c002833f063a047417f84c51bae1eec10b8a228a27009c37b805d8a5a009c232875d0a5a0364013846507b6004c1ee84111b2a2de40eb8ba50a7a1584289805d004e119429680d907b6075c56e8b790a7a04ec3bc800f10d31ba43b64513827e05c42ef424786a2275206cc0d903f3009c232852d0eb903660fc8dc9075a004c29681d7004e14fc02e82470ad6157c29e8bbd027e05c452a8721078e144c00983b10c66196c4318759009a1db4002833f0d8e036408c84c50efe21a252ac027048e1bde2af83328c130dd461c424783f237241d681d715ba1c8429e8013004e055c09f807f0a5a11940348121078e0054304853f00ba0ec4319865b10c6091c3b687230dee09a419f8b111bea1dec51589bd19f628ea48ccc670c5514ae5c9840883f314b40eb802708ca017432b865b0cb214ac1ea80150e462dcc3bc81f902ae04ec00780690dd20a54604452b8a5a075c01384650cb236f429e815700d2))) (q (q (ReplayFast.packedGroup 6 0x18346de81cd0386340a56bcde50fe61a320fbc71b03ee28ac50285f901e21c5c53a8d911476297c533832f14321e7c152871d13dd1e7e25485e318e90cbe2858739065e11e2206c2a505d22b5a0fbc71b0e3a17e43cf8e4505ba03c420689ff13fa361c4ed85e3164a143c18b8319065e270c61089a903ee27ca592c9f713fe03c44c68b2513e6142c5fb4b25877e0fa4082878f1352210418a8b0f164a270a206cd63081a1dcc38b8a60881b17e43cf8e47081a1c5c4134bf78e2e11e2206c5e30e82391407884a9081a0c5c18c8c21108e1ffc435832f19220a2a197c4a516121764089843108420eac197440d8bc61d0416e80f10e2e11e47218bf706ea392c61082a5062a10344ee4479894a177c2ec815d098a065c040807f08f2393638487070d561bb2723c5e30e8217e4285850f1c8d392e25485e3108e1ffc4358abb192227723cfc5f901e21ce427a879f13fe27d44fe8d870e72142c4f984f513ee143c4c6804b1c961c744ed4e4b8c6e0fa42f180e30f1e04142e18841135238fe0ee8b371c7e0872724c4a90f430be43d0461d8c3a1392721c98b054a390a3cfc5f901e21c743cf8d6296df1c5c534479f8e72143c28585c11c92288c5b789e71332284425480e3054a0e4c17483e90f3d39263a087390a1e13d428585e31c8f1c5c3b98bf798ce286c51e89a313e20fa45fb4e458ee61c5c5164e438bc6263c4c984a918eb31d46484e418ee6268a71fc1ab15c538f615283a917a138ee15288470ffe016a6b3c26300d1324625485e30f562af41df86371126359c2fe86c7192138e671a8a1a9c6f029c0a980d69c6b178c1df8cca9c6729345108a57139a26cc52889e5099318e42644afb88d21184384493d8c7e26d2078c0f115f624f460d4e3193a2271c4e789c9186627126d9ca311076265a60dc0f10e2e03c432b8c1a954b2a94360804498372bec6d980f10e3603c433280f10cc6306c717ca691c331ddc5274ccb999612f260dcafb183636ce6d9878298372bec70c863318360e42716ca070eee27ea711c9ab0a9e271260dcbad0a7e15ac3b188d50f612eb6530877714991d8e2f18e1d178a1d8c6c389f318362eb25e2c9d9143626fc6338bc48ec71d8c41fc777141d1d8e2f183bf17fe2e1c2e583e910661d8c41f4e1d945a1ddc5104e199bfe2bea635ca27146e31ac5284dff96ae23446994dfd98ea2d4a6e9ca2d147a20ec4d14dad8ab61404267420d841a187a6cfc0f90155366e1df8a1a9b27097412f82c2887710ec2ae85329aef002c6ff45fb835617ea57dc0f115f6299c6b1c71718971dcc5344afb81e2195c38b8c4b140e198c50d86650e3628f41f48a610bc626fc38e8afa989703c432b877314be178c33186650e3628ec38e81708407034418b850904052ec65d8886a881b178c1f48c4b135a277c4868991054a33841768ac5081933263c780e305da367c4244bff935e2724179829f17092fde1528bf696931fb43e74b15877e0afc15e80ad03562d2257dce2113e12b2e53489118ee6299a413c77314791f4e51587518ee628b22b1cdd313e9134651e86c9146d0cd63e989d8846b28543648a1a835f289c3648a2c82e3281450c89bd1c4627ba078cbbb035e371c0d78bbb0db61db43918d8301e205c458a8acb09a103c65dd81af0db6360c3b680f11aee08d40138acf0cd508d636d84410eda35dc2528dad1b1e131470e40f197761c8c39086330cce196c0788a0314ca29c45148a17147229744f687410952178c1df8e2d054a1ed43a88833170d03c66c18bbb0e4206bc36d84410cce0fdc32d87230eda18cc62a8d7707ba1a246c788e70fe60e345ff833501e2067429f8259046a01e405580ad05b2158c6968621904e229a2b1c2dd057a244216cc77b145506be0d78bbb0e422bec32c8b2d0c4206bc48a8afb0cb22cb45dd8de30e42158c3198723072235144688b571852308439788971676298c16c8e1294c71dfc4fd42d9912a2a4c44b8a630e960b646c9884695f706bc2b1866b15962a9435b875711a2098c30849158aca0e422b1c6670ac51b0636085690ead158e0d78bbb0e42196c59685630c43280c5328a3914ba2bec310456397761c8c5dd81af1bc61c846a28bbb035e378c32d8b2d0c660e446ea88d11b362d5c36389110e5e226c561877f1bf90b661528897122a332442341af835e18cc5dd87210e46158c16c8b11140a28ec5338a6d13de26f42f582ef122a1cba2b1c5631776199c32d8d83162b156c2998cb51baa171c37486f51c39171e268876c8ac706bc2e3856315c31dec50245c78ef629b22b1c65b165a199c5dd8721162218cc28c82d914be28ec53388fd12fe1c8c51589ef0a7228641df84a9054a21744198d670c0212f42608b1309de09442e3814d0ab10b663bd81af9622299453585eb1ac606bc16c866b02e2360a16cc9bb17761c8451c8a651596196450b83e905b21bd470c8d8285b3280c391876d13da0db458a81e319c2158c43986bb010e184461281d105c227520d7cd6313762eec3908a3914ca17ac5388a030c6628a42548e2f14ba06bc363872313da0a9458241af8d2617ac4bd88f90e461db44f6836d054a078c27887ab0ffe21ac55e82d903c22d0457080e901ce06bc07f4e2f97761c8451c8a651406196450b83e90e4627b41528dc998ea33826b1cbbb0e42) (ReplayFast.packedGroup 6 0x38ce01e87389c5b12a414f8e2d1c6629d43a388550f6a21043f881f511fe28645e989bc9c6712a414f8741188e1ed43f88773143623fc5e989be9c5b12a414f8e2d14ea26841a0874716462e0a716c4a9053e0d2c3a087b50fe2389e3b98e239706268a70ac7731a95238633184a511c138265c189988fb30a5c3ec410b8216382438b85e308b2306c5d64b718e0e2dc4381410b8216382652787170eee29a25c8cb911345341e4d18ba713e118b6005800f0c5920fe47f8b1b17a120ee005800f001a222a17ac2f5131518b600688a2817f0b7c4b882b5036602fa085c10b0e2e38b2085c56b0b0e0abc621871708b2361c41d8d070952306c14f862d0cca1c740858da30f220fa43b1c83f143518b61a082af175a18b4597853f0ec5341e60d86630e3a042c683483b9076361e6c38a3c90771164254829f068237ec17a8b8310761fc429f8d8d0f6a25a43a38a6e9bf7265c3bb89a29bef1a946c74bff94160d045ff462d965e0abc3ab89691bee1a4442e8e23077e18b26fbc2af0eae25a4348854f1c4d310e38b8e1c9837195c63f4c1398ee35c23ecc6650e05171625983ed0f2115ae2b5813f14ca1f642e285e3182517162b587d9027e1714609cb7914b917162b587d9027e280c51c8a2914ca306c2af8341053e12a42e2879f0f6a285c3f884a517061764286899e8fb315ac09f8a6518361f642f185eb14ba29ac5678adc96a314342528c12959f1a9436d876d0e021a1c56784a51b791f6609f8a030ad628e460d8a29053e29c43a084a90e2a204404387b50fe20d04532851915ba310c39189ed1b4a38341b78971152a2aac0f287c716a209340df87d906921f2c6464c4394520a7c1a08b83133e17d447f879f1376285c02384a50a1a374c2108c430845378e1b98c929ba712942868e0e8aa702ec2a984be973702ec25f456b827e294c3be813f055e29c409f8a030666294c5148dc70ad510b66d1842c8e771cec5cd4dcb8e8e38ea6afc6a51c11311e31b8c4683ef0a740fb4ced8cb233b2449c637112533662558cd89523357c5484d6f96ae23bc6994cfb85a603a40738d6e987f1d2461f477980ae33ea179c2f30ef1345e0338d169b6716d422044cb80ce132a6a0c4cd1c2907862f581e099b31cfc6a04a95853a2a52120c6eb1b950166120805896a31d045a84c118c6a1cba20cc4a5083118261918608981f169c6f14a998106336244fc3ad113d015e13380568b8b1d2c3a38a6b1b8e29ca2c7c6cd03ce36222b5c13f13aa299453585eb0e960a7c51c84a90f9a203442387ff1b1a1fc4419834112f624fc47c87231b4a27b4048836f00be2aac54a8b3501ce0c940f381e50b1e171411283b6887b1dfc51044178d4a10f21c8cdfb13d106de50e8991081a277a0d4ca3d140e268c63389f1054a0ea4206413f8e2e04fc07881b718fe1c74085c6a70eb225a446882591532157c2b5871b04be30541fc87030dbe098c608839117a614440fd8739083e042c087868d035214bc0558034872325a4353875911a237fc610855f0ad61c6c12f8263067e14fc20b8cc9181e0e4220bc709082e0b741c844178e72105c11041b7827e378c38e81b6872338746648dd30eee36ca0dbc13f1bfe1c5c07881b7072215ac63f8d068ad715a42b588d111aa1d646c8c25f17d9341e5e985110e72332401e87771c66293a0dbc71b036d2fb63848c15053506de09f8dff18421c5c0788d070c1231fc6ff872d072214fc2b588d111aa1d6419f825f04c62fb43818c150dda0a1c10c82dd1c3a06dc6644d878eee28c2683c9fb13ee361c503898d1a0e276a5f6ccc9181e2fb41ba8dd2999327343bb89d897db387460781b79ba606dc3bb84a914612b1615a8d8d0fe106de59681b713be27044c589eb068233220dbcb2d17da06dc4e4898913a62b1455d41b7965a006c1a08d9103ee06dc4cd4d91868228dc4c98cc99b1a1fc45c141b783ee33cc4cb894b121626744cc874b1b1a2cd441987f10b8a0d244ad81b7170d2fb650e89c713222fb45134c7f8d821adc2394bed8aaa2b163a583a8955f2fb450e413f8e3604fa413cac50c4d1e4e4f28bd11365158e4fa8a25143a28b44c889df0ac628244d6890d01c60fa463f8cc910061c3c6fb42e3896a1e4a0fbc0b905c62aba09fc1f701e217e409f8a2b147612a441387171476299c6b1871d1c8a28644f789a116ee04144de48278e3a17e409f89d7147628ac53381f701e21c5c6b18827164b2c9464f482794ea36445028341095229b441385eb134205c4727c50f0ea104fe2fc81f7027e1c5c0788d631c8a392e38e8b770ee624625bbc1cf062a2dda723c221043a0a5c0fe4e458a1e0c5c39c4e41835625c25f4c5dd17d214d209fc5f903ee1c7409f4c9f8d4a182c3068dbd193d209e14f8b830fe21ed42f581f914dd04fe07887171ac6209c09f8c4a8ea30c6439c413f9c82390c5f880a90ea2143c39c8319009a04640ca819311e604fc30580131b7a2db42994e438a6e14f42628dbd0d76182a720c6a5164a10ec305860d07aa22ec54c4de585be0ba44c4475198421d444fa8a071386276c03b898c8ea30d1c3a88de50ee627c26f2c4a91c8210343ff8b3b09e22e0c4e94d638a16129439c85df0bb211e40ca84c5192323244798c7584ba1c225fbc6a50c1618346de81d10392340a592c6a50c16)) (q (ReplayFast.packedGroup 6 0x2d12289c339067a2e4c13c8b4483af16a432b82350b9e075c0d8846f84fa1c1a11cc4f70bf202a42d485a50b0e1c7432b8e45193e11bc0eb81b104fa1c1c5a287030b9a23cc09a853b1b7a111c00a8c4483af2d2c11c81351192075c4b2423999de0cf42b082390a7636f462244f78bf202a42d485a50e3a195c5a58e4f0096312c4148297168a22bc09a84f7067e368227bc5f916961c7405486571c9e312c2d485a5105213dc2c38e4f0b422d2c28945a1945a28f44f889d9126a268a289c77313de0dec39d44f78d4a144a054c71d0cae17e427b85a1010612741ca89050152218c2b084c511e6305455fc25504be0cda482c49d0cae393c4318561098a23cc14c8c1490c717745f585368b4317e427b85a10e3a2d2c48280a917d218b4431855d0ac213142dc8e5090c72afc0c38e2d0392074421b807a830f2e4c1ad84a3030d18b66a3883b0c5a2a04450888510c632125f4c0a90cae2d2c41482351c8604d447988c90c16075c45d8dbd066e14cc2e98d808153013432b8b4b0a1e3914721813501522fc447988c90232182c0eb88bb1b7a0cdc29981b1072a09f42eb8706920b17e432b8e4f0096312c4148297168a22bc2b081350a6d22be14b865711e601a43ec81cd167a086a414cb671a8e18b46a588a1110a01dc44345a197b61a946de8cb716da0f5425185d90a1e2fa227bc6570bf204ec721446f8c5a352c007800b001a351c41d8a81190a223425483e90c7e22ba106ca3b1456299c4bf8943143229b46d88b67137a268425483e90bd609ac31f803f09ee0834482887108de168441484029ca71fc44b84961853a2582728c1d10a55392e09d8ba492ef28ec5338a19134226f408289ee89d7036409d858509d601e206cc07f0102036247ac8f5127625dc3d241f1852e07c410f47938f2627ea2fcc71b0bf138ee3bb8d4a9c5b102409a8da19b420cea6bdc7090e0209fc04a4b619456297c50c83bf1af507660ec8e468223297c50c8a6d0c6e2b8c5b081109c3f0dec1694de7861e271a6dbc2df05ce2692187c2df061d0dae133836a9ad7119c1ee4d5f8fc20cda6a7c5e3162b18dc58a416d900e1f3425e82a9054e05b2673c23f1a1235ac36e800d02760cec6738b928cab12a432a4d098dbe08f46b541d58fc207541318bf497c71ae45f14cc980c60744464441d89421072623c317188d312e32f8b76988f2e4c5ce82bf03a203340344bf78c22009c3064bdb8cae3282375cbdb15c5110e019802f0062170a120c3870885053e120813d029d110e09d84eb00fe16dc70f80d988860362120c6eb047a0904221868e8bf31cb42b585f915172a2c5934acb85be2004421805f15560b4c6f384e0954b35cc15947838eee25b23bec77d12d906a607480e7150d04fe0d489c3027e169c6ff84d1140d06a63c181a9154a2fdc09f85a715952fde62385eb027e169c2d286571c8a2d245fb8e4b14d9311e09f85a70b4a195c722871d1692392c5bb81709693142c252873916c62f1a0d4c78303522d246ff8a66969304fc2d38c4a83531e0c6ff813f0b4e38b409f85a70fa606a42f18b488fa71d043a38a7483531f4c09f85a70b0e1c740d44b7994c2311c50d41a9895206a43b989ef054a1ecc42389a10ffe39145e88665137906a64f881a9054a391442386650ffe2f444df47d39bfe04fc2d387d28f0704fc2d389d913921e0c5bc8c1b8ee6275a3c1c13f0b4e27644e389d1139e1dcc4eb855f0eae1e0c3488bd704ce01a40ad8c1b186e06bc4e24c1b92d20cd22b5c56b0216275460d8dff14e1306e2b58d4e89bf137c3124b6b90d633825a4cdb714bd15ae085856a964b26644f38afd974e1e6c206456b8e2e11646ff8cc883f30a945a48ba682e305c451d410b817e15ac08585a7140628a451c84a914ca161c0fc85e314ba2de456e41f994e60dd43a38855116a1d9456e86c90abe25a4535410b817e299408585eb14d6178c52e856b06662dac6c186ad1a1223444b4410b817e28a45298a39140615ac53283330efa29c414f893f12f623e42c3872313da36941b78b350e96371c53540bf8ad6042c05f81f90abe306c4b48b2c83f3169c56585a7055e178c2f58afd1abe2ef432b8b2503f1357e5308a6f0cae2c9257ec5a70b4a16a42f585e3055e2bf46af820f0d4a07e2107c50b0cc61ce425288e10e121834006825d041e074a6afc5e3177b1dcc52f4afd9a96298453786a511c102fe2b5810b0b4e02fc5128a3513fe29a4254829f0e8e1ed43f8829f144a0abc1a08b830ee6266c533850f1836384c3a8c6650ea102fe2b5810b0b4e02fc4fb8a07055e13442af87570eb6099c1b3815b035e27cc34889f518361a9c4fe8bbd186d13463b98a04817f15ac08585a70b0e02fc6af42358e721c7418d40bf8abe1d6c157875704ce0d9c0ad8145067e1a4414f8c1b0d4e368c05f81af046a28f45058a3309a20dd41df863711bb1d94317c62f116d08d625487cf108e1fb445a81f5143608d41ba8764835f142c57e40bf853e287446e8923145a288c0d783750eca1c7445b89df0fea20043e682df157612cc25a80be9abf15ac08585a70b0e1f4c6af8e2d947a389e3b98a3a9abf12a47168e2714ea297c3a3837510aa210445a81f50eca28643638db1094a357a713c4a9053e0d2c3a087cf0f6a1fb43f881f51c4e143c3b98a1b0cc6) (ReplayFast.packedGroup 6 0x169c6ae8d8287b329ac52e869314e10e061a6878c86d72be41ac825706750296052819902b20574269433d8bc60a7467081b917610cbe06384d485eb0a24389810482e305c453342f39c2627fa16dc28907d21c3c3c7428987d2078c17680e309f2338201cc64d0dc200e20ebc1d7139d0a1667b8198847311941ee42158e3202fa107ca3313ce15544cc420d947a27644f88555134507de5168b911479075e51181751c11064611b86ab0d1105d64e7829d13cd02fe38b80be827f379417a413d87d22b4a06cc6651c9d02fe38d80178bf21cb405f85f9002e142c33184a50e721c7409e80d9169239142d28478827b04fc2d481750bbd036606c85f9002e142c331871d0e722d2c252813d065e16942d48bc70322198c5e9821510521c1c384828303ad04f63318d630b4a16a410786bb11e6131409a81af02b60ce206cc5f9002e198c38e84a501b204f419785a9027f06c42378394827b198c6b185a9027903662fc80170a16198c38e87391696129406c813d065e16945e3813f032308d408981af0aba0b6a09fc66317a6085441486df0e0d04f620b86a5041d04462f5867e81ef12641f8831d192903662d484ea802f17e43968017017f02fc09f40d7965e0cf450840a99466284452c89e71be626d200bc5f9169602a400b80d701ee1c7406c86df05060a2413f8b2d066e2e4c251855d0472161c088863304190446722870912321a443b9819081b317e4054801701ee1c7406b8b4b01b209f4140813d1a1207dc25186fb172632ac1c081ab02221dcc1424111965a28ac5338a7513de26f40f1811083ef17e45a580d701ee02a400b871d01b234246c086910c3206440fb858706d50a165348a2d18ce286c5308919062e353a0fbc28103ee2fd46d0840904ca13142ec85dd0a1e2faa0fbcb930662015c22e8534832329d46d88284827b118c3818b9319562fd403182f281b317e409e8b93094603642c381910c6607dc2d8420d841a0dae3b98a69145a2de451e420d947628ac5338a75143236c44a741918bf204f45c984a31c8a064209ec339066e04d409e87e10811064648c808300fe17e42e087070e0209e40c8877304190cf649e8a58852f08f447541f7847a064434441d78c3207da0c8c8e3026a0cf206cc239098a08bc14a870500ae0cda06bc017015217e45a580d901ae03dc38e81d70dea06441ca8585047215742b08b931abe14aa0c8c6ef004e1bd4040819107ee1bb40ba8ce718aa239c2ee8b9300f230d426241d78bf202a400b80f70e3a2d2c06c80d703ae128c24e8db9172604ec725833b0ac213143f082370b7210220ebcb4b03ae0a5c1ca8585043e08e4382855d0ac21314179c2650a550a5e040829702ea17742ef855d0ac2131428787370b7214ac0e2868a852f04ec10f833919c60cf4382835b098a233470d41d799ce31540eb8b9318b61c1465b8395012a30d403c40f78bf22d2c05480170e3a2d8407b8a69145a286c53089f113b226fc1a88db7053a31ca11cc8630a1e17620f6cbfd119a005400683f50ed503de3b98b6081b316942d48db881af005c05485f9169603dc38e80d7072a020409d81ed0dda036467383d91b3201e423584c5172630d20f6c26109462e4c19d8c7b04b613da06bc5f901ee391438e801701522d2c2c2821f03da0644316849d182a1b744318619098a035c26541ed88c61c0c5c98c5b0d8a1864132840881ef005c05485f9169608e411a82970e3a03dc1ca8081027614dc29e84c50ba6098472686ed0d0a097c19d40f78b0a087c07b81911c2a127460a81ed10c50a5e51d8a2b14be28644eb89bd1c922682142ca3b1456299c52f8c37143108e600b85f9169602a4287871d0e722d843b9803c843f2afc04a41ed898a015c5444191810213ac37640f784c2118c381849d030e04ec09a8c85001e00346bb8a811a96228444388e30c720bcc44640178bf22d2c3328e4f0096005c2d285a91b720a5c07b83150e72087c2e782870e0d03de2fc8b4b0e3a199472780170b0e16942d48db9052e012c05480f706da06c414282810fb2118c10d826500d204d419d833f0322168207bcb4b052e199407b87d908c608e4677833d047a186200bc5f90cca393c025871d1696005c03f829706d60c5410f8221050a07b40e5858500f6131421b436b802e0a5c03f85f90cca393c025871d01522d2c1b581b1050a1f64231821b04ca13de2628d3f0d890dae00b85f90cca393c0258b4b052e199407b87d908c6061c11cc13500d20dac6ce418796e614da07bc07f01060a0c59e833d066e295410d40178bf21994727871d169602a407b83150e7208e41ca858511be072c0e084c5086e216c00b88a3111621fc0c385e309522c5211cc081027614dc26285d30532393207bc5f90cca393c38e8b4b01ee0e54414849d10c615842628299182a096c0fbc36b066d03de2fc808101ee1bb409d86651696392c2b084c505321c0c12d836b0675075e3558d0e81ef17e407b836d027602043328e4f0e3a2d2c29b819d053208dc726833b0ba60cfc39c8191007b00f44ec4191830a1dcc51d8a2b13ae07dc4d041858ee627ba07bc13b0cca393c38e8b4b0b0a03dc0c2819119dd02a62fc86570e3a02a42d285a909ee08e431681d70a2606c413e8281168a1c0c35d8caa8a27144c09a8e3711e6132c03484a311a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2872304cc390c123782303cc251a520b5a2fdc94114e9173650c83bf14bd16de1988be68b6b1dcc52445a78ee62f722b5cce3171a0ce22aec77713c914ae3a1874514890cbe284832e89fb1d6c35a88ee89ef2d3c51444c5944629042a08a4c85cb0b9414e864116410d7e3ac875706be23ba246c5f3108d120e2fd84c0888311a42be438380b22eea198c4ab095228ba10ec1c103de0872140c01301f5052e241848d0bbd027e04f814b152d09e632e850519c9047e06983170a12346408f423b9436268c4f889bf0e321c6c534862b147a08ae38782f483f7025413c827d066d07b62558a4a83ab06e443084fd016602ec60241c5862a00f20a7c66916ed04be357861103a20724681845b00d10456115868081ef28b46cd8a6081e3173451440598e2e14ac2d380f7088204bc02c8a2901ee14ac2d3871f14ca1c8451c87230ad627b45388115140603c43a082a50db62b3c0c3876d14ba06743cf852d142e09f45f2413385d2267a08ac05901ee053c11d405981ee14ac2d3844101ee1c8c29585a70e3e04bc6e38cd10db61db408a80f100b22b3c0c3819d098a35b429b81330ef626144f782eb14be18d46088b67112e0a046c78b370d221ebc44c41158db614ac2d38114830f1aac48e8702822b0644687410b8c96337207bc52b0b4e061c37387230eda0e0c29585a7030e0454373876d06da04bc5148b4d095215ac538872313da127438f8a65010229ac08584f7066207b40fd89bb04c219ac0f182e701ee099414e89d50aba07140ea88908abb019c49c8af9173a181c448426589e236520f6c115030e1b9c295849d09ee0cc452e856b07b2018c5358a710e7a04bc5148b4d09521c8c4f687210e3e29942f5808102160a6438387050c66199c0f6826504ce17342ae8b13053a27522aec12f17ea30220c3c721022a042c296818714061c8c4f682a50ad62c440978a29147212a4535871f14ca17ac3e6880d14e213c43ff852b0b4e03c41b78347081a0c9c4cf812103262c2450b879f1c86297229cc98d12c2270a27bc52b0b4e13da297cd3b182104563bd811488671a6434d87a686d7003c005800d111904d633b8324822b1c84085852b0b4e045409a80810dce1c8c6e741358ad604545028b11021604bc38f852b0b4e29b453385eb145628ec2548b670e4627bc29c82a5112a211c3ff82eb081a1cbc4d0863b03262c2450c41158ad629b4085812f0e3e299c2f58a3b128623f44bf8a2b0a56169c0c38b6708da127437387230eda27bc1b682eb022a14fc2ae84c50662297c31a8c11026a188444a83df07da02b45498c9519fe14bc14e836b13ad0cc635d8bf704ba1c1209ac4a90c6a30441c7889b112a0ee45618ae70c4a2b2427241158e4627bc29585a70dce1db4175849d08da061c4a188fd12fe04bc51585330a6e383c2ee8433026a0cc40cb810d00d2374c08a82bf049228644eb863b07d20a743978897113622545878b3b11962b0c5498091197a163c02f87a489ef1314299862d0a6d061e29585a7070e04ec0c3855d0a6d126628685d8821714ac2d3812f0e3e1c8439184f7145229ac51c8a6513da12a42b58a710e7a1ba43b6838504fa03c40858a030e0e275415284a509e2285c3ff879f17a2126452e860f137513de3bd852b0b4e1c7c27b80f10e461c8409785b50dd2303c3b68b1113de29b413e85eb05d61c1c2528a190c7614e457845b58a56303c53344f78a56169c27b456b981e14ae38b8d831b8e1c8438b8d830e461c5c0978a8b1bfe16d438f856b01e229dc63f852a8b6b37fc0978a8b0b6a16dc37086e90e3e15ac37786c10d6e33b43ab829b19522342377ca770a571dfc5278a2114a229344e6852b112a3042370c52d0efe25b236ac7f512e1102668884088d8b1fb427246939bce277a345c793149d1a165878b3b154a12f2316c1351b81095e12b8242805300cc0178029124d14ae51889fb149a12a42954607818a0c822e6ca17077e29722e3cac3168117163528bd48b7323240e680688b27164c674434386861e1a0c5c6db031516c601780ea8b4310dc50985858c8229622b0cbff139114f64c38afd134d14ae2f28d8c8a27293c5108a0f03ea28c2097c12f0a56169c5f044f9856a2692275c047115111ae023821a83e30c3402381f088c737344fe4447808e2f1a21dc0571a29086618f8218873b369453b89d487270e146ce42418e3e2cb2107c9e70726083a11dc2410a5904be1ce812f0e3e1c5c48a86db0eda36cc2318d8301e210ec2e380590ab62c2c6c58d990d4a08ec22344638322321a223c60d0fe61a221eec5ed0b890e762d3812f0e2e360c2b28968863b1c8c450412f8e420f74295855b0a66109458589150e3e1c5c27584f90922128c24e80f1088e2bcc00a85c70d8e1ba437886f917420c742ed812f0a0601a4025872309ae182c0fe80d508c60e740e5821a88c72cb469d8cd1086e1cbc44b889b10ee2b0c235846315aa144a295c71707ba24546c1451394b22844519863b16a513e6585813b0ab614cc27584a3093a111c18e84f7870a21a2275cb0b0ab6383c2ee850317d512664f68e0d081a35f44dd42218532072c11044798096086a237c8830da911ae51b8a151126296a231ca67147628645368437177d071e0e3860c886f18d420bc63b14210fde189860e87eb181c01343dd8e2e) (ReplayFast.packedGroup 6 0x119423942ff8eb615d454f42e5936223fc520425b90021f342f18462841328cc59289fc828702040a18d9e8077020c1ca403986ba0cec17f806300ce096c2be87c4801f0d743ad8039001e159410a403986ba1d643ad8469001a00440158a9f00d2337c0538d168057018c0b087c2801f0d743ac875b08d200343f7825b11f601a42048161034e1f0a006c35d0eb21d6c57f8aa90d86055c68881c905fd002e4f98a0b131e2bf44ee4007800e2a041a8871f1a95002601f8402800f00e429680070eea352a003c0390a5a001c642863d00161cbc00488968017001c6428039060214b2004cb3b001e0034005802b10b600e42968007190a18f4316888705f6002439781b90566226c44a87e515260c740f18aab072e082201ac749111100ae0038c85007214b431e80590786001c64280390a5a003c006800b06021dec37088990ed61adc29f88ef0ade1d6445182630e5e12ac44b8019961e317a003c0390a5a0034007800b000e228c00c8d770ef61b8444c856f0ed5006601c852d1b860034007800b000e228c01c80190ade1b8200cc00f001a002c00388a31a6200e446d8b270eae2f5c54786e10bea003c6864007807214b4007800d0016001c29f876b10b61bdc1a88d4b001e003400580590786001c2a388990a7e1d5c2fa83511a960034007800b00b20f0c0038547113218b444380390a5a15044b684b9007600d435386bd06d60f6c3a485e505ca20ec3338018800f003c005800d06a2352c003845f06a2352c02c83c3095600e4296800d001e002c01d884b00560bac27e8851054a1dec37088990e42351c6b78afd110e22141a08c650dd6216c34288970e5e18cc3208b5110751bae3bd88990d6e1dac32d857308e518b601c852d001e0034005877b0dc235bc44c44fd807214b43758dc288bf00e4007800d0016117c44c86e11696161c006800f0016117c44c80390a5a1b841a88d4b1ade221c37b82c700120bdc38f8a8100b20f0c25584fd1096204c0158851071a1d341a087210eda18b415a8d470db60acc1a480b30b2a16641b587810bd620346c683251066067c1268227076d1bde1a8831d1a9513f6006800f0016117c44c84fd0dd62142052c0a506bd1bae01c8b4b0dc118b601c852d05ee1fc459d87b5112e17ac2f1872f06d635dc3198a9119da218227ec3511a961c8c37b445f80721dec296435180721dd4296426d894a1f6a0d4cbc317560bf2052c8c309f9021614f8d2e80730034007800b007600d401c883b0f5e25b438b8e3a80731c74007800d001600d401c871b08be2214284808510ae036418c80a4810b00e422f88850a12002c006800f0e36351c1a88d770e322a041f486570e3a228438b8d4b06f6078c0428e2119c2214443980871556221c53e83d3188d02160f1863f05ce0fa4007800d0016212c409802b0e1e1c442f785eb0bda32b41b58803100a1a943f28ac30fda183431384e5010a06ac13681a888bf1c6c22f8d4685eb0bd4387810486a31c6c6a38351110a117e38b8d4b00721c74450800f001a002c41488991aba0f0c258859715fa21445a5878286a3002c006800f0072142438d8d470bea1c7445080350e322a0431b83e90ea2321410182e7067a221a01cc717001a003c00588a30072193405f83c30956117c42d8a810bc61c744508665190a352c3a28e1511320d4429f8b271c7a21421a8c7450956003c006800b0eee38d44b682a50df500e63f0800f001a002c22f885b114600e410a83c30e322a042f186370e3a00d41a88887062a1c6c7238d4703561bac07a4351842a0f0c3a2800f001a002c22f885b11461c64540871d11420a743cf88628073003c006800b007208544264039801e0034005845f10b6321432288a3077e0fec38e88a109560d444b6862d0a821b1c25e883315d21ddc6a58039176a2a021a8c00d001e002c642835111322d2c428873d1ade221a39ec71d11420a94173800f001a002c22f885b11460d04639871915010d46006800f0016228c255845f10b63214322871d11420b9c1df8547097a20e441e8abd0ff61cf444381b906a22c5a39ec839119620cc574800f001a002c22f885b190a191445183bf0e3a228438c8e45150222140f183bb18a61b1c248826088bf003c1fd871d11421c6432b8a810e7a221c5bb8c8510d22d9c22f8bdb06d617ac3be8e45110a0bd4431c71b1a8d117e007873d110e195c5bb83d508be119e233886290d3195c35b860b07aa117c431c0671af51cf6006800f00161c6405f83c31146218c29f85470e79218e006800f0016228c38c80bf078612ac38e88a11502195c41488990d6e218443187490eae0dac5b68bda90c70a745ea8cca90c31adc00785eb0c160dac5b6896890531dcc3f0c7171a950b6e0f182e1053a038c16d879b0c451ebe28587ae8fb315bc4b447af8cc623a23d2c34118e51e4e69e856f04ce1d5a3b5c77b0e7b226439bc6b70ead1bee5a588508df3058c2c146ef8b9a32bc524462d96e218b413046e794c61dec6b78a048d8322dc3b246b5978e020461186af8bb2177c0ae81968cd710a4365867c8c23015c0b1861108ca0eb403482590d1919764b3805913050fd61fa8dac8c971404663462d8536019c04a4343868a0d0a315c77713e118866338059066106c619d833702f606c22dbc36d066e1822198c5b70662)) (q (ReplayFast.packedGroup 6 0x234438d833106a21a9c46b87170b1a1c64596871d11aa05840ab80570d22126c0cc823900561e2c15f801500921cd41fc841e84731c6c19887170e3a1c640e0833906760db411182390b26276211cc52b0e322cb438e871703fa22dc45a85810f9a21dc0ba821104720a745b289a68473274c19a867e84231c644e8829d194907f638b871b0b1a1c643b281fd0d9238620fec77714a107065968da318421c5404386eb0eee1a2a0cdc37f1b75066629f801b17a600946d1817f18421f343e788b716321fb460c8da707220dfc6dd8df882ff0c5415f41178e360cc446b87170b1a1c6438e816102ba055c02b8d6b094e102c2078013002a1ce4015803d022e006c3a884fd0fc1045e596831b0232036c07d817f16e630843048da304b61f3c3da88b70fda1fc43b28c6b0d920bca02dc3510eae1d6419f81630e2e1c6438e871b00b6001423280691a4e0964131825f184218243848703182a1b1c08b8d5d098e15bc266858d113e07f439c8bed0d1a0b7401e840f1b461bb43b2821b00fe22dc18d81990fea200445487ef01b6387a08bc4650472005c252857c80b71c6c38e87190e2e1d5c3ac81630a7e0d4402d806715a22bec2b985690aee1184198870104fe11e40078d7b062a1ce40a18117050a066c040810d0dda2b5c1604143940e00945308a2d14d227c461882a51c71045e38e87170eae1c6c2b987191c32003c3ab8569184e15cc2c686090d8e1d9445b857706620d4408b845f194628ca08bc843100e0c5400787570aee15a419885730b1a2b443ac81630a7e138c27080db07be0ebc08b80ad114e387208bc27f05822b5c0e082110dda01e408b814288f3058c6bd801b06cd016e38d871d0e321c5c3ab875902c60cfc1a88069008a349c12c826304be182461087090e063054363805b0ade157c2e984a506621ce416e803d184e07f413d825b116e1d9423c84f90bc61c54423808710d60a2c449804289f328d42cb8a4288f3333c520425b98421fd412d82f284f7036423c41fd84f607f4376801510dd016e38186c70e3a308438b86090e361c641a88bed0bf215f42c685050e72135416e803d015a309c3b288b70fea200427c8bd30aba0ad44c4805b139113e661082f30fde2ad427c47ef9382279c47b89a68bf31c646ae85f886a31adc32b8350863b0c743ab47e193b226244e589c313922704143c59715f909ee143827b0e051f6e32c8be28f8730a43bf89b30ef635bc4de46dd865a1b7429344418eb611043ac43658eae30f43ac43638f860d8c1b28aa90f891d7e4778d7b0ebe128c02247c591de1d5a351c87d0d4504be00686ad163e2bfc0028163025d1f0e3ac875b0d8623ba371c5ad0dc51e2e18b8d428ed71a943c546e38b5e001a36fc5e714411b7640f880e8d8b1b143e746698a0238ca315c6a50c16183456b88bb113e121c34445b38dba1b7c00341df8c721e9c0ef8ae48077020401d459394c229a44f889bf05c2164a10cc6670431164e14e8b650b662ad22a0c2a50752309228ac2a5053a28141ad89d689431a24243868c88bb1a24347845d08890e06067816309a507e66938577164d053e284831701a2046a094c54114950096334814f13b2009451685051c65009625c82150e3619a40a789d9004a1634094414f8cd20c54007871b140e28f438c8bd30e3a1ce453489a313e214142858621017e053c2c68c3114c2178c0fc412989721c6405f871b0cd227640128bd31496295c2a089d909721c7437140258a1638ca00dc215004a003c29f876b0e3a199438d83311886006c51f89cd13ca28c414e878317a61c645078a4f0a26172c4208a4d006a0dac528401b98861dac38d86650e3a1f0c00d87170c55006e00d87171b0d006e10a8025001e006c3bb871713b1006e10a8025001e3794198853f06461cb414e8ab9003626544a5890b0eee1b8c7198515094226743a48ced133217943e78b190fda31dc2c987490bca1f3c66587b51632207c1e087f1097e154c4638d7302520acc1c087ca89431a9c36d87590e02128469347c39886085429f8025001e1dac38d83310cca1c745e987190e2e18ac3bb8a4b13b2286c51e8a69053a2e242e5884114c200d41b58a6e8f632c3c3ca88a70d221ec43424795966e2c3c6094783939a28c455189968f030e1c1c280068efb1c6c50e476b8e2e085438d858c8e7b1ddc51f46fb938a07d44e440c98a0209c42698c79019201e237bcbf10ad51bae53489f1137e2f4450345ed847e0cea25bc5ed096d1b966aa8a7084e3342c13842338c1a182c0e883d300d101f6069857109a501ee1cc85470f2901e603c807d00f6001a0c3cadd14e61b643288187046623bc4b446e38c4228f40fb8aad1a0d1b865148547148d159637285648cc317742ed84a50a2d18b62cb8a488acb1b8c003427784ee1b3c1d2452d8e8e1d3451e8059145d13f63b08b8b0b1a361c70e855d0ec21ecc6fd446b93fe27a4206899a88c7264c4d78a0b143a1e84519421988d60862185c30b0411117e4fb82a513c109b6286804704d910460688503197d0fde33083f6881300bc0188623122d100e2588dfc86c30d7c554857506c21d6a1cbc4b9017e278c4f485e3095627841f483968787165c20843979696276c3a687171ade27c461085970f210e567228e0b01a2385c685436b8d5a0d463ab860b063b) (ReplayFast.packedGroup 6 0x27dc4e489e1135e20fc51a402580163484610801b0c9a016c3328351004a27444ff8a4305e63844258874d06821fc4404881d0f6a0c94596822312d21a9c346853f1a9900960058d210036016c33280251382269c4ed89e3096201863a68084804b0d4400d866500b6002c690802507d2178c67089b113522694258874d027900964358b3b004a12c44e582e513f1009643887ed1711002e00d864d00b6198c332863306a20cc40058a1d144628244d68a2513be37b40f183e90b8e2112005c025164e14fc00d86631696016c198800b01fa1934332863306a21d3c030891f11b228444e28a0b135625744ee8a13141e0a7417081e310ce178c1e080a90fee1fc43fc8abd0fca2b0c3da8b1916ca0a441dd866f0aa61a82054c3c10372101c04882b70f6202cc3f181de80c30094593853f0036198c32686650c660d4403088ed126625bc4e78175136a28cc4f38a591bb60b841f48841108a212432a8b0f1676232c5618087017632f420380a9089a1e9a030c025164e14fc00d86631696016c198864d0cca18cc1df8d53106620e441e8ae7157a232c3fd80290b7a25cc0308b890df6219c4d7406180362d7c1df805b0c9a199431989d1136e0a7430284071b6e1a440ea844906c9009602d83310036193433186650c660d44610802500c202ac4fa89f713e6050c4ff40ab866202ac0bf8a0d03431d3409440ab943e1d34055417f86620184610817f0bc6050c2b0417f877e30844e88a4313d226dc1798e110e9a36dc1a087f1170a23044048b2d0d220c9436d8d348287178c1f485cb0f2214fc4b4819880c327f45198a1114b237343cd8b88804b0d4400d86650c9a016c198819f0c12309c12d88b70eca1b1c406813f0cc604a4055863300c22eb4012814302fd067e4ec8a61140e26fc5348c310109018600d864d0cc619941a88061136a27f44f38ddb14b21e6c5e8406186a2006c332864d00b60cc4613813f0cc604a4055825b116e1d94363880d0c660e5c0a189a5138635244e882e700c1050e1df8c211bbe04f44db8db70682326c1df8b8511822f7c596413f946627dc4e489af010a28d2094ca11138a27cc4d58085142502ae51189f5135a289404289c680b7006c3268d5d017d002e00d86650c9a198c1a8813f0e2e08ec0058d21014202ac02d40a191b615bc6e28cbe80b704a46c38bf902fe2bf44ca400b866202840058b4b164e016c29f8143033e28244c889ad144a0b6c4e3419f8eee1e0a005c00b0412050c61080a1033e26244c8898d130e266c16f87a4833f30841048ba710822cec17985e3051214f44d441439382269c4ef898b0f42277209fc731003504a60bf8129143628f44d189bf05ea29a2094c17f1842361c258841b1bf502ae6c384b10e79028623189c880b7273c5118a3313ce26642628ab88057020403f86ec804b1ddc4e6401b804a016c46a801b0eb6056c5478d33164e1a9c34883510e2e1c6438e871b1b4618240158d5d09a6141428084d70a12035c11d83b10c5e07f2015c71d18421c6459687170c12368c38d8017048a0cc43e68715108e1eac45b87fb010e21ac55e82f30dd607f40d780d7051602a42ff879f042d009602d88d500361d6c0ad8a8f1a662c9c35f86a706a21c7461087170e321c6c6d18609165a028400b83310f9a22dc0158025035e07f2015c05b0d4e006c59387171b4634cc38e8c2106a21afc3ad8a8f01421c64596871b002e0cc43e787ed0f9a22dc304802b1c9e16340fe8ded0a2604a40a1402b80b61a9c00d8b270e2e368c699871d18420d4435f875b151e028438c8b2d0e36005c1988715010e1fec3e688b711aa18240ad833f028a08340fe8331005604fc3f040a18e32134c28284d70e6a142402588bd002a076204ac0ab00f100ae6d1860918421a4446781d7005607043e687150f9e1eac40680870fda2af4192820d036e00a404a81ab033e093405089c11706262a050c7cd101a0c941938715010e20640ff86910a820b4c71281dd02ce028413d828d0dfa0e8c2ee808b0b0e2b9462e8b1304ee1f7c0d041c18472075c2f2899d1706289a0bfc55d13e10256301895b105d00ae4ed853913e9006e38b805b11aa058435f88fb11a20d4435388d700ae1c6c015871d003618240cc83310a7e0d4438c817f165a30843e688b703fa050a015c35100b61a9c35f88d711a21c6c2c688fb066200ac37e88d502c2015c29f86910e321c740e082bf16c61cd404a8083178e0a120e0c33103f60702122ca3d139228744d78a33146a27842648a36847331c44e741ed940e0a7c4ec41999a7228043a68a44822f07b4516402b80b623540b086bf11f623441a886a711ae015c29f86bd0d221c5c38c871d0e3616341988117033200ac3c582bf02fe0a1400a80490e6a0f6c2184199822e1c1c363805b0d7e23ec468871b06a21a9c46b87170e3a1c6446a816102ae015c3488239066216341a88b2d0a7e006c0cc8da318421f343e78143116e1fb43b285bd06fe375a08bc05b0d7e23ec468871b06620d4435388d70e2e163438c8b2d0e3a23540b0815700ae14fc35e8691022e09fc14d8083050a0c2c00d81431b46308412287cd0b6e22dc0fe430b8e360cc438c8b2d0e3a1c5c06b803b16e6368c610842d0c1230bc0fe4285801e1e2c15f817f0ac60c2c7178b81001509fe02d86bf11f6))) (q (q (ReplayFast.packedGroup 6 0xb040e88aa7057d0ff62ca859907490fe63bd89d687871dfc4e643c18dd21b8a1ddc4b117b10a3e14783a2875f002c4d043978c6636221c8c1e3027d0e2e28087388617322c35a421d8962166407084e2818b011c10e84a50a1a2d4421183ab018a03bc08d42e58e9e0b94185437f8c4a09d430f436586121a7a1a8c065094611940bb434f818e046a19ecd0b0d390cd62528cb0865f12c43cc431b853a2c8c4b041f38ca207cc3184319894e1762185c77b07b10be621b858485df1ed4419839885cb1d3c38b87730bf50b86153848c85ab1b8c3b640eb854a0bbc07542b7853232c2150c60d046607440e4820283ab075469b8b1e85270a7471a42918e22186c16a427b836609ec1504289894a0a32080ca010016040439089f7140635bc39189c31b4a0a22146c66717910a266b78723184201644fc84b10e3e27fc01a8897182233b44fe41018016280c1448d3d0f2635bc1b3815f197e140c08042898016280c6b789c305ee1c7c4fa89f300b227e4500827f13fe17ac31d8b210e462e2a142c86516322e1a13fc1df050a066613f819883bf28140ef805912410a1614280a9140d0a16353834f184d02a636d89690aea23bc05482fe83532b34498410180b227e44c68a630dce270c39189db020227d469e879306ce057c5598cbf13ee34a427f84b113e606a438f89fe82031b9c53187231842276c4e1898d060601644fc84ab0e3e1c844ff89f71a5206a44f984a519da04044fe839b18222bb45c1427f80b2368a13dc70b0e1e1c4c25d427784ee1c5c503427789a2002c678401b8bc6006a105c4db0415027e00e809e83371d0c0cd4245853a33ca0cec5eb0cd505062d4819c819715bc34e401780b2005a03cc0cb00f104c60988078826f04dc03c40c3818601e2063c0c700f103160628078814f029c03c4099813201e2009c01302810046008814081f7004407d423b8efe294211cc0cf0ae20f4426c42238b3203a462c421794561cfc50f415182b605442f6420d866229244f78dab134233d451d420b872237c42718b8901c6263a101c571019107f60ad8159058507ee6b48a2483bf1f4c4948a0481d7190c64c40a38e220fa4255884110d607d457b84e516a618942cc80a3059e09d4075417387d212c42f5803516d5053e067856709a5047e0688317009a047c0a7871b04060f4c34f8d670581053e0a783170a122f040b9832f052603ea0ecc0d10715075e14e85e305c218e462441d58eb615e454f41c1853a06e43da8e52836f0a740dc8c6281ab199410a85010e72085418c83150c9636b42ad80d51ac106860d08059001635e20d0c00b00c325140308a6c82ff349447d86c3167d05d63b989bc8253002c22c40618e92292202dc4291a45002e38e800a804b0a7c3e7401b87d215445c4400b82fe016c00d86630cca0134326835100c204a4690871b0406002c50681a113e5002e094801b0cca0d44331804d00c21c6c101800b0c9a34840bf805b0c6605d438b819f0b2e00920a1c9b10b2e26fa094c1430252016c00d86630cca0d445118a09143e26b44ef85e30efa0fa46708e2110e227d43f68b4b0dbd050e00d864d0e362dbc094801b0c9a2894030805b0cc619940268351040613e400540618252006c3268061028634c4512414380c234c4030800f0252006c331866506a2288c50489ad13be26444fa85e3054a0a243be40618252006c331864d0cca18cc0a180611a4228244d68a2513be26444e38217121a0be401f829d0f2e1c6c557406180b6006c32680610e36002c27c8b6e80c3050c0bf805b003619940db89a713c6276c03089c0836f006c331871b0286178c610817f00b619940db89b1135626bc4c389a907d2038c3a686c4836f006c331871b0286178c610817f00b6078c0db8a0d141627cc4e2898f01c61d3417083a905a906de38d81430bc630840db8989051227220dbc01b0e36050c2f18c2102fe016c31981b905c206dc4ca8061131906de0f1803f0512082c4fb852d0fce1c520a1c01b0cc619343328351139e26d45088a5913ce266438d82db146504a638b8128827f0dbc2a041298036198c02d813f141a286c3a2864d02fe19941a88143169635bc09441438036198c3b1813f80b604fc0a18a4b1ade1cf20a1c13f036e003c0bf805b00361934319871b0e3a35bc2c681c1147a27c45348a07054a050a0e0c777149e28c42f183e90b960f0c29f8b1f14a106de1a88a610eee35bc526413f8e3a05fc02d801b0c9a199431983510016009438d858d1696067c6138597027d009652089b113c6290c52589cb053a078c1738025195905fe02d817f0e360cc20bfc71d1a42016c00d86630cca0134326863306a205fc284871b02ea080c258800b148228344d889cb13c6290c26e82e1067905fe690805b0036198c32686650c660d4409e871b02eb28cc50589e1135e28d44fb8bd1004a34c44e4413d8e261c3c2588a0d136226544f18289148502ae4f084b113c502a612c88c480171c6c005402590062b0c3f287ff166e178c0f18ce1037235941fe8c888017016c00d86630c9a19941a8800b1a4230840128a11141627cc5068a13051612c43a685e3075100960058d2100b6006c326866506a200944da89fd1466279c5208a591b9a0fa44028e210fda2cb42f389690ade2932012c00b1a42006c3268665004a) (ReplayFast.packedGroup 6 0xd2a044c089127e01643ba89468113017430a8089017e192c056855b00160e2c4a182dd0e3a245c0968e0b1226102458d8106825b02fc38e891707160b7432580ad006200b40178033121634040818713106e1f02045c0bf0ab6192c28084a5035e05640bb408980b2251c037c92f00161dc44a1405d8c2a00c401780330c6601bc49f808b1266178c5a0886b10e22cdc3f68089124604b4495805900ba251c6d6892f0b22139a096c06f127e00cc0188633011624cc5a088710fda00bc25884e9011f165c38b8112811701bc32b893e8113136c014406f8112244c30a872d070624ac2588633006200bc01985c300de178c17d89330cb6243a044c6150e5a0e0c49584b10c6600c401780330b8617ac2f1893b126604bc1a5894280df1cbc5d58cba80db24843a68a4880a708fc11b8137025a10e403440038eea12a43b084b901c60ba42ea87b310822124421870d0e220a7415382a9166e2c3c4108087116e12f459582d70eca00c4029800300d608544ea8d6f066501ae0058a468007013c13a80310a4211d422583a70f121e1441583a50fba10bc0c486c90ce210b40f58201040a00fc2ff800280a71dd453882150e32292453385210da61b2422583a7185501463168a3a809f080c1e483db00d601b4028806f009e014c478808b12ba1dd44c187210112258a045c77513061c844b1895908d225541e7872d00de01b40358053009e014426d872b0ec21974258877f011e1dec4b5895112fe02a41a08ced11ea022c1208d8d10290f6e38f83da87930f243bd8b4b12fd04c6098806888f32b4469340cf8a0609bc067827088d31dd4391898281130f3c31d83e901110f6e3ba8982879f023c17b8950839703444af81cb04dd0f263bf896a840725ec1ed800b12fd023e3bd897f0efe35bc4b5408d84b223ba045c08d01160dbc1d140898112023c57a8404827304e45d241c589fe2cc2089c1130252142c0e24117862a1ce2089c203001629d423481130cbe045c5168a1b02520f24727871d09ea268c4f88a3d0e32312c53480bf13b20fa452580b90f1e2ab41cc4117842a045a101c1130cca298438c8a6908d21c6c3108a3d0e3a27c41e78a2d0252044c06c85e3143618dc1f489a30096038c3c785c31c7e21020e1c60b0c1a0f4c0e181cd040601a2234c1290a0207121e4c3cf0e7103260e181cd01910b7e47986bb1c0d08ae16f822b1aad0b7e02c822b05be1124258872107910d2e3bd893e85bf0d2c3bd82de88cf178c51942df853e08ac3a080590e421c7c53282df14d6211c35285e314b90b7e16f844888c724fc47c8a8688931dec52343c98ef628e21a5c34b04560a7c390877b00b2291c51c84b109e21c7c532434b84560d2c36d877b0e4608ac40589ed06de34d43e3434b8ef629aa188c3ab091d0b7e51c82df14c908ae38b822a85bf12c4278422b85be1dcc11581130cca38ca16fc77305be1c5c0e2c1130cca071439c42df8ee607dc58782df0e2e292c51681170a8e2e3c25e89a30a2203da16fc7190ee601641888b3b06960a7c05f822b09a602b415a871d05bd08ae3b98501079107de0fb822b0e9e085402c850108b107de3b9822b0e2e2c3c3a78a4b08b2140427a850f145a151c0fb422b8ee608aa218cab503c6209a20cc60d035625d2203c8350c150f6e38b87731305018e03380630b050c461888214879f0714089431180b2156c09442df85be27c204ec78d0f4e1f2c3c483a70139098600a810e84ab098c0af8068843f127c1e78422833f302c50e417b8fe6020c44f411f81a2101a089c00b08b226fc01e8a1b02f61c64534863f033e1c7408f89a30e36044a0cfc03d143626fc0bd871914d218fc0058a7513b219a432b8a6103721c6c51e83e90e3a27c428f886b167625d20bdc71902f628b40058a75007a29a405f8a4b0a8e067c4ec871b043e2984115c6571c65087e50d89bf0c7e28b42f18bc4833f1c6c38e8a2d001629d405f8a4b0a8e045c01e8a1b137e29a431f8a3d02260fa44d18e450cae03dc5db851e82f700f450d89bf09ea143c4d1871914d218fc38e811393e228f41158a3d13e2038c1f481e30f1e170c4248711010e1122008c17b0021043e344868d090e111201ec663094a00f4233803d021e11e428586630e7212940cf81af0bb2044c0c9819518461ebc00383ab11c223cc1ed419f807a043c28586630e7211e41888e45094a002c38b87190e3602fc37c858300c606546bd85df033e1a94246826102961bb20cfc0631af634141ed8619033e005445f8083182e00ec10f419f8b0e0cc42df807f180609840cf86c704a9096e03384691af500f620c84a50a16198c39c84790862044c2ef84890b0e178408783111c8a002c38b87190e3602fc4a4803d1a0a0cc42df801500fe060c0be8c4504c21b1c376825508c61aa45b942558c12096c360410f88f2142c3318739094a095426a810f08610956331871b0e3211e42858739094a1c5c1e283cd09061ebc08781130c9609bc2ef8255091b020c03f85be84ab09840a584451c9a1bb437982550d19120e41680830916098223cc4a50cc6142c02487190e361ad2231c4a511c2087c384444d8e2e04a206ec0e101ba2a1a224ca3d1c5627c2216cccd0359107e59b8b0f090618020b7c0e102dd103e2fa872d183a18d40c38a68881718f401a881a880f)) (q (ReplayFast.packedGroup 6 0x6540e9811901f605e461086090ee601466d8805080c7195c5a288bb0a1e1ce416e800b00561c5c38d871d0e32182c38183d50d8e00540e98263028216dc610814b00a100ae00b871d0e32140401582790cae01f404e80d905be033c305860d038e0f2c12e80c70e06018c269409d813a01f4015865707160b7413c800b0a02005c05f871702261c6c38e8719009608d40e186a511e615c426980c902be05642f085db093a1bf42c385bf0436300c0ee86090c0e1cec3ff880503ee1fb406b40f5935e050c4d28987135615543cd8d7e81af27244e580f51389035609e83e901aa0b6c6e485eb133903561f489871372038c2f586c4813b1c5c00581130e32244203ec02b0a0201f4102402b8056027433283150715027638c803d0e3a00ac1ca8717002e002c089871b025a022a015c71700161404089871b0e3200ac06c8203177a389c0c0891118360fa405f8717022605d42f181d716d500ae045800b0e2e005c68280bf02261c6400585a706f600aa045c00b0e2e044c38d8e2680571dcc5338a5f1492275c2f184b1053a0ea41874017802e00ac22640178e361c6438b8017030604a2013c0e305da0b5a00bc00b03421c6c38c80170e2e044c38e808b08b2192c6d6850101aa35041d88d61007a04ec65a80d70a66161c2d280070a622c041a8857b045e0a540138b930b6e1a4446e87731b61009e013873905760ae4134404f809e118a014c029009e02721fec029009e0ff206ec029009e037202dc04f0052016a051c029009e028a1a1c04f06851046014804f0f29027e014804f013d1026014804f15c90026014804f001106f602781bc8803013c014868487eb013c21943db809e33ea1e7c04f0b610b8e01482e28793013c56543b7809e1a820b6c02902d90e9e02780291ae50e9602785588707013c0148d70870300a40278c3a86d700a40278cd68697013c0148b34861700a40278956803f00a4027801e8603013c0148cda81ff013c07f42fb80523132179c02918d90a86014804f076d0a1e01487848507013c0148c3e84eb00a43c4427180522a6a130c029009e2a1212dc029009e0e92120c04f00521eb210ac029009e1eda038c029009e01c202ac04f00a9081e02787a68363013c3c34185809e2e520a9c04f1685053e014804f16f904e60278ac081171c5c094871b0e32005c3258dad0a020fd46b0808b02a623ca045c15318f209c40e380a680571c6c38c80170a0236b40c1802b0d4a0fd463c83d30ed6070c15088bb027100ae38d8719002e140401580d90cca0e2c0458315120d00ae38d8719002e14046d68185029e080c0158d58830b1c6c38c80171b5a060c700882d0a0201243d78907196a01f464b85b3120502fe38e8185017d050638b871d04c606c209cc71b0e32043c34481830b6604e40e3814080571c7438c802b0b65081632b88f30465080e06c803c830b1c7438b8185022507ae1f48654830b1d3c0c2417d8c7e2d4a0a5c773022501464de89ef14ce014450c40638cae08d4015871b0e2e05f40a585bf00c505f62eb815d04b6324403440638cae08d401587390016052c2ef80070de20a0c305860d02fa018c4c08b6c82fb1c5c089818105ba1c6c3638d0b04c606c42db8c210ee626f44f78a6700a31eec31f84308057143c026871b00161c5c36380810056064c10181eb05ba1ccc0be85df0bb61bc40c18d0500a21dac30588bb113e1a320c1c55b002d0146005871702262ef438d8e2703021b1c02841818ee62862028c91111262b0c45c81850ee60dec028876482fb1cac287804d0326044c2c385a9030606040be8d05023215ac30482770eca22dc3fa880110da010c145862b05e6224c6e641eb8326143c08e81eb0e71080e0c9850f062e391408e81eb8dea06042ef41df973e116c13041af86021f0a047c08f14c904de25882868037389c06b83310ee6299c4de8a5f143201440f1801a825f342c358412d827a1dcc4bb40bf801627ba047ca03137638f44f64089949e1dfc532406f86ba33ac220406d9bd2280a02ec68f090a1172019c06d03bd00c66a18068805f060c2df402d8a061e4c2b78d3d0822133c1c0820706cd00a60148947005a1dd449f402980521c7c49b402d80521c6449b40298052249c38d893f0052249c3ba8721128d00a6014802d0e2e251a014c93f00521dec4a14029805218d4499863b19da247a016c029005a24fc31d8635123e24cc3b78ced128500b603780330062022449584b1005e165c274884515862ccc49d805d005a18a42f18773025e24ca016c0330062022449584b1005e165c274884515862ccc49d802900ba136c30a86c7005a24cc31b8639123e243c28584a501b21ce41858706805b1a945ed8701093a227c3434029811224ac258805d006200b40178033005224fc05f8943011e13a442288cb15862d043128627126617ac363893b0d4a182c1d88717128e1dc4497870109221294200891e817f00a4005893e8053022449584b100ba136c05f89230052110c42085eb0bc62c3c49d8933025a04be1b58942825b151c2e28b86817f02fc3bf892e817f022449584b1006200bc01980bf128e165c3b784e9128621142b7896915862ccc49d40bf811224ac2588615006202fc4a188230ade35bc39186b7169625a448b8a7712360664596813e820f2a3c65f40bf8e5a) (ReplayFast.packedGroup 6 0x2964f280030efe27b2037c00313da13fc4ee806f0c76021a037c06f010f1c7c4f4406f9316000c4f684ed0606278402c89e300de27bc41180a50d5a07544ed8c2113ce1d342f1832e80df000c3bd89ec80730a1c17983b50bf900ae5298d83066600e409e833f03f2280c01587570e6e25a434888d5151e3274535815b1a620164523871f1a261c8452e89d514ca153c4dd829f0e9a23e451c84b1004a1f343f6808705060dcc037408789622e2450b874d0f9a21e40ce8715102223e41ee818d01b613ac4cf808706561474340406f94ba27543a68025103e0a7c3e6871511f20a0c0a780d9073e06ec129402b9a6207e45018bd70af2050447d825f04b2098c38f8a6500de29ac2f581dd0e4600aa06cc9d5053e1d3447c80250f9a207c141854301b214820eec4811bb900ae4f6836f1a620e7438f8a6513aa0a7c02c8a470e9a00ac36381dd142e2fb4319840316990776045839d13da0164523874d13aa297406f89bb0432077409f84b1168d037e6278e0c80571c0c382829b0cb210543338a5d005626ea037c6db0d65018e2588b4c80730ccc037872100c6016427b8a471b06294c38f8723164e27b401c89d5073a0a7406f8a6b01f71a9c36d875908f22ac206fca65147228a425588f90e9217ac0f4834b18ae1e4442c83a106ee0de442783e907de172412081bd092500e619980591b0603ec01c406f940601bc4f6836f00da0ccc02c8a470e9a28a42558d8314a623e438f8d1314ca037c1ce89d506822d341a585eb0bc617bc5358a5d07921ab46958a9c80df1c8c199403986ba11040378d1102ae069c01c40df93da03ec5358a650bd628a41998059148e12ac3a48b4f1a66294c47c8a0300da023c03b836f0e2a1f34419881103ee0cfc3ac86b701be29720fbc4ab0e920c9c1928283024604940938225044e08a42c582a081bf294c5148ab7142e1d2425585eb0f9a21e40f488410ffe0dbc34888d5033a05840ae81f7133e0ba425e84bf0a82194c0e983b90162079406f804e83ef0c4c6068bef09f6036c0c68a3883df1adc53d864903a21d7a0f4ca29095600d20ebc7551aae016437041d383ce0ddc16841cd8cb20f4427f84a5038e108c0e68048838f13fc6858c7c81df03bc0f880068387033446441bd884e1514290411d8d1231bc38240f3832603cc08e41ad877e1914498410385a62da408141a190ea1ed433e867f0556067e2158427044a003a0c1c36b030900ae14e802b156906061d6860a82f302cc05d800e82eb1b1443582c91681052e2c780fe8237225c44a84b715260f6a01bc0370235050e3ba8a1a828315e446a413d91b6360a077c047061a04f4034847f078a32cc0f780ef069d04f61e68497084504ee52387750e46292a062c667018901ae14b82d480371cb400d806b149104b639f8003089104a610a846e822f26ec4f6899f169a041450b40fb963e0ccc36d86a70eb2058c02280f588b6240a06ec25b0fbe07a201ec7130e1a2ba4573803c80b7089c112805a81b30dc402d40d78d6e208a064c5771b2223ea063c1cf19f102fe03c84d2813b034418981cf058101f61e9807c811719646404087844e08a406e407d8d72184a03bc06d0f69018e5298a391aea162402c8a4680a32254573889b158600f66fa84e4805f2d6c0e788f31a2207f42ee40038e2e000c094402b83ae1ffa013ca431712283200bc46b1469002e2338a34800702fc38b811306f6000c005850b0cc6045c01e400b80161c5c08980030056005c38d871d0036080c106401b8e2e052a007c2710309000e38d801700560cc405f871702261c6400d8003146a13e4512899b0f662bf41088277001e2442001c01b0e36005c0158331017e1c5c089871d0e32014400181e3005e282c506898f06f6165c013879b0415000e38d80bf002e0cc4031871702261c7438c89af1362261c1bd814301ea2bf4157877304ee000c0068976805f1c6c05f802b002e0cc400d8717022600bc0828773075d018e4d68991143a0414504405180361c6c00b802b066202fc38b8113011601440318991033e106c57e8773053a09dc515800f138d018e05f871702261c6c00b802b0662018c4ca8999131e1d142cb83e90b962b4c3b9853f131234cc4d04063817e1c5c089837b0e36005c015871d00c60abc03b800b0419018e05f81ff0e36005c19887170226000c52089cb0bc6372c13b800f0b69000e17480e306f61d142cb81ad0f66210442488430ee61c441538b37161e021c45b800316560b5c3b285450a92185c03e80630016286203ec00b14bd018e1df8ae30bfa09440de40519896006c0158017017e1c5c089871b0e3a0dec0058773041900be0058e2680370364287802b002e02fc38b81130e361c64017831700161ce432b801a807709040c2402f8e36005c01580bf0e2e044c38c800b0036002c026850f00561c5c089871b0e3a1c6432b873905ba018c56d88c90ed61834017860900a100be0ca800b0a1e00ac00b87170e361c7403e811902c21bdc2ed803b005d01f600a871b0e3a0a0403f8bfd02f1018e28786570e720b7438b800b0056044c38d871d0e3222ec03186a50d7201f412a8bf10b6e0cec028cc2102960142031c6570056182c031825d1af6074c251801507a901f645d850f0cae1ce416e800b009a1c5c089871b0e3a1c6435288f30d76)))) (q (q (q (ReplayFast.packedGroup 6 0x16400d87611a161884026816102ba055c0b185df0bda014c343848f0d22002c58483f1021d002e001816302c214fc28b800b1b5e36a2005c003008610dc0088615073a38c43978897166e2d740c688970c2a0a7408d800b108d014e001849d0b5a1c8c6ea8b4b0db60644685804d02ae058c19d85ed02c21d8439086210a7e004404180810066016421f8683012a1c14380811d01b603e431986670426253402989ed142e28a452e829313a9014e001839d0e5e225c44a8b0f15261a4c3bd86ee809b1b6c02c80f50b05010e0018a39142e28a46198a5c8067014c36d86a50d0e00cc02c8d5b093a227c0218df7000e0e1c5cc40438006014c36d86a50066356c24e868700b2128c2228721014a1c7c39184250ec201ac3b682d50152161c2e885cf0b5e08c402e8113050218cc32d8621009a010c51c8a1714ca29c451486e103d6045c056811880871d84310801100b2006c0ed872f112e22544108a9315ce14841458043171207ea02ec6a50c1a05ec650405380a619640c586db0d4a1a1c029865900b2115c23e81810889014e36d86a50d0e254c01986a50db6356a019c6a5153900ae001802a8023004403080591af100460d28d050db60694682803300ba004200ac68900a61a1a008c1a51a0a1db400180150d12069401980110d0e014c11e801b0e7e341439189ef02b6297c538836d070e001c21f843505d603bc390871f1476299c31a87fd0e1a0b4c55d80db018626820adc1a5002a1a1c0198689047a34140ad8387000e11f46ad40c3818602520adc1a51a0a1db40d28d050066017600a8689047a1b8c02bc0031b0500563528003034a006c39f8a5f0d2229c447e80331a0a1c34355872114761c8c4f7871f14ce18d46c182eb00d60db41c283870ed2001c236801514320cf410b872f112e225459b8a931a360ee41ed40158c6a1c343978897112a2cdc5498d1b076a0f6a008c1a50066005411f8ad900ba117423e80110bda015c462815b034d00460d28033125a2b6400a823f08ba017423e81a5006600440ab8151034f000c2ee8d82834b000c02c8adc83471d1429440f38e4627ba043c0470cce0c3402c84a50a1a1b8c07985df0bb2108c0ae8465010e160a0a0c00311f2280c53581270246003a09dc2a50752194a098c0590035016e33f805b0cf904b609283288257069c12b411f8366003a089c68714fe10e4492806880af08fc02b81de821f03e404a4107853e04943e68e2881b309dc50140d5822629ca007c42b084e003a037c2f71989012e5688686804f0a44272401b804e28fc00d877f148d009e00d80270276278a020c41f112d009e013806f1395009e00d8a4705d6009c472877b0eea2924525871f14862d2c4fc80a9148a06642f580410e3e290c00d8a4705d61cbc67e81310c76290450686b7094a0adc3e2404186de0d0414e8897112a2cec4058a9301222a545e782b500460c9c05981670256211c3e484ad04e9009e00d81fd143e043c5258d3d0f26208c2b7801b023e272c0208a0d004e2c9c391871f0e6e03643ec88d50e421de408389e3148606640ad8a2f0a061774025831f01aa1bf40d2411f943e006c523877b1a622922065c7d5037d02ae2818309023d024e16182bf039e380a020c01b143e07f406580278036291c0a0801b148e07dc4f182eb00822834013872f0c761c7c52140278036225457381fd034628bc0208a0d03ee278c2c3871f1486009c6bf8093132901060fb89e300de272c14e801b148e0bac37181a3145e010405584a5051a1c7c4d88a4303c618f40fc889b112a2b0c5498bcf0c4627e414b8a45169617ac524812d09be1ed20fcc01b148e1b8c252871f14860a344d8863d03ee16ec4f1406f803601ba0fbc01b0275068e00d8a470b560502049c02d066101060fb827d0156006c52381a30b560e1451789f903f229040208a0d094a0a3438f87051362290c348854f0ef6272c6b78a488083006c52380ab03ee068c2d58a2f03f229041c289f90712278c15282eb04fa09ac1b6858711ca0fec320872f112e226c44a8b3711962b0c5498ae7179e10343298ca701d2039c020820113621944521802711260fa41ed81e505c611c40494201803627e444b8b3b11fe272c037cd6f03f9010665387030e0e1a44248806f04e209d43ce825b07ca1384202870f008208042ff41f980360e244f1838513f209f438f8df7148629142f581f9141a0fa471089b10cb61c0c35b81fd889229220fcc4a50cb21c1a0fbc6e30347006c52381418eea292a055c10f015504c64d8801b148e18cc32386430c7a28345208a43094a1adc53d8c751af5043e00d8775148d03be5dc810e81570f0452540a5894a19643804053847a08dc0298007086a2a64098405180a21cba043c5070cce03ba03accc91af501c61bc826080df17a415382d08013002427f80a4801301644f1806f13d61d243b0800313da277405285c10a0613b44c589e1015605040fb8ae7043a068c0438ae700ea2ba403888810dae18ec1f480090c49021e3668086834717ac04340098f6a068c06e8305160e00220a0c0a509da278428189dd00de27ac00189ed028207de4c589dd000627b444a871f13d20bf44e08d6f03b905065748141010d077600181d593da06363bd89ee828318ec5df40d99a623484610406f80de140c052406f80de) (ReplayFast.packedGroup 6 0x4d46c640bf8bd638f204cc0fb011e12ac06c8341033203bc019817b038101e601580791ade056a049c327064a04940918673044e06143b2859b048101e606c8199007e023c01580f50d2201e46288093042d01e60e780fb01b2066401f808f005603d403c809381de01342f58e3d095604c46b7810c80f3073c01581ef0e3e043201fc0ef005603d407c8691097208dc05482391046036c12382af017e2c343248c51021608bc1198cc9039203ec1008079028a0264097809304de0fd404a8b9300b21ee407180d900da00fc060836f020502fe1238239046e02a4077802b0d220134067806d16b603ec12581d10392342c705805905ea02542768c79017d092e5ad810f06b20d6c55040cf81ea091c348802b0472208c06d8011046e02a406780d9068e2d6c077836f009a03ec10081510c7e078c3ff8ac7101636fa067c04d015203bc5ad80fb040218fc0f1824b02621c8404a84b1022e382c06880cf0ada104a125c04d01de03d406a811d03162b1a123c0f50d2200ac11c882301b6004411b80a900d61dcc06a823f826203bc14e87210e3e025402684b102e617ac3da80fb0fe2196c20c41bf837e1f5c1fa423d8bd60fa4362423980561a4411c423780561a4411b82399046056a11bc1c7005508d615f82c3039e0422118c3b1199505d63b08174845f0f2c305421b857e0af471b812a84330a740f1806b042f2d6c07d4215853a1c8c077421380aa1a8a095c33b1b4204aa108c06d18d1082e192832d0686082a106c7430d9e1b443388525024a048c01d420b824a0982096c7430ce604b41b542058e922084102842b0a4108263bf8a4c840b208442388c705560e02101c6350111077e38f800b0406077c0f4c7230301077e0ef89cf0262274c3a4806b13a218d46a4872318420cbc39089c883bf2744035820303d20fe20e6c5eb0d960f9a0e3c1c703be23cc42f41c7839a071c35d808a83d308144e1800b13a617ac09887490e461adc57787371382208c5eb8575138e12ac71e81e9134908161e1806a8407080c0358b4b0785080e1fc806a8403076c07782e701f5037614f8ac4800318941bf80dd00020f3a01ec711007905be0c4816e837b1d240de41fd8a32160a009c519002507ee28c8444803714ec00d41f98a66006a0fbc537003507c62d1801a8053157c00d401d803a00a202ec63700b9016e3a4805a83d7100423b416f8b3205ba075c74b01d507a632d85b8837b12ac0de4179803a05e2062c30901890086010840883bf141c11c41dd860e183a0cec7490339050e0a180a883af0fec17c41d5881e03520aec00b02b9069e53180d8834b381406a41979a8a02520c8c5350035063e17b83c2810f199c0f88086831b275c17b80da8007000c0eb418b8006320a06fc00301bd024e0018092830f000c0f4413d800604f20c0c003073901de0018076822f000c08b406d800601b2027c003009d0226001808882f7000c64e417580061b920b0c0030cc10576001818681e3000c078415b80060f620a8c0031c1904ce0018c56823b000c53c411b8006091a08cc0030665044e0018db4821f000c68f410d80062b72084c003064103ee00189ba81f3000c47c40f5800629aa077c00313d9036e0018a708153000c50b4095800628e2047c003145101ae00189d480b3000c4cf404d80062992019c00314b9002e001800b0066360a025c13906ee0b5a019c6a70eb225a401980fb0db6058c1b382590d6500ce35386db0eb2012c022400b8db600cc39187210152002c035871f00ca0b5400880590036023c04a8a05147627bc52f836f09620bac2f1804d0722129414689bc812b1dec047c0030db600cc39187210152002c035871f00ca0b540088059003627b451c8a0314ba12c41b785e3009a0a24047406580060192005c00300161c7c032ccd114c9002e001836d0e421c8c01980590036185400587810152004402684a5012a27b40368a391406297425885e3108e023c3ff840d00ca267a04ac36d00161e040548ae101521c8469680330e460db40058781015201343908059003612c404a818c8187199c2234095854a1294008861505d61dec52f85e307222f644de89a100cb199c023850d178d0136390866d009901762f184b1065e0fa402e406182460612026c00300b2006c02680fd0022170403081dd00ca23e40368a39142e280c5388a5d096218dc1a385e30a8204ec42387b50f9a079c0f280e901ce205c42e880d077a0c941938123012a1f440c2818f04960e8a04ac7e904e208b4227406583ba10dc04a8065096234b204ac5e301071dec52f4065802234b4028877b143101461f4805080c3000c0ea82eb0006016400d801100da28e450b8a5d09620fa431b85e300bb211c0ba404d809a014e0018d3b026627b2026c053002207740018015009a105c52e4053800612c46968a38809b000c00a8a5d11da08244fe8a330e5e1654152811a802b000c2f18015112a14bc0368a3917b2267a00aca9315ce1ed4303845f054a0b3c5e189f28017000c36d87210e4600cc04085ad093a375400585d90bba013400a81970a2e330403284d71a1a32d418840158db616b43918dd5032a04240868a8d11c6240c00a843f01290136040850d01f2065c5f58cc102a2025421f83f1091d002e36d87230b5a37540c88b4b093a11b404087210066)) (q (ReplayFast.packedGroup 6 0x5a004c01b0e4205440168b4b033204046988723184204d42b787570d22077c17b81310142135c00483b106de04dc5088a13141612c400a4137965a075c197872f146606a451b41358e3e006e08c856f0e6e04645a58199028604d4596813701aa01340c588231a6201ac5a580d9053e00cc31b88d50036100c0a28094826f050c09a81d7165a34c408c8b4b03321dd44ec81a514de281c0f68341104629842b7869111aa006c1978a3d156613b405684cf056a0ec41eb87f6826b34c408c8b4b0332050c09a806b0066007406c817b16f60a7c07d882301aa2d2c06c837511aa006c050850309da025409b8597096231743c886c707be07ca09ac119104623546988119169606640a18775034a1c9c00d81450269006e2b7801b1a79026635b809881171cdc57786b711f6098c0454099961a02620adc74d024a378a0aac56f028f13fc0a341518ade1d6c54788228037057c0aa84d7196a006a0a4c09501520164071813101ea1d2425881df053a08f438f804c828f12940bb85e102b2134a0a2c4ed014104de07780d500b2036409b8094826b1dd45308a0714de27c451e86410bca0a94197412f87ca16545fd4111870e004a085cd6f005501c61bb807082071d24336801d01f219f40cf867e81e303bc10880d88177016c096819b0b0e13ca030c3750e861d9405d88b5044a21dc088405b8cda007429f80290ade023c2558103009a04bc019805b0ca2193c07d80a901e22dfc0d6405b8cda04bc0bd805b028a0364014856f011e12ac47786bf0a7e007407c8061094a042c07880fb0e520a6404a87030b2e1b1c185883309790186336812f02f6016c0a280d911de1afc124856f011e00a429f87010d8e1ca407c80610129042e2b7853f094a042c3948094825f040c02688ef0d7e15cc04c405b8206013447786bf0ae6016c04cc64908e5016e0a28103009a00a42b788ef0d7e1d0c097808f095601b4336817b0f6a1fc43e68879006603bc06c801d01f20abc09a818106920264363856502ca016a04cc6bf0e060a6404c414591de1afc1af41358c6619440db80fa82071b242f580290ade023c25588ef049214fc3a1866d003a03e409a87cd101a21e433e811108562d2c06c8375017608a42ce8102828318dc56f413591de1afc5a588ef01b20a7c097cb5500d504b605480330c6e1d0c364866d003a17ac6fe8b13012a0ec45e680f082471d5c3ad826703f207dc5688dd08217007407a80a90066023c07882850359040e06c80f5003a19fc113867d01f2016c2148141068a32e402740e999ee23ca073c0e901ce013a030c59701750076348801d00c21d5c09180da80eb2d6c252865900e902f60ad8061174502ee255874306ea1d9445a8821037a0812049c59703e9018600e810b020604bc03081750bea023c04a84a90a7e007401580f501f21d3c391802911de0d8406a8749049203642cb83751ade01ac1a0829f012604d40de867710a6204419240618206023c0978095095214fc00e802b01ea03e40ad803302f61c8c01488ef0d2a1a5c06a87490b2e04d405d80d906ea081414f82ad055622d43b286730da21b3c106884f10a6201c40880bd065204b403040bd89520d141a18207004209843dc84c302de02f209ac7490f9a213c2918521024219c462e836d06ea338c06c412f8e520072081c01d005615bc08141238ee6042e39180d482071c8c08640cf8842122c5e340798cb603ea00ec01d0262035403c802b0ee62d2c06d401d80f2007406d80bb969600aa01fc0bb08ed007600e874f0219007607a869b05ca1d2401f808f01de00ac07c86910e421c7c04a804d003a1b1c36586cd0ce2029405480cf01f62d6c11f806a819f0fa42f585470956078c0b9863f020a0a9c15485c3007a028c074883310420a841cc814719b1007603c802b0e3e01343908095007e023c2a382e509560c8c07780f50d22033c14e821900d62d6c00e884f100e21b41cb8102803b03ec077829d00d61a4410c85eb0d321a6c3a48201003a2ba46c4817d0c6602a466484a51af5007607d82a9054e023c2a384ab0d2220cc40a81030c6619645d980a910e20fa44a787ed170e0e6457b84e50b3200741d98753059a0524147804e8207101c04740cf8e3e01342f58721012a023c2a384ab0e9203bc3da88330fe2033c0358b5b01f62c143198978819f03bc4ba823f0356323c05440938956084c2a4812301262034427832d0cf2149a049c4ab0be21f342f986770cea0e0436e407980f2060403580d9007e023c07a809302b6036c0868131095608ac3ff869b0bea0d04077836f01f22aac38f804d02a217ac0f28d8d01ba1fc405d81bf12e9024e01586910126030601487568127036403c806b06820604077836f00da066401f808f01ea03e434884ab0182024c02685eb030e01dc08380dd0f9a150443587f1017620340f381e512e20c940d582510ce6033c34a85f702f2061430f83eb0481033e5ac8032812703040ff803f011e12ac06c807900d60d040c080ef06de01b40cc80f501f2185438f80d5019e21546c687cd0a8222d43f8880d12e20c9412881690d2a024a067c0d900f201ac1a080ef06de01b40cc80f502f619dc53d832503561b5440640c1807e023c25580d900f201ac1a080ef06de01b40cc80f501f6026405f804d14f606ac4b887f11012) (ReplayFast.packedGroup 6 0x140ef80ef053a0604004808f095600cc07c8085009a061c3da87cf0f561ffc41987f1103e21ec0e980250036067401b818503620c04120807102ce03940b582d10a520794007403783760d344b8401580461c8c011800b00461c840428b2d000a008c0ef82f70ec200243108b4b184206644238897002a1cbc3198d1d0b42011c28684a51792033c06182d501020e32006c1090435001608580610046002c011803706c604c403784ab010a34cc5ab800d15de1adc022800508c2031c6bd82010c661cbc44b877f14a2279452789fb054a00d2037c03706c601ba014c5eb005100de011800b006d021638f8022806f008c391803680df002421e40618e46008a01bcd6f041200dc6b7823b1ade008c0988009087a12ac0d387490bca1dfc4f282eb054a211c38f889700b7304404440379a660d7458188d51a22055c095402380460462016c47b025100a644b884711362b0c44a803d095e0b840a540238012008c01b80d5011e016c014803301962d2c3948d6f00d6036414f8375005a01342f186a7012a04cc25488b710aa021442080fb0126035a02dc03701aa03d43a1805b003a002404780f900462d2c06c8091009a062c03780610b0e165c04a84f30152022c39b8032811712ac2f5863702820efc5c085fd055a15240d0885c80c312ac07a85eb06ea1d0c00e80f900c231743b2854905560ab445a8877020501be07a818b00b600746b7806b0e520a7c02685eb06ea1d0c04a81330952203443c8c5d192619f42c38121084a064201bc0370eea00a453081d51ade27640d28009145a2404353866d00461d3c3978897161e2cec5a58a0703da0d2403787270e5229a451e809b01160eda04dc5e316762cdc2ff85fd070610441d382a30a7e3102014c6a7005100de0048775145a026c35b80c109562d2c503819914de008c6b781a503da27641a080bb14d217ac01a840b0f6a037444b89bf0fe202b4397865b17962e5c711863b03560c3450d8613094a02941e3850d008e00dc06740bb8192026a050c1cd0bd612ac1f4801703ea1bfc2cc8152813700243ba8a2d14de29840488a69169606646b7809a803f22cc31a84ef095617940508601098212f40a685e5003e003c1f687a881430ee40108275070215241fe88c68137281c31a85e5120206940f689d91822225c59b8b3b108e09ec27782b106920bec0c240918e4e008a046c63b066a2822012c4ab0a922e6a011c09101aa047401186a7004a00a63ab808d005100960778d6f00d60a740c086a70cda00240478033019601342f18b4b01b200b41a080df01f6035c25580250f9a1c5409f813b0636041c3f6880d116e1fec0f38113064a024c4ad812701da08b43f587be81271d142cb80930eca02a436384a50cce1c02011c09101aa03d402d8737012203d40778009011e03540bd8023009a062c5a580d900da026c04a80f70956061c45a80ba813701b406c874300b603bc2548dcb01e204b402c8587094a1262011c091006605ec06a80f5023a002404786151696008c3928094804701b406c874301de12a442387b50e2a1f3c3ff87f11022207c04d8d6f00d606041a0830f12120d2447f8c93064a008c6468227036a1f2204dc4a900da03643a180f90b2e03c40de86cf0da2082c112867b029e068c2a48125030502460048091013635bc0c080a101ee02343ba8a2d13e229a44ec8a6109560a742f18b4b140e1d344238897024502366b786a716962bfc3ab808d17ae03ac47740cb8d4e1b64344808d92d2023417f409b8122136c0048b4b0c12066405080f70eea28b44f88a6f140e29a417584ab054a02fc2f580350f6a1c542a0813b112e1fc440881e5024617d46b789d906822e5c0ad8b8301ba0c9404d822501961ef2091cc1114c103de01481f102450286392809181421a9c6b7809116962bfc3ab8bd711de00a412c80eb84c61284346861103f502460508d6f030219b4004874f169618246108775120228b45308621147a27c450389d906820754122872f112e2cdc59d81eb012201bc47f89bf02ba29a42f1838308a20eda06bc02912d1028600480a10d6e2d2c304819901ae03ac3ba8621147a27c45378a0714d217ac1528e3d17b2211c4df89a3112e196c397863b0286129405280470a1a033a075cd6f0301035e05080c98d6e192418e8bae814300240508b2d169606643ba8a610c4227c45038a6905d60a943d140a181421294004864f169618240cc877514c2188451e89f114de281c2f282eb054a03ac5ec89bf13461434023826d08460f7c1f98def094e334a050c5c100121d3c6b7818102861dd44808a2d14c203dc3108a3d13e229bc4ec86410bca0e3c14e872f112e2cdc59d8847056213bc04887490749022e2298455170d00b63a3827e803712ac6164017876610ac1f087a88013002400580090fb20462004cd31001200b409881df003600ac11d818f1a42022c3a480990bca1c840d3829f005604c438f8203002d0266104802a8037006c004402d8232006e0168154801334c400d813103be00240bf8199014200ac11d818f034e04f439b80990e421adc14f80c9011218cc2f580168143035c004c01b1a62002401587210e4603bc0168148801334c400d81df02620bdc004823b1a421d240d3829f026a022459684370e42005e1978196802b1ffc44b820f1822))) (q (q (ReplayFast.packedGroup 6 0x22c04180190e5e0ab444d8895113a2b0c57380a0806301940e380310116024c25580ec803f1dec044804100e2015c00d800b013217ac0328131003e024c07684b100b5007e040863d00160264052813100721c8404580831822006444b889b113a0aac1568b37161e2084561801e80831dec044801b001602642f580650082014401f809302020a9404681310e4203cc04140518e42020431a808d001602642f580a50ec200ae04187230056024a020c0070ef6022400d800b013217ac098831300820fdc0e7865b013a00fc04281c3058a2324045809301be0142020c0570ef6022400d8065026202040208093054a011c042805d00b71c84041405189562ce405d8894808f001c18984a50cce14341368047051a108c1d582210dc60cf418c4041800e020431a8313001602642f5813100721c84062808b0012021406e80411671006600c808a807f196c0ee8006807735440034031800e14342528659061201d43ed8cc901d22dd401880eb0bc1007e0f0801e8073001c06881d906ca098c137403584460042016c039010900ae15280e30e5e225c44d889501722b0c5498ae7096a12cc55d897d04e60df40f2813901fe187c60f86cb0059001e0038181004b1c8c00d400780361c7c01280910236006c005801d01ea077c10a80f90262001c02685eb006e025425880bb018222943f88879000601e415982b5033a015c29f854b0a9a02b40e380a907d2134c281808701660164070851b00f6026c366824d0075009600d871f006e006c02b81df001604c4003877b010602640158089096217ac01a802501761ffc04287f1094a071c045840b00e20a34371803f011a1c8c5c1839b01ad00fe0e38659094a14340238b090bb2087c0ca8102807318ec02840378e42006a014c8f3180e01a2012c63b01c9001e00d871f006e024408d801b001602f40bd80f500d6085402b8131006603e4012804d00c603ec01486330c6e02a425284ff051a1b8c2ec85df067a14fc12482990e0e2c743638007007e064c02c4029806e0134048811b0036002c05e817b01ea01ac10a8057026200cc01287230e4203bc04a84b100b6031c27880c1005221743f883b10ffe21e40d9806103a6017c0ce803904c1018e10a8131037218e40318028807f01e401f88ab115a02bc05a87f510f60acc08f8ad4807303e428184ff00b202a466a8038805331840614011802200a200fc011003d02fe00880be810f004411e4005800a021a081c00503f90406002888e80bb004402e40518022014207bc0110275000e008800281e700441dd40f18022068203bc01100ed03b60088e3c81d700141b440e580220cba06fc0050a29037600285cc81b700146cb40d7800a36aa06ac00502e1033e008816c8197004409940c9800a3762063c0111625030e00887aa818300443e640bb80221ed205cc011108d02ce0088790814b001447e409b80221a0204cc00514d9024e00289ee8123001406d408d800a2682045c005145502260028a66810b001450c4083800a28ea040c00514bd01ee008867c80f300443aa4071800a26f2032c005140900de00280370105018626784d50a7e02b401f4057800a015a015c005005500de3bd801b004601940028131006e12c403040378bc6077c01b8c1080cb0014032406f8022061400787e9022900de0088005006d01863908a3a80b700440bd82150f690096002802500ad00fe00882b515061d52012c0250066008c026808f007e02a400d800501b604c400584ab0a8e00745c0403f804a00cc011808f00d6006c0f480050022002c10a801d01b604c42a384ab094a01342f1803f00c202e402d80590c6618e428680fb008e08c42114061800a004410a813109560bbc06d405b802204c4255804d0bc602cc661838280ab004403d403f86ae155c01f404580aa06144188271092a0ed41f183fe804b009400282d8804b0014041877b000a008c53386350022001400d80250016008c59681310956077c3978037912e211c015c29d01e50096002818c80471c7c00dc005021900460028010803312ac20540018b32000200acae7044500262558c00800b00640158023000a077c00c806101de0a74098800b01ea1d2400a87370a7e2bbc19f86b70012023c255836111de03641318a7b009a02fc03c8044803301843bf801500461cdc29f86b715de002c00281df05ee04c400d84ab004a00dc00c89e513d623bc3a485eb0816098c66589a7076233e200cc0370036009400a80230e6e14fc577833f0d6e002c00281df05ee04c400c88970e5e18cc31d863d008a294450a89b911de129415b404589561d242f58ccb0e2a0ec43fd8e410c25006600d8023026212ac00a87370a7e2bbc19f86b7000a077c59d89710356006201bc023000a077c14e8c2116962792012c023026212ac00a8aef0e6e058c29f86b7010a00140ef82f7149e23bc1318019112e1cbc31988c8803700540118aef0e6e058c35b800b010a00140ef82f7001228845128a2713be0d840808ba91bd6006c3ff88971b0a0234397401b853a04c43b080350e42188200ac01500560184011800b004604c40048761000a077c00a80850e421884012818f006e225c596801b108d00de02d809880370a7400d40258e9208ea00dc77f13c9005601187230046002c0118131002a03d43a4817b003a) (ReplayFast.packedGroup 5 0x3bc026800b01ea17ac0988037012a12c4009805300b2038c07b8033003a14fc2a6854b003202a431b83e9010e1e3c2e182a9007a0a9c42082cb03ce217440a887700de2fcc498819d06a6093c1da83a30312013a00cc14700ad004e0008009003604c401b80950962015c026800b01ea17ac00e8039003201dc06c88a5068e01e429f80a08023000407c40098122000601180090ef6022431e863b00e2021400d80130002004400f80150052017c71b8da100ae1294371802e80530024319800100ba014401440138ef6002404086350111002600d871f0ef6006c005805b00221dec004808b00361c8c020872f112a2b9c0498099026212ac04480a5006900263bd801b00b60024000802d003e004c03583d30ef6022400d8723012601c40f18011009202642f5808d026212c407182f50b8602141ef86590839004e000800900361c8c0088109007604c4056807b00c600c4009812b0222029a009c131066e0ce412180a700fe004a01dc067007601a200fc0150cb6019403e88f300c60272004c0230ef600b404c8011011a0224030830300361c8c049805b0ef60204008808d014a12c40718c11003e226c44a82a7007a0aa45618ae7043a0022030c131003500b6005801a8023000400d800b0e46004400281db0ef6026404980570e3e0064390808901b6020c00685eb0059003628684a500ea1f6c479806b00c2065403985e102ae337a003c00d000d01d603a8006815b08d4003402f805e001a039c073000d02ae3ae80068147344400340a19c16001a04ecaf9000d01ee087800680d72e4c0034069973a001a032cb5b000d018e069800680c30334003405f8586001a02ec359000d01461ad80068077074400340318392001a00ac1cf000d0046000801b00161c8c098876100ae1c7c39080190c421dec04580a50102026401880930112020c31a8c110022005444a4019800e0344705826f0876132c6c987810ece2ca2004c635029500160038313007500063bd800100320c0c0464001800206bc00c40018002006416e803a800300640d7801900021dec0184001800e015c39481cb000a006c0988009058e07fc07e801905ba002c3938b2d0b421dec040808b010a020c04480dd07d2107c420886b019204bc00084e4800b015c002801a8083024c178808c80630bac049402b90662c3c05180ba8033006c38f8018804f3324003401f8e5e225c44a80b915262b9c01340198ef60064020801b00ca023404480710c7a002c04c85eb014a1d84390802a80331dec02080710036015c044800b013217ac0328131003e00c400c872101a9006600380850c7a029409880ab0e42)) (q (ReplayFast.packedGroup 4 0x6c0988037012a12c402b804d001603d42f5801d01fa0094077800501f602fc06c800d01520fa431f8ce102e600f40158871054e22941cc8097002e000c1a9809e800b00140074013800200940778057001e071c054801b026200dc04a84b1009a002c07a85eb0026016402980e3020a03dc07d801f01b1003e00480010022006c0988037012a12c402b804d001603d42f5801d006600640478547008600a40238059004a03bc02980e3005a0aa4153800f1156201c4008843019e12f42ea859f15ee0ff41dc804a801f00040088009011e151c258800306a60d541cd800f004232bc419887515262b9c56a861d05ad00b60008009011e025406580f311560e6c0014029801200040088131011e151c258804d01ea17ac00e80fb0c721c8c077820103c600a44558581100221b406089310b1e2bac31282a9054e0ee407380ff06f20b5a014c0010012023c026800306a60d541cd826505520a9c01082850afd00660008009002200cc00d8131006e025425880570b82013400580f50bd600740098059004a03bc02980e301ee03640148019015218dc1f480870f1e0aa401e82a710822174452882510ee0ef403c819d06a60d54022401980ae006c25284ff00320714685806b07261b8c35785df070e2fac671402980220024000801b004a) (q (ReplayFast.packedGroup 2 0x12c42f583470006015445588ad114a22c405b80b1100e210c060887b01e205bc57b82ab0d9a0a8402782250856026a006c001000a0164009800f006e006c02b804d001603d42f5801d0262196c00a803f01de014c016806d00ca009c46486b9014602742bd815901561da40b0400580020024009808f001e) (ReplayFast.packedGroup 1 0x460004026801b0262002c07a801d006e0254258800f0026001402c800d000603643918007022e1f6c035400380120044000808f0a8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450514 : (runProg 6 (evenMask 217) (s2450514,get4 s2450514 0) p2450514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450514 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,Z4085,Z954,Z954⟩,Z1822,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z312 71),Z3824,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u71 Z1993 71),Z2725⟩,⟨⟨(R Z550 u44 44),Z3937,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1393 32),Z2261,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z730 71),Z4012,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1571,Z2379,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3629,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,Z4115,Z1003,Z1003⟩,Z1850,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z379 1),Z3866,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R u120 Z2049 120),(R Z2777 u56 56)⟩,⟨⟨Z580,Z3956,Z580,Z580⟩,(R Z1426 u96 96),Z2297,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u1 Z804 1),Z4030,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u64 (R u32 Z1597 32) 64),Z2401,Z3353⟩⟩,⟨⟨⟨Z162,Z3718,Z162,Z162⟩,⟨(R Z1051 u69 69),Z4133,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1892,Z2661⟩,⟨⟨Z446,Z3900,Z446,Z446⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2141 u44 44) u58 58),Z2796⟩,⟨⟨(R Z628 u69 69),Z3974,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1482 32),Z2330,(R u57 Z3112 57)⟩,⟨⟨Z873,Z4048,Z873,Z873⟩,Z1710,Z2435,Z3432⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3778,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1099 70),Z4152,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1946 70),Z2689⟩,⟨⟨Z481,Z3919,Z481,Z481⟩,Z1377,(R (R Z2191 u44 44) u59 59),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z677 70),Z3994,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,Z2359,Z3211⟩,⟨⟨Z905,Z4067,Z905,Z905⟩,Z1748,(R Z2487 u128 128),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z4102,Z973,Z973⟩,Z1828,Z2583⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3835,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),(R u71 Z2002 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z560,Z3942,Z560,Z560⟩,Z1404,Z2265,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u32 Z745 32),Z4016,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1578,Z2383,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3658,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4120,Z1022,Z1022⟩,Z1866,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3875,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1232 57),(R u57 Z2067 57),(R u120 Z2782 120)⟩,⟨⟨(R Z601 u5 5),Z3960,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1452,Z2302,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4034,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1661,Z2412,Z3376⟩⟩,⟨⟨⟨Z188,Z3724,Z188,Z188⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,Z1905,(R u120 Z2674 120)⟩,⟨⟨Z454,Z3904,Z454,Z454⟩,Z1330,Z2156,Z2817⟩,⟨⟨(R u6 Z644 6),Z3978,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,Z2336,(R u57 Z3122 57)⟩,⟨⟨Z880,Z4053,Z880,Z880⟩,Z1724,(R Z2457 u44 44),Z3445⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3784,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1105,Z4157,Z1105,Z1105⟩,(R u70 Z1951 70),Z2693⟩,⟨⟨Z493,Z3923,Z493,Z493⟩,(R u32 Z1381 32),(R Z2196 u59 59),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z701 7),Z3998,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1531 u96 96),Z2363,(R u123 Z3256 123)⟩,⟨⟨Z919,Z4071,Z919,Z919⟩,Z1754,(R u57 Z2497 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z4106,Z989,Z989⟩,Z1839,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3841,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1174 32),Z2011,Z2753⟩,⟨⟨Z569,Z3946,Z569,Z569⟩,Z1411,Z2269,(R u57 Z2927 57)⟩,⟨⟨Z769,Z4021,Z769,Z769⟩,(R Z1583 u96 96),Z2388,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z4124,Z1034,Z1034⟩,(R Z1876 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z425,Z3879,Z425,Z425⟩,Z1271,(R u57 Z2076 57),Z2786⟩,⟨⟨Z612,Z3964,Z612,Z612⟩,Z1457,Z2317,(R u123 Z3086 123)⟩,⟨⟨Z850,Z4039,Z850,Z850⟩,Z1693,Z2419,Z3385⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3739,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1076 6),Z4142,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1923 6),(R u120 Z2680 120)⟩,⟨⟨Z463,Z3908,Z463,Z463⟩,(R Z1344 u59 59),(R Z2165 u105 105),Z2821⟩,⟨⟨(R u70 Z661 70),Z3983,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1494 32),Z2341,(R u64 Z3172 64)⟩,⟨⟨Z889,Z4057,Z889,Z889⟩,Z1733,Z2470,Z3469⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3791,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1126 7),Z4165,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1968 7),Z2703⟩,⟨⟨Z504,Z3927,Z504,Z504⟩,Z1385,Z2253,(R u120 Z2888 120)⟩,⟨⟨(R u71 Z714 71),Z4002,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1536 32),Z2368,(R u64 Z3267 64)⟩,⟨⟨Z929,Z4076,Z929,Z929⟩,Z1773,(R u57 Z2505 57),Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z999,Z4111,Z999,Z999⟩,Z1846,Z2604⟩,⟨⟨Z368,Z3861,Z368,Z368⟩,(R u120 Z1202 120),Z2042,Z2761⟩,⟨⟨Z575,Z3950,Z575,Z575⟩,Z1421,Z2276,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z789 u96 96),Z4025,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1590 32),Z2395,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,Z4129,Z1041,Z1041⟩,Z1884,Z2651⟩,⟨⟨Z437,Z3884,Z437,Z437⟩,Z1307,Z2117,(R u120 Z2791 120)⟩,⟨⟨Z619,Z3968,Z619,Z619⟩,(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z860,Z4043,Z860,Z860⟩,Z1701,Z2430,Z3415⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3759,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1091 70),Z4147,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1938 70),(R u120 Z2685 120)⟩,⟨⟨Z472,Z3915,Z472,Z472⟩,(R Z1348 u59 59),(R Z2169 u122 122),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z670 70),Z3987,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1512,Z2353,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z896,Z4062,Z896,Z896⟩,Z1743,(R Z2482 u128 128),Z3493⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3805,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z2710⟩,⟨⟨Z525,Z3933,Z525,Z525⟩,Z1389,Z2257,(R u120 Z2895 120)⟩,⟨⟨(R u71 Z723 71),Z4006,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1540 32),Z2374,(R u64 Z3276 64)⟩,⟨⟨Z948,Z4081,Z948,Z948⟩,Z1798,Z2557,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z955,Z4087,Z955,Z955⟩,(R Z1823 u44 44),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z313 71),Z3825,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z2736⟩,⟨⟨(R Z551 u44 44),Z3938,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1394 32),Z2262,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z732 71),Z4013,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1573,Z2380,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3641,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4116,Z1004,Z1004⟩,Z1851,Z2617⟩,⟨⟨(R u1 Z382 1),Z3868,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1226 57),(R u120 Z2051 120),(R Z2779 u56 56)⟩,⟨⟨Z590,Z3957,Z590,Z590⟩,Z1428,Z2299,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u1 Z806 1),Z4031,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1608 32),Z2409,Z3372⟩⟩,⟨⟨⟨Z163,Z3719,Z163,Z163⟩,⟨(R Z1053 u69 69),Z4134,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1895,Z2662⟩,⟨⟨Z448,Z3901,Z448,Z448⟩,(R (R Z1320 u89 89) u122 122),(R Z2142 u58 58),Z2797⟩,⟨⟨(R Z630 u69 69),Z3975,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1483 32),Z2333,(R u57 Z3116 57)⟩,⟨⟨Z875,Z4049,Z875,Z875⟩,Z1716,Z2437,Z3433⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3780,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1100 70),Z4153,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1947 70),(R u120 Z2690 120)⟩,⟨⟨Z484,Z3920,Z484,Z484⟩,Z1378,(R (R Z2193 u44 44) u59 59),(R u120 Z2838 120)⟩,⟨⟨(R u70 Z679 70),Z3995,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1525,Z2360,(R u64 Z3219 64)⟩,⟨⟨Z907,Z4068,Z907,Z907⟩,Z1749,(R u57 Z2490 57),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z4103,Z975,Z975⟩,Z1836,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3837,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨Z561,Z3943,Z561,Z561⟩,Z1405,Z2266,(R u57 Z2924 57)⟩,⟨⟨(R u32 Z751 32),Z4017,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1579,Z2384,Z3323⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R Z1025 u5 5),Z4121,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1869,(R u123 Z2625 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3876,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1234 57),(R u57 Z2070 57),(R u120 Z2783 120)⟩,⟨⟨(R Z602 u5 5),Z3961,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1453,Z2304,(R u123 Z3050 123)⟩,⟨⟨Z845,Z4036,Z845,Z845⟩,(R u65 Z1670 65),Z2414,Z3380⟩⟩,⟨⟨⟨Z189,Z3733,Z189,Z189⟩,⟨(R u6 Z1060 6),Z4139,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u6 Z1912 6),Z2677⟩,⟨⟨Z457,Z3905,Z457,Z457⟩,Z1333,Z2158,Z2818⟩,⟨⟨(R u6 Z650 6),Z3979,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1488,Z2337,(R u57 Z3123 57)⟩,⟨⟨Z882,Z4054,Z882,Z882⟩,Z1727,Z2462,Z3446⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3786,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1110,Z4159,Z1110,Z1110⟩,Z1952,Z2697⟩,⟨⟨Z495,Z3924,Z495,Z495⟩,(R u32 Z1382 32),(R u123 Z2202 123),Z2847⟩,⟨⟨(R u7 Z704 7),Z3999,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1533 u96 96),Z2365,Z3257⟩,⟨⟨Z921,Z4072,Z921,Z921⟩,Z1758,(R u57 Z2499 57),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4107,Z990,Z990⟩,Z1841,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3854,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1186 u56 56),(R Z2034 u56 56),Z2758⟩,⟨⟨Z570,Z3947,Z570,Z570⟩,Z1415,Z2270,(R u57 Z2928 57)⟩,⟨⟨Z772,Z4022,Z772,Z772⟩,(R Z1584 u96 96),Z2389,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1035,Z4125,Z1035,Z1035⟩,Z1880,Z2647⟩,⟨⟨Z431,Z3881,Z431,Z431⟩,(R Z1291 u58 58),(R u57 Z2078 57),Z2787⟩,⟨⟨Z613,Z3965,Z613,Z613⟩,Z1462,(R (R Z2323 u105 105) u125 125),(R u123 Z3087 123)⟩,⟨⟨Z854,Z4040,Z854,Z854⟩,Z1695,Z2420,Z3386⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3741,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1079,Z4144,Z1079,Z1079⟩,(R u6 Z1924 6),Z2682⟩,⟨⟨Z466,Z3909,Z466,Z466⟩,(R Z1345 u59 59),(R (R Z2166 u105 105) u122 122),Z2823⟩,⟨⟨(R u70 Z664 70),Z3984,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1496 32),Z2342,(R u64 Z3173 64)⟩,⟨⟨Z892,Z4058,Z892,Z892⟩,Z1736,Z2472,Z3488⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3792,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),Z4166,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1973 7),Z2704⟩,⟨⟨Z506,Z3928,Z506,Z506⟩,(R u32 Z1386 32),Z2254,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z717 71),Z4003,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1537 32),Z2369,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z933,Z4078,Z933,Z933⟩,Z1775,(R u57 Z2506 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4112,Z1000,Z1000⟩,Z1847,Z2610⟩,⟨⟨(R u1 Z370 1),Z3862,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1210 u96 96),(R u120 Z2043 120),Z2762⟩,⟨⟨Z577,Z3951,Z577,Z577⟩,(R Z1422 u96 96),Z2278,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z791 u96 96),Z4026,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u64 (R u32 Z1591 32) 64),Z2396,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,Z4130,Z1043,Z1043⟩,Z1886,Z2655⟩,⟨⟨Z440,Z3896,Z440,Z440⟩,Z1309,Z2126,(R u120 Z2792 120)⟩,⟨⟨Z622,Z3969,Z622,Z622⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨⟨Z863,Z4045,Z863,Z863⟩,Z1704,Z2432,Z3417⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3763,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1093 70),Z4148,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1940 70),(R u120 Z2686 120)⟩,⟨⟨Z474,Z3916,Z474,Z474⟩,(R u123 Z1366 123),Z2170,(R u120 Z2834 120)⟩,⟨⟨(R u70 Z673 70),Z3988,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1513,Z2356,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z897,Z4063,Z897,Z897⟩,Z1744,(R Z2484 u128 128),Z3498⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3806,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u7 Z1978 7),Z2716⟩,⟨⟨Z526,Z3934,Z526,Z526⟩,Z1390,Z2258,(R u120 Z2897 120)⟩,⟨⟨(R u71 Z726 71),Z4009,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1541 32),Z2376,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z949,Z4082,Z949,Z949⟩,Z1799,Z2560,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z4088,Z961,Z961⟩,(R Z1824 u44 44),(R Z2567 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3830,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z2742⟩,⟨⟨(R Z552 u44 44),Z3940,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1395,Z2263,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z735,Z4014,Z735,Z735⟩,Z1575,Z2381,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3652,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1013,Z4117,Z1013,Z1013⟩,Z1852,(R Z2618 u59 59)⟩,⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1229 57),(R u120 Z2054 120),(R u120 Z2780 120)⟩,⟨⟨Z596,Z3958,Z596,Z596⟩,Z1450,Z2300,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),Z2410,Z3373⟩⟩,⟨⟨⟨Z164,Z3721,Z164,Z164⟩,⟨(R Z1054 u69 69),Z4135,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1900 u69 69),Z2663⟩,⟨⟨Z450,Z3902,Z450,Z450⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),Z2804⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,(R u32 Z1484 32),Z2334,(R u57 Z3117 57)⟩,⟨⟨Z876,Z4051,Z876,Z876⟩,Z1721,(R u64 Z2438 64),Z3437⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3782,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),Z4155,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1949 70),(R u120 Z2691 120)⟩,⟨⟨Z486,Z3921,Z486,Z486⟩,Z1379,(R (R Z2194 u44 44) u59 59),(R u120 Z2839 120)⟩,⟨⟨Z686,Z3996,Z686,Z686⟩,Z1526,Z2361,(R Z3237 u59 59)⟩,⟨⟨Z913,Z4069,Z913,Z913⟩,Z1751,(R u57 Z2493 57),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z4104,Z976,Z976⟩,Z1837,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3839,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R u71 Z2004 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z566,Z3944,Z566,Z566⟩,Z1409,Z2267,(R u57 Z2925 57)⟩,⟨⟨(R u32 Z758 32),Z4018,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1581 u96 96),Z2385,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z4122,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1874 u5 5),(R u123 Z2629 123)⟩,⟨⟨Z421,Z3877,Z421,Z421⟩,(R u57 Z1235 57),(R u57 Z2072 57),Z2784⟩,⟨⟨Z609,Z3962,Z609,Z609⟩,Z1454,Z2306,Z3052⟩,⟨⟨Z847,Z4037,Z847,Z847⟩,(R u65 Z1673 65),Z2416,Z3382⟩⟩,⟨⟨⟨Z190,Z3735,Z190,Z190⟩,⟨(R u6 Z1063 6),Z4140,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1918 6),(R u120 Z2678 120)⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,Z1334,Z2161,Z2819⟩,⟨⟨(R u6 Z651 6),Z3980,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1492 32),Z2339,(R u57 Z3124 57)⟩,⟨⟨Z884,Z4055,Z884,Z884⟩,Z1730,Z2463,Z3454⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3787,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1120 7),Z4160,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1958,Z2700⟩,⟨⟨Z496,Z3925,Z496,Z496⟩,Z1383,Z2250,Z2858⟩,⟨⟨(R u7 Z706 7),Z4000,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,Z2366,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z925,Z4074,Z925,Z925⟩,Z1760,(R u57 Z2502 57),Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z994,Z4108,Z994,Z994⟩,Z1842,Z2594⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3858,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u120 Z1193 120),(R Z2035 u56 56),Z2759⟩,⟨⟨Z572,Z3948,Z572,Z572⟩,Z1416,Z2271,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z778,Z4023,Z778,Z778⟩,(R Z1585 u96 96),Z2393,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1037,Z4126,Z1037,Z1037⟩,Z1881,Z2649⟩,⟨⟨Z433,Z3882,Z433,Z433⟩,(R Z1292 u58 58),(R u57 Z2080 57),Z2788⟩,⟨⟨Z616,Z3966,Z616,Z616⟩,Z1468,(R Z2324 u105 105),(R u123 Z3088 123)⟩,⟨⟨Z856,Z4041,Z856,Z856⟩,Z1696,Z2422,Z3388⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3749,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4145,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1925 6),Z2683⟩,⟨⟨Z468,Z3910,Z468,Z468⟩,(R Z1346 u59 59),(R (R Z2167 u105 105) u122 122),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3985,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1497 32),Z2346,(R Z3183 u58 58)⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,Z1741,Z2474,Z3489⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3801,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1129 7),Z4167,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1974 7),Z2706⟩,⟨⟨Z522,Z3929,Z522,Z522⟩,(R u32 Z1387 32),Z2255,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z720 71),Z4004,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1538 32),Z2371,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z935,Z4079,Z935,Z935⟩,Z1796,Z2541,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,Z4113,Z1001,Z1001⟩,Z1848,Z2613⟩,⟨⟨(R u1 Z373 1),Z3863,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1220 57),(R u120 Z2045 120),Z2770⟩,⟨⟨Z578,Z3952,Z578,Z578⟩,(R Z1423 u96 96),Z2285,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u1 Z795 1),Z4027,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1595 32),Z2398,Z3351⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1045,Z4131,Z1045,Z1045⟩,Z1889,Z2656⟩,⟨⟨Z442,Z3897,Z442,Z442⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2138 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨Z625,Z3970,Z625,Z625⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),(R u57 Z3110 57)⟩,⟨⟨Z866,Z4046,Z866,Z866⟩,Z1705,Z2433,Z3424⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3775,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1095 70),Z4150,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1941 70),Z2687⟩,⟨⟨Z478,Z3917,Z478,Z478⟩,Z1375,Z2181,(R u120 Z2835 120)⟩,⟨⟨(R u70 Z674 70),Z3991,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1514,Z2357,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z898,Z4065,Z898,Z898⟩,Z1745,(R Z2485 u128 128),Z3500⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3817,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u71 Z1988 71),Z2721⟩,⟨⟨Z527,Z3935,Z527,Z527⟩,Z1391,Z2259,(R u120 Z2901 120)⟩,⟨⟨(R u71 Z727 71),Z4010,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1546,Z2377,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z950,Z4083,Z950,Z950⟩,Z1803,(R Z2562 u58 58),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z4089,Z972,Z972⟩,(R Z1825 u44 44),Z2579⟩,⟨⟨Z315,Z3833,Z315,Z315⟩,(R u71 Z1155 71),(R u71 Z2000 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3941,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1403,Z2264,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z739,Z4015,Z739,Z739⟩,Z1576,Z2382,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3656,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4118,Z1019,Z1019⟩,Z1860,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z399 65),Z3874,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),Z2059,(R u120 Z2781 120)⟩,⟨⟨Z599,Z3959,Z599,Z599⟩,Z1451,Z2301,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u65 Z824 65),Z4033,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2411,Z3375⟩⟩,⟨⟨⟨Z187,Z3722,Z187,Z187⟩,⟨(R Z1056 u69 69),Z4137,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1901 u69 69),Z2667⟩,⟨⟨Z451,Z3903,Z451,Z451⟩,Z1322,Z2154,Z2806⟩,⟨⟨(R u6 Z638 6),Z3977,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1485 32),Z2335,(R u57 Z3118 57)⟩,⟨⟨Z878,Z4052,Z878,Z878⟩,Z1722,(R u64 Z2449 64),Z3439⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3783,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),Z4156,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1950 70),(R u120 Z2692 120)⟩,⟨⟨Z490,Z3922,Z490,Z490⟩,(R u32 Z1380 32),(R (R Z2195 u44 44) u59 59),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z697 7),Z3997,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1528 u96 96),Z2362,(R u123 Z3255 123)⟩,⟨⟨Z916,Z4070,Z916,Z916⟩,Z1752,(R u57 Z2496 57),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z4105,Z988,Z988⟩,Z1838,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3840,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1168 32),Z2005,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z567,Z3945,Z567,Z567⟩,Z1410,Z2268,(R u57 Z2926 57)⟩,⟨⟨Z761,Z4020,Z761,Z761⟩,(R Z1582 u96 96),Z2387,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4123,Z1032,Z1032⟩,(R Z1875 u5 5),Z2630⟩,⟨⟨Z424,Z3878,Z424,Z424⟩,Z1269,(R u57 Z2074 57),Z2785⟩,⟨⟨Z610,Z3963,Z610,Z610⟩,Z1456,Z2311,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z849,Z4038,Z849,Z849⟩,(R (R Z1687 u105 105) u113 113),Z2418,Z3384⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3737,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1069 6),Z4141,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1920 6),(R u120 Z2679 120)⟩,⟨⟨Z460,Z3907,Z460,Z460⟩,Z1336,(R (R Z2164 u105 105) u122 122),Z2820⟩,⟨⟨Z656,Z3982,Z656,Z656⟩,(R u32 Z1493 32),Z2340,Z3158⟩,⟨⟨Z886,Z4056,Z886,Z886⟩,Z1731,Z2466,Z3467⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3789,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1122 7),Z4161,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1967 7),Z2702⟩,⟨⟨Z503,Z3926,Z503,Z503⟩,Z1384,Z2252,(R u120 Z2886 120)⟩,⟨⟨Z709,Z4001,Z709,Z709⟩,(R u32 Z1535 32),Z2367,(R u64 Z3265 64)⟩,⟨⟨Z926,Z4075,Z926,Z926⟩,Z1763,(R u57 Z2503 57),Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4110,Z998,Z998⟩,Z1843,Z2601⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3859,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u120 Z1196 120),Z2038,Z2760⟩,⟨⟨Z574,Z3949,Z574,Z574⟩,Z1417,Z2273,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R Z786 u96 96),Z4024,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1589 32),Z2394,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1039,Z4127,Z1039,Z1039⟩,Z1883,Z2650⟩,⟨⟨Z434,Z3883,Z434,Z434⟩,(R Z1293 u58 58),(R u57 Z2081 57),(R u120 Z2790 120)⟩,⟨⟨Z618,Z3967,Z618,Z618⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3098⟩,⟨⟨Z858,Z4042,Z858,Z858⟩,Z1698,Z2424,Z3390⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3756,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),Z4146,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1935 70),(R u120 Z2684 120)⟩,⟨⟨Z469,Z3912,Z469,Z469⟩,(R Z1347 u59 59),(R (R Z2168 u105 105) u122 122),(R Z2831 u56 56)⟩,⟨⟨(R u70 Z668 70),Z3986,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1500,Z2348,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z895,Z4061,Z895,Z895⟩,Z1742,Z2476,Z3491⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3803,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R u7 Z1976 7),Z2707⟩,⟨⟨Z524,Z3930,Z524,Z524⟩,(R u32 Z1388 32),Z2256,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z721 71),Z4005,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1539 32),Z2372,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z937,Z4080,Z937,Z937⟩,Z1797,Z2554,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3627,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,Z1849,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z376 1),Z3864,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1223 57),Z2048,Z2771⟩,⟨⟨Z579,Z3955,Z579,Z579⟩,(R Z1424 u96 96),Z2287,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u64 (R u32 Z1596 32) 64),Z2399,Z3352⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1048,Z4132,Z1048,Z1048⟩,Z1890,Z2657⟩,⟨⟨Z443,Z3898,Z443,Z443⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2140 u44 44) u58 58),(R u120 Z2794 120)⟩,⟨⟨(R Z627 u69 69),Z3973,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,Z2329,(R u57 Z3111 57)⟩,⟨⟨Z868,Z4047,Z868,Z868⟩,Z1707,Z2434,Z3427⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3776,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1097 70),Z4151,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨Z480,Z3918,Z480,Z480⟩,(R u32 Z1376 32),Z2185,(R u120 Z2836 120)⟩,⟨⟨(R u70 Z676 70),Z3992,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,Z2358,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z902,Z4066,Z902,Z902⟩,Z1746,(R Z2486 u128 128),Z3501⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3823,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u71 Z1991 71),Z2722⟩,⟨⟨Z548,Z3936,Z548,Z548⟩,(R u32 Z1392 32),Z2260,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z729 71),Z4011,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2378,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z951,Z4084,Z951,Z951⟩,(R Z1820 u44 44),(R Z2563 u58 58),Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450514 ok2450514)
