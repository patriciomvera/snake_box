import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2477971 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 442373) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 1663051) (lf 57731139051561)) (node (node (lf 139273) (lf 12482723857) (lf 139273) (lf 139273)) (lf 31339772698647) (lf 48933972254741) (lf 139104127590605)) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399665325) (lf 1810525) (lf 974931)) (node (node (lf 15235063971) (lf 126458199326806) (lf 15235063971) (lf 15235063971)) (lf 15235342531) (lf 15504007363) (lf 70926889558125))) (node (node (node (lf 1122437) (lf 16643981317) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 13758980293) (lf 1117024664621465828)) (node (node (lf 12013756563) (lf 15704342545) (lf 12013756563) (lf 12013756563)) (lf 66524279136281) (lf 122609976631495) (lf 132507192090799)) (node (node (lf 837756402579759250) (lf 16107044918) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 14967070935) (lf 8121131093)) (node (node (lf 125906229502117) (lf 136354743648356) (lf 125906229502117) (lf 125906229502117)) (lf 918844288368394372) (lf 128108474425509) (lf 140204310388959))) (node (node (node (lf 684626317392527492) (lf 12482723847) (lf 684626317392527492) (lf 684626317392527492)) (lf 3557187619) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 810733705035423876) (lf 10201235480) (lf 810733705035423876) (lf 810733705035423876)) (lf 136352328261812) (lf 48933972287513) (lf 9372026984762365821102)) (node (node (lf 2214846487) (lf 109964048269376) (lf 2214846487) (lf 2214846487)) (lf 1144019871287591070) (lf 9371950412022486253726) (lf 16712130791)) (node (node (lf 31338833174565) (lf 17047683192) (lf 31338833174565) (lf 31338833174565)) (lf 127008023060679) (lf 4353927054535982366758) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 15704580202) (lf 918828892453732484) (lf 918828892453732484)) (lf 4279914871868140961828) (lf 16174948557) (lf 68726792429645)) (node (node (lf 48930482233367) (lf 14362001448) (lf 48930482233367) (lf 48930482233367)) (lf 855787295844155546) (lf 4501419935184131276826) (lf 132507057856721)) (node (node (lf 10625612834976808796176) (lf 128656283091016) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115557171361) (lf 120960776274080) (lf 136905775456473)) (node (lf 102816082649251) (lf 119310502125765) (lf 1908841) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 13422362629) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 1187977) (lf 13422362641) (lf 1187977) (lf 1187977)) (lf 4353710855362368028694) (lf 4280040988602572242964) (lf 8855504637150434525356)) (node (node (lf 7969822190145161576584) (lf 136351522422836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021021) (lf 68725718556701) (lf 811059)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 8634112179769926238370) (lf 68726792364093))) (node (node (node (lf 73735) (lf 2080773) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 14832771277) (lf 1117024664621449416)) (node (node (lf 46730922074131) (lf 16643981329) (lf 46730922074131) (lf 46730922074131)) (lf 31339638497305) (lf 9076798002144061571222) (lf 140203907735759)) (node (node (lf 10805813403) (lf 105565599039546) (lf 10805813403) (lf 10805813403)) (lf 34638576148527) (lf 14967038159) (lf 8389566517)) (node (node (lf 8412526040113556504708) (lf 131956831289446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1026932878649892996) (lf 128108474179749) (lf 140204243271902))) (node (node (node (lf 630801) (lf 13422362631) (lf 630801) (lf 630801)) (lf 3691405331) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (lf 105016045559987) (lf 16711885015) (lf 62129856946257)) (node (node (lf 10805829783) (lf 125357211287616) (lf 10805829783) (lf 10805829783)) (lf 2398355985748246003744) (lf 14967054545) (lf 16577781975)) (node (lf 57727112224777) (lf 127008023109831) (lf 131407277777095) (lf 3211529))) (node (node (node (lf 9961593105864873607174) (lf 16644104312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4279914871868140847124) (lf 5839167571) (lf 132507057873101)) (node (node (lf 3246879176145877762056) (lf 15704342568) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35738222026805) (lf 121510733439179) (lf 1085498367919587536)) (node (node (lf 10805829785) (lf 17047289928) (lf 10805829785) (lf 10805829785)) (lf 869299194305118384) (lf 6778806339) (lf 136905708339416)) (node (lf 837765199746654370) (lf 128107668906183) (lf 57731273498665) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 14630821978) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 129206509461699) (lf 136905372803303)) (node (node (lf 1204243) (lf 14362001425) (lf 1204243) (lf 1204243)) (lf 31339772813353) (lf 48934106587207) (lf 1957999)) (node (node (lf 120407194837147) (lf 12885426230) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 139103053766861) (lf 2023635)) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 4280131071041755430980) (lf 4612235521360850026556))) (node (node (node (lf 1122439) (lf 1187975) (lf 1122439) (lf 1122439)) (lf 132504104607917) (lf 15906611405) (lf 131407546245291)) (node (node (lf 46732801187861) (lf 2080785) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023593) (lf 1777753) (lf 131407411994799)) (node (node (lf 10805813397) (lf 119859250413626) (lf 10805813397) (lf 10805813397)) (lf 140200686117051) (lf 17114587295) (lf 2023543)) (node (node (lf 56628003282983) (lf 131957099724906) (lf 56628003282983) (lf 56628003282983)) (lf 56630687899719) (lf 1044961022799544484) (lf 1148553160883421374))) (node (node (node (lf 1417361) (lf 14362001415) (lf 1417361) (lf 1417361)) (lf 12148170915) (lf 62127843418185) (lf 62129722712141)) (node (node (lf 118207768879251) (lf 138548666662936) (lf 118207768879251) (lf 118207768879251)) (lf 103916399648923) (lf 136903762043033) (lf 4169459615997977296944)) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (lf 4722659249834531618848) (lf 14832836769) (lf 70926621024313)) (node (lf 3837174995301750325256) (lf 8486466157489772093574) (lf 131407143526599) (lf 3244301))) (node (node (node (lf 1302663) (lf 10200743953) (lf 1302663) (lf 1302663)) (lf 103916265447589) (lf 5839151171) (lf 130307900350637)) (node (node (lf 119307817394327) (lf 2080808) (lf 119307817394327) (lf 119307817394327)) (lf 68723839311925) (lf 122610245066907) (lf 1085498367650955440)) (node (node (lf 12953329821) (lf 15435874388) (lf 12953329821) (lf 12953329821)) (lf 869298094524989600) (lf 6913024035) (lf 136904768684216)) (node (lf 1053944579064422562) (lf 128107668971721) (lf 66527500755017) (lf 1089543)))) (node (node (node (node (lf 73733) (lf 15436128358) (lf 73733) (lf 73733)) (lf 12819226795) (lf 1053955576194228418) (lf 132506789388489)) (node (node (lf 12013707411) (lf 15301640209) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 4353854988144777773078) (lf 61030076833839)) (node (node (lf 102815008776339) (lf 14630469686) (lf 102815008776339) (lf 102815008776339)) (lf 7084401006900703232156) (lf 1135028616763637916) (lf 1728691)) (node (node (lf 88255274378863047984037892) (lf 17047437402) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 112713432342723) (lf 4280131069392286416932) (lf 16980476092))) (node (node (node (lf 1122313) (lf 1105960) (lf 1122313) (lf 1122313)) (lf 1080969475564863632) (lf 14027448523) (lf 131407411962059)) (node (node (lf 99516339658901) (lf 10200989720) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184565) (lf 66526426882121) (lf 140203773452463)) (node (node (lf 14832345237) (lf 131953878499386) (lf 14832345237) (lf 14832345237)) (lf 140200551866527) (lf 140202699612367) (lf 7986798679)) (node (node (lf 127005338427555) (lf 136355548954736) (lf 127005338427555) (lf 127005338427555)) (lf 118210990497987) (lf 56631493189671) (lf 70926621089857))) (node (node (node (lf 1679493) (lf 15301927012) (lf 1679493) (lf 1679493)) (lf 837768498751226002) (lf 14027448521) (lf 68726792478765)) (node (node (lf 963853893275631750) (lf 12482723880) (lf 963853893275631750) (lf 963853893275631750)) (lf 105015911211163) (lf 136903761928345) (lf 132507192107185)) (node (node (lf 14966841503) (lf 117661166649416) (lf 14966841503) (lf 14966841503)) (lf 106115691389105) (lf 999920078052524192) (lf 4722911483303528431672)) (node (lf 129204361732267) (lf 3837319124235667931144) (lf 8781695141208057757862) (lf 3260687))) (node (node (node (lf 1695903) (lf 12080021521) (lf 1695903) (lf 1695903)) (lf 846777897163571348) (lf 14698569923) (lf 132507057823949)) (node (node (lf 119307280490633) (lf 109963242962996) (lf 119307280490633) (lf 119307280490633)) (lf 106115557187765) (lf 999920078253867162) (lf 958563)) (node (node (lf 3422871587) (lf 16912449620) (lf 3422871587) (lf 3422871587)) (lf 14161584323) (lf 15772459235) (lf 8255266907)) (node (lf 15906218155) (lf 8560226109437932765320) (lf 62129454227529) (lf 1187973))))) (node (node (node (node (node (lf 1204357) (lf 1089590) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 113813212455107) (lf 66528037642313)) (node (node (lf 270353) (lf 12483436602) (lf 270353) (lf 270353)) (lf 4353710855362368127014) (lf 4280059004650550607940) (lf 139104127590573)) (node (node (lf 7969714099905612644488) (lf 126455917625396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665309) (lf 51133398294605) (lf 1007715)) (node (node (lf 11476983971) (lf 128657222615126) (lf 11476983971) (lf 11476983971)) (lf 14161633475) (lf 15504007331) (lf 70926889492573))) (node (node (node (lf 1220741) (lf 16644087928) (lf 1220741) (lf 1220741)) (lf 8781505959783715651750) (lf 14832738507) (lf 1080992019110461640)) (node (node (lf 14161240211) (lf 15704662122) (lf 14161240211) (lf 14161240211)) (lf 35737953542185) (lf 122609976533143) (lf 140203907735783)) (node (node (lf 981871590655615122) (lf 16643981366) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244535) (lf 14967070927) (lf 8121131061)) (node (node (lf 810742502000967812) (lf 138553766936676) (lf 810742502000967812) (lf 810742502000967812)) (lf 8412634141899923931268) (lf 130307497681093) (lf 140204310388927))) (node (node (node (lf 900799099506311300) (lf 12483354682) (lf 900799099506311300) (lf 900799099506311300)) (lf 3557187603) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (lf 136351858458776) (lf 66526426865689) (lf 9372026984762097385646)) (node (node (lf 6375596059) (lf 12885590080) (lf 6375596059) (lf 6375596059)) (lf 1144019321196232862) (lf 14967087321) (lf 16712130775)) (node (node (lf 57727649128487) (lf 17047715964) (lf 57727649128487) (lf 57727649128487)) (lf 118211393151171) (lf 131407277777123) (lf 3227907))) (node (node (node (lf 253969) (lf 16107044871) (lf 253969) (lf 253969)) (lf 4279914871868140961812) (lf 16174948553) (lf 68726792429613)) (node (node (lf 18143619751945) (lf 14630469672) (lf 18143619751945) (lf 18143619751945)) (lf 846779546229620890) (lf 122610379350227) (lf 132507057856689)) (node (node (lf 106113677910173) (lf 131954818023496) (lf 106113677910173) (lf 106113677910173)) (lf 106115557105825) (lf 1859683) (lf 136905775456441)) (node (lf 129204361715875) (lf 128106595147973) (lf 62129454243941) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 13422862408) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 129206375243971) (lf 132506789404901)) (node (node (lf 1319057) (lf 13422960712) (lf 1319057) (lf 1319057)) (lf 4353710854812276670486) (lf 4280059003001081724948) (lf 9298240007368015970476)) (node (node (lf 7969822190145161560200) (lf 138550545711156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557138605) (lf 14832853197) (lf 679987)) (node (node (lf 29139809902627) (lf 17047404630) (lf 29139809902627) (lf 29139809902627)) (lf 46734143692867) (lf 1876069) (lf 4722929499901061333084))) (node (node (node (lf 188423) (lf 2080901) (lf 188423) (lf 188423)) (lf 106114751783085) (lf 15906513101) (lf 1925227)) (node (node (lf 46732801122323) (lf 16644186232) (lf 46732801122323) (lf 46732801122323)) (lf 66524279119913) (lf 9076770979996205891734) (lf 140203907735727)) (node (node (lf 10537361557) (lf 109963645616186) (lf 10537361557) (lf 10537361557)) (lf 34638576148511) (lf 17114587351) (lf 7852564565)) (node (node (lf 1026919682631049348) (lf 136354877866086) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1630279) (lf 130307497435301) (lf 140204243271870))) (node (node (node (lf 630829) (lf 13422878792) (lf 630829) (lf 630829)) (lf 3959840803) (lf 16040845519) (lf 1941613)) (node (node (lf 47832446984211) (lf 128653061865496) (lf 47832446984211) (lf 47832446984211)) (lf 105016045559979) (lf 14564384921) (lf 70926084202545)) (node (node (lf 12819112095) (lf 126456722931776) (lf 12819112095) (lf 12819112095)) (lf 4722659250934311747632) (lf 14967054497) (lf 1144050661371723990)) (node (lf 2066251531580122365960) (lf 7896134315035445444742) (lf 131407277777063) (lf 3227913))) (node (node (node (lf 1302673) (lf 16912539772) (lf 1302673) (lf 1302673)) (lf 103916265447603) (lf 6107603027) (lf 132507057873069)) (node (node (lf 88520954929301) (lf 16107044904) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311931) (lf 121510733439131) (lf 1085498367919587504)) (node (node (lf 12953329823) (lf 14362001492) (lf 12953329823) (lf 12953329823)) (lf 869299194305118368) (lf 6778806307) (lf 136905708339384)) (node (lf 1053937981860438178) (lf 119311039013061) (lf 66528037642343) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 15301640197) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 129207314800843) (lf 132506789404873)) (node (node (lf 1543675923) (lf 14362484822) (lf 1543675923) (lf 1543675923)) (lf 31339772813337) (lf 48934106488855) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 13422362678) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472861) (lf 139103053766813) (lf 2023603)) (node (node (lf 55528357437477) (lf 131956025983066) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 4280131071041755430948) (lf 4722929496601989447740))) (node (node (node (lf 1237127) (lf 10200743943) (lf 1237127) (lf 1237127)) (lf 864788446912544912) (lf 8707854109071898132676) (lf 130307900334283)) (node (node (lf 86321931657363) (lf 2080913) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023577) (lf 48934106603593) (lf 140203773485263)) (node (node (lf 12684894365) (lf 125356808634426) (lf 12684894365) (lf 12684894365)) (lf 140200686117039) (lf 122610245099727) (lf 8121147495)) (node (node (lf 56628540153895) (lf 136355146301546) (lf 56628540153895) (lf 56628540153895)) (lf 56630687883331) (lf 1062975421309026468) (lf 70926889590897))) (node (node (node (lf 1679505) (lf 14362402902) (lf 1679505) (lf 1679505)) (lf 12148170899) (lf 12396716465226540220432) (lf 62129722712109)) (node (node (lf 118208171548823) (lf 17046896664) (lf 118208171548823) (lf 118208171548823)) (lf 103916399583387) (lf 16711885001) (lf 4722875449008145956912)) (node (node (lf 14966579355) (lf 138551351017536) (lf 14966579355) (lf 14966579355)) (lf 106115691421881) (lf 14832771233) (lf 70926620893241)) (node (lf 3837174995301750308872) (lf 8486466157489704943750) (lf 131407143297191) (lf 3162383))) (node (node (node (lf 1433735) (lf 10201735192) (lf 1433735) (lf 1433735)) (lf 101716973625493) (lf 14698602707) (lf 139104127639757)) (node (node (lf 101715094462601) (lf 12080037940) (lf 101715094462601) (lf 101715094462601)) (lf 68723839311917) (lf 122610245001371) (lf 1085497268139327664)) (node (node (lf 12953329817) (lf 15704342612) (lf 12953329817) (lf 12953329817)) (lf 1597507) (lf 7181459523) (lf 8389615723)) (node (lf 11879686315) (lf 128107132035209) (lf 66527500754985) (lf 1106053)))) (node (node (node (node (lf 172037) (lf 15704342533) (lf 172037) (lf 172037)) (lf 16040452267) (lf 1053962173398221003) (lf 136904835899593)) (node (node (lf 14161191059) (lf 15302008932) (lf 14161191059) (lf 14161191059)) (lf 66524816023607) (lf 4353827965996922093590) (lf 132507192090855)) (node (node (lf 120407194820755) (lf 15301640246) (lf 120407194820755) (lf 120407194820755)) (lf 9298023808194401632412) (lf 1826911) (lf 135255098540210)) (node (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (lf 125907571876035) (lf 4280131071041755185188) (lf 16980345020))) (node (node (node (lf 40134926082057) (lf 12080701492) (lf 40134926082057) (lf 40134926082057)) (lf 1466419) (lf 14027448519) (lf 131407411962027)) (node (node (lf 702645114753925252) (lf 102264782405656) (lf 702645114753925252) (lf 702645114753925252)) (lf 136901614280857) (lf 48934106505241) (lf 9372026984762366017742)) (node (node (lf 14832607389) (lf 136351925076026) (lf 14832607389) (lf 14832607389)) (lf 864796144299262110) (lf 140202699612319) (lf 7986798647)) (node (node (lf 95668720124038) (lf 138554572243056) (lf 95668720124038) (lf 95668720124038)) (lf 127007083520195) (lf 4353927054535982596166) (lf 3162371))) (node (node (node (lf 1417373) (lf 15435874311) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 16174948559) (lf 68727060930661)) (node (node (lf 963857191877664902) (lf 12885426216) (lf 963857191877664902) (lf 963857191877664902)) (lf 102816351084699) (lf 1117012018962432152) (lf 132507192074449)) (node (node (lf 8191210140627843104918) (lf 119860189937736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691389089) (lf 122060556402848) (lf 4464643554372395663416)) (node (lf 102815948431523) (lf 3837319128084159971336) (lf 9076843046387410583718) (lf 3326223))) (node (node (node (lf 1695919) (lf 12080783412) (lf 1695919) (lf 1695919)) (lf 828761849185206420) (lf 14698569875) (lf 132507057823917)) (node (node (lf 119309428007061) (lf 12080283700) (lf 119309428007061) (lf 119309428007061)) (lf 106115557187757) (lf 999920078253801626) (lf 958547)) (node (node (lf 11208532131) (lf 2080852) (lf 11208532131) (lf 11208532131)) (lf 15235326147) (lf 15369789635) (lf 8255266875)) (node (lf 11879686309) (lf 8560262138234951729288) (lf 62129454227497) (lf 10201636888))))) (node (node (node (node (node (lf 1335429) (lf 12483338298) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 401425) (lf 12885426193) (lf 401425) (lf 401425)) (lf 4353710855362368126998) (lf 3394597273064513765396) (lf 9298240007368016167116)) (node (node (lf 7969822190145161576596) (lf 128654940913716) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100906021045) (lf 68725718605909) (lf 1007667)) (node (node (lf 12013854883) (lf 131955757547606) (lf 12013854883) (lf 12013854883)) (lf 15235375299) (lf 15772442819) (lf 70926889492541))) (node (node (node (lf 1351813) (lf 16912449541) (lf 1351813) (lf 1351813)) (lf 1450033) (lf 15906480331) (lf 1117020816129425608)) (node (node (lf 7748434236364146507923) (lf 16107044881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953542169) (lf 9076798002144061571270) (lf 132507192058063)) (node (node (lf 1286173) (lf 16912449590) (lf 1286173) (lf 1286173)) (lf 35738356211759) (lf 17114587355) (lf 8389566565)) (node (node (lf 1026915284114751620) (lf 17047519332) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1026930679425286276) (lf 130307766132933) (lf 140204310257855))) (node (node (node (lf 237585) (lf 12885426183) (lf 237585) (lf 237585)) (lf 3959873587) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 47830433718291) (lf 119856968712216) (lf 47830433718291) (lf 47830433718291)) (lf 136352328261784) (lf 66526426767385) (lf 9372022478413690945710)) (node (node (lf 6375596055) (lf 117660629778496) (lf 6375596055) (lf 6375596055)) (lf 1581121) (lf 14967087313) (lf 17114783975)) (node (lf 57728185999399) (lf 127007486173379) (lf 128108608643271) (lf 3350935))) (node (node (node (lf 385041) (lf 16107233392) (lf 385041) (lf 385041)) (lf 4279896855820162596884) (lf 8855378520966094717072) (lf 132507057873125)) (node (node (lf 3246879172297385738248) (lf 15301640232) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 855786745484361882) (lf 122610379350219) (lf 132507057660081)) (node (node (lf 10805829789) (lf 136352864600136) (lf 10805829789) (lf 10805829789)) (lf 106115288670369) (lf 6913040483) (lf 136905775325369)) (node (lf 129205167055019) (lf 119311039013063) (lf 66527500755045) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 1089620) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 129207314784459) (lf 136904835916005)) (node (node (lf 1450129) (lf 688145) (lf 1450129) (lf 1450129)) (lf 1515577) (lf 4280059004650550493204) (lf 9298226494919463764140)) (node (node (lf 87421711769747) (lf 17047126068) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138589) (lf 16980353243) (lf 4501537042519412064306)) (node (node (lf 55528088969251) (lf 125358956118106) (lf 55528088969251) (lf 55528088969251)) (lf 55530236715075) (lf 57731139018789) (lf 4722929499901061333052))) (node (node (node (lf 319495) (lf 1187847) (lf 319495) (lf 319495)) (lf 132503030849709) (lf 14832738501) (lf 131407546245347)) (node (node (lf 46731190542357) (lf 16912449553) (lf 46731190542357) (lf 46731190542357)) (lf 66524279119897) (lf 9076798002144061472918) (lf 140203773485287)) (node (node (lf 12684861595) (lf 12482936890) (lf 12684861595) (lf 12684861595)) (lf 106115691405487) (lf 14967038111) (lf 7852564533)) (node (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 47833655337027) (lf 1062977070778040516) (lf 140204243140798))) (node (node (node (lf 9887797121271134814212) (lf 688135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840787) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 47832447049751) (lf 131951596797976) (lf 47832447049751) (lf 47832447049751)) (lf 105016045559963) (lf 136903762043081) (lf 4722875450107926216784)) (node (node (lf 14966595743) (lf 128655746220096) (lf 14966595743) (lf 14966595743)) (lf 4722659250934311747616) (lf 14966988961) (lf 2039929)) (node (lf 3837174995301750325284) (lf 8486430125394151096454) (lf 135805324288167) (lf 3178765))) (node (node (node (lf 1433745) (lf 2080775) (lf 1433745) (lf 1433745)) (lf 101716973740197) (lf 5704933443) (lf 139104127639781)) (node (node (lf 101715094462613) (lf 16643981352) (lf 101715094462613) (lf 101715094462613)) (lf 68723570860085) (lf 121510733373595) (lf 8892402629997261095088)) (node (node (lf 106113677893785) (lf 14630469716) (lf 106113677893785) (lf 106113677893785)) (lf 869299194305052832) (lf 7181492323) (lf 136905708208312)) (node (lf 1053944579064430763) (lf 128107132035269) (lf 62129454243913) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 15301910628) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 129207314768067) (lf 136904835915977)) (node (node (lf 10134659219) (lf 14630469649) (lf 10134659219) (lf 10134659219)) (lf 66524279136309) (lf 65426780905495) (lf 62129856897103)) (node (node (lf 120407060603027) (lf 688182) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 16980353229) (lf 1859795)) (node (node (lf 55528894308389) (lf 136354072559706) (lf 55528894308389) (lf 55528894308389)) (lf 55531042054213) (lf 3984965149814424109092) (lf 139104127525053))) (node (node (node (lf 1368199) (lf 10201653272) (lf 1368199) (lf 1368199)) (lf 1080961229026328720) (lf 6375989319) (lf 130307900334251)) (node (node (lf 99516071190675) (lf 10200875032) (lf 99516071190675) (lf 99516071190675)) (lf 66524279021593) (lf 66526426882133) (lf 140203773485231)) (node (node (lf 14832378013) (lf 126456320278586) (lf 14832378013) (lf 14832378013)) (lf 140200686117023) (lf 140202699612375) (lf 8121147479)) (node (node (lf 56628540137507) (lf 138554169589866) (lf 56628540137507) (lf 56628540137507)) (lf 56630687948871) (lf 1062977070777794724) (lf 70926889590849))) (node (node (node (lf 1286277) (lf 14630838362) (lf 1286277) (lf 1286277)) (lf 12550824099) (lf 14027448525) (lf 68726792478821)) (node (node (lf 118208171532435) (lf 12080021544) (lf 118208171532435) (lf 118208171532435)) (lf 105015911276715) (lf 14564270233) (lf 132507192107241)) (node (node (lf 12819095703) (lf 17047224384) (lf 12819095703) (lf 12819095703)) (lf 106115691421873) (lf 14564335777) (lf 4722911483303528562776)) (node (lf 96218878664867) (lf 1646665) (lf 9076870068535266394310) (lf 3211535))) (node (node (node (lf 1695879) (lf 327697) (lf 1695879) (lf 1695879)) (lf 103915996881045) (lf 14430134467) (lf 139104127639725)) (node (node (lf 101715631349909) (lf 102266661453876) (lf 101715631349909) (lf 101715631349909)) (lf 68723839311901) (lf 120410684874907) (lf 974965)) (node (node (lf 7084274890716363292816) (lf 16107044948) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 13356277955) (lf 7181459491) (lf 8389615707)) (node (lf 11611234469) (lf 8560262142083443769540) (lf 57731273269289) (lf 1187845)))) (node (node (node (node (lf 303109) (lf 15704563818) (lf 303109) (lf 303109)) (lf 12819226791) (lf 5436448837) (lf 136905372803273)) (node (node (lf 10403111059) (lf 15435874321) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 119311441748167) (lf 140203907735787)) (node (node (lf 120409073901723) (lf 15435874358) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 52232909938767) (lf 8389599349)) (node (node (lf 125905692565667) (lf 128658162139236) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311491) (lf 130307766132963) (lf 139104060407996))) (node (node (node (lf 79790579942186610048679940) (lf 442375) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3691421747) (lf 14966989007) (lf 131407411765419)) (node (node (lf 810731505810817156) (lf 105563317338136) (lf 810731505810817156) (lf 810731505810817156)) (lf 136902151184537) (lf 66526426882073) (lf 9372026984762366017710)) (node (node (lf 8117414157133615939732) (lf 138550948364346) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019871287689390) (lf 140202699579599) (lf 7986667575)) (node (node (lf 126455045701766) (lf 17047617648) (lf 126455045701766) (lf 126455045701766)) (lf 118211393167559) (lf 4353927054535982596134) (lf 3187075))) (node (node (node (lf 1679517) (lf 15436144742) (lf 1679517) (lf 1679517)) (lf 33538661834789) (lf 14027432137) (lf 68727060930637)) (node (node (lf 963857191810515078) (lf 13422362664) (lf 963857191810515078) (lf 963857191810515078)) (lf 855787295844221098) (lf 1794139) (lf 132507192074417)) (node (node (lf 1318945) (lf 125357748158536) (lf 1318945) (lf 1318945)) (lf 106115691323553) (lf 122060556337312) (lf 4722911483302723125304)) (node (lf 129204227498147) (lf 3837319128084159954952) (lf 9076870068535266164902) (lf 3244321))) (node (node (node (lf 927837191354318982) (lf 442385) (lf 927837191354318982) (lf 927837191354318982)) (lf 846776247694688404) (lf 981902380672499858) (lf 139104396091597)) (node (node (lf 101715631349897) (lf 117659824472116) (lf 101715631349897) (lf 101715631349897)) (lf 106115557187741) (lf 990912328639266970) (lf 958515)) (node (node (lf 11476967587) (lf 119861129461846) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 15369789603) (lf 8255135803)) (node (lf 12685025453) (lf 8560262142083443769480) (lf 66527500738633) (lf 1089576))))) (node (node (node (node (node (lf 1597573) (lf 12885991488) (lf 1597573) (lf 1597573)) (lf 8707709976289488486564) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 663569) (lf 12886089792) (lf 663569) (lf 663569)) (lf 4353683833214512447510) (lf 4280059004650550607892) (lf 9298240007368016167084)) (node (node (lf 7969822186296669536392) (lf 131953475846196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021037) (lf 68725718556749) (lf 811091)) (node (node (lf 8338730055520019054755) (lf 136353804124246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8338874188302428700867) (lf 15772442787) (lf 70926889361469))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (lf 62126769446957) (lf 14027432133) (lf 1117024664621465800)) (node (node (lf 1220629) (lf 16107315312) (lf 1220629) (lf 1220629)) (lf 66524816023605) (lf 8191327264458147414166) (lf 132507192058031)) (node (node (lf 6241361941) (lf 2080822) (lf 6241361941) (lf 6241361941)) (lf 35738356211743) (lf 14967070879) (lf 8389566549)) (node (node (lf 1026919682161262724) (lf 128658296356966) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1026932878448541828) (lf 130307766132901) (lf 140203773386943))) (node (node (node (lf 368657) (lf 12886007872) (lf 368657) (lf 368657)) (lf 3691405347) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 47830836387863) (lf 125354526933016) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 14564384969) (lf 1974385)) (node (node (lf 10805829787) (lf 119859653066816) (lf 10805829787) (lf 10805829787)) (lf 70922862583869) (lf 14967087265) (lf 17114783959)) (node (lf 57727112241161) (lf 127008023044291) (lf 135805726957799) (lf 3178761))) (node (node (node (lf 647185) (lf 16643981319) (lf 647185) (lf 647185)) (lf 4279914870218672078868) (lf 1728595) (lf 139104396091627)) (node (node (lf 3246879176145877778440) (lf 15435874344) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1548349) (lf 122610379350171) (lf 132506789224625)) (node (node (lf 106113677910169) (lf 138551887888456) (lf 106113677910169) (lf 106113677910169)) (lf 7121298999747529801888) (lf 7181475939) (lf 136904835801273)) (node (lf 129205167022243) (lf 128107132035271) (lf 57731273498697) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 14362386518) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 120410416439491) (lf 128108608659657)) (node (node (lf 1712273) (lf 1187924) (lf 1712273) (lf 1712273)) (lf 35737953558581) (lf 1761367) (lf 9298240007367613317292)) (node (node (lf 102815008792731) (lf 12482723894) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 14832853149) (lf 2023651)) (node (node (lf 55528894275619) (lf 126458467762266) (lf 55528894275619) (lf 55528894275619)) (lf 55531042021443) (lf 59930162274341) (lf 4722929499901061201980))) (node (node (node (lf 581639) (lf 1105937) (lf 581639) (lf 581639)) (lf 132504104607919) (lf 15906480325) (lf 131407546245323)) (node (node (lf 46732801155093) (lf 16912621692) (lf 46732801155093) (lf 46732801155093)) (lf 35737953443865) (lf 9076798001593970114710) (lf 131407411994831)) (node (node (lf 14832345243) (lf 117660227125306) (lf 14832345243) (lf 14832345243)) (lf 106115691405471) (lf 17114587343) (lf 7852433461)) (node (node (lf 56627600613411) (lf 17047535718) (lf 56627600613411) (lf 56627600613411)) (lf 47834058006599) (lf 1062977070778040484) (lf 140203706269886))) (node (node (node (lf 1286289) (lf 1106004) (lf 1286289) (lf 1286289)) (lf 12550840499) (lf 1712209) (lf 68727060930667)) (node (node (lf 87421443301523) (lf 136349643374616) (lf 87421443301523) (lf 87421443301523)) (lf 103916399648939) (lf 119311441666201) (lf 4722875450107926216752)) (node (node (lf 10671579287) (lf 131954281152576) (lf 10671579287) (lf 10671579287)) (lf 4722659250934043246624) (lf 14832836817) (lf 70926621122617)) (node (lf 3837138962656239321096) (lf 8486466154191170060422) (lf 128108608413863) (lf 3195149))) (node (node (node (lf 1695889) (lf 2080903) (lf 1695889) (lf 1695889)) (lf 103915996995733) (lf 6107619411) (lf 130307900350669)) (node (node (lf 101715631349911) (lf 16912449576) (lf 101715631349911) (lf 101715631349911)) (lf 68723570860077) (lf 122610245066955) (lf 1085498367919390896)) (node (node (lf 10805813401) (lf 15301640276) (lf 10805813401) (lf 10805813401)) (lf 869299194036617376) (lf 6913024067) (lf 1121531562716496056)) (node (lf 1053944578930204834) (lf 128107668906181) (lf 62129454243881) (lf 1105925)))) (node (node (node (node (lf 1089541) (lf 15435874309) (lf 1089541) (lf 1089541)) (lf 11745452199) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 10403094675) (lf 14630920282) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 4353854988144777773126) (lf 62129856897071)) (node (node (lf 120409073885339) (lf 14362001462) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 16980353181) (lf 1859763)) (node (node (lf 55528894341157) (lf 138553095848026) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 4280113054993776934948) (lf 16980476124))) (node (node (node (lf 1630343) (lf 327687) (lf 1630343) (lf 1630343)) (lf 1080969475564880016) (lf 7449862223) (lf 130307900137643)) (node (node (lf 99516339626131) (lf 98966247473176) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703129) (lf 48934106603545) (lf 140203773452495)) (node (node (lf 12684861589) (lf 128655343566906) (lf 12684861589) (lf 12684861589)) (lf 140200551866543) (lf 122610245099679) (lf 8121147447)) (node (node (lf 56628540203047) (lf 17047568490) (lf 56628540203047) (lf 56628540203047)) (lf 113812943986883) (lf 1892455) (lf 70926889525313))) (node (node (node (lf 1417349) (lf 15301640199) (lf 1417349) (lf 1417349)) (lf 12550824083) (lf 132505178595533) (lf 68726792478797)) (node (node (lf 711652314142883974) (lf 442408) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015911276699) (lf 16711884953) (lf 132507192107217)) (node (node (lf 14966579351) (lf 13422461000) (lf 14966579351) (lf 14966579351)) (lf 106115691421857) (lf 122060556402896) (lf 4722911483303528562744)) (node (lf 102816082665643) (lf 3837319128084159971396) (lf 9076870068535266394278) (lf 3244303))) (node (node (node (lf 1433759) (lf 1187880) (lf 1433759) (lf 1433759)) (lf 846777897163571364) (lf 14430134419) (lf 139104396091621)) (node (node (lf 119307817394325) (lf 105565196386356) (lf 119307817394325) (lf 119307817394325)) (lf 68723570810909) (lf 999920078253867210) (lf 1007733)) (node (node (lf 2617548835) (lf 16643981396) (lf 2617548835) (lf 2617548835)) (lf 13624713411) (lf 15504023779) (lf 8389615675)) (node (lf 12684992683) (lf 7969930299079227113608) (lf 66528037642341) (lf 1089553)))) (node (node (node (node (lf 565253) (lf 16107217008) (lf 565253) (lf 565253)) (lf 16040452263) (lf 14027432139) (lf 9150666052579048063176)) (node (node (lf 12013723795) (lf 15436226662) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 122610110881991) (lf 132507192090831)) (node (node (lf 120409073868947) (lf 15704342582) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808193998979228) (lf 52232909938719) (lf 8121131109)) (node (node (lf 125906229436579) (lf 131956697071716) (lf 125906229436579) (lf 125906229436579)) (lf 125907840344261) (lf 128108474425541) (lf 139104060407996))) (node (node (node (lf 79791760533807327459983364) (lf 1105974) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959857203) (lf 16040730831) (lf 129207851638955)) (node (node (lf 810733704834072708) (lf 109961363914776) (lf 810733704834072708) (lf 810733704834072708)) (lf 105565532881048) (lf 66526426865737) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 17047175226) (lf 1302559) (lf 1302559)) (lf 1144019871287689374) (lf 140202699579551) (lf 17114800375)) (node (node (lf 126455515504774) (lf 138555109113976) (lf 126455515504774) (lf 126455515504774)) (lf 127007486189767) (lf 4353900032388126785574) (lf 3195139))) (node (node (node (lf 1679533) (lf 15704342535) (lf 1679533) (lf 1679533)) (lf 2213861519564692815892) (lf 132505178579145) (lf 68727060930605)) (node (node (lf 1253401) (lf 688168) (lf 1253401) (lf 1253401)) (lf 855787295844221082) (lf 4501428942933745877066) (lf 132507191877809)) (node (node (lf 10625473221738958618640) (lf 126457259802696) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557171377) (lf 122060287901856) (lf 4722911482203211497528)) (node (lf 129205167038635) (lf 114912455614661) (lf 9076870067985174806694) (lf 3277089))) (node (node (node (lf 1187857) (lf 1187894) (lf 1187857) (lf 1187857)) (lf 846777897163456660) (lf 51133264076869) (lf 139104396091565)) (node (node (lf 119309428072601) (lf 119858847760436) (lf 119309428072601) (lf 119309428072601)) (lf 139101174472891) (lf 999919527894007962) (lf 1007735)) (node (node (lf 12013838499) (lf 125358687682646) (lf 12013838499) (lf 12013838499)) (lf 14161600707) (lf 15772475619) (lf 2072701)) (node (lf 15906250925) (lf 8560262142083443753096) (lf 66527500738601) (lf 12080685108))))))
set_option maxRecDepth 524288 in
private def p2477971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29e6047808d0c9619345b7482d94f2229a3fac88f08d212c404780890ece0fe443f83ab0e7a126a03fc82d0fea01fc05480ad140d2e7e39c88b3113e2e763088a7897371dec4f04b99899a2e5e4458395111d1fb638f85670c9a17dc2c847bf8fda1efa3e7c7cf00d12e561d5849a972703241434b91847a0a125c7c29510fd2ab60578aac971b0ba41a64b8b8e661d6a5c4c2a7047e0ba44fb4a79811e023453c4b878d461bba3e6c7cd00992e160ca8a6696d71dec5b588b29707159c047808d0c96193445386f30d4617842dd889e97031bb44534b7f85ce1e3a5bec2ed0f1d2dee2348b79815e121a5bbc2b30eb1283619082dc8f7b1ef45064b758762125a5b9c75b16e30a8443f4b6f8de6229a5b6c5f7114d2dae198888296d30bc43da878e96cf02bc1314b658caa2d7a5b1c64f0f152d861fc888a96bf0e542c84aa988e62aa25aec6550b212d6e1bb8421074d2b462308ad096b3027c06b4a9186262a425abc42b084e16b25aac1b90bb52d4e239851896a31a9c0dc85d6969f2d3c28a86810f2d2d3e55287970f32145c5484b4d9486105a5a5c7a90f5a0cd45284b0d87922c325a4c43100c2145c3464b47885a0e825a2c74900260f1c2ea85db0d4e06ea5a1c4c912fd2d0626984c912b12cfe21683a6964f2c9c59f88dd0bf6257259fc6070bf2239259ec6a70de12cee045808f112613242af4b1b963620e447588dd00fa17b435b88e696372cec30385f510ca2c6c4d44b3b9096258c03e85ef0d6e257a59cc033006e12bc4294b3780a2014c047868d0de52cd64b4860113492c9e593899e965b2ca4340868316592cce40c8815166315dc2d84b2f965219fc33e8b2d942a0184595c3130f352ca63cb879906222852593c9630c0223aa592cb2312be18044734b238bce17a446e4a158a262852590c4d50abd2c7e1878278963b0efc2ea4b1b8d6e01f258cc2b10eb92c5e1588756962b184c2eb4ad389722b4a589c73514f92c463798b0f842a1ba2586c6a50ba92c2e391875696131cdc3ab4b078e6a1d5a582c6090eb92c0e40d865510252c06100806095ff17fc3ab4afd8c0a1d5a57dc2bb0ed92be615d876a95ef13443b74af58d3a293a22ac45508652bce33f8af1862a1e62577c7350ada17ac576c3b10b752bae2bc871a95d30ab45594ae7849e0be413b47db8e6e1d623e2c0690f8a1f6a536c72914d92b9638b864295c7047c27f4abf88e62afa570c37507992b7e182879c95bb047c1724adb8cf2018256cc5f30ead2b5e187879a95ab14ac3d64ad38e6a1d52568c6790de52af633e8abc959f15942dd4acd8762166e2b285be8b2b165437c859a959708a40e94ac98a7a2b1e35b87a8958b0f042ea4a938f562a4c3d64ac3843a01f2560c2b90ed92afe29084a8957b19fc0304abb8c3a1da255cc24505052ade39b87b51569123639b8ab4890b121437d848c956b1c743ac4ab38e461d62558c7350eb12abe354845b0ddd2ab6234848895570bac3c74aa98a662a9e20984fe954b1a0c0304aa38d461eaa550c74315012a7e3a184c90a56157c25484ad08ea10ec3b483e707992a7619889f8953714ac2544a998a6e12ba54bc41509fd2a5635187a8952714fc355807c95230c440304a8f8e3e1d6a546c71f0b2d2a2e29a84ae84d31cbc132425f84be1bf41344a898c1a1da2543c66d0f3110de1da8497086e16ea542c3ab092d2a0e15c876a950313243b44a7f8a5a157a53ec7210eb529ee39c846f0a3a0ed424b4a798d461bc253bc4c70a56157a53ac30f06e129ce308876894e30c3c3cc4a6f8e461d6a536c23f05da0982535c23d05220992534c42d00c1299e39583950b2d29962b2859294c71cfc530c4d70ed9297e3bc8a5d88d61c32521c4231485296e2d885af085e19ec0304a598b6216bc21783a094a311245284a5783ce192252ac7210ea9294e3a0871a94a3088403e4a4f8e7e1ea2526c42503f20182525c1e105c9292621284fc948f178c38186ff148b06cc2de4a43884a1e5a520c71905a213e251fc339066e01f251ec57d0e3528ee35487a8947319342c84a37836a06dc4f4c9e9000128d614d87569467029c2434a318e8e0ce429f87b0945f0b7c0ac84f8945b047c27c4a2b865e0b7a514c3950bf21642513c0c9050928960d982829447032424c4a2185be1c4c3d54a1f8e8a28762bf871a94370e5425984829433068c2d94a058002065c5024a1788f611e400a4a158a220182509c30913f928463218649040a109403047d5843a061a3e7c7d50f8301343e087ce941f1a4c2de4a0d8f760002505c585082a191a504c0ab0162281e0008a05809a1eec3f587cc940717dc2c94a018536276a4ffc4b10ea927f633a867300c127ee209853909ed27e612782f905bd27de391826093eb17ac3aa49f38cb627c6178878c93df0f0425249ed8e7216ea4f5c40f070d27a603487bf0fda1f524f3c7d500d1279614d89e38f6a1d5a4f0c2450e19277e1bd83770c811d7e39b87550eb217ac14d894e8ebb1d7c37a875c93bb17ac399875693b71c7c2fb875693b31c843ac49d7920617ac48349d5854e24424e9c9cd1222274615888d6939f25c42f58974939b0a7c14d88da9397272448882a711e5272614a829b11ed271e4e389a11356178c4dc49c7938e266c2f5899e938f17942fb89a8938b1d5438f872112dd) (q (ReplayFast.packedGroup 6 0x17843ad4c798c1616b2606cb8f181a21ea63bc04f00a631e463b851917de229c302887698f32e3c43d8c79181b303443f4c79809e014c28c4c7798e61cd463ac4b10eb531ce390888e98e32dd444f4c6f861e31b633b879897df023c04685e117dd31ae38f859298d30c84142482d8bc217c4301882d113d319e008811f166d319617887290f25318e38e8b638ee62d8a630c28d06ce274a62fc9d30ead317638c841514160b6c27f4c5b8e8e12a262cc5011555315e32d889a98ab11bc5114c538eea1e3a628c65b0f252df63bb8b7c956f0a6c55b4aab8eee2aaa627c2ed0f213136351869d113e15b44514c4b83660a1a624c65b0f15311e3618640988b093c16f4c4385e21ca43c74c418d2630fe2b685ba987b0c841414c3b85ce30e611e8260986f06cc0e64c358bca1d5a602cc050e3530ce396819514c930c60ca872d04c1027e04f852b116530be0ca85968c7718ec1724c2d89a22bea615c08f011a18443784c29815e0992613c3950909309611e870c984713042414c218e56307e0ca8260983b08a41a54c1b872a165260cc1950b29305e2b2870c982b17cc43b4c138e42303a608c57f0c81303e261875a981b0234045828d053629d44434c0b814e122a5bbc72109862dda5ffcbff110d2dd639c8b74981311a45ee4c0780a21fe40bf81a2980b003c0088588970717845c14c038712120a600c73908d22dd25f3c08f011201bc41880530ff20f4c1d383f888a317a443b409f911e224c2a1809f08a22f9c45588870e4212d46008bff95621ed44598bff115d30060458089051a0acc084887297ff1cd4047808d0eb62ac42f087b9114e2fbe37886f30d4619dc44f85e511352f9e447889308a222ac25a87350e42027c2808053009e2f9c43988b30a4a2dc428c875b17fa1784047808d01160c3c1b687a710ee1bc45f74bf9976a226a5f3c4b50e42022c0448be688a3223c044809f011611440848bf910e52ff65bd887a97f3224c5fac4b708d2146c511887e88a3027c449888f0a3614040458089051a114443d8bf510e6040c053887f10ee08f45fc87690e7e22ca5fcc88f0e5e224c5fc889b17f706541324bf98c36222c5fbc4b317852fd62288bed10f5288e39e8a2288a311a422882bb10fe21cc06484b709312fc60d98be98452074204fc0c3111e224c234851b17d2223c280851b17e221ec3978893013e21cc5f9c4b716f5027e43d80c31126022c044806b106221fc06e873d047a003c04a809d013e042c14682bd10ee221c0368051050e0a140d983210646227c45988830e821eac17286ad03d52fc6045808900d620c45f98bf11156036c15d810a97e3030c5f8889297e701ac418809501b92fc625a84690e6a12625f3cbe702052fbe30288a697db12dc5f24beb80d6013c051812297d322ac39a84b509312f9e0538bc297cb1cbc5bd4be3860a0cea5f0c08f011a1a7433386ee97bf08a43674bdd872a120a5e3c8a3170601fc2b38bc697b70b9c1304bd98a0215725ebc6550b252f56292855c970701fc45185670b261934453861d1706222a5e9c46909052f4634885ba979f11ec0904bcd8ace2f263268592970701fc45185671706164c451808f011a01bc036864b14f2184436286ee97072f245cf807f1146023c046873f0ed6184444f83b114ca192c377869117052f2e34887a8979301fc45185670ece2f1e53c8592978b0fe41c48488978711a42434bbd8bee1d725ddc4690e192d8604780890bc218045b04bab8a1a1e6a5d1c5410ab92e5e235848694071c7c5014b37883213fa545c74715151fd62c4871a80ff06245d588ab00fe2ef444387f510ee065443d8b37049e09ec13b80a7060a1324457889317462e5c4394ba38e4a12c426c888f1776222a59bc877032a21ec44384b111062cdc05384c911262e8c43984d9111e222c3958bbb88d20e542444ba3910e21dc4418b37014e13244498b97855e2f145b7c0c910fd2cde0c4808b011209ec11d887f052e0c8c14280c3020221cc5b78bba8feb2ef4443807f175622ac1468ba310f60aec43f88730fea220c1918245050a03245dd47f5975622ac5d1887b057621cc43f88770ece0a340c4824f1786224c0648bc5014e09f459b83890fea2e5a5e2c4b101ca00ec1c64b37914629e42b3858b011a0c144578b370e4a229c2fd859097872eac26488aa977b2eac4558bc305722ef25e1c189175622ac03f8877032a21ec5738883011a022c1b78321178621fc1228283053a135c4394bc38642070426484d710fe224c4398bc181922efe1228284977306cc43f449589a6188a03fcbab115606244518bb900fe221c24a8bbd90f62e8e0ca8876892b1bd42b382b908a2224c2688b9917460c3c5ae88ae88a31cf443f407f97722eac4558bbd114e21dc03f838d89a6222a03fc193031a12c426484d71126223c439839500760f641ee838d092a114403f82af01c92ef65d588ab173e2eee264889297732eac4558bb7114e2e7c44984cd1116180443b4bb78bf621da5dac71f0e6617943aa4bab89622eaa5d9c5e10bee20b25d8c52b0f512eae43b8bab175f1cdc43f4bad856a1d725d5c71f0bfe1d6c14f887e87270e4c2c8438d871a0eb41ec4b6f84762dbc43f4ba986460a125d3c6550f192e960d985be9747013c3fc827704fe094c05d4ba18c221daa5b7c323144d) (ReplayFast.packedGroup 6 0x30d2688c27b04ee04dc05d4d0d8e762ce62b6870c952724dc175894c94b3296453ac0270b6128fe2b28b5e8b3316646868a3f16722a4c03880730fe620ec6888be30f361e64333867f157a04e433b884f0fe6002c42c81a50e5609f411d8a7497c70c3c5f14d119a1a2a4c42e883f0e8620e40d98d01109617d439d87ab0d221a744308d0f8ada16f2684c245153f0c8c1414a938e8634242cc8a93153e1aac67c4a9f8b321d0c6848d0d153e01f2682c72b090533fe1228cf78e762892677c39500760f62650c46b17f92de639d85ba96731d0c6848599091e14d423987ad0f522bd459c86ab00fa05440aa84f909fe12bc2888cfe947f34343a18d091a021664247825b16f214d423987ad0f522ce451f86ab00fa05546504b799a1a1d0c6858cef16f2216430b8a8096f31d0c6848599152634346858cef0e8634246808599147e341467b84b109a21e6c3cc85010cee2634679896f118e11ac5bc4d0d8e8634242cc86a3194629cc30887ab0a7e127c2ee8ac3806a2b0a685c69d19f133be3a18d090b32342c6778cf18d560cdc3d54cef8e5a33c453a8cee9a1713246824d098a7a28ea683c73b0e1929d6671885d10aa21844278a75107d34166808cf70f321d0c3b486d519f134063a184cd157533fe1be841899ef33fc3ca87430b3233e435486ab19e21a8c1738d0100ae08041888d05001a33dc42c8b471a0534163a1807d0a7e1eb454fc14b02aa2a7a67bccf7108d340667f813b19f2096c18c852b1a01340e30b85b49a031d0c2cc86a90d5633c417387ad06a60cd43b5807d0c2e20fc41c884f10b20a446104cff8e8633e43cb86d5150133f623984f899e308fc11e8cf099f707f418c4cf98a5631da67bc839054630844274cf5847e08f44874cf38e5e1cb44b74a758e76297a2ccc743091e02340478b3b175e2f843cb889b0c9633cc2cc87ab18561bc444f85e110ee29d4619887a94eb01b40358a750675166632588a30ace1d0c36a8769173201fc447872b0b3133ce2478b3b0f361e5c3258baf11362f8445185670e860c1443d872d19e61b543b48b9900fe1662679cbaf1136023c0468c2b0de2227c2f08c3310ed33c6487883f19df01f451f853f0f5933b6434807c99d71cfc3a38986994332842574ce98022004c64f4ce788de1c32672c4f909f60e0c20c4ce38aca159c4d34b9b8e7a2e6a670c1950b25337e3bd8cde8fa71fac3e94cdf847e1c3266ec37708312ece65288af142e22ac04f889f11661d145d987b30f521a8c4534bb39766285c4558b3b0e6a223c66dc4b514a92ece44f88b31136285c5d988aa99b31c7c3aa4cd7847e098266ac0c30935334e39c849699a306cc2e04ccf9802222a666c6171505332e11e8a2699931cfc3b44cbf8ee632fa5b7c3890b21285e59d8a17113e1ce404f808f0116223c234855f0962135c269887311160ec45b7849a942f027c50b8cc9116531263938c4899931d04663c6ad0f5133162348bfc942f228c50b85e10c1a184430a889b114e222c2b3864d111e330e3958b5e942f285c5f5c7410ed12e0e393878a942f2dec2868b83142e15dc44d8b3b115e1c942698cc51116331c4534b839676330c4474a17967632944578a170c1a226c3928b82942f32944578741013e0144029876b198a1a2c66487a9142e1c9c4474a1796f61d0402887f91062014c2698beb113616b42d783a1142e004c0d14beb89a62fac4454cc980a60144652868b114e22bc3a0806d00de1b042ea8b3b091e20c403784d3111e222c1e5872706ea16b444d8cc78bf22f1a662c08f011a1bc435188b2942f09b40cf8a170e35330e306889b0e562e0a660c33b0f6132fe32a878a96e718fc27f4b3b96e622ac04f8b3a997b15942f48c2e96e7224c5b988b2891b0a6c2464c93976a227a5b9cb7b0a1a22bc38e8c93114e027c047808b0abe31dc25884c709961a8c4458873113e1ccc2f88b729977004404e8b3699272dec2868c92997318fc1714cb78c7e0b9265ac0a1024132ce34985ba99630ba46104c93992612c445784c71116180c3d9888f0e4221fc39b8754995f1d2400883c701ae12ba656c6ad18ed32ae2b28ca98cb62d7a653c4bf111d32962868b7a99471a8c3a287a899430f3400880130702327e12c871a94e71d045394c9d88de305a64dc22906a1326630685d6992f13143ae4c958b421c6a5bdcb7b1927027c648c08f0116157a647c06d00de15e42bb86be991b180c25f8a5499171d1c2524c8784a61c6a5d7c677011e023430b86f296f7027c5bd8893167622ac25884c71116132c4398c7316e222cc4168baf0eb531de3a387a896f712c444b850108de31dc45584d3111e222c5bd889b17fb1cac5ee4beb8d461ab445388a300fe17e45e64b7b98ee22ac029804f0a32135c439888f013e2dec37a86fd0e5e21ec53a888711661cfc3d6832110fe032414c828496f722cc63b88ab09ae21cc029804f0a32223c258850116f62ff453ac08d01160ae453a4b7b80a6013c63b88ab0a32027c39f87a909ae21cc447848f096201b4028806f0a02321c4418b7b10f6093c18287990cee19b435f857714a62fac17181eb1913003c009847c990f027c39f87ad00da01ac163833a990b08fc1314c838c321bca640c5670b251f5e3eb806897832f044414c7f8762126a63ec6030ea931de63b88b298f7))) (q (q (ReplayFast.packedGroup 6 0x382e29e853f0019382621e844707f9381e6f383810955381619182eb0695380e0f38ada9c03380446b82b511713806150829f116937fe48f8655123537f60a981229bf726946fcc5ff11e137de10d821f030d37d60dc85de9be7079c6b886429be335c43204def80f6110c3248a5f03d137b630985d49bd71ddc3b989369bd3347c3aa4de7806e00cc2554de58976288a6f1c44707a537863ba87731321377e03c844701ae12aa6eccdd91bbb26dc32a89a49bb7054c0904dd9936e37544d24b5d99c62d726ebc8350fde37562b385909b8337044d88655133d29d60128a74974b269447889af124e159439d8ba49ba70094011827a9ba3161c6e7c2510e3537363bb893e9b97055c06e4dc98b0217526e3c5fb0c0a26826e2c27904fe09440d24041811201026e1cdc311ae0a6445a4dc3855e0a5c45c4dc18c9e196c4ce4dbf904622ac0304dbd8006001412c4dbb918a032448c4db98eea1ddc4984db783e6190a6dac05d024136ce012802304fd36c601b80350bbd36be3208a5f0d1d36b62d989f382fa27ca583c605160d36ae0ca8a6c995f09ec13c8201034932ae30a876e98c708fc1518c1e974f0c8c14b834a968b10541c34a5f8c8207e43244a3f8e7621ba4f9c1f5034521be1228323052e2892435c72b14bd21a63d98c6290cb1cac51f48618b022d1242ec7271955216623a8cae90ab12cc60048538f6e27ca427c773174d005640f80149097203c4294847901a213a421c807108d20fe401883e904f209c42c483b9046215241cc82b109520d640e88429063202c41d482f8ffe20e2408c7fb10691fce40c88308fdf205441747e98ffa1fba3f3c8050fd11f8e40887e680fb1fe403e47d98ff21f8a3e8c7f70fb100c601080308353005c3e84043804a06a2020c021008500f601080408033020400c4029810200f200cc029003100f6014803c80fb1fcc03e400d801a01f2005c00b00f90026004807c802b219400a485390a60052427c84f0029211e4238014907f20fc00a485990d6005242ac8690029212e43780149087218400a483b9096005241cc83b002920d641a80149063217400a482f90b200523f7c83900291fa642180148fcf215400a47e3906200523ecc82f002901ce039801480e301c400a4037806e005201ac035002900c601880148fa31fbc00a407580ea0052019c033002901a63f3806880031fa400047cb8fd21f8a3e1c7e90f9501a63ec8068809b1f4402640018f86000252bc58714ad297e2b38a5e947f179c51f4b45801a2d1221bc739086d28de0168a36980b02846024cbb88f632ea655c5ed195535de3d989da98270ab46094caf801a32ba633c47b18cd2d2e01b8b4a93e71c944f947bb803a1eea68dc5791aed30ce39e8d1a96d31ca45b44ba78e4a2e9a577c69315dd2a8e3a28aa296fb1ca45be4b558bd230ca5a8c58316a106662c18b5482c3020c0b0415f8106057a01fc01d0331006600c803e807b006401e4453810e114a0d4c1f5035136a615c8ae695c300dc5704b47804e2d1a59fc027167d2d660198b5887a700dc1e943cb806e0f2a1e7c037079d0f4601b83d0879b00dc1e643a5804e0e92021c031008511960478464817b008c05e40bb804602ea05fc023017d08d60468234846702341194237811a08da11cc08d047105d60458174808300c40204a51806e294206bc03301ad036e01980da81b300cc06c41bf806a06fa0ddc0350375037601980dc8743009c1d040c1804603020d5c025035506f601a81bc874f009c1d343a3804e0e8a1d4c0270751069601281a4834f00940d341a3804a068a6a6c0231a9933762108cdc96b7009c5ad47eb85120a140d6870b172a17723ddc5650ade15c400081990f761fac3f04da78af219bc2d74da580be0c7a6d1c41309ed36862fb87549b3f104c3234d9d8aba155c0b984da9b3705c41b84d998cce1e626cbc4130c813656225843d0de1364e375843f0de5364639189dc9b1f07fc1b84d8d882615fc35786409b17104c2264d8986ea176a6c3c4c70949361631885ae961b1d245864ac58e922b126c1c7490e353606094836a9aff1d143d54d7d8e7e1eaa6bdc1d7044535e61cf85b49aef19bc32084210b5935d60a982de9ae711bc4b54d718cd219ac0304d6f83be0b723e9c7d300d135b60fc81ea987f0ec461f4d6b88de125a6b4c71905bd359e3b98d658c9e1e326b1c5550de53586375842b0de1357e39f876a9a8f08f439e80c91a8d35763a18d5b89921db26acc4d10ed9355e0b8836c8f7f1efc0004ae595ca0b726aac1e505b9354e17f87989aa30a543ad4d4f8c9a25ca6a6c097025602fa0d4c17d0351352e0c2818305b935260f582dc9a8f0a4c1434d45831209826a1c2e70f19350639d81b50ae216f269fc1e705b9129e38884a69a7b10ac1fb4d3b831227da69cc39b0b5934de32789729a6b0ee42524ad58e8e2b52699c29513b534c629a87b09a5f11cc38d4d2d82d604740ad4d2b88de25b2694c4630de1349e1cf85ac95b70b9416e812d14211a1e33d8ada8d0b1a1402f8686980b028c6024d258bf62f7a691c9270e7a262a690c90f0e7a24ba68fc7350e6e245a68ec05d00b61a2219fc4f7040a04b45218060867b0cfc03b833c9a37032425d849a9a33086c0f54d178dfe1d6268ac5150a2e0182689c05d00be0c6261ac7330e3e) (ReplayFast.packedGroup 6 0x202c1d88b789e570cc43d64f298bce3c9e2b289ed876227b25e8cbd10f513c9632d8014983f307c3f44f23800e00140018c210fd13c8602b8055049e0aec18d8db29e3f0e5c1c78a069e3b192c32d85b310293c5e0038005000636f41358a631e2e204278dc15106753c660028003061e0bfc12c4f179b7a2014401823b000e00140018db3061e201c19182991e2e3c44295884a9e2f200c6de8db3061e201c40283230e261dac3b6823b0e32001c0028003149e1eb4110833b00f2055478a884b099a12bc2e483cc9e2b0a647884f13901e3c4639e8a269e1f05d42a5814b0f593c3638e82b515613bf634989ec9ddb19c433780609d3f06cc2b78287019600026d3c05d00b61a324f8c72913e1351639c849a86e71ce41b94c4b8c3a0ffa4f4c3b118650ed61d983b513d129a618a831700c1283e3cc8797062a0c5c53440398e8226bc493874313161d8c398870f116620ac5078389007223c40d9897b0e5e3bf44d28c4b12d20e7c6a28b010cee26f42f78eec96031e643cb85af02762c026a2c66d150e1e5c2d782011a29312e1ea83b10bea16fc2e0856d0d2226dc68d866d1d3d0dce1d8818b8bea16fa01cc927047a1d044d7874313161cc41468c4b0e1e3c344d287630072192c2d7818913861ca4493823d051a0af461d895480733c344d289c3124e08f43a089af0e86262c3b187650e621c4c387828d116622c4436882b105235144de8f0f057a23c44aa81b30bde0bc43db8229050e0a0c7768a3f039a1b3c0e883510186032c0668321064a24fc0c4818b0d221a5401c815d15b616bc6d38e0313ce040c0fc87bf00c20dcc05988389e1f270c3948a0f07121d0c4c588d31d5225ea6a2c927047a1d044d7874313161cc41468d4512aa0af4625c8d311e203246254d458e86262c78689a512f611a44e18729124e08f43a089af0ec61cc4387828d05e235142d78665136e1dcc59c4ea988d212dc7544f0d93861ca450783890e823bf2785c46307f93c1e1ba83d29e07118c2b04efd935e32f44784a0f924e08f43b1870f051a283c4e18efd0e520af447889551e0630ee1788260941f249c3a089af0ec61cc4387828d1e0e23c40d98f031e16192c61d8f09150e19dc4db89bd0ada17bc5074f0b91e23c0c493823d17b72f6c3cc4f0996aa2692781c189032a3c0a783c72f12f53c0e2d889a49dfb234c77e8f0313853c1638982df05ca07dc18f4f038e52249c11e87630e1e0a3413281890b622694780c19511e13bfe16f81f705c93bf6057897a9df7051c2ac4ef9988a0b8c10c8d6c9def17ec6ea4ebf8e5a3afa77ac593140b1c24130414d829a05d20c7c18f140938fe2bf8e3e9de72d2c2524ef18e5e0bb41314eef856e2b9a238c14f01ad082e142820b050d0eb623883ad09353bb64db89af1dd715b45074ee98b4e16a42194ee7801600340194ee582e6042a771c4c512ad3b8634d85d69dbf111c57043dd810e02041ee88889dbb14542868b7b101a2a444a14edb88c2158276cc6770f2d3b5e118836c9dab08c43774ed38bee2392574c4c315d13b4605780e49d9f05cc2ad4ecd854a2d9a765c46911bd3b2621c84649d8f081418c4a898e822a22762c37d08820f2a761c5170f353b062ad8561087a119275fc19517993ad62698c910c361da43878a75169e145c5954e159c2a145c75a4ebd8116023c59d855c954b1a045524ebb83a6065444c4eb99d62264440e8b2c9d633ac42bc866d004a009c2d94c919922022c047809f0ac13ade59c89aa9d6b385472183111a293ace017802b09353ac65438313169d28e62b38a389d0315dc7404eaf82d60db2756c40d08c93aae25a89749d5302bc24449ef898e27ba177c2ef0cbe1e32753c1b315713a961bb842107453a8e4e587569d430ec41eb4e9f93be0e8274ec5770c4d3a6e2d785b30c360e8274cc2a916cd32ae26c8caa9d2f158c3864e9587560e1a749cddb09f93a0e74184f69d2319942d64e8f8b663a364f986469d17182c2bb86770b5d3a264d9856713413a1e06182849d0b161c38d4e8382a613f2740c60f158939fe336879c9cfb21ec004800d001620ba73dc00b0fd139e6005883a9cef196c5324e758316281a739c7410bbd39c63cd87990d062852737c613158939b61c485b09cd715e42d74e69830607a2733ce5513fa2ca2732c4d91cb1398e234898a9cc3255419189269cbf133c1e084aa83a7020404281d29cbb133470e4e5b8ace260a72cc61b0ed1395e26887fa9cab144c5954e53901e1fec6acc2bd0e863562728c4d91c3911b623685730e19393e2c381dd0c85393623484989c97003400480349c8b15dc3328e449c9315e433885b29c8f15dc722c60b0b5d0cfe3cd8797067e13e2721c9fd0f3139062218cdc9c7f1a6c2ea4e3d929218344a54e3b9c221d5a71cc7430ed138de44e885b0f9d38d6304895c9c670aac3ab41af836206bc4f44e318b6216b410181a29c5f19dc3744e2d924e28fc4aa4e2b837638a6009817b14b1389e30b85ae9c4b0af43b84e2385222892710c4490795387e2bb860d0e82175270ec7410c2a1da270dc5670e19225e44b800d0012002c3f14e198aca159c4c786ad1321385e15e876c9c2b1e5c3cd831313f9384e0d681d099af0b9c66b4e119c220a7c15588f29c23235414a88d698c70ba46314e0f83b21912706c3750955)) (q (ReplayFast.packedGroup 6 0x12c41ff880d097e202a7a7c3f910613d3600380050006005c41d8717004e009438e871f104e205433b85b29e971e244158a1b0d561aa403e83351e59286e3898007000a000c3d487ab02b20c846de833310060adc03e88110a7a286c4074f498bfe3d227a3cf190f313d0e34d8e6e8f13001c00280030f12211a6dec3311b791e263c48007000a000c00b883b1e2f1cdc41f478990563c5c0028003000e1e24417801710763d0c7a38007000a000c00b8a6f10753d263918c81832a32027a3c007000a000c00b883b0e2e178453a88151e8b17fc3fe4f4385561ff27a0c72315fd3cfe0ac815305c13cf62978a3a9e5b1c4c3d587ad0d561aa4298807c9e47395c3d44f17800e0014001801710761c4c3fc80270046008425884bf098612d441887fb1096118c0858ad50a560fdc0b48a510f511e263c4882a8fb70a6c3ed4b798a021e3a3c4c7890a561e244018007000a000c00b883b0e261c6438b87ad0f521a4435186ab0d521a743f9807d103a05542b684a9095e0eac1e683e914ea20542f28b788f131e2400380050006005c41d88030e6e1c4c11d80230042203c78b87ad0f521aac354807d066a052c0aa880702020a6c51388109e2f203c3c48803004600840018dcb14361fec083854b0201395e35586a900f9286e00380050006005c41d87370476032415082848f13200c12788051b66001c0028003002e20ec38983210646210c415830f0f561eb441386a30d561aa434e871d0fe601f440e853f0a7615b440787e308de2e6a00bc7890ffe005c3898007000a000c50d88431ca713245604a1b8f121ffc50d8db3049e015402b834506363c5c4154a1b802e132450d4ddf8baa326e2ed86a703752f9639d8ab89437286c3c487ff1006093c40282b9100e001c00280030fd20aec408826b051a20345f28015193620645448615102a202c260839517b6209c3cd85010a1a1f8c2358d0499371e243ff82b9100e001c00280030fd2200c127880506460a3411d8cf6984f1cec1414be5802e1c4c38c80071a0218446ef4bdb84521edc7024a1b8e261da23c4c0170e261e245404269832a09a23c4c007000a000c50d88150c2e005430687f30f12209c38b802500b23a6c336881d0d2615b43f485e110062e9e0d9873b0b79286e00b848f174e394c79e8a1a974f201c50d80170e260a341528e570ed9286e50d880b101a17840018005000e1e2441387e9032a0e54397823b1832192c5ed4a1b8bc2000c0028007002e1c4c266861b0c2a18743b688150fd21fcc00a8195051a005c406872f091e08ec13280af1ca6201c4018229186d1e26406872f000e00140018a1b0bc21e24418861b0c2a187440a87e90fe600540ca8e768f13005c4068ba7102a0e5450d85e1091e001c002800317ca0bc44218e53015e13043f48c27032a1e242ca4be5901a2e9c40a8be504763c8a5d3c3d5174e286c00b87130c1a1db464d80170e261c640038d591bbf377c25484a516b201e41e64ddf8e261c6400380031bbe14b41e68b5909553bce38987190a563bca64dc25b0e261c643fc882b15aa14ac25484a518ee0afc0698a50974f132400b4a1b9542005e11d8007000a000c50d88271e5a20343938017105e2e9c4088f3f102a02bc00380050006326a79fc0050006001c4068ba71022203c2348717004e00942d8861b0c1a202c3f983b11866200a64dcbfb0fd12e9e0028003000e005c417880d1e5a286c41387130476008c01084d7174e0af440382f10ed23c8400a8c9b02ba040c6e580dd02aa1eb44154f218c2e3c8c40a4c9b974e00140018007002e20bc50d8827057a201c17887e91e5a1edc64d4ba789ae1fde389876c802f286c0118021002e1fec26b8f2105763b923f8c229174d005e11d880f1006032439e8f2d049e201400b82b91752201a00bc003000a001c50d88271006203c389876b0eda12c4269880d101611a400b88150c1a27a43f940178e4e11a42f087f70fe2001c002801700060e544f488190c221fa400a865b0b2215a42b58595032612245e980ad0152141c5034f2d800600140038a1b0e26015c02a828d17ca1ffc1278db310060c6c56084d710220a743fe4be5851a1c4c79e8a610ff5286e4078713000e00140018a1b17ca1db426b88111e5a20fa79ec2a90ff93cee0578f338e5e098a77ec3b10ada3bf2796c79b04763c6440382991e5a1ffc1278f3310093cb640680050006096c79c82590a363cb44154f3988d2331625b8a22983f06542fd8ef497cb0a340028003000e286c3cd826b105e08ec173880d0e5e203c6628c1f1029286e4078007000a000c5f28a1b1062134c70e8f39004e008400385451bc60fda79cc82b10060a34389823b0f5a3cb41908dbd1e220aec3fd4a1b901a203c66288150e5611a42808a1a998b1c5c0138007000a016400180251d3616c430d860d0c2e19b42f0880b0fe6005440e83b10ada1a4c5bc880297cb203c4068003000e001428087130e2e0164012876d0962135c26988111016331440a8e9b0f2a36cc5f2882e998b1c4c3b684b119893cde0038005000617843068611102a005475f87e89e6b11bc5ba4f3386463c42798c5d70bbe3cbe30a83ca9e5b1c4c3d68a4f04421a4438b8057004e001c00280590006009419c82c9100601f43cc86b70d521acc3f9881d0d1215b42d8861b0bc2) (ReplayFast.packedGroup 6 0xc17382f10f36209a628c7b718a1037e264874301be0b1c12d8f73857e1db2163c2c710553dc605782689a8f06cc6a34f6f888212ba7b6c61d0ee13dae394878c9ec306ec2ef4f5d804e00942f085f31ec11636391848904ca16345374f4d8bc229ba78cc2451e213b9600380050006211a74bc4d71dc90b1e40180170046001c0028003004a0b1c7ae8f4d104e3c64190833106660cd43d2807d1d2e1ffc7aac27b06a609f274bc003000e001429c87e30a7a203c237873d088e20143bb82450e523dbc7aa88351d2e37ba7aac2450e1a0a0c2b1856d035a177c40c4f19800600140038f4d104e200c1638f5d1ed620ec38e8f190e6e3d543d54f6b80060014003851b0a563d9c4078f5190223ce44234f4d90063d347a887fc9e9b0b1c7ae8003000e00147b6883b1e9a1c447b54f6d8e7e3dae3d58333066a14bc03e4f4d90063d741638f4c9eab1d1c7b64f4d800a000c0038f55105e1c8c39b823d002e3d3438d87ab0ac60cc41998335100a01f429e8539101e1f8c3be8ce69e9b001c00280030e8a1d1c76e87f3101e3d345c54f5d858e200c003800500063d744178a4f0f5231dc41d8731101e3c643918f6a9edf0a5414988231ece1fea7b6c80f1ed73b747ab4a27944e203a7b4c35b0ab53d9e15e8a629ecb1c443d44f5d802e008c012827b04fa0d4c3d742c79006001c0028003058e0cd475f883b1eba1ffc56a8531101e1eb43a28edd1e323d547a687f3104e1c745c54f5d800e001400182c7066a3d7456a884a9ec7178401380250bee17ac5994f619662206276ec007000a000c38787451dba1fca7afc723052a1cdc3ad4f5d90060b1c003800500063afc41d8723052a1cdc19a85310f5a1c3c3a287f31dba3d5e3ad8f4d800e00140018ef1896a211a76ec027004a17842f285b110293afe19a873f1d6314c43d64dbd8bf63afa6d9c0af1de1162619a87ac858f200c758807b0d56086c35a86b90b1236cc003805908320b1c003800500063d344234db3903a3d5c6d98007000600143f9873b00ae01646de868b1eaa20bc59c872f108d36f67ab8db3000e000c00287f30e760d1459c8dbd104e1e647aa8797105e1cbc76e4f5b8f661c743ab47898e462ce22c4c8031d62086c19986b9000e1ad440e80050b121e247ab8db31eb53d5e00b8007000a000c3b9877b104e3d5c3f34f5b902a001c00180050fe6200c423873b0e562ce23c4c01708ce1e2438d4f4d800e0014001846b08d23d327a7c73b053e2bf23c4c7a10f113ac6401807d0d52112421f86b70d66001c0028003002a1fcc7a78eb110393d3e0138021000e001400185e10bda3d3a758c007000600143f9856d0d223ac27acc73b03663d441414f5786620bfc16e4f55802e008c0128f53861e09f278cc017051a0a5478c4eb1800e000c00287f30e763ac27a8c017051a0a4478ccdd30ffd3ac652287e89b7b1cec2b68017004600943b98dbd10462ce439487ff057209ea6dec73b0e3a1c326d9c007000a000c1228db306621f9a163c01700ae0154013805900060094163812106621eb416e870f05fe1a2c2d94db3802e001c0028003048a08f43f387ff14370be416e4789800e001400187ad0e8e203c2348846858f119c0038005000613fc3f1846b108d005e02b8007000a0164001801710761e2400a8db30f72210c41582c71b7a286c7a8868906660cd4359807c858f001c0028003002e20ec3c480151b661ee442182c70ff23ac440e8007000a000c00b883b0f1200546d9880d0e4220ac3dc8843058e08ec4018f190e6e1e6c28687e308d61de450d8f5106660cd403e86b716721fca7a8ca1b058e36cc00280070006005c41d8789002a1ee44218f190f3620ac38987ad0a5e14c42a3807d042a0db250dc007000a000c00b883b0f1200546d9882b0f72210c3898a1b0f553d1610a82349b67000c0038005107e001c0028003002e20ec39b8db31e893d1e0038005000614042868b97972e1f8a5e1c72117853c5e00380050006159c2b288350d5a20626decf47058d36ce1638007000a000c00b883b051a3c5c14a88430ffe3c646d94a1b858e36f478c8a1b1b653d3642585350fc50b1e003800500061e2400a80171076209c3d982c70fce093c41788030e6e0a547a24ec982e6156c2ae84d51d913d2e38983311e3b14943d642c78eee0b1c78e8007000a000c00b883b0f1200543d9871d0e261c6402a878b0f1a14041758843101a14143f1882b0a4a1eb427c833502413d16003800500061e2400a801710761c5c013802513b620542d885e1101a1c843ab4f1d800e00140018789002a1c5c01380251e393c5e00380050006005c41d829b107d29d60f286428f13001c0028003002e20ec78b8a750f120a347a68007000a000c00b883b0e2620ac3d48f4b102a3d1400380050006005c41d875b101a14ac25a880e9e971e2453a871310561eac4018321051a001c002800304761c5c01380250b62182c3f48f2d944a1fca070c15d0186008c01084b101c2040c3fd4a7590561e241468f4d000e0014001801710761c5c01380250d461fcc3998a750b6620542f287571e96201c3c48007000a000c00b883b00ae01543da88270f323cb413582c9063129d60038003000a1a8c3f9801710761ccc7a687170daa1b5c53a88150bca1d6c00380050006005c41d80270042)))) (q (q (q (ReplayFast.packedGroup 6 0x15440f8023058e201c40180250f6a209c73a8677100a391c1228b9681c3200c00380050006005c41d8737004212c46e9871f01c21fec26a8b330eb503864018003000a001c00b883b01c21c7c39b80210962374c3b2880b0bfa1d6a3b2c017004e1ffc163880300060014003883b100e1ed44138e75100a091401187370042374c2638a2681c3001c0028003002e20ec38f88030e6e00842588dd30eb1015e1c58a0680ab001c0028003002e20ec16388070f7200842588dd31ec61d72011c007000a000c00b883b004212c401387ff058e201c40183230fce39d47be401781c2001c00280030042203400380050006009c3ff80170046009413d82bb1022374c401873d01920a141638807000e001400180270ffe005c01180250fd2015400a822904fa0b9c6e98803048a1f9c73a88270f6e0d2a02ac82b0042005c0118025004e1ffc13d8765058e201c4018057000e0014001805506420c8c3f38d7d19e21eb472b869d03d6054c1724055800e000c002802100aa2036264884a8fd711a44f44055800e000c00280550fe6200c39d80270ffe005c011802504f61fa40d98dd305762044064828880ab200c6e980210962005c0118025004e1ffc13d87650ece1a8c02a880f000e000c00282bb10220324406873d0fd520361908aa280ab1324010c0210dea1cc440187371046000c00380050e7a212c39d8819105620340038005000614ac3b48a731c3a2a2465685e1002a202c40a881d072a19346eb4021804e1ffc16388071006001c0028003004209143f38e75104e01543db87b5103e20ac411873f17e501564158003000a001c01387ff1006008412287e71cea209c6e982c700aa314c280880d0a0a1f8c2928ba90e7e2bec3d6855b067205d273ac01700460094182827c98a7008437e8705004e1ffc00b8023004a1e3c173827c9753314c41d4021800e0014001802101c220ec41583211ba639d456a8edd101e2ea47ab4e878a02155a070c82b0e7e39d2010c0270ffe005c01180251ba6001c001800504f6008441182bb1022200c77280e110563a1c527852b1e253a1e6e980211046001c002800310561cfc3b487e910063a1c78b881515123cb278bc80b0bc2001c0028003002a162c78b862319861ab4326881c9d0f001c00280031c3a2e5e7ac87f281c300844118dd3000e000c00287e9100629cc79640219ba6038416388070f7220ac40f8ba9101a00845cb875a8043001c0028003098612d43fd884b00421d1c2958f229ba7009c3ff8017051a374a629c007000a000c6298dfd8e42211a629c757172f1ff42ff8f5d1029070e393850518a50386401828301c22e5c41140e190060a1414180270ffe0b1c40380170046009413e82e7069a0d2c07081c30eb9372e2358505090d2ea6390880c972f009c3ff82c7100e200c00b8023000e0014001802504fa0b9c3f4834b036608a440c8a73103d28760618b968ff308f41478ba885831de438640df8f9600fa010c4cb004600840b480d30205009e013882a80b308841a0402781be1fec0018007000a009c42584cb100608f43a3852b0f521eb473a822100b220ec16087f901de034c7bc855e8ff3132c3fc80230042040c256816914a10b06401873701be1fec0018007000a009c42584cb047a0b1c403828f00460084743810680b3001c002800300b21fa2013c0df0ff6200c11e8007000a000c16087e910561cfc73a8059100608f406f87fb0582001c001848f09ae20ac6fe873f0ed220341638807051e005c0138023004214946e5847d0206287438d85470a9a378c7ba879707ee3c842ce86229ceb0b1c4038803002e0154003800500060c8419187ad0f561f9c29785310a4a3d1a03ec1e5066e0b9202cc4d70e7e01643d487ad04423d6440c8a730d6e387403e846502d2157a6fec2c110561cfc12d82c700ae015400380050006209c18f8dfd1cea1ddc3b987750fce20d43f185250f521eb435986b5067201f26fec2c7100e200c00b8055000e0014001832106461f9c3d682df0a4a37f273ac2c7100e0bc4160882b0e7e037c3fd84d7101a200c11e828f1cea1edc40f8f210ed139d6163880705e20b0400180df0ff6123c26b8803051e008c010834d02ba040c6e58c430a02156a50ec017000e001400187410ed23cdc50e883485832034401873d01be1fec1638807051e001c0028003107612d416084d5166629ba0c8c1911ce92cce4058027004a17842fe85f11665070e0e187fc972f057408142c184b60b1c06f87fb091e0b045cb4b8d851e0c8c5c64f7d956e209a5cbc0230042000c083810b0292037206fc003000e0014163880710060a3c06f883b172e140439b8f7d0e6e001c002800315d2211a7bec25b100e015c02a8007000a000c3dc87b5103e20ac413879b06322fcc3a38edd101e203425a8a6e97e73cf4678807d06723ac25cbc007000a000c06f883b0e46203405784c3172e000c0028007058e201c40180df10761cdc4068f7b104e1c8c12d805700aa1434415852517560c645f9884b08e62b5416684f89ef71ed45744f79887e01f27bbc2f10e522d9a7a3cdfd00fa086c17240df900608f41638807051e3b9439780af04c6037c4078f771dca12dc057872f058e201c7a38f749eef000c0028007104e0b1c40382f10e52200c11e828f16ce20327bac007000a) (ReplayFast.packedGroup 6 0x179c44584cd173d18b62ce88a7185617445b088768b3b2edc4478b990b3a22bc32d889f0c5a21944454b9f97ce0e041fc462d89a632422cecb99113e1b1c2c58c91142e014402987970d1218b4459859d149d2e665cc8893192215fc447872b178d2e666488563111e1cac5cc889f0afe2eba5cccc91111e1cac266888b1732285c2b1859110ba192c5cf4baf914601fc5e44b9f8f2e22ba5c3c65b0b212d763928b5c96d71b143764a0f86f60e9a443c72b0bf23d1a3c4c11f09f9125e1148f5688a332442288789115615fc24b889e8b3b146c25884d31d7a333c4474497942e023c045849688a32e1c45787891156285c3cb870f011e022c028805308a21a242bb859d113e1da424bc88f0992134c26b855d1126222c439851b08d23d32228cb87115e1e244558a170f2e1c3c45984970daa1da44478b9d113e16644498baf11361cac2288bc6892f32443c488ab170e22bc459859911262e7444f808d011e1bc430e888b0762178438787a90a362ebc5cf889b09622f1c37d84968f1322cc5c388af181a324475e84b10e6a1e2444d871f141e1d6a3c4cbc1114e3af439a87b9110e2e1c457870f00da01ac0378577191e15e444f87a90f56228c04f852516d62b5c44b887f1cfa11bc11e878897832e1c4578bc10cee2f46652879697832f0444f8b87115e2fbc5f0889b194a1c7c3cb864b192201fc5324bc1811a023c35186ef0c9615dc5c388af17c22fbc648889b0e3e158c03f8592970f023c046805100a61dfc4598bc10afe15dc3468bd111561ecc5c388a697a32f042db85771766226c459806d00d601bc64884d31d7a2a14258888f1116225c23483950a0a34125e0c89f11661c3c2b18f3511561ed4399888719223af45e0887309aa223c44585f107622f4475e83b108d23244258851b19a53af6449852b1d792f065b8873310fe32443878f9b0f5a0c841988bc09f37223c23484b11f353cd644f88b3011e022c036806b00de285c6488a850aba132426984b1112e146c4498f3511153e6e28d8a229f33352c0dd4f978216042404a80dc8bbb1c3c2ee4f95896a223a7c9c3fd1e0e0ffa7c8c3d307020df43204f8f8cde0e743208449070d3e36175890e9f170c1412782dc900f1d144034f8982722d1c7c3c01101753e160f386469efb09ec13b81371ef93e0e12782771f030c0418180609eff09442be827b04ee16bc2d88137085e3df610280608fab161c31782030faa2b6a7bcc33703ca1ad47bac7b10e1e190a7b1c71305be0b9409d81f700c13d7615d803c9eb3159c395870c960f1c7c3dc8b069eaf1edc3674f4d89762dd27a3c64d16bd3cde2be85b29e5b11ec23c883e9e4710c409d80609e4304a40914f179dda145c5ea8abd1e270c1c3cc4eed8f361e5c1848abc9dcf12fc5374ee593fa0c5c3cd4661940a165a1c9c7250cc20e4a76ecac91cea39c429f85889ceb1ae419987aa9ce321fc0058009001a20fa729c7431ca5399e2bd857d107d395e4e18e4d8f6a2552725c953127a2a7c492481190e6002c00680091021390e11e828f0505385604d80bc940b1be45024e078d262412701ccff0e7a0a0c14281b30192232267fc98119fe24ba6f9c3ef168d2db613d809b171d283e5f78b6c8007000c5074a69800629a26f8c0031dcd2a960018aa49bcf000c7764dd38006390a580c00316010cfe001833e9b7f000c7384db18006399a594c003165135c60018e4a9a8b000c6f94d158006380a039c00300e534460018df080e3000c0384033800600ca03ac00300e900d6001803499df000c6f34037800600da656c0031b61318e0018e068d0f000c3434bd58006345256dc00315b52f160018d70971f000c6884b4980062d2255ec00315792cb60018b2c969f000c5a74a9180062a42597c003165d28560018a14949b000c5264a5b8006296a50cc0031431018600180609423000c50849fd800627f2509c00314252a16047808b17a9013e0298051009e36fc542806f00d601b444b846f09621c8c247808f0112136c43980af178a2e3c39a8f4c950b01bc035806d112e11bc28d84b10e6a2a12629c13b025e0b82607c5ed1df92fce2108416975304b40904b9783ea07a2599c0bb04f9281e0018b33140e0c3c039879903fe08d2599c30f0f36000c1878b9706e21f645998e43140e1e6455284310d12080c13f817301752e5e001830f0fb22ccc5038015051a0ae415b883b0fd2204441f87370c0a1e6455287ef0e3e303c4234b3380061f6402d8d1515ad281e1878a070cfe1e62503c30f140e1e6a513c13106d9281e00187d91a2920ae097812290470a54584481f8afe1d142ef481d834a09f21cbc7490bbd0e3e0018e14831f0e5c1c7818e903305d42ae443588c6184c1fc4193893610d424c418d8326063450348158c3a1ffa407c4d31c3920360578178901715fc3588a74900f1ab43d54805829e048a401c6d70ab905e630081788fff134c3b447fd879a12ba071c0e3069d1fee063851f1c991d962f483b119dd0b1e3968c6284d3134c7b64179832a09a43848a6682ef116c37440e18762351202ac4690935009e27b802588961902011c2ed0f19008625a8ab0802f1ddc3c6400782d61562002c17902ee0982001c7fd000e000c00280e1102a005c41d80210962374c7ae875d000e001400180171076009c3ff80e1102a)) (q (ReplayFast.packedGroup 6 0xe25f0c2171cd121ce2208872972f05f45cb4471813a11c25e8c3fb08760ffa5e4c04f0016002400687f2978f196c5e0c7b700dd2efe027800b001200344214b1d963a2ee60278009001a002c6564ac3809e2b0a5dbc00b1ae12ece17f879a975f09141434b9f801e067c5c74b9d8e520bc45ccc28f18712e0e0d98e429703095438d4b7b836615b41b94b7182f6176a5b5c9f305b90e0e1c1841696771cbc61440238eee008a58ac0af0526098a3f8c2eb0fe1008e394802296271c743c54aff8e6e0a7c3ab4ad3830a06ea565c60d0e821dba558c17d03492a2e053827e950b079c3214a3d88e62a2a516c00f017d28a61918bbe942f0cc43d540e181920382459c0c9115f08f414348ab8e4a32a2453c5f70e3e2f32451c7450d462c5244fcd5901ad226e6258f0707f91f263e48018912715942de488f8356061a445c17b0349220e15888778e3e2bfa439c37d079920b623b871a8fb3199c3cb404f809e223a39ac71d0ea90e463618642809f013c459409f8e4e0bd4284878e811f1c9c283808d8722120a045c29b0511013e04f804f115e324475e84d709aa22ac44587350116229c3d98c8c8117022c75e809f1922135444584b1009e22bc39387d9011a227c3058c09113502363ec809f1922135444584d711563af4047808d105a1bbc325886510e6226c2b686651145022e02788af011e022c2808b990ab921ce1d885e10e6a21dc5dc85be905b027c64884d511163af41d887d90bc2135c45587350d2231342dd47d99d7a027c64884d711561cd426a888b011e023437886910d46313444f83b10be216ea04fc04f115e02343ec848f013e324441688ab09b61ecc45388b310e6227c30986a31a5121ce439804f115e20b44558b710fb212dc3938c15171521ee306876a813f013c45787d910e612dc393882d013e22aa416c7d910e6023c0458a1717ea15723c9c34103060b92228c4790e350e3623d8a2c84d7067c13e409f96e22ac2044c60700ff00ec1578aca80df1ddc175878c80d71c6423b8b3280a3105427b404f916632943cd805111563af46528a85011e022c2ae8c910962223c02784d5111630344168b12809f22ac4478721096221cc0278b7110f60c3c5ff405197a2023c0458ca50aba146c64884b10992134c26b8893111e222c439846911662a143cd807f18e20b9c39f888b00a22e74453806b00de226c30680890ed501be5ce88a7111e192c036c72b145101ae447888b0c9601b4035806f1cfa1cbc04f8a291135027e447806f00da01ac73e872f11260144306876b051a027c2d883891d51027e447806f00da01ac73e80af0312097a03fc73f10e6222c44788930c960144036806b00de1be403f889b0cda228c2b6889f0c1a1dac0448e7d1d520e2459880511c62301c6448a3c811309c413585b114b20de438d407f911e0e542b385651146227c5f08807114e17e4036806b10ee30645f1887a80a7180c64b405199221e4c44f857f013e226c03f84b100a6283c1c688ab0e3e11442b1808f011a022444188930e6a2b4c44580510b2617842fb83f9114e1744378405180a222bc652864b0f2d2b4e2fe8cd89107123c3eccebd11651e4e447809f11360e3445584510e6617945c18c908b470e041e6459d87020f4a1a5c2e70695027e1c688ab18e60e344558577113e1ccc2bc88a308a2158c0478089013e17842cf87550962167430c83f7114e0eac659409f871a22ac2bb889f0e6615e445184510ac6023c0468089013e1d54258859d07fe0ff42d183ab0b761a443498b80813f15dc44f857900a222bc1c688ab011e0234036806f0bd6229c5f7867716d501463c9857d0af61f64028809f16f61c54029806f0af2106427f809718ce220c45187730a020e34455871d08a21c5c047808d16c61e3c3c58b7d114e0b9c325887b04fa1684379479380a22b4c44f838d11561e4c2288bf895a716dc2bb8bb290ff047c17147939f2a2cea028c08f011601442ac84b10f260e344558577113e1ccc38e84510eb221fc14f88768f2712c41c688ab08a2226c3c9857f192527fe07d80c08f271dfc3c9889b071a22ac38e8563114601fc5eb479391360e34455808f011a022402985e10bee17f42f288a71116227c56986ed0ba2283c1fc405180a222ca2cec88b071a329c4554051992216743bf8ad300a2227c3c9888b173e0e34455889b0bca1ccc38e845113fd2e7e04780890af618642d183f907fe127c6f1405180a2014c34585790d1d2b4e02880530afe15dc3464793871a22ac38e84510e6617c44ff8c908b3b2e7c3c988a70b3a17841c688ab0e3a11442958ad311252e7e4458877071a22ac228852b1922135444984b11e1a21ca3c9c88f0f262e66036806b00de141429288968f270e34455871d08a22d8c451857918ae16142c387d9071a22ac38e84510e2e1c54036806b00de1e2c3c987750eee0b9c44b8883023e32e427e4b83896229525b0c4b916e91676047808d0de50e36648859d071929e63278b828b3b167444d8577113e324453c888e8c5b14143c5459d8c5a1674453858b1922023c0448053111e283c5b0888b099a18745cf4b61992218b444f8a798962285c047808b09921574449851b180118b6316859d114e32442b1857f0c22228c03f8a79111e1cac2c9462d8bc2162c648808f0112014c507862d113e) (ReplayFast.packedGroup 6 0x95c2868122a0c310c40ff8061025e314c16f820f04aa08d433381ea94fb182453e44ad817209e2253c4a70959138628284e0a0bf0c341858060a0bb13e427b8117081a018282dc7150c92297c5f0505988f211ec3f9505795f22bec26c8622a0ab0c1c6b747338e661cdc48e5053a0a622f414d88b8a0a70acc1508910829b15840a68556a0a31dec3bc8930a09f07dc0f6504d861e1c4c13b879915ae080c2188688a0971e6c3cb867d14d138862eb8e210bb5412638890410d561aa40058eb1866a3ac2823c9dd130141167d183f6a087078c00550418e223d943d581590a5e0ccc005503f8e662ce281ec5df0bae183c1e5503b8d721eaa81cc2fd05f6018281bc60f163940d63ce903386120c1c03050318e2a295c3218a13040a1094347502f8e221c5435b87b1088e177a816c1db05b940ae3928729120140a6146827b1c21409e81385850b0e1fa2813c6410c8e086c34f8e7aa04b1c5438789ee8fab1f5447285f313351f562f285ff11cd013e02787d49e47013c7914f5d809e3d727b1c04f1ec53df60278f7c9f07013c7c14ee5809e3b9278bc04f1e2d3bb60278eec9eff013c7bf438f809e0e3a001c04f000529a60278a689be3013c6f84aa5809e2a9275cc04f1d71379e0278de69ba7013c6e94ef3809e3bca580c04f16010cfe027833e9b7f013c6df4b29809e2ca26a2c04f1a8934560278d149a23013c688400b809e002a004c04f00110036027800c9c17013c7054687809e1a1a5eac04f17a92b6e0278ada978b013c5e24b49809e2d2255ec04f15792c6e0278b1a965b013c5964b4f809e2d3a5a5c04f16952a460278a90965f013c5974a15809e2852526c04f1499296e0278a5a94a3013c5284061809e0182508c04f142127f602789fc9427013c509482b85c60b740a8882a95b31ccc56c50238c261a941df85d8a043013c5db8009001a002c01b85d8a03f1a8c3a288a30baa0efc561501d8aca17942c8501b8cce191280cc4b918fd405e3dc8723054e27725ebc56717ad40560968122a02715ec2be883aa023013c5348799201f080c13e4e79809e003473c4ced809e14e429d8cec98fb12fc63e4b0985362c22806c55b0abe10a42324b098f6e1c74584500b8e7631021f3c52b15aa31dc110833b1d32052c25683e70abd4026027852b15aa31dc19c8a51191612b4803c47701ad3e060278f80a00b0814101827ea00702e415b8dc4807b013c30a83f907ea136401e5001809e27f43214fff894a12bc26780d69cf7013c0068e7a9ffb193c0374ffb888a3fe623984ff147a13dc0978e5e93eb1ccc4fa4ff78f661ed44a74ff5812a035a6bac1591ae93fce2f48565185f1cb46174ff18e261c5c2ed8dc91fdf087c0dd4a9b89922a6a7f6c18903993fae7f28fe988f63f9e23c88389fcb270c3ba89989fc706246354fe18c8e190410d81e89fbf013c0058009001a1f9a7ebc04f1fa63f5c18a8bd49fb719047ed86449fbb1c3c3d186409fb7161c7ecc21903d13f5e0278fd30a2e374a7eac04f0a22144c5348dd29fa7013c77287969fa3395c4df4db1809e36c27e7c04f0cee349c5804fcd8e7e1db20c5c1b303153f2e220837d082d3f26009841103d53f1e027840d00c2143c08884f89f8b095c12a882e9f871ae43d84fc18ab6157426384649cbf053c72f4fbf826205d27dec60b0bad3eee30785d69f73045c1714fb7854223ca7dac73714693ece0b9855e9f63008447e4faf866a0ccc73e4fad84620dc27d5ce110eb53ea602786eb0dd208c42308bd515221e7a7d3c0d500e13e960aa80a49137226c7d1c04f00793e8643288f8819f033c0384f9f88ca155a7cec6eb1f3707cc1194f95809e15340b88bc50ddd3e3e26484a49f0b0e5430085909eef013c20a840d022e047c03087d500e53d5e1d88ace9e9b013c30e846309a63db42ab82bd007a3d1e62583fd06ea2cfa7a0c3b11e6b179c5674f0d8c3a134c1fa4f0796c6241277bc8f5048a23ca77ac42308313af6499819511b13aa614782a311ad3a660aa833a9cef13fc27b812f024139a649c865b1265397e04e8120994f013c3d68ca70f5138de2f385e312c5381e02780091be137d60ca8b989bdf241c70389029b9721944b14da183c20b726b8c5651775345e3be870c9a0b14f4667c6b30f51332e35a87aa997f088435f4cb98ef61c32659c2931e2132ae027800b001a00244134ca987f60ff421383a6994f05545284ca5843e2ede0278bb6992f17ec24b4c938cb62d5260fc72d183d22ae39288aa98e70aa47b84c398c9a3bda5aec58518e518ae3158b5c98530a4c61c4c098bc630a235ec70f18111776027812b00c117662ee85d88d771aec03d86bc983f0a8c60f4c918cb63d5a53cc77314f1323e3928b8691571ecc6d0418d8bf222aa00ec01d0319063e00e818e876b00bc1da41af805a06ba639c4031f1d1d9625b876498e308fc6d94c638e5a3bd262bc72f1d5131461558f40902f205c71b4c4d8e46345a3f8c7b70fe130e639e8cca854b0a947bb48238e46208a615c72518a11fee25b87fa98531c9473b42ef8eee0bba60cc4bd1e1930563978e98981b112c6f74c098e2a318a564c7471591301e3928cbe97ff159c4434bc3896a2f0a5fcc7271b950086390802097eb1d2472f4bef8e8232aa5f3c5831be92f8e2c38f84903f1ab440f40398e7e))) (q (q (ReplayFast.packedGroup 6 0x1c6427e81290ac1453e47889c1121a0aac8a751518e3a1c9c4bb514f91e226bc56c89c0a29713ec088800b158608640c3871909ed452686f914707c6004c1c483a716b6451402e9143001e002c09082210c82452427e871117ce452a648c8f1138626944d789b712aa26f41148c90a2971e5c0c485e1229545366e689c2a297338c879914aa18f431c4bd514b8b2e26928a4c00f0242149427d50f3a1e6268c3958978a28f004c1d283a10afa16a402e84212287450c8a2c15902a213ea8a1c00f00162b0c090821909fa1c640c35141825604820f6c05b03d944f689e8906a27f014c3aa513d920623f44828c0f11f1437e00990df080a10e422190e7a1ce0e8289dc693211544e611486930d9f193c3674107820e042409880bea24f014c8938986a26f25d42348984a26b25cc2b68970a26726fc4dd897911de24944d687211e9d37a638e8de8a25f11cc64550dfa1be148c8975131925e11a4496512f80f2004c007912da25213ea895c3ef07c61292894c12100ba04a41d083ef07da1562893c0530e7226aa892c53909f5448e4db89c30c562692890c5970c5624140ca88e8a23f270c8158dd8a1db43b44c5511d8eaa446e38e871f13452f5e3928bd69fa32c847e8510383363e0a87fc61d0c2e0e9286fc52321be43fc00986190742108430585a90afa095403d910309f544664e58020a22f26ac52a8970a22b01ec03c827d01763bbc1a0510d92ce44344dd5113934626b44778ff31215444647889a5135e324c486510f8b06294a886c989136a303c4d6510b980226ba884c9a90762258a671cce3133a15b44cd51078ee626da86fc52321fe43a486f510587da155a876c739135d437e88285a90afa437c12a8013074243b42108be309f61aec16c85cb030d44162d4857d04aa01ec239871b09f21d24881c2d9220306fc0c34c5180a6314287fc52300260e941d383ef084e155a87ec52309ed43ee3a5871aa1f3173438d50f7937626fc4da87ed134543d64b7897312ea1fb44bb50eb94aa29e44d950e392fe26143f68982a1bf095403d80130a7243ac86f857d0c3616a430681bf030e0e8416c842109f5437e0098539074e2d6c1d2842721c60fbc86f50f38e4a1c9c4b750f1a1e21cf439d8980a1e3245c39c891ca1d743ac2d4857d0a72095403d8ac7037e061c16c84fb09f211147b250ef87623102876c5a90afa095400983a10842109c27d844d05b20f3c2e78186a1d714e4563861f21d30fb4873c3ef0aad439602989230e7a261a563c745158d438e1d383a5084e0f8c2264c918d263242870c5270296156286fd0990aad43761f590db884e0e8286cc2951ce1435e3a484aaa1ab01842068d10a1a7093c3218669178a3ee67c08fb8a1a305540a782e4a19f053c04e80dca19b26b4282898e863b017402f831ca197010408550c984ae0b92863c4b50a42262a761c28d0e42014c3ab875b1cae130c15b88d280a311e402849e786520cac4f34b4f9d862d3a34cc7150aee12ac25484470b4506c60d886990b793b6e0b984cb056e3b6c1b8822f046243142ad855f093a118402080610272042a862c52d0a52426a76dc2b7099605cc82f830b08c23b6c2af8f230a5a14a484d822f06de4274377509b8016426a85ac427085a1582635c65b18d5421639585909dbb1c7c5c54df18f721ecc4aa8737965a270a029c73700a5347e377820f1f352c8672689c08ebb2f4c241846b12f91cce030905f095912762318b2080a7421468f8927093a014c48a449d8a7a14fc7384053a16a347c399908500a60f041e48e711dba052c3ae849d20191d768428d1f0e66014c1e48e71124e3b7419a90b5124224443dc8df10782244c25f86030e6212a4265875ca1831c6c1288253006d42f6327862c9dbb249c56a8d1e9be3421468f873300a60f2473890c1124d2ef68368f6496331c5c13d40538e66347c39889271dba42d44908d1f12221ee458c84c70996014a58cc733217a249c68f90850e62129c58c90c512362ef40698df120da41aa5ded0b5124224443dc88b920a6130c5de50c58e66249c68f8e81218741b4860c15515a942fe2828a78963342d449089130c0624443dc84bf163142f668f8737124e14ac85a892112221ee43988477095e129406884c700a722e48298053122542ee2bf86ad15892c6658c88d68ebb414c3ae50b98a561eba842c737124e1ccc35c90851a3d42de2c18581107d42d639b87331a3e249c859c52b194540de2bb9036a1631aac3d550af98e22322856c4c3097e22fa84ed099213942ae65285daa15311942b050a78f6626f2852c03b01c9428e1898b4ea143108c20d509f84261bba84ec1590896088484dc009001a20e284cc44b02b2088400550978792002c84450958d621abc70350938d4a1a9c703509192aa1ee44de508f8de21ba40ff8232a11b1a8c3d7508b8c9e125a844c3c70792002401b5087826605d2842c7311761420e00680090016212a840c7b513593ff67fe8984a0ff1814473507d9f460ff283dc50516c541e609c80baa0ef32bc5c780bb20eb016c0d2507383f608d2838c2eb1ac941be21d83caa0db1adc35c8e06a0d714bc3d4506980820422833c1a11efa16ca705ce0b08ea12ba832c3bd094d3f1e2938fc6a0c7094c12888389aa317946a85061886241841b6813500c207e417082dd028e) (ReplayFast.packedGroup 6 0x11ec27c51cb908e209c41d801510961c9c25a87b30ea93f9e8f18fe7074147060948558a3131ecc52a4db5893e223c6da4fdb8e461c7c4804db596b645147078db5233613dc606844b141e017c7ed4db596b636d400684fd074e1c547f3c05f1fc1383e1108e0f1fb5127e3cb888f231216a424f91c1239617847f386170c1a186c8f1878923c247ec23c800d0a4647128fdd161107e20d400a87e923461fca8f0c789233a39c40068bc91cf620d400a90e78e76468a7f3c88f231216a424f91c12396167c2f090e71fce46fc8cb88389fcf0e347f391c5871a46f427b50e78662439a8e0c07b0432084c8bf8cdd0f1213f403982cd022e0e748f051bf8012110c3c4c47b0f11442e423884b106247fc3f950e78a4a0cdc8e5838d238246f4872919d177e00346558e7921062754423449f8f2e127a559c96911e224344c582ab09722aca24fd0e7230a47148e591890b52167c447834300f645fc66e849f0c2e183430d910b0e261d0c27e91411eaa47f2885d185237e442c8fc852123f5442e28d8ac10962148488591cea37f472c1a1917f237d47f68fc91fb927e26dc4bd890d135e262c493823f230147e68fc89790e5e242a8fcc7290e4e23ea8fbc8fd11ea23cc48288fb2306240a750c4af094a1344238449fa1ce472c1a1807b19ba223c8bf8213044247148c485a90712178424f871309ee13f48a08f5522a63a8485391f5a31647d28bec93f138624348ea8022893f439c8e58343042608848c4888f071247dc24f91531d42429c8b7d18b0bc247d2750c5e10c32182c29086ef089e4794750449f911e46248e290e723ee472c1a1807b19ba45fc10e82210b52127c8b7862707de0fb41cf905f22fa47e28b7d0e723960d0c03d8cdd111e45fc8e291890b52178430c916f23f214848fd91fca3ff11a45b051fd936625944d588ed12462dec4c351fb9d8625ea8fcc27f228213f224fc59f0c1e177c1ba849f0796128c55f51f7a3960d0c8bf859f237d3a864b489af1d42262a8face3b138147ce2658470a3e3148c00680091de33bc484151ef8d822ee28f6c957097225aa8f5d0e90c4d47a625c84b512ad47968ed897aa14f429c4e151e388420ddc1d050e7a312223c8e5859f23ca478c3d284f719ba10841bb843921cd33fe48b8cff11c1479e82f827ca3cb11e423d91bd0a4a44b28f1c525237d47861038060a38b471419e51dfa33e250a8eec9bd0f6e25528edc9690966262a885c9692216262a8ecc0530ead475e390871d12f147564db864f1379471629291c4a3a744c4497890f125624d48e8c9e91175473e4b9896b12ae25c46078974a39b25144a0894b181e253a8e5c07919ba45128e4c979004226228e3c4650ab9471644791c508f211ec8bf80710675471627c84f702a233748e1c07b067547063a38473237f1c6c27c84f7014246f21b9c1b306e546f666e837700e946ce81591b29d7b3af447a51bb924a242c4c48c2911a146e64938295121946de4d2898b12d23d5c4d751b5855236aa8d9c9a30e5a242a8d8c053156946be1f191ad86ea0f2a8d5c9070f6e23da8d2c9331276276c49c51898f2e46227b0c7411ec146660048014a313223c8cc9189234a2d6c8a291a68fdb1fb441d51a7a34e46a6291909aa34f2d6c1c68fe709ed1fb641a87ef0fda00528d2d0f316b645141c485e1233a00340048cab106a1fbc32a8dd6a34706cc77549d58f6a336a4e4c9c912460a3c4a849c9939227528d0d0f30bc237628cfccdb097e25628ccc88f23121e5c5ad914522ce17841a18b5b233a0e246da9198a33b14e427b919b88f211ec03a5199a24a13f427d800d00122b0c65587150e221e9c41a87ef0bbe18aa6dac00d001236d41d351978a4600320c6c9a512f626dc4b489c3137a159c0c6519586ae15828c9cba90f3946263cb9188a3231cac39089a0a31f24fc3bd89b6a31b26944db89bd0fda27028c5c053138146265ad888f22fe13dc1c485e10a4a455a853d0a7138134ce4e08d331219450604b9140a30f44dc8c387b71285461e89b84690f6e25128c2cdeb127a1dec4da5183848a46062348d0ca2ff11e423d8072a2fb0d6c2b0517b92f625a44d78855131545e66e0878ca2ef258425f8972a2eb27048b9c0531d4545c61f68427075145be109822120be45b621386eea2d7336c4b9516980ba017c18d516787c60dd41d2516592920bc44805163934a243447889af1bba2d528b0c9270e7626ba8afc929092e236289cc911123e44e446b4d47935223ac49088cd1a8e26128a9d1530e3a1ca4484449f893e0f2a8a9c9bf0e46242a699c053134a26f46998926a1bf1cb42cb4e939b82454c4d1488fa1be004c749888f0afa16a48ac915d001604740ac84fb19ba10340f383a10c86183c30c86c2a2bb095410e915b83c2061a8acc3370672002a447ce9304aa437c00983890bc20e9c5ad83a500be109c5f183ef0aae05640058ac303c20cdc4479157a1e637628a9c9b50c9a26ea447cadf22a6223a8aad0530ead454e38a879d059a13f2500c053134a25544de8a01124d45267e891479382014c87089a49bb337644e15143a20e270a870c8f111062552749c013001e438438a859f074e2d6c02e8e9309ed438686f914707da0fbc8a485a9228633748a590e10015452e11082190c85450e8a1914b02b2002c5618219030e)) (q (ReplayFast.packedGroup 6 0x429c8c5888f23f238ec932488f849e3e047c1924104fa481c447526b99b6211a934c1551c0d499e1618370a4cb462c4d988ed135626e48d18922a4c7247c3278920a4bf28546d1c3071b7d14ce24f8b3f168e186430783ed0b52167c6f98259085a178419b8331046e14cc6d1850f00c2077c16486430c8e1e8c2748aea9b4710b428083890a4a143487883311b46497c9148979131226fc930c4b52425497e8fc925da266496e71d89b311da26ac4dc913b12a14966349849685930b5416482069b470cc41278f811f0609f4447c2c501eb03d42af45338a6a3d5212cc49f085a368c2cf85a90a66452c4478e9b04b1223e009888f181a0564006425984b214cc6d1859f2296127c216925909d22d1c32086470c1e1864361919b03ba493292cc49f1be609642998da30b3e452c5a383e30c1e1864553850d214e0d0c0aa84a70e96491c8fc914ea3fb336c4c54aa789ca190422586c284b314cc6d1859f0b52127c2168aa7111e3a6c12c4aa789ca1e9c32042598a66368c2d4859f093e10b42f091fd111e143c2868061168e37cc1f6860f0c32449c12c847b09d2191c0ee91ca84b301848a58aa72402096292bc93b16fa242212cd14b06420cec6cf8fb304b21c6c7ee84131f5e4956738908318522042553d20106763ecc82f920704ee09fc12980ba84b3096465a8aa70011287e2cf87451b1a287c35691af15a6177a447c479111d492e14f8ad8a48f1c6c6e8825300e147f6299849f08e63d54447c011082a223a7aacb471be60f8c89745339b4616a424f842d1eaa0564923924b231e14cc30685210a46143c286800d00c20864109820723fa417c19e525391e22434928cc1511a514ce6d1924707363d5424f85330c4e0564927c5230a8a427c0064533a496368c923839b06ea127c7aa85a90b3e10b43058533249e1434559524f82b20cf41a1905f0432084c103924d8a1e0182299c1590e9214cc561800d0442177a925c5251ea949268a98754a48f3d5424f8da30b52167c2168b471d36183c30c85250a1a462c2f090a7248247e4922c9c12487431c3aa524189c6148487d825104a647ea91fc71304a2094c67751ff80e647fa7aac49f1eaa004423c8377111d48f68ee89c2a4772df4783cf07120d2ace853918b1566270291bc977130e25942599236a47325e49098988a46f25dc5e98986a46b25dc4678909015e1212919c139027609f2907c079241d48c649780c9117546ee1d8900a9eab368c2d4859f093e10b42f08b471be63a6c1f183ed0c1e18648dd850d1ea948be391872111f53d5621690a7067a44cc8a88f55240e453c82f8277013248ba903c35b0abd3d56853913322a20cf48a78f55240e48be12891faa457061c0395223898612d446151bb8a1a46ea909c72117a546ee2168e9b225e1404190850f237648bc23d80bb1f6648ac8939185244644cc909893b05d62542909d13322a2449c4e99212a45f46848a084ff19ba111403d833b0abe1ea40b9835b06ae1c4c13b80c0a447488c916d22d24533fdc4dc87b712a1488e911922792f2262466d89bea44745443c751bb885a44bc2878061230a14048dd9133244645442338719245245448939029a0521d5a8ddd1270642157c915835b02e60d5c13f922723761ecc4ba88cd1826241a915d185245648b64a989bf0f7226ea915d1871fee4544914c93b136626ac4919225848a3432911d1a1064244cc8a892230676157c1ad817306ae09fc9129227930e248c4848c29119d48968a891271c75488e8c2821904262dfc1035221a02e242a903c2531ea9383e225800c9b47368c24f920709ca383c0ac842d167e283c0098c0d0019367e0ee800b0b0e367a90fc2ed05d623da90ec0a500e1486e4e58dc312a1486656c88d8a42f26b44df8ad911dd48564998aab1291484e3ab893b11da26ac7538922a42310b41d4509f8442427a907c07b0685482e4928953135a28fc477511ba236268439289be911f223c27f51a180f2054466e84fea1ef26844df8c8f1371368e24f850d093e2cfc5ad83891b46468284ec2130442427437790f6a13b084c11090f30a021bbc84e5207893e2d6c59f8011111e11e427f52018296157a84ece931b6b429c3c54da38022223c23c852509fd223e09781510241127e24f8da3240e167c4478e7f060e0c2416580610842191a447c49f240e167c8a58da3111e482c6da8159237e42741cd8838a13b36d46d1849f2416478c84e92009b6b482c24f92070b3e452c2d48da3111e1784028838d1b6a47844238075006600dc20691e31d360fbc30c8e79094e462c853920d99b6212a905d2070b3e368c24f920b0f4e1e94900864309de0b54575520b9b460ce4198849f240e167c8a585a9111e01441c68db5108e01d401a8037104e210c41f840d23c6207c3938e9b0c322f2473c87e91fee0a6c56c52099f0209f2888d1111379481e6d1849f16b636d490092058f4e4272901c61d0c2a1b0a900c6410c8a1c5416c84fc9b6b13dc27d871505b2191a6d1c49f1b6a167c8a5888f0bc2368c0ac8c0d001a00247f3861b0c3200549008797195548060ac80091cf200343d9883923ff002473c8053001a211c29a91f114a9368e24f8db50b3e452c44785e100a23f9c1f783e30c3618648f08da3006620ec25380530f2e472a6d1c47b1b4600228f0c15100e2) (ReplayFast.packedGroup 6 0x23c48f28927053e2ad2975d0a70c1e4ba696189bd13824b9e4d788f11e9e249a730ce61127d4b968c589c11fce1d5254cc47315314b863888e82a533001c94c52ad927e270c4aa91d500dd4a6603c8cdd25324ab41d04e639cc625ea969c52709f54b062a6836c9fcf270438e89c2800f127c00386190b3e478c1d08fe70c82191c213869f225a410a003c49f0b3e001c3078d8d23c60e8496092ad884e44b629384fb028e1572003d2c9093e167c0039244804f104c01350638456081a050c7f310761fa4925883e800f4b4c24f83ed07de4b242cf85e1000e44b405085210e961c6c96190a720c647d2050d0fd093e4b242cf84f9255a44a43a580a10e3544b696983ed07de001c24f92c90b52167c38c847b25c248ac209852322594b8623d8838a55b0e7c956847307c60fbc2d4859f09f244ac2538713013a00cc915d04324554b4e96490a7093e4b0c2cf85e121d2149c29085230e964b4c38d92e123e94b4e23d84ef25624b4a012c413004949168f183a11fce190432392b100ba003c92280790d854b8e0968cb4a5c31c4c1288253248e01cc96952ad88e601e4956853709f143f620990fca457190c652922b0d85001e2938006a5bf260451188c8a5471ec495184faa213258c4668921221230ca96ed2db130e25dc25b88cea5b7488c4b584bd11814b660048115254a018296bc2f112514b5634e87aea5a739e40058cab177e39c458480149b0304b46c052d19366259447689ab130e248c2b683b103154b3e4978917128a0c8c67f52cd92262dd448e52c9846e149496492cb8e221eb2964c52509ee43a48f152c78ada2782962c7191bee45fa513c137144d4b0e8a891d7137d4b068f18fe72562002a8ffc53923fd4afe66e92a30a721eba95ec93b11da26ac4a892bb947e248a95cc94f064624828c6d18d12294ade1228922a56b2ee45f38caca5671cb4131529f812a00ca940c71f12dd46361918942893f4a4c8c6849f0e2a11ec59f83a7074a45c45ad805d00be0fbc32086471fc2491477dc5271df549160909043089613ea24fc49f253e429c88d85e12502462c92252b18c82086c3235281967e4a02957c295055a22e25c3c565170d40760048cab1792002c3f780150cb64072956c0770d864a42952c6b503b2190a8c6c49f07124a9459f83a7074a45c45ad805d07de11ec77d852523194aae3d892a309ed4aa64d08dd513654a9e2ae814702e94a9694f9282a547111466e52a18a46002a94fcb3f16b64a7629284f6a517269438f89c0893f4a2c24f8715167e0e9c1d28b5b00be19043238fe10d3e4a64821529b853e39c294ac5872086190a24fcb3f093d07762c381dd0c8d4a46088811b252a018224fd28b252e184c24f85e116b64a4427b52998a4e43a2946c4f7251a13f294bcea50c4a1a6c60852959c9e01c224fc49f0a4a499277bccf51ded3bee27d8efb02414a2e9459293967e1e5a948c9a5138226bc4788927218e1c7c947c29f17154a360a99140a5174454941c5e107124a0a944c9a1136618ac4df52878d4e3c4a942d11b0ead4a0e88d8dd8a5032d6c27b52659d4a0e8c21684f6a42f06544855115874a127e1f783ed093d3c4e11786ee9c1f0024090449f8a4a2cfc2ab42c9937e23bc492829f242d096690a878f180e2a4a11bc5e1093e10b412c8237222a11e41bb837b1c1e468478985a90736185c3069265249a0b24006852309fe0b5c38d8743249d49d64d48963130a248489b89e911990b26280832d042649e416482e71f020c1c38d91f9228648f43a1878f221949ce15c82789e27096488a8e0f08f246841bd8377046e127c21683890bc249949268f1322ad49c6291844ca4cb11e493a873f24e1445624f842d046e44542cf85a91d35493e4d78969137a249c4c591bb136d445659f849ea13b093c93245338c2e18741d14237893e1434299909d0b52096423c8e0f23420ddc24f842d0a02493c2878061046e429c8c58a7923ae0044287806108f217849399279001a148c27f82d7222a38ea93cc2190426081a939cf811c7529e64bb89b3137229e44df423788f20cdc198927509fe0b641668237040d49b6327894ea49f42742d482590a6611e470791a106ea0ddc24f842d0a1e0184927847909fe0b6416682070dce49ca84ec2590a664274707c37b06ee11e4323914b13be0b6427f81591c1d427624f850d04b214cc23c91a1093e10b41d483ef22e249b41ba83770a020e2488d8e93213a49e48a190a724ff1e2c4e150f7934226cc2b390f6a4fb1d2425252798bc20cdc198912f001a439422686b719c648b493c527b93761ee44a952799d26446c2c8927792de25fc66d89a0a13b427493ac3370a720032938c4ff05ae1c6a937c1df0c8d49b6936850d093d49b624f842d0752184c12c853306ee0dd48b8926f07de0dec23c927124da13fa939c207213e1b74226800ca4db0b5c38d91491f6649b43a5527184b214cc1bb837522e249bc24f837b0712056484e914b13be1a7c006509d82b2450c291909d001949be19b8339001a14e4354844ca34305648d04e5b9cb625fa936c471094d499612a81a6a41314d48978a5118ed362e29c86b31b1544be29a912e911f093c9044533893e37cc12c842d0bc22cfc5a3859f0b520fb430786190a66143c030888f2483452c0ef86430c8e104c361488f8a1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c640038237220a148c29384f11496002a92dd25b137e25e44d689bb13124b9625a89f4a527079c1724b8f8e7235f41d88691159d2b7e4a486551299165e00382370b2e10b459f8b471f02183c30d8619188a047c28693048b2f165c1f783a50b52001c11b92930f12093c56f876709ae2e3a56fc237000e4a4c3c4859707de0e941d0805d0b522ccc2f090fb15be4b9298fc52325a54b962588fd125c943ee29287ad0e2213da2cbc007046e4a4c2f090fb074a45c48b385970c3a185498f52a3823a14ec951531f8f122b7c12780eb254e20e45f186bb24e2426c0f082dd05f2475298ec58300f201dc08e92e10d820b940c185de8b2f43ec1d28597074e017c02e800715be43cc11b92930f12093c953931d263e0be416e932300e607aa991c24f05f20b743c4817d16654c7e3098389047243a4291931f0fd220d43f78c3900294c7e1278583001606e40f0822305ca171c278871aa63b001c11b9293254e4b241d286130f122b7c2f08d8d100e2f8c4059083214e462c41d8847096a4472969c00b22b637dc10886eea4ef13c4172501d907601cc03a80712039165e87d83a700be001c56f9171046e4a4c3c483890bc24b24985931d25a6338c879824f031206940be82dd05f2165c93b52d3800e08dc9498adf0f1243ec1d392d3074a45c4985931d00ba093c98f8f0305f205cc87482dd0176148c13f83650dde086c3625321907648369068846a63f4c2c8a452779fa249da98ecbe310714b4e87d8620a54f04749695277a24e49da87dc007046e4a4c2cf85a921f6185c30692a6a61b0b4c0f092a3224a4c32953cda90f122b7c0759311254d4c6e48a872712494c664e1872712f54c4e8bf81eaa54f17848ea4eeb923a3bac49051d5a47a270c4d789bd11e225544db91d50d262f7a87dc5a9000e08dc949878915be093c96190fb0c1e0e8402e84271666442c58b51af88e616a42cf91af25892c5e2d48e47214e167c00387890bc24a9c2ab912d2316148c8d78b17258a1c6c2e69312a2b7456c00553139072456c84d52c58e224ad496291ee962f4ac458b530d8a76002a885c7451e3943ee003824f046e4a4c98987890c320e8498684270b3e4b242ab851b0a46149c885800b03c20b9427890faa217442c41d531792be12e44c04b179cf62efc58b8e78a61b18649864b33849e0be47778b32a62b1a7486a5313800e2b7c11b92930f124c14313531197c601d4987c64125621b0a986c3a1084e4c2e2928556a60b4b0c2d4824f073e3e0444782dd188a045c2ee80bb03b63bbc41d87e90fe6005441f8ff71e9d4a4e127842116b63e042d482dd188a223c08f85dd03be076c8de4007a2d24a4c0034b878e261d8c985820104f1001e0039169074a185430e93050712178487989a5138626bc5c389bca2d345a4003861b168e1e5a985c7130ec609ea984c8d5148a23ca983c8d511ee28fc4794c47a562009c6235245927e26bc716ce2d11e145a6003861b0c1a185c2d4859f260a08dc74d8b47248a45a2946c2ed182945a68c2805f00ba186c8f18b470c1a16a42cf849f22d24c2430d91e3093e185c2d4859f057209ec946871108f602ec57d80f706de08d41078211030e45fa8b4c05d093e46143069169260e4c268fc930b0e361d0c984530ba3f218348c28473261343b49755307893e317c13e847b25194c1611b80eb000d4c0e4cd88e712960b1c4814ebd92663af449a8c0912714c064a782c7120d4bfe4378924a5fb23ac4a7886f12414bee47292f7929228fc48d4d479a8e241a65ac94b0646247262fc27d04ee0aec05d449f8e3213f47418cb481d71cfc78e4007800e1434003849f01d6183c5a340eb800e127c62f80eb214e18645a352d790de248a075cc5f1382317c003849f168e462c6f9842d0b5217841f192c325ae11cc07592fb0a42417c97b912b094e04e4389809504ee03b405d52fba31638ea97bc473085a14848f38713225503ae96183ed07c637cc2f08ea30a424bdc2538139012a02ec075855ea5f337343c7921f127d4bde23983ed07c637cc290912b094e1c4c13d82c501de157a96bd18b23f94a963ab82b125ed48d64a18cdb128947f68fe897aa1d71a442e04f55a43e4b5c47a4c5f800e37cc2168501093e16a42cf8237071217842928b471eaa4b0c1f183ed0c32317c4df8977130e43ac9148fb325ba2f4a875c977137226fc893850f00c2149428092f91f66157c3d692dd02d61c4c91a90eb20be09f49528d8b001202ea97cc9bf12764b0c280927b9556254262fd1272586149462f8ff71f664b74700875a9fef3fdc93d4c5fa24e4b0c2928c5f1f664b743aa4a938f1e1e2c549864f12722aac4a752f791c2336c46f52f592f6479452a40078f2e001a979c9c1135e23c44b4892713163f9c0f7c29f09722e2a003c49f03de186400391e325914bbe4d788f125db492c49352c988e6148427b4007800e461424f81ef0c164b248c592c325d724fc4db89af124e398c96352998dce0dba894c5230aad42264e08969131612e497245cf9cc612220f7d299000e4b2424f823725da4bac2d483a125de189c3a483a100be01748f192c308e6429c2f0852109f6450472f9129196a12bc00785cf0b9242240f7822323ea4bc613d835f04f94bbe213805d23c64a9e29084fb0aae132c95352ed93824bac8c590a71386) (ReplayFast.packedGroup 6 0x77c0f28061026e292c95f91be9497462c8a98a4a859f095c167839180e60e42617d153231630bc98745c78b52167c94e905501c2001c2cb82370bc24b1473f85c7204e09540f38d4b030d409e8a98525231638cc617c4f3185e0b7a719d1530f123a0c813883b1c6620ba2e3d055258a39fc070859f004e16a494e83a3000e165c11b85e125424c3c27982df25261c4c2e352c58b3e41540708007258a1864982d1e325a713f41698646a58b16a42cf929d20aa0e8c0708597000e08dc2f0862707de0fb41cf9033004e4a8498784f3258a4a4e12a9292a58b171c38982e503be01840998560a57f055c05252a18a764a8c8ff825525414a8e29d8257023e01f48df529da53a165c82a912922a6001c070905d03be13e408e84f708260e8c11b85e10c423dd48c592a305ba2b9484e86dd040d4a8e1c68a4105f6080494b8587254334546fb800a9eeb1a747ba529d800e4154070905d03be167c32185a90b2e44a48a9838d074608dc94e82dd040e095436e883b0fe61fa441f8f4f00294a7682a800701c213dc20984f9023a41740ef859f0c8632942d485972252454c1c685e114820bec575910b0e624a5e751883aa0ab1e5c82a51af84661bba82ad1af20aa4a0a932d1b31d45497616e81e1254147ae3558f12a0ab001c8f58f170746167c2d4905524ba001c07082550e36165c11b85e124ca3904964874aa4cb454c12a871b0e6249240ed82dd05f63f4475189c0a4bb001c070852504aa13dc9248cdd03b601ec88051eb800e03842cf905504aa1c6c1d18597046e46bc8f5879d060e4924290874aa49313dc27c8421022e01828f5d0a722a6167c12a871b0e621784313839f23d6390427e811700c2076c16e82fb24b946be0708237257e4a7282ac0e1000e471472087ed8f123a0c03985252351173614a883e8b8f454c8d743a3800e08dc1d18d8d101617343f685c704aa079c0058a1f823a0b923f6c613252d171e1d187ed0afe03840038237143e49242bf87130b8e1e7482a8641061210840305249a43a20e2894c0e1000e44a482e4a1f87461fb485385cd000e165c2f08b5b143d46be8d7921d84ae1c6a8d7d0a7107620bc3f48d3180a638ca3f6c237100d17361d1857f01c2001c11b85cd04aa34542e38aea8b9b1e5c07083a3000e202c2e6860b1b1a165c11b85e1214e1fb450f842109e634c438982df05ca07dc03081372136055c90e4d31a14e454c8c58aeb185f095c5254a1fa2a6462c3c48a4a8fdb03841d180071016173430590a70b2e454c8c585e1071a292a2e6c2370e8a1ab46988a1e874703842e680070fda184c9328ea51d0617842cb8789185e0e8c02f81ab235d485e1488b92985f0e2441787ef106a1fa42b38c2ea397111c22585de8fdb173407080070b2e0e241d38b5b00be1e2474184f703561fb48d7c523234f09548c4c58322b6459e0dc800aa2530c1c3ce510b83b6061a2e6c60f000e03842cf860b0b52165c8f187891d0613dc2928797220a148c2e651058e26095463e45cda14e454c8c585e10e3617348ad8a4b9c7620ea070c0070b2e0e2423d8a4b162e03845ad910517c6442a88ac23d124236f446b4ff3934a23c47f9890ca21720bc3f790591fe61fa2882d10508f603845258b17074a187441c86bb22ce2d6c8b88719000e08dc95392712136078417284f121d14416525823701d503865258b1708f611cc38a80070bc2186c8f180e117c61904418905910961fa434883b10e72334479640e18f2e038281ac9af205f25a44c5892713d2234a070c715149616a474d842700be01742398b170c360f3c8f18617000e165c11b83890bc240bc07580e09dd7249c11e8d0c81c31aec8a1847321da11cc38c84670e2a4a9c938800b22b607840d68d4b05ca0c7c278855d0aae05cc2588eeb11f2240c47e88b701c223ca775ceeb12e6260c62b88ca9dd747e4775823d0e1a44d42b6898118ae2322817c47b08e620c482c884b002a3bf441a4b178c1a18541d24a4b800e292c58b9115074e017c2cb83a503560fbc5ad9171205e4a9c81a50fba42e23ba81ac7190e2a44a4969502f88f601cc03891a6962f2c5c5258620962f1e5c52583a700be165c1d281ab0c260fbc8b38b5b22e211ec2398007046e178458b918b214e40bc5f19320a05f11ec38c87110e2a31f498e9129258931f6039807500e247ba58bc2372215292e23d859714960fbc58b860b0f2e454c817883b108e20c4413801500a61ecc63e502f962e1e5c305800714960fbc8f184b10b52165c11b85e117c640bc4e090a72316492258bc00714960fbc8f19035046e178423990fb25e5292e23d84730bc2292c305860f0f2e2c5c41d88471062209c425801500a612cc8c44b178b2e292c3cb91530c1e0e84213805d23c6182c2d4847b08e61c640038237071217845f1902f2316429c9538b17235e148c2ac817325ba1d544bb898712122ab4467502f8e321c4438a92a3220a352c817915aa20b1c643888715261a0b940c384f10b961ec2525c5a908f611cc2cb80070bc2449c52591e3220a454c95391cb1076211c417883100e601d442584b321b21d6a8e5c00723c64a9c1d0842700be017423987190e2a165c11b862723960c7c98f8d9ca3971c6416f84f10aad44165258007206b3c5c3134a4b800e0e7c81a861908e6449c23d85e12396)) (q (ReplayFast.packedGroup 6 0x171a752c74520752e4e48a8b931181171e070837708f213f429980111bb604a402e837b07463a9480e85c707de0fb42b045c78712446c2f0852308ca462c2b084b10eaa171a80ec0e106ee0dec1d18ea50712178480e861322454076070853308f20ddc27e80111bb63a9402e83a89eeb014c9424f138a460db4117800c9d4b0ddc2f0839b2592462c97a89c09c6708bc1b64ab5a1222702299c7970a65171e4d989a113721934954453381c20ddc23c84fd022e3a0c11b85330fda14947e891a9045e171c94384270a9a40e41b645c79d4a1494290918b23521fb47e8822f0bc245c437786910b8e0e648db45c78fda46a47e8822f0b8e08dc0309039156a38ca752c5250b520e740308e339fa246a481c8d908a671494299462985e230822e6c2d10e3514ce070837708f213f408b8e830a6618a42e691489baf3e0416e4629822e17346eb86292071375e08b85cd0a46003411b8dd700c218a61cc86289baf075c6c88ab5a13a0b722e6c237073a018455a824f1f02173416e4ab5a31627044e190c723722ad26d0c2fb1b23075c8314ae5832a2f5a417d19f223917360eb91968a6703841bb837b074611e427e81171d0608dc29985cd15ca093c41782f9229120be1bd82dd105e083c2e3482f802620bc0f54ae58b9a03841bb847909fa3a0c1bd83a30a66045c11b8ae50a4600343538d9100be109c789831e9b231734070847906ee3a0c27e811706f60e8c299823715ca148c00686a705a60b4403081fd21f2088a572c013034e0dec1ba8ae500c2109c6c886a70dde083c10882dd0e26177a6c8c013001a07ac0dd82dd0e26472a572c37b105e08b42e38206905f003441781f305ba1c4c56991ca8b9b03841bb847909fa3a0c2998117046e17341278625073201847c082dd03ae07cc006882f887a112c37745cda31603841bb847909fa3a0c1bd83a30a66045c00983890bc2148c0068625073201840d381d7045a081c81c92652511171e0eb821b22da0182299c5e10736148484443a388f23a0c01392b10019038611b800701c20e8c2e387970b9a0e3427b924919b214cc87491c519ba3a9412a910f03b601ec2d4882e8a67001c2108533046e48f441c82fb1a7d17361d1823701d6001c07083a30f2e2b9472087890a36165c1c485e1107209548878521223e186c8bd45c7874603840038597046e0e242e38d9105ce173427b84f9238a4924520842119ba0b4c8878307040214cc03d882f23664404387911325562e3e8a19178905f167c88045cd8f2e001c6c880e10b8e390427e82d1022e3a0c28d82e70746165c11b8389105e443c2e6873f0a7214d40058d651b420e9c1d2805f07de0c7c7e69113057a1dcc5c789729b4332dc8d982e7071245e48894d658b3e1c6a65bc73f19e1173600380e1074636442e38e4109fa0b4411b859705ce20bc88782d3071217842e691232286146c17385e10b3e16a4306861b0e36061c88087430ec608444de890d13861ca48ea836f02e6473c6b28b8f923e260c79c88ca905f39043c48835105e01d441387730e5232dc29a884b171e38cc8bc4d918b8e0e8c07080070b2e08dc3ce8d91238a492412a902c9b230e2472087891d06364429c85351bae09546d0800a9baf178441a882f104e212c3948b8f002a193c6eb8e3380e6183435f8d7c971f178430b861d0c221fbc4188b8f0fe536467208e83196e095492e4cb79c8228822e3c3a301c2001c11b85c715ca0e3427b84f920ba290408e8201196e336639f87ac996f10842998413000e20e42c3918924552b9611b85c7074603ac11b800723e228845ad8007074603842cf861b2609173687f83a28b8f0e8c0708007046e34fc2e385cd071a13dc82e807300ea077c57280eb0d86480c3068ea48b9b08dc1d180eb046e001c69f85cd14431e2441c45cd89e60b7c12b88388b8f08dc0038d3f0f3a0e8c30b80070c3a3a943c487ef0fd218443f983890b2e46cc65e882e87470384003823720aa0e8c2e685c71442417489482fb245928863cb87ed8a4a429a2e3c79f214e171c78e87af09ee1c4c31e82dc8b9b0e8c82a80e1000e08dc2e687ed09f2417489482d305f63dd47e847ed846e001c07090550b9a47c43f68b5b0f1213f4741807305a6191434e91a88fdb08dc00380e120aa0e8c2e6859f0f2e14949698fd1084240e22e6cd3f0b8e0e3482e81df1eea20e22e3cd3f0fda34fc27982df05c2095c0f2863d00e228848d443a3a0aa0e8c07080070b2e08dc2f0929d0b8e47c466c8e33203a32dc3c4883b105e1fcc00a85cd1b2140761c492d3084240cc8f89153204e4a8c80e4e338746171c66c8237000e415494e91f10b2e0e247198789107620bc391879f203938ce82a83a30b8e336411b8007253a47c42cb838909e61e7416f915304ae407266cccd9046e001c82a929d23e2171c07085970bc238ca8f8cbe309e64a4a719ce33196e1e2441d882f104620fa65bc71709e632da719cb5b25a5336682a8007046e336469fc2551a7d33661d185c70c4a0fbc94e905501c2001c11b85e11c661c3c38b82dd05be35d40f2811f10761fbc677805323e23362719c3a30b8e18941f7929d20aa03840038597046e17843ce8e330d3a19042798a209c67454c8c58e33084213cc16f82e104ae077c94b806102e23c0a813d2d309e64a4c01382cf05ca) (ReplayFast.packedGroup 6 0x45c41d483ef0abd16a62cf911b01c210b4507459f81da182c853860f0b52167c27180e1085a14042f091e30742004423c837509fe04bc42c8e5f024229e48c591fd138129e63a48a9890b3018423c84ff00224b0c853926f023a462c42c8a790a662ccc71d4859a4fa132c42c40ed81c2143411b80ed01d63e225adc7432255283e5078b5b071217842878ed700c103b607680e1085a0e9c23c801107520fbc8b88b5b09c613fc2878ff9046e038421680ed074e11e42718f8916b613fc08e8621236e0034897c6ab0f5d3e26070842d01da0e9c23c84e30a1e2d6c27f801107520fbc8b88f891ff304840a3855e9f13038421680ed0a1e01845ad90f3141e0e242f08ed7a4de37626c5c95105e2242207dc743095d03b607d823701d603b26bdc149201903b6070842d09c603b48b4847906ee0e6c07d90e3002208dc27f812f0242018403c8147248a40343b3836b03fa0dba64fc761201903ee070850d01f50fb628785511dae018207dc0ed22d20dd41bb84790022138c070842d0a0208dc27f812f0242018403c8077028e03ec7fc912707da35ec50581f703e60db496185e1245a327a6bdc6bf0f5d0fb6076916906ee138c1ba80fb1ff2449c23c84ff002203840978121028e4b0c1cd8501046e0e242f091c50f5e1b6c36e855f09620fb41b7828d0eb648da687c8e11302260c48b81b31a1d0fb689392d107da35ec3da92389af7250c909894487db4b0c29940fb81da45a41cd8627231603b48b4837708f2138c27f801101c204bc0908147085a0184961839b06ea004c2d4859f0a0208dc2f083ed13be282c36d86dd03ee157c1b68fd101f6327e91385330b2f49ec49d40fb9fa204bc72f92c30a0212bc26587131f1203ec16443ed89fe04bc090807700f210b403081f10d8a0fb42cb8231193e081a2cbd18b25863f444e08533a54a48d21f6c42d025e018472f92c30a02129c257854f09961c4c76a86ef1f123f4416481fd01f709f497c40ed846e03ec07580ec87c71c642758efe81db03b428680e0859f014c4d5873b124503b607d80ed0b3e138c070842d046e17846bd83ef07c60fb41cd912f0b2e449c8de8d8b1ef2143c8ff8061245a49bc27685331dfe095c16751bda37a47fe81c850f00c23d2c7d982dd058607cc1b451bda24e4b0c916925a9be747fc4c140fb8b52167c27180e1085a03ec30d8e9b23c6004423c837509fe04bc030926f1b2214346f94f079cc640d26f9d14316fe47e44d789b7121a398c7754d919f02093c62f4b7f8e863e3a07dc0e10a1a462c07684e301c210b411b85e1214e03ec03081170276314c7b182df0e32095412b84ff237a105420981e51be633bc167c0711e0d03ee076859f09c6038411b8d7b07c60fb41cd82cf0d7603ec22684e909da465a07dc23701c2167c0768d7b07360b3c8a1859700b6429c961918b0b52138c21685010bc2319c5bf922701f63644783811d0a6601c2783ce791b47002c935908296ff450c1cd83ef214e4b0c239912b233e1c4c89981db16fd35ee07686269acb154c1b640fb8f1e1e2c78389b705e249b2076c4e301c210b411b86170c3203b41d087ad00263d8c8db81bd025e047400680610d5608b46bd40ed89c60384216861923c60e84008847906ea13fc097806101da368c92440ed8b52223c1278f83017603ec6b280ed094e1d2a924c0e1085a18648f184e3074211e427f812f00c208dc92492031fa14926961916ea457237c0d98914a40708c481c836d06d205cc16151ffa2d626ca8f8c45b24e133461d88cd0a39b223c12781f51bad471634e89dea36f1aa43d742cfa4de077c27684130a663bfc16782e0a33f00dc01984a6a32f13fc2998eff04ae46f25bfcb7f05b9464e30686150751138e29084e2a32345844d788f1136e468c493518993761c944cf50e9a0720b82271c4e3046e03ac874517b8e7230fa874c0e10a1a43a28b6c86f124d43de67988fb0e562402874d0e901c213941c485e1167e0dec89490f325623762874c4e30c3643a287ac51b22f5438e30b861d0751138e070850d09c52ace10d8217072d151e4af84bf12e1138e8b683890bc21494290918b23121fb427190f521ee336c87144e38bc2038428085210a4a462c8c487ed085a143c030854709c644a4961916d046e0e6c53c8ab3254a48d4115905f06d9327e82f874b193d46268c4916d0a4a4a0a8c4c0e1085a143c03084e3225208b42a286ef07361a9c29285210bc24bca8b6c4e306f6038427292b12251292e8c8928112ed138e0708237000e165c271925f167d138e21684e71ec6138c2f083a70742359430c825704aa1fb4525807123fd14ce12a81db05c90386070847906ee1e5c29984f6a2af02ec65750e98a3643a28a4c44b0d8144a629185270019448e127871aa23f47344a650ff82e6234a87cc24f05f20ae4844453381c20ddc1bd83a3046e14cc07585210a360e242f09157073643a6306917aa13b08541088e72a1130b7410783689b2340e46c880609bb736046ed506385a24274103505592ce25e44d68855131140ee25984b7117d3c4e4ae896f0982231a2e3c71305b914ce070837708f213dc070837708f2004429985c709fa3a0c8c945c78b8e1fb429980e106ee11e4008823709fa3a0c6ed8ba90a4a04a47898fd0a05b0a7c48a501da3164b0c3aa45c78a4a))) (q (q (ReplayFast.packedGroup 6 0x27044788969237244ac4bd524da0ba13ec38c863705c546fe85392e8a33b0bec0fc82dc9dd314045b14e798266157254cc70f1e39115e92680a1000e17842d98457033e2a6419b8331067239e48df838c9cf33b3c4f24a99800e16cc22b819f0342093c9268619014246747c082f9014239e417281eb153245fc20f84fc9cf3047c08e82d31d9e17840de89e50d5601cc11184090dce3ba24f2c2cf195639c473c8bbf0e3a27928cec24f01c20b7408f811703d63b3c030917f00e61c6c20483870e8e0f4222bc0070b66493405089f3233a068c22b81a3001e27cc936833706620b348a98233224a1aa421c86eea4db05ec12a82e5022e04741e19249001614e48db52498d5608bc111519d93e60284100819d10fe3b3c9249153866e0cc419c91529d9f3b3c8ce5153a2a639c45e48e791cf632ac5df8ad9853e2b62924c9f30a4a4922935c29f0eb5499e00581ea947714e451d526593d2204292dc96707622622926c0070b66493492e925aa4bf1aa4377525ba02627cc05081fb04020674557925b10fe0cdc19c8e78a49b001c2d9924d24bb0684809524d8142454c926445784aa0b8c16e8117066e0cc48ac806104661aa422b86eea4b727cc2d484e7249149364f98525202607ec100887f1c22492419b833106722abc6558e7b17922efc56cc7b515b1492616e92358e261eb28b4d25f0f2d409e1838a1481430284617c50d0f2d21fe12b887e8143001c2f080a1246a15e481392431072095c23d811f22d20094987840d185e452c0ac909aa48711e491c4c2f985e3e0416f50278af209545f181e7246e10342098643033a0184361811722964a4a617c025261e105427984ef09ca10348539293204e30ba8b4c257023e477c1c684ff2482452c206841300c245a40045239882a0e1c3208449261d48de5f181e7030e104c321821f0d8548d605090a71fce48d48c589c10bc2490a91ad18b0142429c4e08fe7246e24342f092350e2a15ec2be85a11072283c3ab805f051a3e0a91ad18b0142429c4e08fe7246e243400385e10b6606840cf92350c4d48de2f08757055623c291ad23508f211cc23d920ca46b283c91a91d70ea9283e127811f141e0e3291ac4b1202613e427b811700c2102420f803700620fda913c3b9070d484e80984f8a40711e427c84f7022e102403051ff8a021e2a8fed01309ed477e08f838d1dfe404a8e2d013229d464e17d8d4b2215453e2ae83f10ab5028600380a10af23e2453a909b0a4e15e47c48a75213604748a7824f0b6606840cf919308e613e457584ff081a10540308f6322d220e28a7c5791f1229d484d811d229e4a4c8e2514f9fce0cbc7e8914ea38b16cc2d4c9f30b52068a80ed01d0ea91cce15b8732a2d305548b451bd801239e28c9d19308f211ec03851938e962baa8bad01320b945a609c80a4a25712fc53e501988d2406280ec00b001a002484184b9106129d63508a749aab452c6aa50138a1649327fcc4cb1f653eae43984ae8ffb003470387fc9f13104c34f864081431864050851b1382148473189af12d22d844c54f6f865a38ca768c8d3056a1d6a767c40f00e93256207800c9533346468f4a0f89fe108c7c080e1988a0b8c10c81ea814318642f092f301c23f44050838d0c32001c2f084732592283c27c8873022e047454c8471095d2a66439870f0b66035c0c484a709622a640d0819f00c2102441c4a99a586462c7d58ece81c302841c692c30c3217840708a991b3a118422d8ce5022e01848fa81a116652a6607080a1071a186400385e108e64b2427c8117023a283c768824f153232545994ed1a59221cc2398f6f095e129406184b1203a25dc47689651212233c154803b1da13dbe961918b0e1e16cc0c48e3b1d9f25dc47689091246233c5d6c291047a2cea507c4cb1d9d0386050838d258618648c580070bc22eb40708a0f049e3b5c809871b0b6611e40cf883a9daf1d5495291de81c30e34961918b0e1e1c442d984f709f2045c07081a1033e01842048843254a20ea5d6c0a1071a186400385e108e64b2427c8873022e0474507824f153212bc571c59f0e352a6638785b30342067c0308405081201cc41d919f0fd212c42658bad102129e64d688ef137e254c271c2b115b10f0e100831e814318642f080a11fa24bcc285850f00c2001c2398a9908e6142c81c850f00c21c3c38985b3033a06844f98a7924060b8c196811f09da0f0c8cf40a18a16143c03092c30c32178427180a123ea093c0d08f831dde2ccc26d811f18ce3bfc22d92068143142c2878061000e11cc0508a999532093c0d091e71666047c63380951ede13fa54cc4730a16143c030861914f2129455f887309fe047c2cf871b05ae480a53cc50b0a1e018411890390aa2132c93340a188e6142c81c850f00c21c3c38985b3033a06844f9920305c60cb408f84ed01420f0e1e1838689c7178430c92f30bc2001c30c850b0a1e01842718473141e3e0412781a10e3609f42bd857d253e12bc4398ae3006d283e2f080e090b311cc27f811f03b6075c01b83c387860fba2d4c20105c1167e2bd857d0065138e38785b3034203869619174800f038421680ed2326001a11bc2b9195d001e11b80ed09c6001c3a287ac87df11e4006811d09fd001e070850d09c603842cf85a9000e10b423c837709fe04bc0088121028e) (ReplayFast.packedGroup 6 0x26842b28337067246f43548a3b1eca1c3c4bb8ced136619543b985e10b221e2c1ca850126a22592676c41322d64a0c4fd482f9212362c7b544e5859202847ed8fab130e25dc2349127149624ec4d589a10aca13944178ced2162248c122901b0cce3f72272c2c901423f6c7d5898712ee11a48938a4b127626ac4d08565124609149c48ced0f4e139480dccb91365139610c901b09ca1f629c4d37b01414e1e34e86671fba1ea29b8c565105d45ae5e28f889fb70b244df911b127626ac4d0856501423eac893898712ee11a43bb8c0793c2248a417c5e10f5e1a442de8923036623b2164c2c9165e028416485251f56014c2f0882f08c644742588fb325b90b2602980a10bc20b247d59371270e301c4b7894912fe27544d14c07a2d602841649371270e292c7d58fdb0bc218949a88501227e301c9a3c979096a262244ec89d268e22228b5c0a11f563f6c02985e122d54e1e5798a151dd94e16005800d0fdd4e0e029916a85930284164852526f714349bd538192e225ac7ab8956a6ff01e403d86a906761eba9bece0f001a2cda9bdd37b0e220cfa9bdc7a90daa1e5a9bccc9508310b267ed80a1223646149bc93510a020964164535188c614948a7930b09aa4dec38884f902524d429bdca3b1e1e01740948ce4a6f302847d5882fa23620ba7d5c52508e62b543a393670a6a482451d86ab098e1ff229ac53502aa054427f8747250a3eaa9bbc5250a1e4dd60b8855ca6db0cdc68a8072802f487c00b4fdda6da28543cb482f80a6178441743a38b0a10541d14b738e2a047c5b9887e9fb73f747ed93738bc2014c71d53719fb6114e0298452a6df190c38b82e4a6db016c34e870f200207dc3cc536b8d3a149423187a90dde1c3c6db53698e2609e2924c33324914d9e29a8c76a6cb0cd429d87ae968b11e45a2536381a200ca98ec1a524653f7652580a10d3a1784292931f1eca33f47ee931d0c4933f63708bc50cd6143c67e91c5025213e27eec69d0a4a1ea43878f6518ee1ebc7ee914b0c8610549b2936309f14d9694882d906754d8e9698053202607cc3778463105d4d860ef928b02bf282c41c41418282057a9afc50d1765063e2b2818ea6ab27f42898a130f35063e532818f0b214a2e0ef887ea47f047c03a52218a221e5a82cc40508120f4a7eacfd51fa53b460f381869d8748844a94d35826204cc13c4c2f8e2634d491f40a1985e02843104c7b8a1611742ab4c2f985e028494589c1231623c42f08c7b218e1d6a63dc29f124d30be6178b2f26be31ec49f89c3014226944e08ec3121a0bb411f935511e13b0e61790130462142c82f897b01424a2c4e0918b0bc21894478846320b23b0c0b98ed09d8725ec761837098f731ec9afc97b185e028494589c12316178431288f1229e118c0b990591da143fe5aa88f098f730bc285901312f608c481c8c2f01424a2c4e0918b0c4a23c4231905918f60a3415a90ff06e1451e33491de830306940c0817d266d416625884c320b130be8a38c2f26bd31d663a8556a6bf2eac8a3510b84aa442a8a3cfd10142451a9aec25505c530be2868c2f26b71b8473c8abca6b3086416f5357880a4d5c2194f95845e1a847ca4bcf89ee2f3c27d53578daa11329aac195055627da9a9c54b02e641129a8c463229e155c0a384d502e94d3e81c832d06d94d3600780baa69714347765349925e08fc47e5347810e020444883b107b54d1681c932087270e4c383808ea63f118498f5343872a18aa67ed0130aae15740b7812919fa136a9a0c5871f124d040054a8b83122a2a9a0c6a125294cfe0b98370a67b161420a8a5ea67719ac5e29339822e404c73c924ca3bf10345f14fa584ae477c7d28008a66f3ee42068646a66b161420a8f8914ea0fba999c11709fd3ee61278fb900c14be638a84e924dd47b623092f8905f20bc8f68754a66329a43cd4537823e095c8ef8aa905ca14dc0f280089a2b161c12a8d14a65f2f8c69f932d881a40e2995c25723bd489e2c28415244d4ca61278f81264139ee0048e7aa64f29a43ce5325a0be0daa991c6a1045e0cb47ca836ca6430b7c16e811726094c7e334800725f12d162c28b44a63b118c986866b1da94c36030817123894c160ef8060a5f319a420692f58a1610ca979c02f005a16fa976c50d0fb14ba614f891a956307d455852d38a1a412a968c9cd11ad4b160b9849ca57f051c955c12902e94a9623184c70aad42b64728a4512353b8e8568ee311814a7602f90669d4724ac25f892c88a7178475140a188a62cb44e089af08a603b44aa929d137a4aac2bc866d014216cc73f92a4a5574a74954c9bd0bc24642952d017121939fe95281a1142a39fa952c2010cda15e40cf8a69081a3f82951c0790a4e3392950c8e9123e21bc4a6529d88a646fe33b8c2e88a7114c8df52398af2105491c805109fe04bc6f3516ba2d6260a94bc5a70cde3df2944c8eb249626a2943d263053e23ac32788e8a50b12bc1f484a8a50704bc27f528190e649ee27b84ff0a1e397a936c8fb052a245282ccfb311a53b6e14e82868fcb416464387f28f8b3cb4643883e883b1f143f2841c88a718642f0926d24f63b6c7e8441d87b20f6c20e84529db725a44788fe71382462c97989271db60a7c46984c50eb549ee4d788f11fce4bb44e045a591b20a7c48740ed8b4a03b2936c6192316)) (q (ReplayFast.packedGroup 6 0x237c0f78956a477266c4b88b6512bd460e230850b1b3946064fd9185013a02842f0811b25863dac814918124761ecc4c489792306249291dc053130a4706490897511d6468e25a926aa30324e43d9893ca05326c43d989b49f1338ec9b24f6b93521ecc4d64c079ed62e2a4fdd1851366301c4fd4edb85222422603c0a11f56261c89389ab127625dc96184690ada301a4fdc9b3135624ec8c280a1124609144bb92c3023646044c3411b8e8e40a43d4409d813a23b416489b9023626cc4d585e112460b3c8d1459781923b6a08dd1c1013a24ec4d5811b165a254495d88ec82370274050811b0e22165c35986b5237a162495e459782363d94050411b823602744df91c10af203b449d82c90142165c35986b5237a189c4768ffb12464e3c2d9890903120a445364597823647042bc809d0592028431383e91f124d948de411ba38203b404e80a113f61acc35a91bd0b2e014427c84f702360444206883b00c2067472449fb813a25444df91c10af224ec05092c30b2e01444fd84f909ee1034037864b2475165e961809d137e14042cb52a181960a1291dd291247646f2229c333066a46f204ec2c901420274229913297bf24e446c8bdf12514a562228418a44f4bf44d4520da542269a899c50d153238ec8e1871108f62eac3d68ba9226632fa8e1c50d067d44ce22284fa9ef3260434989849cff01e48e14453813a0b24310866d0af203b42d98e7f245e02741648621165a15e433680ed0b6639fc2294da38a1a453c54c86b30d6a383c27d8ae38c5e1e5a54cc50d1eca0cfa3abc5e123b10356942875701aa381a4e2c05313891d5e913803325091d565df83231ce114ce4968021125d0276164913323820b2431392c31b46028454c8e3b15c602747bc80530bc21d543ab84b125ba0a347d9817307e63e5a04ec0530bc202742398532813b1784906874701394836029853295c74b0c9b94a9981423d9405082c92382368c8c2862725864dcc0768a990f5e1ea49b2870f15c61404906901295c713e48a7914106ae0d6c9b44a9981424b0c02985e115321d1c2994a9981420b248e08da30c4e4b0c9b980530bc214cc04ec4c715324a14617809d15c547162248445070e01d2814ccbb197e2b5271dc07900ee1afa6d1c0a120521ad48e085790592189c1f492c301da014c2f091c50e221d1c6d18ffb271a38ec2d951c5814240a435a91c10af20b2431383e9258603b42f092951b464e448e28ffb9bce18bc2878ffaa38b11e423d80710d6a15e42d98b97033a191c206806102ca47129c8c053271a392471dc1a11c75368e029800d0012368a9c7c5790b662e5c0d08647081a4c32814d1c1205215e4076807709ca169c6f386710a1e04449c6805109f61c6423d8637220201c2814c0a1238215e4164862707d24b0c07680530bc24e3c38887132722169c6f3850f09f2450481453918af216cc320864309ca103420a81f52476484a9c7c7a901410fa63598413242a404c1f44d978d66365a9c6d0131f8e13da7fdc11109f532ee2248ffa813b027465d92d989fe108c27c52958af211cc91392850e36381c0a780d5006613fc0bf862f0b65168638b85a104ed13962bc84e4a4774a5496c8072a433067c038520d8e3a1e2c3259287241a16ca90ac41314bd48360d0923b243224d20f8ce490b6607c410351c1859218828b4c129179d3de63a38f790f59454e2098dae9ef308842398535250a29447fd8e06946b014c7388a35177d0c6e50881f706353c9690a878b0f1e39a432d82eb129d3abe004800b1e4a1fba6c3c333066a32aa1f4c45900f211348928bcf07d2470254cc4730e8e0ef46c349e580ba10c45e7445792f226245f6890a8593028429280a105923abc54c89e522a6115c2bc869d0cca3de28a9c2c90c3227944b289ab01423eac4c383b112460b3c47686a914763d943878ced136615b40c54f799ef24cd432191bd03ce4df2757c0a10a4a3aba76bced7135540763558f8986661eba76bc2cf25ad3abe4f289ab01420b240768eaf136615b430c896511da3eac89389870762062c4914eaf8d3a3f743d749e5859202847578a990a4a279254cc67722d127961648eaf014218642f092c31f123b5c22bc9e508ae19e434386d518ce045c3d787a922a645643898f811df1279605085e10e1e15ec2be8a9919e24df4198800913c93b5e2f080a10592186475792c300a61aa480e87af06623b5a80ecfab01413e2602985790d3a19947bc93350c863e240f3920d203a4df619c932b00e14836239874714621ff27c4c5791f113abe0508525059246fc164861901da02842f0920d0f5a1c3c3d786d50db61b742d992c30f5e1aa434e86ab0e8e1c449c59013271a4df41008eaea71b014c76b538b89f21574707c1470252383a906c0a1059203b47ee92c31f56014c30c85e127160cd4199937908f211ec824920ca6f34df46ce84f708c2116c9bc537da026143c285867b04622abc9be538b9f56014c30c85e11dad4e260a5833aa6e310140305351884613fa941c92d24562ae448a501b9cfa0bb47ef4fdd8d3a19947ed473580a6178439a41f18afa07c27edc579229613963218b970b650b26272934b014214941644f6b850216fa164c2c909ca26844d580a1059e3dac19893709ed70b2405082cf135626849b882c9014213944df911b1356) (ReplayFast.packedGroup 6 0x4a3a7a0cf4112554bde3bb8d70802f196c00b87b723562d5446d52eb80121fba954cf2912554a763158982802f196c00b5285934a1594981527b81aa270c923c93f134a23c4493890d052236aa6e5c9751b96267a5c3cb871349490e218868e94d706540578a6a88af115c468523992f6262c5f688d2a43326144ba8bed119946668d989a321f629926e7c57d1b9d457e0d08b19200a16ca865c73f19b21ea47d5ce7f197d363e15c8fcc8f8b4bec49945518d2626da07dca3f1249035607d809d0e7e0354076861f0f8a03ac3d48cbf1c7610fc2228e7f19da4ddc15c8ac120be01845e785a1034215446c785b29eaf303c47447c581f6027439f80d50c3603b42bc903f01d61ea435a86b307a22d143e2833b1ff6491c2d9847b24311f1639f83451ece16243e2800b0012420c40888470fd620c2648c46918652d6e005919881f703ec30f92a88ffb417c69a836a89cb26c42b6928e81f7027406a861b01da187c27285790e8611cc7d59239248e1c6c26890c116b203ea272c09d0c3e035430d80ed09ca1ff46f38b5b1e0d321e49791311ead1f1648887c505722e7e1288b9e96b70aec26b80b902de432a272c09d0af2186c02080ed0e221c4c3b1876124724a7494b85b3033e3f84209840d09ca018403b80731a6a02dc08a8f97148b036c05247fd8af216cc92181a1033e3f8420984e522fe321c03944e58d86139206aca4516b6035229accd9023631dc29a8d0504421ff25adc473013a1d0c30f8623166f13349428639994e322a11cd29f195d08de1ca896881ab291430f809d0bc203547298c9081ab188c239809d0e86133425283b9077a30bc9428b5b1ba21c6c93d80d5037a4a7c31c863f046e0cf4111823903f607f413e4a45813a178459b89a31312159439c89c30e7e1ea434888ef148a249259bc61f22be1a140038b37208b027439f80eb0f5238ec65f8a51087e188c82b84d320892e1e879897b12d20e546ec4b378c3e457c04e85e10c46324426982b9158231ec3888713261a417c02d8b8704ee07ec1b48371241e05cc0b580bb2282004459b515f813a457c49992eb170a4bea975c61f1266027431188e525d64bda9bcc77710ba256467e8912a6e71624006800b00120054418885d108d4dae42e8968a607196c4bd8b5f12d14bf602e805f081a142c9c68bcea2bf43cc30f809d0bc2188c26992fd0e7e03ac56087a921e21a4435a833b0296453c2809303127239a48af53038aca1ddc947865b25fe1e2c3db894519fa244297fc8df092e250a97ec09d0c3e188c92292eb89a60ae45608c7b0e1e1c4c986905f04ee066c0fa820303f6282c321864706d20dc441c8221082605ac00452bba44a249294cc73f19b21ea43598d86a51f23ac5228920970b1cfc66c87a906660cd43598b6580124e12545d3031269187e04e8a8b0c3e2bd44d74a8b813a185c30f8af5134a15944e18725127e18744b488f10bc225ec98f903f23ca2a2c5c2890c9517398c876897b134a15944788a8b16c94a3614e8cfea50308fc946523b91c2251447e82a3047e3082910c8df11f60b1c4a14a8b8572417c545521791be245491588fb242e23028e8c61d00820af40b984d70212157c7cb81552531470628780bea34712cc25d88c0a30305cc26b81091f2e05541b54a8b872a299c5458488a2db05ec01a4ecb9d9623826d1c3b117492d968b689548c3f178404e861d0c2e187c81f90f319c6368c4ac8989130625ac5b2897ea07f1d0c2648fab88e62afc94084a49b47123c876918521e64baa676c07900ba142c2028bce8e1724f447792ff12a5187e04e873f0f521aac3488a3b1f56336430b861d0c3e185c87986db0d561a4467191850c3a1784878833b0296157c26b8da31c9233b43858f1d12563d5e8e8890e9e3b091448d8f57122539268798ce3134e48ec4d64da3a1e21a446874ceda1e21c3423491311286245443788de8c3f0cd40f7d0f11792420c0058009001a20c47a087ee813b02840f7809d270e14346d1861f13f719b43cb43e98d66114a04ec09d13f648b40f780a10bc233b4076903f07d246042298f1d0f5e1c4435a8e4923794606961922d059e2e2c78e87af15aa1c4435a8e49210646046554e49a71a05ac724918383f608041b651818f66470281fc9fb0c4d33f61228d7099db27ec3104b8b86660cd46c3800b001200343d9801487d31acc1f48a7d8e1e1ea24fdc0a103de1a747b287af19fa27ec0038fdb0c4927ee34e8f650f521c3c67687af19fa118c9b5914b03e3404c9c541ef83de02840f891328b4b1a0491041f181424dec0f7c0a1013a27ec8c08fab00a6178496181ef03e2239c4b88981234624720f8d2c303e21ed453e85a5128929f653e89110b4b4b142d24a7d8b4a4b144e68943096a2e2a2d2ce0125ba2e2a0f7c9fb0bc202848c08fab258607bc0f8c9ad268e249494788ee83df02844fd91811f56014c0f788e712e2257c48e9317053e29f20f7c9fb258617840f79177123e4a3c47441efa58627ec2f081ef0b4a3a8c5c541ef93f602743da92c3014246047d591850bc207c44a281ef122107c605089fb2302189407692c31f56014c8c285e1203a460c95d86910dba1b6c36a8d9d202607c477b8d0f03de2454234903e83e3417c0d081f0a57740747b2936526f149ae029870c83df15b402982451776)))) (q (q (q (ReplayFast.packedGroup 6 0x5c4c48e3913853c7612289249ae31ce46b84e4989a61dc47a3889a9c73005c4d689a3013a1cfc3d486910ed2134c653cf2912cd2e1623987431683132442ec4a9194e3e3a00bc0170c531d0c264809d0ed1005e31490f3013a005c42e899b168225fc4ae83b1133e17b439c928518822e144ce4b419c72269242ec017013a217449a893f125e1cfc3d48e390d224aa242ec85d0c52005c5a0895f135217e478e8e48a05f135c7124f1d935e1cfc07587a90b120ccc3598bc89683027471c89ae90bb005c31490f3013a3c7471b885d0ee20af493a92850e7e03ac3d48333240e10fc9b9485d9c6e43c404e84d724ea40bc39f87a90d222a0c77b938125ee21745a04f1d802e027426987710572491c71cc4d30ee20af47d1873f01d62d2c2c483331ed2481c1fd8459001a2cfa00bc0171b671f144cd4017813a005c49a893f125e1cfc3d486911e5224ac591c4d310df332449f40178c5243cc6d990f1164621bc31490f3013a38e426b80169c7343c49bc92749b6726a45e3894a802f1dc415d8017229d2c8e269809d0ed21cfc922486f8c5243cc496896f12ea2f1c4a14629a1e602749ca828d1c7218a47a682b9057a2a8477b886f126624046d988c690df3bdc4378b2311ea236445d880d12552c8e59188fd244e2382591c77721e235c2437d399120518a604e8aa1272a38e4146886f126644c4494890f16460aec47a8ef70c522362591c92f126a027445d89e91256134c44d486fa72a0a34437894b123a260419182451e22232415d8a8a90df43c45918949123621bc4724b23a1e64e5471c8b23207e25141758f1d057648ea78ec09d1136256478e898aa07f1ddc8788e39207e0aec77b8d709e8f118c24e855701fa3d1a81fc09d199240bc44dc4630abe155c09a817500f2226a591d0f1272a38e426984d716462d048178f1d8bce0e5457a929c9647134c3bb84d7205e43cc52786911ae22c8c78e4e3992e238e47a682b9057a245477b873b242e40fc4b54e39925a02749ce8e39125a4dec4b7892d057648829cec4c909ae4dea9cdc9e9121d4e66464895f11ce2036154880ca72f1c4497e5395813a4e546af89aea72b1dc426b84c909a6357c817ce63205d4e4e4f48926a7230e5462b4f1586463c529c2c28f052622f29bdc9431182463448a896b1e2b091478a4e69926a24b4499892b1cd22192986c20100c104ae04b812b01754bfe5f688baa4a710c421486f2a44f0bb461051bb861a04e49b4515f8bea2392576cbed15da22fa7d0c90311f63e844804dcb9b9626a28a7d2271271419e47090579b7a260a602cc05002211ec94a84fe8b43080c3cc409d813a16842868bab0b4a1e5c3368aa51eaf04b40998ce509f610e42ae4e5592ae1cbc47c4cd19b7e169453445a1813a16842868bab0f2e4d6c1028bcf1a260c64344812d026613ec2ae8413229e11925e7cbab0a1a39545488a43085644b45e747e591e236f44db461f92d2398c5fe45a1813a14d62868bab0f2e29a4212842b225a279206ad2d316520ae472a830f15ae413450a90570133080c802809904ed027606a89ad126a187c4d4809d0bc2334439f85a112060bb43f2861b0a6a239c4c08f5701d60c843d486910442419c4d3864f092e252c7b3891d18522322833c6b3179216244a590458f6e30727abc29112391f96668809d01d61cfc3d482210d2203544d6861f1352266c32d85a1120617844738497129616245e48dbd0d66269a2d0ccd1013a1cfc06a89ad0c3e26a42f08f5701da186c29a88e701d61ea434882210fca269c65f864f19da10fc24b894b05723d9c9bb905f00c216848af90670133026405d47e58af21acc5e483d11ff62d142d9819f0fc93d5e04e8cd101aa26b44b88727126a187c4d4899b0cb603ac7ab8685000e41127abc73f0f5208843598bc9066a2f044a54cd181aa26ba61fc29d1e212cde037894a94db23747ab88e081ab187c04e8b370c36494c29a873f0bc21ea434890f101aa259c477898919a2249206ac61f013a2cdc30d92530a6a03548788ef701d61cfc3d482210d2247e42f08a6d230a432c35f8e3b09ca30fc7b38445087e4ddc5e7850123ee343c8dd82ed2619343e8788d0ea37717846438bed25fe22fa643c957122a46ec4b94a6d813a186c29a80eb0e7e1ea411080ed0d660f445a28a6d12563f7c643814b09ae4032536c0eb0e7e1ea435993850af23bdc11083210c360bb49bd833b1ff6052c2d9900d0312135c53688e111ae30a445a4a6d94da4e3e14882a911714dee39f85891ece002c004937b10214e1647a88d511e63ebc51f88f6987f23744708c3f11d14bfe2f08c15076231044654d379a6e4bfa9bdc847182a1fa2083ce070012041a929d253013a2cdc30d903ea4a7270c06a809d166e186c020861f24a64a3c92252539dee2434929930ca4a349444785253a4a625ea986cc8712554a3e26b8173057a403403c8f96a4a70bb4929527b8046243259bc61f013a49ec39f928f08e62cdc29ac473013a1cfc29a528f81aa3bdc93d91b30c3e0274878928f1376268c477892512160a440d9930d2532392a986cdbd13694a3e04e8ef71d7a1ddc947896f123625fc2348d0d133a2e143e2528f813a3af48788ef70bc24a3c32d930d0cb615948788777177623f45aa88e0a61b23ec981cb5511bd4a3e2b2873f1796) (ReplayFast.packedGroup 6 0x13540b4855a99bf337c49d456f847e3dfc6b84267802e26ac04e92df0ac615942b689a11366099c7e88fdb2459099e00b89ab25be15942b8856f127626fc3bb895112ee1cbc97189b905de027c4df877704ce141c621426785d208fc43388a91042099a971c01713564b7c2b689b30aca26842b1809d1fb62702133c72f0f9a01343de87cb0156098c13382a3007d3f6e332869d0f5e1ba43208fdb08c6478a96fc017127644ae4df8777047e261c4bb84690e5e449c386510588c613549854cfd8e5633f274fc5711d3d0f9e3a383e6960f0ac45834d5384ae44126a8c71f1aa11e563ca8d529f9f18647e75003861a400a027c255009d439e2f790e6a147014c89544e188d61382682c7471a09177e35693670afe201c56487470f5214fc5dc82190c92452c2128ac31f96177a579caf317aa412a5a7d0a3169d4ab6356873f0f5214942bf852f0f5605645618e7317720864324914b084a3f2a67ec73d19f93c9e2fc8f269d3f1cf474f46298e5e18a20c7c72d031d0f9e26383e68b1b014c2c64d718e5635c2950c73d25413e9608f8fa49df74a9c77d4ee780a63b9a955c05b267128068488a00952737ac54942599bd6096294ec29717d14a661548b3a9eb7014c7ad52858a9a4d4a8e8d1d1205d464e791935aa20b1c5c8825089865a4222070c24f01c1455612a919287db142c1f650e180a64552830c05321c12c2e0298b0aa063079c8184d518e7635423cac79520c13dde31b8f76a023017c80850098e8e4022801c05b2005013e0f3804e8cc31cb43304ef9849e3be24ecc05313b132360298c8c9d9b1cbc7664eaf801a3aba7fdc5271ff52e2e5c58ff6a1f30cb487c50198e7240628e6c05f239947860ac91e09d431d0c75049d580a6275288ec0532239456e12a915a836315b40d84c6b8bee31aa270c77509c1062e39d818a9fe3004c7f8501f8c26407a455c05311553dee0298f7a95fb014c57e4d7780a635da609c053182530be38c8c2ea4a31ad49b652218cfe3b52705c7471c152ba60298ae893df1d244f746998e1e1a627ddc5771f753b762f28edc99b7014c66d4fc38e8a3f0a54dc74315353c362318f0c90ef014c43b488380a6220a6a2c5871a892dde0298b76a43f014c537521980a61d6a3acc0530eb129560298a5493b7014c4ed4b858a422e1254cc5251531272612d89c8a18b14ac8624fc980f63f2273ac7451ce90b4616892e29f8b093c7e24f21828e3c825f9c37717e53c8e1028f229eff1dec4d9938713810d46041808506a139ae3368e6a990f0e245e94017813a005c6438f7f1b62143429a8bab0f2e0cfc68989fd0e2204b4099876909f61574269841308c9484e38a847914b146464d791910bde23c28fbd2df1239474e4608f151229468678a8926a03710943444af78e862bda7bfc0171eaf143429a8bab0f2e08145e78d131eae0c62643c01725da005c59792d30a1a2eac3cb8d13157a04cc096855d08b6339200bc09d1542005a576c73b050907b60f685f50bda23aa0f6c9630bde237200bc017013a07b457682b9205e2a0c3b8870f0e221c4c2698c8720be142c27b91e31d0f10942d64c8784ee09e40d0812b24252c6e0cf8f7e962b10b42d64aeda3f207b477b8aed135a25e44c4892508d246844e14aed813a40bc77b8b15013a40bc8788aed163624d447a890f11760a4c06488d917b306cc4574b1b921a02744bd8ef705da40bc9284aed9d0e02748178ef70e7e03ac2c487a90ed21dac190833306b6134c58d8aed0d663ebc4088cb31ce12bb634891d30eee32fc8fb843f17b243c490c8c8717da2324465856d15d9321e64389709d0f02748178ef71d0e2c564b5892f122e23f446182ed16293a1e04e901b205e25ec4868f0711a6134c2318e8717d9406e8178ef70e7e03ac2c4901d0ed628ec0058009203600341468faf10223cec42351a1a532461468689b499ff259c8d0892483db07b4385c989135a1ce438541ed802e33fc0f692449cdb3c1c556c4d705761dc20f6c73f01d61ea41108e6d03da0cea314c0af096e2ab4314825e99ff33fc9225217a47a4ab267fccff1cda005a865c55d255613ea736c09d0e7e1da426980eb0f520884865833b0af23fec2d685af23c639b267fd1f919fe005a746c5790cca16b42d791e31d1933fe04e9221248e43b46e68ef719fe485c49a89711296240c48e921f1d9a11a414787f911921c3406184d70ac6098c3b480a70e224bdc9544cff925e245c4a288fd06460a3c67f52179dee485c3878711253a4aa46a690cf25ee4a144948943117a244447b921f26e70a4c79d52f789ae0104081816f02d21a1c09085ad0022478c5a384f6a5531c4438784f909fe404c8f1867b0b594a76388870f0cca4bf42d685af074227cc50552178ed6485c3b452859dee373449f921f250a4a744798ecd11714a762348f151672232a942c8fb122a230406487f8a48f134c23187690abe155c387889b02de404c52d8687244f07ec3795221813a1cfc664876b242f135c15f51a193d223428a7c5790cca16b42d791e30342067c7f0503f83122e627c7c19f14b13d1e9588e6d972e191a71cc1b303a118a60c48e6c83db336439f809d0ed6293c35486ab15ea06fc31487150e3211ec23c8071033e296c0f681868c5305448d084f909fe108c20c857b0e3609b42d840178c52)) (q (ReplayFast.packedGroup 6 0x4c42a02c3910e322a9c02883a10af24fdc27d841308ca50141a0914b19de379c099855909ae3c1aa02c57925264ca477f82e50c6e28621c8c051071a15e487e84f920ba2e0457582db0ce20e42a01d24103be500679182e2a7ff16c410185ac970f26bc5c38e371349409e08e9027254d30ae1738c2a9d5b052c03c91451d5a1562615c955137a30ac4d253fd84ae2baa67fc98919fe26b29fdd333023a4cac9498070a66701dc03c9332a7ef4fdc78353f9823a4a9c27c92a323c61c5474353f789ae01e40b4900ca04f156420f92a29e1314345d5902717660c24819842b148615742ab92a709ae05d24ffc9af11e23c2448648a180ba016c347481b84ae047c00480a519de04dc4ff47cf9036217c45087cea7eb204c42b88990f9d4fce218868aa7e300dc01984aea7df13343a18473094a12a41de83b91d0a11cc8cf929f0a6e0cb47d253ed9216249411e890b124a23441498b3aa7d71e545d940fb81f624f29ebc9ad134615949eb53e9849e317c9acc11719dd2e062be8b8099df4d64171459f8952129406883b90b3e2e0467753e78de61ba410a82329d430e141c08ea0a487490c32253e58a262af2639c23d18e54f8e4bc89a312ce0e5488953e18caa2412750c4731d4213fa742c2551d094f5e2f38a6688e311cc25284a927ae0ef423853d588e61294254887327a90a9611e82a495ef0aec57b53df83da26a4473860712bd11c62388ef589fe3bd427c47e58fca26929eec28f052e23523f2c90d0fca26f25c8c28f17214f6e09b80c0a7b3095c12a8838a7af11cc25284a906fa4f5623884fea7a708040d553d188e6129443984f6a79f081418f53cd840a29229e5c2011aa94d569aa9026a7931c443b553c795620b729e2c413233613f29e1c2e71acd388e486892711e208f47114aa7a7862a9a987c1171bcd2a9e2bc866f081a2a9c8cd930ea78719bc8ef53c18e7e32dc51d93a121054ece873899ca4b317bc92c5147a76626ba869c24f0b0e079c9de90d30d3e002c08e82e3228e3e029dfc11f0e2a2dcc92184fea77b1a840f290d2a6fb4944005915926f94eee55881a5040221fa921c40d1f01292634792431491399e33c8d268fe715f42bd8e67002a20d43f490e70fe54ede02e93b6a77316bc2d8842f1b224ede02d868a9da315e4127819f1da14ed602d81a114b54ece4de89b7124e439c47853b18ada4d6a623c2bb275d2a9e2bc866f081a4ac49878c47154e2d7427f811f26214ebe1278f811f0609e40d080b900c14eb63378fb8a75716cc00385aea7533bfc0f553a78c2e3a429d2c32507694e8e08b82e4a74314ec9cfc3390f5916966df85a52065409e3cb90270f314e7619c937ca4a3494412b811f00f94df608e929326f94bae19b915906720034975537d80ee14ec999937ca72f0cdc19c8bbea66710541f752518d6a07949288585082a1922228c58508a145ae209933322d5453e20a81e700e11ff6269861b0ee10d0e00b85270a460ae42928617272e1dc48a7854b0a920d0c117836f04421bc21a1c6c506861ff206ac0170a4a03544d7538186e2084c1b540d581aa43cc9c090ed1cc62694493856513c13e5e26b8f96a733349446c53978c3a4e5626984630ee23d747c94e2d9c5a005a9c0c77713854d0e4d28969268626da9bcc0170a4a24329a9c1b30b2d0fa63d683e90f513a462bc8e908ffb185c15c8a830dd21c4c33c87fd0d0d03565968db101a94bde4638a23123503ee4a980fb11dd099e1338bbb0a4a27025ddc2671776149428d89af12f615944c589a526a64656269861b24ad38b629292449bb718742318b110de616bc00581fb03452eee1338525135e099c2928bbb127d33ce42a892a9777099c29290ed047e4bdc28687970f3608147168b2d1b622cbc5488cf3231e406c217842b12f6376c5dd8959130a25fc5ff89829bb7148c2698561232a0d843b68711250a13f41e980111bb5495e92b8768a6db0afc3b8535b8bda27b29a9c85512d14ce62698f02a5ef099c29289c30a4a1ddc12d897b23f208fc4c590ed17754bb6269846325c73e8c7c952df82e60af426b80411f2d495e01c8770a477255416388f0962318742318b10a2570af43b550dd9306420c665c33319953b2615e84d91ed93ae639f8d97866642c266fc009001a337a418c009001a002c4184cdf8016211a65cc5790cca452a5e7c2e9247527ee30e84d91991099e26e809d002e26ac49d823f04ce27ec2b185650ada26844d98eb9137e0bb465c8bcf214e248c66f81731b2e156c2ae805109aa43742d6866f1d92119427b8f27887e3d925e7c017013a26ac13389fb197213742b289a10ada3ae44df89b30ac6270449d82ed12ee1cbc12d8923179e3c9a6cbc50f2026379c6cb8453230616ba793c2ed047e337e4bb9373119d32e62b2856d1366268449d84dd1d7226fc176823f12ee096c65c92c51d1932e64678c1511d92f3e0b9893b0eee1e3492b864b0a02365c2ad855d08a6135423293970f5927ee1338017127644ac2b7cbcf1651099e00b89ab04ce14342b785650ada27ec4d0456f84ce143400b893b047e261c4bb84690e5e449c2b789a1197227ee4fd89b2997332e449d456f84ce143400b893b12a20ba411f898712ee11a439789ab224e15bc4dc8cdf1366270454c86910d6a1acc79391bd12ca3dfc76688ce9eff) (ReplayFast.packedGroup 6 0x1b948098171022e289c09e437b8c2e340c1bd85ae817b1bc437482310cf21a1c809903902e2045c09e855d0ac20dac95180bd1fea3854291881a8447013c78b8819149a01dc8f6824f04461a8410d822105ba3e04230850b1ad2146c73685e120a9088e0278f17149a47b440c82230432084c1d483d10bc2438c4e150d39f020b34791842509f50f469de90d3263e16147c0887f00e50ea66b086eb1f023ee443f805b22ad088e03d83d121923e0423082230a3639b42f083a920ab4154871d34312f543261278c4505ba045c08f8ab118bd3c1e8af899a98031c4c38781e515b50ea60f2931f0752438c9b7811f18010ea63348bc50752045c8648c00844701dc6b4901303ae08b437782231e46352c0de4c019a2a2d140394a4d9032013c6008f0723da093c52686db249a0d049958d690a16143c7c093c71b21493636a80070db601e49f483d10d8a052c869931f168a15747c080712516404a526c04f103247b46008f07149a118422d86e121363e04127811d249a0b8c28790131562077c6338c5e949b093c99a8a4d06824cac9fc8d690dde142c287901322af080c6c84a4d849e01e4526814b0aba157c285850f2026135c3b38c671b22066c8ab4a4d823a093c9fc8c451dfe0b943778303202629349535335a1a64c7c99d8f8126521bbc99a834104664a2c038524d823a0e3495392a309f2453c38a8642a3db013c78b881927c625ec4aa89a5124e243447882f127ba08f46104d69a80a35a28f0cd6d149a004c0058f9d879e47c2600c51b0a46149c6004f079032013c78b8f0728220d0403c811d1f3a1b1499990d3074a478403891ed20263e049454f9d849e423c2308f8105c63e740fc9013249a1a32a08c04f1e0e2ab412788191e2e4cac9fc941127d21fac22d8d930d3e35a46d3901301764732a08c24f1ac21bac7c093290d1a369c1018c5e9e0f50447835417929625144a08f29129150564c489ad194e268aa09c8111cf62d944188cdf101a39f2a08c4d7281f1dc4a04c0390ed14fe611981f303fa0b729f4c07927f61b1297cd013240543d63888f6309f12dae230854f254500e601c890c961f262c49392f91219206602786171032148c29390f50fd62dac58780590426086456886eb0cf63ee2587d3e9022e04ac34391cd00c211845878ad0a7d3093c62282e51f02083c5684b6b8a4e185c15f936d0ed615245b580592553084c37850f59032149c291851b009e185c26b8aad0ed23a34387871118022dac02c82130de22b4437585450d0e045c27e91e308323ce60098e3096d71c4c3878f171e72045c52d83c316d53ce638987110e1e3c14172850f03c213f48f18e309803420c4188cdf096630026a6c97b1316249c79c88d29033013c30b90f5103201ec22d8341265635346b4850b0a1e404c343940b1b260afc0f981fd0b8e1daa6b4c55d257e05d427c81331ad1206602790f527f2353495487eb1032142c287901318ce502a40cc38d10324fa40cf81a1281150361c681e103ae5026901807290333e04181846110311fae841883119be2f2473887eb10214aa66a686171e2e0afc84d936d0ed61c3c38887132552045c3438a5b0b5a0f0c4f991e305ba13dc2a7909e9a9b010430b8f1709ae2ab43b4870f0e221c4c9548117219e35343438a5b020616b41e189f323c60b7427b80590682084c2a986f0a7f34e9c33291e3266a2d1c1d084610aae135c86550f58c2e01e403b811d25521da487a93f90d8a143c2a786870dd143d69d3933327f6478c5a391449803300466f437b86f60e82600d083106230045e4404f809e43d2a03c0d5127d43d687a8016845708ac9a74f97857a05cc7cb540382620dc29fbc1710279460615e9180a6e715e40ef8de70c8d4c3e26b86230ed1013e87a804ea5f330a4469526585724da2927c17309ae156a91bd3ff0b5a10940305153857a05cc26b8104809f013c9275135935e3bae4db8eeb12190e4689a89ed12ad013e0278f09072248dc285901320724a2c932832f065a426c8a987150b0e501a8a9cc2b22a54996809928b1a7e0f8ca0352378722013c1c68051107248dc197832d2136104c6158a56a46f0e3402892f910712e1e11e93728723013c2bc8aa716e601441d08b87082611942ae8557072205c43b093ff00c10e465b98b8708262a9c020928f0722119c38c9345065e0cb48418e71106249945e44b8780a20e342bc9311261e13ea5b9caa70af2143c8098de703be490493784ed21d1013e78493f716e650245c387130e221c3c027850b2026077c91b805906824904a018f771b5d48de389870f26423d8c79184ed0c8d013e1c684f721fa4174a03800b009e35541009236a8133c245b993f70e1e1c443899409249d502e0d08d90a81350241a0914b0ce245d2a04caa726564c8499491d510724a4c08b8de707863a6a8eac41500a2404c791926e96e74fdc78491d5170e2dcc38a871908f211ec41c81e725f201641a08649206213d467752f99a2a30ae34892f896e7270c742940704ae0e3438d850118562dcaa03c8390b0a1054028850b075236bc5a291c507a14be64d7898b12d23ca44d2524fa7be493a8ead2f91e124f7c8ea540589ae155a97cc579280a143c8098de725f249bc0ef92411702104c276841526de4cac03986c2a80b15e41c680510722501408b84f51bce))) (q (q (ReplayFast.packedGroup 6 0x13242548b7f1a021da43b693d110e6185c80984ff10b24f54077855f08b61b8437385a320c61c6a027c0430a42005c3a18473099212a45bf890d009e0ee48a380c308e63a1441c9161124e14dc0689385047a31a2027c0430a42005c78491f9009e48f4264874327a2140405e91431d2649fa05ec0430a42005c2398b7f10e613fc08f874309924f448098859009e0eac742883922c23a843248691135e25a479a89a4809f11cc2908b7f09921d0c5c0804f0b3e0ee423893fd006d013e23987430a422dfc26493d110e6143c8099373228d010e3a6804f00862eec716937905721ff4a034043809e134c05e80431eda3b2430e846305724bb42918f4d240e0f42021c0bd009e010c1278da905f20ae487c90730ffa0dc413c8ab102e604ac1714043817a4d7c02784d300860cbc196815f2136148c22c8557240e404c3b687710e1e1784513864b24823a4a0afc32d065e134c3fe91a9065a0cbc9038f6908b22dcc006800b001239ec5e480150bde47ea021c0bd009e134c9f5845102be1a1402185230a4e426c44d87130d762a9c0038763211240e428584330ac241649424aa789a640bc97146bb88ba153481c822b26b20182021c0bd009e134c9f5845102be1a1435d932b18f640e444d870f0e2643d416e811d022e010c03091551b4220e4526909a913702f402784d327d611440af8e93171e1da20afc0bd009e4fac22880d5154e148c84d81e502be192c44d8b8f8bc2289a0afcadd265e057a553c04f017a226c2f084d327d611449958c7b20724d1469f883918ba192c513d111233226b244dc4d3205e1da47d187110e264d14285845d21fa3e4a228c0bd009e134c30d902f0ed23e8c389845107a2148c2938f9308ba153481c836d05ba083c0f9926687a3134c30d87690e261c3c63d903921ea0f4416e8117073627cc030919d1d3511465539344817b013c26980bd0c3a118c5138451272a2ab4291889a944f27fc293920088a3013c26980bd0c3a1da4389870f0ee2118c228861d248e148c2938ddb0cf61a1c8098117267204cc16f49ff80b24aa41a044519c92148c7c9936d01fa4ce428584e71ec502f605e8451228e4d5451389ff171e3e04347805b2516455a5c7c50b081a4a9c3c480590682295c10c88390b0a19224ffc24f13fe161c2c28839023e4efc29185272136016410c924319dd289e2bc8aa713fe19c48098fb903ca18dc953834093ff452c92089ff266e0d04809847b229e4a9a228c0bd049e289c86482e7060a3e0491e89c321e62e3c285923d081a1e24615864b137a25544d288f11a4a1a4468a883900a211446009128985710343c491df074620e2513c0bd228e2a9c99449ffa29649041a090130a4e417205ec0bd064243b44d78955124e24345c188f090ff33bc43f825500e502f605e8a27017a14343cb864b13fd293622c83b7192a49c2513d111138502f602784d30c3602f49b647f3a7b633ba2aac57b0afa01d21a1d3b7279d035629393fa817b1694027861b09a602f41a1807b144e03540088257023e33bc77f82e5063e017480984190aa903563f98c2b04aa078416e82e501aa045c9e785ae944f01ec2bc81e5144e087c5268c2b15bb095c56e4a4d949a34fa615ce31073601ca513c1e50af22b6c12b8a26949b095406a915a944f07942bc8d150c9238c41bb80728687134c30d85a5017a06fc84d8e650a461c3c388871326560d0c553909b2642148c20990fd23aa3c8c995931086871fcc5138a4d07a20e6c1cf85ab068601d21e8c5b11c6227cc1e84a4d8b5a16bc1cd89f327b20b72513ca270b6216b49db83c2944f0e6c1cf93d900ea03542d78343a2161a2a06ac9f327460f0a05ec527023a4fec0b4932b204e1fcc80983e3232e4ffa027c74d009e02f45dd80171c5a4de428d834301aa088e497893519e624b205ec04f044602f41278da905f20ae413c8a27149a2c960958ad195620b8a526c0412301289e15c8a27065e0be46d48ccd25be067c0d087110256404c07084fd23c64e9a513c2f913f20dac2e3c173025502f6111804f017a0cbc1968a271036171a513c61725be289c22d8523079e11141b28d930cf61a1c80981711005289e1d48cde879f116c29186f104620d74809855c8753204484188311cfa39c473d80c9096e02bc14990a4817b013c11183a9017a30ac1e7481b964a3c1c4ae43cf809e088c1d480bd079e17842e3c9af1316368c4b4455583c20b4c98984fc879f08bc6b086f120724d3c2aa854d0aa61da4a0685c6817b08bc30b80bd15a2086c81c934f05ba05c438986871ac61da21d4c04f0752088c1e78c2a903325fc4ae899b12360dcc47243cf8c2e3a34362845b0a4611141b28ad11b2640e46ab868686cb08c4809855d09ee0d949e443a9809e3c5c11180bd00820ea42f0881b144e0dec99580d91a5a504c1e78da723c2206481c82dd04aa01d464a91f107562e9240cc05f0a1620621e7c45b1daa001c80992030aba0f3c0b8935700c1289e8e885271f2d206e020931f20724d148c087170e320dec8b593fb28250ea605e8f17205e0dec99583a901b234b4a09845b0de21ba411890130d1a206690184051f390ea61bd93fb2826116c99d86e886f7148c2939412817b185c8178e8d017a118481c83a90dd60dec11889f303460f4612a82dc8753118481c867b0d0e) (ReplayFast.packedGroup 6 0x52c15f855d0a163e0216dc0170e82035430881d718d2319c01a92f9171e0b6c1f7837d10b10b6e3088741045a0b6c59e4859802e1d0406a861118d217542ed86a709d32b4c38d42db8a9e1da20ebc6110e821a6c71f818122ea4be423988588303077c335864281ab005c06a81810026075c23982db1482183430a83cb161e002c8d390f927a613a2587c2550026003c03b832f0d821aea520c741144e21663b484d307950b6e0eb84730302095400980d5002e0b6c30a83cb10b213a48d38077023a1b0417181831ce513a612a817b02fa13a4739485985ce005c16d8f0901aa18343b1ce9321e648f48a1878d13850b6e0c0825501aa005c3a082db0ec6469c03b811d0d820b8c0c185d68ec709540bd817d0bae13a661582dc85b7075c00b874108e6060400980d5144e0f2c269876f001e3c2416d90f309d23e0418182711eba142c22e91a71df633741ff44e99d260b9c1468741247a09548a193d3234e01dc36086e106421e346d142db89a6004c0078f09002e15541a185af0b5a06741e183df202604cc2ac41d799e6060606a80170e8231ec78480d5002e13a430686850e822e0c63381a718fa060497c8da105f647bc08e81d683033c2491e80170e8203546338c7d09d218345c181a70d0a3a4c8799143030221644e181d7023a0b6c8f791ff240613dc103837d2139075e3a08c6718fa18345c181a71e121a1427f84f906fa404c3b181d724f20b820c0cf09247a005c06a860d21e6450c17388590302290242cca53002d0606280818089d3035478480170e8231a45138c67006e2e3c1ba837d0a02404c1f784ff09d24ffc7848685002e1d042eb82152026075c6348b8310b2069c1034859802e1d0403b82d10e3513a60eb8b8323f2450c1088e310d0a069c1038da105ce48f40c0c78f1385035600b874101aa003c00984e90c2a2dcc23983cb0302002c35892b48303005c06a84e916e611cc30a860d195a079c12a800f023a0b8c81885cb161e061c8698301030113a600b8f0901aa32b40f382550e8221642398c65065e047417182e71b2213a46b190d323be3e026b1d23d002e1d046328321001e2c3c269876f051a368c6b1890c9b4726ec4778c1d12a52c3e0a581550642010458784d71d5a470408144e9802e1d046568c65029611cc009800f01da3fec2698be30b5e16b4274817b0ab20f7c2ed4d9183ce09543a08cad18ca0474171814b08e6004c52b85d50bae40c427483cb02f62cc42698d6987be1562656d3fb1135216667980d59fd2005c42c86150c1a17847848741017a45d45c1846500b603546c880bf195a35a4358909522a6504a6c8c38d25160024791880a9ad332b434886b119562efc0068e7b1d5e125c00a4cad995a10546d740d5a2ea016c00b8b8300ee4ccc06a80711f4a052c06084d70abd216678480170e8231a405e91751ad231949958859006a19c420a800d0d6236ba6b4c0170e8231a4999921d00e1358e4de895511e2269432d8c1e98cf047c633838c9a5b01746d24c978826325a679c255221e005a64bc6af14ad32560ed82e298cf4d446334c7b88f211ec63e4c6988f211ec01a4c658b3e2b0c52885d698bb33bc7d24c2b84421b02602c47b24392eee4bd896911e226941ca8b351bb100d601a80370bb52e3e27b84f9023a167c1be8036807b0efc01e49eb878a27aa5c1c24f14a52e0616b8d4b207210cc21f843b0ba92dce12a910e968b003400593f0954f240411e891a82bf25ec4b4815f1219216699593fb10160034005803710b1289e2ed85d5043e1b0244dcd150d62002a42cd0ab25691fae1dd8ff08ec71b047b046e18bae06e40c18a1f20411aee3a08e73256a060c50f459f8bb632942ea45558c1a15dc3a093b9033e31f229bc3bb07362d12076c577079603b452c4451888a11042ea42d78bae11242ed40eda2da176a027c4fb19ca10847434017809e149400b80eb06721cfc3d48a510d223cac78480ed09a61da43b6861b0c3a07bc22c86b30aae157c342850f000e05d407e83f683df0ce419b9159272e00345b28009195639ec00a865b192d03b60278525002e1cfc3d4869101d60ce419b8b8501da07bc51d93c110622d947948bc883df013c29280171e1203b4879873f0f521a4407583391e562e1498782d703de1acc222843f19c63a4c865850b0a1e30146c881891036164c40c41ef86720cdc0f742d78a4a1ea4348833908a21acc222843f1d26432ca0b94150a023e846e587b718c903b60278525002e1cfc0758b8505ae03b451d861708a2135c66442d7809e149400b80eb06720cdc39f8f2b0f522e1423887eb088a10fc86582d70a16143c809847b281511c615d8a6281db013c29280171e1203ac19c873f1e561ea45c280ed09ae11443598445087e432c80982d70e3211e48cd84eb168e06740ed8f3706860b8a16bc4ff023e0b5c2aa871a88a30ce419b832124aa39f2076c525170a03ac87883370e7e3cac3d4876901da06fc228843f0aae404c2388715233606748854471888a2e0427f811f0aaa4712228c339066e0c8473e93971ce22f245c18e7a87a310ec2af415f934a23c440688d2817b017c285905c809f010c3a185210992005c0278d5927aa4fbc238404f8086148400b874308e62dfc05e804f049e1c6c1c09147049e1c6c6e893bf107102f63a1852108e6)) (q (ReplayFast.packedGroup 6 0x212e2b6818a9073002400680148eab1d547ef47ff929625144a088db06e6244229cc539158d1fce1b983b10e0e30ca1f1c61107c514ee29d833519b11e4e1e5859e8f13296471881a300be0e823b1c92b1272181c46c46e188a20df42cf46bb872a3752279c92f125a44c44878cc5117513c63588648806b00f401a833901d500d601e80170e8200d43088cb714760f8e3519020806b00d401e833101d50e9619b8ea485a30cdc7e14035807a005c3a092ad0a4a03ac3d48ac71e120cdc3489159272e32ac0068009106a005432787b7006a18341684035807a03ac00b8525158e4e5c19b8f0919561edc8ac800d255a002441a864f0e821ea434880350aee0b469758d251cf500f600b8007007a16042c1857f074a04740ac82d0874b005c1d28611007a15dc00387410ed2134c26b84f115060f8c1bd44f1802e1d0400383a50c220d4c29189ff09e2002456e820f167913c600b84f100790e962798017007a15dc2c187170e2a001c28d85210a460e9430a80411f2e036c35d811f277600240528da90fe51aee2c18581216e3d4442545cd86821012279c0070a46005c01e871709e2047c0048cef002e00f42bb857f05ce1d8c286903314861e22278c5830b0220e21d2c017007a15fc2c18581000e148429183a5079613c45618c2b0bb113c627890210bb201cc10b8adc89e3452410d8add00e50e9600b87410ffd00f6003852700790b4603b807104ae101201ec0170e82001c1688611074a00f2275cb5100150e9610383e300160e921f1c6a7045e2cf46b0854d269d0b460038527007a001c16884eb09e211cc23d84790e32005c3a0852307c613cc306861522fe00c47cb94131b520be456844eb807a0b440038017170636c43a085210a460f8c306861509d601047cb941287c7148c632859f1136148c1f183a485a3001c00b874105a21c6423c847b08e613c463e852309e50b4601e8017000e14845c182d10c1a18540208f9702bd0b4600380170e82081c8f78c6501aa0b4438c927685a3005c5b980170e82001c1038c6523de035456e83650b3e00f401b837d05a20db42a5876885a3005c3a0803d2072142c2e684fc807b001c00b8741007a184410382d116a2149c00542d1802e00f400385270e8218441038c6505a200d400480d515b90b463a08611040e0034353836506a61bc2103c4470896175201ec007002e1d0401e8c05040e004c12a910f1a5e13c4279807702b24a4c36086e11e5e1aea103c0170e82081c60282d108f24d5463e42d1840e001c29382d08aab26f44d285f912d10b469aa80170e82301438d8c7d0a1a2eac81982d108ab102427e4207807a001c00b8741040e1c6423c847309e21154279807702b20b9494981830d823cc2279c741001607841728c6504421854274c3cb17cd1156103803d000e005c3a0917f18d2178430684e8840f005c5b98017040e18342f0803d000e1d0422a84e909d7202c35881e50c9213cc20a93cd10fd13a6293912900122efc5dc8cab1cf600543488eaf092d115600b82070c1a2e0c48689c3228648f474989f112a910169d482e4840f005c5c1803d000e1d04293859f18ca0e941f180d5040e2b7401b83751c610f8e35881e50c922b7420a8036874b149c89480090069081e00b8741007a001c2938c650b3e2e0c8fc91ef01aa2b7401b837506fa0d940d386851d26450c003923d002e1d044e1878b22f2140417384fd040e045c030835308650d9610a82110bad0d4e2a48768868726940ebcbff12d1035610b821b0bad03062a18768807b001c00b874100f6472c274807b00f21c648cd84f10f25001e00b8741000e1c542c085830afe15dc01e86110ed2134c26b80c115060354633807300e2504a06ac0750d4a0f3c99540c18afe160c2c0871503ae184403d86a508b6423a01ec017000e15fc2bb85830b021c5c38a80d503ae005c03c89eb00ea047c1c693bb0a1e2cfc6d4803d00824a3c0608a4481ab005c003857f0b06160438a80d503af319c41c40d5802e001c2c1858100f201ec03a83412655001e00b874101aa001c30886a508b6114437886e903fe404c2ae855709f6135c1b292be800f005c06a81d700f23c240038013148211cc1a183530c1a185458b868500823e5c1d2840502be36a40be819b1f710e9612a850b202613ac81c8c9486a7095400980170e820b5c3b5876902f6060c2699213074a1a141f1835306b2081c1719013022e101403043e385ae05ec228915520262e021a1ca41000e004c00b80d503ae01ec03c8f090686183458b868507c615542028f8106824322202c40508a9155600b80d500f201ec0038a4107c63c240eb83430c1a1a140098b1704aa0d042aa8b6b27a6061c16984fb088211147394b6b84aa0b7416f81db022e13d422a80608aab2dac6a543e3a0260d041f14343800e004c007801701aa075c03d80791e121d0416b817b0682352c5b58555068616ba5b5c2e70ec52c3e07e8fa2948333cc003461f92f6476c30f49eb87922dfa01ec4590079001e00b80d52336075c784874114821834342800713d6354c38d4a41802e035403d874110b306ec16b43efa0762f4a16dcb9312d5075e64b84130d5e48548cd91fc81ab005c3a080d50c22075c16d801304aa2d44005811d1dea11cc3b5876909a6135c5b583cb0bb6060c17182e506a6) (ReplayFast.packedGroup 6 0x328c29c91c30f5a046c9d08a150b4a4e5c41c8e7120c62d92272c19f0b5d0b461588afc823714948ed811b05a226cc4d5892309ca26e4355901d0f5e254419b893b147e23b2272c48d137e1dcc96189770a4a41644c3846923b626ac2b68923224e1b1c91683330f5a1ebc389821b09ca278449d44e58ada0b7417c8c25121112362928a99238608843d642d1823614948ed9059224e0b4404e848d0efe45443d987b513ee1394355901d0f5e25344888943128a084c2b684b50de2118c4a085f10762301c80c44e58a4a476c08d848d0efe1ecc4fb9059224e01ec5c587af0d2247bc27249f793524074679448d8a4a476c168809d20b212344fb8c670d56407454c87af124a4d1c4a9821305361bc423189670be24b0c90c4c678a4a44cc4dd49f7935a26a43558a98891b0b4408d852523b6416403d86c70f7244cc4a992c31ed62e2c49293470bd61ebc10a9219051a0a841b7817311a10b4608d852520b201ec19b87ad0f5e1c3c388871323861aac10d8c6705ba48b4173903905f20bec28592f909ee01cc20f8df70aae36740c484d505a21ecc4908907047a0a544fb42d1a7da25e208dc52523b64164893811b22a20b446f5848d12ee26cc4c389ab124624ec23492c6a0b32b541108c76891b149408d877f22a20b448ed809d23aa47b42469059203a261466d91ef8be623aa82cc77f180a1aac3d782130de2118c82c84bf096a25628f6c96b12ea1aac80e87af1f86084c25c86f108c6255a246c971130226a448e84b5203a12344a551d58a4a476c08d877f22a20b443638c0506661ebc34891d50bd647b466d8d0ea3db454448a91e19e9e237a011c5eb0c9e008c897c9dd19b644ba011c92d004623ea8eac971130240f648e84b520ba1d62168c11b22a2149419b87ad0f5e1c4c355821b05ba0b9c16889b31ace26e2168c525066e1ebc10d87ad0e260b74388811b22a20b4481c82f90a1613dc20f8557096240f28b5d16b12e940f6708875885a3149419b87af0d562b5408d915105a225d44a78921130a0a6c25a91b085a3149419b87af04361eb438982dd15aa476c16885eb27864e0a168c971130224744a584b50fb5046e29291db05a240f496189bf02361aac80e936721a7434c4c4411b935a149408d91d4a3b71d1435c87a8a07b149454c903d0d7244ca168c525066e1eb43d78ad5238626fc961852505a226b435591d59376472e9a389f4a3871c4429291c2a38324544e78b08a18315dc8604d5380a616ea602cc05130a25144c48917130217ac5844c05a33212d46a98c050ebe24448d4c90f24c601ba3afc4b50ebd469e38793aaa33324544a189cf1f6944de2f992189eb3178490c477ba26e24e44d8899f0ef63d627d2cfa513093bd69cc89329a6f34dc4bc4c5fa466317a73bc37d079504860048ef51cee00240908418a32f3c444a25181a6f624b28bfc67b0dd945ae4668ae9120d457e2bb860b0ba930d648a8971128625bc14d8c349d0b11cc0aa81511d0a28f25a2c00916893ab6209870f0e2248543248ead001e07a2449c6971125455e0c181ba998f1d1466351558faa44fa8a9c9250042453e14f88eea25f245c14a88fca22316b49ff93f2a1c7160c65750d39fe225e2864c11726e142de0cf8c68942b0cc417f87ad0f321c4c8ce8a15176542ae1d88cd4a13b07d40f54893836e224a02ac02f0056015442850898c06181446e48398672456441c5081816a0b12831c29b13b53b4e6e389b91e0e267a6e3cdc71da623b25c7c99f0bfa258a5c0cb8f170225927ffc0111ffd3ef62bb8fbca0bb0a7c473503d994640f25c7c5f7171d3ffe1dc8ffea0b329543ac85f325a13fc64928ff112a541568a084f893a30a6c4e8503d8d560b248978f6504261bac9f2833ea07715dc81e50318c1a15dc2cf502794aa403e2f98e7a9fe30a6c0104fe9852a00827e1c94312f22adc48a4fb998fa257c7dbc5fd13352f3e5e788fc9f4b1cf44904f9d8e5628e27b4c92b17fe24ca7b0c2e717312f4e3cd8bd30f2d337666e895f0c0626a27a8c9c713893bf64b5897512ae3bf44b84e859d0a13fa79bc7d523b13cd635186130bb13cc643c8ebb10e93cbe1988f4b26893c2697d899a9e0f17fc4754efb91de196c4754ec79e46403a757c9a3159e26b2459c98911a2242c49282ad11653ab603c84131ced3a864e489cb12113a369578fb7116d3a1e4fa8bc89d0b11041be8ef4881338ec0a887b0824301742048071024139b60cf8f369c93439c4764e2d9376241c17689389c2b0df46f14ddb936a159c4d14dd9920e17dc4804dd19f460fe26e5c71f0bee44fa6d7c5810b0601ca6d2c4b12361368e19986b50f5d36869ce91bc9b23259c4c48acd1345358e02884f709f210340888bc52521354e4d689f513753016602891c9a97252c4d6806f126933ce840894a99bb17ac2f88962995b27d44d8419d8afa06742d74c7d8bca17c44ae4c7b954a01843ce82010b5d30164a58ab713592f4e68e8ec6977315dc2288cdd0b5a4edc91b4b93a0a61d625c7c60312b92e0e4e58758970317e44d04b7f937617dc4d14b738b02160c0384b6ba5d223925a8c9b3134219544df4b178bfa17fc46e48a7832a229a56ec3bb07e92b46127888f060207d41714a4586fa3722520c3cb0ba928762c0871a93ff1a8c527489b85e21e3a43fc0a71439)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x260c48f834d053e23a21a6c835069a3ac43a289a712e612d489b88e8869b247c4b984b5175107c608d834d0b4a07c48418981122e25142b693650d2223841f6c5f3174d07c60fa85250b4a046c1a680ff0efe46148a888430e22048457784571be60cd40b5936516120fb40f884b513c248642f988d693c315b425a846900a648642f989e111b10fb62d2891d20ba046c1a685a5123a2c240fa852501fe454404e88430e2204843bf8aef08ae37cc0b583350e1e461462c8ce311ce428c4af846327164ddc2af901314b608041f64c59926a0914234926a9613046c0fa852501fe45441a685a510861c44090877f15de115c6f9891512e22c2462c8e0f053e237a707d151243137ce577877f19e6250c48884b5139a37ae90c8b338be6236a577c52510861c440908aef16660cd47c4816b26ca00840f8c28d06de1b7c11881f082431494006800b02412cce2928cdf1f122ccc62cd2db09724b144ab4b3392e244fc584c5f311bd2bbe4a18911139a0082421c77f0f521eb427286910d7e0c8425a8aef16123ac47ef8bc91ce209144218f11243220442f892c510612c261908cf3177e24a4488814b048a2ccc3a8905322f62c22599cf11243222f42f88b09893a2502577c7ad15de3ac45e48e71249639ea577cbbf1296052c0109053093a336c2f889408b4b046c1a687450b4a2b468418eb11289169608d874509ca14943d680ff0efe1ea43518b8b22a212d42d28eb11ce21d64421c29f1cf5169625a8911139a1d62272ccdf1d62250a1a6c0ff03ea454408d85a50a4a1dfc1a287b5180a13944b5892f122e0bac191829b0f6a0d345bb8ab702ba230c25f849d12b11396292877f068a1ed46028843096a13943d687111072243c48e8ad11c1e336c5c985f1093a244a272c5250efe0d143da8c051086027478d8839121e446456887151e5a01bc32584e51bfd2b463da852518b213e2421ccdf1f864b6c25c8169093a255a2d2c0ff0f6a07d48a885250e8a1ea435185a51ffa24ba2d2c0ff03ea169429287450f521a8c25a87b522a22adc8d445a58a4a1d143d486a312ea2454584860511bd07d608d8525142a07d4239874715aa169463b41f5942a03fc3bf8053023614940fa88350a72269c421894d06621ebc3549029136217ac6f9484383ea247c07f89731072260a0fac0ff22a2046c2928deb1dd22ccc0fa83311e961eb43d7932b0e1e1c443548445141e25d44c284f705f6140416e81db238a0e2493041f5823603fc8a88ee9166607d480c877f245233cc4a1894508b628ec35484b50e22210c507805f059a252476e828d2206272a507c52515dd210e4a184b508d21aa451d845b0a4a210c507838d1396404c76e82cd1291283e51d871112861494421838d023e283c280850b14662b42421c6a91476116c4a18a150a4a210c76792f9149a1404166894109060e544a44b33a03228545e4908319be39c4004800b177e12d41988f4b080a045c5998e7d052a403c90c4b3385f22ccc84e82dc83eb3ba408d80ff22a237ac80c8525204e3fc44ba8985129e12d41988f4b0f5a1ebc38884451ea213dc28590132072467416e81f5234d409e08d80ff203228545e4908319be12d48134ee9823603fc8a88deb203228543da8ee91fe225d44c2883912413fc629282c908b628ec35486e90de21c440ff90130aba13dc27c812926e13ba68418cdf107239c232bc6570cb201326f5d0190a4a28543d98deb1fe2432419887ad0f5e1c442228ee909ed43263d990638d8e46644a292e512953fc680c83450f661b1c8cc90470536245c25a8ff0a08f00848234deb8f661b1c35f8deb06621eba80cca150a4a1d1429c87ad2106337c738800d0012002c19884b5156e210a41ac00d0012002c41a4ff193ea24726f5ccdf210639c43af8bc899cb25cc25a898298cf0a348d84ba9956e253241cc4b5156d03fe08d852501fe11cc3a38ad518ee3a142d2cb4514a211149048a3d23e613fa07fc5a5136a20e44d680ff230a24f44bc898908d24b0c95d44579f1248b207fcba90b4a046c41c89ad268e149450a8cab08ae116c51d86a90f5e24941988953053603fc80982cd180f3b744d142cd8cf6469c0fd86ee81ff28ec49285250d521ebc198895305361c4422d8a1509f24c2c2ae8117059a05d407b910501fe4da44b3890b0be2487a22bc11b142a32ac292922d06623d2c3d687af26561c44222843f09ee4ddc280850b202640e416e81f503e62ccc1b6817308ad2ea62d2898922a625e2577d01309ee432427c4a158a4a0ce408e93a121ea1c4496c4839931225e429287450a721ea43d686a31b0e2e2c7f845a58236149454c850d23861eb44fb8a510b4a28f496484451c0d16964fb91c3023614942d28839142a44cc79e91bf25a62f2466f908314962d9473e84b50bca436490c4a158a1a2a645d48eed0d7d20e64fb85250a72328c004800d001600543dc8bbf142a15ba2d2c9f72386046c29288390b4a44cc79e91bf1792301c66f45a5907227dc08d85a515de2ea45e48c07a1062d9425a8bb4975314948e187ad0a1a2a642229125059a2eaa577c525142a27dc2868a9912d625cc9a58cdf12e225d45778445087e255c86584d50aad20e64fb850d0236149429c883900122eac5d484fb148633924fbc52523861eb42868151228a290c95148398a4a) (ReplayFast.packedGroup 6 0x46143db894d128a24444a482c98e7a091470d426792861edc4ba409d804603ac292801723b6046c01a8f1b255a3d5c4ff85390e7e02740278023006a149400b92ad1eae27fc08d80ff024224941228b8513121cf44bc8469230a43cc6ed870c824324f449c87b7125103fe07f811b80461cfc29287a9002e14e48ed92ad006a14ec5a58121194a002400590310e2a1c642ed8f670c2a504c15c907681ff008c00b85390a4a476c4ff8035255a3d5c075873f1e36099c0278267004603ac01a8525002e476c78d80ff02361cfc19092ad1eae27fc5c290f31d261dac3b4828d09ae01bc141c911117a09148cb42678046005c95680350a4a3d5c4ff873f0f521a4407591db1e3603fc08d85e10c1a43cc0f88e930c2a16dc037894d1c7a1aec4a041f19a6e25d208dc0230e7e14943d48691002e14e44ff8035255a3d5c49b89390c9e046c0278023006a1cfc29287a9002e27fc34892ad126e24e43278ef51251046e2f08bde81ff008c0758525002e476c01a8f1b0e7e1ea43488539255a3d5c4ff8953013a03fc027ca890aee2ee402784d309fe142c809847907424ffa07fc9bb1d26268c69288ee813b25e42f0860d0c2a43cc7498ddb13462d7c4b340238a4a008c07f8283013a14940118cc7079e07c408d826712121c4497e87130e1e114c6d189e123790a0e04e85250046331c08d92bc83e302742928023198e0fa43d487ad0d6a46f419c92bc8237027401192511b4102760118525013a03fe03d86b305063ab43d4409d8a4a008c66382cd079e046c07f82c91b4612340f8869d25aa1ea49b283310e1e00347388fdf0012002c5e4908319be02747ed8777048a35c43f741f18a4a0b346d18cc7079e25d44c289a9124207d45c584b5273a3ac40b5870f0e221c4c9c692fd03e2460c4f091a7120e35444cf42c981fe008c2928cc7079e0b34679922d0d3a1ea47b2870f059202747ed834d0f6a25144948943122225243bb8cfc869b4d1c4a989250536301a164c69d0a4a0d3207fc0230236149466383cf059a4b0c07f8da309ca1a7416492d50f524d94198870f19be420c7ed84b522a913962928da3198e0f3c4ba8985124207d49ce8eb1066a1c3c388871325fa27847f48906891b26ec6c392d481ff008c08d82cd258612342928cc701fe02741e782cd09ca1a743d48f650f5e1c3c7ed875f271a404c98a833b09f2084c8a581290de2192c2ad84631a9612c463e8de88ebf19ac6db86ea89cb25d44c289a90ebe2482246c5250046331c16683cf21a503fe29280ff0d3a1ea47b2870f069b06048ba411b8a4a008c66383cf059a4b0c363834d02361ecc9168b8b1ed64d1c4928da30f5a17ac655870f0e221c4c97e89e11ebe242a0f8c1ff040a0db208dc023059a4b0c2928cc7079e0d34363811b091a1c3c388871325fa368c27287a3108607c44f089f70bd644ba4fbc91d12060a5482349e18a4a4e340b58da3198e417c1b6836b03f607cc0ff92f1056e4404505929f0256056a421c023059a4b0c24684e50f4614943638cc7069a0f3c08d8da30e224bf44b88cdf02d62774146932524d916960d085ae89cb14943638cc7059a0f3c08d8da326ca337c0f8cbc903e2420a246c5250d8e331c16683cf091a046c6658ad11d62139425a8e86879f1494239874715aa41645a2815502a20f3a246c2cd0f720d142928cc70d8e046a1e7cabf147a13fc2638872869b1b1c166852524a2285465587b301fe3cbc19892cb01790b362929387238612343d682cd03ea0d341c78bbe869b149454c8fd52386123435687ad059a39f480b8bc8859b143454c8ae322890a0e20986b30a4a295c8cd917509fe4cf491f41f5801a2d6a0f8c5eb19b5046e08d81f1122e2474972891483e3418c8e0829b208d046e8e589ac81ff14949288cc726fa4e740068009179200542f58a348047149401180ff0a7207c44dc86a90f5e046c04e83cf1cfd046e29280ff004607c44dc86a90f5e0c8451d89230e621c44387845b0a7226ac03c811b0662283c4a882cd037e23b4847862503660a5c5268283047a24240fa819b277620ea0fac05f2216223c7c19081107507c60118923004626cc07f85391c9226aa07fc023023614948de80ff1d0a2b5207fc023023646f450a893b124609144fb918521ca25dc4c38469258626cc75b8023023646f450a893b13ee46144df92c3136614943a287a91d621a8c4a889b9245241c2011c52503ea07c40118cbb18ed008e0fa852503e214e404e80ff22a2008c4b98983134e0d342d284b50efe40a4656402383ea14940f88539013a210c2d28023122e07c429c898101fe45444c287b31e9e2382421c1f10a72008c0fa892f01fe45444a287b505d63fc46b38984804707d429281f10a7202741a680230b4b1aa41e787ae804707c429c80ff0efe454401187b31ed624842d2829f11d516964ba84b508af47bc90c402383e214e407f91510b4a210c25a802313ea2482011c0ff22a207d40f8834d0efe461429c85a5108614946768021051a0a54011905f08ae1404943878a88af01e429284570f523d9482a93688047008c4834843922a47844ba45a5a07a25c21a6c1f50a4a07c429c834d01fd115e21f844500f2149489291690ab90d368a8877f26fe48a460241f1823614940f884730e8e2b547428b4483e303fc8a8811b03e2)) (q (ReplayFast.packedGroup 6 0x1af4083847121351af60058009001a00c401b84b11c1e211c5f59083096620c47248015096e204435e828d057a0aec5df8e711cfa39ec1148e4b0c3618543f78bc9032a30da132c48104c9392e707800b001a00244238beb210612dc40882bb1cfa00c401b84b1096620c48ca8ca89c93187478541cd832a07325f5c00d096200240058bea9c7f0a344ed4e0fa37a12c4005800d0012211c25a908317d743148cf483b8f6a476235ec6bd1792002c0068009107600542f787e8907720ec41884b10016003400480370bc200c4785483b8d7a2f24006800b001217d43f446bd8bc212c4005800d00121af45f5883a8d7b00245db800b1c0e003401b84b10bc23bc435e87490bb537fe8d8800d0016002494d87e89be70a7c41f4de9898e0f042534ddf92161ecc4834ddd827614626ebc427085a1572068ce4b1e3a24f2019c0d301a213ac01944a38e92128c0ab859e985b1d0c6164dbba0e60d9a6dbc7410aee387c6d0cfef0bb5360e5fa8e6f01a6424a6b8c9290f721ed449c8af31279327e3a1902f02e647447cb8079193d359e493898b12f633144694d519f2601e47048d4b8aae157c69bc13502e934ce3a1874109a6186c23193950ffa01ec15c8f5d211e11241fe4d2b9e4604ec2c285b3085a0ddc03081f70c8d28861d18a209a4f1dd44938023123133b60ab810899bf00d44cc4a41948a2dcc2288a4096e7160c5b98daf00ea408265dccaf012a41da656c58106ea377a64ac24510d52ee64bf872b12d50d4e5798352879725fc47089591cb62ee21a9c7410c220f2c00985811bbe0df41a9869b0bae06ec06a864886a71d0430883cb002616041a9876909a60dfc5d443538c221d0435185d7037608745d083530f5d283e731875d804621622e6c3950eb911f64888f8d12490f2e3a0861106fe2a0c540876909a60f2c23e85cd0d462bcc5074bdf85c60b740a8805897170c8416e8e608b9b17542ec85830376222c10882030dd50f2e1e5906f00f62e2a23ec6110e821da426984b115022ab41bf8a831c7e11f46ef87150e2e2bcc8798c95006a21646568cbb0d4a1a9c5ef84050b9a055403880a5014e25ec5ddcc0518b22eea5efc12b257e09f45ef8f231006054c2a04cbb8bb206ec108821d042e35846eb4cad8c221a8c65b81bb0bb132563a0861115e62a0c50786a3149e1eac2ec8531043a0cea507c37f0e8218443b484d31c7e2ea242cc859141e25aa23ec6110e821dac1468a81155a2a0c2c185d50bb61a8c3528ca5035a11f429380071cc2348c64a8926993737fc4924c95957248c4144447d8c221d040078251150211f48874c919bba270a62cc98d132e19544c84c079b7625f2602cbf90912259c1ca89a2977726344b688e313222eec4ad4bdf84fa223c180846127cd2eee2b38bb9872a18048424ba9a1e62eea1bfc6110e8215dc1bf8013033e1da42698a5897171a948474b5f924a2d7c4c44859941e34aa1bfc57710b21d043088b8b06fe1dac1ba8b3104da294a5afc96711a232444bc48598aee18443a08b5f0ed22e2c269906f079621645d0c36516792e2e2bb8c9b22bd2e163a0915f0d4a40c25afc61116b71d045404b458a56155a5a0c4590aad282612a8c94940b1ee44ed439393323f946734197934a1cb412d897b032e27042fe84bf237248620cbc19707aa269412d8a05168a25544d78611205e057a0cbcb5f07aa013c4bd89a50e5a22c44368829137a15545a089c30726196c2c885950e0e15ac2b48197141212225a0c97b134a2ffc4db872d071e25545a08b5b124d2d7e4bd84c111a60f548f289a516be35645a0895496bf1cb46ac892712aa2d6e6fa88f0968326944bd82e705e20ba44e1893f140a26f45ff89b7060e2cd63cd867517a928165a083d512f6269447882a3032a2cd45028a66968b25ec2b285e71e02299a5a0c2f105d2270c78b893e9613249c4d7916117b12bbe0d0806095c7185430d89af19262692568c52920c92a6614a85fd1dcd0c1e3cc8797060e2f52526c4510831173e2e7897a87f30eec1cd83f8947b01845528d2694771c5c38c8386946b14f4645441ba2e20e1c20f84390835285682f82768143008c0504a0f88d611a44be4a0b802203724ffc5770c1e16b24fbc9a512f6013c84249e18f2e10ac2b04843887e112c2af47db9cae2bcc848477b92d2249c47887410e8626bc81a898b0e6f1c1c1b9453b88d6266229cc7990f2e145453445258a0a3122272c741174112363a085770c1a0b5c81d43e98e261c642958b40879f0bc4822434d8a0a2fb2166c3ab1865099e0c287130e321c5c16b85d70d6218bc741800a846f1acc35683cc823715e46f385b30342067c7f0842300c103fe2bb8d82813b008c4e08023013a429c8488b2d0a42143456b8a4b01fe24844cf898512ea241c25a82951e0e486207fc09d0046429c8488b2d0a1a2b5c4d290c7237224342fb921e813b03fc04e80230e6d03fe01189c3013a143456b80231a65027601189c100460274390897a81d7251425a8942813b008c4938955218e1f6a027c97b046e2692011c11b0046005c29c852523b627fc01a92ad1eae03ac39f8f1b013a1834027409d8a4a008c00b89ff023603fc04e8267170a00d49568f5702420b347d28921048a1dea166c023006a149400b92ad1eae43cc4ff811b01fe02745c291870242) (ReplayFast.packedGroup 6 0x12d490c4dff897e48626fec4d714e537ce4bb85051329374e35386a50011363e2ae855b08c6136a1dfc3bf1bd9353e2bf8ee09a93159c2b288cb255a232241ac835118e12dc4bf4d37926a252c48e8ccf9e2a2322406c8c311c225644b5880d12fd33160f98234996324bc122891699571c748ec4c5f8c124762599cb33129530de69b8556981312f490c4bc982f606ea2fec5fd24312efe29f853d03e92ede15b830f06d52d9639f8eb119962cd6004852f199d2c960578bf8892b1cfc24a8a8295cb0c2456a852b20b22d3c73f8acda7124032184c307154a145c184879a94270ae43b84a078af219b444bc7970b5a221e2168b00908f0ea467a864505ce0e3c7668b87122119163cd85171ba50e163228a110dde0e1422d84168f8b1c342b287c4907f1e5c32186450a2a161420b4835a5ee25fa418ce7f0f56112c3d6482b80f60d02413c395117d204659282788fd3204401a87e890230c143cc879b08621f8c127800f0fde374c0308ef9012e40423f7c05b027220723f4c3050f321e6c21887e3049e20ac0fc806118be04e40be881c8fc7093c18287990f362a1c5528683025e48cc0cf80e08fa3231c66188c08eab247c5ff891a8ae3256445f8957198a244a24acd8f169e1252202c743199634140d483350a7e33621f1c52b20b100566a7896e80130024005800d035246f43f187ef002a0f8c5df87b90fa10f8e2028b65001600340048107169e209a083c00d0012002c3f78015035246f408383e2880b426c0058009001a1fbc00a85710fc606a48de81070fd100de005800d001200dc0fa8bc9176e426c40f8023064210143aa47efa136002c0068009006e07d45e48bb70e8a1f8c73d81a9237a041c79a86a31062457c30487ef0fd31c7c90c47e78bfe2b923f1ce7b03524a6c8de41f59cf606a48de85f3020e0034005800903ea295442346bd8cda15e474741f59cf606a48de85f3020e0034005800903ea2efc35e8df3243107d673d81a9237a041c1a282b103ea487c73e41f5977e06a48de800d001600243da87b9104e2bcc0fa43a987520c1a202c00d0016002473e8fc5080a048c02d83031a911f46005800d001206a48de81071bfa1d623b0c2a124311af60d491bd001a002c004871d0e46209c5038e7c8ae306a48de800b001a002401b8bb70bc217dc2f58b65179215dc3a285da87c71ecc6ff43a994262cd2018c00d001600243a0909b00621da426988470fce20c2018c3a9051a426c01883e3210639c439e8023112e11bc08386150ece39ec41886bd1cfa11c43b0881087530f8c8418e710e7a426c3a08a630eda134c44341a9a13606a4269883109ae2044005800d0012211c1f190830e7e00c400a8037176e39c473d87f31792207c818883517fe1fba0d4c00d001600243f4800b0012003441f800b0012003401880150fc62f242f783e321061ce41d48bbf0e7e1f440d481b3159a032406580cd10222bec73e8e4306420c943d58691170a0ed42b88ba6970b1ce42e04acd8fc62f240d983a9177e0a5c0058009001a0f8c84187390046225c23781070fa206a424d84990a3e1ce414382890492091c9d247e387522efc01883e32106008c44b846f020e39c439e82970d7a39f42388e1d102220c43b0c0c9007611a6073849902ba146c80643a98752426c6c78e7d0fc61cfc3b483e321062f24234861b1ece20c473d8e710fe62042234cbc91b1e39f40058009001a00c400a87ef1cf606546048dbd104e0e3c41a43a9a1360ea43b3876107c6420c005800d0012211c23484d31062135c4088e710e7a221c4f48bc8910f008c44b800b001a00244238037176e207c81888350fde504c83b823b10d50ea6005800d0012211c26984d721360f8c39f8a8307511f9e39f800b001200340188015006e2edc40f90310bb620d43f78563110d1f8e73d86bd801a002c00480370e8240c43f78031002a2edc40f86bc87c71324005800d001200dc70384a70a56426a018c031186e20c2018c00d001600241f187ef108e00c45df8e711cf60a5c56687e30046005c01e83530fce39f477b8cb0959b002c00680091cf62b344138f170fce2e145798e7c970b39c41228031177e0a5c006800b00120f8c3f78cb1108d2b36005800d0012211c23583e30fde1cac1ca81070a0a120a1f1c00b001a00241ea8e71006e2e1430b8bc91cf62b349d388350ada0dcc1f14c038d222e9a566c00b001a00244238037170a005c44b8031159a39f47248cab0a0a1c9c23581071805392630b86771c92392e1d0842700be4f9a724c5ad0b6a1c3c3b582710f312b36005800d001200dc5c28017112e211c56685010a0a3b644134acd801600340048847006e2e1400b889708d639c430b8031177e041c56688271c1f19dc3978483071216d40c48f610f312b36005800d0012211c30b8031177e0bc4738823d21363b3466484d7102100c6566803107c72a84841403180160034004803700620f8c5f5883087c7426c39f8acd1ce20f8c5e48e7b0fe644ac4084acd801a002c0048e7b1ce2426c1f18bc903661cec2f0861d0c2e20c43f78e0f159a420a707d09b001a002c00486170fde18744188023112e041c2cc8cab108e43cc235850517b930de005800d001200dc0188beb89a6392235ecdbd1069041e70784b1001600340048031108e2fac84184b71022))) (q (q (ReplayFast.packedGroup 6 0x25da039d0f321ee11c415c830f15ae01cc53844ad8e8218345418b4f23f109b64bb826d12ea237c4b881ed12e6439c48a42db94a2129a136c26d05b643cc30b84ac85b709b454f82db05722b047b68ff085b709b454f89712456245441688df0dfa1bd487b88fb0c2e0a4471282da953f09b454f90f711f62bbe30b9256953f250c46f8915052e25c491586fd0dea1fa454f892c905b09b43a187690c2e43cc2cc897a84db13241364427864235f2136c4d312ae237c4b886f91fdd07b6416931b105a47e421381ed20be25e4879826d06fe25d446f89431f021fc4496426d91be25c441691f9084e07b482f89431f02389c49641ed905a43cc13681ed0c36134c256ccc912f509b641690f323f2109c15d826d095a2bbc13b426d89ae0aec3fb41ed905a230413681ed255a25ea0f6c91512ea255c8fc86f912e207b491588df00760dcc94e896b1ca6250a03fc18900fd389e51f931a84db20b487991f9084e4e9c1a986171c4e0e847f8876b06f209b45754f0f8e863e248914377849e094c7f0837700e112b615d84ac9c4f15e43328e269d3704c4710c36b06e2084c11a482d884e1af487b8a690c891af62bc866d150e1e5c09d8061040234ac74d4427884e20b487b86738ce61e5c521842d0d7920b67ed8427a1e619bc2bc8427073e186c2d64427a1e620b48fc85790cde3fc471085b3084e10b4210805d12f611c45b292b10c82053478786b30aba3ff629880089fe3255c46f89710df21d0c7f74e21a1e647e40cf89570af219bc46f882d12e21be471086910c82102c03882530e363e247f7c96b0762062c48a4e21a1e647e40cf882d12e215e433788df12ae17d437c8fef081601c41298e210e353fbe0cf89710af2237c2fa86f91e8e448c710cf8913da25aa416c57f0e823fbc8fc90f30cde18342d685af073e10841ce819f00e23d1c958882d179238827f7cfef0c1a281a7f7d0f71fb719cc29c425784ae01c279cc44702ae00224f8c9550c9619948ee89f08d430b5c2ed8e21235a3ce22e5c013001e45b42e585ae8d3f1a7c35080089fab40bc6a640ff9f1203fa415c079105513363a184cd1f1212a236ac24f05c50cf634e869b0cce1994350869f00123f548b0814b02a21b6436a8631064226bc493833d051a3f6c49f8245144a23c27edc6650d4218c434d869d0d3e00240a88fd5135e269432582e3049e3f6a19ec9a506e20cf41718713049e1dac4868fd1138231444784fdba1fe24327eac14b02b23c8c4014fcb8e2a3f1632184450c8d3f0e38a847508e63e363218649084a105a408c24f1b520be415c88109f1311dc23a8070981f267c4ae899b181e26724fbc9bd134a26dc32689f69f0722fc3f4892b12d23c544a0853915ae2d9418780738a2a01ca449c73b112520b612b882c9ec3065c4b44f5f85c60b740a883409ea332248874f4b9a3a1e62797cac91e5e3cd619c833700113cbe5648cd91d4a14fe29f80089e5b21643864f1d90ca2d0a785c2df233a04bc030438d80a20e340384ee989724472770c2f10385201602e8d2d100a0b7a047c577166216bc2178f7c80af1c9c23584c117f2120c04780ad0152015a54bc479152d32a60f3935c979b0cd419981f4973f1c4479e47db8b0606e46fb85d68f6316041e384a3a4fa14a405dd0d7094649f204ac4b125ba3b8476780950e2a1c6423a847700e22f343d8860f033e2e7c7408b310b5e0b147d18691073e192c77491e707fa02ec22786d7276e3c1c85d90a70d9a181445a84c311bd1ec604a84b125ba3b847678bcd08ea11dc65486130f62178438c87da9e0f233426189748fb7292c70087db1dd2429c8ec47db9c021f6c8ec47b19d9e12c477092dd0e92025438a847508ee32a429587b11bd12f3623b847500e21c543a48bcd1bd227047838ca90f631ec486183968f63172c06b81550f613c1e3a48b9f1d020b14758906c9deb2f542ab8fd30f2e10ac3444ee9861e2b5c3cc90791d8e2f525e6c47708ea01c438c87150e9214a429680090b3e32ec95a85e10c26292c4d086b11bee26e44d981891799025696e87491dc212c4255927d02ae14ac06b89c11d9e3e8c2588ee125ba1d2493e84ab02ae0044774809519763bd48539091061e1e7c2a2cb3f0a8a0fda77acecf1dea4b743a484b11dc212ac70085e124fa055c65d8a4b23b13c0684a86411016101c0044ef589623b8496e87491d9e49f42558157002232ec6544ee99976184c654cfa31951025696e874909623b842558ecf24fa055c04a8cbb8aee183c7714095812a4b743a484b11dc232ec2554d3d9e4627845344cbb84a6003c1628cba812b004400792dd0e9212c477084ab24fa055c7678fa31dd2183c7788095085e34f204ac09504a6479a778c20303493ba6771857719513b8e103859e96db1c645b64ee1a5ba0f04767cee3119e25dc26089649ce315fc2128fcb1ce13ade3a08a829d1f270c98c878a9d0f3a1c4bb91e9259225aa743ce8723d212fc96489589d0f259425992c9130d3a166dc878c9d071c4c13b4e7d865e0b7273dc6af0d6200225c7c32f00112e064bd8c8d12d1026623d847900e101d603a89c480e7347404c868880e301c4039407597022e3a039c07500e60022738c62f0ba939be0a88366988714146214e639316396e010897a9caf234c638897a9c9340e4197836c9c0f) (ReplayFast.packedGroup 6 0xcd41b64f8f926a24ac432892c9e9724fc11f890c9e17414449b877d132114ee29d897a9d9700543864eb584761c32534c7970a2a3ad439f87970f3204ec0308a6903fa1bcc2a78c3180721dc23e2cef70f8a2a2a512cef7151630c451288d525662392618c8f3123630c446b4eb58f2e1e6409d87690a2a01840fe854f0de5399e30b86771cce3ad4387876b0f2e1e6409d81fd06be018421493e69d6b19dc30b8896910f221c3cb4e678cee185c3798e670e1e1da42a787969ccf19dc30b86f316ae2c02108c21f04221baa50bc73f142d172654d852b1eca17242534e5591d6237c47188ef217e23a2519d00d00ba04d47cf45df91e213243a48769151223942ef88e90c2a17845194db78f5a0cd40044a3391ba237c1ca8f9d11d51d4e30c8e668ea310c41018bc50d0e1a323a7ce011c221d3c46d87b50f7223bc57988ea8e9f23c470881730ea21d4c3a7828d146623ac3d988ef061e368656b879906e231be0ff8bd4946705cc5f48a9f18de0cd4004845b0d52157451986ef1e460dc2519c355146531be0b98be9153e127446e836f25aa1ebc84688e90d221b7c473856d1f6627b426588e097d308bc199836e946705cc1b58333066a002422d852f0d5215743d48c770a024da47658a3311bd2ee6637900315792ed65da88e695cb23a432a88e4949710c47918f0a86230c445ea482782e63c0c834431186223eb2397c173056e0c3c1b8900304622af45ea80728e5705cc26a85608ce7209c46044059b4217521bbc25106ed0c663498ba680e70c3c3cf4015802a1c8439780731212292c96143178a723c8c7e94185862e3d2a03fc4d3158101ce03f80150e56269403f90f3002a1cac0c2894906321b1c039418580fe005439589a521e606145dc90f708e2231c3f489331e2a246a039c38f00e5061603f80150e56269403f831921e643dc0c28673080a1d0c3f486c710622b542958cbf149d19ce36386f4880b01fc00a872b21ee43cc24783190d8e2d0c29c852b1dea0814322418580fe0c64363840500e501fe18c86c700fe47e40c286fb0ce51c9e48290e712051bee3a18a810992186c5724185802a1cbc03f818523f20c6436384ad0ce62d3c37d860d0c3644f237dc73f0df30afc3b5467380fe0054397890c830b01fc00a872f11aa0054397807f030a23ca256c6730d79061600a872f00fe1bec72a890d00461cfc37c89030aee183435084ad078a06147a846f98e5e23f437c83728df701fc00a872f121a0b3639f8e6480ff2b3403f861b09a6332498c407f802a1c9c5668be90e82259c03f89891d6a371437d8af9263636dc16688d097d300543938acd00fe26244b386f9135a4c6c1b988ee80ff3ad456680150e4e259c729895300fe23bc18c80150e4e26b42f68af717d101fe00a8acd0e4e01fc4774f6d8992332203fc0150e4e2b3472989531d6a2bdc46889670632181c2bb8dc51b6e0f1c03f8a589d6b2b3400a872712ce3ad47b68e53002a1c9c56688ef0c1a26b42f0895317d3005439388d1055e00ec18c8be903664c6a7b6c015159a1c9c4b388ef0c1a26b437c898906e64c6a75acacd08e24c62712c3c721813716009857d1f1d340e2d6839d00c1288e0098a588633005439587270e5e0c64483899f159a26ea3fec9211446261218cc3190ff91b8e1878abd0cfe1b8ca018dc48ffb43cc57990f6863300543938721063226fc8fc837f0c2e340c68087fd08c6134c55682b91eba3542681c0150e4e259c8fc8721137e0dfc4d686170df24c6c47783731542262218cc0150e421cbc57989091a06389418c4e2789ae1da2712ce650e1e3f3a681c0150e421cbc4848d03101e34047d186171d6a118c2698d509a070054397872112120c6630b86770f2e1e6418c8a91062210b468185ad0afa068a18cc6770f323c5c33b87970276185c6898319160208042bd8b471a0531e62bb8c789a4b08cc3764c8984a2094c0384a4b94962b366448aca8fc72f549f3879f08c229a208dcbd50f2d000e3f1866d1fa62a1c001813b0235005600a874d1496475c9178acd19130c5418b8bd5154a1e5a566c0150e9a292c8eb8acb8f321e6c3418bd48f1302dc03846fd8d061692136c3df21b500564bb826d002a25d437e91f906fe43ca37ec97704da00544ba86110e821bf454190f70aee184433b85af0e822a0c7d48a81101e1a9c5e486a08dfb25dc136801512ea37f41a982bf09c900564bb86fd128600543db89790f121fa418490f6953f14bc7fe47898d8e1bf44bb892d0f12135c136897b0dea46023c4c97704da1b1c37e897b12861bd44b58a8921ee11c48e946f5901e2b54264852b07c63cbc5648acc802b25dc1368741002a2a0454f91f921ee0c2437a43c58aee38c43a0876b057e39446db8789078a46b237ac92d0dfa2a7c00a894311f625dc13687410ed643dc2bb86f5122a0afc8c68e431ca206b43504a9f802a25ec37e8977199211c42648a9f21e61fa48c04a9f92ee00544bd84711992132437e918104da15dc4bb801512f63324264896b08e2230448a874109a6255c01186fb224632241668db6802b09b44bb86150c1a255c87b80150d2225dc4bd8a4f0a361bec238852b118225ac8d181ed9446245200ac97703da09b4306896f0dfa250c46f80151a4920b615d84d715951bf6363897b12ee07b4039826d095a)) (q (ReplayFast.packedGroup 6 0x109430680ed154a127c63d879d0b5e1c6c85b8d1281db005c212860d0a6a1d04011803d01da081c7ab40ed802e0f3c21286c10026005c30687412592203c07646c18c1a14d43a08c6909fa04b46df44258086008c01e842517a514d62c0858300e11096021842500ba34749934425879e005c3a08023007a127c212807108f22872212c017079e008c01e849f221e1d042c18d2f08ce14d428d8d66879f1e5c02180170e82008c21283cf0c1a1a24102879a879f0f3c5228b7314990f3e22286c1252a01dc6d786e0839b07340118035231d073678583cf094207343308795100b3a9454f47959e160f3c25081cd0b42198666c8ac723b60ce400444a19bc23ae44da41cd9e160c2425083cf134e010c785891f0bbe25343f489051f8626744748229036617bc14781cc89431de40218919131e12847e145df97660cc43ca45a1866e2a7a256c2e319de07aa250c77908ef439c47143cf936e1de44cc42378e76010c00a83cf0ed2188c18482368877343448243cf8e76010c9ef8709047a37bc98442378e1a15b4906893683c308740df41d59ec224320cbc1d51ab207840cb8043079e26f20cbc197046e1cec0f0843b120e253c475823d051e06cc4de8c3d15a910ee2db81d509a21d0c54086170eda11dc47885b708ee24342db8477094210ec34f86db02d229fa21dc5b708ee128423a843b079a399c069852d094d10ee294843a894316dc8b193e2887716dc23984750942129c1e6843b00f611242af855702de146402f8431235d12860d9828d0e76030c457447788ea2e7c29583e3079a0f0e00480d3094d08de0f082371222244c479892111ae3aa448a892505e21d0c54085e10c2e246c1ca81950cc108de021892083c3078436381970b6e07542688743079e46443b484ad0c4507860cb86c70b6e075426884750e861db40f0852b19b231dc11b8cbf108611241e142378a56341411b900d078703bc25341e18b6e24342398fe50d8e3e244e18955228e491442981e7134a27c44028fcb0a5a41020cbc1e10786065c1e7c7431502010c37a86fb0c45065e1e78743150226bc4b4860d032d0f3e02189030dea24321e1c1d503c213441e189031bfa24342508cc8878707541e188e71bfa177a1e1c1d508e611dc23a8f890e321c543a18a8b113e2acc4888919124a2474151877510a616841e7891b064239843068bad14b20f0c0be812d05c92ace0ea8a8b1566227a5d6c60d14b245b40be8bdf19312ace14884731566168491e8fe512f626644aa8c4313852ace4a589ad135e0f3c295832119b12a2e3a18a811bfa178430b897112be266c1ca819521be26bc6858ce2913f26a44de85a19bfa134492b84a18a56298c2e48ac901de40320f0cd5903ab2a2c55081d50c2e057a0ead02709921d0c3b68aa108ee07845a786230b4207542948bac83ab227c7c487190e2a00240dc8187156607542508bd5201a0d843cd45a183564f4c2d041e18992409c44f87430eda2a8454581e10c1a057a44fc07902d614b480641e18c4611cc146847708ea1c6438a80d703c2129c1e6843b240e157c2ab836102e23c845a3851905be10c42d981892089078631184731fca11dc7c4871908ce1c5428d85290012078480a8e671bee062444f89c312f614142d384df08023d1a822cef7208a25ec823c8d3121a31c449f504591a2242c4bc929911dd40567f2801522690c7618e83611bba42a20f0c1e1065a0b9480a82dca08311cc23b8f891cce426494990151a7d409e26487431ee5318e0ca8c62975b01e45d64c37a04e210c21f8c36a07b409c818c14b20192016239847708ea3e2438c871503ce2f8c3218fcb10e6105c3618221100a129a813d00d146605d27e1c9930ef226c2776c8bf1986231a75fc53d0d5231da75cc779132d399e7c490431f85356e35986b500112eb61e480d7094d2a2e3a182db057e356a44fc8c512da23fc48c8bad11c50b6e23b8f890e863ac456a84c90a56410444f82da94d300544b989711a1a2452001c0030959209e481873911f91b8e163894c8b330dcc4c5422386e623f2021c0430c3a399c2cc86e302be088c021861d008235640b982bd1f2e135c8e8831102ae209a371c0430446399c371459984461cfc75c85991e7a00222cccebf0447409c5348f1715e6166402186110bc2399c111851b149e2bd43488ce31dda27b45454a699e2e010c30e8e6715e629a2813caf31cce3c5c7d646e385720c3c3718798a0432634235896ea033238c23588de9fe7251448b88e1130228fc4974db38e0e11bc4ad88e312320dcc4c74bcf922e11bc48c438583ee07f41c242239cce010c30882231e2e2a2a111c0430446166430e8e67009e3fca111cf170086184430e8e6704463cb45348db3151621545e789449ddb3bb44bf4a6994d22572796cf2d12dd31564bf891b118e31544c64f2d91f6250c79688dea01f23fc23588fa901b203447e4ffd80f201dc3624fad921a0c4e4d2923b127d010e021876909ae0c4a534c8f91256237416389408627010c7d6904b0ed629a455e879b06260afa796c2c712593bb647e88e1125e0b1c4a2404394d23eb48258eed0cce399c77b87310e7e1d043a1918f19c600540218f2c9fe302940384fef8e5a1c327edd0b11f9f2a7c3d64283850624a27d6ca690cfe199c7338b489f3f1eac0ac87a89f3b) (ReplayFast.packedGroup 6 0xda16bc471006d099e6dc878a806f0b5c2bc8267049e19bc6238fa31f02096c00586711bce11ec787885905120c845c58c4503ca17740878037111e16ac2d3903509a62f42144d161135e249c4aa88f111a6262c06481b31b860a2223dc24f0af2079c0cf8d3f22ba3d7a16bc267049e19bc7c08de70cca0ae46d48d350259099e922866f20be0ae413386711bce199454185a71d3609fa166d0cd12e1099e3898de70cde19940128f7d0e2634d4922905f025b0dc4166836a804b0ae4922400b804a1994096800b13720146475829f1241002e01280231382014401280230016462c3368665214e099c4b88981096a41fc88b42678046429c2f5802304a725ec0f1ccdb131504b6332812d03c5045608a807083c7008c4de412d802a04b4011800b0cda00944d58665214e06e657e88e6825b009401186650cda029600a80a4816f2c6c3c48278814b429c4ee89c080a319c48098de70cde1994239852121fa13e40948fc0806349ec49f400b8cda19940118025214e15e4018801500a2104c31b862f014a002c0dc80b708e61d246e7916f0bad02de00581b90026008c853903b0e26061c0cf874a814b014431784130062004c33890131bce19bc332857902ca149c7e3871108e640ec0bd80a514b22cc42ea83df07c21562052c60f238d014600a80310cda19940118025214e19c480980070af24b2402880a50c922f8405b80790a463ab42eb90370bc22704743913e816f004c00592e12075029601886af1ff6002a028c1e309e100c601286712026379c018807108f2014420a91290a6e13f4743812d0252001c3388579082a13c47ec80230cda199485389c1041e00546308758806319c46f380250cda19943378579022a404c23d84f90a4e008c29090a700621c4c12980b7014a036c39989c113a6148401191c9218e46c2129d0a70e9500c6011847b214e1c6c129874a804b19c48098de70af20094008847b022a13e487e85210a4e005c3a0860d101e1e4a012c671202615e4012807100a2105489480170e82183406a84f0804b00943389013000e379c2bc8111002e1d0430682670e3613d401886af20b60b5a012c6712026379c2bc848d0e2211cc00b860d09de13ec209862f1482326470f802509a605ec0058b3102ca35a2277c5270a4613bc018c031208613c2246c671202613f427c90fd1f8e18bc2908009002e009600981b90919001e01a8007004a008c3368665214e14843a5c9c1131646e472d43f1a526426452b40079bce045c3a58ca9027613ec209862f09f21c44011866d0cca001c33790390266429c00a80250c9615e4955855b08ca0f9425883f109aa175490d8a79105e2704626890c905f46c4417474b9bce045c54b82570ce20e3451c80711e4604e423d8c5c804b379c08b86710cde3e045228ca90c6e009427f8a9708f601c2012c671148a18c46f381170cde3e04654824f19de008c6ba800923362aa401293c5088e2bac8dd923317920ae42d385d90e9529162bc93ad266d00962bc8023004a19bc415932894730e348cd841309fe04bc08f806116ba01c212bc25504ad28761cd8adc93e3131c56849e588620dac1b4813503fe018242ec0530bfe2a3a166c21320e505e626b8179199226f20bcc2cd12c621744c2817913520ec439c89bd0bc211c47b389071242253c47589a90366390c2e083210d2235f242ec9bd0e7e0b34238852b032e2172457c55b0ac214bc232489f808221ee3a182bd02e63e5c6768c9e89b326ec3ba89bd0046264a166c2cd057a13647e689bc8fb70be457390f920e60dc22b7c2bd1f990b364758921137a15bc166899f02f226a42f4856506421cfc60187aa859b0b344de456f91d605e44d489210366253c2b787db1c86241a3edc47113791be603b8f5e8d8306543968b9882f31be44908179129e0f144cf87db051a0aec4758907047a1cb40ca8c3b1376394459386c10e5a0c1c1d4864b190226c23edc74114c105e63a082bd0eaa25d44cf8bef12c6135c560890711d601041488e97014e05e23cecf670df21e744dd83c5002a267c4a788eb0fb6192c3cc82e7124237d423889068fb71be472883c5002a267c4b188eb255a26c42b38f8512e91e7637c89850046264c23787410efe1dd47b383c509ae4ab44cf918915f626c448385671f4a3094490479586620daa1e2c7410c1a15dc7328af9078a38a435047558e8221ea37cc6f911d618344cf84d1137a1d047978afb1272356498046f995ee241c26892568dc3056463246c1858e24e22b7cfa500a626e472e89a90e7624822aac9bd121a2b8c4784535934a1c944e144e99ba61762076c4d314e500f62868043002e1d04011803d01da135c544876d15f60af45e9449f937a00542aa89a5009e28e21bdc9210eaa244a1a1c97b067f26dc1a189bc81db0dec00b874101da183466886f881db010c01180ed08f61e5c3cd820520360cfc28d92c91a990dee00b8023165a2b5c1bd44259ed224e21e7cbff12550dee407815e81db010c00b8741004600f41e7853501da2cb45948d1d0f362b5c24f93d30e3611e403884250c2a1c6c23c8d2f0ade0dec2918df709d1109602180170e8214d41e78023007a03b45968b291a3a127c38d847900e21e6c548842b15ae4f4c3ed8425225a0022212c079040e2792076c0170a6a0f3c3a08023007a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee41e7c60323b10f1649488f5054e14ac65189350be23b9c49643199256030449d892d06322bcc6b88c8d12710c6600a892b125e12e449488f5054e0c643a28831078a24e47ed8ca30d4614c446c8ac310ba3ef449943c5854e12e43dc8758863324b44958935046f17c477340c19252010c0608933159a23d48ca82370f2e1e6c552868105ce04cc45784d711ea22ec4968cf51d9908de0608933159a23d48ca802312621bec497846f0e7e140449692ff0d7a0f1426b890f046e24d2060c04312721cfc49b8567084a293c48784f3018224b42f083cf101e24d418c88d889e71094527852b0a36162c0218bd308e213ca212c691126e159c0218939125a243c46c85fb084a203c5d38934884b162c02184248d7b20fc35e8a4795f23c2a41fc93d229a008c6dc46bd907e0e3c49f83851272243c5d6893b0f2e4ab45d18515126a1a4435e8933148e23625d6c93f00460e3c41f8bad17aa14545df89330af22a1c5d181f704021acc3238d2b082d2efe49f838f070a24e44948fd711ea243c1478a04975b1e5c41fc38f125219b449986671272192c3228fd705ce20fa5d1c0231b7224f41c289290fb2192c33680231b7224f4499864505ce24e47eb883f91ea307c46c47d98c8a008c3cb811b0a2e07dc41f90010e1e41aa1c2c0230cce1a743ec851717aa14541c28644971712d44974b73802a1d644ee8b7312692dd62ff913e96e724b426188bb09621d2459a8b7313de37a47c48b751fbe116449f8fb320da33025bac3c10e922f9c35c893e96e714ac49f4b358a5a034c6f44b2995e6243c47a8b4f125a24cc59488bb166a3a8c25a92c50a5624ba59ac29510ba2362594c92d121e2bcc47a82951dee2ca2596c92d068a35c477b88f511760acc45d8b29815e130c011893108d61c8c2c689330cee121c280879695f3008c8c745c58b02160c94f45a38b8a168a57bc72d19c12b9e392912095c71c2474f4165891e059237ac0430de928860118a209167014c4594add80464d8203ac74d00e9173e00a85ce95a3004c656440982a61022559c7b516150bbe3db82ee955308f49504239991208e237dc0430df511d623a8ffe8f6311d43d848938bc6224a547c023218d2a2e3568c1094ff008c6f8411f80463862089cdb1007901c60898070821b04340384119823201c2059c0b300e102d605a8070817f047c03840a3814601c204dc09b00e1025e04b8070812302440384011802202fa091c0110245036600880d8801f003c09140d7801e035a06ec00f01b929e66ae8ece94c3238c28288de948b0ef426784a6948300543ac4a399bce3f2a519cff723b1288e1538971002a25d44f2c7b913b9226e4ee91ef23b1177601b866d0cca26ec4df89ad0bd617747fb8953002a4764417c2b111dd022e029808a8bbb19b42ee89c315aa34146c347fd802a48622eec66d006e26fc3329347124a00544dd89ad0bd6453c90c454b92f21dd44b6453784ae2baa21ec133025232a20f4c179119904c60538bf8806f07a40989161006e388c4d7431d815e13045fc41e9863a1ff42ee83210a6e04c401b8de70cda05c42a5897b03d23c8c21e89e483d319940058037026214dc18e8aa1064217746f381710a9619c43378579105e226c28d855d08ca10e421f8649172e288c0f4489b95423f52417c07b00ee11945d1454b8ce219bc3328579207234fc1b68e31046a3d1410791e30c910c763fe85dd064214dc0988037001619c46f3866f0cda199418e903902e20db411a820f1c42314c3b3854a863b0c844bd831d02e2388421ec28d208e270a18ecddd026620bc1b78767063a158421e855a905f08d403d807708ca15842ae84c90a811ff62ee8041064214dc6f3816d057a0dac09b8e968bbb134c30d8131006e30c472c454b82e23b02277d23d09dd14de33281310cda48f401b800b09df270c7f28015121a26644aa897b0a0a226a0d4c73f177e4e7c0d4447d8e7e332c3d487ad0d660cd40d44267947e251a0b2d0f123ee4b3424c8b75019222fa098c1f50f262d9439f800b1bce19bc3328579106204c40b784d71cca010451988af0a562a7c29887a70272086432481031416105a098c03703ea1e4c5b2873f0016379c337866d0cca192c7b984c909de152c0b287a90d6a0cea01bc00b1bce19bc33686650c9600dc39f8131049e2d94238879307d2283c133816506761ad43d4851b0a9639642ee85711fe6468c23e42678e7e20c450784ef1992186c2328a330bba146c2b8826723463fca277ca0f0e7e20c425884d308ca1774133ccff1b72005423e851b0aba14043c8826705d6048223eccff0ae211f43db87fd119911f600a8e8504ce01bc23e82cd117623643f9892e891b370c45e88db053a24421c1c2291c0904c601b81f502610b5e2bc819f1da234548ae81be83eb1cfc3c98339066e2cd2098c0371bce19bc33281f50c36169c94b8767246622bc099813104f907d6277848d05720b5c2bc80370e7e1c6c00586711bce19bc33686650c963db44188465002a37141c187931fb214dc3248501059a1ad43d3855d02ca07d23c9c73f19b21eac3a5c6b5153d14de39f82b90e36119c7ec85dd19fe19243488db90a6d17764a58945117a24444f489408a6f4f7c29b85dd126a24bc9cd892a8bbb0bac3c84537919a125c45a44ef806e134c664448d9abe) (ReplayFast.packedGroup 6 0x376c4d188ef0382242c87d82ab16a23b244b3860114ce25e20e0c8ef0a0612247498c9b053e2d447648353103625e461690f1135a259c6c881c127ad140e2d188ef0a06254a2d1cae50b46140c4a445a395ca19544a68503852e326a279d3e11201122664d848911de0a74468448995ca0a741e2c8cb0caa231a1b4d05f06d60da40b883ad846201821a5ca9f0f5d0abe14f885c85331a8c1988d7e84231d14351860b1c8e3ef41088bc8824305ac7ce41139f6647ac54f40f5896a487a044c90f02420c6449c80f505322364089892904520a5c4968615125618344998395002a0abc7308c39126e022449e834b0c89022608986bd02420c6407a82990c1a00540448f24855f24b407a82990c2a24ac3068933072a178418c8939255a24dc03f8567191e24f2090c11301ea0a6430a8319055e0482089c29901ea1854495892d02260eb426084b3117635644974113925a03d430a892b0c1a24cc1ca85e1063224e4383846b191e24c4089893c875b24b407a82990c2a24ac3068933072a00540448482853303d43a083ad15060a6449643ad86320eb4090893d002a022407a893f255a2a4a1d6c0f50e821da426982af855e24fa18cc31914e603d218cc4d7125a022407a88bb06a613241e242af81ea4ab418c4089811224b2093c17b0345022607a880f09e61404044812715ae24f2093c5051262008c49f408981ea02242648127151224ca093c0f509e60224264892b002a14043a08395024e0abc49e8505126211cc29089eb24fa0f1c2d18c891a5d0abe07a88d906a624e47e98c39126d049e5ad80f4811324ac49480f509e60d4c49c874111b21d8c11481270c1a15dc41688bb00760abc04481d1031206b452c8d890b61049e494893301ea13cc46c892f0e8216e445d81270192243a093c4f30a0624bc89884b3072a03d43a085b91176178c1a989390912049c044892f1102210400e8d210759140e28085070a0624f44988fd30079122600a84888bc7005405484888b73135c57d44f381ea23d414c86110c1a24e449988d91b7a24dc956893e884b135c3a08e1685330a64212886f09ae23d445d80af125612cc48780c911ea0a4c49590a511b1109640780f487d30f04239852124f90a66550892e81eb03d414c861b16450f161f4892e836306c41e243e997da23d214cc2990b720fa44978935121e23644958b7b126e23d4279892911b224d40d9873b084a24fa1f4c90f0d7a24b400b893108d6005407a89350e86178c0cb8ef71a1a24fc49b83e915d5178e14c85b988e224fa14cc935121e13cc494892b01ea22ec14c85b90e86132424a89390bda236401d8bf08b73243c45d892b125a130449a873b002e24c4235892f246231fa279c4f3057a135c44f876c89e7243c49a892b09e624bc1d8892d002e24c42358c33117513ce49a892b125a005c498846b002a03d43a186bd1ca613246ac88f5032e236445d82a9015e243c77b803b09824a640728d0d0312030c49b8699095612a401b8edf0b65125630b8768884b390c1908792878b12ec1d8846f0e72126c53d80c708390c5e56082b9209903d649f80f5062e24f41e284d30e7e2b0455d8ebc878b005c498892d062e24f4282883f01ea1cfc00a881502423c9218bc93300fe0e3c3228929121e0b9c46c86c1062e23d207ac017126224b4499892b01ea0f14734893d084a22ec24a85010f2e01fc772884711e91256650892c884b03d439f930e878b24ac259892f0c463db207ac92b125a24cc07a83c50962130445d8043127a1cfc3b6828d0576236447a8f551dee30821e2c017126224b4021893d0a0a328449540f5802e24c44968043127a1414499892b072a11ac00a8f67184622ea060c73b0e1216e4143407f926e03045a789330ace109449c864d00fe39d449a85e301ea24ec46c849515ee23d207ac0c1169e24cc03f8e75126a0f8c49784251272178c19989370c9a159c48786fb02e62edc47a8af711b101fe0608b4f126e109449c8a9f121e03d449a83c50d2601fc49d8681125e2b542798c768d0324dc49a842512721a4c39d8b4f1266193434088bb0d9a13547a046cd969e24cc7d984591f1d13ce4998079121e24dc528843f0f4613cc49786cd1f661bee45d8681897a1a02366c933126e19342588681117613547c7468192661c7c49a85e30ec113ce22784c712562ffc496444f9f66129480384a680ff2d3c4998f670e7e336445d8b4b064201fc49784c905b628d203fcf29185224ac03f88f4884b010c594893a878b03d449a8a9f179a33643d7893b16521afa07aca9f0e8a2b1c7588fde81832364060893b12520c6407a892f078a24e43dc82b1084a2b3447a872315f91096494893912760ac43dc805323490f1649d892915e6118c47a89c9078a2a7c35584251266236442e84b51259109630c8e2e878b2bcc47a8723121e118c011893108de328c4968935096a3fa459692191dba13542f089330aae140470740f5863214ac56a83e3098e03d4231920106750c5626189d881eb24e4060893b12521ee418c893701ea23d41538b7281eb1d1c29587a90d22131c5798d71159a30bc49c8ef512662bc418a90110bee1934496820304ee0a344ec86cd0986113c07a88ba8633030449d805312520c641e28af31ae22b34487829b23490f16495892911ea1c8c15383c51272)) (q (ReplayFast.packedGroup 6 0x1aa418c84d309ae132493a84d30632132402b8339066e002439f8a9f0f521aa40fa86910eca1bec34089588ecb25c44b989570bda3bf237dc4d30632132402b833106720cdc004873f153e1ea435481f5223e008c26b8a0f0d2200543c086fb0eca13444d3478189a60c64264805706620ce419b80090e7e2a7c3d486a903ea447c3db81cd002a008c4b090bd12b51a0634089808ecb1edc5b146fb8efe0b3428285ed12fa45ec4c846818bda343a330ca0f02c9173648190af12e116fe87784d08b4743bc46e4543a71e22dc14e88f28a0738ac35044f38a0a1732268c961119627a448f405780ae109c2648a0f09a6135c2588cd90a36059224ccdc50809125e4c9850512c617344cf44899c5a1e421c1c7f3123d015e3c984c909a6135c39f895912d6230c21389810912015c1c189850c2e1dac14683c5011231c447e8ccd11c225148788917091706cc68443c5996e0f121c1c4c90f2625ac24484271302260c26b88c309621cfc349848b11fa0e0c7e7448b80462c944be44898f2613244c1842709ae230c4b58989008633647bc8a9f0a860e0c3cd88fd05ce2e1c48b44279d4a0f1654f8cd8874b13244b5802312fa134c4ac8015096214141d285cd16850e9618c808909ae1324461896b0eaa0a3463888fd06a60ae44c288e1128a1fc448b43838f2613242698959070626141a9898111c217d4687405780ae3c721c1c3830d7235f21c1c7930992260c4b584d312b226041c18989159a2ffc5a143838992134c4ac85ed0f26260c32788e1070643e424b89448707132450787931306073400a8cb11a1a245a1a6d00f08750c76483833311ee46ac1c188f2863319841d28a9e836300ec0d842bb8efe32443bf831916a2370439f82bb102a168a18cc26915be0c743bf871d0f6a1e02063c46f0a3e031c24c42bb8efe015c5a884890efe0f5418e805716a21bec1348adf0f6a4472106c5bf041a16ea0d4ccb71d7e06a202bc77f069a316434085050916326c39d81cd1606005423582bb078a211c44c831d19c6215c4ce865900ad0aee18c85030e86134415d8afb09e50aee18e82bb0efe326c1348adf084e163c5ce442789160c7415d85e719c6437c0ca8ae4829b0174230842d02990d3618e801686331dfc64d848b07620c74671818b15c909a63bf881916a20c6415c8681069a122c6e08e5304d2140c42a85a286331a043bf881916a20c7400b8c590a0a109c6e084f319221d945be83188ecb1cfc65b8a9f1e550d363bf8c911b821dfc40c8b510a361d941e2802318b21a04282846b069a3d342d1884789822ff23b2c77f0046316440c8b511b820c7476482bb002a1a042d185050ec914fe29e853e90331c74213831d0efe1e060e08f3689170c74245465588c61894375442795ca1dfc64d877f084e2d4418e87d519221e046718dc10c96195444f8245108e0cc456a899b10322e9c231869123d60d2a44fc31d133606cc3ea877f0382014c671889f0a060a1c2df84932431227e0d98c2706422e9c34890b88cab1dfc2138b5119221e0444f831d0caa269c0d987d50efe07040298ce3050e33dc5d3859b24320c8434884932172140a44fc31d0caa269c3bf842716a207046488245108e0cc456a85030d021e1625a8edc8f0712f476e44278f061e0418e8dc10efe1a0400b8c59084e3b2415d85a30ecb0e5476482bd08d601046058e96884f1a0418e8dc1078a1e1430e85a315ca109c279834d1ca619542818765134d1e16340877f063a005c62c846b069a19544d3842709e6284c7298c9b09a6140c4f485a2884f1a043bf8785170e326a18ecdc10efe24ac3bf889f16a2109c0448dc10c22192c374835308c61a0401a84f30b46316449b831d078924de3bf889f16a237f46e044279b821dfc44f842716a124be6788a9f0f51227e3bf889f1b8224ae3518c908dbf05ac36f84611c91227e495877f1b82192c3748ae50382118c44f47078a621c1a495c77f1b82184c57281c1113f168c851868090df12e490c4847926e1954499482d842600223d1cdd30ec72b0c2ec46fb98fa3eda366c6eb1b261b12245c99b0caa269a213c3531bfa13cc340876307890d366e084270c220d32213cdc10efe0aec1e280150d02005c62c90210a0a109c27980af17f2122c2588f130712118c7d18c4a884f005c810877f05760f144cd8dc11ca60ae428182690b460ec46198c9a80af1c34123805685771d34572877f16a2266c6e08c9b03660aec4fd8c908577266c3bf8b510d9a246c39d899b19c60af448d82bb1292206c85684f30d2226942138e428d9b1dfc5a88a63192105de6e981770df50d36366902f078a1a046e0835309e6140c3bf8763063200d41a68c588ec74a0457246cd9b82192c36683c90df61d8c3bf8dc119221c1e19a908c8d9b1c1c3258dc10ec61d2436684ae8ec714a429686fa8e0f37043bf87628d9b370432587070d991d8e7c4904919211c1e0ab85290df51b366e0864b0d9a1a940bb46cd9b82192c36686fb9ba6041c11786ea8d9b37043bf8155211a3242244c4bf0d0100ce1e383c90e9200ca0e0c1c115ca12245a8829f193515be26a8f028a07260c32a897e891315bc28184891d263b2402084d710f616e22b7c1c10912140c57284f305562d4426b856f19211a064b9865512dd168e4b0865512b9070628184891d26) (ReplayFast.packedGroup 6 0x238439e886b11bd0236036808d035e4ab40148a7319f206a20d7c8fd0a56293a046c08d27ba150c1488f6711ed023639e92ad00da008c046890511fe21ac47d408d86320224956806d00521cfc04680430f521db454f8e75057e1e746de86e2811b0c6404492ad00da00a46648a730bc202320d4d057130906464c98dbd132102367498af71b56376a036c0290e7e008c4c6806d120202340c881a90f5e146c295897f0eda3d9c237828d118e246c47280c90e7a06bc4078de512b906be5ec899a83531a440c88793005233242f0891b11ca109c4cd8ce3174d0646046806d120200a439f832106620ccc19a8ef7153e246c00481911086112421f8173089e231c659897e832302341998a9f149d026e199833500122a7c014845b240e3f32046c73f011a026c1e2892f0d524baa04dc089011a00a40d7408d802a008c4c6808d012707343be81f50d7902360d4891b00da2a9c046831903ea266c6718d06811b024c4d181a900da24044a4891b051e2a9c409885711320224174826304c2239497d899b255a203c37a899d17a625744bf85010e7a25bc05580b108da12cc04681908127267c0368949004626343ba916520561edc04992ad22f1024e4cf87b701360224036902b1202246c14782ef004626343ba8aa710ae266c39d8a3f0352341c13182610ff2024c3dd41a98046408204dc06d2056008c4c6877503ea45e2036c91b11ca026c4cf806d063207d49d9899a80db01b44d180290e7e2b044a4809b133e239448d87f10111026e04d83210e7e00a43b688e5051a246c23888c714e620544cd895d03661fcc4bf81a917ca022204dc73f01361eb20d7ca731e11059678a8088813700a448d852b12fe1cf43c9873f199217843d584270d22266c67190ac80db11c4011902112de026c56a806d19b1026e238896f0046408402b822107c6293c036c51b1069015e3f480290e7e2b044188539008611c454f87a9207a3bd440786750d7d00a626b8057064201b4044828b00522d0c48d88c703622392014c4c909ae015c190806d011200a495681650516026c0f685390c960d4c00a84d3041a06bc0f4420d83e225644c18bff130907c6593837b048a07c42b38c3f11d107c67888591053a0e5446e41ed92d6230448a88df0363091461f409b8052015c04d8333153e0cd4106409b851600a4956816506a63a4c0d884d30e7e2c9c036805706421324507801509ae12c40118e7f05060eac04d87150e2e160c2c081ed05261ea48ed86911e363a640f88ff1014e2eea149c5310f4e1d8a0f6c5630e7e283c25880230b861ea428d8c550ae2330c0f687d08137008c25884c909ae134c02b832100da00a4956816506a60a2c14183ab1cfe0a4c166853101350b3673f833b15861ae47394283891a0054141808923022d7c17584970f6e307472a409b80ae052c3b3828b0052059495684d309ae1324011838b059a026a1c5c7191912106c2ae921121420e1a04dca53195e2db404d90751f0d0b361288f5085270c8424682831cfe1cfc0118c6500ee0a4c2ed840515a63d42149ce93011200541d5918116be2f0424b428b805205941a992ad00da015c26984c90e7e1d543068577159a0ae424c8e7f18ca1b840a291ad029644442ae420d958e00220d8c02909920e944c4416582ca01b402b83210992134c26b820d0362245c48a891311e64e4448d41b19dee06c2106c4c9141e005426984d70962008c46288c1118e19cc0d78483119a141402188d0836306c414e829311a906c6788880c835f00a495684d309ae22fc4638d49119617e432687d082cb00a402b84c909a6135c3aa82bf0aee183439f83330a0505165ab846480531324014806d09ae230c02b8321122e4a3447040c5872225c2054d3df1352264c466886312c626c44758739036100a603680570642132450784d309ae12c4878802902ca146c0548a0f018a237445a89e911cd0316044824521e2283c39f8e03051a123414e85430ed611f466688c903d222fc2f085be8153059428d873f004624544898919117221f4400891d0762147c28e849b018a235c2fa803b07b20e2c0d78bcb0b8100a62648a0f09a6135c014895d1336246c4f488c680531324036808900ae0c8426984d7096202a414580430d8e283c01181650a362bd42688029117e244c1228f11053a2372014d0f11d6605942b280150762179c24d820d113a10dc60381450fae10743e18029122a13cc49240298762212c61980288517010c50780150046257c4b882cd17b902a626490f100da022402b832109ae02a4464891d01920914142829d11cd02a60368089004612c426484d709a6283c87880150df638dc1eb824502ca146c2b2805706421cfc44e84370d0220244ab895b117e147c0648c291e22126c14588f9051a0ecc7c18a3701523012340cbcb1e510f5e2b2891512260e541d883d71e521b24661406d80ae132450784d309ae1cfc18c833706722a7c00487a90d521bec0fa83190f02338c340805706720cdc004873f153e1ea435486910642134c26b80230eca303c40c87e9060e192c7d0806d12e24d6c4ab406d80da22fc61489129033329c4d647818d020c642648a0f09a6135c1848cfe8ecb1324878897d12d6260c48b89890fd20c2447e8b43047a21aa37dd10913091a0602b8339066e002439f8a9f0f52))) (q (q (ReplayFast.packedGroup 6 0x220c8c08d153e1aac051c0291992015c311406d8246095a02bc1e9011a00a439f8057153e1ae4051876d051a06440d4808900da23dc48188d5104e122c479406d8352022439f80290eda0a3466485e10146023402b8a9f0d6a1ae467181cd0d5614bc29881e900da11c47ae90f103621d749058539030a00540ba8d3d0f362f540f68f871d6a3b1a0d4c73f00521db4051808d00ae2a7c10d86b90f4e14bc29881e9004606a42388f5d049e0b741728f810606421c091845d0ac207b61e98544835307a40468057153e1ae48788191005233242f086b519c61a449848902832301b4396873f00521db41468cc90bc2023402b8a9f0d6a1ae467181cd0d5607a401181a9032a239c47088e30e7211bc0c841a98e5a164c3258e93060e1e6466b808883231c3488a823d123d028e014873f1582023402b8a9f0d6a1ae467181cd03d243c405185df0eba3bdc76540a383d2023402b8a9f0d7200a4878873f15821ad40e6821b0d561e9c298806d0046028c77b81908147338c051823b23660a3a051c2dd05ca0bf4091800f01461fd202bc08d00521cfc02b847d0eda205470e81ed0f5906460c888fd035223820f6d20708b232fa02bc08d19b2088419081ed03d200a439f8cc90eda205470e828d03de015c1048fab0c8a0cec87882bf05ce052c2af83f30206029c512420999b2023411081ef00ae00a466485e11c3a1cfc40a876d00da07d419c8307197e338c15f8a510c96005422c884301fa2dbc1fb41ef805233242f08e1d0e7e20543b68cd9011a1a44036820903ea07bc19c8ce308b2210c2248d4b01fa16e41fb838915ce444a104c73f00521db41468cc90bc2387440a81e900da02240d8920a83db023439f81ed0f5a07c6110926883db0234014873f00f211644218d4b01de1db20f4c08d00521cfc295876d03d207b403c83bd08b227c44218c8b01de0b6c6a541ed83d214ac7b681ed1536133466c82db22b20f9a0f6c1e91eda1854014808d018e07b41f1800883db38ec0aa879283d300a40468f6d018e14ac0f486b90d6e17246bd800883d300a40468f6d0c46031e29586ab0d521b6c004855f0127052c56a408d8e7e2ec4049808d08e201b406381e9124a245439289171226008c48c83950a0a0fba0f4c08d018e245c23888b901261cfc0d7808900da010c29c8d7d1fae192c190801503e22452063c093011a1cfc014876d051a11c456081af011201b401180c704124ab40f48947128a25342378567002a2e6a0f4c06d0e7e06bc014808d158211c43b68093051a031c10492ad06a6022419181e9118626144c1864d002a08340f641e9811a11c40f4875d0e7e06bc04483230052024c560806d19921db414680c704120d4c149851b0bc2093429c864b03da092c6a48eec849b259c6f288d083d300a439f81af011a024c560847100da1db414680c704120d4c04481e911c22f6c4c241e9849622d43f881e884970c8c78c420981122604667894a818f022412285b70aca1ffc19182cd064616dc14140939afa1cfc0d78029011a2b04664861508e209a4878806d149e2a7c104851b0112008c145891d123221f440088b9122e2f3c2b28093002a245425b8cd30e1a093412580c707690a2e046873f035e00a45608cc90eda18542388269051a0c84044824505160b3645a8f1111c10a2e0448283848a380a134c73f035e0f9a0d8c0231b721c9404481b1064232d495c879304ce0c8c3db913884cf251c4888945129a11bc91241b1a1e206c446d894b1d4e24420d8d0f101362484475848b1351026e3928bc6811b023439f81af011201b404d89030506023404d891d120601b47b388c911ce31cc4b8409b851600a466481b1011a01b4011856504ce188c021809b23661e4c85c81cd044643c416688e1131209a45aa42cd8aca36cc386422391e623e411188d484cf1cfc0d7808904ce4c1a149c7af1cfe40f2133c06d05161cfc014876d051a33240d8808d035e008c311804304ce0a4c295819721722a6c57a8321018603ec15d8b5515da235a133c0230e7e06bc044826700521db4146870108d611bc96790b906424a0a133c91904ce238a149c5650c46010c3858db921e23fba145c73f036202343d4852b21e20a2c0e68ce305230054147ca0f0e190a2e39f80290eda0a2c6be8f9f20d6002419982bf011a1ea429590f104320c841468cc90bc206c40d7808900da008c32287d90c9627f4791816f026e15841f981030186282c5a686490ac60a3c1488af712050a465aa88f3091623da147c28511ad0a2e0148cc90c3a1cfc3b6828d0bc202340d7808900da008c8d9828f0f261ea45b28a9f057e05e4148829311ce23bc77d85651b720a2a149cb650e7e06bc0118293059a36e44298b5512950b365aa89ac85271cfc3d4852b21e22d940d780890cb626b44a9848b12490a46485831d11a90a3e8d98029199218742f081b1011a01b401181cd19c63a4c0c8828f19c2240c1a688f2851f239c46b88eb11d223842958f6519160eac8054191839a46cc0148cc90c3a01b4011828f0322123c8788ce32366339a147c90311fe23cc237843a83230644471428b8b262d5487d885311b50a0e4a582c711cd06c639f8ef7035f1eac2d087a8811b0c6477b8029011a29cc03688d7255a23cc48f8dbd12410236036808d255a23a401188e319f2) (ReplayFast.packedGroup 6 0xae4775424d83da0b9c111853b049a134c4de89b7049626bc3bf8015039a1fdc13382cd24e609dc493812b1562343412286d501110b360e68eea84cf05cc1b8836b1c42084c02f805b0a32493c39590c502b211642a0424d937a26dc12589af26d62692125c9a50c2a075a111c017006a1d0404482ed0446243201ec1ed0a0a1e1c4cc8017006a1d0401e860d0eaa40bc541828d1dee234c79d890c807b14144cc8017101e00f211dc9b7137a193c3bf8015039a1e2c2828999002e00d43a0921722fa088e1118a8282cb07341338029136e05943bf864f047607bc00a897b059a3a3a11dc24d005226dc11d874104961a44541890d05ae46543f242d78e82127c2bb8e1f0bae0a44281807b23590b3690b850519bd0596014823b0e82092c4e18e27101e0a4c0b2892685271d045418b4f02bd059601489c304761d041258e2711a609344c5895505261fa40b2429380522554125823b0e82270c71388d30ed60a34407897b136e243411e8f3b093e0ba41848088852316c40bd8e30851f262c4938d230b2d0936126823a85171c547c485d50bae0f248b342838712315a126c7411502092e126802904761834125849e84d32bdc486423b84ce08ec01485508497092c133c0291379092e125824d805226da125c6150d2608ee01489ae8447183430a85e1136e26942b389f6807b008c01e418d9ca6026a01ec03d0319086e10d8cef09f213f42218008843704745174215861e083609682768413182415a921883eb1d1473a8fce83df48b40f6c77f005248f20f4c86f128907562958fc081df1d245fa84cf01a632ec93e408d802a2354046890901de240c47988f727ba17cc45b88fb0363130c90c40ef916e23dc47980ef11fa3c5447a890d03531d140d786b70d7205e654f939f001103be0468909057e23540778907121a23dc3dc86050e922b542958ac90f5207c46f4801514f244fa077d0b312190236046890c818b16c42da857d0af61a1c33d82fd00e212b204dc09b1379015e61680568153093c3a1857915d63e240cf81e705ae37dc51c86c28137026c4e1405780ae00a40ea409b92aa026c4d24057954218343a184c90082065c0148d5900ae2afc25484ab0d3214a44398ae1079a004c05480ef02de05e450c80c5248905e655284ee81df040c2b0813900210316937914681531194215805f1431015e014890d00521d0c264860d01861db41468b0911e100a639f802900ae1254664876d0c3602342dc80a9032e2a6c07780a2815303140e68057011a00a439f849502f216e43b682bd1992186c020828d151243c40d480a901123bdc0d881e911ce247465a8903045200541748263145221fc1a441e99dee15b48788290836302a404480c5039a015c04680290e7e1db415e8cc90b16008c71e801504cd02a60d480a900ae023439f80290eda0af4664861b0b1606c471e894111b62dec48841b18e7e06bc3488057061206a40148495011a05e466485e1151206c4473908b135906c602b81a9015202340148a8921e21cfc24a81791992186c2f085a3035200a439f8057092a2a240628309011a05e4664861b036244320d4c0a900ae02340148a8921e2031439f876d057a332430d85e112c223a44d3891f076206cc0d490eb035d06a648f894d147e0222054c0c50152260a062c057011a1cfc014876d057a332430d8a89092a07d43c980370af220c48a581a88153015c04689170e7e00a44708a89130212548738178814714ac64583d120190236046873f00521db40118eb103da2a7c0f48337142e086c051817106c20b7403682e0814702340f68a9f03d2285c10a83370052015c544852b0e7e2b0424a8cc90c36351c5a78b65221a14bc75881cd06da0b9c05180c5015200a404681ed00ae2d3c5b28a890a56332430d873f092a146c8868023239e14144be895b23461982051c0290e7e015c5448495199214ac30d852f0eda0a3401180a283db2d9439f802900ae1db454484950f52336465f835b108507a60148057011a1cfc5608eb116ca2d3c664861b0bc22a2424a80230a3614ac54f852f221a0ccc3d5869103d226044af88c9123a36cc6f241e99dee073439f8023018a15b411187291a1e15b46d989ed1a1a244a062c96111d2232c1c190dc815315b432782230e521e42051d0f11302257c46488e7123a36cc01d84bb019211a2046c0570052332430d8a890e7e125404681f50f2600dc2bc8e7f22962a7c81e408d80ae00a4664861b15121cfc24a808d0a56028c1498e3b186d028e0149008811b1cfc01480571992186c2f08a89092a008c0468981131e269c4d4894b11ce11bc1148f73159a33fc3db8d37035e1a44367408d80ae00a4664861b15121cfc24a911f00ae00a4664861b0e7e12540468a6d11d5023602b802919921784544873f092a028c4c189851ef208a40f488c300ae26241848acd01124d2447e808d12d5028e02b80291992186c2f08a890e7e125405180a9117e258c349913b12ce0c24566808911f2031411f808c83d31edc36740a98146008c014873f00ae12545448cc90bc2186c1d880a88363193c92c40a98e72310445280a88147015c0148cc90c3625841c188ca811b0ba460a405780ae023401480a30d461ae435b842703532a7c004819180f240c2051c08d005233240c88cd90442028c35486db2402)) (q (ReplayFast.packedGroup 6 0x13e5cb807b17e500ee4f9839f073600e201ac2570e3500c63f58c88803b1e249394003800626f40188a73006225ec00189bd0086270c07e80171332141400e890d006a187c57789a4806b00744868003137a26bc018801501fa23c43a18495134a013c65e401d92f6000c4de80431386005c4cc85050a7600c400a80fd12d200743a18c2d092a234c0278c22803b000c4de80fd12d223c44d785f5131600741d888d3155a185c5d2403181fa25a447884c909ae234c018801d135d00c607e84d711a613244bd8003137a1d04308835302be15dc04d898a803b249c4c587370069000e00e89a500ae132454487430eda0a34363803d006e03f44b4897b0062234c26088f10076000c4e18579124e02a4729890d032e08f40578c71253203940448189018614dc70685b281532a243a186c7007a15e47b992451e1e02a4181847a80af03f44b4897b0062234c26086c7007a00744d285791316283c02b89271a4640d43bd80c90c1a1d5415f8b950931026e350890d05060a4202bca0f01fa25a401888d30d8e00f400e89a50af200d44d787410c1a2a0c35085030522085c8f184f0806b4e4c4c540318d8e00744d280fd0082135c02b8a8900620af443d876c806325a44c589af0762249c4788607116220a4436895503161c2414b81b315c633dc19383250fae1a545c2401d8d8e00f4478801d13860ea41c78fd701122554163890c803b23c4363801d03da00c4729890d032a196c07e89690c0e306c4bd40318d8e00740f6858b01fa010401882bd009e479474b80a70b9d00c6363801d03da162c018881101fa162c0af403191a623c40448031236a2432018c0fd12d223c401889af0aca166449340318d8e00740f680fd12d2234c478865b0e4a162c3a081cd12f6283c4c584bb0c0e22c4414886d124e348c122829d019216442f182850ad215ac3df89e7075e126a00ec0fd12d223c4303865b029a1c942c588b110da00d44bd804f0062283c8f28c490a12141c04d88d30b22178c2b4801d0b29026e363858b0efe053401a897b189214144cc80170112109404d403181121dfc363818d006100d60a6897b006a14944cc414d8efe075a07ec80f135e088c4d2856501fa187401e823b121a249c8b08fd70a6a0534729898b049a02241228017072509362698ac10e260ae46d482f90fb62ac493985c70da9053607e861d044608ec486803d1fae203c4d289bd247a005c4bd89c30cb63f940a6899882a30544007423b901e26bc11180fd0c3a08ec126803d07520c4a126c8f1137a269464989c28477096c07e861d007a0e3c2aa89c281fb203c4d784d3004a284c81780fd1219088e269861b232a099c01241d783ae37320a6c5051d1d03f6469892711e203f40a689c30e5246544bd8a6b1349053602183a9007903f612d80fd1386010c01e9195071e3eb207ec5b7248a23c407e9195134a2d54649864b137a2c448628f4c81fb249c0d9825b1e960a3a01cc6430c8e111420b4025901e005c26987690e861c4c387880f004a053422c845d0ee203f4014803d248a00e47c08f5d1aaa1b0c7c8864117e60fea0c1c5db0306101210ec2dd17be3d7c10e85d6804b00942698771155a00a4a044025829a1174269877101fa00a4111880f0ed24db438787130e864cc411d80370d16009414481f9040a283211dc6850d1e016c10181f9040a09f492282dd17be3d7c171915d14be01dc04b8f770245088e7918fa3029a116426980fd101e1da49b6870f0e261d0c11183fb07a608ec9ff803715964fca11dc0131e4608ea111c71304463c8c009839b04771fbc7788f8704f9088e4078223159a2cfa111c45d167e00dc00b93b70a3105362698771005205342af8b0f101e1da43a18d51155a00e20a6c4d30ee205347ae802909a6503a0a6c4d31c12134c40787690e863e4a07ec61d08c6088c07e805f085e4f9a07ec223029a134c30e877108c608ec99c855701fa05a40b78e0917d600241ba8b110d0e0e9a11dc22309a618740a68aad08c6010c0148a731a02205400b870f0e26377428c805b02de4f9c2af824d0cca08ec84788430d89093602d93e71fca0e9c6d3824d0026303403d8d9510564fe2126d161002a21642a08d750f89092e02f843127cd088e786846309a618743b8814d189603f42af84470ac200545568043005229cc680881521da005c6f1859d0e263f9442c8541002601dc0ac81531c62423c36287c5044619a47b1423b80f601dc2a0414d88c618742698fa317d60ffc1ba814d074e187426984951a664db2111c46316224fe437941d7806a3f920e6cac109a6013a01ec97b007a270c0e681d70c1a451a0ebc9a5137a26dc5ff89690c2a46420e6c9b7137a05940eb89691542262c19f81cd0e824ec44d741cd861202240e68aa11316255471391a111a5075e4079146839b26dc4de8165039a40bc550898b169e2694326824d12d20a4c79489ae839b17845a789b7134a159c4de864d11e20d0c57b84d3062e243201ec015136e26f40b281cd0c9e08ec0f6803d0f220b9c11181d70496178430689af11e215b45d38926849714ec550824a84cf284c486424ba05e234c4c584b7002a48e4243890d014e499454141d783da26dc4de864f134a092c0eb824d8ace134c4788a130bf609a2125c1ed044614ec00a89b7137a073412589af049a) (ReplayFast.packedGroup 6 0x223212ac7451161076630688a90c1e22242f081d901361ff445441d98c1a058e4548111853e21f204dc4bf111900f60c48c6a807723c401d8003138226f4302871d15fe249a01dc8f10076000c4e082b90afe1a6c321803d121a27cc12a85e10b5e37ea01ec2b90afe00ec34d86431b1a00f404d8e4f03b2026400485271ac5026e15c857f00761a6c321803d0746000c4e090d50222026c3c485e11bf605f42d741118d3615fc86a8641081a417c1d18111268204549fb411180c2417c08881630279026e001809b13810ae600189c111e226bc2f9809b8e3a026c89f42938af2169212ac71d1a6100f600889a50006270401e8df90efe026c88e41e38afe3d0a05ec2b7267d026e4bd800313822a3c25f84c312d24b14469403d8022269400189c1137a03f46bb403b8136000c4e0871d0c9647fc325803b127e49ec00589a5000627046fc81e3007a2f1400589a5000627046fc877f017a18bc209825521360bbc6b14255861a000c4e0871d045e47641468d9a817b002c4d28003138237e43bf82ef09ed00f600589a5000627044de85f7017a095427c85211316000c01e89c084ab000c12a89c0817b000c4e0800b134a26f42fb877f017a1a3c20692c904a502f601d80bd0006270400589a5137a38fc0ff830b200a45040b58e6e84ab17dc0f1c47304a502f600189c1001626944de85f70e3a47d201dc09b0006270401d864b0016269405e8719049e095c8dc841503c6140427e8117178a276c4de41e380062c4c4e040bd807602f438a85850b0e18cc31a80bf280213f205ec03b0c96026c00189c10e3a02f40f2832d1a860b7205ec03b017a02640f18a4b268a0e3420684fd225202fa0f1c0bd013200ec325809b0efe0cbc84d841303c6192416582d90436140474741e388260cbc04c803b0006270438e833d240a13fc8ba82db017d02f601d800313821c740f380bd14ae078c84d869f192e4b9c4de41e3865e287a05ec62f08262e3c68a403b817a09542c3932f17c600ec1978413213502f61638099057a404c12b80bf05724cb410d409b8efe37348838fe5052602f415e825701362f8c15c82c7202502f63bf8dcd220e0a4c7f282bf12f61c0c00189c10e3a002c5e289a5137a17dc05e82cd08e6078a166c0031382002c4d28bc5137a17dc1668d3f065a249c84d8c9705ad0b360f385870c963c8c50890fd194a3f8c8ad40bd800627043bf8fe5220e002c4d28dcd05262f144de85f71fd60b3481c80bd05df2a3c88e42cd8efe3fac00189c11fca441c00589a51b9a0a4c5e289bd0bee0afc38e82cd05de093c8fa42ef85b645d489481e5065a0b7216dc9bd0006270499e919d065a249c84d86af05af26bc7a788f0859b095c05f82e303f22922149cfe50a1e045c17e8ca91fd60a4a163c2fb15b90afe293832f27f50af62c28415074649bc809409b881a0af481c80610076026c6cf8adc857b16142c380bf0e2e18fc206903905c50ae65f18a20852713f410d841504ad082626282088203040408284d50081041e6658106850714ac6d18282851f1d140fa82230d6e114a144c7450d5a088a083c2231d621acc08342838e8e3414758800884d32fa454f4267a03a1aa4401816b020d09363a287af26ea116c632423b8e8a3e7a11bc9950f6a251a111c7ab0f520ccc54f42078e0e05da0f6c5790d3a190a0ebc70f0f5907362218bf30b65065e10386e0831b00a4458414d845e05cc99f836f1e46427a052c05f00b61462050c8f10be6381a01eccdb12f5005e26191b08023008c008803d002e14344e1403d8046000c05040178022005c011803d0af226dc2be857b0e1e00440a68501138202940c691b10962008c4bd80210986262c4699363157d06360118e4d2026142c118867b0dd61bcc36684630aa608841d091830b6902963bf8fe7137a429c5b1403d807a008c00889af002e008c4de877f029a029201ec023007a24349da9012807b008c0088017138226bc0a6803d202608c433d897b0de6118c11b8968807b008c008801713822c8401e41558be623c201ec023002226bc49388f10be6208a008c023002205544e08955029a143401e89c31fa225ec4868f7b11a623c40c6896909aa0fa4010898a831b12fc58241558046000a008c011007b15dc28080232026143428781a1138600549d5864b00161a1c8a1803d1b69004601180110c16000c4e0897b02aa23c2008c0230022234c48689bd0046057c011897b14fe2ba20aac023029a404c118867b0de6118c054d0a312d10046011890d0006270439188f1002226f43028a7f23e9004601180030aee02a459789c32026143c0b993ff046219ec52d91830de605dc0aa84630a9e01045a3801102050536011814d121a062e00188f1055627020a6c28d029a497458c827f1e464eaa0a6c023029a057e00189c0829b497409c828d0a02008c0a682770e2e4eac0058aa50d0e26dc4e18869137905363a680231e464eac2bb857b0afa028405a85b511a610b4159905f12a903f6493829f11e102a630580a081370474515403b865a4ac42069344806f183c05040258026161c01c401d804a186c00e809b101e00dc01d409b901e005a00ec5790c360ae458d809b006e16bc2d681a1073e0e6c1bb905f003a018204dc61b1d6d00ee2bc85af007616b2012c61b0049015e22e839f07fd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c1a98878839f0a34021809b0312021404081cf035a0aa42c18581034e32bc05a825485530a343a0876f0962020404385db07560f6c4448bef04ab21c414e887c8087026c0c4825511120aa44548043114a181c15e81d280870aa4454860d0e8215dc021837f115a21e415e80e91bfa2a044428871111a22441788628857b0a343aa42a9822209544448609013606240e9425584aa0aa404d82bd0aee183c2ed8ded0d4e2f2215ec2db114a07bc43e829f0573005457e42a98552229415f88a90c0a026c0c482b883df1ecc3dc81ef11590ae608881d285530aa407688a885530eec2bb809b0ea6183c44682a9115a19dc2d6826d07c20ae491380608573016c9f3817117aa3c0a154c3c1112215dc04d87530776183c16588790342067c030878905520af401042a9851a0ac413c830d1109026e0238067009201940228063003a1f3c04d8879031a22a415488ad0fce0ae444c42cd911a0b2e0238067009201940228063003a1f3c3f3889905561c8c18588a50596428c44442b9831a22a404d887905561c8c15488ad0616229415c860911122234165c60b0aee0af4574802110e22244163cb351ba63a0215ec4630f6a22c444287450d461c1c5d08b1c85730634454809b10f20aac39182a9115a0c2c452860b0aee021404088b10e8a1a8c70985d68553026c43c818d1152093612688a505470aac02380670092019402280631d164fd40ca85ff03a5093639182ab0c0a3aec57e87b903df2d3c44241ab810a021c2f086d081d318440408083205e03b44388889111a02bc26080e88137026c16d416386a6229204dc04700ce0124032804500c600743e7809b0356029c0f788ad049a4fd415d85ff0ace0a8c13d87b3110a22c445282a910e20adc50a8163111a330c44442a98102020c15a80e88547011c024806300ca019c022824d27ea07bc456871d01362dd2126c1ef115a026c126873518ce023a126c57704f61ecc44288b1114a1d14351860b14b61c1c2ea85b1246609341ba826d17422a7a0f7c1ab014e026c040808303de0a8c13d8885061e09dc15b80e910e10a8e0f7809b148107be14682b104ee0c3c44241ab83de21c415a82a303560a8c0f78871056a026c8d842a384f622141518f5311590a8e13d888503de21c415a809b008e019c0248065008a018c3d988b1114a1c1c6e991e725e23584305885d27e907be0f78885056209ec13e82e706a109ee3da82bd115907be15b827a82c705cc26a845d0e56157c0a68a9e813704443a6804700ce0124032804500c607bc151809b1112058c45682a910ee4fd2154c577012a183c05c86fd1479058e04d888905460ae444884b1003a1c74154888d07d22cd444a850502c63a046e98afd1149058e38e804700ce0124032804500c61f3c3b9816285531d3404a42a38572224425882a3115a1ecc3da88b1114a221438386a30a563d9480e909719150a8e3a682bd110a0c3c151827683df07bc15488ad04fa0c3c44282bd8f722bcc45242a98e9a1ed4442827b05470adc04a41ef8e9a02140f785e10c0a17fc30488a5113222242bb8095011e16bc3a982b70cee223c442887d115a381444041ef995606ae456827d05ce0c3c1a8888482c70aec3c5401d82c60b2c456801d035607bc1518eb711521c7416642a383de00740b182a31d6e22a2151c1ef02c60b2c00e81ab115a15fc30285ff0c12229444c88890cca00c43a981e305261ccc4488c1910e107be165801d035622b4442818d11521c741588afd114a4764304888903c62244010888c835722b415e888503de1ed41a988a8803b0b2c456808500ce01940318049008a021c02381ab114a00749fa865b0bf61b4c15e81ee803b00740d588a5059622b443c87290e821d1445490a705450076154801d0d5a22c200ec01d02c615fc2d7800b1ce21922154c1630afe0b1c15485d6858f00740b1857f1b090aa62bf816301aa455a151c2ab15f906ae00e887900ce01940318049008a011c72293f502c6072c0d681aa8397065404280810396073c15182ab0552180444288a910e23b2444441ab84aa353a00ec8790afe019c03280630092011402389f3003a4fd40d381ab02f6080c16382d911490b1e16588ad02c615fc04280870cb617ec18988a90e820b1c2eb42918cca0bba00ec9f310f2058c00e82911d222292148c87913e6007416588ad02c615fc18988a90e820a442eb86ad000500762d582cb115a0bbc4528313115215fc323801d23c50c4e39482ab06171ecc57e42ef8afe0b6634d86428597058c1658a0711310b2e16588a505b20e3c44287b905b7063445442d982c60b64454874105b60a343b542db9fae0b2c45285fb0b163cc216cc2cb114a17ec16bc71f059b04448ec42cb82c615fc34d86670c86190437586e90ebe083c20f8233152236620ecc87905563aea0b1c1d902c60afe014800283b30954023804900c60194033804503b24fd42f08085010e0afc4548611114a0b2c25882cd1fae22b432d8ac1005248f436942cd83b2178479842cb8bc202140408e13057e22a430a8611114a011c024806300ca019c02281d927ea17840e988890afe0214040808707ba0f6c2c783ab1ce60b1e34886d0857f011c024806300ca019c02281d927ea1c7c2f09219057e2294309809b11110afe5028885057b0a2445842b9896a) (ReplayFast.packedGroup 6 0x23bc0828e5f0386238c2858454834b1c4c7798eb1141504c60988173049e0adc0e581d3034a1e6410ac37103fe38820e9c4d502e63c0c7d9814d06d601cc54f920f02b215020d2c173056e1cac0528e20826305cc15b845d08b2417c47880f98e263ac41b8882d06d500de46f8037096212d4470817301f204c4478417b82e60adc2ad81d30e5614a422e800920be4e02098c52b0ab503e601b84b111be010c0b984b511c20adc03988f1004629dc05ec0a508ba417c710407388c63ecc0a690c4808705cc15b8043042900de3a788df006e03e405e813111de295415b82770336400c0308b1f014e23942fb88eb0cfa2cbc0394131817a03e4472874f006e06944e285f711d6072c4718583026205ec45188f08263237c15b813104fd072e01188f0834b2ed447240bd81f21d3c01b82b704ee06940fd80bc80e7406447188df002a2fe424388ef0a0201ca07cc74f006e0adc13b8279033e068405a87330af61d4c47588df002a29544fa85e111ce2d5c1fc80f9143906ae2bd860f07761d1420240378356417c18788ef05f223643bb82e70e9a0e7c00a878d0f1e192c2808a6113fe00dc0b9845d09aa4bd42ac83f50a4238520d5c30f11de417c17388df035623a40e58a5483b305cc2b741cb91ca17842fb87d511d61a6c22f86690dd106ae42788e4816f1714871408b9fea2d6413e4055a03a0022017cc89016d00ae015886c805b172c2ed402b909a072c4338837107a0a7c017802d10a200ac42d852b1bd22b5456481f118ed00be8518848805b21340e5886700a60152015c1cb002a219c0d5885110da00bc01581d910be15b441b80530be64bca015c84510ce00bc0d5885110da1d1c016802b00c620f44208323011507be29e91b683b31d1c34e81ee805f21b40d5885110c60764419824d108a2b542f581ab10a200bc5e6883d1a0a402c42f424d856627920ecc86d10c606ac42881d91092133c126883711360a7c41e424d835621443a387b9108a14ac56a87a902e6210c5e641d990c617ac41e824d03b24862126c8630bd606ac428886d0e8e014c016802f0536211462085c110be1a440f7cd05179a1eaa0ecc4bf1099074e2968f7e839f28440f3831a839700a44364055891e01520d5c1ab057e219a0d5c739091e213402ac4b500a9069e30785770e920f0456285db07ea2cc40bd843f1f1202ea0d1c9851c0e25d20c6d347243105fe3098b3d04262a8a0bcc915096a245a0b2ca47135626cc912893a82c747244df41119b721df44cb40efa3d2256425f896a81db079c0ef8119021e102c03040e98b620dd452c409b8e8a018a043c4c3015e1632042c01513b9020e7c48081878203ba033c7151f1205ec2d74065910e27fa031c92f19e21aa40bc40498cfa2a42023c07100c1011638982ff060e292c3cd401d803a21d2021c3111e0500760c688a900c601940238067008a012400e88170be60214040887d053e38e200ec2db010e221404188790e46007445286050f7245ca00ec08310f2021c442809b003a0934021401d810621e4043888501360074021c8ad05e21ed41a8401d8106010c0bf801d0c161c5c71885ab110d007604188790086011c033804900ca0114031801d02221f3a043c08310f2010c0238067009201940228063003a1f3c04388a901d222940768111a7ea1f9c45682a302fe069a076c0e9114a020c04388a900861c4c38b860b01da1824444811102fe38c40d185ab03f610141ef86f28223020c43c824d059a22b2076c0e9114a020c43c808711521c8c04d80430e2603b433b88ad03964762076c0e9114a182c0418879010e22a4391809b00861c4c38b8e4702fe068c8ec805f03962c0445640e9810621e404388a90e46026c3028ebb03de2bf2043c0430e2e011c033804900ca0114031801d0f9e044407488a502ca021404380ec82230444074c09b010603a443c4111914a181c40788888107010c3898163010616e445440ed81da1b42041c04310fa093c440809b010a020c088888504f6073a088c16300861c4c00e8111039622b418781ab0f31072e3d981cb114906ae15b830f15ae2ee421888a503de1a240ff933e8223058c08881ab115a0214043830f0f32192c5dc86d31149073e191834e82c7058c45481110136005404a9218839722c40e2c6a3044506ae38e811101364762088c0430bc21824088416382c6010c38b804700ce0124032804500c600743e78085010e1b1c0b280ed0da21784303811180622222076c64b0c9a193c44c88ad0c1a225a04dc043022222a41468713008e019c0248065008a018c00e87cf0ed61d5427293f5114a059432681aa8087011c033804900ca0114031801d0f9e026c0c4804327ea159c07688a9038a22943268a02838b011c024806300ca019c022804327ea03b445485ff03b2071445680470092018c0328067008a010c9fa80ed115217fc04d81890396074c13d8885056a1cbc43841cb808e0124031806500ce01149fa85ff05ad0716023804900c60194033804500864fd407688a90bfe026c0c4801d17ae1f3a076c0470092018c0328067008a010c9fa809b031207140e985fb0c0222940768888838b011c033804900ca0114031801d0f9e010c9fa8085010e07142f08611114a059432686d0838b011c024806300ca019c022804327ea073c2fd81c5114a)) (q (ReplayFast.packedGroup 6 0x12635a853e805302941ab836d009202941ab836d1e460d6c35590b9005226ac4c0836f051a0a842f08d2906f7257c30488e686b72a7c401834a86af08bc36c834a854325c44d6871d1c0d029601489ab00a60ccc19a80a5153e002448e817302e20d74354845b1192497c37882a10d0e2af42f0911b18ea02940b88333066a002422d835d24be2af44d680290d0e266c3548bc513560e5c1ad83570ea22d2413b890306f6239a052c333066a002422d8a9f0aba0294199833500120d54791925e814b239c0118333066a002422d8a9f0aba1aa41bb80a5135a157c1cb891d066224d401489ab053e0e441c58431120614641c9923302720a0c13c868d06b2169c37843978e26088a1c9c29f126a091419089ad0a320e2c09c890304f20adc7014391805226ac48e829f002a0ccc19a800908b62a7c2af84b10d523d64374438b92e2096c2e684d50707428c4af437f846239221bdc66b0fce269a1bbd22117a90dc62288e7686c3190c7cd86ee843f002422d85291ff107867aa81c2837f06f40df81e1043e34521a9ccf711b50d4608c82de869f0eac7574217842e455a135c9d304a90946128826a869b19e458a402b815602c4015428189360a042cd4129820604a47f84343850e124c2cd433f8c261a8c0bf908e867b30041a541cf8b0e073a19bcbff12b5000e014874d00062652147ca3b04ad05961278a1a80db0a3c1c7879b0f3201b419889230046265400a897708d60592036c9b31356008c4ca877908622f5428b8b4f15aa07e44d08977130e01b403f8cfd124501b601182ef21d20b74204806c864f248c4678ceb13d2259218eca910f3d07ee02d917f03f6296a18dc5b31d3a16d218cc5791e8e16ca18bc5870c8d0c4e46484bd13010c4604c80bf09f90c2e70888ed1db6248a17fd36309510bc60cf8eee85df0cc402242db9a820b5c567402b859a0aca00ec02b003a3c7a16cc01d0cad063e00e802b031d0b5e00e83b4800300ac00042cd80561ef2165c01d00561f4a034c02b003a01a2026c01d00990af600e87c0856700743e642a3962e38d4472421593a232aa012cbe3084600920d2c4d51ba104c609889aa83370abc478417b8972273490c414d891623ba098c93b12a24b5c47640f9a56e24ea05ec64908863e3205bc53312750276700814c8087027426780bd166a0f0401b852b24fa2ef46f440378e9a027426780bd07d204c41e08b35056e005401b804320be117405b8557085a1d5c1fa40b78e920f0400a8529197605ec86b80f90e2e02da07cc0150eae02ea021c09d099e02f41f4874d02620f0459a8015006e010c0bd80f90eae00c207cc0bd013a133c1e090d7056e1d2407c417b8e921c543ab8ee281f309e42e2871a80870f0459a84cf07d20adc0398173185e49f46f4902500863e2413b90030336003c558888b05c60e5c10a8f45212a069205ec2b7013a01cc0b984cf02f6148407c8c2f017905ee04e82b702f601ce0b984cf00e63c0a0bdc74d013a04c400a803702f60a8c8ec4043899e30bc02142a3a0be05cc26782b70bc21f5458d8275073615ec9ff8e2082f71d3404e813102e6005401b82b708ba47643ea839f099e17843ea8b1b07ea0ee413a4131826205cc26782b702f6029403990a71c4229dc22e905e8223044441f427b8be626a202acebf00a909d605a9363020909be2678d830782218486b858326c5085603d920f1b750696615836681bb0c3c710821515e102760988037013a03740d2426980460adc17c824f153a0cc40d58d8102ce048c00780b504f1074e1078cc4834b0adc0d2825483570be43ca40dd856e00dc04e82690046216400a805302e606940e992190bc203740d58f6b0bd647ba0d5cb1b0aee1d140d58405016a0eac66a810084d300540d2814d03a74d1c3d981879d5626120a6c74d2432371c475885d133d037647086051309027609880370e9a09ec15b809d02620a8c22e826903a605343958423086213540b990b50abe017c06e86e907ea210c79c8541020a061c34d859d1bc608e60098fe0830f09bc13a904f1ffa0eec2e885d3030e02d206ec2b702620a8c22e872b02e613542af85010c320aa4053810502ae282c06e823884d30adc0a68131054611740b984d50abe1cac218850105f20dac197800908961ba430c8269014e0aa64c58bc312f50a8e26a905f013a05cc01b82b70546118c78181d3014a093c39942a38e9a09ee8538254813b13540b9874d013a03e4962905f1756429c04e92c5006e0952134c24f04fe041455890cf05c5027615b874d0a46149c004814d013a0adc29185270012053401b874d0efe1fb412ac01504aa238457e898484ab005401091d911be18144ba420d841e0d9a0a6c4d502e6118c0a68f0282630c3c15b813081f311742858558808713540b982b704ee09e40d0819f016a1ccc7c4857b07320ee422e83870846156201bc037053e010c49340bda0be0832021c037053e03e426a8043124a05cc15b8023034a09547d980bd0ab5095601189190eea0adc12a871d02e62a7c199836b05ce417c22e8b790e5506960b981a484ab05cc3d989271242069613492c481f300dc14f84d5124e05cc6448713056e06941118105108609bc07c424d88ba1caa098c1731b4100de3a780371912093c38c82b702e6135446f813105ce417c186830f04de) (ReplayFast.packedGroup 6 0x1ed44cb89991e2e03b425a84c3097e25f4462895b15aa0f8c9c4849c81db000c4ca8045128e0a6c076921e82bb01144a3815d1262000c4ca899312da0bbc25a83bb12f90bbe02289470006265414d89d912d9099e231833e846f2664133897d008a251c001899512320a6c11b88ff0e460bbc4ad84b907ba4862177c003132a2a7c177846302fe263c47185f3046e23fc3918045128e246414d826712fa0c7490c4237800601144a382ef04ce2bcc4cb823707650c7625a896c85df01144a383af1326099c0018995008a251c3dc83c484cf14ac4cc41f595e6265a08fc4630c321bc2076c8e3008a000c4ca85e10c1217fc2f9895b131a263c23186771d16489c9f340459332011408f8a9f0d72263c35a89910ada03b44c98003132a17ac3488919174e238a08fc33707a207d44cc80ed132601140018995063a1ecc4cb82671ab60bbc022899901da07d4001899513260c743d98997169e263408f833711fe24644c78691047a000c4ca85eb00a62b3c1d58003132a1c8c029870d243e119c2588491191625f218ec0ed0772264a177ca4705de3caa133c38f1c7507d61ed899880734c1401c40ed808a03b413381f5132d099e36b86d90cfa2af4548851702e20db4902855c84770564225800883eb011407686d913321aac3548a9f0012099c791812081db0114001899511c603b42f9898f0d462662076c003132a0cdc47f80ed12b6238c1558463243e2664258811312da130c46240ed866e23fc001899511c625b415590a2808b0d540228993063a238c19b88ff000626540fa80ed131e17cc1bb895b02ef118c30c86e881db01144c9831d01da265c3058177047626620fac355008a264c0fa831d0d0e05c41b6835713310c764c6831d11c50d8e3d7932306950c760fa83d7008a264c1aa8003132a21744cc90b9069625f411784bd063a0db20fac04513260d5419b88ff03ea118c4ad836306ef0f5c0018995243e12e44cc90b912f90d8e022899303ea118c4ad800307ba26520fac2e707ae01144c983550006265419b88ff0e4607d43258f2306c6263434381710ac212c490c89990bc20d5c378436391c60f5c0018995066e23fc2ff8c62863b05cc46241f5808a264c1aa86ef045e0d2c4cc40ed808a264c1aa80ed063a263433b8fa90c32182c4ad81f515221184377822f218a25f44c7851b0006265442c8b6083eb19dc0fa83de863b0d54022899301da0c741b181f50a9a1b941b64363863a01144c98355000626541bb879f157a05c41b58561051a12c442e88e2863b01144c98003132a0cdc47f8a910a2a118433e86e90dde17841b188e30ac20aac1e940ed81da2a4428a84610cfa15741b186ee81db03b40fa8abd0dca355a0fac4611f520c743738d6481db0ddc3cf9375157901161aa83b5132e03b40228223133103b60768991076a265c1aa893113322d3c56a81f519c625f448c8003132a0cdc47f872310b22e6a1dcc00307722652076c3b5071e265a023c1e503be03b400484071f92011a1dac003132a0cdc47f872307ae1b1c1da43558006265419b88ff07920d544cc43d38962487a1dcc33707710f3e1968b8e86ab0d5419a8333153e246400483cf071e0f6c4c8898f07a611dc4c943d388b62abc378837723261e6a1e7c003132a0cdc47f8723132e0f3c1da8aaf0de2178490c84b10abe155c0b884310a310ed6001899513261ecc1da43cf8006265422d84591326256c3d983ce86ab000c4ca833711fe1c8c109835507a6266419a800908b611644c9895b0c060fa44cb83e78f6647621e9c355000626541e9899307ce26341f48d77132d0fa63cd8c6f0f310f9e1f38b4f132d0f9e1e9899306ba084c00189950f66266454f8da50abd0ee61dc88fe87bf0ddc33b879e87a70f4c1098a9f13310f4e471835d066e23fc2af84b113320c8400189950662246467a83e719ee21740d6898f0722263219bc999066e0f6c4c7433787a6264c00189951332246419b86910d3a26442b683ed11c50cde4cc891907ae0cdc1f389190366238a19bc3d31326000c4ca833713320f5c38e834b217208bc4be83df07d2302446243e9856e05cc5f443e780062654029832106622ae449843e188b61184004905f203a0ccc11792c087bf17841e9899300062654694895b07bb182447143db8e8a39d475882230d6e00221e9c337000626543d983d70e3a0ed219bc997071e26445a7898d07b625b419b896d07a6000c4ca85f712321c7c021876111890f6e4cb8af313250f661c78a7115ae080c5a443d78006265448c829f11c50f4e0018995097e130c4ad804311890f4647f8003132a0f2615588e28767000c4ca897d11c60ac41d943c5876625f21ddc35b1331032e06582d682bb05740018995054e0ee639183b595fa238a0aec9991326000c4ca82a70e4605742958a9f12fa1d648ec84b912b6118c0bf88e30be6263a0aec993076a05740018995054e1c8c3ac84b10abe118c4ad84bf12d90ed65c68918876700844b642c7875e238c001899523b2220c57e85f3131a264c163898e875f000c4ca82b111c50e9e4c6802313490e967c484ae8737374c81b43979ba63ef21c9c69b0dd90e463a28fbc87171a1c76a435b8e8e3afc67880090a7e4e7a150c6771d16182c0d087e2839700543c687911642008c6f940df8396238a026c0df0099))) (q (q (ReplayFast.packedGroup 6 0x242a013c2bf001a00ec003811100061dd47f2800b0d5a26b43598d5b137e04dc01381530232043c5f1803917e6107c059807d24b601241fa40b3857e001c7f2800b00061dd435689ad137e129c024c4b11db9009e01d800702223f940058d5b06724a4c04880270e8e01241d24027857e001c00187751fca002c35689ad137e1a7426c85eb1ab604fc34888250dfe009c4c4403b857e001c088825700061dd47f2800b0d5a26b44df8d5b21a2053c0f380b3019e3e9c46887831311009e44982da801b0afc00380030eea3f9400586ad135a26fc34e84d90bd604446ad83390dee0034323926f007602f416980b3004e055c0a491d91fee1eb481c87111bae0e1a013c2bf000e3f94088800b1ab60ce434e80030eea26fc0a8815b004e05ac7fb4027857e001c00187751fca002c35689ad137e1a7426c85eb004d05460038fe50e96002a09bc00700061dd449240b3800e000c3ba8fe50222249415f80b3137d02f60038fe5001604446ad83390d6a0b7c6ba814f021e382c030800700061dd47f2800b0d5a26b40888d5b067201f492d839925960e1a03ec2bf000e000c3ba858b1fca002c35689ad137e1a7426c85eb0d221bfc757403b801a001c088824f00760a3a01ec0490f5900ee2c580071fca002c35680030eea0e24889400d800e3f9400581111ab60ce431e800d05ba3cfc91a400d857e102c005800700061dd47f286ad135a26fc34e84d9022240e47c08ec28017001c7f28111007a003400585850075002e005803d000e04447f2825700fa2a7a005c0070222002c00680df0e1e02f206fc643008e190205ec007022206bc7f2403d800e3f9453e803c81670a6c14a8953153a242a01ec007007a1ebc7f2403d857e003432180070222002c320804703ca000c3ba8fe5124a26fc190833906620b5400489530822101c14d803901661c443a389890e0a1bfc1428f11018600f446840b3800e1ea47f2403d81663fc201dc64303ca2a7a006c00700061dd47f2800d0bba0f6c00380030eea003433284d900760afc4df860511dd00ee15f800700061dd40068665137e254c417922d004f1bdc8ec400d800e000c3ba800d124a009c01d800706963f9201dc00700061dd40068925004e04447f28c010f55009e15f800700061dd44df8b7f02223f9437b833112a648b47da400d857e001c0018775134626fc0888fe50dee0d6c492892f0e8a26b42f2800d12a60a6c0c6400d801a2f12008c33d00c5003619882fd06c5002e00381110026079c2c38a57017a3e3421c800b19520bbc73c8a108017001c0888d1514ae004c0f385871f1a02f421c800702220544097843d0ab9001e011914d001604740068257017e079c2c380070c922b6c1638f7708260f3c1a0400780464534005800d017e079c00384ed00760c5a003c023229a002c08e869f09b20ecc26e800d04ae02fc00383a701be057c2c3870321fa002401e8df6800f047408b8011000e2f8c27a858723be009c0308009279637da06fc02302be0afc26e83a700464534005811d0d3e13642fb8473214e094a01dc2bf00464534005811d0d3e429c00680bf07663c8c69f803b00b10036011914d0016047426e83af074e057c6fc80df001a447415f85850046429c97c869f0301037e15f802302be13748a6800b075e0e9c4e1811709ce0e8c5e290a709b200ec290895513162c1c06f400d857e008c8a6800b023a003499e869f214e0ebc1d9815f134a00ec830400d8046453497c82bf00462a3c4e0400b801a008c8a6825700160b8c65481df0132404c10d400b82c6008c8a6823b039e0afc011914d02c60ecc11d8fd102be243409b82c70016349c4d28df9104504de011914d02c60ecc11d8d2d05c20c049e2838d0132008c486895504ae1bfc693830300c204dc7f880c302ae00240f282e506422e42181c023121a25540af81df040a190c2bc89a51bf22aca180c2bf004645340b1823b1fa20c44170c02302be46e40118163229a0be40e7c3011f020c0c20681cf05c108ee17d9039081a295c1704163857e008c8a6825704761034209863d05ca0b8c1e792051f023f44750816309f20c46011815f002224344d28df91615058e15f8ea100463f4423981631a4e057c4bd898b1072255211dc023229a08ec27f84fb0132079c18b8f23195108ee011914d04ae08ec1f882e1a0260c4211dc1df1dfe0b8c11082050c8e1c5411d84fe801b008c8a6841508f22a5c27e9013267a112c2c281df24de08141708f3f044200321d9c02313850ebe08e811708f210542c2800726e64ac40308b5d001107be85c81ef0d5600221c0c7150e1e07c425783810ba20f321bbc5791bce00e211bd06712fd07d611b81f486ab17845d3433f8046000a0bec17d21390cde39d8c24863b112c21f8558806b095c31d803485df079c791802485a3036c7f840599ab60162044c08912750b1e2c38a84846f39d429f41f59cea1d145638db681db0be4127881c80ab005489f40458e8e01146cb853e808b1d1c2c480548007000c4ca8045128e03b43dc896d0e420b4447140ed81da24620aec463098e352a076c993000626544b68721008a251c14d80ed11fe05743ac815d000626544b68721008a251c25a84c3097e25f446282c712b505760228947000626543da81f481db000c4ca8045128e264c4b6823702ba) (ReplayFast.packedGroup 6 0x26ac4d68cf3057e252c4c0891d135620e461a40238052009434e8e7f006a252c15f80290d3a33e40128e7f006a24744d589ad00462a7c004814b156e0afc4d58313093a4c5a011c2bf00521a740128e7f006a26ac48e829b126a008c0018cf9130211bc122800d2236439401c85631a2d00e615f80290d3a33e401289ab19e626b4006911b000e452c32591b10f160c4c98b8501007900d6011857f198e056454f8ac30432207c278837d1f1900a615f80250d3a33e487285b700523cd4098869d001a00940148f35070a00d423180390bc2179437889a31266246c4a482250f6a0a6c7024039857e003401280291e6a0e1488d8039127a243c49480478f6a3ed201cc69d004a0c841c28cf9007100f623184d50ac2155c0b78a9f178a427a01cc2bf21ca00e4122803d13a60d4a01ec29b029a00ee3da8caa8073249448887b5042900d667c82bf0046000c88d800721ca00e401a82bf223631f401d81e9128100ee15f8c7d223600ec437883b12cd00ee15f90e513c6262201cc2bf0072249449189111226245c63e87b51dd100e615f90e50046000c01c8c7d053625244a08945076211bc25c828080730afc01180032236001c872803581f2261c64e89a080530afc012869d19f214bc5cf845b26fe1ea438980290aae157401a84db0d3a14bc3d487130e1e00949bf8b9f02de03c407b8d45178a344406f84111fe100d603c84d501b605d495f8fbf087a3fc420883b7089900a634e80250a5e4dfc3d4870f03021c4c78b845b173e01e467c800d005204e409a812f0276157c65480390c8211343258035093a0edc168403589624c7415f802718fa00d201cc45b0a5e00949bf8f170d3a1ea43878029025e1c4c09d82e300f618dc1b040359d42446c90c40298d3a008c28c84231a21009615f80250d3a088c3d283db00524b141988321001a0e3c88d8cf925ba00d43ea8e01243100d615f892301f2261c4768c3f119d00a615f802507b602945e6845b0d3a088c3d2800d071e446c40d86250dd21bc43258bc506b20d749ba91bb0abe0c2c2589219004f0afc01a4025801a0e3c34e82230e1e0f6c67c92d506963e541178be906da00943208d110c963c8c014830d057e0a3488d82c303b2206c013803592ca25dc43289a0804f03bc90c40258d3a0d2c96a852f001a0f6c01180250cd218dc20b9249002606f2012c2bf045e19548f5400d8d3a008c2bc8665001a1904012802725aa0d2c221853123d62fcc1f08dac804f1a7401280350af21994320817723c63f72012c5790d3a1994320800d0046347c22d8bf3004a32e400483391fb9009615f869d0cca003468f845b0af219040118461082e33e40bb80250f5600443d783850a9a152429880271416178400a8a0f008200e44c38965135626fc4bb8df317ee0c9c05381028073005407789d3243100d6006869d0cca0b1c2bc8641008e008c1988a9d25aa16a40e640278cca15e42d7804f1d2100963a2915f0c160dc2006c66503d9002e5bf82bf1ee9001e00384a10046450a003c2bf000e000c3ba8fe500161ab40888d5b06721a7426c89ad0d6a26fc37b8925001a00941278c4505ba051c0ef88ef046a3d3c1b68ff6804b001c0018775124a3f940058111004e001c0018775004a242a013cd5b06721d1c01e4025857e001c0018775137e0a540058fe50d5a26b434e84d90bd61bdc0c6400d857e001c0018775124a00940098fe500161ab408889ad137e1a7426c85eb0dee00e40068f890319003600380030eea249401a8111007200340058fe51ab63ac415f800700061dd44858fe500161ab449289ad137e1a7426c85eb245a208a006c2bf05ce009400380030eea04440058fe51ab60ce4013800d13461ab44d689bf0d3a13642f5874700760e742a59347207248b452a403b857e001c00187751fca242c00586ad0222356c19c8027001a268c2ee89bf0e0a34ec2d94035857e009400380030eea04440058fe51ab60ce4013800d13461ab44d689bf0d3a13642f586910e063e041ce840b1d2a354a012c00700061dd47f2800b0222356c19c8035124a00f415f800700061dd44c481111fca002c6ad8339004a4a4c04886ad135a26fc34e84d90bd604fc34888250e061bfc2de85bb1a8206dc16b4035857e001c0888fe50016356c19c80252526095c16f80030eea1ab44d689bf0d3a13642f586f70e8e26244928039006a033c60488d0806b0afc003811100061dd412b8fe50016356c19c802505be1e843a386ad135a26fc34e84d90bd6056c099803512162a74916854b268e295201ac25b02d63c12012c0070222000c3ba8fe500161ab46ad8339004e00344d185dd02a6043c0a3811906ee079c0128be3083e1572013c70f0e2a161c2c281190069003615f858b000e000c3ba8fe500161ab44d689bf0d3a13642f581111ab60ce437b800d0c62228401382dd05ca3c8c102814700c210ac4928039243212c42b0400d8076003415f80071fca002c34e86ad0b16188201cc2bf007226fa01dc2bf0b16001c00187751fca002c35689ad137e1a7426c85eb0d221bfc1a74027857e001c00187751fca002c35689ad137e1a7426c8d5b02221c4c127890b202e3ac44a9400d800e3f94088800b1ab60ce40068257004e34fc1a84027857e001c08880030eea26fc013892500730a6c14a895305f2)) (q (ReplayFast.packedGroup 6 0xd540488015276a16b49f3838908c6120c25980bc8343026c01e856d012211ac3bc801507650136078810f0c96291c07c804d034206bc0db80db02be081c01e856d01220cfc23580151a0d06be02681a101f2291c04880150c9606bc0e781b514ba0ec20dac151008a051a0d7cb4f0099068602682d105722d3c06d401b8aea006a026c10f0c9604440d08219035e0b4415c80df01b6194c328815f05b2162c044807d05d203c41918091002a0464032803d147e321455c80b1036a01345cc40659596046c100805f00ca15dc3a281e885b31cc40ba811b00ca15dc565805f040207a60f48379074106be0d0821900fa02240888091002a043c32583b9036e036c0af81af042205d20d7c6590b160ba407883230232390c0d682db007a06bc0da8c8501620b645ce43bb807a05d459c43b9811204440d0807d05d203c400a8131077228fc01e903f1d150ee6098808902220ba407886c1007106860d081b715e60b420d0c0890c9606841dc8e47077e04c21dcc2b9159a036a0d0c64b03420ee415c811b01b50ee6098819f0342022432583bf0aee182c63c83b919120eec388840504da4f9a1dfc1af02210eee0888297033e06840788089148e024400a85770542036c17583b9077602f4133875302a204fc03087891452030c7f8878f0a0a04521ddc3b90c9631e430583d51c950ee632583610e8a057a16cc03f0f960b62103c60b040d0ece68380f086f30de467443618aee182c56885ac81ab086c1b88423149902fe12b800909d6035405f435386c20d4a13bc27904ee04ac1d9402d8aee183c3a480831d020f0401640bf817e0b921dbc23d01e10d4e1a98060876b048c00780b487671b54677817c84df184c13743b18f321e5c1a98a90875f03e438643a7a11223ac304896285a3043c06f864d00710ae6087864f01bd07d6140874503ea01f415c89070d4642cc79e8fdb1f3e23f410c839704ce43dc15182d0874b1d1440287ac80cb183c2bb8064857301f446a81f5139623dc3dc82b8806b1ab43a2906b006a201a199c60f0aee0f045b880fe8503240c14083328737070c19f433391ea07d49834281850207d403e8f171216272c19988fa86bb17c4437433380fa07d447b87b506b63ec2168c86f11f10a06483890300fa07d447b87b9002a08644ee41f591aa01f41998281042a07d430485f311f2240c231817f153e4232140c3a5120e0cfc14082d105122d3c482890b05a642fc47d433380fa0ccc19a8faf074e3a340fa835d120e0a0416886030e8a1adc81b88f886bb17841998a9f1f5e0cd403e800d0d52116c37886e906ba08c42ae88d5169218242f988f912061d141cd43a786662a7c7d7807d073223e410a88d50c1207d21d2c21503e90e8e66d88fa8733116426a8fb283eb235400a807d2432005403e91d903ea241c022839911f907d647983a3050607d439343a391fa1b1c00a807d05a62d3c168821524320e6625a88fa852f2744078829702610e5e5618396872305bc1a08558871b2bcc77a438789ba15021c2c4dd0a31003e26e800e82471374091437789ba105a001c4fd00050dd627b800286e313e400140bf817e000a08ac11500050d8e207800286c3144c0014117822e000a08ec11d00050d4e288800286a3149c001434f8a46000a1a1c52100050d062878002867b143400143278a16000a18dc41300050c5e206800281330264001431388e6000a188c77f000e2da2066c5810e92004c1e38404818b3a4406240cb819a032a185c57f1e010c0e28a89e0849722cc06d402b8e92389200dc01b0055069673e86f8832306941fa41598852092a00fc1590321007600f801c860341840af428b8e220a2a177c60f14390b8e35283be85c3183c1fc422b80be08aa16dc6a3072105e60bc80f0852719c414942d79bf2057a16acf0701bd0b4e6ef807c85a3376403e40eb81d60442167ccf300790b1e9a380da858b3dac01e42c3a052043a15fcea301110a568bb810e851f37ec0af4285939e0242140c9d700f909b61ba826c84a71d3c098423b9c2204c2111c4fb0005086e27f800283970afc0e54219857e3a8210ac2bf061507b615f8ed280db0afc03641e9857e0c6a0f3c2bf064d03e615f80f8816f0afc05b41df857e2ad20e7c2bf1d11073615f8d8e837b0afc7674095857e02520dbc2bf16a106be15f8ed682eb0afc1674163857e362a0abc2bf2459054e15f8d9c82a30afc8c5414f857e429a0a6c2bf25b9052615f9228828f0afc872413f857e3f4209bc2bf058904c615f88ec82330afc4104111857e2542087c2bf136503de15f82c281e30afc49140df857e26e206dc2bf137d02f615f896481670afc4c34091857e25da03ec2bf1211013e15f88ce80930afc313403d857e26aa01cc2bf134100a615f89c6804b0afc95e402386e21752008c5e915ed003615f800d0d3a33e48728025070a008c0088aa3007200a44a88929129224444a282450bca274c46d8edd03660d0a014c2bf0d3a003467c8025070a008c0088aa30072439401e8029127a249414d814c805300f43da8028807b0afc34e8cf9004a0e1401180111546439409840298d3a003467c8025070a008c55180390052246c48b85e513aa2452014c2bf223600a201cc2bf223626ac48e894b19e600a614d8f3680470afc01480250d3a33e400680230136) (ReplayFast.packedGroup 6 0x1943418aa51e4604cc90f85e1032e156c2ae814507ca0fac2ed81270b61007e07881751849003e033833f001e02442358039012e07d400a80f1047a007c01a83a9007a05d40ed8c1680b303c411e846b028e0b0200fc067067e003c0878779039e025c0fa80f1047a02442358015003e05d4386401f801e073c026809700ce0cfc048803903ea00543a283a5035220c400f852b19f242cc0f88de9017a2c9c661401f821e1de40e780f1047a11ac1e2400f80ce025c0fa833f003e09dc258800f001a0a9c3a3852b15aa33e468283d700b23e240a583030c8a004c2ad837717aa3c8c0ee42a781d6288c25a8981202e2612007c2770962007c033800f054e1d1c2958ad519f20f8c41883d7197e0cec74c8f890296129c009855f08c60f32153c01f04ee003c04b89cb1e5a12d496741f980ce14bc9bf400f8962025c03389cb067e3c5c10287470a562b5467c81f920120f5c79a8f89087e210c1838b4502de2f54791800f1411081600a80eb040a12d44c089e5130909de00f809700ce07d44e587d5243d081600a8971060a27744ba401f80ce0e940d48e7f040a12c413b852b19f20f8c85981f1067637a400f4277840a025c03381a904ee12d401a807f03ea03ac0bc897f05d21b04470427780ce025c4e5894304ee42cc1be42779286019c04b89cb01de099c1be420580ce06a404b83a51cfe272c00a82050a5633e485981f11bd22c9c90c420580ce081401a81a9012e272c00a827704ce0a6e151921884ef272c00a82771292253c2fb921884ef272c13b897f0672008213bc33f1dee09dc3dc82a684ef11ac5238053002a386c4d8420592de025c4e5820390ba237a0c8c3ab0321025e566809683f338ec5184185849e04dc13b409783f2019c7eb8af3030a025c087820319f2037c1f18ad50a5600e43a3809110623a6465f8de917fe02f2101c14703f2019c19f809108d600545798acd1fae061408781cf012e1de41d741f99fae2b3414d81f90962019c3a38af30a7214ac56a8cf907c606141c683d7012e08141018831067601ac65f8b35003d0a6e0fc817901d62bcc566829b06fa12d44bf8a0513090df64b78a0512e907e656681f8855f15e43a286ad1516190c10b881f1f760df48f183ed1d8907e657981f9055e0ce64a487b9133d0abe033833f15e63f5c0fc8305030a025c03f8053055e1ee44a68c9512210abe5798921055e23aa182c9750f72250a0fccaf303f20c144b741f983f20c160f68a5483f3372c4ba40978a720cfc182824f0f362f540fc8ec71f161b5419c800f012d0fc63368797150e04ec2bc86430c8207dc521806087d30c143cc42d7802a2e0a150c9350be623620c1c1bd0eb1019e033815e81eb191c1bb82011a55030e4a1894903be2502033c183248a060c73080f502a2019c00a895512f6249c49f80c3134a3a2c150818907d1030e14d8a291572030c0d681df12d2184c1e08de90a5a13a20efc4bf0bf903d603381df0cce2bcc07a8f170af22a1c3cb8d1317aa0cf40fb82011f8a191c695837681eb019c579821512f626944c5890d05ae03d21f7c0151e6d077e0338f17248a019c0ef86770c1615dc4438c7887d32e2448642c993161e144d741df802a060c52389a5141e262c49389b7059224fa0c1cf1700cd035e08e835106e1019e0af818307e60fbc1f481df002a019c06b92ee87bf0a5c8ec40d78af219b42638e810c1e0f043a481a70d5e39ac3d883df073e0ddc7a3406787e60fbc1f49147098e3a0430783c10aee1d242ed84a3144e3e24033807913e2035c3418aa517aa05bc18e421da51224820dcc9dd0371060e14b818303be00541f8418387d20fcc26383ef0c1e069c3d8839f04ae40cc30783c10aee1d240c1821c87e70a5c0af81df1cc50fc64d789dd13790fbe500815e87bf0c4c1a184a4854f17dc66d8a05054e23f20d2c31313dd048e182824f17aa0cf476381a5024602d41ef43ed991239b407f43e983be0fa45c0815e87d3258c06f8975097e0e9c06f81df00a90f7e9a6812b1df10f762208376878b051c38641db8efa1af2001c0031c820dc20d2c1db14120694007412380263be409180771ada06921b1c36307890f5e31c8c5a852f0a5c4e9811087a723c442e89a4862f0be418b880b079e002408e8c4487a3375c2d643c986622b5218dc50501210bfe26590c51f120efc3a482fe862f15fc357831a830319040c0831700c10c6e18d8640878f15dc58643c5869e0dd21dfc4cb0f610ee608b8002855717bc2f5813084b7096c155823a8443118c30c93b527cd084e10982210dd50ece0e1809086f309b463c405f97da013a02dc05f00b60e121aac327068201821a6cc8703210b66592807c85a304ec3058e47069a4c3204bc123012d01360268219867e057a0f9d1e3246d07a608e835102d60dc418981cc82ef116c1a7855c803715cc00d404d809a05dc06d81e906120b420f4c04d02ee3c5c06d41b783e608b47af41b59ede00220bbc17702bd06862318c8281630bdc0588f3282ef043c15c82bb009a03c4325835b013602cc01e81a10d2205dc0d7c0bd16f604c20d0c04d0572018c387809b007a0d6c0598091057611ac078810f0c96068411e807d035e018c04d803d066227e417c826902ca04ac0f38251239a34640bb41af81e215b4098823d00fa0244282846b0c96)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c10a82bf0b220bb42408c84811707d412d81f500a6022a043c00112ce2a644924065806a1f540008059001a021c15d833f0a0a118c0fa90f31826019425880970a560d6c952855f00b62d2409992c502d24dfc09dc1ef213e0022099c007189e22ea04bc007000212c400682bb08c60cfc0a68b130f6a03ac395811300b62d22032c06503e9021e0008059001a07d401a90f3135a26d42f2808702660d6c49e823f012e23ba099c00100b2021c879818c810f096c0fa4059934a243401a8087135e25a425f8058810f00d43ea8001000e43cc01a890d010e04cc12d89af0aca476409f92c50686249c23583368267243412d80350591021e4868035010d02760008edd1359021e4d788d30bca304a01ac001000e43cc01a80db00fa024404e833f001a026c043409d82be00d601a813302761a8c04e8cf901dd02760fa813b04b6027209dc6a3001a184c26a846302fe1bc43748a9f03fe2d242ab413392f600d409984bf027601fc4b4413b896a262a099c90d04b60f4a06ec343062612a204ec00121e60a6a03fcb350c2609bc6e9828a806b000400390f3006a0cfc0fa800d013601fc06d8091010f01340448505189d01fe01a808700fe25bc06e8202810f1a8c67c814c80ff0cfc04d800d03ea11ac03f82bb1d1a021c46388cb1e9222d2043cc71182624cc2ff88d880ff00044d188d1127a0ab4057823f0b1900d601a809100fa013c078803918e604c201ac03512f501b662888de806b2694000803500da078c486821521e601fc0ef88be80ff23c4639892680db26944868035000208544698927047a021c233846b068627bc5d4403f8686069201ac215006a00e403e8091009e03c401f813080970bf4025403f847a3dc201ac90d12f608544d28a0f11a6249c11e8086801f04740f48eff06a9001e0038001800205d4007400180020f6c0a8800f80022d3c007401186c22d1c63c400f806a01fc0088fd700da00fc0878779039e0054007809108d60eba03fcaf3002100d60088af3006901ae4bd84c311a50046000838f002200d401c807d013a04c2008c001071e01ac01c81cf009a01f40af813100020f6c008803c80d701ac87b8001028a096c0a5813b11e2237c03f83db026623820a5c14504b643dc000896f134a01fc1ed897f026712d4099413b828a096c87b80010276052c4db807f07b63394099414b847a096c00087790ace025c4bd807f07b6283c68389708277051412d891f1e2e04ea0a2c1f5121905061e7800902d60daa09dc8f3122a3bdc04b409d813a037a099c7d50eb5025e0ca85ff0ace025c90f409d9b7a043a045cfb914dd01b601a8001061e01b203fc045000101ae00083b10cfe2af41a98b2a80970f3c1b64035800200d45a7804b00fe00540a6809c8097000401a830f009629c456b8bd503fe04845a783d90a2e3f5c1ed8ad50e8e14ac67c8b4b197e10fc7fc806b011612ba092c3a7243100d60008b4f009607d412d800107b600d44cf892111d626a411e81b30246061c42e412395aa0c8461340358002012c1ed803503ea0cfc0928123141e05e411e8ce50ef229a425a8236824b012c01a800107b62b543a3852b19f20cd40918b4b197e12c421f8a35094e3ecc8034123809600a410a921f03e9042e15b816d0172042a08dcafd11bd03d61d391d881bb230415688fa809700045a78001071e012c4bd84c311a612fc4b488f10002010c48689a5137a229c4db40c792ea12fc4b1409784ca2a3203fc2b702e60372025c001169e012a033c0a911e1012e01a804a80cb096c90c404b934a26f44db85f7124e0054025897b00a600fc0078c95127d003e000800f176501660c58edc8097085490c403f80020cf456b4035871e000200dc46b1ae5003e28b8001071e048c1f4400583da267c4d8871f1ba90006033800f003600346368ed91e2e01fc5ea80010402044400280f08003003c033801b18da3b6409d8677000212c404b8f1717aa07e467d8201034203bc2958ad519f20e040638a5a8037003c04b8067067e2b2c00d8d1301ea012c00d8035007a019c048809703ea0cfc00a810f0ada00fc02c404b8036003c04b8067067e2b2c68980f5003600d40338097042a0004102803f8e8e2b5467c8831197d00d604b800f00ce2b2c689800109621d142bb83a500ca2a9479181330ab622bc307819680370c240074001806a0004078800f1db231b4088830917aa022410080059d1600f451f81308003003c04b8067067e0c245658d1301ea00d40788067001e0c2419f81db012e07d411e809108d6005408783bb006a03c40888067001e0c240448acb05ce025c689833f03b607d410a80df012204642c580150e8a01944188aa51e46049409981d50166051c00d804b06462aa468487f9185208f45cc800514ba15cc00082cd0fba1f840a0803f04520d2200dc11906462aa468487f9185208f42358263000a1c342b9801b0002089c3ee8141069100d6033800f006a31b476c813b0cee025c0fa89cb06122f5467d8201243e178452d86f30b6a15ec2318b46806b00d404b89cb002a046c4a5894f0bd6486208dc035012e272c00a81450f72052a07ac66d0af20fc43cb811b0d6607dc07a414b88ae26a20a2c09705ad00d60078577159600d476c867705a100d603383a5001e0c2404b8acb0e8a20c42bb81f51396) (ReplayFast.packedGroup 6 0x182c1bc86ec8023002c02b802302b6047400881810122013c0de82d901b50606005805702b6004408e890d12f625a44698c130c1223c2008c0110cf214b408e80770c161d242bb83bf09963ecc1d086d716622f242eb40118a5a04740b58749099600442ad415b8c160f1c3a485770012167c2758ba104da38c20a9c1111dc2024202bc05702bd045e0a9811702a63b8411b415381d61d6208bc0a112e1015e02b814b121a255409f802301ab3b844bd40bf8be622d2050c505062101ce0c38b770315015e0ed89af014226bc0058023017e015c4b481db022d015e08e861901aa015c7d1807302a640e41af925280af0354263861908c60ff402b83bd04060024117802882a74b140b98f6f218904760b5846301b314b4263855e817f057c08e80bf03b626bc050c98b014225ea05fc00b01b2140401181db0296243449f897b05da02fc09f81c2817f052c176897b190a02bc4698097258a192c05f90c4824317cc04540d981b204760ed89af12d2045e125897a81b3045c09f80d91cc5045e0ec890d0296395c49f40d98016035409f8023029607844bd40d5898e118c781855702e2431434380bf845e0682011c02302bd00fe02780db00fa0224176823f03b62d9c04840238016069401f80d9027e008c00580d504c5008e06c80d50c1615dc011807706a2047405f815b01ae086c1a081f2817f05a408e835100f2182c23184d505de0e442ac82570d0e0c9c1aa81810726106410d819d0131008e3058dd3017e054c004811700460d041aa8687045a1baa08bc71109d60262011cdd30aee182c00480d901aa048408b83b900463b1438985d90f46085c17241218c1615dc34386eb04260d94116820f0e26048416e415381aa182c2bb807b08b60d3c0ad815303f60d520c0c1fd036d056e2bb87110a05054e2bb837106ea045c0f940bf9ba6182c2bb846309aa0bbc05f87110ea607ec120835500c20e441dc834f083102fe2bb82e3017d036606a815301ba05ac1a8832f023a003c0ad80d904ad03763058dd301ba05c40c0415381aa182c2bb8173045603740a9832706fe0d520a9c11d06a2035c0a982230e221b7c01140dd8c16374c06e81818d0e1ba43758461075903761a082fd02ee06d206ac60b0aee1d241a18313161a033405f811d01ae03541a0869b0cca060205fc60b0aee0e5c05f403f807e262c06e813f1cb503760a5890d127e0bb47a580dd11a63cec4bd40dd80160694137806780ce25ea01fc00b034a182c2bb81db007e03744b488d3041223c2131c1db04c5060e0ed818281bb0c4c3a484cb01b909be23192c503b20d441a083551ba60e2a06ec4a3006603720d2c1a502bd08c611e9352834b002c0ed89af0462255409f81db034908c64bd8231135d0996125896884c705343ac425fa26e022a115d2c502e607641a7835106aa08ac0044231849625a411880a1131509760c38021026508c61a192a504620d04343424b8be237fa118c343254a06841188354848717cc2f888dc84830a444f98e44846f250c27188de844f076c3ac4205935e25540d2c4e311e1050e32580aa80b7050c0d24007800e18b2000c00100b5080e00083848397001c0e54201800e2c4a0e0c001038107fe00082d283f3000412541f780020b3a07dc00101f507c600093b683df000416341e980020b120f1c0010585055e000815683bb0004879414f8002053a0edc00123f104fe000813e813f001c04f40d1800203420eac0071a19073e003870c835300045a941a5800e137a0cac0011249036e00080da831f00044a9418d8002242a0c5c00111a1061e000897882ff00044dd416d800226b20a5c001138505160008966826700044c4412180020c7a058c001134502ae003878a812f001c3c8408b800223ba043c001127901b6000823d124901661a582350242356a025c001001a0a240ab4035854632aa00fc69b003d00a60b8804a803f118c30986e880170004879800b007200a40af800701220cfc235803d0aca007c03e40298002002c06d80350052053c1ed814880530004003800b0072036c01a80df0cb6024487980290c5a0cfa014c15f0017000401a800b11f625bc4bc89750f6601b2005c001006a002c87981ed0002272c519400b806a002c02c899f07b600a410a80011eb6268a02cc00b03ea096c0008007006a0164005833f03ea43cc04385051aee26a476e81870a561d1c1418f2b1d261222043c00700020cfc235805321e626b42b28c25124901661ed800b80b2096c4d28035001635dc4de400b8002053c005406583da476202cc2150002240448580351aee241a01ac2150002019402c80870072024403e90f3006a12040454035800200d402c8039007a01f48798cbd0261022e5fd813080cb000402c8035007a00e4879808700ca01f40458007000200f404b809108fe036c532825d0f21025e00082410486024424080db0cc6163c00e82f704bd022e03e803d0aca437c0ca8130810f016401c8035012201f40438215000200341db804d01b600f4058809700ca022a04bc001067e2fe406d408b807a02ac0c7408780b2057a032c5e902610166000805912de00d44b8897911f625ec00682bb26050166000800700a600d48798059067e00342358ce300ca2a9c3864065800200d402c800d19c607d487980651f72021c15d808b01de)) (q (ReplayFast.packedGroup 6 0xe240c8849a81ab010c00540a5800201ac06a80a50e3a25c402292232431029600582b702e602945f4836f06d22a7c1a583571bae075c36e85ac80031c74035800d05760364000811b0bca07dc59b89348237003415d871d126625243da806e800301ac06c871d0002044c0498117837a4862049c52b0125044e38e80f7829a4862000c06b01b21c748ec92190f6a25244a180eb03be2504295937f0a56003419f8463254a12740008b4902d204ea06cc7d500d60034671871d067e014c06a893512e211ac48e8245039d035638e806b243201140a6815101dd01ae00a806a819725c426188c880d701ac09f92ee814320e44c0408581de46c203ec08502fd01ae0a589af0e3a23c44bd82650016010c035913680bf002c0b982b709960422014c27b11d5008e121837a8033478c11c83a080230d740a2400b8022002c06d801902c6055c0af83b3067d002e00c89cb0016004448380230c0a2352005c011001605fc01480138c0a022a005c019139600440ab825500be01f400580290c0625a44ab80a1067d002e03e805f002600644e5800b0022055c0ed8afd11e2237c01f8b77116901f600c89cb0016004c008815703b626f48b58759007e031a011c0110032008a02fc0190022253c014860511b500a600c80111396008a009c0110032055c014833f0502004c0a980da8053057c009c0191396004400c81570025008e0ab81db23b1006610a80cb07b6032c19f802300fa036c00881db00321cc487881070792035200cc023007a032c19f807d03b60364059846f01e208f400c81d5021d006601180cb00320cc419f800b01b201f406d80110af2041c38980e90122141402f817301ee2a7c11a802906da012417e90391bce0f4207bc6b5180100a626a8173067e2a7c11a83990ab63ecc01484290405017e048805f016503a617d8d6e8033008c06d807d011208fc065803d01b202cc19f801101be046407880910a0a2fb40748131055606cc67b8baf06420ca419580af0d221a5436587af0596074428d87c710aa0062057cd41015d03a6011807d01b60bb41cd80ca81b30cfc008802300fa036c0ed83c90506035604482b901a9034600380908197008c0af40af81961702054c08b0c0a4862011c02307b602bc0548011029e034448388fd047618141d140d184b602be0548011029e0952054c21501a202bc05440d18022053c0088023001605cc01681db01e900b626585770e9200b2054c011029e02a4008814f0046002c2bb874903b605cc2658759018e00b659a860f1d020f0404081a7005a39ec2cf839f03e206a418e40af8022053c0ed80af062a046a057cafd116902a6466831512e9025e57e808a807f183c3a280831d020f0426781990d6e14fc1e140238022076c01f818d02da05fc2f5802304b607bc90c40238022008c0a7803f02fe05b414181e3032a439c045403f8022008c3d981e903fe00fc12d88eb002217cc3d981db034500fe008802303d21ecc0a783c9042a248477b88eb0366048a011c2150027004c0ed81b8802700440ed89a9120e096c44d4011842a004c0a3803f0022004c0298023001600fc009873100221a8c8af860b006614ac2658f6518b500fe0ba80128047026c01f40138022004c06d802302c60034026833f0636025a009c01300221a8c00585770c16021e3a283a5032e1ea2009c01303b602a4008833f03ea008c00981db010e076c08b40878f6a07dc0758dea80db1ed44a5894512222504121817a80270044011800b06b6004c03682db035a0342036c01103ea008c009818f06b6021c174806d0a560cfc00581db02da061c642824b015e0514130818b0c324a9424e8189000205bc0744013802214ac3a38a9500220d6c295802303ea004c07b81bd0127118c0ae809301b103de11387b5128624a463888bc802700441ad80230a561d1c265937f15aa0f8c1eb8e9900123e242538169002612741e640e98d0e35e40304023802207d4005802301ee036c05980f1076e044c16d8207035a19ec09380e9050e03240274113807a040c02782310261040e01e800d021e05440d740f7804600440fa800b03b603dc0998195020605b416d81ad042219ec09380e903f1040e1ae814502a2022c118818a81ef008c008800b02061a8c3a285770c160b6c10387070d0e19ec0b8812701d203dc5f490370a0503a6351874522be1c1c305857701d2407c0894103804600440fa833f03b6040c0a6815b130225c448e88c911ce08f405780c918262cec0e480e482b705340ad9137011a237c05785051785056e89b88e08207040c052897111ce0e0c089c17308c613540ec81131e460d5c1b6410382a203bc081415182e6118c26a81d9258a044c791852f153e2f3471941038486486204bc1db012e036a06ac09105da141404b40a982da07bc12f408d919244dc45a4023808a00460a88023002204fc0a5890d01aa255202bc13f04b900460118011029624344bd85052472008c008897b02be262c00580570c16076c478808d0a364b14054408d91e2052c0af84b50a0a35ac85183ab12d2118c1a640118016015c008815b020602340c180f101b6044402782a50121060e0058057002204fc0ad81030c16060c0c0c463098e0f0483e41038a5a01dc305807f099605a406982ff0082040c51681390ab5056e0ad800a823b) (ReplayFast.packedGroup 6 0xdc070404b80163e046224037801619942bc8a7505263492015c8df0be625c2010c00913a6012a00dc009027e0c044d2400980160004134814b001600840a78037074e015400580010036008401b804102e600240a782b7096203bc084802b00ee25ec28282008057002c0698041056e4ebc02e80791bce0c2c024400980160adc000824f05f2006c13c82f1016a4ebc04c8173064e035c1b183cf001208340b240218016006c15b8001275e093c17c827905e202d41ce80a70cf205cc2308f6f06d605041978403043e10cc28082a88037000400a802103da010c0a7801b00564762021c00b056e0be419f8a9d0662059455881d304fe0d9c05c81670769006e005802103da053c01b801b008601d425f807d1aee2572021c96f00f635da010c00b000209a407e801501aa010415192190016000417c80ef02e6017c7b780d3043d005e0de80930299000600b89d30001005e0008e01000200ac0058001008601ec03e801700a21ecc6464017801605cc000807b008601f425f8021067e11ac047828d00a6011400b809704a60a7c48b891d17f2029c8558100812f005c0118a54811f0004015800101aa01ec03e84bf011e01444558b6a811f0004010807b01aa01f415181dd001a01140e083cb19b6094c14f891b0d76247a043c5eb20fd01f646e829f122501ee81688de80f3002c0b98293163615e4265810b04ea379c6814075829e01d2019c74901a600cc9b18dd31b9101ae0c782b1011501a60c582b5011500ae0ca829f0115008607e8000800b23c415a88d28007186469c40018006001403581330002055c0108145097205fc30187fc804305fc06a818b097a0054054400180d2000c0358133000201e40a280210aee00aa03cc3db04cd01ae0008069000a01ac1ed815680d701a48598000804312e401040698006052a010c1dd0bfa02c200fc07f00d5005e005860b1b8a005a002c0150006001404b817e800b000c00281450116005462f4005800600043098187004204cc03f8180800700040028577003e000c09f81490057182c35180868007000c38e80f5000a000c000860b2362002c6e28577096203bc7c4802b0945007e001801f00f2053c034871d024901e600f80030e3a03d2034c1bd00d203ba03bc0c70c9e0a52033c2af001500c6478860912d1007e0058001000a000c3058dc500ce005e005860b0aee1d1416d81bb00ee0f845d04005800a000c38e82a319561ed4061400580620aec001801f002e1ecc4b1899f12ea0e54002401f803e000c38e82a324320114077404b827e32aa018c00100061c740188b2723b200d6025814e8063003400fc00300cd005e01a80038006007c0a482550016000403d80310006007c0a4803f002d00c6001801f029209540058031000201ec3078577003e000c3a483c11d02289c21f8079089611d464480ff163604dc2678a4501e60ff2018c003003e052412a800b000201ec3078577003e1d241e08e810bb61ac473d80311792023c59a813680f7000c0f68003003e0524655401f80020f6c0058003029e000400f801680df053c8d8401f806e002a001c00100fa099c005807d000204fc00b807d0002000c03f864b027e46c409f871d01d601bc05240038016000403e813f002e000403e861300fe000c00f803b801615dc9da401f815a03ac147803a8007002c26a800100fe01f400f813f08c6184c05085770ea631e472382ef00c2067c001807b0a02028c056c13f2361028e38e80eb1556029203dc00b02de02d42ac807b04661bb46e980cf021a0414138813c80f701ec03b838680070d5404c81150005028609f871d0146028412c40a3827e0d548d8800101d605e4051855902d2374c37682251c0a02965c5892c81470d446e986ed044a381405b40a18a0a25ea03ec00107b6002c000871d00a6010c04a806b1316283c469897b124e066c4d28fa300fa1414064848307122e5421a407d8016184c2bb93b50ea601841a0800b0c2615dc9da875300c205c4035807d02ee374c004808d845e047a03ec16b06a20732035c6130301005e04a91b08003005c035818b000205fc0b685eb002a06c40c3406b80d6000400b816d011a055c03e408d81aa01a40a28133002a0d7200dc0c70035005e000801702921c740dc821c808f0af43e44017811a1ecc00080471eb617ac14280171191023600080470e3a26a416a8456808f1c7400080d519ba0f9c023406982e614ac26580a31ff23c9c80640478002035438e89a912ea092c4b140199fc216b42108018803729544ba4001800205b407d800102da01ac022808b03de005489b40018002008c0238001003601ac049814d011a17cc034408d916a237c46d87b516ed01a60fb91b0808f0004011806b003600042f08069008e252c48e80a112e1011e2f988df11b623843da802080030004089806b00360004049871d022d0006000801b008e07dc4b8854714a9011e38e9219008e12fc01d8940808f1c744a188df15b22452000c01b000201ac30c80690e3a486438e80eb008e05e2034c4d508c60cfc2958b45093a056409a820280371c74035833f00a60d1405282a10046035423180450036053404680d911ce24744b88981048a032410582870ff6064c03481c70fbe039407380ad02c1036600d85e10e3a014c2f988d711be238428284830192))) (q (q (ReplayFast.packedGroup 6 0x55c0684009800200f4004800d000203c408786930ada04c41558ba68013002c0008003001e0cfc01e817501e200242bc801d016611bc00880bd009227a404b804f006601d408381730e26027403c866f003100460018001001602cc09881070e26007c027801700a20cc400880e900b1005e00080f101920a740d98016803f000c083803302e6027400f805d00f60e7c12684231bce0c6200fc00b025a023a00ec283001d00260018001007a03c409881b302ea003c14180b3020e1c4c004804f053a032401680168013002c000800f067e00f40ba81dd0072159414180b308de010c004401b81a20cfa006c00b0002037a005c0030002002c00d8111001e003404d804d003d006e000800b02be1d140e2401380020862005c001007a003c19f800d009a004c01180b308de0074013801b0112018c005870f03ce1d4c03b401b8006000400d8110804f000400e800f004602cc0098111007a0034087856d01e204c451f808900c61c3c02b837301790076000800f002600340ee80390006000419f80910a0a00f4087804d026217a40788297036600040018091022200f405581cb05e60bd41a38c270492091c00e862a80470004001800f00260444006804d06b6007e044801b85d6072a009c001001e003419f803d0036004c059846f003e03e4031809900a2024c19880a303ce04ac050807d1a3202340f5401f800200f4098800f01e2004c059817502064d4c027401b800200f4007800d009a004c87880b301e2009c0a8804f026203240d9829d007e005e00080f1175e0222009c045001f00040af400981f2073a002c0010231000e06d8001800a000c000801302fd000600b80010136000c007813f031e0024039400f804600142f08017003600ec2bb80030002022c30481450ea60184004806902e2007c028800f039a04e409780a100bd003e00d80050bc2005c01d8577000600040458609028a1d4c030805100123e8c007829908c60b8401781711ede007c0298d75070e408c6ca83591f31008e00d80050bc2005c01d8577000600040458609028a1d4c030805100123e8c23182e1005e391c0d0803706b201c40254003802e002438e80850006008c82981570eb1008e00b83db0012005c7008003010a01ba001c0170002026c00180091c02005c04280ac8007000c00b800500020a640184003802e000400182990045000e001801b002e15dc3a9800100ee00240054023800a178400d8017007615dc3a98061000201dc00480851f46003c231817105c23dbc017897b0a0a008c02080a0804700142f0801b002e00ec2bb875300c2000403b805300e206ec16f9023079d003e00d800f002d000e00d8017000201a4001401b802e001400081ed01360a3c0024017800a00ac00280090e3a005c59987b500362e4a00bc047000a00a400680230002005c2f0800900a601440498331014604ac02a80a100fa05f468c822f1a5100ae090816c8037001401580090036130c05f4003800a178400480010af2025c3328753000601dc0308137005d011e0028155135d010600285e10002014c0538041090a0e2406240178faa0016004806500121c74035804700d60024002848d0e3a005a036c7471f120252035c71d00020014004806b079203da002c009000a01960c5818709860054032400580121c74002400f80120004029800f01b901ae0048e0080d315dc148860b0cca1a6c10b8e91015219042ec8d1b13be0f72032c0692431011e0ab90e0801f0cbc007403f80a6014404983310256028c5588054805b01440498331025603a469f80a480370024065400592f6234c00281b0802f005c90c4011865a079405140098022006c0bf801300360024008801502ae01ac8ec401b801200440ab801b04d5008604f80208037004400080530996006c03287490aee011c2f083a701022cd474081a7007e0f04041802d066639ec6fb9149073e289c0b781a9168101960088029008f004438e800902ae0f7a014c087005100860238bf080371c74004801102ae274c03240118012000400d800d0042274c036806301360d6c387816d002a04cc02b801080db0004010801b001a002438e806301360d6c3878057004601b405a405789aa118c05887530d0e01dc02b816f01421584097805e816b1c7400483de8017061400540b18442002a054c31700150296076800a8147059400540a184a2002a04ec1ab001500be017800a813309a400540978526002a04ad1230015024e54e800a811f3a0c0054085812a002a03fced1001501f68e6800a80f7417c00540798e66002a03bcf81001501d658d800a80bf3be4005405d861a002a02bc0b90015015613e800a80a7093c005405185f2002a020c273001500de0cf800a80670adc00540218002006c004809b06b600840f780b100d60272010c01b00020d6c04d800913a60fbc3da81f7129203ac76e401b80160024000801b004201ac01b860b00ae01fc0208dc5006500de00a8021011600240c7813f09c605b2010c00b006e000400d8041001204fc01085e10046274c6e280850067002c3058577049e2c342658749019a0bfc7c48033017602d4353836502521a1c08e40378e3a006c004813f000213542318205001618642bb803b05de1d4c7c080610172094403880370d36038201bc00b0aee1d4c7c086190076) (ReplayFast.packedGroup 3 0x1415c8006800b002c000800307aa024400a800902ae003c19f85050156002c0008005000600340088579001200940df807f001e01b4059833f022204c41148297007a0aac04880f102ae192c32f865d003a12dc00f82b3002e00645fc80e317e1005e000800d002215e4048803d0d221a5434b86410802005c165401f801600040018009022202440ab809e803b002c0008003001a0014098803d0556002414b865d0cbe0244078811102ae008200cc001000a00f407881b3001204440ba8325174e170405780c0800f003c003833e802f000c282846b00b61382008c00b0002000c006815f067e00e432d81dd0012)) (q (ReplayFast.packedGroup 2 0x140008035000e003c19f8015012214140a18066800f002c0028001001a000c01c865b006a077400d800e800b002c0008003000a024400a800902ae001a002c00b001a000c000803d000a02f42f6801101e20024088864b057215e40988297009208a40d98fed0b5d001600580010006024400a800902ae) (ReplayFast.packedGroup 1 0x1400083db001d0006000800b02ad00060038003001a0004009801520f60242003c0070002043a003c00b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477971 : (runProg 6 (evenMask 217) (s2477971,get4 s2477971 0) p2477971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h63 h84 h91 h106 h112 h122 h125 h128 h181
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477971 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3909 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1100 70),Z1852,Z2663⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3987,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1330,Z2132,Z2796⟩,⟨⟨Z574,Z4056,Z574,Z574⟩,Z1512,Z2329,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z828 65),Z4126,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1682 65),(R u121 Z2528 121),Z3169⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3933,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1156 71),(R u70 Z1938 70),(R Z2695 u84 84)⟩,⟨⟨(R u65 Z411 65),Z4005,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1385,Z2207,Z2836⟩,⟨⟨(R Z627 u69 69),(R Z4073 u91 91),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,(R u112 Z2409 112),(R u57 Z2949 57)⟩,⟨⟨Z889,Z4150,Z889,Z889⟩,(R Z1741 u106 106),Z2571,Z3254⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3951,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨(R Z473 u106 106),(R Z4021 u106 106),(R Z473 u106 106),(R Z473 u106 106)⟩,(R (R Z1423 u84 84) u91 91),Z2238,Z2856⟩,⟨⟨(R u7 Z691 7),Z4090,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1585 u91 91),Z2434,(R u121 Z3027 121)⟩,⟨⟨Z953,(R Z4166 u63 63),Z953,Z953⟩,Z1780,(R Z2619 u179 179),Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3970,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1291 u154 154),(R u112 Z2051 112),Z2770⟩,⟨⟨Z534,(R Z4038 u84 84),Z534,Z534⟩,(R Z1478 u125 125),(R Z2301 u173 173),Z2897⟩,⟨⟨(R Z763 u48 48),Z4108,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1625,(R (R u112 Z2487 112) u128 128),Z3086⟩,⟨Z1041,Z1827,Z2647,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1110,Z1883,Z2667⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3991,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1347 u155 155),(R Z2141 u170 170),Z2802⟩,⟨⟨Z578,Z4060,Z578,Z578⟩,Z1517,Z2348,(R u57 Z2927 57)⟩,⟨⟨Z845,Z4130,Z845,Z845⟩,Z1693,Z2537,Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3937 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1181,(R u70 Z1946 70),(R Z2699 u84 84)⟩,⟨⟨Z425,Z4009,Z425,Z425⟩,Z1389,Z2219,Z2840⟩,⟨⟨(R u70 Z661 70),Z4077,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1545,(R u112 Z2413 112),(R u57 Z2953 57)⟩,⟨⟨Z896,Z4154,Z896,Z896⟩,(R Z1745 u106 106),Z2583,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3955,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1232 57),(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨Z484,Z4026,Z484,Z484⟩,Z1455,(R u112 Z2255 112),Z2862⟩,⟨⟨(R u71 Z717 71),Z4095,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1608 u160 160),(R u112 Z2466 112),(R u121 Z3039 121)⟩,⟨Z967,Z1789,Z2626,Z3352⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3974,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1295 u154 154),(R u57 Z2067 57),Z2782⟩,⟨⟨(R Z553 u140 140),(R Z4043 u84 84),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1482,Z2307,(R Z2906 u128 128)⟩,⟨⟨(R u112 Z772 112),(R Z4112 u63 63),(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1635 u128 128),(R u57 Z2496 57),(R (R Z3099 u122 122) u128 128)⟩,⟨(R Z1051 u69 69),Z1833,Z2651,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),Z1890,Z2678⟩,⟨⟨Z368,Z3995,Z368,Z368⟩,Z1377,Z2172,Z2806⟩,⟨⟨Z610,(R Z4064 u91 91),Z610,Z610⟩,Z1522,Z2363,(R u121 Z2937 121)⟩,⟨⟨Z856,Z4135,Z856,Z856⟩,Z1704,(R Z2562 u178 178),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3942,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1204,(R u70 Z1951 70),Z2730⟩,⟨⟨Z440,(R Z4013 u63 63),Z440,Z440⟩,Z1393,Z2223,Z2845⟩,⟨⟨(R u70 Z670 70),Z4081,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1564,(R u112 Z2418 112),Z2999⟩,⟨⟨Z905,Z4158,Z905,Z905⟩,Z1754,(R Z2591 u122 122),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3959,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1251 121),Z2023,Z2756⟩,⟨⟨Z504,Z4030,Z504,Z504⟩,Z1460,Z2259,(R Z2882 u184 184)⟩,⟨⟨(R u71 Z726 71),Z4099,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1613 u160 160),(R u112 Z2474 112),Z3070⟩,⟨(R Z976 u148 148),Z1797,Z2632,Z3375⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3979,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1306,(R u57 Z2078 57),Z2786⟩,⟨⟨Z560,(R (R Z4047 u63 63) u84 84),Z560,Z560⟩,Z1494,Z2315,(R Z2910 u128 128)⟩,⟨⟨(R u112 Z781 112),(R Z4117 u106 106),(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1639 u128 128),(R u57 Z2503 57),(R (R Z3104 u122 122) u128 128)⟩,⟨(R Z1056 u69 69),Z1842,Z2655,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3928,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1150 71),(R Z1901 u69 69),Z2685⟩,⟨⟨(R u65 Z402 65),Z4001,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1381,(R Z2193 u171 171),Z2819⟩,⟨⟨Z618,(R Z4068 u91 91),Z618,Z618⟩,Z1528,(R Z2380 u106 106),(R u121 Z2944 121)⟩,⟨⟨Z868,(R Z4139 u63 63),Z868,Z868⟩,Z1720,(R Z2566 u178 178),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z141,(R Z3946 u84 84),Z141,Z141⟩,(R Z1215 u84 84),(R u71 Z1988 71),Z2738⟩,⟨⟨Z459,(R Z4017 u91 91),Z459,Z459⟩,Z1414,Z2231,Z2850⟩,⟨⟨(R u70 Z677 70),Z4086,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1576,Z2422,(R u57 Z3013 57)⟩,⟨⟨Z937,Z4162,Z937,Z937⟩,Z1774,Z2610,Z3282⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3966,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1263 u91 91),(R u112 Z2042 112),Z2762⟩,⟨⟨(R Z524 u91 91),(R Z4034 u84 84),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1468,Z2269,Z2889⟩,⟨⟨(R u71 Z732 71),Z4103,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1618,(R u112 Z2483 112),(R Z3075 u188 188)⟩,⟨Z1034,(R Z1823 u164 164),Z2643,Z3386⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3983,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1318 u122 122),(R u121 Z2107 121),Z2791⟩,⟨⟨Z568,Z4051,Z568,Z568⟩,Z1508,(R Z2325 u125 125),(R u57 Z2916 57)⟩,⟨⟨(R u1 Z806 1),(R Z4121 u106 106),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1675 65),(R u121 Z2519 121),(R u57 Z3122 57)⟩,⟨(R u70 Z1093 70),Z1848,Z2659,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3910 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1102 70),Z1879,Z2664⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3988,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1344 u155 155),(R Z2138 u170 170),Z2797⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,Z1513,Z2334,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z830 65),Z4127,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1684 65),(R u121 Z2529 121),Z3172⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3934,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1158,(R u70 Z1940 70),(R Z2696 u84 84)⟩,⟨⟨(R u65 Z412 65),Z4006,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1386,Z2214,Z2837⟩,⟨⟨(R Z628 u69 69),(R Z4074 u91 91),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1535,(R u112 Z2410 112),(R u57 Z2950 57)⟩,⟨⟨(R Z892 u84 84),Z4151,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1742,Z2573,Z3255⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3952,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 Z1226 57),(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨Z474,Z4022,Z474,Z474⟩,(R (R Z1425 u84 84) u91 91),Z2239,Z2857⟩,⟨⟨(R u7 Z701 7),(R Z4091 u106 106),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1586 u91 91),(R u112 Z2462 112),(R u121 Z3028 121)⟩,⟨⟨Z958,(R Z4167 u63 63),Z958,Z958⟩,Z1783,Z2621,Z3321⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3971,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1292 u154 154),(R u112 Z2054 112),Z2771⟩,⟨⟨Z538,(R Z4039 u84 84),Z538,Z538⟩,(R Z1479 u125 125),Z2303,Z2898⟩,⟨⟨Z768,Z4109,Z768,Z768⟩,Z1627,Z2488,Z3087⟩,⟨Z1043,Z1828,Z2648,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1127 7),Z1884,Z2674⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3992,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1348 u155 155),(R Z2142 u170 170),Z2803⟩,⟨⟨Z579,Z4061,Z579,Z579⟩,Z1518,(R u112 Z2357 112),(R u57 Z2928 57)⟩,⟨⟨Z847,(R Z4131 u63 63),Z847,Z847⟩,Z1695,Z2541,(R Z3179 u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3938 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,(R u70 Z1947 70),Z2700⟩,⟨⟨Z431,Z4010,Z431,Z431⟩,Z1390,Z2220,Z2841⟩,⟨⟨(R u70 Z664 70),Z4078,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1546,(R u112 Z2414 112),(R u57 Z2954 57)⟩,⟨⟨(R Z897 u84 84),Z4155,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1746,Z2586,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3956,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1234 57),(R u71 Z2004 71),Z2753⟩,⟨⟨Z490,Z4027,Z490,Z490⟩,Z1456,(R u112 Z2256 112),Z2868⟩,⟨⟨(R u71 Z720 71),Z4096,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1609 u160 160),(R u112 Z2468 112),(R Z3050 u91 91)⟩,⟨(R Z972 u148 148),Z1794,Z2627,Z3353⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3976,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1296,(R u57 Z2070 57),Z2783⟩,⟨⟨Z554,(R Z4044 u84 84),Z554,Z554⟩,Z1485,Z2309,(R Z2907 u128 128)⟩,⟨⟨(R u112 Z775 112),(R Z4113 u106 106),(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1636 u128 128),(R u57 Z2497 57),(R (R Z3100 u122 122) u128 128)⟩,⟨(R Z1053 u69 69),Z1836,Z2652,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),Z1892,Z2679⟩,⟨⟨(R u1 Z370 1),Z3996,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1378,Z2179,Z2807⟩,⟨⟨Z612,(R Z4065 u91 91),Z612,Z612⟩,Z1523,Z2365,(R u121 Z2938 121)⟩,⟨⟨Z858,Z4136,Z858,Z858⟩,Z1705,(R Z2563 u178 178),(R Z3184 u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3943,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1210 u84 84),Z1952,Z2732⟩,⟨⟨Z448,(R Z4014 u63 63),Z448,Z448⟩,Z1394,Z2225,Z2846⟩,⟨⟨(R u70 Z673 70),Z4083,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1569,Z2419,(R u57 Z3001 57)⟩,⟨⟨Z907,Z4159,Z907,Z907⟩,Z1760,(R Z2592 u122 122),Z3275⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3960,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1252 121),(R Z2035 u48 48),Z2757⟩,⟨⟨Z507,(R Z4031 u63 63),Z507,Z507⟩,Z1462,(R u112 Z2266 112),(R Z2885 u184 184)⟩,⟨⟨(R u71 Z727 71),Z4100,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1614,(R u112 Z2476 112),Z3071⟩,⟨(R Z977 u148 148),Z1798,Z2639,Z3382⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3980,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1309,(R u121 Z2102 121),Z2787⟩,⟨⟨Z561,(R Z4048 u91 91),Z561,Z561⟩,Z1496,Z2317,(R Z2911 u128 128)⟩,⟨⟨(R u112 Z784 112),(R Z4118 u106 106),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1640,(R u57 Z2505 57),(R u57 Z3110 57)⟩,⟨(R u70 Z1086 70),Z1844,Z2656,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3929,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1152 71),(R Z1902 u69 69),Z2687⟩,⟨⟨(R u65 Z403 65),Z4002,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1382,(R Z2194 u171 171),Z2833⟩,⟨⟨Z619,(R Z4070 u91 91),Z619,Z619⟩,Z1531,Z2382,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z876,Z4147,Z876,Z876⟩,Z1722,(R Z2567 u178 178),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z161,Z3948,Z161,Z161⟩,Z1216,(R u71 Z1991 71),Z2739⟩,⟨⟨(R Z469 u106 106),Z4018,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1417,Z2232,Z2853⟩,⟨⟨(R u70 Z679 70),Z4087,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1581 u91 91),Z2424,(R u57 Z3014 57)⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4163,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1775,(R Z2615 u179 179),Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3967,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,(R u112 Z2045 112),Z2764⟩,⟨⟨(R Z525 u91 91),(R Z4035 u84 84),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1471,(R Z2273 u106 106),Z2891⟩,⟨⟨Z735,Z4104,Z735,Z735⟩,Z1619,(R (R u112 Z2484 112) u128 128),(R Z3076 u188 188)⟩,⟨Z1035,(R Z1824 u164 164),Z2644,Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3984,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1319 u122 122),(R u121 Z2109 121),Z2792⟩,⟨⟨Z569,(R Z4052 u106 106),Z569,Z569⟩,Z1509,(R Z2326 u125 125),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z821 65),(R (R Z4122 u63 63) u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1676 65),(R u121 Z2522 121),(R u57 Z3123 57)⟩,⟨(R u70 Z1095 70),Z1849,Z2660,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3912,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1103 70),Z1880,Z2665⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3989,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1345 u155 155),(R Z2139 u170 170),Z2800⟩,⟨⟨Z576,Z4058,Z576,Z576⟩,Z1514,Z2335,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z832 65),Z4128,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1685 65),(R u121 Z2531 121),Z3173⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3935,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1163,(R u70 Z1941 70),(R Z2697 u84 84)⟩,⟨⟨Z417,Z4007,Z417,Z417⟩,Z1387,Z2217,Z2838⟩,⟨⟨Z633,(R Z4075 u91 91),Z633,Z633⟩,Z1539,(R u112 Z2411 112),(R u57 Z2951 57)⟩,⟨⟨(R Z894 u84 84),(R Z4152 u63 63),(R Z894 u84 84),(R Z894 u84 84)⟩,(R Z1743 u106 106),Z2579,Z3256⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3953,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨Z478,Z4023,Z478,Z478⟩,(R (R Z1426 u84 84) u91 91),Z2243,Z2858⟩,⟨⟨(R u7 Z704 7),Z4092,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1587,(R u112 Z2463 112),(R u121 Z3036 121)⟩,⟨Z960,Z1784,Z2623,Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3972,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1293 u154 154),Z2060,Z2780⟩,⟨⟨(R Z551 u140 140),(R Z4041 u84 84),(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1480 u125 125),Z2304,Z2901⟩,⟨⟨(R u112 Z769 112),Z4110,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1630,(R u57 Z2490 57),Z3088⟩,⟨Z1045,Z1830,Z2649,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3918 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1129 7),Z1886,Z2675⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3993 u106 106),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1375,(R Z2143 u170 170),Z2804⟩,⟨⟨Z607,(R Z4062 u63 63),Z607,Z607⟩,Z1519,(R u112 Z2358 112),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z849,Z4133,Z849,Z849⟩,Z1696,Z2557,(R Z3180 u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3940,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1193,(R u70 Z1949 70),Z2727⟩,⟨⟨Z434,Z4011,Z434,Z434⟩,Z1391,Z2221,Z2843⟩,⟨⟨(R u70 Z667 70),(R Z4079 u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1562,(R u112 Z2415 112),(R u57 Z2955 57)⟩,⟨⟨Z898,Z4156,Z898,Z898⟩,Z1748,(R Z2588 u122 122),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3957 u106 106),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1235 57),Z2005,Z2754⟩,⟨⟨Z493,Z4028,Z493,Z493⟩,Z1457,Z2257,(R Z2880 u184 184)⟩,⟨⟨(R u71 Z721 71),Z4097,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1610 u160 160),(R u112 Z2470 112),Z3052⟩,⟨(R Z973 u148 148),Z1795,Z2629,Z3372⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3977 u63 63),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1297,(R u57 Z2072 57),Z2784⟩,⟨⟨Z556,(R Z4045 u84 84),Z556,Z556⟩,Z1488,Z2311,Z2908⟩,⟨⟨Z777,(R Z4114 u106 106),Z777,Z777⟩,(R Z1637 u128 128),(R u57 Z2499 57),(R (R Z3101 u122 122) u128 128)⟩,⟨(R Z1054 u69 69),Z1837,Z2653,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1146 71),Z1895,Z2681⟩,⟨⟨(R u65 Z396 65),Z3997,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1379,Z2190,Z2812⟩,⟨⟨Z613,(R (R Z4066 u91 91) u106 106),Z613,Z613⟩,Z1525,(R u112 Z2369 112),(R u121 Z2942 121)⟩,⟨⟨Z860,Z4137,Z860,Z860⟩,Z1707,(R Z2564 u178 178),Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3944,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1212 u84 84),(R u7 Z1976 7),Z2733⟩,⟨⟨Z450,(R Z4015 u84 84),Z450,Z450⟩,Z1395,Z2226,Z2847⟩,⟨⟨(R u70 Z674 70),Z4084,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1570,Z2420,(R u57 Z3002 57)⟩,⟨⟨Z913,Z4160,Z913,Z913⟩,Z1763,(R Z2593 u122 122),Z3277⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3962,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1260 121),(R u112 Z2039 112),Z2758⟩,⟨⟨Z513,(R Z4032 u84 84),Z513,Z513⟩,Z1465,(R u112 Z2267 112),Z2886⟩,⟨⟨(R u71 Z729 71),(R Z4101 u63 63),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1615,(R u112 Z2479 112),(R Z3073 u188 188)⟩,⟨Z1031,Z1799,Z2641,Z3384⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3981 u84 84),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1312,(R u121 Z2104 121),Z2788⟩,⟨⟨Z565,Z4049,Z565,Z565⟩,Z1497,Z2320,(R u57 Z2914 57)⟩,⟨⟨Z786,(R Z4119 u106 106),Z786,Z786⟩,(R u65 Z1670 65),(R u57 Z2506 57),(R u57 Z3111 57)⟩,⟨(R u70 Z1089 70),Z1846,Z2657,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3930,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1153 71),(R u6 Z1918 6),Z2690⟩,⟨⟨(R u65 Z405 65),Z4003,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1383,Z2198,Z2834⟩,⟨⟨Z622,(R Z4071 u91 91),Z622,Z622⟩,Z1532,Z2393,(R u57 Z2947 57)⟩,⟨⟨Z878,Z4148,Z878,Z878⟩,Z1725,Z2568,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z162,(R Z3949 u91 91),Z162,Z162⟩,(R u57 Z1220 57),(R u71 Z1993 71),Z2742⟩,⟨⟨(R Z471 u106 106),Z4019,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1420,Z2233,Z2854⟩,⟨⟨Z682,Z4088,Z682,Z682⟩,(R Z1582 u91 91),Z2425,(R u57 Z3015 57)⟩,⟨⟨(R (R Z948 u84 84) u91 91),(R Z4164 u63 63),(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,Z1777,(R Z2616 u179 179),Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3968,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1274,(R u112 Z2048 112),Z2767⟩,⟨⟨(R Z526 u91 91),(R Z4036 u84 84),(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1476 u125 125),Z2276,Z2892⟩,⟨⟨Z739,Z4106,Z739,Z739⟩,Z1621,(R (R u112 Z2485 112) u128 128),(R Z3077 u188 188)⟩,⟨Z1037,(R Z1825 u164 164),Z2645,Z3471⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3985 u91 91),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1320 u122 122),(R Z2112 u106 106),Z2793⟩,⟨⟨Z570,Z4053,Z570,Z570⟩,Z1510,(R Z2327 u125 125),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z824 65),Z4123,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),(R u121 Z2523 121),(R u57 Z3124 57)⟩,⟨(R u70 Z1097 70),Z1850,Z2661,(R Z3906 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,Z1881,Z2666⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3990,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1346 u155 155),(R Z2140 u170 170),Z2801⟩,⟨⟨Z577,Z4059,Z577,Z577⟩,Z1516,Z2346,(R u57 Z2926 57)⟩,⟨⟨Z840,Z4129,Z840,Z840⟩,Z1687,(R u121 Z2532 121),Z3174⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3936,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1178,(R u70 Z1944 70),(R Z2698 u84 84)⟩,⟨⟨Z421,Z4008,Z421,Z421⟩,Z1388,Z2218,Z2839⟩,⟨⟨(R u6 Z651 6),(R (R Z4076 u63 63) u91 91),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1540,(R u112 Z2412 112),(R u57 Z2952 57)⟩,⟨⟨(R Z895 u84 84),Z4153,(R Z895 u84 84),(R Z895 u84 84)⟩,(R Z1744 u106 106),Z2580,Z3257⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3954,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1231 57),(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,Z1428,(R u112 Z2254 112),Z2859⟩,⟨⟨(R u71 Z714 71),Z4093,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1591,(R u112 Z2465 112),(R u121 Z3037 121)⟩,⟨Z961,Z1786,Z2625,Z3351⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3973,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1294 u154 154),Z2064,Z2781⟩,⟨⟨(R Z552 u140 140),(R Z4042 u84 84),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1481,Z2306,Z2904⟩,⟨⟨Z771,Z4111,Z771,Z771⟩,Z1634,(R u57 Z2493 57),Z3098⟩,⟨Z1048,Z1831,Z2650,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1139 71),Z1889,Z2676⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3994 u106 106),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1376,Z2170,Z2805⟩,⟨⟨Z609,(R Z4063 u91 91),Z609,Z609⟩,Z1520,(R u112 Z2359 112),(R u121 Z2936 121)⟩,⟨⟨Z854,Z4134,Z854,Z854⟩,Z1701,Z2560,(R Z3181 u190 190)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3941,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1198,(R u70 Z1950 70),Z2729⟩,⟨⟨Z437,Z4012,Z437,Z437⟩,Z1392,Z2222,Z2844⟩,⟨⟨(R u70 Z668 70),Z4080,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1563,(R u112 Z2416 112),(R u57 Z2956 57)⟩,⟨⟨Z902,(R Z4157 u63 63),Z902,Z902⟩,Z1751,(R Z2589 u122 122),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3958 u106 106),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1249 121),Z2011,Z2755⟩,⟨⟨Z501,Z4029,Z501,Z501⟩,Z1459,Z2258,(R Z2881 u184 184)⟩,⟨⟨(R u71 Z723 71),Z4098,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1612 u160 160),(R u112 Z2472 112),Z3065⟩,⟨(R Z974 u148 148),Z1796,Z2630,Z3373⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3978 u63 63),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1301,(R u57 Z2076 57),Z2785⟩,⟨⟨Z559,(R Z4046 u84 84),Z559,Z559⟩,Z1490,Z2313,(R Z2909 u128 128)⟩,⟨⟨(R u112 Z778 112),(R Z4116 u106 106),(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1638 u128 128),(R u57 Z2502 57),(R Z3102 u122 122)⟩,⟨(R Z1055 u69 69),Z1839,Z2654,Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2684⟩,⟨⟨(R u65 Z399 65),Z3998,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1380,(R Z2191 u171 171),Z2813⟩,⟨⟨Z616,(R Z4067 u91 91),Z616,Z616⟩,Z1526,(R u112 Z2371 112),(R u121 Z2943 121)⟩,⟨⟨Z863,Z4138,Z863,Z863⟩,Z1710,(R Z2565 u178 178),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3945 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1214 u84 84),(R u7 Z1978 7),Z2736⟩,⟨⟨Z453,Z4016,Z453,Z453⟩,Z1413,Z2227,Z2849⟩,⟨⟨(R u70 Z676 70),Z4085,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1575,Z2421,(R u57 Z3003 57)⟩,⟨⟨Z916,(R Z4161 u63 63),Z916,Z916⟩,Z1773,Z2594,Z3279⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3965,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1261 121),Z2040,Z2761⟩,⟨⟨(R Z521 u91 91),(R (R Z4033 u84 84) u91 91),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1466,(R u112 Z2268 112),Z2888⟩,⟨⟨(R u71 Z730 71),(R Z4102 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1616,(R (R u112 Z2482 112) u128 128),(R Z3074 u188 188)⟩,⟨Z1032,(R Z1820 u164 164),Z2642,Z3385⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3982 u84 84),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1317 u122 122),(R u121 Z2106 121),Z2790⟩,⟨⟨Z566,Z4050,Z566,Z566⟩,Z1500,(R Z2323 u125 125),(R u57 Z2915 57)⟩,⟨⟨(R u1 Z795 1),(R Z4120 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1673 65),(R u121 Z2516 121),(R u57 Z3112 57)⟩,⟨(R u70 Z1091 70),Z1847,Z2658,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3932,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1155 71),(R u70 Z1935 70),Z2694⟩,⟨⟨(R u65 Z408 65),Z4004,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1384,Z2201,Z2835⟩,⟨⟨Z625,(R Z4072 u91 91),Z625,Z625⟩,Z1533,Z2395,(R u57 Z2948 57)⟩,⟨⟨Z880,Z4149,Z880,Z880⟩,Z1731,Z2570,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z163,(R Z3950 u91 91),Z163,Z163⟩,(R u57 Z1223 57),(R u71 Z1994 71),Z2745⟩,⟨⟨(R Z472 u106 106),Z4020,(R Z472 u106 106),(R Z472 u106 106)⟩,(R (R Z1422 u84 84) u91 91),Z2237,Z2855⟩,⟨⟨Z686,(R Z4089 u63 63),Z686,Z686⟩,(R Z1583 u91 91),Z2427,(R u121 Z3026 121)⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4165,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,Z1778,(R Z2618 u179 179),Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3969,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1290 u154 154),Z2049,Z2768⟩,⟨⟨Z527,(R (R Z4037 u84 84) u106 106),Z527,Z527⟩,(R Z1477 u125 125),(R Z2297 u173 173),Z2895⟩,⟨⟨(R Z761 u48 48),Z4107,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1624,(R (R u112 Z2486 112) u128 128),(R Z3078 u188 188)⟩,⟨Z1039,Z1826,Z2646,Z3472⟩⟩,⟨⟨⟨Z315,(R Z3986 u91 91),Z315,Z315⟩,(R Z1321 u122 122),Z2128,Z2794⟩,⟨⟨Z572,Z4054,Z572,Z572⟩,Z1511,(R Z2328 u125 125),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z826 65),Z4125,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1681 65),(R u121 Z2525 121),Z3158⟩,⟨(R u70 Z1099 70),Z1851,Z2662,Z3908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477971 ok2477971)
