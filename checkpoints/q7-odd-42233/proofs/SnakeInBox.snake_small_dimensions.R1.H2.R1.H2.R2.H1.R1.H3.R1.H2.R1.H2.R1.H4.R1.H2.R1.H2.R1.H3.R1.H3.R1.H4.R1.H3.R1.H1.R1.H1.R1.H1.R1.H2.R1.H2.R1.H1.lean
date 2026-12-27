import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (lf 1400875) (lf 125907571876035) (lf 130307497435301)) (node (node (lf 10256777044239291965458) (lf 3424613) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11215908654132681343016) (lf 129206509478091) (lf 129758144315562)) (node (node (lf 14832345243) (lf 100066832859176) (lf 14832345243) (lf 14832345243)) (lf 12416639129) (lf 1080978823360118984) (lf 1974385)) (node (node (lf 29140078370853) (lf 128656283091016) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 1135030266232520908) (lf 1974497))) (node (node (node (lf 630813) (lf 3277117) (lf 630813) (lf 630813)) (lf 1053944579064430763) (lf 12027736546106405347394) (lf 131407277777063)) (node (node (lf 48930482233367) (lf 3309935) (lf 48930482233367) (lf 48930482233367)) (lf 3959840787) (lf 7315529805) (lf 68726792429613)) (node (node (lf 6375858207) (lf 109963242962996) (lf 6375858207) (lf 6375858207)) (lf 94905178115550791936065562) (lf 14564384967) (lf 958563)) (node (node (lf 1026915284316102818) (lf 131955757547606) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691405487) (lf 6376087583) (lf 3383707))) (node (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (lf 12684992677) (lf 44535120453701) (lf 62129454227497)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437260579666835947558) (lf 5436465223) (lf 9298240007368016167116)) (node (node (lf 35736342732825) (lf 123157516910646) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504365) (lf 15101272217) (lf 8389615723)) (node (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 53332555800657) (lf 3195157))) (node (node (node (lf 99516339658901) (lf 3359067) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 128107668906181) (lf 15638241449)) (node (node (lf 120409073868947) (lf 92369177608216) (lf 120409073868947) (lf 120409073868947)) (lf 31339772813337) (lf 16040845519) (lf 7449960527)) (node (node (lf 1008911880453079192) (lf 138550948364346) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472891) (lf 999920078253801626) (lf 14020088513050138345532)) (node (lf 89464347826477860678582280) (lf 4765294659) (lf 6778806307) (lf 3309861)))) (node (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 125357748953282) (lf 129757741613220)) (node (node (lf 118208171548823) (lf 3424615) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 120410416439491) (lf 68727060930667)) (node (node (lf 14832345237) (lf 1376296) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 1794263) (lf 62129454063665)) (node (node (lf 10773348927599370608674) (lf 1785946) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738356211759) (lf 1135030266232406172) (lf 3162371))) (node (node (node (lf 1679533) (lf 3408193) (lf 1679533) (lf 1679533)) (lf 3288703013) (lf 127007083520195) (lf 130857454854310)) (node (node (lf 84628054252200188107194376) (lf 3457393) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93091568025198314593337364) (lf 13758980293) (lf 132507057873101)) (node (node (lf 12819112095) (lf 123157382692916) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 14430036119) (lf 811059)) (node (node (lf 56627600613411) (lf 126458467762266) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 123710025195679) (lf 3195149))) (node (node (node (lf 10403094675) (lf 3490121) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 99135754527527676485877768) (lf 132506789404901)) (node (node (lf 50031738724379) (lf 3416479) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579116744491030) (lf 7449731147) (lf 9298240007367613317292)) (node (node (lf 10625612834976808796184) (lf 131953610063926) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860061) (lf 52233044189259) (lf 1007707)) (node (node (lf 127005875298467) (lf 131957099724906) (lf 127005875298467) (lf 127005875298467)) (lf 12953575613) (lf 12986944728738600452128) (lf 3375385))) (node (node (node (lf 98966516703378) (lf 3277149) (lf 98966516703378) (lf 98966516703378)) (lf 12819226791) (lf 7969930299079227113608) (lf 15638012073)) (node (node (lf 2214830107) (lf 105563317338136) (lf 2214830107) (lf 2214830107)) (lf 35737953542185) (lf 62128917192783) (lf 110620845065368920025317422)) (node (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 53332555816989) (lf 16980353213)) (node (lf 92919941079177) (lf 6644392003) (lf 106993846205060452603936802) (lf 3375401)))) (node (node (node (node (lf 145138219417609) (lf 3473719) (lf 145138219417609) (lf 145138219417609)) (lf 129204227498147) (lf 56629748359235) (lf 61029808365607)) (node (node (lf 118209782210711) (lf 3178857) (lf 118209782210711) (lf 118209782210711)) (lf 1080969475564880044) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 2214846491) (lf 125355600674856) (lf 2214846491) (lf 2214846491)) (lf 12953526425) (lf 1794195) (lf 13577312605488242360368)) (node (node (lf 99517413499043) (lf 1917034) (lf 99517413499043) (lf 99517413499043)) (lf 4362592287) (lf 53332690034719) (lf 3227907))) (node (node (node (lf 647215) (lf 3522881) (lf 647215) (lf 647215)) (lf 7315365933) (lf 127007486173379) (lf 1908841)) (node (node (lf 101715631349911) (lf 3359091) (lf 101715631349911) (lf 101715631349911)) (lf 103916265447589) (lf 14832771277) (lf 130307900350637)) (node (node (lf 14966579355) (lf 131953475846196) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 53332287348761) (lf 7852564533)) (node (node (lf 56628003266595) (lf 125359358771296) (lf 56628003266595) (lf 56628003266595)) (lf 864796144299262110) (lf 122610245099679) (lf 3326221))) (node (node (node (lf 1269907) (lf 3178833) (lf 1269907) (lf 1269907)) (lf 4228243499) (lf 128106595147973) (lf 16175145191)) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 14027448519) (lf 7584211047)) (node (node (lf 106113677910169) (lf 1523770) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311917) (lf 12765696389844770185242) (lf 8255135803)) (node (lf 1035927981531660455) (lf 12953559225) (lf 15101321377) (lf 3162395))) (node (node (node (lf 30238650343447) (lf 3408225) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 8560262142083443753096) (lf 109412288176133265261609034)) (node (node (lf 2214830101) (lf 119856968712216) (lf 2214830101) (lf 2214830101)) (lf 106115288719541) (lf 62128917192777) (lf 132507192058063)) (node (node (lf 6644097059) (lf 128655746220096) (lf 6644097059) (lf 6644097059)) (lf 139100905971885) (lf 68725987057693) (lf 210014909087806)) (node (lf 101716168319113) (lf 13624729795) (lf 107598678076773038304280612) (lf 3522857)))) (node (node (node (node (lf 11275534473) (lf 3391803) (lf 11275534473) (lf 11275534473)) (lf 129205167055019) (lf 47834057990211) (lf 13208337187768711561254)) (node (node (lf 963870386419859607) (lf 3457387) (lf 963870386419859607) (lf 963870386419859607)) (lf 3557187603) (lf 5167996997) (lf 62129722662957)) (node (node (lf 2080595991) (lf 138549740404776) (lf 2080595991) (lf 2080595991)) (lf 34638710399019) (lf 1540282755513507862) (lf 16175194345)) (node (node (lf 125905692598437) (lf 123159664394326) (lf 125905692598437) (lf 125905692598437)) (lf 4228309039) (lf 6510338079) (lf 3449251))) (node (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 1035941177416278210) (lf 62129454243913)) (node (node (lf 6789122479188201341064) (lf 3506547) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167217803412) (lf 15906611405) (lf 132507057823949)) (node (node (lf 8191210140627843104918) (lf 109963377180726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026805) (lf 15101272279) (lf 1777849)) (node (node (lf 96218610196643) (lf 138553498501216) (lf 96218610196643) (lf 96218610196643)) (lf 35738356228129) (lf 1008928926440472734) (lf 3260687))) (node (node (node (lf 1243008891927830546) (lf 3424599) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 7449600047) (lf 119310502125705) (lf 128108608430249)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 14966972619) (lf 7584210991)) (node (node (lf 123708011454617) (lf 125356808634426) (lf 123708011454617) (lf 123708011454617)) (lf 95507501207548606221221916) (lf 121510733373595) (lf 68726792364093)) (node (lf 31339370061863) (lf 12953526433) (lf 8302034753247350751392) (lf 3522847))) (node (node (node (lf 47830836371475) (lf 3514795) (lf 47830836371475) (lf 47830836371475)) (lf 35737416605737) (lf 58829979607107) (lf 131407546245291)) (node (node (lf 6241624093) (lf 128653061865496) (lf 6241624093) (lf 6241624093)) (lf 106115288719529) (lf 123709085573325) (lf 1080995317913796814)) (node (node (lf 11476983971) (lf 119860189937736) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697948) (lf 139103322218715) (lf 1720442135247568958)) (node (lf 8560081976655523119240) (lf 55530505183301) (lf 107598678076773038304034852) (lf 3178801))))) (node (node (node (node (node (lf 141841429446674) (lf 3391797) (lf 141841429446674) (lf 141841429446674)) (lf 32438747504683) (lf 125907840311491) (lf 129757943210180)) (node (node (lf 87421443301523) (lf 3457381) (lf 87421443301523) (lf 87421443301523)) (lf 11216124826914795126824) (lf 120410282221763) (lf 130857655943338)) (node (node (lf 10805813397) (lf 102265856147496) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 1080987069898670284) (lf 62129856946281)) (node (node (lf 55528894308389) (lf 131954818023496) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244527) (lf 1008927827197264028) (lf 1974465))) (node (node (node (lf 147339658756124) (lf 3277119) (lf 147339658756124) (lf 147339658756124)) (lf 3288703019) (lf 12027736550504854511682) (lf 128108608413863)) (node (node (lf 31337759285257) (lf 3375473) (lf 31337759285257) (lf 31337759285257)) (lf 1482805) (lf 6241755205) (lf 110016382146554406048989228)) (node (node (lf 86441664369572614550798358) (lf 1474612) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559979) (lf 14564384919) (lf 958515)) (node (node (lf 1026919682631049378) (lf 138552827412566) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691405471) (lf 6376054863) (lf 3178761))) (node (node (node (lf 1812127763) (lf 3375433) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 48933703852103) (lf 57731139051561)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835947542) (lf 6376005711) (lf 9298240007368016167084)) (node (node (lf 53328528777241) (lf 125356540198966) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 14564270233) (lf 8389615707)) (node (node (lf 127005875314855) (lf 128658296356966) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779502624) (lf 53332555735073) (lf 3227925))) (node (node (node (lf 810733705035423890) (lf 3391835) (lf 810733705035423890) (lf 810733705035423890)) (lf 11745452199) (lf 119310502109321) (lf 128108474212521)) (node (node (lf 837756402579759250) (lf 98966247473176) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558569) (lf 8781650092566125297862) (lf 7449960495)) (node (node (lf 1008911880453062808) (lf 109964048269376) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 103916399665325) (lf 1810525) (lf 14020088509751603462204)) (node (lf 89464347826477860678565896) (lf 5033730115) (lf 7181492323) (lf 3162407)))) (node (node (node (node (lf 13020446866) (lf 3359031) (lf 13020446866) (lf 13020446866)) (lf 10994520702001000833058) (lf 125358017388738) (lf 1062977070777794724)) (node (node (lf 118209782161559) (lf 3457383) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607913) (lf 129207314800843) (lf 62129722712141)) (node (node (lf 14832607389) (lf 117659019165736) (lf 14832607389) (lf 14832607389)) (lf 12416622761) (lf 1761475) (lf 13577312605488510992464)) (node (node (lf 95119098552483) (lf 1835104) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211743) (lf 1826911) (lf 3187075))) (node (node (node (lf 13691617436) (lf 3440961) (lf 13691617436) (lf 13691617436)) (lf 4094042157) (lf 118211393167559) (lf 127558852591782)) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (lf 93091568007182266614972436) (lf 14832738507) (lf 132507057873069)) (node (node (lf 14966595743) (lf 125356405981236) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 999917878962077846) (lf 1666398940121808946)) (node (node (lf 30239724216359) (lf 128657491050586) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 123710025162959) (lf 3244301))) (node (node (node (lf 1220755) (lf 3162443) (lf 1220755) (lf 1220755)) (lf 4228259887) (lf 99135754527527676485861384) (lf 15638257893)) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091751) (lf 6375989319) (lf 1957999)) (node (node (lf 10625756950164884652056) (lf 138550679928886) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738221977645) (lf 52233044189211) (lf 1007675)) (node (node (lf 127005875364007) (lf 138554169589866) (lf 127005875364007) (lf 127005875364007)) (lf 12953575609) (lf 12986944728738332016672) (lf 3424537))) (node (node (node (lf 98966516727957) (lf 3342685) (lf 98966516727957) (lf 98966516727957)) (lf 16040452263) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (node (lf 1946378261) (lf 109961363914776) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 53331750395977) (lf 132507192090855)) (node (node (lf 6644080675) (lf 123158187999296) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 68725718605901) (lf 139104060407996)) (node (lf 128104447402149) (lf 13356277955) (lf 1876069) (lf 3408169)))) (node (node (node (node (lf 145140366901257) (lf 3506487) (lf 145140366901257) (lf 145140366901257)) (lf 129205167038635) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 819742003801809042) (lf 3359083) (lf 819742003801809042) (lf 819742003801809042)) (lf 1080969475564863656) (lf 1053962173263995074) (lf 68726792478765)) (node (node (lf 2214846487) (lf 126455112319016) (lf 2214846487) (lf 2214846487)) (lf 12416524441) (lf 119861130313874) (lf 13577312604388730732592)) (node (node (lf 125905692565667) (lf 1966192) (lf 125905692565667) (lf 125905692565667)) (lf 4228341815) (lf 53332690001999) (lf 3326211))) (node (node (node (lf 148439304618014) (lf 3547567) (lf 148439304618014) (lf 148439304618014)) (lf 11879686315) (lf 127008023044291) (lf 62129454243941)) (node (node (lf 119307280490633) (lf 3391859) (lf 119307280490633) (lf 119307280490633)) (lf 101716973625493) (lf 15906513101) (lf 139104127639757)) (node (node (lf 12819095703) (lf 138550545711156) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 48934106505241) (lf 1675407238955302964)) (node (node (lf 56628540137507) (lf 126458870415456) (lf 56628540137507) (lf 56628540137507)) (lf 864796144030826654) (lf 1008928926708973774) (lf 3162383))) (node (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 110514274869385) (lf 132506789404841)) (node (node (lf 87421711769747) (lf 3359103) (lf 87421711769747) (lf 87421711769747)) (lf 104465954168998) (lf 14966989007) (lf 62129856897103)) (node (node (lf 123705863954585) (lf 117660227125306) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311901) (lf 12765696389844702937114) (lf 2072701)) (node (lf 1035927981531652258) (lf 12953559217) (lf 123709890961569) (lf 3195163))) (node (node (node (lf 47830836387863) (lf 3440993) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622121) (lf 1663051) (lf 109412288176133265261609002)) (node (node (lf 4093911069) (lf 123155503644696) (lf 4093911069) (lf 4093911069)) (lf 101717107974313) (lf 12396644407632502292552) (lf 132507192058031)) (node (node (lf 6644129827) (lf 131954281152576) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 12839366271999406604316) (lf 210014908956734)) (node (lf 128105521160357) (lf 1630403) (lf 107598382910851810972958756) (lf 3162411)))) (node (node (node (node (lf 13423018121) (lf 3440955) (lf 13423018121) (lf 13423018121)) (lf 129205167022243) (lf 56630687883331) (lf 13208364209916567142438)) (node (node (lf 963870386419851410) (lf 3309933) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959873587) (lf 7315497035) (lf 68727060930637)) (node (node (lf 4228112411) (lf 100067638165556) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 1540279456911376406) (lf 16175177961)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 4228309023) (lf 52232909938767) (lf 3482023))) (node (node (node (lf 13825851550) (lf 3293509) (lf 13825851550) (lf 13825851550)) (lf 11879686309) (lf 1035945575462789314) (lf 62129454243881)) (node (node (lf 7969714099905612644488) (lf 3342709) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 8707854109071898132676) (lf 132507057823917)) (node (node (lf 1318945) (lf 1490998) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 14564384969) (lf 15638143161)) (node (node (lf 100616656707747) (lf 126459138850916) (lf 100616656707747) (lf 100616656707747)) (lf 35738356162593) (lf 1004422578034032798) (lf 3293455))) (node (node (node (lf 86321931657363) (lf 3473751) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 128106595147913) (lf 16175145189)) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 16040714443) (lf 7449960551)) (node (node (lf 864779649745649816) (lf 126456320278586) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187765) (lf 14967070923) (lf 14020088513050675347548)) (node (lf 57727649128487) (lf 12953460897) (lf 6913040483) (lf 3277089))) (node (node (node (lf 47832446984211) (lf 3228003) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 12175256455500821782594) (lf 130307900137643)) (node (node (lf 10805813403) (lf 131951596797976) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 123709085573321) (lf 1080995317913796782)) (node (node (lf 93469629776035) (lf 123158724870216) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 123709890977949) (lf 2072817)) (node (lf 8560118005452542083208) (lf 1459208065542299714) (lf 130307766132933) (lf 3211569))))) (node (node (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 125907840344261) (lf 129757943210148)) (node (node (lf 100615582834835) (lf 3359079) (lf 100615582834835) (lf 100615582834835)) (lf 11216124835161333678124) (lf 129206375243971) (lf 1941613)) (node (node (lf 12684894365) (lf 105564391079976) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 1080987069898670280) (lf 62129856946257)) (node (node (lf 10773132750418941878306) (lf 138551887888456) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356244511) (lf 1135030266232520860) (lf 1843393))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 113812943986883) (lf 131407143297191)) (node (node (lf 84628054252200188107210772) (lf 3408241) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93089501971846011145191444) (lf 7315628109) (lf 110016824868412175078228012)) (node (node (lf 10805829787) (lf 117659824472116) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 14967038151) (lf 1007715)) (node (node (lf 1026919682631073957) (lf 123159932829786) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691372719) (lf 6376054815) (lf 3211529))) (node (node (node (lf 10109040946669330530323) (lf 3424585) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 15906349229) (lf 99135754527527676485877828) (lf 62129453998121)) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 7449747535) (lf 8855504637150434525356)) (node (node (lf 53330676293661) (lf 126456051843126) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 1008925627905540248) (lf 8389615675)) (node (node (lf 100617059360931) (lf 131956831289446) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238511067168) (lf 12986944728738600517712) (lf 3277077))) (node (node (node (lf 85772108734610) (lf 3440987) (lf 85772108734610) (lf 85772108734610)) (lf 12819226795) (lf 128106595131529) (lf 16175145161)) (node (node (lf 981871590655615122) (lf 100065759117336) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 1712209) (lf 7449927759)) (node (node (lf 1335331) (lf 1572928) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 53332555817037) (lf 16980484317)) (node (lf 97318121824421) (lf 5033746499) (lf 6913024067) (lf 3211559)))) (node (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 125358017413317) (lf 1892455)) (node (node (lf 100615985488019) (lf 3506535) (lf 100615985488019) (lf 100615985488019)) (lf 864788446912544936) (lf 129207314768067) (lf 62129722712109)) (node (node (lf 8117414157133615939732) (lf 119858042454056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622745) (lf 1761427) (lf 13577312605488510992432)) (node (node (lf 99517145063587) (lf 1867876) (lf 99517145063587) (lf 99517145063587)) (lf 4362592311) (lf 53332690034775) (lf 3195139))) (node (node (node (lf 385055) (lf 3473729) (lf 385055) (lf 385055)) (lf 7315267629) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 84122774184073) (lf 3506545) (lf 84122774184073) (lf 84122774184073)) (lf 93091568025196665124454420) (lf 15906480331) (lf 139104127639781)) (node (node (lf 10671579287) (lf 126455917625396) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 1777753) (lf 8389566565)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (lf 864796144299327662) (lf 123710025162911) (lf 3260685))) (node (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 50031738707987) (lf 3473789) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091735) (lf 7449862223) (lf 62129856929895)) (node (node (lf 88521357631641) (lf 105565599039546) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977629) (lf 51133398212635) (lf 8255266907)) (node (node (lf 819750800968704162) (lf 138554572243056) (lf 819750800968704162) (lf 819750800968704162)) (lf 12953575601) (lf 12986944727638820388896) (lf 3490073))) (node (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 4093878299) (lf 1245208) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 2886000675) (lf 125357211287616) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 68725718605853) (lf 7449862207)) (node (lf 128104447402121) (lf 13624713411) (lf 59930162274341) (lf 3424553)))) (node (node (node (node (lf 145140367032329) (lf 3522871) (lf 145140367032329) (lf 145140367032329)) (lf 102816082649251) (lf 56630151028807) (lf 13208364209916567371846)) (node (node (lf 963857191877664914) (lf 3391851) (lf 963857191877664914) (lf 963857191877664914)) (lf 3691421747) (lf 1679437) (lf 68727060930661)) (node (node (lf 4228128799) (lf 128654135607336) (lf 4228128799) (lf 4228128799)) (lf 7084382990303170461848) (lf 1761367) (lf 16175194349)) (node (node (lf 125906229436579) (lf 2064508) (lf 125906229436579) (lf 125906229436579)) (lf 4228341807) (lf 6510338135) (lf 3350935))) (node (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (lf 11611234469) (lf 127008023109831) (lf 57731273498697)) (node (node (lf 119309428007061) (lf 3424627) (lf 119309428007061) (lf 119309428007061)) (lf 103366442524836) (lf 14832738501) (lf 139104127639725)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 53332287234073) (lf 1908953)) (node (node (lf 56628540203047) (lf 128657893703776) (lf 56628540203047) (lf 56628540203047)) (lf 860289795624386718) (lf 1008928926708973726) (lf 3211535))) (node (node (node (lf 29138736029715) (lf 3359063) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 119311039013063) (lf 15638257865)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 104465954168982) (lf 16040730831) (lf 62129856897071)) (node (node (lf 123705863938201) (lf 119859250413626) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 14832853195) (lf 68727329366109)) (node (lf 1384489) (lf 12953559201) (lf 15101305041) (lf 3244315))) (node (node (node (lf 47832447000599) (lf 3473761) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688745) (lf 58829979623499) (lf 109412288176132714901618730)) (node (node (lf 6241394717) (lf 125354526933016) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 12396716465226540220488) (lf 131407411994831)) (node (node (lf 11208532131) (lf 138551351017536) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 12839492372788972978204) (lf 1720442135247568958)) (node (lf 128104447385737) (lf 1663171) (lf 107598678058756990325784612) (lf 3195179)))) (node (node (node (node (lf 13423149193) (lf 3506491) (lf 13423149193) (lf 13423149193)) (lf 837765199746654370) (lf 56630687948871) (lf 13208364209366475784230)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 5436448837) (lf 68727060930605)) (node (node (lf 6375596059) (lf 102266661453876) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665770) (lf 12617996333166656798742) (lf 8892402629997261095088)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 96111964126363120197550110) (lf 6376087639) (lf 3514795))) (node (node (node (lf 1204243) (lf 3342661) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 1035945575865442498) (lf 57731273269289)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 1695823) (lf 139104127590605)) (node (node (lf 53328528793625) (lf 117659958689846) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026781) (lf 14564384921) (lf 15571026104)) (node (node (lf 127004935774371) (lf 128658162139236) (lf 127004935774371) (lf 127004935774371)) (lf 35738222010401) (lf 1843297) (lf 3326223))) (node (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 128107132035269) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 3506559) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558581) (lf 14966972615) (lf 61030076833871)) (node (node (lf 1008894837821505688) (lf 128655343566906) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187757) (lf 14967070875) (lf 14020088513050675347516)) (node (lf 89464347826477860678582308) (lf 7121298999747529801888) (lf 7181475939) (lf 3178789))) (node (node (node (lf 47832447049751) (lf 3375461) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446957) (lf 12175328513094859710530) (lf 130857723322570)) (node (node (lf 10537361557) (lf 138548666662936) (lf 10537361557) (lf 10537361557)) (lf 12953526455) (lf 123709085556937) (lf 1080995317913600174)) (node (node (lf 1351717) (lf 125357748158536) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 139103053766861) (lf 2072801)) (node (lf 8560118009301034123400) (lf 1459221259950268482) (lf 130307766132901) (lf 3244337))))) (node (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 112163609419970) (lf 127558718357668)) (node (node (lf 100615985504407) (lf 3408231) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 129207314784459) (lf 62129722712165)) (node (node (lf 12684861589) (lf 109962437656616) (lf 12684861589) (lf 12684861589)) (lf 12953526453) (lf 1080987069898653896) (lf 62129856913489)) (node (node (lf 10773348923201055662114) (lf 1753174) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 4362592315) (lf 1135028616763637916) (lf 138554573062336))) (node (node (node (lf 1679517) (lf 3375425) (lf 1679517) (lf 1679517)) (lf 7315234859) (lf 118210990497987) (lf 130857454854342)) (node (node (lf 84628054252200188107210760) (lf 3441009) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93091568025198314593337380) (lf 14027432139) (lf 132507057873125)) (node (node (lf 10805829783) (lf 119858847760436) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 14967038103) (lf 1007667)) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 123710025195727) (lf 3178765))) (node (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 99135754527523827993837576) (lf 13282128667113555558440)) (node (node (lf 50029725442067) (lf 3391869) (lf 50029725442067) (lf 50029725442067)) (lf 11437260579666835849238) (lf 5302214727) (lf 9298240007368015970476)) (node (node (lf 53330676293657) (lf 128655075131446) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 1794139) (lf 1007723)) (node (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 11806208974138999439392) (lf 12986944728738600517664) (lf 3227927))) (node (node (node (lf 98966248267922) (lf 3490139) (lf 98966248267922) (lf 98966248267922)) (lf 16040452267) (lf 8560262142083443769540) (lf 16175145129)) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 53331750412361) (lf 7449927727)) (node (node (lf 2617548835) (lf 117660629778496) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 68725987057755) (lf 16980484285)) (node (lf 101716168335525) (lf 6644359235) (lf 6913024035) (lf 3309863)))) (node (node (node (node (lf 40134926082057) (lf 3424567) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 1630279) (lf 57731273252903)) (node (node (lf 118209782145171) (lf 3539303) (lf 118209782145171) (lf 118209782145171)) (lf 1080961229026328744) (lf 981897982156300482) (lf 68726792478821)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (lf 12953526441) (lf 1794243) (lf 13577312605488510795824)) (node (node (lf 125905424130211) (lf 1884262) (lf 125905424130211) (lf 125905424130211)) (lf 4362592303) (lf 6510338139) (lf 3219847))) (node (node (node (lf 647199) (lf 3506497) (lf 647199) (lf 647199)) (lf 4094009381) (lf 127008023060679) (lf 130857387475110)) (node (node (lf 119307280507029) (lf 3539313) (lf 119307280507029) (lf 119307280507029)) (lf 93091568025198314593222676) (lf 14027432133) (lf 130307900350669)) (node (node (lf 12819095707) (lf 128654940913716) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 53332287348809) (lf 8389566517)) (node (node (lf 56628540153895) (lf 138553095848026) (lf 56628540153895) (lf 56628540153895)) (lf 864796144299327646) (lf 122610245099727) (lf 3293453))) (node (node (node (lf 1237139) (lf 3342667) (lf 1237139) (lf 1237139)) (lf 3154468903) (lf 119310502125765) (lf 128108608659625)) (node (node (lf 10404224882845128286226) (lf 3506557) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107859607) (lf 14027448523) (lf 7584211051)) (node (node (lf 123705863954589) (lf 109963645616186) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311925) (lf 12765696389844770185290) (lf 8255266875)) (node (lf 1035923583082487970) (lf 12953575585) (lf 15101321425) (lf 3522841))) (node (node (node (lf 47830433718291) (lf 3375457) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 8560262142083443769480) (lf 59930565173291)) (node (node (lf 6241361947) (lf 117657945423896) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 3422871587) (lf 126456722931776) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 68725987057741) (lf 210014909087838)) (node (lf 97318121808009) (lf 1614019) (lf 107598678076773038304280644) (lf 3457321)))) (node (node (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715875) (lf 56630687899719) (lf 13208364209916567371814)) (node (node (lf 963870386017198226) (lf 3441003) (lf 963870386017198226) (lf 963870386017198226)) (lf 3959857203) (lf 5436448843) (lf 62129722662989)) (node (node (lf 6375612447) (lf 131952670539816) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 1540282755513507910) (lf 132507192107185)) (node (node (lf 99517413531813) (lf 119861129461846) (lf 99517413531813) (lf 99517413531813)) (lf 4228341791) (lf 6510338127) (lf 3416479))) (node (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (lf 12684992683) (lf 963883583378350274) (lf 57731273498665)) (node (node (lf 101715631349897) (lf 3473779) (lf 101715631349897) (lf 101715631349897)) (lf 103366442524820) (lf 15906480325) (lf 139104396091621)) (node (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 123709622509769) (lf 1908921)) (node (node (lf 10847144907794660253730) (lf 131956428636256) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1581121) (lf 1008928926708908190) (lf 3244303))) (node (node (node (lf 29139004497941) (lf 3408215) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 114912455614601) (lf 15638257833)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 101167352037526) (lf 13893198023) (lf 7584211023)) (node (node (lf 123708011454621) (lf 123157785346106) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 14832853147) (lf 68727329366077)) (node (lf 26940786663461) (lf 12953526449) (lf 15101206689) (lf 3277083))) (node (node (node (lf 30238650327059) (lf 3490145) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446959) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 6241361941) (lf 126454038577176) (lf 6241361941) (lf 6241361941)) (lf 12416639157) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 11476967587) (lf 1638472) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 123709890977997) (lf 210014103650366)) (node (lf 8560118009301034123428) (lf 1613893) (lf 107598678076771388835266596) (lf 3309867)))) (node (node (node (node (lf 368669) (lf 3522875) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 12027664488512367419458) (lf 131407277777095)) (node (node (lf 18143619768341) (lf 3285391) (lf 18143619768341) (lf 18143619768341)) (lf 3691405331) (lf 6241787981) (lf 68726792429645)) (node (node (lf 6375596055) (lf 105565196386356) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665754) (lf 1540282755446259734) (lf 1007733)) (node (node (lf 810742502202319010) (lf 128657222615126) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691405495) (lf 6376087631) (lf 3547567))) (node (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 1646665) (lf 62129454227529)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 5436465227) (lf 139104127590573)) (node (node (lf 53330676293663) (lf 119858981978166) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 15101272265) (lf 1024123)) (node (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568176) (lf 53332690051153) (lf 3424531))) (node (node (node (lf 99516339626131) (lf 3539287) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 114912455598217) (lf 15638241481)) (node (node (lf 120409073901723) (lf 3539327) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813353) (lf 16040714439) (lf 61030076833839)) (node (node (lf 1008911880453079196) (lf 131953878499386) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187741) (lf 14698504347) (lf 14020088513050675216444)) (node (lf 89464347826474012186542088) (lf 1597507) (lf 6778806339) (lf 3195173))) (node (node (node (lf 10256777031044749778962) (lf 3391845) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62126769446953) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 12684861595) (lf 98967321215016) (lf 12684861595) (lf 12684861595)) (lf 12416639145) (lf 132505178579145) (lf 1080995317645164718)) (node (node (lf 29139809902627) (lf 126457259802696) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 139103053766813) (lf 2072769)) (node (lf 8560118009301034107016) (lf 112713432342723) (lf 128108474179749) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c720f9c1f303e211c25cac02700520dd25c9c30101162e54060845b17252e56081815f02520b525c9c52b05aa29d416b4b91826e0ec25c7c4f10d9a18e4344870a971b0ae415a810700c92e2e1d3808705a92e262f1872a970f257419f8970970b063c4eb4b8385c60a6c5c0c381058122ce459872a96ff196c3054b7d852e0a5449a48078306201c5844b7b8ac20fd42484b798bb617744e14b7791821eca403c807054d2dd61f684909047185441185ee96e71cc44c64b71852e0a9a5b7c0c10186011c04d4b6d852a282a5b5c7410d1e1d6a56dc73f15b52da639f875a96cf09fc3894b65917e22023e5c8bf0f952d6e5ad88da96c71cfc34a8a7116461d6a5b0c8bf10892d7e4658af505852d76419881496b7283c30a4b598e8e1dc25abc04d065d2d5628b861516a7283c42d4b51968a20b257ec52f15f92d3e579876e969b192c3144b4b869e1cbc3af4b4991b62d1e3888b45915622a25a1c19b0c9e181a5a0c3870ee12cde3438b36967f1b4420b8b3d950e1dba59dc07505ca2bb41c6881305852ce600280090a252cde2ee85f0966b0b0c50982c08f6f1edc0194b3394ca171a43bc87910ed2cc63a086890eb5286650c8672965f051c5768b290b8d2cb6342860496571d141a2875e949f1d145274b2990aa21ba593c72705812c96368876e964728b44624a4191a229041534b218e162c7e4698b1d91aa228a58dca910ebd2c66548876e962f171c3af8b15948e21c2589c73d05fa1e1a588c30101812c3e3668b0d8bc61852585c295054d2c26398818314552ba63a38ae8960f075c3864b05885e195429d846e960714ec39e4b01828e171a57fc1af0c2d2bf627885c48f2f06bc39586170f2e22ca57dc38d15162be61608af791b22bd645f880e95e72364578c8bf1111204e42e887910252bbe13f81e095db01d428c4aeb84fe1c3255dc2ff15752ba6367876e95cf14440714ae585fe0b5a571c13d0b952b860e4862e95bf0724315483191be0f043cfc79f10612b7636d861495b716543b74ad985ee0ad256bc4f10e152b56278871295a70bfc0ff4ad18db6185a567c38105852b36347875c95971d9c1964ac98282015c052478d91861e324fbc9f700652b1e03a82c48ceb0a54161447b8cea19cc24d847a958b04fc1c583c49587051c2e54ac186720f024f8c1a70c2d1e9e3d3802293bb27743d4478b8f1627c2450c4170a2d1ba601986e90f7621b44504205840a08242a8854f0192033455fc47908ea27b255ec3870ee9212e460884a86f30fb4254840a86ef0de40128376859f05d416782b88f431cfc3af88c50f42234c4f24abb838607f255cc1c70c552ade37981c70c512ad617c82d2956712d42034ab1812200ea557c62b0de60732556c4b508152aae5558aad120e19044be4aad8c8a18fc4884aab937e260c321891695532aa44bf864312252aa631a8637120d28062bf8a00954f10b43134aa58e922a2a551c1bb05ad211e455884695431a143014a9f83920b5a54ec39314d52a6e120802a95330e343b84a97834e0b5a54ac7670c092a4e3ad8a9194762312547c6850e1d2a362ca8a8b871a1dca544c59514d62a1e51c8516950b22fc42c485591aa2152541c27f03c5208e516887c873b00cc1ce87b9113e208a540c4f9097529fe20b861494bb130c52e47bd86b60ad23cac0330f2a1ef253ec345063d29ee372876e94f30bdc39e4a778d7200aa3f8c79f0fe11fb645f87ec94eb04dc13483b094e71d7c4ecc9d9100929c636885f98bb618522f9c5f30e4217e2537c39f05a929b60e1862894d716543b94a69885e189a533c76f14cb28ec4374a6384d200ea530ca5b1051297e0d38a3494bb13143b74a5b9192200a43fc8c910fd296636d861c94af202c46a88268fa323043e84a558cd228f2266c773099a1dc2529c03301a21ed43e9c8c30fa51fbe1b3832e8f371fbc1df879b1059294617b82d4949f0cfc3af4a4d8f361fba525c72b100223544584a498d7e00aa523c8c9118d291651d880093d727ac40047978f2e221a521c2f105a929063cf8808947f0bcc16b4a3d86161cf2403c883100d28ee46a88d2855f159c3af42a5854a1c8c1574849863a205e3d088168f3b1e744244a3990b222fc46c4a37885e18aa2cdc59b083a145a51ac2f705ad28ce21786550c5528c614b8345054d28be2f2872a945b23544424a2b8bb617c2514c69b0d3a008a3ccc29511a623643d087991002209c40782a90782027c1614247848e082a513c6070c0a12dc35d802a944b181c30284b7080d288e26f8a169443086c3414a1f8bba1a1c3394a1d837a195c3154a1b8bba1a3c3384a19918a224e46a8892942f09b401d49e18e5e278250ac6cd1365284e03e807b141928464088a0f9156222a506c1b3036a277e4ef800291071e6c4414a0b80ea0b0a504c1af0581281e30486030cc2067a502c5111407143c0054a018afa00aa4ffc36b13d127f61b58369005527ee33f8683048a12b401549f981b627a24fbc7b513eb008c3c7c78f0f5127ce366861693e31e2400149ef891a1a024f6c00300461e2446087a693d7235440549e98d6a1acc01549e786b60cba4f2c3930ee1278e34a89e1869e1d724efc0330f1a230c3da49dd8f1e276e3da803293b31e6446549d78a162756286800a93a706f431549d1838618aa4e7c18d0571) (ReplayFast.packedGroup 6 0x1cbc4c68bcf12451d562788b2115b5028e13881fe802b22a4455887480232eb449d8815130e0c3c00a897703aa1e0c3bf8785132626544c5852f09e216543d18adb11b2236c46988bf115623544028845115221bc38585c50d0a1d5434a85710eb226345148bcf0cc2181430187a9124605f41fb88c3052a0ab422587a5054e028c00847a3902a261c3c2898b0b2a00544bb852f0efe26543c18993175a24ec18781d50d961b6436886d70d9e263c4c886570c4e18a420781a7038206f4404892317be1cbc4768b9f0f452f7e14a807505c20b14409851c973f1e144c585950a5e1dfc4ca873f066e28144c485670a2e1d7c4f5ca4710ad1e8e3c2898b0f06264c278852f106e0274207843107e200ec33e810f02a21a1401983dd0f6609c446087130f46229c00888bf108a112241bc00b00a20cba404c35b056e0fcc4044815906e0c3c00a8977175a24ec3c1877f0f0a264c4ca898b0e7e13c44f58923052a1cbc5cf853d0e6a2f7c40a898e973f2e7c39e8657131d2f4e5748a911661205600a801b17a60f4c40a81fc97a700544bb898b09e205741388bd30e212f7e491872f12760a544bb84f1173e14f439a801b17be1c4438582710d2a07fc5c2898c97bf1cfc5e9c8a311aa234c3b7858f0a1226225cfcb9f131a2f26330873c973f1cfc34a85db15431c2c4538a2f917e22d439549eb8efe265439f878513161e0c4c9830f179e1ef40c6898d17be1a5438588a51192231c3ad883b8ace20e65028988906f1b2c3c189930da2263c32b8629102b06f44eb4015861e0052405c73f0eb9200e2ed898c8ffb0f843fe478d8f1a000a3fec70d0e160a0424e87ff07f621b441d478f8502008c3c787fa87b722f441c42ab8d961b44534898e824f230c41b40998d0e264200ac099175a24ec5e481270ffa00544c641ef82f20cb200acbcf1246198c145899307b609c421f877f0f0a1b0c39e8995131623b400a82ab03de118c3034015979e248c39781e5165a0052155c52d0cc607ec0be82ab131e18a431586cb089e2a8440142ab85c201d42ca873f0e5e0a543688adb11b222fc402880f10b222d415582c50586147451780550736107450647fd824e02645d6893b179219a43fe480997a6002a3fecbdf0516264c1ed8271087e07543bf8785132a262c3fe8695131e1b0c476801510061b2c314480395b61f3658f870c802b01d4298873f0516264c13881d5034e07943de8923052a0b84162880d1022005446488ab118e22a43ad85c30e251b0e00b85430181184e3a181e98ace1d6a093cbad12762f245f68bcf12462f9c19b836106be0d744ca802b080a1cbc14a86630f0a1cf44c5852d0a861cfc476807505c21f3422c8613034e07a4162860b101a1a1409346138b2a1cbc14a81f702fa0a9c40488031066232442f88df101a147456d82c50c261b2c36147cd852a07fc0fe817d034e0a9c4f582c48f930f7409d82950cc610fc0ea87830efe1e1439e8993132a262c296854311da01d41708015058a069c0fe800d08b2029c3e6887911ba2b6c36586d10d8718b44c7401580ea165439f880b102a2354419886f0f92237c2e580a715b62e7c27480150db21b0a5f6cbc90cd22f9c19b835b06c2248c5f4899497d701d44764be9975a24ec14a898d17be1e0c5f0899311da1cfc34a807505c21d7446588bf100a203c15382c502fa069c0fb4be78cd21e145f0815c97cb28e45764be38da2263a04ccbad0132198c5e485150e7a150c5abc04f012d026604c83d3179214545d68b57012e068e3348be0813319a45e485150131049e46488c70eb902664c68bdf00da2eb449d87830efe264c4ca873f0d2a2f84476809701320014026812713ce0f74491833706ba0a54170875d0346232c0fb88bf034e203c1624be18a861cf25efc72d17631dfc4ca47fd8da20edc3bf8785132a262c39f869515b6236446b88db176222fc46488ab1072220444488c7115222f45158bb50eba1c343fe81b5045e0a025eec6cb0c4d274e4e989d697b706cc2f3861697b31b6c3b74bd793ae2f5610d832c82bb0cbc0ae83dc97a701241974bd18d1226425e7c19b0f792f265e1898697631b442ed88d911b622fc4558881111222a42f78a710e1612741f083fa82bb049407d815c975b2f244c382f914de2eb417c8a6f00da1e145d8898b11b2165445f88590a312f3631c8bcb8f06264a5e4c2f905a62c760dd89d6910b2c744424bc38cd22c0a5d6c2f905a6070c4c781bb037e069c4eb8987175a25dc2978bc6975b0be44eb8987179223b42968669178626343c185db1762264c46c86d10c662eb25e4c531178f1e144c54bc58cd21cf25e1c2f9010a005c5c5800b00761094200846c978303641974bbf8e1a1d745deca4711492eee202860294ef0cd419680ff13f51b0e0198b770f451aee35d8a768d831b0401486c297731d0450f4bb78be217cc2ef83fa976b176c5d9c6d10c2d2ec63c1877f0f0a264c4ca898b0e7e2b6c53586d106fe263c5d7c1c305a52eb645f88890c2d2eae3208aea97530a6c1c9831e974f27943b88ba5870e24da5d1c1c905b10ebe01380250d890eb61d7803507592e8646588730ae21d7c07985c6973f0e6c5cec5a50ee52e6e59089e4973301d4299851a964f2d6c3b8488b8c36222444588bf115623644088b270ee12e5e21b84d109be)) (q (ReplayFast.packedGroup 6 0xca3d6c7b90065008e3d880228f571eac01147938f5a008a001c79300051e463c88002840b1d3c1024a318c662d8a3ccc2e10f31201e39888069047176c41149e38e5a278a50dc72f17e127963978bfa93bb0bac56448d38e962af2463c72d159922ae3a58a9c9153178c52c48998c662ed2361c3130d85224617d8b8a91131cbc59548818c6e2c2242cc72f146121163a589e490771cfc4f048378e82286a407c65f16051ff618387bc8f530c0c5e742478446091a3d1c4a916e91e262ed85e50bce000c0c3878911821f721ebc23305210f3635786048557051c17583c08517042c2c4828780520df20f2c4350c5d068e58f877082bb1104385415189161bd433e401182a200441e5839f12760e841d1803b06fe1e0c3bf87850cae264c4ca898b0f461cfc0ae8bcf0e7a248c2968287117e21640d1877111ae2324463828b081e10d40f289868517195c3138a1d0dea264441d8b30834700441cf893b07420e8c01d81510cae1e0c4c9877f132a1e144c5815d07961cf45e7892303460f3c1e486cb0d9e2f74314899109ae10d421881bd0d06191c2a2800b140a0ca4109802b0b02016c08642878e7e232c46c89dd0ee1068e2168bdd112105763c2898b00221e0c4c983cb0efe26541cf893b0e7e054432b83a1074600ec1bf898d0d2a05744bb863f09e2068c45f8859050e2c843b8428797ba103c21a89870a5e07962ca85168347229c46c870b14d62f7421a898682bb1cfc32b837f1606261c2ca8a6b11b222fc42c873d0a5a234a0a8c98f00220f2c1e6839f12760e841bf83b703aa1e0c3bf8785132626544c586d10f461cfc3b888d911ae236c45f88c91156220440788451112231c4548151131a19845e7873d124614b40ae897709e218e438586850c0618141fb818f0896074c00681fc82bb0a545818543130e23b41708a0a82a31cfc3688633176a176c34a8a2b14e206d438585ef0eba08bc27887fc8023004431882ab02a2068c4bb83d7131e0574138828b050e264c31f898d07a61dfc3c28995131613c43d4898715b6236c45588a90e1e1a143018605031e079441b83eb0c551ea63d4803717ae1bf23d4c03b09be274a0aec1a312ee00443d4898d055618c4187877f0f0a2f3c4ca898b12461cbc39f815d066e22644c38adb11ae2324463875f0eba159c3428989170b18140c78a0491331cf429e801b170a07fa0aec77f132a1e0c4c98011034625dc1878785131618c439e852d09e20aac1ee813b02ba261c2ca8adb112b29942e5415d8f0a0c3c29e815c8f5318fc5e543d7979a00421b0c8ab1131068e0d18361132a0d6c49183d307a20cdc008863116061ea460541a387ae0aac0088631175a24ec18787830efe1e144ca898b03462f3c44a873c83470aac4c58bad12760044318830f1606261c56d88db115622a446b88c9118e236445f88590b2a264c3d1873f131a1a540d182710eb61c3c2e0873d11a7150c45acaed11d922564918891852a14b429d8543130e23b42ca8adb00ea0b8446c88bf101e2164162851d0e07069c207862a83470c3c0d1815c87af2eb449d898f05560044318830f0f061dfc3c28993132a262c319898d16062f3c4c389230b2a2b6c46c88bf101e216439e82950a5a150c47682e100ea147430782c482a300440a8828b050e0f4c4c9870307ad20e651d8ae887af2eb449d815107a60a2c4c983d705120aac0088631131e18e43198977131a1dfc3c28b03179e26544c5898712461cfc3978adb052a236446b88bf119222d446388391712264241cc647005620e4342875b0ace262406d832e9073180c3028401031e20165e0800a8f9322fc40247b58b3a26223d9c8c91129054615580110c620c3c3c1877f0f0a264c4ca898b0f461cfc3d989770c7218fc4c7898d02a218a419b835f06ba06f4015864713221a243ae88c511aa234c3b7858f10711ece3bf8995061e1e1400886310f52068c0ae833706b6248c5f48b03130d1ea63bf8995061e1e8c3c2898b0e7e0aac00886311606261c56d88d71192231c3d4833706be0d743ae802b0d0a2eea3d4c30f179e248c00886311606261c5d687c912750aae1558bca8d231cfc5fd86e100661ed446187a917f21a4c348802285571b2c00882ab050e0f4c368898f0e0718c4314862703de079438189770c7e263441b83eb0c0d1c0e216842917cd182e202860a855730241b0899500221c0c1ad89230e5e0cdc365873f0eba231446a88d30d9e264436b86d9175a24ec1af835d00560f44318878513162fd401987b311822244155863f131a191e357867d0952180a155c6d1002218c40ea89770c8e0aac2f58c0b97d2261a604c6cb0da2263c3c28151802218c418783dd0c52189c0f781c118121cf441b843308620542604c42d007604941974c0782620cba602c6a90d5600aa514c2130659277639f86d70db228a45fa89dd17f12dde5bb803294531cfc5fa8bfb1451300e240867c980308e410f4b0d882e2c325ffc4a90c112ff6224844b07c20ff25fdc57106ae1d7a5fcc75d0eb60d5c1aa856f00452fde12c825705812fd61cd8bf38b321dca514c9dd14512fc602b835705512fbe07b82a897cf2f9c01d4bed82ee0cb25f3c0dd065d1ebe011886d0f5d2f7e2ce851681bb03740054b9f8e822056344875c9013159c4c44151807605442a247a38e5a) (ReplayFast.packedGroup 6 0x1cf2434c74b052e0bb450d8395068a22243ae856f0ace264c344869d182a1ebc36b87f70ede236446b87c9103221644348ccc96b71b9420a8b5b14f5333e318873c909b326c3fa884d199e03c40a44ccf8b9213bc517854f07d211f2078c01f052e03c407482ad199b0c840bf820c999705242e54cc5998a2422664c0bf0182040c0af4cc5998a2652663c65514d133163a582970efe1dec4c98965070e0ce4174827f077e20ac41488270f92206451d82a916e2318c18f87730ee21334075817f023a163c36c86cf18be276a45bc543116d2c46045853d1621330e1c38c2586723092640c3870ee50d0614b8341190133063538602997f182465ec86d0d0132ee4368604884315a42104cb9870e32de19c82aa996b14bc2788afd01ea172a659c4ed0d161c2a210c0c90aa1000602c8001007e108428f4c5797ae315a0a4c14919631eb43ed4caf8b96127c2e34cad839618ba655c1c505a5018e07e804900c5112e40c88288847003c224842308950d0e14b8342995319345344bef8d5a1daa1a1c34317dd329e0a48bd70b95329625289f499471fd41064ca18d5a182264fc2010cfd32761a3875d044e0c7213ac6d904e9326e1cb839513b5326627384130891307e14d8c1e992f0e1c64ac33f1927051c1e04c918b1e31b42e289db13ea125c2a74c8f8ace163c4448a910ee530c6618898e991b046402180d0991704842c989da90d3046c4244801852e0d14444875d094a20042b980ef01ee0c7c15487c9103515ce2b9879310d13226016820c990f0ab4020805898ab19944c94a1b93ca276450d46e38b2e166414b83450dc6232c46287c9102e28ec154831f063a1dc402a8c548dc7165c2cc8297068a22243ae856f100227d43d789db11361b8c3b888d911ae1f2440c8849063d1b8e14b83450dc6094c36c831d0d46206c3e488bc90030a5c4004c85919e21dc2e344eb8ade13aa641c03f0a3132060c082ac8d23139c2e545e9868a1f245b8817f117a0a5c1548c63072a0e5c44489e50eba15bc42487930f561e9c3e287f316ee01640008a2f18fe0c843ec88df0ede29ec34885e898ff19bc1064c7d8a12261a424c29718c60aa43c980410fae0342400cc63044e21244004c7b8b462a1c53d4c6d8b2e31b263cc9310da224b263bc92f0d9e24c263ac9b70d9e26d2639cc1708662892638c17904392fde1d2803a8f731ee443e85f084af093412b81dc80ff0b0c5fb87c700fd31be1fb860898db29742e24c6b8da225ba634c9bf0d9e26f2633c9710d9e25ca632c31105fa2392631c34103022dc2630c07511c1317e3e987f5041a0c8402080d098bb003c2254c5b8c92181262cc69709de1c2a62bc1490b9117ce0c185f29843237c3cf88d7103223643e48297070e0ce46104c5584a6294a629c6eb0c4d31463ec88de989f25b4325896e989b13c429a85c488470f842114c4b89e21b3c3854c498aca13ae27585c4988f181c3018243033d311613f83be9887022c16a4c4184fe21e261fc1af15a130f64e484f11301308e325865b184613c44e24c3b90ee171261cc3f702fa181a61bc1cd001205d45124c35931614bc4bb4c3394721dba618c6d1132530be325898e985b29ac1558c2b8f3e237a614c41716a9309e32d8604984b09fc17483be9847192c32f897e98430aa418f82ab078203a4020811101a201643e187d4983f0e4c1614c1d8bc61b6c42e8c1b91ae1dba60cc4df086d305e325862684eb09d43884c15872e0e544fb4c13819a27b2433c27f10cd304640f8893040a19ca607c113008603a406747c78f8e1eda606cac91817217446b4003898e1084001884098132fec58448b3867222ca5fdc74b0e9225525fcc74b1611265e4cb89a50b3a26624cbc58f0b2a265a5fac29b0581134e26984dd08dd2fc61c0833f077d2fa6482864112e52f9e10d8a7697af13bc27489f6979f01d428e4bcd928e1a3c4a14bc184ce09ac0bd4bb5838e18ba5d6c21b180a19fa5d2cc050cf92e2e3a2874112b92e2647d88f7171e23aa5b1c1470b912b462f18ad096132d8c5844b75870e0e4c49b4b638ee62b245d24b2b8d9a19c2584c94d151624d2566c5dd0bdd232646489c90d1e26fa564c3930ee52af6278800f08912a7627086ff0b6b00d42dc45b38b6a00dc2d94a71826a025252cc1350135285650a89b491ab235448082e511c1235617782e311c9232634486951379231e3a1874512a9230e34a892a91830d143a28695117a27643ae48bf8cfa21ec364486d82ee21b245ec18310b122ee319891291730ae415b8241034122de32a873c91670a5c1748183054d22c61c082e3077d227e32f873c90f719f411c868290f3051c17783c690db08d40cf486785360e0417181af0582218e52b83be900f18dc40348618c6629c2412c741118d0f5e12d83d6804720940114003904a000a019c86d00651eb644f87ac8f27227c3c945e9917a17a23c8c8bd0f211f1e45e87c68f8722f43e1484d918621323fac8c30fe91f7e46187de8f83230c3e047f391821fca3f1c8c10fc5011645f804490bb232445948339192218a40cc8c910311ee646a87b8903f235443041239066048a3ecc833103d1f3e41987ce8f7f21e443347bb90f22172399c8bb0e651cae45c872a8f7322c439547b1916e1caa2f4c87b0bd1048e3ec8122808b1efc02240338f76))) (q (q (ReplayFast.packedGroup 6 0x1d2c5a04cc58e7e2d2a65dc1fb03fe09741484cb18e7e1b445df4c878e6a176263fc27f116131be20b8b0e98031d2457d4bb38caa10da5afc64b0c0d2cde57e8873150a145a52ec5e316a928c6095815e8ec71a841a887628f9f1ac4357802a877706bc03a84170c7a003c5cc885b10be29343e78b5d03c2029c1dd82c6945b0fcc268843c93bf106c20e89de94570dc41b9802a917b0dfc19748238482208a428c3eb0879208e07f837c8ff70cbc11b83348b7f18cc2ed8881035e21f45168bb2849f0cfc433420b849e05b410544f3865e0ccc1328c0089db066c30244c58e5a0d3c17481830881130e1c6829516be20ea017c6410d2a09fc46b88db148e2d140178712894719042ee86cf0bde12765d5887f1149126639885dd190e2cda017c6950e5a1d741a88353067e1d6c24c849f005e12fc26084c5098615cc3d38bab0fa2229c4528a851066154c06780430a3d12663ae875b06a60d4424f8c7e88832d943e485f10e520a9a1fcc8d3163e2eaa140c2f7146a0b4c02383ab0129092e24c83fa845f321c2f741858336057635886af056a0ae4083802a82431cfc34a872d0bb618cc36881850ee21dbc090824b02ba18544118a31110e2bc4251887f148e229c515875d0e1603e411787a714ba2dda0aec6d10e7e06143b8824b0ede18cc2ed86950e5a057445388a516ca291c51585ef0eb61d7425180f9045e1102115c2f705a5057639f86d1030a1dbc265815d0ee2092c09086330bb61a54396870b16ee1e544288841045617bc44188cd0eb6127c2df84f28457132c1f0849d083e165427941858da218cc2ed873f0d2a1cb446c88d711b62d945788a47168a28ac2f78899117a1d6c3ae870d045e059c251824901f227d43d787fb0fc20a0441d818482bb1b4431985db0e7e1a54396822b0ede236446d8b65168a05742f7422b84561b4431985db0e7e1a5439688a7114a228c5b28a47147628ac2f7875b0eba1dc411783f901f2092c220c9f518dd08ae36886330bb61cfc34a872d0e161c3427684410bde21f44418a3b119a1dc43ad875d049631bc07c822b13e9092e36886330d2a09541258899110a1c32653c12d012531be265812113b5318e161825505892cf602a8299055127ce2f189f282b30564061459f8b3e29ea596c6eb0c5103c60788908902f1674485422582d2089410643418dae104c59e40f1868221a46378993194603c41748c9a900303bc2b947d982fa2cb2078c3450e960a5c2de8ca70fb2232c46287c9102e28ec42c8c63063a0c7c1ca877102fe047407847d98e961f644004ca78e96167c2668a911001328e1c38c9a98df264c6378c9b8f0a25923ecc5a10b3e0d143a582971112286c2a5856b0ada0c7c4fa87d913b6237c1ca4c91918a207c2a7434192121d2c14b886919221e143be89cd12ea0e1c19c82e90681324e3208b36992332244c9896518df0ba46374c898f0a21a259bc183166d31963b78ae90da2270a1a0c34118c90c6618c8770990f220c3d843958e960e5436c877094931af45244c7f89e6008c4294c6f8e960e1c6328c2b0ee50d064158829104e1f2440c8a3b18c62dc418f83410639319619c8c4498bf14bc4504c578ca21cf2610c2ef192d108e29a8422976f286c58387a70ade1a6c3ad4b078ae20d243af43fd87fa0f6c3d54a1b868e27be34e875c917b226434a8b07145521a60008922909b0bbc0a383c4909306bc5fa47f58d321c320d4c5e70352185a3edc6ad0c9a32ec33f47c1870e324a3d6c41708891c1e0be8c6e829732c40a5470582e631fa371c7c905510006000898a8bd3150c44f4341899a1dc40bf811d04a603c64ed86cf1945000600089088043291c4064001998a000407887830e96323c4b282e9184229ac01040f181e20d042ca874b191e00821a0c3450e960a5c3b988d911ae1f245238819111227943ae831f063a32742b788090d0a08043d589930f861a2434a8991131a27bc3408487024e05f464341278c0a182432f840681e31d2c64780f1024e1dca0ecc9d91111049e176874b052e286c64786e281e30bb414b8a1b068a236446b87c9148e206442c8c6311121d7418f831d132605fc2b786890f5e21243fb8c8880030e1c4b287830002163c2ca802198fa262200fc9d9055100061c9834510d231940ec80010ace231451d88cb119e21dc40f88170e961dbc3e48387072a0e5c14b899315d21b5c426400183b2233c43b874b118a28ec3b788cb150a1f24010801f068203c41c38395072e264c4c486d70da2326c3ca81490f8221042e4850909e200044c340f1872a0e5c40489930dae1b4464d87950f8221042848059130e00042978c828043076446788770e96231451d876f068a232c3e4881716ca17a43a5876f070e0e541cb899311da262457486d719361eb43fa81270fb614244c38c5715fa008407889770b92150c3838705113e26340c18bb68bd315c42b78c150dae264a0ecc387072a0e5c1a2874b111227943ae856f0ace264c34e869517ae30543c9898d0dae1f6c3b788d911b6237457885e9168a21dc653852d199e1cf444f87110c9625dc0ec898f082a186a434c39507260e5c1a2874b052e0bb450d88691196231446787c9102e207c51d8877117a21641548c630ede05fc49d8993131a0bf457486d70da2326c60a898f18be15ac3258c910a5a) (ReplayFast.packedGroup 6 0x2d4e20b853318de2d4c28e4dff89ae0fc42474dfd8cae18a251bc659146d37ee04782d89bf3063c5e04df7800e02526e9c12d1ba537d632486289be7193431447e381b60cca3eec7e30fb937c61a8827d077d37be13881fc85930e4c14d82c88107020c0054ded968a1c326f5c73f16322da26f4c2010ce5379e5a08a911ad137960e586289bc71d0458c8b6a9bc335a46efca911901377636d8d768dd328ec40f87730ede153c12c84c90dd1376e17e82d29bb3247414d891a959f0b745674dd785ba0ba44804dd5804a1622461c8c31261374e02680e29ba31a544c94dcf8c6a18cc4c14dcd9012262a22bc45308ae12ea6e5c27103ed372626784a70a05371e09d86c2837f06fc1694dc582be05840818017017d370e17f833502f2073a6e0c46d08de12bc2054dbf8266288a6dec01703f936ee135803a9acf20243ad45bf8d2a16fa3cbc63b0f2d2ede3a28bb6877714cc1dd44a38d0e128a649c2e51acd31ce3258c7296db0b845b646fb8e62324a37cc0fd0055161637c80390df516062c080270b090eee17183ba81e30a8c0784c9d8e8a3272647c745191d30763a38c1c9a731b3469c44418e621102261c2dd098531ce6548c7297f30c5c5fc4ba78e962e9a6a7c5dd1a9d32063a58c8093df1cbc4f7418185d20602583c745160d1d8e396876294371d1450d44218ea2108264cc52f1931000e1f2800295bb178c56e4d938e8a364a5b5c72d16d531be31c8c6e97531b6c5ac459f8e92167a564c74b159122ce39888b28e0b1d2c5d4424b87c6092a113c2270e0931c61318c709ae7135c6b94d1f82ee347a653c04d194d2a9e553803a9a2b013468a4db9860217a26dbc39317e936d600281951719077e3e587ed014e343c0ef4db38e5e0d3c585c2dd161536c60e6862a9b5f0e340d78d309b5b0fbc2034dab8a5e36a62ca8417088a34f44214ce78e5e339a6d3c58f0ace17120f1c00f05de078a6d2c59515d1368e04582f505ad36865c68d63000a3402625c6451895367e39f8a8c9b3b07bc1694d9b867e31fa6ccc38d0f322a2a6cbc59714f5365618482b89b271cbc1a2875c9b230e346984d8f8c961cf26c6c1770341362e1b3876a9b13086c33f4d8783760b4a6c2c66908e1360e00281751719360614a82c48f1f15c43c74d7f95e61dda2f6c643001e0bbc0a3827f09e2172c43988750fda2d845a281e318ba17b456a47a5845a08c41e346918b2e1a42009c7a5002535f62ed86169af706940bd45f18e5a1a3c2ee88250be20cdc0be82b49af305d40d04d7785c60e342ed8637035e185c4478a0f16ba236c66687270ee1068e36781a3175535d62b38aa515222da2552c58f154935ce1f884389ae32a1446c8a8c979f16542988a0b10262f3a6b7c3010e7934a613b8d289adb0ecc0bc83348b4b01cc2d2851885f30be45d74d6b8c8a2a0e00782ef150535a63a2833f0eb9359e1c68a0a9acb087434149d18c9e274269cc6390bc634e26b1c2b9008e2e326b0c0e106652cce0a38b329abf22945238b309abb2bcc3b84d5b90ba20345054d599816342a6abc1ef0399104e42a84129aab0e7c6aa80fd13cd355617882b69aa70cfc49a4d5186ce0cb26a7c6870ce1353649a8c3f12b9352e46f879f077d340616b8d0105a93526003806488970e0414d88b108960c726a0c21b0d01041e15c82b5020e35026a3c2b51a8b0d8c1b2802a9a870ae415a86050c0e041c25b8d41848a00aa69fc657147934f642a85169a770c2c18680189a7314cc6144d378972042c01548c18e5a230269ac0fb01c91a2e390871f0d1611d433841c1838218a2079c4eb0b8a171c27380f313ed30463a68c10849b1dc42668115049a276a699c6290c4e10a40e4800a913b008c44e86a294e3013c5384d31852a0b741604d2f85a60b5c0998094945b11c4516846c80cf012c0334d2d90920b0416181af00ea23da424c99d1092254a695c2b900962e32694c27d13ed349e0858101066134963a4859d0edd348e254848e9a4308f41484d1f846a087268ec10101c9346e15b82bb0616068268cc5a507221dda68bc5950b89146e28d84cb0a31095e0d682570c2d029603a80a483b3076442c4cd18dee334268ac12d0129344e09680e4870b1674574412381960e140914ced839e09ac6764d1184e20efa687c06d152d34362ce85189a171d242ce87729a13163428c411789c219f208ac115022e1dca683c25f0521341617d808b14dd340e01a80949a0309a40e74cff8e5e09fc1a78bbe99fb0efc3ae8cfb948e20a267cc7450eb9095612a8cf882df05bc0b382a699f309241df4cf79026146a4f6c03f13d933d61b382ba99e709fc678c4f10e2106061a58181054d08a61a582a704520efa677c219066933b6131867e99d708643414ce984da0eca673c34f071a0a5416e88d911be33963e48af50f3e0a9c16081d719c70d3c1df45a3843e0cca1c5c29505ba0e2c03e82c28827168c209851699c304ec05d4ac185ba0e045604cdf8d9e2d6266ec6570e792ee63678bb899b707343174cd987360b0c08f877293df0d544f74bf3873601c416148218b1e1d243b9855106fe031419741598a8205621acc79310420d6224cc64109311e5e36685e30f2d0e5e3a5839717e5335e1e280f3077d335636587768683168c1a04cd38b1a2bf2668c2190cfd33361c682c09683)) (q (ReplayFast.packedGroup 6 0x14245da85b90cca1e141d6877d1d2e3a9c5bc837f074a1dcc46c88d716ca291c2fa8959137a27044b689bf067e205275ec5f510fa319651d8c649d2f3a5c4ca4ebb8012102420385ff09523ade75b8eb9826e04bc2b04eb78076298c132817a9d6b25644ad812112bd3ace07e80e29d6328ec5d44a7d852e29f2754cc6f110a2e3a490c92d124a24bc63789208443002475485ff044211fc0934eab9226256c4b78c251259388e05f80c1020601a239dc5e30c2d16be4c885e3131d0ed6711890e84433aa42ff873b007200dc0048005076a0ec47558127004e00a407185610b1616bc2d384e10cfa08840bd81a70efe197c32d86311d221cfc757c991169e263a756c36d05e20ad2755c5ff007200240a8864d0392101c0bd802904413aa639d8039006e0024002837f07ee18c420583790812009c07183b10cca19542b0858b09c219f45bc877f132a1cfc4648e970ee623645b285ef13193a9e39f874713951cee39d80090cca196c2044e4986163922748c9851d222732752c30b05693a860d78e0e9d3b268c2ca89b89d333a644cd4e8f936616544ce4a31934216544db473b801200141bf86311d3a197c2ff864b0cc2101c747801d004e12a42c585af0b4e350439d877f1b161dac518806906461cd439b80c302f63a540d38a5d14b21b443bb88d915e22b4430d8981185f105c4cf4a5992de26cc4ce8913138623dc6d2897b9856392a39dc58b0cbe198400e864b000a18c44bd8a590a5a1cec52e8c2f130a3a464d189cb1372271c69cce0518dd297652e89a0985f1cfc32f8661003a192c25e800506fe18c44c38c2f02f60c8c15a80690ee6236446d88dd150a2bc45a288770a32145c03682d701723a4409d807d00f634e420b841b141a2b444c04d398c9626cc61185ca94bb27144e48e9f0db62972617c73f0cbe0dfc31881a70ee623645428517185e105c5a78980971327145a789c892f725ec4c289cd1346272c4e38d3911f925ee74a837f0e7e261c3b988d911b6237c5428b450f3e146428b8e9f12f60e7c748807511e62e2447c497b931e105c4bd8963120e392c4754e9f938a105c4c14e9d80120dfc1fb863108160de42048029095e350422886550cd23a6c2c585a71d3a26546c5876b034a0c8c0bd81a71d3e3a844de89bb1d471d1c5a74ea19afe263a74fc9c5139226fc36d8e0e9d3b2de42c587531d3d2de65bc89bd0bc626ea52cc039006e3a741d98a590ffa0c4403480be9d3f1cfc74b88c906fe3a743b988d916ca2bc42f789bd1376244461f89429d3b0e7c3c34e9b9a8216142714e8f8a1217fc00484071d1e12a46a085610b0a0ca4310817a9d3316544d84e978e5a263274ac98711da14c44c54e938ac20c943b54e91927225244a38945171e2502747c5ff0012101c25484af0ac2138c194843b0c4605ea746c9e112c93a2e1b5802a9d1312bc2034c058cfe1aa460287e39a8a1f8a743c133025a0cd2742c26907653a0e0618bc900393a060cd83030579047e09e85c7023e029a36fc1ad0dbe185a73fc02b06da1f7273ec64f1cf7063c5124c138c9e18a2064c0c9182539e61bc846a9cef1bec343849c846f04c419a8c07046e087a73ac34d078d39ce21a8e7187520eac01d4e6f9b7618aa5fec00f17f939b61cf832e9cd7138409b8a1697ef0e9c5fb4e698dee1bd401d4e678de600ea6f4cde9065939961798bae9bdb09fc5df461185e61842040c6891bd900fe01f80809cc70cfc64a8829148e0aba11dc1fd03f608ec1484e5f804e040c72f4e61820a042c72fc5010bb139765c680651cb700940d04e5989a210da72bc1950571395600e80c08b93299c2e44ca584ba0a3a3eec061056d18460e182d686db0dbc1b6802a83af0d3c12a83bf0e5e0a9c11481d7036e1f740c340f78e7e0e3430885e501ed03d61a7873f1056232c46c8ce3078220ec5a5822d049a03d46524e538d0621ec6384e518a22002a727c3bf14c20a9a514c30105fe00624f6c36914510b061798106837734bc0dd800a81ef0d3c39782dd052a1dc446c88d711be1f2457a8a470f3e0b041618b4b13c208a4154816f01ee12944f64e4d831e181a5a7c6db169e2b42725c27f109939260c682b49c8f1f046158aa4949722cc39885db149530663148c190c55085e10b803a9c8b18bc314864d086d390e1998e41825e039271fc35f06ba00aa71ec64d154d11d623a89f69c77288433f89ff048a12b43644e398bba20943478a189c6f0e7c1694e358e5a1cbc4954e338dda1bbc01d42af8a8e231c157435984620d62718c333065a34760978d1c9c5f0cb4197821301b600aa2c6c58d114138b601380649c5703fc0724b3d85d62cf2714c2430575015639780550551389e0cd84ed0c0e12dc0834e25871a25ca711c941035e26ca593c7210e3e1b4431c8b269c431cbc0784e1f8a1a024a70ec24504860af270dccfb1ad1119e32a846b08ce150c00c4e1993d219fa70bc36b06d20c940158a01090e15826dfc2d70c5636fc3144e15977a1c2a603c137180d139e1c6839312ea1ff44b04449882a139c2244e138c56189c708c26b0399383e3bb8af31af935fe3688d7f113138361c687769c17281470447278e4e165459d4e098e7e1d244d7421d8d0219f4133821c9c0f099410e4e05911a1eec701c52f0b2a2282700c595167d18660d7863d0c31) (ReplayFast.packedGroup 6 0x31967608e97066e31941948ee71e421d7446588c516ca2bc451d8bcd108a3532632c3071e921a0428485111a3e3e145c64c2f860e0de474b8a5104563d640d38d791d5a3da415a858b153a0cdc33e874f132a2e244648c6511890a4e5ba895084df256c20486550cd21994230840d04421e145568379081600a40138eb105263ddc0d0817702ea00143408f4b1e7e16142d3826f0075256e7be865f0cc2192c32d85ff04420fdc318812715663b6c01380290efe30bc3b5877d066e0dd42848c351f0231fc4a7895712b63534702895298ff3c845d388d911be1e7c22289c5122625bc63f8944888b2d845788ed9088a2b745688f871d3e26827c3caf116c21eb47b981af082e242a7c0cec314a208ac6e981a71f0215827c1cb231661222e1c6888a9eff23fc57f891a979f0b9c5e74f7d8cbe192c32d85ff0442049c5598c2f004e197c55985ff1efe3df432f8edb0cc2007432585ff0c620c1c7bb82b90a1214440328f830e6a3e1618383d516de3d640604f838e9e08ac44881a71d5a3e062c58eae9eff009c7588f771efb3b8c32d8f7b8cc23b827bccf3106420c045384f778a223dc27bac64b0caa10227b9c9811d8e241a61acc35130d3dc615d82b5061a01926efcddf149d3dbe5278a9116813db63688b40970706bc5c14f579de63d5c48e4f6b810e00ea5c3c75f0eb62e1c344895f149e25ca795c74b190215cc3b74ee79dce2bcc7954f279366255c793896a9ed3310c6d04f5d8ee63c9436d8f5c9ecf1a243864f658a220c827b1c75512ad3d864af80f112613d7e4ae80f1125d0136026800a9ebb256c1c3896e9eb304d47ac4f5b871a25327acc12d0ac13ba67a3876e822f122c08b4c6b8b2a254a2b9cc6b12e50bce17982b486870d0c2b94c2f9db6101c774867d0d023d24013800501c600dc37f44459386260461e8c2f08893d564cf8aed11f10c8601d8f55001508b6388822d0e150946476890918822592106c321063e09441064f57869e25323d6c939128224f427887ac9093254c49e8967070221223d6c9390f5a25127aac1c505b13d4e4c789871316317c4bb4f519782281232ec65d12213d3e01d8bb500153d3603d89de9e9716a479f40e381c6085c27085609e9319f413386809e8f3d1c36889491592257a7a3c95b159225127a2c18b02f53d0e01a86fe9e831a546c94f3f8ac2176409280e29e7b250c09089489e7704844b94f39929a0e3449a4c5198a20c7279bc04700153cd610b867e842308443404dd996fa3762799c99f136a3c945354f3185a6002c0e2803a9e5f0e4c49d477995e61de2796c9610726252a795c961138e272c4a586db10892f364a18947179a2b32794c959070e25b2793c6db16813c964ae838712e13c8e0c18932961b3c843b88af316193c8679086d10d9e270a586c77111b62d1438889c51306268458689c89e43271436d89c89e3f0c1c15b4f1d8b4e138a78dc68912e5168e1d485a29e33084c3404f17934624cc4a58b6d11f93c5675b82131e2719fc340848b0dfd3c46099803a9e1f251c34489489e1b1b3467f4f0b8a1e049a784ca571c953c1e62688ec9e0b15ec01542218a1e0882781c9771326261c4c78417164d3c0651d8efb9df62642444c8891dff24c4598892e9dfb0aec15a82f500c93bee5d4898e9df3042408582ba9def254c03a88e6924324844984ef1939626144d189c718de2732110cef10bfe088425a81269deb05ec0054ef3868a0cfc48f4ef18442143c5564eef9a8a0aea776c949122e25cc67389309dd7199432a86fe9dd33b6c20380290439075e5798ba882df05bc0eb4ee79396252c4e38c3f12313b964c8881513253b8e4ca872f12453b8649180f112a135364ad8d4d12053b7e28384e29dbb258407889329db712a41f684069d67256c368895e9d5b3ab417884a905723acc2b04849927a21244854ed9936e26cc4da89411d8e243a43ec991130e24ec4bb898f11da21f44c94ed792ce258c4b78c6f12e53b5614b8339063d3b4e1f6800a9d9f21a471ace351d9d3b4617888b89d9f27043988932874b0e946404ecd87d610da765c9cb0db6271a764c309056d336e32b8cda9d8f06bc4f9422184422812761c74b0e8e2572759c0491d651d3e5c589610e9e272a747c9951462048474748c991921d7222ec86912a1103622e84af08193ac6013802906f5114622883eb08112d4e4b6834f125521f603a8b528cbb09fc4b645f58e6217d21d2cc2b18410ca6464887d138108861108009074a0ca42ff8e930076037c09b85610f46121c10d84070cfe193432e86fe9d2709a46bdc21502f50ca61d2822100120dfc1fb863108160de420480291a82114419481370076298c10a83a90caa19a43328e931b1635ea749c58b1d2e3a9c5bc8ec50ee623645b285ef119221f64e5868713990ca66a0837f0c623a4c2b08e9701be0ca401d8a6304da0e841d4817b176a05f4334866516f23b142fa8ec310fa272c75889c69d8b24444dd89bd12862ea45798c3e9d8717d443e8a3b1d8a3b0c4894ec582422ea44e44ec3938a270c251896e9d77264449d8965131a264c4c789090d9e35da1d2c2211d76197c1d24ec18e7e1d2c4b04ebf8ee61dc451886d11d1d3ade13682650cfd0e961108ebb08a200241fb840b06f23ae40138eb702fa0014318803b01c609b42b0867d0b16)))) (q (q (q (ReplayFast.packedGroup 6 0x6b43738d7c9f3b15dc25d4f9b890e12ea6c6c2351b1921fe2ca890e8be321fc52385f082b7049407d815a81032d0413f808111b53e661608eb105e53e5e7cb819d14022fba7cbc2410d5a06545158487043930f64e489b5187a1c2a506c29b1daa2b3c08c804314193e5601b85a916f53e4e1b088da9f2301bc4ef4ded867e37b27c7c085001505762fe815c9f1b1b444a24f138bca18520e2cced1f1607147894f8b82f233b24fbc345052e0c720a0c14113ed17ee2fd80c29f1338fc7364f878ac219ec1994f858ee61dbc71286d11d6927ae4f58b4a942306bc61f8295142233327c0cd8b033a28027becd41043605ec245867f04d61bfa73fca930ee10c161828e7e9a4f349c2c44f058aee3c123fcc48b0dda19f2142cb770ff20a12244c489007537560148dd49ef30cbc1998265043d17fe120837c8187030c25a85ff0a1e102a7b0c98b0b2a261a05aca2b01691cee485899d133e24f40d7873a9ebb155c3fd4f0b931613c44bb45ff8bfe030c25a8f0a9e472cc44c84f1b9a8a3dc277fc75f0eb63bfc791834f1e353cfe48481af12753c8e4978cc512e13c1e2ed8a7e9deb16544cf4ee785ee0ada76cc98b1e0e25da5c4c917138a25240d78b88968f264c4848991131a259473b892290eb2d1c43a491d923a3b5e5b989229da71cdc1ee4e9b929e241c4bf89391706258a748c4c51195030e28780c29b530c046a64bcd931609444c94b4989c21bf258cc6cd13212b3676b89708be717cc566892e8be72b342f98914958f24ec56388ec94333d743b74981871a246a446c923030624223e6c7730f3a2ba4712479d92e22a2c4a346fb96921dba232c3270d011186790876e88a3251c1c68970888b037c19a43d595d21b3c3e6426f89ba138431742219af6071c01d40e3841e05ea061c0e30a2211141bc8a9d088a102c13784090cd219942328461004e0de47ba85110a1208841ea877f0e6e1df40618f5908a1030e034815f01860254228c2d51d75103614a89490df624021eac63107ee111420486650f3a265475385111eea002c194826f1c6a102c0148669034a009c034846508c211441bc840d01c6088439b878707aa037c1978561066e162c3ae8f2116310f562848b790a223b9c19b83d50eba030c465809516ca28bc16a8bcd0f5b0a54491479d8a2211147ba84090cca002c205802904de19a40d2802708a20de420680e30442222c7698ee6888b1444071865f1db62a742ff8127095e009c2848f750cbe10ec76d86610cb61444071826f04420fdc3188a190efe1cd439b877d186a394422289811386267c4da8c3d1b51111661a8069003a1e7406f8f590ac2388c16a858b14ba2964574844511b11e7661a815f1d06025416a8f210e8e296422288d917521dbc712858b1d3635ec0d389f3111a1e7456887ac94b3271475a8a58943317fc09384af0052009c2848f750cbe10ec76d86610cb6038c137822107ee18c450c8e50969f0a543cb4a198b0a3a9c2848ee31db230d474889871e42263c74785af169e037c1978561066a0cdc2c5820114322972747c981139238044da4b4f9dce0cdc2848c351d22263c7908ea70b5e2d3c2c5855d14ba0cd41008a18969f3a6c7478d7b088a069c4658b4f102a28c2773c32f03de157474d8d7a9db3222c78e8d7b03de3b4e3c2837c94331d043448a1910293b1679189189d7b0a5424c4e259c4a252275ac96f071a2512757c7b30ce53ab61a788149d1f158474d80df1bb9220e10d83348bdf250c4b6838d1d8909be1378aad0cbe2aca05ac2bb016a0ad2273c03b037235ea137c0e3044209bc2888d8b07ee18c4273840b0812009c33286690caa002c6a08ead066e0d6c5bc83291d2e26342f7888310fe23344528e8f1232271c4e689cb12ea1b345d54ead865a05dc7b84e8f904a26426eec03b038a35ea627c55d06692c8e4c7890912ca26446ee893a9117037c2d4856089cf038c110826f0a22362c2f585ff0cb6192c330865f024e1ff401384af1ee21e1c2888d8b153a142421d85851e3a1ff428884e71e06222c49d8ad1871a2592445ca5105ee3d6479844e78a1210ec2c28f1d066e1ff4288888b0b523de427381a71af62812445c7fd066e142421d85851e3a14442b080df064e1cdc79884e7034e3bd2273c6311e423a9c4458b2315a22d6471284e7071a205462788cb15e227ca568c8d911ae2bc45238ef115a220544e24b23928a25244a589f316462052445c9711302270c48a899f128e105c171888a9ba71b3c4a44d7b9af600ea54ecd410015256e33e8f490dfd09be25483791a8a17fc196832f1dde038437c820f1da5038e4ad826f155a1dac3bf80e3172a102a071c26f12b62ab43b58373145612a41b8877f0efa1dec39b82210c6210243348655153a195433480e31d752a76528822b1ba6069c6bc85611ed2162c54e8e531d863aba48ec8691ebe3d844ac8903123a25343678e769a9b3d6404a45b5807216d25e7c29b179d31fe4e389c1139a24644ba894b18cb1b446bb4c2f83960b4a071cf490cfa087434085111dd600dc071426f84de256c20486690cca3a5c770426f92b6102432a86690cca1194230840b155a0884318826f07ee00a41bc8787185e0c1c7608c65056a05f40d081770a121a044ca8eb516f20ca474b8c7f1d1e08bc75e829b129131fe4a183931d89) (ReplayFast.packedGroup 6 0x13d401882829ec71e0c7b14d2f8a22143c6978f8b1719012602480fd00c93fd6189873c9fab0c2c17b830d1ef53ca679489509ec73d8c4a84f7b932a2dd448488ed12ca3f5c52b8c209ec73a5c7944f4385ca3252794c995130e25942ca8dde97332654484898711da2e644b24aa995522632750c99512a21e8449d4c6b92561a1c4974157925623fc5d5891e815b055c3be8157015a14244cf4c23811e34024cfc77f0cb6198432f8631133e264c4c78c350da22c344a98903129e255c4a684170b2a13c413f8d3d11461c42586cc3510d225dc4c3874b167e105c2ca8b27070e25aa4cfc65f186a1dfc32d86610bf618c472b8ea11d86264c3a78eb5122626cc4b78c2304fe2c323a7cf211d86267c2f1874f11b21f345d38c6a9d431ab47fd4e578bf60bdc288850f001606546da8e570c1201845244e0586721e62056c1570efa14240564c55985632e2056c98d015a19a462a898f0c622dce368895992ee261c4c58e051fa902b662a80ad12f61c044ac892b16e603c24bdc97b0e023b8262acc550cce264a62acc5502ae1dec3354d4f92b224ac5b9800092f71cc449140ad815a263a47ccf350efe1df44c686d112f6254c4a788f912ad25ee3688d4f174d02b67a180ad0a1226340ab86690c6225443be877f0da225ec5a08d4f91b22bc47ea4c659f363e8a4bdc6d112c6259c4b588f99c0a3c1a056c1570ef602b44c9877f0efa1424632446984860ad2056cea102ae1df42848f430ef63c843bf8ec30c6225ec47c89650ef619ac2a182f716f218c45a088d911ae236c57887b3168a185430b840f034e28d44c889090c6209fc57587110d0a13940618469015a0adc3b48a2b097611cc6a748f991f225ee4a989591206255c4ae894d0b2a09fc34383d491f325944848ec311f23ca44d888f512f62d0247cc38711f226d434381a291f30e1c5a088db11be2d143cf8aeb1c961a1c47c4f4382ae3cd63bd89929d43055c3bd85090efe1cdc3be89931e6a31967508959120624d4632894c9d433a844d8890f128231944b54ea18c623a844848f431d32250c3a5829b035e0b8c57d4f43927606bc5c18811141e2262750c96d12ce24dc482857316ea16547504f358efe1dec288850f1ff2002c35989e90ece041c15b817500c234ba0abc157131d3aa613f8e4e9bdb06345c64bd197a237b2431c8631a61055e79a81571fea3b8c7bd4a0d8702283274dc26903a53a3e36889cc994700dc7a1481589721b223a7caf11d361cea127c24f12a10c664c8897713163aa44c341578a1226540ab8ff50cbe3cd431889770e9e3a3c4c98f2117a20c647818ca312a10c664c389511322178c6378887141e291c3d988db102a0c643394e8f8e9e30d44c9899f12ee1a24790898b0eaa261a741ca3514a2069c1bf81d713e5267e747899e82af14244ca8f351fea3d8c32f8ffd0bf63fec3e789930d623c14342873f20022544368865f02aa19843188de71d062e6c2728c8702ae37b2741c937140a0c1c6da4155861a150403081551d053d8e7fa8f351ffa197c7b190019e5e3c0a7b1c65f0e7e264c3688c350bf618c47fd868512ee40047b18952a0031a143688de71ffa0574183896716ea2a244b54fff832a2812701ca851316380c4c34ffd8bf60bdc0ae8ffb8a22143c7ef86089c2b38543ad4ded8e8a24246f689649ff3071451a822b02663fde75b83b0849f264c484893b049e25927facf351f6b3ef44c64f359e6a263a5ccc5950749217e5cc807505ce3ed442f4f358f023cd23ddc7bb0e553fce29988ec9f1705d40054f358cb63fcc39b871b0e3214244c686198cb6199c4a88ecf0c32144428787f90cfe002c79a8f8b146a021c6974a89882e2a2230cc66512ee262c2ed86671212261c49d841711562bcc30c4ff3931e1e0c32d8fee9fe3232c4054fef9d2e26544b289511322263436d868f1bcd3cbe79789508db71b6c4c84e9b95ea2bc453f8e9a9fdb2bd450542119402155435a82109127224c4514feb92be240c575894c9fd3136c2484fe792e625245c189169fcb270c4b88947170624521baca490ed6182412083749a9f26344c786cd1a9d3f8e1c08a0a9fc328042aa887a99171f3c33b857b01ae15822f3c5e50bce1e344ef8c8b0a2d3f7e0ca800a9657178c5954fdd891622fa7edc129026603027ecc303031a0af27ebc9511e7e2fd449d49f78e8a27da64fc33f0e8a291c40c8d69063a1a1464f4fd5931e261c78389769fa725444c689910d1e35a44b24fd197ce002a67ccef319f13f3e109867e9f9b1d743a289509f97283c5a286d51afa09243864fc991b22bd4649483190622ea26b0c2131ac13f1e1c78bd69e4f14240dd4c6b98d63c9a764c76b1d9201844f44fc5824226da7e1c4e50e2106ee287851103753f0610d817a9edb27344ba8f6d12c1040e0818105056d3efe47388e9149e23f27dec993024226527ddc6a91f5d3ee60d081771f593ede132832e95cf2b9c2b04fb596ba0b1a5ecc74717b138be71f8e2e8d3f15bc34f8b68868f1a841a3880a9f67364c4a84fb18ff200ec3778f349f5f121c6a04fad8fc6121c34047e38fc600aa7d5c5551e313ea66a08bd5090e38fa571c02313ea214c5714fa78dca107430a4ae393b613d45714fa59a8a38ba745c4c10c2927b671789ed1d153e8e515876a9f431a841a8880a9f3f)) (q (ReplayFast.packedGroup 6 0x3b94342811696db04dc09a877f05463b8c4ca8ee116da0bfc16a4ec395222b22560c9511d862b040564f658a86005c33484d30b7204d409586c29e970bac4724ac18b160a8c4b289930e960e1c795900111b2237c701879f12ee2b04612854306022f144844ec3815a3b0c783c77b13293b0e76189509d8f12cc2814ec38e8a0a5c397858b12ca302c64040818d9e0202731c3171cc5068e34381a29ab31d246ac45ed8a6a17b2697c5091a5d308e0028c22846f04dc11b4ead8c6a3c1a6aac63b1d8d31ee1b28d548dd31d243744b378a5e2cda5c9c88b1e95068e3a381a29717150c5c943d385e20f4a431c2dd10c52a262978a88970f2e2c5c3441d883a31ea5cdc74b17353aae3198fca94230ba45084e7d8e823ab271dc21b1c7508de01a82369cbf042472f4c8b8b52322a71cc3a715690d1e39683469a9f1cb47d04d398c6e3e7a69bc50f1ec934d60048e7c8dbf178c36f4d238e8238e202ac29900a91c9e298872696e718347904a7d8e8a29f22c6c52f0b1929c61db9016824b049469a45278a4e29c24bdc3ed1a451fe61228d36836327d43d389db03621e2a36ac6ad0c0906c636a81b10c2d1b9e1c786e70eed1d3e2ca8bd8836b1a9c3fc40ad836a1df4284901d036a1d3c4bd80ad161a264c4c7898d1b9e2dca586c6ad0c064034302497b815a25ec80581b512f61dfc80e8993200e2544567c98f0da240aa4bdc1b50e9e1dfc80e80ad12f61ab43028acf200a264c436867f0d9636e4755497ba03a02b458690051a9e25ec4c94b0d836a2b3e3bf89510e96400247cc6ad1f2e18123a7c5091d8606d43be901d015a1d3c180873d0a8623e481090031b8e066c6808085140523e64c78ec30e9e0c040da80ad0e7a150c3be901d0efe264c81088f912ae254c4ae8d39129d23e680a8b0c8e9f263c7618acf061a23e42f488f9015a06d480e877f0efa2b3c61a8dc70336260c3a74dc78a1e289245ac30d116923e605681b5203a3b0c5678993061a2f8447c4acf92a2263c80e81b50efe1df47908ba711be1e7c46c8b751d862b0657a8dd912ca248c49d90251c062b3c560897700da371a761c509205a401c761460b8ece182c515502d92a240740da877f1e4240ae5d3902991b22bd47b1c98712ca23b47f1893a9d8706d43be877f1d8523e647c86331ec5409e0ce860496673a544c5898712ca23b44c8859516663692755c95116ea2e9c46c88df15ea1e7c755902592ca248c6eb8fd6a0470664302501f8a7a1cf2761cec3203d40864c786db131a373c4ac501fa002254280ec77b03692fae5f58986836b14240da501b95ee307a64bca4f19f6325a1e9c19b05e60f4c0ff4983930618f431c89169307260c31d89069ef7252c5c18918868725444c7898b12ca23b44c886db067e0e1c5a081471062237c177879f12120f0c051c19b014506d61a187850369217e25686028507263c4c388ed12763cbc4bb89091e7e105c42f41b5932a0a0c1a181b51ef63a86183873f1d413fe60dd89869d43263c4c986d1130e262c2ca876f11b2380c4bb8ff91d41400e0ca8d429d4325444c7898b127622ac2ca88d9150a06ec45ace030bd225da0ddce95116906d64ca8987068602b414181b50f0a1e0c0dd8db905fa1cf4296873f131e262c4c98e0112ed06ee4a88343036a1e1417e8ee3037621a20dac3430f0a06d25b6c73f131e248c49d89931e5e23b43688b6d15ee1dc20dac99512a2261c4c78f7b0e7e3b8c2a3898b124624ec4c98f2f068a22ac3688ea111b2235c2b88a471032364c5db87d10fe606d27bdc7830687265480180ad06863dec17b87a11a5d3dee056828320060d0c3c08f7b1c430c2c7134d6f8a7e29521a1c951015a400c1a1901b12461e8471082ff03751e862a08d6e8687406c771900312a225944c785bd0a8e3bcc491893b16ea264c36887a105ba03d46f384a50f921a741a1501b8f02400a80ccedb1979405e7ea82e511c54056288850f1cf6002a801c995131e254480190138e7e30d44c5898712ca25dc1c38a88a0231a9c30186051db606740ca821c8fe31fc4457500f832a2892806cedb20133d2468f8680a00702b480190092017150c113500992a23234803c2f71a5d400e4a88ee3015a21a480190058a863fd2801c73f2003262c4c38965124623b41c38cb9185629aa7fdc30d0bd13fe62f48d2e9f7b04a40b04c95862617a2646cb751276259447682e51316261c4b2893b11da325452b8fe2850726344c782831f79089e186873c836b2bd414d8705145e0c746468227036a0b227f1c29b05ca3f8a141c78105053f5616e82e111d1200664e8801063d23064c68923132623044844fc58d2a26327bdc24f131d3d0e4b28b751e8624ea7b1c63912f920de4c6883713213ca67da898e90a70b6c7ea44f5937226c47e289b28507263c7da850905061e0c4c784f513151ffe51780f489eb265427a82db05ee0c2c1868f7b12a10a0e141898a8dc71b8c07a42838a120a0a27ace970e7e25444c6898712ca248c14b83870bb6302c53540319d2e25444c6898712ca3ca419f85950ae215bc6f086a100610a0e4ca87830e023a5c0568f6312a2261c4c685710ade25942ca833f1bc21a8439e80318046214c3d787ff12ca261c2ca8c8111be1e7c46e887711b22a141c3852d1ea610fc2a18b9911da07540a385cb0786) (ReplayFast.packedGroup 6 0x18ec13f87111e16076c6dc893b0417165470641db93162594484827f0e2213bc57589230bd6151c128834b069a0d3c0ed4015802a262a006c03107c2263c02a86d100620f844c7805512ca00344c7863b1212380c4bb820b1d423a52105c98b131e18ec484801511be1e7c46e88771c0625dc2ca8923035a3a8447641ad85d6051c2e58709078e0f141a5834d00af0e447e340158b2a3b92006c3e10062263c02a87c91c0625dc13c87530cbe262c2ca8af1150a2bd44b289230bd6151c006890905d209fc0d48015036636e44768e9500ae1c8430b86150b4a14640d68f9083672424174893b1e7e0a546664057931616544b288ed028e015c1a581b3069a076a0d9c4ef10ea32ba02bcb3d078e209c51d8d3d1a321b9c4ef401584fe2bac1ea88a3132228ec35687770c060dfc20289ec801b0f84018898f00aa380c4bb8279131616545788a8512463a844768e95001a1c8430b851915da069c03683fa801b25944c588ed028e0bac74a81d50ea6165457887c90f9617ac2a3800d002a06cc0ed834d13ba015c59e806d00ea0a9449d878913e22b920edc7af0046226c43586a50aea19b459941b388f632ba00ac7a503b6209a006c965131623b40a382eb1d2a380c4bb865f0f921f2c00a834d13ba015c1058075054a02a4138893b02fa003456940158ea6262c2ca89650a8e23b40a3801503660d2c011886b0aea171c23dc86f03b728ec77241b3931625942ca88ed028e0054175820b04fa06ca00ac4ef195e005438541b383aa262c2ca89650bd6076c0d942798e021e1a105c70d16a20f1a0edc2ff1e4d06ce3c987c50f5e1f845428af50f9224ec14a82dd16160aa40c38c830366016404e8ac680ab248c4b2898b13261dec4ca873f0b2a015446c8adb0db6143c6068e5080ab264c02a86cb0db61a9c33e867f0a22123202acaf1150a1f244c589930b2a1dec4ca873f069e0c5c2a38adb11ae237446f8a470f6621dc3cf8cc5107627942b7847b12120ba4673893b041618f44bb8db911da3a540a3805510f20aac2e587a504e6076c1c88ae30bce130430e420b95e22a142ca85eb18be082c4bb82791b7221e4476447b93261dec4ca8adb11ae291c41d865b0d0a2e121fdcae51275082e3d780230fee226c42786a30bc63a8c56e8fa70416106c23d43e187c2248a0a1c1430b8d0f864128ed70062261c4c7898b12ca26344c986330b2a1b444ac843f166a242444682e904fe127434c82571056229c46c87111a321b9c5eb81451ce9095e368849d0d321a5c13f82e90c66176c5b287ed15e217d412b88611f4e06a41f083fb106a20f45bb878b00460e4414c834d1c9d127624e8880966b264c36885950c66176c4b286691dca23643e58af515e221847d388990836069c59a893b05fe1cf416982d70a5a150c1d4806d11da08ec1758147001a029a59ac295071a0b7459a4ee59c1a1ddc49d837f05fe361c5024ea18a8619a47fa4dc39106002a40acdd5102920963bd8824990b0b546e182d8904b248c4128994981b1dcc3b7837f17c31b2c5f347ff8e7e0a541c682dd0ffd209639f8ed70062261c4c7898b131a176c4128be10a1e303446b8a471d1a1a14288800b1f62086c1d58444981b1cfc5358adb06fe1b2c2888fd097c3261c4c589650e7e24ec14a8c0b1b3d2e663328be0904b262c4b286db13220d3c56d8a9110491236246821b00152006400898e933f3cf44a548018efe3ed2056c0ad12a1093e1718ccc815b248c4cf877d131e02b42c5874b10021e0412782f7159e261c4c989770b5e2cfc7fe87a11fe52006056858b0f023cac46c8af1049e0bdc5678987132620044bb424f8f0202b42c58f2b11b22bd41274b7f8cc213b2127c9951ec6093c2a08b6f8cc228f2567c53f113d267e429898e916b3cec4b648538efa1e047da47bb8e960a6c60646198336400c1a1c1ff03f609740e94031822e00c44c789230efe26543c1877f1d423ed2018c98f006225420dac9051aaa24da095caed10263f8a05ec1471909016e14d87bb15d900c6056858b022e259449185b519022364018877b1c0625dc5c8805b131a267c05e82f71b7208ac5289003039e066c6b140bd95ea22d47b1405b8b6a2e444c98965070e162c6bf805b034e08aa02dc965070e264c2c58d7f190223647018977159e3d9479f40318f0e262c0568031131a196c1a190110d4e06d4301860509da16e42028401032a06745cc81350256002c015830d0a86016c05e43438cb626544c5861905ee1cf480985e917320d0c0cd84631f322dfa30cc99512ca162c64088d915ea323449d8b8312123d9480940318e0225944ca833f015a162c64088d7148e262c2f5872d0062214c7f78fcd0d0a1cf438c861896db150c52a4ac18ba22dba07bc0f71999045e08b895090031b445604117822e1df44004ac18c7229fa400c0ad022e162c3c285bd0a8e0a8c771829712ca265419c874b1bbe0e1c6f08c81094a235c52388191001045e0568ac1131e3b943bf89510e4a3b943908783054621a42c5898713261b443b788d911ae2a145238f53022e2db2772c7210e4a0a8c4a88965130e262c4349001070e3d9454489769583263c0568ac1130e1e0c2c582a312a2264c3a586d10ede236446b8e03148e25dc3bf8ee3022e3b845b6c5b91eca2db208bc74b05463b8c4ca83451b26))) (q (q (ReplayFast.packedGroup 6 0xeee00683bb0af63c143e78faa8777144428783bb01b6157c3e78a9c877700342fa850f080e14442e9877d0ac2122c2808dc31d720dfc7428ce90766086475b8a051efa05ec3e7818f020a17642a083ba9d73220c7d287fb066a19ec5034dc39ce2370a2e9c00d0efa174c7944e5f919623145788a3b159a2ffe7908a98933f037c7e5888a8c3b267c4a245d3801a1df47da80df1cbe2ffc30e8ea70ba60dfc0948f0312ca3c843b888d911ae2bc45238ef11f9e3ae47ca8fcd094e321a2e9c0df0a22025c09c85d311163e5476d8483095a002c19a81770c111876006877d1f6a397c01b80350dfe037c7db81d11fde0dfc50283bb92ca086c30e867f066605ec7718685066e05f41dd873f1016232c46287c914761dc463c8b0b12750eee4d189c7130a23f448c83bb12953fbe28780df0a22370a7dbc50f0cc228940c78e5097ff00343be8e5f01be3edc7538f2117fe0dfc0948f0312ca1dc446c88d715e2291c7788fcf1f963ae27e7c5630af63c145a5875f0a2201944908337033a0aea5ffc77d1f6a037c28880970272053c28783350ff6002c782802b02ee222c2568bfe9f9b037c4458f951db6217a7dbc037006a1bfc2fa8fb7029e1f3c7e7802a9cbf00dc006854102a63edc7dd801d1f9a3f6c099830d0176397c28880689f9b00342a08f5982a6037c09c87fb1e0a3d647e5c5d9094e3e527ddc31317913ede01b80350dfe17d428085d90af63c143e78fce9f6b037c01a83ab190a0cd43fd8511065e021c782850f1a9a002c24681791f2a08ac013837c9f63009c01286c89f532bc457f4fa78db6263a25cc4b90d8d3e861d183a100753e7e3c18f289f3328ec5844f7b92c23dec4ba4f978cce39da7c8cf4d13153e060058401188d3df67db83329b5f271c4998975123236bc4a54ecb92ca2424673892283af271c4ba8919130a3b2c4e5894b0c7a2bfc1c681d69423271c4ba8919130a18f45084f779d2e202c7b2c9910d1e26323cec79d1d6a1dca7a6c9770a6a23b23cecbd90f393d1e237846d095e140a79ecf2f131a3cfc6bf4f27861a407a772cf471dc93c4e15588ec9dcb2fe479c87769d4b19a473bc313203d39d64b288ed05ca24ea72bc66106161862710c9650cea248a5e2c2ff1789380e180901e92ff260c4e289130c8a25fa508c9cb1266271c48c8a11129537a64e5893312ea273473b89189bb701241974d81871a34f26a7c6850ece37a20dfc3a9037d34f60eb8adc9a3327144898687175533c64e18d77122931ae16e82e311fd301648d8947126e252473b8900967b1dac25d89fc966b31ac498467585ba19d2599c943128e1a1c4a44af98b9629945ec488191023ad44408bd908a11e264a3893712921e244804ae38c061dac20189fc95a715fc5008a4920452af612081a4838b086c0e28d410cfe0b4c245826d0dfd2a8e12181a493e309141be483781162a8a006c50900190d7e2ac8f18801b00344c3403195f21dc200fc01f0ebd003641b800d0efe3ca4006835f00623ffc3fe435f86be20de3c1800c86bf0d7c0068031131e00444c589931322242431d85951d46069c79f839f1bb50d7e018800d06be1dfc4c780111316248c4c98995121224ec79f86d105be18ec39f829515b620dc46c839b07322bd45788d8103523d3430d45f58bea281241bcaf91d7d1bbe06d87ce8bef0c442f445f58d5e3eba1afc39f05fa143c28882d3001607bc7d4835f0f9d003600689868ae3066c752400d801a17d437789f10ef615c44c7898b131a26444ca89090c6e2c8c3a782f70be2235a2b8c5f5001a27c43bd8e970dde2de4753898f131625944c686db132226542ca8adb0d1e378c46c88d70ade15c45b28af1148e1ecc756875d1a9e20dc19b87ab1d4a0f6c0be824b0bed2a3e14f879093e317d479485f5140a003401883671c9227c43778eba93e32814006803106ce392437785f505ee0ad40bb8d5113bf0dfc4eec965131a264c4c881a3121117be4dd89bf122218ec2f748819e421dda377c031001a220450286ed84361bbc60286ed0076037c1998fbb1a890f863b7873f07c125661d5808d14a11bbe377821918090f864ba83e1129522062fa8031001a2814794821b000a0d9c6a88e490666036c4f48f711e2a3ee243ac6b917752096013882490d7181430384b71e36209601286c68633263c4c9831913291c260ca8fc08beb00c400687090bea196c4128861140a00240ca8a27004e3be41b280db0fc60cbc10a83b3006e124475c4861804a067451348258cb60bdc3ffd00314091e9602e800a8beb00c400685f50f0d1e2613f83d48e130034384865b0d4e3ffc3024709801a00c430e8a048dcf0c3434c46a58cc2388234ccd451a8e0adc0ce8061005518760ca821b1efa1ac435787e28beb0d9c2f385f50c3a1d942bf8f811eed18761b38d8b14921af435f80db0fc61fbc2798215076604dc01b8b7a8beb179c1b382f71cae400c15a8f811492036c27945e78d5a3e04061c60901861812006c00d130d15662ac83308b8718e46784575986a36e474a447b8ac60efc1e283370b862a3c3b5441b869a27d21c4c38904ee0f121fdc4f11a521c421f0ce9d1c1909e620d8f1283b7105c55e40f78cb6330202ac0db0669005614a82dd01ee1ffa006c3e10062263c02a800d1056229c46c86d112ca262c02a80151212) (ReplayFast.packedGroup 6 0x2141bf83a91ce2169c27d80e10b0a0ca475381d302b60bdc0eb88d7148e23245b483370ac60ad415b85110bb23e2c14080ab1469056e4e089cd12ea24640d189ca81c300342d382f70a1e122c2888d2f140a2a7410d8325056a0ccc15b81750aae28d405585d8810b0034058853f05ee1cf444f877d05a60b5478d8d4506c615dc27e8d791ac60ae404280ab190e169c01d8f3101c20ffc24186c11f39055e02a800d1ade02c202ac87d02ae01541bf800d01621df477181b9038a1cfc0ad8efd03ad056e1bf873f02b63adc34287cf01b63df419b880b1196231446887c914761e7c5028771159e3a4c63c857305b605f4244415b8e7e17d41bf83b303a200dc2d480df0a1e1bfc0ad86850d623c1427c8f871ca219ec19b8acf02f6202c16d817d1196231446887c914761e7c3b88c790ae612265858ce3129209fc48041c5938e27344ba894b126636bc48c8e8f18d60a54408863b035e283c30b8725006106e6006877d1dc602c40ab805506fe14fc4ca81c51d4e12242b184e703720eca273c5a90252267a244c1d711ae291c77f41c583720712165ca05031e139a0e2c5f5001a01541bf81570efa265477183b3006e16a406f850f0dfe056c34286b11e0a222c7288f870cf6063c19b817b034e1cfc40588cb118a2bd451d877118f215cc698893a82b73c547828e5e82af01541bf800d016214fc5e2877d1dc6056c0ab83ab075200ec1bf850f091607142888a0505962a7410d8aa302f5056e00680b109121df4771853f178a006402a83a907560dfc32f8acf059615ec75388b50032075c46b8a4716a62da42b1803b0b4e13ec23785d909ae056c2b04b5393221a244c948b5938e27344e5803b123213ec31d846f081e34f22bdc50f0a2215ec51648258c7633fa2bdc03b0016122c10d817b0c023502244c0b1001a14fc5e2805507520eac1bf8db906023b5c3be803b038a055e1948f2102ad07162458a0514420714365868502af122439f877111ae236c5238b4510162d4c24e834f02ae24c224ecf3b12dd12264e389c1139a25d4499849d1231109614a8c0a83a713ec21284891e39015602a887c81c300d401c82190a1e0cd40708e8480ab0034058865f0efa209402a882503a600343be80b10cbe15ec45a81d10a223d6245ac5110efa3ed429f8095190a34dc0ad85570aba13ec2ec457b8af60032412c8250373144401a80390a1e002c0dc818f1af52096058800d0efa197c2bd8a05170a063c41287f90c0e07bc20280e300551fe641289f08af73fbc01d85a70af5074e006877d0162197c0e987f900ab01540708ac080ab3e0410a832d066a015406d89f10c091fe66dc81d10cbe14fc3be87f90076169c2888f590af7122c27c857b116a3c127accf951f963eac20084050c023d640054fab9f56181a7e5c6051f5721b41964f959f2a181c30188250bfd3e562008405001601543028f5981c61b1a02ac86d00aa17fa791c6d100611fe62d48fef1eb1074e6dc865f001a14fc00b831303a600d4288809b1c45074e11d81d3031e07bc69081fe816300343c080b0864b351419287f9095a158278dc32f065a036c0708d8d1ee13bf646c8af5131e25940d989229de31cfc3b98a9110153ae61218f1a9cbf037c288888b1f2a123433f4dc392ca36061a78922847b0a34119823d0659130e5f584c2959b01d44744ac1822e0cd2508c0350072099c6dd8335065a07e406d85fe9243002462341178a22085450140b1801a02c4056c1170f0a02b2058c00d0f0a02c245ac2130f9e1a02058c0b110fb3ca43be800c8ddf1d1c4c844cf95d62422058c00d016216a42c584cf0dde22d443e46ef801a02c426785a90b4e149c7388d36899f00343be80b10b52162c2a086ef1f763a9c00e897f1422133c4408b8911b22bc45668921061a2b02490c8d7148e23645788ee3124220ec73e8f0f19ce2452508c5a90b4e0c0401d83a919562812377c00d016216a437788b58a1e14442ae855b0016288467488828ddf003405885a70a22143c2ae8dc2816300343c280b08bf73c8c4c945d38e7e39fa27cc50f0a222a743778560899f268c4e389cd130a25d44e58d81129502c6006877d01623ca21ddceb51c4a0e341dd443b916a25ba1ddc12112d902c600680b11e0a15dc2878557140a083c0c983330ff2049a0ebcf210ee102c6006877d07763a9c2e980b106fe3c0c50281d707663a4c0ca818f1e42284426787711dda3c3c46c868915ea270c4b88015125d075e006877d0a220dfc502850f087616147538e7103ae036c2af83251e3a13e401581931dfa049c34284cf9e421dc446c88d715e2291c5668ef1107624820ebc5110efa158476d84cf08fe075c012820f03260ccc0938f1b13e1075e01586c70c0618246438177020a0cca058c50f087614441dd85850ba600343be80b100163ae406d855f03ae0cb41078215005600ec27c8f1c83af143c19b81d706fa17fc4f88029024d075e35281951b8e17ec304868512ca075c753893b1cbe0e34781875c83af271c4e585e303ad3ae62b087fb066a3b6c10a81770076182423f86c68163143c21d8511001a02c406d855f14063a1478e84f90056101c1078193065a09143044e859e620c841808d14816314440068561066a281410a817702f200ec6428dc705a6133c04a80b1190d360620b86391b01)) (q (ReplayFast.packedGroup 6 0x82c3bf835f102a267a1afc99f0d5e38ba1aec20b00aa14443bf835d13da143c753800b06be1b041b4856101b6128c32a842d0776115c54d8a1d1f1607bc1fb87fd066e0ca474b8991097626347bb85dd119628bc5b2840d0be624c432088fe897727044e6894b12323af449944a38efe1b04204848903de0cb4107802b091b12ec26a84d10c5d12264ca83371eee231451d89871316264c6d2899088af0eec0f78e3f09761354268862686d300e426d849d08fe135c57086571c7e355c317435f8a1e144402a864b07763e2c0f7848d0c0e101471f435d84161dfc28880550a1e0d7c00583690d82122432a88b5088a189437e82611ea2099c560832d0abe0d6c71f835d08ae069418781fc8913082c3bf835f06d21b0428785110a0a10dc08b436980aa143c288835f0016082c3bf864b09f2111436586fd04ce0cb419b89931dc626444c3898b132a2b6c5488b9e86bf144402a8fef0afe280a165c0110349082e2848369007200dc165805506be19542168aa709aa082c5028009143a2ab4233440b94e21192105c36900aa00e401b835f0caa2a9c26a86f50d960eec0d3842d05961444287800b153607bc50e833708ce0fdc20584b70416362c4c3893b132225944c683291d2e0e340ad8ef11326068c43f420b9dae082c2448c0510c617743a389bd052a24c448f84a311fd26f6117885d17d220346358ccc90c7218c497448992862b8c244420b966a2ccc14a848910c617743a3868710ba26844db897311ae082a431c9711392114448a827f10c512264b68e99137a31ac3a38afa86bf0da41658055153a158c0a884890a223a5c7538329132a2da44c688cd118a0d8451d835f0862002c2ab832f066a0a2c100817904561f345188bb913210d7e16584891d2e01540a889950652158c5b488cd168a1444287800b143a155c555832f066a0cdc10081790c5e1b2c6918c3c82a305441af8814953b0da416580550a2227b4287800b08122a743608aa3167a396426b84bb1a8a2d4a59ec9950d820ca47538055143a2a6c5558f1b066e35147bb847f0976233446284e5168a28ec3e68a310e1631d43678ef495470b2c02a836913da26543608ea70a1e1024288800b1546396426b84bb0ac2036c015820f065a0cdc2ff8f7701c623140de81c914761f345a3876d13b92a8e74b8995131a0ca47538055143a2a6c5558789168e31dc14a8e8d119628bc2ee8990953b01541b489ed0a220b2c0058409153a396426b8b3d15460d9c5a9ce491e352a8e55186570be91e2649e89410b2a1e22571c92b052a250a551c3bb0ece07ba54ec51100160b2c02a8a1d153a0d9c78d4a9d86d2144402a89ed0016287416585f4953707245708ba305a6136c6d449ed8a221bd42878fd0933f3fbc668803a86d30da43c348b58c56189c13586fc822f0154005840910d61bf456081171ea2036c2af832d09762a6a2bfc57f17cd222e21b887d9e9e15fe37b803a86d30da41af82cb0afe15f44fe8f1b0be911961c6803086d315fc16580550a22119443e86550a1e002c22286fd022e3d4419683691aa20692222c629038e05e4222803a90fb015423285110afe0b2c282850f086e1024005886b0dfa2b0408b8f510abe2cf46a88aa290d718bc7a78179088919ee0e48ae117460b4c37e83011a0517d65a385e793221b3c4c9457f8912179a1afc57d13fa28042bf89e904260d7a2f3c0550bea179c32b851108ca143c0058a1d037a103c31486cb0dfa09840588e950cf6259242fc99b0bde250a33dc987131624ec2f7c5950bdd116639e845903f911964f686b3090e1dac23285608beb0bfc5d745e78bce01522f7ca870415026604c898c8bcf144428785588af718ac6dd86268ab310dc50e800a85971424165878689f3192c7ef886a89cf0fc400541bf886e06fc51242cb80aa192c165803700720eec246842d1c7a13542738467080a28144fe81ee89cf06f4502449d89b6135c313448d8a22143c7c58dc6877718a426f862a8597015432583bb059612342f3849c891b192c24481b901b62924301848d0ed5127635686d5093a1da443685590d010b2e569849d0372037c165449d8d5a2fbc301848d880a27f21ddc0550c963edc24483bb0bce055a244cf5d14010eee28881b901b62924302860315c63b340dfcf8b0c5506e62b08b7b0952217a0abc6ad0daa4064301412194e23d2a058c669062636f2056c2ff037d01562848054815706440054055801a0154056408580920cca02ac00d0f0a00343c0800d00aa055c04280ab06fe0eec058877d1d4e038430e85ef1e42075c24e88db19e22d1468c81211aee245a058c0b100aa021405581b9077700343be8489077612346a286c9004a358475c448d8aee121c4458ce90766099434144898bea0eec3588f050fc6086433d888b07650eee75b8f151f5a0ecc7828511091a222a055c08502ae01540558f1b066e0d9c6a2861d18fe3a5c1dd85ef1d4e23244628a3b17fe12721ddcc7f0a221224342861d0e7e0eec3ae88c50a1e28ec0058be10ee112262888faf140502ae02a80b1015606e2241c9c503a627221ffc971038a24520e9c5e30ce5071631d8aea8373197c288800d0efa28140ca886a81c33a9c4e389cd12ea24644a589cb17fe2bcc6aa40ab8bea3e92042c15700aa0034058853f0efa0bdc7da889f1d2e) (q (ReplayFast.packedGroup 6 0x157c540802a85970b2c0f743639e0a155c1078f5d06660ecc12081c901c502de5028009000a015404b8117044200e401b877d077612740de81c902ea05e41d9833503de155c05b84f90ff2181205bc6c1016e10241658a811a890b2e19b8e9706523a9c14589dd0eba231451d82cb168d02de29f842d09f61cf46e085d9016e00621afcac7130d088625d8a04822f025c3c0811683e3084c355867e822f025c3c2811682a30024002803507461bf443541178a122814004815100aa07c432a8437022e0d7c110803501be1bf419981790c5d0d7e0ba817706be18ba08bc509140a002402a81f10caa10dc0a8864b0cae001408b8221006a1bf44ef886a822f0cdc2848a05001201540f88655086e025c3be81510c961b041948e970cae18c40028ea702ea09043178f050d96115c08b867b09ca0a2c3ae88cd168a1c2c71289dc83e328140a8805503e20d8c110803501be1bf419981790c510d8e0ba81770c520d7e22b832c83e3015404b8509140a00240a888b5086e14fc39e80050efa0d8c74b81f11a8a0d941588d3b0aee13f41108b930f4611c20f8c329066e0b6c00488b5086e001475381f1157a088401a86fd088a18a4699837f034e15f4206875d18ee31a44658af506be1b3c1be8d3112e507c60de8dfd0dfa09845e0845703e228421b1c0970a7e0024002877d00aa13e43fc86050c06064c2ff844d1e0a04142ec428b8516252a192c98112c90b2e3b687cc851725d41c6815a82a30154502800500120a2c32a8509086e21f402a8097140a0a2c28486550c96195c3be81511ce2086c004800501be0e8c19983371c761b2c31084ff02f60c941b18fb88517015404b877d140a054410d850909460eac1d180df06660cdc14586cb059615641928faf1a89156674b805506fe002400284ff0a7e1cf416d8559081a15f64e6894b123224cc4e089751d8a0a5475445599d2e06f40bd899502fa1cfc3b888d911ae1f24523880b11860a9c57182950d2a252227fc37f00aa156474b8995081b1cfc3b888d71dda291c7e2880a859701540a884a3025214240048005037e322c29f8d410c0a180c2aa81750bb21134315428b8436054425180df066604a428480091442189c3148e3b0aaa10dc0ba86070a7e082e22685d882a33fbc2bf409780aa05443288097140a2adc1058037077607243c183b2841715f402a81510ca2281455b80090ef6025c1bf84a30746037c284828b081a10dc10585890be635141b1832509fe0a3416586250e390b2e19b86290d960b2a2f9c005066605dc7b880271df22dea2c4c875037206542c481091ddd082e002830b031a082a206c6510c4e18ac365817502f20ccc19b8365144e0b2e753877111ae291c7bb89948517281404b8e7102a21dec02a865109460e8c28481290266037c2be8ea700120dfc1458333040205dc0bc862b0c5210dc36582cb0ee224ec76589948597194431486cb0c56103c75386c31d2a17cc206877113220b2c46b868f0bba3aba2f9c6510c5218ac43a8607024e114c38b81f885170a2c5bd8287804e0a1a2beca0502a21dec02a8651012e0dfc37686eb04362eb425d86290cfe036c2518e71034e1a1419983a3066e14242be448d92d612344a0457d9dc6261c4ca873f0eba3bc449d88cb15ea16544b5848d9a6224a2206c96d10be26c20a8c40d012e0dfc02a8a05001205442be839f0a1212ec2f9864b1eea1b0424487fb0ffa06440ba817706661f8c2af8557091917ce02a84bb007200dc1dd81750ffa17cc3fd4815862222da3fdcee31d4e264c4c8893b131a17743678b59084a248a2f9cea70a1201546e38e3d0bee1b2c4c3877111b22a1449d898b0b2a3fe225dc48b097515f6502840d007200dc04b837f00aa0ecc0e484b90776195c32589dd09771bd451041518efe025c502805502a2103401c803706fe0ecc0e483bb0cae192c4ee44b989b6135c570440d812e3e8402a840d0c96195c04b837f13ba015420686550c96195c5028009000a025c10d85091116037c1998e3b0c4205ec12081a5064a3eb2206c097081a015425183a30f0d128e2bd8a63144618a2206c09706fe01542888a05001214240a88457081a195c3258655086e3d3c1d189dc881b025c02a8a0502a2115c3148a630746037c206445784da1bf2206c055012e28140a8837f037a05e419989fd0afa06e44ee423d8e8e08f21becdd318090d7e4318946847b19c47c98b5882a3385c108821b0ed627e419940978a1205443bd851100aa194404b803700721bc41dd8aa70c4e10c40058be7037a07240bc81ef066a036c3c18337081e194411e8b970d763a9c61a82cb1eee231451d835d930e262c4b28a8d12750b2e74e89b9134625d44a58d710a2d025e3c1877b0a2201543288a0500122adc222803b0dd6037c3fd832f066a05dc0bc862b086e025c013810b16f5025e1be822b04160c3404b81630271082e5cc8b8c82a3142402a820b0efe14441ae82cb06be05442448557065d0da6216846686bf00e46ea864b07760d7c25c86050c0605d425a821f1a4d0d7e37a8be7182e10c400542cb86ba0154105877f1baa14441af84b906d2281400482cb0caa10dc244886b065a099c37e42cb80aa1dfc6ea84b906d2111437e8bc104ce0cb41ad82ca86d3192c3028603116a0fac25a800b1c7e2fb21afc35d00aa) (ReplayFast.packedGroup 6 0x1e0c5a180f70c06007475386bb0d721c5403086e71bea073401a809b017204ec28787e7132e262c2e38f9910dd1dd62008429168612ba379c8ef13322c044b346f1930e26242ce8517150a23644b28a8b127517ce5ba8bf4895f2abc324437b93aa194400586a510c21e0c3bd87810096013c3ba86bb0056180c20284af06f62c6c37886f3086e36c21bdca7905ee151415b85f312b20dea3bac7810ef6194400585110fce27544cb8e0b009e1a943c18027166a1924315898b0d961bcc38a81cd0c0629442ba840706fe3fec3ba8b6591ba21dc2e38965167b051c4764b358f021dec328800b0a2216044ea8051009e012c3528783167a2cd431285f302c204341b28b6505720bdc3fd45f3861a09bc0af85f296cb16040b0810d0562363c2a28aa703961fea59ec40f0f021dec328800b0a221f9c4ea89971c160144027804b0d4a00dc01a84371ff63a5459e81cd14f20bdc528844f056e0dfc0db83370d0a2d4e3b988d911ae2a1452385170ec2268a59ec7811ff61dec32888610f0618a451a86eb0e2a316c301844f18ae0ac47bc87fa966b18a41dd8e6685932b1c46c8af5058e0b247ad432b86ca0caa081c6510c061bcc37884ed10c20fac2008403007618ac00e802b039a29e417b8103167a142c59a4b3d810e2cf20a6c087029a2cf603080b8966b10042a24b338e2a13b258dc6290e3a045c0e64ae38cce28f21acc73f16d21d7c24d80ed06b104d6545838d026a236256dc9410b1e24fa563cba71e721dc233ac92912d625041c686748e8f1d1c3a489aa935326a42c789b295833a8c7928e0e90ab30ac65b484380ea14c4684483f8116388a1e7cb11079e310a2e0c84310aa16322a6c19d005513060e18a36883f060c32086950881050e2b48142808b13c426085c1150a15a42b28a1f165605b411183e50a9a27d43d58bd7107e1e4420f8c83008929b62858f8b05691f9e6e6899488b7116c00e46e3869e1b8a167c657097102be057822b059e22e23f2c7d90b8919363188aab0a8629e22c9caeb163e2e9a248cf2f13b909ce24e849082830efc1e0827302810e9e53689d1074e288a235c429080211aa20cc02b14922eea1c1c273070621320dbc64d0c0500ce0db87e50fce1e3401985930832145a55ec64b07763912556c34f0e5e0e3466280f519ca2342551c2eb071a324c54ecaf501e92a6e32784ec9503065406148c191822542518cc710cfd28464ca89511276264c484833f1b3633ec3b049f984de1fea4f6c99317a226524efcef91ee10fc61f8843693973a5c4ca8993131a1f644bb863f1c2927264c3895112762fac67b8f628c93192431349bd9c4224ea2fcc98f0bf226324cfc179039926064c58965124632dc47648e1941e2bfa28dc7ab0f4e1e4428d807b18c509f613e868d0e1901e65eb8710808b01e402248c38386304a33dc0870cf5224e346827b0e19146e5bb878b00f6146a445c1bd0775029605288ec90ff32cc1fd487d9b9239e243acd2913ea0cec1df486b867627d2431c6850d0e19fc4c8485f8c9615ea42ccc9f1051214639a8e548383195c0e047fb92a21f8e64689948fb33c2c4c947a38cc63932052c14705ca02923b6cfa3145638a23a0c9cb0bba270238bc92f12622e7c49946ed9a3e19fa360c9991d5a26c2355ca1b19f637c233dc2f505a917ce00e80b88b7333e43ec885884832924015876b048218122d8c13f1a510c261848e268b13224c385457f939a246457589748afb0fc43134577886e189a2aec1c30475156671a8975123227044b0893304fe060c19c82971c9d155e4288f4689ff0ba447044f98e823c3226ec8850389007e397801e83b714c431d81da83831bdc0e044bb886e15ea0cfca25188e067c01484068973070c17f84899b7e2eba22cc9a31fc623f2222c49d07e215ea206ce5d11710f86342860306510df637b868286c725944848977131a0c9e2f688ec84df0c3445b4237861611620afc10302bd054632e83be826b2bd433a40df816e1e0c04b813501be04dc0a888831409064639f8b1b0edd054604b8135026e16c405b8055032200d401b86fd001205445d984448323025c11b8135812e015409a850f0a2214240c8800b097616e20c8c55d0a12143c02a85a70322281209ac0b70efe025c02a81350c96143c28885090aba002c0c8826f0b4e05e42448332826b025c02a82210076128c06d8c4e816f025c2c58055016e19443bd8221140a002455b803b0b5216c406f8137026a301c19a8883088a2e8c19b817702f21b2c315843706c6351443a8e97064d0d8e77183279d4e0f8446b8a47132a3ddc3ae868518b509864ba838d1295088626e84e10c4d02de04b8055016e144450280090a1215740c88035026e220c37e8445176621aa0c8c03b042a0cd4251826d0caa10dc5da411784c2097431440db84c6099c31440b7812e01541378039006e28142ae81c91ad9025e04b8781012e1e14502800900aa025c08b8221007200dc3be80b70cae192c7ba86c106c6036c1938d451e360ecc25c82f70ac20ad415b81910df10c9e23f8a8081b7015408b8a05016e192c32b822101b6277c10742cb9bd22702107c1c90e6e0b4a06dc055012e045c01b8039140a0d8c3be8221016e192c36080091eea195c1d982cb01b62af40bd83270ac2135c26d862e81b70cb4197820f01b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2daa0fac367061a0adc03082b501be01743268235005605dc005877d03ea265c25885a31b1a02b410f89e91d92121433e86cb0d320cbc1bf87768d33347433d80e48c9b0d9c6a88333075603922d1c367061a0adc02e806101be0ad434c8571032a0674524800b1b16100c25586030c96340404380e5065e168c1bf8cd50cf912c6186836701be1df415a82b700ba07d44cb806111b22a1425886991ff60654524800b0806180c3258f5289631df44c5877b0962264a0f5c9890e9207aa258c0df131226343bd84b10c9a18fc279cea112ed12c62c78367061a0adc02e806116f61dec3be89390ac6362c34289e90bce264427984b11a4a0f5446d827f168a24243858ea10fb113ce06f898d06ce0c3415b80610ac6362c4f489910bba1dec2f3874900ba2dec3bf8aa5071a235c4ee87b31c92353c72084f292731d242c78367061a0adc02e8061056a037c5bd81eb151612c4685837f104235443f788331b1a03944388ea10cf62bf449c41f5861a07d2258c30d130e24ec0faca6d1b4507ae46e887711ae20cc1b3830d056e018415a877b0efe1df42a880c506663df41978d8d02ee08d410f8ec9005612d425881eb0b8a1f642a18b8483d70c342968b85186a3c9c0f581f51b463f6c1d94b85802e36125bdc77f12c92dae7218d5089a7134c7a3470798320fcc31545358e5a1a5430941e383c61c1c62e445b828e14d42e641ed9e4e14f40af8da3011607b422d852a94f7163c64044cb94f61b94265861a967b1b340e24b358d5a32fa599c64f0c5508ce11981f8965f14147cd4b1b98da05242e34ab7835e1dc401888d90e523ea2525c29714952ac6686859d18652abe3a4859d167d173e2e78ace95470a5455144e78b2a139a521cedb0cf91b8e397838d05ba0a543714a278b3a30022e7c7370b9e11ba109c025042638624fcc30b015d16e639e86670f0d14de29b8587885e14aa085c10b0b0d103621783ef1b810dee3e4864b06f610343c3437b92a23b8c1bd8e7710d10dee7718951132a0dec73a89231052291c2dc49d5860e08ac52181c9008d12be05782f7095d057e1868b11188604a40af49b9885e2c1466384d51169239e70d8bf090d7305c708862a90c3066c300801908e11fee4e884330386193c1dd88c31bf6002c5d18df9156102964a988e7014a1c9c57a88d914d51bc617f8bc88dbb11dc36e86708b8330ec46e41db8b82076a35dc73f0a5e3802220c72f08823fc2163c753015e0bdc16344e78a621bc2218c337032102be328878300a61e042068c570ef610c44c58e97015e3c9c29d801b09cd192619e886a89cf25944ca89510c9223b45278387067e325c0a388d105de1e7c48483c3038637ba057c7811ec202ba218c0af0f02037c1aec98b0b1e2622057c0530ef6194462b852d081a1e043c180af131625944ca89871e4e23b40a385c710e2291c21886510a42314a057c77b132a1e0c029878118ae1aec4c585150e7e139c4628a3b14d60dfc1ae8a51175e02ba273c78300a610343bd8e9709ce25443bacddf12c9139e328873f081a014c3bd8e970ebe0cdc35d82b700c201742188c530dd62eb42738ba48d771e044c5878312ca1e0c3c0877b18ae14b435d893b081a1dec62b852d132a1dd459e85c68eeb014c3bd8e97081a21bc51d8871148e1cfc3af8a6b066e0dfc15a8baf045629440ba80468d7714543ba88fd13721aec4ba47759316259437888ec8aef15f424e8576881b12bc3bd865114f21e043f3840d0a7a09bc3a0c50f140a072460c440d8f0212bc17b877b1a5e1f9a023c8b9008e103238ac50f0a22002c0de8c188de32f946cf46bb9d3a1c9c5f28a8a8d732d8462e46b792ca24ec47689511c8e2622257c77b058f0b1c19584af132a1e0c4b286511e4e23b43288f270f021f9c0298e971276051c328898d1312163c5528d7511ba1a3c43b89910b8e314c2178f4c80ff010c03f464992ca23b473a8c9712a112be328878301be0a4c19580531d2e0b1c7938951132a24ec1bd8965053620a419f8a471eee1bac64f437b9e8623b2163c7811316261c3c182c701be1e044cb877b06f62594704893b151a23b446b8a4711b22a143c087e700a619441378c350a2e103c6298995086326345b5899086f70b1c06f877b1c121e043f38783132e0cac4b2809d1d2a051c2e3886f14760dec545893c86f7027474a8b2f12750cae3c0898a858f1dec3c1878113f21e0402986510f061dec4c38c3513163b0474b82930b2a29ac46c88d7150a291c28b840f18a624ec7e987410f7625820a6c9371aa6252a081c333065a04bc67440b986fe0cb414940b79276261c5f589891a1a28e43b840a597ea3bdc163409b8ee21dbc04b859d130d025e49f838d12d1014e3c08097032a316c35c86a70d6e1944801830d05ee289c55b80090f061c547538df502f231cc5128e3d13163a543fd80b71dde03543f3899700a60cac1bf877311b223743e588771276259405286f2812f19441bd80070f02025c53c82f70972026c60b8df51a6610cc1f584310396151400e86030076053435d409b8f020dec38a8102812f0dec05c843306f602e41f58b430ca2180c38a8df5039a1dec07b8ea7081e1dd43c087830136315c18685b5095e025c3fd44af986a1bc205cc6510c922ccc257409b8f0219441bd87750a8a1ce461a877b000e) (ReplayFast.packedGroup 6 0x1b0e1d48cee8c5b0bdc697443d806e00e41d842378a86005c3348e230d86001c6e28037087a3d1a0cbc0af04de19a43088e650386358c09981970762341c13682370c590fee02a85631312264c4bb898d131e176c79481090efa1dfc3b4895113161f644b286d116b63cac46d85c9168a04fc0a283fa8ed31df442342ab81be160408482ab124513ce5e1801a855713cc06f85810ef600442b18965131626244c987490b1e0aac1898ea50a7a407c4bb87d917923374318898d131e176c3688b5b0b921dbc09f814511b62d141fdcc5907f50aae4c580df131216042c787490ef6264c008896509e6158c155886f14762a943b7893b0da2269a155c8ed05d6262c0a3858f0e923b645b1853b09de13a45e2893b071a2a9409a88df00e21e7c15588c7078913ce06f85810ed200442b1899709e63a544b2898b131223b40a385c710e221bc4198a3b104124e6199832d025e0eca279c0df0b02265c3bd856309e63a8449c49cb8da2349249cc9931272269e167898e89e7037c2c089970ef600442b18965131626244c9893b130e2a9446e887715fa13ca4d2c8d9154924e64bb89891316261c61a8cd316522282463c34d1a51230e278845a910321dc62647bd8b1e37aa3d4ce3f065d1e2601382871a260cba381cea708c11b264c589890fb2369a2f2c2f72006066c2bd8d0114f2148c04a457b85ee340401a8133039e08aa181c21b066508ce2f2885c8317062c1198f448487071c5e08628830b08842bd405d80721bd46b24025804a1dfc181805d030a1ea43de82b70486012c71686c886df12b46ff8702830b01747248a050f0a1dfc0c286af1d2e38243f386570d0a12e44c4899512a2262c49d875b0b1e3b0a0c2c05d0efe0c0c15a818504861b2202ec0250efe0c0c342836f0f9e01742888ded1409017674b8657079239941ad833706061cf4296878500ba14ec1ae8788908f163c4c547fb9362163c4d347898fce3a5c4ca876d0ff6233a02ec997108e2652012c77f06061a145b680250f9e3a5c02e833706b6195c39e8e770f0a0f242968e650fde265c3f38e090f121b2c313840f16a63cb4423c76d118a28ec4a88ac912751fbe32b87148edb231c3ae405d8fde01743b68e4900151db61f9876c8ff721dc3f2c7e513151db63b686570c4d1db63f7877f004a1f3c34286cb06060ad402e8b6d031a002c2878e0b0f0a1db21d1c3a306591fbe181877f004a1f3c70e8fd91a351e26704876d8fce272a012c027004a0dbc0308e810d911cee7ed8a628e3b18a41dd86fc8e0719dc31345f38dd6009c354871d094e2e92010c5f3004235a234ccbf114ae17ca24fc49f16cd198e28b8ff312ed1936320890885eb0bd46214601834e00c22d1c1750399160e6858a391a19155e63886828613198c18444b591861fec0e189d1144604cc16b42598ede09643b944838ca2195c078444789e2159c70a43679a4a24f2140c645149a211c5778703088d08e649b814d0526352c563423596fa2b1c52282a683d700e41d9410983d604240258234843f1ddc241877283d7087c30680df021200143bd877f0efa07ac1b3857100320a0425a8f7d065e08e45f786ad000a15c40e780070096013c15b8a350e6e1ce41d98603006e155c55944b580a20422140c50d021108e61b383331ef2009411c421f8212143410f4239805208e42c18d8a846b037c08480050efa0d9c68d8029004a160c3b6421f930e1dfc4b283670212087c02582b6843f07ac3be810901be265c3bd82f7043e0dfc02887ee843f3a5410f89a511e625045f28d0a843f087c4c44085856e3634042421f9a16236446f8a850f3e146403688ed13262fac4c78e4b1276184448441098ef61df40f583670212362c06f821f046a0ad415b806500920ebc199832f0cf2086c6c6837f001612d42858281034e070c4c78997132635fc4c644b581be168c39a850b07e6189c25a45a38d32142c25ac987131e3a54258c989132624ec5f587490da22ac211ac21f01be04246c5877b0efe1df40f5836706160bdc69d87370e7208d415d8f7100920ebc1998f7d065e19e410d81cd06fe18a4005850b07de28b44c7899707fe3e143bb84838e921b444d643ff91b22a147a9423586ce090c6c681a11aa20ccc08184b1001204bc01383af07661a0c01c848e843f0d9c11a82b70e72087a11ac1091b161afc35683670ae2037c342877b0efe07ac0248333065e3de4100837f001236d40ca81790e6e28942898a33131e1d1c790877111ae236c3d98b4503a60ffc241421f83d60d9c2b880190212362c35680df0d0a1dec3bf877d056e33d417b8737032a1804005850b07e63a544cb886b08da25fc52c8f2111021e2452e88d9150a2bc44c58f7318be1cea0facdcf0c2d04260f583670eca037c71889df02ee08d4005821f021207d415b873707de180a10fc06500560adc68d84b50e6e180a0fac0250212346a0f5c367061a0adc02e82b501be01842588177001608d4015877d0efe07d42d189970c9a00d410f89e9090a19f436581eb0ede1ddc3a4809683d71df44c58367061a0adc03080df00ba12c415a8177046a1dfc0fa864d006a087c4f4800b0056362c25a80370ef6121433e86ff0d321cd430185630efa168c4cb81ea8d3333746c78d8c8c9b03947be83b3065d168e18682b700ba142c00544b186ce)) (q (ReplayFast.packedGroup 6 0x32e45b189510ac627f45f74077931604247d189510ac62d0446d88dd168a21dc388827f12120c2c5e189871a2e14b452a40298efa262c3bf89650ef6264c00989770fb201dc0c6898d1dae18fc0848951005226241168fa303be3f847a68c350d9604440ab8908845b00a44c4877f12ca004c3be8077031a3b5c0848951070e28ac3bd899312ee263431f87d913161c7c342822d12122d9c4518a3b14d631f2116ce49140908765908b4083bf04244a8877d13161dfc4b2877b13263e8c2b18fe10d962d040ab88dd121221dc32b845b1a2e28f4476853d130d055e6798b1f168100a6009877d00ee06340ab8028831b192c58686d50d5a04244fe86030ed63b6c1558cbc80531da43bd877d0fb225dc4c5877f12ca264c4c68ed70c7e042451589511902236c46e8b4510ee1f942b1876b0d0a2b5438586d70051055e3b4801300ee1dec3be87d913161dfc4b289930e461c7c7a68c350222242400e827f02ae192c4c68ed70212057c4a88f2f161224ec46b88db11be0b8c57d8833168a1e7c0d58421158a2aac38887130dae1a5c43a89da82af3c9c0ab8ed68223195c73b40778ef61df43ec897713161dfc4b289930e421c7c02a898f13121b4431c8769011e1dbc5ad890911b623745a288770b861c2c34280290a5a3d347dd8ed707f63e8a014c7d912ee262c4c987e50b9631242b485b08027004c088831f00aa26244c780291dae01dc484808f92ee18f438f877b0efe1df43b489930fb2259413f86d10df501de4bb86b30efa19844c586030c0a0fdc201818f0ef6002c4c987d90a1a18e46d589868053004c4bb8111063e01544c4898f092a1c8438f81090efe1df44a88965131600a449d8b750b1e2c2446c88d711b6237c5788833168a10843bd89930fb218e43688b270e2208b45ad8bdb082234a43d3813f024601dc3c5402982221df43bf810900260c7c02a8989131e00a448489770c7a0bdc4c5896512a21c7c1c38a7b151223644c381ed11da3d34695800f028e0bbc0be81de805300a408886b30212078417b877d13161dfc4b2895100260c7c02a86a50ef62634047800b0a26063441b8d2a811f264c02a8989131e163c1c38f031afe023c52f4013863e0444013802902923b5c00986b30efe25940848951131a01544c4898f043a402425584850ed61dec3b482b113263cac39e838711b214ec2a185131afe2bd402781a7146a3d8a10ec111004e00a40a48ed7043a0c2c7508d2a843b0c7c08880270052052476b80130efa262c3bf89650212254402a8989131e242410e893b1706089e57a89a4843b0bdc53c85431b41004e359877d131604244a8877f005210fc4c784950c6219a433289930026078411386690212009c01481490d6640246c68d79090238641158eb71dd5078600483f50439004e4b2890904fe24ec79f8b7517060b8c433881115ea0cec19e8a4d105627d40f08e4b0025089e334805505ee0ae46d0804b1716144a0a4c65f0831044674b86af0222101432f860282233a5c77186af16fe242418f80551312263c390871f12ee18f411383cd0cb6264c329898b0fce1f64368858f0ede2d6c2e488d911ae236c46e8af110662d1443b86170aa233cc2e18c4d049203a408881488ca73a5c18f8ee30d5e2dfc11383cd0cb6264c4bb898f121218f4771805513121c8438f86d10ca6261c3c289650d721dc446c8af10c2e069c79f82f71b46368235ccee306fe0e3449d82f71ed1089e74b831f131e089c32d89930da21ae2329c7210ca51ae674b8ee3063e1abc4bb8195131e2dfc484863d00aa262439089d7130e194e53f8a0f11b63492113ce971dc6065418f898f0d5e2dfc48489770c7a01544c486030806002c323850d0d96089c4c3461190ee1b22254cf3f0061089e39084170b3a2d5429682271fe50c7e18f8ee31d2e1abc3258b7f0c06181420284a908060654005864720123d2428686f5007630644ac85a288cb1ae4439431f8052009c391871f0d660c7c32586470c06106430286cb0952100c586877f1a821a043298965001621b4491850d059e306449d81a705ba119218fc6b30052009c391871f1dae04243bf877d12a225944c5865308e612ac2428481090e1dac4c4877b066e1da44c98c81070e236446b88dd11be0c7c57a881910ee1e7c062831d0402386437b803b103a275c00585b3009e012c30882b905b60bdc18686b68c23262c4a881a10562184466e83ad1ec614b409c88b702762dae78585ca903b264c4b28b39103a05ec0c68909179a09fc4588da31275207631081bd1e4e2f32329c6b30efe259408489510052009c391871f043a4024340867d000a3dc410086cb066e0e1c6288770863f1c8c38f831f0aa61efc40e44898386194c2444b538c061814804886d165325ec26d867e95fb2f5453ac0ff110529b639e86650f0d24861dd862b18323b344904a5d801200147c586210c0907b61808c431b4629d40f64a59800a2b7c69984df0df9295e648875a8cb3196417f873d148b14fc3c346d38c661b4c745870a83d700dc0f54a2d8b020432511c8d7148e20ea4d3c67f09b61a020f2c6f503c90216042803904320cb413688c78a161424410c67f0d0612b424740859042021415a482190420bdc423c9390436275a410c7fd06b60c1c0424425884a2a2a031c3cb060e0f441888063065d) (ReplayFast.packedGroup 6 0x35144a8836d1d2e24240c6864b00a6066449d82f71a8605f44c98965132a1e1c0d887a111d906660148ee30026032c1b689951d2e06340298993121225946a289510e460b8c6cd882b104e2bd451d8b81034e2d343658b40831b263c484818d00ee00a4771801301960db44b28d4512a20cdc74b8dad13ae03dc0ca86091326041c43382f7127506364c3898f00ee25dc0148ee30026032c1b689651a8a254438f838715120cac7814077802600a47718e9701960db46a28951031a242432f8965132a3fec4768199131601dc407878700a601544cb83a480ef004c0148ee3019635144a88e970e3e0ac409186050d0a01da0ccc0291dc6004c065836d12ca3a5c6a28951031a24247fd88ed05de197c4ca871f0a7e29e4149893b0f02264c13f8d9b0586076a0c6c30b16fe066c160830917862b3c3f140cb80523a5c77180cb031a066429f8b6f1212032c0148e97031a066432f853f0572254406f89891dc61e144b28a7912760e3473a88ed0e461c7c3c089930586263c18f81a70e122d344eb86cb130e3f243b8431f871a1c8c38f8031144e1b2c6638986858724ec391871f1e7e3c8a15cc0cb031a066429f80291dc63a5c32f878512ca265419f8a79062e24ec73a871f0f02264c433827f1b36076e4c78699104e069c51d8b4d0d962b1a0c6c0291d2e3b8c009830d031a153415a419980523b8c74b85711212032c3c0899311da25dc0cc80df1312076c0be819513ae261c64d859d1fe61914771872315062cec3f4893b14760bdc68582b706fe376a0edc0cb0f0200a40cc8ee31d2e0ad415d87fd05ee0124025896512760c0c005838d13ae0fbc5af8f02833325440658781132625dc0148ee31d2e15c4484864511da004c0ed817d1b5a06620edc995193606c632282ef04fe0cfc1c3879b150506660148ee31d2e15c448482b50c12181c17b83070d0a192c4b28be30b25032e0148e970026066407b8dad00523b8c0098e97019606740158195033203dc0c6805300aa26244c7819b13161004005805f056e0b6c17b8f3f063d066600980291dc63a5c065819d005606540cd818d11da06c432f864b033106c60148ee300263a5c065819d0056063447681b1032a066c38f81db12a201dc15b805f057206646c789d70a890666484899312ee262c02a898f0332262215cc0291d2e3b8c0ca800b0336006447689091316004c0ef880f00aa263c2f289891e7e24ec17382c283b700a474b8ee30196066c009819d0056063400c88ed132624240ca898b01be26242c082b90016076c0ef898f0bca3cfc49d82e7063f275c161c93b11da1c8c4c3835f1026210a0efc46b0852140c26a8c1683b723b44c580291d2e3b8c0ed850b07e6151453c886a83b725dc06f89891212263c0ed850b130d06c600980291dc63a5c065819d005606544ca86850eae06c430181df01be160415c83ef00150ae60c6805f01b20adc197810d060e3ef20efc19d00560654301818d1326066c484895103be101c005805f056e0bdc183893b12ca3234433898f085e21aa0efc3ed201106c601480131dc63a5c065819d0056066c48481950cbe192c02a898f131225dc4c9898b031a23b40ccc1db13ae261a0c6c30d0fb9032e0148e970026048c06586850c120fbc09341238d4e309a065c0291d2e3b8c38f89930196254403b82b4819b198430c8bc90c0e118c00d40cb931600a474b8ee300261c8c06f87fd0dce351c77787e712ca23b402482db05ee0c2c1978f7d060624ec484837f039a392c415882f15ea21dc1618a0911862fac4c780b1946625da03bc2f7060e26544b2833f12760c5c4c9898b06160c344848a11179a3234433882b06f6263a014c0130ef61dfc3be899312ca00a403b86cb0da2263c32a8cc70c52189c207842901623b5c3ed86d50d5a06640c68a308163262c4c38595021209bc4a88e95150e320203bc0290efa262c3bf89650ef6264c39080770d0a27a435680e7131a3b5c08489511682236446d88df15ea2bc45a2879f079a2eac02a898f1212262444c86330da60c2c3b481a70e1a31645e182711a52261c058813f024601cc476407780521dfc4b2877b13261df403b80cd01be25445a080cb045a3b5a066c0770c6200a43be80130e3e26243b4876f01963b5c36a860303be10044bd818d0072136c37640cb91be1e7c46b883311b22bd4014877d13161dec4c9877f02120cec1e6898d0c66263a03bc0290efa262c3bf89650ef6264c00987210e3e01dc27484ef057204247d189510ac62d0446c88d711b6237c57a8af110662d143cf833b131a0f3402a898f0bf226243b484210aa20c7c06680cb07ca34a43fa81b0879b25944a8838704de23b472589090616065c5e18f62863f1c7c18f433b80263e8c2b1810900521c7c32f86d511f240244c48473063f1da42a742b98efa1dec4c980290efe004c76b865f0daa180c200818d045a25420c6c1df01be27f42478bef09b60aac436867e80ef00a43bf89650ef6264c3be801300ee3b5c491865f0daa180c200818d03be08b424e848f0493037c4a8422d924625941c38b4111be1e7c6618981192a24220efc681201221b44fe82ab17dd0636014877d13161dfc4b2877b1326004c390871f00aa263c4c487690ede236446d88dd11be2bc45a288770f3e185c38881a704e209fc48480b111da))) (q (q (ReplayFast.packedGroup 6 0xcb44eb850b10da085452c8a24816301bc3be801701623b5c49189870052237c3cf88d9150a2bd4001896500262644367898b0b2a04fc116895101be0634484827f05d2066420784290a2e147c29685751d2a01b449d8b390a260e34623804b078a114c67041998162248c00189650052236457a8a851dae04fc0c6890905d2004c4c886cf002e08b44a880df131201bc4c588df0f3e1c0460b88b50c5613541b481a70802101418f89fd127636e428988ed00a222f4725418d930e262c2ca80170e463a844768e951926145c49d840f13a104fe4c3898b0b2a005c0588ed7124600a446e887711b62d1446c8a8515ea000c4b2801313221b3c38f8977186a3c2c1a08cb50a2e172c207813f0c5621fc0d38645121227446c8893a8163261c03787530052237c3cf88dd10ee236c5a288d70f66236457a800312ca004c4c886cf002e1c8438f82a3021225443be898b0b2a0f344bb8c351e160d0465a85cb027e21fc31f8645131a1ccc48487951536081c342867280df00a446d8b4511b22bd40018965002626443678701002e1c8c77189951d2e1a24325806f130e1e1c05188ed192624ec17b8e27159e24244bb864515d5028e18685411b1d01be001870100de01e629c878680df3b8c00b8e970c963c9c0098991132a1a2401488db168a236457a800312ca1b3c3918a3d14f2242449d8e7515d6333432281a7016100a600189650026264436780170e3e2d04574877112a20e3406f893b131216742c78987131614e43be8ee31d2e192c53c4003802626440148987000636945e34003802e00a44c38701076e004c4c888dd10ee000c40a8785186a1dfc4c589950b2a1b2403c82488007000c3bf8ee2800723b446b87b311b22a1400b80a30052261c00989910d9e1834390871f060e363c3bf87850a5a26544c585450d12165421f86730ce2145c5768519127601b40378a6f000608244a840cd9b4a2c7c62540298052028e3bf8e968053145400989910d9e0edc00b860d0c961e144c5877f1dc626541838f270d12203c476801b1e9a25dc785802901be254403c85990b2e028c45388a316c228ec422839512761e5425a88411212191421140a38d9e312c38780a3121101e678589770d12262c36787010e421c7c57488d711b623743d98b4510ee19cc625870f0fca13ac10382230f1d00a64c5870113121b242c7883910dd005e03c818d0f0a262c4c78017121203344c9863b00aa262400989910b1e3a8c79f82fd0332203c01441998026263c0668b731322005c48489930f0a262c31d80551312163c7518f3f034e1c7c4c3877f00523b8c2ba8a3500da2ac20c6c0790f0a262c06680551312004c4bb8993131e26443bf8995171e163c4518a3b0e0501e60668993002e24244c7801313221c8c4b28079127635544478b5d00e101e600b8909019a264c4b2827f131e18ec0098b7300aa26244c88079114e23647b38ae90ed22652047c77d131501e600b8909019a264c4b2827f131e18ec009899115e227cc0d3818d161e103c03c808e831b263c00b8909019a264c31d801316e62644771899504563d9c1bf8f011145023e0668029131e005c48489930c76004c5b98055131226440478769113e197c5748a2911b611bc5a28fc280f3263c00b8909019a264c31d801313222bc436f8a8512ca09fc5b98055131214b403b898b0f0e163c0478ae907aa150c29d88db11ba1a344768987168a21dc0a185a500f1033600b80551312263c00989910e461c7c3bd87830f023b8c74b86db12ca262c3f3865b0b1e2f6446c88dd15ea21dc0388a7905ee14b480185c71a02051c03688ed15623c9c4c34071921224ec79f824e802f005c74b877b0051011658f8ae88053263c4c689930c66004c04c8b731d2e3b5c084895100aa26244c887230e3e1dfc3be876912ca3cac4c58ac107aa0e1c10e88d911ae09dc69e88330f66287c0228204802f01544c4898f00262644390871f002e1bc4038899316e601dc4c5802900221dfc4a88ee3132a1f9c0cd86890b1e0bcc6088337118a1d8203bc52d0a7e14e44bb8aaf130d00a64b28013131e01c45b98993002e1bc429682ff00aa26244c8871f131600a43b48ae911ba237c43b879f00ee063475181a7019a261c558806d15c903364c5866100aa26244c7880f1cee1f6406688ec831b248c31c81ad12ee36e4476407785fe19847134029802e0bfc330802880e3005c17f86610ef600a67138ee2802f005c771877b00523a8400b8ee3124600a44c9877f12ca1df44c5893b05ba004c4c78b7300aa26244c887210e3e23b40a38769045a383409a838d12a2235c46f807110620aac3d9879f066e0d3434583c50ed634a434286dc8053005c7718013132225dc01480770efa262c7a6877f12ca263c47680551312262c3ec80cd828e032e2c78af880ef005c3bd8ee28053005c771893b0cc2263c189901f130e105c3308313203e261c0098bc90efe1dec296854112ca2dcc2f7898a802f24ec330830b0c32066c5e48017003600a405982bc802f0c2c0cd86610c32005c06640298cc2006c0148a2b0d7a2dfa014cf27130e25dc02a8989131e004c4c880290f02262c2c68a390e9d00a6793898712ee263c00989910e3e264c5b9831918de1e14507896511b62a62009c0291dc63a5c352807712ee004c0148ee30196) (ReplayFast.packedGroup 6 0x49407281010bb10fb614383ec8127024c65381331d0e0cbc441878910da0fb63fc812687af0a440c583298cc2199c165c77d1e510a46107818b0a72142c4eb87810efa1cf418a82779cf63ca211ac43b12e9078e4eb81d70ee2086c36588c703d629da0d1cf6d138d062e10785390a1214344eb81e303461e043be873d05b60c540de8dfd0d96062c22b86fd01b6090c0be8277065a08d20c5c9d7041e14e40d1873d062a06f46fe86cb0036062c16d877d0f0214340f1850903820a440fc817d02ee09dc49c8235817225947048003046a23f44998961129638144224277850e39842ff42358006248c1a782348347143429c820f03c6275c328864b0cae0bb43be81a30c3e0874463821b052623041eb421d8efa14244c4874905da18c41948909131a24ec145827705960fdc10e427798ce31dc1a781830881068e32b864b0ca214340f180030a12275c2958093194e00d409982770c5e05e419a88c70526259448482cb18d2264c0d18f5e84ef0bb437e8883052609dc1ebc559139909de17688c083c700dc0f1420f8a12275c1eb81c9059e09dc328864b041e0dfc1f68e71086a079457086cb0efa0b2e704832912120fec1fb82ca87f724bc48f8931034624aa1fbc631000625941a788c919fe232c26289be841f083c4eb43ed93ae072421e873705ae14a40488a1715c109de1eb82cf13ae072429c85090a161e043be8adf077618a42948ba3094639cc136845702520bb41f688c107da28945a9817d0d5e09dc2b1892303b225421f6c0031db90f5e29c87810efa0f5c3788f2887af0d044ca897f0a1238244eb850d0a16248c4c98965131e24243688cff0d0a1a244c8821b1a8219fc4d38d73091e1bfc13687890a550bb617688e909fe238a176c3d705da0bac48243d7923e0bbc47f437590460cd21a0c0031dc10c2631886391306373c73d897c85871d0c22342699282243c4da8b4f136d097e4eb8217118d08ee0de8dfc83c710d4049852a81971dfc134840f01961df4342864b0c62079c071877b131e078c4db896b136a285448784dd15b9078e3bd80e303ce18c432589d703c6032c342877d0a12263c1348529081e000c11d88690e6e1dec79087470d0a0b543b3837f04be34f461e42698ef6032c35e8a490efa141c284850b03ce124c2fe86850c9616144eb81e3000618c4071877f0e6e1d9c4c7898b047621a479082690e8e097a134c9d7187a3fac1a08ddd09c6162c2938a971d45097e4518a3b03ae0dfc6ce8950847725dc4c78f21047624ec278870b114e228c5788a3b05862ea41c681b484771d1c4d6858f1711032e3be80ca83c71cdc6da40cb8a12192c31881e701c61dfc4c7898b1e9a25dc47689651e6a051c58c84f103c62434065891483c713c413f818d114e1fb45b081e283cf038c3bd86ad03ce192c02a823b0efe275c285850d04be3b6c650886d134e19fc24786ff004e12ac01a826d01ca220c1ba425f8a16275c3568b351a8236b45598b9517dd08ee0f3873703fb36d44eb41e781c606b635686030daa2c3476d81091979038e28581fd01c606b43bf866104762f0c0f3825f075a09a474d8179152a24e212fc0e31786079c0fe866113ae05e41848acb0c0908ee3308e7b13ad07f658e80e38efe19840718e770ef60bfc5e1801b03fa08ec12f8cab1bf6002a071c0e306110f365388fd5123d0c260d6830906f7198473b8e57061613ca184c6611cee1dfc73a81ad00aa1df4184892286bf163c5ec40e38ef606b402a877f0cc21434005818f02f6038c36a8607144a181410083d7042a14ec20c84050d0a1d9c0fc849308a6117c2c28f210e8e0d0401d84e30b16118446b87b3131e074c4c8434181aa301c19781330a5506b60d68a1d13ad06b621781ac84cb11dc23a422784ca32b41f8837c80e324ec11380708677241c48588a112250cae4c689511212263c4918a4b12c90c7e1498953133223bc4928967127a21545454319924625944c5890912a223b44598a6119710c264b2898b12a20ce435b42f38726282a080c101065d0236046800a8587251c4b889b5154a26aa02dc00312a2261c49d85af00b50b0632489da857b329416942b9922e240c48a86cf168109de5c883b10bb200dc280424f870e29ec615884c84930b9c11fc1af006108b636589fa84471704640421d871a247a058c40f0161081e185819b153607fc11f820680f301e439e42098a7a0c34330864b0116368c17a815d1a0205e47ed89a714c5081e0cd8cba840b134c7a3852b006e387a0edc53b0cbe2c142178ca909aa3d1a0abc64502ad04fe004900e81631b2c60b406f80be002a014c6bf204d005e2268e888007005c001899300523b8c0298e968053000c79a40139ec62542001c00312ca005c00989910d9e00a446d8b4500de192c32b898d01322eac484406f80de00a446f879f11b62d1446c8af50006004c4c886cf002e1df44c580b1131a3b5c04c8109079a25dc785863f0e1502c600b80b10006259400989910d9e1c8c38f813f0222076c4bb853b146e130451e81a7081624ea0edc43f035b34d44eb413f80de005c058877d131600a446f879f11b62d1400189650026264436787230e3e242409f893b071a0b8c01881a7146606664bb818d8c8a33ca09fce0312121df44c589650e0223b41288e4b066e0dfc1c389510212)) (q (ReplayFast.packedGroup 6 0x2ddc01182470b221082111c30f0f0d07e61e688e512360bac49b41bf9282165449e418d862606320dec0550a121fba0dcc7a10f0d06362a08cdc824327841a78121148102ae46c85e71089029629f801a80cb019450080ab01be25443bf80650af202943778509200102963bf806514020294055c3710a1e144405589de814b01942bc81b90ac61dec06f80a5037e30d44b289870fb225444c5859504450296032857903721dec02a80df031a195c56980a4831b0a4c0018869031901963be8065037206f40df83010ef6015406f850f0a22002c0e482d705a6021c0fc877f087907e621b84571e9d06fe180805501be1dfc29e8111011607b400e85111c4506f628481bc814b264c4a889770132263431f80a4837b019402a81bd03721fba0dec77f00ca06e43bd805501be000c14984910c960634434813f140906364ae895712be2534481894f0d9e337c58f818c83731dec02a80df000609bc7508ee082ef337c799411785fe3372032c51100c902964c987d91276179c5cd40658efe015406f80650c96029452482410ed618147ff8b94814b0154032864b02ee037c0018117140a00240dc822107761df42b081a703923e2c28480fd01fe0a4c15d886905da262c4a680a5126906e6284877b02ee019402a8a050efa192c45a840f01be353474a81bd0372035c2518ba3139106f63bd805500ca2814004877d0c9606fc74a88b5081e037c2da8a591391045e3bd8055140a192c0048e7b031e222c0de8a1d0f4637f422986fd022e07e2032c77b00aa05dc06f80650efa08d41d7876b01fe1584284850f0b6a002c5a4823b123908d606f877b00ca1df40bb891d0ef6015432b80df0a1209a4502888b037a1bf46fe40658ef609cc0328245046a280a139c027075e3e8a134c0350b6a2b9a122c77b01be18b424842358616273a0bbc77b00aa08d40bb847f116a103c122877d0ed6037c3bf8b950a123a5431689c8846b1cdc3bd80550c96195c3be877f01be08d46978490848b1dec02a84ad02ee195c32586c5048a1df439b84690efe08d606f8319131905de0bb857d04e5087e219862682ef136c37e8fe9006a1112080caf5145e178c7f2895c80e31dfc380808f041e1424286850b13ae04044b289891246263c49d829500e10406080864b144a3e2c5a686cb132625944bb8989121224ec0c68b1f154904060018aab132625944bb89891246242449d898d154a375c14a818304fe0e3446d8e4f1dc227745a2833704362b540818862811f083c05e853d00061424286850b13ae05dc306808f0efe0c443c28783203e382427a8929024a007443482691c46255c0448101043600ec0e8817b0bfa269a047c08f131608763c08992842b02242d6852a841f02f44eb8301041e20dc00e408f82ee183405e8701011e085400e820f1275085628589d7024a0c4c41b89410efa1872047c08f02ee275c2858509042a1c04184860d1c12087448f88ff18f231ac1c68ab6843b142470489d70a160854380860d00060a5436880f1043a24144a681af05be1e5c018897106fe220c5ea80ff050e17fc4f881270469087614a8e09057e375c1c684a8842b1c0430681251e5105de05e81770222263a0bbc98b0efa262c5e38177124507be1c688c511a228ec3cf8a8b099a1dc41e28cd70b421b640a54177921202f400e820f12761e044c9898f12ca142470482df017a007410780030a1a142c4eb827f071a085476e821d03de0cdc0bb815b17aa086c0f58103118d05de3258a251f1605dc0818b4c843b05f40c189c10c96289210ac38d04fe0b7c001834f0316339c0f7877102fa1b2c639898c841f14f42868301107d07be14a838d1c9d06ce0f588c683170ba44f1834f083e232a05ec093017a262a065c30f030902f64eb8509017a248c7a680cb0126264c0d986cb0bce1b444c7818b13121d241ae80030fca21c4419854f08e628847298951090618a20d9c9890e920d747a6818b14ce1f920c5c77f0fcd06164eb8a1d0a423372092c6611cf5032e49180bd012614244eb81251e9a032c0c2896511da1f644c4835d028e172c4378a3b154a24ec16782ff131e361c1bf821e8197142404980bd024a062c07180ca831738247a687e712ca0d744ca87e5162a2d2a0c2c977131a2594476835d121217b44c940cb8a16079c0c28a250e6a032a0c2c0bd024a25dc286850b13ae05f47c581850c6225fc3158b4d0776148429484570e7a2e8c18a418592ca264c47685e7121206343f88a82824b024c4c540bd812614243c1898b0ef6248c3f38e091e9a2594476835d132a02f45a540938f0a024a080c21507420cd4715832c812714e4286850b0126149429385ad0b5604043c0877d030a1cf4092818b06810496285827713ad04060808657065104063c080930b5616b429c81250cd6032c0804125812616ac2d6803b0a4e1494286850b13ae217c7a78e6b0dee2e8c10e41018076149c2c585090a1a142c4eb866b06820494080818b862a39c419041258a1214344eb825f1cd6220c7158bd482030d0410a810102f60fb474981ee820338247c582d701c21e7446c88d715ea291c6e180030e2e25940d9898e812714e4284850d0a16275c107818b05220f5c3c0877d0cd60d04049852b1ae610e426880370072137c0f581d1144204040bd83751271040643683ed065e) (ReplayFast.packedGroup 6 0xe3c3b842f98c9e0e9c17c4321896e1b1a022c6890d9e163c0228ad684af1cc412b414185de0502179c2df155902de70480b682bf09040af428785ba0a1a134c73104d10b2615f82c8848f1cbc12342bd8bb61b4a0fac5db03e90a3e31d84f884c3000c6b341258012049212dc29b05e500964fc8024849b14243a042118a121c5206cc72f1cf9034e1088a0480170364005406981a6002a028c0510015012e025800a809f013c005403d807a002a003c00700d1039600380e4800b00140724095800a0252124c003131e25445b989ec8453259419f895083c71f3c4d3417b887a0ec4136825e824306544eb4097963e2b5a03cc1c10d5a1a9c342805f01f601e409089950cc205ec4c987850f42248c704898f0da225944f088c514761dc41c68367012d05ee0bd853f0f0a1bc4491893b098625920bdc17b0de2264c4c78077131105ee4c7898711da25dc29984b082cb167449f4121932e38243f38003132a1d6c4628a3b13262c944c740798d5a01e44ca40b98c22233a03cc0fb0d0a1a9c35681c100f21f9c3308e77000638243ad88cf10ee1e1c187880f1f221b2203cc0fb0cc239dc00181d500be07043e786ad0d4e1a142f587850a72382403c86f105b6275c0b2818f02f6248c090821b0172259451181e28243382449180031bb20a4c7ab89650eda048446588c511a21f2451d879f04520f041df81870fbe09320bdc933138e252c747897511fa098414a840b0ee2069c3cc817b0672086c4b042238a662aba105c76f1e563aca07dc00304161ab40e08e0900be1ac43e786af0d4e1a1411189cd138e26bc48c8e8f1dba18ec07d857f114628ec692877113460dfc57e89d681f70bf41cf8f891c7e03ec15e83dc8447017c491820b044636e435681c11c12017c35786a70d0a264c4c7834112121b4431d8cff12ca0bf47c48a6f101e3452111c0030d5a070470486a70d0a25fc4c9898f131224244bb86d119fe0b0c5e3896484171a1435381c100be1ab470483210446096c14787850416203c1e5824884b70c843c282230d5a0704704805f0d4e096c147c933138e252c48c8e8f0649096e35686a712fe088c0e08e0900be096c390872f125a31e46ae8f7e84b71ab435382230382382402f86850fce242473f875b18f2232c4628af514761dcc56d829505be28244d442238642017c35786a706fe088c12d83411c7e2f540cf425b86fe0c8435887cf0d5e1a9c7978e3f04b63b4c07d832e84b70a3c12d832c84470dfc190805f03821f3c35786ad0d4e1a14111880f0493275c1e88bd50681088e2fb80670cbe2ce4623840100160144194853f0f52382411182488653227c1ec83d10f0a28b2192c29505be08fa190c6a70d5a017c0e0868513260c8413083251c123ad44b286d1071a209448043218d4e1ab44c981c11c121a1419040b986fe29d405c4129825204320cfc19f07de311a184cad715d6258a141c8d511d224141738936842f06543848be71d2607420aec003132a26244a888ed12ca398c4c5405f8f9e1abc10b8d450dce0a0c17b8ad902ba0adc02f85e485070a0c10b86a50d5e35140e086ad0d4e1a1418289d70652025c184859d127a0e344b343758e721762184c3291c4a263c3688e0906123e12194ce0913260c864c786d10ee20c2646d8b45121207144b24305843606545ea8e9312710a0e10b86af0dce351435681c10d621a9c3428307056e1be43c2832f06fe36d44eb8e0904162652127c27f049d085e35681c11c121ac43e786af0d4e1a14352821702ba041c141836d060a1e1415b805f0bca09243f38e0900061d6c4628a3b06ba3ba2124c961138e246447e8f2d12960a6c747824885071a9410b873d0a5a01e43c38acf050627344d189c7135e2abc4c242838d4a085c3c38acf12fe1cf42a0807902fa14b4801800305061794680805f00da0adc19b876d11962a141848321102e0cea190cd0d133a26846588d0d04fe259a184c9ad121a23c44aa8969036225e210bc2db05ee263c79f821684473824797820b80063afc3f38a928347271c7bd8af70345070606b800d01ce192c0e083070ffd070635686a701ae1e1a073c0df12a2000c06b88690d5a035c353805501ce088c0e085090a89070635386ad01ae015411186b101be192c184868501ce262c0e0803b064214ec10583288447088c66e43299d823a74796877315ee3c5a105c9870b2a082a190c1c31c72196218cc8150f0d039e07386a701be0d02184c48b0dea155c1dd40e78d5a248c4ca80d713161a1435680df01ae1a9c7d988cf10ee231451d809d0f9e039c4a889930a123a8461a89870f0e1f644bb8397072a165420983b71995085e4a889931e5e24ec4c7874b05363c8a105c00312a2248c79783451de1035e2888a030416037c3e780d700aa192c2af82170dea394c1dd420b8d623c143e7850900aa192c18c8561091619dc2bb8b4d182e0c2429f81750076181c0a7820a863316a42d3855b042f00ec10b837c861300240e38abc852300ec37a8aa682bf022c180801d1846057c71142858ace1ef20eec637035e1fac406888711ae077466c8d3909960a12143ca9d1a6109de3a4842484e70dcc15b4269852a060c3dc424794e60a9a122c655085e29a431586cb0c010906180808b153e275a09bc137094508ee2178adf13ad08d641a883d0fe6)))) (q (q (q (ReplayFast.packedGroup 6 0xf8a02bc65f020205240bb877f0356015c0c08909132636e4377880f05b62594491893b071a0a541d08245131d0606407853b0cbe06ac2f386ef0efa006418a81db1316264c4c88909131e060457885e30c76185420784d30a5611bc7a382cd09ca13dc4fe832d10da181434285891a9d060646c88a7105618ec6cb835f17b2224c4b4892711e2166413f8b3d064a31044ed87110942106a02bc65f020205240d585e70dde1df43bf899703023a540da898b05da264c4b289911212248c4c388ed13122ba413f814704be15a446e88df00ae21dc3cf85cb188211ec1a58fc6830305243be89970cbe04040d585e70dde1dfc6dc89930f9a236c46f8b450f3e06044c5896512762424491838d05be09fc23d41818efa1dfc32f8101029206ac3778db9132e1f3446f879f11ae20cc46c8af50f9206044c941ab8daa1ab4436860316521a020c0c00312ca24ec4c889091246261c4c4838d05be0a54698838b04fe153c0c081ab19ae09920dac99713163a545b2876e82ef000c08089510efa21a20a4c10100061df406f845c8203197c084810111f20192080c65f005205241b9817715b204243038401056a0c1c15d806f0c0a1a1422385e712a21d2c7fd801900061df459c81db131e2b1c46c88db15ea2bc40808b451fce3f9414d81b5167a24020bbc65f005205240138ffb00320654226877d03be1dfc0bb8a7905ee15ec680853b1bed05de3be865f0212111c7fd8019040a05dc4a842058a76109c102444d8212197c0148447032a05241b98ffb00de3c7c7738195021225443be89d702ef0a4c3a58993205205da223c6d50d5a4024301897b080a100401c8d1f07c5111616b8d831a0106b632581ac88833c64503441392a23b04209443b8d5e1f3c1b6843980de3c7a209c345003d029e0a382ef014d0ff617b8095084104be097800487c719fc34084db091d0f0e1c38b4101e2237c47f879f18890e565e086fe86d3104c38843119ce20cb215cc9950572262c3c28310867b0e3406c8a9116b10c464c985e71b721bbc49d899112ca1a241c68b5911ae291c4f08ffb12450ae64c985e70b7a0ae4001899513122644165c68905090ae618c8054811b0bf4233836908522fdc61782d305aa023401d41e98d1207a20bac60702ea311a145c311203d09ee62a8a7a84bf0d9c51c85a4847f191413d869d15a9085e13f8908842b159c5b4858f1102233a104c9510dde1d7c5c383371e3e22220f7c64b0c05078e4c489930a5a14ec29e85390366078c4bb81ef0ea6382427880030b1e369c4388a4710661d7c3ad853504621a6c2a8854f01da0f8c1fe41ef91da1f644c989090d92191423241e38a72262a0ebc8df0f3e26020d9c53902b714246e641558dd619fa0a6c9cb15e622620a5c29b047d049e4c8828f121101fe21c8f270c6214e43be830d0f0a264c03f8fbb0146055400e843b00aa052c0a681a3022a01e428589d7032a0ad47588126829b0c340458a511b4610f439d414b8146015429c8fbb1e4e18c43be830d1326052c0458a510756368c58882091a020dfc002817902760ccc19b81d711be24244b2879f04fe0f0a0a5c05502960454070414b93ae065410d82171782078c37f411580063c8408a890912ca263c13f814b0b5e24ec79f8991071a3a8c34485490479052e49f89ab1ece221461f4115822a24dc4808945128e3c3c6af8b3c822b045475a838d08a23e0c0da41159e42075c2e988d90d122bd457889711386245417183d680ff10e4793877d0f0a01fc1658657048204540a5828a822b09047938539022a1bdc37a861f042a00ea0a5c2cb048210e479386570efa01fc06f8e0900061e144c9809d0b7a263434a8965121224ec4c4827f071a0b8c4ee81ef022a202c37b8337108d04564eb821b03662f9a03fc77d1e5210e4793830d0f0a25941208657003a000c03f893b05c6242203fc2410cae25443be89930a7201fc32e89c112862fc4473882b1eca2bd412f407f80fe09fc48c8901084a232c4628af51476097c15c407f85263b0404e85150b7a01fc19f814d067a056c12f8af5105623641e284cd072a04540a5425f8536333460f81a700da079406085d102a614ac30f825e80ff0efc4158829104e2bd45238819147610944a5829b183e1c1466c8845099a01fa21dc0551c1110e62de808e851f1a24147443384da3c42212c72d0d2a35a2211c5db131d108645c8d2b0096396c6a4424992fe09221f5c921084200e401a81c70976217c1f58c46884330dc490441f81e2247a209cb1f1a491046027804b017d10362b389eb0a2d102e7b28f06880f2bdc45542f1808e3402096cc7b05e20e7c53789e7009b01340968004809b013409680e4880716841c8877287f70c0445b43f78caa2c4a1f6c53b085e1e141028019061e337204ac2f703920b4c51a813301290f763228b66819b1a24066405784fe051c45688af10ee1e7c2e588791c960d2c02b43d98c962c32140c2ef001e29341408c391ad50f5e31d8a090e522bfa0afc53d02bd0f460be8d6a87431b4431d83a0879b2f6446c8a8515e2147468788a887970bfc2dc43af8e4e2a34298859517c90e9e80480c287430ba414a838d035e282401888110e4a23821cbce9113c10e3e29d8a5500321954217840d08d902262d680890a6d02360e4808c86cf0e445ce43258db2) (ReplayFast.packedGroup 6 0x2594212833f02a102560058f2880df360c0bd822a80c71e1400580630caa2002031c00b0efe3ca4183873d0a862c0c031800b0efe01bc46c8af5150a02ac37a80c3012a265c0df80df12a2261c2ca890f11e60b9c12d409591b22a14183873d0a5a02ec5028d830c56103c04a40c397ee275205dc99311ae291c4c58995131214d44c640ab860e1cf42a1852d1606189c314840f1b0628144cb80958a2e261a037c3070e7a150c3bf808d160601bc36586291b061082037c06f0edd023670480df1d8101be4cb80df12a20ff442281be80c7179c005877f060e3ca440a801900c6037c4a8808d0b163a7403788d7108a06fc04a89d51da2011c5fb83c9009228d421682b51af221f46ea8560811b179c377876f11ae2654037c307131a26444c9864d0be101a61bf89d480c7265c3f380891329002e001865f00ae005c00586ef057201a4183880f200601bc03187850fce3a544cb846111b2235c5428a47011a15ec0968d011bee01b479b85190412268a046c9970fce265474a800308c2236446b8a85148e264c5988f55128d018e00b8069060e203c037865f2006015c00582b90bce1bbc00187851b1e018c3f38e95132e21ac3b7840f089e236446b83e1150a291c28b8b69134501be32f8069002e0c1c801880f00ae002c15c805501be1e144a8806310d6103c4c3806f121223b47978bcf127501be4a0890f11e60a6c1c980ab05ce3fb2031c65f060e350c0ce8063036e023425986c680d3005c001806f00d10226001899317a62642034c057132a005c3c2800b0bce000c4c9899113120b2c4c5400b802e01a4001800b00df037c64489508017005c00580698cbe0c1c801806901f61814301819d080a10041b68439005501a632f83072006363c034886b0852113c21d81b680d3197c1838d43033a1e146c78063036e023422a8ec70dea305a031c65f060e400c202840106da00ac0378ee68017005c32f80030176205400582fd04761e1422e8a6f020234543578f888017005c40a80570cbe000c1f68c8912a2040459c87cf188e21ac200844f0016363c0318328802f197c041801700d2203c18a80890476052205dc65f014303ec080408980ae01a400b808300320224491899513262594093898e80d3020c00b82ed00ae000c03486ef0142037c4ca8923130e264c4b2834f1322262434480d7070902862f389511dba02ec4c9406980d2005c04180570cbe028402a80df01ce0ddc06181b700ce281443681932012101456f867f0056157c2aa844f0dee04341fb814f0521028600b834100ae38240348083002e197c59c8101188e1a1403c87cf0802002c02786c305220eac19a832f0cf20cdc0828c170272103c2c582ed0006264c4b289951212261c476827f0eba232c4688a850f3e145c28f80a1078d035e00188d7148e1d744ca4069802e020c02b8315159e1e1a00bc0830032015c32f800301e20a0c00b85e700d2015406f808912a20a4c5d388d911ae237c57a8a470f3e035c4b280db08b2252a06dc33f173e0efc13f891481af23ec4b989491fc62682034c0170dde197c02b80f101060064034808901c2264c484898f0c760452044c65f137101a602b8995132605d400b80570106197c07886ef0f9a235c523896500d22644484856311be1e7c46d8b4500321e1c29f85e70506000c13f8689173e071449d870f066e08a44c7838d09ca2b3c1e2846f027610b41ba85bb026e04c401a8331133e1c72034c0030bf5005e02b80170f0d00860e08a811409005e32f805701e202240418283003214fc0a58ec1002e06541218291006e00843158c170302173c29581a70d9601b4164893a8043197c0ca860501ae10bc59c40178cbe015c078814b0526254404180190a7e05dc0448acf050628144358429085e10b46ff801703460aec085819d005601a401d86f701b62d3433f81a70d0a261c01089af129625d414d8a2680430a0c0018965004205946f041a3856601bc3e78604821700640bb81a2802f000c19b82b10216181c30280170d0a1f3c08283750b163bc44ca41a385760674804802b10c217542eb810c8297197c04180190a7e05dc02b80f10112037c6a2830510d6275c207842900a2052a0bbc4fd080a11c20a5ce091a8a3df419781cd06fe37cc365877111b22a140a581758f6a261a0a5c98711da24ec03a851e81e3291453c408981f6197c3028603033a06540a58405005610040f580891a8a2012044c0830506015c07d865f0c0a180c0ce819502960154704801912a202240d1829301e219fc00186cb09be13547b7846f0a7e37320a5c05512f6256a044c95100aa38241008c711c0e08ac14181a3052603c4044899281e3241449b896f0ae6052a044ce09067e242413f844b1f1a08e2041cffb00ae0ae432f81770632020c27d8221093a10b437a84e2810705dc6dc805701120ae44c9865f01062d340ba8003036a254476e8dd9052603c420f8ef311fe246c13f8859116106d606f8b3912f633ac0e6408382ee197c6dc80570572022418c8181085222dc16d89930a86000c36586f70076054c0da80df010506d64a88edd0177107c77983c281072ce40258c470106114c05d418190d618ac60b885f14ba322c59c40898572197c3c38cc7085e022437a8e6e82ef015c15c865f029303ec02a81018c0a180c43684050802)) (q (ReplayFast.packedGroup 6 0x94e1bf8a6a83cb275c10d89a68393138465185b682df275c0e4821b03ca0c4208ec34f050e0a540b740ff85f60232026c32d066a0dac02640eb84ce09ac361832d01fe0b62020c339052e20ac41487c910320aa418e8ed504a6047402080eb14a50966140882c83b31d245a589d9069e076415285510a9e064407584c9003d092e49182f5130d090e34d849e841b15b42b589cb0da2236446b88db15e2291c40c8833168a09e40d48a1b0f4e03243f9884b0f16154c1508c1d041a11f43ac84bf0e1508fe03b8220803f3314462881f0e7e1dcc1c8834f04121f4c2a88231003e0a6406742398e7e01dc3a98965069e1cbc1e5822380aa23b449d835d1b31071e3a98a0f15e2236c0e3870281eb28e45ef407792ca01544c7823900ee03d449d8f3f071a0a1a07ac96500ee24244c4873f0546088c318865b0cbe264c1a0801d0da20a3c67f80f513221a142a0807f06022ce420883ef07ea1102111c9890f42087407ac8ed05461c0400589770446024c4c3407793121e044c980f5127601dc37840f58e5e0e3407a42398ea608de3c08f28837f12741f840d781ae28140e4822a8187195c6fe81bf0185054e03c81c48183054c04380c0846b295401741d18a7e29543c0802e838b275c10d87090cfe09ac0e8405380a6071208dca3b103e1dcc3b782590a9e154408d84c90739078e02a82f70ea600bc0f1801d14f219ac3c383cf03f9070602a80df038108c602080eb019d08be186800482f3384c313862b02f21b2c37a8dbb08620e8a116c17910410416284805500a604120e9c09b168610141b641c18382074c76d81ee8197032c2a2811684530d2460a422793160d7444a8aa4844b192c1f542218efa2652104c40304b2276a103c407183d08160f5882083ff21cc4378a8514762f7c058c0b11a4907ee3c182f9001506d631985db10ba1ec4395822f110e22941b08eab0f7e2f6c15e827d0369077e131899e83b70e3c5818d3b03b5074e0e083a6838f1a243a1889711962cac2a4875a81ff03fc02641c58336195c51e82070c0e118c05941bf890e394a01fc00f07061f1c01f41b786122b5c48341b58e9a1b3459581d318b21c3411a824a835f1b441eb41a383061cb414a82df054e201c52d86a103b90676396869504fe33f2068c33706ca08b45df4005856e0ad46c6833301a2012407e800501ca1e920cac77d1c11061e396869e824b08fc5de8346804b0c1c40787830efe19840cd8e7700360f4c0ff861905122d0c2768025064102ce092819b16de061c00d80b31b29064e6dc853d0de2057a0c7cce7050e1dc40d386cb1be9061e0cd8661061607ec0ff825d040e348456c83428153038c3bd8016814f2a1462f403f828e0bbc053803f015106064e389b311ee244c1d2896e812f025c1af417b835e0592082c91f12360414492407591e626644a080750ce905de694847a82d305a432088ba82d3245c31b89c482cb2a9457b8ccc82170b5c16a81a7021505263c987d681db25b41d789b0817701d4273853101763422073cd5910ba28bc1cd885710e2235c42180e681772a140a440239066291c00187e716621d6c3af85510a9e1a7434d80ed07ca131c01180ba82ab2fac2c1414f8006184a08ac9971f0a236457a8a8502a201b40018a2f1ea6264c0a78017084604520a8c965071a26f20a7c313046d052e401898e82170dfc085414990ca232c46c85510a9e2b241ac40f585ba03d457a8014826f04244914131937e1dec4e0412791da2a8c4914115937625b448883a11255042e3bc8d7c820b0ebc471410186b60e8a078c68309b22082077c93b12a20d7456440e784b22e8458d40e18e86159c309875f0a9e1544118849b01da227206dc29d151d036617b83fd05e1035e21e83b104da089a068c035006e0c4449c40c38c4e3f741f888be8177213c23e40ab91ae291c4b289e31319026e0cd82b4812b39a4317405d93ae0fcc21b84d710f60172035c4af0f0d01661878bc8807b0b8480d8ac8805b0254016806b148e262c01e8f41179500f6523872f0e8a0d143af8d930d0a27942b7805514b60a5c1518317131a192c302817d16e20ab43c1899313de143c1a08793031e1f14167803d00b20b8449d40958f0a00b6016896480d700b45238745068a1cbc4b287530ebe1e143f3402d9032291c3a2872f052e20ec1c3868513ee0804016806b0bd63d940aa898f0bb62172035ca47107600b4380872f052e20641c38c9d198a129453e80ef0f5e226c35189f70cde1d14397829710b900b65238cc510320e1c53e80ef107612944fb872f052e327452d8745068a01ac02087af0f561e9c3f087f70f861f444c989e3005a2dc41758058805b05a40c38cc501de0e1c4c980d9184a0894413802d0db228ec068854b11a501ae39782a9055a0ba40b489930f5e278c04a400780d6001c7c782d4812b1f840c3408d985e3dac16a406380120f8a017c0630f0e264c04a800b04de0e3c00c80630caa03c429f809b0d96179c314802f01be28141d68b57038e394c14883790abe156c23885d7027100be04a800b04de0e3c031865501e216f4046843f12ca265448489871312263449d802f071a342a04dc095001609bc1c780630caa03c42de808d087e2654055809b12ca24244c3802f131902ae4ca8283011a037c4a88293158e235c46f8a470f3e) (ReplayFast.packedGroup 6 0x6c4b282fd1c6e001c676878300f23ca2003c0df003e013459c801912ca0bf453780511f1e0fcc1fa8891073e04b400d8783116e03fc734801d182e19f445f8fb10966001c27181590b65014600c899512ca0bf453780df009a05d44c4874300060afc18b8d151cda0cdc3c287e7023623143af404d8032037c02689651a0a014409680bc809b0064026878100ae0bdc0e8807f00ce07f47944067809a00644ca85390f02007c02b81d100fe264c00d890905ee333c13f80df13121d0c001816f1b1e34ac4c68d8d0d2a034202bc3b7124608fc120823b012501361db8019132a007c00d890901be26243a180030fce0d7402b892305d2331446288d11476207c3cf81d9009a05f444689930246263202bc019132a006c17b8787058e015c29e85230889015e00c899500361e1c16382f7003e29b453c815f0cb61c6c38c84451b12011a026c965131624240c5834f131a064c128401f803600644ca890901be26243a1801f009a0edc02b878100ce005c11d8f2880e701dc491406792ee264400189930bce01fc344864504fe23b45758cff177e229c49183370fda0bdc1e882b480af26544c487e706ba26440018bd31326015c11d853b0cca3e9c53c8d810321015e4c583b70e86000c0af8f9111da051c58b85c7069e21bc4918a3b058e0d7c4c7404d8032265400f80df131225943c28d05009a014617e823b101e3e7a026c8ed131626440018977009a264c3448214803f0c5c06f801b0032007c4ca8175132224240288923025a1e044b2802f132609fc4bb86890c8a0f52028c31701be262400d8019132a007c4c389910e861e044c98689070a235c52389e11935007e4ca8175132224244c480030fce262c044804d003e248c17b82c7131e3e9c1af8de3032223644c68337150a196c8018ee71ea615ec6808f37173237da026c78312c9007e3a18cc5069e0ba446281911476207c370801f0aa2153c0ec8209018e11e40bf878c80331d4c110898b00e600643bd85e70dde1dfc084801b168e261c06f87530442265c3bd801b04be015c3b7898f12ee029c46c402781be2ce200cc0df00e61dfc084877b003626240458019004e264c21f898f130e02a446c89ca804f1d4c110877b01be262461a804d06fe009c4c3802b17c63a7a026c77b0ea6088406f8c311312261c3a48c35156201b416c81a7131a264c0a6898e804f1d4c11080df06fe265c1ff87768033009c04580df00e61d4c110877f13122ce402685b30e9201441fd8e9500ce1b2c00c806d1562261a00cc77f0ea6088401380df00e62ce402685b3011601441fd80670dea006c00c877b05aa0b6431287391e8d019e6f28627154e10a406e804f065e04e41b5816280a31d4c11080df16721dfc3bd801b1312265c2d9898d00a20c044c9898b12ca2424193897680a3023416a404d81be01cc0138753044226241bf83ab0752128c14886f5186a189c2078987005703d4685402780e6013400d8655003a037c59c875304421dfc084877b13121cdc39a89970b661d2404682d705aa1884311837f0756298c1098cc9130e019c0b08d0b11ae20cc01389e9180600aa013c02706d6141c271847307ea153c02885630219023661a804f07e60fd40568087012a39a4168867d011a1acc76f40ad80da1d244c38d151bee2ac409986cb065e27fc33e404d8036037c0398b39009a1cdc680404d81be01cc59c80ad0e6e006c06f804d05a608640e740ad81be26243a480730ea608843bd808b003619ac21f877f02120dfc75f88d91326263c054c9651212248c4c689870306095a045c0730212006c06f8b3903561ab439b864b19da0b5c02783f507de2cd2039c77f00e60424054820e80e71dfc084877b003617d4039853b04761d4c11081090ef6006c06f808b0ef607944eb8d891ce203ac37f408b8d6a27fc0d289d70a16086c7e08bd51ce20b44215852b039203c2039c109041d006e167898f00361d4c110898b0212248c3bd89930efe259415582ff01be26243a4835d0da21dbc46c88db11be2bc45a2879f00e62f2439e8bc5131a18c44bb81f502162b5c75681a70d0a261c169876b01160dfc19b8f1280e71d4c110835d0ef6264c4c786d113121d243b788dd10ee262c17f852d0e6a01cc5e18e770fb22b0c47640738ea608841ae877b1326263c36889890e921dbc46f879f11ba21dc46d8b4511b22a144c582ff1ea6261c750859b156223b40368073028e0bac0a182d5195e171c1bf817680370bfc0568489132a004405687811316037c3f3801b131a25944c4874305fe000c18b898f06ba16e429680b3028a061c3af876306a627d412588d911ba2a1443b85c7028e23b47cb8b991ea5092e2cf8208828b232c46288cf150a28ec43b87730b8e0dfc0a382d511da01b4686824a81671d0c1a78b4b03222c5c46286e5028a28ec00f83b90ee502b600d8011015a0bfc0598f29022e195c2ae87a1014902ce0088786803702b4008801b01be0d74131401b8de2265429f8781003602cc49142638de214b44ca801112ca098c33080df13121d0c17f80030fce262c3c38191162e12e436581471f4e23b466080791732290a00dc6610de20bfc3d0853f0f0201dc00d855c84c70cdc1a78571124508ee32a823a84bf04243bd864b0972015c1078b39033d09765788515014e1b0212dc34d0551))) (q (q (ReplayFast.packedGroup 6 0x2bd457881af043900d6004822112461e1403b4031800a01e4004822100222dfc039400580121df411b8007127600241108005002225941c680df032a195c0188923050e069c6fe86cb165a1dc40558992806300240088007127625941c680df13120c2c69f81850a5a007e2a08155130d00160048221131a037c0ca877d000e24ec484801f131e1e044c9878512ca0e340c582e3033a248c19b802f000a010c39b8027009a008e0e68706803f214c004c0df1312000c003893b001226543a18031076e0044484801f0046263402485db1246223414a82df0b7e068c1aa885d03b9008e00f803100461b445e54023801226540188011000e007c79f860d01be26243a1866d06ba1dbc46c88d7150a2bc45238833006a00ec318865b0c36008c4c9403b8062004400f860d01f6001c0e280df0516028405e403586ba17ac4c5898900063d4c07087010015007e0048995006200444c580df0fce26240018007131e0d7400f864b02f200d436586f50dd60a140c88fa100161a1419b8bd503de275c76640358c962d3432381df1bfe1a0a00fc0df001226544c7835d131626243a1898d006a007c6c48c0d0d0a006446b40358006013a00fc009132a263c4c680070062004401d8035039a275c4c38f6101be242449d804912460b7c14a888d076e262c4c487430fce19b418b824706aa0d5c0258655102a18a474a86cb003d013e36586eb1ba20a1201dc9d7001226540278977006200444c580df13121d0c3f38003000e3d844c3803b043233441be868508e6295a01dc03b039a1bd41dd862f0ca2103c59b8992809f037c32a8291009b0864668836f06f9012e4c3898b0e86000c4bb8c3501ce17842ef804b07320e6c079887110de291c29a86e880971d0c3b9858311b2235c03e8af5150a291c0c3851a809300c400880df06b61ff478f8d8d06660cb4080804901fa039409787a4806300244ca89651316037c4c487430fce000c336800712760c5c1ae8d751516236446b8a85148e20cc3af8b4b066e0d441a9892300622ce44c385510a9e02ec062849b11da0cbc7be87a7061a0ecc3e8884b056e043c3d280cf07be01ec23e84c70a3d00c6004899501be1f9c4c4874312ca001c49d835d1516235c5238b4b1246000c3af833711ba21dc4c58787058e00c40218f9715c623b42968b008087037c11780848063001c2b88152801300c400489d6806300c43bf81090ef6037c4c480071276012c02185630ed60cdc3a48965071a2a2c4c988df0f3e00e46358217077d00e64c487491276259454588df0f3e236457a87c9071a000c01c892900ea123414a8b0b05ba045418981a702fa0efc32b8dca807307544c4898712761d244b28a8b11b22a1457a815100f601f446f879f0f92000c4918beb052a2c2c16e82771b223a8401c816b04aa30d40194043826e012c06f89890006001c49d831716f61d2414a82dd151604d413b8afb11b2235c0b887c9106615442a7804302320fa43c887d50462096c067404b81be265a01cc60d1312000c02687490466235c7c240318efe27fc00380310cf2040a018c00913fe27a44eb877f02121dec06f8007009600e40f580311009012e3b289e913fe002402782190076035402b832f009604a202bc77f02121dec06f800713ae00c61ef8989127600c43d6804c806324ec018840f085230d44c38ad1005501364cb89890e9224ec08a8f851d2a07e446c8af5150a263c4c3804d0a321074509404f81be20841fa86828063336c313400981be001c004821b006227fc4f48bd5060603543bf8ce9040900c606f8b39043604243bd8989000e24ec0318d411b12269c3bf897b094e1b2c3a4804f0b1e24a44b5808f052a0e3416e853b048a00c41ca83b503e62f0a027c0df1312086c3a48d4108e6269c6c48b3902121dec60688d71066264c2a980c511063adc73584330dfe013c05e853b0b0d013e29e81110a5610bc038404d999a0b145668966803f163c3a48d2511ba1efc2a7855110ee2ac42e385c501d2303c24b8148803726543bd8169026226ec31d89108033291c0a7400781be0c5c00c804d000e015c00f801b00ce248a00dc01f00ae037c0268b3900360bdc2bd84451bee013a033c995131e0edc0ba8989000601dc3f3898b1d2a02ca00fc0570032265400383b701be007c0268b3902ea19b400d89890e86000c30680670e020b1c37581f10ca2248c6f28627069e0a342f98dff0cfa1a144f08ef1118a0e4437487810fcd019e1db899512121d0c4c9806705ee248c043818b0113005c4c64067932a1d0c4c9806711da0edc4c389090e7a14b43c3853f12ee021c1fe828110b6236c058866280cf195432583fd010d015e00c8995000e0edc06f801f009a2ce44c38175003624244c4874300060c0402b88b712ee019c4c9827f0c8a021c0dc864b131a001434a833701a21d7419188cb119a29445428b4500da147c1ee84430a31021e484892303162634325819e80cf1d0c1638c570f021944491852d1316314c207840c80af0c0400c8995000e037c00f804d1672261c0ba801b121226243a18d0100da021c7c783f507de01445cc8e3303e203dc33e898d1552068434286a9072e041c4914051932a263c1db89090e86264c794827f13961b4431d801711b20da45588977150a110c28f400781be007c0268b390032) (ReplayFast.packedGroup 6 0x24ec08b80a5157500461758c1f013e1b8a003c221000a25444b28909000e248c016882919860872003c221121200144a88965067e0e1c00187450ea60a8c00381d112ee004447682ef001e1e044c9819d04fe1aac32281b1131a0efc4158829105a1fb45238b4515de293c5cf824302ce26440c481c10fc226242b687ae80231e0403f4007844224244b28003000a25443a28753130e001c16d82e305de24ec47687a10a8218c43c08993005e020400e89910182004402a898f131205d41068dde802308843c08993000a25444b2833f070e000c05180d7131a05d434a8ef0800f08844c38909000a25444b2833f070e1d143a98007127600444768015058e264c017819d04fe25dc4c683bf1fe6192c12c40158442259448480071276004417b89870ea60154222898902ea01b43c08050802308844c3800512a20cfc1c387450f4218c43c08993033a09fc040898d077e26440518021104e263c4c48a3b1395001e110800512a2259419f83870e8a001c3c08993033a219c4c680a3131d001e14d82bf130e259419f838700061d147b188ed101a2bd45238819105623646b48a4f193a13341b38006801300144a8893b053634b460f8c611091001e2528140800b001c4b28785000a1e0c0038964800b001c4b2877f132a0014377801100123d8423088d7148e001437780df132200c44c44007876e00240038011000a1bbc49d838d002a2654110877b00ca042475f88d915ea054400c811517d5006600a89950212001c3d6893a802b001c49d838d003e236457a8a85003200147b28753000e24ec1c680110012000c06f8991131e05d400a86891246264c01d87811ea500ee00280091f4e037c00880070f023fec74a80b68033001c49d838d0032007e00480051df5006600188d7148e001c49d838d001200440028b69101603e41a880df1f4e26244c889870b5e08f42b584791ab2036c3d54011800a006400f877b132a3d9400480070022000c06f8fa7131226341428bc71645007e00f80110032002400280071d75007e3bf801900123ca2008c0190012004400f82210a7201dc3a9892315c63ca200fc01112ca00644c68009131e00144c880df1312000c37780071276262c01d85e71326026400f843f0a76295449182950369007e00289930132179c4c5898d0012263c06f8989000625dc31a801f12460b0c084899480770064002800712761dec4ca8f651ae9007e003893b052a2634004898f12ee18d4002800316f21bbc2f389930fb2026455040198032004400c8783003e006406f8989001200143778007127626444c78909132635544438a47176200c64c9898b000607a200fc7850033037c4c4800300120014003893b003200c400f82210f0226444c785af1212264c7d3897f038e2bfa00fc0310032007a018c0310006002400286ef000e038c1bd89951246259403b834f044500660188009000e14ec00c80e306f6265411c89228033203c16d803101be26240018009000a1bbc003893b062a04240e889950fce26444c78909131625947d3801906ba0d7c0bd86930322235c14e829f06a620cc55f854e806300c42fb8042806300ec0184043807614f47dd80df000e24ec7fd8035132a1f9c484892312ca0a54179403b8a7a3eec3c08785010601fa01ac77b001500c629e8fbb003f001c004898f1e7e24244bb8009131e18f4002899101be0d7475140198b1e006460d400981be262400180050dde001c49d89910012259400f899504421dec084898b0bce248c14a82dd06ba2a9409a816511b6069c5a28031006a26342ee8276806b262c0718b33130e2fac2078ea1186a17ba018c9930bce25944848b470016066200fc75300122594002899101be262400186ef000e24ec00f898b0fce0d745528bd311ae264c52384af1696248a00fc007127600244b280df1312007c3c08007127600244b2838d006200144c885e713262d64344833d11b6248c5a28d3f099d00c601a803112461d4c004896501be262400286ef000e24ec3c0898b0fce2d2c4628a3b154900d6003893b0062248c0048965000a26442f3833d132500c601889090ea600244b280df1312001c49d8d3f003e01aa018c00903aa00c449182c713261914320808912ed00c60ea800912ca00144c886ef000e24ec15180310d1e22346d987c911963a32018c00912ca001c49d800513221bbc4c6838d19ce063c66f899280131e0c003800900461e144bb898b002224244c98645000a264406f8989008a2ec2013c0030efe1e144ca82c31315008e32a878305160fb2004c783000e24ec00880090046248c14a8909000a264437789930932002c4c64023821212bc0174009930e00444848005132225dc0048109095e26544c980cd178d00264bb800712760044484800513221bbc4918295044a26342ee8643093209a42058992800b00243c28009000a00c43c0822101be06543be8989000e24ec4b2838d003e363c16d8023002e08d464a8923024e0a5412289868047002400280310f02192c011807f0a16289409080bc8047001401880071276037c4c48009003e363c16d838d0442192c026860d0bd6000c4c380271a16236446f87c90f3e0474491830b0045007e1c6852d0a72007a018c005000e24ec00480df032a263c0188909006a054c0ba878512ca0e341718a8b11b2)) (q (ReplayFast.packedGroup 6 0x2d4400c401d80360bdc2a380210dde004c003800512a229545e1899112ca2634008852d130e265c3bd8fa715620f344c983871afe01b43078e828037151c01086ef0026001c002801b061629545e188ed0a5a265c02d401b921200144a88b75050600144a8893b0536151c010801314122044507801d16f21d4c3bd85e700362bfa010c013003e00144a88021000601544c48751005624ec14d80430ef6011c0188049131e2594476899316ea052c6ad89870a7629544848f091fad0126010802b1ce9011e010801f1e9a004c02a802b00861dec49d8989000e259447689931e16051c11340439cea0072015c00512a2004c02a89890ea2000c010801f000e00ac7a680430ef626543f3896511da0cfc0a3858f162d010e0158013004200fe02a8989003e001c00289510b1e3d343a8896511da264c1c3814716d629943b9402b85ee00144a8801300aa26243a88021000e00443bd802b006200fc4cb820b11b22bc4021806d147e069c4c6898f1132264a021c8d9150a3a546868986807f015459c80d88063001432f84468057008400982f7000a2f0c4078445012201bc02340118006001c0028951132a1f9c4b2833f149e23443cf801117862c0c3328bcc8023000c003800512a2259452788cf10ee007c47681471d2a3d842e34009932a007c4c48567002600144a880071ec2060400488d7148e00ac296873d0cb600443968a4f1f7e14c44b3402b91be1e7c46e887711b22a142b386f30b1a0cec4758c2112c5002600289510e8a004c00382db06160bdc00a82931ec2002457b8b088043007c003800512a200847fd81c1000626242c780310042004c02f8b7f1ff6007c00289510ef6264c4c786d10085008600289510026007c01080551312163c015893b000600ee0a587ba8057007c00980551312163c7508007000a25440f6800300561dec018c9950fce1dd2015c007003e163c00289510e960ffc1054021861a004c0038005004200ac02a89970062012c59c89e919da15ec7fb822a8063001c0028951132a1f9c00187748057008400289510e96001c009802b132a3d8458488d7148e000c02a89650fce293a015c00500260084003877b132601544cb802a80430014003830d0026007c0f68021132601544c4858f00573cf44c74013803e001401f877b002600c436585e70092195c015864b061a0904284829313122fec2c78c0911ae206401d8e1900970184139403b800a254449d829b0402363418e8337056900ae01f801300620124365877b0bce331c0f38657005600ea024c6cb0ef6179c663800517ba087c31484350a1208b402e4031802600fc3bd80070062192c79381db027e275a022c01f000a2544021c037132500c601f877b0062264a01dcf35007d00c6009801f000a2544018826f022200de4b2897702ae2422018c01300620c2c0c2403180260e3c015c01f0a1226242c7836280530b940a38a8b11b2237446f8af510ee1e7c5f985cb195e0e243e084e905810076003800512a22dd40ae4013930e00fc28a8007003a1dec009864b005200dc2a2841906e600c404d800a80271dec4c98515000e007474a80131312007c2ca800512a200ac4768965025624ec17b8197049e242201bc0310e7900ae28a8007003a007c2ca85451a7e0d8a00ec0070a2a09bc61a877b13260c3400989890006007c2ca800512a2007449d829317f21eec015858311b2235c46e83e7081e01b403d807d15ea206443b8b6b027600ec31581a71b6e00dc45a84bd12ca0ef402184ef0aca345a021c29b0ea21c1418e81730f22032410187b6806f0c3413780131312001c28a8c35000a0074149858300da007c2ca877b132625445fc88dd10ee2dac09d803b11ae206446c8af50056103c49d83ad0b6600da01dc65710a100de09d800512a21c1c31381a70dea36ec6db8139018a1c141de8964803b001c28a826f186a0c343bd800512a2004c4c4875116720b3c00e80370bce349455888d900da2a1451a8a5117be072c21e83b1081e3f6c39a88b4806f0b3c137830d000a06b445c80610f4a27a41fa81e120120dc456c40138a2a00142578031002609bc01b803b00ca0b3c12680d7003a1cd47ed867a806f12bc0038787003e16540028951000e2fe446d8b4511b22a1428a801304de30d4257803100ca0f6450280d30a1e145c28c8409081e01b450e801d1556010c39a8cc9017e00dc030850513d23192021ca05143a0194069899304de001c00f873d0e0e2ae45ee86270b4606dc37a80b50d0a2cba009c031003e165400289511a5e004c5fc403f895e00ee00387868027236457a8515000a004a018c01f0a2a00144a882db061a0bdc49d8beb040d0086003877b002a14ec536401f800e262a00cc00512a20e1c7254015931e1dec4ca8515000e00144a8800312ca262c484805512ee202431e8a4f1196233c46887cb15ea2d8443b879f170624ec0af88ed1f220bbc0078449023e00fa008c96d1362244447a87fb0749001e1108753000a25440018965070e0cfc00380111246005416380531a7e264c4c685390a7e1a546f38ef10d96179c0618174802b01544c78989002a14b429c853f130e25dc20b802a802b08843a9878116de3ca2008c00712ca08fc008818d11d90046110800512a200b4414880d0cae0cfc1c3809d05d60efc1e082710022) (q (ReplayFast.packedGroup 6 0x2654003898d0d2a262c01080b904c1002e0078993132a001c4c68695002a262c01080051e5209042848261152203ba003c00f13260054001800b001200040028013132a262c0068f27004a18c4325890900aa263c0f1898906ba1b44077802711b2235c34d8af10352001a006c9930026265400a8009087e1f644c5800b186a261c35d898f001a26240e086a513220334484400f80021e0c0008bb1002a002421f87d9132623b44c58f910006002c0028951001e2624364821510e621c434a869d0d362d84523898d160e1eac35283db121219145fe400f802a002421f87d9132623b44c58f91000600040058307000a254402a801111b2235c46d88dd16c2291c5a28877176e14247b089870a8a172c69f873d027a2424318800f193209d45bb401180aa142400a800100160c1c004843f004200144a88f610a8a2b243b98d3f1b1e01a449d400b802a00043bf80110006002c004843f000a25444ca8923005a21c400b8c350d920d042418210802f00144a88995124600b4438880d052e262c0088009087e1f640058001002e0444065815b1f2223b449d85cd05c2307c04f8412802f006c008c783000100360ff8da68017015400580010a5a005c02c87830035002e00580011762248c0028951005a21c42de8009087e00043c186c8801700544c5400992ee00040048011127600343c1800a801b00144a8839300021e142fb830f1792203c2968f61130e23b45f58583007a262449181d300190046000865f000a254417e81fb0f061dfc4078055001626544c48987131e264c4e588d71c4e00b449140098022002400bc0010f062002004c00105fa19543bf8009015e12e4017400980021dfc4ca8015131600244c38021000a25444918ecf005a070c46b8253156900563c2800080230024000893b00221e144c3800512a200047b0898b1156236454288150375004e3bf8000802324ec000880100120154001800512a21e044cb803a801300043c180010012008c400400980021dfc11d8f9e800f159c4198a47004200144a88a1b055e154418d8233019100064b2800112760054002895106720e0400e801900123764008801f000e008400b87310026206c41588d9063a32e475f8a6b1682080447784830d96179c5ee8313116e06fc34140138032261c00a800512a2007c00c8013000224ec00a82dd000a25441c0801f00220ce445588df0f3e0efc13887c9002e1cc45b88af5001237646668595034e05f400e8019000e0c4c0fb865700aa00e200bc017000224ec00f8011002a0b74002895106720e0400e81d5003200246ec80070042266c4df8e9901da22ac1038afb11ea236446b88df00fa01ec54288190f3e0c7412a816d1d4225f429780330da2097200bc001127600144a88017159200a446c40178032005a014c0011276005416e8009000a376457a8ccd034e1f24015895106720e0400e8019000e0084564831f11be00a43cf8d108057000449d801f002a0b74002895106720e0400e80190012376401085951156236446f8afb0f921e7c0d383bf04e2004c014c661000a254418981f7000605f45b84021800a1d2c4a8401d8006008200cc009000e00144a8800310d2006400e860d00aa000433080e31cee010a00cc00512a20074306805513121d44000893b000600640048dd90022007c003803f10d2163c4c98b090da2236446b8e7715ea2bc440c82330c62052c30b861512ee25944918415141900764c78003003a00860048007000a117200ec019001200140008dd91276004400f800712a20a4c088899303f23d343a58003124625944bb898111da0ce44178147005209ec3cc88770d2201045a04019800a001c0048951000621a475280190012001c0028951000621a4334842f13a500660088005000e002400089510526007c02a89890b1e075c77240018002002400c843f041d006e0028340803300040088009000a25dc29d8bc5068100060088009000e00144a8800100aa26243a880191326261c4cb801b12ee36e4750832a8037263c002895100aa26243a8801f0a5e2cfa000c007002a000c0028951059e000200cc015003e00144a8801392ca261c476833900250056004892280271d2c1c38c2c8023001c3bd8995000a2544004801f12462594016838711ae323c64089890a123d82004c01f000e00144a8801300120c34008877b1732265400180550fce263c4bb8965149e26244658a850b1a261c7cb80148023004c02a898900120c340088ea10bd200842f38993003e00144a88965131a0264484858f07f1004601085e70012264c009801f000e00144a880551312263c4bb89910b5e18e40088f27006e025c3308098802325dc61a8987132e30a2004c013002200fc00c80090026001c00289510ef62b8c4ca81b3000601544b2835d1bbd00660048011000e00642a28ae28033004c008803e802f001c7b040098026008400880170032005400380050dde3d8450c800d0011006600b80110042004c0028248802f00843bd85e700221dec02240118026006400d801705ee015401a80108037006432f80130616026c0cd80550c16004200bc0190546007c00b877b020a010a00bc01700330064009898e8033006c00c89888037004c02a40198a8e006c00e82f70042007c4c8896511da263448480110ef6179c4c986871756) (ReplayFast.packedGroup 2 0x43c180010efe26540058987002a3d84004843f186a264c003898d0d2a18fc3ec898b0006008400289510eaa1b6436b800d037a2424092800f10162edc0c3822916ee29ac46c88dd150a21dc2e581130a31003e0048021000a254446288cf147621dc3b98cb509d63052006c015001210fc0058c351326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h42 h59 h60 h63 h89 h106 h113 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R (R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123) u125 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1004,Z1722,Z2586⟩,⟨⟨(R Z500 u3 3),Z3778,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1184 u8 8),Z1881,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4033,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u124 Z1411 124),(R Z2060 u72 72),Z2859⟩,⟨⟨Z856,Z4108,Z856,Z856⟩,Z1535,(R Z2376 u106 106),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3602,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1054 u69 69),(R Z1769 u3 3),Z2627⟩,⟨⟨Z534,Z3824,Z534,Z534⟩,(R u57 Z1235 57),(R u6 Z1921 6),Z2771⟩,⟨⟨(R u7 Z706 7),Z4051,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1453,(R u105 Z2198 105),(R u57 Z2916 57)⟩,⟨⟨(R Z894 u66 66),Z4128,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1562,(R u63 Z2398 63),Z3341⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3651,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1100 70),Z1800,Z2660⟩,⟨⟨Z578,Z3866,Z578,Z578⟩,(R Z1344 u59 59),(R u7 Z1965 7),Z2800⟩,⟨⟨Z751,Z4069,Z751,Z751⟩,Z1486,(R u124 Z2268 124),(R u57 Z3110 57)⟩,⟨⟨Z931,Z4151,Z931,Z931⟩,(R Z1610 u64 64),Z2446,Z3413⟩⟩,⟨⟨⟨Z459,Z3733,Z459,Z459⟩,(R u71 Z1146 71),Z1839,(R u124 Z2688 124)⟩,⟨⟨Z625,Z4015,Z625,Z625⟩,Z1378,(R u71 Z2004 71),(R u63 Z2820 63)⟩,⟨⟨(R Z790 u72 72),Z4088,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1511,(R Z2326 u125 125),(R Z3182 u64 64)⟩,⟨Z976,(R u1 Z1644 1),(R u57 Z2497 57),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,(R (R Z1743 u66 66) u106 106),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z507,Z3787,Z507,Z507⟩,Z1200,Z1889,Z2755⟩,⟨⟨(R u70 Z677 70),(R (R Z4037 u42 42) u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u121 (R u105 Z2102 105) 121),Z2878⟩,⟨⟨(R Z870 u2 2),(R (R Z4114 u42 42) u106 106),(R Z870 u2 2),(R Z870 u2 2)⟩,Z1539,(R Z2381 u106 106),Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3615,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1069 6),Z1775,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z553,Z3829,Z553,Z553⟩,Z1292,(R u70 Z1938 70),Z2782⟩,⟨⟨(R u71 Z720 71),Z4055,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R u105 Z2211 105),(R u57 Z2927 57)⟩,⟨⟨Z902,Z4134,Z902,Z902⟩,Z1571,Z2412,Z3373⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3658,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),Z1824,Z2674⟩,⟨⟨Z590,Z3875,Z590,Z590⟩,(R Z1348 u59 59),(R u7 Z1974 7),Z2805⟩,⟨⟨(R Z760 u8 8),Z4073,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1491,Z2278,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z939,Z4158,Z939,Z939⟩,(R u128 Z1617 128),(R Z2459 u64 64),Z3432⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3746,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u71 Z1153 71),Z1847,(R u124 Z2693 124)⟩,⟨⟨(R u6 Z635 6),Z4019,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1386,Z2019,Z2829⟩,⟨⟨(R u1 Z798 1),Z4093,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,Z2333,(R u128 Z3200 128)⟩,⟨Z980,(R u1 Z1659 1),Z2511,Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3577,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1037,Z1749,Z2607⟩,⟨⟨Z519,Z3793,Z519,Z519⟩,(R Z1213 u72 72),(R Z1901 u69 69),Z2761⟩,⟨⟨(R u7 Z688 7),Z4041,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u124 Z1420 124),(R u121 (R u105 Z2109 105) 121),(R Z2884 u64 64)⟩,⟨⟨Z876,(R (R Z4118 u42 42) u106 106),Z876,Z876⟩,(R u63 Z1544 63),Z2386,Z3321⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3619,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1077 6),Z1784,Z2647⟩,⟨⟨Z559,Z3833,Z559,Z559⟩,Z1306,(R u70 Z1946 70),Z2786⟩,⟨⟨(R u71 Z727 71),Z4059,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2230,(R u57 Z2955 57)⟩,⟨⟨Z911,Z4140,Z911,Z911⟩,(R Z1584 u127 127),Z2421,Z3380⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3689,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1124 7),Z1828,(R u124 Z2678 124)⟩,⟨⟨(R Z602 u5 5),Z3879,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1365,(R u71 Z1991 71),(R u63 Z2811 63)⟩,⟨⟨Z771,(R (R Z4079 u42 42) u106 106),Z771,Z771⟩,Z1496,(R Z2299 u41 41),(R u57 Z3124 57)⟩,⟨(R Z949 u67 67),(R u128 Z1626 128),(R u128 Z2471 128),Z3441⟩⟩,⟨⟨⟨Z480,Z3759,Z480,Z480⟩,Z1163,Z1851,Z2721⟩,⟨⟨(R u6 Z644 6),Z4023,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1402,Z2028,Z2838⟩,⟨⟨(R u1 Z808 1),Z4097,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1525,Z2345,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z991,(R u65 Z1679 65),Z2563,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3591,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1045,Z1757,(R Z2618 u59 59)⟩,⟨⟨(R Z525 u67 67),Z3806,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1226 57),(R u6 Z1912 6),Z2766⟩,⟨⟨(R u7 Z697 7),Z4046,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1430,(R (R Z2193 u41 41) u59 59),(R u128 Z2890 128)⟩,⟨⟨Z884,Z4124,Z884,Z884⟩,(R u63 Z1552 63),(R u63 Z2392 63),Z3333⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3635,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),(R Z1795 u67 67),Z2653⟩,⟨⟨Z574,Z3840,Z574,Z574⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1951 70),Z2791⟩,⟨⟨Z735,Z4065,Z735,Z735⟩,Z1482,(R u124 Z2255 124),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z925,Z4145,Z925,Z925⟩,Z1593,(R Z2433 u127 127),Z3386⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3719,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u7 Z1130 7),Z1834,Z2683⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1999 71),(R u63 Z2815 63)⟩,⟨⟨Z784,Z4083,Z784,Z784⟩,Z1502,Z2311,Z3178⟩,⟨Z956,(R u128 Z1632 128),Z2483,Z3467⟩⟩,⟨⟨⟨Z487,Z3763,Z487,Z487⟩,Z1174,Z1869,Z2730⟩,⟨⟨(R u6 Z653 6),Z4027,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1406,Z2039,(R Z2853 u127 127)⟩,⟨⟨(R u65 Z830 65),Z4104,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1530,Z2358,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z1000,Z1705,Z2567,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3564,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1006,Z1725,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z501,Z3780,Z501,Z501⟩,(R Z1186 u8 8),Z1883,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4034,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R Z2061 u72 72),Z2860⟩,⟨⟨Z860,Z4109,Z860,Z860⟩,Z1536,(R Z2377 u106 106),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3610,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1060 6),(R Z1772 u3 3),Z2630⟩,⟨⟨Z541,Z3826,Z541,Z541⟩,Z1269,(R u6 Z1923 6),Z2776⟩,⟨⟨Z709,(R (R Z4052 u42 42) u106 106),Z709,Z709⟩,Z1456,(R u105 Z2200 105),(R u57 Z2918 57)⟩,⟨⟨(R Z896 u66 66),Z4130,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1563,(R u63 Z2399 63),Z3351⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3652,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),Z1804,Z2663⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,(R Z1345 u59 59),(R u7 Z1967 7),Z2801⟩,⟨⟨Z752,Z4070,Z752,Z752⟩,Z1487,(R u124 Z2269 124),(R u57 Z3111 57)⟩,⟨⟨Z933,Z4153,Z933,Z933⟩,(R Z1611 u64 64),Z2450,Z3415⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3735,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1148 71),Z1840,Z2689⟩,⟨⟨(R Z627 u69 69),Z4016,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1380,Z2005,(R u63 Z2821 63)⟩,⟨⟨(R Z791 u72 72),Z4090,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1512,Z2329,(R Z3184 u64 64)⟩,⟨Z977,(R u1 Z1647 1),(R u57 Z2499 57),Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3572,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1025 u5 5),(R (R Z1744 u66 66) u106 106),(R Z2593 u122 122)⟩,⟨⟨Z510,Z3789,Z510,Z510⟩,Z1207,Z1892,Z2756⟩,⟨⟨(R u70 Z679 70),Z4038,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u124 Z1416 124),(R u121 (R u105 Z2104 105) 121),(R Z2880 u64 64)⟩,⟨⟨Z872,(R (R Z4115 u42 42) u106 106),Z872,Z872⟩,Z1540,Z2382,Z3318⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3616,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1071 6),Z1777,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z554,Z3830,Z554,Z554⟩,Z1293,(R u70 Z1940 70),Z2783⟩,⟨⟨(R u71 Z721 71),Z4056,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1475 u89 89),(R Z2221 u123 123),(R (R u57 (R Z2929 u41 41) 57) u59 59)⟩,⟨⟨Z903,Z4135,Z903,Z903⟩,Z1572,Z2413,Z3375⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3661,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u7 Z1118 7),Z1825,(R u124 Z2675 124)⟩,⟨⟨Z596,Z3876,Z596,Z596⟩,Z1353,(R u7 Z1976 7),Z2806⟩,⟨⟨(R Z761 u8 8),Z4075,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1492,Z2280,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z942,Z4160,Z942,Z942⟩,(R u128 Z1620 128),(R Z2460 u64 64),Z3434⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3749,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u71 Z1155 71),Z1848,Z2696⟩,⟨⟨(R u6 Z638 6),Z4020,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,Z2022,Z2833⟩,⟨⟨(R u1 Z802 1),Z4094,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,Z2337,(R (R Z3209 u122 122) u125 125)⟩,⟨Z981,(R u65 Z1670 65),Z2541,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3578,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1039,Z1751,Z2613⟩,⟨⟨(R Z521 u67 67),Z3801,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1215 u72 72),(R Z1903 u69 69),Z2762⟩,⟨⟨(R u7 Z691 7),Z4042,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u124 Z1421 124),(R (R u105 Z2112 105) u106 106),(R Z2885 u64 64)⟩,⟨⟨Z878,(R (R Z4119 u42 42) u106 106),Z878,Z878⟩,(R u63 Z1547 63),Z2387,Z3327⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3620,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1086 70),Z1786,Z2648⟩,⟨⟨Z568,Z3835,Z568,Z568⟩,Z1309,(R u70 Z1947 70),Z2787⟩,⟨⟨(R u71 Z729 71),Z4061,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),Z2232,(R (R Z2972 u42 42) u60 60)⟩,⟨⟨Z913,Z4141,Z913,Z913⟩,(R Z1585 u127 127),(R Z2429 u127 127),Z3382⟩⟩,⟨⟨⟨Z421,Z3696,Z421,Z421⟩,(R u7 Z1126 7),Z1829,Z2680⟩,⟨⟨Z607,Z3880,Z607,Z607⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1993 71),Z2812⟩,⟨⟨Z772,Z4080,Z772,Z772⟩,Z1497,(R Z2302 u41 41),Z3158⟩,⟨(R Z950 u67 67),(R u128 Z1628 128),Z2474,Z3443⟩⟩,⟨⟨⟨Z481,Z3760,Z481,Z481⟩,Z1168,Z1852,Z2722⟩,⟨⟨(R u6 Z647 6),Z4024,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1403,(R Z2033 u8 8),Z2839⟩,⟨⟨(R u1 Z811 1),Z4098,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,(R Z2351 u42 42),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z992,(R u105 (R u65 Z1681 65) 105),Z2564,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3593,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1048,Z1760,(R Z2619 u59 59)⟩,⟨⟨(R Z526 u67 67),Z3816,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1229 57),(R u6 Z1915 6),Z2767⟩,⟨⟨(R u7 Z700 7),Z4048,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,(R (R Z2194 u41 41) u59 59),(R u128 Z2896 128)⟩,⟨⟨Z886,Z4125,Z886,Z886⟩,(R u63 Z1553 63),Z2393,Z3335⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3639,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1095 70),(R Z1796 u67 67),Z2654⟩,⟨⟨Z575,Z3849,Z575,Z575⟩,(R (R Z1320 u89 89) u122 122),Z1952,Z2792⟩,⟨⟨Z739,(R (R Z4066 u42 42) u106 106),Z739,Z739⟩,Z1483,(R u124 Z2257 124),(R u124 Z3098 124)⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,Z1595,(R Z2434 u127 127),Z3388⟩⟩,⟨⟨⟨Z448,Z3721,Z448,Z448⟩,(R u71 Z1139 71),Z1835,(R u124 Z2684 124)⟩,⟨⟨Z616,Z3884,Z616,Z616⟩,Z1375,(R u71 Z2000 71),(R u63 Z2817 63)⟩,⟨⟨(R Z786 u72 72),Z4084,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1508,(R u105 Z2313 105),(R Z3179 u64 64)⟩,⟨Z958,(R u128 Z1633 128),(R u57 Z2490 57),Z3472⟩⟩,⟨⟨⟨Z490,Z3769,Z490,Z490⟩,Z1176,(R Z1874 u5 5),Z2736⟩,⟨⟨(R u70 Z661 70),Z4028,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1407,Z2042,(R Z2854 u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4105,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,Z2359,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z1001,(R (R Z1715 u2 2) u42 42),Z2579,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1013,Z1731,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z503,Z3784,Z503,Z503⟩,(R Z1187 u8 8),Z1884,Z2753⟩,⟨⟨(R u70 Z673 70),Z4035,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R Z2062 u72 72),Z2862⟩,⟨⟨(R Z866 u2 2),Z4111,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1537,(R Z2378 u106 106),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1773,Z2639⟩,⟨⟨Z550,Z3827,Z550,Z550⟩,Z1290,(R u6 Z1925 6),Z2778⟩,⟨⟨(R u71 Z714 71),Z4053,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R u105 Z2207 105),(R u57 Z2923 57)⟩,⟨⟨(R Z897 u66 66),Z4132,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1565,(R u63 Z2401 63),Z3352⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3654,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u70 Z1103 70),Z1820,Z2666⟩,⟨⟨Z580,Z3873,Z580,Z580⟩,(R Z1346 u59 59),(R u7 Z1968 7),Z2802⟩,⟨⟨Z755,Z4071,Z755,Z755⟩,Z1488,(R Z2271 u106 106),(R u57 Z3112 57)⟩,⟨⟨Z935,Z4154,Z935,Z935⟩,(R Z1612 u64 64),(R Z2456 u64 64),Z3417⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3737,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u71 Z1150 71),Z1841,(R u124 Z2690 124)⟩,⟨⟨(R Z628 u69 69),Z4017,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1381,Z2011,(R u63 Z2823 63)⟩,⟨⟨Z792,(R (R Z4091 u42 42) u106 106),Z792,Z792⟩,Z1513,Z2331,(R u128 Z3198 128)⟩,⟨Z978,(R u1 Z1653 1),(R u57 Z2502 57),Z3500⟩⟩⟩,⟨⟨⟨⟨Z141,Z3574,Z141,Z141⟩,(R Z1027 u5 5),(R (R Z1745 u66 66) u106 106),Z2594⟩,⟨⟨Z512,Z3791,Z512,Z512⟩,(R Z1210 u72 72),Z1895,Z2757⟩,⟨⟨Z682,Z4039,Z682,Z682⟩,(R u124 Z1417 124),(R u121 (R u105 Z2106 105) 121),(R Z2881 u64 64)⟩,⟨⟨Z873,(R (R Z4116 u42 42) u106 106),Z873,Z873⟩,(R u63 Z1541 63),Z2383,Z3319⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3617,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),Z1778,(R Z2645 u123 123)⟩,⟨⟨Z555,Z3831,Z555,Z555⟩,Z1294,(R u70 Z1941 70),Z2784⟩,⟨⟨(R u71 Z723 71),Z4057,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),Z2223,(R u57 Z2951 57)⟩,⟨⟨Z905,Z4136,Z905,Z905⟩,(R Z1582 u127 127),Z2415,Z3376⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3663,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1826,Z2676⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,Z1354,(R u7 Z1978 7),Z2807⟩,⟨⟨Z766,Z4077,Z766,Z766⟩,Z1493,Z2285,(R u57 Z3122 57)⟩,⟨⟨(R Z945 u67 67),Z4163,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u128 Z1622 128),(R Z2461 u64 64),Z3437⟩⟩,⟨⟨⟨Z474,Z3756,Z474,Z474⟩,(R u71 Z1156 71),Z1849,Z2700⟩,⟨⟨(R u6 Z641 6),(R (R Z4021 u42 42) u106 106),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,Z2023,Z2835⟩,⟨⟨(R u1 Z804 1),Z4095,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,Z2339,(R u63 Z3231 63)⟩,⟨Z987,(R u65 Z1673 65),Z2560,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3579,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1041,Z1752,(R Z2615 u59 59)⟩,⟨⟨(R Z522 u67 67),Z3803,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1220 57),Z1905,Z2764⟩,⟨⟨(R u7 Z694 7),Z4043,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1422,Z2170,(R u128 Z2887 128)⟩,⟨⟨Z880,(R (R Z4121 u42 42) u106 106),Z880,Z880⟩,(R u63 Z1549 63),(R u63 Z2388 63),Z3328⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1089 70),Z1789,Z2650⟩,⟨⟨Z569,Z3837,Z569,Z569⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1949 70),Z2788⟩,⟨⟨(R u71 Z730 71),Z4063,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),Z2241,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z916,Z4142,Z916,Z916⟩,(R Z1586 u127 127),(R Z2431 u127 127),Z3384⟩⟩,⟨⟨⟨Z424,Z3716,Z424,Z424⟩,(R u7 Z1127 7),Z1830,(R u124 Z2681 124)⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1994 71),Z2813⟩,⟨⟨Z778,Z4081,Z778,Z778⟩,Z1499,(R u105 Z2307 105),Z3175⟩,⟨Z951,(R u128 Z1629 128),(R u128 Z2475 128),Z3445⟩⟩,⟨⟨⟨Z484,Z3761,Z484,Z484⟩,Z1170,Z1860,Z2726⟩,⟨⟨(R u6 Z648 6),Z4025,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,(R Z2034 u8 8),Z2844⟩,⟨⟨(R u65 Z821 65),Z4100,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,(R Z2354 u42 42),(R (R u63 Z3235 63) u64 64)⟩,⟨Z993,(R u105 (R u65 Z1684 65) 105),Z2565,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3595,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1763,(R Z2620 u59 59)⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,(R u57 Z1231 57),(R u6 Z1918 6),Z2768⟩,⟨⟨(R u7 Z701 7),Z4049,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1450,(R Z2195 u59 59),Z2908⟩,⟨⟨Z889,Z4126,Z889,Z889⟩,Z1555,(R u63 Z2394 63),Z3337⟩⟩,⟨⟨⟨Z368,Z3641,Z368,Z368⟩,(R u70 Z1097 70),(R Z1798 u67 67),Z2657⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,(R Z1321 u122 122),Z1958,Z2796⟩,⟨⟨Z746,Z4067,Z746,Z746⟩,Z1484,(R u124 Z2259 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z928,Z4148,Z928,Z928⟩,Z1599,Z2435,Z3390⟩⟩,⟨⟨⟨Z450,Z3722,Z450,Z450⟩,(R u71 Z1142 71),Z1837,Z2685⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,Z1376,(R u71 Z2002 71),Z2818⟩,⟨⟨(R Z787 u72 72),Z4085,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1509,(R u105 Z2315 105),(R Z3180 u64 64)⟩,⟨Z973,Z1634,(R u57 Z2493 57),Z3488⟩⟩,⟨⟨⟨Z493,Z3775,Z493,Z493⟩,Z1178,(R Z1875 u5 5),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4030,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1408 124),Z2048,(R Z2856 u127 127)⟩,⟨⟨Z845,Z4106,Z845,Z845⟩,Z1533,Z2363,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z1002,(R (R Z1718 u2 2) u42 42),Z2580,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R (R Z1741 u66 66) u106 106),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z506,Z3786,Z506,Z506⟩,Z1194,Z1886,Z2754⟩,⟨⟨(R u70 Z676 70),Z4036,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u124 Z1414 124),(R Z2063 u72 72),Z2865⟩,⟨⟨(R Z868 u2 2),(R (R Z4113 u42 42) u106 106),(R Z868 u2 2),(R Z868 u2 2)⟩,(R u63 Z1538 63),(R Z2380 u106 106),(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3614,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1067 6),Z1774,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z552,Z3828,Z552,Z552⟩,Z1291,(R u70 Z1935 70),Z2780⟩,⟨⟨(R u71 Z717 71),Z4054,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R u105 Z2209 105),(R u57 Z2925 57)⟩,⟨⟨Z898,Z4133,Z898,Z898⟩,Z1566,Z2410,Z3372⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3656,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),Z1823,(R Z2671 u60 60)⟩,⟨⟨Z587,Z3874,Z587,Z587⟩,(R Z1347 u59 59),(R u7 Z1971 7),Z2803⟩,⟨⟨Z758,Z4072,Z758,Z758⟩,Z1490,Z2276,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z937,Z4156,Z937,Z937⟩,(R Z1613 u64 64),(R Z2458 u64 64),Z3425⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3739,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,(R u71 Z1152 71),Z1846,(R u124 Z2691 124)⟩,⟨⟨Z633,Z4018,Z633,Z633⟩,Z1383,Z2016,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z795 1),Z4092,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2332,(R u128 Z3199 128)⟩,⟨Z979,(R u1 Z1656 1),(R u57 Z2503 57),Z3505⟩⟩⟩,⟨⟨⟨⟨Z161,Z3575,Z161,Z161⟩,Z1035,Z1746,Z2604⟩,⟨⟨Z516,Z3792,Z516,Z516⟩,(R Z1212 u72 72),(R Z1900 u69 69),Z2758⟩,⟨⟨Z686,Z4040,Z686,Z686⟩,(R u124 Z1419 124),(R u121 (R u105 Z2107 105) 121),(R Z2883 u64 64)⟩,⟨⟨Z875,(R (R Z4117 u42 42) u106 106),Z875,Z875⟩,(R u63 Z1543 63),(R u63 Z2385 63),Z3320⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3618,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1074 6),Z1780,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z557,Z3832,Z557,Z557⟩,Z1295,(R u70 Z1944 70),Z2785⟩,⟨⟨(R u71 Z726 71),Z4058,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),Z2228,(R u57 Z2953 57)⟩,⟨⟨Z907,Z4138,Z907,Z907⟩,(R Z1583 u127 127),Z2419,Z3378⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3670,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u7 Z1122 7),Z1827,Z2677⟩,⟨⟨(R Z601 u5 5),Z3878,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1356,(R u71 Z1988 71),(R u63 Z2808 63)⟩,⟨⟨Z769,Z4078,Z769,Z769⟩,Z1494,(R Z2297 u41 41),(R u57 Z3123 57)⟩,⟨(R Z947 u67 67),(R u128 Z1623 128),(R u128 Z2469 128),Z3439⟩⟩,⟨⟨⟨Z478,Z3758,Z478,Z478⟩,Z1158,Z1850,Z2707⟩,⟨⟨(R u6 Z642 6),Z4022,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,Z2025,Z2836⟩,⟨⟨(R u1 Z806 1),Z4096,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,Z2343,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z989,(R u105 (R u65 Z1675 65) 105),Z2562,Z3512⟩⟩⟩,⟨⟨⟨⟨Z187,Z3589,Z187,Z187⟩,Z1043,Z1754,(R Z2616 u59 59)⟩,⟨⟨(R Z524 u67 67),Z3805,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1223 57),(R u6 Z1909 6),Z2765⟩,⟨⟨(R u7 Z695 7),Z4044,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R (R Z2191 u41 41) u59 59),Z2889⟩,⟨⟨Z882,Z4123,Z882,Z882⟩,(R u63 Z1550 63),(R u63 Z2390 63),Z3331⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1091 70),(R Z1794 u67 67),Z2651⟩,⟨⟨Z570,Z3839,Z570,Z570⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1950 70),Z2790⟩,⟨⟨(R u71 Z732 71),Z4064,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2254,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z921 u3 3),Z4143,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1587,(R Z2432 u127 127),Z3385⟩⟩,⟨⟨⟨Z433,Z3718,Z433,Z433⟩,(R u7 Z1129 7),Z1832,(R u124 Z2682 124)⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1997 71),(R u63 Z2814 63)⟩,⟨⟨Z781,Z4082,Z781,Z781⟩,Z1500,(R u105 Z2309 105),Z3176⟩,⟨Z952,(R u128 Z1631 128),(R u128 Z2481 128),Z3446⟩⟩,⟨⟨⟨Z486,Z3762,Z486,Z486⟩,Z1172,Z1866,Z2729⟩,⟨⟨(R u6 Z651 6),Z4026,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1405 124),Z2038,Z2845⟩,⟨⟨(R u65 Z824 65),(R (R Z4102 u42 42) u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,Z2357,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z999,Z1693,Z2566,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3596,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),(R Z1768 u3 3),Z2626⟩,⟨⟨Z528,Z3823,Z528,Z528⟩,(R u57 Z1232 57),(R u6 Z1920 6),Z2770⟩,⟨⟨(R u7 Z704 7),Z4050,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1451,(R (R Z2196 u41 41) u59 59),(R u57 Z2915 57)⟩,⟨⟨(R Z892 u66 66),Z4127,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1561,(R u63 Z2396 63),Z3339⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3644,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),Z1799,Z2659⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,Z1322,(R u7 Z1962 7),Z2797⟩,⟨⟨Z749,Z4068,Z749,Z749⟩,Z1485,(R u124 Z2266 124),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z929,Z4149,Z929,Z929⟩,(R Z1609 u64 64),Z2437,Z3405⟩⟩,⟨⟨⟨Z453,Z3724,Z453,Z453⟩,(R u71 Z1144 71),Z1838,(R u124 Z2687 124)⟩,⟨⟨Z622,Z3886,Z622,Z622⟩,Z1377,(R u71 Z2003 71),Z2819⟩,⟨⟨(R Z789 u72 72),Z4086,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1510,(R u105 Z2320 105),(R Z3181 u64 64)⟩,⟨Z975,Z1640,(R u57 Z2496 57),Z3489⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3776,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1181,Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4032,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1410 124),Z2049,(R Z2857 u127 127)⟩,⟨⟨Z847,Z4107,Z847,Z847⟩,Z1534,Z2365,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z1003,Z1720,Z2583,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
