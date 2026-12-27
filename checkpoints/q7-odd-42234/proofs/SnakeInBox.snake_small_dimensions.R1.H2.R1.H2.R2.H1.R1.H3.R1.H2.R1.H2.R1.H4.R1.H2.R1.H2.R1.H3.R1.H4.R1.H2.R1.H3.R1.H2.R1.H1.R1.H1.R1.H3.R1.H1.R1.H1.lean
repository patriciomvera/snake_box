import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2442795 : Store4 := (node (node (node (node (node (lf 1597587) (lf 106115288719529) (lf 68725718556749) (lf 1157564759124410560)) (node (lf 119307817394327) (lf 17114341567) (lf 1071984270166999206) (lf 3539285)) (node (lf 99517413531813) (lf 5973352519) (lf 1957999) (lf 138548666662936)) (node (lf 1080969475564880044) (lf 1728659) (lf 141303956185273) (lf 126459138850916))) (node (node (lf 10134659219) (lf 7084382990303170461848) (lf 69825364451359) (lf 3293453)) (node (lf 120407060603027) (lf 11806208975238779568176) (lf 7584161893) (lf 3539303)) (node (lf 1384489) (lf 5436448837) (lf 140203773452463) (lf 116560312827956)) (node (lf 101716973625493) (lf 990910679573217428) (lf 16980599003) (lf 101716973625493))) (node (node (lf 99516071190675) (lf 1548349) (lf 195720318353509) (lf 3424553)) (node (lf 14832345243) (lf 9445602263833815416992) (lf 132506789388457) (lf 3252619)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 141303419314353) (lf 136351656640566)) (node (lf 100617327796375) (lf 66526426865689) (lf 1153060609606910172) (lf 100617327796375))) (node (node (lf 152834129723415) (lf 106115557138589) (lf 1044961022799544484) (lf 3277117)) (node (lf 14966595743) (lf 117111747289283) (lf 8389501005) (lf 3359103)) (node (lf 1071961176731410598) (lf 16040845519) (lf 1859763) (lf 131955623329876)) (node (lf 66524279136297) (lf 121510733439131) (lf 1153061709118554334) (lf 66524279136297)))) (node (node (node (lf 1245321) (lf 136901614297257) (lf 121510733455517) (lf 3219847)) (node (lf 119307280490633) (lf 140200686117039) (lf 1908841) (lf 3318163)) (node (lf 98967590600869) (lf 12101532535098593296392) (lf 69826572574823) (lf 105564391079976)) (node (lf 12148170899) (lf 51132995624981) (lf 140754200363192) (lf 139653278580836))) (node (node (lf 12013723795) (lf 9150449853405299277976) (lf 14967070879) (lf 3244303)) (node (lf 14698143899) (lf 141300197744829) (lf 7047258153) (lf 3457387)) (node (lf 97318121824421) (lf 7315628109) (lf 1144046262788145326) (lf 126455917625396)) (node (lf 828761849185206420) (lf 14967054535) (lf 2056411) (lf 828761849185206420))) (node (node (lf 117110136283283) (lf 1423172670715232284) (lf 130307766132963) (lf 3309873)) (node (lf 12684861589) (lf 15235326147) (lf 1080992019110461608) (lf 3449251)) (node (lf 12685025453) (lf 6375989319) (lf 8892402629997261095088) (lf 119859653066816)) (node (lf 828762948696850582) (lf 16711884953) (lf 1153060608667254972) (lf 828762948696850582))) (node (node (lf 10671562903) (lf 139100905971885) (lf 13208400242012188368966) (lf 3440961)) (node (lf 12819095703) (lf 116561924366530) (lf 139104396091621) (lf 3473791)) (node (lf 167133284016168) (lf 1513271052884099148) (lf 8121147495) (lf 1785946)) (node (lf 66524816023605) (lf 9224371956933029675210) (lf 1148555359906676926) (lf 66524816023605)))) (node (node (node (lf 1679517) (lf 136902151184565) (lf 139103053717661) (lf 3482023)) (node (lf 7969822190145161576596) (lf 17114325175) (lf 57731273498665) (lf 3391845)) (node (lf 100617059377319) (lf 120410416455883) (lf 8523735119) (lf 125355600674856)) (node (lf 1482805) (lf 12544200349672429731860) (lf 2056315) (lf 139653412798566))) (node (node (lf 1220629) (lf 12819259547) (lf 17114587295) (lf 3227925)) (node (lf 4093911069) (lf 106115557171377) (lf 8121032745) (lf 3441009)) (node (lf 128105521160359) (lf 14027432133) (lf 13577312605488242360368) (lf 139650057355316)) (node (lf 1396180759832100919) (lf 122060287918278) (lf 1711436586065559612) (lf 1396180759832100919))) (node (node (lf 117110136348821) (lf 12953559197) (lf 130307497681061) (lf 3473717)) (node (lf 4228128799) (lf 15235375299) (lf 7449976907) (lf 3187075)) (node (lf 15906349229) (lf 14027448519) (lf 1007735) (lf 131954281152576)) (node (lf 35737953558581) (lf 52233044189259) (lf 14093884496544902529086) (lf 35737953558581))) (node (node (lf 12282224791) (lf 35738356211743) (lf 128108608643271) (lf 3342661)) (node (lf 35736342749209) (lf 1630279) (lf 139104396091565) (lf 105563317338136)) (node (lf 106114751783081) (lf 1728595) (lf 7986798647) (lf 138553095848026)) (node (lf 35737953443865) (lf 9224362949183415074970) (lf 141304358969585) (lf 35737953443865)))) (node (node (node (lf 1433759) (lf 106115288604825) (lf 1135028616763637916) (lf 3178765)) (node (lf 1269787) (lf 140200551833759) (lf 8121032807) (lf 3359079)) (node (lf 100067236446375) (lf 119860593524939) (lf 132507192058031) (lf 138549740404776)) (node (lf 1387141674337476628) (lf 121510599237781) (lf 1040507) (lf 138555109113976))) (node (node (lf 46732801187861) (lf 1126004373065187482) (lf 15504007363) (lf 3424537)) (node (lf 6241624093) (lf 9445602264933595545776) (lf 136905372803303) (lf 3391859)) (node (lf 128105521160357) (lf 15906480325) (lf 132507192074417) (lf 1490998)) (node (lf 1396180759832092694) (lf 122059885166742) (lf 141304224653533) (lf 1396180759832092694))) (node (node (lf 954862087519248530) (lf 16980091061) (lf 128108474179749) (lf 3424567)) (node (lf 6375858207) (lf 6778626117) (lf 7584194661) (lf 3416479)) (node (lf 16040468655) (lf 14966972619) (lf 2056419) (lf 119860995244116)) (node (lf 35737953558569) (lf 122610379350227) (lf 141304358985967) (lf 35737953558569))) (node (node (lf 84628054252200188107210772) (lf 1432213955031851038) (lf 131407143526567) (lf 3391829)) (node (lf 88521290514584) (lf 15503843527) (lf 1135039063399366828) (lf 125354526933016)) (node (lf 132503030833321) (lf 14295916739) (lf 1693419988264353848) (lf 1966192)) (node (lf 106115288719541) (lf 68725718605909) (lf 141304224751809) (lf 106115288719541))))) (node (node (node (node (lf 1589394) (lf 106115288719513) (lf 68725718556701) (lf 1157564759124345024)) (node (lf 119307280507017) (lf 106115691372719) (lf 1044962122311188646) (lf 3359067)) (node (lf 125905692598437) (lf 5973352517) (lf 7584211047) (lf 139648178307096)) (node (lf 1080969475564863656) (lf 14698569923) (lf 141303956054201) (lf 131956697071716))) (node (node (lf 10403094675) (lf 9150449853405433594024) (lf 1576312102422429726) (lf 3326221)) (node (lf 14698127515) (lf 11806208975238779568160) (lf 62129454227497) (lf 3359083)) (node (lf 1333122668064800809) (lf 7315529805) (lf 1144046262788341966) (lf 119858847760436)) (node (lf 103915996881045) (lf 972894631594852500) (lf 2072827) (lf 103915996881045))) (node (node (lf 117108257235091) (lf 68723839311925) (lf 1603340847951945796) (lf 3457321)) (node (lf 10805813397) (lf 13356277955) (lf 136904835899561) (lf 3375481)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 132506789224625) (lf 138550679928886)) (node (lf 105015642742935) (lf 8120901657) (lf 1153060609606910140) (lf 105015642742935))) (node (node (lf 100615582834835) (lf 139101174472885) (lf 1062975421309026468) (lf 3277119)) (node (lf 10671579287) (lf 125907840311491) (lf 68727060930661) (lf 3383707)) (node (lf 1450033) (lf 8781650092566125297862) (lf 1728691) (lf 136353669906516)) (node (lf 66524279136281) (lf 121510733373595) (lf 1153061709118554302) (lf 66524279136281)))) (node (node (node (lf 1376393) (lf 136901614297241) (lf 139103053766861) (lf 3350935)) (node (lf 119309428007061) (lf 140200686117023) (lf 62129454243941) (lf 3342687)) (node (lf 125355869667493) (lf 12101532535098593280008) (lf 62129856897103) (lf 116559507521576)) (node (lf 1499315) (lf 46734814781461) (lf 140754200232120) (lf 131956831289446))) (node (node (lf 12013756563) (lf 12819341491) (lf 140202699612367) (lf 3260687)) (node (lf 14698111123) (lf 106115691389105) (lf 8121098345) (lf 3285391)) (node (lf 101716168335525) (lf 13758980293) (lf 1974385) (lf 131953475846196)) (node (lf 846776247694688404) (lf 14967054487) (lf 2072701) (lf 846776247694688404))) (node (node (lf 99516339658901) (lf 1423205656265465884) (lf 128108474425541) (lf 3375413)) (node (lf 14832345237) (lf 13624729795) (lf 1117020816129425576) (lf 3473785)) (node (lf 15906250925) (lf 7449731143) (lf 9445818464107209818288) (lf 1572928)) (node (lf 855785096552431766) (lf 136903762026649) (lf 2089087) (lf 855785096552431766))) (node (node (lf 12282175639) (lf 139100905971869) (lf 1612353545167503463) (lf 3473729)) (node (lf 14966579351) (lf 125358017388738) (lf 132507057823949) (lf 92369177608216)) (node (lf 97318524526761) (lf 132505178595533) (lf 8121147447) (lf 125358956118106)) (node (lf 31339638497305) (lf 8191345281055680184474) (lf 141304359002361) (lf 31339638497305)))) (node (node (node (lf 1679533) (lf 101716973658265) (lf 1135028616763703500) (lf 3514795)) (node (lf 7969822186296669536392) (lf 17114325167) (lf 66528037642343) (lf 3424613)) (node (lf 127005338443943) (lf 120410282221763) (lf 69826438291535) (lf 126455112319016)) (node (lf 169328817668149) (lf 12544182333624451366932) (lf 8523849851) (lf 136355548954736))) (node (node (lf 29139004497941) (lf 16845889691) (lf 1144036915530023070) (lf 3277077)) (node (lf 6241394717) (lf 141300197728441) (lf 132506789404901) (lf 3457393)) (node (lf 128104447402121) (lf 14832771277) (lf 13577312604388730732592) (lf 105565330604086)) (node (lf 11437512784544570728470) (lf 122060287918230) (lf 1711436585126035516) (lf 11437512784544570728470))) (node (node (lf 810733705035423890) (lf 16980123837) (lf 125909316706469) (lf 3522869)) (node (lf 6375612447) (lf 8338874188302428700867) (lf 909421) (lf 3219847)) (node (lf 1062952877965025444) (lf 14966989007) (lf 974931) (lf 136352327729216)) (node (lf 31339772813353) (lf 52232909905995) (lf 14093884496544902398014) (lf 31339772813353))) (node (node (lf 819742003801809042) (lf 69823350956087) (lf 128108608643239) (lf 3457353)) (node (lf 35736342732825) (lf 13893165251) (lf 139104127590605) (lf 116558433779736)) (node (lf 132503030849705) (lf 6107603027) (lf 2039929) (lf 139652607492186)) (node (lf 66524816023593) (lf 9224371956382669815962) (lf 141304358969537) (lf 66524816023593)))) (node (node (node (lf 1695903) (lf 136902151184553) (lf 1135028616360984732) (lf 3195149)) (node (lf 87421711769747) (lf 9371810785588483047582) (lf 66527500754985) (lf 3408231)) (node (lf 126455515512999) (lf 119860593516738) (lf 140203907735759) (lf 139649252048936)) (node (lf 101716973740197) (lf 119311307415701) (lf 8523833435) (lf 139654620758136))) (node (node (lf 1243039678521868309) (lf 137451705696410) (lf 126459139875010) (lf 3490073)) (node (lf 10805813403) (lf 9445602264933595545760) (lf 132506789404841) (lf 3424627)) (node (lf 128104447385737) (lf 15906611405) (lf 141303419347177) (lf 125356540198966)) (node (lf 101717107957911) (lf 1777753) (lf 141304224653501) (lf 101717107957911))) (node (node (lf 954862087519273109) (lf 16980091053) (lf 130307497435301) (lf 3473719)) (node (lf 10805829787) (lf 6778691653) (lf 8389533805) (lf 3441021)) (node (lf 12819226791) (lf 16040714443) (lf 2056403) (lf 1736788)) (node (lf 35737953558553) (lf 122610379350219) (lf 141304358887647) (lf 35737953558553))) (node (node (lf 84628054252200188107194376) (lf 12953575607) (lf 127008828350631) (lf 3424597)) (node (lf 105563922088092) (lf 126457663250626) (lf 1080994217999302828) (lf 126454038577176)) (node (lf 132504104607913) (lf 14295916691) (lf 13872496543862660726840) (lf 2031736)) (node (lf 101717107974313) (lf 51133398294557) (lf 141304224686273) (lf 101717107974313))))) (node (node (node (node (lf 2751668233) (lf 136902151184567) (lf 121510733455565) (lf 1157564758855909568)) (node (lf 119309428007063) (lf 106115691372703) (lf 1071984270166769830) (lf 3391835)) (node (lf 125906229469349) (lf 12101532535098593296452) (lf 8523751535) (lf 98967321215016)) (node (lf 12282405043) (lf 14698569875) (lf 136904835801273) (lf 136354743648356))) (node (node (lf 12013707411) (lf 9150418326558640242840) (lf 14967070927) (lf 3162383)) (node (lf 10671579283) (lf 11806208975238511067168) (lf 8121032805) (lf 3391851)) (node (lf 1333122668064743432) (lf 6241755205) (lf 1144046262788341934) (lf 1474612)) (node (lf 846777897163571364) (lf 990909030104334484) (lf 17114816731) (lf 846777897163571364))) (node (node (lf 99516339626131) (lf 68723839311901) (lf 195720049893444) (lf 3522857)) (node (lf 12684894365) (lf 13624713411) (lf 136905372803241) (lf 3408249)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 9445818464107210014928) (lf 139650191573046)) (node (lf 855785096552530086) (lf 16711885013) (lf 1153060609606779068) (lf 855785096552530086))) (node (node (lf 10268893331) (lf 139101174472877) (lf 1062977070777794724) (lf 3309887)) (node (lf 12819095707) (lf 125908377182403) (lf 68727060930637) (lf 3408255)) (node (lf 62126769446953) (lf 1712209) (lf 137454121795762) (lf 138552693194836)) (node (lf 35737953542185) (lf 122610245001371) (lf 1153061709118423230) (lf 35737953542185)))) (node (node (node (lf 17985798172) (lf 106115288703145) (lf 139103053766813) (lf 3416479)) (node (lf 6789122479188201341064) (lf 12819292335) (lf 66527500755045) (lf 3514795)) (node (lf 125356406538405) (lf 1663051) (lf 69826572574799) (lf 119858042454056)) (node (lf 12282388627) (lf 48933972254741) (lf 136904768684216) (lf 136354877866086))) (node (node (lf 14161240211) (lf 12819341467) (lf 140202699612319) (lf 3293455)) (node (lf 981871590655615122) (lf 141300197744825) (lf 66528037642281) (lf 3375473)) (node (lf 128104447402149) (lf 14832738507) (lf 13577312605488510992464) (lf 136351522422836)) (node (lf 846777897163456660) (lf 14564253847) (lf 1711436586065690716) (lf 846777897163456660))) (node (node (lf 117108525703317) (lf 12953559221) (lf 128108474425509) (lf 3391797)) (node (lf 14832607389) (lf 15235342531) (lf 1117024664621465768) (lf 3506553)) (node (lf 12684992677) (lf 7449862223) (lf 9445818464106941382832) (lf 125357211287616)) (node (lf 855784546461073558) (lf 136354006204568) (lf 69826438225983) (lf 855784546461073558))) (node (node (lf 10671546515) (lf 9298023808193998979228) (lf 1612353544764842054) (lf 3522881)) (node (lf 14966841503) (lf 1026937276964839618) (lf 132507057823917) (lf 98966247473176)) (node (lf 106114751783085) (lf 14027440332) (lf 8523800679) (lf 126458467762266)) (node (lf 66524279119913) (lf 9224371956933029675162) (lf 141304359002353) (lf 66524279119913)))) (node (node (node (lf 13691617436) (lf 136901614280873) (lf 995415378645057692) (lf 3547567)) (node (lf 7969822190145161576584) (lf 17114325151) (lf 7584161895) (lf 3457381)) (node (lf 127005875314855) (lf 120410416439491) (lf 140203907735783) (lf 131952670539816)) (node (lf 1387141674337476628) (lf 12544200349672429617172) (lf 1024123) (lf 138554572243056))) (node (node (lf 46731190542357) (lf 104466222563482) (lf 15504023779) (lf 3227927)) (node (lf 4093878293) (lf 141300197728433) (lf 136904835916005) (lf 3482023)) (node (lf 101716705222821) (lf 15906513101) (lf 141303419363565) (lf 116560447045686)) (node (lf 1396180759429439510) (lf 118761350283414) (lf 141304224768221) (lf 1396180759429439510))) (node (node (lf 954848893111279762) (lf 12685058221) (lf 130307766132933) (lf 3359031)) (node (lf 4228112407) (lf 1613893) (lf 1630370142700273738) (lf 3375485)) (node (lf 11879702695) (lf 16040730831) (lf 1007699) (lf 138551351017536)) (node (lf 31339772813337) (lf 104576584825608357357961290) (lf 14093884496544365527102) (lf 31339772813337))) (node (node (lf 1253401) (lf 69823350956063) (lf 131407277777095) (lf 3342673)) (node (lf 106113677910169) (lf 127007486173379) (lf 139104127590573) (lf 119856968712216)) (node (lf 132504104607919) (lf 1745107) (lf 1693419988264484952) (lf 1867876)) (node (lf 66524816023577) (lf 1810525) (lf 141304358904001) (lf 66524816023577)))) (node (node (node (lf 1695919) (lf 136902151184537) (lf 1826911) (lf 3244301)) (node (lf 120407194837147) (lf 1581121) (lf 7047274537) (lf 3424615)) (node (lf 126456052383911) (lf 1679437) (lf 140203907735727) (lf 100067638165556)) (node (lf 103916265447589) (lf 121510330671253) (lf 1007707) (lf 139654889193596))) (node (node (lf 1243039680132513813) (lf 137451571396762) (lf 1876069) (lf 3375401)) (node (lf 10537361557) (lf 9445602264933595480224) (lf 136904835915945) (lf 3473779)) (node (lf 128104984289417) (lf 8707854109071898132676) (lf 132507057856689) (lf 126456051843126)) (node (lf 105015777091751) (lf 8120901717) (lf 141304224522429) (lf 105015777091751))) (node (node (lf 1237015) (lf 16980091037) (lf 1062977070778040516) (lf 3522871)) (node (lf 10805829783) (lf 55531042086981) (lf 7584194637) (lf 3473789)) (node (lf 16040452263) (lf 14966972615) (lf 2056371) (lf 125358553464916)) (node (lf 66524816023607) (lf 138003676373211) (lf 141304358887615) (lf 66524816023607))) (node (node (lf 88520954929301) (lf 12953575599) (lf 131407143297191) (lf 3473749)) (node (lf 105563922088088) (lf 5436399685) (lf 1135039063399170220) (lf 131951596797976)) (node (lf 864788446912544936) (lf 1794259) (lf 1693419987324829752) (lf 2064508)) (node (lf 101717107974297) (lf 68725718605901) (lf 141303956250817) (lf 101717107974297))))) (node (node (node (node (lf 11275534473) (lf 101717107875993) (lf 139103053766869) (lf 1157563659344281792)) (node (lf 119307817394325) (lf 140200686117047) (lf 1071983720075411622) (lf 3277151)) (node (lf 125906229502117) (lf 12101532535097922191368) (lf 7584211023) (lf 100066832859176)) (node (lf 1482931) (lf 1744981) (lf 140754200363224) (lf 138553766936676))) (node (node (lf 10403111059) (lf 9150449853405433495704) (lf 17114587355) (lf 3211535)) (node (lf 120407194820755) (lf 11806208974138999439392) (lf 66527500738601) (lf 3441003)) (node (lf 10920940896786848227336) (lf 7315497029) (lf 1080995317645164718) (lf 125356405981236)) (node (lf 846777897163571348) (lf 14564352199) (lf 2089211) (lf 846777897163571348))) (node (node (lf 117108525670547) (lf 68723570810909) (lf 195720318328900) (lf 3211569)) (node (lf 14832378013) (lf 14161584323) (lf 1117024664621465828) (lf 3424633)) (node (lf 11879686309) (lf 5302214727) (lf 9445818464107210014896) (lf 116561118134336)) (node (lf 855785096552530070) (lf 14564368537) (lf 1139548160517701820) (lf 855785096552530070))) (node (node (lf 100615985504407) (lf 139101174472861) (lf 1892455) (lf 3350935)) (node (lf 14966579355) (lf 125908377247941) (lf 68726792429645) (lf 3441023)) (node (lf 167130062790696) (lf 7583965261) (lf 8523817079) (lf 139652204838996)) (node (lf 35737953542169) (lf 120410684874907) (lf 1153061708313116862) (lf 35737953542169)))) (node (node (node (lf 1417373) (lf 106115288703129) (lf 139103053717709) (lf 3449251)) (node (lf 7969714099905612644488) (lf 12819292319) (lf 7047274597) (lf 3375461)) (node (lf 125356406571173) (lf 113813212455107) (lf 8523735143) (lf 1376296)) (node (lf 1466515) (lf 12544200349672429731908) (lf 1153058409375531192) (lf 138553901154406))) (node (node (lf 7748434236364146507923) (lf 12685041819) (lf 17114587343) (lf 3326223)) (node (lf 1286173) (lf 141300197744817) (lf 7584161833) (lf 3408241)) (node (lf 101716705222823) (lf 15906480331) (lf 13577312605488510992432) (lf 138550545711156)) (node (lf 1499191) (lf 14966907031) (lf 1711436586065690684) (lf 1499191))) (node (node (lf 117110136316053) (lf 12953559213) (lf 130307497681093) (lf 3424565)) (node (lf 8117414157133615939732) (lf 14161633475) (lf 1117024664621449384) (lf 3539321)) (node (lf 15906218149) (lf 14027448523) (lf 9445818463007429755056) (lf 126456722931776)) (node (lf 1515577) (lf 1794139) (lf 14093884496544902529118) (lf 1515577))) (node (node (lf 12282159251) (lf 1564735) (lf 1612353545167495238) (lf 3547567)) (node (lf 8191210140627843104918) (lf 125358554316997) (lf 139104396091597) (lf 100065759117336)) (node (lf 132503030849709) (lf 16107839692) (lf 8523800631) (lf 131956025983066)) (node (lf 66524279119897) (lf 9224371956933029609626) (lf 141304359002305) (lf 66524279119897)))) (node (node (node (lf 18120032286) (lf 136901614280857) (lf 1135028616763703452) (lf 3383707)) (node (lf 7969822190145161560200) (lf 140200551833775) (lf 62129454243881) (lf 3539301)) (node (lf 127005875364007) (lf 113263389532354) (lf 132507192058063) (lf 136350717116456)) (node (lf 169328549208084) (lf 121510599237829) (lf 8389615707) (lf 139654083887216))) (node (node (lf 46732801155093) (lf 137451705696434) (lf 15369789635) (lf 3408153)) (node (lf 6241361941) (lf 7121298999747529801888) (lf 128108608659625) (lf 3359091)) (node (lf 128104984289445) (lf 14832738501) (lf 141303419363561) (lf 119858981978166)) (node (lf 11437512784544570728470) (lf 122060287819926) (lf 139105067180253) (lf 11437512784544570728470))) (node (node (lf 954862087250813074) (lf 12685058205) (lf 130307766132901) (lf 3408183)) (node (lf 6375596055) (lf 5704884293) (lf 1941613) (lf 3391869)) (node (lf 12819243183) (lf 13893198023) (lf 203417839386706) (lf 139650862661696)) (node (lf 66524279136309) (lf 104576584825608357357961242) (lf 14093884494345342271550) (lf 66524279136309))) (node (node (lf 13745439023113) (lf 69823216672799) (lf 128108608413863) (lf 3375445)) (node (lf 106113677893785) (lf 15503777987) (lf 1135039063399366860) (lf 1245208)) (node (lf 106114751766697) (lf 14698586323) (lf 1693419988264484920) (lf 1884262)) (node (lf 66524279021593) (lf 51133398294605) (lf 141304224751857) (lf 66524279021593)))) (node (node (node (lf 13825851550) (lf 136901614182553) (lf 69825364451407) (lf 3260685)) (node (lf 10537361555) (lf 35738356260913) (lf 66528037642341) (lf 3457383)) (node (lf 126456052433063) (lf 6241755211) (lf 140203773452495) (lf 105565196386356)) (node (lf 103916265447573) (lf 990910679573217476) (lf 17114833147) (lf 103916265447573))) (node (node (lf 86321931657363) (lf 137451705614490) (lf 1603340847951945796) (lf 3408169)) (node (lf 12684861595) (lf 9445602264933327044768) (lf 136905372803301) (lf 3506547)) (node (lf 8560081976655523119240) (lf 1695823) (lf 141303419314385) (lf 131953610063926)) (node (lf 101717107859607) (lf 5973385241) (lf 139104127525053) (lf 101717107859607))) (node (node (lf 30238650343447) (lf 106115557138605) (lf 1062977070778040484) (lf 3178813)) (node (lf 12819112095) (lf 1459221260487196741) (lf 8389501029) (lf 3539325)) (node (lf 16040583343) (lf 16040714439) (lf 1859795) (lf 126458065109076)) (node (lf 31339772715033) (lf 122610379350171) (lf 141304358756543) (lf 31339772715033))) (node (node (lf 101715094462613) (lf 12953575583) (lf 1071984270166999238) (lf 3490133)) (node (lf 105563922071704) (lf 4765294601) (lf 1135037413527748780) (lf 136349643374616)) (node (lf 1080961229026328744) (lf 1728707) (lf 141303956185305) (lf 2080894)) (node (lf 136901614297269) (lf 68725718605853) (lf 1157564759124410608) (lf 136901614297269))))))
set_option maxRecDepth 524288 in
private def p2442795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2e0c3824d034918be345860b802e182c31748b785860bea45ac56d0a26173a459c1ff0b1922c6055823e915f13ac00a48ad84c61712322c6150c8919063648640914f210434741998332229c2d848ab89de1a32454c28710b5229e3e4864e914b1f2433d48a38a1211a2442c27b1109228608a84809113062c1488888913f224431f489d885e226e28f85e09133056c00f48978972161a32fc1ff0b150d161a285ce8497197c12548958422162a449c6d90c99224636c86908d1b13c400a463b8d1a18ea447c50f08dd223630786c69117174c1a685d09113169c11c430f861e0b4a443c259047122160c581c691070b9c00a4881830a07fc0e346438ca20494308c6110c8521fe2ab864b0dc61ada43ec2e1073d21ee27a801490f312f443bc21b0b1121d628a85e290e7103c2e048718b6221be362886d8db21b5a435c8410c9521a61e2858c90cf0f142c54865896a1632431c37507691f5e2d382810fad21862d083ec90bf183434d485d883a0eca42dc18503f2071a42cc4290771194e30a865290af147400f485584ca0052429c6c50cff1b6432681968c27184c33f48518bf2162a427c3930d2b1a5435a867c909b1b6433c484b842a1632424c7fd0ca1211e284857d108b1744421c6c310831b8c370483f8d8e1b24358483d884e0ee241dc6cb0af920e61028588906f17bc2e04835896a161a419c2110bfa1622404c8090c9920c60c281ff039120be2cf85ef04c6170a416c1d3032e11b4325882b8dc61a62414c2db0889209e2ce83730aad20461968810904b0dd41e283b29047118422f833909da0052410c46108be0ce4174481f86be1f6a40ec52106be007a40dc517003d20662b385d0902f137c26a47fb89be1f4c26a86d50d471b8c35147db82be007a3e2c5f10bc107062c8859d0b2a1da43be81c10ff61f1440b87db0b8d205e2ce88158fde1da23e2c5910ff61f1411e47fb902a1fec0e085990efe16543be859d0ed2164412e825b002a205c1f783110fee17a240bc8150ff616643bf8591045a17a23e2c815038216743b48591101e1f1240ac59d0ed21664213877e9027140c3bb47fb8b321dfc2ce8769084e07042cc877f0b2a1df42ce87690b221fec2ee87f706b60fbc11685c48ff707042ce87690b221fec1ad88058fde0fa23fdc1c10b3a1da42c887fb101e2012408c32f0b81203e2b1822f07d920162cc877f0b2a1df42c885e50bde1d2c2f5877b0ff617b43bc823f0b2a1df412c872503d209042cc877f0b3a1da4054801f0a421ddc3f287b28ff7164411b87c5838216543be859d0ed216442b185c70fb60fb20e0c5990efe16543be859d0ed21644205840d002a096c3e287f70ff617940e085e88ff70f7c11d47f7852a0d96149801e838316743b485950efa16643bf840b081a005412d85910bba08ec280859d0ed216543be83650b321dfc2b185eb0ef6062c39c81870e4a17bc3a581d103821b0c30b86990bda1de43e285510152007c2908777092611aa3e2c365031e000c2b185610b3a1da42ca877d080e1d6c1fa85990efe16442aa842b062a0fcc11885e90bca0d7c3e282d305aa1fea1b2c5950efa16743b4840b081a005412d8591046e20142ca877d0b3a1da4205840d002a096c2cc877f0b220a0414a829105261d2c00f87390fee08f41f080ab06ca000a3e7c51b0bda17821b2c26f0b2a1df42ce87690816103400a85990efe16442a883650bc2140428f851b0eee1f3c3bc480d8d22202636c86c48f9f16442e184f5029e1dd42458809039e07443e7480b8dee00dc39248098aa206c423588078cb61ebe35a869e86cb17742f585ed0ef61de42b287af03ba0b3421b84390aee0d8c3ba87770d8e0d9426c85030c1e1ac429648058b2a1df42ce87690816103400a825b0b220f8c11e4803852a10c42f44801819a08e23e2c6790c1a1b1433b86170d321f142f5877a8fff02ac1f647fd8c221a523fdc38f0ff30eec1d847f7885a1fd6215801e8fe7183433c83908fe3118c22e84c302111fbe1c287ed8706000a3f5c40b0029189e31387e9801a1826304861a8fcf140c23547e58d8a183432681928fc706c436186558dc619523edc5990efe02ac05487db003e10ac1f487e1862a000a3edc5990efe154405182930fb60cbc1f2801509ea13c411b87750ef2062c2e285e90e7217bc2f585010a421d2c3bd87770f3e07743da87df8d861f7630b869908d51f6e2cc877f084e0fa23ecc49f08811f5e0c3824d04711f5627187d3848616ba3e8c31505a51f3e0d287248f9b189c00b47cb8b5a1f2630786da8f8b17bc2f687790e961f140e781dd03e607d40f487390e1e1bdc392806b030a07240e381150bbe1ddc24985690f860ee43e3c2f108d91f160e087c386fe1f061c08002838317b43bc87b30eee167c0e047bf80d60ed23d9c4930ad215da0e0c1c10e7215ac3d947bd822a120a0e0c7b90eea127c2be83bb0382158421c800300de0ecc1da85df0f7711ec0e641c18aca063400182f7076a0ec40e085db090d1ee621a87b7831615923dac49f0aed1ece25585768f63013c1d147af8926127c3bb84350ee91eb639484930e551eae0f487328f531ccc3d3c1f30e0d1e963af84930ec11e8e3d0873303d21c723d0c1d703ba1c7a3cfc79f0f0a1e3424587928f3f1e7c3c084930f051e7e246849f0f15) (ReplayFast.packedGroup 6 0x29061b083530a990d562a383550a9d28fe17e852c9433168c50c4a3d886a23324acc1b112b226fa363c6c70d921b9c4df4a3b86fa0ec2348c6910ae928e6161848291f3153c35ac8f906d91aa635a86a88daf1b5c2bc464f8d92193a352c6d90d4902ee05d82ba8daf1b5c362494581ce08e2346c5c30d1a17123f2c7e50aed193636286d90c9a251216fc2df061528de12385b0946b00cc1238194946702dc0ca4621801a1a243104a318ac608e2517c4d708c528b62ca8a2b89b616ba514c4c50b11289e1e4858a944b130c2c64a2393521ac2510c5050ec11a7e34f857a943f164c2d74a1d8ad615dc34fc6cb0d6a1a7c50846d38ebe191e28787668c13003430486468d231b1436c86911311186e006861b0da6191c0b34a1b8062065250cc2530b85285e01180bd00b128562ac8561046d284e370852e8c3b187400646d78db21b5c2d74a118ae211aa507c55b0765198e28580170cc609e2506c32f09f9282e082868a936b063c4da492b84a624aa504c4270bd1281e1be8564940b036c05d80f88c2f185c2ba4a0392221a6a4b9c5a9047d258e26185888d3325cc34c48af8ad2258a27cc4ed115d13de27b801309f128062ca85ae93ff04540e2469d8d921a7423549419282250a4fec4a3128d13ee008800f09f527ee1f48151017e204400a49f981d203b441249f78822103c00a42a985660aa40e249f58be2161a4f9c1a9034a032402a4335866a0db24f8c4c5127527be1d489ed913212124f4c9e90be2167c4f289eb8a3a0a4c2f149e98b3e10bc3e749e7897e1192413c375078a0e8235ec2db104e10fc3fe86bc93cb007c3fb89e3886217924f0c3c50b0d27764ee844093bf03a41dc42cf87da0fbc1678316913f227c09249dd9092064a45dc48f1175276e1628316917711a445d843e93b3032445546d18bd2178414086068c4b1b4431280168d2b0e3c34a844493af17ac4cf49a78b2a269a4eac5930b5914ce0b2853293a7122c21f49d189c60b6c2d688a5071d19ee364867a935b12844d646938d921a4a4e7c2cb062d18e63648638939b17cc2c549cb84e619ba4e4c5fd112d22562fe88948c1b174430686e48cdf24240e8866e938f124422249c592ea16b24e1c18b04f608da337c6db0cb206ca32ec66f0cb9270628289bf8b3217424dec435137126ee00082f700e60ee24dcc1850ac926de02e81b4936b009c11c49398002009c49c49b38b3a1ada4d8c50f0aea264642185ce8d6f264435b49af8a1e173a4d6c5ad13571b6c4d4c6c90d2611024d3c4df0b592696002812493471b6426b86d70b5926864218576933f167c2f046b38d6a1aca4cec3750761266e21a8105096e11824ccc4b708b918a63148016932f12ac4b7886f0ae92656259845c93271ad434f846891b317bc46c49918dc61b0c2bd498f84b208f2306c60d0dae25ba4c6c3f512df16544b7498b800202ac49c498989b211024c3c45d08ea0b4a4c2c18b0522260e2d382369303136c297460f8c1e193c0c9497f8d8a183436b897d8b2a16b24bdc5950b6125e60c5823e8d73183435c855692ef14242e7497590561b5236fc6df0ca6064a370c6e112e71b8c3564971830e08e24b7c4db0b5925b6105809492d7140c2344969830e08da4b3c06b10c525963ef857692c71f7c2ba4913922615da4b0c223009e089a4afc3c91189250e2cc894290bf155c235885f0d71257613988bf12b706c44acc6e70cb31b2432c495788d6255637389538d921a724a8c193109220a21c6c197071a11124a7c391129b242c33b46798cf20e424a5c3c103ea15e24a4c001087506de13981b68cf319e430686c50af1251e0b2852e928b09040c949438a0a173a4a0c8a7088124fe220890b0d1d24f610481c8927708542c448d391a6110249cc31707e519b621d85648c2b185433649378a1e11a249ac5a70bc51f263e48692926707fc0c281a4926315a4246857485b30b6421f492f8b2a137c2d7492d897217dc2c4492b8b4608da494c4d9093e10fa313c627002d249e2cc850f04e6206230bc6c30c2e1a64492c50f08d5186630c800c924700dc0cb49218db6247e307864f03292476252891b85b610fa48cc2430329245e0f78578922b09bc11b49138d8a244630686910881243e26f8440921b1b0c485c6170d6f1adc2ab4909848616c2483c43f0f971f2c349490585b610fc34a838e85db0b1419582ec92070ddc1f648738bf6240442a84ef10e524062e285c3082222aa47fc02900e523f610088fb822a050a42ac26710a923e619a833108b9233617c88cc91ef0cdc17448f586fe0bdc479847f0772146428b8071003d23ce17b88f188fe120c28c811891c7238c25784a10e2123be28c854c91c7238c3c148eb91ce13cc27a88ea91db239c27884ef11d71fac00a88e984ce1712473c5c10b8609943f548e5878a1d9a471c4a90e29238624784a90e251fae20687ea91bf0bcc16948dd86b60d3c2a648db851214742f348d9850e167c2f248d784c6069a46ac51508fd218e1e388629037146440d468d818e0cec34648d3901a15d2468c563038d233e373888d0ae919ce35a8672919b145c23f48cb89ae1172464c14d0029231e13985d0918b085c2c548c38b5a230642086d4917f15bc13985d2917b059409348bb90561a3a331c62b0d56198a45cc1050982117a1a2c3430689)) (q (ReplayFast.packedGroup 6 0xc5a5c8c5e90a6e17925c7c20300d622125c6c5990ada17425c5c15b02352e262cf85e2970f1b2c5c2c7af0fcd0d061a08368970709640d54b818b2a1ae25bfc3f90b2e16c25bec37307f20e425bdc293046d2de6054823e96ef29e445f4ac9878e2b225bac34908d101865b1806096e7090c0e8860f0dcd2dc62d185c696df12f42c64b6d8ba6222c21146c184e61b02590c1d116412ab601b8aac96d7138c250843e96d324842d74b678232121a5b2c5110c492b962328ae508c52d8e2b782770366035c2e9497592ea249254cca990d712d861ba83a496bf101c5aec37707492d6e362889312452d6635c865703612d5e20085ac96ab156c2f046618b4e17a2124c61f0cc2092259bc019166d2d4e2b881e10fbe2bb2180c52d0aea0c042344b51850217925a7c24d046d217e2b8850310bd2d3613981b092cb12344b249e38516278a5a5c59312112d2628d842f0bc12d1e36587af12492d1607680e704752d0e03480fa955b2ab40cb4b41828205140aa8180967f0bf4234469982ca15c434c846a967b0f2459dc21f0b150a862518165135219a41504b39812e024c06e80fa966f006c2934b35850217cc2f24b3392161b52598c55d0ac603ec06d8b2d07d92cbe1ac83f0965b038407d4b2b809e069a594c26904d60052464c5c30b82117c06688c8964f096c12e89f7002a0ce42e04b25880e17142e0825b04ba2c8e19c80149643090c0c94b1f818208f258ecacd047d29562458a550dc61a3c121882b0caa11ac0da81b101aa198a41fc52d107e15da58dc10508bd2c662518505087e28fe4fe88910d5d0d9e271848b0ada14241b38a0308d1288e0ff81c486cf14242b6848b0b26138c1b385cf0dce1ba434986b3147e10fa1b3c3670916138c5114b118fd22c421b3c5090ada122c2c984e30a5a0d9c17e843f0d1e1ff442086dd0ba216b42d78b1101721fa234cc6990a5d2c5e107868a962b10bc28f85e89627038c0394b1186922c3e06c87cc961b04541048140958f17f45634b0b87420e8c066888296131f9c3c84b0788ae116419e4b05894e15da581c41f11692c062588a5895ff0ed41ae88b695fb0b9c4ca4afb883e173a57cc4d708812bde1b983d6901320240ca4af5929a0e4a4c4c2c305d518be2518988884718bc2114af392522bc6453894290f713cc43d468786ea0e82311c4d9087d0b5e31187cd0d0e108c1b987e905ae0fde1fb838e95df07b40f2875295db12b42bb4aeb89721632574c2c506560baa573c373071d2b9621a84cc95c70f1c1d04ae186ee101c1d04adf85d2118a56ec3c510c92b6e0498095018603ea56cc3c90b1925b603583c912d92b3e56783e895af12cc21a84e908bd2b561ae843289bb0d9c26e852c95a7039c0174ad1959a0fc2567c0e707e12b3605e802300a5234603588d115212b2e19487e895930dd41d14ac7897e20e2562c41d15252b0e102858a95830b941cf4a1b94360e8255fc8090af12af61be83c915212aee39585090e512ae601a807a956f16842e285c309ea1faa55ac8130ef12ace21a8ab18a1e1dda557c5050ef12ab632887fd15292aae21a8a8705ee208242ec6570dca06cc2e9805d10b929ee1e48a7a955306340014aa787722a96212801e8c530be400f4061836618a403048e78b42239a551c5050f05289e10e8a26954310d4259845e93f716842e285c113f60fb254fc35913b52a760a6810895371ddc284877895330e2c2224a979092065a54ac4a910512a4e1ba83c7152301ac1d94a8f878e0e7a4c8c9910aed2a36230845d029e0422545c55d04062a2603581c6950f10d425a847e950b0de417282d2950710d422e4a818ac2071a53fc4b90b1129f61e58a7b8416162a31ac20b0b1118a631a862894f31ae43724a7794ee07cc0f4870494ef1c240f6871e94eb29d40f081ed0e3929d638281d70e0d29ce1d182c3076929c62178a6f8862007a536c003059a0ed2535c05104c2069a534ca690e0e07dc3774a6983c607843754a678aea159c2b5874494cb0d741ac82d2924b15b44924a5d94ba298e26f878894c31e5c3c88a5f8a06135252ec43f0f11296e26f843e948b136c26f878293bb1dec1e186f6937710e423f498b821606b247ac8f50e0e076c37548f583e2076437748f391da10641cf48ed8746032c1cf48a383120dec2b2488f80de071a443c1a9034e053408548478bf62912371c49113b91b6621c88f48d9310e447946c18926211a35fc37f13751aee2d4898a8d57168447646898916228a342c56d111d199e2d18886801b199c00640178d12005a311c6ab0c45187e355861e8c6b1b0431a46318d8218c2315c6c90c551a0e36c86848c5b1b8c34145578d7e155a315c6bb0aad005e31680168c4718ac00b400d8c46003230fc61f001920b62b8882c8cc714243314951895225424d6c4e3135925762b7895c920b123c48249878872261a423c567108d24e61c2893893170e144c548ed8bf623b23fdc5950ff5228e2b688a294b3159c2bb4a578b46171243bc4c310ed221e0c3888694ab124422048db8bea236a3e7c59f0f9d203e2ae880e94a7164c3e94a518b26206240bc595102d293e2fc8a189417083450548038b4e200a4edc32b13b529360c589fe9497033420d8a49802609b2523c26f137d1b8637085d0948b168c129868d8d1a0b02521c0f70581) (ReplayFast.packedGroup 6 0x2cc5654d0d83ae07840ee87290e261d3c0828b169a170f144ce4d099a121bc40ee86ee9a1307d40f187329a0324046808d078b8617042078b289a0b168c2b244ad895a20fa604c50f1811340e2e285c11a0313bc5944cff8a42178a67ec23d01ca02b267dc251049e005267cc25d19ef096c00a4cf58b8a170412e887a99e733c4480825b13ed33c62f68bd292c306944b081aa99df09ec0e24ced83b230ea675cceb0e22126c3c04ceb891a129c3894baf847a08dc0728bae8fc715a424d87e30aed33a6246843e99cf1024202801499cb0f1c1d14ce3809e03140638b2b0ac60e82670cb290b86337e0a781aa99bb10bc00f4cdb8bc6320c0e64be1820a2c6c230833917c1308e1de8c2299b31e5c1398750990b15c44158ccc928b05440a781ac913f0e0c00a87eb06260fa234bc1c909063214240464586960ecc1ba838100a90d2e0108072849703b44a24193913e271a091c1d30ae21244222868f0d2e20ac32a86450ca611ac23681b1036a048c0c981970696035414f80b50c4a092a66bc561090626ec66ac15d0231334e009810e989b15b46264cd184e6175a667c7950b261e5a489c49f1225333624e846c999701bc0e64cc98a4217a24e7c3ed065a273a663c4b3090133161fc89d499870ef425282db06093306252890e997f16642e94cbd814608f265dc1e30e3932e62c98a79171932de3628cb58b3a1ae2659c0ab000532c62ca8ba8995f146c2f04cad80da000a655c59313aa230445f4ca98aa2329e2508906994b1b6c349844691770b6c45d4ca3822e1202650c9a70db61a4c4874c9f8e5614143984c9d8a1e2d3264dcb330b5932660e881e50e0d325e007841a992b179464285e0992711a4248848b0e2932463ad83f90ed1323e1968316991b0bb41f983e901820cdc20d4c8b82220712644c0eb1905321e0af8526990b03a440f4c8382ba007a52ac4e314a9217e24b885e963307ac5564aab89b22c6249bc4b51555223e2b689368a4b06344474523817a005220bc523003a1492209c4130022105a150c1e505412d4e24d8b5297430ef45d04a7386f229ca57ec4eb15f929b62af8a6c971b143c5c64bcb8a322f2a581c59b160527ae2d389ea97db168c5f64a85886e2a12621c35718852eee2278bba9627009c5894a5784a6295a640c11f028531fe24d892498fb16845034c7b83a2064a63cc3750ac931de1e482170b19049e00281f1024d31d60c58291038931ce0c2806b03fa072241dc005024a184441d4c718212118a321c0050c86248a637c18518362fa241bc59f106d31b636d896e98d712fc4194c69806e07540ca4c5f8986317a633c3c51449319610981a898c70f1c0294c61904e00844124c5f8796087c2c64c5d8b4e159262dc7fd0dba269a299c6b30a65316612c85c6907b0df441e42a782d20a9a62bc2810bc515562aa8678915b167c2f788ac98ab06140ff8886952f074c54b4c539122110a628c00100a5313e5618a2700e531364ab85d6989706145114c498b461eda623c37d0f6d2c160f98b04969b07642b7849108d61a8432e8b4c988b141437089fc98870b2c17d4c418702159261fc659178130f61e383b2987715bc5a64c3981660a8a61bc41d128530d61228c33880616c2618c6c5185f137c4884c2d896a1622615c385015616a41f64c29895e309e00281f11179309616a845c91971b9c372867b10da0e3c2d682d5119522964528b7c869b01540d5434386860d342964c23895615d23dec4b70f7930862dd8236983f12b44a34c1d83ba2d325d0c4a5174215d260dc1a9004227ca60cc2cd05f504c60e68131038d302e6058574982f16642e74c1585e225aa609c0ab0479304624d846a981f022c02d4af3908226ba268c56715e50f561ea84d10b9d30361fc896e8d23127c348490789c6241a605cba50d8930262e78c078dce254c4924c058b06050a601c43307651f2e24784df0f95246e250891a980302ac1f84bff823e04fa5fec9550ba11f2e16d8905087e15543e54bfb85920baa52ac57114a92eee1648bba97f31b142cc86b897ef07b40cb4bf5809e0e825f9c27b17e202f411a4bf183f2069a5f7c4c5041216225f6c25912d12fae26c84d497d307245c581c697cf000402a4be1835206940648be097cb061c0d28be384aa095c00a4be182a200525efc18f00052f7625e884a819f028c067491b89b2246a5edc375078a0e7a5ecc33b019a00525ebc18716552f5612d85c297a7168c2e285c104ba22aa5e8c373077a1ada5e7c69308892f2e25d811309010b6627382d893c7167c2f7889d1796278c00f4bcd851617925e5c5ef0b3e14845e4c2890bc52f1e21b8002978b17ec0bd854e9787222c06887cc92531ed44068928965f0ddc5978902978307440d84bbf8192014a5dec0cd018208ea52ac1d314a92eee19c82ea97730cbc18b4bb7829206025dac0c3056d2ece25386b69763031c07c4baf818202b23f2c1d70ad61f92587c343161d2eb60d381ab042a042a2d9c2430b652a66100827b1499213e01b884e952b01c40e3467f953219fa427c2db109e2a525d5c42907652ea61b986b8974f01c40e64ba5912211125d1c2bb056e15042ff4ba18d8a2e7e4488828973b09bc0e34b9b8c8204925ccc2750c4d2e5e2cf85ed0bc92e562f98588961b12f458640d181a2034c2e94b9386b6))) (q (q (ReplayFast.packedGroup 6 0x7ec6f94e3b80de000a71cc8f705d938de15781529b6f06146db4e358b4a17bc4754e3383fa37ca718c397076138be4c4881b17f6121a41dc15f107538b64c483b09c57180c32f4e29822a121a713c2ed066e0baa712c01b01ca276c1f94e2385da388619b82ee9c3f17e45134dc98e2637243c04e1d97c606aa70dc1dd0aed386639d81e30df1385e11885649bff1f9c6eac95517190bb617684591bfe37541be8aa51c2b16a43ff8df507d137fe2d4801d02ae1fbc4ed8c0107e2000c11680a305c637fa709c01f06b230062d483851801311e2d48c469c2316a43ff8df5100937be6e9879b1bde15da707c9250f1d38361dc83b107922c4a705c5771c13075c39c4dd38ace374c3cd432b86560b141744e078ef238163f387769c07097c0d54e0194ee15da6ffc153002937f6022802e9bf7136c3cb4df9971a1d3a176c2ed0b523634055823100060b241bb85649bef0a345524df5858a000a6f9c1850351110e34984430ee937c628787289bdf1d140eb8730958717f45614ded877615d26eac01b1ba937ae10981a69bd30cc41b64de7802a04340a94b67897a2d9a176c5a905da1fbc1f880ab046236cc00147ab8f561d040e887528f571e843d54db3859215921f7cdc107de36942e986e7111a15dc6d94de5830a235a6f1c42b100937862b3878d0ada1e6a311c7870c461e52522ca450b5d377e2b6875f0e261e043948b190df5369652e879c94c7376c6e0848914c613146ef87870f3a1e542e984d91b49377e5228bcf0ba61b9c372869310da10fc2d78ddd8e9a090c3934bcf8f121cc43cb875714ba1f243ea4a639bb637046d386e30ba6372c5e786e68dc71e2439887450e361e443ab8a6303a6090c3714ddb9b7e1d142b887908daf090c36b4dd98f0a1e6c2e98dd7914e243a6eac0ed01ca276c1f54dd1948a37443c34dd38ace15bc3a04dd189b21e526e7cd090aed37363cd85670f121d5c3cb874503ba24a26e5c781180e2e326e4c78b15561d3a5a6c505169937062ca8dc09b8f29d42be4dc594ea15da6e1c71b0f361cc40f6871b0f221e6c3f187449b8316643ce4dbf8ada15bc39e4dbd9b5e1e6a1f7c68f0ffa210436585d30aee1e6a1f5c3eb0ab60fba6ddc093012a030c02c4db990aa171a6dbc25f1b6b07e40d24db38f0a296c3cc4db1841e2caa6d7c7850f1a1e645c688a714b536b628787809b5729dc2be4c0b8ace302a6d4c2150349369e3c3878f0e321d0c091872e919f233c2e94da5914e10fa6d1c5c70b82094c3024da18f2a1e743cc84d10f0d367e3ae87670ec213443b14d9d8fa61d2a6cdc72d0ace1c7439587270f4224a26ccc33105d1365e2b389be997b2f8c65e48d58ab212e446a4d95812e28940054d9383ca04924b2c56712c91ffe1c287fe9b23041410681ac9b1f157c21a83b507660d7460c428382e20a0c15f4b83830e2e0a6c6c377165e276c1f84abf8ace0e941cf803107762afc0ca4d8b89822f826c4c18718b9361e2b585649b0b15840d44d7f886a35fa6c1c38100da0ee26c0c4350a3e35fe243847f096e04626bec375078e339402783a1066e27dc5948101035935ee1d883b305f201a400f4d7986ea0f1c5fa4d778bce17a42cf86069aeb10d425b848099cb0dd40278ce49ae727ac00f4d7182b604626b7c4a50e750d96217843106c934062cf85ed1a0135b6032802e8ad7062400145678ace15ac39c4a3f8c5e136451f4d1b81ce25e22b4c5e71a3607343e08d2c8acf159c2b48d678b4e354e6a9842f1ace177c2ed8a6f1a5310c42178d6b022e34a42b08d269a53045c6944d6b831a007c08b8cca9acf359c6b4c2910bc5359e6a9842f0a4229ba6a9cd671aa6357a6b3cd411ace0a5c14c86289acf35040c685e908fa332a6a9cd670bd2332468d8d251aa5359e14b82990bba18a400184391a32070c2434d5f852217925cbcb97052e2e5c3e78d5e9acb12c43894d638b4e08fa41bc8370b8a099c43d420380d6080c0e54d61822207326afc299003d35761d188ed00a5356e08881ca9aab081c6aa4d598b3e15926abc2f7155133766a0843119b915a62b487769a33007c1798d189aab0a64033c0670395354e68c80029a3701c468d4cdd99ba3502694cd511996346c6944d5185322e9a6a7c28d003d353617c8d4b851a0a3c00f47bd886a1ef26a4c02f0005351e17b84869a8b09ec11c4d4385a6299418c4ab980de348a41dc1570a950f0e1e1883a8acf159c3bf47db81da0d843ed40f381e62ae26a0c06f07020ee269fc2850506007a69ecd23090d34ee66580029a7315342a2814b02f91f062188071003211f43e04d378a2a200a69ac4f90a9120ee258883a9a6714542fa85e69a6306140fd89fe8f8334643e083b89a5f06140fd8b229a5b045c695c629077128262d28a0886831474687430b860e0d041854143828605040a381809a53348c693c4871a4b0bdc0014d238872000a690c9f300aa347e007810a907707dc41d4d1d828e05fa68dc51f0a42007a68cca7106fe0ee268bc2f30005198614886609a2b05540bf45b78b6e17e468a82bd05720874502823a9a2b0cec2db814b1a272ef400a4d1193d6178c687c51b003d2f0e12c8c59034e012c4554b23822a0722130c5410a76054a12fc26104be0052565c82717b603245914a538486164c33486db0dce0a8c52989091786) (ReplayFast.packedGroup 6 0x1cb43cc87850ec61c5c3a081d3121e37644a8868f04ee091c420861916ca173a1a9cdd31b8a1b1444884450ee905be051816f0f520d4c126860086a7122416a82411d4a0b243008cfb05c20d4a3d4c2e319f618020b7c5a9045a25a40b74331877a15d20b7c16f1bc2150429b82c9045a0b542448331084a007c0a9801505c20d4c3cd876717421e221a9cde11b8210743ad8c470ef60d4c5d08e5086a715dc4c886c5174a36b20a9ce9702a50cc6265816f88b20b8c130801482733a3c16282c90b520e0c56782c3045a04e425d816f030e08dc5f18255049a0cc474d8352876f1ea40ee81e10e110d4e00f817d06a505be09c84bb1d1e0b141c185a907e22b3c75780a3045a05bc212801f0a3236bc0098331076e09b26d7c1391d1e0e0c16285a9159e0fc40518eaf097608b40b78425003e146400a81491bd2152a0b7c10d05920b0c0b7801506621edc6d78e9b8a32152c0aa84869b5f36bc00f416f859205bc00f8237031636be08c8e9a82733a3c16283830b520fc45678eaf0272061c6f08dc10b52107411682d50912132c212801f02e608dc1208be31d423a9419882e10a9614042e786e7111a15d41de875d0f921d920b7c16f02a504e674782c5070616a41f88acf1d5e0b54244813904821df43e487748273122416a8eaf0efe132c6f08dc1014616a420e82c9045a04e400a8331084a311c00f81730a9614047358dae827310740bc8353003e08dc0a9818b02710d4e1a983610a950fbe7528ea11bc237043d083ef13223ac62878e9282731224096813902c20ae42808daf9b5e1e844c84eaf814616a41c1845905c60054212801f02de054c1178e7c9d5b17c44f54eab9bb630243bf4ea98ada3022753c50f0e253a963c487c90f393a8e54d85ce9d431e643e487849d3f2ac44c84e899d121d0274acdc10f4215dc36286cb0d86223443687af10823a5454d85d108d63a4a74acdc10f221cc43ce8e9508d53a7653b89909d131e4c74487989427250c2828a129d370d741b084869d1f16a47478cb31b193a3e1958e8e9d331e2438d873102461d1274bc12d02c13a5674a87971d221d5a74ac5050b9a294c3a84cd999b21cfa749c74f04e61cf2748c2431455372e39d874d04e6372a747cc01000536c60c3824d1b613a361738e1c9d0f061c743492f8d961ebc44747c994b61f244974daf8ea636bc1398740962f141439f434d830e093458b834c9d17061c5034e898b2a28ac36d8953111a1f9c3c68e1b0e9d3a1e5f182369d0b0e84741c049000501f603e82b69d03045c0e24e7f9b4a2fa2463cb73118d39f622585649cf7109c2f24e798356069410b80549cef0bc44474e759c9a28241af82fa9ce70d7417d4e718a4a000a42cc37d10b139be0b681529cdb1cc40f48756844706140fd81a4817702fc05d408d84460232735c2b9057a08645024809901215da734c227110d134639d874109a21cfa733c1d703de1bba732c7a10aed398e01380029cc304040d24e5f8e760d9c39f4e5d86ce1d426cdc7ab1b35396e1ad89da9c73159c4c84e27876a369601080028f431e843d5871c98b71e243ce8c5b1b49388e57482eb066e0fa21dbc1750a950bb650282bc845b122417683370b520edc7138383058a0b24712822d08b20b9425f84b50f6e36f4711800f1c720a6c527841a9c47376c1c185a904de1fac00a8dc101460fcc3bf841d0ba6382e37389531c0d08b62d48e270706389416482c3058a0edc176833705aa388c1ce8397080e339c7058dbd0fea16a43db815f02b609f42438603099208b409c858a845b09f42d4826f1c3a3964531822d083a0fca71bc211034d382e1768e2319ce16a41db8e2707060b2471282c30fea13140ab85650a7208aa3facaa51a1514e60c3810c876f16a417683371c4e0e0c16282c31c4a0edc22c8e0b0fd6096c55b8e59003e14e41b78e370bbb1fd42ee83628a73389c2d483831c4a0edc22c82ed1c161fac12d8e59003e0b0c16284250a71382e71383b705ca11642d483831c4a0b1417683370912382a72cc15702a536f61c185a90fea36f2717c4db0ea1382e1c185a904de106c05180cb019a0fcc70e8e17083a1fd46e08dd30efe1c943bd85d30dce22347054539870616a41f9822d02a6150c29c4e17831608f241dc3f30182106a1dbce2705920b0c17683b71c460e5c26383831c860ec23fac2930fe90ede7138e2305da0e5c16182d50912393471783b7107536f670b83f2876f09ec13784071b7a37846e083b70efe396437388191b5a37c422287fd0d96382a72cc693111a11142bb8e518e76075c393483b85da388c71382c3072e101c2d483831c4a39341648c47107538be1768e23080e389c16183970b520e0c7128e4d05920cdc25d87b7107609f408c8e2e90771804728829a8a7309840a9883b0a720d8c00f4e398b52055c11585649c4f38e41bb85a91c4e395e2258e5597be1592729cdc50d8621045c687769ca300746f4883a876f339c12785a9030e36c411e83df16260eda712c0ed1c49393e2138e4d103e1782726c427147538760c38e1c9bff37843cd878d1bfe1e4a725c7eb04b62ada115c22b02a539265f1823c9c8f0e5c47b4e4583c21f8a475c5f911d5390e07684251132007c0af84869c6f38dc3024e3f9c7e1d9a720c96f0e5538fe5c6875e9c7b032c06681aa9be7)) (q (ReplayFast.packedGroup 6 0xcdc0dd8261045a12d4654853885af110c36d422d845a09840dd82d70b4a17a472d851f08ea3324088832b1c8e267447b432b8706007c05483f285af04441cb8407066e0bbc1168111072e1fac34f825b080e10342d0826103760cdc1fa82d50912112c22c84b3096e2adc3db836f06560ba430283f300020b0c737834d0152007c19f83630a02374c1d883bb0ef61dfc2cc8dc70d8a1b0c420884d0b9e206406c875b072a1c9401c82d6872f16a475083770376044419b8397131238c21cbcea105ca0ddc72b4261872e044419b826105dd20ee3a982430e590236005808c84c3116422583970376044419b822d0b523abc1308adf0bca0cac1c185eb10751a7e2d4856307c208fa130cea502223abc71a826108960e5c0dd8337045a122417482c30b5239346238c7d077617a40c385010d3e367e2b3878d0ae21d0234fc69f0eee367c3bd4eb38d62254c5084d9f8fbe367a34fc7930f161cfc3d0869e9d4306ec088833706563a82757c5a908b2112c1cb81bb02220cdc7578adf06560e0c16187b71d6338341f94eaf84c211641cb81bb02220cdc75287eb081a096c55b86051bb216a419582e906de0e0c161841707e60d8c755c0a9003d1b063cc87650f3a1e543aa878f0e861e841de86c09c5f16c42d68e41048638ba130c5a908b20e5c0dd8111066e0cac174838307e6030400a8ea504b6098455b4ea5872e044419b85a9065606ec750c2e9070620ea74dc69b0f5e21b43658e011bde1cb45a587529d13058400f4ca99312342a642cc850da90e5e088839706ee06ec19b8ca91c5936863aa878f124e1d0a654c111072e0ddc0dd82e50b52313c62dccb307e5313e62183b090af0fcc11f818f1be914e625a82ee837706ec08883df07ba0cdc1168da107df2ef420d41bb8222101c1cb83ef0852109c29c83df07ba0f6420e833707ea08b416a848910ae26241758bfb076a00042b281bb0c06239e67d823a837737042c58c4f037601cc10b8c5b1d1205bc3d4856f0e7e32a43a1485782220f741ec8e7d05ca2f7a3e4c70b0eba28fc3a346e38bf2239a29cc3ef02220f7c1ee83d9066e08b416a8489097e131425c898917f60bbc204840710ae10a43fa85650f6e061c29c8da70476376437182410f92372a42bc5f110ad0fbe116811107ba0f7c1f78da199561faa5e7cbcf1b3e1b0c4208ea30efd367e611875a979f1e5c3b08bcf1d4532ae12d823a87df044419b83ef083603341ef83dd045a08ea1f7c111080e3a6c172839705860f7c1ee841d066e0fd411682d5047e062c1f78dd11c9a1dfc6d084d1195608ec67d874a87df08b408883dd07be08fc0c58187066e101c1cb8e9b05ca0b0c20e82d50912393411d824119f60fbc3008d9e9d37044411683df07ba0b165ef823e82233a3c1c182c5059238a40888e149c5316842e38e2907e136762128aa58852007a531c3610a5104462138aa51d1e0e0c2d48a63083a044474d85a9083a0b241c182d509121dfc6e88dc10f6e15940c38e890f5205bc21f856f0ffa1c743a186dd1b393a6e6e082c9091212d43db877f1bb6382c0b74aa5884e3a3c16283830b520fc40518acf14c610745528e6f1ba20b2416a84890f6e1dfc3bc8e9b1d3f15bc39c4e9b9bce1dd2744cdd10dce1b94349886d087e1e1c3c187271d221d325a7c187169d39be22c82e31bb333ec737801490af1694215842d10ae178a531c1110b52298c2fb85c094c7044425c84bf083a3a3c16482c5070608b416a85a907e22b3c6ec8e890f6e15940c3822f0b0a15fc3bf83c9140a0aec5314e89822212fc7478383058a16a45678dd9059212e420e82d50efe3a246238a631d2f061c2b24a63891237045318eab1d253a260888e8f058a16a41c18acf058600042fe8c4f076937662158ead003d04467478111070638526d9c17b04020ada6cfc2c9058610942148de91d36007a67bc3310eb5268615e8175003d044674785a9058a0e0c1f881110592171c1178c7c8a83171c1708cf6827315dc36188410b32264475885d28223109c74782c5059216a41c183f101462b3c20e822d05aa12246e08139022215046e88db31b3e376426789a11a6237346e9816f1d122f3e373888d066126866d08dd11b822f3c3db8dd302de366c4d08e889bb316a416483831bb238a611785649bb3028c2a08425003e08b426781711b5d36ce2d482c9070636cc3db8dd29b67028c2a084cf05c20b5420e8da11ba2370416482c3091236cc1208be319f616bc5e786d51082173c0b785011c5136ce05182e1002a150426782d5083a36846e88dc1045a12246d98dd91b9a34c45e74dd9883a3764744c7850f26379e578843e9bb316a420e8425003e044c0b58161046e14040c58991030e366a6d9c1771b5f17fc73545418b520b241c1822d0912116425b82e30f6e0054743877f0ef6374c6e0841d1b8a1b0c420816f154a0d4e1278e6e82df174c4a18cd8822304e42638de11d1e0b142d48139082e37041c183f101462b3c20e822d09120b8c2668425002a007c0b5815302c209045f18cfb02223a243d08e9f0efd04e674782c50b520e0c56783f1027205bc16283830b520fc41178db282df05bc25d84b30a82028c2d4822d091225a41a94ba58e8209cc3a947a98e9a22fc39d43539b8216a420e82c907060b546f3831d05c21dfc3db8dd306a6) (ReplayFast.packedGroup 6 0x29845588293052a000c00f851b062a152c1a88a84956308b41ef8b908aab392c2e0408184b61faa030c081091201842aa8da30f221e5c3cd8de1080e1d9c523cb871845155603084890aaa15845238bc701562ac411f4a478aaa018454d80811bc212246d187eb080e096c5b985750d8621045238561047228560558bc6900f0ab411f45558102044423180610aaa040c3f58da28f8f16645794555899a018604084c100c2158421b844d0aaa000c403800301561f1c11f826f01da37dc6e147c78ffe1fac12d8a608aab018422684370abe020435584c1091215545e387c7100f31645c184071b4a01041e68d8e8f8f16643a987170f1a37843968aef07b21d0450a841d18111556030844d0ac2020435584c11bc212243e38c5904b22e0c1fa8407034a00c45b981cf0afa1b0c4208807083a0f7c333826f1c7e15542e94807886e157c00180ab00820fcc1138c431a811f1e030844d0ac2020435584c11bc2044424487c7083a109440385c10b8e14fc12e825b002a0cf41f281391a9608fa09cca770271201e3f583df04b608fc1258e59003d1f1e21b85610abe1f1c40387ff0005201e20586bb178d1f1e00d801d000602ac1f98c43047e350414d406180c2122404086ab1bc21e6c260811108c6222c70086cb0f5e1e44084814d156e298429f853700060e0c4038a650f8d201e56f826f1a96370a3e3c3150f8e0d8a030c0810222118c44586ab09821224030878d0e2e1d4c3968aef07b2311c3a043d9924a201c61d406189820204088846311161aac53b8de1091204240a685c714c20184001841d168a0f641ef8a65003e08b4146813894c3063c609488b98b2041c3f540618222020423186ab09821224084814d0b8e2adc203853f0a6e000c5b98dab0d862104084814d1bc2298456f826f1c7e2f3c1f1823d031616646d586c30caa2104362889314ee17444458df11246143c030873c979f36ac361884104de37e432a832b051a16642e88df10a1e2f0439e4adf821205340a38237045a062c0548dfe94c30c541798362810302043bf41678f221e5c2818dfb09122b7c43686a512de28ac7488a6101720c7c31086490fce1ebc4a986cb0d6215dc29781ed02cd2b7e244869b0d5e1b14180412d9bf61e5c43686a512de3a2453040819b8202046f08489025a2b7c5e7841d1c8e370420e8ea30dce22342268437030e2a6c24489910aea073c1dd81a91b4a363a461c8c30ba12f3e2af860d178d2b7e096811108c6020408284cc8c1b061c56f412d9b8202046f08111091204b42af84370c1a107475186e7111a1dec09b85750776363c6d283a28c1b158454d8dc11bc22f3c3c98799178e22c43ff826f07ea18325e7c5610abe2a6c6e08bc7015622c41f9826f18861744373888d0ff215d2096ce5b01022a6c6e08de1022212245e7812d04de174437386e5111a21b43528c5b0f261e6426d896f06fa3a2426a4c5b9bc215d474d837d19521ffc1f683e90146316a654cce716e52f3e6e08de1083a3a8c373888d0ef615d409b83bb06ee0e7c231810319cd04de6e0841d195104b672d8081022212240968463020604dc3bd8563179e0fb41f9832d1a252f3e0c5818f0ac6028c1178015000637046f0831307d2339c5e78daf1d29237e1c183ed07d2028c1898014825b396c040841702223a747508137025a08fc0b080ab014602a400a80030706237a750c11108c5237e18988df003d3a7672d81111d37040c2314e8987ea0c341f44e6f865a106a72dc081099937fe08e8e88956309bc6ff422d845a04224d8cc43077102063bf8081083a37042608de1022212244d88e5b19ca2774723841d1561396e2448de11b82020420e8e529363391c3bb89b113ba143c74e89911caf2e3c53a4e539952391e604878c99532dcc558c5750d86210455885ce810302043bf4ba3820e3872040cba3030e02041bb8ca915bf02ac56f87fe995302040888377178e118c0838ce712060fa40518ca897471dec04084c11bc212243bb8377142a2d1c6e24a15988e0d3621b834d122b35045e348c7831e22c2040c8c7091202043bf824d030e378450a878d124a1ebc3748915171928563bb880f96e6185a040c77f0ef60df44638dc1098237840888489142a1ffc1f483ed188602045e38e4681030df4118880f07620ee41e68081010a2e8a723c4891bc213041be81111b82231c50a83ed01520fa43ff84630212053411b827d1c63000c6e3c315003d28565b985750d961ebc362886d07ea285470785b10482270a50ac3f516e615d436587af0d8a21b470785b10482394c1378a1518e2325e0098c9696e70ef43ad48c789820444244837d16e61ffc1f483ed1886028c4638ca9178e118a654c10718b700541898002918f37046f083b907620f34035877f08eb11d43c687990ea61cb43a0850f118d2dce1be84c109122dcc0c38565086e32cc56f4b738efe37046f08b7318b609bc3bd844b94ee3804361888d1082112a62dc18b149608da5b9c3f51bc22dcc3c687991d3624925b9cdc108e92b7e1f9832d1c91173654e823688eb3804361884114ee223422586cb0f5e04e474985cd08d5112e6fc85d11be22e34529878e88871e3c38c87990eaa1d0c0f987e2872f1e343a9872d0e822dcc5c64395829a09b21a6cc4318b508b60a6823a8377210c5c641118222)))) (q (q (q (ReplayFast.packedGroup 6 0x109c2d28b9981d203944d883f2970f159c2448cf696bb169421385e0968f01940014b2f880e168412c85c4948f0e846098acd1b1904b63f585b902ee0ae2030c061025a131a130c3770156063c13049d9928a339a4d7c3670ef120660eb81b2901f030c06281a6900b1d841b38764825b04b43bf47c787e6032c737467f973e20122e4c5a1080e24042e088ab13b202fc6c68b5c84cb13c413285c88c2f33ec13e82bc89ff224433f42a79292063c2b2412d8ef601840968de1054e1dd420e848909fe0ddc2038bd30a7604443bb839f0776203a27fccf70d8a13fc5cf875e89ff10743e342a780c21dd42448061025a13fc6f086170b421ffc153837712060fa44fd80a315d214ec1cf8b5d18b2318a407c5750f8f1f1c3614617825a1684244806109fe3784407837707d22ba430b839e901f122440746178776185a27fcde1080e2dcc2ba86cb0f5e13fc3c08dad08d513fe5a382a6864316644d742a797421d7a059c0b3054d04b609680610eea1ddc2448de110321df2096c061091204b43c28a470f3109860218d6c825b01843ba877d170e01846f08b990642339c0968261067213fa190cde1091215d41dd837700c210740098e2d091215d420e8b2f13ba2a4c190412d891204b2609c377073d2f3e12a8101030e06925ccc48918612e1e0308de109122e1c3c08b990eb92e1e2448b86974b0ef43a34b879bc22e1c3c7876517330ef430b4b87986233da597c3bb072e2772579c0a307e5299e0c38cbd002920662878818948f205c3c64a319652171a194c329087d28ae36786150d8a21b41228c390b61281e436889109ce33a419289d49323091c619483b986a2e6240cc5991bae173a40bcc2f10091f7e3ef8a58900b1a6c49247b18d4a21b44d38e89102d1b5e4a9888d0d660c02030c5a900c11b0669f81c68c1707cc0fa86ea88af01245ae406180c21dfa096c3771bda0e7a043c3c715990186043806110f6028c12e8475010e018443d825d081a028c22b84891c2e37843bd8599025a1b9c4468320825b04b4751841d04de28c44304457810e13a4030444b9b1e112621b8e3a80c7018c001439786ee1ec21b4c34306921ac44a9888e864315dc184ce090e49059e305867502cd0c1e0f681f70dd9059e183830906420da209cc45504c104de09b8ccf0b261e3c3a187550a12334209bc5d30b9e33642848e92810f021c0c380610892281a096ca9b1031021e0308449188e04e46e0806108aa3784244844b0ef6021c27e833b072e10746e08ea3026e1b9c1bb839f111a0eec53340878272112c3bd812d00c2115426b800f049e052c530841d1b82378424480870f3a1cbc3a18a9b03ae2642043c4cd1b8237842448167026e0ddc22b8086889704e4030844b09fa0cbc19d880488971dec096824f00c229840a5800f027213346e0845509ae12242258377010e1dfc22b877c810f0e941cf80530432021c2ff82c088af37841fa85ad0db6254c4468a670aee1ce44ee89251a19112e09c8de109121d6c225878f148e1e52225c061029604b46e0813909ae37840b384cd049e003c009841b153637041be83e907da0c346d7826f14a21b94112c6a509a904b60308449188e018409c8dc109ae1224112812d083a112c6e08de109121e842bb86c3108205bc1cbc79d02cf059c398412d9b8208941cb8377025a112e3c98799107628aa096cde10f4204b42bb879d108636821cbcdc1044a1b042d7883b06fa04b66e082251c5e0fd41f4830d1bc21e842bb86c50d4a04b454d84d4844b378436d86d5111a21046f78a9b0ba23994583413980c2115c22484d70912130427684eb09f214ec29e80a3027233ec1cb844b044a11d60c3823c8897062c6a2422599f6028c11280ed04fa2bcc6738b2f003d0e5e67d80a308ea028c36b8c47044a09bc6e08de107ea031c16081cf1b860e5c2bb877a872f1b14365886d0f5e16b4707422585720af407b82248273028c244844b0272061c7244139883a135c6238dc11bc20e5c5838a770aee04e4362879d0eae1cc443687d2960f2e943cd4af3883a37046f084891ca61dfa225c0a3089611d60c38e3d0dad112e244847504de311c1cb444399ce240a1cbcdc11bc2370c221844b072d11d626b8c470146122423a86d786fa0fb223ac0a31b82378406682390ac60fcc62783bb08ea1e6c3ce87571cda1b5c39847e3886e13042448bcf04de0a4414087f70856367c00187ff07ea110c3f18753170e1cb23f1ca7715e61ca438287e30e3925a62ca866e87cf0c5c6004341868201841f38293052a150c70987fe8a871f8400f43e78222118c6098187068201844b48be3160e14fc19e823f17c60c4405580a907ce26e42a14b0780c208fc05580a90fc235ca2a1c4c1023a007c28e800302c20c4c2a18b0698270444231834109820424030814d14c21f843fb8bce98130a5400f47e18fc2378a5e7c42717212e1e3a08595121230fc36d4af38aee1654362886d12121d3c38487e30e652bbe1ef823e956310ac657434180c2044423183411d16130408484c1029a325c5588a6106ee177c14982950006159456fc01f0a9708c418a83f28683044423184c100c22b7c0838aef17c60934199834105260a540be8d0f0a950d060c3823f07be02a41a085e695df061c11e83e10ac92b7e2608109098201840a3814d192e) (ReplayFast.packedGroup 6 0x3b2c21480fd00e60ed4161845d10f616ec2dc80ce9d970df41d883b305963b2658983f29d8f0df41d88c4307d13b160a8826c957b2af4544828d1b393b0e0c5806b04162fa2760c89903913afe1e4837d157a01ac623842518320ed2062c0c501f13af6160827f17613aee171845c92b7256c2e845b78b6e295a75cc0a308353a1e2d48e869d6f17c44f84eb5834608f2759c7470eba1d843b38c450e153abe54d89be969b1ddc5a687789b971e043c187890e22125c6e54ea99536175a402c8050ebd3a9626d87789d43004400784fc9d3b003c08388229d37350423a4e9582ca284a748c4c3042a2f82667c18717c62f940d3810700960052445c1870b52333c12c8e910b7210344458a611cf13a4662c84f309ea299a745c8c91cde140c54d87969bdb37b45e94e8983160712743c42d052a1792737c5eb13472adc4d18cf8927b062c49e40818b52170404085c29407280c23547fb87ea0fa4287830d0ff539b62d480a907da292c11e4e5f9cbe1d0a402c8050ecd39762618b1a956339743a6428b8b4a17d42f28ab1051539960828e5b828a05040aa811e9cb3140c26c848b1d6627f26adc2071ab5394e09a81089c9f153419ac3350a8d0e261c481949c97079c3774e49843e258a464c4bf119100e601c83909a8b090c6a245dd862a1772622c4d918892f0e14b8bc29c8f03b468d45bf8b4616fa721c5991d5116de2db8a4e91bf16a446f4e2f8b52231a707c2f71c1d35f61098d7c95972f645654ccb831a332a5f9c25717e538b60f3892283ab0754491483b8b2620ea16bc8e305ad21762b7885c856b10dc15a416f8b9605ba2eec2950bb92f462b38bd0988b1664622422383f2088a65cc56d197132be2fc8cae90af16a442b43318ace0cc26dec2951b79368e2d18da28c8707ac32146d18b4e1b420c9c491032520fe2b3883e99e30634678412d97b204b22a0c5a30a810f660f283d89c03159c7004dcf8b2a3a4267bc56719ed371613e82369a53159c6e74ce18ace3712404c56710112f0e2908d28895b159c25649138ace244a2dfc187178516de2df85b695df004c67048d38ace234a33cc5670cf1132e2d384ca87bb0f745774e1b84fa2d3a195c5a90655384e0098e869c1f10e47214e098b4a393a6ffc5671c35213e1df884e999b15c46664cd18ade3342348c5670d2124a62b389289743159c5d04b258b422c92576c56715d9265e2b389969033159c40c43218ada0c82533c5a914cd2ac62d28ab08fc316943f04cab8b4632aa6fcce1318552b2e0a88aca85070804141489f8b42227a5f9c18517e52c162b38b04964f168c5934df7822e18a24a5c5671295245e2b389168af7159c2bd45798ace15e22bbc5670aed15d62b385748f6b159c3da4daf853a36ba132c5fb04c9304e2038c12934716844d14a618b522982475c5a111d51eae0c887aa9bcb07e46f24c598b46316257ec43515f92f660a88bd88a17142c3e64df389d217026f7c21f15b12c663c1872b0dfa2c6438a4cbd997a1e22464c5f70b422adc27488c90b8210dc3f5814d0292279c6cc854e9bdb1684205840d0fd622ac2e18de3829228362a7835506d923262d089a309d2232215ac45d141a0b4a111c10504460ad40a24de1893a125438a4dd7820a088a6e1c33708b905ce0828215028a05040b9811e8b1f087c2c74daf9ae6076c3764dab8b4a006c59b85e901ca38941f683f3192e0cb427e8317086e11726d0c1ff0b1135ce0e881d50de12e662d285f10bca2ac43e2851d0b4a0df45cc801e9adb1df44d7c775135e1dda402c8050eb935160f38037123e294a6a0c023017a0152416c7750eb61c3c37b8739092220b264ec7750efe1c3c3a58c9d0e71344e6888d130835344619d8d109a27033406382c09a230ccc2a74d0f893a1c42686c4d90e4d2e4e000838517260fca678c06f17d1333e2d08ab713462ca265ec7310e362c643814caf8fd6103420582090dc621540bb812d05820a1407c4ca98596000a62dc94d071d2d363ba877f0e1e1ce45a6874a989f13dc0884c3f86fa0fb41f48c431c1930e60ad811e98671e54284879c905b00dc4164c2384222732511c18500320a1408d8a22935f26bc3bf4b91800201ca5c3cdad0f11268e279840b0b8124e60e9872c85170a24145801e8fff1d1c38f89230de11f8e0828df28653321c2f24325864a0ca23d0c101044515561af835b05a6000a2a1c02712720fcc19683ec889b158422681a48363018421381b0868316544d141b1836201845cf8061068216942748542868301842d2853b0682157c21b87e30c1a000a2a1c5ed0aa913b627684f90146110a29bc32d07e506c603081b10bda169467887eb09e22f520d8c061084e01842d28b9100c206c43cc87850b4a0a4c14a801f091214dc3ff87e08a6f0fd465041b180c206c42fa8b9e836301840d88b9e89970a4468841b180c2109c0d880610a6e16943ff880314120a4c2a141b180c217b429b848907ea132c5c386c50d86195443688910ace2824330826f0f421d3439d81dd03611e864d388290ec9132e29d81110a6e01842f6840519ce10241fa84cb00c2200c504866104de1e8467281011c3a0e6432247a18ace12243d085770d8a1b0c4368655184630c64d385950e9a24243934c238eaa1d0c5e0872e973f16941be842716ba2ac45c8851d003e)) (q (ReplayFast.packedGroup 6 0x1e1c247867e8ff71ddc02b84c5041216340b9837d157a0eec53685a90f971d6c3a587750efa1c943fd87ca957b08244ac8d9c94db17dc5f748c98412062c55e417382e61dfa0dbc3211d26174a0b9c057098a37bc46481b71bb600240b988f494770df41d883b318863b2247ac75b0e961df439c86f70e4a09cc6a248c59b5e1f223ffc27317191f1e27c845c836f16a41be818b0412311c4ac8437000602ac0378525005e0a3c6a58df9084a1f1a09bc4c3042a399202cc77512361de202bc0571b8201641e4877f1ada06dc6ed81370ffd222e55b8e0690c316a41be860c8fff2a6c3a5873911ea1f26139895a88df1cbc3c7871907b21d0a09bc0571ada06dc6ed877f0c06258c10a846f083a04dc372868990da1d2c3bc877d1b9e1c92237c0570c0601646b68963042a06dc1e485a9187e325c5258a610b5230fc261837d08de26c41f980a3002a0cec19b8bc708b911be589846e836f062c02c83c900ae180c1be8c47086e000c055806f005e112c5f481ff036e032c02d444b8412258a02cc05700b235b21b7c3f3191e0fb202cc0591bb6015c301858709121dfc1b7841d1c16150a1b7c587027216a41be83b107663b1c6218c9707e6028c0558b13002a2f1c462833b0fe1016602b8d6d0896311a02bc5a906fa015c15380590efe0dbc39c87770ada1a2420e85430dce254c3ff436f80ae0df42d482a70efe2a6c20b836f10c21f22435c41d1c8521863ba874b0ef21c3c16d8aaa8fff2a6c3ba848f14211a261be85a9054e30fc20587ff19f20bc434447ff8e721ffc3a58777091e09cc4aa47ff95361e043a687830e7609cc24a888a8d130f2470683b908df01cc074823a86df0df4624820912b227f46ce820912b20df462485a9077201c400f818305a2000a0c1c3e906c6102c1b7405980ae16a41be80590306376c430841d085201cc1da82f108de372c4358a9b0a861b9c37489530d66324c3ff874e88df376c3bf8a9b0a861b9c32789531476212c237875f0eba1a243b0446f953611bc3a786fb1c5a1ca251dc489142f11a43bb486186fa0ecc7658b1300e60fcc430801b191d060e02b84171476060c50b47c98f921d820c1cd9d051a10941be8c49031616a42648c190b0e16341da822b037e30842e3825b0306058250bc37d142e312251dc37d189208244ac8d9d142f28ec4fec2cd000525660c5828d191525566ea888e91171e042b6888f12aa26fa02cc05700b23b0c5a6486b8f221d5c3cb87451cb21c6a3ffc78b0e2613644fe41b983a2076438241538e661cfc51f870680b316a41be8ebf1bb61dfc3a58059030e09646f585651b52000c536804b0202017444f841d0a861b9c32c873904e606e202cc0570efe1d2c75f8ddb082e0df402c843b059a29b41d8805d083a150c37386590e7209cc0a9422b8b520f7c0b5c5bd0479054e06787248277343439540cf83a206ca02cc21f15b23afc59d85a906fa341400180cf083a10a46ce813b09ae13ec2dc815300b22cc4186809707e204f4099823102c104ee10f8e29081a1fac1ef805901f632ac0b5822b0276025a0a9ca9b0a861b94352859909a9033e1be80030b520ec41d98ec705960bcc034801f08161fac67c85b907e605ac118815280af015c067875a80af015c21b856111160f2400181b708161a6667c8a60836f02ac1be8c2b180210941d58317005e004402d40fd82061192067c057086e158444585a9000602ac067841d084a10a400f80fd036e376c34c82210b1a363c244805d0efe150c37386590e723b4413988f503651a6621b8643800601946c741b7815616a41be8ec300de0a3401782390192016a07ec5a900ae10dc1be80030156033c212841d0ac2222c2618a250b0e073c104821f036e30045dc80fc836f16f453040fd9bb602ac2d485c704ba016c017805d0efe150c37381b701f9150e75483211d2506de3278659036e1ffa07ec71d0e7a1bbc190886b1245033e1be83b10766150c1ab83f280af222c1be8c491bb6015c3af87470e421d9c323873504e607444ac405786fa34140c78c49111616a476686990792015c50b842901fa2f7c321887b081a033a321c41d1bb638a43f583df195609bc66887310f221c6c3818de10c8533466ca8ab79bc21dda50bc37d187e102c67c8ab70afe2a346fa82e907e60b0c70646999d9a0df46248ddb1a0a063c44585a9142e107421286990fd60f7c6558cd104de08842c684891b2a1cc438d86430e0536567058ea899a33b342d4888b06fa3124682818f142e10742128d950d330df4682818f000631246ed888b0b5238a426b887b01460fc44ed82cb151a0ed4244805d19a21e443ab87970e8a1c6c745869899a32a6c74a8ed119a21e2c39583d90e293b46721874e99a3334413986e70dd2196435981b3128e07443824e958e661cfc74a87069b2b3b341be8d05031e16a44458c49142e376c205840d19f20f7c02c8b2d0476365413781cf03821de43bf881312b61ce2714c5a91c52171c1898cf8942f0df400183b107663b2c16182cb00d22a341f483f30816103467c8a1701f62adc2c08d949d9b0df4682818f1892222c2d484c31d9a0f2402b8bdf1da230fc21480fd1da621ec067c25d019d3b4e22e85c705c633e2768c40d0fd621ec767c10308bd3b36261837d1a0a063c62485a9144a161c001821f00ae) (ReplayFast.packedGroup 6 0x44c1ad8528936f0d6c1ab847e936312041af8482934336bc725497987e602ac1188bc70ac925a6104895886cf0d9c38048eb84aa08f2470c497128d23763ce87870f2a1d54622871891873a8476248bb84e614244ad411f823e050a435cbb7028921866a0823c905b238468787808ff7053c08746ab81860b02344c28d047d19fe2c988c286cf1bec37e83670df11976558874e88df2a6c2e8436381a20a8a176c461029e1172117c7451cbe1cf20b9c1d1033104b610f8a24823b0a3c4bc405780ae109c2d28b351732015c21385a506fa047411782a7025a061c2b2886b000504b602b8427045e04b415a82ed0b4a30fc1be811d054e05cc1b187390eea37441fa846f0e4a0f24039883d05e220b43bb4173823a015c176822f06fa169415382b502e60f242bf807316ba0d7c41e446f8cba109c1be8e4d07660bc4179805d1cea09bc237465d8ae21dda237c65d08de1d3c39489690f1d19763a3876512d21c82237cab511750d8e00e8def00e6346400142ed80ae109c09682b50b4a08bc61f811d06fa007c1498a090e721dd42808777177a15c4247841b065a27f41788c1908d2159434d81870d110ad659b8802845f015c213812d0b4a0df40c586610f6e08bc2378e6d056a0d6c1f48a4b13090ad621385a5052217943308c83183231d42c18e4c845f015c21386610a0204b41488e2f023a08243fd895900e2007c6e887770fc20fd43ba848f088208bc3fe8551055f1b742d6877c845f123c501412d8b4a109c2f589d70bca3a1c1488c87103e0d6c4fe411d80ae04740968057084e39bc2d28c3f192e0ad43558bc70cba292c53041738b4a109c1be8e4d14760ecc1798b46825b015c213811d06fa169473784c31bde28ec0048dab025a007408f81430b062d741ad835f13f904b62d28427003e0a4c50485e519060564602411d86fa169414887b71c5e2f1a02bc057045e16a408e8e1b1b3904761b18057025a0abc117841d10c217f451385a911ba376c33f811d1b3a09f40ba816104fa14040b9824105da08ea0b9cdc10efe05cc2e748dd80ae0d8c09682af045e107443085fd144e16a41be84bf18d616242c383ab1182000c6ce843704fa05d454682e30c2e281447348c18b52063c055802f047a032460748619b82376c55b877f1c163a8a2dbc3c9076108be02b8861055e16a41b18c3f06fa16dc15385fd144e16a41be800310d61594117827f04fa2b7a117c37d000617f42d4854f176201cc4d883b907e60bcc11789a08b6f17f451385a9187e0df425f85890b6e0aac13f827d1a22007c20d88dd15e5218615785a906c630fc64b812d00ae0df46b682b50d5610dc00180ab07e60cb467d8a608d570df42d48565030e042422f81390fe10ad619d84fc855f0d8c02b85f9144e105c13f837d11d616a4153807304fa0abc1788aa6855f015c355812d156e105c137877f12aa1dda096c057025a0abc50586e31ad90abe02b812d04360d8c2d4837d055e1b8c6b68a2509860f241d583a90012396c08182b50006063c055823d005e094402d42b59b3a09f42d4837d056a0b8c67d8015014608ea371c21b0bfa28a2157c057043604b41b185a9187e0abc6b685fd02f6131468942af8b52086c61f812d10ee289426183c9001216dc13e82af190116de1be85a91c5e153c03989b107720fcc00180a310d60b0c20d833b08b9153e2d4801b003202a4001832b065a239a096c21b0bf21b8c1298a57144e1fac09681771d790d8e02b827b06c6105c0c5820515123a2429285a906fa1edc5e3811b02aa08fc50282bf0bfa35b220bc5f90b6d0d8e02b8205110a01c413d852503162a242d4837d157a256400f8003062a0bcc1f983e9014632bc20d833306760d8c20b85fd02f613142a747cb80d6082c7608a88869b13146f7417391822d3202bc77f00ae25246e08173069a11bc6ed837d0b52061c2b288610f960df42d4846f030e1594435843a91eb153c2a2815902f921ae16882cd13f9218632e87cb883a06dc37389530d431ddc4f9870e8cbb10dc430800288df0df42d481870aca3b0c0ff8cf118de000c21b8c551a823ad21a6c77f00ae252423788f508de015c4a48c470eb605cc3bb86f70e1e12741df886b0eee16a41be834d0f9511be0b9837d07923b0c6ed865d08de1d7c38587350e4212741ec465d8e9e1ccc384871f0a1e12740e98a111da21a8420e865d136e0eca237c17300ae2524761846f1bb60f246e0837d0e720e2439249f3893a2492237c78f0eaa1c6424e846e929317dc0408bd311bf1034455467f8eca1e1c16d8da682e71dfc02b84c511be05cc2d4837d0cfe376c4a48187042a37bc2b28dc1054e27cc0808a670876004416882cd00aa069c120877d13fa10745a686d5108206da5a6ca1f1663137c3ba49fd86fa3ac24a4c67f00ae131446f8def11e924f6436885c8713090c13981d110ba21b444986b9071216c247acddb11e9237e2fb8dec91932c4444747fb957a08240c585a906fa24f41dc89b1038e0fcc14788990156345a33fc17300ae29b4464820912b2062c1be8c47129237044fe8abd077201c400f833f0ff6306c0808a6700060044188836b11be01541b183f5034e1404120867f0ebe1e043c782db09be32944d3467f879e15b4598867f0b6221b437285cf0ba203642114b318eba1d9424788168cff))) (q (q (ReplayFast.packedGroup 6 0x26d44eb8c8c8307015c2d4805b02ea0e140558c2b003e0fcc28f831113ae1a620bac293199105be02d85a900ae348c001815310ae332400f41538a3e0bd423f405b8b52015c0ba83e50872016c05480ed0589016e02d805707ca05d42128d23003e0a346b5405b80ae016c25c83e50abe05d40a985fd106616242c38d23075623020a9c05b1292015c25c83e5087215842af81750b52348c0558183003a146411e815302de121444c8e2e82df0ebc1d4802f033e16320a9c69f14960f9a02dc05707ca10e42b085a900b6054c13d88b10005054e02d805707ca10d42b08175083a16a40a984bd084a348c055801f04fa08f420b82411b8237443bf877d169a1b5416b88411d3e28820a9c05b00ae0f9421c856102ea16a4212838300060ea40558587100e163202dc05707ca05d402d84731a46054c2128d4f1995054e02b805b07ca348c05585610b5208f40a98e9f0efd054e120805707ca10d46918471097a157c0ba841d0b5205bc12c8cf904b608ac1508c0104de2044759857f076a01740328cbd1d6628a43ba874b02a6175c37387250f53196406742a180ae0f947178d2284571fac5254183853608fa0b7cdc11ba2060a09dc8111801016e02b83e5086a10e42b0855f02ea10742d487ed06ba000c05583af075208f401785870b1a0904018819f0192180c11581cf00b630043e5821f061a38bc137813b0f2e1d5c398871b0f121364150413b8f5216640b786e70276247c64f413b8b3205bc37386e50d4a135448f813a8f531ea43b387310e3625443c447ed80ae0f9421c8175084a0e0e3f68899070612121f2c3e5085205d21f2c05707ca12e446e43e582ea10a40ad817500ae0f9420b827b04fa007c531835d16ce0caa1f2c7ef00ae246c25a84f70222056c0ba83e50006109400f827d1c5d28862e786bb05b628821f2c001136a007c692827d0b520b4c1f28a038626239a48dc05711bb05d419588571c5e292229cc75504e61d0a0adc05702ea056c21484b90656215c29c87ed9c5e000a29cc4b906560004524432b86ba0d8423f415b82b60cac3f6805702b60cac46e81750b521edc29c8019000614a4501891b16cd280e2d4815b02ea237429c80570656000c56f891b85962b3c2058cf9168914e602b85a902ea0cac52480031a4a383c29c8cab04761fac48d8cf88a73015c1ef83e51c520b4c19c853892370c4c1f8415b8fde056a3d4c56f04621cea0adc057140612d40ba8dc11ba213dc3bf81110efa10a402b84bd096a16a446e801f02b60bdc72a415b80ae16a446e8175083a056c717800305a60f9411d823f0482062c2d786d5123621042b782310f51056e1c1815a8307060c48d85ae949334944fe4a0391ba015c56f8a030032215c7178d2494072374552817493e705640aa848092371b6c36a8693108205bc3b3879712361e2246ec42502e9060e3ce81830e851aee551878883071d5413988dc82eb16a402b8183129205d42af8d23015630ac29b83f306221a6229bc5a9015614dc61542cf94960b3c34fc0111491152e3a5873917821c920bac057030612e42d487ef02ea145c4db847f07e60bd46594175830625240ba80570972215c13f80e9015216a450183f3031e000c1658858830716a402b81830abe10e400180ab18560fcc196854b0d33106c0668a608a9716a40c1855f00ae10e400180ab07e630ac19686988307060c00e817500ae1a7c13d854b06b626dc1ab8b668a9705d40c187ef00ae152c2d483e907e6325c05180ab002a000c4f982e305ea0b4a34fc175030616a43f7801d00361edc14d454b8fde16a41958d050a96000a0c1c5a90306157c34f8ab1015614de29b86ba940716a474b8e6c830705d40c1831784fe09f400f41838fde015c0ba8383030602a405588991a4d060e02b85a91d2e05d4501838303060fcc1f6832d14960c5c70b82cb02b62a9a501c18302ea015c42b8adf0fde02a42d48e971cda0fcc1658bde90af27f444c881f0901060e02b81831562102c42b418382ea060c02b438382be14a2118cb1702a5060e19587ed0656060c2d48d050f6e08c41f9800305962a9c0af815b82b6121a195c385031e34120c1c5a900060e0c682823107e60b2c56f417580ae060c25c8e2f1a46233419585fd1c5e015c25c800307062e642a7801f02ea1464727432b929238bc02b84b90b52000c1c18b9914060b2c19583f30a32028c240841b02aa0cec1998548973316a41f483ed015232a44fe4a039292015c25c85a9090611fc0018c83070602a474b8a4b047527ce34f80570fde000c64689b585ea1f4234fcd2300ad0fbe2fc887885df17e452b418380ae0df40c18e2f1a4627cc2d48c8d0d3e000c69282d3065a0fba0c1c0570d3e0df44f985a9081633e417782f9077226d4691818285df102c17788578d76348a177c40b06fa16a463e86bb17be0bbc692885714051a7e2d4837d18560fb469182ef8f6e3494706418380ae007400d85a908160bbc34f8565031e2f7c2aa82f51b8e060a58cc01d00360e0c6e383e895e71d9c398871b0e06213c3c44adf890611fc0ae8528957b12f408984829563015c6158d2294071fac34f8a0305a52a9e2948b6694cf2abc3bf4a29997a141458c4a0387c632aa4fec483190611fa4f9c5a900ae10d425a837d188e15940c780031a4a120c23f89fd19ae) (ReplayFast.packedGroup 6 0x14de3bc83310aea1b1444888c0830705d4213807d0b4a302450485e50f6214dc29385f50306007a29bc42702ea0df429b8c090b4a28a400f80a90a9e0fb23d8c42702ea007c05485a50bca0df43d84a298bd2179428a8606944301043f14a15820a11924fdc567170127662b28a1507e5273e0828213034920763de8115136a355440e49b5822a35d244fc00300fa169458c8e2112351ec61f685bd0475151e1988793094312943c1433189561282154c75b05b61dd20bac175052701f40b7417582ea1dea127c75f0e8e1cd43ae848d1bfd06c621a8cc682eb0a4c0ba851d141105d60d882930032007421385a5141217946418607055226d42d28293084e06c403e81750eb607043be877911d61ce440985e516a6181c387829d049e282c39281d70f661b14365886d0d6625bc4c889810802186a127c37d0efa1dd43d886c5066106c614984270362062c1278e2f113d06c64da8427139e16940ba81b10a8e1e8c21385a502ea159c3bc88eb0f661b2c3d78e04936b109c2d281750eed237e411810300291f9612187e48f4f07743d34547852616942f785e4836314740d885ed136a2d542a3489f84ba096c44f80028a8f055c2a388df13f5273e0c38259049d26d628e85ed0bcd26ae67d82b88b9307a42e4890892ff1264252878092a3090463d491f8eea18bc387491d923a1e0a475c49909561e2a460c0590eb50e6667c85c6869f33ac2bb428b85160fca1a0cbd919bd0ca614b8d60856b399c65d86ec85170d5c4e74289966e03942f4424f8b4a2dea0ccc43518b905e65188b2919bd05b6395849f0e4d01fe35a854880fb06643bd807d0512339c2d2807f0502384a03fc07d0b4a061c63c8289080a2f8c2038ce7084e05e40cc88eb03620ca41a78bfb19ca28ec1cc8e1d034e0404113407d923e06641448407080a339c20483f5084e05e41bb85a50502093c1458a09118e0ad43be8341077627741d883b31cea0d7c161801f02da0e8c03f807c86832304001843705ca1554176801f091213342ba81030d8a0d046ec491f83320a24203840519ce0fd421381790b4a23ac0d88329123e1e8c1a78c310db62486446857709db12643bb434f86ee13b41a78003086e0b94176491f8512101c3be432985220ca2475c19906ee169430386d1056a17941488c87103e38241ad83b9078e3b22460c79f1ba225fc2ba434f815614dc5c983f3069e15240a48a60865316940c58661047e147428d8eaa8513109c0bc83770b4a0fa41f68c4305120ee401380e30fc2007a144c1790b4a0ddc21383e918860fb400e801906520a2476383b9078e28242f28b1319060aa60c582a913090ca60bc85a506ee109c1f48c4307da0ca428e8ec707720f1c504829716250ca600e842702f206642d288c10c0e0ca42f048c1803a16941bb842707d2276c1f68b5f182602f4011829317da318a406c931101a33a22e4c6db09bf22342bc436f84262f82165cb270b8905e6213837702f210d447585150966282446682cb10ad05e6475851516ba17d4504826f0332172421383770b4a05d44608803003e0be41dc83b100ba0f1c35f8b1307da110c1fa81790b66122425d84df19c2159c36286c310da195448f89210eaa1cbc0678742814f0dbc053800291d706644d584070b4a109c4a884050da2147c47549ab86ee169421383ed07d205d461580a91c61264e68485788597006c16544a189421e124bdc795093e1e1a22ac455022125462908cc90bc20a2430345c98bda1722490c9a71bb9247e4bd87430fca1cba48dc439136a007a475c01f1d0e0a5405488ea895b136c25648eb91ce181a46ec43505ca395226fc7850f321c5c26f89a7095226aa0bcc00301560fcc1a78357090a04640bc854902a22982460c5a502ea1984148818b0a3e2de400f44df8f0a137c3cc48b1822635d244dc6910e9906660cc84271a160bdc17c83770a6e000a2d9c18711d50b2e2d285e901ca0dbc1f982cb137510ae2f88a7e828704540a14199884e342c1e2819906ee169414887b7059a39d21d5c18b07b9066621585eb0efa109c412842b0bd617c468582f1078a0eac2d28a3b1d8e310c1cb826107ea16cc0968bc700060b946de8ac9141200c403f85010e962adc45881990e7a1ca426d889a833323041218c99032a066432885511325230638e8705190a3902458c73f11821caa2d9cd0b06ee22c456480311ba216cc3a548c18b2a05ce12181728b671ce439282430b66074449048b18586388a44dc1d104860ddc2c681391135030e07d80c3018e0e8244dc39f07460fd401889210b6516de2518906872f0f2c1bb8bf5009e085c4ec83cb042e0e5c088858c885716942db801b003a10ac2f285e1103e1fd2403c3cb16751fb610a8bce8b6f16dc3f6852716b91fb65cf89e08d332eec08845b796ba16940af8e7a885b2c9460943e786ee101c59785c5164a2efc1d243e58b4a10ac44d43ab8b4a0eac2158b34875716941d585f3003e0a2473d43ab8be616942168bcc870b06242b2438390422a34084801305d10c4608a82090d2e27fa167c2f70b6e1afa150cd21110d05be2d4805b02de10b47438b350bd6060e0548295085a006c2d4823f030e0b3c11d416f80b6109c0c182a102dd0b5e40780fa8543015c25a81831a46060c02b85a900b605d400f805b0b52015c28f87ef0006)) (q (ReplayFast.packedGroup 6 0xeca2a1c4c5109511ee45f82730f521b9a0cbc5a9120500861e2837500420e841d1833705d600041618a7300e6014e07583b080430f141ba8197083a342c41280211aba014c161801105d5065e014877d032e192c420877f078a163410d874b0b26092e45f8738832f0f142c681cf020700c407ec1970e4900a61e28375123617ac2a18def1096155407e8103081e101c2de85b50052158421c8bfb07463694713882505f2092c2194029878a0dd42b28029065610cc07583b505ee0bac1d180251ab900a61e283751a16209417b802905d63572081c0fd0a8637bc48d85eb078a163410485550012212c2fc881906ea2f6c4138ae91282040c3f682c305f20bac008801300a6318401284330032060409f847b1a091fb61ba83b5076203ac41e41038256334c1758bfb147103f62a1891b0aaa03f421a82e705ca1fb441388e50206011c00a48e585ca10d422f887b008f011c00147ed93ee16e47674555878a150c2c682091bde246c2aa80fd11f21fb441388c7918e0d2a3f6cb1313ee16f42da85b90206117c2b0823c81fb150c48d8bdb13ee16e407e45558a8637bc1e2884b0b1a08241e2881111ca23e22a1c91b0bf217ac40c83c506ea160425e87ed1afa150c0358a930aaa23e41ae88ed18262cb4219896d13f204cc0e545438bd6376c2fc83c506ea25741da83b100ba10743bf85430dce19644d1c7250e961ce413980ce931f0fd45ed495d8bd612242fc82f10efe376c54d895d12f316642e8895b0e9525763738953142d256e13987388fdb12f41e2895b17b620443f689f692b712f448d8581098623e4472895b030a25744fb85bd1cc1257648d8581097a23e40378185104e01444ae8b2912ef398400a495d85c2000a4adc375078a130c25e88f911ca25741d0840f12b5257603780530022256e5fd8c4892832b8420385a115a123e61e2837511f1246e1e2837513c2162c40384c3097a0854104881111ca23e657f882491cb0f141ba883d118f006c075889f916e342a41ec34b00e60e84000840f05d5206626285f713c120461ba83a31aba008400087e1904a39cc1da47d18bfa289a271c1070029128e25184e313511f3e1dd8375073d1f063bc8777038225dc3bf47b199221df23d5c3bf0ded1e8e0eb84a517a11e3625e85888f0b168c4c746ff8ac2158c16946d18082000a363c33b0829018603e80608c3b0e1c472460f80a2085c1e58ce3012d1516306801d02b21ad42a2460d86aa23e22eec3730ee516960c381a717ca01440a780148aab0f1c3df454f848609cc3078a5289bf10d42b2442784e61b1c6ff40818ef61de404084ab083a01f45b985750d8621046e989430efd02063be84270102065420e84ab0e7201f453381c11c72075c0f181e10e4a1bdc3878263009e3642213c7790662109c3ba408789be1b9a040c54f0102021c3cc40818102107403e8dd30aaa1e5c3c587510e7e150c373888d093237fa2aac54f00fa020420e80870f3a37043a187550f1e2a6c0ee84931c71153e040841d00fa1e7c2a7879b0f262c1c3c685031899153e04087390f3e107403e8dd3032a150c373888d1bfe1d2a040c77900fa374c04087990e861d540ee807d0f3a09cc2828dc112b513465b9857881030204043c07d0c0a268a040c779083a01f426880870101109e03e8dd3083a13644a0819580fa1dfa040c07d0c0a168420e808109ae153c2e2824104b2109c3ba849f032a1e6c3a087531b3616644ae44278c0a17141208427032a1e143c486bb1ca20e2e2cc8e38832b374c2aa87630f361cb44a185990f561b9c37286b90c9e0e2c0ca45558f46244a2a7c5a107be2f6411e823b1c1e2f7a29bc76705b61e22268c79d0f3237043a1875512f607742828e38884f37342688dd31286109c37387850e9a22346ff442789b2379a043c5a906ee01f430280870f261e543a8873f03ba101c59782cb0b8a1cac1f2c241157d021e20e807d1ba6021c3ce87990e861d544a1897b108637fa043c07d0c0a16a41bb8407165e0b2c2e28c1316be33e4408808707e10dae0ed86fe86b712dc58d435789c21872149c70903ee1bc2115c4e516ad060e21a8d8682eb12f449d407d852601f43bd416b8f823542041c8190e8501f60ba807d0106060c1be84270b4a05ac1408a09118e0d6c5e383e907e6028c20d83370aa905ae21381750106060c2d2816b1412179428d860682d70df421385a512f20c540b541c3886a12cc23f4175884e0df40e183b10776060c03e81750a3614da0bac42706fa070c0c181750b4a0a9c0418a090da2178403e85a500061f8418a85dd07e60dac75c41c38106060c1be835f05e6070c50441758b4a01f41be8083084e32340c1801b02ea2c5448d81c3850205ae213807d0b4a000c6158c970c1a08ac5304083884e060c0b5808306fa1694330818b06b62762041c42706fa060c0b5835707620eec41e81750b4a0f9471a87cf0ace070c041808500ca2f1c0018e970fa21e8c22a8579023e1b2c55b87af1c0d0d5e1be85a506be0d5c4bc8a0887cb0be46c041c380fa16941e68a3a82d7109c0c187cf02d61e7c03e8b730aea1b14448807d084e1f3c460416b830605d42d28b1505f2147c41e816b19ba070c69e416b884e060c17c883d07ca169400d81750a9e01cc58988ff02d630aa2a7c37d05f220f400d8065113d) (ReplayFast.packedGroup 6 0x7c28f88790aae184e1b987688aaf298430981c10e721ddc2b8855694c3288c392478d8efe05bc209887900820fd43b483730b361c943c6873914b715bc4a6c94d14470e441c780370552392437b487987762cec3d547dd8ade242a3c6c3f517de082453d844b0ef21e342c483850eee122433b856d0a121f72407c16f0ed205bc209875b0bf221e4527877709ae0dcc20985f904360fd451387ab12c624143ba464199f608e22c2c8a51989049e2578641024e0f2437b8585184e1d2a2c2c4b50eee04844a9852b057e1ce42b88e04857f0f242c283c5096a15fc0c28c6f1446041c07c827b1896345415f40f9901e03e2093c4af12a6049c25a87770efe15b470248a394221ce2093c4b50242002c25786410a56308c3a5816511461ce416b81270ded228e3bb89530ae2381a1d7c3b5075e0ec2441c45f08ba041c4414053886a137c451805286f70dec1bc800294770cac4fe4977896e25da029c0531475277e13f823686630cc42ba44879a4a121c4ef88989497032c6c884fa949312044d885289477158c69283b494530f341d949df81da277a4bbc43517c112860c3825f06720cbc19d89770942000a4bbc04906f60e92250c43906f228a2198c3310941097e1068a6b04be25da514cd2505a522f667d827f057921860e98aac907317cc41c47bd83fa2a223c2c55b133a1a0e1d9866780ca34921eac6c310821b1434183d48baf13a445c45a586e6326a291c4a50e9907264da88ef022a1ef440f80e91aae07221c0c4c3172905e625786111179015619c839e8083010412c818700aa175c1c08d0502f2009c01181a70b06363a0bcc1870f0901060c3804104b2168c291886100b6061c12c85a3175a004c007841502f1148e29180550702016c2eb85eb0bf2061c12c85a300920f1401489f918aa0a6c11e801d004e300a22bc1ff034d016e02a85d70bd6016c51c8c2b18022a7c22b452380aa061c12c85a30cce008c7098bac80ab175c2fb8041030e09645148c590a46169451d81a709f6015251dc5d70b4a148c5148c590bee061c12c8215029e13ec73c414f829e042a2d2c5a504b2061c29180410b4621822d2c187145231642d18b8308a2000c1bf85648a47175c51d8a2918b209642d185230b4a0ce45ed4523830e08f42c18375073e0e8419c8522947728a462c85d7030e0964009800f09ea16942ea858306ee304c5fd8d049453175c2f5818704b2168c51c8bae8baf09642d185c51452175c03e8a39880e016a514c2590b46170c2e2833b142e061c514801508ea008c5774a29801e032c5d645d784b2168c2e28187175d01060c38259042e2f5c0d3816f009601042eac18704b2168c51445518bae15442ea4a2999fa2fb250bc2590b46170c2e2887b1413030423a49fb84d2170a4ecc4d90eb926a620084e113a922d601b8bf68a2722d42898b7491c3140c47049a78d8a25762b38cb49283004c084493b8aea1b141b989fa926f159c36587af182106060a58180925b1b144488cc087b70e7c1ed82d28b17162c2c684c50c0514661d18337104d08ee2fe89e0846b08ec2ae8234866b06145f0406d80da27cc28c8334875f0ebc07589fc92370cac4fe80eb076920c601a839080a7061447f8d2500a5024e1e282170c1e013c4188093012e17e45a142d7842e06144b68a8901be0b5a481c4bd030a34bc55c831091e310d4543848399aa120a477c7bd05ee0454665800291cb0cdc0d58e3d073a1052465c209144922fe438857690970de417283a517b2118a41ec5a716a120ce1ba882707460b9c20c483186ea0f2c307839719ca2fd4364c3370831164654382f7086a12d449b812b070512a62aa82150d9200bc25c85910eea1dfc38789a70be21b6c34989e109520aa452d436d9a72393c1b6801302f920662d3823c8f53003c20c45918aaa07fc2d585910b26073c364802f097220cc3a587750e7209cc4d3886d06ea0f1442e45558f521d6c496877d097231dc01787750f521b240b785548f530f1457546c989721b2445983c50d9207fc49687a88d9312e43648215109624b41e287a982de1ec233ac4390ce91b261fa82e909721b2474188268ceb0b0c478430b8cea0c2a174c2e90b2305bc25c877d005e1dd43ad8c770f6215563b48373134e1b6c33d83858eb60aa43d5838e85d3061c2fb85a317a609642e18b1f115503be08c848481430b6c3c3402f805e028417b8a868143028401785351031028601784b91b4224ec364407f823226c2036c9f311dd00be25c843500060624466838101de01b44fe801f10ae320c4f9807f09f2011472785f10142160c1d681a7017e00ba050c4b9008a37dc63b818901422c4c07fc257046902861c0802f07660284219406d870212e421a88cd03123a4474e8833003201b40be87a901fe1ad469a40ef897210d400183811066120424185010a2a1464314806d106203fc27c838501dd03fe0c4809b1bf903be21a84b908ba31dc41980ef0aaa2baa077c06d078a0ea4174801101fe0294077438580da10d41c083850b2209bc4fc80ed0b46056c1d983bb0f621ce43bf875b0efa1da42b78373119617423d4c06d08fa04643d48d82903310d425c845d0a32145c58d82c3003e120c08c86d900e21ea607688808aab15ac21a8aa1119a06840018555003e14642dac9f300fd15561c0806d15a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac001877f092a14942b6850904de2ff470241eb898600a403981890382288c3a587771bde07ac39c85710286063c2f5877f15362312132cdaf1ae61c7a0f5c4c31bde002409b418f8b4633d20c4c4350312000c0c985a3098610d46f7807306fe0bdc4dd87b7157a063a0c9c5a30bd61e320c7c1490a52006c35f41898b46063a0a4ca7114c504d60c281891a4a120a039c0730c69048e5c3846a80e7048c70f813500e6131425c81eb032627a41c38af302922524153859b1bb61ae434d86a0832701cc09183871292131409a85f70422098c35585c30aba0694132810a8293168c03985f70246081452784ef0a7a2154346412393d2010409a87750bee048c53d81eb129201cc25c84c5032605243868723109e1bd20c9c7290e26213c37d4149826a01cc0f584c5070e17dc0918a7b15e6166c16d856d02921c1437583bf006e2bd20a4c1eb070e17dc0918a7b02920a8437681f1000a0b6c0c942a1909e1bda091c37100e6131409a85ab05421d3438487330e3e0b6c09142a1826a01cc24484c50972252415082ab0e4e1c441ec873a85571ce43928073098a06e416d84b91bb607ac24481350b560aac38d859b04e62d62155c1b905fe30ec74c42a18ed61c3439b876d0ee61d24323872283d7252403984b9098a122409a85f7055627a415885890bba185c0f582a106e61cdc31e8e1f12be1d240be864783b20bfc61d463d85420dcc0f5807312920aac262813500820a9a150c1eb00e612e44a482ab0c2e27a42628489054218f43a342a18e6a0ac452d865b0f5e0a8231ec2ab00e6131425c89490c2e07ac39a858913d212242fb8a270aa2077c00281250c7a20ac150c647142107ae03984b912920aac09a84c50bee29ec0f5817d03fe0a820f5c949055617dc53d855100e604d42ee84c50b1212240f5863510522124491463585561d6a30bc76d06e61d7a2eec76b06e61d722c4c70d06e61c2a2a8c6f306e61bd2132c013001e1054132454d87620ed43f680eb06960e8a1ecc3d90f110dc603984b90eed0bfe32d87af0c22195c4488ccd1b260bfc4e342a7854e1cda155c5f70b46154448040738b4601ca153c76b0e1a1c8c37a88610eb105f639183730e4101ce2fb807317a50526378871f109e1d1a039c9e900e617dc2c481490556105a0a4c5f70082052427889f70fd60fd443c85f70b0e0f24020858900e60524278817d0442007400c81570c6a35ac69189f280e7052427889f7028601ca077c5e301da267a039c9e9029204d407780410bee161c27889f71156031c5ec84ef09ae18d41e4858904420af430b88bd003e29042ee8371054e01cc1dc8351103e15322eecddb0bb918d60a48135008217dc27889f70fd6135c31a86bd0aa6377c57946bd905a1dd4306c7690d7a1d6a2eecaf30b3220b449f877481df05245ec88ab0182385c02085f70b12052445580c717b2177411082bd01de09fc40d40ef9c9e007417c80ee8bbb0f242c342b18bba1d9a0a4c5f70b82170c06681491bc600520a4c5f70b12004c688840f06660ac40a188f4826b17dc25f84e90c1a29b42ac85890b82170c06681490562005419b833313ce04d447a4a6d8c1a12fc274845f028e17dc5368e530b11183627484bf0bee183427484bf0bee15642e08d11141929ce2d385f318ad0f5e1eb8241013208d2363c70503de1bac72b8a768907120c23f46138b8a1b1c2e1426b84d6184a4c5c435042a04141ad81450296262a537c6030b1105e60f8800502f1262e0828b4083070bdc0c146ab84c622ac278853d0d56262a536c5d709d231ac2fb84bf1d3a1516306854502f9265621a899494c305f42a448e591ca171a022c0450005296e3858ced0e690a8667881850541288e2fc887693ff1f0c74b417f85760b040ab817e92d3045425d89ff16462ae434b4067840e019a468c4530749210e46e8a8c807b00f403d480f8f86137a3eec8430aed1f0636d888d0aed18ae10088848aaf013406683a08aa333e42fb840f17a5104e17c832b1a15063e0c78c40828705bc20980410e4a05bc20985570bd617dc407875b0ed207043bf83730aa2107431587c10ada15bc3bb8739097a08244b4800902851f063ad83f502de104c40785570bee17ac3b481c106e6154420e862b0dee00dc3bf8779077e0e4433b882b0fba1ce41048c5b055207243bb84951c0918ae3bf87790e96087c1e48b6f0eee15b4284862b0dce1744137827311a21ce22a8c75b02de1da41b984130aae17ac3bf81c10bee154410f83c916de1ddc2b68a790f8115463ad816f0ed20dcc20985570bd61dfc0e0880f0e96154439c856f16ed15463ad86f7006e05bc3b483730826155c2f5877f038216f42fb85a307ea062c3d583910cee210431683d7013208e41378a670aa1253611e823701ca0a6a2abc16f082601041fa855710f31d6c2628587077627a4536876903821c9439c877f06e6296a2abc16f08261d6c43c855700820fd43b487250e720dcc2258a230cfa1ff446045578aae1d6c0b7841300820fd443c876903821c943bb83730ae22532309c4fb0b85155e0b78413097a161c1dd875b0aae203c02085a307ea1e343bf856f0c2609cc3a546138c261da42cd85d30dce19ec530478d913a1fdc2f2c89d0bca33fc53745578eb610740b784130082168c1fa878d133e357c2f2815f052a) (ReplayFast.packedGroup 6 0x212600984f318e117862d38e5486cb17841b285e28fa70f140b741b98b9606e238fc34b17220bac1d140bd817a1c8a1b3c59304e624f43e941b98e3e1ca438e81b906cd0dc638f87290e3a06e41b8482b80022f7a336c02d0cd920a626d88e0903f0b0c54647fb8e720f1456147f38fda1b9434d83be8fdb2244436843f0b5a0b544c747eb8b5236323e5c33717f50d8e13a83628f9307f459547bd8be23ab42d387ab969227921ecc3c5041607fc4084021898a0f641a680208f1b22544084773864223245c641bb837615d23b8c3ff146d1dbe2b8887f18d105a60b482a48edb206c4f64759814a08d23a4c55d174d1cfe0ff855480cb1f0c1da83b100d2019451d4737815a2e2c639473385aa302a360c1850d811cae2fa8515050224d2393c24d17e607e413d8885046a1c8e73180e300011c4e42985788e1b12644924707896e01820ebc1d716c51c160eb8247146622fa37ac42104ea174a376c24316fd1bae2b386df8af232c436246bd806e0ac2355c903028d1aa610481c88d43086c434468d896a08ea32ec27101e20a9232bc3c517b919462b2864788723a0a223c2d5088d06561e481948c7b38ec47c4637866a1f8c31ac4371d0518be47c83a28c2f08242c545f7879616322eec56b03550ae614382010571175650386268aff2d6c48b4573867213f204dc09b1a9115461d08525813e010a289c683076111ce2f58b8885af11cc63c4195831a0b5a079c1910329009e03e8026806b00d407943d58b320f52163c37b058d119e2b68512884f159c21341b79b7e06da198c57306610a260738288885f0dfc2a8437988ce0182162c0a505890a5e3e18e2681ff061c07f40ad830a1ef204fc3791581000e04f80028137026c00140a5814a000a01fc03f0005010e0218002805700ac0014025804a000a016c02d0005000600080ac80df1f0c0378431085e2264292857e80df06140378297038e01c4641866085330f0c38c429785322262037c7c3052e01bc2bfcbc70b4e26e214bc2970012007400d81850f8622a41d98d2d17d204140d283cd12c63adc2bf886a852f06143e187bd00d631cc14c82971a3229c4696811b1442000a2cac7b30aee126c38a45398a721e721c1c7ab0eb50b1e1c182c71519154653883b0811f01341e5808e85770b042a882ba8093032c20380490ba916262b38bb28aa7167c456833b0b8515460ab8d1c8a9f167c02788ad041e341c4a289f68a7b159c48642d780d6082c0058cf105ae36ea294c00b0127024c4af44a3809e38ca243c21d15b10f6e2cb837316662dfa167c281057509862f5858680cb01946914231879208742c6848710ca21440c6823104c216a472a8d25059e313c1ed44879a4611c403283b482b7056c2d484131caa0bdc1d7448585ee23c20c6c7c304160f2454887bf05f21214076818d0ac21f2a242c5251a4906361e487bf05f22a4407687cb103e0634243447b81da215a22ac07d0efe163402b837708aa0e7c1fa84bf0912016c0e087790eee1df449284db1389119e1cc84c8885b013c59c4393985e0e4a1f3c7770a1e1dfa1ecc3c50a850e661cc807d00b635b21dfc321077e223a011c02300050efe20e82f11a150e660b783c50731099640d8484821f1fec08780131419079e13286ef0e3a079c39940a78b52029a1ccc16f16de08245ee837d097a01f4010437d8796087c5b7423186fa0f240348baa828f12f41048009161a23ec0a3810e832b1f4c12189a10dbd04ee2b0813481bf0b0415c80df1761016e02d816e81f7004427d8a3081570bdc4dd405b880e0bbc03e80ab0eae01cc3a8805b0e3e16841bb8029078a2f6c4138709027600c4026839901f61d341188a970c5d02ae02d8195015601cc03e879700b61cac2d0840706ee07041e5839f15c2010c0018e1505920b0c20e87b7076a1cfc02e83d8832b0f1409dc40706ee168452340ab878a06542d0840705de016c1bb807300fa07041cf8ae105aa36340518acd073202ac07d80291bb6372c26c82311b9209cc4e988a708dd03ee2d0820b0f6e1a642c640ab8b42101c1bb839f1b1a028c1cc80a905de04ec07d8ae100b62b3405581950a0a070470a8003083a10e42a082c30f6e135c51d84890b0212f4005809500ba0efc3828a3f0e4d0efe1df870707b315bc23d43bf8a0a059451f8a130ade1cea1ccc2e710f60e6209dc07d147205bc21685c5079633e409d83e683d716540f5425d831e27dc27a8bd4804f062c1488d5f0bc60d8459b8cdb130a08fc12e802701590e4e34d8a1086e315c445d43678ae2119c38f873115761f220f2c1e505ff15bc2a742db8faa128c36d42b19922229448442ab8e1e213c3ba42a78cba1d52150c3670e0503ce07983fb0fe618da0f5c59d0ee1062639c870f10be1de20bec77509b21de209bc0290eb601cc01484c31bde288c0c4805703d610dc00481370eee0a842a8837302fa1dbc3a481e7054e194449142a7892a154c5c242a1854e01cc2618def144606240f58437001204dc3bb87ab06fe1de437b874b10261c9401b81e7038212541c982d508ba135c15086510f5e1aa426a830d05a60bc4447896b0efe15c42f5844b0e710a9e2618def144606240f58437001204dc34086530dee1d2c39281e70543248c3924137898604dc10a833483d701cc0c487790eee07040f5844b0412)) (q (ReplayFast.packedGroup 6 0x2aa40df8d48863f10d4546430186ea013c0fe83c710950b4626081fb0c6d0a2e2718db684ff1e5c3818c290e35065e466881b1946007a091c493032e14242b6827f1286048c35386a512a62234357830084ff124c37386d70dd1065e2cc85090ada0da42e786e70dca254c3528469068e297a091c493024603643e6859914be25d450f85ad01720c7c3f4412389261664284856d180e1742076c501136a2a6a064c18b0aba007a053c4eb08c9020e0918780810333ac2ba40618b5202a40308187047e03b42d9844280c3029c05483770b5201842d5840700b62b3c0cb86330626391c04080c919f213c42e34061815200642d4806100d30ddc6ce828b1a15018613f8061014e02a400c83770b5236740cb83f305160fd416887b70032367403e8dc110b2267402e8069077619bc4c986c50d8621b432a80e90e5e14e4041466f9ba61d043cc87530e5a2c1c337455d851e08fa13fc27f014e02a41bb85a90aba280c567455d8b5209fc054840511cd1386675863881d32cc42d640a797be02a400d8377014e03b44b940618b52138403082c505ca10dc2708061015216a411f818701d2032422140e98b520bb438380e881930ddc2d48ce7159e0e945a2831319f2032467d826c89c302a41bb85a909c2339c2218acf01da1fac1d282c5062600540648b4489c302a41bb85a909c20b945ef8e25047d13862d480a913f208fc2b0818705da130c074c22d08c6054411a40618b5202a4076844306ee2314270806106ee03a42ae48c58b520ddc712455d8b52216426f82f717bd138600d82ed086e029a04dc55d0ab6026a22cc4e10c3108ce53a871712721d02072c2f71d060be417b855d0ab615640728857096a12dc1198e3b168e0eb442583a3044e0b9c22c8e0284670bdc2ae855b04663522072c55d0ab632b40728d4889eb103c4fb885509ea170a45ec24d1c6d077e00281df173522ee0b189aa8e2312942588710888b243c3c387650142111244ec259163e184a2c4c3730b1109ae03e82630b3e17bc13548459ae208d23f7c5f516921fba41fc2350e460ed2160cb4701210aee36884370215052e13182bb02fe052c2ae89fa817717d403e820f049a061c3eb8281058202ec07a80010da2069a167c24d030e0a044c142c1849a0b3a0a5c2c1029605fa3f7c8db003d072610081c88b1f12f42c747c18b4e09340c3883d1b8a29c23d8c43713711e7621b85f68f1b006400d83a712991dce5388d7a8a07124c281883e8bbb09a41d282e705ca2ca42ee471f8ace142442287b28d93002447d46bb831633ba345c49b0aed19e61ba83cb152625b407080c28cd717f453f4669830a2fc232ec20d0d1511ee1e080370cf10e5e10f804f16562fd41cb83a30aae1b220bac2e90c0605d2087c21b0bfa05ec26289f1021e0512195c32b08f518e63e085ac87bb16a41ee823f16262092319c7ef0b52384454f83f08c3f06146da461d88ba0bb427e460f886e1b42058c05110f501ee05880b500f517de02183a28b6f13843b9426b84d6184a2c8c0e70469026e656809a8a67013c42545078422180a282c865005e2724110447f878a27243c640eb86ea0f1468583b501d61c7a216c2e51d050e9e6a58236831306243bb42af842a2892130c20b0bed059621a8b1a81df08742fb403d807a2abc2808a730efd00f655a803d0a0203bc55a803d0a0202ac13082af02ca30b44308602855f157c23f83a70b1909863e18261156a00f4280842d02ca10d42c8848082cb299c0b2807d04c207046e888c10f620aba216ca6702ca01f413087b1156a00f428081c10a0a374421682af8ffa0aba282c0ab0ad60662216c8c104c3299c55a803d0a0202ac4f082610ab2158421a83650046369441285df047d0d961ba83c5104e1f2c1d1426194ce0dd455a803d0a0202ac2f040ef94ce09842cf85eb13ae11cc077889d13dd0c0e0c385a7101d0b5e1e286030b0d0a9613d8416807b00f40b2c50114ce17ac2cf8364822327dc5ec814b01bd00f655a84b5007a2abc088403d8a0200f45398a66807b2ad425a84bd03821de401e877d0e1e1dd43a582db0e4900f655a84b51ba212f400581c10a0e14143be877f0e1e1dd43a5803d0dee10b43d882a90b6d00f625e870f02ca12d43ba8769032212240f88005194232441fc83ff07fa169c0c3861f0fd218cc3e680f1054a19a4335803d0a650a9607884bd0e1e07c432e82a50e7209bc16b8c4a807b1a4c31c843f060600f2216c2170796183c21641118d7601f402d84f7022205bc1bb861d073d1aee03e86bb07ea01f43cb805b0f3a07044d648a998661e3a242c4b50909229e25a8a828fa71de426d8a670ef207041e288a50b5a1b74359870f095e251c3a583c90efe1d6c1dd87d30ed21614393880a914b0f140b78c908d571aa435548998b3214145f548958ace126c4d942bb84c60aec0d2487f877a0cc243cc6f50c4a2d9457d484b8352041c58583a3034e0b942b541a98352212c0d648718b36143420f8e3890d7164c0db486197be066222bc18508ad2146438857490971584425856a84d327dc134841113ee21ec0838851035615842b5885385ca118a428c9f7020e104443d839d10a1213e2d1825d030e213c4fb84070b72041c47281ab10a318d4231484f830e168c12e837b18b213a443d84f30c0a014470e88d11ab1) (ReplayFast.packedGroup 6 0x10e43688886817b2c4c6568857046902263168af680df169c02cc9eb0f55015e5e18a70806f30941c74035831a1aaa017c035005e1f4401a83c9005e087401b89cd0efd00de1c3806f0ef100d61c3812d006a02f43bc4035805e00d43928211070e0e0c63585550dc61dd4154882d00ae1da464883730d2900d61c3812d005e016437b8037070e0e0c1b98b7d006a1a04563865303aa1ce202cc6f7006e0e1c1c1802f03820164044807d0be61da46488b7d0cee1a043168653021e0a0441e8739083a0f5c634410f94e617cc10286130d7622141b08c8881131de41c3877f00df01bc0964059870e0dcc096403580121bdc08782aa805f07041c3874b005e1c9401a8383101605bc1c382b10ed100d601780590ef21ef41c385ab0efe0f2401a87390c2e065201ac02f0f861c943a581c10ade0e22017c387006a04940178779011204b2092c38700ae1da404487790f7a00d41c380570ed202243bc84bf06e61ddc3a581c10efe15b463b81270d720e1c37b87770ada1d2c31f86e5026a1c3c00281f1024904d60ff81851d2204145598c1b173a1742092c3470249049e3bb838700ae1da439c827306e632e201ac74b070e049c02b87770ed232440448779006a04d41a68195193904d63ba848f06e60e1c15483830d2900d63ba877906e6123c1c382a90be23adc387895f0dee0e0c1c2800503e2241433e803509ce19cc006830a824f049c03e8769011204bc3bc4127870e0aa43ba874b0b561dfc17481750ef22aac38740598e9614ac0e083870e4a01643ba87d50db61a4c4604059870e049c02c812d82de1da2093c52b03820e1c02b876906e602f41e48679025a062202cc06f0efe1d2c04487250dda1b6c34980590c9e02f421a81270f8619e424285e0824f2074590873880b314ac02c408987f207041c382bf017a14ac2d5806f0efe0fe4044870f042e070463b81270db616c412085a7089a27fa05ec06f0efe0fe41b981c1070e1bdc1c1839107022744387877506061ddc40981de80df0f3c0e08387017a1d2c0378725026a1bdc1c186bc826b01bc39285ab0b9614ac05e86030e960fe41b981c1026a35b43ba82db13a21c3c1dd858e826b16ac2e5852b0c061d2c724870f03ca19e439c406f8b56172c29580bd0c06257c2d585cb0a5602f4301874b07f20dcc0e083870dee0e0c4e8877501121c3c1b481350eee2a6c2b689570ba201bc4ad413586e607041fc89d10eea30b40bc81ff0cb633b439c40bd87f20dcc1c381770422303436d867b085602f41c18385185a12d421a8b7d0062050409a88bc885705dc60686db0856121c26181270e1d10ae60686db0d260e1c3ba82a916d505de1fc81c1070e05dc15fc7750552329a0bbc17706e614ac0e08487098612d45c7818882ef0e1c1c1880b09b6161205ec38700ae1da41c182be80df0e1c1c186f70b5614ac037870f0702130c10486a90efe29bc02b82bf0ed101be1c386f7038214ac090806f096a05dc3a581790dba10ac03e8391192202f42d8442b8b56180c3e9858682ef12d410288390fa62192037c1770e960e1c02b876907060afc3bf806f072105de1c380570ed204841c186f7038216ac295829d0d7a1c94037817687230e1c1c18390870301f43b4837303820e1c64889d10eea16ac295842b0ef60e043a580890d7a1c92215c3871922265a0efc495070e0e0c0ef88af0ef5077e03e876906e60e1c1c181c1192227443ba84950dee0e44037873903be31b21c8c07d0ed20dcc1c38c9110160e4433d8c6c80df07fc0378c74857f0dcc2cb83f913a21dd43bb84950dee14ac2e5842b0cf60afc1c8880b0422050438781df024e1ce43e9858c88570fe463642bf90ee1c3c51386f7070e0e0c1fc83730cf6077c1c887391016197c15f8da087a71a8c48583d311310ea631b847e86db1f8c5f4412f8be212e428a842b112e179c09785590f8a2d2421883a90ed904be466848100da393c097836c8bcf17c428a889710ea179c1d488d48daf219c4f0821b09910bd617a8d7e852b169c14a823e86ff10dc1bf8d888d6313ac6e146a7886a12d44214457817e1c8a05ec24108ae0a4444480bd1101184e2d38d5e8ae71e6c286c70307861c6a157c55f0f39038e4948778812b036c07180948447170c27d8612842b17cc3e041ad8a1a1f320bbc7d31c5505965ed86a7104d05161ba83c517b623b420c4141842217f42fc84c3020a37bc0048223028a39940bb899b0ae60592044c4c3042a04141578141001202246328d85035a15ac72e846102a20b8c27e46798792232c0058679032905364368dce821300bc5508109029a1ac414787588d6310d425f8196828304142618215028205140aa898b176e24cc72d44cb8522346c26546ad8b3e01f44738237051220aa1c0c21b0701141e1e28add0a0e20d2353c8c711f10efe35886ad12a621041df466f86f60f141ec88cb0c7a10dc17289b9102118f65548e3b17d118de19b80eb931203aa319c093008610dc3f840938796085c049455d8866227a1ecc55d05ca0f622aec63d07b114e61ba8ae28a67007428d8a608a13004c3d444e3830a1f22049c37b0a65014e0498375078a014a257c37b11b912764f0802910d217e4110407f803a01fa221c2f7150906a60278213020a06a2053c2e7014d0da638784af0ef10d1e24e8776837f))) (q (q (ReplayFast.packedGroup 6 0x14c3be88e30ef21dd40a3891e80a700f4010855500fe0dd41e28035082e387c4fc827d0c521532003c041006a008403f852903821ce40038215049a08443bf866b0ade00f41b480530b9e174420e826f07522092029c77d0dca30bc2838774800f01043be80350042070439c80070efe12a401e80258ade1de43a5870f06d2136c13986e1128d001e2d38035004201fc0c38529000e014c63c864701d5008603f8657097a01fc3508163004a01fc25e89e1078a0dd401a8603004210d457e88cd02b62f2c479801f05ca237446f8047808e026a012c07f097a27841ba81630efa0df401a81e7038204bc0128b3102821b6c327872501d600c448c874a81d70f141ba80a501d60e8a012c43502c612f403f837d0c06169c43088dd02a6229c30e87f70676230c0124163805201fe3ad802f0efa064c3ad802f0efa168c039816f006a058c0d784170bf2094c18b8223086a12d403f41af8e961d6c017877d00e600d439c877f0ade00f40e082730ba21b9c3ad802f0efa01cc3bc869302c6168c01a891f0f8612140b9cbdf09bd058e3bf875b005e1df41f7874b0eb600bc3be83ef006a1ce42b78073007a01040e082730ba21b9c32c854a828f14741e9868e828b169c14085f30bc9015619d8054821f05cc3a540a5878a146201ac0a5031616a401a83770aca0514087820b03fe051c58e8364828f043c0ff80a5028a082c0c585a9006a0ddc2b2828d00d22b341b24145821e02940c585a9006a0ddc2b2843507b1043e087818b014a16a401a83770aca21a434c8bdb028a0b34238863c828b00d405280610fea342c14683aa821f029401a820910d2130c26284bd06f1042639180bf1309029605282910b4e00d40c58109021e11cc16389f706c20a5412d8b7b003d043e08480a50522043c0c58509130a03340a288810e46358a0a2c0cd04d9042605285a7006a062c63c81091c760b245ed4109814a169c01a818b052222040e3820b163a209a052c0a50efa168c01a818b18f2042421c837b078a38ec41283b51c8e2b52084c035078a02943be8035005202943be8109006a01cc26482610b4600d40c58c79008210ec1648810821302943be818b006a168c63c8435054a19e433740a58212081401a8145014a1aec63387270236007400c8b8f078a15744084145821200d40d787fb014a26ba084c1090b561dfc05287690b3600d41e2861716621dd43bb870f025b12443f941098b561dfc05280350212180c2258ab70ef21d2c3bb870f077e20a2084c0a50ed200d425f83e7078a1ddc3bf856d0e9616ac45986170e4a1c3c1a3869d0259029601a80a5096a051c0b1818b006a12d421a8afd05620c440a2819708860424565875882c716ac16b4147806a081456e40a58ed21dfc2cd80351662029454c820504f61aec33588e306f600f443484770ef2247c3fe88910dba1abc2d68a450a5e0fd4452824102c620fc5da83a0814b160c2d580a5028d05062d7872504861d2a052c035097209840c58375078a05140a080a50ab2206c28b874908fa0eba0a2c4b9006a21a4147828d037a099400f40a5897202ac01a8261078a0dd40c581410ab2065c052814509b20baa0a2c035028a136634f8234828f16ac2c180350c0629f40a384d88b0716ac01a81ff0e7e1c9c3018866872b0e5411a451d95e2243a01ac0350abd0b1e2f58612806b070401a81930a3900d615285870cf2010401a816f0efe0b1c3e183830eee312421b8e3b0c7a363c2c1818f07ea1d6c3b483730ada202c4a74587806a0a9403984d9807a155201ac16f0abe00d428e84d88b0b29c4330455f8efa00bc3ad44d9826e01cc3bf87790eea1ddc24584d90ada18322aac7790e961dd451f870e858f062c2d18041086a12d42b28311058d14762d180730bd6009a27ac635058b0e942ee82e708b628c20dfc18b0f6e10e41628e3b1a5a0732045c7c300d6062c54883b905ee353454481cd011606fc0528df689cf18d42298e8c86db10d4307806303fa0db224ac04f1bd5123e12c898487cb0f942e34487886e214a240c5ed19e511fe21a84b3032d115e13d818b125511362d1887304a617bc1408a57081e1044356442b8b3e17bc27a83d78b3e17bc41b43c98b4e0be21d4cb1304690be62fa82f914e214745e442f98bea2f343f740f9830a07e4056885b056e01c407c426585f209920e2c1f9030a071214ac0e705290e9e0b5801e872303c402f807887132f8c173846303462d821c2c0431d0608a21c0c18b074e0d0e22b823e804b0dec00882e7074a3144566802504710cd625585768617000c11a43038686108a06ec1f9030a34fc15b80f901ba1b02155c37b10fa0aaa174c0b504910b6e36587af18fd0afe3b5807d0f110ac64db831885570dec74242938752059210bcd0300fa061c44e41f1839e342419a81e58c160a4a0efc4010fd10656362886d140106363078d8482f3012c307882282ef08645214141963a0e840a083a282eb00bc0ba855f0ab6158c63c875a82eb1dfc2c985ab0e9600bc2c58617039e376c3ad8175083a0ecc0b2805d07ea272c39c4175805e1d2c121877f0eb605d437386e50c9e21b45a583f5143505d6435877e82830cdc20c80c1100104d60e781d3144a1c22096c2430b261b6c3738b4b0b5e04b41ff8458825b15b437a8b030c49049e1398734824b) (ReplayFast.packedGroup 6 0x1fc04780070b4e016417c877d00c201fc05f84f9013209040c58291038e073403e805b003a00640ae8155022e00043e18661063610740498095091214fc73e82fb076a0eec0448be3067a0fd4428877a8113001c03e876900b608a44b38c910b62214436a80890ec502562a48de908c9024e0ce85cc811f169c08d8515038619841ae8e47003d01fe05f84f903160a440e381cd06520454098812b08ca29c43e186610772146c45b4073868608da030c2910316169c03040698522169c03e801d0701018611f807d0211016e0f5807d1b81010616a8c52807f001c2808799038e073c4b2403d807e352201ac0070c0e24d2017c1f50e0500a6672833717c61252012c07d0ed1002e2b08124800f002c3ba800b004a001c416802500521ef43bf800700823a9c01a8739007a016c3a781d91d2601cc005877d005e0f141ba8b3103821fb442e405b80521ef43bf850f008300f4017800b005201cc3be8b310f7a1dfc01281c100b601040968708808300a4039877d005e002c5988007006a1ef46ed877f03821ce4139804080b700a4039877d007a00bc0058b31000e00d43de8ddb0efe070474980418cfe17441fa86e717b61a4c223403d805e00a42fe803c805f002c01480730efa00bc00380350f7a009439c86d30ebe1c2c3ae8491072500f6014800b000e00d451382928053002c01e80250aaa002c003802900b6168c12985f90dae088a014c0250016001c01a87390efa00bc0148761100a1d7c385875d042a29543904029800e002c6b6800b000e17cc36b4025804a00f4030800700160104014877d16620f141ba81c1006a1ce43bc87750eee1c9424587ed030e1a6c357839702ca14b41fa89070ae22cfa012c00b008200a43be8b31078a00d4371834d0a861ef40f3802480c30104014877d078a001c03086e3069a1ef40ba4061808200a4003800b078a018410d89cd1ad901860058399008200a43be80350e72064459883c506ea07043a581d1048600945b48031014a0e8c1d08419018e03ac1758def100e087c1618097133a10bc099813d0bb6177c0b040418eb6001c3bb802f0efa050c2d1804102de070401a873900c217ac59e85c504821c943b483730ede1bda030c0350e7215c4017877d02860bbc0b7876906e607043bf86b90dca1ffc3a5400b80c2002c03480730abd01a60b78769000e070401a875b06e60622030c00b026e157a029c85f00430dcc3ad400b800e00d41ba83c5004210dc172809f11da0e8c01880610126317c54684bf001601a4029805b0b46097443d8a4f0bd61604231877f1bb601fc04a89f9045901fe003803503821de41b8873900022b6c116805d04de11bc37386590366033c09a40698746004c02a863280a7317c04983f5000e1df420c807d0efe115410e805280c30f14010837505ca0e8c4768437006a314474b837f0b5201843228a650865018601082e5086e0dd41e288ed0746314474b85a90082027c4fc8069104a039c03040699d2e16a44768041074600d458980618832015423181a30469014e00381c1006a1ce408781b8804b00d43bf83c506ea1ce439283670e9500860108bdf078a0dd40038035004a369465683a30742014c20480cd1032157400e823504de0a6c03089e1055a21a2030c007006a376c3bf81c1091212fc01e8e0b0ba1014e1ba80251b4a029400a8ba306ea00946d280a5002a014c1e283a3168e2f7c01a80611cfa168c4194061878a12744194053804a2d1c1ba8da500120f141d083a300422f7c00380350b5204e422a83dd00d231e42d989e118720ab40ab8453027e0882012c3c506ea001c3f04021878a0dd400380231cc618ba003c053004a135c003843500fe12d445382e500c208d45ef83751a0a023c001802080c3104c4fc885680430f140118832800f01fc0128b310efa168c02984d70b8e103c20885c3149e008401a8375078a001c1d180610b0218dc0058b3880c30f141ba83a306ca0bac1618482800f168c03f8375078a014c01284d70b8e103c02d8007006a0e7404d85f700c2127204dc37508720bdc6a1899c80c30a5c2388e5480a700940298b310efa135c039803d0042293c2aa4053804a135c0038021086a12d454e845e804b001c010807f038200d439c8053011e018401e809b0ab6168c2d3877d0efe1c94387802503a602f41208cfb16d200c405240bd80a612d421a8007004200d4478881f00fe02f41e280e0817b014c25a8035004201fc39c81c10136169c3bf85a30efa023c030803d004a03bc21a8a491362006405e84331049038603f8053096a00d439c81c10042026c2d3877f0b461df40478061007a00940778007108a2b3400188328137014c03f800700420dec353408f800e008403f85a906ee1a9a030c06100e6008403f8053001612d421a8007006a026c18f82e517be0dd41e284df082614141d786670f0a0cac21980e101ce023c1ca88228137014c346807e80c31cac097405380a601cc3be84b9000e008403f80350e721c9438781d300c20f2c07789f50e960bfc3bf406180a601cc3be80070e4a00d425c807f038203cc11d874a80a700f401080530ed21554003802100fe0dd42d4810d00b613dc03083c5006a08c40758acd069601a41da835305ee339c747839e80a700f40108053028a1552029c021038200d439c877f0ade)) (q (ReplayFast.packedGroup 6 0x7d437c430f85563a0c1cd83ad061d0d961a685c486bf0d4c2078d7886bb1d5c0f9871a86b7226c3a84353806a026c0c281cf1652138c0d381a500a2005408081e4868f0d1c0ff81d104b2026c0c281cf034e17142e3835180a20d364558098868f026c0c2834700a2168c12c8e8308ea0d2e0c98000868f06140e78259034d026e01f81cf04b22f5a04bc097076e026a1a1c31f05de0b9c4fb8db881c7038c3ba421b83b6088410d8310867b130450a4331885a266a194c91b07610c8e1fc85a485831304160431f886a266218dc5cf161e1742160c2f500860b0218cc21f153e088a18ac1e9019d0196341806482ef05ec45585fb02ed099e29088b082ef099c0bb4309861200d2189c0a30445029624b8493014907b60c881ed027d0c460e6821d043d0b2636d86e7059108e621c82f70f860b4a011c0010045080e11c8563043d06ae16a8994800f2aa40038e7e829317bc2cf88d9050e35a40a48202807b3394172856b06ea0f1c6728bf5066e08cc060803c82c3069c0d58105017d04664b38e731525038611b842b004a104420785bd06f621840ce82e50fee089c11a89870002039c070406382b610d425981610a2a35c408c80630b690c3621a84b30cea11720b6c48313fa01c40b642098b46096462c84750d620304114412597be049437f821b04120c5c11641b3862e2f7c0e681b2832f072c36c81e7032d0c2e08a8a48840f081c10e8b71086e3aec67c4205839a062c102823c85ff07340c785c303d233e217dc435061606c217ac43705ca1172177c435096e3b3a16bc375151d0b1e26082c68597074c3db42c990762e32163c1051172139c232429b84160a6a162c21d1a910ace2d3804f18f2139c56442b1902a137a156c9bd0f6218f2152c30d0441081610e8205086e159214dc1e900290a6640a85a318b2061c2b2820b03d210e400a821d0b65076e0f381db003d0a5e0e885c30b8207a442a42938b4621ca13ec4390085097617080428367087411f40c98f6e06fc098843903b60874064411783160dd43df806b0f761eda044c08902f902561b9895c8113097401640578e4a061413e85590ab6167c1488d31036602b42ec80571662022202bc2911a62015c26b809502c212cc0318d33022e3a7435a8a60812b0a440568d310526025404440638a3e018c0e14295895612c438a42938112136c38a83c30df9018e1ae83511a66018a136c29104d909f6148827c80c7056c2598e9d0a65002e21c818503fa018c591800a84fb1c940c2826d80ae2c542f48cc9074d02260448700812b136c04a4265996e15e2130c373134d09762f6859f09962e5a037c5ed00dd0766179801e812f1e9c04b81d90149002e21a800a84b714bc1918530849f12ec08a82648477159c467415382a6188a077c0ef111506be1bd81ae8247136c091419d8a3e06720c4c437031105762f7815c846f168c12e4233879e1062118c3cf086508a61e7841480030f3c0004227879e0c62111c3f10ed108861f48768843f0fb43b4421d99661da210dc3150ed108562028768842310243b4420b881a1da2104c3e30ed1027604e8768840f0f7c3b440a381461da2054c0a90ed108161f0876883ff101c3b441eb86261da20f4c40b0ed1079e214876883b710943b441d386ee1da20e8c5a10ed107362d48768839710e417b8482837b10f422241418b2e0502036c59910f1009e2d38026803b007403641118b720442044c299011106e648e809480fb093c03e41b380ae15a201ec7c3007906c626088de835f09a416241a383b60e420cec01d05e9064e4ef878c8213096408441898ad60db20bac4391a8d05be0e8891882db07e4360415d84c6154a0a4c15d029105ae2f7854e82cb168c1654137840e04da0b1c5a70901058628a81b082b710d41ad407382da01ca0abc4ed00690556475803482a725ec04441478f4a01f20a2c7ad00e5050e1618d98827f1b1c0524133903604ca09bc06b0f8604da09ec72503d21d2a09cc3eb0ed104de08a8b230396158455482f71a8e1f6c1dc413587e61da2099c4bb114215844b441318ac2045c21c8d3a825f01ac6ad412d96e60cc201ecb470079001e00383848257001c1194125800e2b9208dc0071cd1043e0038572821b001c5144109800e213a079c0070a8d03be0038d9e811b001c04640eb800e2582070c0071aed033e0038da2819b001c4ee40bf800e089a05ec0070451029600387168137001c3a94099800e181204bc0070e81025600387928127001c2ff408f800e1802044c0070f3101fe00383cc80fb001c3b14073800e1cb2034c0070999018600384c680b7001c2674059800e1e7a014c0291af100fe0038d090e820dac3a9402d805a0a440c585a700fa00fc00c8059039a045c11b823f0cda02fc000405980d200fe0c5807d052200fc2d38072807f0164538862b03160a440e381fb039a04540e7802d00b6198401f8b3102821b6c446803512fe15da01fc787007e1e3a02cc18b052207342d387c30aca046c23c8584806b001c3bd402d930a01640c582910b4e08fc05f8061039a01f403f8329022a18ac14480350002007c1b0835f005a0ee203fc05900c2062c14885a7047e0734044807f003a2c5408d40898316169c144816b100501fe003818b0522071c2d38cdb0566181a02cc18b0522169c11f8061039a) (ReplayFast.packedGroup 6 0x4d410581e9005606c4186407380c213a4259815b0276040a01cc035009200e4032c76717421e2201cc74b0eea00e4024806500e6166c3ad83730ace022c53c8099030100e63a5877500e60194069859b0ace1b0c420806d0ba609bc362884d00922fb45b980390e49034e024875a80e701cc024808b00ca01cc361884101930c843bb40738e96012403280730382074440a808916e608ec13780c880e7070439c81810dce22340448dfe80cb159c02480730eb60dcc0328cb701171dd43bb8b731261019603980490eb61d2c20e808b00ca1ce42d187c301f902664a58b0501a61bda032c56704e607744df86e7111a1f0c032408b8e9610842cd841d16ca022c04c873881171dd43ad808916e6022c2ba40d3826e1c3a045c6c5109a044c1b9861901160fec41886f681331d6c0ee84d106e614f203cc9270e7501ce20e874b0eea20540398777091a01e4137827517da108c09e8349125e15da03cc48d171a255437382f1111a1fe44984073902a1dd4024875b0e9610740308073027a019436188410d9619cc09e81c10eb61d2c2b38079137e09d421183450692330a03cc41d0a22108c06980d700f101964a585790aee1bdc1dd848900c901e63ad86c30d9a195431d89a301161bdc1c1880b00f101ce0e8829904b2039c4554061806a0184475804919ee159c03086cb0f5e1de40aa8e0480c302642d18061031e10d450b80730b8633e419b811680e702640308a170092135c5b9874b027a15e43bf87790d86210436586b30ace299c4e08c1f04e61c3c084873880c302640248061034205f403940618b46012426b84fb00e609640c38061067608a400a88150682159474d84390da101ce0808b73027a15e43ba813d0efe01cc2b381af093e046c36241af8d8a22440dc407380e6234a080c1010ec106862d182590b8506760c782ff041621ea030c25900c105d62ce858882cf07cc34540398072044c30c403986e60fec01c41658b3206da0b1c1dd1add057e0368618829f09646eb413186e62fe208dc59909fd045e18f884882270dcc16e83f6821310d425b89b511de057c185410383a20ac2080c9d90eba04f448940eb8b4621ec2dd80a30405039e051847481c720543db40e1902a0c4205ec4af063d0126024803480ef0b942278bdf18f101260248077027a02f407081630ef212ac2bb86cb0f5e159c70240e181c60dec0b187250b3e1ee443082e501c20f92071c59f09e60dec01287b910c20b940ce8227047102f63a585a3017a012409e807702ae15dc36586c30f5e21040ab87770efe0c84447892706ea10741788739122a1eda05ec0bd00ee12cc27482f50b462f7c40740bd80ee026411b407786f600d4024813d00ee058c07985770d961ebc05e817d01d502f63ba8049027a01dc07183bb019a1dcc290816301e602f2071c07702c6026a05ec5770d8a22443bc83c701c6247c16a811302ea17da04dc6910ef101de1bd80770efd0226252877480ef00d4044859b0b46012409e807701360f1c2b38775094a15dc71c86c307ce21042e9818104de045a04dc077009204f42b380890b36168c06685790d8621042e985cf04de06041f38a670262062c3db81bf047e10e40738e63003e071c12780bc80ef012409e85670112168c20e8775094a15dc36188410caa026c2088101134601dc02e8c3c8203062c3db80fd07ce10ec4df82cd04de0ee411f8071000103f63db81bf08720a341478e3b1a5501de37b80cd027a1dd425285770d86195436586730842107c20e85670202268c07e852b00ba01dc1dc82f102cd026e3ba84a5083a026c06681028137168c1e3853905ae2a4404d810882071dd4252804902061ccc1d24103827a15dc3628893020503f609e85770d8a224c07e4089806a168c0ff811b077603341d08089073d046e2d181ff02360e94574816506320c4c04c88ab029d046e02481a10e490226026811b011106860188049027a1c4a098c3e7030204c43db418184961d2a0a7c5410439047e051887a8237097467c40fb874a2ba4111409b86ea09f41d882c31ca9012612c8048811317141a685c680c3168c1b28c58809301841348035013603ec680804919ca0b54071404980c209a407d8d0101e600d406680490112234c3ba40fb80c209a4207841113ee07fc07d8ce505d6168c0c3834b0b6503ee04d8061019a00d413489f700921e84388857d0d8621040c2837b082207fc2d18c490b66064c17e81850ace168c62485b31c26064c21c8e6304de0a3431483b9083a32fc3bf404980c2012407d401b8472089c00d83590d7d03ee134840f01f627da024c04900c104263bf874b07ce109c39c41018ace03cc3bf857d0d862104533897881f7061c70e81010235018601a809b06a2167c68081090b8e03cc26b8061030a138c066857d0d961ebc13680eb835e038a030c3510212167c68080fb0b8e061c6bc837518f200241a38bbb00c22d841ad811f029e03aa08fc1810342047a1adc025003208f417ec001087506060c08bfe835f03cc2b387790eee25ac17e8502816302c40d743518b4600d46bc8109019a17142e3809909ae0d44277853b0a6a0b5417580ab0eea20343bb435186ea0d441d24353876632541d843479776191c1d2409b86a6103c04d803506be0dec1a3859f030a356427a8d0101120334079835b11a6)))) (q (q (q (ReplayFast.packedGroup 6 0xb6007802c80232e3c37b40098022002408a8133050a019a024c1c1048e22fc05b880880430084362402b88ce1752010c1c10d7100460bd84bb11f9003e01380350022003c01585fb0b46022a008c0350042004401585fb00b10046010802b0526004402980208023012418480110eea1c3c0e087250eb60dcc253809902e901662748a190055004600880278ace00d2008c02b002205ec02c802709d213045e2802b0bf613a41aa8a0d0d6a0ccc2ac8df280b300ac0bd820d108d009e008802b05260044037877f0eb600ac008802702ee00d45c7802b0bf6016414b4027802201bc3bf838300c200d4024875b004e25fc184857b0d961ebc03f871d0e5237c4508407f804e25fc184857b0d8a224c03f873b03aa1be203fc02712fe0c242bd86c5112200ac00885fb15f20a5a030c027006a01243ad897f07060c24098857a804f004401382930055009e3ad8035002200ac0bd84bb004e278c02980590e621e243a2859d0f45014e01585fb00a501663ba87250b361e8c39c405383a20a5c27888ab053623a2013c201026e1b22008c035001f0084013802b002217bc456815d004a03ac11480c70136032c6f28263001e05fc417859f04d61f0c02c856500a615ac161807f06a60ed421888fe80b315842288e3c80a700ac008859f13c6009c0108565033601a4230402780560044010815d115a00941068027045200ac0088021115a20bc1318a4a804f00ac41788ad02d60442010c779005600442cf85ef0e4a00840f6802707ae10ac029828711b205246b48a7108620e0c5d881590af2193415e40538056004401080cf004e10ac01287390e1e1ddc0e08052804300440138021005610ac5b9402180220184184857900560044013842b004a00844d34027805600442f780cf004e0162030c02b11b2167c2f782870bc60d840588b370a4e04bc0b88283018a0ae202cc011004a159c1848061019e01642ce80eb0ec2021c1b986b681d70044015844d019f0044058c9e300550046008877e80472c243cb4011820202c406780110056083c66784f306290046015820f04c6168c0c38ccf08ea235c0c980110045035e2cd86c50ace2ea43ad40cf80921de408483090e72070453387250e1e0da41c58aed0d961b0c33987af1082195407781d70202159c06b80eb019e0da407681c116e60744015810308462f7c1a2834905ee0c1416a812481d706744a189c1083a09bc07541098e72299c090830901ae040419a84ab0d961acc3d784dd022e033c14d82ef021103b606b8101016207fc0e983c70aa1035e3bc80490612035c2cd85670eb60dcc486833481af1de405880ed01ae159c533872506d2044c0f687dc81db02c4080856701ae03b408986e712a6159c255813712ce30543bb41138b362b142e740d78612166c058873914ce12ac1ba85771c721b2c20e87af01ae04265088776816301243bc8101021229a405883830af21b2c3d781130b46061c40780ee822702c40848725070629a42bc86c511261bdc38788b50eb502c608081130b4609a401582630162171a08dc0cd0af1044e1ba810914d204042b380cd0af21b0c420811b03fe30dc089411b821229a406685790d9a18ec361865510821b2c35982950b361c944388033852a033453487390dee299c38781d7000a13743e687e9006601ec4044109820200ac505810881d716e4075411780560a7426b887b0a5e02bc30d41138056094c0e8821f023e2dc2084c3090e72299c0848155143a1dda084c7250dee0c2408483830afe1d6a084c10114ce0704184856700560dd406685790d8612ac4208e39138210742d1823711ba09bc1a184df09e616e45ef801b01d50406024877900c301843ba40d7878e144a030c0610056035c6d88b730d21035e18487b50d8a224406b40fd86ea194206bc17d0fb1018606680608137026c01540d397ce18f2056c307027d026e107814a8133242c347864b0719021e1de87608093115c015c035009200d40158025010e04f42bc86c5012a034a043c035010e01260248b72810f026c0434097830a07ec4bb4087815a02640438579132615d40e780970912041447581791b0a175a043c02b004a098404340ad815a0262043c0990ace01243a3873503ba15e436587af015a021c3af8761028e1f9a056c02b0b3e061c407409b891e00aa04cc02b0b3e01842f6808b9a0609640d08a091155021e024802b0bda167c10b406181361dd201cc03903ba2e9201cc3bd0e6900ae01a804916e6018401c8087005615e409e814f06b900ae043802b009209843b34087810e034c030802b00721d2c3bb808b0dce22342bc8167027a053c387408b86e6159c5c6826f011604f4132408b86e6053c056870f03ca2252043c0610316168c407803880c301245b98039010e1b140158567009216740308ba90ecd01860158039010e1b14449884d00921d6c03983730b46018401c84e9009212cc21a899504120b541c783f50e96171c39c89510e49021e03084e90af2264c0e7813d012e16fc6678337067900ae0248b73005600e40e8881503161edc21b821d010e038434481da810f06742de820480571dfc01580738e961ce43bb81dd010e249a015c1d100c200e42748ad7096610d44ca8073102a040c51e89db0056079c0ed832b103622c4103822c805710d40e884e90442) (ReplayFast.packedGroup 6 0x8402180cf03da03142ca86cb0f5e031c2b380c5014a1f9a021c0210012159c14e8b8f0256010c2e580250e4a1ddc3bc81550e721c3c2ca808b1c8a1b0c02486550c4206d433280d4808704ac004877f15361ddc38789370b2900860338021004a2e3c184806f00121ddc3bc87b30d8a21b404a803b8eb6009e1e3898d0a4a14e2010cb8f061200240108153018a031c075849314390086392829d171e0024049877f06120864090856715361ddc3bc815502d2296413786cb0d8601243598841003a0c7445d825a803b1fa430d81850a6100665c780ac801300d43928009003207bc37b4019801204f45c783088013009c01a801d0146006406685790d8a019c436818f0966002428a80ab086a23340e180250282169c69b8bdf09ae007c63c89f300fd006600e80a300ce0024012802d00322dcc375875a8033063c0048515038612cc33380ab06ea0f1c3b9801904ce030c021808c803b019c01080a3001200b43928025019a15e436286cb10da224c3d781410e722c843a784d30039008600480a3004a02a4026803b01a203ac062809b0936059c01086cb0d860dcc3d7865501960174236403b814600243928025007602c4064403b809a02a403a80a300121c9401283870eee126470086c510da224c0a081810e720d5c318803b02de2fdc384404d80ce028c0048025009a0304064c747174a1baa060c0090e4a0094058c24307b61d6a026c18f098200241ba83c7033a0b9c17281bd009a155c29c80c117be2062054c02d0011028e1e4800880bb06d4178805d10c502761fc847a81230a3c54a407f896615240a1899480e31b14361886d0d4a21044ea80b107a20c82036cc7f0e11011e43686a512fa02c41fa82a4803b12645084009804e00d4004872500ce1d2c038801d0eb60fe45b98130803b01c4033872500121d2c121877f003a1c3c2588b0102761b1436183ff10da21040368459028100760c780c900e2002404784b306f62bf421a81b1119a0074023407180ce1c94004877f0192063c0488b730af22234038807e81231dfc03387250012023c064818f03a602443878b01039a22343dc807e8123063c57e80670e4a1d2c1218435036208440e9818f0e4a12cc21a88cd003a076c00f809d0272276c55f4047844e007c2218bdf008e137a038c0a308fd0026064818f0e4a1dfc004809109a21d6c1b9806707f21b14361886d10821954662818108b20f5408e841d0e7211fc5c780710f860432048c18f01921dfc00480910e1e019c39280f70af212c436286cb0d8621b430888410caa060405b811d01521ce208ec15d16ca189420f8c16816f116430c83fd12f902a64d280108123019c048875b16e61b7a048c18f15fa33ec21a84b3119a089c18b844305f500260c780c9096610d4004809102e5028e0e680a9023902462598435016d00263bf80c9031e04d40e9818f15fa1c94259843503620024057809104221ce42bc86c3108219540ae81cd0146087c20e8192816f2f2c0ed80b682e723340cb81b2826b074c0e684b3086a065c0b940f795fa12cc21a83bb019a0dd4466819d19f60ca418b88dd0cce07345078591046102de0e688cd102a0c5c00f80a9026a087c5de832d016d02461bd83bb019a0ca410c80f7009a199c04841198ebe06bc38540c9806a03243bf40d581aa09e2064c0c912421b9a064c1190eb60f9c03387250eee03245288b730af21b14365886d0f5e045c4d48b110d09046608c8034800f062c1ba81cd0f6e10dc22480070589055e3bb8c7f0e1d04663bf81190eee055c0cd870e835f126c0cdc2db0aed04663928067033604640d787910e8a1d5c24c87e4835f066c08c892100fd04660c784c1023215e436587af0eee0f9c0ab846a82330dd41dd80cd0f7e0464161819c8337019c0c7819b036e0b9c17281b9019a15e436587af035d06e61e381b9037b190c0d841b9878e086402680f70a720b041fa84d702ae05aa0dbc18f0982067406685790d961ebc0cd81af8eee0f9c0ab88a28343084410a8014833b0dd41e382af11da1f1a0cdc18f04f608042608b8f1ce20bd427c82511b66281411a4193839a32fc60b826f0a022d94055861917be087418e8640831f01bc01a4033838200ca0c2c1c1063500f60e08322801f003c01e418183821dc20bbc00f046505d60e0823a82e3070427040e9838203a20b5c1c10c7105a60e0871e82bf003c0de415d8382075a0acc1c116d9054e00788a8829f0704428414b83821c120a4c00f0541051e00782a6827f0704233413b838222fa050c00f014104ce0e0822a826307042e4412f801e08ba092c00f1d41047e0078d6c822f07044c8411383823a8a088c00f02a504260e08c34820707045e8410183820d12076c00f09f9024e0078092811f003c04740eb801e1d0a068c00f0ea9033e007872e8197003c3b240c7801e1e52062c00f0f1d02de007841a8167003c3c340b18382135204dc00f0e31026609187888057070452c8e390c721b141e88224802f070424685770d8621042b386cb0f5e1b1450386cf0c2a005c0688275145618240b4401783821234233802b002e091432480b3117d022e0e084e507fa18e203fc74b0e7209cc529406f8eea01bc496806680df12942bb4067801e1df2030c56700d901662b3815e80a707041b1402b838200aa004c2010011)) (q (ReplayFast.packedGroup 6 0xe601386db111a00e42bb400b80ce1dfc004800b030e0194036805f086a1224055804d011e135c27c84eb01ce012c6678e1d039e116c0ce80ac80db0024036800b001e035a036c009030e002c032804d00da10d42598e9d011e039e00481cd09f2095c073406d801201340c3800b00ca073440a8095076e15dc361884100da0f9c6cb406d9d26256c1db85770d961ebc03640bb824e1d1a04ac00903121eda032c009042604140c6809c8017002c0334043827e0b22005c00b0e22010c0328b7316620252032c04300161c4405d80650ae902ee004804f07761a1c672833702ee347c70e404380161c4405d800900161c4402780ed0aea1b14436804281db00240e981cd030e0eec1d083a3042a2fec2b240658d8a21b40048043809e010c29c400b80ce1dfc044800b01a200ca005c0650016034406bcb73016101960328066813711043ae406581360344032808900672dcc2b385750d8a1b0c448886d0caa00cc60e873881a300240c380288137026c05d800b8012084c0c3848912fe293408a800b0d2d02ee5b980b38aea1b146178774813700240e6804f06f6138c5f18215074a0c64170821c809b002416780670012026c059824d030e01344e78db10efe2dcc14a80d70ae902ce004820f030e093402681a70da2333c0f589cf0026069415d82e3102a0b4c0e6809302fe371407a81d881370024026820f199e061c12681a70da20b8c4e78db109d6265402f80b3013602c62ba80a181621b1204dc009009a09340c389cf041e333c0d386d105c6004c0d282bb039a20540f582d305e60c5c5a74097859e0022026c0091b621d6c02680a1012e21fc3628891022101360048db10eb6025c14e809b004a03cc5b9812d012a021c36284e5109a21b4026409b81ee002204bc09701da02ec5c7809a8177002407680bb1b621c4406840ed80ce002407680f79b620224068cb730aea1b144368891053a00ca058c56701a100ce01980b101d22d343ba80b905b20922059c0091b622dca04bc0091b622dcc04b857901661b14252889102bd03b6004817b049a1f5c14085f51cd5025e0448b730af21b144488b310eea0aa421f407d8012375c04b824111d6053a01cc039012900f636d888d0ace00f403e4095812a15d2075c02f028e07d40a440e38e1607dc37940d9832a15d2037c12f03c6052202ac0090fc60dec31a82e700aa01ba06ac1630a45026e04d81e101d50346658875a819f1d1c1e086f081971be40fa874c805f00bc3ab40c98df607d43a7402980520022063c73903c61bda062c70f03ee1bda060c009041a25da031c00902b6128406040578066002426b805700c5030e004843507761f0c0c18328811f023c2a240c18012025c0ad899b0352049419c82e5002a15ac198815102c102f6258870a816f12c438d403789ae00da030c061016d02c629b8a5c815b2dcc05440ab801210d474e40a9812a15e2051c009086a28f40b64087810e028a052c3ff00fd00de1b98036814724ec3b0409f8c4a02da04ecd8b00110256362886d004d02364368a0100ff00cc1244077801204143f18179070501be004888308c60414034405f89323592026c03316fe0ba45be404387ea03a201dc737001100ce0c88009806a00243924021886a20540e685648013019c0108009027a010c0a686c506690086004874a80371d3c091875080331c343a74011883a011a004c03500ce0024392801906120044010806f004a1bdc2d3805f0eb60dd4019886100ee110c197801a80670dd401285a710c202f417284871282006a013c97d003b0fe43ad40198012359c010401180420044184806f0012009400c85790d8a21b402184ab004e040c3ad4019804a0eec5b9837510c2110c172809f11da0cb40bb4011804200241438a8b1aa500360e684350595002600e800900320c22004c7250076046c01d801d00121b2c36186cd0d66210432a863b001a010c387877f0ace00cc53381010959003601d86c310820334004801d052a1b2c33986c510da01bc21e85670efe010c008870f000a01340c0808b00be00343f4867105be27045878942809b07344e18241145900ee00e80090efe00ec14a8576807701bc2b386c50d8621b44208655171e010c39c815d0e1e009c3ad804d035a0614256401d8042007454c8308803b1c943bf803b02360084037829d0d8a1b2c361886d11261acc4208655008601fc0ae86f7095628d403a8815001212dc21a81210ace052c00e875b039a137c46e80bd17be0bb422181eb01d901fe01081c90e7100ee004877f00760cd43bc403b804201bc0e4829d0d8a1b2c361886d11261acc4208655008612ac09085670e7205740a5801d007501d6438808b0c4d00760268133035a007202fc3730139013609981170fd101262db80468043019c01080090ace0a7402682b500921ddc3bc81550e721c3c37b87b31c8a1b2c36187af0caa06d402f866314210126010804d056a00242b38075004a1c943bb877902aa1ce437b87b301161b2c36180490f5e19543f48a11036a017c28540758042013415a80090ace1dfc03a8abb028a1f7c394407580121dfc0908021009a0ad42b3829d15361ddc3bc815507161ecc0b480d90d961b0c02486b310820074272808b06050136016804c80bb0734071404d8efe010c0918776808700243bc40218012) (ReplayFast.packedGroup 6 0x1b2c3d781570efd0046193807e8013019c0048b31005a002c00b804e8013002c0048383016500260048017001603342ba86c50d8621b442080e907fe1d2c030877e80130024008402787fe091409d40178016005c1c18b3101b215d4362886d01d202e4448829d00be026a00bc01116620a74013857501b21b1443680e90172005c004c107039a00f40048439043a01a2013c00b0199005e1fe807e802300445988017001600b4534804b069d007e38d879111c21e5a008c02700222cc400b877f008e007c4378cc4804f004459880270066234c0154033804e004414e8b310aea0364362886d01d20ff4052402786ea2cc400b800b018a009a008c017166200cc5b9800b009a07942bd86c310821b144488171039a205400883250efe005c00581e50af61b0c42086cb0f5e2234020875b00861dda026c01700662dcc14e806b008f002c07181190ecd00ce0e68b31002e002c0e98033008e07942bd86c50d862244420844100232cc43c087891b5a00441904041802e002c0f280410e99011e01981cd002e002c2b3829d00ae29a42bd86cb0f5e020c020c57b0d8a2244598801702e203641928039817201fa019c1d31662005c005803303ca009a019c1d3039a2cc400b800b00ae29a4013c3bb00821dd200fc00b0706020200bc039002e025c01680270049005e005805b1662005c29580eb1226013200bc01f1662016c01c8121001600fc69486c31082011c00b88d2803f016c01c8121020e039c0488b7312b2007c2ba86c510da03a401983f507f2073440a821a802f00cc00580cf07821c0c37c80170df500ce00586f30e8e1d9c3ae80330ebd01ae598857501b21b1443680e90806017e200807e80b72cc401c875b0016016c1fc806a80b70a7401c875b00b6073402b805e80d725f436d888d070615d202fc00b018d016e598857702d61b1420184010119015e08089c2808f1e0402b878880732cc401c8047001600b4027c04b1a51011e08385a718f2009407682f90256054c21d8289000100e659880470072016c026c78301321e0201cc0471662002c01c806f009900e60b1827b007204a40bc40479662013c023802b00b70dd402d402b80161e246d680cb0055016e00588d3077601040178817019101060b5857707ea1b14020839e808f013c598800b008e34a436286c3108224443c082bf00af01e43a64047839a0dd4598800b01ce25640ed80cd0aea234c36282bf1b5a011a027cb310016041c0bd81490072013470c88d308820eec3fe81810dba0fd44be404d8aee012e3628891009500e6080827b01f100ce0fa80168053108413b8cbe8017002c033400f8ebe048c3b3400b8052013c21a8033001e015c026800b020e016c01c848902860da202dc00b0052013c26b814b052a003c06b8032809f003c0198057009a016c03640338052041c0e682b1001e1dd40058779093e00943bf80570065003e02f800f009d017e02b804d01a20edc00588e30aee1b14448805b0eea1f643bc405b801605f2027c04f0052074c02d843500d60e9402f82e708b60502035c2150422050407b801480bf074c027810707420e940c182e502620214162405b8016015c068802900b6017a034c1cd028a06840e980fa80bf013c29c8ac90396085417540578052015c02f80d50016041c09e8a8900d602446fb826f05221f0c1dc877f052a2dcc20e817480bf04dc01440578052056c082815102ce04dc085403d820e07340e985648077135c06c4029807a015c014803b001601341b48ea5007100ee02b803a8053015c014804d0016073440a8095076e017c2bb80658d961ebc077405f8016055202bc03d0052002c083818504822dcc4758ea501b100f6014804d001605cc027800f007614e456483b7156e01a410883f5030e05ac26b814c80530134014803d00ae00b401340578016047a01ec00b004a047a014c00b020e00a401d817d0079002e033804d001600b4083808f00ca0edc2d38025031e017c02b84b3018602a202fc08f020e019402f80b0801303f40044195861e00220c9c2c70011064619e8008831f0acc004418d9bae00220c5c2ad00110626198800882c30584004400f801e00220c3c4e7001106164e7800883070e240044181855600220bfc1f1001105e60e2800881f303e400440dd81ba00220bbc977001105ce0d4800881cb0394004416f851600220b6c669001105a6168800882cf0c0400441638cba00220afc61f0011057631a800882b7138c00441538fae0022022c045001105462518008829b220c004414b82b600220a4c25f001103fe07f8008828f1f8c00441458b6600220a1c36f0011050670e8008827b31cc004413997c6002209acc1b001104ce5f9800882632cac004412f97ca0022096c475001104ae5358008824f282c004411d92e2002208dc99b0011045e42d8008822b07e4004405180a20022027c04f001104460cf8008821b069c0044107830e0022082c2550011040e12b80088203093400440f7820e002207ac105001103b6106800881cf07ec00440d583fa0022058c009001600940478187056602c40048187011e002c1598b72811f019c004800b166200b42d38025009a061c036804f0a722b243e58c7880db02b406a8038809711043ba403d8012013c0268187005214e41db83f502e1009e598803d004d))) (q (q (ReplayFast.packedGroup 5 0x1844362886d0d86008c031801f04fe00a601385770d862104362886d00c1007e2bb86c510da007c3a840238016010c2868015896602ac57e8015015e010c420806100161bc41e187088033021c04585770d8a21b400c4005800a005c050857680430404005827b02da350411a4005800e002414e80170aee1b14436800500061e5c00fc08b003328b401c896e800b00240038017000600042b38017001615dc366863b0012001c066810701821b0c42086c510da1ce438787790dee00a40028a2d00f601d2000c1070182040408a827b026605b40af88851d0234746d282b7046a036c0004003896602ac57e80150266041c060880f0146072c072800301fd005e0048007001f041c0104007800e005c2bb86cb0f5e159c01140078012005c00385770d8621042b38eaf001e049c032400f9d26048c66c4007802e15dc36586b30d8a21b40048007070e003c00c87571bf6007c0208a00803300241c3800f0aee1b0c42085671d5e2a6c00d80330031003e0058101024e045409980d302d9001e00b85770d961ebc2b38023002e002400785770d8621042b38eaf000e09bc009400f801e1d82003c577002e1b0c42085671d5e2a6c00d801902261074003804680331b2c35986c510da1e2c516829f1301001e2b38017001215dc3618841022610741dd8019000e00f41fa807c808f15dc36587af1cee2672009c00b0202049c08a813302da045c0bc8047002605bc0ae8d1501ba0dd40ca809301bd0106120818c806715dc36188410d8a21b408486cb0f5e2e3409f82750091005e020801700661dfa024c6250f9a11640ef816a808b002c08380f104e2068c02b82a280670e1c2bb86cf0c2a1b3431d86c310821b1443680090016041c2b38033039a20540228165083a0134084804f0782012474980530e79012636188410d961ebc362850f0091014e0ac80530346015e120803102c1013e00586fb124e1bba026c6cb0f5e24943a740338aee1b0c42086c510da21341fc8cc50096042401983c115ce0c9c02c4033801600cc37d404b870e002c067893a808b041c0e6881500ba10dc224821d1a92011427c804b0316044411e404b839a064447b8318807b00f421b80e08067143c0194041802e15dc36188410082012c0264013802603dc097404d8ece02ec71f404b802e00240058043021e002c0668072808703d42608193014e13e402881408083005c2bb86cb0f5e00242b380410ebe1d9c3a386d3071611a420e82f1122a017401380328083005c0048169000e005c3bf80198aee1b2c3d78019004e0f9c3bb80338d86210436587af0b6e01c2015c2410275005e00481270aee) (ReplayFast.packedGroup 4 0x135c093817f025a02b40e6400981120002003c4ed00010016028815d09f20532000c067000a002c000802d007e001c2d380250012041c1c1857b0d8a1b34367884d10da18ec30a801302c200c46a08b7d023a1bcc3a387350fee009c022833f013d004e0058007070609040008025003a053a003c001005a0014005803f0002169c004810718f20dd40c3815d074a05841fa802a800b025c000c0670012002c0838005039e0004003817714d200840f2400780020014004800b000e00bc06480130012073c083800b03ca03d409a803f013a1304540807704de06ea009c01b024607d437e4007839e002c0838101024e0434534813301a5000600281cf0012002c0838007002e004c0bb8a6900020792009c007000a073c004800b0026079401f80f5028e0634097805102ba0904173805508c60eec01d4013800a001c1c380090016049c534827b0025005e0048017039e002400581e5007e03d40a3818d025e057412082e7042a1f3c51780d8802f07340058101024e270c5344007800a00240058043018900162bb86c510da005c00f8005000e1d9c6068796800f00a400c4005803e001400b800b0aee002400380cd0d862104362886d109a008c01380610ece0fe40b58ae709ae06aa011c04b0e8d007e0028017001615dc00480070d96)) (q (ReplayFast.packedGroup 3 0x1b14426886d000a0fe401b897c8007002c0048003004229a414e800d019a15e4362884d10da00141fc8b7f00222df2006c003001202f400040058026003c00340038026002400380010912002c083829515fa001409c810d001a000c05f400d8016041c00380130002002414a8afd02721224002810d039e03341bd8199016e15e4362886d0d86003408a80148027002438880008013002400380010912002c009843501ea052c08d83390282005c410812517cd005e07a80070296046c19c81890281004e00480f3000100464be8ae7016a0042004c009000e10d4000848901ea208c0a584eb0282010c0058d410206) (ReplayFast.packedGroup 0 0x3500ce001c00084890016002400980cd086a003400181e50af2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442795 : (runProg 6 (evenMask 217) (s2442795,get4 s2442795 0) p2442795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h17 h21 h48 h53 h58 h64 h100 h107 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u93 := (R (R (R Z4082 u29 29) u48 48) u112 112)
  have u36 := (R (R (R Z4105 u48 48) u100 100) u112 112)
  have good : Claims4 f s2442795 := ⟨⟨⟨⟨⟨(R u65 Z32 65),Z1406,Z2346,(R Z3313 u112 112)⟩,⟨Z560,(R u93 Z1564 93),(R Z2642 u123 123),Z3715⟩,⟨Z882,(R u36 Z1804 36),Z2806,Z4030⟩,⟨(R Z1213 u72 72),(R u121 (R u107 Z2106 107) 121),Z3096,Z4147⟩⟩,⟨⟨(R u65 Z396 65),Z1422,Z2398,Z3378⟩,⟨Z613,(R Z1609 u64 64),(R u36 Z2659 36),Z3792⟩,⟨Z951,(R u6 Z1918 6),Z2850,Z4052⟩,⟨Z1309,(R Z2166 u122 122),(R u121 Z3137 121),Z1309⟩⟩,⟨⟨Z450,Z1481,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3510⟩,⟨(R u70 Z668 70),Z1639,Z2686,Z3854⟩,⟨Z1001,(R u7 Z1965 7),Z2903,Z4074⟩,⟨Z1362,Z2239,(R Z3205 u122 122),Z1362⟩⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z1519,(R Z2591 u122 122),Z3602⟩,⟨(R u71 Z721 71),Z1724,(R u53 Z2761 53),Z3880⟩,⟨(R Z1158 u85 85),(R u71 Z2004 71),(R u121 Z2943 121),Z4119⟩,⟨Z1384,Z2309,(R Z3258 u123 123),Z1384⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1410,Z2362,Z3320⟩,⟨Z568,Z1569,Z2647,Z3756⟩,⟨(R (R Z892 u66 66) u81 81),(R u36 Z1824 36),Z2811,Z4035⟩,⟨(R u121 Z1252 121),Z2124,(R (R Z3100 u122 122) u123 123),Z4152⟩⟩,⟨⟨(R u65 Z408 65),Z1427,(R u107 Z2421 107),Z3385⟩,⟨(R u93 Z622 93),Z1617,(R u36 Z2663 36),Z3806⟩,⟨Z978,(R u6 Z1925 6),(R Z2856 u117 117),Z4057⟩,⟨(R Z1319 u122 122),(R u107 Z2201 107),(R u121 (R u93 Z3150 93) 121),(R Z1319 u122 122)⟩⟩,⟨⟨Z457,(R (R Z1502 u22 22) u29 29),Z2568,Z3550⟩,⟨(R u70 Z676 70),(R u65 Z1676 65),(R Z2696 u100 100),Z3861⟩,⟨(R u70 Z1097 70),(R u7 Z1976 7),Z2908,Z4093⟩,⟨(R Z1372 u123 123),(R u107 Z2259 107),(R Z3210 u122 122),(R Z1372 u123 123)⟩⟩,⟨⟨(R u107 Z507 107),Z1525,(R Z2615 u49 49),Z3616⟩,⟨(R u71 Z729 71),(R (R Z1741 u66 66) u100 100),Z2790,Z3884⟩,⟨(R (R (R Z1186 u8 8) u22 22) u23 23),(R (R Z2035 u8 8) u48 48),(R u57 Z3001 57),(R (R Z4132 u48 48) u112 112)⟩,⟨Z1388,Z2323,(R Z3263 u123 123),Z1388⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1414,Z2374,Z3335⟩,⟨Z576,(R u93 Z1573 93),Z2651,Z3776⟩,⟨Z929,Z1880,(R u53 Z2820 53),Z4041⟩,⟨Z1269,(R Z2140 u58 58),Z3105,Z4157⟩⟩,⟨⟨Z421,(R u93 Z1466 93),(R u107 Z2427 107),Z3415⟩,⟨(R u6 Z647 6),Z1624,(R u36 Z2667 36),Z3828⟩,⟨Z986,(R u70 Z1944 70),(R Z2884 u64 64),Z4062⟩,⟨(R (R Z1344 u19 19) u25 25),(R (R u107 Z2217 107) u123 123),(R (R Z3181 u58 58) u64 64),(R (R Z1344 u19 19) u25 25)⟩⟩,⟨⟨Z466,(R u93 Z1510 93),Z2574,Z3568⟩,⟨(R u7 Z694 7),(R u65 Z1685 65),(R u53 Z2703 53),Z3866⟩,⟨(R u70 Z1103 70),(R u71 Z1991 71),(R u57 Z2919 57),Z4098⟩,⟨Z1376,Z2278,(R Z3233 u64 64),Z1376⟩⟩,⟨⟨(R u107 Z519 107),Z1540,Z2623,Z3641⟩,⟨Z745,Z1746,Z2794,Z4019⟩,⟨Z1194,Z2064,(R u57 Z3014 57),Z4138⟩,⟨Z1392,Z2327,Z3295,Z1392⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1418,(R Z2379 u112 112),Z3372⟩,⟨Z580,Z1579,(R u36 Z2655 36),Z3784⟩,⟨(R (R Z945 u67 67) u81 81),(R (R Z1902 u69 69) u117 117),Z2839,Z4046⟩,⟨(R (R Z1295 u18 18) u58 58),Z2156,(R u57 (R u53 Z3116 53) 57),Z4165⟩⟩,⟨⟨Z440,(R u93 Z1477 93),(R u121 Z2528 121),Z3434⟩,⟨(R u6 Z653 6),Z1635,Z2678,Z3835⟩,⟨Z992,(R u70 Z1950 70),Z2892,(R (R Z4069 u48 48) u112 112)⟩,⟨(R (R Z1348 u19 19) u25 25),(R (R u107 Z2222 107) u123 123),Z3198,(R (R Z1348 u19 19) u25 25)⟩⟩,⟨⟨(R Z472 u66 66),(R u93 Z1514 93),Z2583,Z3575⟩,⟨(R u7 Z706 7),(R u36 Z1705 36),(R u53 Z2754 53),Z3875⟩,⟨(R u71 Z1146 71),(R u71 Z1999 71),(R u121 Z2939 121),Z4114⟩,⟨Z1380,Z2303,Z3239,Z1380⟩⟩,⟨⟨Z550,(R (R Z1558 u23 23) u29 29),Z2633,Z3708⟩,⟨(R (R Z787 u72 72) u112 112),(R u107 Z1789 107),(R Z2801 u117 117),Z4025⟩,⟨Z1202,(R u121 Z2098 121),(R (R Z3075 u58 58) u64 64),(R (R Z4143 u48 48) u112 112)⟩,⟨Z1402,Z2335,Z3303,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),Z1407,Z2348,(R Z3314 u112 112)⟩,⟨Z562,Z1565,(R Z2644 u123 123),Z3733⟩,⟨Z884,(R u36 Z1810 36),(R u53 Z2807 53),Z4031⟩,⟨(R Z1215 u72 72),(R u121 Z2107 121),Z3097,Z4149⟩⟩,⟨⟨(R u65 Z399 65),Z1423,(R (R Z2404 u43 43) u48 48),Z3380⟩,⟨(R u93 Z616 93),(R Z1610 u64 64),Z2660,Z3801⟩,⟨(R (R Z973 u18 18) u19 19),(R u6 Z1921 6),(R Z2853 u117 117),Z4054⟩,⟨Z1312,(R Z2167 u122 122),(R u121 (R u93 Z3138 93) 121),Z1312⟩⟩,⟨⟨Z451,Z1494,(R (R Z2564 u18 18) u49 49),Z3512⟩,⟨(R u70 Z670 70),(R u65 Z1670 65),Z2688,Z3858⟩,⟨Z1002,(R u7 Z1967 7),Z2904,Z4075⟩,⟨Z1365,(R u36 Z2243 36),(R Z3206 u122 122),Z1365⟩⟩,⟨⟨Z503,Z1520,(R Z2592 u122 122),Z3610⟩,⟨(R u71 Z723 71),Z1725,Z2764,Z3881⟩,⟨Z1163,Z2005,(R u121 Z2944 121),Z4120⟩,⟨Z1385,Z2311,(R Z3259 u123 123),Z1385⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1411,Z2363,Z3328⟩,⟨Z569,Z1570,Z2648,Z3757⟩,⟨(R (R Z894 u66 66) u81 81),(R u36 Z1825 36),Z2812,Z4037⟩,⟨(R u121 (R u93 Z1255 93) 121),Z2126,(R (R Z3101 u122 122) u123 123),Z4154⟩⟩,⟨⟨(R u65 Z411 65),(R u93 Z1455 93),Z2422,Z3386⟩,⟨(R u93 Z625 93),Z1618,(R u36 Z2664 36),Z3823⟩,⟨Z979,(R u70 Z1938 70),Z2859,Z4059⟩,⟨(R Z1320 u122 122),(R u107 Z2203 107),Z3158,(R Z1320 u122 122)⟩⟩,⟨⟨Z459,(R (R Z1505 u22 22) u29 29),Z2570,Z3563⟩,⟨(R u70 Z677 70),(R u65 Z1679 65),(R Z2697 u100 100),Z3862⟩,⟨(R u70 Z1099 70),(R u7 Z1977 7),Z2909,(R (R Z4094 u48 48) u112 112)⟩,⟨(R Z1373 u123 123),Z2265,Z3211,(R Z1373 u123 123)⟩⟩,⟨⟨(R u107 Z510 107),Z1526,(R (R Z2616 u19 19) u49 49),Z3617⟩,⟨(R u71 Z730 71),(R (R Z1742 u66 66) u100 100),Z2791,Z4015⟩,⟨Z1190,Z2040,(R u57 Z3003 57),Z4133⟩,⟨Z1389,Z2324,Z3291,Z1389⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1415,(R Z2376 u112 112),Z3337⟩,⟨Z577,(R u93 Z1575 93),Z2652,Z3778⟩,⟨Z931,Z1883,Z2823,Z4042⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R Z2141 u58 58),(R u57 Z3106 57),Z4162⟩⟩,⟨⟨Z433,(R u93 Z1470 93),(R Z2432 u112 112),Z3417⟩,⟨(R u6 Z648 6),Z1626,Z2674,Z3829⟩,⟨Z987,(R u70 Z1946 70),(R Z2885 u64 64),Z4064⟩,⟨(R Z1345 u25 25),(R (R u107 Z2219 107) u123 123),(R (R Z3184 u58 58) u64 64),(R Z1345 u25 25)⟩⟩,⟨⟨(R Z468 u66 66),(R u93 Z1511 93),Z2577,Z3570⟩,⟨(R u7 Z695 7),Z1687,(R u53 (R u21 Z2704 21) 53),Z3868⟩,⟨(R Z1105 u85 85),(R u71 Z1993 71),(R u57 Z2921 57),Z4099⟩,⟨Z1377,Z2287,(R Z3234 u64 64),Z1377⟩⟩,⟨⟨(R Z521 u67 67),Z1541,Z2624,Z3656⟩,⟨Z751,(R u107 Z1783 107),Z2796,Z4021⟩,⟨Z1196,(R u57 Z2070 57),Z3052,Z4139⟩,⟨Z1393,Z2328,Z3297,Z1393⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1419,(R Z2381 u112 112),Z3373⟩,⟨Z607,Z1585,Z2656,Z3786⟩,⟨(R (R Z947 u67 67) u81 81),(R (R Z1904 u69 69) u117 117),Z2840,Z4047⟩,⟨Z1297,Z2158,(R u57 Z3117 57),Z4166⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),(R u93 (R Z1478 u85 85) 93),(R (R Z2537 u81 81) u117 117),Z3437⟩,⟨(R u70 Z661 70),Z1636,Z2680,Z3837⟩,⟨Z993,(R u70 Z1951 70),Z2896,Z4070⟩,⟨Z1351,Z2223,Z3199,Z1351⟩⟩,⟨⟨(R Z473 u66 66),(R u93 Z1516 93),Z2586,Z3577⟩,⟨(R u71 Z714 71),(R u36 Z1707 36),(R u53 Z2755 53),Z3876⟩,⟨(R u71 Z1153 71),(R u71 Z2000 71),(R u121 Z2940 121),(R (R Z4115 u48 48) u112 112)⟩,⟨Z1381,Z2304,Z3245,Z1381⟩⟩,⟨⟨Z553,(R u93 Z1561 93),Z2636,Z3710⟩,⟨(R (R Z789 u72 72) u112 112),(R (R Z1795 u67 67) u100 100),(R Z2802 u117 117),Z4026⟩,⟨Z1207,(R u121 Z2100 121),(R Z3076 u58 58),(R (R Z4144 u48 48) u112 112)⟩,⟨Z1403,Z2336,Z3305,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z1408,Z2360,(R Z3315 u112 112)⟩,⟨Z563,Z1566,(R Z2645 u123 123),Z3735⟩,⟨Z886,(R u36 Z1820 36),(R u53 Z2808 53),Z4032⟩,⟨(R u121 Z1246 121),(R u121 Z2109 121),Z3098,Z4150⟩⟩,⟨⟨(R u65 Z402 65),Z1425,(R u107 Z2419 107),Z3382⟩,⟨(R u93 Z618 93),(R Z1612 u64 64),(R u36 Z2661 36),Z3803⟩,⟨(R (R Z975 u18 18) u19 19),(R u6 Z1923 6),(R Z2854 u117 117),(R (R Z4055 u48 48) u112 112)⟩,⟨(R Z1317 u122 122),(R Z2168 u122 122),(R u121 Z3143 121),(R Z1317 u122 122)⟩⟩,⟨⟨Z453,Z1497,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3515⟩,⟨(R u70 Z673 70),(R u65 Z1673 65),Z2691,Z3859⟩,⟨Z1003,(R u7 Z1968 7),Z2906,Z4076⟩,⟨(R Z1370 u123 123),(R u107 Z2252 107),(R Z3207 u122 122),(R Z1370 u123 123)⟩⟩,⟨⟨(R u107 Z504 107),Z1522,(R Z2593 u122 122),Z3611⟩,⟨(R u71 Z726 71),Z1727,Z2767,Z3882⟩,⟨Z1181,Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4121⟩,⟨Z1386,Z2317,(R Z3260 u123 123),Z1386⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8) u22 22),Z1412,Z2365,Z3331⟩,⟨Z574,(R u93 Z1571 93),Z2649,Z3763⟩,⟨(R (R Z895 u66 66) u81 81),Z1852,Z2814,Z4039⟩,⟨(R u121 Z1258 121),Z2132,(R (R Z3102 u122 122) u123 123),Z4155⟩⟩,⟨⟨(R u65 Z412 65),(R u93 Z1457 93),Z2424,Z3388⟩,⟨(R Z628 u69 69),Z1620,Z2665,Z3826⟩,⟨Z981,(R u70 Z1940 70),(R Z2880 u64 64),Z4060⟩,⟨(R Z1321 u122 122),(R u107 Z2205 107),(R (R Z3179 u58 58) u64 64),(R Z1321 u122 122)⟩⟩,⟨⟨Z460,(R u93 Z1508 93),Z2571,Z3564⟩,⟨(R u70 Z679 70),(R u65 Z1682 65),(R Z2698 u100 100),Z3863⟩,⟨(R u70 Z1100 70),(R u7 Z1978 7),Z2910,Z4095⟩,⟨(R Z1374 u123 123),(R (R Z2275 u100 100) u112 112),Z3231,(R Z1374 u123 123)⟩⟩,⟨⟨(R u107 Z513 107),Z1533,(R (R Z2618 u19 19) u49 49),Z3619⟩,⟨(R u71 Z732 71),(R Z1744 u66 66),Z2792,Z4016⟩,⟨Z1191,(R (R (R Z2059 u72 72) u100 100) u112 112),(R u57 Z3010 57),Z4134⟩,⟨Z1390,Z2325,Z3292,Z1390⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1416,(R Z2377 u112 112),Z3339⟩,⟨Z578,(R u93 Z1576 93),(R u36 Z2653 36),Z3780⟩,⟨Z933,Z1889,Z2837,Z4044⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z2143 u58 58),(R u57 (R u53 Z3110 53) 57),Z4163⟩⟩,⟨⟨Z434,(R u93 (R Z1475 u85 85) 93),(R u121 Z2516 121),Z3425⟩,⟨(R u6 Z650 6),Z1628,Z2675,Z3830⟩,⟨Z988,(R u70 Z1947 70),Z2887,Z4066⟩,⟨(R (R Z1346 u19 19) u25 25),(R (R u107 Z2220 107) u123 123),Z3187,(R (R Z1346 u19 19) u25 25)⟩⟩,⟨⟨(R Z469 u66 66),(R u93 Z1512 93),Z2579,Z3572⟩,⟨(R u7 Z703 7),Z1693,(R u53 (R Z2721 u49 49) 53),Z3873⟩,⟨(R u71 Z1142 71),(R u71 Z1994 71),(R u57 Z2924 57),Z4100⟩,⟨Z1378,Z2297,(R Z3235 u64 64),Z1378⟩⟩,⟨⟨Z527,Z1544,Z2626,Z3696⟩,⟨Z771,Z1784,Z2797,Z4023⟩,⟨Z1198,(R u121 (R u107 Z2093 107) 121),(R (R Z3073 u58 58) u64 64),(R (R Z4140 u48 48) u112 112)⟩,⟨Z1394,Z2329,Z3299,Z1394⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1420,Z2382,Z3375⟩,⟨Z610,Z1587,(R u36 Z2657 36),Z3787⟩,⟨(R (R Z948 u67 67) u81 81),Z1905,Z2841,Z4048⟩,⟨Z1306,Z2161,(R u57 (R u53 Z3122 53) 57),Z4167⟩⟩,⟨⟨(R (R Z446 u2 2) u9 9),(R u93 (R Z1479 u85 85) 93),Z2541,Z3508⟩,⟨(R u70 Z664 70),Z1637,Z2682,Z3839⟩,⟨Z996,Z1952,Z2898,Z4071⟩,⟨Z1353,(R u36 Z2237 36),Z3200,Z1353⟩⟩,⟨⟨Z474,(R u93 Z1517 93),(R Z2588 u122 122),Z3579⟩,⟨(R u71 Z717 71),Z1710,(R u53 Z2756 53),Z3877⟩,⟨(R u71 Z1155 71),(R u71 Z2002 71),(R u121 Z2941 121),Z4116⟩,⟨Z1382,Z2305,Z3246,Z1382⟩⟩,⟨⟨Z554,(R u93 Z1562 93),Z2639,Z3712⟩,⟨(R (R Z790 u72 72) u112 112),(R u36 Z1800 36),(R Z2803 u117 117),Z4028⟩,⟨(R Z1210 u72 72),(R u121 (R u107 Z2102 107) 121),(R (R Z3078 u58 58) u64 64),(R (R Z4145 u48 48) u112 112)⟩,⟨Z1404,Z2337,Z3308,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1409,Z2361,(R Z3316 u112 112)⟩,⟨Z566,Z1567,(R Z2646 u123 123),Z3754⟩,⟨Z889,(R u36 Z1823 36),(R u53 Z2809 53),Z4033⟩,⟨(R u121 (R u93 Z1249 93) 121),Z2117,(R (R Z3099 u122 122) u123 123),Z4151⟩⟩,⟨⟨(R u65 Z405 65),Z1426,(R u107 Z2420 107),Z3384⟩,⟨Z619,(R Z1613 u64 64),Z2662,Z3805⟩,⟨(R Z977 u18 18),(R u6 Z1924 6),(R Z2855 u117 117),Z4056⟩,⟨(R Z1318 u122 122),(R u107 Z2198 107),(R u121 (R u93 Z3144 93) 121),(R Z1318 u122 122)⟩⟩,⟨⟨Z454,Z1500,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3546⟩,⟨(R u70 Z674 70),(R u65 Z1675 65),(R Z2694 u100 100),Z3860⟩,⟨(R u70 Z1095 70),(R u7 Z1971 7),Z2907,Z4091⟩,⟨(R Z1371 u123 123),(R u107 Z2253 107),(R Z3209 u122 122),(R Z1371 u123 123)⟩⟩,⟨⟨Z506,Z1523,Z2594,Z3613⟩,⟨(R u71 Z727 71),Z1736,Z2770,Z3883⟩,⟨(R (R (R Z1184 u8 8) u22 22) u23 23),(R u36 Z2023 36),(R u57 Z3000 57),Z4122⟩,⟨Z1387,Z2320,(R Z3262 u123 123),Z1387⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1413,Z2372,Z3333⟩,⟨Z575,(R u93 Z1572 93),(R u36 Z2650 36),Z3775⟩,⟨(R (R Z896 u66 66) u81 81),Z1879,(R u53 Z2817 53),(R (R Z4040 u48 48) u112 112)⟩,⟨(R u121 (R u93 Z1261 93) 121),(R Z2138 u58 58),(R Z3104 u122 122),Z4156⟩⟩,⟨⟨Z417,(R u93 Z1460 93),(R u107 Z2425 107),Z3390⟩,⟨Z633,Z1622,(R u36 Z2666 36),Z3827⟩,⟨Z982,(R u70 Z1941 70),(R Z2881 u64 64),Z4061⟩,⟨Z1322,(R u107 Z2214 107),(R (R Z3180 u58 58) u64 64),Z1322⟩⟩,⟨⟨Z463,(R u93 Z1509 93),Z2573,Z3566⟩,⟨Z682,(R u65 Z1684 65),(R Z2699 u100 100),Z3864⟩,⟨(R u70 Z1102 70),(R u71 Z1988 71),Z2911,Z4096⟩,⟨Z1375,Z2276,(R Z3232 u64 64),Z1375⟩⟩,⟨⟨(R u107 Z516 107),Z1534,(R (R Z2620 u19 19) u49 49),Z3620⟩,⟨Z735,(R (R Z1745 u66 66) u100 100),Z2793,Z4017⟩,⟨Z1193,(R (R (R Z2063 u72 72) u100 100) u112 112),(R u57 Z3012 57),Z4136⟩,⟨Z1391,Z2326,Z3294,Z1391⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u23 23),Z1417,(R Z2378 u112 112),Z3341⟩,⟨Z579,Z1578,Z2654,Z3783⟩,⟨Z942,(R (R Z1901 u69 69) u117 117),Z2838,Z4045⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2154,(R u57 Z3111 57),Z4164⟩⟩,⟨⟨Z437,(R u93 (R Z1476 u85 85) 93),(R u121 Z2522 121),Z3433⟩,⟨(R u6 Z651 6),Z1634,Z2677,Z3833⟩,⟨Z990,(R u70 Z1949 70),Z2890,Z4068⟩,⟨(R Z1347 u19 19),(R (R u107 Z2221 107) u123 123),Z3192,(R Z1347 u19 19)⟩⟩,⟨⟨(R Z471 u66 66),(R u93 Z1513 93),Z2580,Z3574⟩,⟨(R u7 Z704 7),(R u36 Z1704 36),Z2753,Z3874⟩,⟨(R u71 Z1144 71),(R u71 Z1997 71),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58),Z4101⟩,⟨Z1379,Z2299,(R Z3236 u64 64),Z1379⟩⟩,⟨⟨Z529,Z1553,Z2630,Z3707⟩,⟨Z777,(R u107 Z1786 107),(R Z2800 u117 117),(R (R Z4024 u48 48) u112 112)⟩,⟨Z1200,(R u121 Z2096 121),(R (R Z3074 u58 58) u64 64),(R (R Z4141 u48 48) u112 112)⟩,⟨Z1395,Z2334,Z3301,Z1395⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1421,Z2396,Z3376⟩,⟨(R u93 Z612 93),Z1589,Z2658,Z3789⟩,⟨(R (R Z950 u67 67) u81 81),(R u6 Z1914 6),Z2849,Z4050⟩,⟨Z1307,(R Z2164 u122 122),(R u121 Z3132 121),Z1307⟩⟩,⟨⟨Z448,(R u93 (R Z1480 u85 85) 93),(R (R Z2562 u49 49) u58 58),Z3509⟩,⟨(R u70 Z667 70),Z1638,Z2684,Z3840⟩,⟨Z1000,Z1958,Z2902,Z4073⟩,⟨Z1356,(R u36 Z2238 36),Z3204,Z1356⟩⟩,⟨⟨Z480,Z1518,(R Z2589 u122 122),Z3598⟩,⟨(R u71 Z720 71),(R (R Z1718 u2 2) u33 33),(R u53 Z2758 53),Z3879⟩,⟨(R u71 Z1156 71),(R u71 Z2003 71),(R u121 Z2942 121),Z4117⟩,⟨Z1383,Z2306,Z3247,Z1383⟩⟩,⟨⟨Z556,(R u93 Z1563 93),(R Z2641 u123 123),Z3713⟩,⟨(R (R Z791 u72 72) u112 112),(R u36 Z1803 36),(R Z2804 u117 117),Z4029⟩,⟨(R Z1212 u72 72),(R u121 (R u107 Z2104 107) 121),Z3095,(R (R Z4146 u48 48) u112 112)⟩,⟨Z1405,Z2339,(R Z3311 u112 112),Z1405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442795 ok2442795)
