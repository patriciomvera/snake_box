import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1720444884831944766) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 16107217008) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 68725987057693)) (node (node (lf 253959) (lf 3522847) (lf 253959) (lf 253959)) (node (lf 129205167038635) (lf 15301640209) (lf 129205167038635) (lf 129205167038635)) (lf 125907840311491) (lf 9445746397716005191888)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (node (lf 132504104607919) (lf 123157785346106) (lf 132504104607919) (lf 132504104607919)) (lf 7315628109) (lf 59930565173291)) (node (node (lf 14832378013) (lf 3359091) (lf 14832378013) (lf 14832378013)) (node (lf 106115288604825) (lf 15033417824) (lf 106115288604825) (lf 106115288604825)) (lf 51133264076869) (lf 69826438291503))) (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 35738222010401) (lf 139103322218709)) (node (node (lf 927837191354318982) (lf 3195179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 102264782405656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 56630687883331) (lf 1876069)) (node (node (lf 84628054252200188107210772) (lf 3490133) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33538930286643) (lf 131954281152576) (lf 33538930286643) (lf 33538930286643)) (lf 6376005711) (lf 130857655943338)) (node (node (lf 86441664369572614550798358) (lf 3375485) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 103366643761306) (lf 16107110512) (lf 103366643761306) (lf 103366643761306)) (lf 52232641372183) (lf 132507192107217))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 835591) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 12913153249393488019486)) (node (node (lf 3422740499) (lf 3522869) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 119311039013061) (lf 129757741613220)) (node (node (lf 1270031589472165906) (lf 3375457) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 103366442524836) (lf 14631469140) (lf 103366442524836) (lf 103366442524836)) (lf 16040845519) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 1089543) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 66526426882073) (lf 811059))) (node (node (node (lf 237573) (lf 3293461) (lf 237573) (lf 237573)) (node (lf 828759099802173576) (lf 12080021521) (lf 828759099802173576) (lf 828759099802173576)) (lf 13624713411) (lf 12986944728738600452128)) (node (node (lf 83417800140907063963435012) (lf 3375425) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 8121098341)) (node (node (lf 2214830107) (lf 3211625) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 16912449622) (lf 66524279119913) (lf 66524279119913)) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 8264866511433774596240) (lf 13422862408) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472885) (lf 123159866671256) (lf 14020088513050138345532)))) (node (node (node (node (lf 548871) (lf 141304224686305) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 16912523388) (lf 55528894275619) (lf 55528894275619)) (lf 12953575611) (lf 12839492374438441746460)) (node (node (lf 647199) (lf 3293473) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 15704342545) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 9445746397715736690848)) (node (node (lf 10256524826167014998022) (lf 3391821) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132504104607913) (lf 131953878499386) (lf 132504104607913) (lf 132504104607913)) (lf 14832738507) (lf 109412288176133265261609002)) (node (node (lf 8117414157133615939732) (lf 3506547) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064487979) (lf 15301804132) (lf 33539064487979) (lf 33539064487979)) (lf 12544182333624451366932) (lf 131957436268718))) (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 13422362631) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779502624) (lf 139103053717709)) (node (node (lf 401425) (lf 3457325) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 10201251864) (lf 15906218155) (lf 15906218155)) (lf 98531217821732469624815622) (lf 59930162520133)) (node (node (lf 88520954929301) (lf 3424599) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834773) (lf 116561655005256) (lf 33538661834773) (lf 33538661834773)) (lf 7449731143) (lf 62129722712141)) (node (node (lf 14966595743) (lf 3473789) (lf 14966595743) (lf 14966595743)) (node (lf 35738222026797) (lf 1032312) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656798742) (lf 141303419347121))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 2751782921) (lf 16107044871) (lf 2751782921) (lf 2751782921)) (lf 9445602264933327044768) (lf 123160269275294)) (node (node (lf 10403094675) (lf 3277113) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 14631108648) (lf 4228243495) (lf 4228243495)) (lf 972891882211819656) (lf 61029808365639)) (node (node (lf 102815008792731) (lf 3514795) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 128657088397396) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192783) (lf 139104396091627)) (node (node (lf 87045020344130017658339344) (lf 1187973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95509714816837451367415836) (lf 66526426865737) (lf 206716306915384))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 58827026571307) (lf 12885426193) (lf 58827026571307) (lf 58827026571307)) (lf 46734412128323) (lf 141302345490653)) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 125356405981236) (lf 35737416605737) (lf 35737416605737)) (lf 981897982156300482) (lf 8120999977)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023577) (lf 1785958) (lf 66524816023577) (lf 66524816023577)) (lf 8855446076609906966672) (lf 9298226494919463764140)) (node (node (lf 1335331) (lf 1089622) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 122610379350171) (lf 141304224522429)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304157569248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 1187847) (lf 55528894341157) (lf 55528894341157)) (lf 12953575583) (lf 139103322218715)) (node (node (lf 1433745) (lf 3195173) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 983057) (lf 3020251173) (lf 3020251173)) (lf 8412670170696942895236) (lf 6778806339)) (node (node (lf 10671562903) (lf 3211601) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827363070096) (lf 109964048269376) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906513101) (lf 109412288176132714901618730)) (node (node (lf 4228128799) (lf 3408249) (lf 4228128799) (lf 4228128799)) (node (lf 94905178124558541550600218) (lf 16107044966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 121510330671253) (lf 7584211053))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 704519) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421857) (lf 1826911)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 10201382936) (lf 12684992677) (lf 12684992677)) (lf 1646665) (lf 6778560549)) (node (node (lf 119309428007061) (lf 3195229) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661720085) (lf 125357748158536) (lf 33538661720085) (lf 33538661720085)) (lf 14027448519) (lf 59930565189677)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 48934106603593) (lf 1085498367919390896))) (node (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825606697) (lf 16912449543) (lf 3825606697) (lf 3825606697)) (lf 5033730115) (lf 53332690051105)) (node (node (lf 29138736029715) (lf 3522875) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 58829174300739) (lf 6913040457)) (node (node (lf 120409073885339) (lf 3309923) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819161239) (lf 14228111444) (lf 12819161239) (lf 12819161239)) (lf 101553310987325458780586000) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 11275378728) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 53332287234073) (lf 8523833451))) (node (node (node (lf 1679505) (lf 3490073) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 14227767313) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 123710025113761)) (node (node (lf 117110136283283) (lf 3195205) (lf 117110136283283) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 12080578612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5167996997) (lf 7583899689)) (node (node (lf 6241624093) (lf 3178861) (lf 6241624093) (lf 6241624093)) (node (lf 12416622761) (lf 16913219708) (lf 12416622761) (lf 12416622761)) (lf 5839151171) (lf 69826572574827)) (node (node (lf 2886000675) (lf 15033475168) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401632412) (lf 122060556427418) (lf 140754468700348)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 10201653272) (lf 125905424130211) (lf 125905424130211)) (lf 1581121) (lf 121510733455517)) (node (node (lf 1695879) (lf 3227943) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 1032209) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3375445) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 123158187999296) (lf 3959840803) (lf 3959840803)) (lf 8707854109071898132676) (lf 130857723322570)) (node (node (lf 6375596059) (lf 3506553) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 131957099724906) (lf 103916399583387) (lf 103916399583387)) (lf 118761551593620) (lf 7584194609))) (node (node (node (lf 1105927) (lf 3178761) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 15033171975) (lf 11342766243) (lf 11342766243)) (lf 141300197728441) (lf 69825498701903)) (node (node (lf 1812111379) (lf 3391797) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 5436416071) (lf 15839568068)) (node (node (lf 7969822186296669536392) (lf 3211615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464594523139899412) (lf 13422755912) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966972619) (lf 62129722662989)) (node (node (lf 1318945) (lf 3506559) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 66526963769431) (lf 1007715))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 10200743953) (lf 92919941079177) (lf 92919941079177)) (lf 6644359235) (lf 53332555800609)) (node (node (lf 29139004497941) (lf 3244351) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 11275321384) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 7584145449)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542185) (lf 835670) (lf 35737953542185) (lf 35737953542185)) (lf 132505178595529) (lf 139104396091621)) (node (node (lf 123705863938201) (lf 12483338298) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 123709622493337) (lf 68726792364093))) (node (node (node (lf 918828892453732484) (lf 3244315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 1785873) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 112713432342723) (lf 123709890896033)) (node (node (lf 117110136348821) (lf 3211591) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 109963645616186) (lf 97318524526761) (lf 97318524526761)) (lf 6241787981) (lf 1925227)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (node (lf 12416524441) (lf 128657893703776) (lf 12416524441) (lf 12416524441)) (lf 48933972369429) (lf 69826438324327)) (node (node (lf 6644129827) (lf 1089638) (lf 6644129827) (lf 6644129827)) (lf 35738356244527) (lf 53332555767885) (lf 69827243532351))))) (node (node (node (node (node (lf 286725) (lf 14093884496544365527102) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 983045) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 68725718556749)) (node (node (lf 385031) (lf 3178785) (lf 385031) (lf 385031)) (node (lf 129204361715875) (lf 15302008932) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 8302034753247350751392)) (node (node (lf 47830433718291) (lf 3195211) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751766697) (lf 125356808634426) (lf 106114751766697) (lf 106114751766697)) (lf 100344827939109294114947140) (lf 61030076801067)) (node (node (lf 12684861589) (lf 3391859) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 15301656676) (lf 1531963) (lf 1531963)) (lf 51133264076821) (lf 132507192090831))) (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 12483354682) (lf 125905692598437) (lf 125905692598437)) (lf 35738221944865) (lf 123709890928797)) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 105563317338136) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 7315693667)) (node (node (lf 84628054252196339615170568) (lf 3539285) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339638579237) (lf 12885884992) (lf 31339638579237) (lf 31339638579237)) (lf 7449747535) (lf 1941613)) (node (node (lf 10805829787) (lf 3391869) (lf 10805829787) (lf 10805829787)) (node (lf 104466155389082) (lf 138554572243056) (lf 104466155389082) (lf 104466155389082)) (lf 12617996333166656897094) (lf 132507192107185))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 1106022) (lf 2751782949) (lf 2751782949)) (lf 9445602264933595545776) (lf 12913288357932668928030)) (node (node (lf 5570224147) (lf 3178809) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 972891882211819716) (lf 7449927779)) (node (node (lf 1270046982634954770) (lf 3408225) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 103366442524820) (lf 123159530176596) (lf 103366442524820) (lf 103366442524820)) (lf 1712209) (lf 110016382146554406048989228)) (node (node (lf 53328528777241) (lf 139269) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 53332287332425) (lf 679987))) (node (node (node (lf 368645) (lf 3162391) (lf 368645) (lf 368645)) (node (lf 828759099802157192) (lf 12080783412) (lf 828759099802157192) (lf 828759099802157192)) (lf 13624729795) (lf 12986944728738332016672)) (node (node (lf 83418980732527781374738436) (lf 3408193) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 12080300084) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 7584129097)) (node (node (lf 1946378261) (lf 3228009) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 1032278) (lf 66524279119897) (lf 66524279119897)) (lf 132506252353737) (lf 139104127590605)) (node (node (lf 8265006124671624773776) (lf 14227767301) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472877) (lf 119311240331416) (lf 1711436585126035516)))) (node (node (node (node (lf 286739) (lf 141304224686273) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 1032197) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 12839492372788570325020)) (node (node (lf 647215) (lf 3326241) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 15704662122) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 9445746396616225063072)) (node (node (lf 10256777031044682629126) (lf 3457357) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7084346957107568115856) (lf 12483231802) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480331) (lf 109411845445267746617638954)) (node (node (lf 1302559) (lf 3539315) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 138553766936676) (lf 34638576115755) (lf 34638576115755)) (lf 12544200348022960848916) (lf 131957436039342))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 13422878792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238511067168) (lf 139103053717661)) (node (node (lf 663569) (lf 3178801) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 14630977560) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 59930162520101)) (node (node (lf 119307280507029) (lf 3473751) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 13422477384) (lf 29140480991253) (lf 29140480991253)) (lf 7449862223) (lf 62129722712109)) (node (node (lf 10671579287) (lf 3506557) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026781) (lf 16912466044) (lf 35738222026781) (lf 35738222026781)) (lf 12617996332616565440534) (lf 132507057660081))) (node (node (node (lf 1122313) (lf 3326221) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 16107233392) (lf 26940786647049) (lf 26940786647049)) (lf 9445602263833815416992) (lf 122610177917086)) (node (node (lf 10403111059) (lf 3359035) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 123156577386536) (lf 7449468967) (lf 7449468967)) (lf 972891882211803272) (lf 13208364209366475784230)) (node (node (lf 120407194837147) (lf 3195235) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 131955623329876) (lf 1564857) (lf 1564857)) (lf 53331750395977) (lf 132507057873101)) (node (node (lf 87046200935750735069642768) (lf 10200743941) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187765) (lf 48933972287513) (lf 8523849851))) (node (node (node (lf 9887797121271134814212) (lf 3293463) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438613270563) (lf 12886089792) (lf 32438613270563) (lf 32438613270563)) (lf 55531042021443) (lf 141302345490649)) (node (node (lf 117108257235091) (lf 3391811) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 12080431156) (lf 62125695672361) (lf 62125695672361)) (lf 1053955576194228418) (lf 6778593321)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (node (lf 66524279021593) (lf 15705260138) (lf 66524279021593) (lf 66524279021593)) (lf 5839167571) (lf 9298240007367613317292)) (node (node (lf 2617548835) (lf 1785861) (lf 2617548835) (lf 2617548835)) (lf 7084401006900703232156) (lf 121510733373595) (lf 139104127525053)))) (node (node (node (node (lf 1204357) (lf 141304157569216) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1105937) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325103) (lf 123709890977949)) (node (node (lf 1695889) (lf 3227941) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 1187960) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 6778806307)) (node (node (lf 10671546515) (lf 3342673) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 116561118134336) (lf 3959857203) (lf 3959857203)) (lf 14832738501) (lf 131407546245323)) (node (node (lf 6375612447) (lf 3424633) (lf 6375612447) (lf 6375612447)) (node (lf 94905178115550791936065562) (lf 983142) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 120960776315076) (lf 7584211025))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 1106006) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 53332690001999)) (node (node (lf 1712273) (lf 3162419) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3277149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608782372) (lf 13422608456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966989007) (lf 68726792478797)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 66526426882133) (lf 9445818464107209818288))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670217) (lf 16912539772) (lf 3288670217) (lf 3288670217)) (lf 6644342851) (lf 53332690018385)) (node (node (lf 46730922074131) (lf 3178813) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 1486230763086635074) (lf 6913040425)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (node (lf 1368215) (lf 1785942) (lf 1368215) (lf 1368215)) (lf 101553901283135817486237712) (lf 130307900350637)) (node (node (lf 123705863954585) (lf 12080021509) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 66526963769369) (lf 8523833403))) (node (node (node (lf 1417373) (lf 3522841) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 14228267092) (lf 58827831861283) (lf 58827831861283)) (lf 97926090784102505085681668) (lf 141302345490593)) (node (node (lf 99516339658901) (lf 3227973) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 138550545711156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241755211) (lf 8120770601)) (node (node (lf 85837127663781805736280084) (lf 3195245) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416622745) (lf 1785982) (lf 12416622745) (lf 12416622745)) (lf 5839151123) (lf 69826572574823)) (node (node (lf 3422871587) (lf 15301640197) (lf 3422871587) (lf 3422871587)) (lf 9298010295745849426076) (lf 120960977551514) (lf 139104060407996)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 11274616839) (lf 99517413499043) (lf 99517413499043)) (lf 35738356260921) (lf 139103053766861)) (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 1187966) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 7181459523)) (node (node (lf 31337759301653) (lf 3391829) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840787) (lf 125357211287616) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 130857723322538)) (node (node (lf 4228112407) (lf 3539321) (lf 4228112407) (lf 4228112407)) (node (lf 104466222637226) (lf 15704457322) (lf 104466222637226) (lf 104466222637226)) (lf 120960574849172) (lf 62129722499121))) (node (node (node (lf 73735) (lf 3211529) (lf 73735) (lf 73735)) (node (lf 11745435815) (lf 15033491552) (lf 11745435815) (lf 11745435815)) (lf 106115557105825) (lf 69825498701855)) (node (node (lf 3422724115) (lf 3424565) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 10201579544) (lf 3288719403) (lf 3288719403)) (lf 99135164195684672269221896) (lf 15839568036)) (node (node (lf 7969822190145161576584) (lf 3277151) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608667668) (lf 138551887888456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 68727060930637)) (node (node (lf 35736342749209) (lf 3539327) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977629) (lf 53332287348761) (lf 1007699))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570650179) (lf 53332555735073)) (node (node (lf 46731190542357) (lf 3277119) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 8121016393)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542169) (lf 15704342614) (lf 35737953542169) (lf 35737953542169)) (lf 132506252353743) (lf 132507057823949)) (node (node (lf 123708011454621) (lf 12885426181) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 119311307448473) (lf 1711436586065690716))) (node (node (node (lf 253969) (lf 3277083) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 1786001) (lf 102816082665643) (lf 102816082665643)) (lf 117111478853827) (lf 141302345474209)) (node (node (lf 6641530511650192507012) (lf 3227975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (lf 7315529805) (lf 61030211084387)) (node (node (lf 14832345243) (lf 3408241) (lf 14832345243) (lf 14832345243)) (node (lf 106115288703145) (lf 131956428636256) (lf 106115288703145) (lf 106115288703145)) (lf 51132995625029) (lf 69826438324303)) (node (node (lf 87650737709102135901454371) (lf 15704342533) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356244511) (lf 68725987057749) (lf 69826438225983))))) (node (node (node (node (node (lf 155655) (lf 1720444884026638398) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 1089656) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 68725718556701)) (node (node (lf 647175) (lf 3211553) (lf 647175) (lf 647175)) (node (lf 129205167055019) (lf 835601) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 9445746397716005191840)) (node (node (lf 47830836387863) (lf 3244363) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 12483084346) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 58830516477995)) (node (node (lf 14832345237) (lf 3424627) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399027) (lf 128658162139236) (lf 34638710399027) (lf 34638710399027)) (lf 12544200349672429731908) (lf 132507192090799))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 12885426183) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238779568176) (lf 139103322218701)) (node (node (lf 139273) (lf 3260715) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 109961363914776) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 6778806341)) (node (node (lf 84628054252200188107210760) (lf 3359063) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339638579221) (lf 138551351017536) (lf 31339638579221) (lf 31339638579221)) (lf 6375989323) (lf 62129722712165)) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (node (lf 1548349) (lf 16107159664) (lf 1548349) (lf 1548349)) (lf 12617996333166656897046) (lf 141303419363537))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 15704342535) (lf 3288670247) (lf 3288670247)) (lf 9445602264933595545760) (lf 123710025195727)) (node (node (lf 5570256915) (lf 3211577) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 116559507521576) (lf 4228243499) (lf 4228243499)) (lf 936859236700815496) (lf 6913024071)) (node (node (lf 1270046982769172498) (lf 3440993) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 101167217803412) (lf 125358553464916) (lf 101167217803412) (lf 101167217803412)) (lf 53331750412365) (lf 110016824881924623227781164)) (node (node (lf 53330676293661) (lf 1187845) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 66526963769429) (lf 1666398938913718322))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 12482723857) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 12986944727638820388896)) (node (node (lf 83418980840616371454885892) (lf 3440961) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 14631206964) (lf 35737416622121) (lf 35737416622121)) (lf 129207314800843) (lf 7584129065)) (node (node (lf 6241361947) (lf 3260777) (lf 6241361947) (lf 6241361947)) (node (lf 35737953443865) (lf 15034171488) (lf 35737953443865) (lf 35737953443865)) (lf 8265082710607389065360) (lf 139104127590573)) (node (node (lf 8265006124671624741008) (lf 14228168788) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472861) (lf 123159866572952) (lf 141304224653533)))) (node (node (node (node (lf 548883) (lf 141304224555201) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 1089662) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 123709890978005)) (node (node (lf 9961593105864873607174) (lf 3359011) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 6913040483)) (node (node (lf 87421443301523) (lf 3490127) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855234388183685070992) (lf 138550948364346) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432133) (lf 109412288176133265261412394)) (node (node (lf 2214846491) (lf 3252619) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550665770) (lf 15301853284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544200349672429617172) (lf 131407344681134))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 14227767303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208974138999439392) (lf 8265136760400524181660)) (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 123155503644696) (lf 12685025453) (lf 12685025453)) (lf 113263121064070) (lf 7315693637)) (node (node (lf 119307817394325) (lf 3490135) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538930286629) (lf 14631370824) (lf 33538930286629) (lf 33538930286629)) (lf 100949364644900102929465414) (lf 68726792478821)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 1777753) (lf 1153054011731837136))) (node (node (node (lf 40134926082057) (lf 3162383) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670245) (lf 983047) (lf 3288670245) (lf 3288670245)) (lf 1597507) (lf 1843297)) (node (node (lf 84672462880915) (lf 3391803) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 7584145509)) (node (node (lf 102814874558611) (lf 3228003) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515687) (lf 14228062292) (lf 1515687) (lf 1515687)) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 87046201075363972919820304) (lf 10201636888) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187757) (lf 66526426865689) (lf 8389615723))) (node (node (node (lf 1286289) (lf 3408153) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 13422362641) (lf 58827831877675) (lf 58827831877675)) (lf 46734412161093) (lf 123710025179297)) (node (node (lf 99516339626131) (lf 3424579) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446957) (lf 128654940913716) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 8121098313)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (node (lf 11511308769138242289688) (lf 16107913328) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 5704933443) (lf 1957999)) (node (node (lf 2885984291) (lf 1785989) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697964) (lf 122060556427466) (lf 140754468831452)))) (node (node (node (node (lf 1335429) (lf 141304157438144) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 1187975) (lf 95119098552483) (lf 95119098552483)) (lf 12819325087) (lf 121510733455565)) (node (node (lf 1302663) (lf 3309861) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 16912449553) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 7181492323)) (node (node (lf 711652314142883974) (lf 3162451) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 12885606464) (lf 3557187619) (lf 3557187619)) (lf 15906480325) (lf 130307900137643)) (node (node (lf 2080595991) (lf 3449251) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124557991190806554) (lf 16912449638) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 990910679573102740) (lf 62129856716849))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 10846892702916925472774) (lf 1785863) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115691323553) (lf 69825498701911)) (node (node (lf 1204243) (lf 3277107) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 4899528773) (lf 13134568224772871192612)) (node (node (lf 7969714099905612644488) (lf 3342685) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608782356) (lf 128656283091016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040730831) (lf 68726792478765)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 48934106603545) (lf 1153054011731607728))) (node (node (node (lf 6198790635083801870468) (lf 3293455) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89462576903014139050622984) (lf 1032199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033746499) (lf 53332690018337)) (node (node (lf 29139004465171) (lf 3277117) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 11275272232) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 8121098343)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954029718) (lf 15033172054) (lf 104465954029718) (lf 104465954029718)) (lf 114912858317001) (lf 139104127639757)) (node (node (lf 123708011454623) (lf 12080685108) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 66526426767385) (lf 8255266875))) (node (node (node (lf 1679517) (lf 3162395) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 704529) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 141302345474265)) (node (node (lf 117108525703317) (lf 3342661) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191824) (lf 12080627764) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7315497035) (lf 13282196226605658701896)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (node (lf 12953526441) (lf 125359358771296) (lf 12953526441) (lf 12953526441)) (lf 12470386349580669698066) (lf 69826572574799)) (node (node (lf 6644097059) (lf 15301910628) (lf 6644097059) (lf 6644097059)) (lf 9298023808193998979228) (lf 122060489179290) (lf 1153060608667254972)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260897) (lf 139103053766813)) (node (node (lf 1695903) (lf 3457321) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 92369177608216) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 7181459491)) (node (node (lf 48930482233365) (lf 3424597) (lf 48930482233365) (lf 48930482233365)) (node (lf 11289668610479358230546) (lf 12885737536) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 5436465227) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (node (lf 104466222637210) (lf 138554169589866) (lf 104466222637210) (lf 104466222637210)) (lf 990910679573102740) (lf 13577312605488510795824))) (node (node (node (lf 188423) (lf 3227913) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 15301640199) (lf 11745419427) (lf 11745419427)) (lf 141300197728433) (lf 69825364418639)) (node (node (lf 5570207763) (lf 3473717) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 119310502125765) (lf 15369535652)) (node (node (lf 7969822190145161560200) (lf 3318163) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 13422805064) (lf 103916265447573) (lf 103916265447573)) (lf 14966972615) (lf 68727060930605)) (node (node (lf 53328528793625) (lf 57349) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311925) (lf 66526426882121) (lf 1007667))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 828759099802173604) (lf 11274616849) (lf 828759099802173604) (lf 828759099802173604)) (lf 97322144410151951708749891) (lf 12986944728738600517712)) (node (node (lf 46732801155093) (lf 3309887) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 105565196386356) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 8121016361)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023605) (lf 16107044950) (lf 66524816023605) (lf 66524816023605)) (lf 123709085556937) (lf 132507057823917)) (node (node (lf 123708011454617) (lf 12885991488) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 123709622395033) (lf 1711436586065690684))) (node (node (node (lf 385041) (lf 3440925) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 15033171985) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 141302345441489)) (node (node (lf 7822122132367603810436) (lf 3342663) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 12482953274) (lf 106114751783081) (lf 106114751783081)) (lf 6241755205) (lf 61030211084331)) (node (node (lf 10805813397) (lf 3457393) (lf 10805813397) (lf 10805813397)) (node (lf 106115288703129) (lf 15033368672) (lf 106115288703129) (lf 106115288703129)) (lf 51132995624981) (lf 69826438324271)) (node (node (lf 11208532131) (lf 15704563818) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 53332555767837) (lf 1720444884832075870))))) (node (node (node (node (node (lf 286727) (lf 14093884496544365527102) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 16912449541) (lf 29139809902627) (lf 29139809902627)) (lf 11732417495893935505438) (lf 12839366271999003951132)) (node (node (lf 385055) (lf 3277089) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 1187942) (lf 129205167022243) (lf 129205167022243)) (lf 125907840344261) (lf 9445746397716005126304)) (node (node (lf 47830836371475) (lf 3342667) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607917) (lf 128655343566906) (lf 132504104607917) (lf 132504104607917)) (lf 13758980293) (lf 109412288176133265261609034)) (node (node (lf 14832607389) (lf 3473779) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399019) (lf 131956697071716) (lf 34638710399019) (lf 34638710399019)) (lf 12544200349672429731860) (lf 131957436268750))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 12886007872) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779568160) (lf 139103322218653)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 116558433779736) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 6778806309)) (node (node (lf 84628054252200188107194376) (lf 3408215) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538661834789) (lf 12885934144) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 68727060930667)) (node (node (lf 12819112095) (lf 3441021) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026805) (lf 16912449656) (lf 35738222026805) (lf 35738222026805)) (lf 12617969311018801217558) (lf 141303419347153))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 3825541159) (lf 15704580202) (lf 3825541159) (lf 3825541159)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3227961) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 11274993704) (lf 7449468971) (lf 7449468971)) (lf 972888033719779464) (lf 7449927751)) (node (node (lf 87421711769747) (lf 3490145) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366241058964) (lf 14227914836) (lf 103366241058964) (lf 103366241058964)) (lf 53331750412361) (lf 132507057873125)) (node (node (lf 53330676293657) (lf 1089553) (lf 53330676293657) (lf 53330676293657)) (lf 95507501207548606221221916) (lf 53332287332377) (lf 8120901689))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 32438747504683) (lf 12483436602) (lf 32438747504683) (lf 32438747504683)) (lf 1613893) (lf 123710025212121)) (node (node (lf 86321931657363) (lf 3522881) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446959) (lf 123157382692916) (lf 62126769446959) (lf 62126769446959)) (lf 129207314768067) (lf 8121000009)) (node (node (lf 2214830101) (lf 3309929) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023593) (lf 15302606948) (lf 66524816023593) (lf 66524816023593)) (lf 8855378520966094717072) (lf 9298240007368015970476)) (node (node (lf 8265006124671490523280) (lf 704517) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100905971885) (lf 122610379350219) (lf 141304224653501)))) (node (node (node (node (lf 548899) (lf 141303419248833) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 139271) (lf 55528894308389) (lf 55528894308389)) (lf 12953575599) (lf 123709890977997)) (node (node (lf 1302673) (lf 3178789) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 16107315312) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 7181475939)) (node (node (lf 10268893331) (lf 3178833) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320592) (lf 12483280954) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832771277) (lf 109412288167125515646877738)) (node (node (lf 2214846487) (lf 3375481) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665754) (lf 15704342630) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 119311307415701) (lf 1974385))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 9298167940976408625308)) (node (node (lf 1319057) (lf 3260721) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 113263053914246) (lf 7315693605)) (node (node (lf 119307280490633) (lf 3178845) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538930286613) (lf 123158724870216) (lf 33538930286613) (lf 33538930286613)) (lf 14027448523) (lf 59930565189709)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 53332287348821) (lf 1153054011731837104))) (node (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825541157) (lf 1106040) (lf 3825541157) (lf 3825541157)) (lf 4765294659) (lf 53332690051161)) (node (node (lf 1220629) (lf 3440955) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 11275124776) (lf 11879702699) (lf 11879702699)) (lf 43435877294147) (lf 8121016421)) (node (node (lf 120407060603027) (lf 3260771) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515671) (lf 138552693194836) (lf 1515671) (lf 1515671)) (lf 62128917192777) (lf 139104127639781)) (node (node (lf 88521357631641) (lf 11274616837) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187741) (lf 66526963769417) (lf 8389615675))) (node (node (node (lf 1417361) (lf 3424537) (lf 1417361) (lf 1417361)) (node (lf 32438747488291) (lf 13422960712) (lf 32438747488291) (lf 32438747488291)) (lf 55531042054213) (lf 141302345490641)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446953) (lf 131953475846196) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 8121098281)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (node (lf 12953526453) (lf 1785976) (lf 12953526453) (lf 12953526453)) (lf 5704933395) (lf 62129856929895)) (node (node (lf 6644080675) (lf 15033171973) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 140754468831420)))) (node (node (node (node (lf 1597573) (lf 141303352131776) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 10200743943) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 139103053766869)) (node (node (lf 1433735) (lf 3162407) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 16912621692) (lf 4094042157) (lf 4094042157)) (lf 43435608825923) (lf 6913024067)) (node (node (lf 1253401) (lf 3227987) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 14631305280) (lf 3557187603) (lf 3557187603)) (lf 15906611405) (lf 131407411765419)) (node (node (lf 4228112411) (lf 3473785) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559979) (lf 1032294) (lf 105016045559979) (lf 105016045559979)) (lf 120960776315028) (lf 7584194641))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 1785991) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744817) (lf 53332690001951)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 10201530392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 48933703852103) (lf 130307497435301)) (node (node (lf 7969822190145161576596) (lf 3162463) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363446580124630417428) (lf 131954818023496) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 13893198023) (lf 68727060930661)) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 53332287348809) (lf 1153054011597390000))) (node (node (node (lf 7379382255801213173892) (lf 3326223) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 1106046) (lf 97318121824421) (lf 97318121824421)) (lf 5570617411) (lf 53332555800657)) (node (node (lf 46732801122323) (lf 3162431) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 7584145481)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 15301640278) (lf 1515577) (lf 1515577)) (lf 123709085573321) (lf 139104127639725)) (node (node (lf 106113677893785) (lf 12482723845) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021045) (lf 123709622493385) (lf 2072701))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 1187926) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115941660810297348) (lf 123709890961569)) (node (node (lf 117110136316053) (lf 3162439) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645356941328) (lf 105565599039546) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 5436448837) (lf 13282196226605524254760)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (node (lf 12953526425) (lf 15033221216) (lf 12953526425) (lf 12953526425)) (lf 1744981) (lf 69826572574767)) (node (node (lf 3422904355) (lf 835589) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 1810525) (lf 69827243663455)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 12080021511) (lf 125906229436579) (lf 125906229436579)) (lf 35738356228129) (lf 123709890928845)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 98966247473176) (lf 7315365933) (lf 7315365933)) (lf 47834057990211) (lf 106993846205060452603936802)) (node (node (lf 84628054144109948558278664) (lf 3473749) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1482805) (lf 128655746220096) (lf 1482805) (lf 1482805)) (lf 5436465223) (lf 129758144315562)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 15704506474) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232641470535) (lf 141303419363565))) (node (node (node (lf 319495) (lf 3326217) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 15301927012) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197728417) (lf 69825364418591)) (node (node (lf 1812127763) (lf 3506485) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 119310502125705) (lf 129757741613220)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 14227783764) (lf 103915996881045) (lf 103915996881045)) (lf 16040714439) (lf 68726792429645)) (node (node (lf 53330676293663) (lf 1105925) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 48934106505241) (lf 811091))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 828755251310133384) (lf 11275477032) (lf 828755251310133384) (lf 828755251310133384)) (lf 13356277955) (lf 12986944728738600517664)) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 6912811049)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 983126) (lf 31339638497305) (lf 31339638497305)) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 7084274890716363292816) (lf 13422362629) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 123159866671304) (lf 1711436586065559612))) (node (node (node (lf 647185) (lf 3522845) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 15033573472) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 141302345441441)) (node (node (lf 7822230220957683957892) (lf 3424585) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 14631256122) (lf 132503030849705) (lf 132503030849705)) (lf 7315497029) (lf 59930565173323)) (node (node (lf 12684894365) (lf 3482023) (lf 12684894365) (lf 12684894365)) (node (lf 101716973658265) (lf 138553498501216) (lf 101716973658265) (lf 101716973658265)) (lf 46734814781461) (lf 69826438291535)) (node (node (lf 11476967587) (lf 16107044869) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 68725987057741) (lf 1720444884832075838))))))
set_option maxRecDepth 524288 in
private def p2458822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168a438c9b1124920ce0dc813a80c3280c63a89e7140632f40308a0b0f7a1ee4016802b0fa61f2c3e889d7140e27ac4fd8c61005e00b41eb87c9132220b448d89531906278c30b87f30e461d3c35a89f280c3280c4ef89d3197a279c0828c2113ee282c03089c3005a00ac01487c9131e26444cc8837105a20cc4ac89af117221c419b8c47024e1f044de81cd1106206c42688d718ce101c16482cd0d9616843fe49bd938626f431a8cbf0ffa333c3c088db811a101c429897911b5277e65e89df13cd30864fb8a0b140600b4015802913be274c3e4898f1322266441b882d106626bc45c895310e20cdc19d8c47024e1f041d2841d077a275c0e387ff140e27bc3b98c21101227fa4efca0313ee277c3e44ce587d20f9c6724ced8ac6310a675c6170fe533a61128ce78e8e1aea656c521195933963af8078926f267449b4ce385fa110263bc02f005631da670c3cb0681215e1bd8309088120ae046882b10ad209642988251276190266fc3b3071d30864e2802f005a009c61087ef0fe205ec391851700f21ad43b289f2996b32d42c64cdd923626944a14cdb8f86162265eccbd13cd33661eb87f299af05641d14cd58eb601e2669c7fd0eda1ed2668c7470f61333e3bf87fc999b330c3ef4ccb99620cea63ac36b06c60da44e789d313b627dc1ab8c7493bf2644416891b13bd31d64e2802718ea0f7c36786d513e627fc1128c2c99931d64663c4890d7133163af87b6994f1d6c3db4ca18ebe329a4efcc8313c61b6c65089de99872f5c45d4cc197ae247265fc635100132f62e08a0298eb1b3c63a4cbb8ffa32e66288940996f00b40158029024e0cec655886c85b70b6c0504cb5923a1994659c82f1289248649087df106626aa658ccab11c532be31c8663195b148c3fe4cab934a22e2654c9a512a5329e3b08078994b2664651c94910e1328636786dd13e62f244e74c9f874a0e7264ec7790d95326e30f8c99890a164a64bc82f132532564558875933a21d2649c993132a2392648c8010a561ffa43bc99f10ed322664488b6991f314c4004c8d8b4614a43fe4c8b8eea1ff2644c837135e2002643c309089132161eb839c990700bc0158c7e984327140138c209903089435d4c7f8ad6162244ec3ad0fbd20c6418889c98fb0f441ce4c7b88fe164a63cc76500f131de2fd858c98eb313c4f94c738c521fb2638c99118df26944d14c67938626f43e4898f106e26bc40087ff0a56319a636cc5f066531ae27385f498d318342f84c678f020232460c83511813196184826098c720dc4d787fe98c3274c19b8c5f917220b462ec9910f91316e1f1807892af20cc490491f8b12255c4bf891e98b30cdc62bc921129222fa62ac9a51235314e4c78c51936226ba627c225068130863f883a10fde189c28b8c20989b26bc41b8c4b931e1f2244cc98d113131261c688cb906e232a623c313188b00b40158336988712242654c41811a207c4274c3f8e9e1fba40fc81f10ee050261ec929132a26d261dc85111f7263447d4c3986de30e260bcc17117130e61f0844a986f0f843f748a592f2229261ac31307660cca619c48b0b1e0d1c1ef8c3187ba01e25fbc50917ed30be22884f109a611d4480899d11dd30b635e86bb0a2a1d7403c4c2b850e1c82614c68f0e5a1c1a613c68f0e5a2f7c3838c25934225a64d8896898471a3c3884c21855201e260fcb770daa2dea60ec53b0bd9306e2f68bf78a161fb25f3cbf717ce2de260cc6cd16f5305e4d2899092bf25fc4af4bdb97b6004260ac0cf0b0d2fde5fb8b80980316145fcc4670d712fde6098b7f18022fdc1428287050229fc51d89f117f22d9427384e509be0094050807902b218746084c138f962e02608c39d036a17c2607c1590be130364188956981716c42c24c098b4a161c601cc03124930065fb8285050229fc51d89f118022e043e58b7f16ca055c0a880a117c601e438c861b0a8217b2603c5170e3130065fb828116ca29fc4f885f317021f2c5bf8c010c3a01e2602c81f01ae20740084c03906e24625f5c01104222faa600c61b0be52ffe30d807897ef2fdc5c04bfd87b62f8a5fbcbf714fe27c43e58b7f17fa0e845fcc7cb16fe0f6c5fc4bfd8e3e2f8c1ed83a097ef29fc4f88bf702f22e043e58bf916fe2f8c38f4bfb8e361c8415a850b00f12fde5fb89f1147629fc1cd81ad17f61c6c390850b17fa00945b2815109ca01e405082b305b6080a5fec4e716c92fee0d68a7f147627c416f80a10a762e0438f87cb16fe2d940a88be297f329fc4f887cb16fe2d941ec84df00f12fde0ac8b6497eb213c5f9c06b103e210a5f8c81900212fbe273871e97db00445f5c06b103226744204be597ca21325f4c2a907352f9e3e88b8097cb26744874be38eae1d5403c4be187960e725efc3bd0fb92f7625584e108c92f6e046881d133e213a5ecc84f01192f5e41789a697ab0de409d4bd389122cba5e8c0f70b312f3e5d787c8979b2c745e5c6d516412f262448bc7844a1af25e2caeb17871b545774bc1968e1b545a54bbf8b5a2ebc2c98489177b2ef45aa85cf16552ef62dc85bd165d2ed65da8bbb97122ee65c986cd17412ed65da8b83176f1b545c34bb58d9e1b845c84bb396ae16e45ba4baf975e2ec459f85b916852ec62e285b316a92ebe5a68b5f0b5e2df25d6c033019205dc0ad808f00f1) (q (ReplayFast.packedGroup 6 0x2d1c59f8b4d16a2012c5e086cf0db637c41848b45165237d47008df315c237bc5538d2d132626544a28dfb037229cc4f28b430cc6150c702839d079e10fc6fc4e05834605d40f04def8612014c0eb826319aa088c6f74e038372198a700cb4d167e16b45d785c1154e014c67f404b86ea2d3459f8b4702020d4c5e086cf0db637c41848b45165206e41308df500a6012c5708aa70b820d8c6968ca5024937fe13283a29bfb203c2b187b49be729cc4f286351be62d0c6fdc1db101e158c6fcccd50f6d37de255847d098d37d61ba83cb189d37ce53989e50c6218d45a18b41101e11141e783cd00f2158430786869be32d1c53989e517821b3c36e86db168a2b14594830908820f3c1e68cd51bdf01e46f6c4870d7137ae1d1839b02f22fea66ac75d19a923de4ce88f69bd3185c3f88de78be217b415a817917ee01e26f2c7c91ade16a26f1c9a7128a18043ef81690cbd378631f88009bbf2b2c5bd8b8116020bbc1fe84249bbb1ef46364ddb8c5618a403c4dd98c4a189c03c4dd78c66198c28f85a29bab01d403b83ea9ba706d420b4dd18b5e359a6e7c3450682060c07e4dcd806e1af24c1c9830f89372e10c86ba85b7011c16d4dc9946e02826e3c2ad07d5371652780a09b871a343478b8e909b26744264dc188c213aa6dfc033030632826bbc7c51aee168a672c9f519ca2ba26dec033006e166a6ddc08d0212214c4bc88689b730c4c1994db78232357a6dac7cd0e5a1f6a6d9c7cb1aa936c63e587da923b265448e4955932a25526d7c92d129226e43fe486f932a21ba47fc99511fd36b653f860d14e536ae3738a829b531c8c3db4cd199a22a0a6d3cd9114dd36963e887fe9b470e042204da1816602b450a80930992132c23d84ae9b3f314c3fe4d998db636626cec76d0ffd36666cc8a6e9b3708945314d99816602b4621497d92fe25f265eccbd0b09365e1fe87fe90a32144046482d86d20d8c535882d14c5365665c865e9b2725143324d918db62a1a4a3c949128d363e3e687270fb536363e48a929b17081435e4c25984a1c226c4c4830d71361e39186ba9b0b1f3c1d987de913b1f3c44e4d838db629ba6c0c60d14f5199e3338093011e1924306864a9aff02cc05686e9099612245414d7d81ee04f26bdcc210fbd35e661087fc9aeb1bbc52f4d718cbe1f7c6378942883b107432f4d6b8ba635d26b2c22504c530ee3e88d6498731b545434c09987602324d7c5c71ae1257606e83368b87170c2a7865c924b26544ae48378b9a0da43e4482d816202bc61c466794e618c42fb8093011e29dc54d86490c96199c30885e91812249454b8a9314d61f2c2d98d6b0f92263c4c88837105a26bc4d188010fbe0fdc1fe83a5073a299a6bbc927134a260a48dc91b105a250c32f4c038ad6127423785a3180616126b5c0af015a0d5c1b4813b14b524966bb8a7314ee2a4c60486310bee249452d8d6b14ee16cc05880ad0f920d5c1b1836b14c6297c1318a87044a1b3c5414d6b8b6602c40578991105a246c4d18d5f01ba298c1b78449089610241d283e114ce2a5c3e787de924b16cc2b580b3015e02b409d81350702033c52f8d5f123220dc49285a3092a1bcc6b54d778126023c33486489aeb0da40e387c90cbe32ce65989929ae70e943ef48b99172357a6b8c1c70cbd30260808a7314ee15ac31885f7015e02b46b88a63152616cc2d28c09124a033c06e883714b6263c6a7813c9ae335c4549810114ee15ac2d985a5124a20dc48c858508ce35cc6ba8a6f08de2a0c1a282250de6297a6bac0b3015a132a6b9c0b3015a0dc452f86f3099629ba6b8c10114ee033c54985b3181315ac6044d6f90e2263a6b6c6b9150535ae2648a6e9ad31db43d84d678ad616126b2c7710ff9358e30b85ec9ac30e943f94d5f8ad6161a6aec1bd0cc5356e30887f09ab3317c19d4d579376239e2138835906a239a6aac6350ff9247e48f86b49aa702c4056826297af2f5c4aa4d5186de112a6a7c3570f9135362b8881a9a9720243fa4d498ada15bc5f64d478f9a1cb43ee481d933e20726a2c1c517eb2fd40464d438e221c2427a84d29a83036419a4c7f81ba31fa69fc61114f534f61ae8313074e0cca420c84100d534ee35885889a731b9c5374d37816202bc1ab8d3588121102699c3bd06ba348c3ef4d318ad634be06e85869a5b0d8c3e44bf188ce131240dc81b17e134ae24e85a29a530d5c1d2844b14d5349669289989a4f26ac692c9570b0d348e4d3882f905e264c3e44d21877a1f7a68fc0dd0669200e1fe88029203267448043ef88c2141c24943ed87de01cc1f64c739016347462d875f18e534763f887ef0c56328268dc68d1725329e2b08ca698b70f9462d4d198a22143435c4d159a2a345e31287630fd9345663c87ed0fde189c62d4d1397ee13a23b4c51700f2189c3b44d118a261232687c5130925342668287630eca3422686c035006e278437586bd13e9342e68287610ebe34265ff80791a0f0f943f84d058fda1fbc1f18bfe9a070d7c680c04d024d2ffe30e8bfe99ff0e040ee813a99fb17743444cfb87c20d0a67cc35d0f9133de2d98c8299eb1224679c7230d7133c6244859c99df27ec39689f2997b31544c84c75856201e2633c837124a168a630c7db184331444d049df8ee6318a4dec635197e256661e85a292a7265449448b99806) (ReplayFast.packedGroup 6 0x28863938737170928765028a9300f1286624184e70b361c6415485f30ea22eb24eccad516162bc44ec8b8893f327e45aa85c1155928562cc81850b25179e33386150bcd284e151871a93f316e42e98aa88b772df45af85bb156d27865738ae30b722bc24ecc3b30f9e1cdc4df8cc30fb9272638c82a90ed526760ff899c937f083c61a45e78bce1864154807893630d141a182b1045526961898359041e0cca4cfc4e708c90aa638c82a90e4126761528228932b203468a498d8b62300a012ca01004926264f48988930f27944c3498593ba26124c1ca09130526064f8898092ff28144bf4979941a25e24b9c9fd12e525964f0896492c727544b14951939a25424a7c9f9129d25364fa894c929727444a5494993b2252249ec9ed127924c62048c7c925b272449848df938e24b2021c031008500e64e08038804f009c46f498b806a3802050c2cf1c0d0166018805880ab00c402a40578062015a027c0a5009d01460528050809f00ec02740518076014200ec01d0141006e00d80a0803300640504025949600924c4ca330049261e5178024930b289c012498394a600924c0ca3b004925fe527802492f3295c0124973948e00924b2ca2b0049258e510802492a32864012494f948600924a6ca3f0049252e50e80249293288c012493d946e0092498ca15004924b65098024812f025c0124095812a0092024c0490049011e02380248087010c01240398072009246fc9bf0049026604c8024808b0114012406b91be01aa008c8df0021222e46f888a907f237c41f408d927a0232413c93d104d222649e888890d724f44354861927a2182454c9791151211e4bc8846905325e4414482392f2208a48bc97912c922be4bc88ae911b2634446487f931a21fa410c98d104124564c68962918f26344634893931a224a433c98d10cd21764c6885c907b263441e469f933e1a7a486c99f12e5242e4cf89309207267c48148a1933e2282448c99f1121216e4cf885a8aeb26742ba4853933a214a46bc99d11ad227e4ce889e912f267444b4863933a218a475c99511d521564ca885491d326944c1487d934a21f222ec9a508b923364d288cc916b26c445a41fb936207ea0d0c8e9034105ce474817291a323a4468487391d221ca296c9490a5924264a4892c8a0725fc28142a192fe0a823e2c98b0f8923b64c487c491d726143e248b593021f12459c9870f891a7e4a5869e9153253c34f488d929a1a7a440c9510d3d15d648a857490ff245c2ba452d921a14b2281c90b0a0521f6484850288bb23ac22e485591da117218ec8b50639214e459831c854322a415041fb911a07ea0d0c881034105ce43f8172909721f40b9408d90aa0232423c853011901ae425806a908b21140354829908e01aa008c8290021209e41380109047208c008482190420042731c4890d7930ce01b8c329cc32f3c5be4d0b9016342a613c7cd184d2066016881899cb1d6467248038fa6200a64ec6951939397e2dc8cf885eb02a417a42f381520bca17bc0a905ed072605381c8839b029c0e641cb814e072a071c02b01c5039601580e485e302a41784213805a084a085c03d0215042601e8108846b00fc11a44a580821292254c0410951129e02084a688eb00bc23a4c2f805e30ba239c02f08e511de01784768aa302ac2a8404f8052013a2a9c0ab0aa50146014805081c300ac0704e5d8f962f7a72dc7cb0ffd30a63e68c289c030a947004e078162396a688c0371a21343e01b8d0e895f012425744ad809212b2248c0370921016602180588acb02cc2b24569816615a22b3c0b30acd03ee01980fa81fb00cc07e40ff806603fa186c0b106190c2e058830a862302c418841df815e077a0f2c0af03c90156021805483cf02bc0f340578086015a0f0c0af03c104560228114891b00dc246430f81620c3a0f1c0af03c508fe023823e892700dc249448f806e123a116c035045908ae01a822a845300d41144e05815e38126e0c0331c0d223e2838dc087df00dc1f748198d1a1a5c34c8011042620644ce888e9cb70a8c1874e59838e0d6c2134e57830e18bc03b83f49cab014c09d4e5389ca17b2025c40900953946343868103ba178a727c5410a661ed2726c7af0a6a1eda725cbc1169939263678b469c8f014c264496f92fe25ba4d1c9a30f913916029813c9c87088c1314e4196862d3459f8baf1c7f31346d94e3d8e2a17ca71dc3331177265445d4e2584461aea4b5c9a512d5213e0ba844490871f2c713877b011a213c4cf88431c4a1cd4399806a9c7311f42324e37890e1b0271ac7510e32141c35c49a393462642719c1af073938c62b086869c5f03440904e2d8e961d3403c4e2b97c61fba714c28107352136426808c9c4f18041e287de9c4b1f743ed83c5078617fc0354e238c762002710c0d9078a0cd270fc16f06692096412808c9c3b14dc38c484980d624f44244e1b8f9a386639387dc9c2f1ebc28887b49c2b31bc4934d8f987630846c74e1383b6111a708c7cb0fb9207640e801091e726344794e0f850a0e6a706c0cf0669382e48888f1933e23c2704c3d10fdd24a64ca89290b49381e064817701fd38060ff822c9bf7014c0994df98bee1fca6fac0530995268e4d289a30fb937ce3bc87fc97cb154c5f2808c9be3174c0924def88fa1ae24c9c22f04c1012e53989e506ea))) (q (ReplayFast.packedGroup 6 0xcd274fc27f0e35133e4dd8835136623344da88bb074e0ff450d89cf14ba36e443e8739099d39ee4e88a5f1a162b4c3b88e9e915f15ac2d2487d874e06fc2134739875e274452f831304220a44566838d1a120ff456044cf936a22ec78e89bb106a26cc466831307fa0e9c73d8425071e0e346dc8335011602e40f6814110f221ec4498821115e20a4109846b05e617e426787390a9a21f278fc56b11d53a7e74f8ad09e3b0c4c1d88f1b81be0cd273dc9bb106a26cc46689b511760c4c1fe83a7071e0e3419a84250172050415d8e7a991327a464487d30faa2b645d58b51173e185c3f68ba90e9e1ba45c64c8993d232247894f198352111a78bc01d0032011a78ac33502c60e3a781c4f50d363c0a27ac70909ea1c42789cad71d2a2e9a788c877114209dc1c98f0f81720502784c7530d7d3a5636e8b949bd326444cd8cab119a20d474a4c89870632245068a9b15b22d445d486170fe21fb46f382b50dd22e34684874f1e120faa644cde9158a3224761c635167d3aae3748b449d2b0c4c1fe83a71d8537a630b8dbd1d5637a41b0835915262c8c6848d0b144e2e826f4ceab0c2e1fc43f682b51b7a0e0c7878e6b0c6237a42f885ed00e2024c5498bad0dd2166c541874f111d39ae75586170fda36f41c1880107fa39ac74a86e91e2234243a78759151630ec5474f118c2e36f45418ea11a162e1461d8b869d2b185c6de8a931d2a342c61d8ba09cd7185c3f887ed056a36f453583eb1bce05e40c185f30b3614e4447874f0e9239ac58d4f0f8c2e1fc41d28dbd062626d476088bb1e1a2c8c6dc8a931a12083c5c44eab8c2e1fc41d287ed1b7a0c4c1c18a5f15aa379c75589b51e1a39cc51dc3e518b62fdc28a85f31476166a755c6171b7a297c6f3863110020ff45608ea11a163aac5684f0d9176325c19a87c9019e16b42cb4ec1937620d44d988cd136a22ec18983fd074e3b02785c2c718813b0e19a838f084a396421380b902c20b94071885d10a1379e3f88de70fd932264f28a73062632245a28d0916260ff41d383591d862002644c9e514e632245898d0b0dca2d2a74fce910c36187474f4f0982f2060c2f9859b1e0f14e44474f059e020e3a51dc0c91475349669287c89e071a7440e8bd908061df43ff4f0191a226ea77fcb770ee62dea77ec4670b113bee1078e869df317f42fc8bf29def0d84769c3131da53bd6103820b1a9131661af80dd18b234ba779c1ff0d7d3bc623386bc9ddf15b42b7881a9a5f171c6974eed950a29045fa4eeb8de62cc2772c6bb1dca2c62774c6f316593b9e0e486649dcb081469e4ee38dba2dda770c54b0cb93b7e10286ba9dbb34f476dc24d08493b661b087c89daf1d643d64ec595aa3b145d04ed585de1092769c3af1cf3082c1994d138e9e344c6ed87ec9a271d943f782b1054e1afc38d871f090614ec68949e99cf227a47698b7091ef16bc2b589b5137224744a988f711d53b4e5b98b5315ca3a4c7378ecf06262d045b5856b1d7a2da2633cc67131d3b464a3865c9d9f1d3c3f687ef0d72144c0c3862c9d9b208c4344ecb997e3964764c83513753b1e3ac86ba9d8b0bbc1ac84249d8726d44d989bb1176233441a8ec1866a0e3c72c842702c202e40c68ebf8282038c42e88789d7b1a543bc88e91d7726cc3fe4eb98eda1eb24f4ce7916e22b944f48b729d6f122459e4eb58d761d64758c6ef174927a67378e931d622d7c563836113d226d464b87c9177a1bbc2448eaf16b927a653b89e910021ff41fe8b151d422d6c3bc8b589d6339bc7584eb389061192758cac91d262d944f68a7b16de16e41b087c9131e314440087fd07fa2c5c7508b6b0ef22da2757c7590d713ab6202840317e9399e1b08e669d2b28145498ea11735083610683a905d209b474a4eab98762b4a754c3af10893a9e40e886502113a9642e88449813010420187fd0a5230242534ea38156029c3314ea19d2218ac3148e9f97c6316c3f74e9d8dd22dba6e4ca7b1b9123de4a385a311ee197274dc475002223d247bc4590a3e161c2c280d7096613dc47b4e99862623a274bc82110f13a5639882a09d271f4c5b94e918fda1fc41f28be291ef11d447788f710361a642534e8f880636ea746c8e913653a2634986910d1a01042c28d5f08de035c7444e8b839220a44434e89894e004447e4e878626315465588e9066e36e4348869301be035c1d7881b10823a162fc8e8388e21612740c6e9159139fe44281c89cf339e45b74e7d91060722644c3fd1912269273dc87717b139e65648e778dd22d9a73ac65f195e17e45fa4e739ce60d9c1ae8abc9ce72b041b08adc934b0e9c4d24e718fa62bfa737cb7316ca18d45a94e6d8a6614f42644e6b95821b945904e69850e37aa733c7c917661ba45658e658b722b1a703ca0316fa29345488ba1156e197c32e81c3037a15262a6854917e9130626087b09c0303e41ef83429b9b2b2c2e78ac29a2b2e343748ad898fb122c35f4c0385b20b741014a57850e38b438d4a539c5a1c62527c53d0a721192525c53d095d291e3e68b6a94872e7c3968b8c947f1dbc3834a3b835e056a510ca2117321cb45c34a37806a3732519c5410f1628be04d864894571f3c3e58b0e93f327e451585cf0baa2ab2515cb2f0ba62a924fccb7d156e174459c45bb93f216ea513c6e50dde2e22511c0ad00b1) (q (ReplayFast.packedGroup 6 0x265c4188c5506260e9424f88e9088607d417182550b0a11b40274cb18b8a1f244c88cab1da63c744cc8947131e31443e9820706623ce420284030ff60bd224fc56b16c1041e64489e9020e1f4c5d487d30faa2e7c56c83610b8a1f244c88cab093e2c9c4d28d3d171a283610289c18e9e1aea24fc7d3153628346848d14820f041c24f487d874e32c23f5c56b16c5127e56c8ba915362a6452a8a0b141a0c4c1b085c50f9226444cd8c551956233437488351e3a3b4c5c68d09164e0e9c69e8335040e035c3f5849f10fa05041c7449f86c217143e4899119560c4c54d8a0d1532295450586e9171a342459383a7066a037406b8d3d040e3b4c78e898f10e20fe41fd8e8716c618cc2b585a50b46042424f8ecc8fd721e443d8821105217e4234457f8dba2e5a267c6f31679041e267810714be274456a857f1ce51ce631a8ac68aff34245668d0b0dc22b4a083c4cf06ae0d841ac835f164615fc4e38f4916be20044d988cd136a254c48e8e7b152229345498a0514060c4c2b585a511d6168c34786930d222e6c3f58739011206540838e89071e20842fe85f91d511fae2b5808b0fd63a2239cce7b136a23ac348868d123a2a445268a9313821ce420784110a3637122bfc31307ee1014201857f138e27043fe8a93140a3c946858d0517422f8c3b88b9a938f15dc5d749c19372251c4da8953123a26cc2bf8e7b152229345498a0516be15ac2d285a311d21a3c346869117361ce428f865d0fd717dc74847399056214447e88670212035c253846f0b1115fe5498a050c62379c3f58d04899f0c4c26784190e723d0c2bf85c50f9226444c78999195625ac6288947188a3c747698db9066e0e9406b80dd0dd2271c4e082cb080a100c1c382f50c7218d43fd884d10823c0c5ab8c3f13fa29dc68442f58b8a3cd40e48e7485970c4c2e287c9132232ac19b80dd01ae3b4c78e8c451332251c4c78c51132e20c446687ff100218ec31c82cb1d0e21345ec8839110622ac42088771df207240a08665072a152c2a681f1009e0bd412a42cb85820b1c1658255072a05043798879107a013a2bfc5771e8a0fdc2028403175e2a4c5028f430afe3d243fe8f470eea342c5d04f479e863d245498a051a1239ec5488a4d109a3d1c45b88bf12ae251c4658a91149a2f6443b884d1106214450183131e963d3c03283af0d4a15b42b7814110423d4613583928d4b162435288b49e9f21344878bd91df23d04375865d00ce3d3651385529e972a4c502841901be03740e4865f0bee15f445a8e910d1e2e6a7a4c63516bd3d1e5488a93140a280c1898f1d1da636e419b8841074a03742768ab706ee111422181d7143a0abc6824f458aee2ebc7a1857f197e2d7a77dc6eb167115fe73d8a91149a2a4c5028a03062626d44d9895511763bec2bf83369e871064189802d041e081c1058e7b0b8a1f244c8898f133231546558c51128e3c744e389c11e720cc43fd8405080639d479a81c901ba3a1c6568ccf0ef619742fc8ef510923c8e474858908a62202743c5c50f92264462a8f22938327045088d0914790cc62e287c9131e314440086390c761ffc4c88cab1e3a233462a8207005a0c4c74388cd18aa082c103820f005a0c4c2fc8ef91dea21245ec88e90efa1e04163888108a60e341988588938f271c0518d0915013a1e79e8e870ada161422988e89d0f208c410887b10a205047a14e7b940a2a4c6848b888e730c4c52e8a5f139e274450d8ad51a12171456687c9132232a46558739066e3a1c2bfc7bf0afe1ad43918d048e7317143e48991119a297c4e88d09159a286c4e78a5d0e72082473d8f389e870b1c1ca4f3b84121f244c88cab1e3a23341898f3d1e860cc479d4f438f92264462a8d250b1a3bbc23888409e8321345ec88411df211c42c64f398b8a1f244c88cab1e3a263c6288c550ffa1ffc31d863908063c8e426885117b2210477c84691e7a2082267c4cf1e4618d479c8b149e7f1f244c88cab1e3a233418987ef0fda0e942fb838f071a3c2c79ec56f01ae3492234c56d08d2161279cc4cf1e4618d43188f2f07fa1ffc79c8f3d0dd22d7a79eca7714013ce62678f230c7618e431a83fd1e5e1ffc1c187ef0fda18746e38577175e3ce279dc38f1e160e3279cc76d074e0ff479c88c11956266c47187c90f5e3b1279cc76d074e0ff41898f1d066a035c79c88cf11ca0e3c1c68427084a050416380a705de21ec42387af14913ce664b8f378f922d7a795c4670d7d3c8e79783131002101420183fd164629ac5348a2513b617143e48991133232ac4a38f1d1da639d479a81c901ba3cac19a8f23074a1fc279ac883110a213477c8f33995a1972795c9db144a29a406e8337040e3caa797c9b5192e3cbc5918f318b8a1f22797c9b5117626ec41a83fd074e1094794c24d1b71133e1898a5d14362b5456085c507fa0e9c26787c90ffe20044c8863b0c7232ac4668f1d066a0e3c1c680d71e151fae3f58bff055e110a500ca011e521d945ff8de69e5328046f3861d19423ca2796c77316393cae3f787ed074a17dc2e380dd066a22fc4ab89471a5e163432f865d1dde070c27b8840940327d43a7875913fa1dc45004f2997c63c9e5c3877117093c9630e8d069db726ec41a8eda9e4718744ee8bff19421d9459086e516353c862b6869b11d532c606e8e591962) (ReplayFast.packedGroup 6 0x1bfe2cb8b4c895316e42e786dd0952220442186ff0ffa14b44dc44978d460c4c6228ed31052217c1d98335019e2fcc4df8403080a1f245a68a4d17122f6431c859b08ce122459c85470dfa03440268f73092e12ea37ec0e3017a02dc2d28b5e8d470c4c1d98a9114e21ba454086a30b5a173c7ba8a6c8d471f244c88cab066a033c2cd84890de629b2003c3131bca001c01580291406018462285d3117e328c09140079bca26d44678d850bfe0ecc3ee8e270806101418986a3007a001c01d8a4d0ba61f244c889991956328c7698f65024a21241c98651114e1ff437e82768d4737944da83b30fba1c8c6c285ff1c4e100c2028f6b116e23044cd8f6f0f923cdc31a8db30eda210c5cd86a30e822e247bec71b1ef7267435d4f6f822e16ea79bcf6b1182266c79b46a3936a1ff43b688cf0e46100c2028313105221ec38d82650726050435180c511693dae4da88cf1b0a17fc7138403080a0c4c1d98db91da63d941038bf310920e4c5ec88a70c7209dc42187fc9bcb37947b54f6987fa100c2028f689bcb0c4c31a8de51ede280c62285b918bd3796020803d149a16e46f24f6f936a18d46c285ff0bee0ecc3ee8e27080610147b785ad175e16e42db8b391eea2e243a08f7997e62f647bbcccf17253dd624485929ee736e47698f71840e2fb27b7c635119e0ff4201840506263d847a78bf31da60a4c45b839310e205047b6c573017e16927b5cd850bfe17dc71383fd080610145af89e714621ba45ab8bbf1ed31f244c88cab1da62fcc5ec86391e9d3d9e24185928d472fcc4248bd912ea1dd435187429ecb0c4c7698335105202e443d81409c1b38342cb4f4f936a25144428f4f17b13d8e62f8ef69ec326d44a2887b10ea211c44186391e9f32b40e486629d53013c7548b8115b23d3c7afc36117513d760c8865e9e9f17ec6c289a7192e3cc45d44ea9809e0e0c5158ea91e9e3d4a7adc31307660b1c1c688cf11a222ec4d68db9137e1f741028d8716e93d6618989a7134222ec47588cb071e0e340fc870304ee0194105814101ae0ce27abc31307663d5464889b5136622ec63788cd1e3a3b4c6c2838f0c063d0c43a88409eab0c4c1d98847109a21ec7aa8d850fba180c302884118933b4c1498c49116d3d5618989a7134222ec4658f43071d3d4e565831307662df41b08e611322263c63788cd18a21f741c687ff0e461bf4132876d0e362de2730c5771cc13d3e18983b31e8f17ec6c289a1119631441c7838d0ffe20041638f469e97037c19c4f478c7218ec79c87389e8b07b41094f398aee2ebc79c4f4386263c7419a8f3f81ae050279cc5fb1b0a269c45d891d06260ecc63b8c8906c229345488bd910ee3c940a080df1e6b0ce42c38f33840e15b2792c56f01ae161a644c5fb1b0a269c48e8c771356251c4d08c51192e22ec18983b31e6236e478e8ed3066a2934548820701ae3222754c383009e28ac7544c8d8c7a3232781c5290b45256631e8959199d3aa61fe8403080a0fdc3eb83831d522b2c52e8a1b15aa2b042fd85c51b0a269c4d089ab192e31444a387c91a5a0d5c39c85229d53100c20285771d5228e44f78a7d16fa0d847308edb86c20c4c1d98991131e31bc65588cd1b0a1f7477b8db91e3a0cd4280820701ae15f44208845104222d443a889f0d360504766c27707253aa61fe8403080a0fdc3eb83830bf636144d089ab18a2251c672835706c20d7c5268a911646271c7a485238cbe1ff432e81b90a461114224884d055a220c1f9815f03913a3e36f8b9299cb17ec6c289ab128e268462889a7192e22ec48e8403080a0c4c1d98db91e3a3b4c6228335040e035c7988a4d1522271c644c9d513d318e479949d5909a32245ec404f93d2013c57a8abd14c62bcc4ea8ae10c2e1fc43f68af10dd21bbc6728aee9477185c3f687f11476379a4eac9d515e13a262a4865c9cd72bbc3b98aea9bbf036c0934a018fe21fbc3b28bfe93ab1f4c5798ae7157a17146ef86e914c6275455e8ae91a122b7473987c9131e266c62888350ffe20043b6863114021fbc3f683a517fe109415682ef0f5e2bba6efcaf314c627541fe8add1a121ba45744d058b8a21345ec8ef91a0a15b46924d0581b6034c644c84108d220724f8c2930725041e31a88ae809f27a4189804f17022dfc4f88a7f15961f4c0838b430c2e1fc46f38b7d074a18c41b08e6b1e1a26d2473c77916f1041e5658b81020e2c641ac83a707fa2df46448d3d1db62b2c5c0810716322df43e983fd06b20e9c3748b750aee29f451c83830ffe20045d78e6111ce266c3ac88351bbd239e29583a70f923cfc4cd819311cd32262bb88c113363982083ca7f13e234245ba8d0b0dca2dea027cc89020e2b5c5d5804f1a0a2ae273acef91a5e15b62b6856f103934166828ba6838706640e18651028215bc62c4dc5817e042a682c0dd06be171c3e98a07152a29441898d2d1322263c6558c511e3a3b4c19b820706623ce420284030ff63a1c6678b94906308041444255880a3a3a027cad7009e0d845d3404f95ae2e9c3e98a9514a217143e489911956013c59283fd03eb0cc469e404f8b8a1f244c88cab022e281c54a8a51083232c46dc8a07152a17143e4899119563b4c3e9841914a2045c65882cb080610144c78c511332251c78e82f50c722f6477c884d108220e4743837707ee)))) (q (q (ReplayFast.packedGroup 6 0x20044da89b3137221bc45d88cd128e31146dc8335137e0e3c1c68bf3108220a410380cf01723d94488889f10be021c0448195031a038c13b87271ede174c2544f6f8cc6049402685529e9b18d44f38d850c9e259c7a687c914993d867b680e302820ce40ca82070b52169422b88209e2b389c4d389a11176232c78a4f4f8c7218ec18983b31e9a269c4d088bb1196314419a838f071a1ffc0688f0a9e9b18e431d8313076636143ee85ff18922fcc4248bd912ea3d343ff89b5136622ec4668f65071d3d3618983b30efa0b1c3bb838d0e86233c45d89be98930c4c6244ea59d4a038a79bca7113c62d341b08bcf12cf0c4c1d98991131e31bc65588cd18a23614713838f100217fc31d8f648a473aa41c1804f1456259c2918ad49dc326ac4a3865e9c8317fc77045238a8a0d5c1b18e650e720ff45608a1b14ba100c20283f70fae0e0c50c89a7134226ac4a98c51128e1ff429185ff0c022b1c061c0c3195e14a40e485a90b46220c2b988630211030e1fe8403080a211c41588871226072433187930aa612e42d485a30186095250cc7391436273c52e83130766361471387dd0bfe3cdc3fe89b5137222ec4a98947158e286442d8bf3053a390250cc865110a2f640e48a189e6f1c8c71387391436273c52e876d10862b445638e7f17e61d04766cf7d159939fe4328f4f17b2254c29486578b52168c06181088a8b286c4e78a5d07fa100c20283130766195c2e987c91322263c4cc8c6f195623346288ca31b0a389c3ee8db9066a17fc14e80d10a8a2fcc414884110921ff45ec887b113e25d4421877502821d0c1c9820904ed195e50d89cf14ba39941d987c91322263c4cc8c6f195631444a38d851c4e1f746dc85ff053a195a720c3391bca038a5ebcbd70fb9379605b85730b49195e5f9865717b128663318dd70a3e15cc08485a892cf013c1c18a2b1d5200141af83610806101418983b3169a29345488f49143237944d389a1135622ec4658c51128e32dc2fb896716be019c2db8b391eee20ac4898d8b0d42083c19c81671e9a19826c5cb4d171212a424480cf1b160ce24b3c361169a100c20289671c8132de2d68b5f0b6e2ce47ba8cb7171139067a48a91149a2a4c5028a030c2a186403c828d1ef1259e034836106be3d243fe88bb15222934201840506263ddc24b8339041e259a24bc847092e217c00580e292cf0d844b384a89c5f1de45c94de58b5a2d347a48a91149a280c201840506260ecc6c28e270fba17dc2ff8b5f0b6e2ce47ba8b89041e351c3a08bf3105221045ec885f113e3ddc4da89b31176233419c80e3001602e47664a19809e0e0c5158ea9000a0d845a6835f156e3d241fe8b23152229345018357080610141fb831307661f5c37a88bb12a622044d089ab18a2251c29185f70bfe180450c4cb7841e0ce4067859691030e0c515835706c20d7c5a686f512a622ec7a483fd0806101418983b31b0a389c2fb85ff196e250c4a088cd18a222043fe4cb786be0d8455b8a91149a280c5a68a199432176c59c8cb70dfb216c5f986fd1b8b082c19c4cb7910a2f640e48be58a8e198a50cc3610dfe259e06788f9849e0ce2440c38314560ecc3ee87231b0a17fc2fb8e27169a1bd44a988bb156e3d241fe8b23152229345018403080a0c4c3b6884317362d7c4408b890e0a176c38d8719144609944ce84e507261afc09f858f0be219240d981d102652206107874106722fcc4148bd910be14a407180b70b511c165a68a93140a2e2437f8a1901ea03ac2c9871b12fe122c13f80788deb2adc7a48a91149a2a4c50183fd080610141fb831307660e0c46789a7136a378c7a78d850fba1ff47b085f70bfe1c8c3b6884317e62e6c149874107262e2409f8141143217c42f980b50e3614e44bf820105060d54088801a8caf18e44f48cad0bfe3a2c33146538e0209da2a5c02b0052018409145458806101418986390c6a19444238bd9196e21ec4348bf305260e4c0a08dc51c5d0016002800795221b74542400587660c4c00289a711760cd40678db9040e08144df8ed3188a26ac4a389a118a2232c4d4896f192e254c47f8403080a001c25484770dba1bbc033860101aa059c0b183931482116e2e7845b0cc232b45f2445b8b7218e43fd808d10a2229c41082770d3623ac22d87070e4639045de8b570a07122436044a98b5a2d345c4859909122ce42db8b5e88ef16e451883b3134e22ec6dc8207137e0c4c19a8ed3188a26ac4a389a118a2232c4d48403080a11dc2ff864f1eca2fcc42087fd07262f6444f877b04ed11de2e983fd0806101423b8bf3110a2f640e48639195a198223bc5d307fa100c2028313076611dc3fe84970a8a1dec3308f111cfd125e4238bd910be3c4407180bd017223ac381839288ef173c2e98403080a0c4c1d986390ca6211c4158bd910be23d478880e30e66003405e80b908ee23ac1c987050a05001e1d98313066a1f24003860102ce3d2432f40078f920ecc6dc8207137e0c4c19a8ed3188a001c2fb85ff092d001e5268403080a0c4c1d989e9011a2f644b38bf31e223d2432e87fd1876152c3bc86f4800b100c20283130766361471387dd0bee17fc3518007117623fc4a98c97188a36e47698335137e081c5f988491052033c47c885f092e16b432786570dfe174c071800d017a23ac00284a917b1) (q (ReplayFast.packedGroup 6 0x247445d8e75040e0cda43ec35f0b8e03747cb87d31a5a34144cc894713d1070e3e983130c7618e40e18ad714ba273c50d8ad5158a0d8c2e28d2d01ba26444cb8c55195625f42c68f1d066a0cdc23383a7075e0814560880b15a621f43ff87711e762b44566874f0d7d21f631c863b08061fec7c1884d0a922fcc45584ff05e21e720e1c6390c761f4c1af81c3169e29c45168b4d0ba634b41cacde91f1d0cc618983b11a81070e1af86390c761f4c18985c701ba3e5c7ca87ff01062e9c5018a4d06622c8c4058ba10eee070c48e88bb1e4a3b4c78e8337040e2752198c31310f9070e3e9863106be171c06e8f970106280c5028a93149a233c31d863917b23d443b683130ee61dc45cd81c302be0ec45f18f290719070e5cd8a4d06be171c06e8f9717b221dc4a288cf14060c4c2a4866506620cdc0e188bf072a255c1328f410e361d3c5c44331914221dc189820f040e09dc2b68e75072a24640a088b5001a1a7a041c0dd0b8e0d7c31c863b0fa60c4c6968d051322020c6558331066d3e5e05580a7014a1994093886f12893e5631d8639080634147a44f5186260a341d7820b17fe31642f8856d027e3d42682c0dd0b8e0d7c1898d2d1ec626444cc8c551956328c6238337040e341401e803b0245018e3e9804f00c62b5c39c8f9390021ff41fe8ac110162b4c659c773159d018e3e9804f00c620041fe8cb31f232d3c5a68f8f9626202c7c6c6ef169532ce4e38f8d152232cc7514f8d8fa61ff440083fd1b263e2e5d38f899646202c5d0877317253d0e1c98f2984ca1c6a6c9c7d310020ff4201840506c23d8c7738ed9132226646558947188e0bd432f865d14a228940e4880b110a29242a68bf280c718d40318b3e99631bcc5944063809e2ebc0318cb10156029c5488665196732cc76c4063975e018c7c680ab014e364a658cf8d0c6a3e2447288cf0c7218ec3e9831319620e9c1ac8425071e0b947948a4d17b221dc0a08f4318ae3c92794ced9132232ac7944cb18c6a2d7c4f38a3105970d843e98cb10595018e4e38f8d1f16018a7c6cc971db23d227c5c6351f132d7c773c3610f92305c78e4063928a18d43e98ee700c601a45af8bb114620d847b44f6386c23d8a773c3fd080618d431c863b16c22d7c5d889e714622c54405884d16ba15244418ee69f0f2ae4551880b15693e161da87dd05260e327c1c40508062f627c0c3fd1cf93dfe2e987c8809f013c0ca4f7981de06227b9c801080610143ef87db0cba27a41da84fb17e93dae1c68391063605027adc5db1ee93d366638ade9d5314142b24e7d875a259e0e38426832b2af40ca8af092c7298c00c801d0036258a291c52904a9065636e8aea809f06545b981951592013c1b0819516dd03562fd8b40809f0654564819516ca06541c1804f145603544f58a7912ce3d345b744779d4627a432f884d02ce39f206ac0d50a45116e0c0813c81ab100c202857706260ecc4f58a3514f22dbc3748ea9134e26a44d089ab1176325c4b788cb18a2251c6dc8ed3066a1f24102820708ee1bbc033860102ce03540b1845b07253aa653c8a3513d63aa4460899b1e9b1f242dc8b529d5336142fb831307663c347b5452386260ecc29189eb146a29e45a085fb1b0a26844658c51071a1ffc4008c91058e18ec7aa4c89968e1dcc5a545239682100c2028c890b8a2dba0cac52315b23d7c75440bf832a02fc0a04ea99d52148c5c0804f15b22f4c5d44eb7832e3d925e9cb5106260ecc3748b8d17a6269c45d8c97066a1f2406785ad0b9e3adc2cc4bd38dd22e345a88d850bee2f4c460899b0f9216b42e78f7516792f4e1d98b510dd22e341898335019e166c24484ce8a473aa41c1804f1456148c5658bd31e9a310653e89ef14720c4c1d98c49134e268445d88cb18a20cd41c787ff100232440b180b91eb606646204c4986260ecc6c287dd0a02312449a816502de0e3c19a8f6f9176233a5e9cbd31e9b0d845be4bd3880a22a45be49358c0e20a449948a996860c4c1d986e916ea22a44d388bb192e0cd43e480cf0b5a1bcc5e9859891532d0c1d986e916ea29f44f783131b0a1f742fb8f0d119e1c0c0b783351182266c3e485ad0de63dd459747038a020c4c1d98607125e24d4499887500d63b4c1498735116e0e4c0a0800b001a031436e88a91169148e7548313009e0ecc1c18a2b0a461c0c52e89cf1e9a1ce440089b5136622ec63788cd1b0a389c3ee838f071a17fc149884510ba224c56a8f4f86c63d3a7b0c01b12953d3e1498f6101c60ce40f68f4e9ec3002c05c83391e9f1abc1094f4d939e297418983b30d461ce440089b5136622ec63788cd1b720cd46c2838f071a0a440f680b90bfe211442488291126229c43d82130282351c78ac08704ed1c0e18983b3070628ac79b870306c20d7c7a48801136a26cc45d8953119a0e3c1c68c6f06260ecc1c18a2b1b0a389c3ee85f70bfe0a4c6f8ca03149a2a44422882910ba21ec5af8f610b5a16dc59c8f751712083c19c88a58172038a43fc01b12fd1c0e00486a386260ecc78a44a98ba634b2004c313076612a44d389a110de22ec4658c51188a36e47698335071e0e3465f87ff1002081c05c82c70c76050443c887b10ba219c45280e3021609dc38188eb10fe00247a780a7014a37c454844a986260ecc6c287dd0bee17fc62486a31e9a) (ReplayFast.packedGroup 6 0x1f243ee82050d5e1c8c0428ac51b9a140c566454580c602143e98545197e2b1a042c0630d461f4c04280051e6d1a8e2fd8f3118e23612002c7d319ca0012042c063001315dc3e980050d4615dc3e980050011018e0278063136a22ec0428b7f15962df437486ef16ea2dec3ac880b1dc90216031804f010a341456a8ba71b7a0d646bf8b229c3f267438f4e0781be357a6dec04f00c602146828ba715aa2d347978d7f90161522682c9b5192e341456b8b4f0b8a3b62682c9b5192e07d456285c50f9239cc4058bbf95a629e636a8ace83eb2ebc76c4085810a07d45b7487d97361a3c5c441f59a0a02145648063136a325c4dd88351176013c76c85b90dde0d840fa887d05eb0e9c76e40859e26013c03180850aee2b5453c8b2310160bd45d04a798fa60d6476046a58de22ce22a4cba115aa0bd636c8b92810b185c4da8c97010a2b1c2548a9d1cbe2b044058ad30dda1b845618f5b159902164da8c970952185c6de85770fa60c4c1b08ed91d823c342d685cf074a1ba437785970b2629e43f98f8701ea12246bf8ca1170d018e031808516fe2b2c5be82f51c3e39bc5bf8acb0a92185c1b085ad177e1a9473345498c622dfc556836106260e0c76c8991195615242ed8e069c3f18c45b2811716fa185c2f88d410b361ba45ba84891c0f1bcc59742f58fa6013c40087fd07fa2c644058efe810b0bd40428ba70fa61ff4027880107fa3e226f4c6f3167502160428d059d2a2b5a042c2f5010a34126c9c1af0be5341602787d31f251c3e1358ad2810b1bbc027806305ea02143874ca58392316642388868e1f1f4c40083fd0e1e16e40fa470f8fa620041fe8c5906c2100c2028ed91322263c4cc8c97195621c44a38c47194a3a8c7b4870f108e221c0e48bad8cc613e432f470f8ffa14a465781c91106218c32b81f4810b1f4c40083fd0dde31646c986170ba634b44cc8947131e21c44c88cab06c21f4c40083fd0ffa0c4c0fa80850a521dec65785a902320cd419b83a5041e1fcc387880b0e922c7a387cb9905422e1a042c3fd03ea174c6968999128e3a8c5d68f830c2e0d8469689911956311c4c7887112d6045c1fe87d306263414244859b019e350419a83370be60e941c38207099a1fcc1508de90e4602142d28b990f7e1c3a6f4c103103a15c447484590b45364e58b880b16d934163748d05170d35060bb80c901f53416374880b010a331c58d40a5814a1f22652c7d310020ff4201840506260ec40e1847706690bd617a8f4898b329244058a2497631bbc5ae4bad8de629e6588880b166d0bd631a806305ea2d842d68635009e2b1c31887d306c21bbc43e8e6f06260e0c30b85491b7a17c42f685930b2e22dc09f850702ee232c1c78bad074a01bc3f98ca116b921f61fe81f48d4b18c41898383132232ac73785498c2e36f42c985970be217b406781770192056c2308507066a027404783a509d62f8c3f942f58c6a018c5b0804f0c6a1ce453a863514620d8476c86350c7218ec2bb87d31bd21bbc0facb5d10162c520e1c31305e9021640587590dd22c6a031c7d3009e018c5bf8acb16fa02140e18800810b013c5658361168629f451c87d317623b9c76c8991195623340fa87ff19220e541d38084872b0c4c19a838f071a035c0cc8f0a83eb2b2c0e1c3fd010b2c6440580838dde2dea031c04f00c6020c56481c3168221f45b785fd0bf202120e1cb410fa620040e185fd0bf227ac51a8a7916de0d842e28ed9192e3da20e1cb6f0b8a3b646c980a59332251c75140838c7618e44f58a3514f22b245b88b4116de17140418f631db23b9c0e1899908060ff47c18947108e2c5c77c8887101607245b685490cc9018e3e9804f00c6029440083fd03ea2b5c560880b15a61f4c135ccb30ff907d63e9880107fa07d41358f9085431d3c3f9426b86be1f4c40083fd080610143fe83130b8e17f42fc80dd010a2e9c5018a4d15222c8c4058ba118761dd45cd8bd91df20ebc10582eb1da622f445b88bf12ae09ac3c882a084d72934501876d04ca09ac38d856d0e9e1a945c4408581ba171c1af87d31002100c20287fd062634b47b18991133231546558947188e0cdc751820f040e34144248085199e1dec77a8f2283eb1f4c40083fd03ea3e4217ac3b11c3d07d63e987fd10020ff42fe8f8b0fa620041fe8403080a1ff41b085c51ec63b644c889991956251c6238ea305ea2944512880b14921dcc52040a58e72193c31c863b0fa607d41af80a5169e29c45168b4d072a3b62165c50117e502961af864f0ca2037416580a51522049c6528ed8859718d40418b5e83eb18d459f863516be29d432786350c720d847b18ed9132232ac6238ef903ea28c40e141f594623e0a041c6390c763414201808283870d842e28ed9132232ac62387d303ea0b2a031c7d30626013c03181c31002101420183fd18b22b5c52e89cf14362b545628ac106c6171469680dd101626444cc8ad31956251c78e83350cba0ebc2a44c598fa620041fe8403080a0d7c43e8b4f13c629c45168b4d1626174c6968f63101626444cc8b4b1956251c1988e8890fb0d7c3e9880107fa100c20287fd0626171c06e8f9710fa2e9c5018a4d1646202c5d087751f0621dc6a083af04163b4c62c88b70ade15b4465826b072601940a04d41949a280c1af85c701ba3e5c08b8e07128a))) (q (q (ReplayFast.packedGroup 6 0x2b0473983fd1eaa1ffc3b6877115a21b8475b8acc9eab0e9c18989b5136626ec45d8c97119a20d469e83350dc21f241c6838f084e07b41488163031a047410981cb11122252748c6ed158527464d28ad715aa2b4c02789d11ed1342674886271ea9274640689d114be34245644f698dc22b327acc467019e16227a9c7d308063cee3bb87fe98f31d8c63c4f15954e27f60ee8377088900de01a8b6b13fa342201acf3b0e9e00d401b86be8ccf199c7a94ed5806600dc4f286210b39199e05780b30cce1a2a73dc6210b2d269673d89a51e290bd67a282f517423b5459142f58dde3d143e98b2107fa20044da89bb11760bd27aace911c560f8c6ec4f53815e02cc3444f518c421fc27a7c041007a169a762c69511d139ee7628f391e2a1bbc51386a11cf53d2e03589129e8f0c4c1d88f4a9e7730fc1f289949cf739ec5b74ed58fa60ff476a8ec910013c8e3798b368acf176430685ed0d06139426f85669d8b013c7918813134b3ce479d89a51956238c7624f4586c20d6459149a59e723cec3e989a50ffe26ec41a8ec58dde3b124d2cf390eda1dc43778b231736269475b8b889dab0e9c76a4f418c423dd279dc3fd0dde2c8a79ccba11e6f1b745c842f5906a0bd2799c0dd0b113cbe2eb8f298c1a3dd2762cb23074e3b1217acba105ea2c82791c80d1e2b2e9c3778ba29e1b18041db87de9e170ed477ac73d0fb936de4a9891d1b6e22ba0cac4671ba1013e02781949dcb0a743ee4ee18db22baa76ec1090b493b1e2fb8d609d830d940e3842a9d6f1d3c7be4eb588c2141c2474e759a82166a4b3c3fd12cd2f4e3a78cc6809f00145e9804e843b087435d4bd395b22f4c5d44e679dc236125e9cb8106c21a8c5e9483d907a211268ac1c701c5013e0028ba91a2a00145d58e75009d07d61028f2a809f001456c8ba903ea2644655804f1cce202c5938d3d1d6308147634e75800a2b645d4836117562e040278e750dd22e343ac8eb11322202c5938cab1a7a081475a4eb18f92173c6638b3c9d2b126465b4e89838a05bc32f4e7f90c6206c24c86569ceb0014733cba91d622b62732c6170b2d316662c81ca9cc306647aa4df190f6229c35d82050672035c2be814111d6021c329c1f90ca5373645d83348de326cc63788cd1b0a1f747c2838f0e76059449a42eb880a100c426890f0c061814756873d05d61bc42a8879c9b8b0c4c1d98d050c06181475680850b06035c12a88ae9153212445383b3062622a26dec3b30fa622dc4608c51135a1ff46c287dd0eea180c302873d1d59364e18989a111960e34163838f134e22ec620808d108e2f64453887b1eb215bc2b68141040e3d2a6c5ccc31b0935fe4248f65114e3c52682c35f1a3d33966618334915330d475b88a8996f15c42d14c41805600b419c4c0992a616aa50cc7d31002101460482550b5522a61c9820704ed220609c813b02fa078a39cc56b0b451bf61fe880088ef14c42b4408586260ebc6e240638a6e13aa004cd930bd9001602780630fae205420c808515aa00141af8009169a2df42fd8d851356251c4d08c511196269c45d891d07661f4c189847710021ffc1c7838d192218ec1638f3888ef2a445268a0316fa1f4c189840508063d244e3847713d20ce42c38f331f050026042800916dd1bd624485458e8e1ae2004c08515aa018c0028b7d06be3d242bb83b30fa60c4c00489b5136622ec4a98c6f119a361471385f70bfe15147c28df1071d1516042806315aa001400489b318de36142fb8b7d076626d445d8577062632dc440449790ba038a004c08515aa018c02787d7102a00145be835f1e9215dc1ab8a91149a20443c7841907661f4c18988010ffa101420180091b0a269c4d089ab1176232c4a38545196e185430c8a1d16be0a342db8b391b16083c19c86f5109a125c487806702ce154c33046f5860e1ff43b6880107ee2a4c5028cad0ef619845cd81b91c5a1104153871a8a8b1f4c4008403080a2a445268a93140a0c4c23b89e90cbe0ce44268205041e220c5c481c902be30b2004c08515aa018c5be8f490fa620041d983130bee17fc3008b5f001216b42db8b390a8a269c45d8cb68a8b3dd45c48a91149a280c3e987dd0e822fcc7bb8f828013021402780630fae205456a800506be0d5c5af8b7d0c0217fc3e98f491002100c20287fd0aee2a445268a0308320ecc18986f51cfe22ec4a986fc800b2df456a83b30fa60c4c00480051e8e2d32004cb7d00122b52061c81d1f05021603187d3010a28e44f78a7d15960d840618b431cc23d4c20284031db5030e2bb83610fa6310420288a8810b013c03187d710221e3c40a8419076602141b0836314ba286c0618ac50bf617146c289a7134226ac45d88cb18a2251c39c85448187021402780630fae204440a84190aee0d844e78a5d06c60ecc3e98313018626d44d988bb18de23346c28e270fba17fc50c8f85071e0e34422885d11263d3a50cc5770fa610142018e651431030e1b0873906c6286c52e878f0766030c6c289a7134226ac45d88cb128e1f1c2a2c7d31002100c202831313d2197432f84771f06213419c88911106243c0e4806500ce05842a983930dce3d12061c7d31002100c20287fd0aee286c52e85ff0c022b1c2dc8a19134e26ac4a989470185021603183b30fa61a8c2a289b5136622ec64b8c6f186a) (ReplayFast.packedGroup 6 0x273c52e83b306260bac5628dbd066a033c06e8a9d06ee077409b8ac70202159e2d9856b0b4a35bc3e442eb87660c4c1758459934e22ec19986e1040a1bb45668e6315850bae1d987d306261f743918737159a1e443fe89b5117609be76f833284a30374091424f8c9a24d20fcc7910ff902164d283b30fa6013c0428f390dde280c5268a9103f216b422c824f06be2adc2ee85d916722d7c5a6863f0c7a09444d08d9318c509462b583b30fa60c4c6c287dd1e16181430187370e4e20a44228bf310f62f647a989b51366254c47588cd071a0e3c1378141017e00342d3849d1119093e37784591522293450182eb1342094412742eb8dde0bac22cc3b3062611644d388bb1afe2d346828ab70bba1a9222cca91149a280c12784590d3d093e6bf8b4c83f307e43828f390dde2a44526863107661f4c1898b6f16be18fc31e824f1342232c628838f0ffe04fc6c98c691699093e5b78f451522293450183b30fa60c4c6c287dd1e1617dc39d87370e4e2e245cd85670c0a20a45f9887b17b23d4c12789b5136622ec46683391e7e0e3a382c1f91e721bbc5488a4d14060ecc1898b6f0e0a269c4d088bb04a20cd45a680cf1ef91c1679c86ef05d72a445268a0307661f4c3268d850fba312439d860504a222dc175863f16bd0bae1d987d306263d5c7b28f051ea509461d987d30626232c628838f1ea6324473041f99e721bbc38288a9134e22ec79c86ef06be2adc45489a1119626a44be89a707fa2c8c0ee87fb15222934501863107661f4c1898b6f16be18f417588f90ad622d40fc82510e761cf4756824f1e8d07e62b58a4d15223e0c5b7891d0806101450187d3062619342a186830c26183c50e828d125213dc0fc858b1e421a74602492988061014426890f1f060c4c756855101be16c479a41f990ee0c4c03384f70b16035c788814103f20e4a128c2510f390bae5488a4d1406193417588f9944e2d3479486a491530ecc3e98d850fba3c2c39b872717362dbc4548b888e0b3ce437783b30fa60e0c4ec8705118226b46c287dd1e161c9c5b78b9b115317dc1fe8b231522293450186310ace11647c94567969a1bfc2f88f291a8207742b347058dde0ecc61a82070e0a26844658313066a033c7698403080a2a445268a030fa62dbc7be8b4d1e3a035c5af863d0ad63e0c45a8f110d362072382ced31522293450183b30fa636143ee81c30e763ab422cc63d16bd0bd64c88c6f1b0a1f4c1d987dd19560d840e188cd0dd210142018edb0e0502164d283b30fa60c4c02782f508b216b438286ef14062a440428801136a26cc45d895318de23346c287dd1e160e341c7873b0e4e0594420887511f20d7c55b85d916be2d3405f88ae810b1bbc5488a4d140616b4454835f156e17742ec8b3916be2d342b58085136a26cc4a98c6f0b46126c34f40859b7a15ac3e987fd18761dcc3ba80850d3e035c4d38255125122a63778f431afe22a45af4d7f8bae1a92382c3b30fa62e8452489ff151a0d843748ed91ec626444c78c6f195631446c287dd10021ff40e185011d5a21243bd89750e85148e20184050fa63b6c76c4459934a013c29184590e0923e60b283130766310461a86ef040e2a446bf47058dde2d7a22cc04f134a148c1d987d3062619346e2836106be280c5488ab703ba116440089b5136631bc4668d850fba3c2c1c6838f0e461cec393826502ca21045cd889f126a1c6c2b5871f0a7623ac0fc827705721e2a22ccdc506c20d7c55b8a91149a280c1d987d30706116445b88c11b7a31444d687fd187636143ee876d173617dc39187370e0a2dba22cc4051b8a0d841af8ab7152229345498a0306ae0ecc3e983131f222d3422c89b51366254c6378d851e161814301882910d223e450cc56b01ae160c76e44598ad61f4c18987fd18761dcc3ba8085019e035c09e825500b212c434f89a712a623ac2d5845914311a7e3e98d851e163e4a042cf8307661f4c18980850672081c1078f931b0a269c48e88eb0b16114c34f4f938c0a180c7564f919b8a0d841d987d306260e0c5b7857706c20d7c55b8f7d0c1a033c07a8593067208141078b89091628747c889b318de361c3ee4f9197121ff461d876d17361d4c3824dc587661f4c1898f43188a0cd47698f91115220044da89b312a631bc46686ef1b0a0e3c5488b4d0c0a180c2be85831082169443a80be9153100c7698313188a0ecc3e98dc5136631bc46686ef1b0a1f745488b4d0c0a180c39388a89b8b3e547c98dc49f2b1bbc5264dc58fa61ff43ba8c3b0806101461a82071da60c4c1d98335188a3e0c7ca89270dde2d3478e8dc51e2236147cbc8d113593e5618983b3066a31bc4668d8503863c427a1c3b30fa60c4c45b88c1119631444d688010ffa30ec6c287dd1e161bbc3b6877517361c8c39d8a03149a2a4475681651e853e461d98313066a033c7be8f909f271bbc5484f918dde2dba291cba116ba0d845468a4907661f4c1898f91169616cc2b58ed91322263c655887118a20cd468288af1bca168c40085230ff93e461b083b30dd22e1c1898f91118226b46c285f70de63dd459b4f91866a033c7be8b6c9f1f16247c5c95711d93e260ee86849a3f0d6c68f4f878ad62b127bec60d0b2d3d5631387f09d6f1a7441049d18ffa30ec3b98b8e934b1f4c027864d134a2b5c56a8ad313a2)) (q (ReplayFast.packedGroup 6 0x1bac5c44c178dd23baa090c121182e17dc658c9a71b09318e7558b4c982f0d7c45d89bf1712294636e8b828243158c40783b30fa61a043188121116e230462889ad0ffa1f743b689fd8e461eb2090c35f07660c4c706403183f2013c40783f702423c5401889290de627964fe8ab6939b0d5c1b0844503ba2ada494c9fd154900c62b1880f0cce33b40188055139a07743db868b060e188c30f80788243013c0fc880f0cce045c02a812113ca33b46864121809e07e44078667022e01540198121118226b46c285f70fa60ecc3ee8723045224a45288c059182266c76c8e8e94a317542df8b5e92532ce436e8b328453203c333856309921a2c3db87ad0d7614fc0ea8301060e006c1144121809e07e44078667022e01541af803307ee30d4102812112521aec4e6c80f0cce335431186f0925332c45a64121901e199c1fb8ced0d7633543788613168100ce1fe81f90626013c01985ad02420e944948a51152a281c5928ba706c23b644c8898f195621c41998335040e033c6318b4f08b2035c55c85dd03ba0ddc5118b3b16c204cc2b58101115e169c31e8499018524a61fe8929139927b668288b713da28ee2b58b5e93db346c45a49d989161ae2494c809074a16b41fe840506260d8476c8f630dd226444c78cab10e231141998335040e24a477380dd01ae276458d8a3d13ea2a045418aaf07c6316c2ee81dd1bb213b42b08b3116ae1a1c42086311cfd27661b08313074a16b476c899119563ac4199464b8c2229ec32549298dd220241fe838312522c6c5a289f5150628ec5b3492987fa305c31086250c2229ec4f28c5b162504862d683fd080a0fdc3e983130c9a27645288a95140e2e9c49483611db23d8c4c8898f13323154655896b18a2328c1988c63169e037422c86e9066e0e1c5c582070242301476f87230e8e27b45ce4c638bae37a24f6c77b0ffa149438649d987fa0fdc12a86770c222c5c3088a7b1012111c183864b93da3762019c3fd03f2013c3258033174e27365918a93140a342c5b7403387fa0fdc189838306c227641d2845900662a5c5928ab9101e01660ee837708920ab41f9818703061a2c09e856300b100ce1898361074a116437483fd139a20243338b1b13ea2abc1f1803303ba3764624c5610d152736404866706260d841d2845907fa305c3128611162e00ce62d8031006627340ee83770279305e3ac8a0990121fb24ecc36107fa0fdc1898a090dd21164494880913b2287658d89fd155d2766404866706260d8422c83fd07ee1d644ec87f494130d841fe840507ee0c4c32683b10dd228745288a07171624a42e680dd1db226444cc8c551956328c19b8207024217dc5044c059d5a3e0c27e856d0b11048606e85cd1e7a34c4692856d024128261fb83fd125203741898337040a2c9454b8a090d761bc640786f119a928763748a1c8de3076c3784a1d9012199c1fe8a1d163627d46858b66943b20243ac87ee93b318444048b1713da2aac6ec81dd134b0c1c223464b87fa07e43258a0515262e9c5a68c7316451c3e3798b108c970ff41fb81f9009e1ba43258b4f14e627945898b4510121d6438783e318b637642b0868b0876329a387c8090fea376418384470cf21eda325c6e907fa0fdc0fc804f07061c3c4d28b25101e276455c81dd06ee112415683f30c4603d434586851efa04dc2ad81110c9527663748b8b152e045c02a8ced1bd1269640486211daa199c3f68c730eb22c6a494cb251572203c4fe470f8dba1c3a47cc3070f651c3e5ca88091ea11bc622387ab0d150486432888502160734090425590121fc20fcc04f134a021456981f904a91a7e135838c84ab286c52e83b30fa60c4c12a86f110023d4c3ff8c910eda1dc4568870f134e268445d88cb071a0e3c0cc869e8e1f0ecc3e987dd0e461cdc76646f1939e29741d98313136a26cc45d8c6f119a36143ee8f0b071a0e3c30186050e461cdc41488491be22b3234fcbd910ee228413583391e8e3cfa22cc5cd01ba34b460b833485d716cc457426b83da0a4413b4255958a273c52e83b30fa60c4c326825510021ffc318826b1342232c1c7813f18d22b22135c3b30fa61e443ee425587660c4c37841f995a62b540fc825505d609ac56285ad1436273c52e87c9132231bc22c426b8bae3a4212ac7fb080610145698a1b139e29743e983130c9a09ac1b18ac70c7a20ac56488fd0e1e2b142d9856b0d3e269c48e895311d63a4425886d511f23c946b3825508a6129c2d348f98d3e268446589a912fa269c45d8403080a20ac4898f8310ee0ecc3e983130c0618147c985510e7a1e7414a828f11530ce479f83928e1f2b4c7488f291ed109ae135870f134e325c3e485b3158d1c3e50d89cf14ba116634f863d158d09ae1d98313158a116456283b30fa61f7439b8acd15923ca474841f995aa2b4c13585ad03f20bae1b18a9d0bba3a420fcc3b30fa61f244c8898f18de31440fc87dc84d72b5456987d305d60d8c38788a91342314413548a9943629744e78dbd080a0ecc3e983131b0a1f74785869f0c06181439b877517e621243fe8865112a26d456389530ad628644758339111b07bc109470f8fa622344d08c510e1d223656983b30fa60c4c6c287dd1e161c8c39d8737159a32cc3fe89b51176273c52e864d126a05bc382cedf06710bae1fe8ac11436) (ReplayFast.packedGroup 6 0x1dd431c87fc9cff0ecc4d14e638476103c1aa4e61842238361dc83329be30a1438d4de9992220926cbc7d31b2d1aa663787db18aa23a435485849b8b0cdc359858c9b7b1f2c6904693836a06bc1cf46918d221a4c40d4d93827a04e40d281e29aff1d2438c4477898e11dc2654d0d8d9a00925f6c47108d62fb2659c8b5134131d629c85f298c71d4c3a8807898af03dc1a14c418942128c5ed4c3187ce0fa403c4c058fde1fb435d818718e92fae1ec83db1bb601e428a87ec943b15ac2da8f32940b05442f949f188be12ba4f6cf7d16e527962da8d3093bb0e741d182a707e927361ce82a7074523fe16181f104e922161e081c1085921563e083328e1f06a40ef470389e211ca378c2250ea61d441a08345030601e2375cbe71601148e53f801b00322602277c20917d512ee1e187410fb91266349831511d108a60208bf30451114e19a8c570b0d0bd61be8ce08453149c090c19f17b1030e0688317066901667008c308067014c2634031806607e4027803100b2030c0908b89045232cc2ee8efa845304845c483b30fa60c4c4f68c62824316b437489f3147a2a042918c6281870e0c3eb83ed101e0fdc0908a051526030c55b85dd0bb207741bb8a2308920ab418083f3030e060c0998111021e2dbc091855b0c8a3942091c01b003a0112061ca91140616b41d983fd080a1f4c189864d06be030c06e8d05116e22fc46088cb12ae328c4d68d850fba180c302872308a62ce40268d0302460734441888510ea2fcc05f89f081870d7c5488a4d140616b41d98403080a1f4c189864d169a175c59c8b5f009a08a44d389a1117623fc4658c51186a3b4c19a8331040e033c0688b6f0c1a166c23380c3097632b47c18ead1e22207427785710d362152061c4990936030a114c04d06be2a4450183b307fa10143e983131b0a1f742808229116e22fc4658ca305ea340c09280d90a02181c49a892f052621d405f839285eb05ac0e688851216181a114c7d307661f746c2835f06622772090c6a10b5a0ecc20184050fa60c4c76c8991195631040908229143a17743798a6d14523b6a114c5ad1db22644655836118de36140e18313076631043e987dd119a101432682290bb229c438142298b5a3b644c88c6f1b0a1f4c1d987dd19560d840e1831318822334202864d14b21c0a090c3b30b5a3b644c88313195631041b0864d08b21c3c2eb8a71145a0bd202cc22903f2013c1c180330fae00c41f6880f0cce0fdc090805919650486114838300661f5c01883ed03f2013c3758120845307e4027838300661f5c01883ed101e199c1fb82290de2016455b46f1845207e4027838300661f5c01883ed101e0fdc4e68a230de61bc455249cd83f2013c1c187d707da203c3e985631a1a268462886dd156207743458689030e18c41f987fd0eba3ae2378c37703ba112409e82ad03060fca114c1f9009e0e0c01987d700620fb4407866707660ff420184050626193408b835f00aa1bc422c80dd1a0a293454888b7117e23044388ca3135a361411485f70c0a2ce42e58d030372073434288830c6221345af849b0e711bc60fc804f006600c437883830fae0fb44078667022e01545a68ced182d1bc6027838300661f5c01883ed0c9a1bc438789298baa170459546f183f2013c4078667022e015467686dd168d08a61d981f90fa6013c6c287dd0bee1c8c114403180660ecc0fc87d30626013c01886f112520d7c22c89cd13da2e22494c3fd07ee27942d683fd080610141fb87d31db228742ee8928943b264418983b31956310450b8a591db527362d683b30fa60c4c1af845901ba341445b88bf1182255c4d68d850fba180c3918453180a2ce2229cc5107fa2c8c4078a91149a1a842d687d30962158c5af87ad0ad61db42c488b50ffa114c23a863d11e23e0a378c03100660ff41fb81f9009e1bc437589cd0dd227924e6cb1b101e2872375c3b307fa1f4c189835f08b234145018a4d15222c8c5c488b711821bac4078c51135a158c6c287dd0bee180c30287410d023ab43188f768de30ff41fb81f9009e273437889e59646203c4f246f187fa0fdc0fc804f0de224a63798b11101e24a2378c3fd0de2346e36e8b1c8de30d8401983f703f2013c68689a7117630d4102880f0cce1aec51b86f119aa0604309844506ee2aaa686c04f03f2203c333856307661f4c6c287dd0bee1c8c34581dd00aa08a24e6c03100660ecc1fe81f90fa60c4c027811706be11646828a931646230402a89ad1b0a1f742fb872304522ce42e58c04806300cc0fc804f006227346314cb3956e1ba45574c6398c6175c37549cd8b5a0ff432689cd16462c4c2ec85d70e1e2a8a4e6c6a10b5a0ecc20283f70fa619344078d0d1e2a27344f285d91db2272c52c8cb29a1b1a842d683b3080a1f4c326835f1a1a2d3453889e31db226446378cab119a36143ee83310e0534362d6864d0bae1c3c60bce8f167127767698a911406140449a470f86be0ecc3e983131db23d8c4c88c6f195636143ee8c41066214043798a6d126900c601983fd03f2013c0188f4513ba29ac5918b130dd22c6c60b870e996726446378cab119a36143ee81c30e05305e2448f750bee188c6c28cd5134e1b0445d8205186900c60fc804f101e0ff41fb80310242287437489e48243013c0fc803318c60484375cc171672))))) (q (q (q (ReplayFast.packedGroup 6 0x34c1b4902b14d5034e53b84ef152e296c2da87c9205629ac4c7887118a206842b58a9b205234fc53b8a5b0b6a13bc54b87c9205629ac4c88cab0342034c30186050146024404789c501262fcc1df89a3191e1d0414e8a83150e1b7452f8c8112c640b606e833aa057203c8115029820a18fc2d24f038a563c0a646c87118a232327ebca1101460ffc2008bd89b57087c1a341a189de050c54b40d389de2a5c06981438f962a6a069ca770ad6296c2da84ef152e028c4e28c39151e203c5498a6b15360da441b8d251322263c4cd80d301b631546378c510b0a1f7c3ed889d09fe0a7c4148bf310f6050c0d08d3f950e28440518fbb17b20ffc3c08e5a8343041431f81930802068261ccc39152534e64da89b3123a31bc80a85849a63203c7eb4cdb89ce336a647c72309de268c54b483b8f9e0eb43ee44ef89de2a4c4049022905b139c2f644ef8cce40a454984ef105a296c2ee8a6f0dda2a3c3ac8daa89df20ec2778a7690772a4c54d9029016602bc69f86870c62199c2d687590e9e2a3c5458c4d187513be05980af1a7e1a1c3f88a93153618c433385ad09de298c1f083d714d6299c3e487d307fa323a277ca931506199c41d84ef14e6175c69c483b8b5a312a277ca930cce16b43e48a930ad602cc0578d3f0d0e18c433385ad10e216943f883a50dce26646518991195631542b585ad1422028c4e28a6f0bba296c08180dd1a62162419d8fbd08d613bc107881d02d620ec0288126a05334fc3f6502795161f444c8898f12d631443ff8d9707ee299c1cd82650e1a13342f650259106072a811cc39151d336e143892c8f371e6c331445986c6116406e8cdaa04306f432f501f81d204ca6d6c299084929ee53d8a770b7216cc6d64f4b9e96154a80ec9110aa540463189010a0373e74213501982b217ca80bc6ef151d0c76411831c99e71f2c679501588ce33ce67987daa0272a1c05980ad01261b6c4f88a6ea02317b46e4500f81ee165a4f8c4c913e2132a806c75109021c6429f8464a0171024804817717c140261b78342a00f0c243d7500587ae0e6a801c02101f94006143871e9ff30d141a081831ff13ffe1a08ffd87a60f5403c4ffb868a0d0435d86bd030614547fcc2b500f13fde54386f10d753cee15f8f3a9feb1f6c3ef873b076e21027f9c39d0746061c15380789fe3145c0c380789fdb3fb43138dd919423fbe1ec87ee9fdb1fc43f683db19413fae5f183e90fe13fa62cd86b7068d3f9e2b185d70d01235e1d983c3080e235c4204fe590163f8e18487b68ca33f8c3ef864f8ca2193c6494fe3934e26b464b88350f9219542134fe18ffe32440c982c117b13f7e2b1880f0d153f7603589770e8531d663a85f09fb716bc06f8fd919ba357a4a8ca5b0036007400c89508a9b15342fc8fc29fb307142fe865e996f0bb45fa4a37842228da5f5c44f196d004e0098bea80b3004c02c4c31802630c2091c013024531e60098c7898c7004c6314e2b802638aa750c0131d411bc600986f0980b004c6024de78026379a500c01314013c5e0098f169a27004c6894a578026295a734c0131cd1025e009809694a7004c52945e78026179a04ac0130129011600980448133004c04c40478026011a024c0130091376e0098dda99ab004c66a4dd9802637626f5c0131bd538b60098e2c9b9f004c6e74d1d802634723b4c0130ed132860098ca098e7004c63949958026265262dc01318b5342e0098d0a97ff004c5ff4c2d802630b203cc01300f12fee0098bfa97c7004c5f14bfd80262ff27ebc6ed151d3f5628a848e9fa7176c09a4fd18a0e13a27e4c2ad061d3ca63108a0892ff3f240128f2912fd3f3e15282889f9b0acc1a04fcb830207827e4c013125a342c49e41218a4204827e3c185068534260098d089f8b18fc20088049f8718d432e4fc1877a1f8a277c47108d613ba7dfc5a70a4e1692684c80d1a113ef61048315066d3ec61ba83549b17362c61a4a3789760f0c6ee49f583560452129c7a10d0d005e129842c802b0ee4108833a8027005c0098015129e28dc7d889f49f7718f46674f57847e0b747ab4fb98ef236927dbc54305c61ec27dac54309893ece17184249f631b3c4bf4faf8c221fb27d6c76d0e353eae0dc8dfa9e7317ec79c87c31a5d3ea62008bf49f4f17ec6b34fa58ad6169a7d1c6970d3220827d0c5ed1f3f150438c41938322064c4004f9d98de238a7cdc7cf0fb93e663e687de9f2b0dc41a242bd85920af20f5c1f303d60cca15ec2bd08493e4e33285210aa51e6e3cd842c9f230f5c1a34ec58f9a3b1273cc3b91cf13dde1dc8333052b0a542124f718bf636127b2c5fb1b793d8e14283a29ebb224c1094f5785aa1c6a7a8c3bd0849082e1058f709e370eec78d4c938f92324c213449b8c7a126c2d14f438ee2369279fc829126618226f4cde910013cf636a80249e730ef406e85fb0b8e0cd445f88bb12ae269c2c387bb1a413cd63bd884c9e67202c3f74ef587863bd2794c6d5129d35be3e48d6f0b4d3c5647687c512ae23042c486b1066d3c4630b859a91ab20a446a4f058b661f2277dc6030fb53b9e22884d29dbb31c47984edb8c6e3d721e3c82911aa0f1a76ac8b5131d3b4e1e5839a9d9b1f4c2028e229d730d8c22c4eb18b66357a27cc4f709f2359a755ce91084e05ac0b38d5e9d2305c40b68d5e8eeb) (q (ReplayFast.packedGroup 6 0x17ec4e2899118de01b40498091011e01bc4b18d8514ce02c405683751a6a098c1d28205206501b60518a7f0bf6024c048808f00de258c4e2899118de3614533898f10e23154038806d0aee1f5c31785c5187229bc05980ad1a6e0e943ef87bb1b222fc42c249c582861c8c0518a7f0bf6171466d80930122023c0378963142202cc05889c50f922a1c36a8a77151e15ac3d8876d153636cc3e58635136a23dc48e83250b0d35b66b68a97014629fc0a187231b1a29cc2e28eaf132231547ac8a769d5f024c048808f00de3b644b14d8d987229bc66d8cc7150535b65358a7b202d359664b85f71d5e29da53dc0b3016240bc81d492d8912166a037ca7b1526359452f806f06ce29aa037ccdb150624b410f806e925b363461c8a6f19b62a0c496847d19b62a0c6b686b89b1b2a4c53d8d6514be0dac52d8357015e02b4087901e9adb01bc5498cdb20262a0a037ca7b06ae336c541806f00e20d0435d83e1205e40ac3b34d6594f60d5c66d8a83016202b46b24a7b94f635b44da8c971b19410e2fd8dd0a02740bc1128d75151d3d660a18723187229bc66d8a830d72410c2448a729adb35b453dca93014629fc2e98a7b14b535b67ac8cdb150630e45378489014629fc54d8a771ada40bc8158a8f206a2a2a7acca77152629cc0518a7f187229bc05980af015a1f242b58991131e31544388a9b202618d408385e10b4604041b98495098a3d64099504399b62a0c0518a7f028617ec3918bf91ba1373e00f821f1b9d41062fd856b1a7140fe067858c9ac33584199503d8146205c3f74d45837e3512799c3e11e6540ee40587b6a0730ccc19d831701c540de1ae83bd1bba348281ac635187540ae66d8a830e461d3c81550339bba1f7a818c5a9187a32fa07dc01f01f540be66d8a830e461d64815c143152d3b76010815a9d5f028c53f899118aa050c54b8dd11d5e2a3c54d8467136a336c54180a314fe18d461d8a8b0e9e35b2757c99118aa028c53f8dd108ce336c7578a829adb336c6b6482f8b8a20ba0cac5fb1dba36c20a1ca9b014629fc549814314e629dc2d785fb016602b46d88d3f2026269c24a85df123a06542624e7f8f9634e46d94d9981463cc453f4d538f9e39fa0a1ca93014629fc048808f00da024c6cc89631aa6296c2e98d2d205626444c78c6f18a2372481780fb1a82050c3ee9027074a299c607839d0c620fdc4008a9aa05f028c6a98cdb1506024c048808f1b32258c52d902b2023166c2448d9b8bca165a6c1c639199d354e808837919b62a0c6cd90111aa6086449680eb150e02bc0568d830279354e80883791aa640426ccd01119b62a0c1128d991b4303dc1bf83449b33336c5418a871b32028c66d8a831b42369e24485e49b43336c5418bc72021366e66d8a83090640445e38cdb1506120c6cd859b0b260084543806d01f6360e2ed8d829b37336c54184832022369c35e8da10bb6296c6cd902b814629fc817902b134d40be2fb8db1153540ae64b84a8a04f0ecc3ee501194be2a1c36e8a929faf07fc11548d591aa0f2279cc5db0b2d385607b859a9b530a1c38d4a7b814629fc2d685c514f6403c5394d9d86fe176c07b8e44857f109c21682bf05e5364653b856b092a0244047809314ee12bc2d18463202134d605880af06ea34d26c0cd7b0ffd35f62fd8db09a7f18d42b585fb0b4638546d84d3185320a7c2164d298a0213ec3324be58c722f9266dca930d9e2a1a668c0b70669323e1ad8f38820f16bc0834a63936a254c457466784c609840fe822c81a71d243f640a39526034c53980a314de175c80944ef82d6109a051ca9314ee323c53184ef152e199c5338a9b07fa0eb43e780d314e6193405189c5202616f42ec8c9313461f2452d81c11322266c6378835113a109428082991269199e3338a9a94c7034c53980af015a0d5c1b4835d14b6298c2ec8d7c8ccf199c5494885843e1aea333ca770cce13bc647841910261e3c54b87cb19a234a40698a730c9a28440518091011e024c80985bd0bb219ac52d83690f9226444c78999133631bc6288ca3106a1ff472d8fc50c7a0fdc1ff8fd7109a372448588ab0bda303c6988cdb0fbe14043038065110a05bc0b58d0105e5336e05189c5074a0f041df839b17e61ccc66d8a8a9a63034c5398d290cce19ac60785ed09de2a5c4c78c511cb60fdc2ec8a5b06d21f2c4d183a5204e336c1cd4cd1953633445458779150d33463b68d31152602cc05886e719a134c664784190cce13bc4094c8f8cce29ac6988a928ccf034c53986670bae323a694c0d31b0229ca669c801033616923c8c7cb1232247462889a70ffa1e446d84cb787820b9e30287de81a7034c17385dd191f29bc61ccd91152511b6301846d0b090b9e8098a928343119c2c5411b85ce32da069ca9b01a613bc54b80b3016202bc3e58c39151e0684343863119a629dc05980af01a6068434386310cce15ac52d85b5136a24744a98c970b4a168c24a856b14b616d42bb80b3015a2a4c2f187c902362fc42c441a189de2a5c3e58a7701a6296c2da80b1015e17dc54981a1136a26cc64b8c6f106e1f2469487de8343034c61c8a8f09de2a5c0d0857701a6199c53b85e3152630e454784ef152e1f2c52d85b5016202bc41b87c914d60d5c2248dfd07ee36720d0c5f7016602c44c88c6f1b5236c2069ca9314b6) (ReplayFast.packedGroup 6 0xaac18650538bb23f3c2cb4f35843e0d12638cc71113936de511813a9b2b191c6db4cbb8f0a0bfc3d8466199761982210c56b1aed107e3be8f34883b03cc1a1441b8b7218d43e585fb083e1f7c20d8f05131e26646288947083a32fa20dc635083610846ca8cbe883f17ec3e58635134e26844d58c9718a2251c7828cbf083e197a828c5cd1a590f761ef83dd00f1413e2f885ed02a2137c03c42cb877a1f2c47289a7136a3d442138e5d1a420a647f0816b059538a61ec8e288e1f1a2c3878680a09b1fbc3f686291861412e10c86bc85df0bbc7605049842e0d02823c7f10fda1d7c61850458506006a0aec3a1035a0572820c3cf079a01e281ec3db07b201e281dc7f10fda0f6c63c4c7d98f231f27f6c8091fd940de3478d470e5a3092819cac70dd22d5a817cac706ce2c526d6caeb168e2b3c5588d9d16650a6e14f8dac852b0a6c14a502b98a6365a528d02b14a22b32815c6cf0dd22b3a7f8cb8b0dd22b5a036c06d1fe13fce0368ff29ff301b47fc4fff80da3ffa7f6c06d1fd93fee0368ffa9a1301b4684401380da004a618c06d186131e60368c78806f01b401b4c6380da318a715c06d1c553a860368ea0806b01b401a46f180da1bc2602c06d1809379e0368de6940301b45004d1380da344a52bc06d14ad39a60368e6894a701b4529401b80da006a00cc06d00310076036801c9bb701b46ed4cd580da33526f5c06d1bd538b60368e2c9b7f01b46df4d1d80da34723b4c06d0ed132860368ca098e701b4639499580da265262dc06d18b5342e0368d0a97ff01b45ff4c3380da30ca616c06d18590156036805480af01b402b407980da01e25fdc06d17f52f8e0368be297fb01b45fe43c7853e0f1a76ac56b1daa3c12813c06d0c32185403c502382fe315a02cc37301ee016280fc2b1045921fe036801d10fd405e036822519021af428a8ff89ffb01b47fe405980da315c1a2805920270ac40c383f08f3f01b45f1871a84a71e7c1294f6180da00747b0500d80da30c43ac8dec9c6706d47194feb8b2e166c2eb848e9f9f01b430f862300f13e162db8d2a9eb318542f94f4b96e61f2c5b84ea997461f2c5d24e7f9cf239fc754874f0e922d9c5b786e116d93c5e38f871905b20a22754cea90fde0f5c73c8e7f1e1b39c45874f0b8dba2afa776c06d0036006400e89489d7b1b545b44eaf8daa2db2754ce791d2639fe036861b0c3a30c47154e7980da3fac3f64e638b5e41026ecc06d09123dd435c86bd142a145c159807889c7008c271828a9b6f01b426f80790c26052c2f84d998432300a0d5c0210229032e0d580ca9b2305441d04d8d8d9e2baa6bcc77915d935d61df82ed084935b6183844a9acb01b43d787ad060e15846ec8c5b0fe935860d880cc931b17ec31a898d0b5e15ac3e589b5136626e448e895318de251c6b38d5f0b4636c43ef8fc308e205b425187411e9534fe2978ea8821b043404a4d3780da19c40ed8e2d0f6534d66cb8c211075336e47489b3100d32963e68d791b6931b62d78d3e988314f40484c398c7e20040cd85aa97e320ec54dcc210df92a5e28484ea952715ac547ccb30fb52a2e581820f157d2a1e039862e8197032c0ad4a8395de2bac36b8ade824701b400c812281ab03545b2491b8b8e071c48d8d2e930701b400d801d0032260a53fc4c7099214342494a7b80a6098a53bc05304c10b7616e808f80da023a46bc3bd11ad00c618f8030810b09040424005863e00123c4c06d02ee01e23c3c787013e1e2246bc3c511ad286606e8a188063090401844598b9a1162539c041188129be2da8db683f30c7c0fc4a6b8f9e3e1252dc7d11d79135626a900c9423029c65249f593ee3bb237ec7d30df927161ac8e78929f1f3c78648318eb62762381c7cf1e15194e3e79026824302ac090453186ea398a16dc4510e05050e149865281670b5441840b183fe3f3a057c4c70a62132a056c06d0036006400e894e814701b400d8019003a2612049c0cb13e9024603682da811f006c78b406f969e2eac0838b6080db01b40498091011e01bc4b180a306ba2a4a051ca9300da024c048808f00de258c0518a7f015a29cc6c68a77205e40ac72f8a8f14222a2a056c0a314fe024c048808f00de258c53d80af015a17140a187bd0f9226444c78cab18a221c40588a8f14de0cec06780dd14b629dc059813306f235d2059c0a314fe04040838a9a8163028c53f80b3016240bc3d8876d15361ff431a8a76828727140518a7f0b8a050c54b8cdb15062a1c547902f0d72119c3e4899118aa32ac53585f71ba229da543c0a314fe17140498091011e01bc4b18a7b18da29be3c78143152e01b41d280a314fe171420c87c9102e40f43f887231ac92716537898f18a2336c54186bb20562a2c8178a8f014629fc4e28a7694df336c5418c3914de1af42448d9914e529ee5498a7719b62a0c10286bd187229bc2448a73014629fc35d902f151e17143e4898f18a240ac4e28a8a94d7024c048808f00de258c66d8a83040a1adc6b0487390e6248a0a1c1430e4636345398cdb15061aec10280a314fe17ec0498091011e01bc4b1806d15260d742e28d23206d299e1e887f080db01b45494a5f8bf639fa036c06d14e6363481790229423263c62889c5a06a2a6a038c7b90ff901b65358d6d14be01b454b8a7b204501b60518a7f0b8a))) (q (ReplayFast.packedGroup 6 0x17928e0c9cd204d07ee1038315046207ea543c077150d46fe1ce83a105ae0a2a8dec8f900f146ee64689f4a37300740ab85f4a36f2c8c1de8af0934b269403c51b597522c2c8ba8b22a36719e422351a5a2020a948d251b1860e410415b51af854e1c7a8d6d041073d46ae3228647003946268c48b78a2bf41048af8078a35316c42da8aa4a34f0c241ba8440a2d345a43fe51a59ffa0e6a8afc27b22bd468e11d82e0a34315ac695519f8a6615043d9519d80123e848a4801ca33717cc1cc871ea3332b3c3bc8ad0a32f44943fe4e19808a011c1ab8354984b1f343938c251c3139464078e50a2f745ec5a55195877a38628c9c27d00f1464614383a2a31f0f2c858518d96361cb458f518b868e04c41a051898bf62d228c3cb330b7a2d628c2c71922921e2a8c1c10716b128be04f8a2ea3031ff44da891d0b1145fe04e815aa2fb452c5a3517b974617ec5bd514ba2962e528bccb7d16722ea485f8b5f214232fc61e8d2a95372a6c44e517794561f7a8bac89d1842365a8b9ca2b22e31f7c8858adb1a422bda8a7d10b229e2b6a8b7c7d30dfa3cb43fe512d9b2e2b72494c929225945b62ec900ea2d320048b49126a2d7023c0918354a2d31de48b15167961207e45775165961a2c042fd8afaa2c72c141fe8b1ca14342845d4511ba1fe2ea23f5c7eb16a135566aa8d97161a446c580516181ea414a7d0c4e51f41457e17d82b69f3f13947cf515d960218d457e515b95ea0d745934f2d9e5a2c82776c0a31dda1bf4832515986e20d028abc2ad07e5455627286450bd93e9e5898b2516323e9c58a5153871a45460cb8140a22344445af8b4d0b6a2ada888d111167e1704553427787260e3c1628276a2771f3c89d514f877a2bda622cc4513a5213e0bc884ea29b2d542fd8b3e818f031c022479b838e1e6a8a5c5fb16ed452638c82d90e3d343600c80ad003634328a3c237040531fe5b08b4f15e631fc55c514581361e2a0aac1550129450e3678b94a28308841a0513f8a76223a89ec1d51fbd44ee1d98392a273411438d51358296055489a80789aab2c9c58a8b192192355289bc5ed225e17ca89ace9f012944ce5ad8b79224e32fa898cec912cd44be0d7815aa25b2aa42de8aa48b8f2df455b85c7169943862f7868303464382895cb0307fa2c6a894cb0d07fa2c92893cb0707fa2c7a892d1250ee61dc45c7512597221de45cc512385021c7a890cb5b0c6a2de288fcfb9215144760d88122a1db43b45b1511b9b662bf27cbc7cf22163e5c6c251199616361457851178c2601e224fc49f169d44560c28187068d444e57d8b5103f22b82888c5cd0b662aa2887c373068944360d881ad019a02527cbcf970719442e1d983ad15b94426581889d1635441e1ee8342a20b2dfc2dc8b60a1a70c1c869510398a6396a880cffd068d432e5858b9b174e2e848658af0a1ff2cf436d8b969dc33b840fc8b05157e1b645844ee195de3b8455e4b298b7a16cc59450fd8a0e118424650fb972a2e9c87cc6d5174543de5828773161143d65858ba903f22bc2879c3dd068d43c65858af106260e3a877cb0d175607e457950ed95fa07e457150eb8dae2e822a5c54b139543a65888b1d0dae2c82873c313074e0e3a746cb4d16162e6c5af8b9315e20c4c2b586951d1a3ee2872c04f161d311e62389d6a1c72a2c56d50e1a1c217ba6bccd7915d543860ad8596a1bf2e743bc8b94a1bb0dfc1a150db87a21fca86ccc5110e220043dd8be70fa22cd45c78f8516b5435e00c8024a1ab26cc40050d390161eca868d0d10fa61f4458350d1961e1f545cf415b8192056a867c07500ee0fc2866cb1b077a2ba2865c7270ca5430e85290c2a19328ac3e98b0ca18f20043ff90a70ee642a2862c2df05ae1c6a861d0b31755430640787b282b705dc0ad50bf977a2ce45af85b716f9337e1898cdea17b2d2c2b58b5ca177316c3f950b987ba42de1b78340a16b2bf42b58afaa13342645a250b38f961f445ce50b186fa315a717ce2f173542be5c28779170542b64c7899b18a220d440087d117ce2c7c5768e59156542ae5d58b610c6a2dfa84dd09b16ad42a65bb863516b1429e5d28b5d0c6a2dea6e1cdc3170a1a545c150a3a1462d8a852c7cb0f9a2e7a851cb8120862d42850cb5f0c6a2df284fcad3170e1ba45d04bb397662e2284ec7f30fda0f4440b508f9746423c5d3509b8c6a2dd284cc5fb16e9425e1a0834706fe03f284acbdf0fb62c4c849c5fb163142465d1908f8dc22e2a846c3db00f13436686894ca11701e426f8a529b233ff46c84f5580ea01dc1f94995901a3d544ca506580364192624c80f1891422617e9087881e1122842cbff07c6187430889310812055c221844706ee0782841c3e70ec21fba840cc75111e17ca83fc59b0b26033c2d68c5f98be0cd283ec61714021fb43a78c7902f2060c63a85f3111e166a83dcd6716a541e603c83dd083933f62b18cfca0ef175c6ec5075863622d2839c1af074638cc153828a8cd319ac3348592a0e30bf412d506f82220d52836c3bd084d04d61bc8a23026941ae0e38b80a0d310241ce5067899a1192832c019003a25e2831c541036a0b7c00d4ddf8382377a830c8931089417e66a87b0a0bb139c78b4989803a006400d8988821702dc085505b8dde2b3a187c26104be0aac187505980f2415e2458592a0ab) (q (ReplayFast.packedGroup 6 0x199431b81c8a5eb029c054842ca5e718dc0df865ea5e31b6456a52ef960a2c2c36a8b08a1f343e45ca52ed87fe1e0440252eb8d9e2c6a974cb970d9e2e32973c6bb17193a5e5d78a03149a2e4c5a68b7d16be2bc45918ba9214215ac18983a70fa60ff437e89b5136626e44a988eb119a251c08386970d3243c47ec80bf1eda3a5a972c6351be5471e3a391c6a5c702e413b52e18e9e1ae4964d2c90d754b7e3a791f50d753c061fe8d971e02439a96ec2270d754b6e29b84c89dc33b8487245658f6e39342b252d9866a1f5445b5273a4e61d646024f81913a3e747c052d784e6350a96ac22522b135362b98d4c9ff7087c7fd52d38a261ae2966cd851982279270fd2cd1c3d4b462508c9ca59f1dcc69a4e1f8e8e1ae435d90fd1c3d4b061fe92c0a59b1d1c35c86bb21fa088c10c8f16a59743f435c4ea7893a15ac45d895311d60ce48d085a70d2e1a6406b819d1d4d4b2687e92c7a29202c438f52c59d9232fa0f2c189034e0792960c3ad06264b02961c4950a86130a60ccb7518322dda960c35b01ba37366e682caa57f1bf474c89b29f8f0b4c3c640fd819205dc07e4c158f8630541a14c8f9982323a6adc3df1f8d280650092731861306e6ad86111836316a7c5cf8b0b09480e9019212a57b459c5d252bb970e1dcc5c65145813a4512946d28d15711dae28b876aa1af006c86b52b989be183c2f6494d80322532661ccc3067526f624e89bc9f0f3e1c56352b79af22bd295acb350ef22cf2959d0af17194ac65a4877916a14a1e3079286a55f0aac1588446a55b16cc5a54de78c2e379a939c76324e50ade11182b69393301c4e44a938bf62a4a78fcf1f16bd4aae29d84eaa5532de40e38ab29f2b08947ca52a787ce4a72952cb210dc22c6a951c369153d4a8615085f105624a7e0bc8078a53b08848ac529b960a1b6c57c529983b21a0a94bc69708e92fbe1528bee9e13088c7845295899a28fe34a8a3ea513318c944529397f60a9c1f85291834e06c409d510786f6441a603c4df180d4a3e1818440a51b2d3c5b089e515e54a2e2fd8b46a3c71f3c8f15289a18a1c6c05886bea50f135c2f6524b9c5a471a3eac7d5249526fe1b089bea50b2d3c2d98b60929b006c00e894ca38317a48e0510b83b61a1a7cdd10b1f3532560a08c9505e54676273919ca39b01cc8e650dd81e64372941c0f51e714a0689b859a9aaf355c7dc527f8f863c6a93ecbfd0fe120fe41f88f4a4f7174c2e68b42a4f3205c3f6527795b60d8c5504ebb8fa63aec74cc7d31d3149d62ed8592a4e7186c3f6527185620ab412d526f81ea3df2936cbe30fe549ae58e835d15d549a63e983fd074e0c4c8f24e3d82a238f46c852678e2a080a838cb450b9a2aba11bc23720e149961438202a4c71cec930c5ff1b61497e1ae8a9ea4bb05f40bf8342a4b736fc3f6525986ea10241aa5257817a038a2b7c56f01c1495640587f50896075c65052538bb6403a928cb511d722aea927c079044242e283aceef20ea206a926c5330a313c660da8f1885af0b5c1ce524b862622d2924c76107c61fd2291c01d0a45491e820840b088d37ce3e88df2a48b04fc8735243874e0d74212524195fa0c4c571523f96020c4c573523d95b61bf456e523b881248e6820920686570cac2c4520fa466483a91bc5ff0e7e36c26a4c58d0b0a037c6a452238e9a488a91ac3d3228148ce3a083b51c2148c625d8840a45f471c917801aa0bb008c82e522f8f0a44e213fc21504fe0ada916c38103ba112a154c4e7055148ae582889d1639413e88b904ea453137c800522789be061403c4981930e17ec4c04d618a12358400c52259b22137c38f4d919b2201e2911c3d3060a0a0411082b6a44330c43f8508597fe0c1c842521f8f96269c1658fa987fe3ea26aec06b17e6244c5ec85531ab9487611f8354a4371054209887ea433409c82752179ffa481a7b0c0191ec148562af8518a11b481c714908ca42730c43f952118d92168a907c94f1d5948364878552a40f0e741cd8151240d1bae3e986eaa4171d041df8e10a4131f2c31c863b17b22fcc30083c10fbd481e140807889df266c41a899118de0f0427787dea40b2ffc827520389be1462173c3c505cd3f5e1528fd69f5332dc7d44e918c0a3a443ef52018a4a3b9a2cfc6351595115e293859f08ae12928ffc80f19fb077467e51fd87a21fd20efc1a302ea077a8fdc8ff0e2147e61b38369153947de5828779160d47d68fa822717fe0a828fac2b10e9e087c61884df1e2d47ce1138bff0fe547c657d8d97162544b68968adaa3df25bc4db51ed8eb2184450451eb8c0a180c42046f1844a1bc435f51e9821e01128f3c5ad175e2f442dd4f0b9e162c124c2c095130a025c1b7916aa39b03e48e651e5919e26d41c687ff1f5b09947d651e387660c4c1c651e186c20dac54f51df8c7e201a8eed04120d1476e89287fe97d30f345f451d9a04e17c28ebcb3b093a2d828eac4cd0e21448620a84130035436662890d921523ee489051d399b2089c5ff51d19ffa0e728e7cc610ffd4736813859aa39717c42f6815109b601e2284c159181e27341ce85f5204e445c0c385090c5d2f765ee8098a0f30df483c487f803221fa8e4c01b003a00644c485bd12c937c63c28df09c1f431470751178c1e445a8e3c4e50f061c628e2cd410745470e2c9859b01ee) (ReplayFast.packedGroup 6 0x2d7c5a68a4d1522280c18f8ba921ea1dcc04288cb022e23443918653134e268445d8c511f763d4c3ff84051f06214440e88c701ae0db419a48d187662344454882d03ba0dd42ee80530d06391467f85570222031c0918d99227123462b585f70c26445c3ef8c630606088c4d386c114f624742338c0b1671232e18f90f516162d7c55b92cd257217dc41691550be2024c298878b10fe44d40a58c6291531b5c59c47c58d1a2e2434a8b9b17521d1c4078b0b006e2e9c1d987b906262d345268a9114062d7c18f87c5116e22ec62889a71fea3eec88c82e707ee00c47c1860315aa2fcc1ba8309051a110c653844902fe01e23e2c68d17121a545cd8ba90e8e203c5858037174e0ecc1898b5f169a0c7c3e281f5156e33f470f47c59232247446589a711510fee1fc854f07f62e244ca8b0b06262d7c5a6856b17262e9c3e783b3116a1f1447589a1116e234449c893f17521f7439188a893ab0c0c1118a7a927f0c7c8654939969a2c2c1898b5f0ad61f3c3e288d1116a22dc4d088eb07f62e245c989390e8e22a45d441f581ba28740fa8338915326d458583b30f9e0c4c5268a9114060c7c3ee911905ce3eec7fa86031d5a3e0c202829d052621dc4544939969a2c2c1898b5f0ad61f3c47589b5116a26845c98a4d1522280c5cd8ba907661f3c3ee82e71f723eec39a87331d590fee1fc854f16160fec4068c1a8c6f25bc45943fb8d420c4c5c98ba70f9e0ecc5dd8b4d16be15ac45a88b71232203c3688b3919fa2adc06e8a1d0d620ce21fcc54f17260c7c1fc861107f61a3434a8b89173627041508dd525410fee2a783f916462c2c5af8b4d0ad62e4c1fd8b8923da2e845d48e990ee626cc6cb43fb8a9e0fe45858b2316be2d345c986a107f62ed2290c5dd03a61a121fdc611074e0c4c2b5880925ee1b4445a8b39116e158c68f86810bba2ada1fccb930c6e1a545cd868d17121a6434b8b0b174e1f3c591854f16be2d342b583f90b5a16c48888b3907f62e8449c852102be037c3028cb718c6269c48e88bb0b1607d47a349398d1a2e24189828d0e7a0bb43819117134e26a445d897d138a2b5402989390a861a0c26581d9090e01e249cc6c30f3914865d08ba7074e0c4c5268a9114062ea43b98d351b2e1cec4da88bb1d190fee5c986370d2a2e6c3468b890d321a5c5d38b0b16460e9c1898b4d149a2a4450187471d2e2ea493488bb07f6180c3028e8c87f70ff48ba8fad1f2d0fe65c9869517361a6434b868d16161f3c2a7864d16be2d342b58a4d1522280c4ea8ba107f2037c3028d27196d0fe634c86970d2a1a343e7856b07f61cf41768703134e26a44d0895312fa232c36285a70b46148496783f88a4314ac290879c87f306743218939127e21dc41580bf07f2439a1fdc7cf074e0c4c75386031d1a0fec45b83fd13bd3a9e3e783a7062615ac69089a7134224744a988cb1e4a208443c88a304ee02fc0a081990b490fee3e783a7062615ac7468829108222dc45d887b113e206c4658871134e09dc05f8f6d1f7e0fea4eacb8916161f3c5af8b4d0ad62e4c5268a9114061d1c5d4895924d2247445d8e9713aa037c302858693ab0e9c1898e8d0c0645d47928a9b0f0218fc4ea4e978e8e2c2c2a78ba924d222ec5a68a91140629349608ab7238e0c4c18f828d138a417456a84af1c3e391e2ee85631c8d3a3642088451036224c06b833506720d64109463796463a345d343fb874e1f3c3ee889d0a020c4c31b819907f6439a746cb0b074e1f3c5a68b5f0ad60c4c45a89a10fba1c8c475831f17520ff47fa8e8c8c6f190c49c893f17e620ac1fc8a6a8a9f2d345858b9316be0c7c5d791950d1a1a545c48b9b1d2e106497f854f0fae1d3c4e0907d009e1ae4243822317fe42ea2a7cba10d2a2e6c3468b890d321a5c3dc8b7d149a280c5d383b30bf61f7c75389a71356318c48e894702be410c792881b110623bc31b84f70a9e11d297fc4191a161a345c4869517361d1c5be8a4d14062e9c753c5fb07661a6434b868d0f720c4c2b587df259a269c4d5891d128e410c97e8f2508ce206c360888311de081431b84f71d4e11d28cacb4d1616465474b4cc58abe331297ec0df0bfa161a8cacb5f0ad62e4c8ca8ba9214247963b98ebaa32b2df45af856b25f22e9c6858ba09d2f0c7c74b507d974e4b845c44e979d2e2c2a753c5b11d4d210e3be88429fc31c0c7f04f97863e3e5a805c64d000934de0da8d369ee70f548054d13a0fa344a68bc8092106192c8234995901a265468b8c5a9d473a8c7b943958a560e526aecea31ab93ea63e58fa89feb1f4c8f24fe18f9e3fd271ece3d00f135860ac8d60815302a47f049bd8b6e26f27cbc3131f2d3fde1128ff692b3128c4ac4f018fa63c02870c7cd232941ce30690e09a1b00746864d37813641ca339c6731a6d3f6e2fe8fda8a9b16bc2a64085863e02128d8c0772361261604c8984a34b01dc8d250378f9a40da09ac135026d35964078d649d9f344c767526f8bb249ba941c619250546862d891a083f71a640fd50d38ec2434a89dc3132275337e3e78cdea1130dd48444037901a00da924c80b2491480630b859289e313c490052fb86de33ea271c09f09c53b9e2788ee6806b203401a4fd188c23f42036c2b500d94be618985fb0f9e32cc6c252f78fa62ea253dc38114f518de2b58d2f0cba)))) (q (q (ReplayFast.packedGroup 6 0x1ea4167871a9ef3053c7bc4fd380a63f4a9acc6cf15d14d5e3678d2d155d4d562ed8032a6a7335466351a386f2014c80a42ff85fe468a9a8c05313e14d065ca8aeb1aa62c1272ac3811ca949d693a9340a69f087c35f534d8bb637629a5c6d526472e8c57783b3161127769918b048e1b0e740c189dc8e171c2c386534989fa13dc32e5347973a1a3c5c5534580aa13122cac5db0b294d0e36a8b94a43347bc90c53419cea17c299fcd4d11d10fee34b83faa2a345441c94f9da65a1b6c36e874719022b0a6bac7031f3a35d27c4c5d91f114c6e36a931aa67b2e3c36a8b989c870c0c721533b860a088413153398a8635a299bc6db15bd4cb6367932ca63b4c6498e533598f201e43f9933385621aea995d32b265d4cc63678b8ea65f2e0c996c6db16614cae36786e716654ca6182826305661ec2993c6cf17154c961bf9016a6472bac1d98b94a64311148ab8448a63f1b545c7531d97224c6e36d8b36a6331b543768b32a62f004c3f8470b8f721c2a98ac6ed1661368e0e88da28dc71b8c5c4531397362e243968ba6a6231b9c3748ac2a61f0714213530da2020f4c15283a0a617071c5574f9786b22a72187c30f05ba3e5a984d1370b2d4c1e04d8c0a9af71f2c6bd87fc9817302c1d151a9a352359a8f7c2810e9a1c6a793cf271719358616b8d609b4b1f4438391ef1b4933f630d903d17fe18745f1828119f94c165a28b57171a426c39c5303890e40f2980d04108894ad695a8b32a5ff1db46c052f797222e64967c6950e114afe820839aa573384c66a52b18f9620046108e10a52b0a146f54d818f9636028f6d1ed061549a67f985f0a4231d1c6f851ed85464796156839a85f70bec92351d38502318c38f51cf812617c28dcc05704c546563e591cea2f301b435d51758326109a8b5c6bd05661ae2284c9df02ae14248c8809493bf026c04e89dea273037419c5135a5622d1a865c9fb148a2a245fa509393e628f45408bf4a0fb145c3b35019882e45aa80ac2ff1fff08ec13042d785ae0e827fac7b70f5a0b4c1854c8f8bf6323a7e0c72d15d9323e6478dbc9f7f335435c45698992131c2868568861f023c1874a978bea2a5c2f84cb98cc632e46f94fad8c3a2ffc63c8e249f2f0b4c1304f6d856a0fd2707c2b11c1d33f667e91229e8f120435c4ce599ca1f7a753c4e50be5298e5318df285b70b6c35a4e97a24a201245cc56b11713a363918f2a9c3f1d6c6f64d9980e6089c6164d919ffa01e40a891be92f340644bc4d779ffe1d6c71b4d739ffa3ffc1a1822701e601e269cc7511b21349e3a791d30d7533f62f5839e98370c5474d4c0b939a0a2a41fc051107e11d2543cc6f1f8128660df866293bf139c8dc476b950e1daa49cc8010ffa0fdc3b68e688a9f30846a343a98f9e1f4c5d540bf806e2d345af8b9316162bc45be8baf0ad62ea485087d3017e1a3434a8b8917364b7c5d385fb075234e449392110ff902fe5d48b5f17262c2c3e98baf006e2bc405f90a116fa153c49c8d0b07c24b7c5d08b9b232e26cc4b5836f25f60d041138bff0fe644dc391929492731f4c5a6856b17262e9c2fd836f1ff619bc49389b3020e1ff440092e502021dcc1fb8b9b06aa2e843a390171ead153e5a68baf17262e242a78939174d153e5af856b0fa625645be8a4d1522280c366898d0ffa20042a7892712cb1b1c2d1454f98aa31bc742920e875317ec62a8c6f202a410a1c8d01715a902fe5be803715e22c2c5c98b5f169a2c8c85080bf0d1a1a544b28b8917364b7c5d340bf95e22d7c5918ba921422e4c5a6856b0fa62ebc1fe91790dfa26cc4da89530b462df408389b9128e3f644dd8835123a153c5d380bf1402205c133c7590d7640348f940bf894223345a6856b149a2a445018b891d0a23a418d8319103620844208879075202fc1c8828f04ce10a40df8a7292cb16bc34c86970d1a1efc3dc83ad0bf61f7c4d389ab123a254c4a390431906357c8d08f4f115e197405b84f91d3519be62a8c6f11d235cc60a454f8b5e17ec2b587cf113a269c4d5891d12a623ac4a38c832086357c7a78beb06360c647ec865f1036071c1fcc85901c1090e3e7883b21261f6a01bc31f07f218c45a68b5f17262c2c2b583130a9e191c322887f17521f4c33782430d1a1a545c48b9b006e2e9c1d9893f17421dcc0fc87fd05fa14c41ba89b5136608ec080825d1176254c63785a5040a44642c18338927f203c18087470f0a1eba121cba90fa60c4c5af8b931e3e25b44d38243132a24e2121cba90c8e191443f856b0c622e9c12191e51741090e1d9856b1d32249c8d08b3906261f4c45a88b71366256c15c8a4d1522280c40783010ac637f43db876d0f0a1c8c4038b9b0fc21c2420286030c0a09b41398849108a3ab444d8867094628643658339048608d2337c3f90a9e2ea45858313169a2d7c2b58b930c622c8c1d3893f0d1a1a5434b869917122e6c4b287d70c2247b43a7907d233a1fb4525866b0cde07e493484c9123a22ec02981f5156d25965d48b2307fa0e9c1898a4d1522280c5d38bf115361bf42808605136a26cc45d8c6f119a29ac746493f97524afc59149399a162ed2468c2ff0f5d232e4d986fc8f8b006400e801b12c90fee2b884a11aed0fe65c9854f07f20fec3e28ba116161a345c48695006e2e9c1d98b9b0d321a5c3dc84190626) (q (ReplayFast.packedGroup 6 0x9c01c8eed100210044c289630c9202b469088430ee64f4c4c0494d90fe0124764894d13061f2c6cf894a929b010c7648c59136a325c43f80430146353c80c80ad0d9e26244a68e5f12c63cf61eb92d49a9f21fc0248d4e98b3007400d80191dda1ff440287d107ee24f44b9908d00ea1d5430d84df23363162764c635131133f643f80492206252a632c7730159316667e926c930f0c246fe4043815a21fc00e801b0032010c1848f3c8f8b21fc024894a8087007400d80190086023c1ba8260898f1ffc7648f50809316b400d801d0032012402180ad10fe1b3c36d86d518b225343e284c7099212242b189870b8a148a4a5c01d00360064021808f0f920d5c63280a306ce0d74056894b12c61b3c12f8225129931961ab801d00360064021808f015a1b5436e8c6518b13d062eb8f40a4d3314c972479f80e60a043cf51c9a40a3722845c0ad0daa21fa686c3f71bd60a048e4908b00f2137c38c8c631a19472683283f70246007400d808f003201d40a8908d24d2260c31887cb0ffa26241aa89b506ae02b443f8c971e0a1f2436789870b5a47246ec894c930b1f2c326801d003600644c2887f27a20ff44a489890c9202b420d8db30ee61de44c3876d27a731644b992191279261600e801b003226141fb93d1997e2622632cc6512954f365a885fb17554f2606d8586a78f03e47f453bd8a260d1c88a85910c594aa629f84c8a35f01b40c3851308c246bc03c4979a33a25e2768ced1137149569548b1ea2fb2d542b58b429c2f18d465f8c3d0e71290e5218baa9b9b2d9c5b8872d16d5342e70b8b4090e721cc093417f82fe068c0f14cffa07a0e7267dc7d116d525fe8a0807891fb089c03c4569840a0cea174cd0305d203645f9450d9cf21fcc1f08816897b1fbc3f683d90c95129e1de8dcc88f301b48264353890a167211bc1b30c9104b641588fd0ad622bc2d18dbb001a129a095c47d0989031e03c8c791bd9011e023812d018e08dc2ed8353060601e425e80e9025625fc23c8bc7176912f61c08cfa86a7011c09693bd14f504b61f080c7046e176c2ee83810612342c65092551fca143c316412988f2007425593cc808f011c0678352808f08dc2ed85dd0b5a011c24a81291f2a04b45af82fda6da2d62096c12d169a2e9c5be90a10bf622e2096d36b271a15ac096892718aa161c8be85fb264d04b698287390d9e18d45cb4129846e011c25e838100a603a409682fd178e15a410b833f009212ac00e812904ae14322b4d3c714f5011e992823706a604b407480c70bba0e0402993c704c229ec0fe833f008e20446a840c7818e0e0407981d71bf514362088da285fb031c029838102660bf4048833f14f5011e1c08053267601e41c080530612157c53b84c508f2011a11bc0c70702014c67f93c927a208dc4f884c70ad2143499d8078846f031c72a8053070204e407493d103a208dc024853100394f460638053070204e407493d1264a2ed29e8c38100a60c242ac826114f613240fe84ab008d08de10b823700354f261c080f3212f075c7224e178ad62d4a095c21707c2425a063c111018e0d4a094d3c704c1031e095838100a603a407981291c2e031c9e484c70956048c7ffc2fd1ffd385e0118e16a793031c23c83dd00f20c0c9e453cfa51e01e29e6c55509894f2e3708b6e825704ac1a940d581aa2dc29e4c26106a21102048c09f01360bf413080910881385e022843f842e08e412f435380a60e041a993c904c10d4e1c08053087e0d4c099443f87020d1412b8343220e405c02981d1087e08ec04785552796131429f8e1717694f2e28a87b717694f261c09017278f0c245da53c58a6a150434452038daa2ea282ec58f02ee35045f1920297df2fbc82e53c38daa2e5a9e0cb150b662c4a9dfc9b5192e3c12237c46f16994ef61128bb494271d3450987aea1af155c6fa4c59803a435a0b0c18d02c2316268fc3131a3d4eee1118c2ca7731b6c58853b78e661cd442253b59e0a4d824b9c01d0032006c4b94efb95820dac551473b8e763bea9d9cb490b662d6a9d8c31504260cea9d7c27307194eb648485a6a757086412e4a9782ae2a5a9d4c75d0f6149ee93d8aa70b8a2ab29d3cb09274b1bb457c53a3a4d64d029d0c0b304b947ae0a081ed07253f8638191eb1fc1301e603862ea73f1b74563539d8dba2b1275bc8450d363ada9cdc14107253e367c68ac4a7331b74565539786e2405a9cacaa7264a2b129c9c2250d814e463918c80a6bf0a941455315844a0dfc1a04633894618ca7d2c041007a3e94518509f8dde2afa319c6330e713da637686ef1585289e84f8a271ed22b52371c6e326be2e82371d3150dc62ce2237cb3908de2e22978c6c1044a4bc29c7c8a917254e365bb86cf16e94e2e57d85c516014e2636e8ad2a70f1ae45da5385a6be4c563709314a7071d1c5fc5381a02e2b4a9bfcc2d26fb088c03c537b8dc22c0a7a7c03d1b7504662fd856b1322263c4cc8c9718aa21c44a38de31abe1ce41758f4f0cba197c28f8118a6f31b545825377831e36ea9bac443089241041ee82b502fe0fca9b9c6db17214dc602586ef158904660c7811914214dbe3678b02a6db1b3c5ab536b968e1b3c5a2536996ee1b6c59753678db62caa775ceeb15994d965ac93638daa2d729b0c6d516b14d7e59b86e7170d4d76171842ca6b7) (ReplayFast.packedGroup 6 0x7c0878cd706aa0b5411f4399855a39cc0278abf08122efc1cc9069073605444ce85290d762942294ccd5159a1b3c56743999b6a0ab45658ad91ce62af40278abf06c62b1c31a85b9177e0e941e7904107a22b5c6db8529073238444d089ab18a2251c6d986630eda150c2998cd514a114ce3d8843d0f590e66391839909be141c568872d0d722b321ccc7230bda17cc00486490a6615041cc85190e3a122c568872d159914a655e8363055a2b2c56c8e73009e2afc2048ac70b720e941e88ad71b6e1f2c82084ed079a36d431a835d139e297450d8529136a26cc4a98c6f1c22389c3918889108220a444381c90316063c2d28d4d03d2386426d91cb08fe49343244889874a2b64708872300722b4426f919a8a531f2c31a8db3197e21fc0c9840711ba21ac444808d039214a46f189530cad36de3e58ac70c6a297450d8ac51f0e17ec3ef89a713424bfc4d54db5855a2b2c56c8e73157a013c55f8363158e18d42dc8bbf14ba286c2fb8db715ae1f2c6da83a520821f7c30a89a7134226ac5628f8725ff24744a98c51191a251c79288af10fe4ddc32f4db59ce60ab40278abf081242141cd899d1b6a144c3608a509b6b39cc156804f157e10241cd899d20d205448428bbf1b6e2b5c2fb8acb15b20d5c56386350b7218bc03c9239060e09f456884411c3206e432f894318de36d4566910389061afa842c51700da440a6dbc80b21090ab655e83631ce60d5c156880f177d0ab65df8a9d03ba36dc1568d6d9ada192a156ca9d03ba36dc156844b060e4f6a156cad7153a077484393dd0032156c6db85f7074a01b415683f7085e2b6497f90c0855b2a740ee82aca7bb2a746db81dd08221114156c449055a4f6e88b8ac89b6f077484393db00321044088844506aa36dc2ee85d9144604cc0c180ff003e08fa6dbc1dd1fbe36da9edc1dd0ab64f6c3434d6d87c635b29edc6451591421e18090869a9718846a553d9902e28029ebc80d0fe94f5627380949da33b4437e53d395c618d457a445b81e6116a9e8c0f306e60d0a9ded3bd0fe54eb60768094a5031d9496e527b8a821922902c8fd06810c36222844b05a20c32476d3ad11d941be1bc906ea3bf407c6d140e59fa214ec38d40b7824a049c05b80e4a3931e0c3c280189b2b365400451b5971a455e5d491158d9e2e5a816c3bd20593d8e2098f62a217027404f8416a2070e745f4817b00f143860778094a1bb41041ce50a387a20e6a607c82d181e0252846d0c3232d37066e0870c83c349740f0508b850e0e8282cc78108061ffa80cc80f22153ef694d8b0a9f6712248254929a36a2e9a2dfc92916be2adc2df8b389ec33f3c82c4eed8d761ae4113848b00f13b2607c86230b2d3a9655a85cd1695171e93d85c69b931f6c5d54771881a006204bc7711741025604a809681330dec70083dd12fd025e04c80970031367e03a8c3121b9141628287189a9f052c2f94d0d971a1b9c59e4cfda08210342234cb183ba177472a4c878aee1f5c5c093cd2146247465846858d0e1a142b185e298cb3e0c8ef8bd898b32e9c6bd8ba8987f1114224884f22ad3016151830c9313008c03b85151e2d26162eb8f7493071b7456049818eb232024b9c0f70bb239ea4a8c6db1639252e104800b1f7a0ccc0b68ea492930dc491a8ddb19b124f640e856d089e162246fd027250121fe3fe82cd10011fde1c08c868f8b16e432f44bd897a31e431383db0fe11e7e2e087c88a471d3c3f686b90a2630120aec3050f6d02b628a859280930f5c0ae900480870f5c3f787f1187e31e43b2817b222a087c8df40398e6a0f0c70840278c0600963998db080330064056401ba692161200cc0191ec21b7443f4019a0ca010c0518241003a006c00c88df004e00e4091808f00921f144c8898f133631bc6558c51106a1e7c4c187cb127a25cc29183f707fa10041ff894906aa0d5c1bc837112a2258c4c480ad1a420ef472e8fbb109a22ac012878f0f1601943fb478b925e14044208607053a40b2012c0ad003a006c00c80250f161dcc6868dc88a471e7c4c1801b003a006467e852318ca0092291c01d0036006401c802711be21fc02180a30f8a325c3cf8983129a1f2c4c78c51100218c44a584170a4637224a6c35d0595148e49e89730092148c4b19223209d252e3cf89830f8a325c02180a3003a006c00c88df004e00e4091808f06aa0d5c1b882cb12c524f63e2898f18a224f47dc80ac927b1e7c4c187cb0f8a266c41a898f18a2264463780430146090400e801b0032237c01380390246023c1fb840107fe0d541ab837906e225444b18989015a0ef472e90e11f761ccc39a884d108222ac3fbc1c1057d1e7e00e801b00321e7c84580248f3f1f144c78c510092148c02180a3003a006c00c879f127a1db43fb479f87fa1e7a49ec0490a461f144cd8835131e314443f8043014602b47dc89730e92345c4b1835d1b92202430887f50f5e0e947d947f78146007400d80191b2e1e7e7f68948809321fc024894b130a1f444b980190036007449e894d131e314402187f71dda26043b6864d0f3e19249024985931e314402187f71dda25344c0864d10020fdc4c48649015a4b944b98e2923911fde4a6898f18a21fdc4c24981931e31444c187cb130226163fd93d093031f2c4c78c51132231bc3b6864d0146007400d801911be))) (q (q (ReplayFast.packedGroup 6 0x1adc06680951ff60d1c0bc834d24ce17ca066c0f9029e3fe41a780cc81db3cbc92440338e9e1d1c3c982830ea6318c3a8872301da00cc5d18b4b17422e445848b5d217a16cc01b92bd15de194c1ae83630626269c5908ab512a623ac0ed86c52636169c2ee81011ca900de1ab938106ce0dac5909079156900ce07683570f2600cc5c9803715e21b641c8403381da0d5c3a787470f26318c39186d5160a2d1c5ca8b590ad616cc37686ef16662b3c7fb8bc52746194c1b181db134e2ac448e89530bba39547228101019e169c2c4849508ce00ca076c74f0e8e1e4c1418c6302be1d4c3a8872301da27fc5248a8d17462e945a58ba117222c241d487dd1b6220ec99183b50c062c844208703131e314482c8b5d23963ab46f0884c93bb053c04a47038f9241e475243a99696269c64b8f0516b903b60768b93168e0ea44d38c971e0a2d621d4c74f172a1e4c5828b9305061c8c3ee883b13ba2c743778acf06f63fda076c7471c961e4c1d492030e461d3c3c982831456318c3a991170ee634d438187ff136631bc36a87dd0ca62c8c1d28af106de3fec1a180ed27aa44da381c7230e9e1e4c1418a2b0ee634d46318753222e1d4436a8b230e06268462887fd0c6220b401b8af106de0f7466bcffb193f4eb41a147039522280c526815f0fba1cec3818653074a3ab457893d116be44442b5895894571b545d343a98daa2c2a141c3a914562c32101c283003e1d3c3a3879318c61c8c11e8203043e43bc87a90ed1456327c9379113257a335c36a89dc99af16cc4d186ef021d327e515809b022a335c2e08c9f081e34748a789a2993f1704515835506ae268c9a5934098cf08648a348df89ce120c46f4be78ad616cc6338f048f27358463181510f26191c3228bdd9ec600623c9cd6118c61d443918bdd1c7a1e4c5be8ba9169a35f43e589a118a218c40a8880107ee489490381871d4d1e4e71e8bdd0e8e34e46b0863118c61d44391879317ce4ac496d4be797ce18c40a8872323ba48948ad8ea718c31f2c40085f718c12f9e0a8872323ba48947538baf0bee1f244c88c6f1b622bd41de8b268fc70b5c00c479398c605441fb8c9f0e8e318c69c8d610c621d3c5ee8e3d249a1c8c3f189a1135631444a3923b15de2bd457387cb0bf617143c987fc8fc71f7470887e3279a2f9a91dc7470ea2318c69c8d610c622f7471e924d0e4648ec96dd3c3174948ee3e58e11134231443fe923b032a307a91dc35d24763cb23c9c7930cb949363918b4b16a21f2c92683f725b638444d08c510ffa1dcc5a352db82a2327a92dc181088d49365a88ae125620ef49b88b12a0c746448318c2a9c7b358463181510ea638f25eecd390e9e1d1c6b08c6302a21d4c3a88ba3174e2f745a78e3da04e17cc63a8715074606d43244bdd95e618c40a88e3d23ba48945928ea706ba2d842fb81850ace32f4376810108ce2cec0668bdca44b05447b180191c6610540c383a30e2a353a71ed191050e418c39085392241358663181511ac2422c0c385f09ac3318c0a88c6b0ea61d3c607924d012a01b40c28d609a73318c0a887531a721c542fa875318c605443a88ffd05ae38cc71e80189a7334e49124e3d9f3e1d446318ffd242e38f40c2834b0685493660784e50bea05ec0ac807909aa02528e5c56b0b6632323c5c603077a266c41a89911956325c90f884d1a62220c3c581ca997b16cc2b58cbd1e0904b62ee8b7b025a2d722b4c7f30d820e942b4514183ba177434141a383462bbc1f08341176a2e841128f379e6e2b4a024c1851bb6185c07882a500910a8e3e185c50b0d068e5d087c30f7a2a345248313062e2c241e884091262428c8a0880d16f62e9492685f724b60a8c13d84410372068c7028019022e146c5ae90a70b721f144a2894112a631442d2887f2396200292dcbff16d949361898b0922822e944068b7b0812428c1e887f3249a1d5491d8b6ca49b1c8c13287bd17322e4489292f712de26dc9728b5ca28310241e88a671aa21fba82ac37b2281354628b844508860604157807885a31934853412d8c9a49242ed917b1d522e8c85e8b4b09622e842dc8419022e2a345248ba5214e204408c87c906ae04b448c89a11282161c3ef87c5019e0cbc1d281b915de35441a48445008e0b4482a412d98a221c46468db3100221fc39c810703361b1c09641198b72263c08c8c5110fd05a60b481710f89492659b93731741472e0cd8dbaa21f03d430c85969db703dc8874c09981226d25fece2b07b22ff46ed87ec9c571fc43158e2a9c830fa41a148d78b6218d42fd90431232315448e8c511286269c400887f1c821f7c76d88d6999b33341994e3b85960ef471d519b81ee364a473cb7711ce2e027f7c1c50cc53f2e75a888f0a5e014c96d41a78896110c0d38fca9f2f060c158833f07d5386658f87d1164d36de57687d115e9291e5238b709b6b40ec6ed87651fdd35b667d8b729a570b7c00c4d1d9a3a2a8c7cb8a9e9a3b34741af835b1581347656e83651579335e54f8abb03f22a8233bc6771ad9273e03b80730c5a4922444cac3158e34ac56745299a3a188492d8e7a8733027404d878c85ab2c5c1fe8afe82ef033404a4113961e0c4c57a404582260112064c3d71f220e84064817700910ab60ee880f0895043e56482ad157a0d8c54e8e7306ae013c55f84090732) (ReplayFast.packedGroup 6 0x2a0495987351be638fc4dc8357128e06f41d287d902d23f0c3e28bf30372244422085530a363d9a0dec7d71fc6294481886cf14863f7c5c28df3136631bc5108309214a1c8c3ef85f71b9a06f43d8839924f61cb460e878c8e5b468c8e78530837b33bc81886cf170a1cd482a8a811fc63f0485287d714863f7c6f989b318de1f7c3008bf3108229449598e3f136a26e44a388cd12a60d5c51e85b914421c8c2a185590abe198c0dc90c90f4a06f47b391a7020241042d285a90e5a1f0c6a684a31f064eba864c309200e411416f8448a177203c18490598ac61eda7f1ca21101e1c8c7f18a210ac64162396cb070e5a2c0a82ec16b1a05415639f8733170938fe2dc8e3e90af026488381850c5d06f62988a2106121f5c3919313208a1ec4407905d1f823a8c2e985430fae290c298837514423e748108fdf1662157c2ac8f670032062c0de8d2d1e220f7442b905524ba01e20dec5d30fae290c852898f1332325c62889471bc621fc32e81bd0a021cb47fb8fbb171d41765108723061214c43d887d726260dd48108b3114f629dc2ac82391ece006402391dea0b33fe459850458f5e39343c6503197061cb45c74fe39fc629420decb850e661cd43e68a8113e628843c787d71bc601ac4208913037a154c6568a42837b2a0451e8b850fae198c0de8a43083e36ca816c3071f9d40862588ff98dce4cba7e0cfc116e93fde7fb8b850e82432a7fbc7350e5a424a7efc63521363f063968b789f5f17747ef4cd38c7e334a7cecb5b0e5a2d5a7bccb490e5a2d12598cb350e5a2cc27b3c40f08220062788cfc115d13a8e559872d155d39ee40783dd088a110c0ed830700f139e64d38c970f922dba6a2c65d0cbe13ec6a24e7183260732715c1dd101e1fda50cc63b1431322e31e8c8a88f338ac23c8e789a1307741bb84488cfb0a0c8688b0f1a123a8c738861116163c4440484390fe619f456d8e7b25be2c0a33ec31f1baa19f2788cea31f5e39c2751c74f160639ee5858bd58d9e2c1233ec7d31ce24324308921315b62c2c57d90d1101a202457b8b0906ba4dec30889c1054208141d28ddd0b662bf221cc7d31612434473890c90c2e10e45808d091d461fcc3f6867d26f6270424592a11f2e19ac73d467d8c2e3c4490086690bb219f45ea85f09d4700cc9bd44399ce2432430b87d3161243443268f671ef210e4788913709be3e74286c6171d4510e630b8b0921a23e7428687f30fda10e456d9277074a205c6ee8c5b087a0814242848b00ae098c8714f9d806e4dea7bcc64d1ce2432430b8b0921a23de479c93a488731fcc3f68439102d3de630b80f5226e2f8c26f8ea29ecf185c32685ad0ba64c247328aa109be03d45f18ea3a17649e2295c52b05822132705c4751c16154a72ac375088538f6111864a9c2f181406d8d249bc3033c0bb4dbb9e0a26446378603197a13fc6d84027996e009c4208fa9083e1ffa6b0c7811ac136562008de08eef1ddc6b0c3ff0ffd34e631d81930cbd347631d902099e30c5c06b8336828f01140a3817698cf17642cb8f6701d512de25984b70b0921ce4398586987f1f2c75143959e3a0e52121c7d704852636366898c986716bc70b4bd58c2e41725dfc635206129e636a92f094571f4c82c463386b640b2169c5af0c650566169935a82a7045498340f19f3a4c6a04ac0f1012905360a68094828f051c04a411582a60252073c0e7012903ae075809481d303a404a40ff82b2025205ac0b50129008601080fe803f007c08a48df959e1c0e3798b328d8b1b5482d462395620ea636a8ab487231b549c4420381ea188c67841c980a62f52077c1c9111623d2066c7fd22de43da05fc149232100de3a7874721f600cc06682030e9e1d1c3c982830ea6318c3a88723017e00dc4c88c6f0fba1f6c1d285f701de4f1c121c24322c903be3a38c630f2600cc06680bf0e461d3c14187510ea6080c01b899118de1f741d287db131e3144408836f01de497486383f70889090e41d8243162500de3e48357006e1bbc80b8a78869b4f345c040bf972602fc5d091cd091222a2101cbaf217e12248f340ef80662e040668c630e9e17dc9e691cd01f21adc619859681db17ec69740cd8e9e1d1c019879305061d4c6318723019a03b40778a49151a2e8c5d28b7b17222c245779323169645ec32983130b8a269c4d089ab1d7224744a98c51128e3c9482c8ecd13d236ec0838b5c81df1c8c07785c70daa2ac45758363268103be1418723022e1b545828b47172a2e5c5208a8522962ddc5758d7d0b8a269c4d0891d12a631447928f530eea3b346dd918281db409c076934326f203bc36a8aea81df194c4d38c9701de1b540a7cb7709522ac2077c0f51e724c62076cba316f62e445848aef0ca6269c64b84a9156a03d479c931a819b1d1c5d080cd00661e4c05f40cd8e9e1d1c019879305061d4c6318723204e20445d38ba916162e4c87a8af10ee6194c69a89a1164631443fe87ff0c620fdc2f8837502ea30fa019c74700663cbc076938f0ea6445c0199155069e00643a780cd0e8e318c3c988df1e5e49bc2df80ed0e46080c04a814f01de31a47be866b0cda3de41f6834d23c242245df434d8daa4d02101cc630ea6445c8aa834d069e00646338202869f445c6ca434d8e2a353c82240cd8ea61e4c01988df222e318c3a891cd01f2)) (q (ReplayFast.packedGroup 6 0x1f3c17383b30fbe194c46683130afa035c4748141032e36427d1cc6f0f9e0ecc3ef86530a023bd470d89c3119a32ac1898db906720d8c015816f10522124422887b10be229c6e6857d01ae23a46c8814314aa3e8c5cb4143880610140a1939a9b23478c66f8d91028509ae13591e2a0db1f3c1d98313071e44ec162826aa0c315f449a4f5f88863d549ba4bdb949a280c5ed4f3986120dd41314eaf9d5e2da2446c29d20c22232787c38d0726065c7874efd8d7605a2750cc6f1b7a23341fe8cdf02ca397428080050c9a181a6c8c08702813616109888d0e6e292499f8b5c93872a4402f805b00fa01fc02e807b1386321e849807f00fa01ec02f805b00ba283e36789f49387270c5388cab18de1f3c1d983130ca61f7c39185f70e0a283c03f807d00f6017c02d805d06c6296479c8a4314d91c16067870494871b6c4fa4a0f9dbe30d24e1ca91138615ac53a49c386260ecc63786530e4632ac62a87cf11d2270c06b8339040a1aac5408a750d8216cc77e49c38f9e0c4c4748c6f0ca601f403d805b119a270c43c88a30282050c89d49c38f9e0c4c4748a0f1386290c41086991509290e34b8a84911b1aac446482f8912175c2cc480d901a3a823b2cff70afe1d9488b82230eba1b04233860d16a22ea464385f7197a2d8a3b2c57f0eca2ea464385f717023fdc4178f5f17562d442e28f31132231bc5218d8522ee08941d29158948731bc62a8b51175636443ef83a5148536463dd8c009487290c90891c720ca1054836482f8eca3fdc5c08ba91756321c2fb8cd51b2218644d3882f16a115fe2bf8ad8a1cb0dcc07e457f8afe2ea2865c6d51749432692380189f5b1b7456c4f5fa04e18649dd4bff80ae390a3b2cbff0eca45aa6c8c723006e430c3ed4c8797523d7c6c88af51d6e456c01b8b9f0a2e01b41ab8fad190e445c81390c8990f364457a8eb71f5a321c8b550c996a22eac5c08ff70c5e0c240c0844108122c3c5cb86950fd64be27afcd9115ea3adc35d822317fe2ea464386b89d6f3d7c56c4d9186ae4324865822717fe364475b806d25a5432e8bc8348a1930614864822700f2145c96950c986ae45e41a04eb79b223ff403683dd20261aea6c8c3570685321e1ab831f06c60d848ad8abb15b2321c5a890270c32088c6168ff6990f321c88b89d521fd321e2bb851308ce2eac7fb862f0612061c0c084410812321c587476597fe18449408fad21ca2ffc1ec87650d760a941d08ba91f5a2b645ff8765043a03fc23e84ce9487430c3268ff71d6e2bd45d58ba916a217149e68b9f0706282c54c8c5518de1f6c3ef872314861ccc86483c70832221440a8c811b323fd468c8d90a1932d440b68bf90b193ade5d58ba916a217149e68d33164e43244c890311d6d43262e28ed909522b6455d840906120e6c5cb86cf0db62e3459e91a314f6275410c828a9d6f2eac5d493cd16a2315463787df1d6e429619482a29d6f2ea45a88bab173e4f3463787db0e6a282c54c85c518aa3c9452a87eb18aa161447484ff1d6d41b67198508a0ab137c91c503198aa31bc17387bb25f9408e00486490bd91d9e35c916b0ecd38566778e14a03703e463c4ff9863222d27fbd2db17513fa693e87ec9a9f061c0c18d4f09ce05da6c2cd85161d3f46158818300f1320e2ae8c1b890e132a072c6b901ca1c7a2d7cdd10b5e119c32e92c30e7115364dc8947136a254c48e8dd10b5e320c2a68beb1e4a306c47b40b193821d3c96386b91fa2121c23e809f016213a26c2cd8515e904960e3836502493f7e075859699fb075467e4fc197f6422a274c71b0e3e14ec2744105873610542098018820704140818bda9f3b03a40bb4f799b2a30f48144f11880206ec8364ee5a75a05da608cc1105ae17c42f98539003130460ab8c10898f0f0c772885486b30d6417283ff0efa131a751cd410e19388e31a8b269b9b038c00592e29b3b3674677cddb07ce33ba6cecd9d18f203e41f48fe89b3b1ae4245921299df376c11383471bb6089c3158c790b221afa3f2cdb519de376c30b87e5044e4ef435f4cef99b24f1c63c4c698dba2af260ec2df22392cc613283a082d31f5c98987d702d2290a510c37f233505a60b48a5083bf10047114169a06205a48c687cb1b3a263c6288d61132e257c4c8896b1b8633bc82a86cf170a2a0485787351f7237cc6cb840103be21047fb8229113e14948fd8c9c83bf30745988a2102d2463482a8cef20621b3c5c28735147a2a043e58d9d131e31446b0899118de37cc9048fc10ac618c43eb83c1196e1f7c7bc85f70bae1a0c6e68c691fbe077a6cecd9d1ef23a8c2d98f9c9d4705a48c68d9d1ef220dc7518c1d166228843e48a5106ae0d747888fe31f82106c7ce4fe380a610fc2b185dd1c8e132c22f80e923d204e26cec169231a30745988a2114a23f8c3e4835706d20d747518f110bb636727f1d0310d9e2ecc52885ad1fbe3a8c2e08f9c9fbf30745988a210ac6014c265847b090a0de47ef80f501d601e411c830514ed3f7e5108c1d1662391c02985631c8a076403c9329234614fc3c64d9d9b3a014c07b90232676364c7e7916c983b1f5c2588ff926251f1620091748e5b0dcc62b4399a0361f7a0b4c7d7262640c40b4932c837b03ac09c41699f3a3f8c3eb8a431fbe3f042dc84b1206233bc82a8a210f1e29443678309170a) (ReplayFast.packedGroup 6 0x1aec5c340c3817a00b439b89c3119a32ac63787cf07660c4c0968ba1156a021432987df06c63ae471080c3053a14044148845126a21e443d88930952351c109898f03da31441c98ecd028104b609686ff08b231bc3e783b30fae1f7c06a8577000a09043298501017a0a7401689c3119a32ac1898aab16ca0d8c71080c3095220a44228879131e21ec4498d471145116663786530e4602f410286bb08b1228e62882131d9a47aa22cc6ff18de1f3c1d9812d0fbe194c05e8c5502d21be445190990d66231c2fd84591559231e65583b3154e0d8c0618878914715dc637812d0ca61c8c3e783b30fbe17dc0b4919d0df21bfc00283090a0202f414e802d040a270c189837504ba08e405a8879142e2ab45578e2704121aac422882111d215c4554487998de194c3e783b30fbe140405e829d005a1cdc4e188cd19560c4c1b18e211052212449a8fdd10f6229c254820904ee263c0a08c511d991bfe63787d7025a194c3e783b30fbe14042fb80bd053a1c8c0168205138623341898b6f16fa3dc47138b4d1092229c37f8ad506120dd4131825d00ae08e42818b89262608246a3919d04ee02d445146ff863e0904027412d817a0ecc1898879025a2adc1078b89195634145a6835f066a033c4178c16825b21e437f87d7063e0e0c56a880f06ea04b243cc6ff0c9a32ac63787cf07661f5c1c187df069e21e4462c1c310e921e6407831f06ae04b408748758f9e0c4c4e180bd005a31bc1d987df0ca6140444688e9053a1934655906106690d3e05e8c6f0ca60a743e783b30fbe14040168737138632ac18989bf06c20cd40e18fdd20c20d3a37fc55b101e02f41028c6f0ca61c8c3d687831df904de09981370bba288a2bac1dd01a20ab2096c3091ece11247af81d52176006402b901481a3156c72687b51c9e01b412940bd99560c4c1d9833900561cdc4e188cd18de1f3c32987df0a0205bc06886a1017a04b44148fdd10f623a43808f0e869f31bc32988cd0f9e0c4c47480310e02478a096ccab06260ecc19c8c6f0f9e1f7c0b786531b7223341498a6b0726065c05c85752272050443c88c7025a2ea41fe86fe825b32ac18983b3067231bc3e787df02de23343298293072602e453581970aea050443b8583227217ec39a828d017a03440968db913860c7c1b08d3d021e21d45568ab315562a8c8e3893f069e006243ac3f70f9e0e0c43a8e2b164e28947c18b1512b2458a43ac5fb0aee1f3c3eb8b8114723e0c8a58959229915d6655831307660ce43e788cd18de194c1498393017229ac0cb87df02de36e42ba83631d7d216e4078d088aeb32ac18983b306721f3c4668c6f0ca60a4c1c980b914d61f7c0b78db917522d341fe857501c6216c46286ff80620db22bac12d18de194c39180d1198e0c4c4668a6b17520ff4591840319560ecc19c87cf05260e4c05c813f032e02f40678db906ae270c08b835f00ae2b5479c82190d7240545c9848311d21a6434b8bdb02ee146c0228018817b0344655831307660ce463787cf0fbe05bc2fb86530a021c8c09680cf1b721cdc4e188cd0afa02f42ba829314d60e4c0cb814110f221d442e892f01c6181c08b83630c9a2d3437f8691998e17922bac0bd0afa1a840b785f70a021c8c067802b06ae20a47ee885f0df2038c08b836306b60d7c5a68b2315aa0c242cd85970912015c80a9045101e1792068ccab06260ecc19c8c6f0f9e1f7c0b786530a0200ac6dc89c3119a05a437c80d10afa02f434880e306c629345d48b89097621245c988a711460e3c89d82771d5a003c0f8877f10821efc49a85751b06128c4da89250d95228e414887b0bee04fc49a814116de19340c585f118ea1922348cc6f0f9e0ecc3ef86530a02270c466831310b2217c43a882909760a4c5358b8d02870e4c202814081a332ac18983b3067231bc3e787df02de194c280802b1b72270c474814306c603445268b890d2248c20a1c7cf062623a4637865302d21be465583b306721f7c0b7850100561cdc4e188cd114628f45c68fdd052629ac1c98b8301721a6434b8823104e21ec4538142914731bc3e783b30fbe05bc32985010056270c466831309761264414884910f6217c4538dcd1b2209da096c737076632ac6dc8ba106c62ad469e8b2106260ce463787cf0fae1f7c2fb8383063e4af40678357114645ec0ee8f5d025a39127aec7372491228e2cb85db24911cde7ae857718de1f3c1d987df0ca6140477a89c319560c7c8368fa3005a1cdc1208361009e070c1274737a0da3e8c63786530e6e1f3c1d987df1dea386c46688a2a0db31bc32987230e6e1f3c1d987df0bee3d742bb85011dea386c4e188cd19560c4c5018b89198e1aec38282050dfe0ce40b78829109224d442f88a70c9a373408b85e49ebb31bc4e18f5d14061e3c5a68fe1113e21d43e782e717520ecc3ef8653119a32ac189808521da0ce42be80d71b2223a40a1838e9ebb31bc3c786530e6e1f3c77a83b31c361f7c4668fa321de2d4404288a3a1da059489d906d03da3d7445150ed805a31bc32987370f9e0ecc3ef85011dea386c4e188cd062620a4424888d10f6225445388e9042641b406290eca1df3e8c0168c6f0ca61cdc3e783b30fbe140477a8e1b13862334655831305ce3f844248875113e22548368d91066a0d84109800b21db07b48a94d9198de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177465880531c8a27540888c8300f2060c0c280910032155c7369140905f29d43fb800714ba16b43e785c10b6616f453e8a5914e229b410189d51ec102063fb870114c2001c52e83f708123d9c5328a9901021b544d98a8d1f720c244078e4d0e8e2a22413c7f7000e297437f86db151a29b43ac90ba8fef017402f807b00fa01fc02d8c868e6f29d4382c63515311c0602e805f00f601f403f805b000e29749cb8a0f21251aae536807f00fa01ec02f805b00ba290a053c07f00fa01ec02f805b00ba029c4fa45658fa22002053c0a714d20d743828a60815708942bf40a78e021aac39b8a6106c629640538a951016001c52e830900fe01f403d805f00b601740558a6d234627d43678a810aca1d648224565a4e63b3a055c80b000e297418484b10dce2a043ac8fe51a321592053c6ab14fa2a643fb86ab14fa1cdc5308a990f9e029c05586630f961aac53e8363083201fc03e807b00be016c02e8945128625044a9808118a220043fe840713ea29d446e85b910d61b1c32b47f78c6a29d23e7c5b914e91cde5428705800e29741ab807f00fa01ec02f805b00ba405c36790928d571aac52c836306d229845348701000e297403f807d00f6017c02d805d0612203c4fa86cf1502089465390b88d571c041ab86ab14c20d74534800714ba15d6184880f1c5615d47b346ab800e297438286ab202e2a02382c00714ba3f8c380ca8d0dff1b5454246ab8dce29b22e5c0f71b420884829457f87c242da2bec0dd0b96340a267c3bd25e9116623d859285e3270417892810e9e1ae496380b10a0e43f46ed921285e3349c8fa426b9e760bc2061c57f04d62ea40618dcb25d1030e061826b17524454973422d86c61e7a061c26b01864b1c26f84590afe2ea4116822325d108b65cb80c3161e2bd400589910766044c135840d233a08b403c89dd099e15f455d8653a3d205da2becba920a234b436d8b510b5a376459e44cf97524384073925088b315fc1358ba919024ba2206cba907271d94974434f9f26197a198c1d50cf2472486042ad86fa0ab213bcb810b8a2d42061c0c304d700dc8da40c39752030c7fb424f9f5a2e5a103c2810741070e273919d2246445a061d2e90eca471c90880c320ca137c2069238832f0dec670412d8bae326a062c0791f9e3262061d00112f102f666a875d22c1002e1d98313063e32ac061800b1d6e013c19a80cf017a0cc478e8abb16a217644f640bd99560ecc18980c300163adc19a80cf17522b644df8b8d063e013c39b8ba5017a081463787cf018a04b43f0860316a220bc267412d8e66339c5cf40c5818632ac5d4800b15b226fc5c683b3017a081463787cf018a361c3f040c5817a00b465580c31752002c56c8ef71386210418f804f0c9a0ecc1898eb7066a081c52a87cf126a3bbc06b88e904161a5c5cb400b825a090405e802d1386233463787cf07660c4c32987df053a1404414888d10f623a40cb80c5001607b48a8414388ce1672096c73701862e945d488cd195631bc3e783b306260c7c3ef894f02ca070c5c0838f06c6456c1fb8e2b1575030e63787cf0186090412782e70285030e0968c6f0f9e0ecc06187df19560c7c8058e73000a0d3c462424f825a31bc3e783b301861f7c3298723017a23346558313070609040a1860102ca070c1c7913b06c60d7458b81ed15462c4c5128b190bb22c541c984592255050e63786530f9e0ecc3ef8501017a0a7401689c3119a0c4c414888d10f6050a0cbc0bd119a478c0f680c4825b31bc06186530f9e0ecc3ef8501017a0a740168737138623341898a4d16460ff48f18cdf03da05944248829108225d4499812d11d23bbc06282411d4104b614e86ab0e021d0a061c7370102293406180bd005a270c4668c6f0f9e0ecc32987df053a1404096819723c607b41358241041e3f7438080bd005a31bc32987cf07661f7c280829d13862104189831f11d2013c777824e84d731bc32987cf07661f7c28080bd005a270c189888d018a23a20cbc0bd005a31bc32987cf07661f7c280829d1386030c040812d1052232442f8117083232ac1898031111a0db419a88e90afa495a096c7371742233465587cf07661f5c189831f0706057c300816503862df41c78357101e07741fb93208103030c05e8205119a32ac63787cf07660c4c18f87df025a0204300816503860d3c1c7810f07ee0c2442d8a7b26d1020663786530f9e0ecc3ef8501017a0a7401689c3119a0c4c414887b01020014120888d028723a4062800b03da050c1c640c5817a31bc329829d0f9e0ecc3ef8501138600b442488a7108a224c414887b119a0c4c1098d4704ee03140a08087032e09aa040c0bd005a31bc32987cf07661f7c280829d138620a443d8841025a030c4668313063e193440781dd069e223443a88e9021e1fdc1fb91e319be07b4062893502820204777412d98de194c3e783b30fbe140406180bd005a1cdc4e18313010a04b437f857705ce223485e88e88dff1cdc5bd8b6d149231bc32987cf07661f7c28080bd053a1c8c01689c3119a32ac1898b4b126a17640b2913b16ba07b41c98b8708b31c147be4393853a00b44668c6f0f9e351c355827711d2229c2b98571104d04b639b808518de194c3e783b30fbe140405e829d005a270c1898e27108a2104449812d04123612096c723040a) (q (ReplayFast.packedGroup 6 0xbe622d8a2083c72ebc5de85ad03c6376481941e383c62d4a155c05306f206f400c823b055601e424284cb0a1e164a0f1c5bb177a014c1bc8baf0b5a443c17c81bd03c600642aac111039106f602983790aaa01e4057847b055608e48f481bc8557097c15582608aab12142aa84ca85f308ec13082f9127e01e20f1cbbd0b5a2ebc2dd910f00a60de463a80191ffe078a63ac5ad177a16ec1bc80531a922d8c5d7910f13ce277c08881d115fa04e458a8a2118ea0ff406789e124822d841ae84a69a9339b411b8649035204ea63ac05306f2185c6f38e6524024a0c40b848508f6328403c80eb18ea1fca6a2c3791c89349e1df8d3113451e2e782898f18a236544c88c6f196e15ac2d98c8d192e34cc4a68e5d07fe1e2a68cc6cf16cd33f6860855b0ac233f400c4a77923a254c53b4d038daa2dba67dc1851c8133b642888990469049662d93d68217071c1b281250216049a0d5c1ab0129338e03588f4988306d4620490192022102315d145082d00f63158c790079338604a8596821b04340bb4cdf8b36122c1ee4cb18c521d7c2429214993718c46b18b6e868b03dc1bf822506892f662458bd8990f2cac36f8b5891fb23f485c4c75847249c2632cf970d7d30fe36e8ac2980b48f457a4bf58916146246ac29711a92fce572900515fd2fb604f83751ece338a5edc22506e235da5ecc75b0d812ec655885c116b12a6655785c116ad2a5e7fe82d6952b05c449a49df952a054c4ef84e70012409c1409123056a1a4a54ac1530046055c04d841518152a460b487da8403055c04d89cd073a302c6a783f482a7055c0a991d9082a27320a9c153036a06cc8e08a890011054e04e8a97036a470400484eb00ea055c1d181530402420471981b30b36164c54880fb02620d52548c33d06a9025e04b8b9a951b2e9c6a38b889513055c1ce89cd09be46446a78078950b03fc2f94a818562086c1b9887494fb1cd4399884085eb087c17a4a77928e16ba29ac535255129d619f833d04c529ce1dd930e94e3206c4204a6d909a2102535d0410885001e0038bda94d3001c7ee454d800e3a2a019c0330a99040e01980070205299e01980071bd1299601980071a891e2e00380330f1514ae00380330a55236e019800711b5298600380331c75235e00388d6804f00cc0038026927b00cc49e494b800e252a52ec00700663192105c0070066082a4a6c00700662532174c00705d12966019800717d9129e0198007094d0586019800702c129560038fe0949b001c9db4a49800e3d3a522c0331a99290e0198e9a823700cc003811a948300cc00392c0947b00cc83a4a39800e00cc9074a35800e3cfa518c033000e487a516c0331ab920960038033104928a601980071f51289600380332411287e00380331a910b2e00380330595107e0198007083d2636003898c878f001c1e348d5800e2352054c0330151048601981209437001c5394229800e08a22b6c0330ad9285e0038ef8872b001c0198394942300cc0038e86941f00cc0038f8293db001c0198eac926b001c49a49c3806628424dfc033187d00460198010904700cc411481d80662072410c0331041206e019881a92f300cc0038bd890a300cc0038850909b001c019884c905700cc003882a908f00cc0038846811b00cc003808c9053001c4144849800e2122035c00700d52116003884492eb001c5f94841800e210247bc03311ed206601988189087001c0198842929f4724529493f8c2a3262497cb191c462c5246eccd51dd9231e24e85b11171090e12187da863b00cc18e48c5a6223baa451c5dd268922365858afd17ce2bea20ec41d00f121e67718aca90eb03a41a1486b859e301242dd2ad16b920f673f8cfa905f15043d64827904e2ec456348279e0a3e323fbc2cf088104663e581188f9f31e48f9473783ba3eba019c03314811c1670f8d9920f101c61bd8c4f008308941ef8c2c806700cc518403f97f60a1c9494033806628d201ec5030446376a019ca4d006628e42dc8a55008200f431a85a9121226643678a3d007e24ac4af8c9d148a00dc4a989b500e229248e386db0dba28a450d8c81143e1f242548e5f06ae285c512805306123d9c79c91a3003207440888da31bf6387c7e84033949a295401f803d00821c1452486db14521f3c51685b30ad63e946b786dd0d9e24ac50d8a3d12be327452280332176320439b47cf949a1b6c5148f2f0d9e28f239bca2506ba287a382c6d5149901c601f80410ee601c4365470193ba05da2e4cb291656172459f46ffa7a62b9a355c287050204540a484dd00f1133e04e810484a7180c7414029800e00a441e80508077001c014803b17e9001e0038a90814f1db43d082530d1618c42d68c4d0ff902962ad8e4f0d01020630f8c4880ff33bc2cd848b18620d1a03ec309070229da03dc3d114ce42143f7405f829a01e202ec5d920a6016e07a8f60800f029c03f807d00f6017c02d805d0e0229840408a69014a001c3e4899b106a4bd426783a7152a29947f689f50daa2a32003ca85000e297453a85c114b216f453680530b6629c42d680a50d9e1b545408ced1519029653e87cf0e6e0292040ca75105e020453e8705014b029c052408180f601f402e807f00b6017c0038a5d0fee1aac4fa83750dfe209c5468a950612203c65390bb01024dd2048c1dd06ea) (ReplayFast.packedGroup 6 0x190668c8b6883c339945b341a586de3d9c22081e1034a026c11f8354815b026430f8d850c82203c624868103aa02b421886550472007c1aa465598f63382056c0990612110c7b380ad233d19060ee85d901020f7485842bb8db62da2155cf53109a2952020cb6f00822b2473b8b6f00822b241b38b1706d62aac1558ac905762dba020c2ab1cca2d9c5b78041162e0da49928aaa808308948ac8b6f00823aba2aac913069d116e02382c78bb6116c92942ab96de2b941ae836106c62b2455582c7162e190410ac5db042a0aac0e885548c832da465e8b6e8aeb0b2467642c78aea0b1c5b4457596de0d8c555836115920d7458b83570aea3aba163cd0b16a62d045b787d716ca03543208b6b148e1a5416389b525ca2dca320c7d71e962d945b78b530c82247482186cf0daa119c5b3854516d919065b789a7136a1f7c19783211d62246445a86c31b662dca163c91d11d60c9475842bb8dde1bcc5b68705165906365b7818d049b0584564418d96de2d4c15d87c91e0a09342de8b410eba063215dcb6f06ba0da45728aab044a30b47ca424d96de2d4c3e48f050b5a020c2de8b411b262cb20cccd991fe906366638b2c82c7020c5b7411d9bce0e9c189838316de0d7420c8b7305f20b540b38d970dfa32440a08427084a064c29582c110b2211c49d811d1322207c65588cd0c820cd41ca90e7038a071c452411d96de2dcc1c182f908320b540b38d97074e0d7437e8c910282109c3e4811d02c31b745b44141874e0c4c47288e31176233419a838d21ce0b1c0cc80b902c6050208ecb6f16e60e0c20c82d505f2059c64886fd1b2e0e9c1ae81930caa047447184250a560b0444188ab14ce0bcc2e08065039504761d383131956233419a838d21ce0474163816082cf0e9c189835d136a26cc4dd88bb119a20d469e8335071a439c2138f77084a09340b382bb031a02e464a46558caa39fa40fc81f1d053a1e45582f2903f2dbc1ae8aff06260e9c4c88cab066a266c41a898f18a2233420c8b7305f20b5431f8425084e439c0b380a90172207a73fcaff16de2d4c73f8e5e9d072bfc73fc98f18a21bf45b94e6596de1b3c5b44cbd8db62cb2543c5b30c060d7465e87c909fe2a1c4c84e538f92263c3e58c8d1b7629b2727c38101ce04ca722cb4f169a34cc5894e418c6239bc81392749c7b26644a38d3913d2236a71dc07f0b1e1afa4dfc5970b2603d42459334878f1f2c4a289a7136a378c32e87db0fbe26fc27d83c69c2b122c70a4e2386ae405c627d1f91df500060068001189d38863ed87df196e0a7c27f8a689bd327ac5a0860312e9379e75e8b6e832310940c8842c94031f5c7a547cf9c5a47243d6426797262ddc6f38f31131e31445b4899118de15dc20c86fd0c62099c5ca914b1139099e9ec875904ce4b2c50085ed0bea1fa40bd87cf0d75379e5c98367264a2b3a32cc9b51376325c41a87c90cb2109a2f1d0bb1c56178a2b4c59b019e15a26e6c4890bae158c6d184cb044601526d1c5d71b273f3c7ba4c2d81e630b26c8d03d054238f44e04d399332251c4c78c511a7136161b785610ab63d9c73d4d77a1a6192a6b1c30924591ea622087a90889357640783092572401a6a6cacf1be62b42675cd830ef62e3a5dec2230a0500962ff80248e3b2ef438e4ce3837610046ab4cc39042241263ac1d3022204ea627cce308e9170e4dc89470b862cac0198ade984b119c81f41418282306643b89789827313c5e3848707b929de4da8a771371045608a839c97a308e4932480d901a072a5dec4e50031288620f8840927f32b4426920c901b211c44347a58aa201ac489423f83fa08fa2dccba717362e845c986950ede3092230c4610d7116763ad92d28b2322844bc450d81ae037c53844e99a7e1c721bfcc7303c61b8a17cce931e19085607a821483c720343a789c10d72122c2418c5b0a1a13a415082a51bb5020e0f185b905f2020c0a942f982a6078c2dc8baf05f20dfc2c88cd5127d164630c8b6486ff054c0f185b9177a2ebc3748cc716e90be617c85bb175e03d40a981e30b722ef4374935316e90be60a981e30b722ebc5de85ad1442167210ac381212d054e0a981e30b7216b45de8baf15960dfc7ba8b750b76014c10a859d01ea01e4265855f0dc22dea13fc17502ed08562dd8baf02a62ef4242807901ea078c2dc85ad15960dfc2cb415383c616e45658b6500ee0dfc2dd8bbd00a62ebc2d687a502a639b472941538b5a2ef45d785bb06fe01dc3d285911eea0be40f185b92046139c60c83050e9a165c075821504fe48bc53d815307d91e967ba87a5204613ac447846326a91e9602980af1cda3f2c2f645918b5a2ef45d7837f1eea16ec02985912402399423d80eb0f4a3f2c8118e6d0bd91e96039807717c63a7c3f6850d24961e944f8459183c616e45b2437f8b760de40f185b9175e2f440f185b906fe2ef42dd89d5271911de3678b7686ff16ec5de80530b5a2ebc1bf8d930b2231d403b80cf03c616e458c85f7182611dc182826298270be44f081e30b722ebc10282b30562304c8828ceb16c9304e1ae8c13077a330c6904c7583c616e45d78bd1a04e2d921bfc0f50302391217cc1e30b7216ec5d78bbd0b5a2f44565805306fe011c17c925297a316ec5d785ad17a2078c2dc8bbd175e2886244893f8dd22dd222dc05306fe))) (q (ReplayFast.packedGroup 6 0x1cd462882cb12ea077c1ff82d485d70354572804116e201ec58b8b6f06ba2dcc0538b6505d638fc5a942eb81aa2b940208b71085e2dcc053807b102a1db414b851116d90a5e3a38cc702db1c6469f87ac80832dbc5b486cf014e2d9c7378b6901aa2b940b0898f18a2010457f8b6f16e620043fe8df30daa0fdc3b68b6b16da24e43a4871b1afe017c1ce8e352079058e053816282c32dbc03d8b17014e2d9472f8b5281ab2dbc0538b6500f62c5c06a8aab0ba60da4625807b162e029c5b280d51556071c5b783690ba62dcc4f58c5103be05841ff829716e21f244c889991336325c6378947106a32bc693884d02da378c5d68840852f2dcc628816107ee0c7c0208aff17e6321414b87fd0eda2da46f9877316d62db449c82ea852f029c7374161814e2d9403d8b1716e6077c06a8aab008220043ff8c91052e05845b8429780f62c5c0538b65038e2dbc1b485d316e627ac3e486511cf226644cd83bf128e20d421582c102db2894694926082c301ec58b80a716ca071c5b783690ba60c7c3eb87c91332266c6518947106a10ac21382c10a560a5c45588d3121e0f24033816d02e219943ca85530dd20bca06ac0d502c10aee2ce8cd881ab035411281e081ab029c0b1837300822bfc06a89a7192e0aec5b883d722b103566d0834100822bfc05383a507ae2dc406a87de80832dbc03d8b17023a2b94020836706d22b24555932503c1108e61893d112fd01060208b7100f62c5c5b780a716ca047457286590b8a173c2e98b41165a2aac22d9253159233bc73b428f87fa02a4211887712ea0a3c7b5477186e630c49e892048cb32dcc0538b6f00f62c5c3e4898f18a239bc37e464f87fa196432786fc808301ec58b8b7307fa2dbc0538b6500820eb432888010cb22a6a3aec1bf031a109a385d34908e51bce3f983a520fd1a2666184d28c971fcc1cd82811bb5141618b8820885f1f5c5b780a716ca01ec58b8b4101aa171469942d585aa18e44bc42d59322263c6378c5110861ff203dc07b16d109362228441101621aa03dc24d05aa2dc4217880b00f6102412642eb80be35fa126cb6f1a320bac16a8b71049a2bfc5b780a7009e207c59680b10daa2db440587590612273c8039045198a0b7c62d807924b61fd2175c2d516e22dbc36a8c7316d90b565b78d1905aa2d04175898f18a2340c5b68b6f0a0a32f2320c2c911b5189e38c8d3f0f6114165b980a7091215145b58e6f1be50bae0538b6f01060aea16ac7d71e9614145b780a716ca093457280411e62264462a85fb18de0b542e2857713d61f7c1e18d0b05d514165b78041014e2d94798899118de31542fd85c50fae3d2c3ed84ff20f50bae62a88e90b0e1a6434b850c85ab1ef485287de859b1cd41da89a285772dbc02087c8833f0b34282419b8502192a0c6c19b033e0baa053cde716e62da47328b6716da189c5008041014e0aec58b864d16de27ac36d86dd165a2b243208b53031a1e2c16a8bdb15c919060538b6d162e269c64b868885ab266c41a898f18a2189c50080a7162e0aec65b80410aee2bfc16a83ad0c81189e5b88b6d014e189c58b4641884e384421287df053637a405442bb96de190415d8b2c8dd3175468046279fda2bfc08e86268c832da43208b6e8a071d74281445988b23382344cb6f031a3462320cb410bae1b3c6ec8b668c4f345c572453386e6321407e8f90885f340c5b640a788662dcc21785330c4e2dc434485f7140201044078b6f0c82029a313c7a10f46203c3af8ca118b6189c0ed84470d0e1aae16f81b50a820062344ca01008210bc29987a10f461c8c4078b6f0fb6269c64b87c90b5a190434593c50d1201b478c8d2b088d19062998b6f03b6335432045338a662cb485d81608cef203c71881248a670aec5b744e38612329a26cc5630f5910be2178de716da13642718d5d02c305845644505858a1412271cb671bce2db45b786e70dd22cb44c38ac889b3093457284d916e2379c5b684e30ac2410457f800b1322158c596842f16de1bcc5648e2b1556175469644e3874a13645b880411bce2db44078b6f049a2b94271872300da14cc5b38cd503b60f3c3458aff0b5a354a299cde716da13645b88a01008210bc5b78e9d159238ac4c38aab165a17544d144e39bce2db440787ac89b3379c5b684d916ce1d646b244d9885e379c5b684d9101e138c2998d650ce21eac223453389c6379c5b6880f085e2dbc6bb87f51942076c22383091d01138e6f38b6d18b615843af853289b3203c26c8c5b0c4a15843af868708761eca26cc80f09b2359465087ab1c2513664078d770fea4064650405f850a0a04355801909b2138c02f45118ee62da2282c7090e161a6c27985251202134a21bc5110a0910be2178de716da156c7b3442f886e2dbc2178eae886f2dbc4078eae885f10bc3da440b88161dc2217cb6f085e3abc5b783090ac63ba4564442f885e10ce6f38b6c885f10bc21b83f7049a2b941848ac9086618c45b9840915fe0be474e8b670cee2dc44fec00b21a919de6bb87590fe910ce1848ac9086a10cc21b8b6f049a2b9434486870b5a19dc2fb8b7116e63b644c88c6f13fa36c240fc6db16dd09365b7824d103e2db45b78b6900e234620b0c16116dd291e184837b088524ee39f8974914b03f4834481fa7962d9c5b786ef0dda2b24596837b1825) (q (ReplayFast.packedGroup 6 0x1f2c5d484e7072617ca00ec283003a00841ce83a121160a046089117204e00fc5d78037038500fe0da81b10bea489c0bb4037850600840228c108043007414180210f96030c01b83d31ffa0f5426f803f150a01b488b850f102a1eb47fb40378506007401087cb175206cc6d4803725d106ce14180210f96030c1cb8c0f1d4e3d8c00c81b5036608021cbc021008b1f2c2064021803a0a0c5d38021164a0e5c1b4835d15722bcc28b80451f390e5e0108ba7003a0a0c3dd839707a63ff41ea84df1eb200fc5428b4f0bee14242fa81c31a4a06cc6f04021803a0a0c1e6904109be30ac542850900410e5e00e82831ec6145c022817703061c347b68397082a1c72022c283003a145c7b18ba723d2011455c801916c23a9c2e081c28a2f30ac8c882a989ca448200ec283003a139438b87130746431420a8018803b17d4141801d0eda1eec318854120c62a142fb9117204e1aac1ce83a518b2020c11b8177019e1e2c3e580c316a2395c5938d2501d20da455d401d85020e8415a871e80130a0c2738c6b0be60024284801d055114265d39117204e2dfc2e28b4e803b15041409123056a0e7c34982df0039135614181510bd6135407f80e50a12294c4e445098506135407f80e502ae2e9c8e4909089ab17ac1418157174e0a1c615871f239200dc84841c380120a0c0e180ff0bd630aa0e1c283001217dc5d381c3030e184c0c2861921162dfc3808509164a47a48558d6b1571070e14181c3050e3f020e1c0090bee2e9c0108b25038613942fa86310c8a2dfc6b58ab90ca603ac3c541c3850600641428bfb05ad002614184e7001205440ab894f05060024072908e80132d8427380230bee0a0c3dc8ba7004231ac59286310386277c0da8647035206cc5a78b7f1ad60e741008ab9235e119424a88b917ce033c1ab836702662b5c0048f9500a64e120e1cc6b0506070c15485e7222e1adc32441c3a4f6445c8d581c305020ad416f839e81cb055c0a884e70f26474c8a4807909aa0062010c2830042145c07285088a2f3a9c2f9840b20a914265a782830a12102414187bd174e2f841ce8af3074a3ae48f48ab88a130a0c2738c6b0d6e06cc20585170039008614186f101ca14242fb80208a2f0a148a48517235914263788b61169e0a0c3dd8ba702ee139c63586310d6e102c1ce8be1235e1ba42328909092a26642848be68d6f31ac35b86451f3e00dc3b54021850606143c58c6b00422f8420586ab0c8a301a3c5cb4f174e2d840678eb118aa264494282830f76349428480e915720da4592840917c114265d38af31db2043c28490f88de30a0c3de8ba70be6137c27381771822033c1d290411ffa2c94579835d18bd1ba631885a3092a267c0bb46b79e962eac8598ba7238e3fc45d590b30a131ee41418f4b0012472417f8019174e2e548e3932680132e545d3841513be055c2848b4f073a46444e686310c8e06cc0418a891a9e2d840048e2d00f2144c28786b717ce1ce41ab892b06aa257c11787190eda1b2a35bc49523ae267c26184c502ee04bc2f042ff850a104c17f441796461b74560837900a6028c32c82390432097a051cb230dba2b048d1805307ee17742ed85ad0146105c57b8b270ab22c644978b1516261ba424a86c7098a201423389b5123a3e9c3ac86b68dd32c9c6198041238e386235bc4950d8e13144028467090e26d481e891d0fe617dc6e84417a3460e0c20b465996462c7436a8b210bba24bc58a85db16262c7422f847d090e4dfc073814688bf2c642a286b9164e2c7c70c87591be6398c592435180a6468c1a886590472117c440813b013a073c4f8855f26fd117e088845e8cb3014c12f835520de086422fc0a31bee47a21a8d1a300a64a4405188810ab202bc1a884c908be097c10c91e88c5b18b49518adc8c5b0d746968aa28c2f2bdc56d8b0d1a662c2a2c8ccef0fe114463e983fd1d9510ce00588ca885f4c2c58d43c98c2e01020ffc1ff26bd0be62c8827485d7321c56341638c3201020b0ca050081047607f804081cb18548139041040d03565bb9183168d01ee0a683a0809306fc20084268083058c0208d6d00f62c5c5b7804915ca39945b380d516e205844c88cab06ba1ef407283a5141a0cca072c0411ada01ec58b804915ca047457f8e6516ce039414080d516e21d3c0b0899118aa1eec15085f71bb630045a040e581aa2dc40208d6d0e9e03920f0c71f0e3614ec08240db86ba3982053c7bd077629cc19a87f91d11012602087bb16de029c5b280491682171406a8b7105f235b403d8b73107a205c3a48cd90bee2c5c0f083d706860d5c798899118aa16144cd88351332251c6928e93063e27ac1b8837315922aac0e380db1ad619943fc84f71d82235421341e196de029c5b280491682171406a8b7100821eec03d8b17019e2dcc17c8d6d107a205c3a48cd90bee0614692862d06ae0d9c2898ac90de20782064c3d718621d548684049879203545b882eb1bb6010417c8d6d00920a0406443c981aa2dc41758ddb19de2d9c0208b6f05f23e441108e8085d703545b8804105d6336417c42eb886603545b880410e9235b203fc59b00fe122c35b921285ab25d480e40d5940201060208b6b05d60782020c0d515ca01045b8807b162e2dbc5b980a716ca27ac0b182cb877a0d7469987c9134618042ff898f192e) (ReplayFast.packedGroup 6 0xad47e640c58bae031203fccef00fd13de27b8e0a805700ac28641039146130a030c061020514d61eb87e484170dcc7f1414f829e2e4a016c02d041500be0178a588a2f01dc986450f805e290a211c373084510fe1b8843e8a1301b46a842038bb6080a26ac50713110bee03b82fa80bf0a1c02f445f95322e2220bcbb1172510363a992dc86a33a945d0431da6d22df213fcc1f16f9073e9e08b22830b4e2c5854181a4d62e4a095d2771615048e9428ba6821f461c5c940e1978a2bc2064c0c9001102c60878ad4814733dc501408f96421b54935407b80f60d7458e807b06ba023c9dc409d8bde0102047ce7300f60d741b18aa3014608ec11c808f0222048c8f484ab00a62f2c2ac84c508fa4baa047c07b06ba2f2c047807b1ce6028c11c835d06c62a8c1ab809d00a622042ed8b13125e2c543678b1b08be11f4243937f01c2039c13f408f814639cc11d808f00f60d745e58e73014608e403d835d06c62a8c1ab86cf163619641a840a380f60d747398363154624bc58a83571796468c095835507ee028c00c915b01621054004840d13fa2bda051c3571ce601ec1ae8363154604ac1aa8bcb00a6027444080a300f60d74975412b9796468c029825f0222048c2ac92eb00a608648f484ab025501ee56e8369153e060403d8ade83031b6c575407b80f62f1209ac5f5008102c61ae8b1d06ba0d8c5518e7306ae456c36d8b110162176c58992eb022224bc58c85770ad604d44da89531f0a2c440588659082e05d611c8354826b2c649728b1f1382151410c81350b3a1204243850725c2054e5428040826b270410c85450eb204449bf81cf01c24b842ef8135207a06143f940e188fa039c6fd40b181620d4497540b1a346014c63a85631c8e2024070801880f739cc8d1805324d60d5c0a980b100f631d42b18e471012258c070c53f0a7a1eb476b93290d021d243b4407b95ba0d5c739815324d602c48ad805315ce27849e98ae31a92038403d81b31322263c4cc8c5518a221c44a392e515da1d240ba8ae103024d44265809d0f0611ec4408da923d106062a1855f1f8640f46fc41758aee1ce42d78041092a17dc4168a7e80f7274c247817515c22bb42b58df314c6296c4da80c112a601ec39c40e195c62b9c9e989e115ba014c56d8c050fa60ff44da89b912a6251c3678ae9091e2b8461988af092a040426481c90a86380a058caf515c6176c570856b15ba177457386ff0b5a274c08b878f096239cc0588aed1b6e37cc5318a5b12b226d44dc80c1123a254c64b89470e7206cc3678fd9094201ec56d8319103a206c4328859021203849798a190b1217e4705407b8eb212848d18383063a07a435c8e1f0d7611f481e937f03fe01ea058ce7306ae02c49ac81758e92014c4e085451c3e086423e903d26fe47a43f980e7030204ca058c74915c6176c5708add0bba1bfc2d68c05136a254c64b88af036604044e08e1f016208645f7937f01ce1c020a9cadd081a456c0a985dd0bb62b9c28b8ae282a7054c26a850f0081054e0ba915b15ba103473991a324d609044da8509192e2b9c0a981b315c61d1c663851788362b8226ac17522b62b742068e7300a60d5c26a8ae715c6352420d8db315c21db490c804089ab05d473991a300a60d5c63a85631c8e13544b193290a7a413c020450f82ea39cc8d1805306ae143c60286310dfe31d42b18e4712c6132c2558537250e471c83984928a1f10340048add24d639cc12089b51366142464b8c6f15ce45c40a985fb0bee06cc7ba8ae08a1313547398add06d22a7c9358357136a26cc4dd891d18de20d436d8adf00a6177463a89630aae2b741b48a9f0bba39cc029817515c610341ab915b1cda435c2648467095614dc2848c2b23d204e406780eb15c215ac2d985888a132b7456d914f22e60ff47cd85f70e461a04341881303721ec4171842889ab39cc56e8369153e49ac1ab86db15be014c2ee8c750a6a258a0bac04124d62f0c5768add081a0da454f926b1ce60d5c8ad84d5266e014c72385630bba27c426586450a6e14fc99491170bde1a0c0ba8079090e4d6226acae313c22b9c972841b136a2b8464b86db03662b7c247ccc70912176c50a8cd4881b2bcc5d3835d16490e5e3e98800872701e49d690f3220e08aa0e1cb7d174e2d342fd8ba91406002437c878f175e2d7c850856b03622a6c585804105060efc0e184ed10822e4c4ac82a9136a26cc4c6891d18de388482142a983be21fc42642838ad617ec3ef8d71134e26840e381bf123a254c6288c8d0b0e16946f2820190fe29220e1c5fb140610648db83bf242e0fdc4008c33136a26e448e894720864d2432e84b30a3e0b520d9c7c90d9e0d7457441b1878207146b840ff8b36494c24740e582121284411886881870da47bf404580a617744f8403f86f2014c6a44037974e2e6c81b8b888043157426240098012430a00ec71b00be1c62004c0410506002401080ff050e007439082a91bd50076141800902ae47247548045004203fc3e5803f003a1b8401b403f82ae05443b2803e808b0024141802101fe055c0a884d5008a00fe3c9803e808b002414181572392424401b403fa4523e8403c80191c1e300a01bcba90f962e9a010c2830012039400e91570506002407281510f962e9c26a919d1c5a424200ecb8b0f962e32004c01d0012)))) (q (q (ReplayFast.packedGroup 6 0x18be1b78b7d0bf62d3422ace0111fa122c3488592849b01245d38503001e2e245be8af106262c2c12686c108aa17ec31746c18b5a171c7ba89f888ab09340248af106262c2c5d48409174e140c55b87c3001e2e245be8b9b08aa34bc317cb4d094a20c48ee44a59a82404222ac31316161f043de8b7d1406246462a891d18a225a44a189a71a3a3e6442183a50ffa0e6c31882650e220a9626685ec849b0124578831316162ea42048ba7156e1f0c3de800f17122df45cd8a030e4617dc1268b4d0b8e03b448c8c55123a31444a189a713d234747cc82e7074a29f4834839b109a05ec15c862f03fe144c360424d95e20c4c5858723028b102430a81632082477403c839b054a09f4881811c8093003c5c4872300922c2c1898af106de0f843f98cfb0c3623f2024c3d1081224c43f9839b02f63814024861b279e0932024c3d108120e6c1b783751ef5003e39186a126261c944408b0b001e202c704400f801e1f0c440882317362ea435093130e621cbc5be8a030e462c8c0a28455062a0c5c0b989b5137624744a98835094a0ca419280df01ba012441488690212041c5af44a58aee2df425285fd005e2ebc2c4487b91722e4a252c577175e161a22ac6a12626208c4408af1094a2c2c57885770d420dcc1a58454894b220458586a126261c8c66c8b9b0e5e1cc4411800f028a12945d448738c3601e2425c3a105ae07fa267c1df192225e2252c3d70bee15dc5d78c151232071662881739f722e4a04dc09b03fe133a0a2cb0b17521a845cd83f702e605145788cd907ae0dcc80283411fae186c2114145964615dc3e18b7d14060c5418b8baf08020ffc25281c5109a211c4bc884110f6285c97e80df077624740a2884a894b1f443bd86390ffa26d44d9891d12d64bf44248841114e206c13a84d1184505ce591840107fe0fdc2bb87c316161a843e88b7d14062adc2e3845515e2037418a83170076285c2fe8979005e1dec31c9180807710041ff891b007618e460c8144807703741ad81c708020ffc48d8d2f10e618e4491803b077605ca22ac3d7200a321407e8343068e0dc47eb400f904628ec5d48b930d424c4c4408b9b0fa21c94398868f0e4623ac4da8fb917522df45cd8b0b172638bc52d86390c7618d434787d10d4223a44ad88eb12da0fdc4808b2307fe25e442888a111f6115413a81f1001e327436884a488ab25e448187d10d1e308c6a1800f08aa32743698cec9203202c61b88d32146187430d898b00f2457c183904491af28843fe48d58fa2077c20f87fe91a7202c8fe4881a1422202451c7ef0fda186c62d48818d424c4c5cd873110461c8c39787251102228c5c948cb86be2ada45cc6d315a922be78f89b491472ea451d8a5a91030c4c5788f33175238bc18c831b1646365c4dc894721422202447c5fd279122065d48b2307fa2e4c5cd87d110ef15dc5be8a0316be2ebc6198fd9094229c241ec31315e21fbc618861b0fd9208e35093130e4a2d3463986a126262d345cd8ba90fa21c943918b2307921fcc1d2879516160ff45c98fb91366233419e859b0b2e1304020813f21e230c424287f8867b2ea45918b0b07fa2e6c5c98fb9136625ac46689b5124a38bc1d287d10d1e207c26688130e22164c1388273067a17c429c8822905b1b4459c48238c6216b45d483fd17362e4c7dc89bb106a2df451787a10f1a2ce42ed8ab7038e10a47db8cb8867b060c58583a50fa2280c09f815b01960e3c878818b035a0c6c19e8355045e327450d8b5e903f17b4897804090273c1c447917f0be1130678385071d6a44fc2f89213098205e46e3479587921fcc1d28cd9207a1e5455b87a30ff31e8459c47a38bb632623cacb2317521e541fb87a28fcb2df45cd87cd96be1f2e9728b928f47045c1e48b7d0f462d7a3dacc0b145e17c23d1cb9b0fa21a3c5c98e2f25ca1b444d98b3912d632c424284cd0b361c446a08dfe8f431b445c9479595e22df408b83c917362ea43e88e5911c231444008631193617c42838e748f270f5c39641c5838a06fc536478b8bee1fa460a476b9ed23c8c569472597362e843928b888ed3359c66e89ae8a072e6c3938ba08407140c10193528a0737342818da28ecb0c7c1b1812b00162ae2390c31325b1023e03d8e73163a2b741b18aa3011e0d5c4a88b1100a6391c2ee856313e214fc2558a4b2652177402984cb0a5201e424392ea8a5307643098682837b17740de860d25310bde2ec852884d709ac17b4003862a000a0d8c6010361046631a81188e3b4344899401d9b52007238bc5cb08b517ce03991d2808317cc02045ed8bda01022f8c5f1008105560aa80408e27277402044e189c2010230ac6150081187630e80408bd717ac020414b829601022f4c5e9008105460a8804082af055c02044db89b6010230dc61b0081191e32380408c8b191402046138c260102308c6110081183e30780408c1b183402044e589ca010226bc4d70081139e273804089bf137c02047018fae002471346f18fae00243ef46e98fae002469046b78f1e2ed2355c7cb11ad000e001894a85971f3416544c78f72131a32ccbb3260918ae91b8a388c3343448b446178012185a166c7cd059917d60048e44815b0dec05641bd8bb606f22f7c2df0c55179e1ad8f108b83173470b459d8fa629722abc0091b9114a640485288a1b) (q (ReplayFast.packedGroup 6 0x208444f884d04ea134438841bf824e092c19d412197362df43de80491646016455b8ba9007612cc0278b0b02f62bc402a8ad5001e2e2450181bf0a8608045d38db5102e2e4c3c782e5024216b462189f885cb0ee41dd862e82430d940e38d5719c60ffc172894111c2197c6988121121a1d12172cc510dbe24fa100caf116460d940e38a030e4e46dc1ac86e90732269c4d089ad080221bc6288835195a24fc21689790ba20ba20dfcab716462df40e38ba916fa38bc850866082f71c8c27687330cb62e9a01dc059156e012459184b315aa0d945be81c7001e2e6c5a685c702f62bc402780dd037e00ec27d850109fe32d20dfc29d053e332c698403b837e1e3c5d48b7d1646323c18b87c3140618bc2fe803a837f2ea45be8b23191e2e9c58583170f861c8c5d0909d0e561ca42fb803b807606fa0bdc049001e2e24391817b0a06205c1008ba682f71e3c02c85c7169a2adc0248b2309662b541b28ba916fa071c3e1800f1736280c5c9817b1aae3ee414f89b5136626e44dd891d18de251c41a8d2908560b9428f888f0c5d147e2fd8a25135d05ee5d48b93001e2e243f7822700b2171c5a6804916462df43e187bd1736280c39183f707fa2c2c0bd8ba717f2147a0bdccd9190a05ec43947ef801e361c5c4472f97522c8c1fe8b0b07ee14cc234451f8e6a1ccc2fd872e89672ea402c8ab700922c8c0078b8916fa1c8c259851f169a323c3f2cc8115e11cbe2c2891918aa24746288943134e27a4337ca291f71147e0078b890e4632040078b890966147c02482411646016455b87c317361c8c57891b7062a0c5c1ad86bb0432088c33789d900f119be39987350e4e2df455b81c71406057c53e8849103622c422682bf21c20534472817712a604045af90a10b76169228fcb0b06264e5c57844b380b201240078b890e462e9c259851f16160c4c578822519de456471d90571861147e5d48b231b6a14d440b851f17b2196e81e856987921fca28fcab715e20d6c1118ddb0fe640f42458569116e31443f244b3801e2e9c0248b2316fa016455b81c70f862e245018723169a171c2598af106260d6c06e8b0b0d76081411184b7213a1fcc3c783a5207a0cec27688bf1956255c47192fd1a6218ba25bc61d10e512ce0079391171111a629a83d706860d0407e884a80b311a402c8b4d001e33d45c4446996be2df45d48f490f862e6c59c82a917250aee70a877085534b9461e8f8480b3271c02c4201808620f458541bf974e2ea43e18b7d14061c8c18981bf0f1e05cc31789b5123a4bf20dfcb0b102e42740a2c7ef0c3640f202ccba9022e01640a28af1001e2e9c8508b5f00922c8c5c48b7d17361c8c0df89b50dfa40d45858ba105761dc20dfcba721422d7c08b87c317122df439189530b4a03041548cd9037e17dc1008fc2855303040808b7d16be0aa45d390a10aee045c5918b890e462c2c1fe86fd06e61dc410089bb1fb220d4234878f102e20f2234cba716462e245018ba10c5e260470f8299053e177c5118833085106fe4a985a30a3e247466c80430bee205c2c284b70f1e2fac27b4145801e2e9c8508b5f00922c8c3e187bd17122df45cd8a030e463f6c0a2890f12e206fc5d482a90e8a11a433789b5137624744a988350b46147c2a984b3096e162432d83251a6119be71787fc88d30c5c1898b0b175208048508b5f16fa197450c85f70fe640f42348953136a1f92234c317062a1f0c50185a50212219440e8e951bda2ce2100cb5f0f861ef44a2894112a631446468cd304010aa627d850109fe3f0c66e8dd0837f1cac3948840828b42840248b2316be2df47ed8317062a1f0c3de800f1736280c40d814507720a645d482a911c211a420081bf085111a64318109083e36bc08342a998a23234154414586262c2c5d38b5f0f7a2df450187231752051431784fb0a0211a466e8fc28c5f01ac4bb8744828b1e3c18f90a116be2df45d4909d187617dc0a24059a1422d7c0248b230f7a2df45cd8a03036229f402c83bd05062ea202ccaf10bf61ef45cd837317521cbc6d9877b055101260078b891736012402c862f1616208c5d38b4d175e2ea45be85fb06262bc41bb831b022e1f0c3e087bd0cde1cbc49389431d9a27a4100c7c30f7a2d7c85082010b49208e585831315e20ddc1f092fb0afe1dc410f887509b6186c40f47cb8c361fca317c059169a01240078b7d17361c8c8508baf175218bc5d385fb16be0ddc3e5872f8f861f043de89b513662474637866f0b0e3e641948af08c5f2ea45af87bd17120f443f787f3101617dc30d8ba10ee230ec57881458b8612c4019405980b2003c5c48049028a2c2c189837715e2315c07b8cde828b2ea402c804916fa1c8c8c78af1062a0c5c7a487e5136a26cc4a98c6f028a436c5d3414596be003c5c48b7d1736280c3918701198e29f459c90bf1d2a206a02cc049001e2e2439183c90c2a0514585805906262bc2126c61502c601e411391b104fa4404881809480931f0c3e087bd001e2e245cd8049174e140c126836f0c5e17dc3978b4d0b8e2ea45c9866f13661cc68508df28e5f0dbc700861511f918be5d387230c5e1b041b787c10f7a280c5c9807115aa015422a8b4d1b9e1cbc47e83dd02be3dcc8048c1514fa2c2c9d689190632113451e472f8bc21b7c59c86918abe306a22ac36f08a9) (ReplayFast.packedGroup 6 0x203c2b18561167201e42be83071caa2b5228fc497001e1c8c28f8b390bce16da2e8c60f0ba1179e40785610ab619e47b38447060e174630980788b6f2e4c40787b7061205ca28fc00f101e1c8c2b184d90f6e0c043c687230c26147a2a3c4c90a7e27c229ac0571c8601e2297d0bb00ae405482244e381ba0d7c390449788aa003c39184e30ab6125c391800f09c6061c28fc80f1c9a0c1c307807889d73a6457844e3973607d60928695172504965af81250ad607d2092c455001e203c5a684e3024a0f846c283dd2626187c245868703aa166c0ad85f0824b2d34391800f024a18847e79333262504965788b4d09c62c2c391800f16be2ea47b384eb024a12ca275cf291ea9138e00790410c3e0be2259cb93001e2e6c9898ba70406002c59c895b093a1b7c64e8ad5045e0dd41848e2b00ae09820fac455001e1c8c0fa8af11b0a0f743078497901e1a1c21d87b683eb003c0fa8b0b2082183c17c41f5863e2d7c1d28f6708aa003c4078b9b0e460e0c18987d5123222dc24b931303ea2adc0ee83771a12421c183801907e6044442781b6892f15dc1d2880f18b6158431286870d0207742f18ab71a0a2b52231c6470c8a006222ac723001e203c2158b930c8e006418087b70ac619c459c908902e510ae2ad882e8297203c0a58f670ab61a1c21a8e4c8297052c04e83ab08c213aa1d5c80f0ab614ec80c91bc8297203c1d581d5029626921d5c80f0032156c80c80791dba23e495585ec85f3003c40787230812234c989845505f241a41cd8151085601e4183827b19fa00642a083aa88ab4104215c3bb15aa387c60b43bb901e138a16cc30105b21eca1ccc60f0c260e621d5c53b0bd90e6603c8307101e39343db840b23650d3e0ab86470be10d162ad86450d0d0be60ab839c85df133402042e98c223362172cd9915e10b7e36f8b3880c7118c03142938c6217c213ac6110fd909c65be89af1645003e0078ba884df187403c424d88fa031c125c1d71c9d086682287af05be0b641cd42018bd204743f98f47207907166e581c502a2047423086b926fe144c2f641c58be204d430e861b08c213ac95580790a5e06fe18293a882f7187430d8e2500f105961d283a725aa2bc20a2c82b000e241c96b4059828a40ea01dc15100f1003e5cd803b001e2d34026cb93002f1a543e88f1f136a1cc2007c00f17122e6c3918017009a2e9c28187350e6601645858b93174e2df466386b91672122c0b281738dbe2b520b2cb930fa2280c038937f15e2057c005897513663ee46c18a0e82432e4c97289b30dbe002c56a807115e101660268ba70a06005c0078b8916fa2e6c3918b9316be428402c918f049a115202cd2e5136631bc4da892512a61c9c5c48a030e462bc43808a4d122a016456a86f7093a16dc64e85a9045e040492c40b7858a0be2026c017001e2e2439183c90fe6276462d4017801e2e6c01d801717262df409089b9128e26cc4668ba717121c8c7a4804d16160f243f989d9207901365d383c916460ff45d38b890fa22df450187230fe61fb41d28817071e0e343c78cc704e20a4c59c90bf009a13ec2a3862f02ca2992026cfef1da2140431740499062484a00bc00f171200ec5be8b9b14061c8c39387350e6601242fb87d90c022114420884910ba224c458804d002e02dc578410b95aa016636f8058802f045c3608b2316fa0d6c00b80cf0b36122459c826f038e22fc655894711c62f942f38e5907fe213200bcb2306b62df40e38335117e32ac65188e3024e005c15f404d8aee2e6c3e88b8916fa2adc0268af117261a5409089b5136622ec475800b1616495c19c8335040a3d14881821303d203ac08e865280932e6c39987350a062c8c0078b890aee00ec501872300922adc0268af1236e1ba44d388bb02162b5441886bb26fe1ae4102821902be120c19c80b5092e2112090cf491be5042e3e88f451dbe3332026ccc716720d147478ad480932e6c3998735001e2e243e8803b16fa1c8c024804d016f2e4c02c86df19022b5202cccc71671013659181c714062bc48db835b1ae20e64672863b0c720ffc06c8a6c8093045c05b403b801e2e245cd87230092016455b8ba909662b5401d8121037e013405bccc713f101365918b7d038e1ef45c48a03016e0ff41ff8401161614d40bd8ba70e4e1cd40b9804d128631bc7cc8a250782235a026c1c702e6199432f89e9127e18d45128851009a269c433886f021505ce4d989b918de251c512865e816f0c7c2bb8b2306ca2df40e387bd1712280c0b98b0b0a6a05ec5d387270e6a0e641e08845108201ac42e88d5122626d44dc886f128e02dc026834e82e72df40e38a0302e626e44dd8947106a34a410041bf80b22adc0248b2309662b545d4800f16fa2e6c5018501037e2c2c1fe8201038a2382100c365038e34c41778e7d084e0eac31741bf801e2e2402c85f70d821404090803b156e012459184b315aa0d943e187bd16fa2e6c5018535174e1cd43ec860110822e4c5d48b23038e355c67183ff109a25645af4121801e2e2401d84b315aa2ea40248b2316fa016455b81c70f821ef45cd8a030e462bc40278315062e2c2c0bd81210bee1b045c98201037e18c425285f084030e941de87f3174d06fe1b287791be6355c67189b5136626ec1ff886f117625ac41a8d31085a06fc06c88451082))) (q (q (ReplayFast.packedGroup 6 0x1b401e892d09122f1c6a08cc70e463d045cd8b9317422bc455b8b5f16fa1a543b7835b164624c45d490d125ca26cc4b582ef0e0d01b69a68bc900da24b46a08489198e1d9c285804080db01b46ec41a7801231bc3b287db15e5053e0708d2d04622ac2036c5f717924d3424485ad0bae3fdc11e806d177a069c0a787c8834f3fdc4c78c511c8242320a7c0e10462053a036c5f71fee08f4408872320fa01b415782330f9201ec1ab81a6847b2e6c5d08ba72142363a119cff71322263c6378c511b6242ac846423186c60ea205dc40b07390036007800d0e4a140c5d380bb169a2e4c5d08f4111510596250881a81771c8c007800d0e4a140c5d38b9b174226545918ba9172618443f980bb161640f46f688a882bb0e8c0ab811d0032412c11e831105c102ee5c9876f0d2a2d7c2b58d9713663a6436b8af1167230c42438a78816b18443f9409fa71e2e82016c1651a3d00ae04586950a4e149464e871111fe07c41d683fd046a0d941228424801b1c8c0078125013e0574006802b169a2ea45af8b9304062ce424e863114122e9c5cd8b231c5e37cc4da89530dbe2b549cb8dcb06b236241728b0b0b52191408e810124361c340bb402b97522d7c391800f024a027c0ae8a09174e00343188b9b00121a845c98b23140638bc6f989b51366254c63791a1196e2ce45268563005a00ac33584d90f6e10ac7e3402d922a1e3c37b402b96be2e4c6f989b512a6468459c85630d422c8c50184310056125439c85b5016900ae58582411be626d44a991a116722c8c4d98c6f196e22ec2b58a5b0e661cd43508a03020613242438055022e02d4250823f15e246dc7a2831500560c5c016833a816b37cc4d98c6f196e29f443189b512a646842b58a5b0b56091c0608401021100365cd8723001e049404f815d14122e4c5918ba91c5e103c56a80b5001a2d3205ac20305bd003656a8b9305be00245d38ba915aa10c45858b5f0e661cd43508b930d2a280c39184b10ac6003424a84a10946040c0fa847d1e3e02ec7dc89b318de32dc526823110420c5c05a888515e102ee5858ba9174e1cd450183ff0802213453e80bb046307a40d0400d94062e4c0048ba70e6a1ccc5af8ba9087615ac34a8c9d046608c421a81f51e3e091c200800d078110d65d48a0300122e9c39a873308763274118856b0c7a10d452d80c10782091a21dc95f124a26dc7dd81f487832ea420083ff0ad62e9c39a80090d2a280c05d8a7d10a6213440d83bd1f7618f44ac84d1136635ec2c0845c81772ea42008ba7001218141e08cb718b226a431e896f0bda02dc8ea400d8ad61ccc39a800d018202ec21a81f5109a24744778a7d08ea18142c544359f7618f460442478e661cd47dc89b5136626ec48e892518de20d464e8cb7048a091c1188a7d1ea2109442987d9017600042c5443196be2e4c34a8a03075a0ff46cb89b5136626ec4928c6f106a1b7c59c8203169a3c7c65b831b063229f440d84a1193a09141238424881f2ea43918ba716460d645858dcb034211842f643599b2e26cc00587e485f3372c0d042e58b5a3f7c2df41a1823a17c20cccc810ac606620aec00f2626027c3918a08829718c42f6409f801e1844007860d001e04940a59313175238bc0ae86750cf6027c59c8a0317360494591814b0a362ea45d387350e662e4c5a681f5123a17dc71789292626003c326860f0ba20b945d38ba91646280c57891b718b236041ff8401104a21342d88e0714f9027e5cd8b93175238bc5d387330e6a0494989800f0296156c28d85f7164619345018203169a24a40fa891d0c1e17441728af1236e31646c083f70802370404f83ff104a35144f28ab6813f1f4428d809f1646280c3918ad506b247b4412884d0f6215ac53e853f01be068426142e58bee089c35e910116be119c067856b0b1508fe1b98d7282bb2e9c5d4855b013e17dc39189291c9a17dc2e8815d23da0fdc6c08d99236d07d64d389b50cdd052e0a58ba883573fe451e414b829608fc0fa8ba716be2d342fb81251646003c5cd860f0ba206ac6de8f99113a2bc41d28b0b044e486c880834121ca27320d5c12516462e6c5d382f90c7a18fc2b589a7134224740d58b0b12521bec3ea82e4835715ac5018723243627340ab8019057209ec426810514fa0ac47fe8af101be06aa17ccba715362c2c90d89cd02ae006413d8105074a38bc62c423f801e184498941f58c22003a0d5cf2b0b15052e306800e824b11145a6800f0c1a11145a68455001e1c8c17c81f5024a103c7b38431086a156c6a590c1262614ec5fa814a824b003c40787231146049400781f503aa11145a6880f05f22c2c5af81ab00320c045d4844309660dbc57841ab96be0494007931303ea07542228b4d08aa203c7c482f91616027c5d484b315e20dbc85b8a47201208fc10f81ab06a90496391800f03ea203c21d87b71736003c5c986950ab604920fac455001e203c17c8b9b0e461a1c33b855b262607d440786870ab63d9c2b084470602052a222c455001e203c2bb84970a3e138c343855b1ece11141bb868489c7125c391800f101e147c3fa931308aa0be458584e3081e10d482244e383b615dc2718af11b0a23f470f8e5089c72e6c5c9869503ba2adc40787f5174e15dc00583b310da15f434085e315aa2d7c2b584e28afb077455b81db0372) (ReplayFast.packedGroup 6 0x2fdc0098e75008101260248c3100fe07a406541e797020ff458040cb83ce0dcc76d807f009230c4314822b01ee147c1f483d7092e0d4c2cd875f098212cc2f6817f019628bc6e9813306aa096451141e988f2205c3aa862909be17b40d7c041035e472438c41e780fe012461883e70b761214314851f07ae0e940f481e70b36207c26f84e1164e2c7c58c8b15163a49a43e444e18b761f244c784e118a24ba42b4c3fd0a4f457430c44e1931e266c6288835084e49542708507a23e1862270d06b15750f9e03f804918620f5c2f283538c5208341a9859685772e941fe8b08837743a488d83fd1f79046e0dd811a841b0aec2cb407f8092141c68b8049186218a429340498792012493680f90fe61d2423c820d07ce205a024c3c9041a01fc1f3804903d209142cd847b068e12cc389821714a112ce0208f070be10f9e31085d70b2d01fe1e480f900fe09161228ca10fe503260648ff680ff083431085d700fe0aee40f88130b2501fe3108cd91fda01fc2598a26841b0f24106425f931e314430c423b89c20bba106c20d0fe6345c371807fa03601fa106c0490fe61fc440b8ca101f2366c3b0823a80931644024881683d3079c59181e908f208343f4851f099230c423c87e904562adc5af83d716160fa41f383a51752097c0628b7c84bf0ff43e99131197d08ae07b825e841b07a410682bb0c421fcc93682a10eae1d5407c834706860dc411580231fd50aee40b8478841b1d242b441e9879207a410682bb07ce0fa406281e9041a0aec293c6e30a3f30c41eb876309161346632859a85772e8415d8b890dc6175c22c86e515aa085c8ac44b386e213441a1438f8caa01e215dcba125aa3d043528ad4841b345c0f4c1e901ee1cb415d8c3104be13220f4c1e9156e2df459181e7041a0f5c5d490d116160e9404b83fd12ce238c47088cd18a20e3c401420d848a07a655b8b7d17362c8c0f38ba90fa207a41d283d716160ff44b392c516bd07a62598049171212c45d4878f16fa2c8c55b81c71736280c3f987611942057c07c834706860dc456a822b1fae07a45af90a10b76083428f8b0a841b1bf44da89b71372254c1068947175a198c42082d5148a375a28fc151074112ce59c80490965141e1f383e901890d4e26f881e867b137c020423b81ee403c2cd8fd50046367c115918a80931d64677804883cf0cf42838c4f04760d4c28f9397096201d40f3831f0aee313c120852706d214ee58d86cf1639149e55786cf1b59147e31480570bca10fc32a450786a618a411d83571db603dc3c9872d0a3e085c2cd850708fe47a40bb817f026609641aa910d221619242f6451f86a618a407b825f067a385446242e1964e0d9c56c425f890a165211dc9731a2e0d4c03b8075067a313c062823b044a1b8a11dc35300ea01dc1ab833d189e03141708d1700ae46e412f823b1f910b8668b833d06ae1cb41a08c4f044a4a941b482e086a70cf41ab8c310e5a0d0c1a080f900f20884627433d96460cf415d8ab706ca2b547ca822525aa03e463e8c30867b2c8c264833d15aa0d9455b8edb01ee1cb42ed82b11862376c1a9433d89922e241ab92a71bb6147c07c80c500f2149c40b875f19621fcc4a484df0679149e3f88bf707ae207a28fc3430b36121461844e389b60252268c0f907920f5c91a82e90fe2111403c850b08fe19a42f644c9967212ce3d08b88892f0f244b99253102e470c8268515244102060ee85d90101070639b902d1a11046e0e0811a88c311846a080410be2141c33444618b2e166c33585070bd9117659c86d117110e3e1e483a50c9a18c431a85f1056a04fc40b83e124820e3c57e40c98792032422e8c5b07a210e440087ff0c6217b426f912488bb0324230880108ba10e474b83c90fe649b43aa815102c214e42058cfe88c318c431a83c90be2118493681510872431a230d1db0fa22d6a22ec3c90fe617c440088050aca10e40a88c7924da3c9c3708b9888ab182c414893281930f2440b87f10fda0e9415a863110021ef4064843900f64c5c7f4907f1b6d0ad63f687f1056a17b42f88bf7253d0cc630785d107ba0c1c3a6833108951116824809486934b1c40f83488877137c38f443582a210c452b811c8863139c38c43cd8502448c20585eb23590c0e272840a80b717642cb8e2500b50ade18183cd05020ada215d1490032191c2f6440f89ca17cc19b43c187821c62200c71923de0f0626f807885f3362417c43a98ffa4ce432e42b380a6199c1598262865b2a4c6548c6f11d212ec3ee92370e0215c4035832d11ea11cc35a436199aa075c1e787a8854b17dc152435989ca17b219bc5d106231394177c6450bd90b9626f85ec831f0f9406340efa692197433184750bfa063c07742e1955e1b8455a42af8db21b5456a423180da08c483b933d0b76091c3e4898f18a20e445cb8b9121521f444e84247863e0d84058423d8daa429a118c54900db12247d9934d00da3d0401e85bb125a033c6638bc70d7a1c8c63c820521c208c411e8b9b17262e845788b5f21421a543b78ba90fa2465c4da89b31176254c4b58707099a3acc19b84950f86168a122c8170fe108f6118806d007a24b424486bd040a45ac5e380cf269a3d0407085bb0f9226444c78cab18a20cdc3de8ff71c82465a118d34d09122f1c1188bc504670d8c3114231a69a)) (q (ReplayFast.packedGroup 6 0x66e27c87a482bb06a40718bb502ba1d3c04f80050c2202d40c183a5186207240cd93b51322263c65588cd18a203340f0912d03da2bdc0f9ca0d1b7107b69da898f18a2365c9bc41e18ee61fec73583951609066e002819a83932c845a58b5d16120aec5778f0502ce26441cb8d97195623341ca41a9976a029c0aecbcd02ba038c0028bc103524d840ae80e3000a2f040d48f05131e31448ed86d522c506a65ae82bb1e0a263c62891da83371b545a3415d813e2ed40d4819b0f0e4ed44c78c51010a1f4498f40858c2212f48cb91db0c620fdc04280b507b240f42ae84870a32136c26b81a11de605720cdcb5d1e0a263c6288b990fa22ed425e809f0336476a0d4c0051c95060e2ae84870305066e1fb8085016a4c0c35c4049969a2d7c2b59111009106362b587ff19a619020c1c4df0a3105f60f9823482a74efc6cb412f872a365a07dc46b0b660c5c06d802f10a2063475540f587ae33640cd81e081c71f4c33e40b997c60f02053c74f081e184405a842b09be40f204fd31d013d021663c87e705ed01268148ab6807b0fa417440138a6e0272002c0a7010a2f4c00280a7010a2e4c5d480491646004c0068b9b1c5e1a5405c8b0b07fa369402784cd007a207c49640b9814e02140098db51992205a042c049000a2c8c05c8013014e021468988170e9e0f241508b931baa13442418ba916160ff43e98af1074e1d3c59c8b7d16be42fc24e8511197e2efc55b89b30202233402790f126fe04fc6e580f502ed02e600982b5010b00145d4804915e22c8c0068b9b010a2c2c1fe8b931c5e1a547808da5027e13341e48040810b00145d48b390026029c6da88170eb2004c0538005172638bc5cd86950fa200345be8b5f25ca26cc4b583c90dbe1c1c56a84cd1b12372c0a940058092004c03d80a7010a2b7459380e315ee0c4c00280b91622122401e907f010624bc1d287c90542097a071c013010a029c6da88170eb202e46638b1081732544042c0a7010a1d6466390ff0092004c05c83c900f6020c3e48991131e233462881830dfa4a6a06dc3150a0902e605c80a7010a1d64024801300f60f243f983a5207a122c2cd8593019e16b46ac820517b1032699b8aea8173029c04280490eb22bac36d8f4c810b012400980a71fee205c0428d131b6a01b407081f926f2459a042c049002601ec05386a10aee3fdc40b8d131b6a43449d383fd01b60c4c1d3808501f603244da89b3137622ec64b88cd106a34f419a8f770186439c1c68a7303da084c05c889510c2038a07dcb7b0dda2cba06dc049002601ec56f8ae70b9e313406440a7a36a01240538af1164603ec58583a707fa1f4c0098b7d025e42845af804f0dfa3b2c4d98ab7119a43c409f85db0792083402085f109ca192411b81a90391029e024801300f6020c3e4899b106a26644a3898f10e231444c888cd195603ec09785770fae0f241228183180a311c12a87bb0f7a10e437587d30e922bf457b8b030fe6169405380db074a04040be8ddd066a06e40e38a8b019e3f4c55042558092004c03d80830f92264407d898f18a223341e48183100244ac3679162830745743e98182848b0f24009804921a218640c1c6310dfe24bc8ae85f107fa491207dd1b500260ad40c1812f04aa26ec41a89b9128e004c8508b7d00922bc45918a030aee1f5c1e48245156e16ec1ad81c701f60fdc72c8a7307b509565cd87d10026428440083f701f5060e009812f0792091415a804900f615dc3eb808303061f244c8898f1332266c6558c511946251c41a8255054e152c07d83f7100215948568e19014e49541edc3b902f909162ed87a30b2e40f407a824481f70ad41e4804907d640f41ed84850f46166c6a080fb0f690fae1e4824505ef05441ce42558026060c15382b5009236dc12a42b587922ff417b881684ab2b8c1e48cbf0ffa0fdc95b82551cd50a9e1e480130dd620043fe83f711ce3bfc12ac74904aa192a0f3c11d145e302a0c1c3c9009218c42f88151048a0f6481e84851c8105f632f8bad08a904c60f38b18825f04bc21a8d0d175104be1e4817d0dc6004c85f80490e921fcc1d2818307d6371c15382b1056a166c2c980cf0bca04bc0988263009e438c5858adb00f6356221ac4c9002605f41e4820d0bca1b8c85f804900f61f244c78c51086a166c75a85ed0c62186221ac049002601ec1e4820d0b1e03d4650861907921bfc8ae83130de505f61e486e302fa0bde3a487f304ab40f4115c4df008206ee21a8157239105f6995801317121b8c0be8ca10f2905f60a884b30b36164c07a85e48027004c17b801302fa06ec3ac8f2882fb202431085d702f906ee00981bb1d6a3fb431080490082095479481790ec20faa0ddc0130c42166c31082551b7e3ca2047c08f06d2497a009c0131e822ed2009c09f0dc6188411580490b7e06ec4c78c5100264b6a0ddc62d0f91004e37181bb0c42004c689804908c20a8421c80cd0c6217c40bc9334837716fc0098049223606ec4da8c9721d233e454141bba1a206ec8ed40138dc6188411586e3009236d4310801305421fcc03f83e982a231e20c1c18302f2166c75a8040836f10540db43e786ba023a1a9ceb5103d0ad675a871e845717644df417d8ac61c3c345817d0b2d07a631882b48197060c0bc84b30b3501fe2f884b30cd1004e310903d08c2) (ReplayFast.packedGroup 6 0x12746558c5110e2251c41a8b3525da08040e2897910a22b4445080db138a09e40fd8a10818733642fb861b1ad608fc55940c181ea030434a87b90186046c021878f005a2e5c58e8b0522c607cc4da8167192e2bac3e482671c4503d60608695172e030434a89f7005a2ddc58e8b590d361a743e087b9018642a407a807b15d61f242b38fdb1322263c6558c512396365443f8061142229241dc8cd081830304061811b008600b45b18b9703c243447d689810225078606080c3172e2d8c0168043023607e403d87c9131e21c40f091a1167a07147d64201a5e63b1c3ae41c58eb2372c0e28d370402192493d85590a721ec40208305096d07e679e8fac8227044c03d8ed481a7013c78540c18186046c021802d000a034c03d87c9131e31440fb80c103e507de58c8b1525ca2c72060c7c91322315402c898f10e231443e881f703d221fc6f987fd03be2d6406a8aeb0ef63b545f380c1149225e418a80dd127907de31890a9038a4e7c31a939881a7046c0698b1d272e260a069c11b018603d43e880430eb200b400281f3136a325c3e4836703ee034c6408f8681a70d5c4a9891d01a61d64475878b0fe607e4806888883f31d647ca93931026207a0fbd3970b3e40ba0f9c5690a0d03d6061804302361d6401680051e7a33642fb861d0c3608fc03c8469189e089c3e48f910a6626444c780cf07ee31546288eb101e907863188fad038b1d640e240c3800a2c4c5a8802d1686046c89a8b47018601ec3e4898f18a24b9459f40c38fa22d0c0f087fd136a325c06186dd272907867618b42823700b40028baf02362ea45cd802d000a2e4c5a681e10f86005a0f0c005005a046c5d48b4d001e2e6c43e8b89172638bc0e4c7d116fa280c5af90a1002e298c9728959018226d44d9891d12a625ac7428739259e1c1c25081f70d1105fe6558c5512ba037469d411ba5d214ec6e181c9008600b4002936b03c220dc9c685c51e62046c1ab835d14a24084995817f0d9e27cc5c28aaf0fa237cc5ab8423136a26e42b58a6309da1d7c30d891d12a623ac4a38cd90e7203047ec8b0309420c64287881b07f216220bfc043005a00145c78ab10fa2108c0298b590ebe186c2af8cd90fe6458c30c8c33136a12544a984c501aa0fbc2598101103e05fc6fd41e18392263c62881e1170a37cc5c141e1800a00b40e4936b131e31440f480430f1e370c0f0933083db077c474893f0182198c0e38a4883c326644a3898f132231443e887fd0ef637cc0ef887f0b8a21c462a8b5901aa15ac0f041e996f237cc5bb41e191d23a140608a490dce071c49f86628393039c31a802d16ae1b3c85440e7805a4e32069d047210612da021c043005a205c2918bb4814f186c17240a3a4fe4bf202cc0a313cd010e01688171fee001402c8ba1169a2e4c5da8b9b0d2a1f445be8b5f21424b9436b856b008626cc58580a709d5010e350903b008617dc0198af080b30014016805904fe2ed40698e4b0daa1bbc7988acf272e01ea069c005005a09fc5a58b911e621b7403d80b5a72e2b4a02ccbcd131e31445da802d1fee449440b8d97016a01649bc40b59612016681d80590c3a31e2016c02d01a6039c5d4802d000a2d3459180b516162e6c7178611001a345c578831317261a541fe87d116be3c7c2b588cf12da336c87387070c6204fc266809c835332a462a88e906561ad20c0c313074e1a7c69e40e7805a034c016880903024ba4016880901ce06063ac827481eb3ee45ac40e78a7602d40168d170f1e001407380f5023616cc17e411b8f9206cc0c040f5805a2024308898f18a207a430c40e7a1a22bec570913507fa059c8f840e39b1a2ba2069c8090c22034a05acfed0059029e9cb82ae813f1b1479b4085a24a1ffc4da8c970f92392c2e68351007b1b54558402d976a027c00280a706ae00f4042874f016a2c8c5d48ba1169a2c2c5c980e307fa1dcc3ff89b511760bc487a8af1005a372c4e086b9156e088c23e85dd00a6031c8f480e7027102d604f8bb5007a029c042815d0e9e0d5c9cb8c4f0ee201d4312855d090e4d3c28c8f5709ba47a41aa85ef2511021600280b516462ea45a68b5f1736025c585856b1b2e26cc0428af117261a5474c4085a72e2b541b28085156d02d60ae9397189e1dc43b18487270d0216940877100ea031a01ec0a7176a027c01e874f035203d40588e731e8a2bc201ec0a706ae2ed404f811b16462ea40068b9b012e1e1c5c9803d15e20d6c7a28ab715aa17740298c83207a1f4404280b5136631e44b5815116624b3a08dc0a7176a046c0aec3e701c1046e1ab803d87ae0d0401e884a814f2ed404f815d16462ea45d080a71616038c08d8b930ee6365c4da88bb0e9e2c2c30880b503060e9461881f315e1046e5d48b2316160ff40028b4d16be15ac5d08a03001a2e6c04b8f43136a26cc4dd896b106a2e4c34a92cf0db23a6478f8ad515e20e2499292d5084a109c8888ab718622564276811a814f2ed4053815d17522ed404f8787173600145918ba1012e2e4c34a87d1001a2d7c5a686a10fae02144da89b31376247478f896b106a28fc96786d904ca2b5479e8af1039216b48888053190640f405a83e9074107262b58a03096219344ac8c2f143a359c2c48ab709e6033c06f83290bba351451a81b905da10b20aec15d25b506a63a78ded1b21))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2a042c03d176a030400281af06ee02e45bd81a3010a1d3c0899167018f053c0f940b9835e2ed406080b9136a325c98e8149018e013c56d8abf030a3b62063c0c1176a00f40d781ef017226d437681e112a64c740a490d11372251c48e800506ee045c350841913aa014c72585c50daa4bbc0708b8f06263c848548b5901aa15ac39c8101092a031c0eb8133019e16242338fb501dd07863a7811303c2053c77041e182262be40f9804e81732ed4060931d029207840608bb5263a052401e800513aa12dc05c912521a21ff436a90a882f70014498815118f205ec84e41f38e9e044c0f980b9800a1d3c1508c5b07c60f9426f80b9230a451493d835883df030413f41c593d2197432f893f00ce270a089c74f000a044c25b861b03c506be01e8bb507923d6c0fc876a829f00144ea80531b961ae4126847d23d1017e0b589c2807b2ed40608005007a2dec02f83e10afe0dbc11381a3096e3674150808597220b4485e8a5b1731017e01e8bb5010a017c8b34085807a06bc0608b7b156a2bbc254898f18a22ed40c78b99224a1f4485387fc807b2ed40608005038a00f405592fb0afe0dbc07e821f044e12dc02085f10a7208dc5178f67243900f60608bb5007a013c04292ef02930014498814f02a2055c63c909d096e17ac13d827d003204742558e38810b00f43b5405f800a24c40a78151133a31e435d403d80be03040e28bb5224a4c740a4827f01c2434497783131c9600f41b190511d7202144c8898f075e0ec41c38405080632ac4b58c5112ba311c3ba8a1113da07bc36a84f5171d0526002837507a21024498814f1c0a2fb4947828b018e08e40a4801f1f61017e06081c5176a017c0c781e1809e427a0c7c05f000a0dd40f089c1044612dc0c741e18e9e0014451805703c20a840f9c4b70c3a186c78490fd091a1c648c291450a823b7409a41e1800a316c1f1843d0876137c05992c704b507165da8d9d035f06bc5da80c1079207cc21c820d03f2039489281fb0c621ff44da8c9703c207120fdc3c90be235046d3859a83f32ed40d7806d263907ce1e48005094a24c20f1c3cd09ca17ca0f0c23101c107164fc87c8835f2ed40f18004831f063c15041818e9e0014663837e829f001420490a280bf017c00240a786c62aca02fc409126238a4851828500be055c0a8801917c601e438c8541014d04be553836315c1046e1ac85f102ae0062089c00507a21fcc936816109ca1c5420590a281eb2ad42e98b7a81cf0d4c2cb40e5a3c202c2060c005132a2ed2051c6ed0daa1f245998091029d0136570856b15c5010e31b8708805b08241994011a73a2d1a007d1a117d6143a002c00f008600b4002801101820bc4026804f01462c2a026c0c10e92372c97089c10d72387c963822308fa4dfc272861d0e261fcc0268fd10187051c32440a3800a010c007801101820bc4016807b01061f244cd88351332251c4c7887118a226446558c550e922c3c57b8afb16022b6c8ae8afd04022c149768afb01462c144eb90b515fa223400d82d3094225e442880db138225d41028e0c8023003c021800501862c8c5d48b4d1712030458587d307fa0044578831301ca2e4c1cb868d115d0396061802d214100460618043001e03045858b8917522c8c3c7802d000a2e4c34690a101ce13b41fe83971372251c4da8b930fa62d345be8a03175e2d7c78f856b186626f44ac831b0632128400889130aa6286433181c7072e26d44a98b930fa62d345be8a03175e2d7c78f856b1866169418d831901c9039e0618ba90086003c0608b0b005a2c8c1fe83971372251c0028b4d0e9230c490985f70c3a09c403c8ab706e60d0454084e7258d030e29d91b50086003c06080c307fa2f5489540c38086003c06086f90186039c2e2811301ea06cc4c8898f19562334628936f0fa628ac26788a103024d6207ac1130186039c021800f0e92046c1b383690d9e2b3455784230c36137c0d780f48237171406087c9131e31449b787d3197e4db2089c0c301ce1714021800f018200b4089807b0f9226444c78cab119a31445758b05074e1f4c09786fc8227030c07385c50086003c0608749005a2c14089836706d22b3c558842300ee137c9958053087e3c5a07ac61b0e9203d2089c7c9131e314485486fc81eb029c90940c3800a4daa060c7490376030430d822a81833d8c81e839d07421054140801900f2139430e8160809b029c13785f0801f00b40028baf018200b4002800f1646030c5d48b0b07fa2e6c3e88b4d172638bc34a8fb9136a26cc4dc896b128e1c24139826d01ea1f0c02640f5a14224745c983fd169a2df4475831b10ee006e2fc801a818703045cd8ba90fa200b4002800f169a2df4501811b0d42030c5788b931c5e1a545af90a1002e4b942b589b513660aa44ac891d12a625ac2d18707094230bc06d8dd1120a17e426940c381822e6c021802d000a003c5a68ba916fa2c8c08d87590d4233642fb861d0c3608fc03c8ab708d2089c7c885330e5e2e4c71780cf24361a546d28b5f2142231c28d8c2f0ed103060168005175e046c021802d01822e7c58f80c3224e1c7458390d10f1e26d40b38c9715da1f244c0836715a1030e1c1802d01822de40028b49163e2e7c4fd804302361d645ad8635171e030c03d8aed0f922f9c7ed8991131e26644cd84a30942) (q (ReplayFast.packedGroup 6 0x2240a486cf22ae2ddc7b28b1c8157000404484b10156171423b40ab8f1e001400484190f9226444c7899918aa31bc6558c51128e052451b82e7015631143678b7722962e5c0ca92371a7227a46e282d501ba153433240ab801200143e4899118de0b9c51b8c550f860c5418b802f0d9e452c2c24089800a2bcc5738af51e62022420d8ae2811300145798af500270464571400180022e245c9882d000a002405580130b5a00045c48b930d1a2d345788ba71406158c044817b164646dc7a2835b15aa2adc0298e471e3e4d445d484cb119e269c28d8e6d095614dc54684bb1b7a3974687809d1736180c391813f037628a487840898ac602ac00985ad00022e245c9868d15e20c8c190817b16463d141ad8ad5156e014c2658467011205fe0028009174e2f5c35a417b8002004c09c80c7222104e643d8b88815700045c480ab0ff1047e00485830af232cc37440c7835242ea055c005001200045c98b8900261b4c56a85630b5a2e9c044911100a6391c1bc93510996151c73684ab130e4ca46878b23236e1f74333868302fe26b2044cb930da62b542b185ad001a4444029837926a2151c9948336802700045c48b93105a00045c98b4d15e22e245d4817b002628ec1ab8b4d15e20014004868d116a22dc4d08ba70da62b5404480c70d5a1ac472e833916460e941d9880f0612110c2048b0a8113002406780dd156e17740298e47027212545af810111d9004e0028ba90ac612c45c9868d169a2e9c50187c306260c5418b8323064a0c8458586d315aa004c3a0891f08d6036c40d88d9120a20e4461846700a20224591835b03090226002828d0ba22b545858357174e106440784092176261c184834f06da4dd422491c90a1606e45cd876d08320224437811f0202496416e85410bd90226004874112da26d461492cf1dce13c41348089080e201a009c00500122e4c3698ad51752158c3468ba7140602ac391800d0e7e1ab485d858916462d7c48c891d12b20d6c62889a714522adc6de88010bba391c9a881bb0bee18c400940ab801202ac4d387e10c0a00bc48f40ab92aa247435a80ab0b0d05ee002800900022e245c9868d169a2bc45d3817b03461d041e18211066622f445b88bb181a22d44d386b50af61f820d1c17b0002068c5c441a986120e0415941a397261b4c5a68af1000a00245d3818f175212c45c9868d14062d7c78f856b12b226d447488b510da249c4ad891919a6094c4ba8029146225e4591878110fe1ffc31882c923fe1b2c55b85a104a105ee002800900022e4c5c48b4d0da62b542b1868d15e22e9c0bd87410786084425d89a712aa22ec35a833b08ce03740c2cab70bba37d20bdc00115e22e4c5c486d3000a00245018ba717122d340bd87c317522e4c5af8959034505ee00483150f86019c173860501be05ec0c241a3800a0c5c18a87c315aa2ea45c48b930d1a2d345d38a03005e068c59181a90b1224744d38a310c0636f20d4c00516be1f0c5d48563169a2e9c50180cf01ba2adc2ee80531c8e4d441bc81390996125425581010926169c27689531461068e0028009062a0c5c017831316161f0c56a84b1101e42ec184840906ea1c8c6849375089206a455b84ed037221b406e8029024d063e00483c50c0a037c672417b80120f14302817b0b0d06166608a1e83030f1430280df08a505ee491891d1182269c19d86b30fc10006000936a807b1c8c1d281bb20d10006000932a806b054471681ba80030014071803d171a29442b184b117162e0c3268b570b6600042ee817b00a6391c9a887c90a8e132c29b8e6d095626444c38d0f092631bc0058097013a14540dd8b02800300145ab85b30ad62e2c557935706c617044c8898f1b7631546378cab10e2287401a86970d32000201ac00500122e2c0058b03155e2d5c62a8a1d0b660d8c2b580dd1a4a17dc6558dbb11d20c5418b850f089a113c5f585a70c6204040d0823924b200d458d8bd1040a18ca000c4c7000100f699580e3007a05ec2ee85630292294436780531c8e4d445ac84cb0a8e39b425585b30926261c68787c90a2a2c74341899b0f620ef40bfc1b9106a4d720bdc3e7048e47fc723807d188238aa01ec0e3001244440a486cf15622d641b1879f0ad6264462a8c6f02fe287425d803c829300148a140fb8bee0d12077c0090f92263c4388c5119a6394a063c0091f1d03062f684e7034102e61e780c0815718140174035a222023c3e4899118de025c62a80ab146e05a472e8aa3162a2c7c50e856b0d1e00d2055c0050012444404787c9132231bc04b89991946152c4cd8835131e21c46558c5516c24d1c55c849f164a4a3463f91cb11d2037424c801508e203ec51a83ff1d55025e002800916362e2c0b48bde810b0d3c4e685d0806b002401a803d8b820c5418b802e8013001400440358b9a037478a4005800a00f42a48035000b03bc0024035807a2ea401e8b93007a00d45cd8695007a00140a480ab15e200d404b8b5f010a2d342b58995214205ec75d8b0a806b0524042874f000a00d4063818e810b052401e8085167202e401e8b92829f2ebc0e44149807a2e2401e8bb8814f029c576411383aa104422440ef9016228c3b08ca1096e341a060c40b088d02e601e90ea80030004287403d807a4b6a042c18100d900f60028bb5007a02141f087710ec6) (ReplayFast.packedGroup 6 0x246b8449780122a42135c00904d5090e004824289270024748448d800a215a019c009006511e60048d8288ef0024669447380123de2238c0052025077e00481de88d700246b0434d800a0d32234c0091865119e0048d9488c300243bb44558012472a066c0090199009e004802688a700146e0444f800a24a2223c0050aad10fe004887e887b00143864439800a127a21ac005279910be00293748847002439d4421801234ca203c00919c90fee00483fa87f3002496743f5800a4a321f9c0091271048e002812287e3002478f43ed801213ba173c00905cd0fae004919687d3001485543e5800a437a1f1c0051e250f86002914a87b7002486343d9800a31fa1ebc0051aa90f460029128879b001486743c9801210821dcc0090cc10ec60049094875f002461c43a980121dd2037c00500dd0e560048a8e871b002476a4389801232da1c3c00919190e060048f3a86ff002432840a9801202a20c9c00903250dce0048ef486cb00247dd435d801212ea1acc00913450d4e0048bde867b0024790432b80122562194c00907290c9e0048c90864700244f44303801223da17bc00911650bce00488ea85e3002445a42e98012378a172c0051cad0b4e0048cbe85a3002466742cf800a281a164c0090ff90aee00487fe856b00145ce42b38012201a154c00910010a9e00288108547001440a42a1800a2e9a141c005164909e60028af284eb001455c4271800a2d3a137c005174509a60028b9484cf00145bf425f800a2eaa12dc005167509560028b6084a700141f9425180121c42126c00507d9091600283f4841b00141f84201800a2e2a0fdc0090fb507e6004870883e7002438341ef80121f720ebc0090fc106a60028ad6833f001458640978e8224ea001c0031706025c5db40c78c1a075c08d84df050a4afa04bc0050012000c5c18ae9171600045c6819f018e06a49598dc3170a05a404b89a9134225bc62887071be61334306814a8353000c0cf8b83000206a44c88a510f924cb42d6845f03c3158c72393510a7a14dc0ebc60d0bd906a600286f900062d5c0638b1b033e19345c58b8d0f1e2e0c57480010aee31bc72e872300ca29443e4932d0b5a117c2b18e4700a64d442a38e1c80cb002463786e91cba14044c78c511f7636546b08979121624343a180650c0d031e0cf880f00062e345c180010c1a2d5c528932d018e06a47f38aaf170a18c43cf8c531be506ce01a81d7060601020cfc0050012000c5c581e1219a2c6c5ba8b8d0f1e2e0c57489f30106426c5ab81b3059634cc4d181b11c7e26444cd819f0bfe193c3918a69053a1db46558835160634c419d8da9086200d421780cf0ca50786002800900062dd45c58b8d15d20004041909b16ae1f2471f8991131e42bc0058c51160620041fb81d782be00d486e419f800a00245c68b8b1706263c6288d83132231bc380896b13e64acc5c28a9102d21ff43ff8025007218ec0cf90928393057c01a91dc80072ed4367800282bf18543a5822a829318c409a400382922e5c000857702be1e3c575800913ee2ddc854808316b21f244c8898f1332325c6548c6f195631444a38de3246e12ec43f8845108223cc0e487bf0f8615c4522820900060ccc3738a2d08e627a43ec86b4839300244388c5119a646ea0dec009131e314420c8e3d0bee0cf48ee41bb8bee1cda0afc15f176906be25080da82bf1b3c0d7814914a200045cb815f13221f2499585630b5a105c9a886450379057e0048aeb163a0ef44fb864d000215dc637800b1a8e12ec72e8dbd160a2e3c391873f0bee24d41a7815f239210020d7c6cf035e2944184880f0292000457581bb1322002c582860d069e00d48e485f1008219cc32284df219106be3678a5106120524000857713ee2bac5cb8b8f037606bc4c841bb8f924cac0638416835f00240b4864d18de25ac25d8a911c224cac54a8dfd09e61db461441a98bae261c89e91c881db203c8e487ad0f5e156c0764141a3fe1cdc0e08fcf1ece1d34183919e80d300140048b25140e2c348948313074e059c6cb86fd192205049218089084e0b0429588ab05e601940348f771ede0a3a0d1c71b14261ebc167830a8313062433685f08287002410486a7064e29144744115822a006200ac28d042200547e78855019e050c35a418583b602e209fc80f06ee07742ec9087068a31d400c40ed8602006201ecbaf0079022600487c4800300045da402f801239c2000c02f000a0224591800116fa2e9c5788b4d0bf61ba44d08c5103862e6c3e68ba8807b00140048ba916fa2e9c850828316bd00be04484c9011200045a68baf000a00245d38b8916fa2e4c3698ad50d1a17ec0178b5f0ad62a4c3568f8a805f00141ba8309174e17ec5788b890f860c4c18a8317161600f4076858525fa2adc0178053051a199a01ec009123a269c01e4089a6564dac0028089000204fc5c5909916ea2ba40558b83171a00245ab8b750b8a27cc84d88f70ffa1b1c3618420827f00045d78149027e44520bdc6cf156104fe044800101c601ec123836308ee02ac36780090bf60c245588b59215206a42b586a9128626cc1d440ab801217ec192832112420a8a044d36b000a0024000808901562e2c84c8b750d463cc42e28b03132234cc6378b1b007b1f7c548803d0fb502ae0008baf000202ac3e4899118de))) (q (q (ReplayFast.packedGroup 6 0xc8c14f829515d62b741c4846b004e2134534885909fe34a42c2858d038e15ba14ac99118de3d94142c119162904c63e4899b106a263c6288991195631bc570827113c62d1c58984bd07621c0423c83bd059611ac0ef85ff109a29a442c84b7053a071c81c411f84820a145bb8ae71686099c4f78131160248fc58c84a70016298406b88e313220a5440c811f0f910a161208baf0f922644637832d029a01a42fd9172829b09c40058afa802700b400a841900260e0c0258baf0f9226444cb898f18aa31bc4af8c5110e201640a68b7715ce099c5aa917d05ce36ec22a81e711ce2de401c8ec5031a211496880da83cf1d1c0a4c409029102ee31880ba829b00b4009804b175e1f244c88c5500b226644a3898f18a231bc20c80150f1e10240a6833b0bf6065408c86f1053e2b8c5ac8b5b074a0f1401291a700d61b6c0dc8554829b10244c78c510e8e052608a80350eda477416484df0291045601a91910e361c642008431050a13941e78114817700d409a84e50175004e20c802d03ce2ebc3e481ff029a2b840098278829b2ebc3e4898f10e23144189814d04d209541f482710e720b24364838c83ff2bec0cf811915f9079e5738267160205360058991179d00b600a814d05422bc45d48b7d1726079c0278b0b03fe2c8c1518b5f005a0a5c3c18785243600d48c880c283ff053400a8af103ce013c5858ad5172607f416f41e797262df45d482a103662c8c1518b5f02db05b4016cb9b001a00b4972416d8e8e331c0b641b384822e4c5be8ba914060a84350878f03660e0c5af82c11736049471792e50d2a26d44d9892518de25ac38080250072079c0fc8975113e258447f8c9d093a1bda0f3c701004a07fa0d9c30917262df41508b0b001626cc5af92e51b662e6c3b682dc829b053412781b3029a013c00a8f0b01061f244c7887918a2020c0f381f706760ccc4fb8aeb05962e3a0f3c2a3052e1db43c282c9057618c41fb811b02be00d47f941b3829a093c0a6804f03ce21e400a8f0b0366020c3e4898f11be3144199c6dd15a24b9456341b38e8e06cc0af81e3046f058c03c41e7802a053402781fd1e1506d613481778dba06a20a6c015029a0a8c0bb8af504f22b9c5718e3f0eda0a5c6bc417781061f244c88c6f029a00540f3825f164e002c3748353161e17dc39182f91b96362408e80410a72192411b81b5087a05da0f3c0830f92263c628814d0546005419981e702da0cea0f3c33301061f244c78c51132231bc0a682a3002a002c1aa8c51054605b486c81f707ee36f41a985f70e460be46e58d8903cd05b63a385450d7605b46e58d890916088c8e4807921c2051a1aac3d70a4e1db414b433381061f244c78c511322053400a84890a8a0ccc19dc26907d237cc15a4333891215140fb8c6f19ea0d4a0fbc1f7163d0cb656e8ae704f22b6c8a7864f22e50bfe1308268829b0054184814d15ea09e45738ae31c7e1db46bc82dd8e8e331c313414d802a053412f826907d2020c3e4898f18a237cc15a8747198e098636d825a83ff00e442041c599aa2ef430a8078829b00540e2814d03fb331c70f8cd502a247720a6c2db058210241ba830900ae179413090151e7207f40ff82dd0916120c820937f029a0e7a16eca151f7d0b6e204837506c2372c6c491e901d605dc35c814d09164dfa160c7470a8a372c6c4848b26fe05348ee41c5838a002c4c880830f9107165828b01161e1b6c57c84890a8a47dc71f8afc825b26840eb401f85ba007a016cc2106a50056030800100062e245c986d11672175c3698ad517522bc415081c5161604b459191b7058200345cd8e2f006e0d4c61389a7134226b44aa88bb18a220d400a808905923ee429280b7062a00b2160caf117522b542eb81c504222c2a096c80f21760c241ba8409025a10ba0e2c5630f1e0a84501800b076626cc0e28b23101e261c85d83750eda0b2415d863107ee142434042118c1a083e1a7803506222f720e2c31300160ff447189b3072e3d4415d8a61011214ac160820f04223a1a040c40903ba02041bb9300803f0c241ba8f671a1209741aa84430226007c80f414388120e6a030cbb50002000c5c48ba900c21e3c15091b716462df45788a030aee2e4c36981c5136a26cc4dd88bb18de20d41ae92370e0207bc0a188290d5e22b442f833306760afc18b8d14838b2e4c3698ad51646428437e82a905922c2c1fb876d1c5e39a417f80c382be00d421e89cd073a01e40c3811b0082139c27280c280c301845da414386ba48dc380897480c3000c0008af116be42845d48b7d17120a84501857717261a343688061001a2e6c71792e5194a26d44d985ff0c022554637896b09560d74614884100d6050c47a82da80c301840e48b0a80c31b4c56a86d116722d7c8508ba916fa0a8450183130016249c4d98479055210fc16482150c561b1c55b85bb134e16a41fd88bb00c2082461a400980120712021c009008507b600481ec835700240d541a780120cb20a2c009028900ae004802a800b00140d3418d80120632277c0050ec913ae00290fa838700140e141b1801206c201bc005006d13860028616851f002414744d3801233aa268c0091a71133e00485c28993002471e41678012059a260c009191512f600285f48977001475144b78012349a255c0051519127e00285b88933) (ReplayFast.packedGroup 6 0xc4c005892712b626cc08f80c916722d7c2b585b1093a126c0c08031173604947178695193a010c17882c304da24642ce846d12e901be407830900dd00c600a874715e22d34064880f0542002c4d9803105761db4803871b0e32267487e86be8063203c0188ad506120dd4037c11300dd047e150800b1366238c1d9831314062c8c0c78a4107fa365c0448427064e1e0440640c985420ecc1898b9301a62d7c5cd81250ad61a541f88721134e03740eb81bb156d02f602e80bd05fe03242e48130817b0174009878f0ac602f408f8279050609c412a819f07a23c141d3816713221bf46cb8cab119a0ca208fd14f023e274c5708aeb15ba2b6c571804d07fa16cc78283ed06b2263c4cd8c51106a28ac14d80ee823f453c3268015023e002c471899113661f242d69111039e0ff437e8d97084a18c43b682e30a52417a08fd14f15ee42d458289d715fa2bec6dd85b31e0a138419583591322263c4cd8c970c0a28c414e82991956314441a84b70c660644235880c817b193400a80bd059e09e413482710872067c18980d307ca0ad434a87d505ee246445b896f1e3a1b740d490bb0e4633540fc81f30c2609b439b83f509e628d205ec80f002a158c0768c5518de02f44e98ae115d62b6c571804d1e0a16cc249898f18a221c423b8a2b1ca60a3416685d115da01bc0ea86470d0d02f600580bc81db203c2b1899113661f2488891ff0e6e18c430985d1059233543b688f8817b203c57e8afb1e0a263c62880d323ee02f472d83bb061242ec1ba83f7085d034e40785630e8e01bc35d81d50c8e104495785d10d0d02f64c8800b1e1501fe0058c5c80d31d1c964854480bb004c00a820301a601741508af117522e4c59c8b23236e01a41088b5f1736003424e81ef134e26844d688bb124a314441a8c9d0dbe02241b282bd03d633b2034c2a1164600545788a0316160c4c1fe800b14c226cc1028d9719ce38ba02ec013002a080c87f80d300260054101806905fe0324108820300fe05144cc8ca3132231bc30685770c9a01742df854b017a032e36e86db158502f65998b8f15622b3c58e80390dd20d4c280893502de417202ec0bd18ce087402e407f8c1a0d3c101805b0b7e1f244c78c51042201fc66a8151019617c432287e280ff18341a782f91b9636243188645023a0b2400c807f0eda2342034c0d3002600541018069028a26444c7899b18de2334628883501da274c13c8add15b62b8c56f914f22e607bc23383fd0b7a324c28083ed020b0a3c21240ed81da0bfa034c24d0c1a0054101878f0482041402d85bf0f92263c62880691af244b2034c0ed00d1016e05e805a820b18343a385451b963624245937f21c21c4c0c4859681a7004c00a8203020a2e4c59c80d302e5041600a801304060bfc00980150406047c08280c9040603b40a241058406288c40781b50c1a0d3c00c8301030a04fc204880f19aa04142b0848b05b247142cd4105a08201e413d8104836b18342ad8645203217b466a84d7075505163e482eb021e16f461f413181da1f2208fc01301a6005205cc3090776203c820821919aa076c1a280b881db2644005929a81a70c241dd860d04060dd406981dd03b614d2069c80f068a3d9c224406f8e8e03b201ec03d169900b621082850979004e00a802d0026013c06982a115e22ea45be8b93169a2c2c2fd806f164646dc0e186e91736003471789a90d2a46546bd896f07ee18c41fc81f304ca13341cd82e50bd901be5a68b7d054217ec5c98419175e04c45be82a10bf62c2c50186a1023e26cc4dc8c6f2062251c6be86f1074a0f0c037411f83ce2c2a069c02d01a6047c12f8b81086a2bd413b8421164d047e0098879005a004c0698011036a171414a40d38026093c0098879002606d40168013002217143e48015032a034c20c811916b2264463785fb0de20e942e28c550286267474685850dba3e1a05dc0dd0dba2a72009c02d00260a845d48b7d169a17ec05d8b23236e070c71790a11af502ee5a68b7d054217ec5c98af1002a10645d780bb0706047c098cb9b024a38bc34a8d7d232a26a44d0896f18a207e423c8df3058a18ec46d411f9726003e3a38b7d054217ec50186a116be42842b58149136a26e4181891d12a6251c18a83172086006c00740bb96fa0a842fd8b9315e20054585911906260ecc0058d8b134e26a420389b3040a25bc06b8ecd08f2339c5cd8e2f0d2a3ee419e84030289004e01680150d42004c5cb8b5104be2e04505843515ea09dc3518f3108422c3c4c88999164e31546379031128e111c378829f074a42940378b9f0fd63b12037c78f0df229a427d80bb0cb9004e120802d0f1e004c08f806f16ee2b9c5a1826713de2c641de8baf0f9210841ac8991132e263c4cd8c970c061814637896b12be314441a894d08d6022409888e716f207a434a803914fa009c11488970a4a327412881f1046904c61338b4315ce2c6421087c9131e21c44c88cab18de181430185f7077a0d644f780150d421e3c37c803514d23d8c263829d02362d548be838d19e218c42d18315143501be3c78015005a004c3508baf0f9226444c7899918a221c44a38131052a09a4141846b08f2315412a83e9087201bc39c91a10592006c36481ec852b1f244cc8947131e31444c88c6f18aa0054350878f0bf6065463b84d10de2)) (q (ReplayFast.packedGroup 6 0x2e7c055869505e60bc44d389190de20cbc2c3401b802601ec05f80b3048e01f411784b106c603b4350808300560fa412a826704d209c419d83e5056a10e44da89b90d2a296c48e8925128e1b2c18a8325062e006c250850f0b1100ae0098247234601ec03e8239017e2754059828b045e014c258836301da00ac204839b181641040ab8129023900ae05f86a100260d8c03d841901061e3c01589f716ee2d645a390a9160a0f840558303087e0022015c01306c601ec20c80830f1e01744ad89b3023627bc5aa8b0116f245f45a1832b07661a547dc87d513420b9c01c802b13d9046e0418479023628ac766885111f6048c31a92e523120022091cb5b167e1a5464e8df308ae4be208dcafd25ca2c1a02ec05d00162c048ae8b07216a02ac52d40b3816601ae035854481671d1c123807d04720c2453d805313aa02cc21d92c700f2139c8f4824a8213264400581ff160103b620c82db091e036c87f805f85fe020c18e929b0016249c4a189b31d9a03ac5ac8b3321522e3c6d9843f0ef62144433865709723f0c02f866281d71b6c59592e51669036e24782db06121d1c2a28d890d76372c24591e901d6088c9bf85310512051c8e484e9016d02fe009824706c601ec000932b042a022205dc6cf155d02e611c93aa816f1d1c8e487b0811b1b6c5524009801626cc4a18e6703260022044c17b155d021666a8e3700f101760a68ae0808b348c37840438ac6177402240319e0a314c164402b8c061ccc0eb401588aa28c2009c013002a0174018838300560a845788ba917262d340218b2316be01945cd800d1c5e1a541a989a7135226841f8896f18a20c541fc846706ca0aec05b826507ee0a341cd83a302a20912032c747006a103c6f8921b010a0062021c05d00562e4c5d48af10062004c00a80b91c5e010c56a82df169a2b545af856b01722e6c34a812505421a842588563017a2adc888805501ba0164436892712b601ac26284950b4618c4032406b890e11f482091dd028605448c9811c80cb102405e9111101e1b2c12481270372387c3429041210a0e6202cc56b0d2a31544b58ec5143a27940f98315062e13f4228850e80a331bc4b581fb054a07ca015c03100ba004c00a86a100562e5c5a8825f14162bd40288b27077a2d8c3f58a870b663c1421083591322266c2fb8605195620d402c8b9f0e6a2934762886711260c5418b80db09422f9c6b7819d021218cc36e821280b31c8c350878f0df2103c2158df114d2137c2738019051a0a6c323807907ee02fc0d04051972e02e40218fac805700c402e8013002a00ac4e98ae104f22bac571804d0b663c144c8898f18aa31bc6288871092611dc0288add08d6394c14683bf0ba20d6439a820f15d9014657580b9008631a2015c03107060174009801500d6014401589f704d22e3c58e8b4716b20ef46dd85b31e0a0d644c8898f192e1cd4637845514522532015c02b059e0a0c13882550872048c15a8f0506561a544cb898f071a257c6288315062e11ac2338a1b011a1b7464e889b02f900ae32686a10f1e02ec098802b0f92046c2d6911101da1722015c3bd1322265c4c7899b192e31546378cab12d6257c628883500b20b9c1a986e908d6022428080650ef200e46f98a4d14fa07d442488290dba226444f88b1110e00ac0e582be80cb4ecc5ad8a6900ca115425b8117101904c64ed8b15039e2c7c2b58dbb1e0a1a543bc832b1322265c4c7838d18de257c6288871062a0c5c1738039031a21040b28c9c817719343c789e316262cfc5a480bb0f921b742d69111158a2ca4076c563008b011472380530c8a14fc6418529037e01e205dc3bd1322263c4cd8c6f18a220d41a986e900720d9423584670a02023449a88b102d61b7415f4065956629a414e863280a301ac018805d002600543a3840f1be200640288b5904d22c745a385b3084217dc1a74051802600543a38031081e37c400c818b00d60174032828304e2095421c81231e0a0cac4c8898f133231546288ca308d6211c4268933107209841418013002a103c1f184b1024609c43268241008a014413a83f507b2377c27e860880cb103c37c86a100ca03b42e487c90e8e103c6f88035017503b635086f90e8e103c0328df1006a03b408d80bb822a02ea032c64d0f1e2c4c59f80650f921b748888b29008a2b1205dc40f0032191c05d411b9e0a4e7a08acf630032191c0e98111036d03b62b18747081e32ec00c8647008a44443e480bb9322315463780bb01931ba42fb811a81772c545519383143901162b1804480cb01944c8406b8062017400980150d4202e402180bb13ee09a45c78acf168e2d642b58dbb0b663c144c8898f18aa31bc4b58c5110e21154173803908ee21040358e53083e23d472d82c50e0612c405e8ab1143a30bc23a869b04a102ee00a8013006202e402180cb0062005400980b9008605dc00a8013006202e402180bd00ba4444258838308324e7435080ed18aa25ac05d86dd0f92263c628939d1a9a46645638f8715a218fc31e8e5b0b121a5446d8c2f058a094205ec80f23fe077439b86450c8e174417d801881731d1c207840b022a47241a7860f03c61742021c3bb017241043098cd5073100c602e803116a2097c5d48af5161e002c4c88f0516c500c602e80130c9a005405e82a114062bc45c98b4d1616) (ReplayFast.packedGroup 6 0x11342508beb1ade18c408081a10472496202dc00300020024027c60d130a4c72026c00100060024021c091263900963e38024807718fc2028396804b0004001802516ba216c2de934d166d00962d68ab506a217546ec8b36801300fc00080e10002002411980011fee00ec13f80090b7600043e4898f18a2106403f80030daa2d648548b051c7e04641f5876d004a322201dc0030012000420c8b7b156a03d4254807f131e2c2462890a716ba0f6c1f5843f0592046426481bd191217dc252400980121b140008f36801300045e2800104fe00fc01d802b001200047fb931d01060e0c350800108324d3402585fb0156010c4fb8b9116b242a4181879107b60ea421f8eb111b60cbc0c98498808717ec04180010daa27fc8538b5d060636cc36386c3079100fe00084ea807700ac0008ff7022e00e49a6827f0106392c97785fb00163dc449389431366269c1918ecd07b624742018f251492035408393628073000498e402b80022ed200bc3eb047a42a2004c0011fee005c004931c804b10246f58281003e1d4430a848b09be10dc28c401f80764772004c0010012020c3e48419042a012c00d811926c9006e000827e802f0004009c269001f1b54137400980024c7420c8215175e04243e44005a3c2232c578400180260d5c004800515e2003c55b835f06b62b545918309101e000403783bb0a5e203c66a842f03b63d9c068844a80030024002800f17121fe40008af100262adc1ad8b23101e0d7c56a8309130e175c00b860d0149005e0098357101e0c24089801e801f00145af8b9317522bc415080090026003c7a28b2315aa005c0218b39093a006c5a685b10ad60cac0128b9b001a1a5472e89a71342254c49283f118a20ebc64e83150aea3ee2012c06500d1006e306805a802f00145788013001e3d1456a8b93001200045c480391059003e00280130012003c00b8b9305be02c200bc009002e00145af8b9315e20a841018737169a17dc2b5801b16160ecc0698b9b001a1a543ea812c803702f400440178012203c0028ba915e20a840008b8901022c2c00589b30ff2203c0e091ff004a0fdc3188e2f05650016004801306ae005c57a8aeb005603940478309101e00fc03783bb014e006c0028fb907ee1124221842f03b6094c85d8bfe800b004c1ab808f01ca0c2440783bb003626cc36d8adf21761c8c66a842f000a076c07d8f668057005c5758009002600ac739803f00864cda01fc01701c500e62ec81e08057005c57580090026003c36e80b0804b203c0a040178012004c1b1824707ce003c5588abb00260d8c12383e7001e203c1848357002e01bc1dd80a7003613bc4d986db1f722a941fb842f2175006e2048a6a802f004c1b1824707ce02ec007c80f061238ac6b181dd01a23d9a004c01300120a845788ba917262df45af90a1002e2adc2dd835f06b62b54591801b03662d3406e85fb1abe4b3448c8b0b18a2003c9728b9a80372bc40098b9300022e243688b890d1a15dc1ad8b2314060a8400d8b0b03922e6c00692e5136631bc0d383210955006e346831300160ecc1fd894313660aa41688a0f0c5623c44d3870b12aa22ec1798573103a082435a833901b2025a00bc00916be2df45c98ba915e20a84009801b002e3d1459191b705462b540b6803c802f006c00490a116be2e4c5d48af10026005c59c90bf004a1b7c0584025972612745be82a1004a2e6c0068c6d02422d3416d8b0a804b127420c811716fa0a8406d8b4d0ad617ec463800f08d20cac19780df1616101420189c30931005e00d800921422df45c98ba915e20a840098357004a013c585840906c2331c5a685fb00d62e6c7178017064235ea012c4b108321a8408b878f04820db446489170ded006e0048b93171220b45c4800121422d7c5be8ba915e20a8400985db00363d1459191b715aa468c01f8433161600945cd854f25c9009601289b318de0322012c2a907e60fdc061401b9712000400982150da602c2004c00915d64cdc009800915d6006c57a86cf15d201ec5718ae7004a12242a292b7002603942448545014e4b944d9896b136a24940158163038900ae34a801306ae0c2405c8f75125a00ac24a84bf13261b2a015c489198e1c8c66a81f320ce4382012cae315ce4f4c13c89d300f61064041804d0bc204bc2fd83c714ee254c4b28db280374cdc57a86cf15d22b9c009807b0832020c9a684b115c64f4c13c89d300260d5c3c7804d15c20cac2fd83c70dba24744a98abd20863ac42d285a317d613dc06781010d8e3eac1dc40098106004c03d8363017e006c5548aad15762ac4046863500260d8c4e582750012029c97289b51366254c63784ef0e0200e40128845005607f42b5812e8057296c0d785a2801312c431a801306c6272c13a86a108321e3c3a38cc7025e02ac2fd8303087e0524004812a803702fc3508013048e0d8c03d80ed003600ac87f824706c6106402f804b063a0bfc04180ab0bf601744fb8b59166642a45c786ab060612d46d98c6d0df60f2202ec05d136603aa02ec5fb18aa31bc378832f1d624d9a015c01306ae01ec12380bf00360d8c07685df00561d1c18484090c4e472408881d120de04ec12c86ba805702fc00d801300f60d8c12380ed00d1006e009807b06c6091c05f80ed010602cc00d825f172e2e045a8834d0fd6)))) (q (q (ReplayFast.packedGroup 6 0x27b407782ab05520aec3be8b910c622e3c4078d8506621a1c80c81d50f9d0076000836f1c022d645da8a5126560c2404c87170abe01dc2768ab1082e03143cf8b77215226444c78c971c7e0ba46378c510eda48cc01d843f0f6227d43a584d2803718141db86f0802b00046c2880f06de044c391816923921eca009c0130d9e4264884401396ee4a2c915400b8002088410b8fcf071d00261d68b771562193c7c0400784d20016367820080070c7c000c003175200045d08b930ee62eec0028b2315e2001c00a83571e8a0d6c56a8ab700122d7c36b8b3900a617746418c75001626846288d9705762c2c1fb8453027a076403c822304c602848f2400b854200145918b4d236e00045d08af1140607bc02d87230a06004c4d9800b1616103c08a830f003900560018ba900022e845c9877305421b345dd8005236e2c8c5788a03000e19340048b4d023e2c2c5af86d70db20abc59c8015134e26a44d089ad123a22ec4be8c51106a11847e282bb0982004c1fb884d08a6220c487801b09da019c30189e5156e072c02983790bba10b409e82e303b24df4131401b8aa2006c39e82ed0f39006e44889751e36037c9d8401580062ea4003864d17262bc40028b4d023e2c2c0008ba10ee60a8459191b71776280c0f783730846016c39185030f321e5c009840f230a26e44dd84cd106a3d4451484a30c7a14b2009c4611f8a13044bc4009800600045d08b931776017c003400380024b6c0008013000200140ae8003000200a40048015276a392a00ac029001200144c8898f192e31bc1b986d513ee2c745a38b5908460052004c0070c9a00040028b9113fe2c845a590bd16ba216c1de832b1e0a36ec21083591322263c4cd8c970c0a32ac62888351462119c23584b7053a2134319902480070004070800507ce000c00390770071001e0008ff7000e2eec1508005236e2c8c01e800117422e4c3b98b7d054200148db8b2315e200241ad8ab71e9235ec02188a880132e4c0008ba10ee62df41508005236e2c8c5788b5f21421b5c6d98d7b167226cc4dc89bb0bee010c6378947106a1b0455b879b06a5001e0008ff7007e006c0008ff7010600fc002807b0f92263c628800700020022003c0011fee00fc00f8c1f000e001403d80030002020c3e4898f18a20f6c1fb8db30c6a3cb40668421097617dc808401f800a01ec00180011fee00e49a684eb0037001403d800101061f244c78c510012001403d800101061f244c78c51000e006c0168db30bf63222003c001000e2d72004cae71cd636cc5714007800a01ec04187c9132231bc1b9898f18a22d544f38b150e0211840ef8024800b00245c98001174222a40048033156e2bc400f8007000a2b540308b4d222200045d08ba900561a84258804b16160174024404b97262d7c2b5832b0ee6280c150831300164b3449389b30c0611dc15d82ab141e269c478891d07e24a5c50e403380122e4c0198b39000243aa019c01f00122e4c0008ba100560244157402b801200045dd401f80122e4c5be800117420a845d48bbb0ee61b3400f8b4d16be42840158db2803f00040048ba117521dcc5be86d7167200241508af117522d7c6d989b300162c2c6378001006608c400f8751198d00ce24480430095001e004800117422e4c454800915e200045d08ba900d22d340038b93177600cc03782af009300245cd80010542140c2588b4d16be15ac5d08b930ee61a843268af1140610640488ab722220164195892712f626cc02482bb11b60e04162879d093e0fe41e283c312da24740cd406f80122bc40008ba1175201a45a6800716162e4c5dd803300ba0aba00fd041003e0a040a1406b8c1e01aa02ec05d0ba201ac820807902a20b5c017406b8ea2060a003cb5f1726280c150831300160ecc4d9803b1ea6130415589a711760fc419a86970d32035c003406980c200ca032c63100a10186004800117762e845c9805fa0ee22a202ec753056d00ae5af82a10bf600045d48ba115e200ac25884ce809b14241fb9194809700245d48cf30541010e2fb8f5a806700245d4800117422e4c3b980610d422df457882a116be428436b8db3167226cc0058b0b00562d349a68231198e318c1e7815102c605842f884e50e2a1a4c324402b8bf600ca012c3a912f2498c4ba40098002004c0218009004a2bac1238363156200040154025804a010c575402980020382012c0250d8a00040048003009a010c5cb840900ba2d64012805f0c6218fc31e80650096028c4c88c6f06e600a417383c5168e386c0638b8e80cb10245cb84ed1b76410400f8b470286088c5f4860d04fa440c0d0402984822e5c204805d16b227dc3268419105225d444388ad1222073498c86ed012200a42a88ab1082e08b44cb898f133225f46288ca304d6049c3ce80dd0e46331c5a3405f800600c498c9077168d01763b69125252a37ac01782810ba1016e1b9842305ce25d2026c00101c200943628003004a002436a8b0500fe012e0878091082d010e36a8024805f0d3c1888018804b00045c8839100022bbc004802506c62ad4015c04300550096120802500022bbc5c880090c9a106400187c90d4226444c7899918aa31bc0058c5110e2328c584804d156a016c02580dd05ce2e945ae90bd13ca36ec50e85f700ba1b6c23a883f11ea049c445802e80bb) (q (ReplayFast.packedGroup 6 0x3fa009c001000a0024009826905060da413a86cf264a0802009c00500120d5c00a800f0026269c4d0895318a24ba41eb803f16ee2d1c5ac841b163900fe36786c70cb10056000800500124e5c00a801d8a760da4044401580020b1c99540058002002400a8269003a09d41b581a900e2001200ec01504d2098401f8001008e294200ac0150066005400e802114a1010e0008d85101e077484384630d0e183c2e883dd060e0ab200ac001003a005403892e8802b0004004835700e20c2400a932b101e261c85d876d008617dc02640438002261c3b690bb101e00ec2858043148e0bbc7b34043874a38444d08c5102960b2201dc043249e000200ec03b003a0172018c0010e8e01241ef8d5b068600c49d6405d94a200ee0008071271a000403892e9000201c4995800100e2013c004835700ba178401d82fd00c6137c03040638c6a01a44d389a1135624744a98c51128e36cc89a85fb0b5d018603b83090e9610ec96393a080770004038804f00120d5c02e85e10612020c1ee803b00d226ac4a3806700c60fbc26185430ab23d9c030844080d305a424b8d7d1c92426201dc00107ba01c402e85e100d2139c27283ef095e3d9c2618a470f4e123401d406980020f74034881f201101a6246800080cf00041ee8343091a207a030c1b90cc6199431a914c80bb000404c861500b2179407391c280b3000404c8615061212142cd859300b20cfc53a825d097e08e404a84db08c9016600080990c2a12142cd844509b6207a027c001008e4caa01dc00106f60f741a08031042e08841c940399b32000200bc59b090647a2007d017000100260078009000209a49cb8176801f005c00792da804b2d1c2e68ab0801f005c0078009004a27dc5828b1d22c62e4401c8d7516b2013c5a393b50ad616cc4c8898f07da0e1c0778c6f18a2021c1554025802e002400dc0010dba1b5405a4017801e002400b8059004a2c3c59383ad16a2282c5cb864d00762e7c34a87eb16c63c142d9838d1322265c4c78359063231bc4af8871003629f444b8937035612845f38d6f033a190c0458f030d961b7411a403b80022e5c674805f0195009600b800f00ba27dc5828b1d22c62d1c1d68b591e0a36ec2d98c931322263c4cd8025119a314441a803b020901760008017001e1b6c03085c9253603c402e40618dba016400b800f0012017c0258ac7158a2b0455f919902a5017e00085630e8e01ac2a2840d03321aec23e8079043e4eb419b81470032056405b405da56a2c4481587c880b3005c0078059161e2c9c5c0834d16a231c47984059801e0a8c00b800900b200e202dcc810001016600080830f9226444c78c6f18a2090c1eb87230eda1de438e8ce90345012e9cb8000802f000400b800920ee4e5c01940178012005c5cb8001272e3eb200bc00f002e00e65828b1d22c62ddc1d6864f06fe2a6a00bc009001e0a8c04187c9131e31441eb876d0ef20a5c38e400f802e09a402c800e802f005c5cb90cb0002005c5cb800900e23eb2016c04b0071005e000801700b200241b7804f005a01d403983df0c264f4480492d51b9e1e249d68827131e314402d84e7103d016e14983ea806300042738348805b00040048059002e23f498e860f009e01ac2ae9125005a1c8c285805b0c620b244da8e4b192e00c49da8b5c80b7000404e914101fa444480483a506b100b62ae84870c1e146426b84db095e040c015d3930001005e00080830f92263c6288059054e00241b7802d11fa005c631802b09be1c649a78f35228a28cc289815b01390166000800900e200cc02c80218086008202cc001001201c400ec03300720072029c8dd0001010e000880f06de01d40ed86131cf60d147b34021800201c401f8055008636144078cd511fa416426c860f090e0c0401085190a6e1e32025c0011b0a0dbc700860d19aa23f4245934f0a32138c2cd4049800200ac47e401d807e178402a8691000200fc02a836f07ba23f485c8cd708fa132c057801d0d71010e000836f1ff610342a28e1f00f211f41ee8c9e807f1c14000403980020dbc7008cd511fa122c30a8cc7238500ce06588de805b00041b7807307be497496a830c805701dc63184df1e2d00a61a08000803b1eac0d24009800e4ba4000801d00122e0c5ab86d514a200a43e48f0508be2ecc2e58b44805344ac4f98b03163626444c7899b004a31bc6288835221220ec7dc829b0a0229a2004c01d0d9e27dc5828b1d22c62d641d68a51265600245a385b31e0a324c1ac898f1336009404b8c51106a02a4212400980020eb45ac89f70aee1c5c0048ab1082e19343cf804506b200943a0873f126900961fe83ec803b0074003401f8002175c22c401d800210641b7801d17062e345818b5713e6007c5a28f05023216cc2b58991131e2dd41958c6f18a2006c515803b01de0aac14683b5059a2e1c2e881ef170a361439180251cf601e47b386452031009640785d109be1c6428c91c909aa124432381d50a421a1200fc00106de380400e8b830832007c36a8b8714a24cac2eb80ac803f000c4f98b5716062e345c18b750106426c71f87c90eda1dfc3c090af2576263c64b8e2d18a20ba41e3803b0bfe424c14683c0803b00041b7841917aa1b3c4fb8b9716b200745a38f051b7604642d9856b1322263c5bb8c6f18a20e1c919801b0076) (ReplayFast.packedGroup 6 0x24003809f263a001400880170c1e02640004017800a01bc00b801d013200e4050401d890e023a008c0070012027c037800b1c96005c13f8ff70b8e17ec01187c9008a06544c883a50e4631540438c25005500260128049001600440198017189e001c002804d0012007401391110f92264462a8c6f007e07ec04380bd0e46212c6f7811c804f001404c860f004d007600280110066001c00b88790b8e3cc44c88c5518de1bc40fd83a50e4637bc00e803f802e001406780fd0b1a212c7784009800a02d43a38035007e01a470f8def1be20a8c05880790616068c0048e4d1839013600280110066001c2fb85fb10f201a40268027010e02f44258151023a33546f740278ac6005c02a8005013201fc013875b190601cc6f78ff50cd60682026c017000a03f40488077004d01260258006807303f40484027800a01fc03e8084804b002c05f401d817a021c08e8075237d002e003800b003a4c74036809e803b001c002805b0066003e24480b70116014a005c0070096027c37a8032800f0094007801d000e002c9b58bb5002e4ba43e48991131e26646378c5110e2328c2a58049009a05a41ac82fd0ad6115423b80390d9e2e1458d83bf004d00e60128007001e00743e4898f18a24ba4005936b00922ed44c88c6f009a005c17e856b10e211dc4cc8ca30a9600e458e404d80d20012024c017004a003c00e80070f922664651854b132231bc62a92e900164dac35b804d092e01140fd86f9053e0bf46dd8d6709261ab45344025800e002c03386cf0049003e00380bf00174cac5da800514a2006c054800f02d2002c00e804901060d641d28081011601e427687c9132231bc24b8171014601ac04a898f18a20bf404d80c325d20194318864903ee119c21f86cf0a36482c4fa401d802e0072007c00f1769002e0058a508047005c05f8c4f015a0014000807d200603f401180c1179a1b541b48ab48183000403e8cd5018e0302061c61509b617b2060c0bb00563444259405b80de016c5ec8cd50116028205fc00500f6005c45280be817300d483440b78196166a034c06900fe00d4103806881570fdc169409185ae118c2f840299dce07ca007c005001e00a2032cdc302d22e0c5c68b85215e01946f94025802e0092033c01720e100a60af803501320e841ce8fd7069600a2027c07b02863f5c05b401f8036013c06180810182022c0648e3300f211fc26e8a4f08ca192400f84ac801700140338091017201ec00b840920d2024c7d8825708861104702867f001501267e78014805f38148d3400f800a005c01780ab02be00d404c800f00f20e74045816303c9005e00b8bb50092027a065c61502c6028403a807880034b5400040c9888a0002063cce90001031622d80008007000c1e340c3a53a000205fd009000102f66d5800081772f6c000407180e2000205cc197000102de85b8000816b103400040b38416000204ac0950001011e02380008163474400040af8a1a0002056cf95000102ae9118000815348d400040a7a34a0002052d18f0001028e8ac800081434404000409d9b9e000204ccffd0001025e7b9800081233804000408f978e0002046c36f0001022e07c800081132f840004087868e0002040c343000101fe1e9800080fb0f54000407b8796000203bc33f000101d6113800080e7087c000406f844a0002035c2170001019e1bd800080370dc40004017802e006c0248032807331445ac8b47171e15ac1c380270e6a0efc0f74017800a006c00b803900ce01a62e8820e802f006c00b800500020a8c99280670e8e00fc01a8def034603a408691c880cf000470f8d991ffa01e40a880f31b5646fa031c0011c3e08fa00dc01b14a1018628e82d480bb000407b85db24a616640b1861508f601e4880821b023a145a00dc01b000d00be0009223006a1744020802f09be2a5a00dc0010036082c995403f800200d401f401b80364caa027c001042e2f4201fc28721163ff43a5843a8037000400b82c723464dac17e804d25d20a8c00d803f092d013684c86cf07c100fe4d08c51271a106c0fb401b800a00d400d839d07ee105400c91c90ab213943d6813500821c8c3188c608037000400283a51ffa157c00280350e96137c11587ad026a17dc3b686311af5005e00d8001000a0f2c00b837d1ae60d0c17a80e909021d6c35c401b80020df400283cb002e0d0c17a80e91ae6006c0ee860f069e08ec20580190fee3b4a00dc001000a0f2c00b9315054e00041be83cb0812110c4358142802f013c5284013800223f40399078800b004c00b8005007e006c82d403f80362e4200bc001272e004e0028bb4801f026400040099dca0002002c0050012004c00782e1002e0004004803f189e0d5c52880330dba3fec6cc85630bba387c5608abf00f2107407981d9030e04dc34191e90c6237bc3918bf0807f2b3c1b38b1c801f00140048357009a008c367800f007d0136000801304164cac024d325000100fe55783691635008e55883691639005600085d708b23b2411c8217018a0c1412e4013800a00240098015002f0a0c1b381a8802b0024002801305c240bc00a801706ce346a00bcac11596106c562401580020024627835701ee1cb476d82b108e2083492e8015269a3cd45118017026500560008009189e1cb476d8471079a03dc1ab89b10046))) (q (q (ReplayFast.packedGroup 5 0x17ec6be9195135226844b78c5103f211e4139838b141e15b41ca4011805a000a004c26503f1000e0008b93171222e40008b9317522e2400180111646002400a8b9b001a38bc00d8b5f169a15ac346801f156e4444239832b004600644bc4023800200145a6856b065600345cd8b890d1a240c0118025092e269c4d4891d12de00a46b34025800a001c301860512e9008e0028001001a2e6c5918b890d1a482c1df89a9134200dc4b78c51052207cc6f984f102fd006600282b907fe118c00c401f80022e4c0018b230012004400a800d17122ea471786d116722e6c059801b80022d7c5a6856b0d1a053a00ac00100d2070a008c00117262e2445c800117262e24008860d0002006c00a882c802300140008ba9000600240118ab716462e245be90a10b76071c0d8801b01520094008815f046e007a012c001000a001c5af8b930d1a1e3c2fb85ff003e2e6c0068e2f0f424b9465c89b318de25ac905806103e5007e0af8099003d008e0008b8900ba1fe200ccfb9002f01444d94009800204e400080051712000c0048023169a005c5918b0b003a2d7c88880250c6200ac2378057003217dc44e8cc12351006600d83110bda17c42738093004e405400c402b8002158c01585f70ba2113c3a683051ad100ae2b1801b062217b42f884e701fa024c0138019197638b40bc8080804f006c0d6817502a900960028001000e2d7c5c9868d17521bf45f88a9b136a1d0439f860512a60fc4420873906360c640b240238002005c5c98001171202cc41640098002005c5c9860d0012006c00a40178002000c5918b0b003a2e4c5c481c3002e22e200ec001000a2ea40068e2f1a69005e000800516162c8c5d48b7d05460ff41d68017156e071c5af90a10b760b4c5f889b913761c8c4a388350cc610a42a182e30f6d005e0008b89018a20b2008c001000a2ea45cd8e2f1949002e03d808d20d2010c07e8080800700040018b93171222e4000808d00862e243688b392176002c01d850b002214c404980408023118c2f6400ba176023405785d08007001c000800517122ea45c98b7d0006002c5a685fb002226345af4011800201ec0088035011202ac5af4011800200145c98b9b001a38bc24b8fb913520fdc4b7839b04ca0fe2005c003014a01ec2049069005e013a004c00108b9000e0008b93171222e4000800916162e245c9882d0002001c0028b7d169a17ec20c8b9317121a345d48047175e2adc5af90a10ad6263400182f3072e29bc1c28498801300045c48b93117200045c4882d011a0162003c001140500161508001800e001400082690daa1b7436d826f035202ec12d40018016) (ReplayFast.packedGroup 3 0x2e6c00680010d2a01ec004800b16f9004e003807b01710046000800700062ea43b68e2f0e8e025c200400f8002001c0018b9300b62b5400782de800f0014000800317262c2c0038b23075a004400e803d018e2b5402f82de8023000458580071646000c5c9801d00021d1c063810a800f00040088b9300262e6c5d48e2f001a2c2c0038b7d0002000c0388ad51726008416f40138002004c3b68011000601c456a8ba91726006406982de803300140008b5f169a15ac5be8baf14bd004e00880030e8e1c6426f808d0062004c04e4009800200145a685fb1afa46544d483f712de00241cd40078002001c0028695169a)) (q (ReplayFast.packedGroup 2 0xc0028bbb1726012c1574005800600045d040038002000c5c980051672012c0b94005800200140018007001e002c5918015173600345d48e2f17261a5400480631c3e00441fb84130576118c00b401181320e740a880fd014e01e2004c00117522df401e83a50011002e000800f000e2ea45c980110026) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458822 : (runProg 6 (evenMask 217) (s2458822,get4 s2458822 0) p2458822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  intro h27 h45 h52 h58 h59 h64 h91 h122 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3234 u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3932,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,Z2345⟩,⟨⟨(R u7 Z292 7),Z3467,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1039,Z4001,Z1039,Z1039⟩,Z1725,Z2482⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,⟨Z1198,Z4082,Z1198,Z1198⟩,(R u6 Z1925 6),Z2707⟩,⟨⟨(R u70 Z674 70),Z3833,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1418,(R Z4146 u127 127),Z1418,Z1418⟩,Z2128,Z2824⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3948,Z882,Z882⟩,Z1599,Z2367⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3519,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z4018,Z1079,Z1079⟩,Z1760,Z2541⟩,⟨⟨Z550,Z3713,Z550,Z550⟩,⟨Z1270,Z4098,Z1270,Z1270⟩,(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z709,Z3873,Z709,Z709⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4162 u124 124),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2188,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,(R Z3967 u115 115),Z951,Z951⟩,Z1634,(R Z2404 u45 45)⟩,⟨⟨(R u1 Z382 1),Z3570,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1836,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3758,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4114 u45 45),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2004 71),Z2771⟩,⟨⟨Z751,Z3897,Z751,Z751⟩,Z1497,Z2233,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3418,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1002 u116 116),Z3983,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1673 65),(R Z2459 u64 64)⟩,⟨⟨Z442,Z3614,Z442,Z442⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,Z1889,(R u52 Z2658 52)⟩,⟨⟨(R u6 Z635 6),Z3794,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,(R Z4130 u107 107),Z1390,Z1390⟩,Z2051,Z2794⟩,⟨⟨Z787,Z3916,Z787,Z787⟩,Z1520,(R (R Z2272 u107 107) u124 124),(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3304,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z854,Z3936,Z854,Z854⟩,(R u91 Z1561 91),(R Z2353 u45 45)⟩,⟨⟨(R u7 Z296 7),Z3473,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4005,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2486⟩,⟨⟨(R Z495 u27 27),Z3672,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1207,Z4086,Z1207,Z1207⟩,(R u70 Z1940 70),Z2722⟩,⟨⟨Z682,Z3840,Z682,Z682⟩,⟨Z1433,(R Z4150 u124 124),Z1433,Z1433⟩,(R Z2141 u58 58),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3955,Z892,Z892⟩,(R Z1611 u64 64),Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3531,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4022 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1770,Z2547⟩,⟨⟨Z554,Z3719,Z554,Z554⟩,⟨Z1275,Z4102,Z1275,Z1275⟩,(R u7 Z1977 7),Z2756⟩,⟨⟨(R u71 Z721 71),Z3877,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1483,(R (R Z4166 u124 124) u127 127),Z1483,Z1483⟩,(R Z2195 u59 59),Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z961 52),Z3971,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1638,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u65 Z399 65),Z3585,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),(R Z4039 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1850 u116 116),Z2606⟩,⟨⟨Z609,Z3763,Z609,Z609⟩,⟨(R Z1321 u122 122),Z4118,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2019,Z2781⟩,⟨⟨Z760,Z3902,Z760,Z760⟩,Z1506,Z2237,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1008,Z3989,Z1008,Z1008⟩,Z1698,Z2464⟩,⟨⟨Z450,Z3620,Z450,Z450⟩,⟨Z1174,Z4056,Z1174,Z1174⟩,(R Z1900 u69 69),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1394,(R (R Z4134 u45 45) u115 115),Z1394,Z1394⟩,Z2061,Z2804⟩,⟨⟨Z792,(R Z3920 u107 107),Z792,Z792⟩,Z1526,Z2306,Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3311 u124 124) u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3940,Z863,Z863⟩,(R u91 Z1566 91),Z2358⟩,⟨⟨(R u71 Z302 71),Z3489,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),(R Z4009 u124 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1743,(R u57 Z2496 57)⟩,⟨⟨(R u91 Z506 91),Z3690,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1215,Z4090,Z1215,Z1215⟩,(R u70 Z1947 70),Z2726⟩,⟨⟨(R u7 Z694 7),Z3859,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1452,(R Z4154 u115 115),Z1452,Z1452⟩,Z2161,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3335,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,(R Z3959 u107 107),Z902,Z902⟩,Z1616,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4026 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1799,(R u52 Z2557 52)⟩,⟨⟨Z569,Z3743,Z569,Z569⟩,⟨Z1286,Z4106,Z1286,Z1286⟩,(R u71 Z1991 71),Z2760⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2225,(R Z2908 u116 116)⟩⟩,⟨⟨⟨Z164,Z3385,Z164,Z164⟩,⟨(R u52 Z969 52),Z3975,(R u52 Z969 52),(R u52 Z969 52)⟩,(R u1 Z1647 1),Z2439⟩,⟨⟨Z424,Z3596,Z424,Z424⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1864,(R u52 Z2650 52)⟩,⟨⟨Z616,Z3773,Z616,Z616⟩,⟨(R u91 Z1365 91),(R Z4122 u127 127),(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2033,Z2785⟩,⟨⟨Z771,Z3906,Z771,Z771⟩,Z1511,Z2241,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3437,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3993,Z1019,Z1019⟩,Z1710,Z2470⟩,⟨⟨Z457,Z3633,Z457,Z457⟩,⟨Z1184,(R Z4060 u124 124),Z1184,Z1184⟩,(R u6 Z1912 6),(R u52 Z2666 52)⟩,⟨⟨(R u6 Z653 6),Z3810,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1403 91),(R Z4138 u45 45),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u57 Z2078 57),Z2808⟩,⟨⟨(R u1 Z804 1),Z3924,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1531,(R (R Z2325 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3944,Z875,Z875⟩,Z1587,Z2362⟩,⟨⟨(R u71 Z310 71),Z3501,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),(R Z4013 u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,(R u57 Z2503 57)⟩,⟨⟨Z528,Z3707,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4094,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1952,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3863,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1462,Z4158,Z1462,Z1462⟩,(R (R Z2167 u105 105) u122 122),(R u52 Z2872 52)⟩⟩,⟨⟨⟨Z88,Z3351,Z88,Z88⟩,⟨(R u91 Z926 91),Z3963,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1626,Z2390⟩,⟨⟨(R u1 Z373 1),Z3564,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,(R u52 Z1805 52),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z577,Z3752,Z577,Z577⟩,⟨(R Z1294 u58 58),(R Z4110 u124 124),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1999 71),Z2765⟩,⟨⟨Z739,Z3885,Z739,Z739⟩,Z1492,Z2229,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨Z980,Z3979,Z980,Z980⟩,(R u1 Z1656 1),Z2448⟩,⟨⟨Z433,Z3609,Z433,Z433⟩,⟨(R u71 Z1152 71),(R Z4047 u127 127),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,(R u52 Z2654 52)⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,⟨Z1386,(R (R Z4126 u107 107) u115 115),Z1386,Z1386⟩,Z2043,Z2790⟩,⟨⟨Z778,Z3912,Z778,Z778⟩,Z1516,Z2262,Z3178⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3445,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),(R Z3997 u45 45),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1720,Z2476⟩,⟨⟨Z466,Z3644,Z466,Z466⟩,⟨Z1190,Z4078,Z1190,Z1190⟩,(R u6 Z1920 6),Z2700⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1409 91),Z4142,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2121,Z2817⟩,⟨⟨(R u1 Z811 1),(R Z3928 u115 115),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1536,Z2340,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3235 u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z3933 u124 124),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2346⟩,⟨⟨(R u7 Z293 7),Z3469,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1043,Z4002,Z1043,Z1043⟩,Z1727,Z2483⟩,⟨⟨Z478,Z3663,Z478,Z478⟩,⟨Z1200,Z4083,Z1200,Z1200⟩,Z1926,Z2713⟩,⟨⟨(R u70 Z676 70),Z3835,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,(R Z4147 u115 115),Z1428,Z1428⟩,Z2130,Z2835⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3952,Z884,Z884⟩,Z1601,Z2368⟩,⟨⟨Z315,Z3521,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4019,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,(R u52 Z2542 52)⟩,⟨⟨Z551,Z3715,Z551,Z551⟩,⟨Z1271,(R Z4099 u124 124),Z1271,Z1271⟩,(R u7 Z1968 7),Z2753⟩,⟨⟨(R u71 Z714 71),Z3874,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4163,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2191 u59 59),Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z955 52),(R Z3968 u115 115),(R u52 Z955 52),(R u52 Z955 52)⟩,Z1635,(R Z2406 u45 45)⟩,⟨⟨(R u1 Z383 1),Z3581,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1846 u116 116),(R u52 Z2595 52)⟩,⟨⟨(R (R Z605 u5 5) u45 45),Z3759,(R (R Z605 u5 5) u45 45),(R (R Z605 u5 5) u45 45)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4115,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2011,Z2776⟩,⟨⟨Z752,Z3899,Z752,Z752⟩,Z1499,Z2234,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3422,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1003 u116 116),Z3984,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1679 65),(R Z2460 u64 64)⟩,⟨⟨Z443,Z3615,Z443,Z443⟩,⟨Z1163,(R Z4053 u107 107),Z1163,Z1163⟩,Z1890,(R u52 Z2659 52)⟩,⟨⟨(R u6 Z638 6),Z3795,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,(R (R Z4131 u107 107) u127 127),Z1391,Z1391⟩,Z2054,Z2796⟩,⟨⟨Z789,Z3917,Z789,Z789⟩,Z1522,(R (R Z2273 u107 107) u124 124),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3305,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,(R Z3937 u127 127),Z856,Z856⟩,Z1562,(R Z2354 u45 45)⟩,⟨⟨(R u7 Z297 7),Z3475,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4006,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2487⟩,⟨⟨(R Z500 u27 27),Z3675,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1210,(R Z4087 u124 124),Z1210,Z1210⟩,(R u70 Z1941 70),Z2723⟩,⟨⟨Z686,Z3841,Z686,Z686⟩,⟨Z1439,Z4151,Z1439,Z1439⟩,(R Z2142 u58 58),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3328,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3956,Z894,Z894⟩,(R Z1612 u64 64),Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3545,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4023 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2548⟩,⟨⟨Z557,Z3721,Z557,Z557⟩,⟨Z1277,(R Z4103 u107 107),Z1277,Z1277⟩,(R u7 Z1978 7),Z2757⟩,⟨⟨(R u71 Z723 71),Z3878,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1484,(R Z4167 u127 127),Z1484,Z1484⟩,(R Z2196 u59 59),Z2901⟩⟩,⟨⟨⟨Z141,Z3380,Z141,Z141⟩,⟨Z963,Z3972,Z963,Z963⟩,Z1639,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u65 Z405 65),Z3589,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4040,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1851 u116 116),(R Z2620 u59 59)⟩,⟨⟨Z610,Z3767,Z610,Z610⟩,⟨(R u123 (R u91 Z1355 91) 123),Z4119,(R u123 (R u91 Z1355 91) 123),(R u123 (R u91 Z1355 91) 123)⟩,Z2022,Z2782⟩,⟨⟨Z761,Z3903,Z761,Z761⟩,Z1508,Z2238,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3428,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1009,Z3990,Z1009,Z1009⟩,Z1701,Z2467⟩,⟨⟨Z451,Z3623,Z451,Z451⟩,⟨Z1176,(R Z4057 u115 115),Z1176,Z1176⟩,(R Z1901 u69 69),(R u52 Z2663 52)⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1395,(R Z4135 u45 45),Z1395,Z1395⟩,(R u57 Z2067 57),Z2805⟩,⟨⟨(R u1 Z795 1),(R Z3921 u45 45),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1528,Z2311,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3312 u124 124) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3941,Z868,Z868⟩,(R u91 Z1571 91),Z2359⟩,⟨⟨(R u71 Z303 71),Z3491,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),(R Z4010 u124 124),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,(R u57 Z2497 57)⟩,⟨⟨(R u91 Z512 91),Z3696,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1223 57),Z4091,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1949 70),Z2729⟩,⟨⟨(R u7 Z695 7),Z3860,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1453,(R (R Z4155 u115 115) u124 124),Z1453,Z1453⟩,(R (R Z2164 u105 105) u122 122),(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3337,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,(R Z3960 u107 107),Z905,Z905⟩,Z1618,Z2387⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3553,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,Z2560⟩,⟨⟨Z574,Z3746,Z574,Z574⟩,⟨(R Z1291 u58 58),(R Z4107 u115 115),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1993 71),Z2761⟩,⟨⟨(R u71 Z730 71),Z3882,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2226,Z2909⟩⟩,⟨⟨⟨Z187,Z3386,Z187,Z187⟩,⟨(R u52 Z970 52),Z3976,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u1 Z1650 1),Z2440⟩,⟨⟨Z425,Z3598,Z425,Z425⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1874 u5 5) u45 45),(R u52 Z2651 52)⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,⟨(R u123 (R u91 Z1368 91) 123),(R (R Z4123 u45 45) u107 107),(R u123 (R u91 Z1368 91) 123),(R u123 (R u91 Z1368 91) 123)⟩,Z2034,Z2786⟩,⟨⟨Z772,Z3907,Z772,Z772⟩,Z1512,Z2242,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3439,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z3994,Z1022,Z1022⟩,Z1715,Z2471⟩,⟨⟨Z459,Z3635,Z459,Z459⟩,⟨Z1186,Z4061,Z1186,Z1186⟩,(R u6 Z1914 6),(R u52 Z2667 52)⟩,⟨⟨Z656,Z3811,Z656,Z656⟩,⟨(R u91 Z1404 91),(R (R Z4139 u45 45) u127 127),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u57 Z2080 57),Z2811⟩,⟨⟨(R u1 Z806 1),Z3925,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1532,(R (R Z2327 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3945,Z876,Z876⟩,Z1588,Z2363⟩,⟨⟨(R u71 Z311 71),Z3505,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),(R Z4014 u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,(R u57 Z2505 57)⟩,⟨⟨Z530,Z3708,Z530,Z530⟩,⟨(R u57 Z1235 57),Z4095,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3864,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4159 u124 124),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2168 u105 105) u122 122),Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z929 91),Z3964,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1627,Z2392⟩,⟨⟨(R u1 Z376 1),Z3566,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),(R Z4031 u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1821,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z578,Z3754,Z578,Z578⟩,⟨(R Z1295 u58 58),Z4111,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),Z2767⟩,⟨⟨Z745,Z3886,Z745,Z745⟩,Z1493,Z2230,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3980,Z998,Z998⟩,(R u1 Z1658 1),Z2450⟩,⟨⟨Z434,Z3610,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,(R u52 Z2655 52)⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1387,(R Z4127 u107 107),Z1387,Z1387⟩,Z2045,Z2791⟩,⟨⟨Z781,Z3913,Z781,Z781⟩,Z1517,Z2264,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3446,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,(R Z3998 u45 45),Z1032,Z1032⟩,Z1721,Z2477⟩,⟨⟨Z468,Z3645,Z468,Z468⟩,⟨Z1191,Z4079,Z1191,Z1191⟩,(R u6 Z1921 6),Z2701⟩,⟨⟨(R u70 Z668 70),Z3827,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1412,Z4143,Z1412,Z1412⟩,Z2122,Z2820⟩,⟨⟨Z814,Z3929,Z814,Z814⟩,Z1537,Z2341,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3236 u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,(R Z3934 u124 124),Z845,Z845⟩,Z1550,Z2348⟩,⟨⟨(R u7 Z294 7),Z3470,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1045,(R Z4003 u115 115),Z1045,Z1045⟩,Z1730,Z2484⟩,⟨⟨Z481,Z3665,Z481,Z481⟩,⟨Z1202,(R Z4084 u115 115),Z1202,Z1202⟩,(R u70 Z1935 70),Z2719⟩,⟨⟨(R u70 Z677 70),Z3837,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1429,Z4148,Z1429,Z1429⟩,(R Z2138 u58 58),Z2836⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3324,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3953,Z886,Z886⟩,(R Z1609 u64 64),Z2369⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3522,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4020,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,(R u52 Z2544 52)⟩,⟨⟨Z552,Z3716,Z552,Z552⟩,⟨Z1272,Z4100,Z1272,Z1272⟩,(R u7 Z1973 7),Z2754⟩,⟨⟨(R u71 Z717 71),Z3875,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1481,(R Z4164 u127 127),Z1481,Z1481⟩,(R Z2193 u59 59),Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z958 52),Z3969,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1636,Z2410⟩,⟨⟨(R u1 Z386 1),Z3582,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),Z4037,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1848 u116 116),(R u52 Z2597 52)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3760,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4116,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2013,Z2779⟩,⟨⟨Z755,Z3900,Z755,Z755⟩,Z1500,Z2235,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z3987,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),(R Z2461 u64 64)⟩,⟨⟨Z446,Z3616,Z446,Z446⟩,⟨Z1168,(R Z4054 u45 45),Z1168,Z1168⟩,Z1892,(R u52 Z2660 52)⟩,⟨⟨(R u6 Z642 6),Z3797,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1392,(R Z4132 u45 45),Z1392,Z1392⟩,Z2059,Z2797⟩,⟨⟨Z790,Z3918,Z790,Z790⟩,Z1523,(R (R Z2274 u107 107) u124 124),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,(R Z3938 u127 127),Z858,Z858⟩,Z1563,Z2356⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3477,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,Z1741,(R u57 Z2490 57)⟩,⟨⟨Z501,Z3686,Z501,Z501⟩,⟨Z1212,Z4088,Z1212,Z1212⟩,(R u70 Z1944 70),Z2724⟩,⟨⟨(R u7 Z688 7),Z3854,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1450,(R Z4152 u127 127),Z1450,Z1450⟩,(R Z2143 u58 58),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3331,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3957,Z896,Z896⟩,(R Z1613 u64 64),Z2377⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3546,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4024,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1797 u107 107) u115 115),(R u52 Z2553 52)⟩,⟨⟨Z566,Z3722,Z566,Z566⟩,⟨Z1280,(R Z4104 u45 45),Z1280,Z1280⟩,Z1979,Z2758⟩,⟨⟨(R u71 Z726 71),Z3879,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2223,(R Z2906 u116 116)⟩⟩,⟨⟨⟨Z161,Z3382,Z161,Z161⟩,⟨(R u52 Z964 52),(R Z3973 u124 124),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1640,Z2435⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3591,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,(R u52 Z2648 52)⟩,⟨⟨Z612,Z3769,Z612,Z612⟩,⟨(R u123 (R u91 Z1357 91) 123),(R Z4120 u124 124),(R u123 (R u91 Z1357 91) 123),(R u123 (R u91 Z1357 91) 123)⟩,Z2025,Z2783⟩,⟨⟨Z763,Z3904,Z763,Z763⟩,Z1509,Z2239,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3433,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z3991,Z1013,Z1013⟩,Z1704,Z2468⟩,⟨⟨Z453,Z3625,Z453,Z453⟩,⟨Z1178,Z4058,Z1178,Z1178⟩,Z1905,(R u52 Z2664 52)⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1400 u27 27),(R Z4136 u45 45),(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u57 Z2072 57),Z2806⟩,⟨⟨(R u1 Z798 1),(R Z3922 u45 45),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1529,(R (R Z2323 u105 105) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3313 u124 124) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3942,Z872,Z872⟩,(R u91 Z1572 91),Z2360⟩,⟨⟨(R u71 Z308 71),Z3495,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4011,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨(R Z522 u107 107),Z3697,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u57 Z1225 57),(R Z4092 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1950 70),Z2736⟩,⟨⟨(R u7 Z697 7),Z3861,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1454,(R Z4156 u115 115),Z1454,Z1454⟩,(R Z2165 u105 105),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3339,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z919 u27 27),(R Z3961 u45 45),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1621,Z2388⟩,⟨⟨Z368,Z3559,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u52 Z1802 52),(R Z2566 u58 58)⟩,⟨⟨Z575,Z3749,Z575,Z575⟩,⟨(R Z1292 u58 58),Z4108,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1994 71),Z2762⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,Z2227,(R Z2910 u116 116)⟩⟩,⟨⟨⟨Z188,Z3388,Z188,Z188⟩,⟨Z972,(R Z3977 u127 127),Z972,Z972⟩,(R u1 Z1653 1),Z2442⟩,⟨⟨Z427,Z3602,Z427,Z427⟩,⟨(R u71 Z1148 71),(R Z4045 u124 124),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,(R u52 Z2652 52)⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,⟨(R u91 (R Z1369 u89 89) 91),(R Z4124 u107 107),(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩,Z2038,Z2787⟩,⟨⟨Z775,Z3908,Z775,Z775⟩,Z1513,Z2243,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3441,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),(R Z3995 u107 107),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,Z2473⟩,⟨⟨Z460,Z3641,Z460,Z460⟩,⟨Z1187,(R Z4062 u127 127),Z1187,Z1187⟩,(R u6 Z1915 6),(R u52 Z2668 52)⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1406 91),Z4140,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R Z2086 u45 45),Z2814⟩,⟨⟨(R u1 Z808 1),Z3926,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1533,(R (R Z2328 u105 105) u125 125),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3946,Z878,Z878⟩,Z1590,Z2365⟩,⟨⟨(R u71 Z312 71),Z3512,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4015,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,(R u57 Z2506 57)⟩,⟨⟨Z540,Z3710,Z540,Z540⟩,⟨(R Z1237 u27 27),(R Z4096 u115 115),(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1962 7),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4160,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2169 u122 122),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z935 91),Z3965,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1628,Z2399⟩,⟨⟨(R u1 Z377 1),Z3568,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1827,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z579,Z3756,Z579,Z579⟩,⟨Z1307,(R Z4112 u127 127),Z1307,Z1307⟩,(R u71 Z2002 71),Z2768⟩,⟨⟨Z746,Z3895,Z746,Z746⟩,Z1494,Z2231,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z999 u116 116),Z3981,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1661,(R Z2456 u64 64)⟩,⟨⟨Z437,Z3611,Z437,Z437⟩,⟨(R u71 Z1155 71),Z4050,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,(R u52 Z2656 52)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1388,(R Z4128 u107 107),Z1388,Z1388⟩,Z2048,Z2792⟩,⟨⟨Z784,Z3914,Z784,Z784⟩,Z1518,Z2267,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3454,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z3999,Z1035,Z1035⟩,Z1722,Z2478⟩,⟨⟨Z469,Z3651,Z469,Z469⟩,⟨Z1194,(R Z4080 u107 107),Z1194,Z1194⟩,(R u6 Z1923 6),Z2704⟩,⟨⟨(R u70 Z670 70),Z3829,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1413,(R Z4144 u124 124),Z1413,Z1413⟩,Z2124,Z2821⟩,⟨⟨(R u65 Z821 65),Z3930,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,Z2342,(R (R Z3232 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3237 u59 59),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3935,Z847,Z847⟩,(R Z1555 u27 27),(R Z2351 u45 45)⟩,⟨⟨(R u7 Z295 7),Z3472,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,(R Z4004 u115 115),Z1048,Z1048⟩,Z1731,Z2485⟩,⟨⟨Z487,Z3670,Z487,Z487⟩,⟨Z1204,Z4085,Z1204,Z1204⟩,(R u70 Z1938 70),Z2721⟩,⟨⟨(R u70 Z679 70),Z3839,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1430,Z4149,Z1430,Z1430⟩,(R Z2140 u58 58),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z889,Z3954,Z889,Z889⟩,(R Z1610 u64 64),Z2371⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4021,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,(R u52 Z2545 52)⟩,⟨⟨Z553,Z3718,Z553,Z553⟩,⟨Z1274,(R Z4101 u127 127),Z1274,Z1274⟩,(R u7 Z1976 7),Z2755⟩,⟨⟨(R u71 Z720 71),Z3876,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1482,(R Z4165 u124 124),Z1482,Z1482⟩,(R Z2194 u59 59),Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z960 52),Z3970,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1637,Z2412⟩,⟨⟨(R u65 Z396 65),Z3583,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),(R Z4038 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1849 u116 116),(R u52 Z2600 52)⟩,⟨⟨Z607,Z3762,Z607,Z607⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4117 u115 115),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2016,Z2780⟩,⟨⟨Z758,Z3901,Z758,Z758⟩,Z1502,Z2236,(R u52 Z3072 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1006,Z3988,Z1006,Z1006⟩,Z1693,Z2462⟩,⟨⟨Z448,Z3619,Z448,Z448⟩,⟨Z1172,Z4055,Z1172,Z1172⟩,Z1895,(R u52 Z2661 52)⟩,⟨⟨(R u6 Z644 6),Z3799,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1393,(R Z4133 u45 45),Z1393,Z1393⟩,Z2060,Z2803⟩,⟨⟨Z791,(R Z3919 u107 107),Z791,Z791⟩,Z1525,Z2304,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3310,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3939,Z860,Z860⟩,(R u91 Z1565 91),Z2357⟩,⟨⟨(R u71 Z301 71),Z3488,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4008,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,(R u57 Z2493 57)⟩,⟨⟨(R u91 Z503 91),Z3689,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1213,(R Z4089 u127 127),Z1213,Z1213⟩,(R u70 Z1946 70),Z2725⟩,⟨⟨(R u7 Z691 7),Z3858,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1451,(R Z4153 u115 115),Z1451,Z1451⟩,Z2158,Z2859⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3333,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3958,Z898,Z898⟩,Z1615,Z2381⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3548,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1798 u107 107) u115 115),(R u52 Z2554 52)⟩,⟨⟨Z568,Z3742,Z568,Z568⟩,⟨Z1281,Z4105,Z1281,Z1281⟩,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u71 Z727 71),Z3880,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2224,(R Z2907 u116 116)⟩⟩,⟨⟨⟨Z163,Z3384,Z163,Z163⟩,⟨(R u52 Z966 52),(R Z3974 u124 124),(R u52 Z966 52),(R u52 Z966 52)⟩,(R u1 Z1644 1),Z2436⟩,⟨⟨Z421,Z3593,Z421,Z421⟩,⟨(R u71 Z1139 71),(R Z4042 u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1853,(R u52 Z2649 52)⟩,⟨⟨Z613,Z3771,Z613,Z613⟩,⟨(R u123 (R u91 Z1358 91) 123),Z4121,(R u123 (R u91 Z1358 91) 123),(R u123 (R u91 Z1358 91) 123)⟩,Z2028,Z2784⟩,⟨⟨Z766,Z3905,Z766,Z766⟩,Z1510,Z2240,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3434,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1015,Z3992,Z1015,Z1015⟩,Z1707,Z2469⟩,⟨⟨Z454,Z3632,Z454,Z454⟩,⟨Z1181,Z4059,Z1181,Z1181⟩,(R u6 Z1909 6),(R u52 Z2665 52)⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1402 91),(R (R Z4137 u45 45) u124 124),(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u57 Z2074 57),Z2807⟩,⟨⟨(R u1 Z802 1),Z3923,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1530,(R Z2324 u105 105),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3315 u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3943,Z873,Z873⟩,(R Z1584 u127 127),Z2361⟩,⟨⟨(R u71 Z309 71),Z3498,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4012,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1747,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3701,Z527,Z527⟩,⟨(R u57 Z1226 57),(R Z4093 u45 45),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1951 70),Z2742⟩,⟨⟨(R u7 Z700 7),Z3862,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1456,(R (R Z4157 u115 115) u127 127),Z1456,Z1456⟩,(R (R Z2166 u105 105) u122 122),(R u52 Z2871 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3341,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,(R Z3962 u45 45),Z925,Z925⟩,Z1622,Z2389⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,(R Z4029 u124 124),Z1105,Z1105⟩,Z1804,Z2586⟩,⟨⟨Z576,Z3750,Z576,Z576⟩,⟨(R Z1293 u58 58),Z4109,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1997 71),Z2764⟩,⟨⟨Z735,Z3884,Z735,Z735⟩,Z1491,Z2228,(R Z2911 u116 116)⟩⟩,⟨⟨⟨Z189,Z3390,Z189,Z189⟩,⟨Z978,(R Z3978 u127 127),Z978,Z978⟩,(R u1 Z1655 1),Z2446⟩,⟨⟨Z431,Z3606,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R u52 Z2653 52)⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,⟨Z1375,(R Z4125 u107 107),Z1375,Z1375⟩,Z2042,Z2788⟩,⟨⟨Z777,Z3911,Z777,Z777⟩,Z1514,Z2260,Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),(R Z3996 u107 107),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1717,Z2474⟩,⟨⟨Z463,Z3642,Z463,Z463⟩,⟨Z1189,Z4077,Z1189,Z1189⟩,(R u6 Z1918 6),(R u52 Z2673 52)⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1407 91),(R Z4141 u115 115),(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2117,Z2815⟩,⟨⟨(R u1 Z809 1),(R Z3927 u115 115),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2329,Z3225⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3947,Z880,Z880⟩,Z1593,Z2366⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4016,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1757,Z2511⟩,⟨⟨Z549,Z3712,Z549,Z549⟩,⟨Z1269,Z4097,Z1269,Z1269⟩,(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3868,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1478 u125 125),(R Z4161 u127 127),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2181,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3359,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z947 u115 115),Z3966,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1629,Z2401⟩,⟨⟨(R u1 Z379 1),Z3569,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1834,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,⟨Z1312,(R Z4113 u107 107),Z1312,Z1312⟩,(R u71 Z2003 71),Z2770⟩,⟨⟨Z749,Z3896,Z749,Z749⟩,Z1496,Z2232,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1001 u116 116),Z3982,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1670 65),(R Z2458 u64 64)⟩,⟨⟨Z440,Z3613,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4051,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,(R u52 Z2657 52)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,⟨Z1389,(R (R Z4129 u107 107) u124 124),Z1389,Z1389⟩,Z2049,Z2793⟩,⟨⟨Z786,Z3915,Z786,Z786⟩,Z1519,(R (R Z2270 u107 107) u124 124),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3458,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4000,Z1037,Z1037⟩,Z1724,Z2480⟩,⟨⟨Z472,Z3654,Z472,Z472⟩,⟨Z1196,(R Z4081 u45 45),Z1196,Z1196⟩,(R u6 Z1924 6),Z2706⟩,⟨⟨(R u70 Z673 70),Z3830,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1415,Z4145,Z1415,Z1415⟩,Z2126,Z2823⟩,⟨⟨(R u65 Z824 65),Z3931,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,Z2343,(R (R Z3233 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458822 ok2458822)
