import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444944 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 126459138850916) (lf 141841429446674) (lf 141841429446674)) (lf 132503030849705) (lf 15906513101) (lf 139104396091597)) (node (lf 118208171532435) (lf 101717107974313) (lf 122060220711062) (lf 7852433461)) (node (lf 12819095707) (lf 11732412989545260630046) (lf 1135028616763637916) (lf 3260687)) (node (lf 57727649128485) (lf 1026937276964864197) (lf 57731273269289) (lf 117659958689846))) (node (node (node (lf 385055) (lf 138554572243056) (lf 385055) (lf 385055)) (lf 4279914871868140961828) (lf 8781650092566125297862) (lf 132507192058063)) (node (lf 101715094462613) (lf 136902151184553) (lf 48933972287513) (lf 141303956054201)) (node (lf 88521290514584) (lf 292766964886405152) (lf 51683221176352) (lf 92369177608216)) (node (lf 128105521225897) (lf 1035941177416278210) (lf 132506789404873) (lf 136351925076026))) (node (node (lf 29139004497941) (lf 4353683833214512447510) (lf 5704933395) (lf 141303419363537)) (node (lf 7969822190145161560200) (lf 33539064504365) (lf 1117012018962530504) (lf 68727262249052)) (node (lf 99517145063587) (lf 9445602264933595545776) (lf 130307766132933) (lf 100066832859176)) (node (lf 11879686315) (lf 128106595147913) (lf 9150666052579048063144) (lf 119860189937736))) (node (node (lf 954862087250813074) (lf 35737953558553) (lf 120960574849172) (lf 974947)) (node (lf 12684861595) (lf 139101174472885) (lf 68725718605909) (lf 141304157634752)) (node (lf 96218610196643) (lf 55531042086981) (lf 131407143297191) (lf 105565196386356)) (node (lf 11879702695) (lf 120410282221763) (lf 68727060930661) (lf 1736788)))) (node (node (node (node (lf 13020446866) (lf 138553766936676) (lf 13020446866) (lf 13020446866)) (lf 132504104607917) (lf 8707854109071898132676) (lf 9298240007368016167116)) (node (lf 963857191877664914) (lf 106115288719513) (lf 66526426882133) (lf 7986798679)) (node (lf 14966841503) (lf 106115691372719) (lf 6376054863) (lf 3277079)) (node (lf 3837174995301750308872) (lf 56630687899719) (lf 66527500738633) (lf 128655075131446))) (node (node (node (lf 1695919) (lf 2064508) (lf 1695919) (lf 1695919)) (lf 103916265447589) (lf 7583965257) (lf 1080995317913796814)) (node (lf 119307280507017) (lf 9150449853405433594024) (lf 8120901657) (lf 140754200232120)) (node (lf 11208532131) (lf 141300197744829) (lf 7181475939) (lf 105563317338136)) (node (lf 8560118005452542083208) (lf 40136939708425) (lf 128108608430249) (lf 116561118134336))) (node (node (lf 86321931657363) (lf 105015642742935) (lf 4280059004650550607940) (lf 141303419347121)) (node (lf 102815008792731) (lf 68723839311917) (lf 1117012018828214424) (lf 17249050861)) (node (lf 125906229436579) (lf 9445602263833815416992) (lf 129757943210180) (lf 116559507521576)) (node (lf 12685025453) (lf 128107668906181) (lf 9150666052578913616040) (lf 131954818023496))) (node (node (lf 47830433718291) (lf 66524279136281) (lf 4353854988144777773126) (lf 811059)) (node (lf 14832378013) (lf 139100905971869) (lf 8389369933) (lf 3187075)) (node (lf 127005338443943) (lf 125907571876035) (lf 1071984270166769830) (lf 119858847760436)) (node (lf 12819226795) (lf 129207314800843) (lf 132507057873125) (lf 128657222615126)))) (node (node (node (node (lf 11275534473) (lf 136354877866086) (lf 11275534473) (lf 11275534473)) (lf 1080969475564880044) (lf 14966989007) (lf 9298226494919463764140)) (node (lf 1253401) (lf 136901614297241) (lf 5973401625) (lf 545000433883349080)) (node (lf 4362346527) (lf 864796144299327662) (lf 122610177982670) (lf 3309873)) (node (lf 128104447402149) (lf 118211393167559) (lf 66528037642281) (lf 1490998))) (node (node (lf 5570224147) (lf 103366442524836) (lf 132505178579145) (lf 1974385)) (node (lf 119307817394325) (lf 1531963) (lf 119311441764505) (lf 2072811)) (node (lf 1351717) (lf 141300197744801) (lf 7181459523) (lf 119856968712216)) (node (lf 10994736874783114616866) (lf 3837319128084159971336) (lf 136904835899593) (lf 126456722931776))) (node (node (lf 117108525670547) (lf 855785096552431766) (lf 4280059004650550493204) (lf 9445818464107210014896)) (node (lf 102815008776339) (lf 106115557187757) (lf 14832853147) (lf 16980353213)) (node (lf 125906229502117) (lf 13624713411) (lf 1062977070777794724) (lf 126455112319016)) (node (lf 15906349229) (lf 8560226109437932765320) (lf 16040960235) (lf 117661971955796))) (node (node (lf 10256777044239291965458) (lf 31339638497305) (lf 122610110881991) (lf 8121131109)) (node (lf 6375612447) (lf 9298023808194401632412) (lf 121510733455517) (lf 3178765)) (node (lf 127005875298467) (lf 117111747322053) (lf 66527500755045) (lf 131953475846196)) (node (lf 16040583343) (lf 1053962173398221003) (lf 139104127639781) (lf 1753174)))) (node (node (node (node (lf 1417373) (lf 136355146301546) (lf 1417373) (lf 1417373)) (lf 3959873587) (lf 16040714443) (lf 62129856897071)) (node (lf 3246879176145877778440) (lf 101716973658265) (lf 5973385289) (lf 545000433077911608)) (node (lf 88521357631641) (lf 1581121) (lf 6376104025) (lf 3285391)) (node (lf 128104447402121) (lf 127007486173379) (lf 136904835916005) (lf 125356808634426))) (node (node (lf 84672462880915) (lf 846777897163456660) (lf 131955422757064) (lf 508966138500743216)) (node (lf 7969714099905612644488) (lf 855787295844155546) (lf 136903762026697) (lf 1925307)) (node (lf 55528357437477) (lf 141300197728433) (lf 4280131071041755430948) (lf 136349643374616)) (node (lf 1053944579064430763) (lf 110514274869385) (lf 136905372803241) (lf 138551351017536))) (node (node (lf 117110136316053) (lf 31339772813353) (lf 121510330671253) (lf 9445818463007429755056)) (node (lf 981886983952629915) (lf 103916399665309) (lf 1810525) (lf 141304224751809)) (node (lf 1368103) (lf 46734412128323) (lf 4353900032388126785574) (lf 138549740404776)) (node (lf 4228243499) (lf 58829979623499) (lf 1941613) (lf 128657088397396))) (node (node (lf 100615985504407) (lf 66524816023593) (lf 122060287959238) (lf 8389566549)) (node (lf 10805829783) (lf 35738356244527) (lf 139103053717661) (lf 3293453)) (node (lf 1035927981531660455) (lf 954875284611965122) (lf 62129454243913) (lf 102266795671606)) (node (lf 62126769446953) (lf 13758980293) (lf 139104127639725) (lf 131956025983066))))) (node (node (node (node (node (lf 1335443) (lf 128658162139236) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 14832738501) (lf 139104396091565)) (node (lf 118209782145171) (lf 101717107974297) (lf 1777753) (lf 8121147495)) (node (lf 14966579355) (lf 106115691405495) (lf 1135028616360984732) (lf 3293455)) (node (lf 31338833158153) (lf 1630279) (lf 66528037642341) (lf 119858981978166))) (node (node (node (lf 148439304618014) (lf 1966192) (lf 148439304618014) (lf 148439304618014)) (lf 4279914871868140961812) (lf 1712209) (lf 132507192058031)) (node (lf 119307280507029) (lf 136902151184537) (lf 66526426865689) (lf 136904835801273)) (node (lf 105563922088092) (lf 106115691421881) (lf 51682952740896) (lf 98966247473176)) (node (lf 6789194545579406164104) (lf 1035945575865442498) (lf 132506789404841) (lf 138550948364346))) (node (node (lf 46731190542357) (lf 105015777091751) (lf 6107619411) (lf 141303419347177)) (node (lf 1269787) (lf 33539064504349) (lf 977398781112287384) (lf 68727262249020)) (node (lf 125905424130211) (lf 9445602264933595545760) (lf 130307766132901) (lf 102265856147496)) (node (lf 11611234469) (lf 119311039013061) (lf 8855486620552901755048) (lf 125357748158536))) (node (node (lf 954862087519248530) (lf 66524816023607) (lf 990910679573102740) (lf 974931)) (node (lf 14832345243) (lf 139101174472877) (lf 6241820749) (lf 141304157569216)) (node (lf 100616656707747) (lf 11953940565911115702338) (lf 130857454854342) (lf 109963242962996)) (node (lf 12819243183) (lf 129206375243971) (lf 62129722662989) (lf 119861129461846)))) (node (node (node (node (lf 40134926082057) (lf 1867876) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607913) (lf 6375989319) (lf 9298240007368016167084)) (node (lf 963870386017198226) (lf 136902151184567) (lf 48934106603545) (lf 7986798647)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 6376054815) (lf 3277083)) (node (lf 97318121824421) (lf 113812943986883) (lf 66527500738601) (lf 131953610063926))) (node (node (lf 13825851550) (lf 103916265447573) (lf 114912858317001) (lf 1080995317913796782)) (node (lf 119309428007063) (lf 9150418326558640242840) (lf 66526426767385) (lf 136904768684216)) (node (lf 11476967587) (lf 106115691389105) (lf 6778806339) (lf 109961363914776)) (node (lf 8560118009301034123400) (lf 3837319128084159971396) (lf 136905372803301) (lf 117660629778496))) (node (node (lf 99516071190675) (lf 104465954168998) (lf 3394597273064513765396) (lf 132507057660081)) (node (lf 120407194837147) (lf 68723570810925) (lf 1794139) (lf 17249050845)) (node (lf 99517413531813) (lf 4765294659) (lf 129757943210148) (lf 117659019165736)) (node (lf 15906250925) (lf 128106595131529) (lf 1925227) (lf 136352864600136))) (node (node (lf 47830836387863) (lf 35737953542185) (lf 4353854988144777773078) (lf 679987)) (node (lf 12684861589) (lf 7084401006900703232156) (lf 8389369885) (lf 3195139)) (node (lf 127005875314855) (lf 117111747289283) (lf 130857387475110) (lf 125356405981236)) (node (lf 16040452267) (lf 129207314768067) (lf 139104396091627) (lf 131955757547606)))) (node (node (node (node (lf 13423018121) (lf 138553901154406) (lf 13423018121) (lf 13423018121)) (lf 1080969475564880040) (lf 16040730831) (lf 9298240007367613317292)) (node (lf 18143619751945) (lf 106115288703145) (lf 66526426882121) (lf 545000433883349048)) (node (lf 35736342732825) (lf 864796144299327646) (lf 122610177982622) (lf 3277119)) (node (lf 101716705222823) (lf 127007486189767) (lf 62129453998121) (lf 109963645616186))) (node (node (lf 10134659219) (lf 103366442524820) (lf 114912791199944) (lf 508967238281003088)) (node (lf 101715094446217) (lf 279256166205636650) (lf 136903762043081) (lf 2072795)) (node (lf 29139809902627) (lf 106115557171377) (lf 7181459491) (lf 125354526933016)) (node (lf 96218878664867) (lf 3837319128084159954952) (lf 136904835899561) (lf 128655746220096))) (node (node (lf 117110136283283) (lf 104465886920854) (lf 121510599237829) (lf 8892402629997261095088)) (node (lf 120407194820755) (lf 106115557187741) (lf 14967070875) (lf 141304224653533)) (node (lf 810742502202319010) (lf 13624729795) (lf 1892455) (lf 128654135607336)) (node (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 131407546245323) (lf 119860995244116))) (node (node (lf 87421443301523) (lf 66524279119913) (lf 122610110881943) (lf 8121131093)) (node (lf 4228112411) (lf 9298010295745849426076) (lf 139103053766861) (lf 3195149)) (node (lf 127005875364007) (lf 125907840344261) (lf 57731273498697) (lf 136351522422836)) (node (lf 8781505959783715651750) (lf 6241755205) (lf 130307900350669) (lf 125358956118106)))) (node (node (node (node (lf 1679517) (lf 138554169589866) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 14966972615) (lf 61030076833871)) (node (lf 3246879176145877762056) (lf 136901614280873) (lf 8120901717) (lf 544999333566283832)) (node (lf 106113677910173) (lf 292768064666533936) (lf 6376103969) (lf 3252619)) (node (lf 101716705222821) (lf 127008023044291) (lf 128108608659657) (lf 126456320278586))) (node (node (lf 1220629) (lf 1499191) (lf 5839167571) (lf 141303419363565)) (node (lf 7969822190145161576596) (lf 1548349) (lf 119311307448473) (lf 1794235)) (node (lf 55528894308389) (lf 141300197728417) (lf 3984965149814424109092) (lf 138548666662936)) (node (lf 1053944579064422562) (lf 119311039013063) (lf 132506789159081) (lf 1572928))) (node (node (lf 117110136348821) (lf 31339772813337) (lf 120960776315076) (lf 974965)) (node (lf 4093878293) (lf 139100906021045) (lf 6241869909) (lf 141304224686273)) (node (lf 56628003282983) (lf 46734412161093) (lf 131407277777095) (lf 1376296)) (node (lf 4228243495) (lf 113813212455107) (lf 62129722712165) (lf 131955623329876))) (node (node (lf 118208171548823) (lf 66524816023577) (lf 122060287959190) (lf 8389566517)) (node (lf 12819112095) (lf 35738356211759) (lf 1135028616763703500) (lf 3162383)) (node (lf 1035927981531652258) (lf 1026932878649893058) (lf 62129454243881) (lf 105565330604086)) (node (lf 11215908654132681343016) (lf 15906480331) (lf 139104396091621) (lf 136354072559706))))) (node (node (node (node (node (lf 1597587) (lf 131956697071716) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 15906480325) (lf 139104127590605)) (node (lf 118209782210711) (lf 136901614297269) (lf 5973401685) (lf 8121147479)) (node (lf 12819095703) (lf 106115691405487) (lf 1826911) (lf 3162391)) (node (lf 3837174995301750325284) (lf 47833655337027) (lf 62129454227529) (lf 125356540198966))) (node (node (node (lf 1433759) (lf 138555109113976) (lf 1433759) (lf 1433759)) (lf 4279896855820162596884) (lf 5436465225) (lf 131407411994831)) (node (lf 119307817394327) (lf 136901614182553) (lf 8120901705) (lf 140754200363224)) (node (lf 105563922088088) (lf 106115691421873) (lf 50583441113120) (lf 100065759117336)) (node (lf 8560118009301034123428) (lf 1646665) (lf 136904835915977) (lf 1523770))) (node (node (lf 46732801155093) (lf 105015777091735) (lf 5839151171) (lf 132507057856689)) (node (lf 10404368998033204142098) (lf 68723570860085) (lf 1117012018962530456) (lf 68727262117948)) (node (lf 99517413499043) (lf 9445602264933595480224) (lf 128108474179749) (lf 105564391079976)) (node (lf 12684992683) (lf 128107132035269) (lf 9150634525732254580904) (lf 126457259802696))) (node (node (lf 954862087519273109) (lf 31339772715033) (lf 1761367) (lf 974899)) (node (lf 10805813397) (lf 139101174472861) (lf 8389369941) (lf 141303889133760)) (node (lf 127004935774371) (lf 112713432342723) (lf 130857454854310) (lf 116560312827956)) (node (lf 16040468655) (lf 120410416439491) (lf 62129722662957) (lf 125358687682646)))) (node (node (node (node (lf 145140366901257) (lf 128658296356966) (lf 145140366901257) (lf 145140366901257)) (lf 864788446912544936) (lf 14027448523) (lf 8855504637150434525356)) (node (lf 963870386419859607) (lf 101717107875993) (lf 5973401673) (lf 7986667575)) (node (lf 1318945) (lf 105015911309487) (lf 122610245099727) (lf 3309867)) (node (lf 101716168335525) (lf 118210990497987) (lf 57731139051561) (lf 136351656640566))) (node (node (lf 1543675923) (lf 101716973625493) (lf 132505178595533) (lf 1080995317913600174)) (node (lf 88520954912905) (lf 9150449853405433495704) (lf 119311441764553) (lf 1153058409375531192)) (node (lf 11476983971) (lf 106115691389089) (lf 6778806307) (lf 116558433779736)) (node (lf 8560118009301034107016) (lf 3246987285079943315464) (lf 132506789388489) (lf 119859653066816))) (node (node (lf 117108257235091) (lf 104465954168982) (lf 4280059004650550607892) (lf 141303419314353)) (node (lf 102814874558611) (lf 68723570810909) (lf 14967087323) (lf 17249050813)) (node (lf 125905692598437) (lf 3615931174303144902723) (lf 127558718357668) (lf 119858042454056)) (node (lf 12684992677) (lf 8560262142083443769540) (lf 59930565173291) (lf 138551887888456))) (node (node (lf 47832447000599) (lf 35737953542169) (lf 4353827965996922093590) (lf 531488534281470002)) (node (lf 14832345237) (lf 9298023808194401697964) (lf 121510733455565) (lf 3219847)) (node (lf 100617059360931) (lf 125907840311491) (lf 1908841) (lf 126455917625396)) (node (lf 12819226791) (lf 981897982156300482) (lf 132507057873101) (lf 136353804124246)))) (node (node (node (node (lf 13423149193) (lf 1884262) (lf 13423149193) (lf 13423149193)) (lf 3691421747) (lf 13893198023) (lf 1957999)) (node (lf 3246879176145877778452) (lf 106115288703129) (lf 48934106505241) (lf 545000433883217976)) (node (lf 2214830105) (lf 864796144299262110) (lf 122610177917086) (lf 3227973)) (node (lf 128104984289447) (lf 127008023060679) (lf 66527500509225) (lf 116560715481146))) (node (node (lf 10403094675) (lf 101167217803412) (lf 131955422773452) (lf 508967238281003056)) (node (lf 119307280490633) (lf 279256166205636634) (lf 119311441666201) (lf 2072763)) (node (lf 55528894275619) (lf 141300197728441) (lf 1876069) (lf 126454038577176)) (node (lf 837765199746654370) (lf 119310502125765) (lf 128108474212521) (lf 131954281152576))) (node (node (lf 99516339658901) (lf 1515577) (lf 121510599237781) (lf 9445818464107209818288)) (node (lf 837756402579759250) (lf 139101174472891) (lf 14698504347) (lf 1153060608667254972)) (node (lf 1026915284316102818) (lf 111063963566275) (lf 4353927054535982596166) (lf 131952670539816)) (node (lf 4228259887) (lf 8560262142083443769480) (lf 15906726059) (lf 125358553464916))) (node (node (lf 100615582834835) (lf 66524279119897) (lf 119311441649815) (lf 8121131061)) (node (lf 6375596055) (lf 1564735) (lf 139103053766813) (lf 3244301)) (node (lf 819750800968704162) (lf 125908377215173) (lf 57731273498665) (lf 138550545711156)) (node (lf 1450033) (lf 3984911095072614334532) (lf 130307900350637) (lf 126458467762266)))) (node (node (node (node (lf 1679533) (lf 1917034) (lf 1679533) (lf 1679533)) (lf 33538930286629) (lf 16040714439) (lf 132507192090855)) (node (lf 88520954929301) (lf 136901614280857) (lf 5973385241) (lf 141303956185305)) (node (lf 106113677910169) (lf 292768064666533920) (lf 51683221241936) (lf 3187075)) (node (lf 97318121808009) (lf 127008023109831) (lf 128108608659625) (lf 128655343566906))) (node (node (lf 29138736029715) (lf 4353710855362368127014) (lf 6107603027) (lf 132507192107217)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 136903762026649) (lf 138554170359994)) (node (lf 55528894341157) (lf 141300197630113) (lf 4280113054993776934948) (lf 1245208)) (node (lf 3288703013) (lf 128107668906183) (lf 136904835670185) (lf 116561655005256))) (node (node (lf 810733705035423890) (lf 66524279136309) (lf 120960776315028) (lf 958563)) (node (lf 10805813403) (lf 106115557138605) (lf 6241869901) (lf 141303956250817)) (node (lf 56628540153895) (lf 55530505183301) (lf 131407277777063) (lf 100067638165556)) (node (lf 7449468967) (lf 120410416455883) (lf 68727060930667) (lf 136353669906516))) (node (node (lf 118209782161559) (lf 66524279021593) (lf 118761685827734) (lf 7852564565)) (node (lf 14966595743) (lf 35738356211743) (lf 995415378645057692) (lf 3211535)) (node (lf 1384489) (lf 1026937276696404162) (lf 66527500755017) (lf 109963377180726)) (node (lf 11216124826914795126824) (lf 14027432133) (lf 132507057823949) (lf 138553095848026))))) (node (node (node (node (node (lf 1597603) (lf 136354743648356) (lf 1597603) (lf 1597603)) (lf 132503030833321) (lf 15906611405) (lf 139104127590573)) (node (lf 819742003801809042) (lf 106115288719529) (lf 48934106603593) (lf 8121147447)) (node (lf 14966579351) (lf 106115691405471) (lf 6376087639) (lf 3211543)) (node (lf 3837174991453258285064) (lf 47834058006599) (lf 62129454227497) (lf 126456051843126))) (node (node (node (lf 1695903) (lf 2031736) (lf 1695903) (lf 1695903)) (lf 4279914870218672078868) (lf 5436448841) (lf 131407411994799)) (node (lf 101715094462601) (lf 7084382990303170461848) (lf 5973286937) (lf 140754200363192)) (node (lf 105563922071704) (lf 106115691421857) (lf 6913040483) (lf 102264782405656)) (node (lf 8560081976655523119240) (lf 44535120453701) (lf 136904835915945) (lf 109964048269376))) (node (node (lf 46732801187861) (lf 101717107859607) (lf 1744981) (lf 141303419347153)) (node (lf 87421711769747) (lf 68723839311925) (lf 1117012018962432152) (lf 563013732344234044)) (node (lf 125905692565667) (lf 9445602264933327044768) (lf 130307497435301) (lf 109962437656616)) (node (lf 11879686309) (lf 114912455598217) (lf 9150666052579047833768) (lf 128656283091016))) (node (node (lf 1237015) (lf 66524279136297) (lf 47834326425623) (lf 811091)) (node (lf 12684894365) (lf 139100905971885) (lf 6241820701) (lf 3162371)) (node (lf 100617059377319) (lf 117111478853827) (lf 127558852591782) (lf 117659824472116)) (node (lf 11745452199) (lf 129206509461699) (lf 68726792429645) (lf 126458199326806)))) (node (node (node (node (lf 110512261243017) (lf 131956831289446) (lf 110512261243017) (lf 110512261243017)) (lf 1080961229026328744) (lf 14027448519) (lf 9298240007368015970476)) (node (lf 963870386419851410) (lf 136901614297257) (lf 8120901719) (lf 2039929)) (node (lf 2214846489) (lf 105015911309471) (lf 122610245099679) (lf 3211569)) (node (lf 92919941079177) (lf 127007083520195) (lf 66528037642313) (lf 138550679928886))) (node (node (lf 1812111379) (lf 103915996881045) (lf 132505178595529) (lf 1076488969238724782)) (node (lf 101715631349909) (lf 9150449853405299277976) (lf 136903762043093) (lf 1153058409375531192)) (node (lf 93469629776035) (lf 141300197744825) (lf 7181492323) (lf 117657945423896)) (node (lf 1400875) (lf 3837319124235667931144) (lf 132506789388457) (lf 125357211287616))) (node (node (lf 99516339626131) (lf 101167352037526) (lf 4280040988602572242964) (lf 9445818464107210014928)) (node (lf 120407060603027) (lf 106115557187765) (lf 14832853195) (lf 16980484285)) (node (lf 125906229469349) (lf 13356277955) (lf 129757741613220) (lf 125355600674856)) (node (lf 15906218149) (lf 7969930299079227113608) (lf 59930564976683) (lf 1638472))) (node (node (lf 10256632915856673923090) (lf 66524816023605) (lf 4353854988144777674774) (lf 8389599349)) (node (lf 14832607389) (lf 9298023808194401697948) (lf 139103053766869) (lf 3227913)) (node (lf 127005338427555) (lf 125908377182403) (lf 62129454243941) (lf 128654940913716)) (node (lf 16040452263) (lf 1053955576194228418) (lf 132507057873069) (lf 138552827412566)))) (node (node (node (node (lf 147339658756124) (lf 131957099724906) (lf 147339658756124) (lf 147339658756124)) (lf 3959857203) (lf 14966972619) (lf 62129856929895)) (node (lf 3246879172297385738248) (lf 136902151184565) (lf 66526426882073) (lf 4464643554372395663416)) (node (lf 4362346521) (lf 860289795624386718) (lf 122609909481630) (lf 3318163)) (node (lf 128105521160359) (lf 118211393151171) (lf 132506789404901) (lf 117660227125306))) (node (node (lf 10403111059) (lf 103366241058964) (lf 131955422773448) (lf 508967238012370992)) (node (lf 6789122479188201341064) (lf 270248416591036442) (lf 136903762043033) (lf 1925339)) (node (lf 29140078370853) (lf 106115557105825) (lf 4280131071041755430980) (lf 131951596797976)) (node (lf 1053937981860438178) (lf 128106595147973) (lf 136905372803273) (lf 136352327729216))) (node (node (lf 117108525703317) (lf 35737953558581) (lf 119311307415701) (lf 9445818464106941382832)) (node (lf 981871590655615122) (lf 103916399665325) (lf 999920078253801626) (lf 141304224751857)) (node (lf 1026919682631049378) (lf 1613893) (lf 4353927054535982596134) (lf 136350717116456)) (node (lf 7449485359) (lf 8560262142083443753096) (lf 1071986469458493610) (lf 126458065109076))) (node (node (lf 118207768879251) (lf 35737953443865) (lf 122609976533143) (lf 8389566565)) (node (lf 10805829787) (lf 35738356244535) (lf 139103053717709) (lf 3260685)) (node (lf 1035923583082487970) (lf 125908377247941) (lf 66528037642343) (lf 1474612)) (node (lf 35737416605737) (lf 14027432139) (lf 139104127639757) (lf 128657491050586)))) (node (node (node (node (lf 13691617436) (lf 136355548954736) (lf 13691617436) (lf 13691617436)) (lf 33538661720085) (lf 16040845519) (lf 132507192090831)) (node (lf 84122774184073) (lf 106115288604825) (lf 66526426865737) (lf 141303956185273)) (node (lf 106113677893785) (lf 292768064398032928) (lf 51683221241888) (lf 3219847)) (node (lf 128104984289445) (lf 963883583378350274) (lf 136905372803303) (lf 131953878499386))) (node (node (lf 46732801122323) (lf 4353710855362368126998) (lf 5704933443) (lf 132507192107185)) (node (lf 7969822190145161576584) (lf 68723839311931) (lf 136903761928345) (lf 2072701)) (node (lf 95119098552483) (lf 7121298999747529801888) (lf 4280131071041755185188) (lf 98967321215016)) (node (lf 4094009381) (lf 119310502125705) (lf 9150666052579048063176) (lf 117661166649416))) (node (node (lf 954848893111279762) (lf 35737953558569) (lf 118761551593620) (lf 958547)) (node (lf 10537361557) (lf 106115557138589) (lf 8389369947) (lf 141304157634800)) (node (lf 56628540203047) (lf 55531042054213) (lf 128108608413863) (lf 102266661453876)) (node (lf 11879702699) (lf 129206509478091) (lf 68726792478821) (lf 138552693194836))) (node (node (lf 100615985488019) (lf 106115288719541) (lf 999917878962077846) (lf 7852564533)) (node (lf 10671579287) (lf 34638576148511) (lf 1135028616763703452) (lf 3244303)) (node (lf 31339370061863) (lf 1026937276964839618) (lf 66527500754985) (lf 116560447045686)) (node (lf 106114751783081) (lf 14832771277) (lf 132507057823917) (lf 1785946))))))
set_option maxRecDepth 524288 in
private def p2444944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ae246838908520eaa514c58f144f127c4394a25829e16742a64a238cfa271a37fc6ff004528862cb8548943f120c2354a1d8886141c2354a1b8cde25c250cc49b0d29285e1b785490ab60d5250ac4d91185284e221886688a3098c2284a118cde125c4654a0f8276061a506c00b030d282e2f086c0941301640604a078bb21b02502c2c7140719ec3624a01852202fa4ffc6170a5e15524fec215044127ee0ae818493f3129c29249f780a608da4fac07d12750aa61548059055927ce1ab845e93e319fc09d888093df04ec29e49ed896e244a4f5c49b10e527a62ec853693cf0e542d284b307a9279625986aa93c719cc24d885c93c3011411249df89322776214851c894312841af844a93b704ec110453b86be14ea4ecc13b0a75275e03e8289017d275603e80be8dd319cc25186e893a71a244ba49d1822e147a4e7c689087625d2433c68d10cd273624589cb8d0225e24e4c1f90c69271e1af8448938b177c29c49c3887611224e0c5290bb614e24dfc4e50d8126f614d86a6937710ec22649b98b061a624dbc43b0cd926d60b8856a936705c42b349b1887a113247ec11711f926be26d844c932719dc4c949ad8876139422649ab822e002c4d4c2770135269e08b8094934b0aec4d1c285046126860fc899f885218e24cec67113371a0c2b88690933309fc1a4499784fa1a624cac35d0a6d08fe17b823e9327177c361499182ba15624c7c43f088221824c6c59f0dae1a9a4c5c06d01311c7e33885290bb6160c29b46eb8226010404a41bf8e3e1baa0dec1bf037a0c824c4c06d0481261e2148632930b01041114983857a0c724c0c6830d2d217e1378217057a217a4bfc43d12fb136c22446f18de2005a47fc25d11fd25ee15d86c492f310ec4bbc04508991ba613d86948dcf1ba43734975871211a24b9c045044525c62ee86c092df0d7c29b486580fa21924b6c6650cb6011409d8271044925ae2ef853685df0d441fc837e85db0bbc00c82ec92d30a1c4b3c16b035522b617288ac92cb10041fe854892c7188c0b7856492c30a1c1254929873a24a2065c0cb09ad257e201837892bb0e6c4ac85630902188c310895b810a00aa4acc0070736255e2b189558ace188c0ba49499292254c3a385870f85254e2c985850e9d25463118656929f1f3c2c6880a92932524402494d84e2002c04d494b8fe212bc3f049498f9216343aa4947928e1f142c68750928f15cc2ba8746928b03e4082834489e713d4279494385c208ca4a0c3930ac524fe2ca893d84f21a6249dc4b108f924e613c869290e3188c438493782b2061a49ac20b068124ce247869492630504497c161035124b60b1824e92571a0c2be8690925318842b149278ada1a4a492c171049d248e343869292431a14349491f8b2a1a6248ec58b0d25246e2c8869292330a743534917896e1aaa48ac3890ab1244e14e86a88e271c0438c87129223053c2d7854a921f1a142978577121b0e242aa490b84ea234a458c293116124262bb8698920f0b3c11849058526082c19f49038b1e1a62480c26911ff1a1c34a48fd8852148a442c67b110923ee1a783a091f30a1435548f7822e026a47ac5fd003d23ce2bf869291e304240f6831491df0b1c18e48ed82ba061a475c3750a91236630086588a7f180446c453b8a76197429f48e986060932473c16b0ac906260fc818891cb0e542b148e383da00aa470c4df0a3d237e2cf86a491bb0a1435448db852e1aa246cc603003d235e2db86a491ab16f445344518d0e2342225c44b0cbe1142469c6750d2923463378694919f0b8413f8342919b082c1a348cb8d0a1a52464c22f0a9d231e1bb801e918b0a1412648c3857e1b12460c607003d22fe15086a6917b04ac0db48bb895e1aaa45cc16b049d22de14b86a6916b09fc12648b38a1e1202458c20b069122be150820b035522b6171801e91570a0412748a98db21aa2453c29b0d5522960a782309147137c36248a18db2227e14586a6913b1a04112489b8db2226614586a8912f0e5444548958b321a92449c4b90d4922461c18468911f0a5c36e86a6911b0e542b3488b895a11f2444c285049d221e33a8696910b085c1628220910719f41af853c9103149c29c487f85ba007a43ec43d0cd921ee257847a90f315342a584050bfe007a43bc54d0a9610141bc4875883a21ba439c6730d2121c6310802a90df07c401548598cf62162436c03b044921ae036823e90d3057411e486780da11aa279c4f3003d219625a847c8de7005c376c6ed0de5218e30b85568dcf1b9c00048618002005c373871d0de117e624186908bef17e42fb801e90bf19d4110485d8aee1a4242dc5e110b30b1c3614857872a11e242ac6890aa9214e1f283548dfb1bf401140c3818600ec01c4851843219b234dc28d017d1a6634d865b0d31213e1c18558909b01f423e484b8aee1a0c349484982d6159a423c6710b061a4a422c6730d29210e02c845e9083053c2a648358eda15dc3b84833906a20ca41cc26f0ef520d641a8839029e20fe3bd883d84f21d0241dc7d70aee1f6a41cc83504ce098c0a78744906f123c25287be906b0954118883390621dec137875c906309741318760905f20bc40388110ade207a417c82f100215dc402482f8ae2160c407482d905a126c24787d0905b1f7424287ec90571a4433886730fa9) (ReplayFast.packedGroup 6 0x13763c888690f750fd610b84af0d4a16c42d588230f9e10a41fa84d90a390fd625786a904aa1a94537845b0076150411182bb0da901065af804107ea20b4413875b16a21dda1facb4f0fe21f843ff8777090a10ec4ba87f10fc210ec26d84850d4e0fd44bc873c87eb095415187bb057a112452d8357026215321ecc007025221da034c43b08d101065af893310522d3c3ad87f10ffe1ddc0208483091a2df43e740418886085c4ba8b810f7609ac15e86a5097a12e439e87cf022e002c358881d0cda02644a68a5b0a6214cc0348041026204dc373854d0a961bc41ab85d909ba0f6421383f49703227c3c8844316d6219c39e49758b3216c440a89750f9d2dfe2d5854a96fb16c43524b7b85461aba5bcc41d073d22464488b778b32158a499c777104e1d6c3f8827312652dd62fd854896e7103c2194b5f90161fc45af87fe96e3167c3534b6f897a2db614886a896bf2d7c3bb4b6b897a2d525afc217088619b45af882896d310a41d84b6784e2296a5b2c9db0f752d8e25c8b618b4a1a925afc52916bb1ac440e4b5b8a5219b25acc4850fe12d5e14886a696ab0a8c354436189c60d842244b5396a609e4137873e96a71d1413987608e831d0413382730eb91d0639f825d0e812d46139869493b70af44ed4b4f8fe2141c3ff4b4d8822106c1ea4b4b85ee0afc18d4b4987860f243294b4780b60b7c1194b4580da11ba5a1cb430e8209f43924b4384d2099c3904b418f12177c3c24b3f894a1d1a59ec6910d0e1e4259dc4df0ffd2ce6405858b0eb52cde07e8120966b07ac0f7812e966705bc2b54b318b42158a554caa90d212cbe20d841706a92cb626f87f696532ca4595c81d0bbe202a594c81d163a202a4b5ca6d12d52c762948536902f2c7440b85df10092c9e214800b07612646405875b102a1e44293868b1321144e01285168a23144c0138510964b041c0444b2396461294254872a96471ce425387ca96270d9c1e74b0f96262c3a590c5870b22201a58fcb1f0e8209843904b1f84ee097c3924b1d8bba17844014b1b89521cca58cc73100da1e0a58bc45f01da116a58ac08304992c4e24784a90e5d2c2e0018b0a9623291c36085e10ed52c3e3f684910e71119e23382408e3704ac38d49218b222482586c13b11092c2e0298b09846a08cc0e68154960f12e4582c5a50d55276e10b826b13b52c0e17b825f06350fae1f58354951312e443ec5b10d5521a634587188e3b045c13b83208e37070c0a9471984320bdc12f88688e2f19f443e47058cfa2a22381c487139d008e38b80228deb1c6437a46f78e321bda377c71b0ddd1c0638e870480471c0c01146f58e02008a00bc6f5002d1bde37b801696030dd42a6487d8a5221f2544c5731511216e33b885a95bb19ec56e4adf8cf62b7a57fc68d15411bae13686ea921f185c48746ad854a1ab2551c59b15452b361528acc95230a2454849f18aea27c24f2c5b113c92bf614b890695630a4c5584a6587f2299257dca8f0ffd0c7608b826d06392be600780be95ef160c3484af5823e0d22579c65108261962578c67510952bbe0c783d095db003c060471382b21c4a575c2a115792ba6254890a95cf05342a54ae586d20d52571c3730aa12b8622187d08bdf17b42f7801e8df71bec0114363821a14921a5c3b107660d2c1b14adf89d60b343624add80820b3411146f9802e1c5c37c4adb8bba1b0a56cc4df0fa52b5e32884010cad2b3e1ab83aa8e270854346806d159d1c3e2d986aa837f1c4c0114001837e0002376c4df12e107ee0fd80170dda1c3a38ac71b0e291ab62de84bf0d592b5600780b695a70e0c2b14ad1842a2b3e12d8240959b003c25f80be9597137c3604ac9800600dc15c86b9036d2b1e2de86aa958b0da42a44ac384ba211a560c0f701ba048255fc82d0d212af62d986a6957717843614ab9868e0d040738120956f16f44f24ab587ce0d52559c4430fa52ac60a7890691eb0dcc2a4460b8bfe23d2304c609003a182a557c16b04952ab62c389c895571e4434687f095531a143438780954f05c41294aa5803600643064aa38726159a32fc65f0cb62a82189c105021221ea188c313004a0c42550c06d092a11b254fc39f081e10743294a9d861e21d254dc4f909ee007a54cc10906292a5e21486170af217743194a95890a270a549c235046203ac02f4a91861601e41264a8f8d761e92546c68b0a5e19b23d9c79d057e1eca545c40108652a26293896e950f14bc2ab423d84320bdc11e4a858b7226f20c3c131030d2a0e0a1854a950319f42244a7f843229f6345886894f7002c1d74a798d1619b253bc499138f10f44e34a758966235a539c5ab0aa129c610b82150ef129be257845c94db149c294880c94d71a344284a69827614e237dc71d0df5299e10b866c94cb0d441f74a638ff612e43e04a598712141c52c4a61891221ca52fc6710d21297634289ea94b7085c1104a598d1211a252bc21510d529560fc863894a715bc29b4a518cf2282a527c67d12dd293633c86c09497045c18e4a498bbe1b02523c2c51405291636e88de94871b7446d49ef8a4e15d44f74a41895a215a51fc053046528f60a7854e9477053c0d149e38d06278a51cc5e112dd28de14f833e946b129434c4a33894a1a424eec48d13b928c60b28564945f12ac34c493d894a24f2516c03708f5)) (q (ReplayFast.packedGroup 6 0x5c24687f117a60cc4298401784aa09c439e84bd10fa1f3c52384470b2610a429a82c5042e13a42758111007604dc113801703061c541a540c58eb60314586880a818b031437d87e0818b031428c80c50eb600c4413844701e21eec09984bd12961cf42858509058213a452342c185861bf417c8bb682670b1410b8bda81e300c441382c5042e088c01d86dd10462f2425e873d148e085c4428131058a088c01d80f10f9e164c26c8be708c103161628217044600ec099875b0062209c4428131058a085c11180f10f9e111c5ec84bd12961cf456e803d148e13a41c280c48267120c5e4411189b21172078c5b1160100c61398bc308dd00063ad80211052111436c87bb176a1d6c36c87bb0dae208c0fc826b057a085c111803b02221d6c36c87bb04d60af452d8133042e088c01d8ba900621b5c41182c10fc22e845ef803f0e7a1d6c0fc832106362614078851b05f212dc3f8850900010b063ad81f90e0213bc5a784af130900c63ad86d90f762ed43ad86d90f761b5c41181f904d60af410b8223007600c4088c483130900c636c87bb05821f8436b88230eb609ac15e821704462f7c39e803b03f200c44ef8985097e1f3a018c75b04d60af452d8133042e088c01f803b17be1cf45d08ba909c61bc45818321130a044425f84b70f9e00c43f849858eb61c741908b870e7a0434060887d00290b0636c87bb057a085c3ad826b044600ec36b882303f21c741908b870e7a043443e84bd05811c060fc845d097a1c7439e444590521d6c413844513091b9e21e8448888b1d6c4138273105200845f786db0f760af45cd880b0bf61a5434984a50ada23ac3e74385870a1112018c7010dce0e140184bef8eb6209c139891b10452fb61ba8be897d700ec2304be9895a116a5f3c35706ea2f143e74be58962117243ec4bf10f92f8e1ab83ae97c3152c2a785b106f12f7e138897297bb0dd422f4445888a11a25edc22317b300ec5e443ef90f629bc01983ee97af12bc5eac5990d552f4e03e84b7017d2c1625f8b04940301f425b8a0090af12cc42b42c384e20b0c5d486f297a3103c21a4bc588520eca5ccc4a7172b002c214859307610b0600a80c0826f085c160813695bf12e437b43ef895e29bc22d848f00ba0d3c26b801b0d6e10541f74ad98d6e206a525c5e90a91146628c8a46930b09cc5a8849b172a20b2386c5970bf6152a37cc8190a52201a2e7c103007117360b9856a82db05b4125448f81be00d402e44258b3623921d6c38307610b0e10b82c3130900860108776870f10941c383b0869b0fdc21942b7857e292a020c6b70edd008602080211676291a0ecc48f0fe103ce2728ad8805f03a40604021978a1d6c3f0802104b209cc1388791104e2dbc39e4021978a1d6c265804101e61f842378827058a085c111803b15be291c36184d909d229bc22e87f1097a1cf401e80c5088a2ea437c870d14b604cc10b82b5056600bc01085cd0cd903ce5e280410fc21d6c237882709960b145238adf0d8613a407941b1884a0e1c1d640f389b2085c52d8ba9044604cc37c803b0e1a29bc22e84610fe212f425c83570e7a1f3c01e80c5088a0e140d882b701e600ba0d8c1d9036217342e7834c88df291c26c82c50fc2085c5cc406f80ce0262018c46f08d200c40374bcf8bc222025e6c5ab113d04de09b8226979710942914bc988ba136452345cd8b9a06c2385c3750aa11bde1ba845a818b296c5d4813310c100be10b8ba904461bdc017870b01892f1e25b8926978b010437dc4e5148d000637d80010df92f0e24d88d08087010c04d43598b422392000c6f106b200025e0cb77073621da5dfc49d12152ef609681b49777019c2354bb98f762ede15e831c96fb12fc5be4bb593b6202a5d9c43b0fe12ec63dd82f70f212ebe0ee8481175b1434015443f896a0e5423e41dd873a00aa0ebc1d703ba06121acc43f06b211225d5c4b316c12ea6160813714b52e9e25f8b60974b12cc1eb4ba3887611aa5d0c2170586011c1114b9f81fa0d121d9c00b07652e762cb854a973704ec52d4b9984461a5401d848308b901060208b978d6620a2020c0410eed2d961ca886487eb18742b1404187ea01043ad87e10ffe2d945cb882696cb1f8426d843d0eb62d944058b9912ee1cf25ccc4b70d4a1aa42cc82910546137440a4b6592ee1cf425b86a905462d925cbc27314312e5634986950ada162c2bf85950b2212a43ea87d70f7a1f6c396839511ca17ec31185670a9604a44328174931f04cc09b898e9727136c21e8976888310fc22086e696ab12dc5aa4b918852129c28e4977893a25da5c7c7410d252e3625786a4970316543e143f587ea2e040204b8b894e2e260058b85822e02625c0c77710521d6c4058b81104e2e145ae4b878e3a2c0c39e82910f212e1625786a50ada1aa412a813b042e14a429e8357170721b422f4b818eb62ce45afc2730d2525d6258892780fa11ea1fac3f50082209c3ad877704e6249c4798814924f1d6c139892712ea1f3c2ca869293ff12c422d49798262217a493c273124d25d6520889711ca107c0838514929b15342a481cf02a524ce4b284328a670a24298c07d04990fd60208829095e1a942cc85ab0ada0fd428284790706208c40a86b113fe20721fac77707ea12bc35285b10b321aa43ad88150f9e129c39e82910546) (ReplayFast.packedGroup 6 0x10341fb843499f301ec23d4cf782ce092a67ac04504da269a092c123024a039400780bc99e7219c39d4cf1874633be1e983d507fa0dfa676c10510e933ae26d897699d3003c0d64ce7801e06aa672c1ef00552f3e07986c0978317844f8489d84e2227252bc599178125ae2e5896a8c57096c52b46298ade2f3a27fc629005218aa27dc4fb003613fa671c17d000133862c2898699bf178431a4a398b0a28e266ec4a913a1218e10b886297ff09cc5ff4bc1884a2f0252bc68d14ad25ce13689728a13123428449238cea248a5e7c677179d0be62fe82f892ef1a044bb4387891a0e1a0d8c48d03612d163468b44949319dc524496f8a5225ba4cac6231329305633c8c14919719cc4654c03850e300a5dec1e71779323e20a8c8e836b04ac0da4701806e1c0266dc3d3081e0f5a4a0c94100553366148887c99af126c34c4cd586ea1182669c00302922a4a4fec25713f933460ae852f16a5333e48c84c2999b01642304b518cea2d42665c07d0506093a664c00300b9278634089e0998f2a4c641800318dd331625b80c0998716ac4474cb98b6632e2660c059197f0a6411a4c278cf6309a65ec14f19770a4c1184cb9897a32de15286aa996b19bc360446788ce219a5bdc6dd16f532ce0958154996300ec11c4caf80b208da656c16b00fa093a655c163049532a614c84bb00b22bb2653c4a91335328e0018ca2994b12a44ce4ca382522a4a650c00706fd327e0368215048128e633b8a38993b09ec51746338bb618ca64dc5db0c6926e625489b89383160c33889c099330a545da4c97897a04422abc5270aad30be1368c2e992b04a40aa4c9384f22472648c67f00012476338891c991f0d4c1d04c8d8cde1a424e1c6791385322e2cc86a699130a1c5574c87829208da0c4c593001609dc0c4431b857e1b0a164c2c9063521262ce8848990b163c5174c83846a00cc549419784a6065c1264af78cde2bda526c5dd1499320627086c098ff19e44df496b8cee25aa4b7c67d0b0a25ba63ec4e512e131ee06080bf0066023a63cc05908b92c0e1ea8b0307ad22f6181827f003231dc06f80e505720cfc35c81df117a08c263bc27f046531d6105865098e716e4638c28f0d4d119e346866b08cd31be1278c23049931b6076895f18d7001402f4c63846a08c40758c6298d308c4633c2d705b2007a632c2350462152c2a680eb080a318e0e8801e98c3169c4534c5f85360a740084c5d83e20c5c013862c98b712544e9496f8bb625ba62cc4af08b5315e20380ef003d037626b86bb01ee037406a4c558daa314e2308c518a8e08da4cac5a302d215922f3c6770bce2652627ca41112e041c0434c4d8db6082c32c4c4b8aca158c1c78c4982e20022623c3c912bd3116202837a94b3110c52c4bcd8af22f3261ec0e101a906d60e181b4865b0b841968c3c988703941a24c418d6a0c5a61fc0e9024130f60728232924709744914a3b852628ea0ebc233046e0a6c0aa415b82b6075c2ab4c3b850e0c0c557409580da025261cc085049930de2dc86ae8603168c47341bf8b161a620c2c1bf060104e60fb81390309276e33f89da986b0214129464d86860cfc32686de98670c2c0444c318ada1a6254ac4e5152930be27289730cd625da616c5890d3130ae36c86a698530924240421183c60842613c2c50d853096144807d11d1232e24488ca984707b40bb4c2183f215ec31a4c1f8bb2216260ec1ef02ed306e1408234983319e427086c4982f1b5c46f4c15887a1384226463783f210a431b4c138962117a11fc21504ae08fa608c4e11409260e12b82f71305303e07c808e9797169c3554973858e19ec4b945098a122f2a44ec045113930362728a5098171b742db86ae981317844df49358db624d25c9c68117250c8e11a8323046d060e2c3818290c701144314c078d16099c48d4c058a0e2772601c16706120942600c61d06b12ffe33a891c97fb082c0d64bfb89b21b12078c1f901e12fe603d812297ef06a40d681e10421227609d889c90c3057434585568a5b0a94354452b8a5614b44304bcd871214bc5e6448b8916219a5fac0c1017a03e40914bd187a62f441eb4bf3822e149242ac5730a4e0e2442a4b2787122c9a5f8c4e511852fbe27286c497cf12145efc43b10cd2f6e130886b8d1a21aa5ecc0b717a703f40914bcd8c2e21525e4c5f50be6007a5dac05904652ea600d80190c212e86344846c96a71a245a94b9b87122bfa5c3c2e705d2007a5a9c3890ab316042ac4b03869e0e8a580c06d0e792b760a7854a863f0c7c29b41838cfe060a55dc14f14b717d42f98231046a2616075801e91830a1412548638d020b141114715852a241a380c0ff010d146e36e8bcc8a33117422f80ef118d142e5a3887e89d714bc43144e98a861514204446f86e22fa2222c61d0ac90e1623e841b11f50d2e25584950fd90cc620e88fa863f0d5c22d42f986ee2882161c41f0c5d0b062c1874e856709b44b941af876e0d3c1bd41838276270209bc1af056504ce30288c0800300043bb41118b3e1aaa078c277022e0c7a062c4b5124d00c61a883f906f500865a98692802f166c475400180421d6c00082c50062209c062826b0f761b7441180171576202a00bc75b0062209c06282710e7a095443e80150df61f8413587bb0dba208c138873d04b21e4412a887d0f9e))) (q (q (ReplayFast.packedGroup 6 0xc2467687cf005616741ce880b1b3e15aa6ccc5911b3125f634188150d0a1fc46e0875b0b22366439e8289049e25f42984d998b921ddc1398daa81b317243bb8683102a1a143f880831b821d6c139859101b236ac39e40d981063704692803916ca0a246bd8a91002a02dc5d780d880c31f8441185c90eee1a0c40a86850fe2126c03080831b821d6c1398d9880c31f8434188150d0a1fc42e4806116ca1f3c2c78dc2924b0e6c49280089b871a143f8849b0b921ddc34188151b861d6c6e2c2730d31370e1448cac9a4b05cc1848d249b830a1c45c4dbf849e092c042830903ba370a6d2c16b050e168c6d24db7810600226d2cced1911367e042862712de20726a4ca41095a10445894c4986de283c405497d92fa31225ecc1e30ca91726341868517b21cf43f888150b92352423b8d9d0eb609f46e04d498d0620546a48da10eb62f646cf8da4932f16544cb4daf8bb62ab26cfc5c91b3e041c341881517b21cf46a48da10eb609f42548dad005605cc2b3859b1b7d36b634188150d0a1fc420f8359084a208c4dc880a9b3f1a0c40a86850fe235246d0875b0b9214145ec873d04a611f445a81730f7636b42b1841f0056143c3ff8da5112e367c3f04da58e7a09f46d24dad9b5a1cf26a4cbd90b923524341881502d621bc2b1873d095236dc3ad4d498b9221bc341856b1029327651787ce90df107c084886e8b931a0c40a86850fe22f646d785c9073a0e543e78dc51a921d6c2ca8683102a1a143f885c9072a1f3c5ec873d1b5e0e746e38c9d0f7535260b882811b3a0504082802b03c635226e2cbd90e7a36bc34287f10d0620542e4839d1b8e1eec13d83950f9e12ac1cd800901063674089c91f0eb5010e08980428b9336bc34188150d0a1fc45ec873d0b921eec13d848108f209242418c299862159a2e4c6850fe236bc341881517b21cf413f830b1b8a208c6e48591185217242cd8dcf8f9e265e2558996985330a467645c98d0a1fc434188151b5e0c2c6e288231b9216445ec873d04fa05f434785c9148236ac3f04dcd810612026e4c6850fe21a0c40a8daf04fe0c2c6e288230606371c1848bd90eb605ac6ce808319da15ac2ce8627083220746e48009028235240978dcb840a06e26e4c80b06aa0d5c38f4dc786160c240154dc58902370e12488710ad536fe6d08db596721a626d7cbd90e7a1a0c40a8da10eb609f434287f11b5e36d46df8dc1872a36966d287ce9b7f1cf46d0875b04fa11e443884831b7b366441146278c4e18940154dbb8c4600aa6dacbd90e7a1a143f88683102a36843ad8db50ad615941ca8db98f9e12ac6dbc56d132d36d639e8daf1b421d6c0b981dd0ac611e46d6c56d1b5936ce4cb873c9b5f36843ad808508f612041ca8daf0f9d36c632b864f039608326d7c5951b5b120c4cb4dab89461a626d4c60b0ca5369e15d88a29b4b16545174da384fa36626d0c281155d367e26d8cdc9b3b0a0445c4d9b82e607742404d998b221a626cbc5910ea136563478b230d31364e07986c49b232a4c02f801902a9363e2b28173128136360e3820e9b170a046a04d89881e0e7a6c3c4c708b936161068a9e9b070544631854e9b030e4423f4bd997b20a0c34186850fe220542988ccb00fa05cc0b5817112fa00240258b650072005408080b7175e0c5406cc11f01b125f6341881502e61a143f8807d0cc6196c1cd893b08fa12043f084830212238c5d78b2f12fa1ffa5ecc2830d061a14331865b0fe220542988ccb00fa05cc0b8830f11c62ebc0ee87ff12761f845ec800908fa12042418b2f12fb0d5c4be4bd999960a0c298830f02e60774181816b00fa012c5b28481007200540668bd89aff20543ad8777144a202a6bec1e1041d35ee14488e89af30154119487f85be21fa6bbc057003d35d636e8a749ae712bc23c4d718b7a12e414786aa9adf0a0463147259ade1ca413187249adf09ec134877a9a07136c6814d6d82e6092a6b5c5a5185535a60a1854c9acf05041184b798aca2de42b34d6580522cd42b585650b360e7a169c17102c6171a168c2d305a2007a6b1c59b12810aa611882a9046d3586181824a9abf09543494d5d8cee19ec3b54d5b9ab61d3c2bf88009ab715c42c587509ab320242c587589aaf136c3fd48f38d0623ca6aac5a10c420e4c2b449d5851a27526a9c4f109da007a6a8c0e71769353e33a826f109534fe02c8d3e9a9b1acc3ff49c58a5227126a5c1cd02ad35260d1888d0025351e14685309a8b106c20f89b49a872a6c3074d41829e2b742a6840518c534fe5da82350a1634f60e68d3b81de0bc269cc1d1039e08e269bc295046534d623c8481096a021a676c24f0ace33b42b2485d8d062172699c033010d34c60f781749a5f0014001837f003a055a696c00311120a140198b089a5712344e94d2986ea1bdc2a4854d162e101c0e7801e8ab305742ac4c3785421b7461b4d27882a0d4c1f6488d8b522232692c08304a5348e00280889a0303fc6804d218b2e159268fc59b0ac934761c884789a3716ec6734d198102002268bc4d90d8134561528aec869b10341a64d1380021d7a688c1c1041925860b389609a1f05940d44d0d82e61592685c4e51491342646187609a0f25c43b74d058ebe08643ae4d03890a141c28e4d01806e035267fc26105ee0ada529c52714a533f61ff850299f7) (ReplayFast.packedGroup 6 0xde41fe80270006006c06a801d002a00a418a86b3062e1adc26b81b90a1a107c09784c1065609241798231105237544138a8f0cde0002179c2f3064e02fc669468980c21a24408437d8d76009c003800306ae15b41bf82ef06fa006c06a8df10b6e169435b86b309ae200c2868ddb1bb137ce27287d49be31aec01382ef0006001c1bf801b01aa15b435984d70a1a37b24b5c81d105225ac4054dd59baa1fc26f7c691065f19bc338880886570cbc1958654938b19dc4e24bff904e1d6c4058bff0eed37b641388291b9e37ae0308c8c9bd3204443987d69bcf202c52fc06114bd37866f08ddc9bcb0a6c6b34ddd8f9a37744104de3853608c26f0c80b0cee2ca26efc75b101620545e087769bbb1fbc40d8bcd102529b63e787e1139e2052401ca6d100614bc4004ddb9b862a526ecc821103620243ef85db1a392d665ac87e0952b2a543f84dd79bae207a3f4c829105a1fa44118dd5191a375a54aca950fc1375e40c8a4d0fb9375634488149ba720243ba87591ba301845ff4dcf83b2209a6e4c81b138220226e2c231046e0a6402f4dc38cee19e43ea4dbf9b7e1214248872c9b7f1f4424e872e8fd31f443f587e9149b13945264dbd9b7a1a3434587e69b7b1e0434487869437139450d4db58abe04ba6d6c0610f1a1a343f64cdf8c2e337a179c01b003a0bca6d5ca1d0ffd3666060870f002935262d688ea9433018450c410f829e0a4c11c40f5821e147c07a8098978701845e14d258416168c0d54d1d8cfa14da4c0c6711301343e1b283d107ee0d5267ac01f10fe35e2675c1411a1d3276201887e989316bc6a04c29810212025dbc4b118f12cbe258890300b211742018a9b170e1a1e0a5823880c31a1c03087909627178456549798b3a1592481c059182522e60f68174911b0bbc1e8486f89be2812342c59b1a511a0e2568d288ccb09cc66b465b895a347202ec45f162e01722e4c1ff0345128e0b5888c84a301e412842b58bba309a06cc39b0011030e251849f0e5501862e487770d06205434287f100c21eec13780d9018601f404280830e7a0ad40ac817302d605c40ee802b0eb6002423c841f0a1a158c59785050ffe15b466e8dad09b61f3c3f0800b18910ad60618683102a1a143f8807d01b201842e4868f056a1f3c1ca888d08f215ac157886f04950ad60618683102a1a143f8807d0e7a02142e4877700c21eec137868f09560ad432d839d0056092c15789951206208a32dc683102a17243bb80610f7609bc61442b584de09146188cec81871a143f880d908f61a0c40a847d073622e41298109073a17243bb80610f7609bc15a80c300110ad6015830d03d21e944bc812e81870bd4332865b00560c343d282bd0446030c15a48b98d06205434287f101b211f41ca87cf0b921ddc03087bb04de05ac3ad8595146903662e4877700c21eec1378683102a1a143f8848301b20e543e781130d06205434287f101b211d42e4877700c21eec0b588b904a60a3417a873d16262edc3d24b13873a0c34187802a81b3120c2e4877700c21eec1378683102a1a143f880d900ce01f4239873d16261d6c0b58c289627120c1378b1309061a0c40a86850fe2290467a87e081b317243bb8683102a1a143f8848101b2202c67587cf096a225c39e87e1193a25b43ad4c9d8b523272675c0d91016120c2e4877700c21eec616c26f185932760b5856910de094a06cc6850fe2120c2e4877700c21eec1378683102a21243ad80d916ca2c4e48f87ce81b31a0c40a88490eb61a143f88481090617243bb80610f7609bc34780d91b79198e2ce856681b3165c2b389b30ac605ac43782af162a00244a6836906de1322030c5c90d06205434287f10d1e018406c8b1302e605ac0b88c9d125200ac54880850e7a11f424084830206143c675894d0cc613241b78457190b00e400446638ffe1ddc3318897190933ae2e487770eb609cc6da4c9d8d062054589816b0eb6018406c86850fe215b42d087cf193a120c255847d00fa1cf264ec5c91b8a1dda642cceb0fc12c4e03080d90d06205434287f1124a2c4c01586230ad52c4e341881501b21a143f88dbf05121cf412a86211aaa36642b44925810a0c2c12940d98b921ddc34188150d0a1fc41ca87cf12fa32243ad82730b2a03646df8289124925f6185830903b9036634188150d0a1fc41ca87cf0b2a17243bb827302e62c4a030c5c90eee1a0c40a86850fe2208c03080d90106349444b8dc10f9e1d6c2c7827312fa2c4e0ee8a91124925f62e487770eb609cc41186850fe21a0c40a8083112e1f3c2c7893b124b28bc39e40d98b921ddc34287f10d06205403080d90e7a09d4411897d112e24924bec97d0b921ddc34287f10d06205403080d90e7a09d441180851b560024589817302d600ac3ad80111a9216446e74b1381b21cf42b38c9d002232142568367162636e667d8354993b159c2b68c9c9b571a0c40a86850fe202144be85c90eee018406c873d04ea05c44d9856d1b5632764468c9c9b571a0c40a856b0c4e20743ad877710461a0c40a8c850b36367e0c1880a990b36e43ad497d8b921ddc34287f10d06205403080d90e7a09d44118395124b32143e740d980fa24ec144892480c3208c3f0806101b225f26ccc7cf0ada28ba4bec683102a1a143f8897d00fa021439e8d990eb605ac1438c89111a)) (q (ReplayFast.packedGroup 6 0x20da732cd0109ad20de71988370906249c5914e3d8b3638f271fcdff04fe0fe411a83dd09ad38f666b81dd090211e403e84c89387270c34888269387018471f88190bba207a455c87f046d11ce24284e5138507a635988ab19ae0c5401482d303c607a472285451c7a0dbc1bb800905da1174269847300710bb6029805105da074c00f4e3d9c8a399471e4e6f8f9e121c3f84e6d9c462092735ca97103d39a603086929c7b15b471988271c7a3906339866f0fbd38f66bb8690977f013c01c48ab99ae0c540148a6505a6078c0f481ed03e20c44722854505ea135c35983dd177e11741b783771c82002401b80cf049e007c12a81d305da22ac14184830ada38f434c87b70eae207c07887389ccf20742ee882299af009c53283ee977f0c4472282d3062a00a40f881ed14ca135c1ee8bbf000a00dc1278cd71c9615ac73385b111123772733c5450ada399c11b8e1106f216b43f44cd784aa15142b6848108f60edc3518379074238442cb859d046e386c73480010f2a335c3d04e6980c2375a5dfc3150052299426b83dd03da07c42a2800901aa0d3c1b480e10ad608dc5df8ddd1ccf1f843dd87f10eee209c13788ca977f0c44240807d177e39962d58e609cc71a040004e6190521f8440e8a4d10452efe7198bbe9cbf38cc3484bbf8fc21ddc39e8bbf104d39760ae8b529c8b1acc7224e1986ae15b470c4e5b8002395e6ae8e569cb3386c0004e499c92135a12ec79104ba1dda723c3570ada391a72bc8090cfe1dd272ac3091759234603088d09ca71b7444c45f98bf21172728ce331bde209a727c47b08f200ac726c083072e0022725c3b71c8539261ee845c9c8f209c1978e129c8b0d5c2b68e279052202c33b8e269c870d3c1cf4e4194de12f4351824f006e022271fc0610f42309c3b94e3d878a195434e86e09c7719dc58e4e39853208ca1e2c3c507fa10ca275c15d09d520e641c878d04ae1eda41cc831107138de3f089eb104d28e640587e1103a1f3c41488230a5228e271ac67d0ce6201a38fc80b103a208c38f88269c6701844134e3190421d640c1877495872b0c3bb43dd806a0f726ebcdd7104938be3f087cf102a1c0c3f84e2d8576205a715c3570ada389a40bc8170d8538a623e851688e711cc28b4e278d66384a712c80b0fc21f3c414881516561c12711c06113d61f7a710c56d06ae1acc6488e129c3f078c0f8887f06520ff432a4e118036007417843cb8f221a2c40a42d385a6384401581e911c60f2c2a2812e9c37386c337867b0ee53876238839e9c37209433a87749c2304240808e1109ad0f2e35b83ca9c33202c41486771c252b0e030880b10462b0c3c8453d8cfe14f21e5c2d314ca15b41e581310d66386270bc8171c2e202270cc80b103a27144144e179036176c4104e158e4a1a4a709cb291051324e3ad8c930f75384635b8a64971f00045c787a09b871d6c413877704e6370a6e5c66f0cf21f726e1c75b102a23cc4134cdf8eb620a44058815103a1eec41181f919bd35de24d87e09923370c404867d0fbd0f2e1e583ef8212040426b43cb8056238c179c1e9025d0b4e35d82f305a60f241e583b706ea0dc435b802700520c5c18a8029004e000c359845d07ba0fbc6a28d770a1a32426bbc45d1a8a1acc23c8c919baa35dc6f687a3101232443ba4d778006058c143824f1b9604fc6bb80889a8b37fc02d8145003d0fbe4da8d450832135a1eec0df01a90b4e01386bb00520c5c18a82f307ba15141bb8dff0d6637841f7850d0d6e0b4a6eecdd50b563772706c5af1c1d0fbe35b802700520c5c6f0831507de0b4e6ea8e1105a637762d98ddd06fa19ec20b437d86fa1dc2169c5c705a63834143824f0026027c054845c9c2315b42d785ab1c1f3754703c48f106f381c41287a31c121dd2247c8370f9612343f643ef804e00a418b8de1062a25d4009848f1c1a0fbc6b94e0d8b8e0b4c1438dcb825e372c0d1448f804e00a42b685af0b56123c26b84151c17382c23c4e079c0a381c3378772891f0c5c4ba848f08ba382e24187771c0e20943d180611c1319d40004e078cf638164138e0380c21a426f0c029004e000c35b8171025e35140dc801901aa135c20a841913690f7601386bb00520c5c18a82f3000e000c1ab856d06f6006c1fc83fd01aa135c35b86b30a1a107c6a283dd1bc20cac2dc86dd0caa1aa419284570466380248acdd50fe2205448a87ce9c0320a46ea8ded9aba105e00087a487bb15b46f6437d8eda1d9c3b78bcd0ec50bce003856d06fa151417983dd082a0fa420b8be106f20f246fdc59b0b5a11e47004df983f2185c31ac5dd0c6937c605e80bf01ca018a344c0610d121fb26ecc82510421f7c3ac878f102619cc6034a6d8cde2aa2179c37d0a8a1aec0148027000e0c5c18a8df11bb216ac5f0828b003a37e4282850d0d6e06e409782490d66006c2d885b3002a000c179823100c629b46fd80bc94db36fc53642f385e637ee2418a6d94da1fc26ecc6bb06fa009c01483171be215b46ec8dfb0a1a1adc700c6b30fd137fe43f8dfd84fe08c26edc00706f20b4c6ed4dfb9be237e6013800700061adc26b84ff01aa006c1bc83b7078a10826fbc0070006135c06a801b06f237d61e483b708f137c62a28029000e1adc2cd817106f2376e097801d0371376635d837d0a8a001c2d685af0b2e) (ReplayFast.packedGroup 6 0x234e03088d29c8319bc4794c478d26311a621c0eb1885372e6e58e4110493a0e27287d09d031e843ab88110f6e21a43c64e7d9cfa1dfa599c02b1666002273fc6710fa939f617b87a89cf70ab45844e79827e04ba73bc79f148e1dc273ac0d3001139ce0a582309ce3065c140824b0322058c0048033183539b620c8a649cc7051409781c5046d397e4da80089cab143c6fa4df98d6e37e271fc80b0ce2209a715c8070cfe1dca682c033001129c65388d049bf31acc6fc4e1f8e5e124c3954e0f8a1a143c0b6cb15005605b400448398e7212743ee4831906220e43ae4c0f81822c2c60780bc9c17014c0044e079abe09326fccddf1c55377671f86c514921eca054c6bb0151370e14b82329a0f16ac2db837a9a0312943be4c47988e20923c4c7890bba1e2a623c8190eae204440f8df90f6d2f8630b89c8971f1a446eb40a98d6e02a2487c453188d02ae13388f2815302ac26680a8890f1e943f08e630eed105e3f08777064725dc39e4245905a1a646eb40a99c1602ac1228005000e0d3c1b4836f0d660c8c05481a38b32286a054c6b30a8a100c26c856d0a062e3c2e3841708f21204487810506222a5c043831711c602a414f81e30345105e71984ff104e121c20b8a471a0e1dc25c7c56d0b3a2f842408105171e317454b88e30ad52f8627f8e331a02338a5c7cdc3121f39c42404503856a140a191c24501561acc705836f0a8a100c2d785ab06451346022844a890f1e543c98e55090e1e5a20bc7df0f9a1fbc24388728647140c20b82b581da03bc11b42459c161514055840309b22f841ba845908a613bc26882450b320ad41888a9706460e8423c8ddc856b151415a882905e71e945238776856b2db4707424589de114c22c83750a8a100c2b682450b8e0bcc1888dfb056a2a5c1d08479121d2a5e0138e0685e7306c15a82f3124e243a179c2b51c362c8c72f424589de11642a2856d0b3a09141888e330646386c5c742458b3a13bc229845906ea15142b682f3048a370a179c47908f60e742af810501060024179802a89a302ac5f084ef08b2382c2a2856d0b5e165c2d5841709a20c8c18844d189de105c2018b6d09a1105e719841689a313bc1ba845308b2387c23c848f152e09166a98235046e090c12281c5025e13446424e1f8742009c2078e1e9cd71a4415a4dfb90fe043a5f0ce0b0a8a02ac201856d12be311c5f083b71bf5395643987949c9f08645464e4d850608d2705c6b71c1537b60008ded0f453916082810119090afe16282bf0ec138fe3cc8e2191861eba70fc3150dc22f660f88bd89c3321fc1194e0f86221b8c46e4e0b815638842778e189c0f00a418b4ddf865e201c33b882499af1b645aa4bad96561b02055c6b7015527de63382369387377c411432b8cea19c43b542d38f0a09a439940ab8d7602aa0f4c68b09d502ae35981e919ae39142a282d301560dbc1ba8377065616644e18317005200241d089f7175a145c53784af006611f25d6c5991ae637724e1c59906122db46ee84af175a393a195ce4501560ddc1b781e90a8a0b4c2b6832b138600244fb8e1b19190ad63d08819056a2092646ce33104e097434949c386ee0dd466b854516da270c6468e551b9932362b6859d1caa370a4e1c54506ee2db41ba856d191a270c6e6c827121f20743e78823102a243c3f849c39c3625d459189c31cd532362a2837716da0c241ba836f19ae15b42ce8009191a370e7198e069a031f3c3ad87770fe209cc24988d2991b07746e6432b9c8a02ac1bb836f03d2151416985af0b2e002419589f790fe27da20bce1b082d2db613f850b04612a5e70d8e04815739140558a2d8b5616642d88a1b903a20a441bc7cf10462a5c40a44ff89fe1f7c340877489ff19ec33c8764878b1e9441487771cce309a055ce4501560f1441b8828878b16bc2cb832b9c36370a055c2d31c8a07a427f80ab19ae0c5c0148a1b065628b41e28516945b078c0f685450b8e0a4c51d8231002621fc1b6800900960c8a1e2c54507920edc1b4800908fa00cc191432b99ae13fc18b802903e207a472285451c3e08c41e2832a943715b42cb8e6d106f20743f088271436208a055ccd7062e00a453281e303da07c42a284d707ba0c8c41b8a2d1cea15145b685b511f6120423c8701015602a40d14b6d8ada171c1db8e0a945b15b42d685af11f6382c70748378ada165c739856b1bd203642418a2c89ff07a41848cd71c8a151416988370b3216cc2d8817706a213fc72a8ddd051622241188cc7046a0ca40518b6c89ff16642d985ab09fe0a2c2d8854509ae0f7411a8ddd09ae00ac7268c6f1a0211d400d8439084120de0f48cd71c8a15142b688371caa38cc6468e1b157e209a671c7a119c61d5a646ce331b8e09fc118841f08220c94194882d0caa375c64688730fbd38362418dea906f07a466b8e450a8a38fc41b8e731c1a39d62b687e89c1b39cc2b685ad1c1939ce2b685970b3638f46f44e6f892612243de4e3d9cde1f826f4ce1b138620a241bce450a8a335c0f482d31c7e0c2471e88371bea15b46f4435187f20d441bc4de99c6637a2735c813104a20843ba873b04ea2422726c47b1c9a11e215ac81f056a1dca6f4ce1b1ce211ec2418e6d0d2237a440c8e6b0f9539c603e8083001213241a78478906f39142a28cd703d238fc2b685ad0b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x15b471988270b5a1f3c51387e0927324e43ad44ab871a0022061c0c30e5a12ac3de4bb39b8e09325d8c01d1b052a1e13c827b0e41248602984608c6b353c3bb417f8fe2185c543863502fe248252dc4bb10851e2603a80088a87150c52d47538f12099c3aa85dd0ea52cf602d8b3c975f09cc13e872289ab20543ad8e8509aa209a2a0c54100412e3e27287bc96a310b432a4b3d9aa61182599c29519e92afe34886990cde1d6413e873a9553116c2308059098d249624d8924951b09e447944eb879620543ad881d09d61e42530c5db13e11c6638c879094671cf424688fc945b1e4c3a387c50efa1c643d349b58ada0bb2487cb3f04ce3402281ce351cfe1f72269c7a50347230c3dd402186ae15b4010890f0d6e1acc26981a309a6140a1eec0d507ba30f400c81d692d712f463c41a3834628e42d2896a83470da40d1450386ae0dbc2b6850293131434287802a927b13943bf44d38d6e167c2d5835709a5243e35980210d6e243c7234925894a1ef2487c56d06de24267198e36916704ec4e2483f907e098c13387449157124c3d5483184b226223f4c41b083e15aa3ecc791042a2a32010c6bb00411ed61678c988f6713943ec455f80c2126c57b455b80c227aa289c8290cf21f82010c6b30041140e70b880b105238ec40e40ff81fe022226ec0290a25134e2b6896a804300841ab856d0d6e389a010c6b3004113361e583a190520d2e3d280010cf61dda122c7a5102a13743ad402180421adc51641f39cca11ea0e4ca470ed906e605487d683433a0c3f740cb89ca2082054c4e51025008635988271bf20684065859b12be11642ce890f080615140548061004222ac70d83a0804301842ce856d0372386c01041b99aa6166c2b681b9046e07240e284cd08f611e42af855b073a07cc7318009010200aa0d0c0cb121e100c6fc85450ada06842d685af12be116441382451c3619bc45587590f9a24f43dc4245848a13c4719834b11560e8600084d2869738cc3d98e331abe08d20d0c8271c66032c487840309b237e42a280a90ada0d2c4af85c709e211646a986df0372140c1028dfb1c36068415d86c514661f320d0c1a106820a7c0908b37004e25141d0847e8a07140c70d866f1836204c41087b90f9a1e3c25282631211140e71985030f671a443498b2304aa20c403e892717a602ea281ce33183632fc70a41b99c66123c0dc434b8a8a15b41ba85b51b96140c719834a8a07100c28146658d2609e433247a380f200aa3cfc6c50d821ecc2ee879f11861ed2332c74b14c21d22065c6b301950d2e000834a8bf31e94704877689ab02ac3c844d38f261d0c3af84a516a1032e6fc80cb0b5a15b471988270f9e3a14519434b8e862d7c3af42ed93d61f82109ce1f0696125c3df40cb9bf2032c10982ec8873106c1d042ed8ada209c3e78e85094a2cf2109c59b0b6a0dd46e581979046209c40a875b180e1e42065c0cb0d6e37e4054821305da10e42e38e330ada065c03e8e711c362c8c73544398a8a02a421c808300123784532802b166a2ccc23b84751c9237da21cc7a3175d0bb62a2856d06ea166c2da83731bea383c6e58e3304aa0bb46ff8e8a85db38cc6e58c4684271adc6fc8665042616746e642138d6e38cc6fc80a90a8a032c33287e906ee084c5b68e1b19c6171c2b682ed0872378468285f88873171c719856d005605cc6af824a85db15b470342139bf202a42a286b7019619943f483770b8e10e410982ed1bc2002468280751b0d0bb653285170056135c0b98d65006e0022109caa70f46084c01581bb0012094c176855f0aba00e426a84d308411fa66e58e330ada123c5c747a382e6094a332c6b71bf215b41ba859b0fd1032e35b8df90ada009c53280ff019616b42cb83a1116609121dbcbb10f4909162478e33104e06e6742869082f31e8c272879481971adc0138a6501fe37e4054817906ea032c2ce83a11166373207fc1070371032e35b802714ca02a46fc817906ea0ddc2a285c7048a0edc332850f09ae032c06980ff003e0024240855f0dbe2afc0e2812e8ccb0dd42b68e85091e2aa441343b78b8e2db41db89250a1e02142af8480876f386c2e38027004a18b42b68e331c96338c72f807f1c0d09166fc80a90d6e05e41ba85c7004e29941bb80250c5a15142b68213048a0edc28784d70196034c07f801f0012120423d855f0906115c7318de88c9b1e9441487bb1cce0c6a1dbc64d05520aec7428823103a2b6c4144245804e09141cf855f1869091601289b51cbe06ec069807f05da00e20bcc02714ca15b412281790b3a16d41d083b70a1e12040dcc0ff09ad05e6122802714ca15140bc85c703720de21e4cbb30fc106e6012801d037215b41db850f09ae034c07f80091b6a12021dbcdcb105a2cf46eb4179848a38cc0138a65004a15142b6859b06e605e46ec83b70dbe199455f850f07912afe26b80cb01a603dc00f8009068a070409743c9905a29b46eb43b79c6615b47408e55157d09160138a65004a15142b683b71bb60024069807f09ae0934287825504890ede2b683c9076e166c3f4850f08f13a2e00086930f413a16413866f105119367198e1b1d0a338a0d0c64d03420d1255fcdcb157d3a263bb826f0f753a1e14082308ccb15b41ba85b506e6372c43f87e10002338c3a186650ebd3a1624788310d31) (ReplayFast.packedGroup 6 0xa6c63241a3834620a26fbc04b046532fe0a78cbe9beb052443b4ded854a1a9a0d1c7a50fc219e427281a29bd32fc43944dd9853a21f26e6ce7d0efe1ea439682610f520adc3964bdb850a1a9a5cdcb9b0f212a861c48aa085ef0bdc10c8bda9abf1cf4684c4e512ed2f1e3dd8bc70eed302601a8233046a38446af40df839a007a01ac03501be017a4b9c21712e52f7e6848774978f25cc39e4bb1940a1eea3cec6b70f3922765ef873a878b1e6c1e288128c9b101c1ff865881ab1acc06a4083810631ba1bec7770eb6227439e42f18f9e0f2451140d581aa20520dcc81303721e6a01fc03f0a5506e60dc8a4681ab05fc06a85b10c9a342a06ac17f05e20df425780d51cae193435b86091c2e008422d84d916db1b04414437d82fe03541be85bd1c010df61be882892db309c3bb437d8c9a1e9406a86b71c2e309c1be490d84d62212178c64d02fe37341784555901617845ff450b94a2202a274c777099f1f843f889cd0e790bc606a8e5705e20f2c6f642f181aa395c0bf8ded1baa1f84405875b0eee2f1c4b6873c81ab05fc60484cf0a8216fc2d985b10c9a142c490845b0d461a745d8801f121a135c2aa80d505e2009c118843709d124361fd854f02920f84004455581ba135c06a80250202083c1a3450b96da05fc26785b3181215046a98bb1052e0912267c17f099e0a6c2de8b6d181219342b683cb0d6e18240108555095e316435484ed1aa6142c371455590062432267cc0902fe19342e184b916da15b435b86090042116c22f805319be0a5c2768cdf10fe354c40183cb099e08c40a2800906aa0e0c41185551a8b185c40e4b6d981205fc1428b6d0a8216cc2df8bb11aa6007c62c892108b61a7425e8d4505e208c40a48c6f00120f8407f4d45850a2ec46a9845b097a248462c85bf003e35140a4854f07f637626a2c28518de37840444b6d82fe302432682850d6e18240108b6d097235c452d845b08be237458584ed0dc635146378de1011205b46b94de1804a0c2c6eec17711812db635b8609004215b42e18ddd095e316446e84ed1aa61b8c0a58b6c9bbb200c6ea890d903a208c3e787f10c2e2432604c17f0d6e30242d8864d1435376e6828b089b9b16f4685c6b7143530ce1af87ce981f0c6c3dd4c0990521934648880b104630243f0464d8d6e193256dc059053a12f4607493986be220c49c844e922b2b6c11847c78252002238cc7991be63882326c8290c9a190c010817f0dba1a742d58d0b08b613644058a491039193640a88290f8e05fc2d588030b7216dc2b6880b0c9a1fc46ea87a50f9e1d6c1a58c3316de0a1439e8b0b0e321eec48a82771b9a0ada619c38913211c665b7891502b2222461988c08c9b1e943ad84af0c9a23741e587188c9b2cac326875a8e33290c46e87190f7537665b78b6d09da135c07f80d5020223126e6c15905ea2302685c17f0b562ca664889b48f8f1f1c41449cf939e1fba3e3c17f0b56202c0bf85b70fc22ca468587c696531f841af817f0b5632442b68b289b6b1f846da87c70f862e3c5244db5901632441af8a949b6700140434d87838e07341a24d8389121f6a285c50b1ce5359612c87729837053c60d4d5f839a038400f4d4f8ada39a2415c061105534e60a58e869a0315b470140bf81f6041405f4cb385263862658c205067d32ae27287d6967b21443c649eb88c22c2411a81451aa51ece3d9881a936b37740bc8df30f66177c18d8d0b0f5118d614f8346857f0afc36145bf80322cf2176c077001105fe359817e85930bb422d417f82fe0b242df8e330ada209c31a89b50eee27ac574873c93d715b4719817f1bbe0b2441385c10b7e18d44da89eb0fc212ec6f78c8d1b9e249c03e850d0a1e301e601802a936b208c4058829102a209c6ef8e3313d61f844da85c91b9e2bda31ac2c91046205441387bb0c6a05fc4058815104e377c4da817f0592209c2df85c11c6615b414c8c071b9e37ba603c56d13d61f844818c4700b2301a653cd391aa5301e6038d52993b12a439d4c3589521cd22e4c903188e327464c416182c217225cfc0e501ce08ca326c9f10eed0b2635982c88b8b1b6c36a8349023e14fa164c17f104e38cc2b685c50b760b243e745c58d262e7c3d2864d02fe202c40a8e3f104e38cc2e28001186a26d4623c4bb18f130d60bf8e3f1c660004413856d1aa637bc41384a91b9e1cf44818059052a301e69c802097ff27c43ad4b9f82fe38cc2b68b9f17fe16ec3e782c9104d2e7e326817f1016205471f88270d261ed44dacca70e791a4e71989b5104d1936359817f101620542938e3f104e38cc2b68c931bde1a4c2dd8e890f9e193424f87e096bf04245cf42e38c060b8c36a4adb8262220a513c00300bd1a461438cab162a0022326c56d05da193434849e989321f2a16bc2d71ce524e60988cb08c9b120c4218b2289ab1e6c1e2c8c30f610b262528dee82db09fc1c8838d1b8e05b20fbc1f705910bb62b6835713d200820cbc1c3196505fe35b86bb0d6620a4742881d09aa208c1e2817f029e2b6c32682bb197505fe35b881d102a135441186171c661acc74288270d760f144148e670a8215b43ad81970b8e27243dd827f17620bb46a98be902fd13562d7875b0d663a1441385411c6615b426a8b5f0eee24e43dd827f1762289c6a9845b08c2120c02c8db2944f)) (q (ReplayFast.packedGroup 6 0x3b8e72e83890cce2bfa593c4910af62c9a770c39f1d653b7e43b894d02a600741bc4edd82d60a3c76dcced155d3b6620a83531d6536466c88b089d533aa43d44ed7853a2c121dfc29b077d3b565cf81229da70e642b14ed18dba227a700ce010d4d3b3e4b1802a9d9b208c4ee87ce9327264c4144ecb8836107c2b14ec990463b1e40585850f9d3b160f281e10ac907ae405896f0f9d079e0f381eb0ac93b0e2b086529d831f7c24287ee9d7f0a8c5824ebd9d66238c43a85649d771f843e7875b10160d7c4a78e1290a70e644294e319c62202275cca4d10513ade2b3856303de18b21dfc6ab077e06aa75ac28f155d3ace2b38ce50ac5105620c84150ac53ac62b2841d0acd339e2de82a519cd216e41187bb1016216c4144bff97fe202a757c3e108113aa63d58ea90ef50bc63f082f110153ab60e781568c571fc43c8862b0eed3aae003894c9d532f9c3944ea78466007c752c0e5069118ae315873c9d47004c0d64e779c6e15241fd801e8fb320743ec87769c6f15340e785489623054411b4ab9854a1c3a266cb111ced010602081a30d6e2ae46ba84cd1c4b1acc3f08e1719223a8a266c1a300822ae435d86b309992ae635b86b31c4a068c55c8e070d76146c6618e369a171acc51c4ab98d66342a266c9e505160a5c15084cc844f0114113420384060c2455c4ea3937e20a2750c17b035539c603e82911ce214c2100c2011d3f059c0d54e359c6a1e920d1c6b30d76068a74ec6590c9e079410647b399221b1436187b30bbe37ca74dc20103553a6636b8c72978f2f1c3bb4e979d2e1ef424e872a9d2f1264253872c9d2b182c2a44e9387aa0f4c1fe84349d230a7448b4bb98f4a0edc5dc4e8f854a245a746c5b3053606e2745c88911c62312563c28f158d0df63d287e10eee085c1be4e1f9c3e203c3a885930f8901960768064978f08545e34cf783061dda04cc00b01310c361868cf68c2f205440588230f9e185c40e4e8389ea13cc0998ae69cfb16f435249cf939e1eea382c7050f9d24b603e892c870310141c04e7191c6093a020c68f0d76010248ac5270ae62452703c6dd0b7222fa700c2a3098521f6151887c9bc7053c6f14be197c220526f4c30f00fe23126dac04b00e600e266fc5fd11e932de00d80190c1d30be00c815110f12f86411881d0f2207a43ad4bdf853a2a6256cc5b31bf12a666338c690466054402a801e943f153c010854a939f1a044148c2f0e7922763e78cd90f21214650385488f3b16ac52544ff897e13762de8cb688d712fc2db86aa8083010441343c58b6a35020dcc14f1c1e06860d681a903c205ea020c81503420f14359852f15b238040dc81a1078a01042938cc3101501061e2876d0a5e01021e2c8150d660f147008828878b1e9436e86b31c0e14143f083c50a36227c44c85b709061adc6da89cf0f990f163f886b310521f8433c843b1baa21443c841a1834211ac3eb865d0d6602a41e2446b834214bc3ce81a10d661f843dd88290cba2fc20d0c8150f4a06e43f081a10fe2381c26e8a990eee2314033843b1baa1414242846a834306e43f086b30342381c28286e309fe22746f4829d1ce212fc357856d0b621adc66f49b78ade176c5f041a19c0e1acc26e8a991baa141427f89b71052231403382851baa19e40d0843b143e38f42354a1f8876019c2db8a1f0d5526de414867917be19e44db4de9905219e473e81a097bf08645ef489d9b7e37a43f7889d0f1d37a66df86791bd2068421d886717bf1dec49e88c289ff1dd427f84e517bd299e40585f110390ace3dd82b30e7906e653386b3037214bc3598e830f392a2e32b8a8b0ca1299e3f887a50fc210ec3408dd514cd302e15184bf18153a0e3f086fb10513a0639e8e7f90ce1e4273ec7030f9d39c625f800f0b7a2d3428b810701fa2b3230bc61719c139ae1528abc98e316f46384e65857a0aca6f6c8290dae16e46f64401880210d24dbc9b703431afc0d088c30f55389e102814d19d138561b9801e91b310c446c40478d02011c273844c9103179409e888091fb129c47e40838006020a0f4c57b03d12cbe14c8b2e917b0b6445e4def84fe389a332c0610cc92afe0308abe9b33018470a4c9380c2324a2fcc0610bf1357643e8d98908b01844224b119aba2c42514c06114510ace34082b286c319f41b0468b80c237ba2acc68b0ab1398e33c8c8095ef018457b491b80c2246a72fc673143126062b889809a87101c6a14a59891a296248ec06112392ba60308ae89cab05cc0ee46e980c21ba2485c0611215221e03088868d2f018434b469580c21a52439c06110e5211e030884685c71b6c17149618612258270ec27f1285084e347821298db106c70e4c5788b231b20e8c1d118ad33a614f8ce89c0f1acc7034bcd902a20744118bcd0f9d392e40a84eb0af61d6a724c7f10f4a1cf43dd82f70f21391e1fd860c97731cf45dc877686fb0df44054ce18bb6338271dc65915e610ca71bc3cb090d38d63dd82b78e7a0edc15b4e27829e3a1c710c3390359387e70f85810af21d5270fc7c90af61d1a70cce0f029e06b40d481ff02f525ce3f087bb0eee20a43d289730e79381e4148e071c031f8433c86b71c0138460a78e869c1f05246324e0781aa068c4478e069c13100c2a44e0790521e943f086fb0eed345625f8d149c03399c4df4df9829e) (ReplayFast.packedGroup 6 0x3e3e0a784b50976028c25f829f001e01d452e85bb086224c40a0814f07a2101452e820b0ca606ac0f7817a94bb20bc3f887e114ba209a7c6c0f309b61ff27c5cf8703560cfc124817a9f0f00a401281ff0356238c19f4f7d853e003c57683d507a6047c1fe8d1590fe1a1c00f4931853e003c68a807707220e3403d8009126200aa68ac29f001e34540d58ce90252318c548807502ce00ac1c58ecc98c705ec014802518c534567c3833d1a2a3df27c4cf37104d3e1e4de8f7d84163c1c41788270fe229743f08c99066e32a2766c009011e05040b181a89973209443987de98c70e8c002808e955f01cc08e8ad494270e3c68749b7955e05ac67648e190b21eea332c59b0a91068e3dd882300b21d6c40e866511c2202c50981a3136d284e76b8cd91c95068e02c81a2936f1f843ff84db169e3b343f848e180b21f8429a85290bb6161c68e8c331dae26dc40a46658f76208c3f0875b104e19cc2c8866480df01bc25c80ef86ea2c5a037c05b0f9e32e439e8d850f762384509879104c203bc11b8de302921d6c005845d01c6129c08b8b1706de0024037803894f73b1432940ef99721cf46c287bb11c2284c3c8826100b6006c63380ef0f4a0edc537821910d61fc2509c05b050a23e411a82330a8a03bc23148e19b0a1eec65c873d00b6006c24184af022e284c3c88285046629ec5c387ff169e23844144a13942632e439e8447129601b46c287bb04c2045c24187cf14f60a6c04c875a94f71acc2df8541088e252c6c28cb90e7a016c11a86a70a8e1b8c6318a7a9427111c4a584af090632e439e8a130ffd3dbe2218f6e9b0b0a5c5a34a7b91d6205400c8a7a98c711943e784a70b56016c66187bb022e318c2a48add0a960dbc3ad8149001209dc0058d8513161e426c2c5ab15ba330c00c82850466038401c807f1dc221c40148d8516ed318e66187bb022e11942fd882918c6151c2df87ff169e2382631c05b003627dc3d28c63050a33fc3c84cb9997200546a84a7b8f9e0e24246854915ba0d5c1bb875b002a007c2c08d5114f61cf26a8c05b053a12f46a880c093f7199c72e41e59842152401481e513f6193a610c54915e619644fdc3c31265272640a835713f615342a7856d0b5617642f888231a8a27224fdc357102a27ec2a485d90bf617c44118d45184127ee09886b3102a15b42d885ab0f9e208c21481f91f0e1f847be8f850e0614742928505022e1cf425b89270f22097c4fd47038fe22d3c3814f878b621f3c0a886b30ffe205454d8c5914b21fc27c2c7e11f07136c6a64f8182fa00547be87cf0fc21acc7c0842913be14945a7810d022e1cf414e84b7018200ec2254f819452209a7bfc43d0ffd33163f0844b0892149401d83c9021a33127bec7cf1ef712643f04f799cca2f2c0204e65851e0a847bc86bb0f760a6c3bb8791042a1f84152873d1cca1e927bcc29b054a3dde3ff8f758eee1cf45c987e09bf316f46fc4f739a061ffa159c2b30fc13dc63f087f1129631642a086aa85ef0bdc3d24f6f88ca3da27b6c4650d762bec509cb4f14253dae23286bb07923da65a788669ecf126c41d4f65852635027b1c85d10293d862ad87e09ebf2edc39e4f5d9cbe1f82619c7e11866202a7adc2610e713d660a8854a9eaf167456e4f55829a21e27a9c74504fa1ca27a8c27912353d3e2bf86968c6b047431a46798f2a19e46df84489e8b169c4de4f438d821f7a78bc7df0fb62bdc3ea4c7d8b2e158a0e4c1c9102523fe254849b0e5918664928e0282bf18640af475399d21bc6094817a8197372c4168f4508763c5c63e8f37019623fc34a86c108921764378875298fb20b46e58f171e86372c63e48ff8f1623fc3b846f186ae053c2a844e389c61bc22abc14f053208c20afc15f0aad3ca60b589789e07163c2c887469643140c4168e030fb90b06160881f1e522012160cb2105821d5a780c8050b121f223e5cf031e021f2a7a6c7dd14be1f5269ac0051a693c0e2c18f029a6b0e3469a4f4b90f2053400f4f459e8a1f5a41ec2631079223667d888c9e93098c72f4f478b323aca7a2c85d0fb53d0e4f1880c9e8316447014f3f933a1f9279ec7d7133a1f5279dcf0b0f8a37362c488008f2b1e546e687de9e7314a45354b3d9b5a2cf277bc5a91ded3c4678887c50b1e203a79bc82f10553cd61a280af06813cce61f83449e63267448587329e5f16840bf4f2d9ab639a2795c60b1a910806146800f04013ca62c587549e4f07d41904d698b6a35a2792c6950ce23bae77587ae9e47166c71b4af9853e2be2790c1490a9d025608b826101293c7e1c783549e3b00441e84c7b8ce2160c7014335866a0cec63d4f1b8906234278cc5891c053c5e409885d10410fce1f983aa9e2b24cc3294f138b1e380a788c5770afa1f22787c207029606b2786c015016d051e0a3854a9e1715c42be87c29e13081c0d681cf0ca53c1e14c8d409e0b1c9434a4f038b1e1f0a780c585100d3bfe410858310113bf6102833f031a074a6e4cdc9104128de08e8a369df716242c587469df30e3c1e64ef782d215a277ac26b0e413bce29385589de3149c72e4ca7809a117a421c4bd18f2016414e8ca7097a0a7442180210d553bbe25c88d49ddb12f42964eeb8e661e143cc82f70fc93ba63d887ab0f4e1d1472e877a9cfb12e473e4ee78b62224a772c5dd130d))) (q (q (ReplayFast.packedGroup 6 0x33a21dec7dd0fda355c4dd4335905e3942065c073096a12ec25f8483053e003c0658f8f066a1fb479f87e6866b372c06e87dd135a209206ec80b133a2052065c07301ba0ed41de84b5097612fc241829f001e012c058833510821a240a0822f00120e2c015817b0356082c34986df104e1fc41a1830b019505ee0c5875302f51a2625f84bb0d1233a206ec0dd095716d478340dd80e624c4058804b121220b406e8029096a12ec25f8483053e003c2558689035605846748129045e068436f89989263242441680dd005201cc25a84bb097e120c01b829f001e3e3c56a84ab0d12058445a83270465242601b829f00aa047c56a482d853e0f1401b800f053e047405b802500e612d425d84bf090612ac3448ce902c208bc3a9c30b146d1a26105882f1211058614f800f0ea606aa06ec073096a12ec25f8483006e0a7c00780dd009600ac7c78d1503fe300c0b084ab8b7605fc3494161835633940b084310ca610141e841618d26209c3f880cb8d6e032a06ec073097e03740b0817f00560cd601b800f053e02dc0ff8f87045e33a20b0c073096a12ec25f848302c216d42dd869282c3003c14f816100e612d425d84bf090600dc0d08693180e38620d0c29f001e3c3c0d0801e81bb003c14f816100e612d425d84bf090602c47c78d1501ba1a4c2dd81a081bb12d428b84bb097e003c0bf81a1111a00241b280dd07fe0f420d0c00f08620f441b2800880e700dc14f800f017a1a2457c803b00b2012c08e81a100e60cd40b084ab105a2b1c498804102fe28ea563c335006e2be408e800f053e16a47cd802a926324c451dcb0307a63a4c1fe8f0f003d24c62da85bb0b7a28ea416c037001e0a7c05e804b00e62be408e833502c212ac0d0805900761a24004838f06a620b456385bd12612b1e01b8af9001e0a7c05e804b0d1201640d08073066a04740b084ab00120e3c1a9882d021a2c0c2118b4f0fe21f842428522905b01040bf80dd19fa2c0a255c4ab08fd0cd603980371b022b1c007829f006e02f402580590d120cd4020817f105a2bb45908205003e10ac1eb83731f112cf643987e096432b1c01b800f053e02f402c804102fe012c34481ab19d204a4004814b0716343c00f4ac78d12003c2d4839307aa10ac00f833d829608146744335805200dc57c811d053e003c59085bd158e1ab419a833d1bca3a82590c1a1006e003c14f80bd0096016401d893115da3c1c51d4aed853e003c105842f035633a41ea81290716002251dc82d0d2720bc3494931905a15b42da86938d1620b46e58c630fb901ce01b800f053e02f402c869300e62d32349c03715f20474007829f017a012c28b8161095600dc57c811d1c5105860a0816100550686007829f006e02f402580590d120dfc00482e115f20474349838b005607fc35981a11a3607b449a41a1806e003c14f80bd00960164344837f00122be408e838b005607fc1c6838f0342238c51d8ce714b9068601b8af9001e0a7c05e804b00b21a241bf8009023a0e2c0158c0303fe0e341c782e10d6a3cd436c882d0342053c41785030d62200c5908f37125e2cf43d041a1801e0a7c01b80bd0096016434481a08d27003c14f8037017a012c02c868906fe00241708693003e052c6e2469386ca0f4c1e785bb1b711a2614f8055014b047c5764037806e172405280738b7a1a4a01bc03700e6016422f8c47080632ca039c073014a16f4344817f0ada019c41689310fa228743e94931905a21cc4984c63925e3e3422649318ff628743f6492f887a10ec3f1437f828206861708dc4814b01cc01b829f001e0294013807b00f2047470c8ca90342001c67841a1814a00dc14f811d15da003c039807b00f20684082822f120a32a470c88d514b902960398037053e003c0528aed1efa3e3c08f88d506fe00ac1c8838b081e3b341eb800300ea06840bd814b0356007c105837114b90dfe01b8f7d00e60a7c00781ff19d206ac0a0816718c601dc25540a580e600dc14f800f00b2012c02a809d06fe341405283d307160e34015808f03fe3a7a1bfc0070282383c497802b1d9a0e4467740a59a0a0d9443f801f040a3e2a039c037053e003c2d48f9b00e600ac1c98f7d07aa012c20988e711ca023a039c5a9053e003c675803700e6041408e800915da0e3c02a83d507a60ff443f8cb1003d00de14f800f126216a46758037004e3e5c7cc887e806f003c14f89310b523e6c05180a5096a12ec25f802b072600dc43f837f1f2a08e21bfc87f0b523e6c01583931bf625a4047800512860dfc1a483d1085e1b7a01bc9310b52003c01b8d929f3705a40ff81aa9f3301cc50980089f2f028c49885a9053e003c67580a504723e1c0158073020a002419f838f1f2b062c2b34d9387260bbe21583d0806f028c4988dfb0b520a7c0078ceb014a12ec25f8365080a100c0048aaf00ea00dc4a1823305de16a424182bb059e364c0d58169062e0d1c36f88711691364e10581ff1b2600ac76584d69bf737ec1b98a249b27364c4048821104a160c3454d938a06364a7c9c56d0b763036345881f0fba209460688069263003c14f80a31f1e12d425d84bf126229727c7cc1b0b6a3862498c0a5053e003c10585bb1a3633a40948f8b10fe05040a784b50976028c25f8f8f00120d944988a5c9f230a7c4a14931801e16ec218893107a1) (ReplayFast.packedGroup 6 0x1eec15b8a8e85b30b6415c4311807211ec06785148103167c4948ad9185e223c0128081041a14ac1168425126636a2093c59f0012223c2b285670c4607740408889045a182c1888126845b031c5df41278b3e15241ca89291d222b64617888f12663a7436b8127045a0442093c081095e1a8423883790036049c08580d118110c4604083110626042408086b508f600e4241803b056220a457d8c150fc114ae040856102ea14dc61444e78c3a167c2a48e6d0c46188456e8c2f069e0da41b6802b0ace005400f817511f20a145cf852b09ce2574042853782122312295c0790a55046603c81190a57015405b44e7942e0da426140d380fe034c462803907de013c201801e89c72a1431d8adc845b2e744948149045a00242718eb300560e543118ec51e29138e04085cf08f512862dc88a688830b2c47d80271a65048e07380f702450b366338371120504f609e8e8f059a12bc355828f114e1b6435a8bb883f711f423c810703f510e60288008870b1b242a5423f8f761ddc3c8823f0f490876257821c827b04f42d985bd0b4e15b4358882310161f3c40a8429103a3514319436189b231621aece73003d0b2e25782ca859b12bc73e8b8d0d523bb42d985a705360a3c10ec05d043a0b2e1c2887a843b12bc0fd8027020e23ec6b941fb9a66021c22e800509ee0dea09ec5b90dae2e3202ec45f00ba00cc002887b087211f206dc06d0d1a124450e403d8e7a096c10a823b0cfe086c29a875b054e0aac09d89e1044208943f0803b007a036c09e88230b0e07ec36c88290bc227cc4ec41fb8306161c09d867f0c822d7440a882916c20b2c2f087cf13b214e41ae852a827b0f0c36e87cf129e237c00588ed1029011e11d821b101620a433b8047104e162412e8e68808f085440588290cee04f40238257058e088409d875b0b721aaa023c23b027a00fc25e880b074a1eec0238823192e30dc36e8815128e26445aa83890fe1011e414813d007e12f4405867f0b0a1784023845b06ae2764529875b179620520afcacb0ffd011e414880b0bc2161410a823b027a00fc25e867f043a011c40a83cb0a4e27c44408a5302be179c1ab842908be00ec11182cd03f618e2113c4bd194d087626c88291016178409e803f097a19fc12c875b17962054314821d0d8d04f6405867f054a0a8c148875b0f761e4409d89db13fa1e9416381358d6a20a2023c03f097a202c1d28c971796208c764875b0306207443a813b0cfe17844ec853906ae19a45c1403f90161f8401f8827093e19fc78c403f874a30cc3f0880b0cfe3dec01f8047027604d409e875b06c21f841e4843d08821ffc7bc84b70e7a011425084e709c5011e405867f0fc20e946198f7b007e011c441894f0ae61d6c40a83610cd60f2421e87ff0d763de43d284b70e7a27841138255058a26344144361889e112402284e51bda1cf2023c6670a52112440e84e510e900fe7bd83a51866202c4118ec90fc225bc40e867f06c214ec44185e30bca199c023803f089d0d8633f813d111a14dc3338047089e0d8401f488d8bc221d63588828909329643ff482d8c16051c00f481780de1fb60a8801e8ea7152434e86d48d2717ec6a445f98bf2209a344c447097a2c044a546418276060c3148b5d10510f0e36e88d6878312a47af8dce81e703cc3fe84db0fbd0e2e1e0801486ff169c35343658576306219ec5a71db90cde33e8938866b303c3d242ef9c4e3852102c6b3169d070e0d581a9040a055a0d0c8e710920c2c43a417b904e097434a40cb871e0da41e84073803e04cc47a4063801e0a7c7cd803704163494674802b023a01cc00c81cf038607340a68efd069202fc08284bb016e018c69780cb0ac20eec78440cb87a219045984073801e00dc105829f1a4a33a40b28073023a007c0ab80cb0f8e0e3c1b483d102f618d41a4810501d602da0bdc6470cc9032e14f8049155d01ce00d801d0862055c1b9860b1d860f4201bc29f001e00dc48480cb0b523e6c675817b003e01cc1058d2519d20bbc015811d016e012c0d0838f0f8d0bbe2188d930c421014329407380e612ec25f82ef1b9624240bd801f006e032c007829f0b523e6c19a804b155e00ac6fd8ad50d120e4c6c9888d0262101419b81ab067a0aec1678bbd06fe175c1b2437f867a0aec00780cb0b520a7c7cd833500962abc0158689026237ec03984bf05de12ec6e5862506cb375c40b8dc8867b0a7c6fb8334866f0cdc119433581960a7c00785a919d60024484817b003e003c06585a914250bbe484817b003e032c14f800f0b5233ac039833507163e440258009071e0d941e8417b819616a419e40cb80e612ec25f80cb0b6a120c2b685031c09032e0658335121201cc25a84bb097e05ec102801f1f22012c1bf800906ca210452e417b81960a7c4a1890919d2052c00f8141053e003c0d580cb05c201cc02580b10f8e3e1c0bd82ee87170b841e183bb19f608cc1aa833b8096002219ac2e1121201cc25d829f041616ec359853f0b8a31341ff84fc819701cc25f84bb09060a7c00780cb00763e3c7c9833b04160cd468d433b801e0a7c065803b1f1e01cc25f882f090612ec60642ef86ca00ac1c582ee866b08cc065803b0d12062c01b829f15aa242468a800f1f1e01cc25f8483064e0cec45a816103de2b5c19a4689806e0a7c56a8239066e)) (q (ReplayFast.packedGroup 6 0xc60888c970b3e263401c888f0062071431086230c3a049c00380ff00550bde1db87bb0f221fc439e8b1f10d503fe58584af1612115435d80ff1c91049e58384af1616120c0048b7902e21aec093858c838b2c2c2578b07038a15942b187c718da0e7c1188027046a1aec61e845509ad071625780070ac615941a78399038a145c58589eb08aa1aec1ee84d6838b2c2c257802502ea03fc22a89ea806300e40888c970b3e223c01841978f220bdc3f84031960e00c44f5803b0389020601c859f111e136404088f9050a14dc64b8b07095e177c58585e3004e065c35b80ff038a29945f541c589061eec3ad873d13561f3a07fc0ff07de23120cbc081050a00e429b85df1616178c2cf8c97131a223c2f38ced061e05c40048b0900b61af41fa861d0bde0d4c2eb8197177a071411845e791f2120c14288c1118a05c40338b090076180c26f873b0eb2179c3dc46038e621eb43a685e784ee269a2f2cb3b1051178e0408285007214dc2ef8b0b0b3e23e42578c9701123a2c127862102e23b4c00445df8102173e2cf8edc84572c240198d908103020414d898d1052167c04088a7045612f401c829b131a03cc35d8c91111e1adc4da4379927a1e3a115c0810536263401c859f111e08ac3bd87850f1e19dc26f87830d761de418d86b706f108ae040829b131a08ac41484df066b1aec3ff422b8102167c14d898d111e1eec41483ed0e7907ce00581171315020626c8537045620a426f87ff09b214dc2e7808102220a742cf888f045600e435b86bb024f3bac33b83348103136429b85cf09be044414e859f111e08ac01c895914de3164029805b06ae00246278963188a00c41bd8929003a0ff4767820d0ca618740f987f30e9a1f040938b2d0cee02020f9c6bb0a1e07ca2e7c59f111e14dc25c84bd09061eec3c8875b0e7a1f3c3448b1f1711163639d87590f721e3c3f787cd022e0984005898a866b08b419a42f785ee1cf229dc7830e621eb4130853a8b0b001c1a78956845700e42cf888f131a305c36b84b90ae60b9c11586cf170e3a741fe84608ae71b5c36a86030a7e180402d846103ae001c1bd453b8906298c3f187310f5a1d3458c8b888a6f3e14239452b8fc2136c3ff44e384321c5a1dac3b508e6305c259848300721acc3f087ff09c6139e33e880a89c710f4619844888e7167c01c888f192211cc07988290f76230c36087a50d7208b2239c59f111e00e435d86b7089f2ca441443b58fe20ed435a844f007220a43f0873d1dae30cc239444f876a1aec35a80f30b3e223c5a780911d5202446df89d0876b0f241da8ed7089e11c6359873d1b7e2d3c73f87f0889f167c447803907920ed476b8c910f2a113c393872917e21cea227c8290f761e441f6ccff0f490ed601c83b5053a26341ddc3ed10510ed601c859f0986305c1dd838307ea0ed21ddc3bb07db32446198a9487771f3439d878f15fe1fba189c313125e1f421dacc911d750de65a0878e845b2cac41441278fe61ff42ef87f68233305422787cd06be2022070c05f01da1b52069c35f0b1a3472040c58d163900e60698c7d0b3e00e47078285000e05245ce863b01c217ec43c829d0a9a223c037808081c32e3453a887681a7034c2cf80390292153456c8963000e223c35283b510ee2e346c4839f0c4236c2069c03902922e742fd859f1c1e0a741428879056a223c350863b01a6295c02d8a6e81a70ad4069805b08b9034e2a680819b7e0d5c41487910fc21fc41e4873d1ed6139433c40398b3e00e4002822d010223e41428edd01a62ddc6908c4b07360d3c1cc8173098600542a4802b0232182a069c127007218ec2734081807203841cd803901c20d3c2cf8383056e08b40698111053a0202070c59f18fa138c07040d3824e167c01c82b7045a130c002888f144a1524305863b00aa34840ba8025011e034a189c92f15650ade1b4838f144a0382116c1270072167c61782f906de007c2a48b1700b61a84114c46103a208ca093c0390b3e2f6c4de80e1069e15342a485fd102e00e42cf89bd17b603841c786a512b2333a040c7cf0f221fc41e48aff0e7900e62cf8ad9010200e45ed86a501c2049c25c83b516ea08a2093cd89073e049c0ba8eb08453167c0048ad900722f6c07086a704aa1a9448c8081185e223c2618cdf003e0ed41c983bb0f3a15341148127005608b40828ac90625049e762895081c3255463e40d3853a3b5c76a8f0c80731b5c040859f00122b64617888f0072009c01280d3018e08b46da810500fe05d42b285670c3a18ec1cf81b70a920b641da86bd0222095415b40d38072009401386d70102167c0048ad9185e182c00f854906e60fe41cf83f50ace05d46f480d30d7900e6040859f15b230bc44780e1024e00e4305801f0a920dcc7218a9f062300a410641278aca3ac46dd40e198fa18847a340398b3e0024027801b0dae020456c856101c20a1414e8175011a00a40f38039019a033c1f686bd0bd2175a070c561009e006c36b8ad90b3e30bc4478bd50466319c0708d3b0072049c6ec8941011a07b46b64127873e31b4014841509ae083435e85e9153d02062cf80091252049c0408eb300563af467283951d8a079c78a85fb0c1617a40278a8b06221a8423a823301c200e2188c59f009e3954748888f02220954188870105b20c4e35e82b79052) (ReplayFast.packedGroup 6 0x12c2d38e8f1319012e02582bb00a600dc019805f179202fc0c889250fb9064649289e8817f02fc3e58824817f176464886c280970a4c0ca804b017e359c00440c38fe618a43fc40bf817e00dc019839b131902fe14980bf0c4a064411840bf832a012c02980370066017c5e48381052617442b1856b0ada169c0b4816503320024061802b017e0fac2418f4d197220ac0cf41918ac606442b5419f903e201c2708a50832b0a4c119410f860e00aa02fc01b00320b7c02a810f0c2500ce01981950d62017a0cac2e10526082c36d853f116203a42e2405f8d92017a061c169032a28dc015405f852600cc170805f02d636746d08e1d1d0e0274676819f0691017e02985d500be1674281856d052600cc01b82e1128608c401d804b039e0504004860d1c8e1014359835501b238f441583bc80bf017c1708cba80bf0b8414986b503fd00ce170805305261b2402f89430462013c01985f70a7e370435a80c303ff138c40c834103fe062c4c5c5651d6218b240cc0fb152e3af2271c3490686062c62e856480bf0b8414982330d920b84029805f01ca1ac427188b10b3a2a92271c2e105261ac41198d4100be2a945cf88b081871acc2ea8e33029e15b42d480c309c51fee39e82690f21138e403878d10321fec3ee84e30f41030e061882a85a72c6c169495d890211ec1ca84c89243160c3fc42d385a61a523e5c7cb105517562d3895880a70a4c1ae840507f6101c490805305c208c40a080091e3e0d5422d80d90baa2aa44acc6d9116d175614982e1176a269a029c35d080a101c4908a250526014c0b28141025e06942ea8608834b168c10581a480a7014c1ae8405144a101c1fd829300123c7c4ac845b00b208bc2418013131625742d18bfc93170a4c2d38e21116d25764c5882680a70a4c119823100a605044ae8008934f169c263495d852608c40a0823300a62ed41ae8405144a101c1fd8f1f06aa116c06c895d0c12263635b8b4f10461f3c2f289dd0fe1262e34587cb8f963c024aec2930062131a1aec293168e21fc1ae42138426380a4acc293046632cc0e8840508c117b62f685eb0bd2377c40589570f221874413898b11be25744ac87ce931717b42f585e91bbe202c4ab87910c3a209c3dd826312bb209c34a88df1316373a2f6c5ed12ae1e442d1861d104e31d432887bb03ea098c35888290d7225743dd45ed8d6217b24acc26904ba00dc39e45ed90521b844ac85e910163a1441385ed11be1f3a2f6c5a30c3a255c3c88827122617b24acc5a304160fdc4ab87910c3a209c3298563081e10cc2f6c06306b21cf43f8826914210fde30e801d0bda194c1fb895893170d643e7496f8fe2232c3f049598d7225642eb495d8f222d2c3d24959977a11124abc16b0b461112363c5b9097a31cc00986c70355255636e8b55102a119436e873d12aa1f844a58b8d0e2e30dc46d85ab043a1d6c3bb805d1016395c1ab89ee92ab1b74223849d00821ffc21e84db17261ddc53a8cc30f9e288c40544e18fba13843fd491387262cc2440cef700551b363ea85830fb5083e0e0820e83471ac46a687f1104e0a7448986d70d961b344118c7904661f8444081a292a30a0c29849478cde39a24a0c5891cd101de494847908f601dc03d8ecf01b124f62528694927317ec4884931825205d2497cd53188d242663c8903080634fa47ac5890d2d23b6007892700fa275407e812491bf162438048d78bb2398a466c29505c20d0a461c29f119922be2da88ea914f0a5c454488d880a116a441c2850465220627f87cf10d710a46814817895e0e542d28a410fc72d3474947c78cee2c4a3cac11713f10e2e74884b70c66332c03e8199071611fa3bdc1c1034d1de62dc88ae8e63167c1fa471789720f0a380c4a51c051bc614d80308a5b0a9429686ab0b721b8a367c45f080629ba363c6f1035919e6749841307a913963f084e5105119ae03d80771d9e0022334c477020e3aca320cecb1d66041c23e40818062020414283b48c73363419f42f7895e0a746a8805905ee02f406086d917f118ce14e8a010a6203ec76a46298fa61ff40798a508c472ddc301cd310acd179e21f835900f621c22f1c7910fe21f84245873c8bbf279462f8ba48b9f00ec02c844d0fc116363e784a7104610a42b683b30eb50fb625383ec8a6f0a3c387452185260b5a269c6dd097a0a8c5aa8c0b192e1abc61b87f10f9e20542d5875b07123bcc405447394de117c1bb850087df20f451a43ed88522fca17bc4bd1aa2210c4818c79080614020c6cb77073610942cc8a570252063476f409980620a7414d82850b3e223c39e879101321244232821905623db210cc7910f4a086417b409987de0fb428286bf00620a6c12a859f111e11cc3dd875b0fe2045c520887b0f9e019c253809887db00c462f80810b3e223c1f683ef0f761fc408b851f0a42129c21189e70f9d0fb61f683ef80620a7439e43ed8b3e223c3dd849101022742018c0810072167c447898d006232441f684d310510fb6018898d010200e435c8c91045a2db21eec171038b33b412540318062325c2cf8111095e263444781c5169e20a426587bb0f220e7e39e8353866a0fb20e2c111192e167c2418081111e049c3dd40318b9e167c44787bb0102044464b84af00622d3c241812793a21cf207fc4830f221fc439e8f6f0ffd))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c47887e10ffe136c3ad8f810f750c5611f8959062925b611f895912da0c563598314931b053c5fb496d847e3a444ab80130d623a342754957847e23c431889e518be0a1414d89390d62392c47847e38fc611e249cc4b30b62279c1ca842508263a4a18ac8f10fc21a043ff84db062913ae47886311c3e13aa32ec0071be9163626d83ec87470e8c2d985990ada23c432e86b1102a1d6c3c88d4510c10e8e11f85b311e218c42c688dd07b616cc2d885990745038611780e08b1b16642d985b111e218c436c83a38e7a1d6c3dd89c90b1908fe3f888f10fc21a0449c859907460a14615823f1f06121211fc23b047e22721d1c8f10fc20e8c6ec87cf047f08fc6a6493991e218c43f0893912ae1ac45f08e6b0745255e02086b50db2205438187cf024a091249cc7e109d208ec02087e10ffe205438184db113a11c6238873c92432d3c717490d852e35aa478c82311e2139c3f0464585c214fc3228ea5046523c6478851291ff036c39d48f191e21f84340877683cb07940e3820c91e31f843398827118f24e42fd8cc30dae16ac3528c2f1842079410648a980aa0a0c119404f809e0022303c6071eb121ae4b28e9c90cf253435382a7174e188c76f83991c8518de0ac838a89f7219c3bf44958b2618da236c6d915d50bd63f68230838717a45bf41b58b4e3a3a09bc4fb081210dc0148413036a175a097c5a302d619e412a828f051a1cf4097825300ce209c2b38565070621c404287f1092e1fc44138061026e11b42218d4c826f209c4688828825f070c24a8679050e1eec147882704aa202c3bb867f02d6168c17a85670aca3ac475e8a9d0f4a085c15e885f044604c401d8e45026e04ba33cc16b0b463b6a24ac16b0b460afa0e1c16b0b46070c15fc28119da36820e1c5a302d6159c1cd87f1071e1f3c2b28871000e202c3bb81c30f760afc41384930cf10afe2d1816b0aca21c44058567071e001c0e18495061e1e943bb867f12ae3a64414822d057d12563dd87770b4605ac2b3839b0fe20e3c3e7856510e2094439e84951d6a19e6616882684a30a3412841c382d6168c105828703860c2c0d280131a9628da312cc730dba1eec08b8e9910520b1c2dc828f012235c400985cb0c4a20a41638a0310522cec0988885151d189679381ac8b9709d412d826d104e1e443dd86dd18e5050e0af882880a31e9429a85cb115221d42a5813100a21d6c3d2844702861cf433c890d0f75050e3d282c50cf6152c098805116ce1d6a028c7a5088e14dc3c888c70a92152c1bb836f026205340a1801f0012014422e84d909f220a4442862510d5231e3d285350b9622a62ec8a67184e20a2435c25b0e7920e625c8d2890571aac35485b70dc50e2e758856716f2390c75541a380821ffc40a838b0fe2296434787cf097e068a1c5c2910a62332c478838a89d31acc3ff8465088e1b6427487cf1056296440a482b8b32380444a44e98d661ffc26d8465088e1b642d8887d116e13a240cc0031366312c20e862c8fe716a414786e30d4d1dee4b687a48d5f15c473446a3897a0a7402c80bc8d3b0e747658d728cf31f84314c4bd0c5118963f084bd0c4a18a615186aa8c4b01bc5d887768c2713647b88b3a8bc70a8c45445d58c6e1eea242c73d062a1acc238c7bb0877045c24e83bf969e147a1d1c3c908e10c563bb8631062a1f3c09285a51dae12cc1ca80110cf2158a18ac777088e0e94214849907460a7474885a70b32005418a43a38f760dfe1f6873c862b202c619867d198908fe43587f0840b010438141258b7a04943f084b90d56081409287e11ae21e442de84b90d4a1b6409e8aab0fe20a9439e806d0d6a08fa108c0db0ffd04962238e650d66111c55b83c9040a1ddc3ff8b4f09b604943dd86d90d5a133a102c5bd05362adc3f8820506fe1ab463886af0e7a1e4424184b9079201047b44205840a3bbc3f0420585362adc102829b156e1fc4242843b088e1b643dd821100821ffc26d84ff024d04962238319062a010455b8dd50fe20efc30986ad0dae2eec25f800f0b7a37c45668005024a009c1d18e92877f1ffc26d84470ba90c562238b0504223e0c20b4211960a2adc35a85e300623b5c2de8d9d1b4205ac641810502960c5410881f1077e15a2309cb591cca2ada306cab7002517162e287fe8bef2e4c3ff45d58ffe10f420b45c597261cf2281c7bb07da208a271c4f10081017e2a485d9050a383c0a784e118de23e45ed8089095e1b2402080f300bd13861428c6f004a04146ee43db896e1a8c2578cd30b32010434e8083198e3784637800902a2151423a835507ce0f6c4608d7d068d0f9e5cf812087b70c0c6e3830907ce0f6c6c686bd170e3a9a245c6b71a4e175a1f5c3751ad104fe09f877b1cf10ef61b383cc87031cdc24b87ea83ff11f4334847883af067c24186851645073e2a5854902a2231a0cfc8ff107106662cd8190832b073c0aa41919d963aca05fc59d1a81012e49087f28067012c35b82930b4e1aac241803300a602fc2f98c91003a03cc6f285d903ae00ec7a18c9101e626c43ff40bf809600cc14982311576073c309405f9052144c360404b809600cc02985d905be2f2435b8c910b4e22dc1948da105760a4c355848301e6017c23284b310161f3c4a589c70ffd017e1898b4f0d861cec3ef87ef09161e3a025c033006e) (ReplayFast.packedGroup 6 0x4f422b46a99aa212f4340c05917e9180e30188548ccf0104421873d0f221eec13086b3105218c635d8e348c1b12e441546038aa6010430a85370ae61eec3598563045a20a418d8a8e8ae716e41508c370dba082c25c86c700522a2a29dc4af094114de19c844f0d66182429b85bd004214ec2b1c80b0cee20a229dc6b31c2e2e5c5e687f11a2e316229bc6b3067214ec150844f08ae1b8c44985368a771acc227833908ae1aac25c8537979a1fc222bc4af171a1aac21bc2a10dc50ce622786b30b4e13ec29b84b9002614ec37889bd053633ac30486e31f360ce40d68437057620744c9880a886f28fc0a580090466354c02d8457003e214c21b8eae86730ce44c5818b046114ee2d3844f0a6e12e427d80130a760a8470386b30ac606b4098881d101620a476489c48ac7113c29b853b1c0e07d43598e170972208c3e78ec9133d055e7568157003a38ea29dc6b30a2620a229bc6b317960a844148c610a271eec3bb850b845a216227dc4bd054a2f2a229c51311c9113e7128e070d661aec227435f80be20a4175c4e50d810af61a4834101f630fa159c7bb0eb626843e741eb8fc220740f5882284db0e6c2b1421d81d6073411782ea842f208c28588288337066c3948ef50e45066e0cd827104da1d120cdc76104ee1cfa070c0e1042e066c09e80410b663a3c7bb4217851e2adc29b813d01460384020846d0b663a3c232894b0ffe1cf43e784db0a05066e2d98e8f1d1a0a6c30640e188da16cc747813d014603845bb85130026072c30140e1872a04f42d9839b10ee053c747860281471b5c0cd82b30b3e14ec10e82bd1132028c35a84530d6212bc6ea80e110021e6c3b6880d0cfe085c5ad40e18d66087436b82bd1132114c2578b4f0566120c29d85b70c621f3a051c21d057a0a2c36b88990d660acc2dc819b1c3a15cc17089a305c632544448d2d0146038215ec21d06be1b5c15e846509f6252c46e44fb8d6a0acc2dc819b09f50af635a82bc8cbf2d3c62d42bd83360acc2dc82bd09f61b5c10e853b0d660acc2cf88dd09062d3c40a863193a61fc215ec2b30b6e1f3a10ec2bd0c6208741af82b30b6e16e40cd8cd70cbe1f543de87490efe3bc43e8465f8dae2daa10ec21d0c630acc2cf8814843b1e4410e84530ae60acc2cf83cb0d6a16dc2dc8a2d043a114c35a85730566167c0cd86b1100614ec2db85b90cce1a0477486310712197c39088690e4d15ce36b82b30b6e066c2b9468190061a0472e87f08d031d2c53587428ccf0acc2cf84530d6a16e4333824488a70d7c3f0421d8d6a0acc2cf881514e21a041af853b0a4e087402f8a790efd0876340852714e214ec15985b70b3e066c10e8dbd0d52114c3ae46a98566167c2db819b043a36f429d85b90d521d1c3a58aa10e411aa6159859f0b6e066c10e8dbd14e2057435487bf0ec620c439546a9856616dc2cf819b043a1a0429386a91cba1d9a354c2b30d0215b409d82590e7a0574506468186be0acc2db859f0b72066c3a787c310021f543c28733043a3b8c3f2467d849a092c592800302ed0d7e15985b70f9e1acc3ff835f088e017c26d8a768a771acc29d81e48ce71d3421e874885c7007400c84fd05c5038670e864501c22a4a29dc53b0ce61b5c3598899095e0df2339c6d7056616dc29d8673095e23745b7859f00ba1aa4165806704aa16e43e787bb0eb62e2c39e46738d660df229dc2b30b3e16e435a853b048907ee23c847d03f6041c699845e8c631eac3c0874b0fce21a43cb453b8d660acc2db859f0b72066c36b853b0c62199c3b38573852e236c170823308aa15ca333c6d716d60acc2db859f033612bc521821c8c63199c22187c10e9a1e0c72e87f48a771b5c5b586b3056616dc2cf819b043608741bec7f108861ffa1afc19b10150bc621e835f09322a0215ec2b30b72167c35a82448567066c36b86a5056612bc15e8c73150a0bc215ec6b30dae1a9415984af169e12f424186a70d1e0af414282970a761fc42218e80857b066c36b86a5056612bc35382bd05160bc635886b51a9a1ddc40587f1103a1e943c8867f08863ce215ec19b0d6a13ea159c6d70d4a120c0cd82b3096e12fc3f08d4d09b60bc2159c6d70d4e095435a82b3050a2a1414b8081076e1e943c8875b14fe2052159c6d70d6a0df445f8c7314e21ddc3d287bb057a0aca301cf751a99171601380250c5d13ee3bb880b0f4a1eec4ed875a86fb066c1be42b385661dda229c67f0cd90cce2e287e086271e9410b877680ff01fc00441e59efe1f820cdc5ab0dae1a9424186030b5617ec2a581c70a920d5c36b86b3118e1a9c0cd815303ca001c14582a306661b5426c845300be257c2598b4f062618c422484fb0fa118c602f84490e59180e2fd85ab0dae308435241e5984207942a54513896616941ca8857083e07fa101c025040513ae2d68cde8747093446780f907cd070632983390c9d01d619f83a30032070415c86bb152235ec03a80d6874735f412543158c06158a02fc05f0fc219cc413423f80221f8a02fc7e10cfa202c3f0868100be1dda0e5c29b029e3d5c0d681cb1319017e289823f12ae017c2cc85b3074600544f686d90c661ac4275402f80aa00ba02fc957047e23c43188e91002625644b6828500be053c74382e71319017e18a804112da0a1411f895912ae3a44632808300be)) (q (ReplayFast.packedGroup 6 0x14a42ed85a50f9e169c3ad80210d6615b406987e1075a2d3c3f8837d091a26343bb808f1d010eb63ad8cf7095e1f3c214875b002a089c39e81fb0016129c1d64525853a1aa204bcd451029008640e88231a8a20542cc880b1052008459d8a48804300842b6881d101614dc3ad86b30ac620a470b8e2d0a5214e4459813113461dda010c5251046351440a85a50f9e14dc3ad86b30c1200843c88d0b08c2116c01d84830d1212f439e800b04ca025a292c80b09b220743598a4910510d961978e6886b7166431141898b321522061c1890ff212bc3e9885900be25c406187f6831312dc39e8823090612bc25984b710b20d6c08a835718662e44282875b0b26002c25787e1085212dc2418b93182a0ec43bb803b07060a146698883046a04c424081891b6e1eec1aa83db05be39da1adc7bd0e562e4c60a876300760d94441411580be1b9c3f040c3896e12cc39e84830e9a1fe43e0859308520ecc42c84b709661cf424187f90f8210a4292811507da1eb435f84af01861d341ab835b10a21da435c897704e2263c444c8850f49214642c84af00be0f6c42848598d7e12bc272444f95b21adc2274451863220a433885351c0626742288c930b0620543c8812f104520b64fa89750836371c29841e385c2078c1184519846a054428c82328ea719bc33886750f721ebc11787608e8b0dd42d884b913b51a860f38d110ca51a7e1d68b76887f05640c3854a845f08bc174ca9b05ce10fa117c22f0266016c1748c52845f1a8402c87290d3e116c2a78549029e08bc3a287530daa1edc4cb87a70b5a1b9234fc6a100b21ca402d837706ea2e1c00f87a70daa054430382310ada095434f8a2f0f6d1a8622e846109060ddc1ba8b870f4e08cc36a823704aa1a840a787b7123e1d1221fca9b02a208dc54d815109f204cc22c854e8323225c5208395020e06420ccc43f096a01ec0cc8478901b166417c88dd105a013209fc165027d1dbe502877686f734cc6d9837b08bd19f62d388e68cef381c405875b0f223b442cf88030ada2cac33b867d101a14e44f886c3026226943b7467d8f223b442b6867d11661dda33ec7911da2167c42c87171c0e1b7414582031ca6120c25788150f9e1fc41c488030d7e0354181830b141e284411a8b5302b222244f380891c1503563f8881505162304462867d02ee04a40338afd174203541be436186ae0d82532c5b709721aaa42cc79108d712f41488e530d5611ac2dc80150d521ddc3dd8b2b10b11a0614c8680817b0cec3c480bc877b0e341de4a6385062ed252ec4af0d5623e4148805c9487290c02e49d7809a02f2100c4b5001e08044eb811d124e2d340154a5781fa00aa431c25b10c528fe7858dcc8c5f1944579862e94770a140184a3787360e740428ecf1b6d06960a081a4946b0a346564a2d88fa11e403d819094470ffc219466b87360e74335432590fe0c945a84a1d86e2117a50bcdc712a128460aa8c951112022425780410d79283e36e82dd04120f9c4cc4a0d8412007a504c267037d280e5e187e08bff17fc6a449fd88060dea3cbc59d02fd124e249879693f30a4458249f3826225f23f1c4b3072a1f8c00882a1179527be2ec8aca8feb2d8c25e87f493d33b5c04749e7850a092c44481051a452786082808893bb04a40a94083896e020a1b1c3631ab9276e1eb83d3081e100447549d9897a2dea2f1c4bf0bc5274e25988d5002216941ca87e293a3162c70149c9807632124e3c26f108d27162ce81a1834232224ddc58b0ab523b614684b511d926d62c1855a93672f240e749a180ae04cc2a4837706de268400f49b186d23c7a4d6c05315b926ae0a48e0a934f05441b98b329343051c02647818f023462063c0c71909264e14389b68107036404141798d7e05e24c6c67f14d1262e7b687a492fb19ec110496d8922148a15bc007056d1f2e34787ca87830f0441343b58de20ed246fc05f1529035e02f8bce80671bc4019409589220252066c67111bd020637880808013033400440c7818e0022068c0d1001101260248008809b01340044005800a035a001c00301ad021e00180868113000c044408b8006022a4abc391096a11fa34dc00f0d3524663ff87e118221eea3f7c7fd0a0e1fba028c6b900a120e62d98838919f1adc2ec81428ef7233c2f885d90d721dea478c6b90741237602b84bd0171233e079806f179103ce02f85f10d6e17640798b6c83c70d240f1834282f305e418d89bf0f511dee3bd8828886f2f2c21b8894917f22fc463cba71d7e1b8a45fce3319c5224e5748734819f033c00448699c1e013c119486780be3402028c0510eed1a8e2c8875a8c6711645888d5285ef0da477c41e383c6363206fc0531ead020e03e8291002a020c3198df0811f016414e80151aa2023c1138adb06ee2ed406f8234844f0bdc4f6408f8d460a7425e8a0901f2089c481808e90af0164726485580fa0b2a429c4bd0d55210e0ae82590aea283a166c2cd176920c625f882a8feb005c1ba86d30266015c23147e785d208ca3d5c59916ae0f6644a8e6b0b322df425e891910ce0f641c54781873607fa311c0070736188a06cc291096e249c4268781162a03623c0c4b7109a0e7449381091ce11d9e4be830b0ace06441248d9a8ebb09dc5c240d981b211dc553473f82123af2229c5a508a51b5e35b853688af) (ReplayFast.packedGroup 6 0x2e3435287f1169e120c25e8e8081071acc36c889f0c522e3407f86a4807b207401e80970106035a048c79102de2072041c44703ca017c053881501060494070880b03462074010809081c3020c09280a7088e14ac0f280e10fe213a45f08cd908e10386092844709662f8447c8cd9082d020e40e80a7102a14bc22381e500be208c01087cf0c2e1c0c2bc80e10eb6068c04188610f21068e36c88b711421f62053c4470a56208c01080a70f9e06d40d1873d07da1eec36c88b71eed06d622381ea83471f3c0da8cd70eb6063624a87ba81b30d5c0c440a78042208c40e84470a560634405812501b23ddc25f8cd9160a068c2128939072a029c75b841f08fd068e2238468831b33843e781250eb633dc06cc21b12b23b5c24240d79d72208a04bc81d104629345cb403d888e00f404b86b30082169451c4097903a00f440585291046176c223805f0042079406b882901b21d6c04b80d30f221f3c2d2881502df393c35a87a481b32074411803d1016176c2d385bd0e0a205204bc80b0a52208c2ed875b01a61f3c2d2881517fe1ddc14280910db2178c0f140918eb6208c2ed8aad0f7500f6223805f0b3216cc2d88815143601040f2852b124200f43bb87d901061b645aa8322810714ac3e788230f76020c1bf403d8b3216c402089210a5607943e78a1b102a017c40e88230d6a1e947278791007a1eec0d1837e807b16cc1ed88a6804303643f8816f012e008430a818d0d7e00f4048879103961b8c5b186ad137a2f1c3f041cb812e05bc0c686bf007a399c1508b0706bd02463f9816b191215a41c98dc6807b06347338823012e05bc0c684dd0eb600f440e86bf06be2c1c0e5828b050a02443d7403d831a137435f816f012e00843c887bb06be2c1c25c81cb0c520a5c405803d0eed137626e818d06321afc0b780d9012e008473386e316c61a9402f84bf15960cd410c44dd8632063435f816f012e008426e86e316c61a945ed86bb097e25ca26ec18d06321afc0b780d9012e00841be8b3b0dc62d8c3528bdb097e105a0c6cb97031a05bc04b8823004220a445089f90e7a13743f0852b139a121226ec09702de04943ad89f91046004440e8b07050a07ce3bb87451b3d063606c837d031a07cc0b780d9012e208c40e8b4f024a202c3ad85290bb6161c4c687771dae121e39e84911d0107ce0b780d9012e208c0e587e10a56049427481f3043611a655586b5090d07ce2428dd90eed063630a809701b205bc3c787ef0d1a06345bb838303963b0423441cb89721a120c6c81b01b21fbc3fe809702de063458384b90396124439d84dd053a38c20e5c78f0396086c71884ff19e506363fe878f0fbe06340e5c7751dae23fa0c6c78f04362f9c71884ff0e7505be0b780d9104600843dd87cf0fe210a4246818d03961d6c0f983850e7a045c005858d17b61b8c3598b4f0a45163641187cf0eb6164c06c87f1091a10a440e80970c2a1ddc0c1869f10150e16148885283e7208c3e781cb0eb600540c680d90fe212340b787bb103a025c01086150f222aac0f9873d097a149435287770dc6060c359880b06fa2d3c44841f384be03643f8848d03e5072e0c687cf01b2208c214816f0f76025c01084fb00261cf408b83ad0d6614dc1c281cb0eed0eb63f88b4f12d906363e7816f01b2025c41183ad0d66063451c43ad8f9e07ae3f887ff0a5630120c6c7bb09ca1b8c1f687ab0e7905be06c8823031a017c40e87e10fe207ac274816e83d707ac0c6c097004218a40c682a10e7a30ac4148e67070a1ddc0298add0a6e158c0a143859052399c06c87f1012e185433d81430a6e3ca44bc87130f21063601080970c52036430a856502b2063412a828b052e0e121d1c54d025225321c2c73d0fe21e445558c9f0eed063601080970c2a18a40c68b770706208c5ea84830f9e1cf45ca875a831b1cf43e7875b1292025c41180210c2a002c21484a707450366411802101b206341c28255052e0a841d68b8d0db2207440588290ac61ddc3ad8b0d0dda2bea1d6c09701b20e1415180210fc606340f54385812e008430a88e5004222ec06c8c2b1472063606c8021031a0a8c48b418d8c2a008404b80d916ee0e0c2128823031a22ec15087cf0e7a2e643ad418d8c2a008404b80d9031a39820b7c16f105106362b286d9185625645c6818c81b3025c41180210c2a036445d83ad084a245c1c286b30ffe1eec3f087cf0b1a1cf21d6c0d900421aac259802101b222ec0f540d981b20e1640e8021104620a43718b8d00be05be272897081b3036440e80971046008430a88e5070a0a1414d873d0f9e05bc4a9880b075a07aa1c2c6150042025c06c88e5103a208c3bb873d02de202c2ed85290f9e3b240c1875b08ae293c3f0416f81c210945bb875b0f9e0e0c5cc40d9903a025c010861504da208c06c82a5053a12dc31186b30d4a1ddc3ad818310162ddc2b2839d031a05bc0128931070905be28a802b10f605bc1764623896e0a7404b877710b61b8c44a4097812e208a29cc8630f490e8e56983b08123060c3b040218a72207441180970b32202c29485db0b4a1f3c2d3875b002a008435987ff0ada034c3f083a30e7a02444a5889b056502462838090874712f444d852519ed0246411875b012223f43dd86d9051633dc0f1c3a303c60c2c1f34539903a208c04b85991016))) (q (q (ReplayFast.packedGroup 6 0x1394414802d0f9e1cf414580f106ae30cc28d8823004204443bb805d19a6030c5c886ab17aa1ae42828543198e1384637847907ce36dc6478397026e00ac6e3887f1182078419f411190521ae407aca470f4903c602884e50fc21f3c39e84a709a21ddc02884e50fc2017c3e7873d094e0174038c1e50891017602086b701020082016c0510fc21f3c39e84650eb61eec02e80a310521394038823b01e2202c4a78c33005903c63ad8277022e1f843e7800b094e16ac3ae809b00ce01143bb8a3b050a1974637407180a21d6c02e80a309ca20a439e87bb04ee1f8402f87cf0f222f1c04088150082079471a86b9103a14bc0388795074e1562038c4a70891017639e87bb0f9e208c01086b1008713941f6402d84ee045c00584a700861d7404d80f5075e0ecc28f802d00e2102c21387070e121bcc37a813903b607da028c75b0f9e1cf400584a7095e014402e847d00ce03c43ae87ba81e335cc28284af08fa021422387cf094e22641458e530db222ec4118021105210a407886270b9a26242f2851c81e31f3c41184290a0a129c23285c30c26147202ec75b0f9e1cf400584a7070601741ab80f1102a16041d740f180a201741ab8383095e1d6c39e839d01e2028c5228a3b0b3e1eec3bb8a3708f620a439f825302e6262407fc5e5140903c609087ce80bb12bc62c8b1700ba03c441180210d6e1ffc35888290a021f1c2038189101503c6257845f007601443ad87cf0e7a002c253811114761eec0cd88f680bb12bc22f803b00a21d6c3e7873d0016129c52e805d0b8604443dd8117135101763e7875b102a160452e83830016129c2d580f080a312bc39e87cf00ba03fc1c18051028e2c5c0b785ab1d2905be3ad88150b02002c25380f0828f014407f8147088229ba028c05d0a6a12bc44a8bd502de00843588051052e1b8a0b7cbd500722914153414780ba0ddc1b780ff07061d6c39e879104ca12bc62b81470146341c41486a50d561b74153806f0c6211ca0a3c3570f9e1cf4090c00b094e208c2c983ae81ff017425787cf0e7a129c3ad8d7308fa041c699845f06ae03fc4118593178903fe257847d1ae6041c699845f06ee29bc6d9875b0e7a1e4413280a31a0e20a435286ab0dba0a9c71a806f18ce18cc239405d895e017407f8d7308fa041c69986ce81ff01743ad894f10161cf43c88265095e1f3c00584a701fe316422f84f709da00ec41487ff0f8e208c08888f70f7504462578a45148503fe1c187cf0e7a129c5f1405d80ba12bc6b9847d020e0dea02ec75b129e1cf43e7800b094e0e0c02e80f196d2208a02ec3830eb6253c25780f100ba0a9c522899080bb12bc08888bb035e0172078c0a3105202644c840e18a7a210c1d4899080a3202c2cc805081b71e443f889fb17361fc2059c75b1046202c5e08828814f281426c8ade8123017c25f868f00821aec76b8437117d020e77380b310fa1b8a01ec29b0e1d008601e87e10106024405380b301b603843e788230eb6164c010881d1dca20a2070c5b308ae0a6c3f886a7179a26b437140db807a020c40e8823105217743bb867b184e035e5658afa81673b9c54486e3054200443a240a7903a208c01e8083105217743f080211016158c3e38a490ffe136429b875b0b0e029c3e784b908b60d5c58e40a78b0e3b92048c81d104600f404188290bba0084048875b014e1f3c2c98986814f00f404187e1014e3b9c2d886290dc5029e048803d0fc2207404188291016292426c896b0a263afc4e14091807a020c41487e110460a940488a89101614dc04bc7c70ffd024640e84fb106d020e3f086b30106205404880970eb6049409e87cf0fe20df45a78d2a812f207440a86b30042025c3f8837d169e029c69587ce814f207401085e3074a208c2bd852f0f7636bc40588611139025e40a852f1046335c3dd8097014e02cc6d7880a816716c41ba88bb0166304a053c8230a4a07ca04bc8150af605f425e801510c21e4442a897514022c5c5e94091903a020c40a86b30fc2208c010873d014e1d6c04880d701b61f3c04b818c81b71f84041881510461acc40e873d014e1d6c04880d7129600440f9881510461d6c2bd881d0042036c72540d790461acc39e80a700221d6c3ff8b270a0e110c3e784b901ae1ddc01088230af6207424380db91f216c464d880a81af208c3ad881d0e8a298440540a7824a04f43e787f106fa197a048c1f50e7a020c40a86b30ffe1f8440e882302fa07e400887bb01ae1ddc04b8b2708861f3c25c87451136202c33f8090812f20544a5889b03d21e42041c6b30ffe1f8440e80830b4e166440580a7012d035e36c829705c20d041a480fb065a0482053c7e10db22dac39e875b1046060c3bb8297114e078c4a580db0f21025e41180830b4a1f3c2d3875b0ada00842ea40838d66207441180210106025c1be8457171a22ec3ad80d701c2317c05340978f76208c04b812508ae13ec3e787f1169e28ca04bc8230eb6025c06bc18d0f9e12e434288f919ee202a053c823102e035a04bc75b0f76208c04b80a701c21ad474883b701e21cf2070c8bb095e1d6c3bb82a70306114c405801506b61a7407082ed01421174369814715350386257887b0a2a03f44d080b8814f1d6c3f88b4f014e1ddc0c1880b01c22c1c3fa82a681c31d6c06bc18d0f9d029e4f48486812f) (ReplayFast.packedGroup 6 0x2ea061c02d008a023e04486bb043102263f88b4f06fa121a022c02d0f76002c1428045018618344158b59008214ac25f8b4f024d0116142802d008a002a035c02d00160f2c6ea8285008b12cc061882a805b002c01684b3114e20a46ba88231016011404b4047812e20a2016c80b001600b4605882300421ac441485630bc220545298acb06ae1ffc52d8040805b002c405875b102a1cf4016879104ca057402384b90e2e229c411802110521adc04b40478fe201b42488815079201045d08b4f08cd00b63f8873d09223754005802d118a019c6d580458016010438b80438d6e0082016c2970616010c691802c80870a5c1278c6f194604a425c89a30652236a016c0891bb5002e02287770eb61f3c0168047008601ac4a7873d0136205406d829701e2361411d87f10712002c2468b2707620ebc411842306ae028c36e808f1da220a410180d50cee371c18585ef0c3e0c945078883003e11541ef840881e304843e7409b852e00c4010882310161ac407f882880d70a5c39e87cf00d600e42cc8bd50042026c261406b8fe2205406d851b164e208a021c0450eee011c39e87cf005a1fc43dd80c300d6010c40a8a590ffe010403786b7004216ac30581ce808700e42cc88230042010c04dc06f136501ae0618829008a1ddc3ad880b129e01ac04c88230bc20aca035c02d008a1ddc06183bb0eb6253c023873d0f7609dc08b87cf00161fc424688150712296406d87ff050a026c1d7803b06ae27aa022c7cf008e1cf401687f1091a01ac02f87e10792011422680d98a561acc272406b8eb60364010881d014620a4035880b129e22ca035c0d90042028c2d5806b0bb203f428d80f081fb2384414406b81b200842d580a3105219ec3ad80470e7a09c410d87cf001600b43f8848d01e2146c3dd8117058e23bc38e81d501fa20546ea858100020e1c03540fd84e2045c47782c70e3a075410d800b091a062409b8357030206c4442806a81e31d6c023873d04e2086c01687f10f9e1e445558ee300da085440a86370481036610d80fd01e220a42f880d881e303f410d80f10bb2036209bc599087e0e2a06cc0470e7a1f3c01687f1091a1d6c09b88230b2610a459380d9076504de3ad87cf008e1cf4005802d0fe2123409b85ab028503c633d86bf01e1050e0e1879d0e360d5c1bb83af0b02205430e848b07e9036606c881481fb1f3c01687f10eb6011c39e880b129e1ac407e81370436002c24683b10846050c2ec81730f9e00b43f88137008e1cf42468b450f22051c2cf861d1da20fd43298d0d0d42083400e848a828f1f3c01687f1102a375452c8e5b15f5050e3ad894f008e1cf440586b101fa050c4f8881482871d6c09d80470e7a09c43e7800b0b3e24dc222413787060e24398881481fb20a433f8271104617845868a8f0285035e07e8822811f291472980db102901ae163875d063a01ac0368184808f1f3c06b8791026e12f40478777028e028c0c18535008d060e06b8791026e023c3bb875b04b2051c0518829042a202c2d589d90f760b1c60f882913e6152a0a3c02101ae04dc047802d15561ac4478413980421ac43e781210fc2139437183d9042d04de01687cf02de028c090859f010204dc41440d7805a035c09c814702df1f843f887cf10460084214816f09ca277c0b9c6b7169d05be3598f7282bf1acc40587ff0a560bc20a3c0a30a360eea09cc0d70fc200b43e78139040a205209cc0d702720084148875b10ea1f3c41184290b261eec35f86e31916202c2f08a54827300b43e780a3105204842cf8a3b026f1ddc01687cf007e237c1ab83a3071504863f888150082212206bc291005a00541c280d70a4a048405185ab192e20a42358dd511e104865b780d700bb017437140d796de0e1425e86dd1136208c010882901ae1664088c80b01ff158c07ec5e101e31adc0a140d796de1b741c2802d1baa170c5b786dd004212f444d882905221ae41a580a180b21462016c015005a12dc07887e1014227d4500892701fa106c73840a1814202be06188288143005401680f10fc2089c3bb875b0f22096425b867b014202bc3dd82a309a62f54411880b0bc22c3406b40e18d76057a057c0a1002a00b407887e1044e1ddc3ad80e106961984057880b129e04ec50283610a7902be18c86bf096e2f5c2cc889506b61b8c34e81ff0cd603d426c8a6f015e2032070c6bf002a00b407887e1044e1ddc35d80fe8143005401680f10fc2089c3bb875b0f221f3c40a83cb0b020284405813b0a4e0382050c6bf002a00b407887e1044e0e843bb846502221eec50284d90c26316453780a1059504463f084d30d720082078c02d088e030c41484e501e204443dd8a050eee27b474885ab0dc504563bb8131058e08544be411181e200b4151844716aa1b743e788230852030c27288290932111c25b8bd500821ffc60a803b06c503c63ad894f088e030c272805f1866384c223805f0f9e126461984490d6e0792016c02d0187028c02ec6b100410146178880a805b01443f0873d1052030c3c8802d0a721aec199402d818600b43bb805d052e1b745b8895480bb01443bb805d0ffe00b414b80c309ca1f843e7873d094e008408a821706ae334c078835b031217cc5e4887f009e370a078c0210eb6208c2c9879104ca002c40a877b02ba061c2a740c380a2)) (q (ReplayFast.packedGroup 6 0x8430584e31916381c31d87bb0cfa095c3c840f381e200c43bb80d50d1e1e5c2ec8e83105219d468b40f180621ddc06a84d9143e053427988290d760bca06ac00b0eb609cc413403184aa00c407e8151029e13cc00580c701aa03c407981d11c1103f607e82388063095407f8827001616cc353803d08aa01040188f571d06008401986e281ff03b434780ff02a213cc00f84070806031c06a854881ff095411880fd83a2287a079c0f118ce074443f8d3d143d03c612a823281b7150427984ef0fc2017c741860700161d6c3bb882704e6286206ac59702fd021e5208897020e021a063c0711046023c41385830a6a3a143458847019a156c24184a91b9e1f3c3f0873d0b921ddc646827312ea01f44fa875b0722003c4ea8c0314ad023e7428071104e208c40580c70bb2036c0478017115e20543ad885d109612a46e782730e7a17243bb408f901620a44118e8500e2209c3f084e5011e035206dc8231d0a02cc41340d58ab62f0c4f1856d0b2220543ad8a2503420972063c0c710523a1436040c7901603547428827104613642f284e501e61f3c06d80c70d6e03f407840c788b6120c06340fd87f6202c06a84e509b203cc3e785e508b6120c742882710463d8c40580db0a9a1aec22d84bb08c2209c2a98f1f01fa05f44d585f881fb1cf422d8483121635fa079c80b09ca035426c845b09063a144138f13104503c62a48e370c1d03567428827104603c406a84e481e320a47428071104e208c047c357011e03561ba80b381221f3a047c7e111be126c514844b0ab62f0c4f187cf0076164440a875b1bf6128c12e407190461eec04780b30f9e01c406a80f1101603cc1ba835e81e720a4742882711a2217413782791afd03c6411808f01661f3c06a87bb08a2209a06ac827090612a424d8dcf0e7a1f8406a880b01e60dc40788c47108e09541668d3e81e7240c078ce89108d03561ba8685120620543bb8e8915e101c605987cf011e20a441388230bb2178440580710952126c6e7873d0fc20dd447589030ada3a244a340719052178440585d90f9e3a1441380d50fc201c470140db8b3605fa038c56d0b221d6c56e807081ab20a42f0880b0bb23a1441380c7802e3d8a059c08f1d0a209c41180918b1e1c02047c6e5104e208c04780910f9e03343dd880b0d6202cc0638d4514521f84174846100b606340998a3d0eb5031e252821b127e35fa061c2e9199902ce51487e105d20ddc5c380a78daa315402d81328123023c10d87bb0dca209c41186b30122202c053805f0fc2126c0598b87018613f407689e3102a031c62888731eae1a8a063cf511afd030e5c3880b014e1f8402f821b0daa380c2bb85911afe1d6c2a38d6f10662112059c80b0c0a0dcc33289e31029029e1ba82e908c2016c09988c90da9024604780910d621f8429a88270e3e0d5c04c84a91b9e240c39e4099904e31ec4114091904e26d4411408f904e208c3bb8e8901061f8433a86951cd2211c24184a50ada202c69487ce8107397c41340719d12397a037c5e50d8a20a2035cd6d0f460932022c1cd130900e61b983d6805b3464063400b80720084358802d001616c401c802100d6152c098875b105201bc3bb80450e7a09c4047404580420114414809110fa2462037c00b005a00e401085b100d615241b9854b02a21adc0378cd91dae2f7c599824480df002c0168039004201143f0873d093a16c4035854909ca0d5c02f807080d7002c0168039004203cc022c5b1010617c44754039801600b42d880450eee00e425c8375151201bc62f860b07ae29cc21887ec8073002c01680450eee01ac3dd8039014616c427280410132336414288f90e7a27942418117077d026601680450eee00e402081e50146139402f800b0b620f2c04c84bf053a3a445ac8b4f01a90266005802d008a1ddc01c804103ca028c27287e100be16c439e8089093a29d422483570bbe191c2a4406b8b62223a022c0a3001601143dd83c3181635d424184b90e7a1fc43f084e5139501160518829005a002c03580a3014e20a2016c75b101600b43bb813b01321eec1358045014620a4047850b105101160168777008a205401086b101650266005809909720f0c0108875001600b43bb809909720f0c41180450aaa205204cc80b005a1ddc022800b015e01043ff87c710461f84020852b140a1eec0f28c0b1abd01ae2728a04808b00b4022806b014620a4289806b008a028c414802d0eee1d6c3dd826b101604ec047c6b9111101ae01086b1008a00b442d8776808b002c2d2804517560e5425986dd0db2231c11f404580161694405802d0eee19fc0228c0b0bc618a4411808f10510116016877700161cf402280a30e2e20a43f083c91a11011639e80210d62208c3ad802d0eee09c44058829161a1e9435d8096805b202c005802d0b4a01ac022890d052e223c4148563160e208c047c5e105d501ae76b89d3014602644144045801600b42d28045147601745ed4045805a002c76b808e805b00b402282450016202c40a802d00d601143c8875b02ba1eec12f80c301b600442ba86b50d72158c259880b0a4e008470985b706ae213c1e940db89661eec14e80f11055030e01687bb0eb601143c8825f102a0574035800b0186036c078c6b5047a1e9206dc29d106103563f087f11746147c033810d0b9e) (ReplayFast.packedGroup 6 0x116a01ecd8702a500ce2f48a4b0c3a1adc2eb83f91a4e0fd2018cae90e79008e00580c680430a4c483400b8016008c0198823007a008427d85a717961a9439e845705421eec3718117024a1f3c21486b30759008601e80330042208c0058815007e1fc4018880b0b661dec41c85490f9e0d5c2bc8a2a806300cc01086b10066208c41480970066208c41485e10a6a158c40a856f0a4e00f40118031063d00fe40a803d0066008c0058457027a16cc2b1880b0a4e00fc01882c8807f00cc411800b007a115c2d9880b027a011a01ec02300161f847bc87ff0a5600f455c880b007e049417887ce807f00cc4118023001600f455c880b1ef2011a01ec73d007a1f84011800b1ef217da01ec7e1093a017c011800b0eee318446a803d008230cc0f2852b089100ce011800b014630dc01987e10086273c25087768067002c0118c37014614b400580230942002c0118c370f761cf408b8777007e00cc54740438146002c0118c370a5900fe05185e50016008c61b87bb10521dbc00585b9004614ec47c80888067002c31289830f21008e0058033088e12f44a5873d0046169c01f80430eee0144051862510521e4409b821106721c4c2224051806612f439e803f0f76045c25c87cf095e208c01084290d6e0eb2021c03f0016008c378805d1e8900fe00580230b4e00cc01f8777135a026a01fc03f03ea008c00582a10b4e30ac414803301fa208c25c87cf0cf6010c4058ec90bc2267a021c03f004600cc07e802100160a842d38c2b097212bc46781890a960dbc0c58b78807f008c019800b0542169c25c84bd00261cf4223894b095e259c0d681ab0f222aac0ac806d007e2b443bb403f8046002c0a7809a804700cc25c84bd0026002c01182a1007e1b7410587790ae607bc363403f8046008435888291046002c150803f0eee04442d98d40807f00cc010881509721f3c41185790852111c4a583890906002c01f880b0b661dec5678548807f008435888290cf6035a011c815006612e43e784bd0e7a111c4a5800b007e1ddc011862500421adc424403f8066205425c87cf088e252c52c87ff008600cc223894b09721f3c40a8a590ffe002c2dc803f01ea1adc01984b90f9e202c00584470c06252a01fc0330972111c4a587cf102a296433387fe8067002c3f08033096612fc092873d09ca00fc3dd89cf0eee0144020843a80a302043718f44807f00cc01f880b01fa002c09284e51052017c5058822807f002c0198125105203cc6fc8776806700fc01984b7028500ce01f87cf0fc2002c019846d02bd00ce009800b007e0a843f0882909ca01442d980f3157a381c3bb80211bde06e40198adc80a320a4005880b00a22944411405185421b7410585b90ef22a140d6812902ad00fe02887cf001600fc07980ae80a31f3c028809300de1cf2049c00b096e0cf409040518eee1f3c02884b70fe2024c3ff852b180a208c040812081270104040813880a31ddc3e7800b0e7a004c227800b0eee0a6c3f087ff0a56140c2dc808103720142037c7e100be002c19e8815008214ac28180a301260aec037409380161ddc14d89151bc6202a011c8150e7a1e442418447095e12e4344894b0f9e008c09387bb022e260c4c5402387121e4439e825b0436002c0be813101261eec08b80950dd606f4284821f0c560c8417d82fd00461bf438886f303fa109c2bc83f307d9024e1c4873d04b6085400580ff0042024c35888290cf6088c16286b90f49049e3c88147088e12e44a587cf024e19ec057414780820cca093c465102a1cf412d800b0542085424183a50712130c11282210576024c36e820b0ae6049c1a040938076208c214857907560ec41ab8093075a00c4230413781e612f439e8791088e252c24187bb19fe262a079c1370d7e13940798bb1028703f40b740f38d7e13942d98e8f01e60cca09bc6bf097212cc25f84e5099d049e0f886c6822b16bc63a410d9d961cfa07fcc370b720a8410584bd09723a8a078c5a318e9020e6658c230a6100c6018800b0dae020c26c80f100820ed43bb80a301e503c607884b90016020c53282a5186e1eec05188290e7a1e44265835281e3020c0058d53014620a43c884cb1c0e1eec07882a5073d03c60058e070f76081c05188290b72214c39e801304c23c3c08a81ac8107002c018828f010616e409780411aa60e146b8873d002618947878776810700c436b800a8063136404186b301e200c435d800b10520bcc07ac28f1a8100c607a86b3104e03c401880c7021a280c41440f58d663a14413882900621d6c07a80fe802f15fc2ca801681ff23447348bc3094a15fc3f080178f9e005c40a40f58d663a1441484d9140d03c6359803101e216642cb859d104e3a1441180db92361d6a041c79101ea20540788083105213bc27984f501b6017c020814d104e02ac3ad40f182fe03c40054083810603d440a804310461afc01888271d0a212a041c0f50062049c413808301fe1dda093c00b021a0102041c0f50062049c3f080410105049e07a88150f22354c2ff810d0f9e002c3ad88270b02248a086cd5309e23d5207ac0f50d66043456c800a821b209c0188829018e165c07fcc2f1aa6280a07ece07001503d63bb84d90d6603ce41486bb01e903c62d9817e81b7036c0998550806300c43bb80d504aa03c435b80f3104e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a6c230805b0872011407280c7038a206415786c91d8a0c241a240c78b3634a425c88eb01d204cc1ba8f231536118402d80c70a9a04c43bb86b514e2209c0de886c81d3166c69484bb0022032c25c83751e46153447581b5029208644d985d10dbe016c23081d101d2038c1198c850aca091c45c8d7d068a0ab2065c3750b3623ac0658f1f081a100210cc59b06ea15340a48f2311d6350c65b84611cee3c7c70541b58b3634a425d83751e46153447589dd129a08646a18cb7036908662cd88eb0ba2159210bc7a10ebe2ba4393421183b21a520bdcaa30b36347c0f88567071e2a241ba88eb1a521744241862d0bf6084470d817a8423383c7058228838b166c0e283751e46166c2a688eb02d605c44ee8d2909760044114805b1c16284c00f420f849233b2106c61d0ca5082610583f706b908161058341116231d407d887084071e1c42e814301e61e2a0ffc8250f1e240439d41fd86ee030a0fcca871ea507de14f8af483eb0cfc3248342829b053438541f384562eca0e5c529066d00360e5800c83d72294512837310fd07a620d824f0212238a0f2c52710c105de094817683c717f470441e1803e21fc076823283bf0e5c55a41db865638aa052c0570149075627c853e839b16ec21883d6814b0a7c05241ab851a1e24127402f801e0a64017868083530e4c21783d482cf003c14681ab0056059c0d4801f06e20f5c1ff845a80f301e434d41ab801e0a340e6801f19b60d9c0d481630f12275a0d4c1a9038e06aa0e6c37108560f5a0e5c6ef0dfd070e07687e6837b19d43bb41218d260482019c597006506e65de85d70aba30720daccc908c106c61ac8a41112e16843108668824317ec09041af8b5a1a0a0d6cdb718dd035e2da84f90266035a0d1c2990d0d0686705845c833700a40128ee08333016471c418d8a7e1b5454d82090579062602c8cbe830f3a7471d8311086506160ee887114f505661bb8158830716bc6c541818fda37fa0bfc1d108c105f6230821d0a9d05e649488711a1a00aa0b9c4bb08c5057e20285471bfd03be0a7828101de31a20acc5fd0aa100860a0802082af1ccc24b87e48287267416941279ab62afa092c72511a1031e3a087571aca1e3205ac1490e2902be0bc86c0815b3bec5c0874e8133093c4f0824a812f0264405404b98d63412021c1250b9202d4021809710fe00dc05a81250b9202b4063804b09d602b409284b5006e02d42e480c7012e21fc0258373015e049c2c8809f8afe203a025c2bb00be027c734805f0096228c6ac409f8bce057a04bc2950462027c00e81250b92017c05a8037052a1a3c0a1815501120dcc09e838d06aa13ac1fd8096828704942e480c7016a00dc0a481290286057c25a839508fa1fa403d85148287052409285c900be12d405a803708f20e54796409f8286049425a847d02ae04940638159096a01ec28a8b4d013e34da0abc14302ae04920a1c125018e056405685c900be12d405a8037052a1a3c1ca838d072205cc0a1811f003e11ec04e82ed028a08e20a1c295028505ce14a851508ee047408480bb06860cfc02a8a0d0dbd05be650815482b315b409285c900be02d473440c78d1e056479780c682b30a540ac887f024a172405a8037018e179c0b78c2f02bd05be6bc801e82bf017c79641438286057a0acc159018d057e19d815d85da02ea0acc1250bce04942e4805f016a00dc2758f2c82af12d423c40c7815a1a3c06341439c1e3cb2056c6b305c2049425a85c9052a050c36d82e304662ccc30084310daa100c05688cd17b231040a3c10919f102b625a811d015a02741e7847b072214520a1c14705c2049425a8037052a1a3c4a18231015a02740ab80290722255c4988b4d0822107c1e785450285055e0a38295128602741708231023a00dc09285c900be12d405a851508fe0e541c681570675051e01b81250b920b8402f84b5016a0a5435a82330462051c0ac802519f23634084833e82b312d428a8d3508f20cec1ca815782923cb20a3c029152e18e204bc0971cd1050e2b585c0824b02d4092896e827b0cec119413983be083a09bcd830fd5049602c84bb1932287443f40ff80be03fc3a5891b0fd503fe02f88cb1cd21d242c887da816b049464c80b504ce1dfc24d805f01fd049605a826705760b8416e878f0cde049449788a30f05049605a826705c21e3c33782bb06f21b1207fc55b13a215b42c8878501fe1e2a05ac037024a1d2424d8137052a08cc01d8037016a04943a481390d6e1acc3ac822d18fd04e63a4805f0e9a19cc4d740b5806e04dc0928295046208cc0a4815106762ccc27587550e92017c439885d0ada1d444b280cb016a0bda09bc125024f00dc170875905761d2402f8bee824b00dc14a84bb00b232644a182bb10fe1d641b8866f17f6118a090c6db05f2165c4568e3b0daa082454d4117952204464388d8e81ff13ac6178b3281fb16a41ca84b5145903d6146892c81e70a4c45285af029e0b7c43c40ef8bfa2b8a06bc70b029a2a6a057c59b072a23941e6841303fd028e0b582be813739bc3df849f0fa1025e2b68549105d02562dd8c74812715341a7887681130e540cc4081895a03ba037c2e908c20ddc5c3823680db082c14f8d1a80bb01f46a3888b12ea106c6e3405185020f12023c2e11bf9010e02f8e6880830dbc061403f86ce) (ReplayFast.packedGroup 6 0x290400883cf07fe104421a423b84e61d6a0e2c16704760dd42da884100120d0c0e2828511a60afa11dc009068607142da83751082059c3bb82850cea08ea15fc2bf0d3108ee11d827510ba1cda0e2c5b503890d0e2da8682849b35b44ad824c81a30d0c068835286f70a0c54c41798b2e05e21bcc4eb185e33d21accaf312650ad6481836f0962240c63c840306b20ad40718149009109c61198237029e09c21b1c2831c1e020a0fec5970b0a15220bac3151d66021417b4045823e0112061c36f0a9101be2ce8ae6808300240c4805903fa010406182e900de2f9409481490a8a05d45bc4039886200e21b0c483033e1bdc145424f808e05440a781491c3a09fc17086cb05d2070c0f0819b18d6100c68285490256093c2cb8d7c840b0cac192802a81db1b6c17080471c3a353410286d501da0d2c00e8155192a332c513435f8db603c21adc4ad08b90ace78187550b2a1f22137c24109361294159425f907a096c12f826e83d301f442681e9124d07b666581ed12a108162d1820480eb0c0c03a4119887a04621acc4cb0a010d4e26586bc869f132c28a434b899613f2001c4cb000500162658004868b132c1f843439cea1ffa067c0cf0ffd0cf61f287fe867313c43ff433389de1ffa197c3e10ffd0cae28787fe86530fa43ff43258a1a1ffa003c00707360c520f2c57503c90c8e3218644840b0a4c10240af80be02ba03ac28900e90466273811886431afc3d942b18562133208bc5a1022d0c7e2588908863b12c403b42d385a608e218ccf1704850c466e9824a844308845ac43098b5e3d2a077c5ad01dd0c1e33788a281070a0c0414017802e059a100c5bb040108ee449823a81ab172c06a42ef8b6a0bba031c5a900c50c16711824a8603324c0b340e79b8e039a0d4c5a103510bf62d4899285f712b41de42f784fe2eca17ac62112250bce1498d1485e33274125415782ae08e2175c4f708dd0b8e1d28a3e85bb1b3412142d99dfe092a12ec25d02cd0b3674481668597356412542c99672059a163cb1b04710b1659f826e858320ec12142bf906a090215ec87106010ade26b87fe85671d946a48762855f02343b142039a920dd425d8b170c15076e49287ca80930bb402441439e0a050c34a820304d21cd2005c00b03b50ab600582c08557002c73d4071801601c2154c00b12b9025e0058096854f002c37c42a5801617b20ebc00b03ad067e005819e8547002c1e042a1801638ca14ec00b1cb10a6e0058e3e852f002c15442918016386a147c00b1b9d0a36005848e8517002c591428580162c3a13bc00b098109c600582ac84df002c3ab426b80161eda132c00b0dc9098600584c484b7002c3c642598016207a12bc00b0dbd094e00586e08497002c41242498016131a123c00b0991090e00587dc8483002c3b9423f80161ce211ec00b0b8d08ee00588108473002c403422d80161702114c00b105d089e6018309116a0002112c6b70ffd068670581a113fa117a111c0cd0ef90886005819f11da249210fc5711869074e0e98bb6843b07646f5421b819a1e9a10cc00b0e4a1e347ad87b6842f017c30c420f87fa2d2421941ff8016067c4684049809232120f5c27b0e79079e0058e1b03060cba0e9c903080606646608b2f18ce34f20e8c00b0f6e1d4c02f41c5897634a20dec1671cd2324c2b8814d102906d617080a785d2029a0cdc2bd0da905fe0bf819b0e5d05fe246817e8337129c3df417f89221caa058c0b107cd05d60cd817482f7101c44641678016209a0a6c6710d2a03340ec84a90f9e03f439e4133840e074a095c24f194631ba094c283170e22a417a411b89762f72087c3910055024633a809082170b3c11b823305260552075c27f049503a62da814c807f00fc0d040e7851201aa072c305021d032e10582930681032614981ea818f09fc6e3833f07ce03e45d940a59b42083c6ce408f806e00be25d802f188d01e625d80a502ce047403c408d894a24aa045c1d911a1011614f8049016d0026046808f0b3623ac0228009179217c41ba8a251a5212ec25c84830bb2022a046c59b11d600242f483751e3e174c046408b87d610e40458cd4811f0024022859b11d6174479440098b3634a425c8375008a3c8c47580091a8633541f580c7087201cc29a808e818f166c1ba8045001215341c780cb031e198a046c0450b360dd42a6838f0196063c2b4408b9c36136436081fe8013166c47580450c16022c1ba85fb05f20fac79180e5132a031c004808d071e10e466a84f10d790236022859b06ea15344758c7d0cc618f457740098d76023478f84390012321408282b8818f21c46b1408d882a0fc2045c0eb03a23352022c59b1a5212ec25c868306ea153447580450bf6182c0638dad011a0524095812901160aac6aa80e90d7605ec767851101920ae4073810a81d3396410b408d818e01142cd86831a5212e425d8375129a23ac305805b08c2074411982ad01c616fc2f485fb1e46039415b8c850d7a023418382d8818f166c47580450bd2182c2fd83751e460714063894d00b616fc23086bd01c6039416c8243061e21c469040e583ce06da063c59b11d601143058d29097612e41ba854d029205c44b182af1a4235540158dc7023618ec31f8c4302fe0d12022c59b1a5212ec00884b906ea3c8c2a688eb019603a430285f10266)) (q (ReplayFast.packedGroup 6 0x82c36d85a3012e06c44ca8929005603c418e81090c6903c62d1802513260974005828b02ce202c47a87ce812f02442d1802504161b6c04b80fd072a236445680b310e2195c77b842f005502ce4a28b5f0551025e04885a3004a082c06d825d012e249405988d30ec902ce04b8091004a082c2d180db04ba397a04bc0250122082c2d180db0166002c36d824104860a9c12d8215012e07bc15f835f069a21c4336843d0201036e1438a350026259a059c0250db618742f580f0812f090c11f8b931a990246018816680bb126c44340319046024402f8d7700623d043ad4055852a047c02a80c08063017401281a70061024602e803110460ba411782a30e7a06ac6d1875a80bb00c4411880b00ba0094023813113822d7202ec8231016160c7b0880b10460174117803080bb1cf43fd89b8806300c44118777047619d406d403190460094018805d138a205404887cf038a278c3f04091904602443bb405d8eee097433a88231eba036c3bb80310cea208c0e280b28063208c40585831ec200c4561880b0eee00946e8875b03a2017404b403180621dda117c37d004908b61598b3c8437017c492869483db0acc73441779b8e0932087c1ed02ee332a035cdc700d501ee03e886500f6300c08742078e5a09d43b241fb8516380a0eac4a90e6d06ee2d48190836b0a240f4853283672ebc3ad41ab804a069e1708cbc834710f4570419587ba06520ccc1b50049063e0df875a825f02b434b4083850202fa038c61d1a4100960b38071004a04bc0c7819f124a2d64110808901063a2424d805f0e9223cc3eb418f825e01c4012805f167a1a542b68e891b16097a097c0250f7604bc3f041738afe1d220abc1f90d2904be7a4879080e3059c03880250f761f84405849b06023d244ce8791025e20520a5c19f16ca24920a0c5710e6504fe35787d6826b254414181e8826715c4443412d84c61e42094c2630efa16243c240838252020c30283731e4102de40a80a79096208a012c1670f761ad4053802500e1021e3e7808d1029009633a80870bf600947448e690f4a15b442f81310a95029e0128776810f009400582cd037a202a020c28b0d2900fe7828d9902ae160c1c04025804a2e1c27b803f02e6059c5db828d0282202c14d8f190f9d00fe0128b8709ee05040b380b7007e00945c384f70282059c05b8d950f9e1624405403f85d600fa012c6b10082059c35f802500b2298c25d8199195e029c0968a9b028a117c1b3808705da225c09a8244810f0764043412d804a311c020402580820094053812d06662a6c09984ad08be0d9c11b813f028a36dc445847b190a0e44081834e826704b419984d90346059a096c02500820d6c0c7408790160b2452f403f850a05f2014c571101500960208167016e016c0c782eb003e029c01f8459004a34e4008812d095a069c1168bd0804b00fc1998041014e016c0c782eb003e059c05b807103aa06c435a86cb010e06c40a585bb040e04cc3178651166a12b470581bb071a00a40128d33069e11fa0d3c4ad072a09cc2d48326807f0104053805b031e0bac00f8167016e00fc69c8071025b06c4043cd5b0d323cb433882c6807f016c020818f17d20bac00f84ad007e0514043829700e214fc2dd8207026604b40d981a7078e0ee432982c308f1063e02080a7031d068e3dd873d032e3372053c0a70d2609920c7c28502ce02dc0bec29b0d29048e0cb851c808301041748a9b02ce02dc091805914c6068c056821b1cd20fbc33887c28247010454d82e902ce02dc14581231a72063a091c04105d22a6c091813f846e05141174123816e059c02082e9051605f40918a9b08aa06ac00981fb0736382c0a282970b4604fa117c23702960aaa091c0b702ce010417486b50245065e28387f082470a2c79241138b121f3a020c6b102ce02dc0208a6305161f3c0898a6305161a642b680ad1e160a0405181230f89044e708811282fb3b2434c4041845e05f40b380b7051a010435a81970332063e0568698808308bc0c7804103121e443e7881d102a1fc4668875a845f059c5db818f0447202c0e8c0cd0f9d06ae34a86990ce23c2c400418f8516059c05b80a704ca17ec138805b1862073a0bec167016e074411787af12821e9a0b9c05902e505065c382db0c0a0ddc0be41238ada26dc17140b782ce02dc0f587ba816f08c427b822304aa215c02c8a6304d60504230836b0f12321409180b7031e06aa135c16704bf1eec13c875a82e70dc40b9423182ce088c12a8b8714c608cc118805b003e052c0fc42238446059a0d1c2e70345088e10c825f011e0dfc10d821904be023c1bf826304461e1210dc26b04361eba12fc25f107e09aa1bfc219045e062412f409783b2025a04cc17101310df61708c9880070b3c15c800306690d0e2cd839506290c9e3208478862f359c70542e5973e182a080c11d0416196471d88c307fe042408082b6809b16bc026420d8416168c0fbc3f507ee2dcc106415d8db60c9c54b83170daa288c5ec407b823a01ea026c0c3150601340ae406380c6025203bc995040a01da0f7c20b0a7e1b6c0f7407b80f612d457c41ef85ca07da0b0c4a515ed01ce172807280c701b42dd820b03de0584310806285df047443842bf8db6082c62686010a7e22b40fb4045801e0da402282ee84e712b45f48903072a) (ReplayFast.packedGroup 6 0x1de056894680c7002c05980630ac601dc1088e69012e1a5203bc00b0036158c2d1809103621a542418077051502ce00d80b3100a00f405681b10121032e1128b2a8167002c2b18031012205f401e858b015a179c2548720813b02b473440638016018c04e88050b46006c2b18091032224f43e1409d829a018a04bcec901fa075204ac5d903ee2caa048c00b0ac60842031c00b0ac6018c565800b0621018e00585631cd2002c2b182cb055a02b45958c01042100f600583648037002c01e82390496006c12c85e10486158c4df403d8016006c01e87650faa1f7c3ed89c70f5237440b087490632211c3de819f16b201ec12e403d803600f4114855a807b002c00d803d0eca0b74031825d040e08ec51a8b590d15018e01e87d50036211c3ed403d8016006c01e88091be61dac50287af1cbe097411d8c3b05621e9201ec01b00c60244744803d03b502465e1800b00360b64182406380161dd42af8770807b097417e823a80630ab4734401b82ce00f400d87d5019a1ef200dc00b007a158c0188e8904ba018c3b587c30476006c046880080c700c4744825d007a018c11d801b1e762494439401b8036004c0b582bd06160942031c0cd0ec500c6005803d124a00c201ec80b007a3a2412e87770476018c032c19f04022d62031c00b007a3a2412e877704760bf42b1899b1029011e7988734807b002c2b180470faa05f401e813e80bb179c0cf4047893605f201ec19f0bce2d62018c5630d2900962c487bc8037082c2d189688033078c0f0400b8542002a006c1fd12be2882005c00b001a009400c81990db6024200cc167001a009400582e10032018c64c880b0f221d6c39e84a9141100360b380630eb6009401886db00160b8400685fb0daa006400b8d4d00be018c3c887e104ce3d3c40a870d0b2e07f4510814912be0c541a18383032e01a43f8400d804a0064005801700c61d6c0068267037e202a00bc19f00862492006c78513761dfa005c1670062002c00686930eee19d400b84a50f9d005e03180190062002c2fd800d04ba1d6c00b8696801b00c400585fb00c600340cf8b59124a09bc044803c801b017c35a80631a26017c018800b0bf63534031803d14420d5c4bf87e080170064031800b00361ad402381d9094a344c254880b00621ad4538825d00c61e443ad82c916ba1e943e7813b0a5206c440a81e514fa056c421861b05fe0032023c01910160974031818e8037006412e806305921ddc02e87e08033059c0488019004a09fc032804705c21b6c00d81d9012a17ec0a886d503c2219c0f140958122009400c8d4d04fe019400d81a303b21ac4170806300de0254056880b103a1f840e587ce812b009413f80630b42045c17a83dd03e501be0ec8d5b1679006e0488019004a09fc032804705c21b6c031801b0bf61b54127810f152205e2032c02505c21b6c64c8b470319006e012809100321ac436d827f008e3874170806300ca200c08780110256021411583e7144e05144cc801b038605bc36a85d90646192c405875b0fc2034c3e7816d07a10196012827f008e018c0768323032900660b387770122019400c81d9004a018c33a823b00de04843ad8f4f102901be031823b012200640ec80251a9a068c037875b0fc2221c26d89770b2a1cf408b87ce80df018c01e40198eee0244012806500c619d411d801902421d6c40a806f1e9d01ce25881b48033018c00c803d847619d43ad88151aee3d3a00cc0250db6018c0bc870d061602145538153007a2a4400c8b370551019635a800b00c6344c032816700c6009411d880b0eb606fc037c483095206d439e40658d6a059c0ec800b00c600043cc875f0e8608ec0df40638542025c012809100de17ec2d78c4d15061b6c358820b15e604546a6807301e2236403188ad068a1b5404a80d70696019443889b101c625146424097804a024403785fb0b5e313436d820b15e60a1c6e3834112ca22b2037c09100de025c078809d0fe1018e01286db03de018a04ec06f02ce076404b825d001602446a68443004a1b6c40581971d021a5c0f780630225025e03787f100de0244012820b050e059c40580b3102a15c46a6829b051e1b6c22186b1100602741708999012e032c19687e11b8e14fc06a8af30b761f3a04ec091013a110c189866c81e3009436d82e1052622c4065832d0d6a03ec29f815d004a082c36d85bb11b2018c456819a81ab009417083368167369401240b19e76380a04ec025050e0b541818934812f009410586db05c232641ae8601033501be150802501221b6c105809d012e17ec2d786b1189a01cc084806f012901ce01286db0bf60d62037c091013a025c2d785fb004a313436d820b15e60454090887100de24cc03980b2813b009436d82e10526032c45886b5065a03ec29f823307ce02c401b813502b9025e048809701e202740b3877710161cf440a84a901aa04ca04ec02504161b6c0f784b1053e042404e81e9004a12c404e81471a9a1ad436d8a97069e057423c834911f61b444ff409d804a1b6c1a08347115a1b444ff8be507fa027432a8331127503c601280910db603c40f78109012e04040b3410980f6018a080cf3b042d03c604b819f02ce1ddc405873d01e2205204ac025041616ec36d88d9115a025431786d50b8a07c479940f184ea260204bc0250122))) (q (q (ReplayFast.packedGroup 6 0x430e85a312521114518826d02622a2c7058193031608d2016c0310cde00b4027cec91cd100b6018866f00ce00b4044809b054a04ba01fc0010b460822016c067006200fc03b80010bde18742d18995125228c4136802b009e00b2044c00100ce00c401f805300ed00fe0338031041a01da018c06701b200c4004803f00ce00c404480c8807f03fc0008067006212ac064403181b200c401f866f11a239a409b82dd108e12243f2403f8062019c337839511a239a4241819f0ada28b2018c00101b219bc06a803f011e00c201fc09101460364337803e81ab019c3378395095a353c19340a381b219bc0338031000216a405140c983ae2342048c0010122036403380eb01ea043c00080d50192166c0a3815f0302259407f839516ca3c7207ac00101d6024407a85f50be62ccc0ff40f5800203ac07a810f808607fa07ac0d900ce19bc17e803081d7000404880d90cde019c00480530061024607581ff01b219bc03380090062019c00481bb012103ae03380eb0002166c33289a70a9503ae00080d9006e03aa062c325018903ae156894681d330bc00040e7965632d206cc06701b2022c2f381fe81cb000408b80e504c2168413f83dd01ce00440d481f281cf028c000407f80fe0bda072c0010b4209fc1ee839509460004494817481b3019c0d8808a818f000408b85a104fe0f7400480a31bfa0bd40aa81c7018d030e73486950ada1a0c0ec40598002016408d40bd8002383c3378acb060e176415d80c302790286050803881770a2c46840b79b160002055cc490001029e000809f0085019e078866f00ce02da040c09b11a1019e0338a0280a301440004067800219bc0538067102a1e943dd80810f2233fc055873d03121d6a040c0010f7619bc0c18080814f03c43378815014e000403380f30eb6390440a40b38002073c2a7814f04790286000827f168e3caa03cc00104fe383c02a860b030215241b680bc807316b404f8261002200e4000809f002216b413f887f030221a41b483d719b601e42a4409f800209fc2d68378811b027c3aa403d807a1f142ca8750810f000413f80f30b5a0d8c7078011035a0da41c6808d09d615241e8833d10fe01e632580c680db0004079827f168e0604305801d06ee3c840d680c302c20f8c0ef81b91b8e03aa034c001052a12c405040678166202a030c29b0e31012665584d4808f0ca4210402980522052022c001021e215a00dc7b10f5e3294394400f8566251a000c02300020b340b38001001e09746d2823b0366018412a813f0ebe039c6b08d7b0c4205c43c48399022e31f43b180cd0ed5003e0b38777000209d439e804903b204ec007881512561f3a007c13b000209740248e89003608ec03681630b5e003c02381d905421f8406c87f100f20cd40cb8ba300d2048c0338383084601141e84079817603c2023c203010d006e000823b04ea01240ec8e8904ba04ec00d80e500f2011a072c1d9016101e62dd8078809301240b340d1809a12b423c8961040901263bb80010092039205dc6fb0f4901361c683911b8e1a42024c0011d120974150813b184a01243b68d1304020aba024c001054209747448c2500fa02ec068825504760804024813b01d2013407d40e98276137c074814d0f3503a626f8a4702d9012607a820b0b5e01f410284810a62371c20e8397081e194c30580cf0091034600d80d101d21dac3b68ca50e4503a600d80d10002039613a873c81a30004744825d04aa20b205dce8904ba04ec601822704761d7a05cc0b917861f5a05ccbc302e6251a046c38d15c90176249879280af0c3c61c404182d23a6a01ec57f0afa1d1a000c2a102ce000402b80f10eee21bc3dd4001827600f40008afa807b04ec020805d008204ec108803d05f20c2419c8597132a081418e83610119015e02080570276017634a8b5900ba249202bc13b0176000401e80410d2a002400a82f90b2e120c0ec828b0f4a24a4168832701ca19ac19a847b069e040c08e82b901721c6c02b8878817700f4020813b01761a545ac89250112067a05dc03d0082165c09d82f900120c2434a848303b20a2c193829f023e015c33580ba8083059c0208f5c811b04ec34a40418082059a040ca8d0eb5010609d8211008204ec01e81af1cd21a5425282c50afe1f12020c13b042200f40208131010204ec04340818b5e0dd42568bed0102182c074870b003e07340ce864c808304ec108804101f600f409d816f009b02340764041827608440be813b007a03441bb8041053e12c41848057023e2f9402684d90bb232d2068c03d027605f42d78041096203420bec13b007a08440b7c5af0d0505b6046879281a32c5c74a403d807a059a005c00b01a105ae00582b482c3002c1a9415d80160bc20adc00b03cd049e00581268047002c011415380160c7a08cc00b0231053600581c8828f002c65b414580162afa09fc00b053902a600580a88277002c148413580162ea2099c00b04ad04c600582528243002c3c7411580161ee2089c00b0e75042600587de81fb002c41040fb8016204a078c00b105103b600587cc81c7002c30840d78016202206ac00b0c11034e0058758807b00f440540b3902a002c059403d8016158c357803d102902ce2b8836480c7002c48e8758807b002c031801b0ac600f42b68ec70322084204bc8ab0f4d) (ReplayFast.packedGroup 6 0x1419d403380720002018c001000e00c43da8033015a085a019c001000e00c43da8043184a045c0374031800200dc01a8001000e1ed401b87e100be085c03b8f3b00622eb446b820c8063000400380370f6a085c03b805f01961b02016c001000e1ed449240278fae15c43ea401f807a2cf200ac221167900462bb8d96801f0ddc0bd80b2800f001c011400b8252023a003c00b001e01840008031001e002c5a18043002a009c0088255000e0764016827700aa29b42b680ad01d2383c305801f144225941b6833b027a030417781c0805b07640058255005a165c05e804e805b19bc01640318016003c02487fa80270d7400040078002003c00580131686010c00880310b2e03a40348033166617f40b0800680630004005800f00262d0c02180ad0062005c59e40318002002c12a81531685009e06982670241004e005800f009201ac008807104aa009c14d820b0b46019400980951a4a01040188247008a014c0158781007d014e1ce84791902081201fc24705160aa423e82050736077408c8103139100c60398001007e014c10580710b460d74033806d0056158468c836b02c200c2039c001007e014c10580710b460d74036856109020584102406d8002019c13686531c1606841ff820f08c1019e310842d0ca501960078049002206c4000800b008a30041ca806b00e2019417a8067020a03e448282bb0641019603282a880d70484134811280cb30041ca8b2b00ca019c731832a80cf21c4440406598022cac7318324809300040088071007300dc111403581ae03340764027800205940d2400f8022002c00782550cf2097a00cc5a30149003e00880271b4a002c12a800f009200e40198161000201ac2cb80e90032182c2fe82e505be07844348c7703ea00d4185810d1db20ada024c00f00be00440138da50092039405682128093003c02f8011004e36940ec8048801f0004008800b04aa2d1c00782f90301003e00880271b4a07640328145001e02b2032c29b1b4a012608b802d815a380a013c01100160954016804902ee009c0bc814b05922cf2024c5a30946082c06d402d836200b46d2807900e615b40a24011802201240058061825a1eea02ec11504f2034a024c00b0022097c02480f08037006c13d81410e6901260ad80110016095402e82211c0602ac024857100c10176000815b0022002c0c1806503b20174000802f01610196005804d00bb07ac00d404d83a60002008c01101e1011e3ad827d0e7901163bf82690e5900460088045009a000400581d91686010c01e8a6c808b00440ec866f009a011c0508044809b000400881d901e60372023c1d9009900c6197835480230004337800b002200c40238b4300860112023c001006200440798047000219bc0a14047800203cc01880110cde010c058403180020044337800b04aa00c4023804d00da017466981ad02c217a402285ad15890176337809f008901363378d5b1c05011e01880110cde011c09380870089011e0008031002219bc50b80c5008b00f4701403180020044337800b01e602c40008961009a03cc10585bb0062137c3378bad008a011a026c00112b60bda023c42f0c3e194a022c66f13dd00c6000807b009a16ec07989610cde0954068820509020214015842f00622cac0228419175a1b0c26c82bb056e00d41194045800200c41058653084204d41fd833d05e6289c68240318c3e011a008c001001600440188b430086243a018c001002e120c0058031051631e4481840306b900c6000866f04aa16ec1ae843106e20bec5f4845f09b225ec18b4011805a0044254873d008a35da016c0010516249403e8a1712ea106c49d40118002120c2dd804d00ca0d7421883710799002e00580f0801f00042d0827f022e06c40638099002221fc08882f5142601fa005c02d006219bc033805d001e0174044800b015d0226000802d0062019c2cb80e9001617647ab8081826221ac0c3405d80ba00b4018866f00ce07b4000818901910176033802d00ba00cc0b0405d80ba0204005802d0cde019c3cf84d911a200042418c7903ad0176000802d011201745e440898002019c0168081006219bc7ab81ec81030004033802d0b2e03a417c801f00bb016c19c8f1b08b9003e0008e690d2a15b415984831d2e026c516814f01250036000859d1ec9002e04480010062002c016806701be003a005c0310102019c018802d05f2165c074801f00e2005402e88d0800f000400c85970a920d4432e8071125205d4003800d12660614005832b056d0066000859701d209fc00c80010b2e15241a8865d00d601e40488c77006a0adc7658517020e0bda048c0010b2e152443f896506da0704310807f10e101e6000827f12521d9c126406b800209fc03880150b2e01e4035892904ed01c600085971ec90176000848300aa075a027c00105f221fc2cb80e9003e016c64380df06721184119845d06de0a540678249190a24a423a81748067165c0748033177a01c2016c05d005a2cac018866f128e013c18d808f8f4e16243d7405d80ba0222040c92511a101de6f98589171d0176000802d165619bc36182bb193200c405d404f8f2616243cc402d806219bc027803100ee020403b802d000200c433786950906025c0bf805d142a31e203bc077011300c410d407780ce00b4018866f013a)) (q (ReplayFast.packedGroup 5 0x140018007009207e4061803c802b00cc3058054802719bc00580050ada000c0038039002200f434180a11686030a005c023000a004c005801f004d004e00280d70ae203ea005c00b0026022c00280030035002e0118013000a3cec6ad822900160a6c00280031e0a087c169400b895a00142b680070016015c026830d005604c4217865b083e193c0bd80e28027001479d8d5b04520a6c2b68003000e014c01080130046018c218805905f6076403380070042014c0178003060600dc4b08ac1036e0ae2002c0f100d6000c4a38255000a00540308b43001a07e200ac005128e01ac007800303f2005410c400f84aa000c0228007005e00e40188b43008231ac6828064800b251c12a806b0006001c00e8017001e01845a181f900460012007c01d128e09540358003000e00a40fc8219004a0144027803f006638340074029928e01ac00180070072011a00ec9470cde01ac001800700922d0c0fc80410c1635240fd400d800e00bc00180350082017c022804b11d10016006802f006a0c0c020805f00b600744748d6d0052363468281b7067e0ae407b8004803b0074016803e809300942d7806902b2182c019804880d70064001815d1bcd008e35c80068023004404640038006008a000c083000101a6488800080cf050c000406582560002031c10b0001018605f800080430084000405f98ee000202ec0ef0001016e6fe800080b3382c0004055839e0002029c5210001013e60d8000809b0b5c000404993ee0002022ccd30001010e6338000808322f4000403f98d2000201ccab1000100de4828000806b09fc000403380b60002018c233000100be1678000805b0544000402982920002012c14f0001002e1408000800703c4005800700520094016856d01d219bc00180810bb20382016c017004a002c10e800102d624946f5402980020a6405540258002002c2558003000e009441f80591405009600084eb06f5002e001800b0032035c02e80628033005c26f80070d72039a005c0f1003200a400b829b000600b4017800b14320092017c029002e085c016c00105320a6c6d38bb4803300a400c81010062000c026821c80530a6c001802d0002000c017822100323cf40148872804b00943ea401980020a6400c403180020a642b689b71e7500b640580610379007e14d8bad1be615c40544017866a001a001c001003e001c16780310aae1ed409980030086005c116401f800200c400382cf0aae029c0168295153208cc05a833b06da17f451087b5003d00c600080310066001c3da81330006010c0ed400380020a541678303117a01d41a0811d02720ae400183350466) (ReplayFast.packedGroup 3 0x59c0788003000200145a1800b01920062002c0190016001400181d7000219bc0068156800b000c003800b00320014000800905660be4021856d002a00c412a80c8800319bc00380190072002c001800103ae3c12005c00b000a000c003800f022603ec2bb857f01fa034c01c8049022a1ba4084400f80160014009800f00360044160801d002e19bc0018c151e0a00ec027401d9ece001200dc00f0026000c00d81f90171006e00780130cde000c00d8e971e0a00142b680b70015006e005800700ba000c009819f024a003e0058013001e280a009c00b000a004c78881c50021004e009866f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444944 : (runProg 6 (evenMask 217) (s2444944,get4 s2444944 0) p2444944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  intro h48 h63 h64 h112 h122 h123 h125 h127 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2444944 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4147,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1196,(R u70 Z1947 70),Z2793⟩,⟨Z513,Z1403,(R (R Z2222 u105 105) u123 123),(R u57 Z2956 57)⟩,⟨(R u71 Z726 71),(R Z1560 u63 63),(R Z2379 u112 112),Z3386⟩,⟨Z964,(R Z1745 u66 66),Z2657,Z4067⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4163,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1291 u154 154),Z2005,Z2838⟩,⟨Z556,Z1419,Z2238,Z3097⟩,⟨(R (R Z787 u72 72) u112 112),(R (R Z1613 u64 64) u160 160),(R (R (R u48 Z2459 48) u64 64) u176 176),Z4015⟩,⟨Z995,(R Z1795 u67 67),Z2679,Z4087⟩⟩,⟨⟨Z433,(R Z1346 u155 155),(R u57 Z2074 57),Z2893⟩,⟨Z579,Z1486,(R Z2270 u112 112),(R (R (R Z3179 u61 61) u64 64) u190 190)⟩,⟨Z873,Z1635,Z2579,Z4033⟩,⟨(R u70 Z1086 70),Z1835,Z2695,Z4104⟩⟩,⟨⟨(R Z471 u66 66),Z1381,(R (R Z2168 u105 105) u122 122),(R u57 Z2920 57)⟩,⟨(R u70 Z667 70),Z1520,Z2335,(R (R Z3313 u112 112) u127 127)⟩,⟨Z925,Z1710,Z2639,Z4050⟩,⟨(R u71 Z1142 71),Z1883,Z2764,(R (R Z4122 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4151,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1204,Z1952,Z2800⟩,⟨(R Z522 u67 67),Z1407,Z2226,(R u57 Z3013 57)⟩,⟨(R u71 Z732 71),Z1565,(R u48 Z2387 48),Z3427⟩,⟨(R Z977 u148 148),Z1754,Z2661,Z4072⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4167 u63 63) u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1306,(R u48 Z2028 48),(R Z2853 u127 127)⟩,⟨Z562,Z1423,(R u48 Z2242 48),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u65 Z821 65),Z1617,(R u57 Z2493 57),Z4019⟩,⟨Z1001,Z1803,Z2683,Z4091⟩⟩,⟨⟨Z448,Z1365,(R Z2138 u170 170),Z2900⟩,⟨Z609,Z1496,(R Z2275 u112 112),(R u125 Z3186 125)⟩,⟨Z880,Z1639,(R (R Z2588 u113 113) u122 122),Z4037⟩,⟨(R u70 Z1097 70),Z1839,Z2699,Z4109⟩⟩,⟨⟨Z478,Z1385,(R Z2191 u171 171),(R u57 Z2927 57)⟩,⟨(R u70 Z674 70),Z1526,(R u48 Z2343 48),Z3318⟩,⟨Z931,Z1722,(R Z2645 u123 123),Z4054⟩,⟨(R u71 Z1150 71),Z1892,Z2780,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4155,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1213 u72 72),(R u71 Z1993 71),Z2804⟩,⟨Z527,Z1411,(R u48 Z2230 48),(R (R Z3073 u64 64) u188 188)⟩,⟨(R u48 Z749 48),(R Z1582 u127 127),(R (R Z2429 u112 112) u127 127),Z3550⟩,⟨Z981,Z1777,Z2665,(R (R Z4076 u63 63) u127 127)⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1317 u89 89) u122 122),Z2049,Z2859⟩,⟨Z566,Z1428,Z2253,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z845,Z1623,(R u57 Z2505 57),Z4023⟩,⟨(R Z1027 u5 5),(R Z1824 u164 164),Z2687,Z4096⟩⟩,⟨⟨Z454,(R Z1373 u123 123),(R Z2143 u170 170),Z2907⟩,⟨Z618,Z1509,(R u125 Z2312 125),(R u125 Z3194 125)⟩,⟨Z889,(R u65 Z1673 65),(R Z2593 u122 122),Z4042⟩,⟨(R u70 Z1103 70),Z1848,(R u125 Z2728 125),Z4113⟩⟩,⟨⟨(R Z500 u3 3),Z1389,Z2201,(R u57 Z2948 57)⟩,⟨(R u7 Z695 7),Z1531,Z2362,Z3372⟩,⟨Z939,Z1730,Z2649,Z4059⟩,⟨(R u71 Z1156 71),(R Z1902 u69 69),Z2784,(R (R Z4131 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4159,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1229 57),(R u71 Z2000 71),Z2813⟩,⟨(R Z552 u140 140),Z1415,(R u48 Z2234 48),(R (R Z3077 u64 64) u188 188)⟩,⟨Z766,Z1587,(R u48 Z2436 48),Z3823⟩,⟨Z987,Z1784,Z2675,Z4083⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1321 u122 122),(R (R Z2063 u72 72) u112 112),(R (R Z2885 u64 64) u184 184)⟩,⟨Z575,(R Z1475 u89 89),Z2263,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z858,Z1628,(R Z2563 u178 178),Z4029⟩,⟨(R Z1054 u69 69),Z1829,Z2691,Z4100⟩⟩,⟨⟨Z463,Z1377,Z2161,Z2911⟩,⟨(R Z630 u69 69),Z1513,Z2329,Z3303⟩,⟨Z898,Z1698,(R Z2618 u179 179),Z4046⟩,⟨(R u7 Z1124 7),Z1860,Z2753,Z4118⟩⟩,⟨⟨Z506,Z1393,(R (R Z2217 u105 105) u123 123),(R u57 Z2952 57)⟩,⟨(R u71 Z717 71),Z1536,Z2374,Z3378⟩,⟨(R Z949 u67 67),(R Z1741 u66 66),Z2653,Z4063⟩,⟨Z1181,(R u70 Z1938 70),Z2788,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4148,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1198,(R u70 Z1949 70),Z2794⟩,⟨Z516,Z1404,Z2223,(R u57 Z3001 57)⟩,⟨(R u71 Z727 71),Z1561,(R Z2381 u112 112),Z3388⟩,⟨Z965,Z1746,Z2658,Z4068⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4164 u63 63) u127 127),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1292 u154 154),Z2011,Z2839⟩,⟨Z557,Z1420,Z2239,Z3098⟩,⟨(R (R Z789 u72 72) u112 112),Z1614,(R (R (R u48 Z2460 48) u64 64) u176 176),Z4016⟩,⟨Z998,(R Z1798 u67 67),Z2680,Z4088⟩⟩,⟨⟨Z434,Z1353,(R u57 Z2076 57),Z2896⟩,⟨Z580,Z1487,(R Z2271 u112 112),(R (R (R Z3180 u61 61) u64 64) u190 190)⟩,⟨Z875,Z1636,Z2580,Z4034⟩,⟨(R u70 Z1089 70),Z1836,Z2696,Z4106⟩⟩,⟨⟨(R Z472 u66 66),Z1382,(R Z2169 u122 122),(R u57 Z2921 57)⟩,⟨(R u70 Z668 70),Z1522,(R u48 Z2340 48),(R (R Z3314 u112 112) u127 127)⟩,⟨Z926,(R Z1718 u2 2),(R (R Z2641 u113 113) u123 123),Z4051⟩,⟨(R u71 Z1144 71),Z1884,Z2765,Z4123⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4152 u63 63) u127 127),Z161,Z161⟩,Z1207,(R u7 Z1976 7),Z2801⟩,⟨(R Z524 u67 67),Z1408,Z2227,(R u57 Z3014 57)⟩,⟨Z735,Z1566,(R u48 Z2389 48),Z3446⟩,⟨Z978,Z1773,Z2662,Z4073⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1307,Z2038,(R Z2854 u127 127)⟩,⟨Z563,Z1425,Z2243,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u65 Z824 65),Z1618,(R u57 Z2496 57),Z4020⟩,⟨Z1002,(R Z1820 u164 164),Z2684,Z4092⟩⟩,⟨⟨Z450,(R (R Z1370 u89 89) u123 123),(R Z2139 u170 170),Z2901⟩,⟨Z610,Z1499,Z2276,(R u125 Z3187 125)⟩,⟨Z882,(R u1 Z1644 1),(R (R Z2589 u113 113) u122 122),Z4038⟩,⟨(R u70 Z1099 70),Z1841,Z2700,Z4110⟩⟩,⟨⟨Z481,Z1386,(R Z2193 u171 171),(R u57 Z2928 57)⟩,⟨(R u70 Z676 70),Z1528,(R u48 Z2345 48),Z3319⟩,⟨Z933,Z1724,(R (R Z2646 u113 113) u123 123),Z4056⟩,⟨(R u71 Z1152 71),Z1895,Z2781,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4156,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1214 u72 72),(R u71 Z1994 71),Z2805⟩,⟨Z538,Z1412,Z2231,(R (R Z3074 u64 64) u188 188)⟩,⟨Z751,(R Z1583 u127 127),(R (R Z2431 u112 112) u127 127),Z3610⟩,⟨Z982,Z1778,Z2666,Z4078⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1318 u89 89) u122 122),(R (R Z2059 u72 72) u112 112),(R (R Z2880 u64 64) u184 184)⟩,⟨Z567,(R (R Z1450 u61 61) u157 157),Z2257,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z847,Z1624,(R u57 Z2506 57),Z4025⟩,⟨Z1031,(R Z1825 u164 164),Z2688,Z4097⟩⟩,⟨⟨Z457,(R (R Z1374 u89 89) u123 123),Z2154,Z2908⟩,⟨Z619,Z1510,(R u125 Z2318 125),Z3198⟩,⟨(R Z892 u66 66),(R u65 Z1679 65),Z2594,Z4043⟩,⟨Z1105,Z1849,Z2729,Z4114⟩⟩,⟨⟨Z501,Z1390,Z2203,(R u57 Z2949 57)⟩,⟨(R u7 Z700 7),Z1532,Z2363,Z3373⟩,⟨Z942,Z1731,Z2650,Z4060⟩,⟨Z1158,(R u6 Z1923 6),Z2785,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4160,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,(R u71 Z2002 71),Z2818⟩,⟨(R Z553 u140 140),Z1416,(R u48 Z2235 48),(R (R Z3078 u64 64) u188 188)⟩,⟨Z768,(R (R Z1609 u64 64) u160 160),(R u48 Z2439 48),Z3854⟩,⟨Z988,Z1786,Z2676,Z4084⟩⟩,⟨⟨Z421,Z1322,(R u57 Z2067 57),Z2887⟩,⟨Z576,Z1481,Z2264,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z860,Z1629,(R Z2564 u178 178),Z4030⟩,⟨(R Z1056 u69 69),Z1830,Z2692,(R (R Z4101 u63 63) u127 127)⟩⟩,⟨⟨Z466,Z1378,(R (R Z2164 u105 105) u122 122),(R u57 Z2914 57)⟩,⟨(R u6 Z650 6),Z1514,(R u48 Z2330 48),Z3305⟩,⟨Z905,Z1704,Z2626,(R (R Z4047 u63 63) u127 127)⟩,⟨(R u7 Z1127 7),Z1879,Z2754,Z4119⟩⟩,⟨⟨Z507,Z1394,(R (R Z2219 u105 105) u123 123),(R u57 Z2953 57)⟩,⟨(R u71 Z720 71),Z1539,(R Z2376 u112 112),Z3382⟩,⟨(R Z950 u67 67),(R Z1742 u66 66),Z2654,Z4064⟩,⟨(R Z1184 u8 8),(R u70 Z1941 70),Z2790,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4149,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1200,(R u70 Z1950 70),Z2796⟩,⟨Z519,Z1405,(R u48 Z2224 48),(R u57 Z3002 57)⟩,⟨(R u71 Z729 71),Z1562,Z2382,Z3422⟩,⟨(R Z973 u148 148),Z1748,Z2659,Z4070⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4165,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1293 u154 154),(R u48 Z2016 48),Z2844⟩,⟨Z560,Z1421,(R u48 Z2240 48),(R (R Z3099 u122 122) u123 123)⟩,⟨(R (R Z790 u72 72) u112 112),Z1615,(R (R (R u48 Z2461 48) u64 64) u176 176),Z4017⟩,⟨Z999,Z1799,Z2681,(R (R Z4089 u63 63) u127 127)⟩⟩,⟨⟨Z437,Z1354,(R u57 Z2078 57),Z2898⟩,⟨(R Z602 u5 5),Z1488,(R Z2272 u112 112),(R (R (R Z3181 u61 61) u64 64) u190 190)⟩,⟨Z876,Z1637,Z2583,Z4035⟩,⟨(R u70 Z1091 70),Z1837,Z2697,Z4107⟩⟩,⟨⟨(R Z473 u66 66),Z1383,Z2170,(R u57 Z2922 57)⟩,⟨(R u70 Z670 70),Z1523,(R u48 Z2341 48),(R (R Z3315 u112 112) u127 127)⟩,⟨Z928,Z1720,(R (R Z2642 u113 113) u123 123),Z4052⟩,⟨(R u71 Z1146 71),Z1889,Z2766,Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4153,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1210 u72 72),(R u71 Z1988 71),Z2802⟩,⟨(R Z525 u67 67),Z1409,(R u48 Z2228 48),(R u57 Z3015 57)⟩,⟨Z739,Z1571,Z2419,Z3524⟩,⟨Z979,Z1774,Z2663,Z4074⟩⟩,⟨⟨(R u1 Z370 1),Z1309,Z2040,(R Z2856 u127 127)⟩,⟨Z564,Z1426,Z2251,(R Z3103 u123 123)⟩,⟨(R u65 Z830 65),Z1619,(R u57 Z2497 57),Z4021⟩,⟨Z1003,(R Z1821 u164 164),Z2685,Z4093⟩⟩,⟨⟨Z451,(R (R Z1371 u89 89) u123 123),(R Z2140 u170 170),Z2903⟩,⟨Z612,Z1500,(R u125 Z2305 125),(R u125 Z3188 125)⟩,⟨Z884,(R Z1661 u161 161),(R (R Z2591 u113 113) u122 122),Z4039⟩,⟨(R u70 Z1100 70),Z1846,Z2707,Z4111⟩⟩,⟨⟨Z484,Z1387,(R Z2194 u171 171),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨(R u70 Z677 70),Z1529,Z2360,Z3320⟩,⟨Z935,Z1725,Z2647,Z4057⟩,⟨(R u71 Z1153 71),(R Z1900 u69 69),Z2782,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4157 u63 63) u127 127),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u57 Z1220 57),(R u71 Z1997 71),Z2806⟩,⟨(R Z550 u140 140),Z1413,Z2232,(R (R Z3075 u64 64) u188 188)⟩,⟨(R u48 Z752 48),(R Z1584 u127 127),(R (R Z2432 u112 112) u127 127),Z3635⟩,⟨Z984,Z1780,Z2667,Z4079⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1319 u89 89) u122 122),(R (R Z2061 u72 72) u112 112),(R (R Z2881 u64 64) u184 184)⟩,⟨Z568,(R (R Z1451 u61 61) u157 157),Z2258,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z854,Z1626,Z2541,Z4026⟩,⟨(R Z1051 u69 69),Z1827,Z2689,Z4098⟩⟩,⟨⟨Z459,Z1375,Z2156,Z2909⟩,⟨(R Z627 u69 69),Z1511,(R u125 Z2322 125),(R Z3210 u122 122)⟩,⟨(R Z894 u66 66),(R (R Z1687 u105 105) u113 113),(R Z2615 u179 179),Z4044⟩,⟨(R u7 Z1118 7),Z1850,(R u125 Z2735 125),Z4116⟩⟩,⟨⟨Z503,Z1391,Z2205,(R u57 Z2950 57)⟩,⟨(R u7 Z704 7),Z1534,Z2365,Z3375⟩,⟨(R Z945 u67 67),Z1733,Z2651,Z4061⟩,⟨Z1163,(R Z1926 u166 166),Z2786,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4161 u63 63) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1280,(R u71 Z2003 71),Z2833⟩,⟨Z554,Z1417,(R u48 Z2236 48),Z3095⟩,⟨Z771,(R (R Z1610 u64 64) u160 160),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3866⟩,⟨Z989,Z1789,Z2677,Z4085⟩⟩,⟨⟨Z424,(R Z1344 u155 155),(R u57 Z2070 57),Z2888⟩,⟨Z577,Z1482,Z2265,(R (R u125 Z3155 125) u127 127)⟩,⟨Z863,Z1633,(R Z2565 u178 178),(R (R Z4031 u63 63) u127 127)⟩,⟨(R u6 Z1069 6),Z1833,Z2693,Z4102⟩⟩,⟨⟨(R Z468 u66 66),Z1379,(R (R Z2166 u105 105) u122 122),(R u57 Z2916 57)⟩,⟨(R u70 Z661 70),Z1518,(R u48 Z2331 48),Z3308⟩,⟨Z907,Z1705,Z2627,Z4048⟩,⟨(R u7 Z1129 7),Z1880,Z2755,Z4120⟩⟩,⟨⟨Z510,Z1395,(R (R Z2220 u105 105) u123 123),(R u57 Z2954 57)⟩,⟨(R u71 Z721 71),Z1540,(R Z2377 u112 112),Z3384⟩,⟨Z951,(R Z1743 u66 66),Z2655,Z4065⟩,⟨(R Z1186 u8 8),(R u70 Z1944 70),Z2791,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4150,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1202,(R u70 Z1951 70),Z2797⟩,⟨(R Z521 u67 67),Z1406,Z2225,(R u57 Z3003 57)⟩,⟨(R u71 Z730 71),Z1563,(R u48 Z2383 48),Z3424⟩,⟨(R Z975 u148 148),Z1751,Z2660,Z4071⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4166 u63 63) u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1294 u154 154),(R u48 Z2022 48),Z2845⟩,⟨Z561,Z1422,(R u48 Z2241 48),(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R Z791 u72 72) u112 112),Z1616,(R u57 Z2490 57),Z4018⟩,⟨Z1000,Z1800,Z2682,Z4090⟩⟩,⟨⟨Z440,Z1356,Z2117,Z2899⟩,⟨Z607,Z1494,(R Z2274 u112 112),(R (R Z3184 u64 64) u190 190)⟩,⟨Z878,Z1638,Z2586,Z4036⟩,⟨(R u70 Z1095 70),Z1838,Z2698,Z4108⟩⟩,⟨⟨Z474,Z1384,Z2185,(R u57 Z2926 57)⟩,⟨(R u70 Z673 70),Z1525,(R u48 Z2342 48),Z3317⟩,⟨Z929,Z1721,(R (R Z2644 u113 113) u123 123),Z4053⟩,⟨(R u71 Z1148 71),Z1890,Z2770,Z4126⟩⟩⟩,⟨⟨⟨⟨Z187,Z4154,Z187,Z187⟩,(R Z1212 u72 72),(R u71 Z1991 71),Z2803⟩,⟨(R Z526 u67 67),Z1410,(R u48 Z2229 48),Z3052⟩,⟨(R u48 Z746 48),Z1572,Z2421,Z3546⟩,⟨Z980,Z1775,Z2664,Z4075⟩⟩,⟨⟨(R u1 Z373 1),Z1312,Z2043,(R Z2858 u127 127)⟩,⟨Z565,Z1427,Z2252,(R Z3104 u122 122)⟩,⟨(R (R Z840 u89 89) u113 113),Z1620,(R u57 Z2499 57),Z4022⟩,⟨Z1004,(R Z1823 u164 164),Z2686,Z4095⟩⟩,⟨⟨Z453,(R (R Z1372 u89 89) u123 123),(R Z2141 u170 170),Z2906⟩,⟨Z613,Z1508,(R u125 Z2310 125),(R u125 Z3193 125)⟩,⟨Z886,(R u65 Z1670 65),(R (R Z2592 u113 113) u122 122),Z4041⟩,⟨(R u70 Z1102 70),Z1847,Z2710,(R (R Z4112 u63 63) u127 127)⟩⟩,⟨⟨(R Z495 u3 3),Z1388,(R Z2195 u171 171),(R u57 Z2947 57)⟩,⟨(R u70 Z679 70),Z1530,Z2361,Z3353⟩,⟨Z937,Z1727,Z2648,Z4058⟩,⟨(R u71 Z1155 71),(R Z1901 u69 69),Z2783,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4158,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z2807⟩,⟨(R Z551 u140 140),Z1414,Z2233,(R Z3076 u188 188)⟩,⟨(R u48 Z758 48),(R Z1586 u127 127),(R (R Z2433 u112 112) u127 127),Z3756⟩,⟨Z986,Z1783,Z2674,Z4080⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1320 u89 89) u122 122),(R (R Z2062 u72 72) u112 112),(R (R Z2884 u64 64) u184 184)⟩,⟨Z574,(R (R Z1453 u61 61) u157 157),Z2259,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z856,Z1627,(R Z2562 u178 178),Z4028⟩,⟨(R Z1053 u69 69),Z1828,Z2690,Z4099⟩⟩,⟨⟨Z460,Z1376,Z2158,Z2910⟩,⟨(R Z628 u69 69),Z1512,(R Z2324 u105 105),Z3301⟩,⟨(R Z896 u66 66),Z1693,(R Z2616 u179 179),Z4045⟩,⟨(R u7 Z1120 7),Z1851,(R Z2749 u113 113),Z4117⟩⟩,⟨⟨Z504,Z1392,Z2214,(R u57 Z2951 57)⟩,⟨(R u71 Z714 71),Z1535,Z2372,Z3376⟩,⟨(R Z947 u67 67),Z1736,Z2652,(R (R Z4062 u63 63) u127 127)⟩,⟨Z1174,(R u70 Z1935 70),Z2787,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4162,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1286,(R u71 Z2004 71),Z2835⟩,⟨Z555,Z1418,Z2237,Z3096⟩,⟨Z777,(R (R Z1612 u64 64) u160 160),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3868⟩,⟨Z990,(R Z1794 u67 67),Z2678,Z4086⟩⟩,⟨⟨Z431,(R Z1345 u155 155),(R u57 Z2072 57),Z2889⟩,⟨Z578,Z1485,Z2269,Z3158⟩,⟨Z872,Z1634,(R Z2567 u178 178),Z4032⟩,⟨(R u6 Z1074 6),Z1834,Z2694,Z4103⟩⟩,⟨⟨(R Z469 u66 66),Z1380,(R (R Z2167 u105 105) u122 122),(R u57 Z2917 57)⟩,⟨(R u70 Z664 70),Z1519,(R u48 Z2332 48),(R (R Z3311 u112 112) u127 127)⟩,⟨Z916,Z1707,Z2630,Z4049⟩,⟨(R u71 Z1139 71),Z1881,Z2758,Z4121⟩⟩,⟨⟨Z512,Z1402,(R Z2221 u123 123),(R u57 Z2955 57)⟩,⟨(R u71 Z723 71),Z1546,(R Z2378 u112 112),Z3385⟩,⟨Z956,(R Z1744 u66 66),Z2656,Z4066⟩,⟨Z1194,(R u70 Z1946 70),Z2792,(R (R Z4139 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444944 ok2444944)
