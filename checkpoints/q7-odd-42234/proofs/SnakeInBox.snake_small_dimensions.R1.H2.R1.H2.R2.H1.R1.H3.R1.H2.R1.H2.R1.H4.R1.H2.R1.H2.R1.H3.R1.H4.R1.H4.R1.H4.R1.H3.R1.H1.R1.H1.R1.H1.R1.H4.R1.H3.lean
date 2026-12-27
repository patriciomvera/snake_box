import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2434473 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449468967) (lf 12396716465226540220488) (lf 7449862207)) (node (lf 1253401) (lf 4362543129) (lf 51133398294557) (lf 3391797)) (node (lf 10671579287) (lf 4362592287) (lf 6778806339) (lf 3506553)) (node (lf 11275657378) (lf 113812943986883) (lf 8389533741) (lf 109963645616186))) (node (node (lf 1417373) (lf 35737416605737) (lf 6107586627) (lf 3227907)) (node (lf 1269787) (lf 105016045559963) (lf 139103053766861) (lf 3522881)) (node (lf 123708011454621) (lf 106115691421881) (lf 127558718357668) (lf 3539327)) (node (lf 128105521225897) (lf 8560226109437932765320) (lf 7449960495) (lf 116561655005256))) (node (node (lf 82814444134824463330082835) (lf 864788446912544936) (lf 1826967) (lf 3260687)) (node (lf 981886983818403986) (lf 35738221977645) (lf 6510338079) (lf 3391835)) (node (lf 1351717) (lf 9445602264933327044768) (lf 7047258185) (lf 102265856147496)) (node (lf 129204227498147) (lf 1053962173398221003) (lf 141303419314353) (lf 128657893703776))) (node (node (lf 99516339626131) (lf 11363464596172608667668) (lf 104576584825608357357895706) (lf 3293473)) (node (lf 10805813397) (lf 106115557138605) (lf 12986944728738600452128) (lf 3178861)) (node (lf 99517413531813) (lf 125907571876035) (lf 131407411765419) (lf 123157382692916)) (node (lf 11879686315) (lf 6375989323) (lf 8389615707) (lf 11879686315)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 132506252353743) (lf 141304224686305)) (node (lf 84122774184073) (lf 101716973658265) (lf 68725987057741) (lf 3359035)) (node (lf 14966579351) (lf 106115691405487) (lf 811043) (lf 3375485)) (node (lf 31338833174565) (lf 113263121064130) (lf 13429788193594112835628) (lf 125356808634426))) (node (node (lf 385055) (lf 11216124835161333678124) (lf 51132995624981) (lf 3547567)) (node (lf 10404224882845128286226) (lf 104466222637210) (lf 123709890928797) (lf 3227975)) (node (lf 1008911880453079196) (lf 141300197744825) (lf 1612349146718289958) (lf 102264782405656)) (node (lf 8560081976655523119240) (lf 12175256455500821782594) (lf 132507192090799) (lf 131954818023496))) (node (node (lf 84672462880915) (lf 3557187619) (lf 696393) (lf 3178773)) (node (lf 4093878299) (lf 68723839311901) (lf 15101321435) (lf 3318163)) (node (lf 29140078370853) (lf 5033746499) (lf 7047028777) (lf 119858042454056)) (node (lf 129205167055019) (lf 630853) (lf 1085498367650955440) (lf 131956697071716))) (node (node (lf 117108525703317) (lf 101167217803412) (lf 121510733373595) (lf 3227943)) (node (lf 14832345237) (lf 139101174472861) (lf 123710025113761) (lf 3285391)) (node (lf 810742502202319010) (lf 117111747322053) (lf 15772237994) (lf 138550545711156)) (node (lf 12685025453) (lf 14027448519) (lf 1007675) (lf 12685025453)))) (node (node (node (lf 145140366901257) (lf 16040452267) (lf 132506252353737) (lf 141304157569248)) (node (lf 88520954912905) (lf 101716906541208) (lf 105180088500219139439820828) (lf 3277117)) (node (lf 53330676293661) (lf 864796144299262110) (lf 7047258149) (lf 3473789)) (node (lf 89464347826477860678582308) (lf 128106595147973) (lf 925807) (lf 109964048269376))) (node (node (lf 1695903) (lf 132503030849709) (lf 121510330671253) (lf 3195149)) (node (lf 120409073885339) (lf 1548349) (lf 139103053717661) (lf 3342667)) (node (lf 2886000675) (lf 106115557105825) (lf 1908841) (lf 119856968712216)) (node (lf 1400875) (lf 129206375243971) (lf 131407344681134) (lf 125358553464916))) (node (node (lf 29139004497941) (lf 11289668610479358230546) (lf 598041) (lf 3293461)) (node (lf 6241394717) (lf 106115557187757) (lf 15101321375) (lf 3375461)) (node (lf 10773132750418941878306) (lf 13624729795) (lf 132506789159081) (lf 131952670539816)) (node (lf 1053944578930204834) (lf 14832738507) (lf 1007699) (lf 138554572243056))) (node (node (lf 954848893111279762) (lf 35737953542185) (lf 122060556427418) (lf 3195179)) (node (lf 4228128799) (lf 9298023808194401697964) (lf 1153045214564942032) (lf 3391859)) (node (lf 1026919682631073957) (lf 954875284611965122) (lf 7181475917) (lf 1736788)) (node (lf 3288719403) (lf 14966972619) (lf 1711436586065559612) (lf 3288719403)))) (node (node (node (lf 13423149193) (lf 8781505959783715651750) (lf 1080987069898653896) (lf 3162371)) (node (lf 828750302635278484) (lf 34638576115755) (lf 123709890977949) (lf 3350935)) (node (lf 123705863954585) (lf 11806208975238779568176) (lf 15571132580) (lf 3383707)) (node (lf 128104447402149) (lf 128107132035269) (lf 909419) (lf 125357211287616))) (node (node (lf 1543675923) (lf 106114751766697) (lf 14295793812) (lf 3326221)) (node (lf 120409073868947) (lf 33539064504349) (lf 9298167940976408625308) (lf 3391829)) (node (lf 11208532131) (lf 7121298999747529801888) (lf 925801) (lf 131951596797976)) (node (lf 96218878664867) (lf 129207314800843) (lf 141303419363561) (lf 123159932829786))) (node (node (lf 10182981046451145187346) (lf 11363464596172608782372) (lf 51133398278171) (lf 3244315)) (node (lf 10805813403) (lf 103916399665309) (lf 1843297) (lf 3359079)) (node (lf 125905424130211) (lf 55531042086981) (lf 131957033337000) (lf 105565196386356)) (node (lf 3288703013) (lf 990906280989769924) (lf 679987) (lf 3288703013))) (node (node (lf 10268893331) (lf 3825639465) (lf 1810525) (lf 3309873)) (node (lf 6375858207) (lf 1564735) (lf 1153045214564843680) (lf 3408249)) (node (lf 3154436131) (lf 1026937276964864197) (lf 8389533797) (lf 1917034)) (node (lf 3154468903) (lf 16040845519) (lf 140754468700348) (lf 3154468903))))) (node (node (node (node (lf 548883) (lf 7449600047) (lf 114912858317001) (lf 210014909087838)) (node (lf 2214797333) (lf 3825541145) (lf 68725718605901) (lf 3424565)) (node (lf 12819095707) (lf 4228341807) (lf 6778806307) (lf 3539321)) (node (lf 11678318759) (lf 13490512067) (lf 8389435469) (lf 116560715481146))) (node (node (lf 1679517) (lf 62126769446953) (lf 6107586579) (lf 3350935)) (node (lf 50031738724379) (lf 103916399583387) (lf 139103053766813) (lf 3547567)) (node (lf 123708011454617) (lf 141300197744829) (lf 7449944163) (lf 92369177608216)) (node (lf 128105521160329) (lf 1044945627757707400) (lf 909391) (lf 123158724870216))) (node (node (lf 10134659219) (lf 1080961229026328744) (lf 1630359) (lf 3293455)) (node (lf 1286173) (lf 35738221977629) (lf 6376087631) (lf 3440987)) (node (lf 29139809902627) (lf 9445602263833815416992) (lf 7047258153) (lf 105564391079976)) (node (lf 129205167038635) (lf 1679437) (lf 132506789224625) (lf 131956428636256))) (node (node (lf 117108525670547) (lf 103915996881045) (lf 104576584816600607743361050) (lf 3457315)) (node (lf 12684894365) (lf 106115557138589) (lf 123710025212113) (lf 3195245)) (node (lf 125905692598437) (lf 117111747289283) (lf 15973834954) (lf 125356405981236)) (node (lf 11611234469) (lf 6375989319) (lf 8389615675) (lf 11611234469)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 123709085556937) (lf 141304224686273)) (node (lf 101715094462613) (lf 106115288604825) (lf 68725987057693) (lf 3391803)) (node (lf 14966841503) (lf 106115691405471) (lf 7181459523) (lf 3391869)) (node (lf 31339370061863) (lf 1646665) (lf 1957999) (lf 128655343566906))) (node (node (lf 647215) (lf 11216124835161333661736) (lf 46734814781461) (lf 3383707)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 139103322218701) (lf 3342663)) (node (lf 1335331) (lf 141300197744817) (lf 1612345847780524070) (lf 105563317338136)) (node (lf 8560118005452542083208) (lf 12175328513094859710530) (lf 131957436268750) (lf 138551887888456))) (node (node (lf 1220629) (lf 3557187603) (lf 696345) (lf 3195157)) (node (lf 6241361947) (lf 68723570810909) (lf 123710025195727) (lf 3342687)) (node (lf 55528357437477) (lf 5570617411) (lf 132506789388489) (lf 123156577386536)) (node (lf 129205167022243) (lf 761933) (lf 1153054011731607728) (lf 138553766936676))) (node (node (lf 117110136316053) (lf 103366241058964) (lf 122610245001371) (lf 3309863)) (node (lf 14832607389) (lf 139100905971885) (lf 141302345490593) (lf 3457393)) (node (lf 1026915284316102818) (lf 125907840344261) (lf 7584178277) (lf 1523770)) (node (lf 12684992677) (lf 14966989007) (lf 8255266907) (lf 12684992677)))) (node (node (node (lf 110512261243017) (lf 12819226791) (lf 1008921229322191048) (lf 141304157569216)) (node (lf 101715631349909) (lf 105565532782744) (lf 123709890978005) (lf 3211583)) (node (lf 53330676293657) (lf 105565935485086) (lf 13134550210374361710628) (lf 3506557)) (node (lf 89464347826477860678582280) (lf 110514274869385) (lf 7584210991) (lf 116561118134336))) (node (node (lf 1695919) (lf 106114751783081) (lf 14765695172) (lf 3244301)) (node (lf 102815008776339) (lf 35738222026805) (lf 8265136760400524181660) (lf 3178833)) (node (lf 3422871587) (lf 141300197728433) (lf 7584161893) (lf 123155503644696)) (node (lf 58827831861283) (lf 129207314784459) (lf 1974385) (lf 128657088397396))) (node (node (lf 46732801155093) (lf 1482805) (lf 1549291054011318296) (lf 3227927)) (node (lf 4093878293) (lf 106115557187741) (lf 14967070927) (lf 3391845)) (node (lf 10773348923201055662114) (lf 111063963566275) (lf 131957033566408) (lf 138549740404776)) (node (lf 1417261) (lf 14027432133) (lf 1007667) (lf 1417261))) (node (node (lf 954862087519248530) (lf 35737953542169) (lf 999920078253801626) (lf 3244331)) (node (lf 6375612447) (lf 9298023808194401697948) (lf 1013431976714698912) (lf 3424627)) (node (lf 1368103) (lf 1026932878649893058) (lf 7181475885) (lf 1785946)) (node (lf 3288719399) (lf 16040714443) (lf 141304224522429) (lf 3288719399)))) (node (node (node (lf 368669) (lf 1450033) (lf 6107603027) (lf 3187075)) (node (lf 828746454143238280) (lf 94905178124558541550665770) (lf 121510733455565) (lf 3375425)) (node (lf 123708011454623) (lf 11806208975238779568160) (lf 127558718357668) (lf 3408255)) (node (lf 128104447402121) (lf 128106595131529) (lf 7449960527) (lf 128655746220096))) (node (node (lf 1812111379) (lf 132503030833321) (lf 120960574849172) (lf 3162383)) (node (lf 837756402579759250) (lf 68723570860085) (lf 1826911) (lf 3227993)) (node (lf 11476967587) (lf 9445602264933595545776) (lf 860233) (lf 138548666662936)) (node (lf 102816082665643) (lf 129207314768067) (lf 132507192074449) (lf 125358956118106))) (node (node (lf 86321931657363) (lf 11363464596172608782356) (lf 52232909905947) (lf 3277083)) (node (lf 10537361557) (lf 139100906021045) (lf 6510338141) (lf 3424615)) (node (lf 99517413499043) (lf 11953868503918762827842) (lf 1925227) (lf 109963242962996)) (node (lf 401453) (lf 1695823) (lf 1666398938913718322) (lf 401453))) (node (node (lf 10671562903) (lf 3825639449) (lf 68725987057755) (lf 3162419)) (node (lf 10805829787) (lf 35738356244511) (lf 1153045214430625952) (lf 3424633)) (node (lf 1324083581899038754) (lf 1630279) (lf 7584129101) (lf 1966192)) (node (lf 4228243499) (lf 8781650092566125297862) (lf 16980345020) (lf 4228243499))))) (node (node (node (node (lf 548899) (lf 11879702699) (lf 123709085573321) (lf 210014909087806)) (node (lf 3825410069) (lf 106115288703145) (lf 68725718605853) (lf 3473717)) (node (lf 14966579355) (lf 4228341791) (lf 876643) (lf 3187075)) (node (lf 11678310562) (lf 13893181639) (lf 8389435437) (lf 119859250413626))) (node (node (lf 1679533) (lf 11215908654132681343016) (lf 12470404363979179180050) (lf 3449251)) (node (lf 50031738740763) (lf 105015911211163) (lf 123709890928845) (lf 3195205)) (node (lf 864779649745649816) (lf 106115691389105) (lf 7449894951) (lf 98966247473176)) (node (lf 6789194545579406164104) (lf 1044949476249747592) (lf 909359) (lf 125357748158536))) (node (node (lf 10403094675) (lf 1080969475564863656) (lf 14899789974) (lf 3326223)) (node (lf 2214830107) (lf 68723839311925) (lf 6376087583) (lf 3277149)) (node (lf 55528088969251) (lf 1597507) (lf 7584161865) (lf 109962437656616)) (node (lf 102816082649251) (lf 630859) (lf 1153054011731804368) (lf 138553498501216))) (node (node (lf 117110136283283) (lf 103366442524836) (lf 122610379350219) (lf 3227941)) (node (lf 14832378013) (lf 139101174472885) (lf 141302345490653) (lf 3309933)) (node (lf 125906229469349) (lf 125907840311491) (lf 15973834922) (lf 128654940913716)) (node (lf 12684992683) (lf 7449862223) (lf 1007723) (lf 12684992683)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 132505178579145) (lf 141304224555201)) (node (lf 88520954929289) (lf 105565532881064) (lf 68725718556749) (lf 3440955)) (node (lf 8191210140627843104918) (lf 105565935583406) (lf 1876069) (lf 3416479)) (node (lf 57727649128485) (lf 44535120453641) (lf 7584211051) (lf 131953878499386))) (node (node (lf 148439304618014) (lf 97318524526761) (lf 6241820693) (lf 3227913)) (node (lf 120407194837147) (lf 103366643761306) (lf 139103322218653) (lf 3195211)) (node (lf 2885984291) (lf 141300197744801) (lf 1612349146718060582) (lf 109961363914776)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 131957436268718) (lf 119860995244116))) (node (node (lf 29138736029715) (lf 3959840803) (lf 794697) (lf 3227925)) (node (lf 2214830101) (lf 95507501207548606221221916) (lf 123710025195679) (lf 3490145)) (node (lf 55528894308389) (lf 13356277955) (lf 132506789388457) (lf 125355600674856)) (node (lf 837765199746654370) (lf 14027432139) (lf 9445818464106941382832) (lf 131957099724906))) (node (node (lf 117110136348821) (lf 846777897163456660) (lf 122060556427466) (lf 3457321)) (node (lf 1302559) (lf 139100905971869) (lf 141302345474257) (lf 3482023)) (node (lf 1026919682362613922) (lf 125908377215173) (lf 8389533803) (lf 1572928)) (node (lf 846773498580123812) (lf 16040730831) (lf 8255135803) (lf 846773498580123812)))) (node (node (node (lf 11275534473) (lf 16040452263) (lf 1080978823360118984) (lf 141304157438144)) (node (lf 6789122479188201341064) (lf 1531963) (lf 123709890977997) (lf 3277119)) (node (lf 10625756950164884652056) (lf 105015844126878) (lf 128108474179749) (lf 3539325)) (node (lf 89464347826477860678565896) (lf 128107132035271) (lf 7584211023) (lf 119859653066816))) (node (node (lf 13825851550) (lf 132503030849705) (lf 120960574849172) (lf 3260685)) (node (lf 120407194820755) (lf 68723839311931) (lf 9298167940976811278492) (lf 3342673)) (node (lf 6644129827) (lf 141300197728417) (lf 860261) (lf 125354526933016)) (node (lf 10994520702001000833058) (lf 120410416439491) (lf 7584210993) (lf 131955623329876))) (node (node (lf 46732801187861) (lf 31339638579237) (lf 1794139) (lf 3162395)) (node (lf 6241361941) (lf 139101174472891) (lf 14967070879) (lf 3424613)) (node (lf 95119098552483) (lf 1613893) (lf 131957033566376) (lf 1474612)) (node (lf 3020251173) (lf 14832771277) (lf 811091) (lf 3020251173))) (node (node (lf 1252017190694215698) (lf 4362543157) (lf 120960977551514) (lf 3309867)) (node (lf 4228112411) (lf 9298023808194401632412) (lf 1153045214564941984) (lf 3252619)) (node (lf 2751782947) (lf 1026937276696404162) (lf 8389484621) (lf 1835104)) (node (lf 4228259887) (lf 14966972615) (lf 17181941980) (lf 4228259887)))) (node (node (node (lf 630813) (lf 35737416622121) (lf 5704933443) (lf 3195139)) (node (lf 828750302635278472) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3408193)) (node (lf 106113677893785) (lf 11806208975238511067168) (lf 127558718357668) (lf 3441023)) (node (lf 128104984289445) (lf 1044949476249747652) (lf 7449960495) (lf 131954281152576))) (node (node (lf 5570207763) (lf 132504104607917) (lf 120960574849172) (lf 3211535)) (node (lf 981871590655615122) (lf 68723570860077) (lf 6510338139) (lf 3277145)) (node (lf 11476983971) (lf 9445602264933595545760) (lf 860201) (lf 98967321215016)) (node (lf 129204361732267) (lf 981897982156300482) (lf 132507192074417) (lf 138553095848026))) (node (node (lf 99516071190675) (lf 11363446580124630417428) (lf 104576584825608357357961290) (lf 3211553)) (node (lf 12684861595) (lf 139100906021037) (lf 53332690051105) (lf 3457383)) (node (lf 125905692565667) (lf 112713432342723) (lf 7181459499) (lf 116560312827956)) (node (lf 368677) (lf 6376005711) (lf 25233784888) (lf 368677))) (node (node (lf 10671546515) (lf 35737953443865) (lf 51133398294605) (lf 3195187)) (node (lf 10805829783) (lf 4362592315) (lf 827491) (lf 3449251)) (node (lf 96218610196643) (lf 5302198343) (lf 7584129069) (lf 2064508)) (node (lf 7449468971) (lf 1712209) (lf 140754468700348) (lf 7449468971))))) (node (node (node (node (lf 141841429446674) (lf 11879702695) (lf 132505178595529) (lf 210014908956734)) (node (lf 88520954929301) (lf 106115288703129) (lf 68725987057749) (lf 3522869)) (node (lf 12819095703) (lf 11732417495893935505438) (lf 811075) (lf 3219847)) (node (lf 1384489) (lf 13893165251) (lf 13429734147099646853164) (lf 123157785346106))) (node (node (lf 13691617436) (lf 11216124826914795126824) (lf 1744981) (lf 3482023)) (node (lf 50031738707987) (lf 104466222637226) (lf 139103322218709) (lf 3211591)) (node (lf 1008894837821505688) (lf 106115691389089) (lf 1612349146718289990) (lf 1245208)) (node (lf 8560118009301034123428) (lf 1044949476249731208) (lf 132507192090831) (lf 128656283091016))) (node (node (lf 10403111059) (lf 3959857203) (lf 794709) (lf 3490067)) (node (lf 1946378261) (lf 68723839311917) (lf 12913153249393756454942) (lf 3211615)) (node (lf 55528894275619) (lf 4765294659) (lf 7584161833) (lf 116559507521576)) (node (lf 129204361715875) (lf 663629) (lf 1153054011731804336) (lf 128658162139236))) (node (node (lf 99516339658901) (lf 103366442524820) (lf 122610379350171) (lf 3309861)) (node (lf 12684861589) (lf 139101174472877) (lf 141302345490641) (lf 3342701)) (node (lf 125906229502117) (lf 125908377182403) (lf 130857655943338) (lf 131953475846196)) (node (lf 11879686309) (lf 14027448523) (lf 1007707) (lf 11879686309)))) (node (node (node (lf 13020446866) (lf 12819226795) (lf 132506252353741) (lf 141303419248833)) (node (lf 101715631349911) (lf 105565532881048) (lf 68725718556701) (lf 3522875)) (node (lf 1318945) (lf 105565935583390) (lf 6778806309) (lf 3441021)) (node (lf 89462576903014139050622984) (lf 7047028745) (lf 7584211051) (lf 138550948364346))) (node (node (lf 1433759) (lf 106114751783085) (lf 12544200348022960848916) (lf 3178765)) (node (lf 120407060603027) (lf 104466155389082) (lf 139103053717709) (lf 3244363)) (node (lf 6644080675) (lf 106115557171377) (lf 1612349146315407398) (lf 116558433779736)) (node (lf 8560118009301034107016) (lf 120410282221763) (lf 131957436039342) (lf 123159530176596))) (node (node (lf 46732801122323) (lf 3959840787) (lf 794649) (lf 3277077)) (node (lf 4093911069) (lf 106115557187765) (lf 15101321423) (lf 3514795)) (node (lf 55528894341157) (lf 13624713411) (lf 128108474212521) (lf 128654135607336)) (node (lf 1053937981860438178) (lf 13758980293) (lf 1153054011328954544) (lf 138554169589866))) (node (node (lf 810733705035423890) (lf 1515577) (lf 999920078253801626) (lf 3162411)) (node (lf 2214846491) (lf 7084401006900703232156) (lf 123709890896033) (lf 3359091)) (node (lf 1026919682631049378) (lf 125908377247941) (lf 8389484645) (lf 1638472)) (node (lf 1433647) (lf 13893198023) (lf 2072701) (lf 1433647)))) (node (node (node (lf 13423018121) (lf 16040583343) (lf 1080987069898670284) (lf 141303352131776)) (node (lf 720660063086346376) (lf 34638710399003) (lf 139103322218715) (lf 3309887)) (node (lf 106113677910169) (lf 1581121) (lf 15571132612) (lf 3359103)) (node (lf 97318121824421) (lf 128106595147913) (lf 7584210991) (lf 123158187999296))) (node (node (lf 1204243) (lf 132504104607919) (lf 14765695124) (lf 3293453)) (node (lf 120409073901723) (lf 33539064504365) (lf 9298154428528259072156) (lf 3277139)) (node (lf 87650737709102135901454371) (lf 106115288670369) (lf 7047258153) (lf 128653061865496)) (node (lf 10994736874783114616866) (lf 129206509461699) (lf 13577312605488242360368) (lf 138552693194836))) (node (node (lf 10182836931263069331474) (lf 33538661834789) (lf 52233044189211) (lf 3195163)) (node (lf 6241624093) (lf 103916399665325) (lf 1008928926708908190) (lf 3457381)) (node (lf 99517145063587) (lf 55531042021443) (lf 128108407095464) (lf 102266661453876)) (node (lf 368683) (lf 14832738501) (lf 811059) (lf 368683))) (node (node (lf 87421443301523) (lf 31339638497305) (lf 122060489179290) (lf 3178801)) (node (lf 6375596059) (lf 9298023808193998979228) (lf 9445746397716005126304) (lf 3375481)) (node (lf 3154452519) (lf 1026937276964839618) (lf 8389484589) (lf 1867876)) (node (lf 7449485359) (lf 16040714439) (lf 17181941948) (lf 7449485359)))) (node (node (node (lf 147339658756124) (lf 62126769446959) (lf 5704933395) (lf 3219847)) (node (lf 828750302635262088) (lf 94905178115550791936065562) (lf 121510733455517) (lf 3440961)) (node (lf 123705863938201) (lf 11806208974138999439392) (lf 15369535652) (lf 3473791)) (node (lf 128104447385737) (lf 936859236700815496) (lf 7449960527) (lf 138551351017536))) (node (node (lf 5570256915) (lf 132504104607913) (lf 14966907031) (lf 3244303)) (node (lf 981886983952629915) (lf 68723570860061) (lf 6510338127) (lf 3359067)) (node (lf 93469629776035) (lf 9445602264933595480224) (lf 7584161893) (lf 1376296)) (node (lf 102815948431523) (lf 1053955576194228418) (lf 141303419314385) (lf 125359358771296))) (node (node (lf 117108257235091) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 3277089)) (node (lf 14832345243) (lf 139100906021021) (lf 6510338129) (lf 3391851)) (node (lf 125906229436579) (lf 117111478853827) (lf 109412288176132714901618730) (lf 119858847760436)) (node (lf 499757) (lf 5302214727) (lf 1024123) (lf 499757))) (node (node (lf 86871620378770) (lf 4362543145) (lf 68725718605909) (lf 3375413)) (node (lf 14966595743) (lf 4362592303) (lf 7181475939) (lf 3473785)) (node (lf 95668787273890) (lf 1468216364308684866) (lf 8389533773) (lf 105565599039546)) (node (lf 4228243495) (lf 12396644407632502292552) (lf 8255168575) (lf 4228243495))))))
set_option maxRecDepth 524288 in
private def p2434473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4de37681368bb71bcc2ed46418dde176a212c6b70849094633e82508c7319ec12841378cc604da020c647008100b6321802c8c6b1904016401f8c72007a319c633003d188631a801e800f188400349438a7214c429e875102ca14ec41987a89283182c44a48f389fa23ca297c5050a5d24fe2ef860492230a1448848e9879e23a2139c11304e60c6a49ec3b90ad124ee201839e9043134c23646f18e1a1bc441049398b8e0fb42e74907920e1ed249bc013013d1b7e0b180268d071bf4341463d8e1a1b7a318c5df1256167c016863d0e0e18c42bb8575003d24d62cc87b2926706ec10c49318ac60f3c28b44f7881e13da497c1c3054d18ee31d802c925b11343d0492b891624a616585f0924f1304303405180a20b2c12d492581aa096a31bc01f0d9218da47ec8fd0f61187630e80069247072415346a58e0e1a92490c04501b601ca48fc13d054d2476009809c9237078c153491986d6148228dc1590a35245e20584f2922b1664301491383960a9a488c1650c89242e48587b4921f03ec06c8126921b15ac3d9490b8af21eda484c23f0b8d241e2b687b291ff1ed447f87b6920b0edc1a949038a9e145a2e6c60f08221732480c36b0a2d23fe2bc87b091fb15e43da48fb8c0a0c3e17e876c861b0c3c017830c91f31d2c3e1878704460bf418c48f7896212bc01344ad895612b401348f58046009417748f38a6a177436c852a91e309a413280e700e123be37885da91db08242e548eb848e1daa31dc7050c7523a61a783be91cf091c12c48e5839615a236ac6fd0da9238e2dc856291c3059428f48df8bca181246ec28b0671236e417860291b3235430348d7916e180a423c66d108e177246ac82f0bb91bae37686ea91a7152c3f148d185fa1812467c2b3048e096a31fc63f005923362a585ce8d9b1b3c36646a1801602e435048cb8bc60aec2f8466d8bc619b2464c58b0b95231e2eb8528918b16bc2b148c3910e17c2460c8870c0522fe218839e8b1b163428285269013012c40448bd80ca09aa45dc28d00d60a4a45cc14d0a2522ce2f288b2916f1c7436dc6fd0db522d615885f09167163c30148b1856217ea350c3bf08ed18a631486a0915f166429348ad8b3214a2455c58b0a5122a623c843a914f12742fa461d8e0e18723fec7fd0059229613a824705660962317c62f003d186e12586198c361862451c2c50be1014e029825a85e70d3c1e7837685e30bcc01082f09143182c425c5f710960ba241ac40f0b9d0ba61748834913f0f4c28b489d913a12ac2fa489d8bea17dc2568834913720541de489987ae0dc244bc3d706ed22562fa85f705ce202a449c0fd020e0cfa405c4a31015224614581230139223e172826690f7133c27846878d0e21ec2ee488d82b2146238bc17d035518ae38b85450c561bdc2ee488b86ce145a21ec4a706da10f2444c1eb004d221e4168708910b0ac42fb4695805a0c1c32086e90d29220e17585f6910312742fd483782ca20da43fc28510b120fe142883e90fb129c2fe487b8c521c0a322c2cf04c9188e01686230c8921e615d829c90ef0d341c448758b46180a439c2db0bf521c641686d090df009c1b7851e8fdb1fb4341486d8b2213f4293486b89fa1644299852890d3084c01a46818e1a1a02433c4110aa2173a369c70d0da520c63f48591106114be2cc852e8df70da421946258c4a1bea33bc6770cab1c1432a48658df61bf434f4863894e17d2430c60707ca181242fc02d015618f432bc7070cad2176417860690b716543014859847e0d0242bc1650a9e146242ac6090be9214e1b780268cdb0ad42f846278c4e19b2428c5db0cfe1c64377484f899211c2426c3630865212e25785f4909317c4423c6f90e171c343854845897a181a421c41109f121060b28518907f08fc1a1483d85660a6a41dc49308e120e63148686906f153428c483585ce009a35cc70d0d7120ce1b6852090631814417c6f7105b1c6438b46d98db21bda415c47b0be120a61be85268cd31bd4334482785361a263158688904b152c1b683a69047134427c46a98dea1aa2410c5050bb5207e1bd85269007200c340481d848e0aec12c46d98e321b6240dc3d7004d20660328436902f0b84013481587a217d2409c4ff0abd200640085e50f8120460dd82aa900f1b4c401c70d0df11b7637686dc9003177c3e28803100e07240e581c30bce20043dc83bb07720ecc0078035004e02e42518810901b18bc40648118552042c238480f817211c236bc6270dad20362be801e9007201c0e481c31006177c2f387c50f7202dc0588035004e158c25083f908d9200e40381c3100611d42ef87c5101a128c013480d894211d2405c4a1004d201e4038569055a20062ef87c505be2002403c80701ba20042b4480986aa10e2403c2a70aca040c10b8035100b0fcc2b448038bce1ee2400c5df0bce1f143dc82dd0fff0ecc01347fd8c7a187e00f861f0c611fee2c685288ff315ac3e046198c32001a3fbc3bb0ad11fd6003801f0c321c1431747f385ba17ea1dac2cf05510e061c083b506a51fc6003802d0c3a1c1c31e47ef8c7a00b23f6c6250e1d1fae1a785628fd314e42ee47e786ce147a3f2c53f0bb91f8e1b685168fc301ac21c47df8a721d9a3eec2750ed91f6e3b687d984fe1cfa3ebc5390f691f563b682750ea91f4e29a85390f91) (q (ReplayFast.packedGroup 6 0x8724c6c4bf0982091c15d88cb0912209c30f86370fde1b944c686050e3a1c6c3418663084a0a724c6c247057616840fe85970536161c34686830d7d209e12388269303115413c875f048e0aec37c86f70e161a04331882d119624ac14e86070912130421248518e7e03142ef896904f2063a342c55d036d063e0c78631902a1c3a0c7c815089e063a292c36d08650e3e1b38432831f1c7434688cb09120aec4958303060a1154123838f09b6180c318818f053e075c30f86370fde19d43728595036e161c09a88510d7d063e3018303060a091c15d84250d0a19fc3138641130205240ed88750c7e18b4292818e9303187c43a87ee884b091c15b825b0c4200ec32d80aa871f1c7434688cb09120aec4958303060a091c26d86030c620e3c14f81d70c6e188433a81b700020014212438f86060c1401f80ab0cb621d431a418f8322063c1c78010904f0adc0eb88270cfd25a62238774826f06dc14f40c5826e03143b48981114e1d7247cc5910ecd202628185010c39031609b80c50f8a202445387ae910b16643e048398c461b2c26348098e9622543cb827105660bf441c88a5110a1c7439086250c522022442c5e90e9622543cb82fd0c0a162c15982710d0e1efc14a85f50bee202c0f484490f46221434f88f90a96171a41cc8390e0625a42ee441f8f86163c3e0441d883a107c30e40c5888e0312100c1f7040206424c5c79b0b1e1e724c4c1c10ac9261e02a825a818b17a409b80c50ef9261612d80c70539260e227873a92ff0f142af49618d6e1592062c8a70189217e0a684fd0b4a25fa062c74704f2258426084bf0ebe17d437c870310161a043318629018a1e4c17385f6818b091c17e82b301891a1e0a685430d0e239a10ec1fd10bd031612d829d063209cc18d803b018a087402c864d0c7d25861238455112a1e4c17e82b304e22584303464387e223a213ec643053904de09b827d0eba2606223876084fb09f43ba49698a7a1d2a442c74b102b18943af46438c861c8213ec1370bd209f425e84470f591ef613c82b7848e0ada13ec44704f910ae12e85d50856144a13ec27d04f21edc3af86f7105a180c2c5881512691d7e29e85dc8e93107420f861884fb111c3a34137826e1d243e2874b0f7e1d8413c85430bba1be4340827d10961e5a3a4c1370bd21d2439e87630ed21d7c25e884b0eb2150c3dd44238846001a3ddc2fd04fe23623a4c1370bd2091c3a482790f7a1f2c3dd84bd10961e6417e82b30c0e1c7439086830c4a18a412c880992d217723dec2790a86177437c868104fa202425e87bd10961e52404c14d04f2091c2a185dd0df21a0412c86f7105a181c14b888510121ef24bfc5130fde0f2430f48098d020974025867b086e202423c85d508bd22160a682790d02221412c497d8b12007c3734749826e17a43a9874d0e9212f4425874305fa181c38e862512a625ee29a85dc92f308a40ca489f8a921e92404c6d30d02144c404825c826f17a444f89790f8a1d2c3dc876112c609e426184c5026e1f024bcc89f097a1dca09bc53d0bba1be409b86fe8a17142c0d9c4210cf904de36e82470a0a19f4211842112e614a42ce863f000e06cc0a1813692e705dc0ba87f092db15242ee489f8bd2227c3e2874b0ec2258c13c87c10a7a166446dc8db0bb9227e2f4889f0ed21d4c13c853d0bba1bdc41686030b221f44469896b889a1eaa44fc5e9113e1cf44b187650a7a1664301895b8e3a18944ba489f8bd225b444f871d0c4a1f8c477853d12d5227e303860312b60bf42c585990b8a171c4b9823d113d25b64b6871d0c4a25de298897592a217724b6c5e90c0e256c17e854b089a25b24b9c9630f3525c64528969831a0c6244fc8f7113e25a24b7c223063125b6425879092d7177413c88ee92d30ba42fe42b7856e259e0a4825892c7258c4b2c8f70be9258e2fb81eb03ca147c2b2856906ce0fcc44d495b8c0e180c17e895a902b158c2fa85f7102a03ac25949618e3a1c6c39086830cc618a412d829d04e60c6c062803b01de02ac02c895f8c9a19624aec5050b3219f438d860292b71644425879c92b30c1418187fc92af091c33e49558ad61f424a9c95304fe09d439e49538e8609e43ac49518e7e09e43aa427d856609f24a7c5e90bce1e124a6c1bd0acd252e1f583f50749252603682e304cd251e39f82830e4d25163bc856f0eed23be3a5844d0e8922ce07f8126915b084410a813e913b072c2b2486d87e2158a38cc50511591c363b5830f0c0d1c1e3bd88b30ef11c1608280ba8deb1bd43e6856f0f911bf637e844d08a21cca37ec7a3089e1cb237ac56d0af21f1a379c7bf089e1cd2377c43901d210ca376c5e10bc61e12374c2430dc707842b246cf804602ea364c51f0d6f04ec35b46c18a8e177235fc14d10391aee134826703d605aa13ec24704e2053412c4113822609f418f46b783c605a2356c60d11391a66299886c803f1a6400f402d8d9200b2330c6c90cc1194636486508c6b1ba431a46218dd21882003c6f5000d1a8e37a86ba8ccb1bd433246538dea194a326c6f50c9918b637a862c84a31c1c128468f8e0e1b8a345c7070d5919c638386708c971c1c32546398e0a18e2337c7050cdd176e37e85da8cfb1c34477467b8e1a1b02331c70d0d15190638c86408c8f1c6435f46438d461a3a020c6cf0081) (ReplayFast.packedGroup 6 0x187c4f049e5850e19124f1c10100fd27861f189df81f21fba4eec437087203ac42949db8a9e276600983a28ff714143fd48258a2a0f62378c5430bb91b1626188748d0f1bc415d86870d8a2094460c4490edd209618782790de21b04412870f0d0620740a08998904b2614360860f0822232c23c84fb0246005441246c58d8a0c3a412c60f0bd210442a583a706d617142e7858b047a009c09084fb09f211e425d88c111951b1637882bb0d8a1a1e3bb82790d0d1b1636089850de21dc4412876f04f225b437c870b0d021b12412c54b0822183c41280150246173c27d89d7847a275625484a5004d274e228876e90f7102443d49bd846e00d244dc29106751e8622887a09007130c30146f18d8226144de88030efa09e4158844b0d0e0bf437886090f321cd417382e9024612b43cac40f09f51bc6304824704f20bf42f4829510aa12ac24b80eb05d21e54177841b03ca07ac29e85dd0df21bc43cd851f0ad215941f9834f113527462258734939f08f419f49cd8836117a4e5c04300dd26f63b886c1130a1df4431c60910c526be11e85ca904b1044412487d8c1221f2401c8030ef926ae30489bc900718242fb46c180a61cfa212c80304b5075609681d5036d04be09781528287013c00341378a0e176a029c05313561dec15d85e9048e09e436086f90dee1c2c3408663105a232c2c08259135a15fc2b68143135e0ae412382bb0bd218bc212866f08ae04da4e4c483090a25624e3c0a7014601624dfc6250bb926de09184f48cc30e441a68372818f124c21b40538bd2261426c80530ea226dc3a1895305fa26bc15982470e3a1c6c39086830c4a198c31488a504b61f9414d829d063604b40ea80c701de020c0a981150cc2199a4dbc053136e1d4a0fec6b307fd014e02989bf03f927163d284490f61270e3b789c188921dc24d9c7a708921eca4d6c5e9060625c62cb860490cb11243da42b7894e10da029c985137e09e402987d10f3e26b417e88651365014e13c805304f217a415b82790bd21e7417e87bb0c0e1c74390868312e126fe4db877c937b125c2fa49b78d5a2612020c41b048e013c0538040935726ac3bd49b5892e132427a49ab8bd209e415bc6c10dee20b44d541fd84f226dc4da82790bd2091c3ce87a905fa0acc2a485dd0df21bdc3408663105a0adc452825b053a0a6c4308605028603dc01d80c703fa00b431a87ef0c3a19d432d81b70a1602aa4dbc2790bd20a544db86c10dee26ee416870c937311443c849b78bd21e743d485490f75014e02989b5861e17a42c886050e3a189436049b3856625ba4d8c4a70a4910f624b85fa80a717a412384d90f3a09e417e82b300a614f42ee86f90dee1c0c3408663105a18a412d829d05362184302831b019a03dc0fe865e80a709e43ce82b30d0e1f24123853d0bba1be4340825b00a6012c21e87b492e318a44b849af8b2218124b8c9710f3926b63e882790d8126462c8879c931b122c15f85f0930b03143aa49818a1205d429448ef886601d61a783cf06e500e601c8074832707d40c94685893a10da32fc65f022904d609a868491631a0c12d44258c6e19d415d824708491fb62bc87be84ef1fb4465405384ee014a40ac7ed04b5109640e84251029209e2bc8734902b0a7c0a181b68f5b15e43d2463185fa181a288c3e9082d063e458846c818b1dd44a880c5088e063c38e86830c4a20742ee81410a2214c4318874711de20cc3a64631831e205438e418f8e7e031422385e9104e063c4c689810f59063e2f48631088e063a413c0c5132212f43b984270bd2063c4c284270bd2063c4134991884e0aec34385e9048e181c0c7877308f6232c38786831322096a4d2c51f0d6e15a2062c73f018a1c7431289a492e30acc4b849a584f21d7a062c775018a1df2458c10508e9197e31a865e818b17a44588607018a26942f489ab8b22180a4d4c0db008a01ba4d3c76d0c161dea458c99d0efa12f439f82790ebe091c37c86810ee6127421b804b1162096a4d2c77b0c160c3a15cc247057126764d08774924b162c4ce42b9857224924d1c3cb0c3d26862238770933f050c12e499d8362159215ec2bd03ae0a6a4cdc44f0e49031606287549333152c28c4997879a104a062c73f04f21cfc06287748d8b0aec123825b00961b1210ec5310a31031610e80c50c62091c15d877308f6232c387868304b61afc4c8c04b132126561b684389327039404f4991889a1ddc21c836d0edd263623d84bd1196221c30348518b221ed2318c4470f5a11ec31888ca8d8b232c23c843689b713f429b8512884b03d4212421d843a1dd2248c4910c421b1210ec96908aa03142ef8851131a254412382bb130a0874303871d0e361a0c385866311ce096c465829d05360754096803b091218cc31b86210cca19d432d8153015615bc01481b6843b261412382bb098212fc26d870f0e121a0c344882d04b60a7414d8605007608724c6c5df04f226324c7c13f005e060a4c6c827130b091c15d8984904f115412382bb131a091c15d88cb0912209c26d86070e3a1c6c341866304b60a74319803b0c9a113c02c498d8e1e1c243418689105a096c14e86070076130405586590c9a263402c44db89b6232a4c2c92b0e1e1c2434186891309263625f84c1048e0aec4c6870f0e121a0c344882d04b60a7414d8605009a))) (q (ReplayFast.packedGroup 6 0x121c3df4b2584ca09ac144807096471ec43d9856b0f692a9e553876696431e4c225872a963f239458ec6f512a92aae3b38aab0ec92c6e05884711633135401a4b17820e04041574b1584260c4a554c60f15511b6629a8a690db21772589c165050a09b22cec1770b3a14a23cac60f0f292c461e983d709f52c3e4fc88e908e908162e585c5040a07842a6824087430d741d08b0d879a0d4a506c02705c62832585c1c10ad12c261eb82e2960f1f84035843707ae23dc4f98b0582c209b2581c07b00692c062b5877a95ff1f843b84afd8ef62bee2bc877c92df09fc4b74af98ade1de257bc9450ef92bd611981a48e5b112c224872c95e70b1418d4af1899e1052577c3f90216085c01a4aed8cca18ca575c02706de10ca478c8f100e200840b54ae98f4a1eac2b787a695cf079c1214ae593aa10da571c1670a3d2b861c284448b4316a411a85c88b3f16842cf4a0d80ce099a40bc5c103d90b8e17188168fff11c423680b10ffd268e16285df0d3e1c3c38e8a0d0636228c0ed8a2b01a2268a56fc2dd125d297639382810ed927b627d89ed09e127262fb85f5095e27ca46bc59911ae1c624d6c15704c9200e2f686f90dee1c2c41689ad14ba27242ca880293930c142c085ed139218ec51c4a5d8dee20b44d686f90e1616042f6860710c2131431d87ef14ba28e256ec1c700692b6e2fd83230be9281e2828a0695b313cc2df84f495af0ab408180bc95ab0b4c168802695a717ec568c2df159f0b740134acd8bee0b7447b48bb84ca22ec1354a358c1228d2525c1df14952b2e05e802702060b740df82a6959309bc1348950958f169c562c5a900692b0e2b18569042220ae2d380348ddb1154376882a958314d429e874c859b077c16640d384b2097428980d3079218ca0a7c14f03be096255fc49f0936009a55ec26902ae003a55dc2750fd1281e50387e882df07ac0b74ab983d603ac17a465d8c96197255bc5f5156a17dc16d894e839b15a42b1821103992ad625089f30bed2ace1f7835107792a660808a98956305040f64aaf83861592556c5990ec926362a8898c955715ac3b14aa9824613e2553c56d0ec91a46231845d01ee1a42552c23d0685265e1f38996954726143ab4a978b522a5a274c4e90b950fd61fa88689543221c1604a9f8f3a15e43cc4a9d8f1205343a04a9b8f1a15e43c44a99808e02ea54bc5790ecd2a561f383cd082d2a4e179847708da037c1eb84b89523083c2b24a8f87460e941e98376951b2a243bb4a8b802606ba4c6c0130359257610a803492ab25543e5468784a61a1a029c18700a5031612980c48b5b036c01345ab8b5600cc2d64687830e1a1a360c2530d810af62f182bc91f717944ae46318bd223ea160c5e90c6109c613882c08bd7178c4c6450b8bd6142a436c3f910d922be28288ae8d8b179c362413583ae04d2531c3ef14c51fd609d87f493c7011c4f143e987460fa41d34a898af21dea4aac9550f9d2a1e02f8048950b05a428f45f985aa17e2541c6170be92a061258058809b013412e4a6192e22982037c00900dd216e25f885a94ff12fc43a4a7d80d629ee144826894f30594142826494ef04ec0b5481f903e0e7a53ac06b04d529ce004807283eb0c6c18f81f5044d29c62d2893f03fe29a2537c00b00dd29b6461860494d7076c0ef831e94d313f42944a6784fe1bc2532c6150b95298e1a8838894c3165c2db4a5f81a20c6a52ec4850906187a52dc2c914b3123c2f84a57813e0274021807294ab057c1354a5380e209aa528c3bb08d9293e2f482fd10b9293641788de9497076c18c4a4981720ab2523c2b104c1286650c831a948b02e423a48b7916e18120bfc91f02fd267e124899e948701ac21b4a4185b60a9a51fc0e91132002c0384a3d84ca28ee16b82d9004d25c60fa8970947317c42bf82bf0c5d28de15482af01d6079401344238842108a51ac5f5095a28ce16e85f6946310442784a2f8ef215b43bd4a2d8c1608fc2e74a2b8c0a218407881f70fdd28a6208860f09f51b9e00f86e70b0d27e64fc8470944f03ac06f82aa93bf0f3c1de48bf81ba02ea259c0e9117e12ca3fac1e303990f76070833e84030394093419187ba277a0a2c4fd028a052c4b987ef0322076c30f414b82ee08042944145829605143fa481d828e092412e427784ee2072512c4c50c0d288e19e83390b821842510c59911bd287e10d85c8943b162c2b24a1b86021ff2079c3f90ac503c607880f30c0d2866385869c942f092c33e41f383fe07cc18c4a1585b609aa4b3c47f0bc217c2160c2c112cd0766160825903b20c62509c66502a528461f18526941f085c1894a0d858a0c624c3c2c3130d282e2c788de9413181c43088388b3f167c31d4691807602a2190c269064209aa166c6210d220b32503c6410ded281616782a6940717a41828926819f0c740678318940307242b248d18bd223424ffc5df1145140e08581050555140628085030c3127f6018838881fb027c04d80fd025114461d18511074d0d661ac83570fe927ee320870893f30fc423a49f781fe04a24fac06b04cd27ce17582ed004d206e2fb85f505d60bb440d48898bee17d428c80eb1111259616e896483f30aa40f282ae836b03ec279413183f204c40da49f18446151c2db49ef8bae09624f6c0ff024927ae400878693d3140c124867c93cf) (q (ReplayFast.packedGroup 6 0x2cc45bf8311157e00d410b820f135e0c8c40b814117290c46188861511db085c47647ed8fda1f124aac32507ae19841f7849f11b3235c22288e9020e2cea46bc445153211da27fc031020623a423b43ef864a0f5c1aa82f3112e002c1f784ff08ee042c5bb880b0a6212ec5988209041e2d1c17c830d05d207b40a086070deb2e3c38e44ff864a0f5c1bc839b06aa2e940c4c9f509760be429886f50f961f3c4aa84ff0aa21d4c46b88d903122d5a37ac4bb05f214c426484b901d2039446c86f504de154404f8946974b0c9444b82f300162dae1f78476969b15bc3a743ef81be040c05d432587de0c945d28b4d15222ebc1b38b6b176a2eaa5d8c3cf0ad12ebe1928b4d15222e941f78bb102162ebc1b08bb4975f2ec4085832515222e745d74ba3947609aa5a6cb4d16d62e945d88ba3064a0fbc5d9835f176b0fc40074bb380ea11d4152856897632e9419283ef14a22eae407800e969b2e9419283ef05e62d34522846d17562ebe2b18bad87f200d25d5c2170fd6003a5d4ca9106292e9e085831496db2e745b68370974b2e8c5b5831496fb2df42384ba395220c925d0c25b0ead2e565c7871d16c2181a5c7c6d50a261dda5b6c02503992b6e10b8562917b2c3c237c0b9001d0c961f783250a2a11bc45e8b8f16ee203c5c4846c917b00cc107820911d2291423a800f054202c41b28b9487e300d41f88a4488df0c3456d832516da0dbc1b68367061a2e3c28a83ef05f214c418a82130412003c45e846f097621744ba85dd04de10dc0d2805f002d11be2378b6c917b0b8c45e446f971e0c5401988e908dd241e2f88487120d2db65c78315006623a418683250a2a0be423684750d9e0c845b6485d93ea21725b6cb6d09922e7e5178b7296db12ec4fa85310a9a2db25cec3cf069e0dc25cdc5910f192e66171826a972f254c2ee4b9583da009a5c9c78f0d821da25c8c56d0f392e3e01888e916992e3612382b305392e16510879a864b0fbc5b58b85161e02e45c4846d064a2e2e1848b76864b0c945c283ef161e02e45c4846d054217ec5b58313141e00cc104800f06be13245bf86150b96154a5c4c34f001d2e1e36786848123024421b4a9d953a1d5a237cb7d08dd2e161928b6b086e2e0e3678b0e97030a241334b7f87320f4c2094b7d8d9e10da5bcc2d50bf52d4e0b681ec864b2de419282f3042e0c24104847508da0a842fd8b7116a62c7246cc9f511b10c961928b7896f71e2c3c4856b0f192de61798b4d104200d25bbc4d300690c96192830d112a0c8c2fd4b75917e17ea5aac0dd15312d1e2f485e50f150c96179847508da0c9458e46cf808a2d12192c02f0d9e082410b8b710b9615444fa8b5516b60c8c1928985168e1d5a5b9c7b7088e1f12367c37506f2002c3674b7187320f4c1bc4b6f96b21ec2192cb3105f20d54298855707320c94132814116ae1dda5b3c3d30b952d26011802505e921c61c8834d06e90fbe1f78b6b006a2d245778a9110e12bbe28a8b669563056c0f6487196922bbc58782a10bf60fbc474846d097602c45b58035061208241078217001a0be42988b6f14862c745b8853106aa0da42a88027156221c25b8c37307a62d4a5b7c9f510ba2d725a4c3ef16d62d2401a4b6d92b6181a5b5c10b020611c25a4ca9115de00bc5a44b698aa22c725a4c00916912d2e40086fc96932d245874aef87de00345a58aef0a2a2d9c01a80b7021611bc47483b303960dc42b2854b0b5d2d9e1098b4f838a04fa577cb4b07de00341aa837705e60dd401283d3073611b4085803504120c240e2886915de21cc09f81710aa22d3a5aeca5d0bb92d3e26484750c2e0a842fe4aef91ca2cc425d82f90a6227d457785511646181c38e86250bba111c13781a5099205045ab87be95df2bbc5aa4b4b87de2d3c1c88b5d0a2a2d2c4748a91006a042c5b2ca91006a2d8e083844496c3177c2f4878e96bf1e0c22587289523085c5484b4b96962d840858b5e96c311bc0568b5f806a21a4107813e96bb00341bb82f300462d2a5adc60f0b952d6622387be96af12ec28986d1105a181a5aac55516a7172c5a8c4c90c292d3e006837100460f3c5a5cb4b169b042c081846e9697002405d847496932d1421b4b47818a1e3c3c4856f0f152d1606d80ba968726143c74879848e21e25a0c09b013a03840394b3f8a0a14a21f7c3ef167b00c459dc03306292ce617485fa964f260c3e24b15964e1ec21f7c033162a27e415283ef0a2a15345944b3796622cd6289856f0eca05343a743ef89a60fba4fac5df0bca1f3a192c329064a172a400c28713e90fbe58a880113f20a84152800d0a6211b41d683ef07720dcc2a88b3690e32cc44a98b350f9621c43e74b3596622cd259bc5fb06aa00cc018800905f2111421b807f030601ac09f877d02822cda438c51310e2288259bcb3112a22cd62ee86f90dee1b4c4168513127e2cb62cc87c69003134c59682f3104109ce37b8703105a18a430385e510021e6c3b282730e6d29961208a64966313f428287c69653060c09f4b1580622ca428a8b3113f20db41b782a5054202c409f8027162a07b4599c2390ab12cc62698b2d16512cbe47285ab07f52cb628a8033001a11b423883ad054a0dc409f854f03052ca64fc82a1165a0ee45944b2d93f20a842fd8b1e965717ec2fa82d50c2d2ca62fd8b1c964f) (ReplayFast.packedGroup 6 0x2d423b810982120122371c6150dc52f5e30a8ac70dc71b8c2e54bd197a22f565d38551079e0dd45e9cbbd086d2efe0c783b3005e02b42388109099a01245da8a64815b02b405a8bbe97a3155c1c88bc7031e0bcc21b84d508e2036c5e7ca9908892f1e0e88ac703a2155c5e68369086e2ef41dc8bc6979b0bcc2b14bcb930a1e3c4a985df11b52f264c287890e822a744a988078bba201c26d4bc78aca2b745e281bd00692f160138bc380c6003a5e0c06d00ca2efe5da8026977b11b45db8474977711c42d68045176b262400748eb91d61d52195c28701390c960a6873e83a32bdc27f832b176a2ee41bb802505e611d40118705001207442a881890302041426980350bea16e41924bb9961e1a145dbc1050d9d2ed657b84ff065601d41b9837508ea008c38280450d092ece4a385dc975b1e042268786974b0e64278432b88da0cac1794b9f80ea0dcc1eb846c97171e3c17e879e96cb16644684b338f160bf43cd4a87829a1da227fc49d112d13962498896865711b45be803111d10c962e0821886471ecc22387c0862316442cc87cc854b132c1fd418986220c94191834f16ca13fc0c4851509ca202c24b82dd0bee2d3401a8a870c2e0cac0f682a509a611da543c32306222d9427f81890a2a0c94272880b05ba2d3401a834d069e134c54344e5864606241b383610a2a0c445b284ff069e0c941eb84e5173e12645998026969b083c10481ec9667132423b82a5054207b41048b3306251b463d9844b0e6d13960c4851506220c8c5b284ff069a0d3c19283d70da2126401384e5150f11dc15282a103da170c54346d183120c941eb831106460d3c5b284ff06ce12e4058847717161b420c4c31106462d941928189169a127458e4b65869e15a454887eb054a11dc0858bac969b0c945b8818906460d341a7831109fe2d342d58b65061200d426983fa96cb202c16e8b57892e185c2fb4b4d963a0626191818906be0c942498aef8ede21b622687748da318545d2831283130c8c1a78311064a062440586d10daf070c2b446d183120c44192880b092e0f5c1bc855106460d341aa894105ba14c443682f9041e08240f6814116621ddc28986d10dae20b437f8b57170a299c415c4470e95062619283d706f20c44191834f069a2dc42a883550a620624549847709320a9401387f710552a1e40b81ed11da16f44fec3fb006920ae15082a510562aa45b5482b96620be44368777041207b40a085130da21b5c41686ff170a1df45338b4c83130c8c19283d706f20e6c1aa810b03122a4441587ea86470c4419283d70646124c218849d157e2d945d38611176614541b68a5715de27f418582d1047207b415281bf030a2a1c14586fc950f0d0c0d28201011a2a1c0074aef86220c941eb803315de003c05c804908821a825d9c32506460f5c5b28ba70622127455f8a5716392e9e2a6855106e52d965b28323174e0db42ac44ff821613fa5d3c55516cb0c941918abf08620c441eb82f90a622d9428a8ba3174e0b4411e81ed03862ebe4ba8bab8dee2ea64168a210ef12e9e1928323093a2d941b684930c2a2e944fec86d13fa0c4a5d2c03316fe23b25b2c3250646127455f843106220f5c1aa85310cc22d94184830b05a208f45d2877d174e070c49e8b52974f25d43bb8b378df21b4c59b4ba5957e0b445d1880103c60ab42338b6b93c611125b2c32507ae0dcc1cc866106461274249861511da21b6189810702161112191c32506220f5c2988897113214541cd83910732153c2a5886d0932009c1918a579522070c2b2856914670ee42d74323892e126423c82f913ea0c8c3be897514661bdc4168b570c0e12ec19388950246295a44ac44b0e4d0c8e24b8a3b147a2e5413583270c260c8c149486d90da2dac548889516ca0ee42b482a508ed2dae17c89750dee20b43ba844716ad28ce4ba86f90dee1c2c4168aa711462e12436c3d712da28f425c881b0652185a417ca3310150c8e04984f886230c941888a91064620bc4368b63821600d2191c31115222e9c191489588ca158c1fc85ae86470c441918a91064a22541b68b3d062a041c46cc3890889225644c839116c60c52417c00b07762daa272c4cb09ca138c476803486230c8c46c810b064a14541eb889511b21324191831106ce0d8417c8ba5105e15345cf4ba5864a0c8c188836707ae236426484b90a2a25b242ec499004d0c46192885d092612744fa8abf08620c8c1b688d9021612ec28a847905f2134c5bf83110ab20c3418a8239041e07b415886070e361c2c2f883218f5611343e2431182160be42a68311064220ba42ec8d902160c94191851507ae22642a7885d112b202c1868315112a0ba4195820f03d9217625d82f90a622e5442e8974972b13244b684b891b30c9446c800b069e2daa5abca210f6525b607480eb04d52366191832516ae127c1b68b3d07122362417c9f5130a1e2c3a087570f02166413c8605105e25b25abc32511320e445ab84a311b10c9e193832909f12d5e5ab849911b12d5e1eb84b901be11140838477062a00cc4744b3b827e003a56dc7830d821d724aaca9b0f1d24f60e0893d00690fbe15d82b50eb10c8e191832507de042c2328adb06290fbe191832507ae1984222810717510c8e19283ef093a2c74298835505f20c941f7849d12aa12ec249810b09a6)))) (q (q (ReplayFast.packedGroup 6 0xfbc3ab89ff0efd023e1cc839107ae2e54222896d04d212e4149808f09f102d61f783dd0ead011e03b80470bea17ec05a80c706de27cc1748617161f153403140c7818e24b205ac0b500ee011c2fa85fb018e2d545878bb908da23a40188b8696ab2e745f04b4992a6288c2ee87030c521dac36087590e7a0bf44b740bb8c621daa05ac077008e17d42fd80c71692153405d836f10420ba41c480b4969317d42fd80c70a2a15642dc88e30aca2e740f2886f01ce1a12063c39106d6152c17480b59032185a023c077008e02d45aa854b0a9a2eec0638b4900c52eee03b8b550a962e745d2cbe1125b1dd4223892c96cb1e1c5b28796974312ec27a4b9b81a20c7a5c1c59906452db6303859916652d560238b00818f2e0c0634b4994861bf2580ca2f0ef90cae091832a958b0c4446d4a238f1a1b043b34a1d8f161b043b242f1841a07b205ac047016907465ec8602816b00c4474818e808f02d40e882f1008d02d603b81d106de011c2a68515016a02b45f140b5805e060c0c7856117c602d459d490f88820122178c821158a10dc5ee803483a301dc023854b173a2db42b185690b4e063c56e41a18d821d52031c9850ed5011e17880770a2a011c05d836f1042018a07fca2303420cfa031cbe5160200d421b8bc700c62f740138561041607b2023c821031201dc28a82f10a9e243c50e861106d603fc0238441160200d45e3846b00921ba401381d100b603841488a228dd306f4117c22f03d903fe018802f17a216bc374833f01fe11c250ec4c91652011e0238076921f243c410c3b91041243e03b836b0a62153c50e8be505e2145402384bb121e26145cd8bca921f0994135829300ce01740138035037a243a023c36b17ca0e4428a8471088a011c5804a1d8c262e92079c3b901e527e630984c909e122fe4c28bac85e301dc28a82f101760dbc45f8bbb0dfa10dc5f284d300be2c0245fcb290712206205dcb9d06e22db42b18569178e008c00480bb006216ba178c2f100ee0e445d0881989922d5217ac02700da2b92178cb4900ee145417a837105e22d245f28819117e27e458042f5969201dc28a85310722153c5f28b5509a612ec1788b01088200d45e3846b0092039c02e82f517b6079450e4bdb928e2f6a5aac47116aa11125f2c03117a22f8e26a8470974b13245d24ba186da153c1b582e315b72b6c4c284470f0d2df659484cd17a211c2594c3b9099611b2580c90f15ba003a487c56512ba2cea382c29b01ea02aa0edc1db0b6d06de14f829d03f606da27fc5e316510f76162877e812b0a3404a439b81ce0f720e8c061173102be057800e836b0cec19f828b121d0546576815080ef074427f8077073600c40c788e9076601d42fd82e9073217d430b84cd036a11c2212c4250bb90e6e0e884ff00ee14c4580870517c617ec5be82b10976132c063804b177a039c1d98075004e27cc1cd81e903d607942aa85650b1625740d2826f0bba236c37c85d30bd21a045d04be38e0a074427f82f317c3132423647059602074427f80770aa61c141b48bdf8bea2ce430b4bc18086003a382c4ff05e61c142364b9f85261aea580c07709cb1ddc239cb010ef102ee05d8add07f211ca0e8c1d109ca2f042668b9f08e20e640da4bc183a213245e04afd95fa1dda5eecbc707661b8c2b281bd17892f1e2b182110ad12f060e884e508da2df41794a9b84f61c9a0e8ca9b09aa01dc5e08bc70aa62a6c30881d097b316443bd4a978faa17720e8c4d3006a1c141b481890a62074421b8abf08ca06f42b441d189a600d454b8021097606f42b2858b042a2f64007805f03a22f6e5b088da97af06f45e4800e952f009c034806d01ce018c070804b006a23ac00786e3041622b419f814114ba2d7437c868104ba1da454b87628e0b225c1bb82f30046009423a8705001207325e4c17d027d2a6e03b8bc1178e18442a98a9306d20e440c48531177611e424f8431157e235c22283b915362f5c01a81bd0aca08545ec800f00f22f245934bd982aa04fa5e4cbc90de52f5e017807d0b5e2ed25e4c035024e08b45e486f90bba2d74137834095370584135826917320ac40f2828916ba159437c86f70b161c2c4168a9b17ab18c43c74bd1805e16bc0564bbb88da0ee421b8b7d17762f3601785ae97931c2c2bc8bc8953717c42f18a9a97931e344658766978f01dc2aa4bc180ee2c72403c16104c9074613788b314ba08cc1a0407780ee13fc0e88ba70aa20f3c1ba8bbd0d0907460e8855700ee13fc2fa89410bf616e45e683690d0a27cc07382ef03ca1592100c8d50c6101de0e8818906aa14c403b8bc107ae225c2188abf09ca19845d3823d100e0b8c1008bc70b720cfc44980ff08892f1e0568989001e01f4024420187ae0b8c44b8abf047a13940e88189178e16e419f833b050e08025e3c3d7112e2afc218856503c62e625e0c07703a20d542988bc7031e0ecc1798075174e2f042de856117a2201c5e4843697a3046c5144bc980da019417180271562003a5e0c1d1178e063c1d98ba705e60d5429880ad08e210dc2668bc1100f26143c48741153a1d5c13c8806978f2f545e34b2985760a7a371cadd0ac901de0e883550a622f441eb889708622afc2728373174e0e645eb802f0dc62f64234856117922ca400780490d7601dc1494b2982b62ca25eccb0b001e) (q (ReplayFast.packedGroup 6 0xfac1fc85ca8ac32b5454343f193ea1f5446d83758b321de2108c1bb04222d9c01342a38faa236a0e2c9f5016212ec29885150a9a0d9401384d3006a06ec11881ed14760b442648b7f0b96162c5504171831e20845e3803481230244023818902e20dd40e2891b012107160c48047012205c41f8896511720624023809102e20fc40e2855707320a8a1f8c8e508d60c8a151c2a3079e2b44151846b055e070c0e48561004e0b4c073800f177e0fc24b2cba7079e291245cc1710122011c0c488b8838b05c40488047031220840e2854d117a0dd615183cf02130a8c2358323055e070c0e4802701ce003c08483f0838b05c4048804703120dd40e288b99172063c561491b904205c40238189117b224c45cc46b05510dd60b88091008e06240e2854b05460f3c5ce82a308d60abc0e1802701ce10da151c475054615a20e2c1710122011c0c4855906d62084449846b10420abc0e181c91636009a0b8c091008e1ffc0e18471016e11b41dc8189054e203c0f5800f113a22b401a4091923622f44fb804703122cb43218475031e02440b8855106ea17ec4b282a30b7217045bb817d043105c60488047165a27dc0cd85310bf612ec1aa82d5024f2cc45cb86f90da6049c2f287c70eca22e43a74127972e1be43698b311542294c5568513029a16643a74091808e2cb4321818f117a062404882a7038a2dda048c91b02e22e9c01289f70aa20dd44fa819b008e2cb432184750162063c25d88bd166206241aa853105460bdc11f8be109a600d40be82190b1616e430188db0e3a09bc1a08127171e050404881a482e327dc0cd8047165a190c0c788bd031214c42ab8171054e247c35b8b3e82e327d425d8355150e190c23a80b100120b440b8802706d201cc5644b2d808e22f44fb8189165a06fc15382dd15ed2a1e5cb86f90da62cc45298b351132144a48dc047031227dc45e891b163a132459549f98622180a48dc91b165927de023819b0a62145445e8009150e15342a5801913f2250451a85fb05ba0b7c4378b2d13ee2e740398475054604fc0b9828d013e25d437f86dd0e321b424fcc515117a2a1c2a68047033606242988b4f0c8611d40c78b83037e0a9c1688be109a62dfc30a89f8970702c4321886f12422b2625d89f515922d565f08b8311b52d3e2368b2d11d22364019818296772dfc4fc4a87808e22f40cd8189150e2cac2fd82dd09922cb2543c515150e2c7c5968643031e2cec59fc4d3117d2cee0be8b76965b11b423883cf0162009a58fc531037e2364153817305a22b163ea85dd0dfe1b741888b3f0ef12a1e4fa85150a6215641b58a870976190c23a80b1004e06fc15382d106222a864a988da950f11b423888e9016200cc013818311b122f645e8046948b29140074a658b3224f62f288da8fe71fcc013491b837e0a9c16e8b1c91b306fc09f48c5858a2e420ccc1990431226654387528647072c157419b808e06240cd832307ae10c455f87d19476246c5d14611859e20021f7c58b11b50c8e023819b0312290c21b806d00ca0fbc19183690df90fbe0cd8047031210dc1f7861100ea2f82308c43700ca01b41b4832287df0194036836f064728ec0138611054d066e023818903360f5c44b889914760aa405c87d08337066c023887306ea06241f78a450a6224f44628551001e23944fa846d031e12ec2698035038a0a9c1678a53064615bc3a9879f0b322362529c74d0f322cb446c49f9806a22fc45682070b952316023818907de066c4398a45163e003a45fcb4f0069066e28a804703120fbc52288730336152c2a68371004600941e988c5127a279423684d3117e16c4456800e917f18541028a650b9622fc00749e5948a22ca49ec04703120fbc5f048d984fe236a462c2cf13ca294a45fc207027d066e02388730a2a06241f78a450a621f442ac83711222008c1e98b2513f222cc18889f508da11d422084bb13ee0a8c46d826f14ba02740cd8b3a9167239400748938ac62f1c2d748878f6e1fb622487aa8fa314541b58a3b17460a9c15485ad0c2306fc00743ef879e0bcc51d8515054e0aa45d180b90b5a06fc5c440c780621b3a046cbc71042231203bc7ed0f85011e29880770a2a011c046849d11320e442a7854b092e127456d84970946202c24e83d710360bac30b8b9904ca09bc14380710086111426984d508ca00d45e38b4709762b12046c04707ae01dc28a8531011a152c2a688990862031a1eecaa10cd9031e24980c7173222fa063c47907ba261454b878f0df21c2c06343dd88f209ac13482b104de177437c870b0efa03fe2ef85f0811f19b444388d0811b011c23c80770a2a0624298808f1132156424f8431157e124c30883dd047203fc15881e50642156411c85310bbe17c438787090c4a20b42ee86fd04de0d0408b808d09760742046c08d088a298c2b48a2e811b023403c81a5001e05f449e8a2e81ff03fc19d828b024e22cc018889311b10f761ee8a970df21bdc385882d018e1e3c3e8879f0b2223421eecb6104d629ec0f28b5d0c4a2c04387871d0aca22d42c58bd4811f0f5c28a839106da153c04781a1172a0b8c1ee844501d2010c132808b00e106860d0876a87bb0f5c5cc408f87320e441eb84790a62184c1ee8b95011e11140748043097201c404384f887bb254c2ee86f90e162e4c063c5df0be2) (ReplayFast.packedGroup 6 0x27d42a5854d008e14c426481b50642152c0388345899224b20dac92d086611e40da432782ce2e8a190c7e10df901c62a5807115dd08c6226876e845b011c0e2c493086506d628f89750d6e1be4385877d0be20ac415382f9175d05fe23b83d1147601fe15482ad041e073a038c17f00e2152c0da8471016e2f84531880f00fe11120dac12315b105fe038880f008e2f8423880b102fe147c0b3815f0333009c0c4c3af001d05fe03884710162153402385310a3e1adc04882a705f21f545d585dc812307ac17b4071812201c2093c409064d02462a68047092a2b5424c80270a3e05740b386b70b860ab418480b908d2003c048835280e314c4023854d092a1264038802681230e1c048407188f2147c0ae81670d6e07ac15682a7017211a417c81270f9e01c45cb4127801e0d4c1bd88650d5e22bc1524091806a02dc23b40478642011c179809107ae049c0bf84a30cc2235c190804705e602441eb812702fe11dc4058b710cc2062416e86d7016e06d42aa85ab07f600d41168198836b0c8402382f301220f5c093817f08ee02dc40582dd16e219840c485f70b72206c153417f81220f5c1908047024e2a4c24c82f30cc2235c04883d70642011c1798377024e2a4c24c80270dae0de4330818906aa111458e847713c60034298855103021ddc11885b91086021c3e8877d166e25d204ac019012901c62cc8a4c808f01c4023834f024e02441a6847701be2f3a038c3450a2a0c84093809107ae0624038880b0946125c16e85f70c2e06d41b8839107321fcc2d581c50d42153c1b08515001e05fc46c4371973a0dc420c86d7069a16ac23b83fb033702dc01a407181220f5c0c48071004e02c451b4071868a049c048818900e20e441cc87f30b56066c0e2c56107f5066e0c4809100e20d843f9819b024e0f5c23c86a113ea153c1b08531001e1df40df82a705622b5435785f080e30624048812706420f5c01084b9173a0dc41a285590dae16ac0fc80b7038a002c1a6807109b211e422a8816838b0d3401083d715aa071411c803507f613b4277833e902f1564443831113ea16ac29888170e221c24375882d0e0e1dec4628035037608b410c81731589231630280f907b60fec1fe85b7098e25c431186ca902f17c455388c505490d1628a8321024e02441eb854b173a0dc4005834d08ee037c05b802700e20d1416e85f70b7e16e440d881680e314545d18a3d00e2022c2224345864202441eb854b173a049c1b8847701be12e401386d713ea02dc1a6800d0a9a145423c81890a6211540c085c30462162c2de877d0d5e17c4158834503d91abe3878625172d0d164328345036206ec35783db0069219636e86ff172d1abe4ba86f90e1618f4152850512fe149c2af83a90d5e1aa43b8844906fd0a963b289ff0f3508c623b80b704620a9449980348b87183c11e8ad5067e0cec0918290854b102415242318b8608c44fe4321812212740c4832110ca154c1af8047163a1fcc55f48658642024455f81890a2a0d9c023819b0fe62c7c23781f88fe71b5c2b0c46903f10c860488493093a2afc24f812707ae158433087f3069e0d7c46b86d7064120863d3844d0f81206e0dd89fc8fe702441eb8561093a2afc0c48047146e11a436b8af68ac30244249849d157e049c1eb81890a2a15341b380470fe611dc05c80b7001e06fc09f8561030618540198b3a8fe711a451b416d95aa070c489816d0ac308f456a81ec87e307942b442ab95aa0aaa093c561012225941f88127092e1fcc4108b23088e20463df87f90f850dd643287a8824f15840c4809108ce25944058375102216cc3f983d70a62246c1bc855112822d1c25d8355024e206c4d3873f0f761daa408c2dd102125962b08af7123713241f887f310430d8449647f3812212741f883670ac22bda190c77715f20c822b0c09108ca2f1c1ba43f18122119c1eb8189146e011a1bac4d316310a8e3ba84870ee1071628a8365036b2b540e28026831f08dc19f417186ea180a048c09102e20d3c236417181220d3c00581b502e211d40c78b74846b1e643cd856b0f3905c6048834f02e22bdc1b38361069e2e92117cb6d0c0508463ae814d0e8d07862fd8363159d06d6048834f036a21cc0b8853103c20d741b1821105aa12ec3ea8a65136508462fd81b483c302441a7847501621fcc0da41c5837608ba0dac1b501220d3c0b88b1d01220d3c0b881b50b5627d423a80b1031e12ec0c4853106c20d9c1b2855909a6009c01a822d033228ec56a87d516a906d6048834f02e2063c23a81b50162071457b836515aa2d420e2c189054e07141ae836316a2183c49641c5838a009a0ccc1bb033207b20e2c1bb16ed06d6048834f08ea063c0b881c5016206240da821106ba009c51d82a7037607844108034842306242ab84d3006a08d410882a714760d8c57489b308921ec42b787b6836b02441a78475031e05c40e289f5016212ec1aa8531036a0e641ae8551004e1584006816d054600d40dd823103d90a8e25d83f9135e2a1a0dac4c901220d3c23a818f02e207144fa84bb0a62155c0da82b109a600d45bf82350b96162c301871b0e160a8c1b18b73136617c42b78b1485472b541f841b58a6207142ab89f5016212ec0c4891b004e0f4c2698035046a172c2c581b50545246e11d8821006a22e60dd82a69043))) (q (q (ReplayFast.packedGroup 6 0x162c1d643218c1e104426489af064213c21d6c5dd0dee20b437f86dd11b6149c49f83e301f20eb22e1c5a310bd17064f085130ae219c4345834702620ea440945bf80e22bda2d5c56f0ef912e61c1800e88d71cb43d0872e88cf1e042248782888309fc1408722875f16643c541cd8f2606d6224879081e70ecc59c409180ca10ea038c047012203cc28f81b500e20ebc0ac8163039a202c1d985fb0bea2ce430b83b3004e0374405884e875f011c04880f30a3e06d40388531075e119c172844088cf1ab435b856907662ce424e8ada875f0ebc1588b4903d6057c4f983b3039911060b3880b0bf5091624e8047086503ce02380f311c209121d7cb570bf5091607981b500e202440238311048a17ec15882e50ed602ec18787210c521dec39f896f0ed90916571880a81e702440da8071048a153c188853101e617d41d7860d008e10cc2a7892c875f1f5446a80ba81e7125c079424586222d1c29889750ed61bdc4168244836b02440238071075e06d428f83fb82ce057c40581cd040317ec1d989f2836b024403883af1282152c2a680470a621dac3bc8599036a08021d7c091135601c458743998bee07ac40541a1891e1234317419989921112048c1a100e2066402385310732153c580876b0122177413789470e7e09fc3b6851f075e059c0af83b903990ebe28f889302ce0ecc506409196c22c043be8bd90dee20b437f86dd0c0a180c39f877b060616044c0877b0afe024428f816702be073400783b3006e009c061863313ce001c2838526875b111c41c439983420664023838191c215620d0c07103320e042a781a08703011c0cdc76f089a11243b8843309261dd20ccc0470336066428f816700e2057c2a5854d0a6207341d98027075a0e043a384490e890e060e683b3070209bc4a3827f141a1db21c0c1cd07660eec3b5838107310eb603685c2873307341d9802707762d844df871d0c0e12ec05783fb08e10e06013830f05c61dbc007806104ce0a1c228872686fb1a3438e829b124a18120cdc07103321534023853103350a8615d824705350a36228872484e71144394419382ee064a0cdcb6112ea1bdc416876b03360916302873f0d0e1d520cdc58b0d9215920ccc19900e2152c2a680470a62066c2ee81b5836a251a10cc493148506d63b7844915fd066e4fa84550dfe1bdc36e882d0ed61cfc3bc85990a0a22bc510876f0c0616741be83050c461b2c22684c6833314c4038854d12ea1bdc416876b0eaa1de451086870e7d05fe0e881698bbe1df2084c3110c0901c602380710212147c05c816902fe02440cc880b0bf60b7c01383b313c906660f58a570fe617ea0bfc54d0b7225820b4c82f0be9042603880470a3e04240b4815902c6202c2fa8b2b0bf60b7c013817f001e1324407417f89720ebc273882482d301c4023851f0172042418885ab0a62156435b816902ba04e440585f5165617ec30682b105be254c12280270bba102c37b870307b220b431483ad02fe0be446f8b850f9a25bc3a741698a3e02e40b481eb0bf617dc24b86170d6e05a40f58a49070201fc0c4c30b061200d2084c54d008e01c428f80b90d6e28d44a0854b003214c4084800902ba04e440585f50bf616fc2dc85c105620b7c01383d9075a05fc17c82a108e212ec220828d08662d041398b5c82ff0abc10c819a8213153403880470a3e02e451a854b02d207ac2fd80f3893a24b205cc87302ce202a03fc16903d61adc153407180fe01c405c80f302122a445b1410981e6224c1dd84650766042445e40b9808e01c403f851f012202e4459817f07660ee40e5815d0aca1ffc01385af1522289a05cc0b9036a203c23b8a5715220ecc1dc8027073200d20bfc047001e02461dd83530ac60fdc449407f812201c44fa817f097627e438d870b00e2011c28f81650ab2057c0b389f50332062405c807f04c6243a0c4c46700fe11d40c48a3a88cf011c058846b004e0f641ca8353001d066623c8467157e0c8403f88b516e505fe04880470a3e01c40b2855902be059c0bf81988b872afc21d417f817205fc4074199833205fc234800f068b0e0c1a940918122153c023834506f2147c0ac83fb101e0666238846d016206621a2c3450866147c0b18abe897311c423680b1075e009a1bcc1630a3d06d605c880f03f20aa423b8abf064203ac1e884b8812314c403881b5008e0de428f86b7012202dc15740918976147c35b89f513f21c7c37581b5062216ac330816902720abc15380b108ce11ac0488ad507b20ff41f580350432086c2db877a86f314c403881b5008e0de405b851f0d6e0aba0dac31113ea06d21bcc5c30a62011c03886610d6e0a9c15780dd0122009c3e882b102d204e435b85590b560de401a821906660cc435047d1957e10ca350c9f50d421df2357c32109e91a8629889750df21c2c2f8890708f213d43ba46618d6e0c444fa81eb036a0a9a1c0c381001d170e023851e8ac30b4448f88d886f3100c1d68385165d06d617c895b0c0901c61bc807109aa0ddc0da803488330a1c5064399820e0e621bcc0710a96011c1bc851f02ce1ffc1fdcabf064224b21ccc0e900910de61bc807087130c843ff43798a96153402386c9036a1fdc2b28389088a2c5c56343778b5228021b8ca9112450c8624a885c836b0ee42d38562831f0c240c7407180e2) (ReplayFast.packedGroup 6 0x187c49587590fc208a6227872a815b011c03885570006015425d80d90a6208a405682fd0ed502b613f86250c0a0ea42c580ad130a2d0c4d18756815b12ec3f0809108f2136a048c47114a2024421d80ad1689136e37f86dd0ae61be4593870b0b0619b40a78786886b0be430d422984fe14c437f86dd0ae613f437c86d30e1601c42ab800300aa12ec06c842707160ed417c86010c3628ec3be85850b0608a40a784db029a1d821dac00300aa12ec302858b076a29444078bb50ffd0ed65578abe86af28ec21981438b7e2afa06cc493107628c456c8b2914a216e430780d901f6011c09286e3086a017e02f800e80ab015403880030aae0d5c0a187b113562d62108c9850f11050e4d5860b1356011c2d385ef0ab616cc29881430ba617a41da87830cc21d7410885f90ce309fc53386f90da61a0412c827109b60b0c1e4897c8cc327cc2e08ab7101616e42dfc1c30b7e159a0a1c1430ee116fe23482ac828716fc53386f7105a050a2d3c3b3081a12841ec41438c0e13f42f7855b0b66050c2d345c193e617ea1abc0710eee1cfc1ab87708b13177c37c86f70e16160c41685850bd621d44ac86068a5717ac4ac435786ae25a2270cad512450ed622385aa86af01c4001855706ae09fc264841109c216243b6435789920d5a1c4c2e307120ed21f7c5a9046e0c24274833e86af01c429880030aae104427080550b820d5c3db87930bbe0fbc295435782d214c42ee841109c2236c2c5852b0f3e1bdc416860705f221d4298841109c20e2c1ab870d0eb218e651d861b85520e2615380b1071117063b883170a6213f42ee841109c2156c2d985c10b0a186c1d445c18a62177420884e10b6605a418b86ff0dba15cc27e86f90dee20b42ad88750c0e170430dc57102861da22e0c70b0b0605d202ac5c100a9182e41587468b8317043b845f992821e4a2dfc4470b7d169e22385a70ec117064d589688b7f25043cb45ab8bd227aa2d3c2f905fa1e1c4398adf1015138602384e080ab1cfc02a899c829f177c25f84c10fde187c24582c90be101560a784bb00e2000c2ab841100aa299c3b6860f0b12125427845898822183c29584f90b4e16a4069c11b006901560388557029e000c02380d304a601543be457382ee1694534457185f22e2c51d82a712260aa40e1816b0b5a09aa1d4c7030c52292a190c44b0e75015620884e10ee2160c37b882d0a621bfc36e8a710bbe136425d845507521814430858b107203c4295805504fe1db202ac4bb0df21bfc36e87030c520154190452b8822183c4d7802702421aba1c4c1c3004d0c86190876c80ab161429884fd0e160e2c52d831b0c3e18bc15a86a700aa1d2433e8639006e1dac1c481c313121fdc00744e1876612541ec43ad8e0618a437c870b0592297c2f840d38a6213f42ad85b3075a1da43db80d30286162c190879e875b14c427085df0dee20b422a84d9075218142c5832112a60eb21abc4fd0df21b4c2c185850dfe1b74385814d0802144c30f862f0c660d5c35380550e92285c00343ad8dee20b437f86dd14e2177c31284fd075a1db44d18754875313f437b882d0dfe1b7453886010751138637b882d0a621bfc36e8a710bbe1be4369862509fa0e2c3ae821104f2160c28982290b1618044d183210f2510761d983d888030b2c52c43a981f2149c1f188388697187c200848b0222138214cc1e314ed05d652d8a1a8007000c3bc4055800a05d41bf852a8007015403885570a62053c001873e84a316642f285dd0db21be437f86f70dba20b44578a2107c60bfc07c802d0c7e19ac354817b053204cc33e400396620e2c001827f0b5625043b640038b32179412984550bba1b6446d86f90dfe1bdc36e882d115e288407c83e30c7a05d40bb85990bca278431f82510d52234414c80030cf9094607c83e30c7a05dc016863f0d2e1aa4183829904a219f2001c57100050a661f1834b06fd0946127829912e60d2440940038d1619c4001414f80e21dda0a5c60f028b048c421405580e22cc42d985310b7e17bc12887c70eca1d3c0a682790bba011c37c86d30d02144c1d483c90f660d5c0a1879b0c1601540e987bd101617e43c5405584f2162437086e50c6e01544cf861b04b9034e0a682790bba1be4369851306ae1bfc36e862702961a044c0841d0ba6053c0694143829a09e42ee86f90da6144c1ab83c90dfe1b74313814b0e0618a437b882d0d02050c2d181450602292c2b985890ba61b944c38636828b09e431d86e10b12006c0a7824b028915ce52585890dc21b9431d863701e20b0c18d4143829a09e42ee86f90da6144c1ab86ff0dba189c0a58681130210742e9827101a7034c0a1825c883b09e42ee86ff0dba260429385290dee20b437c88db0c0a0f8c07c89e112e6107450b43a9893a10ec2fd804b148d0d6e07d834781b20492128c5bf128216fc0388531048a2e5c37f86dd0e321bdc4168a2103fe16642f28aa1115e0f8c37c863d0d021b4c4a98b3108aa1ddc1a3873d0eb21d744f0898105fa15c4338868b083a19f4001c25100060ea42af857302610d1e0ff80f907c615cc1a387470c7600b42b8862f0cd6015440e817a868f15cc0ff83e30bca1a1c0a685c08453177437b882d0dfe1b7446d8527127e27841a386a506b5065631b86330cf218b41148195089e00421d6c4550642)) (q (ReplayFast.packedGroup 6 0x100c449437d872216ac24e85ab028608644ce42f38dfe1b7434c837d06f62a5420b83eb08ee11bc46b4245800616ac0a182190ae209143da42518bd2255a10cc60d024626d20a1c003028601c4001855305e614c42aa8187071605d41288b3104320c4400985ab0ad61e6c3b28abb0dfe1bdc36e882d06fa23442058ad10f150866188879d0ece1f3413a821885e7000c17986170bee16aa179c43d0b55094600182510287185c0a185f50b55094603880030aa60bcc128814302ea16ac298804704022b4454b86ff0dba1a641bd881885e709440a181750b5601c400185530a621e743b382750bba18940238a830f3a080456882f30f190e462fd85aa86fb14c427e8591008e207a128c5ab0bf6050e0ba85ab00e2000c2a985550a621274405849704a20e4416e81e9028609bc2ee86f7105a10741be4143802606940a1841d8b220e663e184470f690e460018b570b550df63188787088e1e0a179c5e905fa0acc123837c84a3000c2d584970c2e0e620bac5ab00e2000c2aa817505ca0942178c2f1030909462fd828505ca201c4054201881610720bac5ab00e2000c2a9855502ea16ac0018617040108662f2825111b5080655a85f482eb125c264847102ea08640e283910333278c0cc4175892e2f84179817508e617e424b820117c111ce2d487b482eb05d4239460b82c2009a2fcc56b0ef105d6264849708e22f841d989f302ea16b45c045c38f86113c39c45bf8fc2290c58488008b5701c42d587768b7b27443d845b982fa2bd22d5c77d00062a222d4c44b0e71169e0e5813e8b0f161c5b74589888e1ec22c3c90b16e615e42b8c4470f8505d60b0809102ea0024585898917ae28ca295c8a9114513a60e182ac841f083c15444dd846e16a427444db8b522532244cad506120cfa215c6d30d0210ac33e4435850a05840d241318cde04c21dac5e512290ea61598275063107d63c382470ec1034606881f487131d5c160875886af08fc142860f05c60cea1a5ca9914c6111211dca6903fe1812116c1190d9d08a616b88068423183c41f419b8eb611243ae415582aa07040f641958516048c1a14175801e017453d416d81d2009a0a7c2f9055d000e02380030aa2066a0a1c1730faa1b62089c2d70476070c0b081ec815b1aa41bf40558bbe1c3c4d1801185fe05d2001c01100e2155c0018055015a044c24e89ab0b822b4c1084113808e01c4008874d00aa109c001855b0aae16cc29887cb045a177c3df81950ec6261413c87890bba1be437b87030e161a0441686291256053c46d814310ea181c2d2879906021fbc16289ff0c961a3c244858702920884138826102262a020a7c0710a6200443a681950ec609e42ee86f7105a000c02a822d130a1e243e580470aae02b425d814f06ae162c49f82f902da2afc3ff414f80e214c4008874d032a1d8c13c85dd0e0618a437b882d0df21c2c02a822d130a1e243df87cb0bbe1e641da89ff05fe13742448a6b029d0656008807100aa08b402387e10de503660e08ab081230eec1a2401180aa09140b4853100e216cc2ab800300aa02b40488047045a0364008874b032a26143a0895b0287180c2c58142832b1f842278722802314c403885b30aae000c02a80ad0122011c116822912ea26142d980ad01b20c5c1c586f7105a180c303858b05f20d2c0a18a9d0eae2d0c13c86ff0dba15cc37c86270e16160c2c281951256020431b80110c65050e056814308650d2e3c38ad50c3508a6298804701b21f845d98b270dee20b430382f907121dd40cac5890869036606c81950ea61d2c3a1844f0e461f845cb895315421cf437c86250b4616944d1870b0b060c042c2892b0ff9065606c838b04522e5c4a98aa10df21bfc37b87010b4616943858627105a1b341a587970eb21e7c0a6892b0b0616140ca40118cf218b400889788697181c18087ef0c761acc3be86810e16160c2c2861f06960b243b085f1029a0354130422981b21f841d48a6704521e5a1d4c6f90dee1c2c41688750c0e0be42b886390b0616141d487970a561dfa1d4c7bb086a1e1a06cc55b0ba6177c2d587530f3e03643b488990ce103663f08982812301c42ab800300aa0244056c3b3081a0da424d83d8812305a402380710aae000c02a84bb01b214c404880ad0ea61d2c1d484c1097e1be437f86f70e16160c36e882d14e21fbc016869709b61d042f5861f0dde074c01344db905a0c5c14a83570b160c1c30243a98e860ea42278b970fc21c8a1d4c6f90dfe1bdc38585830dba20b42c28a71029d024602380550a62024438e8625015b17741d489748123011c03885570006015425d80d90a62024453385dd04de09e43b680ad15460ea63f08946815b011c56a83570b1616e42de860505f20cea048c04709fa01c42ab800300aa12ec06c853108aa1be437f870b0dba15cc05683170752024430085270efa16142c183e301f200b434b83070a5620e2048c6f90da61c2c3028091130a2d0c3ab87870b0a24ac26085c2812318142c586ff0dba15cc37c84bb0fc2024455f81d30efa218438585830eea13043f7861f0bd610d6227872887532b541ab858b086a18121abcad509760d5c0a187ff047a070c4c48b5282872b540a140ad8a621bfc36e85730df21c2c02380710aae000c02a84bb01b202b43cf87970b0a160c25f84c10fde) (ReplayFast.packedGroup 6 0x203e18582a6833b06741a14347850a25241718346901b2b54185833e90171834174833c900f11343cb45fd802617f203cc38300f1080e30182030c0d1ffe14588588ff3153c3f147f78bea145c1eb88888fe700cc18947d185b62b5c52047c7878a118a35dc27513451abe2c588de8c17162c2b345fd882215441d245f9895a17f22e6c60d0bf9161e11f85510b9915ee11f860f10cd12e620d86408887129448b407980260a2403d80790f8e003a21ac8490bb90fc6075851f07ae0d3c1f8802684530a1411444038b2212f42f3860280871aec02186ae85470a8c3be43a385f20a9c187c30f0ed50e863cf847f0f25090601982408193177c2f883c501920b321a3c807004d0d162bd880c8673133c57042f1858a0d1a109c43d0bf1065e48c802680bb065c145801301361cb402e811704260bc41a284b908890bc6109819715c1084e109819700260a2c04d806b11220bc44a5854f0aa2161a178c1970e5a045c009828b013601741a284b900260a2c0cb872d022e0d14448844305e20ce21a2c1570b7200d219cc0130516065c04d833180ba003a178c00d09ae000c10383a10c15084e109819700260a2c04d805d00d6110c1d184b88427004c14581970136017403584430746003c1728213004e058421a823905e1084e1ae839f07aa17ea0cbc28b0026065c2a780030b7e01e4221833105ca0e8c0078383111e09940438161033a009c19c835d0426100c1cf433186621f44109c07b00f2065c0018443017a0a2c00987f30466084c0d2843502ae009c007835d07620d123f9c035062a0e1416782ad0386072c013800f06ba24ea3e8c1970a9e2da2221c28b00ce105e08e893688072dc41a983cd07ce0f02198c07b00f20a2c009841708060e0c1cf8b0d0516110c49b811d0661110e1458067010e110a201c00f02ae16e401a8385073e100c1718264882f01ec03c828b0026105c043811d0fa200d4198835d001e055c2dc47d180662af4006835d030a10d401344178b7e065c2a7887100f615441458013126e019c221835d1782055c2dc803511fe105c2238076882f133c205839f112e13ca1d1c15705ca2c920cbc07b032e0a2c009806b00ce021c3e38bc1082e0e0c1d147c7801a055c1cb8717006a0e14547441797820d7417180270472105a221c2e3033e009a20bc335030a06b219ac033005e08cc0d6886906710cc61718b05004d065e145801304ce065c0d68331126d065e1458937051609a40cb815704ce004c09183350136004c0c28033042a171c2218416809b09ec125804c8f7b0fb41fc84f88f0b12742538785097a1e1a044c08908891eee219836915a515ce3a182830e55015e4af8056834316040d085728f6b02ac14f41cf83c6073a3d7c165051209923d2c5450a8e1d12366c6cd0f9215043d446cd8a7e1b32316c0130c591b7e36f85188f4314ec3d14767867e024c19d4765958217723a7c013012d146e2a7851a8e7b2a6c3aa472d85162472392c1410a311c06371853b0a7a21043a246e98a7214ec3d446e58d961da2371c5350a761e92370c0270bf607ac28c426d80d609b2368c15d0a311b362a287a48d971e3c5c6879e8d93045c46e46bf8a82150c3a2411182220c6a094cba305ae078c15640e58252038407284368d5f23c435d46a98bbe230c30146a5837e0ab2350c36b15a11a5e346873a8d1f177c536468d904e1ce2345c0f10635083e10782ac8417173c2e2820b0481105e1d283a307a6105a33bc3b50ef119c640a85f08cc3059c28c464b947628f4133816700ce009a05cc0b9008f147c02385188c73180c2c5889c8c5b05941cb8207835e06ac10381848c3709940b38418887b08e40b1843c8bf30dac01342fb85f62e322b9c5810ae5030600480c08b87136406245ab85122c1a2cec8a712c516663048883095a17d2008c5df002115ce2f18a3881832b2c06044eb8a6a29c2029c25300a505e6284817889bb13ac26e45378a6e15ca2c9c5050b3915c62f38844886b08e421a44ff848e13fa2b5c5e310f115562188a3e88cb0d3c4ef443d85162a2a0bcc59302f214a20f9c59303e614a220ec03b036d0e662e7893908250e5e0af85188723146428b8b9d06fb2f1c3fa8568868f22c44d142f387aa173a150c031179907a60af851e83cf079c0f4826a848b16643d3421983ce07ac19f420182c607b20e2c79d05661d9a0cfc239067106662f182a082eb09e435f4143815619dc113407180f2003a001c07100061dda03ec0f905fe20e2001c1430006011c03e8199033e10cc046c08d02ea1cba0cfc1c508e615ac3684199800601f40a185ab093a125c2e1890d089605d62238732811b113c22587ae80fb01f42d5800302ea2ce41d9808c82eb01c400185530b5601f40a18a83008e024410084c916fa11c41a384f3072a06620aaca95082e0fb42b1407d800609142d584a104320ba403880030aaa202c11c81550aa6011c04884970946050c0ba8531001e170c1be839105e60e5c0cf844511ae1ba403e83b900690e462ee8a9b13361d821bec1c31491091626984651125086629880030b56127424b8617105e0e642c8814316ba1bdc5af882d0c610836106813d0309050e2d58143048a0df402382190ff210742198390883b12741c8c44712190df603880030aa616ac0a1837d05d212841d9804707b2))))) (q (q (q (ReplayFast.packedGroup 6 0x178c15d85f1079618dc33a86330cca188432d8663048e054c2b781b7007e02ac01480f5120d014601e870b0bc60aec2f883cb03ba18bc0fd80510cc6091c12984d90c1e048c04288dd026a19f44a887ff05f206642b5812d08b21d242484051885203140c3805103ae1cc422787b880a300f40a080030a32115438585e3057610a42f8841d00a2121c225873280a30144397441d8e1625142ad84550bc60aec2f883cb007a07743318681048e109c54d825b0572188431b864f0cea1074028c70b0bc60aec2f883cb007a0774340824704f60144227849088531364340870b0bc60aec2f88085153605d615c81358bc6091c01e870b057617c41e588dd0cfa077426c868104b610a40eb8490810b00f438581dd0bc60aec2f883cb026a198c340824702ea1a1c13c856b04b60ae4373842d085202120ebc03d0e1607742f182bb0be20f2c46f8864810b1164248403d8d02091c15d825f11ce04d4331870b0bc617c41e580d5010a143401e81d70c421b9c32d864f04f619f42ae829b053e03d401d850f015510b633185e3048e19f4343855d0331075e34082470576097c38585e30be210b40eb42bd84a613fc4a841d78d02091c15d825f0bc6198c38581d7053e00ec15e80f505f217c406a81fb11ce094c14a88a504f6254402c86490caa02ac37684ff8eea1db44218a9a807b1a0412382bb04be1c2c2f185f101aa239c3318429007a19cc0eb82bd053e03d422c80ab0cb2193427f4673807a10a406a83cb0c42193c27fc27b00b1021634082470576097c38585e30be2035447384ff085200f4339808500b119ce38585e3057617c41e58663048e192432786550c42075c15e829f060a116405544ff8d020aec473827b048e25142ad86810576097c27f87768a1f259c02c44ff8e16178c15d85f101aa0f2c33182470b0a27a431086370cb6193c33a841d036e11fc28741fb8ef604d6478870b0b6615e42f18581057615b42f88663026a014c38280cb09fe07ec0968a130ce51c1638585790bc60aec2f883cb0b0215b433182470c4218dc46e865b0cce19d433e815303f600fc09687048a1f1c2c2f18401057617c433182470852013c33e80ab01ea143a09ac70b0bc60aec2f883cb0b0215b43318681048e239c12f827b01aa188431b865b0c9e19d420e8429009e19f42878303060a04d43da450f833215ac287813491e31c2c2f182bb0b6617c41e585810ada198c340824712ce121431086370c66193c33a805311be239c12f827b0839237e38585e3057617c424283cb0cc6091c46f88f0920f07540cc41fb8bc60aec123829d09fe07ec0ea48f191ba19f2470c54d1211237e22c8423025a13fa46ec1dd15da04ba287c029015504be287812e91b3121421a48d78c1a212a462c2370c1e048c47683409187009401084b6916b1f8421984390dde00540078027070622d245fc071009122f600688ae916f07ac07380268a6f14dc2d282ff116d1fd6205836b074d11961c98096806714641be851708ca0dac1b080330fea22ba45ac3d5073d078621b843300d20782443c06b110d22c620788b08b5f0dc42d748b382362032458c4a513d922be2b2856907e60ef2456c8ad0b5d22a63bd858d0ef1229e0308048914700cc0be88be91330b94444c20904c9221e134816713ba099a20ec059000210722cac5e70b2a130c46d488391ee0bac47b816704d623dc0b384310a3d21e60128a8490eb1d6c226876090e31c743128b5c90cb121431940fd851203f238bc301124d16c6164848b086901e61c18385002601e404d809d066204640ab871700690e761c1839c87ef0fdc2d8468b86021a2a42fca190be121761c1835f13b12166242892890a726bc4ea4227844e0c72427c4cf09a200d2424c5c7127216c22d1c8750b462842422c4c50602181a421c1230c1e1ffa215c2c512cd051e0a3842b13d11a162a585c48a7f17a43b540478bd21e345a3894f16c2174c24e88430f0e1ab42fd853f008e20ac15b453f893a17ec15886ad0efe1e2429f8685177a21241d98275108921260258bbd084a0ecc422c5c10ead210e4a78b61168e127426c8bd307662f7a40cc3e503ee18ea2cfc1630959004652d85750c5e00442cf86048ba316942e845d58b0613ac3fe45978b2e174617f860484bb092c027825c885717442ea85d9085502ce21b838f00bd01962f48818801f019400740738166003a02dc05b001d0116022800e806f00dc007400b801601ca05ec00b0179002600480bc9083043c279483f8fd2177441dc53d0ea120be0af813e84130d0c104833c81230d8404847d1824613ca0f1c0e911ee127403281e30fa108261048ae681fb01ac07e482b81ce07ac13182ee904f10cc1b78ad2904b2b342fa481f897a0ed2402c4ab05d10126024800e81b70b6c50a82ad008a036c3e847f38246183c1a145338a962402173c2e7095912062c5868e85cf0b9c552447d895a21ca12bc0671325095628b8365004d0186030800e84870cf41a18209048500c601887f283e720142b24151826614cc27e847d090215f431983590cd2144c0a882570266054412a81f302f51eb63d487ad0f55040e15682a702060c4a40ecad50551206e0e582ac9033169418186048367141c0d9451b86da146a1cec35f0739205e4ea8aea902b146428b816710a5204e03684a9086d) (q (ReplayFast.packedGroup 6 0xcee29e85930a0a168c51083b501f21a5201ec60d05d2202c19d8121007915d62bf87fc8ae708fc142833a8abb12945d884328a8f2134042452b84c610da280c12305720b8c400425789fa168c2ea418d84ae290a0a1c23f0fe503be144854f0c590336159824704ea1c7438d87210d0618943318629114a096c2ee829b171a0c6c0ec8319031a03340f880ef0076050a26bc509000d12ce44a877088bf10cc21b836917890ede24183b6888310dc219806906de1b8220ec4410ae50ede2f086c30f8d0e1e1648b9a86a300b433c433395a20cb62fd859f0a310ca611f81948517177c387871d13fe09b4242824284db2114362863a829f07240a74215806a10242678aa88307002c03841818302060c10a889c840712f441686470c0e080c53f845f01ea1a520aac073055104f6280851281e70ffc00f86b481b70a1c136408981120b9446b8b4a81930b9446b884b1142220459588f703862b7c06d832903c6223a044c8d711421bf4031c84b11ae022406488f7095e12742f9806303861b5c55788af076e16ba044c84b11ae03cc59582d511ee12bc24e850f0386022402f8071054e0cb4194809881130d7c1c1834f0872055420e8089073d03ce259876a8193235c595806380c60a2c42580c90bf610cc21b833305d20d8c1b783cf00be15a41be813d0aa6069a064c28b01e6235c42584b111ee12bc28785f304720324218805f069e0d4401a84d715222f1c0cf8ab3010e11121a8c07b0d92042c1a88444869f0e1c48240c984720a2c21c80c9017e22fc1b3834f0ad20df42a9820d034d12ce14a80f311ae14ac14580130966151a04dc05f00e2026a2a3c5fb0df60ba2259c4af0a1e0554259843901360d7c03844b380be0e0c259452b91ae261220bc069082d03ce24e80f317a5030625788f7093a2b4406086a48a1f12bc47b849d038222f220bc28b082d140e29a842481fb004c144805d01fa290a12bc013051203f612b80fc89ff18dc33c44ed858a09844f782590096144c2e983550a55122e5ad8409081e22cc01a43458c760d121a8c351070e224a243c63f0cd205ea22cc8190c5d110e17485cc87eb042c1fa441d8a06135a20cc54f083a1492209c28916090fae07385fa87332d3445c424180d60a240b282688417082c1cc824108250f0e038809686bb01b4571802683fb18ec0fe42c39056147a151c53d0e890a5e1b687f913490036006816a807f055c01f42438aee15d43174111858604420ccc1c303170dc40814145859e203a08bc6bf113e1d32064c11700f60262048c33100e20262001c1450006132400181450296062a001c773012206643be85df06ba000c1518435056220043b8841b0bba1bdc41686f90cf61c2c12983170976117422f8297019102463b9814503321df42ef828706ba000c151843505622004091805d0786230c1218aa90ef615e404887768487104427682428787051409181990efa000c143835d0bba28a43e8877b081615e43bb88030c961daa151c1990efa0a8c3b9847f0b7e1dc2151c145024611e451484c9031505160cc814508f2290c151414583321df42ef800306ba10d4158814486bb017419ec53d0e7d05160a2877483330b944008771088e06643ba414590022682001c5bf133a048c1f580031002110c171400387d6051430780030ee6062e091818b05c606640488afc8317102c24a84f28007000c3b881450c1e06643be847f0986131457e83eb08b20514307877b0a8e06643be85df09b20e2c04882b105c60b3c2f883c30ed61c3c38887090db61bac416868900ca1644311802d0fde26042c086b50cea187c1ff80a30b6e15b40c588c7036d0246091828704ca099c0b3815f066210641ae838308160d4c1e884f280071dc40a2860f03321df4001833d0ee5000e1f581450c1e1dec0cc877d050e2bf40018591072e024423c87d10816121a048c6a9056228bc133809106610cf619e877a87d70514307877b03321df425d85bf0ee213243b9833d88fe15e43bb833d05620faa19ec28704ca099c0b3815f08320cc41b5838306a60ec45174145850e16fc0a2842d0ef505162d9814509760a1c0cc877d0246017419e82b105c6102c27d847907d71644354433d8412090c19e8b4d021600d41f584cb118613ea0a2c12300ba0a1c27c814508160b8c444448785c6186a22cc05d0e7d10b62088aa9118a213a0ccc12300ba0a1c3068199113110a62088684883b20cc0b188f6852f0a5c30343fb8a62145c3e94305805e040a15cc4a50f290a7e11f828b131909e65728069102d089623c88c90d1d07ee2a6883483af01ac53e816115c906661738a2882eb12f44fc413586be10ca05cc2790de100ce28c80b90cc2145c1be8033079e2e7447b85c0817302e41fd40cb83ca12b2055c97104490216007843680a3046c2778ac716b500fe1428644807b08e40134029804e275437d400180021c2c2f182bb005217c434082530b86254c062808502e9000638585e3057600a42f88681030e00043ee82b880031c2c2f182bb0be20f2c01e81dd0cc6091c31088dd0cb60002014c3170cc61a0438585e30576091c2f881fb0052122c06582b9053a0be415e40298e16178c15d85f1079600f40ee8663048e188432d8051018a061c46e80018cfa075c0148001025a0a6c14f8305015500a601e870b03ba) (ReplayFast.packedGroup 6 0x16cc07b850d0eaa09ec4a8818704de12ec07c84490ee209e40e9802502c6067c1588ad503ca23ac3b587e7060615b43bc8379030611e424984311196130c04c870f0e1200b431a80710d061a2433386750c9e04ac0a981b7138e097a0c1c4f3082a0f9c1f6856682b30b44169881681ef1cf43ea817d01ee25440ac860d032a08e42fc415982b22bf2055c4c1097e17fc30085b703b625c41a880aa82b3002c3b7873d04de03dc3ea8951047e1fcc4364139876611b207bc7770eaa1cf44a887d5056205640c1877b047e13f409c877504ea048c30782f9033a05a43be81ab08f208942f8868f15aa1c242d288eb0ed620b43448641044e0a7407b845b141106ae30781230eaa06ac25d8ad883570be4303809b0e360c2402d419d8c1e0ba416a8805081e2cf44768b630885060e005876f10da1f540c182e9100a1f54306873d0246002c3b78b11086627020c1cafb0eed05660ac8afd00161dbc3ea82e903062014436418380161dbc39e87d5089211343b887750866048c3068b1082b3002c3b787d512a2056451682e9081e21b20acc9510faa08fc3aa873d04de05a43be81390eea09d4091860f12720be40c4876b02b2000438d8ba10c0d05f609c877482b30ac423c82e70efa12042e34139801608c204dc84f09e9002e09c809b0e7a002c3ba89510faa05643bb854f0fc626820acc7750a1a2bf4174844703ba1dc209cc09b0e7a002c3ba87d5027204740ac8afd02fa1cf4005899c82b31cf44a880130faa10f42a78213004e0e9c1ea8525134104e604d815915fa04e439e895100261f54137872d013e06745398182833b026c39e87d502fb018c272415982721cf44a880130faa09bc2a78213066a1cb41f48b0282731cf4005877512a21f5420b89a081371f544a8873d04de002c2a8829f002608fc0d781390eea004c223877110ba026a02dc0010ed5002e02d8405096a002c4a880130faa2244091826f02b201ec01a8233033905664a887d504de12d4005805b081600f4202801311222c0c0be8afd035601c202dc73d096a002c4a880130faa2244091826f00b60564119817d068201c43068afd03570e0c2944159909e004c091809f0fa213e4074860d030a2bf428d8a7280b7004c091809f033a08e41ca8afd0a9e1fd41d281ab074e009c0ac834d00b50e5630684ad09f506760d683410a9e183457e400b84de254400987d50246027c4488107072a10fc1d2839f0016153c267884f15fa21a4119860d1622067221fc9510faa09bc2058405006a08cc434819d835a06942a788b715fa18340ce400b80261f441d2839f01d210c42a7800b112d0e564a8801304de1f540918891020e0e0c1c2843f00e200d443482330b7206b40ac839515fa183427c44b58e7a25443ea84b5029617f41fa829e8dbf127459546cb89261492364c25312a11b0e0078813105e06e440b46bf804a008425b46b5892a126401341fb8c1e07ea355c49710e51a9e20888cc86cf00ec217415f85c6103c55440e58fc20d9c3f08a4307ae11544b680df02be0392342c54d111919ce03582bc8a2b220c09d41e986da10cc0f486ef110622d4012845484171f841b78ba30a2a059c105413b811a149437e402f805e04ec18244d389aa134c01a4105820a02fa32fc0c7086d188e24e8623018f190c06384328c8711b45db8474818f190c47480c708e1188e24e84368a931e943a885490f510dfe1bf86a70d5618740bc86228b3714142cd88288cb3145c28f854f0d6d0fe63b08447089a0fe225ac73d108625421e3c41b13f6259a115c3c70b6d047e08f849909e502ae055822a88ab115425a44b788aa12da004c455001102f622a80bc878311541e043bd88aa0ef205fc455017d11d623a877288db11b43b9447188e21dca237c46f0ee502be05787728937126c3b9449f893e1dca251c4a30ee511a62348772816302c43b940b7816e1dca24ec49d0ee51286250877289ab13543b944cd899a1dca265c4cb0ee513262648772893312643b94497892e1dca24ac4950ee5124e249877287730ee43b944d389a61dca1ddc3bb0ee50ece1d987728bdf17bc0b4892a844b0f541124079851201e2117cb47045d09b62f3826c8cab008c458464d82d21b2a323c1690dc917862a686de857b220c2f0427584ea0af2182c80f060919162f3884485cf183417342138a9e084a094c025025118b601788a2887b153c21e46218a621c020eec4af0df504be0ee812e8a530d844ed447788ee1dca1fcc75d11a61d6a18ec5390a51089e2f4860681cb01c4072420991e61e220e7c1571791068e5258226812b025452140e580b6012204ac7e107ae177c53e85ab14762ae2039c8d3114228d421b8439095e12c41b380c100e2012403980e50132025c04a81a30dbd033e34f871d019e0c7443088450cbd04ee09d81ce833b06741044131826214ba1f6c3f907da13ca17bc5630fd60ec4377802681d703ac17b461b91ee04d20f0c1e1086d178e42e805f00e21d3c02480fb01c9178621d836f0b8108162b288d30ac6265c10245df80d62e022e6c5fb0b870a9c0e188f688fb092c0034267859e09ac133828502d5030625880c088bf058423e4135826a117a042c135010907860f0805e89cf171c27385c88b5f293c2ee44f793520aa2221c60f09ee110a0fdc23f03f5167e07c81ff1071))) (q (ReplayFast.packedGroup 6 0x18942278023005e1f542ee8531018e1d940b8897b0e6905c63dd80c10bc504260848117097a031c0ee8ad10bce15c417c81710b861eea0b7c71d0c4a25ea08bc02f0ee90426063849d0f75031e011802f018e045c3ea816f046204220b7c7d50bce12f40fa87970f7e1e1c3b0804902de049615985dd0df21bdc3818663105a18a414e83a90636029c22d8a2b1012094208bc0c7093a10dc21980750c8504263cb878702de16ba063c109005e031c2f380230faa045c07086e3024905be3df85410f45049641285dd11b61bdc2c5882d113a181c0f082f90be6170a084c0c70bce042401780230faa08c43df87a30a82221446d4117805e1bf2084c02f018e038625e8774818f00bc24e80c709aa134c070849d104a072430b8275020b0ecc56940e1805e03842f2882081c3008c3ea849d018e12ec0b8871d0c4a1b8c2ee404980921e5a05fc3b308ea01be0d780b7158d01a6146875a805f218c037802f017e129c21b843306be017c03481dd004e1eec0e085690aca07cc1de84c908e20a8436740bf805e129c21b806f08660d7c02f80690096077407080bf0cbd03860138ad1037e0cd415384c900620efc236406f90c600bc2538023086e10cc03480e10bf601bc47a82ef03ca039c1c7856903e60ef420a84c909e608b423840e780ea15a2070c02f094e03841878023086e012c00580e7088214c446a8b470211039e475800b0d9a2aac5bd85dd084a1bdc15981c5105a282c3cd40e1894e209c27240c791de11b2037c4a70bf62b440f081cb0ab900be253802f00de182420889ed09f6038421b406f805e008c25382b70a4a012c03780e70e3a031a073c6250fa62d72063c8eb001602ec3e988f913221094159876a817f008c29281dd00162aac2f38ad311d60c3c5bd81090e3a1a0c312825b056607143f2879880df17ec07382dd00de186a017c863094e00bc05f82b70866031c2fd838f06de039c01381e50ad203ee0f983bc818f012c00b8023051e002c3668b5d0df21a042fd82b101ce01bc0b78553040e1d5413083250eed02fe25384e5056e10cc1b780bf01ce2b445a3830f0dc214c41bc40bf894e17ea017c023094e0adc26489a908e1008e01189f3095e290c017404985fa1e1a017c02313e6077437e802313e60774011802f10c627cc25782c305da0b6c09282b6805f008c4f981dd0dfa008c4f982ab04be008c16d8b47061e27cc25782c3056208e4366843307a60b5408484bb0e4213cc314810f063608d2011c0c7005e008c035826b139217ec253849d11ee12c4257861702b610e408b835f00e2012408280bf088a03ec23240c7804617ec4e48883093a129c11c861704f61bcc29a83508047031c03582b70bbe29d401182990282078c24e843906aa0bac3ba8ac116621bd42b842eb85f2290418741e39486031e063802303c60c0c47b41e3886e031e01780c7004617ec24e837d0472078c175871d0c4a17741cac5350de5078e218849d03ba03040f188bb001e15441c1839d080e0f041a9437d804608e43e9831104261dd2175c2eb16ca1f02063c06d005e077401384a7010a031c2f3833510fa00bc4d8830f0fa60de64388108866b06fc35283050011031e253843303ba009c26480c70d4a11b44f1833911d108ce2e985d908c500be2fd88f7005e272444184af096212742538617066a01ac08b87e100ea0df453a411795be070c0948305006202f41de8274805f17ec44184af096223dc24e84a704720cd40358233022e1f841b9802f06a31dd42ee830f0dee20b42b8402f974600bc09443358bf6129c37e430384d6056c1358161173d0bae25e822e85cf1e1c20f88d085ab2dec46a82c11316180a161c9f305b60dbc161843a857b151c01342ab85d60bb40144125905610cc2a380750ac622b4150812507d909ee28789c90be623dc08988bb03c62e7a011c8830b820af42fd8023004a098c4374275958e159a12fc6090ca900be01780bc847329742d587da84670bac209422782460ae2109c5e7097a236a04cc02711ee0fac21b40478ae21274109809905d20b540238607097611b41e78432813315c404c4213893a2a0a100c3b908d9069e24a86b505c608f40288342834b06940d38551002d076e4d6800e836f0ecc2b441af8356227423741ab8776158a0cfc1f303861b5c0c48469055504de2118137000d067611c82d1038608020cac3b90dae06520bec02b098d03de2b18aaf0766009a04dc2d5013312742fd403d8026153c1d3400b80161dbc22680990efa254407b803d0ef61f5411f87550e7a09bc3ba82750c1e1fcc0fd82f915aa1dac000871b127e162c470409992a200f43bd87d5047e002c3b787550e7a09bc226877504ea048c0ce87f2807b002c3b7886d007a02643be809b0b2224fa095c027016211c204dc0990efa1cf43ea812300161dbc07b875512a209bc38d800108921dac3b8815904f2067c0c4856d0ef21b5c1f98aae81331cf43ea812300161dbc2d980f70c1a11243b884a7086626dc27d836f15e100f639e89510faa09bc17c809902fa048c306803d068212ac119809a8133002c3b7886d0efa05a417c85b3013204aa0cac6b503070ee4265846c82571cf43ea812301ee002c3b7875512a209bc224877104f200940cf8ad50ed6000438d81d081331cf43ea81230efa05a417c800b0ede) (q (ReplayFast.packedGroup 6 0x23400e804508321bf200ec77b0eee0014057801d00060114496800505ca200200ec01d008a002c3f286f7105a1dd40318707097a188c4d04063808a1dd44d0804780c602ba00ec77b0eee02bc0228005003a000c308892c803b01fc00580451022007402389a0803b1f9437b882d003901fe0578045000a030403f80af008a1efc2c4806380c6001203fc005015e011403f800b0183000c064892c80ff011403f87e50dee20b42018774814b134c05240af808a1dd42278726815b11e423840a5840211c405b8034813711b42388a6316d501fe03f80050946128401380998386067a03fcb790009007600e881080a70384383404781360012022c6ad000900ce0d984d70cf9008e1988268800b008c002899c803b179c0ba400984fe1d7a002c0050012007402385990c1228d42fb85f5008a23d401984ac808f1db4002801d0bce16643048023146a0c3c47580470eee1dc427e84b8808f002c34d86f70eca177406381010752086c43386e2808b18242fa80cb0bed0026002801d00122d1c18780230ee21de420d850514421c742ed859911d500ce0f581f30ad20fc41de402f816e1334238401d892e2152004ca35000b00141878009003a288c0058044803b0024002802f003a008c2a7888d065a14643fb851711ea17cc41583610dc2038c259801307850026017801d000a002418780330a9e1f6c022877a801300141878023008e00240058b470622181438e86250bba1f5c3ef883106222d1c302871b0f3a1f343c68505019a106c1284047861e1f6c5a383110c0a1c74312883e801300bc42b801c800b0074017800500fe02641508a0f014a014c00485fb15be12b2004cad105be0dac43c800906450016017801d000a002c42b87da800b0014017838b09b21dec3b683110fd214e437f86f70dd61b7441686770ef21cfc4548593141627c411183e3060208ac0fe40058eda1dec0c380ad09b2008c3b887e90a721bfc37b86dd105a19dc3bc88a90bca1fec50583e30b2e0c0441c84870836001402340ad805e0e2c16d86ab0eda179c188877b0fd214e441886f90dfe16543bc83a306020bfc31e86dd0a0a16340d8863f0abe0d2405640a58a9e240419940a388160dac0604099955e159425686590d4217ea023c7e90dee20b42cb87790eaa18fc0888a06803b1db400e827f09ca1ddc137877b005e1f4c1c584d90046002c3ec8771008e164427e85e70836026405d876b0e3a1c6c38f87210daa1b6c2ed867b0dd618a434c886b049e05442be80af0146131405289cc815f179c26183df08b9028e127824d090e0dfc10f834900be028c119409985b6026200ec76d003a1dec18780458a7e20c200ec4e500a600bc3e9877b071613643bb80230bba1bdc41685e703a21be42cb85950c8a18ec359863f0cd21bfc36e86eb008a1dc427e886b08360072022c8510c02177437b882d0bce165c312844b0b6a033a00ec67d068a02bc00e804480bf08ac02f40c187660f62057c13302f5026622f826480ff0b6c43981990959011e24b804707661702039c0af08e1017e07985b680a7125c08280478992125c236404587fe27c2017c76f08921dc4011c023005e0114023875900be1dfc062805308321e4202fc02f008e0114412861700a6234c3c84053808e00bc4034047808a011c469805f00a6011c0398045004600bc3ea807f0cfe1bdc2ee8bad0a621c94452407f804600bc022807f097a179c4dd407f8faa07d43c387a1056603142ee854d0df21a04392825880e70114011802f0faa01cc24e85dd0dfa14c422040738046017c24e80470bf623d437b882d00e612ec26a84d3045e2b1c2b281bd013101ce238846d01ba0d2a02fc045008e234c011802f008a1f540238109022e017c37b882d0bce12f43038603024a0be42c581710c722abc56882df00fd017e2ee86fd0a62209c44580c100be01ca092c117021200bc40f882080ff21bc498854d00fd0446124847c8213011424e882680a701140298047804600bc3ea80450c2e011c2ce88250ff20c443aa86c11446287429c893d0f0a17d2029c023005e0fe2023c023005e1f54022850d084e185c2ce8825168e042417e8125048e0acc029813f008e1c7438d87210d06198c31488a504b607642278b8d0536044409681530076199c3288058827f0b9c3e1862b0f450496011802f10e904263c3878b0f1a1e042c78545042612742fa40a18bda029417d4049886612bc28840458212008c01787d5008a0124050879902de04fa050c023005e04240228049024a179c3ea8427014206bc38e871b0e421a0c31286630c5217742278101048e0bf415988a5171a0ea412d829b025a029c0f889c70c9219bc30c850b03a906be011802f02120114024813f8bce1c32092c7d50ec605bc1c440a18faa1efc3c3816f058101262f387d5097a07d43cb87bf0f0e1d8402485350249011601187d50212127421b804b008a174c2f487570f1217ec1588502808b011424e843700461f5408480a10e3a1a0c31285dd027e14d43cc413f80461f542ee804b0212031c46781018a6a1e22063c5350ec5028625d870c808b031c24e843306be10dc084865f03ba008c3ea847101421b3c02285ad020207042fd844511d60c3c2b282b110560dec2c5813f02e608242f4827d0c6105c630382f90b99042608b81090e3a) (ReplayFast.packedGroup 6 0x8b63aa801f042608ac043822d00ff01fc07a422d803e084c11583910a62177437c800108cd08ae30784c914621a9c11e86b4810f084c043801e844314f429d8744810f124c46984370992026c110846d04f2298c36880870889026e24984c90135089e34280b28443124c26480b30135087e0fa872284271dd410989a080b301bc19185650ac603dc0d581c907720b4c02c42138eea007c469823081e3127c01340cb8bba1bfc37b86dd105a07d2019c0cb01e1007600e8032826f007409b4005800a1afa072c00501c9082600e8858840f00741e34203800a1152100c005096d07f60028b2681d7001407541f5803a0cea0f9c01d106107c600e885e83d7007450441e5803a168a0f1c01d0a6d078600e85d083bb00742cb41d9800a1a5a008c01d002106ce00e81b283ab00143d641d1803a10d20e2c005074106c60028954835f007433841a3800a19320cfc0050c8d066600288fe80ef001403b417f803a0eb20bdc01d080105d6002817e82e3007446d416f800a2e2a0b4c01d0d21055600e885a82a3007452d414f803a28aa0a6c01d10c1051e00e85da827f0074386413d803a180a09dc01d0c0904ce0028612824b00143e7411d800a185208bc0050f3d045600287688223001439d40f5800a1eda078c0050f89037600287aa81ab00742af40d1800a1f2a063c0050ea502fe002878e8107124c236406985e2020c57940558c1e035200fc777018a007c0348005003a14d42ee86f7105a1bfc36e80550ed21d843ac85850e2e16c40604055813e16cc02a801d0a6a177437c86810e1617bc1658797086a00b40a680c680ab14d42ee85850dee20b437f86dd0c4a030402a879706021aea02ac01d0a6a17742c286f7105a1bfc36e80c10e2e1db200fc09f0eaa007429a85dd0df2000427e870b0b0a1bdc41686ff0dba19ec03480550b06168c3ba85ef0182007c26086b10c0e0ed407a80bf0ed60374068894481bb0074210847b07561182068c01d0a6a177437b882d0c0e0be406840bf803a01a429a85dd0df213f4385858500021bdc41686ff0dba1dd42f780c109820c5c33e80bf003a015430382f911d62514068c06f015a207205fc01d08f6080a05cc06f0552083c0c484d3077211da056c49b017d01a6062809f015a0154034801d0a6a177437b882d0df216cc0c380dd092600b43ac80010ade1dfc3cd802f00de11c425d84cb0c0e053c01a402d803a14d42ee86f7105a1bfc36e80b90b0616143818629005a03c418083ad09fe068a016c01d0a6a13f42d180b9018200b4164867901a210d206ec5350bba1bdc41686ff0dba02e42c1858501c61db2034c0dd015a183c04f805501aa007429a84fd0bba1be438585850dee20b437f86dd0b4615ec11f860f020a01a442c85d501da1314563860705f204445ad848b081e1382088c843021309cc3c04069820a15ec3ab80fb00d1041600e85350bba1bdc41686ff0dba041415f88d8820b00742c2853509fa168c2c185d512b2289207dc60f0652089c56a40d5892613244db8a31013502b604f80dd0eaa03143b286f90e16161456087030c521bdc41686ff0dba000402a80d501f61d043a180ad058a017c06040fb8e161a04369814d09da1db206ac01d0eca1be456086f7105a1bfc36e860f09fa168c07d8ac701aa04062ab80f281f70074385858501da046c26885d509ea216424940f38c1e2b1c2e285c7081226f2071c01d0bba1bdc416826d0c5e0b2446c40d58c1e035206ec945013d035e04489d5094a08f406a8051101a2b1a06ac41110a60222033c4c900cd033e00e82471079033600e8a60819700144b54087810e2b6202cc1550069006e00d8149044209c4130831f0496045432e80588193183c1f7884e818f035406b8260808f0484023405f803a1a2a02ac055018900ae00e802b12e2017a062c00515f9030600e825680ab01544ce40b9803a169411d405580aa1dc2056c01d10b20b2c264843500de02b2057c01d059610d406a842480cf01bc238405580aa1dda031c4c9082228c427984710c1e0d6a02ac8c10a6a1d5402a809f003a018c2ee86f90dfe1bdc38581470dba20b42c2840100ce160c27586370cd605ec479837b0bfa1cfa04fc0050ef9018e3ea86c9029617f414f83f5108501563aa800b0a6a018c00e85dd0df21bfc37b86250e16051c36e882d0b0a1004033844b0e4613f42d1858309d618dc02a866b0e5605ec45585868113104451884fb09ba213a03fc0050fd9019e00e8543029a02e437c86d30e161a040a385850802160c12e862f06b204f2031c0050641011e1698046803b05a4002c0050d5a0072029c0530119007600e800511422672024c57b08d5011e0c4833e808b0a1c08e8067013d007600e8049008e19cc022800500a7000c4964047808e01144ce4047808e127400e8053008a1b7c32f4053893a001403f85fb05d20dbc1d989a4808f011c0058053088e1f5c4288212808f1dec044800b008e014c00e804500c60db418883fb0425018e2a48063042502260058053003a01fc3fc804500c61ba410940638b1e2082029c0450ee90126022808d003a011428a801d008a012424e813a809302240318015003a0114029871d0c4a1bf41b689770091022600e8005011214941b6899503ba0a5c24e84b10cb229bc07d407f800a1fe40444063808a)))) (q (q (ReplayFast.packedGroup 6 0x29c162876f0a9a14ec0e88479071e10dc219888d17860dbc2f040a793721caa050c01f1386023e11384a509521782027c0e30fde0f241e2865702d210ba020c755003e010402740718a7a1c8a027c89511a61dc2020c09f003e084c01e803900820204469800109b2006c11d847f052a1be437f86f70e161b7441689ff0e8607d41528999158e258200dc7930e8e0b1429e800903a21be437b870309061a04416862903c2191400d80e28083234c2a58411030e17f41bd8385006a07bc2d0809f0ee2106c3b6842b0ef21c3c38485050db6051c416852f04921b143228486807300e4000803d042601041858047009e11aa034c45101b9013e268811b0c1e01ec55484f5021a103c06f8200808f134408d860f057213d44eb880c808300e40008213003e01a406e810f01ba01040ac804713aa08f4027810880d300e4000821300d211ac3078123042a08dc0c78489056220d43ca853108f20742034c2130c1e007c0ac8041008e2754038823d0a62177437b882d009e01a42778b5b0b1624fc17c889a809f183c09187f3031e0cfc01a884f024d011e0ac860f10f610dc01a8189046e1d9c44d404182b2183c2a680fb00e221ec21b818909ed00e6109801f000200f400ec0870a96183c05b801d00820054216803915aa0cbc1794041816e234c2a584110c1e0e943fa8385040200d411b80468073183c0a58123031e213a00ec0b711a6183c0fd823f0b0e080409087bd008d000605f801d01da00f43b58001022a045c0b782470072037429d85dd0df21bdc3408663036620b445280cf03460194362812d014e1fc201cc001022a1dac05f81170566091c0b7801d007a084c00f88d301ea106c22580d50222134418c831b023201ec027853d018e004c186809712420432000c76b017e00f4109801f0a1a16cc05a80010eb20bf401c875b0a76028201cc2fd003e10442a588d30eba11fc4b3808f0e2a162c3148a1f063100063b580bf003a03b401e821302c602d426c801f0716234c02080010e36091c03286c50c6a1af4229847f12ce06bc38780390e2502fe3aa801d0426007c05f876a810f046c3078086817f027c00086f90bba14c408d860f09a213d423c80be810f1044411401d803a027a038c9d5047a03cc2e785c71272212403884ef12ba085c00b8341043206a4148401d803a1d52038c9d50a2e1b4444585cf127201c4271887708890076043801c817f1c9413b408788f2007c3b582bb04ee07440a0821c80d30a441a1404f8836091c2ee84250df21bdc0278251036620b4284861d029d00e6000871b00ca00e431f40418102112c03440398d46194c15d82470072114c02082070a1204da00ec087007a007c28685b30196007408a87570eb61d6429d82fd0143177442386f70e0605fc2418234803b032c043803d024a045c05f816f01ba091c29d85dd0df21bdc331882d033e028436280650582116c053801d0c7d04960658087024a119c0b1c0010df21774098c53b0edd049605a803d086e012c475830f04b606bc33f882d0d1204fc22b856b0ed5032e3aa80cb013d043e22480f48213114408840cb8426183c043803d0196119c000846b0df21c6c09185dd09ea14c425d80f3027a03de12284491269032e307801f086e10cc1c7887b009621dc1b78035077a08dc0658109048e000415d871b084a14c42e3858b042e04f41cd84bb13961112065c60f062e048c13c8227016613ec36881b90b7614c42b382330bb9021e109801f11a6104401e80b7019604543ab875d0eb202d423f82fd07ba021c0f8406980021a7412387930e5e0bf403440cb803e084c05b803d0ed6032c12388d30a96104408b816f01ea0acc20d80d507520c6c10d810f09e612ec47d8125158e139a06ac69f0d3618940a3882d0bba148c46840cb842600f400f80b70ed6091c46980b500021be438d85dd019612ec160813d0f26148c10340cb816e1044279810f00021a74187831b0ed902de208860f09e2213c11b86a6810f12ec420403d8eaa027c04387711182007c1098087045a032c3b880d50bba112c29e87270a961044264811f0e7e17f4009803d070a0e0c3fa88e9004e11dc0b180b708de18b401a40d58426021c116823101961dc414a84d90df21c2c0bd87030c521bdc41686ff0dba18f433b876d058a078402f81eb10721de430083e107c614142bb824302620352065c231045a084c03784c908e211e424c86b501ee070c2c5818b055e0ac417c868f013d02663a387b30a7a032a02cc19503120164563802f092a026435a4231845a021c109801f045611ac264860f02462aa427a840f08121ad456a8189139d08b6043809f046208b40cd424d82fe211c37b8703091a08d6416862914962884373422d8426021c116809f046202d426c823508cd08c61188754849711e4420423b867a1772118c05b0bba08c419e42398efe00243a04231845a021c00f80b50426132426c8231046b0c3c000871b0d3a01943b6805f03d508c62088783089614cc394811f0bc1016e02d86f8845b021c109801f0456066c00f82130456021c03f801f042608ac116860f062e1324043823104661774298846b08ce26cc091800109ea1c6c35a823d0e7e1a1c35785c684671be437f86f700021b74416874103ea1e2a118c23f003e1534109860f1212212410b884308d5) (q (ReplayFast.packedGroup 6 0x15b40f985810afe068402f87790c3e25640c883db03ca16dc28385090436186444983bb076600dc1718a5501b216b402540b78036001401c822b1385006e0008053000b00042ee8039017e006c4098817004a033c05b8004819f00041b6835d132903360008813102e009417081670c1e08f43f381ed041a2e64361835d109e1464218887b01a62b6200dc6f7105a006c0708174819707a4000401b800200e405b8837003502fe01c80b7016702d404d86fc815702ac0598038816f00041438886816b00041b68995014e0d72059c0010166204c40b816705c2036c39484510f020db457140b380021e1c22785bf0e5102be0f985dd108e1bdc3818089105a18a4510809794960f2c373408985fa05fa042c0850001017e24782bf01fd00e601c809f01120c3c02f87990f121ec40f980970f9214c456086e3088e1efc00087b108961cd403c85fc8147092c18d405f813e02243b5830f007214d43b8805f0ed902263bb80a3007215e4059877b020a251404480af08d502ce01c80aa815f0004264860f02460a1c0d384f48113000426489450c1e1044043808909f201d419b81a6815700043c184670896000c39440a3800200e4029409783e609342ee405f856a177442386f70e0605fc246882d0c52161416088d100be116418c407580ea2512041c44903a901d656385ca80a301dc22381988073027c028803900ea02ac3b540758002124c264843708662514041813900ea11c417a80850d9e056c0e0898e80a3014404f4063800205840ab89d505790156000823f0a020a141ab857310fe103c252852b023621ec5ad895d0349014601c805101560152028c001030e06c43c485b3005a1dfc280823f00c610cc4ea894505c201441084063800214d42ee86f90da608fc14284fd06aa144c4a281410af6069403a8173041a182c36c40558002061c01c84931486015404b87d300c61b8a04bc5dd0dee1c0c416862909b2251404b82b50582017c46882fd06320f940fb8838812f0004249843314861324041813900ea0d1c0318a9e80ab00e40d8809700aa1dfa01cc09f01461dac56087650df21bdc41686ff0dba1ddc2c280390ee9028e0c380a3012e02bc00086e301fa0e52057c2b5062e0c3c2ee88470dee1c0c0bf882d0c520c6418d8a4b0796187c0a740a38ed61db405180ab820a1dda053c49b0df5028e0008945068e0ecc5e380a18936134c09c409783621e242d9802c811f094c000404b8d6a11c2015c3d10865001e0ee800a8003023c025809f0eaa000426c82c5000e1f542c88539157616040f9802b02e2074437c86ff05fe123424786810dd61b74319861f13ce19940c8852713e204bc4f7402b858a001c3ea8539157616040e886ff0dee1c0c36e882d0c5215fc015408f800e1db2015c2c500be07742c8853901c600ac2488223070d00ae0718491015e175c124831d03ca121a000c09f0002001c3ea87550ef61fa437c86f70e1620b42c081750eea17bc260802b03ba1db2038c4950145016e168892e807b132435a8139025500ae0aa8574801716542ba4007813e002c0038754803f28042b2808f03861ad2003c03d00b601c414a804b09b20c5c00387e90df21c2c10485810afe1fa437b882d0dfe1b7431386eb0e7e187c3498096800f007c0c387e90df21c2c10485810dee20b437f86dd0dd61a0429c857f052a143426c83170ada16440f98595027a12ec26287790d2a001c066802b02460ff422484f3033a27543b840078a721c9c34a817903fe001c283831c80e300f402d801f00960a5426c831703e60be40508771014e01c2050c1f30a7216440b887e90df21c2c05040a7892609e4059815d0ac1028605085810afe05ec30f40a181f21a4c363817d060d016e02d8754812f14e42c881f302e2131418380cd02ee00ac0c9838d0a59016e025805b0fd1023e0178183006901c624985250135013639c847308a21fe43d440078c6e18cc3338153009a001a01ec03d062e26143ba804b12a2000429c883f0b2207cc37f86f702e21bac41684bf0982137c0668694809700043bd403d8eea002c00f8187062e0004223844d0ee21fe437487a90bba16440f986ff0dee05c4375882d09be02aa000c00b000100e638585eb1406030200dc01500271bf42a5899506da149407483a7081a080a000c0010026066c0098001007200f4109807f003608842ee86f90e16073421587708037028423540138eaa007c0008039007a14342d980130442027c2ee86f90dee18943858681105a08243b682c513fe078423c8483051610dc373873f0096052413040138426000400f808f000b274c3934001813e1d54109801f11a6152c208801b0072000401e8097058a004c002877108fe0744020c44b00e10016469854b0822134408c807b09e6111400280eb00820c141c986b70a39004e469854b082212cc268811900f6004c27980050081025e268879308961cac08c807b09e6111400280410726145a020c7f502da025a00dc755016a010401c8001007a084c00f809f003611ac11085dd0dee20b431280b7014e07841458778816f2b1c05b889d15ca205c17b8bc28037136404080bf003611fc0da82c503a2112415140bf84f2074c3b682c50ede14ec2ee81d10dee120c41681e101c502de5638aae816b010401c8213013e028423580a1003e) (ReplayFast.packedGroup 6 0x15e03781f90079013e0018009006204744968001000a017c001806b041500c600080310012215c19e40318002000c00488570fb600c4038850d0b6600ee3b88011811e177437b882d0df219ec38586b90c4a000c0408005052a106c23f896703be1db43228151009e053400886e7076e0f241e2842f02d200ec02b404f8bba1be438581510dee20b4322896703be106c23f86b90cf6001414a82ff0d8a013a018c03100120004208854b0992047c2998661004d012e29e874680630024038899c8013002404f402188fe1dc2006c0010926290a004c0090042003400187db15821d9402286ff0dee1b74416877700061f6c0e881df0eda1914025400d8002000c010800d00d60004002843713aa12a4252894505ae070c1538103060a0ab401884db017a0ef2022cac108fe071424187470f62018c019c58503c6038a010c001001a00144a2806f00ce125435a8a3b09d10036019892d001200cc022800100d6001421b87e107ae080c5d1837300420032022c033125a0004002806b008a000424f849b128a009c0378128808b290c0004033801200cc022899c80970b240604045800a000403584370fc20da44a28a3b04062e8c01080df103605aa019c005133a00040358a430872127c24d835f004e2e8c0ad846f0251002604f8033001200040eb81870b66000c04e81cd005a2712004c001001200ce019892d00060152019c001000606344ce4019899211b2004c1d700f1000e000800500960024019800300020b3c3d78019050e156402240538dee20b437f86dd000a0a543a281f50f4d012e00080050c22014c02580f480a7000400280090c2223f4025c0010012014a019c0ab000100260198009003200040028611059e24b4091860f0096063c03d8214806700040028611050e0b3c02e81431259008e00082cf01710016002802300661f6a031c0630f2500ce002802314ba000401980c50482215c4e140378e8e0a0c3974023800a00dc0118946806f000401b80031385011600081230cc20e5c02282550121014e0018082806f008c00289470b7e0002011c089014e00dc03f846b000a014c04480a7006e09bc01180330145008e00081650246019428f83d307ae0d942798023109e071c0e740a780660312044c0530066001413780c500020594134806d102e0b84044409588960662029c03300a6031437e8037800229e401b82e280a7000404a824100a50256000803300ba01dc22681d480d3229c00040338066001403487db14ba025404eca5d0fb6270c03cc0010bfa154403c409583ae0002034c99d0002001452e87db031a2bba031c27f0e8d015604a800080670154019811100d20154002803302220a0c063857b00aa07f4019c055001203740548055001200ca02ac001014e183c002826f00aa251c00181230032027403d8215046e0d0c1a082b105c60be4112879480ab029c002826f015e012400080af047e183c409806300aa069459e886902360ae41a340af8002210c0a180af02160c54171840f118902be000815f0285029e0008005014e251c055c00315dd029e0008053000a029c2df86fc814f000411f826f0aa20d1c053840d06d20e742e484330872162c23c81db0562038435440a98002112422880f50a020442005c6450015028e1ba856d1365026e0008ae306ba03c421d409790ae0002044c0011626059414287e703b501ce3fc80ca80e30004035899480bf20dc000403981ca24b2004c0030001001604f800100e20014187805f0072025c3b68073056a00245d4870912ce1dc2004c0010eda16cc286855b106e0224004873e80e7000401c8005012e1db441b8072812f00141878039012e1dac000850d106e234c11080ae812f00143b6408985fa1be438180890e1618a404b866c80e7017c002878304721d0423f841b0df21bdc312853d03a21ae441682c705921b1432281e101c618d41db83c90cb60d9c054405f8002017c038c005061e1db401c850d03e61e3405786e9128614f43eb875101de16a202fc005061e02ac26c805f099201c404d853b0a7a2ea4384869b0ede00141878039082201cc05d82b5014619b205dc0010f261d0c22580ef0e5501ce00087830e82112c077872880e3000405584c9000a0c3c02f8039106e01cc38e86250ee21774298853d0c42112c330841100e21c8c08f802680e7132426c80bb027e05342c585a5035615942b1883907660ee4076803515ba06f435a8073004d026e00280390a1a177437f86f70dba20b4117809b0a0a1c6451081e50b3d026e599809b0f1502ae4ce805f800200e402f8039015602de29887e3026102ae002830f023a00e428685dd0dee20b4510813b0b1608141d7809b815e1e6a002c005013d006e0008813102a006c067855880cb00041718a7880bf1b2c2498a430135012e195800080370dbc0128029003500de1b58902803700041c08814800b000401c80050a62006c00080050a6200e441b82210fc6000c00a803700be02da00dc6e90fc6000c29c8472800b02ac2ee801b000a200c3bd40058002001401c8837006e012c00a806508d602de307854b08221a9c21483a5046e0fda032c46b00bf152c04380f280970004143842d138500de02980008037000400285dd0dee20b437f86dd0dd61be438580ab0072006c26480b702ea1dec3b880650b22))) (q (q (ReplayFast.packedGroup 5 0x244e1400d8c8a0302004c00d000a000400b80a90302006423c8437086600242d381cb06ee013c0814017800a005c00680010006107400c847b09061e5c3df80330e9500660008003083a00140e882b106e2040c14c807e802f02b4037807b041e0ab405281c301e1003600280230002000c4a38317052a003423c81d1002e1bcc00c8583018601f200bc047002e040200cc003000a1bf4101802507a20f5c47280ba802f183c06b400d800a10cc21b806b001222740e580af158d00260678085004e070c07340018002000c004809503b100260068001030e000c2d98a5d0012000c590844b005a1cd2004c0030e5e1e4c00487b080230c240e480bc801b00043b8800308961a34024808c800300042d980c4800300043bd4009850200b2000c9450012000c0008a5c8013251400081870eda00b43bb4001800a02240018057003e08fc01f809d018e00041bb836307620d4c0c2834f0706062400b80cb11c606b2001c09f0012003400180078a7220ea001c005000600240288071003200e400687db004207443b881df000e0042005c5dd0dee20b400540078006177437b882d0eda0b243228006802301c42868010801b0014004805100e200e40068031012e02e4041851f06ca2e7405588e50145006626481330032125435a807b017200ec1cc80810206022c0df84450a3e0d34055401989920064238802f09ea13c405883cd07ce01ec05c8027006a024c01d81bb011e07b2038c0091519019e0e180630315015624d849f010200ec0134051933a014400480bf00ce01c406a84370ab2127c053405180aa0024028405580060024002806700aa10dc21c83d709ca01ec0408299031500060ed800081ab039400040d3839e0002067c5470001032e2b98000818f099c000403f807e000205fc241000102f65028000817722d400040b98c960002057c145000101860308000801f003c00040ab86620002054c8130001029e40a8000813b0d1c000409184520002021c0430001023e0f380008113044c000408394f60002040cba3000101fe45d800080fb023c166407b9476000203cca3d000101b6488800080d701b4000406780d60002032c26b0001018e16b800080bb0b640004057859e0002027c263000100ee0b3800080630594000401f850a0002006c2890001002604f80310012017c110800d000a002402f850d0b66007c01c80030fb600ea01cc00100d61f8413c836f064d007e0068031001200e4000400d800a00c4004805f00061f6c2ee86f7105a013c00680570276162c00f80f680af13643ed85dd0dee20b437f86dd000a0be402b87790cee1db43b7859b00f9) (ReplayFast.packedGroup 4 0x2e00086e315821f4c2988005012200fc04e80c7081a00261ce800e8003027c004800314ba00240008005000601b44a34009801228bc00880090bba1bdc41680130ef61db400681dd0b02002a009c00309660004002806d00220024001801b00e61bf2008c0110ee2001400981c9036e01ec1b84013800a02940008003016a028402a85550135002600480118896000c39340098012000400180050ee2017c00980150526005c00880a9102d005e012803b00f1004e0008003016500460018012801317740008005062e01b400480110896005a008c0110001002600085dd000a01b418b80110012005c22888d300a5005e37b882d0dfe1b740018005052a087c39b401180060014008808d08d6007402c40118006234c06686fc8003000404f400d890a0b240e8400180022512004c003000a0a5401b80988003000c00081d9012a0004004800303b20014227845100ee0754054806700510026000800500ae000c0ec844f08a201dc0ea80a90052016c0e18189055a278c19c40018012004400b80010006107402281d103be1d9437b882d0dfe1b7459082c9001a006600185bc802f00140378017007a018c2744017800600240464011800a015c0008009133a032430780110006005c0438411158e00d403a84f9113a0ce419b8042802f)) (q (ReplayFast.packedGroup 2 0xd841b5806500c21782002c0010a620014031805d032d002e00480b7000100260058009000214d400c400b800214d40684009928a002c00086e315821f4c00280890012072c0698569020601ec1b4802a801300042988005026a002403d802701be1bbc10782a906be0c4c083806880130da420680090871) (ReplayFast.packedGroup 1 0x1400080070012000c29c804c800b002c00280010096000c02040058016000c2358009000214c444680090062000429880050a42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434473 : (runProg 6 (evenMask 217) (s2434473,get4 s2434473 0) p2434473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h44 h54 h58 h59 h64 h107 h122 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u51 := (R (R (R Z4071 u27 27) u91 91) u115 115)
  have u60 := (R (R (R Z4074 u27 27) u91 91) u124 124)
  have u63 := (R (R (R Z4076 u27 27) u91 91) u127 127)
  have good : Claims4 f s2434473 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1129 7),(R Z2034 u8 8),(R u63 Z3231 63)⟩,⟨Z527,(R u60 Z1394 60),Z2336,Z3564⟩,⟨(R u71 Z723 71),(R u63 Z1544 63),(R u57 Z2496 57),Z3863⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1773,(R u54 Z2768 54),Z4078⟩⟩,⟨⟨(R u70 Z277 70),Z1174,(R u57 Z2081 57),Z3321⟩,⟨Z580,Z1457,Z2363,Z3619⟩,⟨Z781,Z1614,(R (R Z2593 u118 118) u122 122),Z3886⟩,⟨Z995,Z1848,(R u63 Z2821 63),Z4102⟩⟩,⟨⟨Z391,(R Z1210 u72 72),(R u123 (R u107 Z2215 107) 123),Z3386⟩,⟨(R Z631 u69 69),Z1492,(R u63 Z2392 63),Z3735⟩,⟨Z845,Z1638,(R u60 Z2661 60),Z4034⟩,⟨Z1037,(R Z1902 u69 69),Z2903,Z4142⟩⟩,⟨⟨Z453,(R Z1295 u58 58),Z2300,Z3473⟩,⟨(R u70 Z670 70),Z1518,(R Z2459 u64 64),Z3810⟩,⟨Z882,Z1722,Z2742,Z4055⟩,⟨(R u70 Z1086 70),(R u7 Z1973 7),(R u57 Z3111 57),(R u70 Z1086 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1144 71),Z2045,Z3304⟩,⟨Z555,Z1415,Z2343,Z3589⟩,⟨(R u71 Z730 71),Z1562,(R u57 (R u51 Z2503 51) 57),Z3873⟩,⟨Z953,(R (R Z1795 u67 67) u115 115),(R u54 Z2777 54),Z4083⟩⟩,⟨⟨(R u7 Z295 7),(R Z1187 u8 8),Z2124,Z3339⟩,⟨(R Z601 u5 5),(R (R Z1477 u89 89) u125 125),Z2368,Z3645⟩,⟨(R Z789 u72 72),Z1620,(R (R u51 Z2616 51) u59 59),Z4018⟩,⟨Z1000,(R Z1874 u5 5),Z2836,Z4109⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 Z1225 57),(R u60 (R u44 Z2237 44) 60),Z3412⟩,⟨(R u6 Z641 6),Z1497,(R u107 Z2409 107),Z3756⟩,⟨Z856,(R u1 Z1653 1),(R u60 Z2667 60),Z4039⟩,⟨Z1045,(R u54 (R u6 Z1924 6) 54),(R Z2908 u118 118),Z4149⟩⟩,⟨⟨Z460,(R (R Z1319 u89 89) u122 122),Z2311,Z3501⟩,⟨(R u70 Z677 70),Z1523,Z2470,Z3823⟩,⟨(R Z892 u66 66),Z1730,(R (R (R Z2751 u113 113) u118 118) u125 125),Z4061⟩,⟨(R u70 Z1097 70),(R u71 Z1991 71),(R u63 (R u57 Z3118 57) 63),(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u71 Z1152 71),Z2054,(R (R Z3311 u124 124) u127 127)⟩,⟨Z564,(R (R Z1425 u91 91) u124 124),Z2351,Z3602⟩,⟨Z755,(R Z1584 u127 127),(R u54 Z2554 54),Z3877⟩,⟨Z973,Z1828,(R u63 (R u51 Z2811 51) 63),Z4090⟩⟩,⟨⟨(R u71 Z312 71),Z1193,Z2161,Z3373⟩,⟨Z616,Z1481,Z2374,Z3670⟩,⟨(R u1 Z804 1),Z1627,Z2647,Z4023⟩,⟨Z1004,Z1884,(R (R Z2858 u115 115) u127 127),Z4116⟩⟩,⟨⟨Z433,(R Z1237 u27 27),(R u60 (R u44 Z2243 44) 60),Z3418⟩,⟨(R u6 Z648 6),Z1509,(R u107 Z2415 107),Z3775⟩,⟨(R Z866 u2 2),(R u65 Z1679 65),Z2692,Z4044⟩,⟨(R Z1055 u69 69),(R u70 Z1940 70),(R u57 Z2924 57),Z4163⟩⟩,⟨⟨(R Z469 u66 66),Z1386,(R (R Z2325 u105 105) u125 125),Z3519⟩,⟨(R u7 Z694 7),Z1529,(R Z2482 u108 108),Z3835⟩,⟨(R Z897 u66 66),(R Z1741 u66 66),(R u54 Z2759 54),(R (R Z4066 u27 27) u91 91)⟩,⟨(R u7 Z1113 7),(R u71 Z1999 71),(R (R Z3181 u58 58) u64 64),(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1158,(R Z2063 u72 72),Z3317⟩,⟨(R Z576 u108 108),Z1439,Z2359,Z3613⟩,⟨Z772,(R Z1609 u64 64),(R (R (R Z2589 u113 113) u118 118) u122 122),Z3881⟩,⟨Z981,Z1837,(R u63 (R u51 Z2817 51) 63),Z4095⟩⟩,⟨⟨(R u1 Z370 1),Z1200,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3380⟩,⟨Z625,Z1487,Z2381,Z3708⟩,⟨(R u65 Z821 65),Z1634,(R u60 (R u51 Z2652 51) 60),Z4028⟩,⟨Z1031,Z1892,Z2890,Z4132⟩⟩,⟨⟨(R Z443 u2 2),(R Z1291 u58 58),Z2283,Z3445⟩,⟨(R u70 Z661 70),Z1513,Z2435,Z3784⟩,⟨Z875,Z1710,(R (R Z2698 u115 115) u124 124),Z4050⟩,⟨(R u6 Z1069 6),(R Z1952 u118 118),(R u57 Z2928 57),(R u6 Z1069 6)⟩⟩,⟨⟨(R u107 Z504 107),(R u60 Z1390 60),Z2329,Z3550⟩,⟨(R u7 Z706 7),Z1534,(R Z2486 u108 108),Z3859⟩,⟨(R u51 Z911 51),(R Z1745 u66 66),(R u54 Z2764 54),(R (R Z4072 u27 27) u91 91)⟩,⟨(R u7 Z1122 7),(R u71 Z2004 71),(R (R Z3208 u118 118) u125 125),(R u7 Z1122 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1130 7),Z2038,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u44 Z540 44),(R u60 Z1395 60),Z2337,Z3566⟩,⟨(R u71 Z726 71),(R u63 Z1549 63),(R u57 Z2497 57),Z3864⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R u107 Z1774 107),(R u54 Z2770 54),Z4079⟩⟩,⟨⟨(R u70 Z278 70),Z1181,(R u57 Z2083 57),Z3328⟩,⟨Z590,Z1462,Z2365,Z3620⟩,⟨Z784,Z1617,(R u51 Z2595 51),Z4015⟩,⟨Z997,(R Z1849 u108 108),(R u63 (R u51 Z2823 51) 63),Z4105⟩⟩,⟨⟨(R u65 Z396 65),(R Z1212 u72 72),(R u123 (R u107 Z2216 107) 123),Z3388⟩,⟨Z633,Z1493,(R u63 Z2396 63),Z3737⟩,⟨Z847,Z1639,(R u60 Z2662 60),Z4035⟩,⟨Z1039,Z1905,Z2904,Z4143⟩⟩,⟨⟨Z454,Z1312,Z2301,Z3483⟩,⟨(R u70 Z673 70),Z1519,Z2463,Z3811⟩,⟨Z884,Z1724,(R (R (R Z2747 u113 113) u118 118) u125 125),Z4056⟩,⟨(R u70 Z1089 70),(R u7 Z1976 7),(R u57 Z3112 57),(R u70 Z1089 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1146 71),Z2048,Z3305⟩,⟨Z556,Z1418,Z2345,Z3591⟩,⟨(R u71 Z732 71),Z1563,(R u57 Z2505 57),Z3874⟩,⟨Z956,Z1799,Z2806,Z4085⟩⟩,⟨⟨(R u7 Z297 7),(R Z1189 u8 8),Z2126,Z3341⟩,⟨(R Z602 u5 5),(R Z1478 u125 125),Z2369,Z3651⟩,⟨Z792,Z1622,(R (R u51 Z2618 51) u59 59),Z4019⟩,⟨Z1001,(R Z1875 u5 5),(R (R Z2853 u115 115) u127 127),Z4111⟩⟩,⟨⟨Z421,(R u57 Z1226 57),(R u60 (R u44 Z2239 44) 60),Z3413⟩,⟨(R u6 Z642 6),Z1500,Z2410,Z3757⟩,⟨Z858,(R u1 Z1655 1),Z2685,Z4040⟩,⟨Z1048,(R u54 (R u6 Z1925 6) 54),(R Z2909 u118 118),Z4151⟩⟩,⟨⟨Z463,(R (R Z1320 u89 89) u122 122),Z2317,Z3505⟩,⟨(R u70 Z679 70),Z1525,Z2471,Z3829⟩,⟨(R Z894 u66 66),Z1731,(R u54 Z2754 54),(R (R Z4063 u27 27) u91 91)⟩,⟨(R u70 Z1100 70),(R u71 Z1993 71),(R u57 Z3122 57),(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨Z187,(R u71 Z1153 71),(R Z2059 u72 72),(R (R Z3312 u124 124) u127 127)⟩,⟨Z565,(R (R Z1426 u91 91) u124 124),Z2356,Z3608⟩,⟨Z758,(R (R Z1585 u91 91) u127 127),(R Z2565 u58 58),Z3878⟩,⟨Z976,Z1829,(R u51 Z2813 51),Z4091⟩⟩,⟨⟨(R u71 Z313 71),Z1194,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3375⟩,⟨Z618,Z1482,Z2377,Z3689⟩,⟨(R u1 Z806 1),Z1628,(R u51 Z2648 51),Z4024⟩,⟨Z1022,Z1886,Z2859,Z4118⟩⟩,⟨⟨Z437,Z1269,(R u44 (R Z2245 u43 43) 44),Z3425⟩,⟨(R u6 Z650 6),Z1510,(R u107 Z2419 107),Z3776⟩,⟨(R Z868 u2 2),(R (R Z1687 u105 105) u113 113),(R (R Z2694 u115 115) u124 124),Z4046⟩,⟨Z1057,(R u70 Z1944 70),(R u57 Z2925 57),Z1057⟩⟩,⟨⟨(R Z472 u66 66),Z1387,(R Z2326 u125 125),Z3521⟩,⟨(R u7 Z695 7),Z1530,(R Z2483 u108 108),Z3837⟩,⟨Z898,(R Z1742 u66 66),(R u54 Z2760 54),(R (R Z4068 u27 27) u91 91)⟩,⟨(R u7 Z1116 7),(R u71 Z2000 71),Z3200,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1163,(R u57 Z2070 57),Z3318⟩,⟨(R Z577 u108 108),Z1450,Z2360,Z3614⟩,⟨Z775,(R Z1610 u64 64),(R (R Z2590 u113 113) u118 118),Z3882⟩,⟨Z987,Z1841,(R u51 Z2818 51),Z4097⟩⟩,⟨⟨(R u1 Z373 1),Z1202,(R (R Z2168 u105 105) u122 122),Z3382⟩,⟨(R Z627 u69 69),Z1488,Z2382,Z3727⟩,⟨(R u65 Z824 65),Z1635,(R u60 (R u51 Z2655 51) 60),Z4030⟩,⟨Z1032,Z1895,Z2891,Z4133⟩⟩,⟨⟨Z448,(R Z1292 u58 58),Z2289,Z3446⟩,⟨(R u70 Z664 70),Z1514,(R u44 Z2436 44),Z3787⟩,⟨Z876,(R Z1715 u2 2),Z2700,Z4051⟩,⟨(R u54 (R u6 Z1073 6) 54),Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u54 (R u6 Z1073 6) 54)⟩⟩,⟨⟨(R u107 Z507 107),(R u60 Z1391 60),Z2332,Z3553⟩,⟨(R u71 Z714 71),Z1537,(R Z2487 u108 108),Z3860⟩,⟨(R (R Z919 u3 3) u27 27),Z1746,(R u54 Z2765 54),(R (R Z4073 u27 27) u91 91)⟩,⟨(R u7 Z1124 7),Z2005,(R (R (R Z3209 u118 118) u122 122) u125 125),(R u7 Z1124 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u71 Z1139 71),Z2042,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u44 Z543 44),Z1412,Z2339,Z3568⟩,⟨(R u71 Z727 71),(R u63 Z1550 63),(R u57 (R u51 Z2499 51) 57),Z3866⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R u107 Z1777 107),(R u54 Z2771 54),Z4081⟩⟩,⟨⟨(R u70 Z279 70),(R Z1184 u8 8),(R Z2086 u43 43),Z3333⟩,⟨Z596,Z1468,Z2366,Z3633⟩,⟨(R Z786 u72 72),Z1618,(R u51 Z2607 51),Z4016⟩,⟨Z998,(R Z1850 u108 108),(R u63 (R u51 Z2824 51) 63),Z4106⟩⟩,⟨⟨(R u65 Z399 65),(R Z1215 u72 72),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3390⟩,⟨(R u6 Z635 6),Z1494,(R u63 Z2398 63),Z3746⟩,⟨Z849,Z1640,(R u60 Z2664 60),Z4036⟩,⟨Z1041,(R u54 (R u6 Z1915 6) 54),(R Z2906 u118 118),Z4145⟩⟩,⟨⟨Z457,(R (R Z1317 u89 89) u122 122),Z2304,Z3491⟩,⟨(R u70 Z674 70),Z1520,Z2464,Z3816⟩,⟨Z886,Z1725,(R (R (R Z2748 u113 113) u118 118) u125 125),Z4058⟩,⟨(R u70 Z1091 70),(R u7 Z1978 7),(R u63 (R u57 Z3116 57) 63),(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1148 71),Z2049,Z3306⟩,⟨Z558,(R (R Z1423 u91 91) u124 124),Z2346,Z3593⟩,⟨Z735,(R (R Z1582 u91 91) u127 127),Z2541,Z3875⟩,⟨Z964,Z1806,(R u51 Z2807 51),Z4086⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1190,(R u44 Z2130 44),Z3353⟩,⟨Z610,(R (R Z1479 u89 89) u125 125),Z2371,Z3663⟩,⟨(R u1 Z798 1),Z1623,(R (R u51 Z2619 51) u59 59),Z4020⟩,⟨Z1002,Z1880,(R (R Z2854 u115 115) u127 127),Z4114⟩⟩,⟨⟨Z424,(R u57 Z1234 57),(R u60 (R u44 Z2240 44) 60),Z3415⟩,⟨(R u6 Z644 6),Z1502,Z2412,Z3762⟩,⟨Z860,(R u65 Z1670 65),Z2686,Z4041⟩,⟨(R Z1051 u69 69),(R u70 Z1935 70),Z2910,Z4158⟩⟩,⟨⟨Z466,(R Z1321 u122 122),(R (R Z2323 u105 105) u125 125),Z3512⟩,⟨Z686,Z1526,Z2475,Z3830⟩,⟨(R Z895 u66 66),Z1733,(R u54 Z2755 54),(R (R Z4064 u27 27) u91 91)⟩,⟨(R Z1105 u118 118),(R u71 Z1994 71),(R u57 Z3124 57),(R Z1105 u118 118)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u71 Z1155 71),(R Z2060 u72 72),(R (R Z3313 u124 124) u127 127)⟩,⟨Z574,Z1428,Z2357,Z3610⟩,⟨(R Z761 u8 8),(R (R Z1586 u91 91) u127 127),Z2583,Z3879⟩,⟨Z977,Z1831,(R u63 Z2814 63),Z4093⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1196,(R (R Z2165 u105 105) u108 108),Z3376⟩,⟨Z619,Z1485,Z2379,Z3696⟩,⟨(R u1 Z811 1),Z1629,(R u60 (R u51 Z2649 51) 60),Z4025⟩,⟨(R Z1025 u5 5),Z1889,(R u54 Z2863 54),Z4119⟩⟩,⟨⟨Z440,Z1271,Z2276,Z3441⟩,⟨(R u6 Z651 6),Z1511,(R u107 Z2421 107),Z3778⟩,⟨Z872,Z1693,(R (R Z2695 u115 115) u124 124),(R (R Z4048 u27 27) u91 91)⟩,⟨(R u6 Z1063 6),(R u70 Z1946 70),(R u57 Z2926 57),(R u6 Z1063 6)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u60 Z1388 60),(R (R Z2327 u105 105) u125 125),Z3524⟩,⟨(R u7 Z700 7),Z1531,(R Z2484 u108 108),Z3854⟩,⟨(R u51 Z902 51),(R Z1743 u66 66),(R u54 Z2761 54),(R (R Z4069 u27 27) u91 91)⟩,⟨(R u7 Z1118 7),(R u71 Z2002 71),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1168,(R u57 Z2072 57),Z3319⟩,⟨(R Z578 u108 108),Z1451,Z2361,Z3615⟩,⟨Z777,(R Z1612 u64 64),(R (R Z2591 u113 113) u122 122),Z3883⟩,⟨Z990,(R Z1846 u108 108),(R u51 Z2819 51),Z4098⟩⟩,⟨⟨(R u1 Z377 1),Z1204,(R (R Z2169 u108 108) u122 122),Z3384⟩,⟨(R Z628 u69 69),Z1490,(R u63 Z2385 63),Z3729⟩,⟨(R u65 Z830 65),Z1636,(R u60 (R u51 Z2656 51) 60),Z4032⟩,⟨Z1034,(R Z1900 u69 69),Z2892,Z4138⟩⟩,⟨⟨Z450,(R Z1293 u58 58),Z2297,Z3470⟩,⟨(R u70 Z667 70),Z1516,Z2439,Z3789⟩,⟨Z878,Z1720,(R u54 Z2707 54),Z4052⟩,⟨(R u54 (R u6 Z1076 6) 54),(R u7 Z1967 7),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),(R u54 (R u6 Z1076 6) 54)⟩⟩,⟨⟨(R u107 Z513 107),Z1392,Z2334,Z3555⟩,⟨(R u71 Z717 71),(R u63 Z1538 63),(R u57 (R u51 Z2490 51) 57),Z3861⟩,⟨Z925,(R u51 Z1752 51),(R u54 Z2766 54),(R (R Z4075 u27 27) u91 91)⟩,⟨(R u7 Z1126 7),Z2011,(R (R Z3210 u118 118) u122 122),(R u7 Z1126 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u71 Z1142 71),Z2043,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z554,Z1413,Z2341,Z3570⟩,⟨(R u71 Z729 71),(R Z1555 u27 27),(R u57 (R u51 Z2502 51) 57),Z3868⟩,⟨Z951,(R u107 Z1783 107),(R u54 Z2776 54),Z4082⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1186 u8 8),Z2117,Z3335⟩,⟨Z599,(R (R Z1476 u89 89) u125 125),Z2367,Z3644⟩,⟨(R Z787 u72 72),Z1619,(R (R u51 Z2615 51) u59 59),(R (R Z4017 u27 27) u91 91)⟩,⟨Z999,(R Z1851 u108 108),Z2835,Z4108⟩⟩,⟨⟨(R u65 Z405 65),(R u57 Z1223 57),(R u60 (R u44 Z2235 44) 60),Z3408⟩,⟨(R u6 Z638 6),Z1496,(R Z2404 u43 43),Z3752⟩,⟨Z854,(R u1 Z1644 1),(R u60 Z2665 60),Z4037⟩,⟨Z1043,(R u54 (R u6 Z1921 6) 54),(R Z2907 u118 118),Z4148⟩⟩,⟨⟨Z459,(R (R Z1318 u89 89) u122 122),Z2306,Z3495⟩,⟨(R u70 Z676 70),Z1522,Z2469,Z3817⟩,⟨Z889,Z1727,(R (R Z2750 u118 118) u125 125),Z4059⟩,⟨(R u70 Z1095 70),(R u71 Z1988 71),(R u63 (R u57 Z3117 57) 63),(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z1150 71),Z2051,Z3310⟩,⟨Z559,(R (R Z1424 u91 91) u124 124),Z2348,Z3596⟩,⟨Z739,(R (R Z1583 u91 91) u127 127),(R u54 Z2548 54),Z3876⟩,⟨Z972,(R u44 Z1819 44),(R u63 Z2808 63),Z4088⟩⟩,⟨⟨(R u71 Z311 71),Z1191,(R Z2142 u58 58),Z3372⟩,⟨Z613,(R (R Z1480 u89 89) u125 125),Z2372,Z3665⟩,⟨(R u1 Z802 1),Z1624,(R (R u51 Z2620 51) u59 59),Z4021⟩,⟨Z1003,Z1883,(R (R Z2857 u115 115) u127 127),Z4115⟩⟩,⟨⟨Z431,(R u57 Z1235 57),(R u60 (R u44 Z2242 44) 60),Z3417⟩,⟨(R u6 Z647 6),Z1508,(R u107 Z2413 107),Z3763⟩,⟨Z863,(R u65 Z1673 65),Z2689,Z4043⟩,⟨(R Z1053 u69 69),(R u70 Z1938 70),(R Z2911 u118 118),Z4160⟩⟩,⟨⟨(R Z468 u66 66),Z1375,(R Z2324 u105 105),Z3517⟩,⟨(R u7 Z688 7),Z1528,Z2476,Z3833⟩,⟨(R Z896 u66 66),Z1736,(R u54 Z2758 54),(R (R Z4065 u27 27) u91 91)⟩,⟨Z1110,(R u71 Z1997 71),Z3158,Z1110⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z1156 71),(R Z2061 u72 72),(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z575 u108 108),Z1431,Z2358,Z3611⟩,⟨Z771,Z1587,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3880⟩,⟨Z978,Z1835,(R u63 Z2815 63),Z4094⟩⟩,⟨⟨Z368,Z1198,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3378⟩,⟨Z622,Z1486,Z2380,Z3703⟩,⟨Z814,Z1630,(R u51 Z2651 51),Z4027⟩,⟨(R Z1027 u5 5),Z1890,(R Z2884 u64 64),Z4121⟩⟩,⟨⟨(R Z442 u2 2),Z1274,Z2280,Z3443⟩,⟨(R u6 Z653 6),Z1512,(R Z2432 u127 127),Z3780⟩,⟨Z873,Z1701,(R (R Z2697 u115 115) u124 124),Z4049⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u70 Z1949 70),(R u57 Z2927 57),(R u54 (R u6 Z1067 6) 54)⟩⟩,⟨⟨Z501,Z1389,(R (R Z2328 u105 105) u125 125),Z3545⟩,⟨(R u7 Z701 7),Z1533,Z2485,Z3858⟩,⟨(R u51 Z905 51),(R Z1744 u66 66),(R u54 Z2762 54),(R (R Z4070 u27 27) u91 91)⟩,⟨(R u7 Z1120 7),(R u71 Z2003 71),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1172,(R u57 Z2074 57),Z3320⟩,⟨(R Z579 u108 108),Z1453,Z2362,Z3616⟩,⟨Z778,(R Z1613 u64 64),(R (R (R Z2592 u113 113) u118 118) u122 122),Z3884⟩,⟨Z993,(R Z1847 u108 108),(R u63 Z2820 63),Z4100⟩⟩,⟨⟨(R u1 Z386 1),Z1207,(R u107 Z2214 107),Z3385⟩,⟨(R Z630 u69 69),Z1491,(R u63 Z2390 63),Z3733⟩,⟨(R (R Z840 u89 89) u113 113),Z1637,(R u60 Z2658 60),(R (R Z4033 u27 27) u91 91)⟩,⟨Z1035,(R Z1901 u69 69),Z2902,Z4140⟩⟩,⟨⟨Z451,(R Z1294 u58 58),Z2299,Z3472⟩,⟨(R u70 Z668 70),Z1517,(R u44 Z2440 44),Z3803⟩,⟨Z880,Z1721,Z2726,Z4054⟩,⟨(R u54 (R u6 Z1077 6) 54),(R u7 Z1971 7),(R u63 (R u57 Z3106 57) 63),(R u54 (R u6 Z1077 6) 54)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u60 Z1393 60),Z2335,Z3563⟩,⟨(R u71 Z721 71),(R u63 Z1543 63),(R u57 Z2493 57),Z3862⟩,⟨(R (R Z947 u67 67) u115 115),(R (R Z1768 u3 3) u43 43),(R u54 Z2767 54),Z4077⟩,⟨(R u7 Z1127 7),(R Z2033 u8 8),(R u63 Z3227 63),(R u7 Z1127 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434473 ok2434473)
