import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 55531042054213) (lf 3359031) (lf 141841429446674)) (node (lf 10805813397) (lf 12618104422856248672326) (lf 3473791) (lf 10805813397)) (node (lf 8560118009301034107016) (lf 62129453998121) (lf 126459138850916) (lf 8560118009301034107016)) (node (lf 31339772715033) (lf 13651122103079349665842) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 1695903) (lf 127008023060679) (lf 3457353) (lf 1695903)) (node (lf 1335331) (lf 1810525) (lf 100066832859176) (lf 1335331)) (node (lf 12819243183) (lf 1630363545496207402) (lf 12819243183) (lf 12819243183)) (node (lf 12953526441) (lf 1941693) (lf 12953526441) (lf 12953526441))) (node (node (lf 99516339626131) (lf 1679437) (lf 3375461) (lf 99516339626131)) (node (lf 125906229469349) (lf 843875) (lf 126455917625396) (lf 125906229469349)) (node (lf 434227) (lf 1957999) (lf 434227) (lf 434227)) (node (lf 12685058221) (lf 3195139) (lf 12685058221) (lf 12685058221))) (node (node (lf 1253401) (lf 1513271052884099148) (lf 3482023) (lf 1253401)) (node (lf 819750800968704162) (lf 108203214755541699262988326) (lf 117661166649416) (lf 819750800968704162)) (node (lf 103366241058964) (lf 141303419363565) (lf 103366241058964) (lf 103366241058964)) (node (lf 106115691421857) (lf 3490073) (lf 106115691421857) (lf 106115691421857)))) (node (node (node (lf 13020446866) (lf 125908377182403) (lf 3506487) (lf 13020446866)) (node (lf 14832345237) (lf 14430036119) (lf 92369177608216) (lf 14832345237)) (node (lf 3020251173) (lf 128108608659625) (lf 3020251173) (lf 3020251173)) (node (lf 35737953443865) (lf 974951) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 10134659219) (lf 963883583378350274) (lf 3375445) (lf 10134659219)) (node (lf 11208532131) (lf 14832803997) (lf 117659019165736) (lf 11208532131)) (node (lf 16040583343) (lf 7315693645) (lf 16040583343) (lf 16040583343)) (node (lf 1414164371881738282) (lf 1720445434319454270) (lf 1414164371881738282) (lf 1414164371881738282))) (node (node (lf 954848893111279762) (lf 14027432133) (lf 3506533) (lf 954848893111279762)) (node (lf 1026919682631073957) (lf 107598678076773038304280644) (lf 117659958689846) (lf 1026919682631073957)) (node (lf 1482805) (lf 62129856897071) (lf 1482805) (lf 1482805)) (node (lf 532543) (lf 3514795) (lf 532543) (lf 532543))) (node (node (lf 10805780631) (lf 696403) (lf 3473779) (lf 10805780631)) (node (lf 26940786663461) (lf 130857454854342) (lf 131954818023496) (lf 26940786663461)) (node (lf 93696104730989123407855638) (lf 9445818464107210014928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9445602264933595545760) (lf 3375401) (lf 9445602264933595545760) (lf 9445602264933595545760)))) (node (node (node (lf 13423149193) (lf 1026932878649893058) (lf 3350935) (lf 13423149193)) (node (lf 12819095703) (lf 1761433) (lf 109961363914776) (lf 12819095703)) (node (lf 15906250925) (lf 16175145189) (lf 15906250925) (lf 15906250925)) (node (lf 12953526455) (lf 7986798647) (lf 12953526455) (lf 12953526455))) (node (node (lf 46730922074131) (lf 12101532530700077006856) (lf 3490133) (lf 46730922074131)) (node (lf 55528088969251) (lf 778271) (lf 131952670539816) (lf 55528088969251)) (node (lf 62126769446953) (lf 16175177957) (lf 62126769446953) (lf 62126769446953)) (node (lf 4362575925) (lf 8657969217) (lf 4362575925) (lf 4362575925))) (node (node (lf 47830836387863) (lf 15906611405) (lf 3457383) (lf 47830836387863)) (node (lf 56628540153895) (lf 130307497435301) (lf 131953610063926) (lf 56628540153895)) (node (lf 93091568025198314593337364) (lf 7449927759) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 516143) (lf 3244301) (lf 516143) (lf 516143))) (node (node (lf 1946378259) (lf 1744981) (lf 3449251) (lf 1946378259)) (node (lf 89464347826477860678582280) (lf 62129454243941) (lf 126458065109076) (lf 89464347826477860678582280)) (node (lf 101167352037526) (lf 9445818464106941382832) (lf 101167352037526) (lf 101167352037526)) (node (lf 13356277955) (lf 3178801) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1679533) (lf 56630151028807) (lf 3473729) (lf 1679533)) (node (lf 88521357631641) (lf 117661972889752) (lf 125354526933016) (lf 88521357631641)) (node (lf 1433647) (lf 16175145161) (lf 1433647) (lf 1433647)) (node (lf 12953526453) (lf 1908921) (lf 12953526453) (lf 12953526453))) (node (node (lf 46731190542357) (lf 1663051) (lf 3473751) (lf 46731190542357)) (node (lf 55528894341157) (lf 6913040483) (lf 116560312827956) (lf 55528894341157)) (node (lf 864788446912544936) (lf 16175177901) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 4094074909) (lf 17248952513) (lf 4094074909) (lf 4094074909))) (node (node (lf 118209782145171) (lf 16040714443) (lf 3457387) (lf 118209782145171)) (node (lf 127005875314855) (lf 1062977070777794724) (lf 1572928) (lf 127005875314855)) (node (lf 103915996881045) (lf 131957436039342) (lf 103915996881045) (lf 103915996881045)) (node (lf 105565935485086) (lf 3490067) (lf 105565935485086) (lf 105565935485086))) (node (node (lf 1286173) (lf 14832804037) (lf 3359103) (lf 1286173)) (node (lf 101716705222821) (lf 57731273269289) (lf 131955757547606) (lf 101716705222821)) (node (lf 31339772813353) (lf 958515) (lf 31339772813353) (lf 31339772813353)) (node (lf 46734143692867) (lf 3424565) (lf 46734143692867) (lf 46734143692867))))) (node (node (node (node (lf 1335443) (lf 55531042086981) (lf 3408183) (lf 1335443)) (node (lf 12684894365) (lf 12618104422856248672278) (lf 3506559) (lf 12684894365)) (node (lf 368683) (lf 132506789404901) (lf 131956831289446) (lf 368683)) (node (lf 35737953542185) (lf 7852564565) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 1695919) (lf 127007486173379) (lf 3490121) (lf 1695919)) (node (lf 2617548835) (lf 6241820749) (lf 105564391079976) (lf 2617548835)) (node (lf 16040468655) (lf 1941613) (lf 16040468655) (lf 16040468655)) (node (lf 12953526425) (lf 17248919741) (lf 12953526425) (lf 12953526425))) (node (node (lf 117110136283283) (lf 7315529805) (lf 3391845) (lf 117110136283283)) (node (lf 125906229502117) (lf 811075) (lf 105565330604086) (lf 125906229502117)) (node (lf 3557187603) (lf 7584211047) (lf 3557187603) (lf 3557187603)) (node (lf 12685058205) (lf 3219847) (lf 12685058205) (lf 12685058205))) (node (node (lf 10330428896601853558792) (lf 114912791199944) (lf 3359091) (lf 10330428896601853558792)) (node (lf 1035923583082487970) (lf 131407277777095) (lf 1638472) (lf 1035923583082487970)) (node (lf 846777897163456660) (lf 132507192074417) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 106115691389089) (lf 3227941) (lf 106115691389089) (lf 106115691389089)))) (node (node (node (lf 40134926082057) (lf 125907840344261) (lf 3522871) (lf 40134926082057)) (node (lf 14832607389) (lf 122060220711062) (lf 98966247473176) (lf 14832607389)) (node (lf 3288703013) (lf 16175145191) (lf 3288703013) (lf 3288703013)) (node (lf 106115288719541) (lf 974935) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 84672462880915) (lf 1035945575462789314) (lf 3391829) (lf 84672462880915)) (node (lf 93469629776035) (lf 121510263619740) (lf 1376296) (lf 93469629776035)) (node (lf 1450033) (lf 7315693613) (lf 1450033) (lf 1450033)) (node (lf 1414164371881738266) (lf 1720445434319323198) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 1237015) (lf 15906513101) (lf 3359079) (lf 1237015)) (node (lf 1368103) (lf 107598678076773038304280612) (lf 1490998) (lf 1368103)) (node (lf 31339638579237) (lf 909415) (lf 31339638579237) (lf 31339638579237)) (node (lf 4362592311) (lf 3547567) (lf 4362592311) (lf 4362592311))) (node (node (lf 10805780629) (lf 5704933443) (lf 3506547) (lf 10805780629)) (node (lf 22542605918217) (lf 130857454854310) (lf 117661971955796) (lf 22542605918217)) (node (lf 93696104703966975552176150) (lf 9445818464107210014896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9445602264933327044768) (lf 3408169) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 147339658756124) (lf 1630279) (lf 3375425) (lf 147339658756124)) (node (lf 14966841503) (lf 1745097) (lf 116558433779736) (lf 14966841503)) (node (lf 12684992677) (lf 132506789388457) (lf 12684992677) (lf 12684992677)) (node (lf 12416639145) (lf 7986667575) (lf 12416639145) (lf 12416639145))) (node (node (lf 46731190509587) (lf 13490512069) (lf 3539285) (lf 46731190509587)) (node (lf 29140078370853) (lf 6376054815) (lf 100067638165556) (lf 29140078370853)) (node (lf 11216124835161333678124) (lf 132507057823949) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 4362575917) (lf 211114890494016) (lf 4362575917) (lf 4362575917))) (node (node (lf 47832447000599) (lf 5436465223) (lf 3506535) (lf 47832447000599)) (node (lf 10846928735012546469922) (lf 129757943210180) (lf 109964048269376) (lf 10846928735012546469922)) (node (lf 93091568007182266614972436) (lf 7449927727) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 516127) (lf 3326221) (lf 516127) (lf 516127))) (node (node (lf 237595) (lf 12544308438262509879364) (lf 3187075) (lf 237595)) (node (lf 89464347826477860678565896) (lf 57731273498665) (lf 1753174) (lf 89464347826477860678565896)) (node (lf 104465886920854) (lf 9445818463007429755056) (lf 104465886920854) (lf 104465886920854)) (node (lf 13624713411) (lf 3211569) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 13691617436) (lf 56630687899719) (lf 3522881) (lf 13691617436)) (node (lf 106113677893785) (lf 6376103963) (lf 126454038577176) (lf 106113677893785)) (node (lf 3288719399) (lf 16175145129) (lf 3288719399) (lf 3288719399)) (node (lf 101716973658265) (lf 17181769912) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 46732801155093) (lf 630859) (lf 3490135) (lf 46732801155093)) (node (lf 10773132750418941878306) (lf 827491) (lf 117659824472116) (lf 10773132750418941878306)) (node (lf 1080961229026328744) (lf 15906676941) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12953559221) (lf 17248952513) (lf 12953559221) (lf 12953559221))) (node (node (lf 118209782210711) (lf 16040714439) (lf 3375473) (lf 118209782210711)) (node (lf 100617059360931) (lf 1892455) (lf 125357211287616) (lf 100617059360931)) (node (lf 103366442524836) (lf 1974385) (lf 103366442524836) (lf 103366442524836)) (node (lf 1581121) (lf 3522835) (lf 1581121) (lf 1581121))) (node (node (lf 1946378261) (lf 14832803989) (lf 3383707) (lf 1946378261)) (node (lf 128104984289445) (lf 62129454227529) (lf 1867876) (lf 128104984289445)) (node (lf 31339772813337) (lf 974931) (lf 31339772813337) (lf 31339772813337)) (node (lf 55531042021443) (lf 3473717) (lf 55531042021443) (lf 55531042021443))))) (node (node (node (node (lf 1597587) (lf 125907571876035) (lf 3424567) (lf 1597587)) (node (lf 14832378013) (lf 12618104419007622332438) (lf 3539327) (lf 14832378013)) (node (lf 385067) (lf 15638257893) (lf 385067) (lf 385067)) (node (lf 35737953542169) (lf 7852564533) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 13825851550) (lf 127008023044291) (lf 3178833) (lf 13825851550)) (node (lf 2885984291) (lf 6241820701) (lf 109962437656616) (lf 2885984291)) (node (lf 12819226791) (lf 7584194661) (lf 12819226791) (lf 12819226791)) (node (lf 12416524441) (lf 140753327849660) (lf 12416524441) (lf 12416524441))) (node (node (lf 99516339658901) (lf 13758980293) (lf 3424613) (lf 99516339658901)) (node (lf 810742502202319010) (lf 811043) (lf 109963377180726) (lf 810742502202319010)) (node (lf 450611) (lf 925807) (lf 450611) (lf 450611)) (node (lf 1564735) (lf 3416479) (lf 1564735) (lf 1564735))) (node (node (lf 10330428900450345582600) (lf 131955422773452) (lf 3391859) (lf 10330428900450345582600)) (node (lf 1035927981531652258) (lf 131407277777063) (lf 125357748158536) (lf 1035927981531652258)) (node (lf 1499191) (lf 132507057856689) (lf 1499191) (lf 1499191)) (node (lf 106115557171377) (lf 3211559) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 11275534473) (lf 125908377247941) (lf 3391803) (lf 11275534473)) (node (lf 10805829783) (lf 1761493) (lf 100065759117336) (lf 10805829783)) (node (lf 7315234853) (lf 15638257865) (lf 7315234853) (lf 7315234853)) (node (lf 101717107974313) (lf 974903) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 1220629) (lf 1646665) (lf 3424597) (lf 1220629)) (node (lf 1351717) (lf 778327) (lf 125355600674856) (lf 1351717)) (node (lf 35737416622121) (lf 62129722662989) (lf 35737416622121) (lf 35737416622121)) (node (lf 1414164371210584090) (lf 1720439936224313406) (lf 1414164371210584090) (lf 1414164371210584090))) (node (node (lf 30238247673875) (lf 14832738501) (lf 3408231) (lf 30238247673875)) (node (lf 56627600613411) (lf 107598678058756990325784612) (lf 125356540198966) (lf 56627600613411)) (node (lf 33538661834789) (lf 7449927727) (lf 33538661834789) (lf 33538661834789)) (node (lf 4362592303) (lf 3178765) (lf 4362592303) (lf 4362592303))) (node (node (lf 12416393365) (lf 5704933395) (lf 3539315) (lf 12416393365)) (node (lf 89464347826477860678582308) (lf 127558852591782) (lf 1736788) (lf 89464347826477860678582308)) (node (lf 104465954168998) (lf 8892402629997261095088) (lf 104465954168998) (lf 104465954168998)) (node (lf 9445602263833815416992) (lf 3424553) (lf 9445602263833815416992) (lf 9445602263833815416992)))) (node (node (node (lf 1417373) (lf 56629748359235) (lf 3408193) (lf 1417373)) (node (lf 35736342749209) (lf 1745049) (lf 117657945423896) (lf 35736342749209)) (node (lf 15906218149) (lf 15638241481) (lf 15906218149) (lf 15906218149)) (node (lf 12416639129) (lf 2105577) (lf 12416639129) (lf 12416639129))) (node (node (lf 46732801122323) (lf 14027399365) (lf 3408215) (lf 46732801122323)) (node (lf 55528357437477) (lf 14967029966) (lf 105565196386356) (lf 55528357437477)) (node (lf 132504104607919) (lf 132507057823917) (lf 132504104607919) (lf 132504104607919)) (node (lf 4362575901) (lf 2105585) (lf 4362575901) (lf 4362575901))) (node (node (lf 100615985504407) (lf 14027448519) (lf 3539303) (lf 100615985504407)) (node (lf 10847144912193109418018) (lf 129757943210148) (lf 116561118134336) (lf 10847144912193109418018)) (node (lf 93091568025196665124454420) (lf 132507192058063) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 106115691372719) (lf 3162383) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 221203) (lf 12544308438262509879316) (lf 3219847) (lf 221203)) (node (lf 97318121824421) (lf 62129454243913) (lf 125358687682646) (lf 97318121824421)) (node (lf 1515577) (lf 974965) (lf 1515577) (lf 1515577)) (node (lf 111063963566275) (lf 3375413) (lf 111063963566275) (lf 111063963566275)))) (node (node (node (lf 148439304618014) (lf 56630687948871) (lf 3547567) (lf 148439304618014)) (node (lf 88521290514584) (lf 1558297154291384394) (lf 131951596797976) (lf 88521290514584)) (node (lf 4228243495) (lf 15638012073) (lf 4228243495) (lf 4228243495)) (node (lf 12416622761) (lf 2105581) (lf 12416622761) (lf 12416622761))) (node (node (lf 46732801187861) (lf 113813212455107) (lf 3391835) (lf 46732801187861)) (node (lf 10773348923201055662114) (lf 6778806339) (lf 1474612) (lf 10773348923201055662114)) (node (lf 1080969475564880044) (lf 15906676909) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12953559213) (lf 3162371) (lf 12953559213) (lf 12953559213))) (node (node (lf 963857191877664914) (lf 8781650092566125297862) (lf 3408241) (lf 963857191877664914)) (node (lf 127005875298467) (lf 108203214782563847118798918) (lf 126456722931776) (lf 127005875298467)) (node (lf 103366442524820) (lf 111225898279995991999184944) (lf 103366442524820) (lf 103366442524820)) (node (lf 96718788228421268288241712) (lf 3375385) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 4093911069) (lf 120960574849172) (lf 3408255) (lf 4093911069)) (node (lf 8560118005452542083208) (lf 62129454227497) (lf 1884262) (lf 8560118005452542083208)) (node (lf 35737953558569) (lf 811091) (lf 35737953558569) (lf 35737953558569)) (node (lf 46734412161093) (lf 3506485) (lf 46734412161093) (lf 46734412161093))))) (node (node (node (node (lf 1597603) (lf 125907840311491) (lf 3473719) (lf 1597603)) (node (lf 12684861589) (lf 14967038103) (lf 3211649) (lf 12684861589)) (node (lf 11678351531) (lf 128108608659657) (lf 11678351531) (lf 11678351531)) (node (lf 31339638497305) (lf 7852433461) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 82814444134824463330082835) (lf 127008023109831) (lf 3342673) (lf 82814444134824463330082835)) (node (lf 3422871587) (lf 14832804045) (lf 116559507521576) (lf 3422871587)) (node (lf 16040452263) (lf 7584194605) (lf 16040452263) (lf 16040452263)) (node (lf 7084382990303170461848) (lf 1720445434319454302) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 117110136348821) (lf 14832738507) (lf 3457381) (lf 117110136348821)) (node (lf 1026915284316102818) (lf 1876069) (lf 116560447045686) (lf 1026915284316102818)) (node (lf 417811) (lf 7584211047) (lf 417811) (lf 417811)) (node (lf 4362592303) (lf 3482023) (lf 4362592303) (lf 4362592303))) (node (node (lf 10268893333) (lf 5839167571) (lf 3424627) (lf 10268893333)) (node (lf 1384489) (lf 131407143297191) (lf 126457259802696) (lf 1384489)) (node (lf 93696104730989123407855654) (lf 132506789224625) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9445602264933595545776) (lf 3227943) (lf 9445602264933595545776) (lf 9445602264933595545776)))) (node (node (node (lf 13423018121) (lf 954875284611965122) (lf 3522875) (lf 13423018121)) (node (lf 12819112095) (lf 1761481) (lf 105563317338136) (lf 12819112095)) (node (lf 11879686309) (lf 15638257833) (lf 11879686309) (lf 11879686309)) (node (lf 12416639157) (lf 7986798679) (lf 12416639157) (lf 12416639157))) (node (node (lf 29138736029715) (lf 12101532526851584983048) (lf 3473749) (lf 29138736029715)) (node (lf 29139809902627) (lf 778319) (lf 126455112319016) (lf 29139809902627)) (node (lf 62125695672361) (lf 62129722662957) (lf 62125695672361) (lf 62125695672361)) (node (lf 1548349) (lf 2105473) (lf 1548349) (lf 1548349))) (node (node (lf 47830433718291) (lf 15906480325) (lf 3424615) (lf 47830433718291)) (node (lf 56628003282983) (lf 128108474179749) (lf 126456051843126) (lf 56628003282983)) (node (lf 93091568025198314593337380) (lf 909359) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 516151) (lf 3195149) (lf 516151) (lf 516151))) (node (node (lf 6789122479188201341064) (lf 712787) (lf 3252619) (lf 6789122479188201341064)) (node (lf 89464347826474012186542088) (lf 1908841) (lf 125358553464916) (lf 89464347826474012186542088)) (node (lf 104465954168982) (lf 9445818464107209818288) (lf 104465954168982) (lf 104465954168982)) (node (lf 1597507) (lf 3457321) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1679517) (lf 47834058006599) (lf 3440961) (lf 1679517)) (node (lf 35736342732825) (lf 1646745) (lf 1245208) (lf 35736342732825)) (node (lf 15906349229) (lf 15638241449) (lf 15906349229) (lf 15906349229)) (node (lf 106115288703129) (lf 2105529) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 29139004497941) (lf 8560226109437932765320) (lf 3424599) (lf 29139004497941)) (node (lf 55528894308389) (lf 14967029918) (lf 109963242962996) (lf 55528894308389)) (node (lf 132504104607917) (lf 16175177933) (lf 132504104607917) (lf 132504104607917)) (node (lf 4094074925) (lf 2105537) (lf 4094074925) (lf 4094074925))) (node (node (lf 118208171532435) (lf 16040730831) (lf 3359083) (lf 118208171532435)) (node (lf 100616656707747) (lf 127558718357668) (lf 117660629778496) (lf 100616656707747)) (node (lf 103916265447573) (lf 132507192058031) (lf 103916265447573) (lf 103916265447573)) (node (lf 106115691372703) (lf 3211535) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 87421711769747) (lf 12544308434414017740820) (lf 3416479) (lf 87421711769747)) (node (lf 101716168335525) (lf 62129454243881) (lf 126458199326806) (lf 101716168335525)) (node (lf 35737953558581) (lf 958547) (lf 35737953558581) (lf 35737953558581)) (node (lf 1613893) (lf 3391797) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1433759) (lf 127007083520195) (lf 3408201) (lf 1433759)) (node (lf 105563922088092) (lf 1558297154291384346) (lf 98967321215016) (lf 105563922088092)) (node (lf 11879702695) (lf 1630363545496207434) (lf 11879702695) (lf 11879702695)) (node (lf 12416622745) (lf 2105533) (lf 12416622745) (lf 12416622745))) (node (node (lf 99516071190675) (lf 113263389532354) (lf 3514795) (lf 99516071190675)) (node (lf 125906229436579) (lf 6778806307) (lf 125356405981236) (lf 125906229436579)) (node (lf 3691421747) (lf 1080994217999302828) (lf 3691421747) (lf 3691421747)) (node (lf 12953559197) (lf 3187075) (lf 12953559197) (lf 12953559197))) (node (node (lf 963870386419851410) (lf 1712209) (lf 3457393) (lf 963870386419851410)) (node (lf 127005875364007) (lf 108203214782563847118798886) (lf 116561655005256) (lf 127005875364007)) (node (lf 101167217803412) (lf 111225898279995991730552880) (lf 101167217803412) (lf 101167217803412)) (node (lf 96718788228421268019740704) (lf 3424537) (lf 96718788228421268019740704) (lf 96718788228421268019740704))) (node (node (lf 12684861595) (lf 1761367) (lf 3441023) (lf 12684861595)) (node (lf 8560118009301034123400) (lf 57731139051561) (lf 1966192) (lf 8560118009301034123400)) (node (lf 35737953558553) (lf 811059) (lf 35737953558553) (lf 35737953558553)) (node (lf 55530505183301) (lf 3522869) (lf 55530505183301) (lf 55530505183301))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc14188826f09fe13f42b784e288e311c424645f387961212238c4710979154610d85ce88e311ec0a084ab09e609bc23884d9039206c40c183ab08fe121411f83cb0ba2176c056855088e3177427e83050a760a5426582b70a6e11c22f5c131030607722f1c1cf02d11776160834b087a11f41d3459384b608a22a8c33106220b52294c33105a5123627d848d0a51074e0e981d107ad123623d84f304de12ac25e848d0282136415d843d0ba611f42ce84ff0aa20adc265455183220e6c14984e304360c2c27e45298a5207142a84565828210f22a8c47b0aca13bc27584b9075609bc2a8456588f613cc27d84bd0756099c2a8c55108f914a62948559871613ca294c4bd028211ec2b284ef094e13ac24684d504de14a4137843508fa0a0c15b804b0ab2131a2b2c4fb095609a423d84f3091a13642a8843508fa0a0c15b804b0ab2132a2a8c1410a530aec21e448d839211942a883aa88cb06c4232447b855a13ca23bc14502cd11c627984970b46132a237c2c10712164a236c1c9039e130a235c3ab0bc60ade1c681cf07550ad615b8021056905f60be84a102fe12220bec18902fa1232234c05902dd010e00180430227057c0ae8113018d11960a08183016e053a231c3830a51104617885648027104400943e388de0f8a21fc47108c510f623b8464883b11dc21e440d88ee10321edc47b07b5009e20e8026881f107420743d3887e0f4a21dc43f08750e06236838088cf11ac1c0446388ce0e021edc46307010f662348380804f0f6c01343d387b2009a009c3d300250f461e880128a530aec29445c38726170a223c383088d16de1c985dc8acb0e242b2459185e217aa299c3170aa9118617985b6848b0e0c2c841f3848a07ca22cc45b07510fe61b5825706e50fce230845885b3032c299423f88e20fe2105c20b05b1007611f801c87830ab4137828080030f0400043c380260f0c1f945f18682084c17445ef862e0e6a2f6c3b7073515a610582d2866b0cd42b445eb85720e2428a45e981b205b22f3c2fd0b41179628683a90bc7072426145e1871a0e2c26445df871613da19fc017002a0cfa2e0c37906ee0dd402985c10bbb014c142444f889e11c423f83a88bb712ac27f8131039207722ecc0630956002c27142a985520a9c00d45d782be056c04380488497092c13145d582fa05142cb45a78636166a232c4650701107e20f822e8b3f09a42cf4561870e0e142774529840214a4164851908d111d61c9847388ea169c2d143d58ac203ba11fc47307a907ce0f9823e8ba70e042d382808ba305040a7444784e6111c16645cf871e173a216c47108591116238844487bf11c41ef440b883a102a2e7c28105ba173622884388b970c14175445f88c2117a2e4c0c106120b5a2e3c1c90751171619285be8adf0d1c10d856f074d170e029817f0b46072c2e0c5a902d116fe15d82ca8b7b0c0c16945bb86820dba171c20905a60b8c0fa451f832207aa23cc38101de147c231445b88f211ec22d45b986860b0416e45b7870a02dc29545b58076054a2d9c0d105bd0f16068838105be0f1423245b182ce11fc202c471080916be23f85ad88e2113a2d5c1cf075916a621d843f0811169e21a847708c9168e1c985a28b4b04c407845a380a60a0a2d0c13106b9167e10082728b3b0d141d3459b833a0e6a20dc26704e90f2e1e5841a8b330d2c16e45978396059a2cac18f02b5164e1a582de8b230aec19482030591163e18583b507351006200847b07b911d60a28380878311d41e043d787ae007201bc03702a10f361e680128b1b02dc296458b807609d21dfc20105910ef61df83bc8b13086c1404587807605422a3c1bf0a8d1616125824905a515de1138576849b09341074583844a160c174828b06ae0d5402d80248b07001c11282e90b030bb41ab80e08aff138c2bec28f09e515ee1ab83708af306ec0ae442188c210822bbc35505d115d606582ea8ae7067c1cd4571819605c22b7c537050110de23884368adb04c4079431381820c4c16a456b84360b722b4c33300350fb623883ec8acf1514296450f866e143a2b2c34705720b722b1c2b905c1158622183ea8abf088417443f788ee0fda221c4770885143e19c801a87d3143c1f443e1887e0f821f7c18f02dd0f1e1e383ee8abb0e041fa847b08c5156e19e801a8ab306440b74557861e15560d0839a8aa70c1417445518a820fd22a7c51f08f1153606c81708a9706641cd45498a1e0fd21e2c3c508990ffe1e583fe8a8f06f400d443184ee0f261e484308a8b09dc223c44708c210ba2a1c153085710c421f83fc883f107c23b842a8a8311ec23c453f8182056a1f3c46f07cd14f61db853b83220e6a211c3c9084514e61d68537886e11c423f453583320eec1cd453384260bb2298c18f02e114be110830d05d9112e23d844a8a5b0e0c10082cc8a570ae4165452984d20e02293c2d705aa093c19a801a8a4b0b5c16a824f041d148e12d852288af11ec22b452382520092290c34309f9147e23d83e88a3b125c01d84bc8a37101c228c46108a1142628480008a330f1c223451780a605a21ebc3d7079f004c1e1c3c3079d14561a182de8a270efc01a83bd877a0002288c00100260ef423983cc8a1f11ec200450d871a073c1d4450b8402138a284c01d078211d41eb450787ae0072282c0d905d9) (ReplayFast.packedGroup 6 0x19761d5834b039213720c6c18d02b5196e27b85a3093518c62628589099d145628a84fc817718c405d4029805200220f9c25903e518660a086188cb3073c26340c78006031a32bc19902b916be27f83b109b104a60a2812a812f04a404b442b8b5e10aa209c4c9082612a2326c4ff09fa132c32684aa8cab010401541ab828206c40d5465386960eb2328c34b0981193e0f882288c9b034428a464b871213f2324c3850599191e2ee83a88c8b0e241c684ce8c870b0416f4641858213c231fc623095518f61a585008bbf0e242ef463b85760b0428046398c720e4c1c884f68c7313241c784ce8c6f02dc0c180ee869b033c1a682de8b730b042dc463583aa07aa319c14707b50a2e02b828a86df016c0eb8172812f04841b74039812e00e2288c1d703aa0092018c0310a2118c61f183d08c5f0cd41b64261847a097412481f4846308bc1308230827b03fc07e810f027918b62eb8049002a031a315c10f0275095612a82288c53099c1c585d28c4f047c09d430d861a17b2312c465070a0ae42ae459385d6164c176424f8436174a043c0c10bb60b5c12780868c47132c06884fc8a4705c4176852305d50f561ea82c285c3049c0704071800614c40c78029022500ce06882f905c1009e1e78001006601c4013462180b205ca30fc00500b9187618182ea883f002c20f461b887a11f41d64619828a12ca2dcc0650b71148e04885228b7f049c012412b85ee04aa22ec32508b9145e0bf85168b6b0cac2df459987121662095c391025511761d8845c8a870e1c2a145178716145a028c38b00a1165e1c385b486670e342cb420d866608322dfc3850b7d1666160859884a30aec128442b869610aa2ddc38b0b75102e1c5840a88cb0e142324617839e11da30ac003017e175a309c00b031203ca0afc5d702be000c0924455862214d21e2c3c508a9184609f816a87cb0afc05182ca81ab0f9406a460f85720b7a2f3c0a9018d116619783cc868b0d1422c85e6856709bc156858885070c141cd405180a20acc141460d860215b600581890ad9145e0e585168a0b0c24282415f82be00a42eb42fb84ce1542128c38305f60942305c31b081f064c1cd412582e204940b743bf881e06a2043c15f02b6021c1df460982be056c16a82d7010e093c1dfc1170035094619283be81170944045801a81bb0bac174821f01ba0022303c09100b9104e27b83910825078e0dd81e30c0d0216042809c8c0f02040ae460582ba05840ce80c68a8b099c2e14511816a02c4288437f80760e1417f82010a8a0dfa2bac3410ae9171600585c4881709bc302437f816e102c1bf852c8ae3012c2b84605855a0a0a2e2c215045d16ee15683aa88570e241d44125824a038a08ec11d02360772130c25304c1102e05b82ff08550f16205816a86870bf42e242c98a3611da095c34305820f1203ec1df00fa0772078c2b901a20e4423b8403080e110c1e3842108a20b24078823105be0c8c095825f0b75180e07e8101023e04f2215c201070e14b40a9837d0855080e1c9851683f7080c0fd85108b130e3c2c445bf817216fa2e6c5cd05c118060e081c3003517ee20583808bb7030416a445d85fa0aec1a282c90bce110c22e45c5870a0aec2ed85c48bd7176c16445bd831e05b20a1c02f0286054228ac2c10a29083610685bc8bc70f242334587830a161a246c1830919171605b85c4885710ac13b45db8a320f622adc0b701dd0cee19d855a8a270b0421e403d828202cc01e81530a260f320fec50704d20f3c0fe82a304e512360e4848d0be60eaa246c1b10919045608a84bc8827034423b4115822a12ac1db83b509b213fc0e481b10306176c20985410ba30d141d4459d8392157e0d885ea88370c0c19882d481b7036c0b6440f881a10520dcc3070abd00de0a081b9006d0d3e0a285e285870ae417982cc80cb11441ec40398072019215ec2bf057a0002136c34509fd09ae135826d000106de1138024816706dc05985d0856f09ac161843e807b05040dc803d02a10a6e0058230835b0c0c16a4115897a17ec27682690956050420d827f0b3a0adc30084fb0522125c01d81ad07ea0ff42a083db07920f8413b81f7058213f418282d705a615fc1988115001613fc0628063068a02a402583a90a1a07140b984ca835b09a40a0815302a202b40d884d9035a09d4214854107b60b0427e830505aa14ec19881d1899613fc1a2850c835b05040a881b905620abc151829b0282054c05983cf0a0e0744082834f035a0ea420784848c0312ac0a0860107ea0aec1ed4601816e16740a081530076162a2cec1870b170a4424b42b78282162c27d8291092e00ec15b847f085a08fc13a82a10b390ade15b83a7060a0c442eec4fd068e13fa2cec153015a05440d783a50662177427f84fd0b3a0c1423f82d7085a17fe0fb82768b17050415d85dd087e13f423f82b70b3a0c2c27f45438076150c2c545fd84d609b41de45fb851a106a2fac2d705a6045406245858b0a098a246c13103b911c6068846e8837123423884f308f617d425e814108f609bc27685dd09fa0e6c0ba82b708fe10b411f8405086e10fc140828305860b1410982ed019617ec24b803b009e106c0a883bd054a0a8c0db83cc8bf705d40ca81a30bf3132c2368476856f0eac15b81c9099614ec26c45f783ee02b416b45f5862a)) (q (ReplayFast.packedGroup 6 0xbe0a0826f00ea013c017814307a60ff206fc1410c49037613782ad0add027e15683bc813303440bc813f00a60f142d4861080ef014c204843b081500162c78005031e01da049c55301170b84176407f836a06ca02ac4d90996145c24b4005800a063c2c7401389b212ac24b81890bb10016002819d0b1d00161508013000a0c2c29a858f076a0a4c02381c102ae0e843008587049209f2023c3b5074a0ce42878337008e09f430280070421004e00284fb09da0e0c26584ab06b6015413f8291071a125c147857f04d20a8c152850b00160bfc0a282bb08c6119c19584230026109c118407780aa0a3c00284cb09da13ec285838d070609a40a282bb0bc501be276850b04e5015618585350056015414b805f88f6125c279805789b20ef426540558532067c2c7402b84de09a42754011809202241d24005800a02fc20d4005861600ac002807f00ae063c29180550aa6187406e822503e2088c06f829900220b4c01280990669015603b802b06c2015202bc02b00be0894015805f03e2015a02fc30b06060864037405780ee0c2c015808b00fe0a6400285350b920b4c19a8361008a1874070801f00be015a045c205043e1724037407f80ee00ac18583cd041a082400d82d3008e0e5c13e808b02b901de015830b0c86166c03781f10a5100ae18580fd00560ed4321806f00ee08cc294407784aa08a403b80e104b501de08f857a80df16041814057833e0a5c04f819a80570c2c00485770126015c33980250b7e088408f806f066a010412583970512057403f802a80df16141b64057861615dc07e83cd0a6a007c02b813900de01dc0dc85850c5d024e185800905d60bb41ab81b700ae01dc19a809280ef01dc32a4093861608842bb80fd079a14d42c283b50b0d01be02b82e701c201bc145405586160b4c0f9835706aa176c1e681f1040a081c01282ed0022006c070818f01060154171858300b601be04983ee80ab0154037409980aa0264037c04500dd0b8e1718205053108662d383610bb5085619684588217085410c850881d314ac1ae83e5021603a405d462d861e0e6a2f7c30f0a451536025854c8bcb0e0c2b345698b42116c2f24237843e081411b43f980360cec2b440f581ea0bb2183c30705a5048e1b982d30046048c2f7836886e70b4c1fc83730bdf08d42c2455f81860b52184c3090bb50efe187859a864f13cc26584d9092e13ec1c981450a2e0e0c15d85fa850b10ec142430386060ba20e3c5ef09f904160d88141038e04141df855e825f0c9c097835c8a1713b428584fa836706cc1e745f58576174a250c489077a12822f4c1450726174a2dbc4fd09da138c33184f284a30944276419b802201ba043c19b010d16c601285bf0b61134e26e848f09ae134c251803309850f16019821b06fa16da019c21b071e03440c08053078a00ca107c5250bea031400c820e8a4703640c985230bd1044e3168112813f020c04f440f881e0e6a08fc123023e0baa33dc3b70aad167625f813f0999049e17682e9024e0d620e5c1cb0b3919ce17685bf05d1096e175825b05d9191e1a584e686430b04190463385ee1682307c0070be90eee0ae801b010302040f641a183420eec18d839a8bdf1364265834f0955161e1b98369024604e2281c4ed09b2125c25e81b10b0d039618b819d01c9094627d84ff04a2138a258c4b10a0612bc18084e68b33064c2f7442b885616622d8c12301fd16762d883a88a4f0eec29d440f83460a621e6c0150186149a07ec3170cfd03960608681020203f408f80e4877b168c2d4851686e30d1c1d6436b89b6161c24c424b86e2092c1b54183863a103a0aac1b10282161c232848882a30ed418d867a806b0e1c1e683d1077a0f8c01a815102aa060c05e40b9865e02e42954059800601621dcc3b10b3909ae1c483b8804f09ac013403d870e00f2032c38f00c917562ef86468adf0e2c2b743d585e60f522e2c3910c6516ce17c85c48b0f0e1c2c3435187160d422bcc3910b650ee6179860e869b0b041a64033872200ca1a7c3910ba90d261c6834e82ff076c0bf418b877219ca08bc18b0af1022e08b808a823b0d2408e82de8d0b0e1c2b2420b8746082c300465b8cb6133a341c4eb09aa124c28b84c689d3019c092426386e60fe413144718a3611c2258c4e905f20bd425844e989d20bdc2524681817e18222b5c4f709f212a417b856a8cff03040ce860882ff05dc0bf848a8cfb02fc292467b834a0e6a321c18f0735145e0a2851686ff061c1bf417782ee05ec247405980b204922f1c5e304e50d1619283448ad718e4321851b08250196032856a81c7007c0eb80e30b79159e100815d02b600b405685668cf302a400440f18016073c0c080f08b7305041c385b88cef135425a8597091d096612d825903ea0022319c5d50a3600ca041c081010605722fec5fd0c660ef233ac14107b519ce19c81bd074919c60a084ba8cdf050425e435186a2087416e460f819e0d4c3074163808a058a1f8c01d07e204ca336c34b0b9d19ae25584710995190e25484f7099203443214669894e034426345618ac212e41c184be8ccf129427384c50baa134a32ec38b02290e9e32e83a68ccb12e405b84a68cc7099c2c4412b827e04aa318c631099101b60b0806d02b5198628084af09ba1194260465f842616622eac0d10ba9) (q (ReplayFast.packedGroup 6 0xbfc00580b7026e100c07c8412826f110c1fb82cd0596054c0fb8323005a09f415482a7026e098a07cc3eb08fa03bc2ba83ac808b073c30c85e108f60564244849104de17d417f80f904260114032415984de11ca080c3b5013e0a54149828d073605d406285590202055e27d8151870a12f2080c47b0276040427d413b84de13ca080c2bb097a13cc0a0856507b6174c1f5843507ea084c08084e30b12198417682e901960d0430d81c9091e128c005855a813f0ed41cd80c50026027c0cf81a3052206540a8847b09f600ac27682bb0bc211b430c84bd09e61a1409d8403038d04ee15d861b0be218a204fc3b5073605d4062809f031e169c0cc84ed000b001426582690c8a18ec23680130c7e008a04fc3b5013e031409d814b029f13ec27684ab09c6125c1bf84bc8277155430584cb0276052e13484ec827713ec1c686190576004c1ed83f50a0501de03b80e1839e080a032c4950922126c0a2834b00c9027e1da839b018a0a3c015809f031e066419384ec813f0ed4147839b018a038414785550c16027a070c47b005605d40708191026a13cc24b801308ea132a09ac2bb09f5038627d82bb026a135c1c580e0826b12f40158013028201d41fa855907b5038625a84a309ae050407041238282127a087c48f096a0dfc26a410189c60bfc25540f98bc210fc233802308fe10ec065814b01d2196a04fc02b0336027a07ac4e308c613b2074c1cf0ca5038e15684f6818b03d4188833105aa043c05682d303ee0ed40ab839b02ea03e406280e3000e06440d181e50c320e9415082790026093414780e908f6178401581010246178c2a182c10981048e00984eb098e190423941018026124c24d82c10bc5027e24584b50976027c25940f586620ed4188837281c70dcc09182d4818704d431a408b8b7a181c298404581160ba2009c01309da0e0c27d401389da0e1c00984bc807f014c0c085a30b520d2200dc19d01820c24080811102b1004e00d8013052200fa009c13b003603d41ad8291001e06cc022818f002603040c681c102b1004e07180450c86063c00d81b30276030c148812500960e7c0ae802d029e11fc1ef8012829f03d41ad837504da058a071c0450c860ebc00d81b302760a4407a83750a460e7416981f701c6053c0e283ef05120ba41a08163835a13620a7c0f506b60dd413683a881c7120426c849709c612ac0c4800b023d011600d81b30276030c148800f01ea0d6c071839b075e0114111814f02b30304301414f81ea0d6c04984d9092e138c25584cb04da089409883010a1a149423f80ad02e5011600d8291027606cc00780e5008904ee147801a81c7006c147819d01ea0d6c07180ad0b5e136424b84e30956132c13683010ada153c28640e3803600fc14780c3033a149416b81f1012601161ba80f506b612c402240c3800e19f2022c1c70a36193201fc03f062e0c1417780f506b60dd424b84cb0956188c3268181039e0b2201fc01b060a0c5c18a80f506b60dd407185dd09b2138c25581ad036e11fa008c1590021006e00d803f062a0a6201fc13b031e006c30a82990c12030c0f981c302ba00fc16881d4807f0b4c0f982050081006e09d818f029e1a040b18045007e0cec004822305a6081c00d4163831e190c1cf815c829f04ec0a78297060a11ec07a835b0b5e0dd41d3847f086e16da0a7c18f03760edc29d81170a66056c1828315017e13a414c413b81ea0d6c114819f02c601b60dd83b703660c5c0ae806d00d6030c09d814e82c7058c07a835b0b5e11b42ea847f086e11ec11482970b6d058e114819f01ea0c142b9868102c6024c109847b06b616bc1bb837508d611fc21b828109e508a627980f506b60ddc1ba847b04da125c26581cf0a72168a0b1c0c106120cec1d18162835b0ec42e340f589fe13b41c180f509f502060dd850f06ca02040ae40f582ae13b41c384bc81d30c440d68307046a08cc1b9836905da03d408780e9018904e600a82aa8247048c087813882af055c1988455076a0c441e68373024604e2020c0410011088e19e855e843f0d940f642198436050a108c3b70a65083611b821f04ca095c2a9420983d204ee0f68121027507ee22d85c683e70c541fc417387da184a0a6c28508cd052e0038592823b096c17685930c9e183a074c007000619e417282d481a70c1420740bb811e02340b940b9893a134427c805302a9008e0a285fb08ed00861f7802100460762053c0a705e20ae41c182a3054a02e41e881fb07ce0b3405d814d01a502e617880b9065e03a2069c0a7017604fc0a5811d01a507ae147800e83ab0b4c1ce8642836f0c0407383ed060a0e64148828d092e002c0db84d9031215b42d280ad02be18fa0dbc291092e0c1427e80e7080a0d6c07184cb0c7e0e440c0861681c70a441cc828d0c2a0c141ca805902be038c092800901860b3c14481f5037206dc2de862703d506e6041809c836f14440ea823d0c5618041dd40fb827a007c2d840f581f603d20dac2eb04b60d620d9c3b70a95066e0a084f309da11ec24b84d90a8a132a0cbc4fb05fa12aa0abc331062505562dd85370815053e0cb81bb03d10526137806482870ab4336411f86020f1c21085a505b208ba03ac1490ac206c40a7807502aa1992070c1490ac2136c26a80b704ce157433b407586d613ba027c18f02b9) (ReplayFast.packedGroup 6 0x133c278849b0066051426e802709ee038c2e14027804601141858005051a13c2011c4cb004a009c01980450616191418c831b05de008c33384710949008e0128027006611b4022830b018a18ec09d831906360bbc018802306f2134c080817d043617042e284888067011418c80c5008d008e31d86450066034431d80650302073c01140338952086c15685e880630a34013c0050276011418d80c5002613bc25384c7092619a415c8391030219640114025800a04ec022830b004a130426784f1051a038c07040258c320094002813b008a0c6418d82ef057200c400984df094e131c24984b90cca19a41c88187004d00c601282b90c3204ec022831906160a3431c8031098a1324259821b070a0ab42e94031808a0c2c18c828d0c72009415c861902760c6c01884a50952127c244821b00a60e140a64031808a0c2c18c828d0c72009415c86190276034401884e1096e1244029838502f217ec0b54031851a009415c86190062122c01984ba80630114185828d0c72009415c861902760bbc1c280b701c205e401882ad092900c60688027801611e2012c005008a0c64185831b018a12fc25684e50a0213bc2668499051a0e4404c84f4800b0014022830b004a1914138801302760c6418d82ef018a186431d843d089a009c148866b0071009e02280250616031431d82710026191409d80050c3210f423e8435063211ec31880e101d21302002c04506160094322800504e2004c09d80c5076a06640dd80810c760e940ae82a1005a09d421483db028a132a012c00504e2011418d80c50322005401280270376045c0ad808300d6031c02440278276011418c830b018a0164013803080b30094022830b018a00141da819104e204ec18c831b05de0a4402d864b019605b405d81e1010a0e9427d866f064603d2018c025008a0c2c062863b000a0ed40c88271002604ec18c82ef0bbe11ec14c809b00d2143c0b78171038a0784065861b075a0e9403a867108fe0a8417d842d0b3e1402012c0450616031431d800504e2004c09d831905de00c40dd80250522009c02c407589ce12dc16f868508990166271866f09fa0524279402788f6177c31d82710ca21a1421a85b6804b09c40028015008a0c6c0628031037603242a38241076a06440618107061618ec0ed801302760c64177835b05320164325805b019605b40b880ab06de071402582870512002401281ef04c213ec1a082590cde07dc21e83db070217ac23e844107520b341d980a3021a009c243405b807209c4325863b002619bc21e844d08dd00e6280803909cd00c61da8045000a064402d80c304e20c64185831b074a07a40f681d706ce0d8c012803101120aac1238075053201640244075800a0644022831906160c6c1488067056a049412e8007045500c60028191076a011402d83a5054204ec18c830b018a045c31d82710026192c018405b8742087a018c66f0a16178a002c0450632138c138803100ea0804009813b008a0c2c18d82ef018a0ed404f8077000a063c0af8059015a044c05485310b7a016c0ec863b0ace0b341d08449012e125c255842304be0a6a002c271013e0ed403a820100260114185831b05de001425184c309ba03c42474005806209c404f8045063603140be800480ef01d409d8045061601da04fc04506160a4403a813b00ef0bbc27e84f30572086203ac0c509f500c6138801302760114185831b018a027c1488031097e136c28084990712050407c80748063027c148813b008a0c2c18d803100731304257837f093500c6022813b063609c404f82910402004c15c83890062127c244803b04ee10a409183da806304ec138809f05220e2408780df09160114177813b0712062406680b501620ae41388013039201dc07582450062114c241846704d60b741d681470562042a018c18900160804138801307920f842118277007216cc01840eb8312002c1c4827100261104224854108960f241f083ad04d600e415782b103f9033600582b9040209c4009835b05860f542238441089203341518423046216cc2fe8424813f011418585df02760c6c17780c500ae0ab427d809f09f901d60a0818500e9027e2c4843908a2108421a8443043609c400982010572027c2b1822f0a5a03ac091413b8276052a00ac019002a0aac0c54011822e020400885d682770a3409d410189ae132425484f7069e101c228834b0af1011e0cc81bb02ba09ec02340e1808a0c2c322813f02020e1418c831b05de03140ac863b02a6100c14a813f00ca073c0bd80e108250566022830b0c8a04fc080838506320c6c17780c50c76054c1ec847d0a3203a427384af0b1a13c20a9c63b087904de25284a90b1212ba080c0c5097e167426680c5008a0c2c2808391063612b40bc80d10202073c0b34101818a0114177830b0a020c6c23884ac81f30fd431d83da813f0ae41274077808a0c2c328405789ea12ec26b84a901be13da022c3b5073605d404f828d052a011430585a7099613cc30c8077092d01161da809f051a11ec14a839b008a063c0cc84f304de015c24b4045876a027c146847b052a0e6c0628101032204dc02284ad09ea133407c8498826f127c25d84b3091603e6137803e808b0aec1c283b5013e0a3414a839b0202064414981750996178430c847b039e011424a84e10952)))) (q (q (ReplayFast.packedGroup 6 0x13fc27e84f30036018406e84e3063a0a4c0c1803b02aa012c29880cb0b2213ec29f80c1041500c601084f3003601842368055080a11fc01185d4804313cc1c584d90392008c00d8061000a13fc2e8847f080a01540c9854d02a9006e26c84970042162c279803100360ebc0e4803508fe16ea01ac497052e0a5401a8005088a094201ac58b09e6125c010803100360e2c26c81c9075e0a5401584ed0026001427f82c700e2174433784bd08f611fc23e807b03621a1411f82b7081a10740d482c5011e040c01a40318b1613cc24b829709c6001427f84d909fa0bd410d8023039210aa010c021012e004c24b8023022a0e2c0184021892e0a4426c81c90046001424b808b033e12ac27f84f3013e0c14340815500a6012c10981270042024a04fc38b039200dc27d408b812e125c04f800d09fa001427f80230522022a04fc00509fe12ac27e84d909f60e240e48036813713f404cc38907720d1c2f981ac812f0a5424b400d800a0032046c08d0139014e02985ba81230d7c1ae810d04860f3a047c23b05460a72029c53700a501662ff80588117138c06e84f281130c14024408782d21004031407b88fa107423f842d054a09d403d829e810b107c13b408384360112040c08d02dd016e1468012806700cc27f84e30bf2125c26c84ab0016016a03bc07709c501e627184ab060213fa03bc2f909f9000e0b8800302d901d60f68111041101c6182808680df136427f84ab0c7e1692034c4d9034213fa033c293001901960c7860880bf06b42a7860c80af09ac1a981cd089d011e0cc83b7052e010602e801f837600bc0ad81b9003e18aa00bc2f708fe12042d6845f069a04bc1eb400d862a0a5c00683b70a760a3c015847b099612ac24b803f09e50036009800d004604541c5857c801b0c5414b8013044607cc0e1800d0b2a0b5c0fb816102b600b40cc846d00460a3c01585e10172174423f842d080a09dc341400d862a088c0f98017008208141698323062a09b414b800d00260e740d98643041a008c019846d051e191427e856b017200ac23d805709420bdc0234041862a088c05f81f303860a5c0208657009e0a3c015805e801f003c27e405d876e06640dd81e703da023c0f1809c80b70fa42d24007860a001a02cc30505a500be0dd802f02b5015e25184c309ae09bc094403985720804218803880a70e2c1e04051831e05b429880910c3d000e04880028093062400583c7023e17dc3064047876215a2008c3b10021011616081428087004c037403b8cde140a01bc3b10689000e001805c806705f424784a30302130a017c1ed005e07a2018c29109e500be090862a800f001c1128092804b07b40f3808f0109006e0d2862c802b001427f401187220d1c0e5400f899612ac09584fe80130a3c14684ed04d20054002828d062e0a441088011001203f427e82c1002613fc24b84d90a42138c25e803b030a0bd413b81f705ae0b4c0568323001e0fec22883f3063e08e432f81f4802b001418b82910422004407e84fd0582039c16384290866115c1ff84ff092e136429084bd030a003c05682d506460cec190831f0212029405e83e300f208ec1e8400f897a19bc2cb4009801e032c002801104fe13fc27e80150b32064c06b83af0afe002417a846907120d1c0e2844f0a2900561468011042213f400780cb052200542658391099612f409f801b0a0615242fc400f851a004410883170522004c00780150c3213f428184ed09960e441fa826905820f6a007c291000a064c147800f01fe04f409080db0c42002200dc17f02ee12d200ac29103d60392008c211062e0a441468005002a0bb428280cb051e003c00d8010802b005418b82270b960a44110800f000a03ec0c98341051a089429280c10c32140c26583f50a8216bc2864023800a16ba00ac221051a0c5c112852501820a4406580d901ee17b4008c61909b200441fb85028023100c265817f066500161ad80c5008a0bbc18d830b063204ec01281db0022001414a828d0c76177c23d80150a02139c257849b09ee13041c280b70016061c0a080390aca19d42fa843b07d6110410b805101e603bc2da811b07e100560128005051a11ec022830b0bbe031431d82950022076c09d831906360bbc00a84e5094a138424884b70c8e0e1433a85cf030e050430d844107ea0874059803708c20ca40e94015861618ec1778023002a13d431e8550804712ec3288550802b0c2c2ef831906360bbc1ad8385007210ec2c48137092a02dc00a4005800a13b200ac1870016050415c83890aca0f6c1f5844d08820fd4079826b0c9202cc01b813303fe0f0a008c023004a06441da80450636031408b80330376165400a85e70a6201c40338010804b00140128027851a13b2012c025000a04ec022830b05de031401384ef09e20ae410c84ea804f011418585df004a009c011829502ca04ec022830b06360bbc062805700621404257849b09ba1984260800b016e061c1fd83ff070a06c40a083c7070200bc31b8613057e0af409680d480730e140a0846680630314022831b061604ec012802700ae0acc21a84fb057205442b284bc804f008c14a813b008a0c2c18d82ef018a063c021808b0bbe11ec31d80cb09fa13cc10d85cd0b110096022831909c5008e0118005052a13b2011c0050276011418580250046) (ReplayFast.packedGroup 5 0xc18e853c8037000c0c8830c802f005414780170996005400182970cf600ac23d857f092e00fc2554017851e001431d847b0056132c0e781450bc2004c2ee861a802b0a4c2714011876e000a004c38b0685000e0018009031e132c00284ff0036018400884f300aa101423f839308da008c2e84009802213cc00284ff001212ac26c84bd00460e2c23d848c802300540048011000a13fc26c84ab013612f200ac0030012006c0308011034e059425e84ab09b2001427f813103120b6c01181c90772105c20a841907da08fc206845f007606ac14984e300f2002c306826d00e616940578091020a0352008c003031e132c0a280090956136400284ff003606241c68011002a032c00b81ad090214bc27180890069005e27f83410b9600d200ac00900360014265838d00c20a3c03c8032802313f431f80108007005400e802309b20724279838b000611ec1d540038012005c0cb84d9095604c427d801d09e60724011801b0312018423f848507da08fc20283cb08ca01540ee84bd035e013c2ca80ad01da032c2988051000600a200bc01d09e60e2c26c81c90046006c00484ab0312008427e800509fe17742ea813105ee11fc24084850b5a117c1e5863306be077c03e8243012a0b041a8801680430054182801d09e60e2c26c81c900460024255801b06b6019c27185d10092120200ec4d90392008c010801b001212ac0c48061003a0a3c2718031051a0c14141801309da001427f8131009210bc1fd8419090200ec0ee81d1035e013c1ce802d00b100c600484ab0036007414784e3001613640c484fd000a01dc1c484ff0bba02640d6805f097a11fc05683ed036e0194037401d89b20724011801b001212ac0c484fb006213f41c482f300ae001427f85dd026206b423f8481090a16b422f83cb082218cc1af81df00fa08541298095003900d625584fb03920e3401b40318b1e13fc14784fb001212ac26c828d0026142c22e40218046008427e837b06fa006c26c80090956062400284ff02620bdc0e485dd035a11fc24084850b5a117c1e582dd05be18cc1af81dd03be033c129824300fe02542834021800a008c26c800909560084177830509f613fc1bd826d064a07ec2d0402189b2002425584ff003609b41bd81c9035a00dc137848109f601242bf400980420a34276800904d200c2004c009026900c6010800900b613640738023051a0a3c01885ef09960e340a28005087a11f40e8403189da001427f84fb09fa177415c83890b8e09a423f8481090a111421685ad087e117c1e580430b22051c053400980120086002802109b2072401185d508fe16b411f80310326)) (q (ReplayFast.packedGroup 4 0x2b4265838d039e0edc141817504da09a42558013075a11fc23e823f083a023c15b803d0979006e134814e8033003c001867b000a003411683b70012034c01584ff09e613ec255838b097a05041a14009800a13fc001800f00360ebc2ab828d003212f433784f309f612ac13780088037003c001867b0032055c146865d09e5006600183b70006003c182828d0a7617840078003060a0a3429d84cb003611ec00c401b801a08b40078003060a0a3414181750a76132c299811d0196185a00cc40508fe001413685aa801f003c013800d09fa13cc137821b008a005e27e800d045a000c0ed807705ea01a4255400f801a09a400284ff097a13f417a800f09e60e3c10d85b8801f003400284ff09fa0bd433784bd00060edc138801304d20a4424b851d071200e427d85330956003c005818703220b0433a851307ba113403185710a29003600684e2802b01ac0ae400d802a005c00682110005005e00a8017003a000c29e828f0036177c01080110056004c0018319052e11ec0118019037a06fc3138025038a19bc31d826d0c350096001819102de023428f40198006064400c83a500ea0cfc04e81d7010100660128627003204e2011c003032205b40b881c50096008c20584f2804710dc23f84fd06e213fa010c003003a011c18c8526803b) (q (ReplayFast.packedGroup 3 0x5c041800c800f001400380030002066400681b303760a4401582ef09da002c18780090bca0ae427e4009801213ea005c003000206ec1db8007033200540174009800e000c000819900d9001e0018001033200141db805d000e084400f400789f6000400184ed036609a400682ef0376066415d85e480030034116800900060064148800f0cf60edc00280130cde12ac276826900360c14141853d02ea132c00381cf071a149410780a1015206d417681190426007415782b1092e01e428e85070016021404381f9009a000200ec00f001a08b40048005000619ec00c82910cde13b400d83050a7a001c10780a10a4a) (ReplayFast.packedGroup 1 0x12000400883bf002200040038295000a000c0cc8040801313f409d8009000e0a34279400985b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 5 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h48 h60 h62 h63 h108 h112 h122 h123 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u124 := (R (R (R Z4144 u48 48) u60 60) u112 112)
  have u126 := (R (R (R Z4145 u48 48) u62 62) u112 112)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u29 := (R (R (R Z4082 u48 48) u93 93) u112 112)
  have u45 := (R (R (R Z4132 u48 48) u109 109) u112 112)
  have u53 := (R (R (R Z4142 u48 48) u112 112) u117 117)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1707,Z3572,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z670 70),(R Z2191 u44 44),Z3884,(R u70 Z670 70)⟩,⟨Z1003,Z2666,Z4147,Z1003⟩,⟨Z1383,(R (R u57 Z2929 57) u61 61),Z1383,Z1383⟩⟩,⟨⟨(R u71 Z312 71),Z1780,Z3656,(R u71 Z312 71)⟩,⟨Z792,Z2329,Z4033,Z792⟩,⟨(R u71 Z1144 71),(R (R u53 Z2722 53) u61 61),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R u124 Z1419 124),(R u126 (R u125 Z3193 125) 126),(R u124 Z1419 124),(R u124 Z1419 124)⟩⟩,⟨⟨Z453,Z1905,Z3775,Z453⟩,⟨Z886,(R u57 (R u53 Z2499 53) 57),Z4057,Z886⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2806,(R u57 (R u29 Z1223 29) 57),(R u57 (R u29 Z1223 29) 57)⟩,⟨(R u126 Z1525 126),Z3319,(R u126 Z1525 126),(R u126 Z1525 126)⟩⟩,⟨⟨Z527,(R (R Z2035 u8 8) u48 48),Z3830,Z527⟩,⟨(R Z945 u67 67),Z2618,Z4103,(R Z945 u67 67)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2887,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨Z1616,Z3437,Z1616,Z1616⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1727,Z3578,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z677 70),(R u108 Z2205 108),Z4015,(R u70 Z677 70)⟩,⟨(R u6 Z1063 6),Z2677,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1392,(R u63 (R u57 Z3010 57) 63),Z1392,Z1392⟩⟩,⟨⟨(R u65 Z396 65),(R Z1794 u67 67),Z3707,(R u65 Z396 65)⟩,⟨(R u65 Z821 65),(R u126 Z2374 126),Z4038,(R u65 Z821 65)⟩,⟨(R u71 Z1156 71),(R u53 Z2759 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R (R u29 Z1450 29) u61 61),(R u63 (R Z3233 u61 61) 63),(R (R u29 Z1450 29) u61 61),(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨(R Z469 u66 66),(R u70 Z1944 70),Z3782,(R Z469 u66 66)⟩,⟨(R Z897 u66 66),Z2562,Z4067,(R Z897 u66 66)⟩,⟨Z1269,Z2813,Z1269,Z1269⟩,⟨(R u63 (R u29 Z1538 29) 63),Z3337,(R u63 (R u29 Z1538 29) 63),(R u63 (R u29 Z1538 29) 63)⟩⟩,⟨⟨(R u108 Z560 108),(R u57 (R u45 Z2070 45) 57),Z3839,(R u108 Z560 108)⟩,⟨Z952,(R (R Z2641 u113 113) u123 123),Z4109,Z952⟩,⟨Z1345,Z2906,Z1345,Z1345⟩,⟨Z1636,Z3508,Z1636,Z1636⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1742 u66 66),Z3613,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z729 71),(R u124 (R u108 Z2259 108) 124),Z4020,(R u71 Z729 71)⟩,⟨(R u70 Z1099 70),(R u124 Z2684 124),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u124 Z1408 124),(R u57 Z3014 57),(R u124 Z1408 124),(R u124 Z1408 124)⟩⟩,⟨⟨Z425,(R Z1825 u44 44),Z3713,Z425⟩,⟨Z849,(R u63 (R u45 Z2398 45) 63),Z4044,Z849⟩,⟨Z1181,(R u126 Z2790 126),Z1181,Z1181⟩,⟨(R u29 Z1482 29),(R u63 Z3273 63),(R u29 Z1482 29),(R u29 Z1482 29)⟩⟩,⟨⟨Z481,(R u70 Z1951 70),Z3789,Z481⟩,⟨Z907,Z2586,Z4073,Z907⟩,⟨Z1292,(R u63 Z2823 63),Z1292,Z1292⟩,⟨(R u63 (R u29 Z1549 29) 63),Z3375,(R u63 (R u29 Z1549 29) 63),(R u63 (R u29 Z1549 29) 63)⟩⟩,⟨⟨(R u29 Z586 29),Z2117,Z3861,(R u29 Z586 29)⟩,⟨Z976,Z2648,Z4117,Z976⟩,⟨(R (R Z1372 u89 89) u123 123),Z2910,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨(R u65 Z1670 65),Z3545,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1752,Z3617,(R u70 Z279 70)⟩,⟨Z766,(R (R u108 Z2271 108) u112 112),Z4025,Z766⟩,⟨Z1110,(R u124 Z2690 124),Z1110,Z1110⟩,⟨(R u124 Z1414 124),(R u124 (R u108 Z3098 108) 124),(R u124 Z1414 124),(R u124 Z1414 124)⟩⟩,⟨⟨Z434,Z1852,Z3721,Z434⟩,⟨Z863,(R u57 Z2490 57),Z4052,Z863⟩,⟨(R Z1210 u72 72),(R u126 Z2794 126),(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨(R u29 Z1487 29),(R u126 Z3305 126),(R u29 Z1487 29),(R u29 Z1487 29)⟩⟩,⟨⟨Z516,(R u71 Z2000 71),Z3806,Z516⟩,⟨Z933,(R Z2593 u122 122),(R (R Z4094 u48 48) u112 112),Z933⟩,⟨Z1312,(R (R Z2856 u117 117) u127 127),Z1312,Z1312⟩,⟨(R (R Z1584 u93 93) u127 127),Z3408,(R (R Z1584 u93 93) u127 127),(R (R Z1584 u93 93) u127 127)⟩⟩,⟨⟨Z633,(R u108 Z2154 108),Z3880,Z633⟩,⟨Z988,Z2657,Z4128,Z988⟩,⟨Z1377,(R u57 Z2918 57),Z1377,Z1377⟩,⟨Z1695,Z3566,Z1695,Z1695⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1710,Z3574,(R u65 Z31 65)⟩,⟨(R u70 Z673 70),(R Z2193 u44 44),Z3885,(R u70 Z673 70)⟩,⟨(R u53 (R u29 Z1013 29) 53),Z2674,Z4154,(R u53 (R u29 Z1013 29) 53)⟩,⟨Z1386,(R u57 Z2954 57),Z1386,Z1386⟩⟩,⟨⟨(R u71 Z313 71),Z1784,Z3658,(R u71 Z313 71)⟩,⟨(R u1 Z795 1),(R u45 Z2334 45),Z4035,(R u1 Z795 1)⟩,⟨(R u71 Z1146 71),Z2753,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R u124 Z1420 124),(R u126 Z3199 126),(R u124 Z1420 124),(R u124 Z1420 124)⟩⟩,⟨⟨Z457,(R u6 Z1921 6),Z3776,Z457⟩,⟨Z889,(R u57 (R u53 Z2505 53) 57),Z4064,Z889⟩,⟨(R u57 Z1226 57),(R u53 Z2807 53),(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨(R u126 Z1526 126),Z3320,(R u126 Z1526 126),(R u126 Z1526 126)⟩⟩,⟨⟨(R Z551 u44 44),(R (R Z2059 u72 72) u112 112),Z3833,(R Z551 u44 44)⟩,⟨(R Z947 u67 67),Z2626,(R (R Z4105 u48 48) u112 112),(R Z947 u67 67)⟩,⟨(R Z1321 u122 122),Z2892,(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨Z1619,Z3491,Z1619,Z1619⟩⟩⟩,⟨⟨⟨Z161,Z1731,Z3579,Z161⟩,⟨(R u70 Z679 70),(R (R Z2222 u105 105) u123 123),Z4016,(R u70 Z679 70)⟩,⟨(R u6 Z1069 6),(R u124 Z2678 124),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1402,(R u63 (R u57 Z3011 57) 63),Z1402,Z1402⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z1796 u67 67),Z3708,(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z2377 u109 109) u112 112),(R (R Z4040 u48 48) u112 112),(R (R Z840 u89 89) u113 113)⟩,⟨Z1163,(R u53 Z2760 53),Z1163,Z1163⟩,⟨(R (R u29 Z1451 29) u61 61),(R u63 (R Z3234 u61 61) 63),(R (R u29 Z1451 29) u61 61),(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨Z474,(R u70 Z1947 70),Z3784,Z474⟩,⟨Z898,Z2563,(R (R Z4069 u48 48) u112 112),Z898⟩,⟨Z1271,(R u63 (R u53 Z2817 53) 63),Z1271,Z1271⟩,⟨(R u63 Z1541 63),Z3339,(R u63 Z1541 63),(R u63 Z1541 63)⟩⟩,⟨⟨(R u108 Z566 108),(R u57 Z2072 57),Z3840,(R u108 Z566 108)⟩,⟨Z954,(R (R Z2642 u113 113) u123 123),Z4113,Z954⟩,⟨Z1346,Z2907,Z1346,Z1346⟩,⟨Z1638,Z3509,Z1638,Z1638⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1746,Z3614,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z732 71),(R u124 (R u108 Z2263 108) 124),Z4021,(R u71 Z732 71)⟩,⟨(R u70 Z1100 70),Z2686,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u124 Z1410 124),(R u57 Z3015 57),(R u124 Z1410 124),(R u124 Z1410 124)⟩⟩,⟨⟨Z428,(R u108 Z1827 108),Z3715,Z428⟩,⟨Z856,(R u63 Z2401 63),Z4048,Z856⟩,⟨(R Z1187 u8 8),Z2791,(R Z1187 u8 8),(R Z1187 u8 8)⟩,⟨(R u29 Z1483 29),(R (R (R Z3290 u48 48) u60 60) u62 62),(R u29 Z1483 29),(R u29 Z1483 29)⟩⟩,⟨⟨Z484,(R u7 Z1965 7),Z3791,Z484⟩,⟨(R Z919 u3 3),(R (R Z2588 u113 113) u122 122),Z4090,(R Z919 u3 3)⟩,⟨Z1293,(R u63 Z2824 63),Z1293,Z1293⟩,⟨(R u63 (R u29 Z1550 29) 63),Z3380,(R u63 (R u29 Z1550 29) 63),(R u63 (R u29 Z1550 29) 63)⟩⟩,⟨⟨(R u45 (R u29 Z590 29) 45),(R Z2138 u44 44),Z3866,(R u45 (R u29 Z590 29) 45)⟩,⟨Z977,Z2651,(R (R Z4124 u48 48) u112 112),Z977⟩,⟨(R (R Z1374 u89 89) u123 123),Z2911,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,⟨(R u65 Z1673 65),Z3546,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1754,Z3619,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z777,(R u45 Z2280 45),Z4026,Z777⟩,⟨(R u7 Z1116 7),(R u124 Z2691 124),(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1415,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z1415,Z1415⟩⟩,⟨⟨Z437,(R u53 (R u45 Z1860 45) 53),Z3722,Z437⟩,⟨(R Z866 u2 2),(R u57 (R u53 Z2493 53) 57),Z4053,(R Z866 u2 2)⟩,⟨(R Z1212 u72 72),(R u126 Z2796 126),(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨(R u126 Z1520 126),(R u124 Z3308 124),(R u126 Z1520 126),(R u126 Z1520 126)⟩⟩,⟨⟨Z519,(R u71 Z2003 71),Z3826,Z519⟩,⟨Z935,Z2594,Z4095,Z935⟩,⟨(R (R Z1317 u89 89) u122 122),Z2859,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1587,Z3410,Z1587,Z1587⟩⟩,⟨⟨(R u6 Z638 6),(R u108 Z2156 108),Z3881,(R u6 Z638 6)⟩,⟨Z990,Z2659,(R (R Z4140 u48 48) u112 112),Z990⟩,⟨Z1378,(R u57 Z2921 57),Z1378,Z1378⟩,⟨Z1701,Z3568,Z1701,Z1701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1722,Z3575,(R u65 Z32 65)⟩,⟨(R u70 Z674 70),(R Z2194 u44 44),Z3886,(R u70 Z674 70)⟩,⟨(R u53 (R u29 Z1019 29) 53),(R u124 Z2675 124),(R u53 (R u29 Z1019 29) 53),(R u53 (R u29 Z1019 29) 53)⟩,⟨Z1387,(R u57 Z2955 57),Z1387,Z1387⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1786,Z3689,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u1 Z798 1),(R u45 Z2336 45),Z4036,(R u1 Z798 1)⟩,⟨(R u71 Z1153 71),(R u53 Z2754 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u124 Z1421 124),(R u126 (R Z3210 u122 122) 126),(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨Z459,(R u70 Z1938 70),Z3778,Z459⟩,⟨(R Z892 u66 66),(R u57 (R u53 Z2506 53) 57),Z4065,(R Z892 u66 66)⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u63 (R u53 Z2808 53) 63),(R u57 (R u29 Z1229 29) 57),(R u57 (R u29 Z1229 29) 57)⟩,⟨Z1534,Z3331,Z1534,Z1534⟩⟩,⟨⟨(R Z553 u44 44),(R (R Z2061 u72 72) u112 112),Z3835,(R Z553 u44 44)⟩,⟨(R Z950 u67 67),Z2627,Z4106,(R Z950 u67 67)⟩,⟨Z1322,Z2898,Z1322,Z1322⟩,⟨Z1624,Z3500,Z1624,Z1624⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1736,Z3591,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z717 71),(R u124 (R u108 Z2252 108) 124),Z4017,(R u71 Z717 71)⟩,⟨(R u6 Z1076 6),(R u124 Z2681 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1403,(R u63 (R u57 Z3012 57) 63),Z1403,Z1403⟩⟩,⟨⟨Z421,Z1799,Z3710,Z421⟩,⟨Z845,(R u63 (R u45 Z2394 45) 63),Z4041,Z845⟩,⟨Z1168,Z2765,Z1168,Z1168⟩,⟨(R (R u29 Z1454 29) u61 61),(R u63 (R Z3237 u61 61) 63),(R (R u29 Z1454 29) u61 61),(R (R u29 Z1454 29) u61 61)⟩⟩,⟨⟨Z477,(R u70 Z1949 70),Z3786,Z477⟩,⟨Z902,Z2565,Z4070,Z902⟩,⟨Z1274,(R u53 Z2819 53),Z1274,Z1274⟩,⟨(R u63 Z1543 63),Z3372,(R u63 Z1543 63),(R u63 Z1543 63)⟩⟩,⟨⟨(R u108 Z569 108),(R u57 Z2074 57),Z3841,(R u108 Z569 108)⟩,⟨Z973,(R (R Z2644 u113 113) u123 123),(R (R Z4115 u48 48) u112 112),Z973⟩,⟨(R (R Z1370 u89 89) u123 123),Z2908,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨Z1639,Z3510,Z1639,Z1639⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1749,Z3615,(R u70 Z277 70)⟩,⟨Z745,(R u124 (R u108 Z2265 108) 124),Z4022,Z745⟩,⟨(R u70 Z1102 70),(R u124 Z2687 124),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u124 Z1411 124),(R u124 (R u108 Z3095 108) 124),(R u124 Z1411 124),(R u124 Z1411 124)⟩⟩,⟨⟨Z431,(R u108 Z1836 108),Z3718,Z431⟩,⟨Z858,(R (R (R Z2429 u109 109) u112 112) u127 127),Z4050,Z858⟩,⟨Z1198,Z2792,Z1198,Z1198⟩,⟨(R u29 Z1484 29),(R u126 (R u124 Z3301 124) 126),(R u29 Z1484 29),(R u29 Z1484 29)⟩⟩,⟨⟨Z506,(R u71 Z1991 71),Z3792,Z506⟩,⟨(R Z924 u3 3),(R (R Z2589 u113 113) u122 122),Z4091,(R Z924 u3 3)⟩,⟨Z1294,Z2838,Z1294,Z1294⟩,⟨Z1565,Z3382,Z1565,Z1565⟩⟩,⟨⟨(R u45 (R u29 Z599 29) 45),(R Z2140 u44 44),Z3868,(R u45 (R u29 Z599 29) 45)⟩,⟨Z978,Z2653,Z4125,Z978⟩,⟨Z1375,(R u57 Z2914 57),Z1375,Z1375⟩,⟨(R (R Z1687 u105 105) u113 113),Z3563,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1763,Z3620,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R Z787 u72 72) u112 112),(R (R u45 Z2297 45) u61 61),Z4028,(R (R Z787 u72 72) u112 112)⟩,⟨(R u7 Z1127 7),(R u124 Z2693 124),(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u124 Z1416 124),(R u126 (R u125 Z3186 125) 126),(R u124 Z1416 124),(R u124 Z1416 124)⟩⟩,⟨⟨Z440,Z1879,Z3735,Z440⟩,⟨(R Z868 u2 2),(R u57 Z2496 57),(R (R Z4055 u48 48) u112 112),(R Z868 u2 2)⟩,⟨(R Z1213 u72 72),(R u126 Z2797 126),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨(R u126 Z1522 126),Z3317,(R u126 Z1522 126),(R u126 Z1522 126)⟩⟩,⟨⟨(R Z522 u67 67),Z2005,Z3827,(R Z522 u67 67)⟩,⟨Z939,Z2615,Z4096,Z939⟩,⟨(R (R Z1318 u89 89) u122 122),Z2881,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1609,Z3432,Z1609,Z1609⟩⟩,⟨⟨(R u6 Z647 6),(R (R Z2168 u105 105) u122 122),Z3882,(R u6 Z647 6)⟩,⟨Z1001,Z2660,(R (R Z4141 u48 48) u112 112),Z1001⟩,⟨Z1380,(R u57 Z2926 57),Z1380,Z1380⟩,⟨Z1704,Z3569,Z1704,Z1704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1725,Z3577,(R u65 Z33 65)⟩,⟨(R u70 Z676 70),(R u108 Z2203 108),Z3888,(R u70 Z676 70)⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),Z2676,(R (R (R Z1054 u69 69) u93 93) u117 117),(R (R (R Z1054 u69 69) u93 93) u117 117)⟩,⟨Z1389,(R u57 Z2956 57),Z1389,Z1389⟩⟩,⟨⟨Z391,Z1789,Z3696,Z391⟩,⟨(R u1 Z806 1),(R u126 Z2372 126),Z4037,(R u1 Z806 1)⟩,⟨(R u71 Z1155 71),(R u53 Z2757 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1422,(R u63 (R Z3232 u61 61) 63),Z1422,Z1422⟩⟩,⟨⟨Z466,(R u70 Z1940 70),Z3780,Z466⟩,⟨(R Z894 u66 66),Z2541,Z4066,(R Z894 u66 66)⟩,⟨(R u57 (R u29 Z1235 29) 57),(R u63 Z2811 63),(R u57 (R u29 Z1235 29) 57),(R u57 (R u29 Z1235 29) 57)⟩,⟨(R u29 Z1536 29),Z3335,(R u29 Z1536 29),(R u29 Z1536 29)⟩⟩,⟨⟨(R u108 Z557 108),(R u57 Z2067 57),Z3837,(R u108 Z557 108)⟩,⟨Z951,Z2639,Z4107,Z951⟩,⟨Z1344,Z2904,Z1344,Z1344⟩,⟨Z1635,Z3501,Z1635,Z1635⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1741 u66 66),Z3596,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z720 71),(R u124 (R u108 Z2257 108) 124),Z4019,(R u71 Z720 71)⟩,⟨(R u70 Z1095 70),(R u124 Z2682 124),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u124 Z1405 124),(R u57 Z3013 57),(R u124 Z1405 124),(R u124 Z1405 124)⟩⟩,⟨⟨Z424,(R Z1823 u44 44),Z3712,Z424⟩,⟨Z847,(R u63 (R u45 Z2396 45) 63),Z4042,Z847⟩,⟨Z1176,Z2766,Z1176,Z1176⟩,⟨Z1481,Z3264,Z1481,Z1481⟩⟩,⟨⟨Z478,(R u70 Z1950 70),Z3787,Z478⟩,⟨Z905,Z2583,Z4071,Z905⟩,⟨Z1291,(R u63 (R u53 Z2821 53) 63),Z1291,Z1291⟩,⟨(R u63 (R u29 Z1547 29) 63),Z3373,(R u63 (R u29 Z1547 29) 63),(R u63 (R u29 Z1547 29) 63)⟩⟩,⟨⟨Z574,(R u57 (R u45 Z2076 45) 57),Z3854,Z574⟩,⟨Z975,Z2647,Z4116,Z975⟩,⟨(R (R Z1371 u89 89) u123 123),Z2909,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨Z1640,Z3512,Z1640,Z1640⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1751,Z3616,(R u70 Z278 70)⟩,⟨Z751,(R u124 (R u108 Z2269 108) 124),(R (R Z4024 u48 48) u112 112),Z751⟩,⟨(R u70 Z1103 70),(R u124 Z2688 124),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1413,(R u124 (R u108 Z3097 108) 124),Z1413,Z1413⟩⟩,⟨⟨Z433,Z1848,Z3719,Z433⟩,⟨Z860,(R (R (R Z2431 u109 109) u112 112) u127 127),Z4051,Z860⟩,⟨Z1204,(R u126 Z2793 126),Z1204,Z1204⟩,⟨(R u29 Z1486 29),(R u126 (R u124 Z3303 124) 126),(R u29 Z1486 29),(R u29 Z1486 29)⟩⟩,⟨⟨Z513,(R u71 Z1994 71),Z3801,Z513⟩,⟨Z926,(R (R Z2591 u113 113) u122 122),Z4092,Z926⟩,⟨Z1307,Z2839,Z1307,Z1307⟩,⟨Z1566,Z3384,Z1566,Z1566⟩⟩,⟨⟨Z607,(R Z2141 u44 44),Z3875,Z607⟩,⟨Z979,Z2654,Z4126,Z979⟩,⟨Z1376,(R u57 Z2917 57),Z1376,Z1376⟩,⟨Z1693,Z3564,Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1775,Z3653,(R u71 Z311 71)⟩,⟨(R (R Z789 u72 72) u112 112),(R (R u45 Z2299 45) u61 61),Z4032,(R (R Z789 u72 72) u112 112)⟩,⟨(R u71 Z1142 71),(R (R u53 Z2721 53) u61 61),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u124 Z1417 124),(R u126 (R u125 Z3188 125) 126),(R u124 Z1417 124),(R u124 Z1417 124)⟩⟩,⟨⟨Z450,(R (R Z1901 u69 69) u117 117),Z3763,Z450⟩,⟨Z880,(R u57 Z2497 57),Z4056,Z880⟩,⟨(R u57 Z1220 57),(R Z2802 u117 117),(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R u126 Z1523 126),Z3318,(R u126 Z1523 126),(R u126 Z1523 126)⟩⟩,⟨⟨(R Z526 u67 67),Z2011,Z3829,(R Z526 u67 67)⟩,⟨Z942,Z2616,Z4102,Z942⟩,⟨(R (R Z1319 u89 89) u122 122),Z2884,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1612,Z3434,Z1612,Z1612⟩⟩,⟨⟨(R u70 Z667 70),Z2170,Z3883,(R u70 Z667 70)⟩,⟨Z1002,Z2663,(R (R Z4143 u48 48) u112 112),Z1002⟩,⟨Z1381,(R u57 Z2927 57),Z1381,Z1381⟩,⟨Z1705,Z3570,Z1705,Z1705⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1835083 ok1835083)
