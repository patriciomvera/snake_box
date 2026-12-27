import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 983140) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356260897) (lf 140202833862875)) (node (node (lf 385055) (lf 17046683653) (lf 385055) (lf 385055)) (lf 129204361715875) (lf 127008023109831) (lf 127558852591782)) (node (node (lf 6715326495144419672198) (lf 15704342545) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 1695823) (lf 1080992568866095278)) (node (node (lf 2214846487) (lf 16107618358) (lf 2214846487) (lf 2214846487)) (lf 103366643761306) (lf 123709622509721) (lf 3293443))) (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 17046683768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9445602264933595545776) (lf 9371954918370892693662)) (node (node (lf 401425) (lf 12885426183) (lf 401425) (lf 401425)) (lf 11611234469) (lf 128107668906183) (lf 131957033582792)) (node (node (lf 119307817394327) (lf 117657945423896) (lf 119307817394327) (lf 119307817394327)) (lf 252231819058266134) (lf 1712209) (lf 141303419314353)) (node (node (lf 12819095703) (lf 109964048269376) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 414381199000682522) (lf 3244303))) (node (node (node (lf 1237127) (lf 10200743941) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 13624713411) (lf 9445746397716005126304)) (node (node (lf 3025491222364862709779) (lf 1966087) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702695) (lf 58829979607107) (lf 129758144315562)) (node (node (lf 10404369013426501156891) (lf 119858042454056) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279136297) (lf 5839151171) (lf 70927023595583)) (node (node (lf 106113677910169) (lf 128656283091016) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956087) (lf 68725987057741) (lf 3277089))) (node (node (node (lf 630813) (lf 14630469637) (lf 630813) (lf 630813)) (lf 8560118009301034123400) (lf 56629748359235) (lf 59930162274341)) (node (node (lf 30238650343447) (lf 12482723857) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 6241755211) (lf 16175161575)) (node (node (lf 2214830101) (lf 819252) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 51682885648454) (lf 70926889590849)) (node (node (lf 2886000675) (lf 126458467762266) (lf 2886000675) (lf 2886000675)) (lf 140200686117051) (lf 53332690034719) (lf 3211577)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 94569275629700) (lf 16108011622) (lf 94569275629700) (lf 94569275629700)) (lf 4722659250934043246624) (lf 123710025162911)) (node (node (lf 1433745) (lf 1105937) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 1646665) (lf 57731273498665)) (node (node (lf 7896026205551422750854) (lf 983057) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661720085) (lf 6375989323) (lf 17248952557)) (node (node (lf 4228112411) (lf 105565599039546) (lf 4228112411) (lf 4228112411)) (lf 68723839311931) (lf 14564270233) (lf 3211529))) (node (node (node (lf 303109) (lf 3342701) (lf 303109) (lf 303109)) (lf 100617059377319) (lf 9445602263833815416992) (lf 576514084926357584)) (node (node (lf 1450129) (lf 14362001415) (lf 1450129) (lf 1450129)) (lf 12685025453) (lf 128106595131529) (lf 1925227)) (node (node (lf 6789122479188201341064) (lf 126454038577176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954168982) (lf 12396644407632502292496) (lf 679987)) (node (node (lf 1318945) (lf 12885721152) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 122610245001371) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 425989) (lf 40134926082057) (lf 40134926082057)) (lf 3837174995301750325256) (lf 55530236715075) (lf 7181475939)) (node (node (lf 84672462880915) (lf 1015815) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 120410416455883) (lf 59930565189677)) (node (node (lf 120407060603027) (lf 128654135607336) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 12470404365078690807826) (lf 70377267773502)) (node (node (lf 123705863938201) (lf 139651399532616) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148511) (lf 15101305051) (lf 3211559))) (node (node (node (lf 1679505) (lf 819205) (lf 1679505) (lf 1679505)) (lf 58827831877675) (lf 56630151012419) (lf 486444291670442020)) (node (node (lf 47832446984211) (lf 13422362641) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 7315529805) (lf 17114734823)) (node (node (lf 6241361941) (lf 983092) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 423386199232135190) (lf 141304358904001)) (node (node (lf 11476967587) (lf 14630748250) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 69825498701903) (lf 3211583)))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 16108044394) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744801) (lf 140202699612375)) (node (node (lf 1695879) (lf 11274616839) (lf 1695879) (lf 1695879)) (lf 4094009387) (lf 468418346611163204) (lf 66527500738633)) (node (node (lf 31337759301653) (lf 17046683665) (lf 31337759301653) (lf 31337759301653)) (lf 270245118056103956) (lf 14966989007) (lf 16175145169)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 52233044189259) (lf 3178765))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (lf 127005338427555) (lf 5570601027) (lf 141302345490653)) (node (node (lf 1812111379) (lf 15033171975) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 8560226109437932765320) (lf 59380809351242)) (node (node (lf 7969822190145161576584) (lf 10201563160) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 132506252353743) (lf 70926889492541)) (node (node (lf 35736342732825) (lf 12885884992) (lf 35736342732825) (lf 35736342732825)) (lf 103916332482716) (lf 120960977551514) (lf 3211543))) (node (node (node (lf 110512261243017) (lf 12482723845) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160359) (lf 11953940561512599404548) (lf 6913024067)) (node (node (lf 10182728842672787832836) (lf 10200743953) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1564847) (lf 129207314784459) (lf 68726792429613)) (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 1810629) (lf 2105473)) (node (node (lf 8264866511433774596240) (lf 126458199326806) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672815) (lf 14832853149) (lf 3195179))) (node (node (node (lf 1679517) (lf 15704342533) (lf 1679517) (lf 1679517)) (lf 10994736874783114616866) (lf 113812943986883) (lf 56631493189671)) (node (node (lf 100615582834835) (lf 14630469649) (lf 100615582834835) (lf 100615582834835)) (lf 8855301943827497320592) (lf 14027432139) (lf 17114734767)) (node (node (lf 12684861595) (lf 105565330604086) (lf 12684861595) (lf 12684861595)) (lf 279256166205636634) (lf 122060287959190) (lf 141304291786944)) (node (node (lf 29139809902627) (lf 128657893703776) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866551) (lf 52232909938719) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 1966200) (lf 56628540137507) (lf 56628540137507)) (lf 141300197695665) (lf 140202699579599)) (node (node (lf 927837191354318982) (lf 12214255623) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 468418346611146760) (lf 132506789404873)) (node (node (lf 252219172996694024) (lf 100065759117336) (lf 252219172996694024) (lf 252219172996694024)) (lf 34638307680295) (lf 1695947) (lf 141303419347177)) (node (node (lf 14966595743) (lf 16107651130) (lf 14966595743) (lf 14966595743)) (lf 68723839311925) (lf 52232909905947) (lf 3293453))) (node (node (node (lf 188423) (lf 139269) (lf 188423) (lf 188423)) (lf 8486322024707362447494) (lf 5570650179) (lf 123710025113761)) (node (node (lf 3422740499) (lf 15435874311) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 1663051) (lf 58830449360938)) (node (node (lf 50031738740763) (lf 102265856147496) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136309) (lf 8265082710607389065360) (lf 70377133539388)) (node (node (lf 87045020344130017658339344) (lf 119860189937736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244527) (lf 68725987057755) (lf 3244315))) (node (node (node (lf 237585) (lf 13422362629) (lf 237585) (lf 237585)) (lf 6789194545579406164104) (lf 13758963909) (lf 59930430972003)) (node (node (lf 702645114753925252) (lf 426001) (lf 702645114753925252) (lf 702645114753925252)) (lf 11215841098488869093392) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 1286173) (lf 13422362676) (lf 1286173) (lf 1286173)) (lf 94300641436780481776779288) (lf 1761367) (lf 70927023808609)) (node (node (lf 1335331) (lf 14362312790) (lf 1335331) (lf 1335331)) (lf 96114251527134608588390430) (lf 1826911) (lf 3211569))) (node (node (node (lf 385041) (lf 983045) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 127007486189767) (lf 57181517430822)) (node (node (lf 118209782161559) (lf 819217) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 14832738501) (lf 17114685647)) (node (node (lf 14832378013) (lf 123157516910646) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 15101272279) (lf 3195139)) (node (node (lf 55528357437477) (lf 139653010145376) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833759) (lf 69825364418591) (lf 3342661))))) (node (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 1015908) (lf 95119098552483) (lf 95119098552483)) (lf 2398355985748246003744) (lf 123710025195679)) (node (node (lf 647199) (lf 17046741118) (lf 647199) (lf 647199)) (lf 129205167055019) (lf 7896134315035445444742) (lf 1908841)) (node (node (lf 7895918115861830975622) (lf 15704662122) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 92484965266054652776169490) (lf 5436465223) (lf 1144046262452601006)) (node (node (lf 4228128799) (lf 12214796342) (lf 4228128799) (lf 4228128799)) (lf 104466155389082) (lf 119311441666201) (lf 3326211))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 17046683772) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595545760) (lf 9371950412022486253726)) (node (node (lf 663569) (lf 12886007872) (lf 663569) (lf 663569)) (lf 12684992683) (lf 128107132035269) (lf 131957033582760)) (node (node (lf 119309428007063) (lf 119856968712216) (lf 119309428007063) (lf 119309428007063)) (lf 105015777091751) (lf 53331750412361) (lf 9445818463007429755056)) (node (node (lf 14966579351) (lf 117660629778496) (lf 14966579351) (lf 14966579351)) (lf 95507501207548606221221916) (lf 423388398255423514) (lf 3260687))) (node (node (node (lf 1368199) (lf 10201636888) (lf 1368199) (lf 1368199)) (lf 57727649128487) (lf 13624729795) (lf 9445746397715736690848)) (node (node (lf 10134659219) (lf 1966215) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 12175256455500821782594) (lf 1941613)) (node (node (lf 102815008792731) (lf 123156577386536) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 5839151123) (lf 8590975070)) (node (node (lf 123705863954585) (lf 16107765832) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 68725987057693) (lf 3178789))) (node (node (node (lf 9887797121271134814212) (lf 14630821978) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034107016) (lf 47834058006599) (lf 486445941139456068)) (node (node (lf 47830836387863) (lf 12483436602) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 7315497035) (lf 17114734827)) (node (node (lf 4093911069) (lf 15435874356) (lf 4093911069) (lf 4093911069)) (lf 105565532897448) (lf 51682885648406) (lf 70926889394241)) (node (node (lf 3422871587) (lf 128657491050586) (lf 3422871587) (lf 3422871587)) (lf 106115691372719) (lf 53332690001999) (lf 3277113)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 15436021862) (lf 1368103) (lf 1368103)) (lf 4722659249834531618848) (lf 140202833862863)) (node (node (lf 1695889) (lf 1187975) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 40136939708425) (lf 66527500755017)) (node (node (lf 1253401) (lf 1187960) (lf 1253401) (lf 1253401)) (lf 270246767524986916) (lf 6375989319) (lf 16175177937)) (node (node (lf 6375596059) (lf 109963645616186) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 123709622395033) (lf 3227913))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (lf 127005338443943) (lf 1597507) (lf 576514084926357536)) (node (node (lf 1712273) (lf 14362402902) (lf 1712273) (lf 1712273)) (lf 15906250925) (lf 128107668971721) (lf 59930565173323)) (node (node (lf 7969714099905612644488) (lf 128653061865496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 114912858317001) (lf 6577340466)) (node (node (lf 35736342749209) (lf 126456722931776) (lf 35736342749209) (lf 35736342749209)) (lf 864795044787617948) (lf 122060556427466) (lf 3195157))) (node (node (node (lf 79790579942186610048679940) (lf 1089588) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3837174995301750308872) (lf 55530505150531) (lf 6778806339)) (node (node (lf 1220629) (lf 1106044) (lf 1220629) (lf 1220629)) (lf 1433771) (lf 129206509478091) (lf 68726792478797)) (node (node (lf 120409073885339) (lf 16107503656) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 1810649) (lf 8523595838)) (node (node (lf 123708011454621) (lf 119861129461846) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705591) (lf 123709890977997) (lf 3227943))) (node (node (node (lf 1286277) (lf 1089636) (lf 1286277) (lf 1286277)) (lf 58827831894059) (lf 56630687883331) (lf 486445941139210276)) (node (node (lf 47832447049751) (lf 13422960712) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 6241755205) (lf 16175128783)) (node (node (lf 6241624093) (lf 1015860) (lf 6241624093) (lf 6241624093)) (lf 34638710399019) (lf 122610110881943) (lf 141304358772929)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 69825498701855) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 15704457322) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171361) (lf 122610245099679)) (node (node (lf 1433759) (lf 11275395112) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 360328107062231048) (lf 66527500738601)) (node (node (lf 18143619751945) (lf 17046839422) (lf 18143619751945) (lf 18143619751945)) (lf 270246767524872212) (lf 1712335) (lf 17248952529)) (node (node (lf 10805829787) (lf 12483067962) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 52233044189211) (lf 3195149))) (node (node (node (lf 1613957) (lf 1105925) (lf 1613957) (lf 1613957)) (lf 127005875298467) (lf 6644342851) (lf 123710025212065)) (node (node (lf 3422724115) (lf 15033491552) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 59380809351210)) (node (node (lf 7969822190145161560200) (lf 139648178307096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558581) (lf 132505178579145) (lf 68726792364093)) (node (node (lf 53328528777241) (lf 12885917760) (lf 53328528777241) (lf 53328528777241)) (lf 105565801250972) (lf 122060489179290) (lf 3277079))) (node (node (node (lf 6198790635083801870468) (lf 12483338298) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104447402121) (lf 11953940561512800755716) (lf 6913024035)) (node (node (lf 10182836931262867980292) (lf 10201735192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1450033) (lf 120410416439491) (lf 13429720636300764741676)) (node (node (lf 120409073868947) (lf 12214255668) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 1810581) (lf 70927023841401)) (node (node (lf 8265006124671624773776) (lf 128657222615126) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672799) (lf 15101305037) (lf 3244331))) (node (node (node (lf 1679533) (lf 15704563818) (lf 1679533) (lf 1679533)) (lf 10994736881380318609451) (lf 118210990497987) (lf 57181517660230)) (node (node (lf 118207768879251) (lf 14630920282) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 13758980293) (lf 17114685671)) (node (node (lf 14832345243) (lf 109963377180726) (lf 14832345243) (lf 14832345243)) (lf 270248416591036442) (lf 118761685827734) (lf 141303352131776)) (node (node (lf 55528088969251) (lf 16107962464) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 69825364451407) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1966204) (lf 56628540203047) (lf 56628540203047)) (lf 141300197695649) (lf 140202699579551)) (node (node (lf 1187857) (lf 12214919222) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 114912455614661) (lf 132506789404841)) (node (node (lf 252219172996677640) (lf 102264782405656) (lf 252219172996677640) (lf 252219172996677640)) (lf 34638307581975) (lf 14966972615) (lf 132507057856721)) (node (node (lf 10671579287) (lf 12483231802) (lf 10671579287) (lf 10671579287)) (lf 68723839311917) (lf 423388948615282762) (lf 3326221))) (node (node (node (lf 319495) (lf 1187845) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 6644392003) (lf 9445746397716005191888)) (node (node (lf 5570224147) (lf 15436144742) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 58829979623499) (lf 15906726091)) (node (node (lf 50031738707987) (lf 105564391079976) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558569) (lf 8855378520966094717072) (lf 68726725247036)) (node (node (lf 87046200935750735069642768) (lf 123158724870216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956091) (lf 53332555816989) (lf 3277083))) (node (node (node (lf 368657) (lf 13422862408) (lf 368657) (lf 368657)) (lf 8560118009301034123428) (lf 918844288368394372) (lf 57731139264549)) (node (node (lf 1237015) (lf 1187892) (lf 1237015) (lf 1237015)) (lf 11215908654132681342992) (lf 981897982156300482) (lf 131957302051020)) (node (node (lf 1946378261) (lf 14362001460) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 52232641470535) (lf 70927023808577)) (node (node (lf 2617548835) (lf 139652339056726) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 53332690034775) (lf 3244337))) (node (node (node (lf 647185) (lf 1089656) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 127008023060679) (lf 56631426072614)) (node (node (lf 118208171532435) (lf 1187940) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 15906480325) (lf 17114685615)) (node (node (lf 12684861589) (lf 12214632502) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 14564384969) (lf 3219847)) (node (node (lf 55528894308389) (lf 15435874404) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751483038) (lf 105784551419033653416149022) (lf 3211591))))) (node (node (node (node (node (lf 286727) (lf 3293515) (lf 286727) (lf 286727)) (node (lf 92370051022980) (lf 17046683748) (lf 92370051022980) (lf 92370051022980)) (lf 4722659250934311747632) (lf 123710025162959)) (node (node (lf 9961593105864873607174) (lf 139271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 8486430125394151096454) (lf 66527500755045)) (node (node (lf 7896026202252887867526) (lf 1966097) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33538661834789) (lf 6376005711) (lf 1144046262184165550)) (node (node (lf 6375612447) (lf 12214829110) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 15101272265) (lf 3350935))) (node (node (node (lf 73733) (lf 3195245) (lf 73733) (lf 73733)) (lf 100616656707747) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 1187977) (lf 13422362631) (lf 1187977) (lf 1187977)) (lf 15906218155) (lf 114912455598217) (lf 128108541313192)) (node (node (lf 88520954912905) (lf 123155503644696) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 53331750395977) (lf 811091)) (node (node (lf 14966841503) (lf 119859653066816) (lf 14966841503) (lf 14966841503)) (lf 95509714830349899919622172) (lf 122610379350171) (lf 3293455))) (node (node (node (lf 1630343) (lf 11274616837) (lf 1630343) (lf 1630343)) (lf 3837174995301750325284) (lf 111063963566275) (lf 9445746396616225063072)) (node (node (lf 10403094675) (lf 983047) (lf 10403094675) (lf 10403094675)) (lf 1450159) (lf 12175328513094859710530) (lf 68726792478821)) (node (node (lf 120407194837147) (lf 11275108392) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 6107586627) (lf 8590975038)) (node (node (lf 123708011454623) (lf 13422755912) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956063) (lf 12839366271999406604316) (lf 3195173))) (node (node (node (lf 1286289) (lf 15033171973) (lf 1286289) (lf 1286289)) (lf 1400875) (lf 56630151028807) (lf 486445941139456036)) (node (node (lf 47832447000599) (lf 12885426193) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 5436448837) (lf 16175161551)) (node (node (lf 6241394717) (lf 15704342580) (lf 6241394717) (lf 6241394717)) (lf 105565532897432) (lf 47834259308566) (lf 70926620958785)) (node (node (lf 3615787041520735256611) (lf 16107913306) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115691372703) (lf 69825498701911) (lf 3277117)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 15436054630) (lf 30239321546787) (lf 30239321546787)) (lf 106115691389089) (lf 140202833862815)) (node (node (lf 1302663) (lf 10200743943) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 44535120453641) (lf 66527500754985)) (node (node (lf 18143619768341) (lf 1015825) (lf 18143619768341) (lf 18143619768341)) (lf 270246767524986900) (lf 14027448523) (lf 16175177905)) (node (node (lf 4228112407) (lf 117660227125306) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 1008925627905540248) (lf 3260681))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (lf 127005875314855) (lf 4765294659) (lf 576514084926259232)) (node (node (lf 1204243) (lf 14630469639) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 8560262142083443769540) (lf 59930565173291)) (node (node (lf 7969822190145161576596) (lf 16107372568) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 123709085573321) (lf 70926621024313)) (node (node (lf 53328528793625) (lf 128655746220096) (lf 53328528793625) (lf 53328528793625)) (lf 105565801365676) (lf 999920078253801626) (lf 3227925))) (node (node (node (lf 79791760533807327459983364) (lf 12214255621) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716168335525) (lf 55530505183301) (lf 6778806307)) (node (node (lf 29138736029715) (lf 17046683655) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 120410282221763) (lf 68726792478765)) (node (node (lf 102815008776339) (lf 11275272232) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 14832836757) (lf 17114587327)) (node (node (lf 123708011454617) (lf 123159664394326) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705583) (lf 123709890977949) (lf 3309863))) (node (node (node (lf 1417349) (lf 15435874309) (lf 1417349) (lf 1417349)) (lf 58827831861283) (lf 56630687948871) (lf 1892455)) (node (node (lf 84023517438318590189256710) (lf 14362001425) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607913) (lf 7315497029) (lf 16175128751)) (node (node (lf 10805813403) (lf 17046683700) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 122609976533143) (lf 141303419248833)) (node (node (lf 93469629776035) (lf 15033204832) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309487) (lf 52232909938767) (lf 3309887)))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 15704490090) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728441) (lf 140202699612367)) (node (node (lf 1695903) (lf 425991) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 468414498119122952) (lf 57731139051561)) (node (node (lf 252219172996694036) (lf 92369177608216) (lf 252219172996694036) (lf 252219172996694036)) (lf 1499191) (lf 13893198023) (lf 17248952497)) (node (node (lf 10805829783) (lf 126456320278586) (lf 10805829783) (lf 10805829783)) (lf 35738221977645) (lf 51133398278219) (lf 3244301))) (node (node (node (lf 1105927) (lf 1089543) (lf 1105927) (lf 1105927)) (lf 127005875364007) (lf 5033746499) (lf 141302345490649)) (node (node (lf 5570207763) (lf 819207) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 8560262142083443769480) (lf 59380809154602)) (node (node (lf 1269787) (lf 11274715176) (lf 1269787) (lf 1269787)) (lf 31339772813353) (lf 132506252353741) (lf 70377133670492)) (node (node (lf 53330676293661) (lf 139650862661696) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 1810525) (lf 3162395))) (node (node (node (lf 7379382255801213173892) (lf 12885426181) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160357) (lf 13490495683) (lf 7181459523)) (node (node (lf 10268876947) (lf 11274616849) (lf 10268876947) (lf 10268876947)) (lf 35737416622121) (lf 129206509461699) (lf 13429788191944845393964)) (node (node (lf 837756402579759250) (lf 12482723892) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 1613973) (lf 70927023841377)) (node (node (lf 8265006124671624741008) (lf 16107880534) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96111964126363120197550110) (lf 15101304989) (lf 3309867))) (node (node (node (lf 918828892453732484) (lf 1966085) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082665643) (lf 127007083520195) (lf 57181517660198)) (node (node (lf 100615985504407) (lf 15033171985) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 14832738507) (lf 15772475599)) (node (node (lf 10805813397) (lf 117659958689846) (lf 10805813397) (lf 10805813397)) (lf 279255615845777434) (lf 999917878962077846) (lf 3162371)) (node (node (lf 55528894275619) (lf 15033368672) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 69825364451359) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 17047617662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197630113) (lf 8265145767599913156766)) (node (node (lf 139273) (lf 12482723847) (lf 139273) (lf 139273)) (lf 7315234853) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 88520954929301) (lf 105563317338136) (lf 88520954929301) (lf 88520954929301)) (lf 279253966913945638) (lf 1695943) (lf 141303419347153)) (node (node (lf 12819095707) (lf 12483264570) (lf 12819095707) (lf 12819095707)) (lf 68723839311901) (lf 423388948615282714) (lf 3162383))) (node (node (node (lf 581639) (lf 1089553) (lf 581639) (lf 581639)) (lf 1384489) (lf 3615931174303144902723) (lf 8302034753247350751392)) (node (node (lf 3422773267) (lf 15704342535) (lf 3422773267) (lf 3422773267)) (lf 4228243499) (lf 50033081278531) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 109962437656616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558553) (lf 8855446076609906966672) (lf 576529479028670524)) (node (node (lf 87046201075363972919820304) (lf 13422592072) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356211759) (lf 68725718605901) (lf 3178785))) (node (node (node (lf 630801) (lf 14362001413) (lf 630801) (lf 630801)) (lf 8560081976655523119240) (lf 1630279) (lf 59930162520101)) (node (node (lf 30238247673875) (lf 12214255633) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 1053955576194228418) (lf 131957302050988)) (node (node (lf 4093878299) (lf 14630469684) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 52232641470487) (lf 70927023611969)) (node (node (lf 2885984291) (lf 123159932829786) (lf 2885984291) (lf 2885984291)) (lf 106115691405487) (lf 53332690034767) (lf 3309873))) (node (node (node (lf 253959) (lf 1015813) (lf 253959) (lf 253959)) (lf 129205167038635) (lf 118211393151171) (lf 15638257831)) (node (node (lf 118209782145171) (lf 15435874321) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 15906611405) (lf 17114652879)) (node (node (lf 14832607389) (lf 126456051843126) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 14564384921) (lf 3227907)) (node (node (lf 55528894341157) (lf 15704342628) (lf 55528894341157) (lf 55528894341157)) (lf 9371806279240076607646) (lf 123710025195735) (lf 3227975))))) (node (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 128658296356966) (lf 94569074278532) (lf 94569074278532)) (lf 4722659250934311747616) (lf 140202833862871)) (node (node (lf 1302673) (lf 1187847) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 8486466157489704943750) (lf 57731273498697)) (node (node (lf 7896026205551489900678) (lf 1966225) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33538930286629) (lf 5302214727) (lf 1144042963649282222)) (node (node (lf 2080595991) (lf 139650191573046) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 15101272217) (lf 3178761))) (node (node (node (lf 172037) (lf 3309933) (lf 172037) (lf 172037)) (lf 127004935774371) (lf 9445602264933327044768) (lf 53332690051105)) (node (node (lf 1319057) (lf 13422878792) (lf 1319057) (lf 1319057)) (lf 11879686309) (lf 128107668906181) (lf 131957033337000)) (node (node (lf 101715094446217) (lf 10201366552) (lf 101715094446217) (lf 101715094446217)) (lf 104465954168998) (lf 12396576851988690042896) (lf 811059)) (node (node (lf 8191210140627843104918) (lf 123158187999296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 121510733373595) (lf 3326223))) (node (node (node (lf 1122313) (lf 11275378728) (lf 1122313) (lf 1122313)) (lf 3837174991453258285064) (lf 1613893) (lf 6913040483)) (node (node (lf 10403111059) (lf 1106040) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 12175328519692063703115) (lf 59930565189709)) (node (node (lf 102814874558611) (lf 126455112319016) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 6107586579) (lf 70377267773502)) (node (node (lf 106113677893785) (lf 13422788680) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148527) (lf 12839492374438441746460) (lf 3227941))) (node (node (node (lf 1417361) (lf 15033475168) (lf 1417361) (lf 1417361)) (lf 25841543503907) (lf 56630687899719) (lf 468429893160960036)) (node (node (lf 30238650327059) (lf 12886089792) (lf 30238650327059) (lf 30238650327059)) (lf 106114751766697) (lf 6241787981) (lf 16175161519)) (node (node (lf 4093878293) (lf 1966132) (lf 4093878293) (lf 4093878293)) (lf 105565532782744) (lf 51682885550102) (lf 141304358904033)) (node (node (lf 11208532131) (lf 14630715482) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 53332690001951) (lf 3162431)))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 139653412798566) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744825) (lf 122610245099727)) (node (node (lf 1433735) (lf 10201653272) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 44535120437257) (lf 57731273269289)) (node (node (lf 13745439023113) (lf 1187964) (lf 13745439023113) (lf 13745439023113)) (lf 252230719546621972) (lf 14027448519) (lf 17248952553)) (node (node (lf 6375596055) (lf 119859250413626) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 1794139) (lf 3326217))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (lf 100617059360931) (lf 5033730115) (lf 576514084792041504)) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 7969930299079227113608) (lf 59930564976683)) (node (node (lf 7969822186296669536392) (lf 10201530392) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465886920854) (lf 132505178595529) (lf 70926889492573)) (node (node (lf 53330676293663) (lf 16107700288) (lf 53330676293663) (lf 53330676293663)) (lf 105565801365660) (lf 122060556427418) (lf 3277077))) (node (node (node (lf 79791760605864921497911300) (lf 12214902838) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289447) (lf 11953832472922519257092) (lf 7181492323)) (node (node (lf 29139004497941) (lf 17046757502) (lf 29139004497941) (lf 29139004497941)) (lf 1433767) (lf 129206375243971) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 11275305000) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 1777861) (lf 140754602934462)) (node (node (lf 7084274890716363292816) (lf 14362116182) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705567) (lf 14832853197) (lf 3162411))) (node (node (node (lf 1417373) (lf 15436128358) (lf 1417373) (lf 1417373)) (lf 10994520702001000833058) (lf 98530627489893313900199942) (lf 57731273482279)) (node (node (lf 84023517546408279781031942) (lf 14362484822) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8855234388183685070992) (lf 7315628109) (lf 17114734799)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (lf 279256166205636650) (lf 122060287959238) (lf 141304291786976)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 69825364451415) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 139653681234026) (lf 56628003266595) (lf 56628003266595)) (lf 141300197728417) (lf 140202699612319)) (node (node (lf 1695919) (lf 1105972) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 468418346611163144) (lf 66527500509225)) (node (node (lf 252215324504653832) (lf 10200973336) (lf 252215324504653832) (lf 252215324504653832)) (lf 34638441930791) (lf 14966972619) (lf 16174948529)) (node (node (lf 12819112095) (lf 128655343566906) (lf 12819112095) (lf 12819112095)) (lf 35738221977629) (lf 51133398278171) (lf 3260685))) (node (node (node (lf 73735) (lf 1106053) (lf 73735) (lf 73735)) (lf 8486285992611741450374) (lf 5570617411) (lf 123710025179297)) (node (node (lf 1812127763) (lf 1106020) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 8560262142083443753096) (lf 486447590205374506)) (node (node (lf 50031738724379) (lf 100066832859176) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813337) (lf 132506252353737) (lf 70377133670460)) (node (node (lf 53330676293657) (lf 117661166649416) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 53332555817037) (lf 3195163))) (node (node (node (lf 7379454313395251101828) (lf 12885991488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128105521225897) (lf 13758931139) (lf 7181459491)) (node (node (lf 10537345173) (lf 11275477032) (lf 10537345173) (lf 10537345173)) (lf 35737416605737) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 12885426228) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 120960776175764) (lf 70927023841345)) (node (node (lf 8265006124671490523280) (lf 14362280022) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96114251527134608856825886) (lf 1008927827197264028) (lf 3178801))) (node (node (node (lf 253969) (lf 1966213) (lf 253969) (lf 253969)) (lf 129204361732267) (lf 118211393167559) (lf 468430992672604198)) (node (node (lf 118208171548823) (lf 15033573472) (lf 118208171548823) (lf 118208171548823)) (lf 3557187619) (lf 14027432133) (lf 15772475567)) (node (node (lf 12684894365) (lf 119858981978166) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 122060220711062) (lf 3187075)) (node (node (lf 29140078370853) (lf 15033401440) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833775) (lf 69825364418639) (lf 3260741)))) (node (node (node (node (lf 1597603) (lf 3342685) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1015928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7121298999747529801888) (lf 9371954918371161129118)) (node (node (lf 270353) (lf 12483354682) (lf 270353) (lf 270353)) (lf 7315365933) (lf 128107132035271) (lf 132506789159081)) (node (node (lf 101715094462613) (lf 109961363914776) (lf 101715094462613) (lf 101715094462613)) (lf 279253966913945622) (lf 1827023) (lf 141303419314385)) (node (node (lf 14966579355) (lf 139650460008506) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 423388948615217178) (lf 3211535))) (node (node (node (lf 1122439) (lf 1187973) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 13356277955) (lf 9445746397716005191840)) (node (node (lf 5570256915) (lf 15704580202) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 58829979639883) (lf 15772246187)) (node (node (lf 10404368998033204142098) (lf 117659019165736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023607) (lf 6107619411) (lf 2089087)) (node (node (lf 106113677910173) (lf 126457259802696) (lf 106113677910173) (lf 106113677910173)) (lf 35738356211743) (lf 68725718605853) (lf 3211553))) (node (node (node (lf 368669) (lf 14362386518) (lf 368669) (lf 368669)) (lf 8560118005452542083208) (lf 47833655337027) (lf 55531981545509)) (node (node (lf 47830433718291) (lf 12215001142) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 5167996997) (lf 130307833036972)) (node (node (lf 6241361947) (lf 15033172020) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 47834326425623) (lf 70926889590881)) (node (node (lf 6644080675) (lf 14630551642) (lf 6644080675) (lf 6644080675)) (lf 106115691405471) (lf 69825498701915) (lf 3309875))) (node (node (node (lf 647175) (lf 1089660) (lf 647175) (lf 647175)) (lf 102816082649251) (lf 127008023044291) (lf 15503777959)) (node (node (lf 118209782210711) (lf 15436226662) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 8707854109071898132676) (lf 17114652847)) (node (node (lf 1302559) (lf 128655075131446) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 123709622509769) (lf 3260675)) (node (node (lf 88253503491431971867082756) (lf 1966180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1581121) (lf 123710025195727) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc19c831e96fb1b845214b7b876a1d12034c5c900d12d7e4838b1316f61ba45af88ff0ce611742a5856e96f7241c56c8b798d0a23ea5bbc20b15b92dd61b0841e96e707ec1874b598eb21d0a2ebc6c50dc2240a034cb130156152c053806500d2175c321890f0b6a236c3a88b72966f2d6459b88de96e72bf45724b7187761d125b7c6490cc92db618d8678949f0c7c527831c8f431e840424b6b88ce15925b4c68b15052d9e0db87650c552bd61ab8af511ad2d9600e815316512d7606d831e96272c4c4834b498a7e2cba589cb5d0b6a2c4c3b4890b121e239c57388da962716d45ae8b131692239c48787390732236a5a4c74d16912d8e1c7873a9693243c05480a716912d86371890296932bec2124b13921e2d745a488ef0bb216d405480a700ce01943a8890b0ec21d7c47388f7120e1724479853f0b3a04d458988df07ce10942b180db0762022403383830dc60cbc0f58288962714fc5af8b130e552d7e37486e311fe193c4814b5d9692022c04386210b92188a58bc647162d2d6e1da8385083d2d6619c88da96af0ed43a34b558d861cd25a4cb49121e242c4898b538ea62d462ec8742969f193c3394b4d85e60c2a5a5c45d0ce52d2603280690c0e18442eb4b4781f22b2a5a2c1fb14b52d0e0fd866696831b0c3314b3f842a19d259ec2f30e552cee0fd830a967303e41ae8130966f029c0528331069e234c59ac0f902612cce1cc8b3183f60c4a597c0e50ac52cb6300864095731d7455c4af581520294198834315e92cae1198680965313742d94b2781520294341869304c6235a592c5e50e852c8e2338676964311343314b1f8a821dda58ec6c50e752c6e3b08b198d8a1cda58bc2150ced2c56198832116270bcc46d4b118362033c08a477990621de23c9c79301092c3e0728564961b0a6c14a840a96171ae435984e309852c260d783bf08112c1e067830c960b0e1c2034b0386920bd41c3830a95ff1a6c48347918f22018a521c903121e290c47b890b11f6236c3af86490d8a1cdc1c28399071e239c4718aff16030dec13286b295ff0ed41f08a5912252bf61cc873895f70e1439c4af9871e1ce257bc3e108492bd6130822d11bd290e521857911dd2bce4898ae98ece241a521ca430c6a1d442a58903121e23ec48387671226295c3a184b90bde16ac4794ae591ce2b5e3b689069487242c56b854b0156029c32085d91206243c443883b013615e42c3858511f623bc46d88d311d6192436286630cca2ba422481f503fa2bcc489860111e614fc57285630f22037c3bbc77714852bce05480a70ea6294c3a3873711ce2bc61da8aef870a1092576c4670ac12b5e34180a915ad2bae1f3842695d302a40538ae711ce1cd439d8753070a0e3c489842507c2238a573c3990ec21ce256bcad7120d2b962de85bf00c52006134826d0b3a166c09b813b098212ec52043af905e20021d6c3af00de0eb2571c6470c92282c3708a1295c30d6c56fc22d04c12b761ad832695b71d3c1f58a5495b31ba447f4ad780ce01a405586df0e452b561a58ad38092046a568c19503421092567c3e70e9d2b362c58642959715f42b94ac98c0a18ea547c339151d2b1e30284770ae92b1643886c510d12b0e1e08744957317945384a87873229da538c3c10e8d217655c886c904721e4411834f10911fae04283d50f4620ac3f5482390460394426887901b6217442a884914e2214455883db06b60cbc422820b150e1a4c4344a8388ce19ca42ec029004e2124189839910f9208e06d887910ba2124561884d150621541a78a7110a22ac41ed835b065e21141058823150d2a0e1a78029004e0094189811b08022a0a561c879069e2a3a411c68d0d2e208a536c5050e85208e536886c8f4f208c3c2c0850f0a1e9a560c38f06e12afe21f8484957b054c1c14abb8bb21d1a55cca7b10d12ade323872a956b191c3394ab38c8e19da558c3db06512abe1f8837c955b17943a34aab84160cba554c2cd01312a9e3ac8aa58bd21d0a551c5fd0ae12a8623d85748f6b20bc3da4a9f804e009408d4a9d8c0e1d3a3dbc8310f6d2a6e3a98746953317bc3a34a9785da109a54ac3890e712a4e30784d70b652a46116832a951f00a40138a8d85e60c3a545c7590bbe1d1a544c5790c0e15c2543c029004a091a542c6130aed2a0e0db88650af215c42ec860711021d6c3a34a818b9216ba53fca6f109129ee3238a7a94fb1a7c43a4a7b805600a43334a798c2215da53bc5b90e7129d6232867294e70ed419747cb905a1f2a538c2f514df00a4013830e94db2164535c47b14c129a6236867294cf18243214a6588f61a023fec82d0ff9298e327872a8bdb14fc2f6846d0ac129862bd857294bf0bd41c7830a94bb0bcc19a830e94b7191c3324a558a3a295252cc7530e89295e32486c50d612956168809894a70e643ab873694a3192435c4a4f81d603a4526c219043628d651a800c9497054c2d74a4981ca0c7a523c215063929161f983828f3f07bc0f647938f3e1dee031877b0f25290e3ba800c948300340318775105e1e4251fc4d7147b18542d54a3b87961d1251cc3990e6d28de23d856e88e311c42698444946b02143bc88310f3d28ce3cf808494630d7c0984a2f88f628b6116868094570d244b84a29944e25c41a48952944f0ce419f8956944b28644ff86851411) (ReplayFast.packedGroup 6 0x25742ed895a8f6f1edc5194c378a7e158a61acc3506a60d2449a4c3592760d344ab4c3398660d041a68952986724d419c893691370e1c44d4c31986230cc4ee85ef139930ce2ef85e5139530c64fc89db0bb627aa617c2fb063930b64fa85b913cd30ae30c861b00311446288851b096930a61db83890809309e4cb89ad184b0edc1b84c23907e222c4128b1b106530864bf86c512f5307e1ab804904953076502869312a1306e16582cf03d9306602280410ae5305e28d8486982b193c33a4bab93e216e44f14b3b96761d1c4638baa981f303c609ca170d8a2812608c19f02a9303e50b88cf140930365c78c0b8d8a198a59dc98914e225ba58bc833104a233e32486629197284436289fe918f0f2c3a348c3940a25445078b17130d22fe04986209177068c08148b788b212ba459c0a500ad22be07e8328915720542dc8862914f00bc019855691471cac33b855f8abe0c8244fc1fb14bd226e17a834516750d460db83510815225e0fc8a5a91271d54592402190ee0082447c85f113d222e42b889a9113213c44b487f90fe224a431c867111d20fe43d888a906f220c444483390e620ca418c85b106120be425882e905b210c416482b90de20aa412c86b1049208642388209033214c40c481590c6205204cc83f0131204e41f8812902320f4408403f805a00fa01ac83500691fbe01187ee83d300c40f44057805a015a029c02d00a501560168054809b0274026404b813a012a027c09d009d013601b804c809700dc025404f806e013a04cc8370131006600c8098802f005c04c4015802a0262010c8c30041227e45580209137228c010489791360082449c8cb0041223e45980209117231c0104889919e0082419c8bf004120c64538020905f225c010482d911e0082415c8bb0041209645b80209043224c0104819913e008240ac8af0041204e445802090232224010408f811e0082046c08d0041011602280208087010c010403f807e008201ac03500411fbe419802081230244010404180820082031c7ef00c500363f7800c8f1f1fbc3c74085904202123c0c8210f01201641088048f2f20ac3cb478390561e0a3bfc82b0efd1fde41587f68f1b20ac3c6479b905a1e6a3bec82d0ef91f1e41687c68f5b20b43d6478b905a1e2a407c8311049200e41888188fcf20c440147d190621f423e2c8310f891eae41887aa8f4b20bc3d247df905e1f9a3e7c82f0f9d152640985488f4b203c2a447a3902a15223cdc8110a910c0e3ef8302810b1e9404247978f460212031c79b00c51e563ca80628f071e5c031400d8f0600323c0c78100191dfe3bf800c8efb1df40064a4d8076293256dc04515b51dd60148774973b191c5ce4b11868e2c425dec75b158519ee327867a974301145d04b9b86ba2e6a5a2c689168903b601c80ec85b7028416d42d981420b620dcc09f037106f604f81bc8377027c0dd40d1804e0342069c02701a507fe01481fe840300a410040ef807203ba10fc03b043d087601d821c844300ec110446f807a11ba227c02b089d11460158450809b0094026404b804a012a294c0a30a51149e0518526809f009402744538056114a0f4c2a103d12afe0228abe890f01142434483808a120a242c0450909015e01f80568a7302ac29c453d815614f229dc0ab0a75036601780d885df02a417741cf814e073a0eac0a703a9014e01f805283af029c0eb4055807e01520e8c0a703a129560228a548203010408041038082040a083c041020d041602081048473010c11c410980820422178c0a905e10826018820883a7029c0e9423b808608ea11bc043046d116e019845a840f00c41034205806208125c6c0a717791f0e2798b8c8eeb191c3288653001a08043ba882f0f8530260db8347080d301e0288130980b135c2d54c0388ce2f6a600c5130e452ffe02884b497fb0cdc5244bfb80a204ca5fcc16d08452fde0cf837c97eb033408a4bf38dae1b6403a4bf182d21ce23cec79d01092fbe300874e97db119c36e4beb88ce2d3a5f4c29d06152f9e2e18be587421ce25f1c3d317c317ac3a34bdf819e0e841864bdd82d20c323ccc06310421e625edc5ef0a7e15825ecc45d0add2f5e21b867297ab17f42b747798ef200325e9c45d0e8617642bb4bd18c8e19cc395843708dd2f3e031844f0f2a1fd641687f4979b0ae415b831c97970a0c1bd4bc9870a0dea3f9c8310fe507a60f48206978f07ac1bd4bc58432194c33a4bc38bbe2d625e0c28506f52efe2ec856e977b064c0b681d08dbb1b743394bbb8a4212ba5dcc3850e6d2ede2dc87348dbb1c942b246db8db601cc36e4bb5810a1e743eb4bb38cca19ac325844e976308b41934baf845a2b725d6c2fb07960dc25d5c3bb12e12ea6119832e974f119c2b34ba581ca159a5c0c5c317021ce25d1c3d30bf21d1a5d0c3ef14a92e7e2f1862d0a0615825cec6850ced2e6e1f280f506512e664cb838913592e5e3b18afc86770cec17d83b706392aa60218aa8972b0bd4179896e9727186c3a74b91918e02625c7c6470c92281a3cec82f0f392e3622084dc97170bd41854b8987e20cba5c3c6c50e692e16105867696bf2d7c4854b838c8e1a245a14b5f96be23ba5bcc57b146d2d7e4878b1316be23fc5bc854b11f615bc3238b4a96bf2d7c4898753120e16d439a85d711f52e060b1862a96ff)) (q (ReplayFast.packedGroup 6 0x118c3d080850f961f7416d8c5494db125c24a8a6d1a19349e2f789ce80af07341ae842705520ec40be817b0c8a04cc29b80569a4314d43224d11839a0d740994c91935225ec688892687170e2c50f40c3818603621c5cd1f01de1d0c1a68d290bb20d341dd83cb076a0bd41c2838d0716232443e8a0303f61a4c1878c91019626cc693876d019a34ac69085f3198e312464a866509da199a695c63b0aae148429b84470932271a694cc871405349e4c289b312621db46884d2593b2344c4984d2384420b6c1224d218b9227a268fcd1b129534760ee828f04e1077e0ef820099572be41c7873709de0d346678c490be632aa68dcd1b143531f60e68c7c9a370e3c50c834d190e27fa68cc7b5030d31f61ae8c7c8f4f073431f45fb8f4e17ea68bc037007622d40fd82469a2b32440fd88f89a2307341ae84229627344405380ab16261912689c1cd0b022ce2688c0a70156190a687c03d00721592026c787009934362728c489a17092c684c247056e0b6a683c063101934161a68345136128de2bf8a369a0731e44ab4d0188ce33fe33987250ac133f62e18cfb87261ce267cc7f50f2933de5c085250f2133d614e873687230e4439b4cf38d9a1cda678c653041e19d2677c44109e6116a658c34d19611e2e3c5879499db06dc0684ceb88be339a674c2b90491339e2a0856099cb009c014831099c731ac4764ce1871e2be45f387370b821b443c84cd799ae16aa66fc7ad01a133760fd8a0099b711745a34cd9942619245004cd7833e16c266ac16f018a0362669c57b0ae13346068830e999f0bd41c68bdc999b0e1c1b84b0785ea0e345834ccb8146027c3174cc987221cdc149836e998f0f3c1e68a329983148c2318496987718ac31481b909d230ea626c6d1112d2f4617d8c4c81df03bc5e8896d12be33043a1896c998b1d1c1e683cf0e721cd43148c4b0722330e2748792998317ac2f48cc30b82170c3a288d9112a21241e68cc11465330e39c873507220e4c3a285e90bd6236444a8849079a28cc3bd86cf12c133063bd83910e6e1b444b04cbf81b615c2656c8db002a006400b882e98c7312c3ce88230f7a13a463140ef81de2f4465f8cad069a2f440778c2d15f132b60778bd1195a32fe4a18cbb128132b65e88cbf1959164e1b885930e8d32fe0778bd119760e3c64389de997b13144038063110a003265dc5b915f103be077895119760d345104187830e02dc09f4cbb81de2f446588950997306340c18118996f148c2318492996b06442f18a329967191c344866699630e3c6438a0481df2f440778943195a0d344fa4caf8b8a1e0c40e4cad871e321c4f64cab89de171440f8c5900c503be07787449953005c4104ca58162034264dc017107d310e43c8a8f10992a7e62180d081df2f4454f80ef129914962e0852481df163c077834f07960eec1e683cf071e2be439b85c117ce24dc48a8ca51122211446a8c9b0ef61b444a24ca58bb21794635893e81df224446a83bb079a0f3c1c78ca515f22f9c39b85c101de1d0a652c891108a23541c78af917ce1cdc5c585c1053a208a62ec0af0a86158a411c77b104628ca61ec00701a12a7e5e88c5d069a0d2c54f4bf58a4618b254fc3cb130624bc54f8909118a21e41dd83cd079e0e3c5c08c9b15f21cdc2e08ca50ef52a7e2ec85e518d6275a411c5e9189629b42e08c3d0c591ece01380251046045a077c3cd07960f3c17a85e90bca189c3cb8a33153e1eec3d9877b05260dcc09f80ef17e9328e07c812e98bb31741c78c8711f1317617a8a6f18ba2be46518039006e0464653c6270e8532963688a0099472be42e08be7079a0f3c62c877b19432a945194c5d871e328462e8c87124d328617a85e5194629bc6504ca3807a00e42b34ca195f217045f385e507760f341e78ca298bb0e3c62e8c87139d31761dd83cb076a329465088a118ba2262652c85518ba2132650c3cb071e32841e783cd07762f9c57c85c1193a328e64d8c590ef53286643897a993f001c005854899371efc64d8a32993b17646354c9b94da06e43164c998bee1d0a625c5e918952f465e8896a992f19244b24c958c9a192c3bc4bd197a227da077c0b701dd324e1c38c0899230274050824a886710cc3954c8f8b5e04d41b84c4b94da18a25e8c2f5129e288c50f834d16e2280c0fd8c870716312c2ec85eb0bd217945e84c8d83321092645c019002a010a644c6b309c61ae25e8c69313b22434464874514760f344c2879d0f0a1f5c3ff8c6b05b624c460f89c717a22de4506449980921262643c1fb171532160fd866a9907145c3e14c818ca2194c51a4c7f869a316617a8c5898fb03e40964c7b8a8e1df263cc3bb0e8d31de36a8063105131d613681e498e7177c3a14c7191fa22e43c94c6f8d2e26f2636c1b7023131ae2be8c6981f215c2633c65518cb15143954c63837218ba630c213041e28d2292c5250c51317e5bc8a6b0a3e068c30f4c5d86ba316e07c832898b30e2c62bc1f706153156125824903b60882629c5470a8a04e451a4c51898a0ebc3c8480190020dba627c467138531361e5831e890714742414c4b8e86288a624c3cf079a1e4a3bfc0d10efe1eba623c0db0651311609d8a4098871eb43ca4c418146027c31648f391e6006400a8017102930fe17a872a8f6f1edc09e4c3d837230ee3c187c09873) (ReplayFast.packedGroup 6 0x44007850510fd330e2ed8b2e8a0b004c008800f107e213c06088570eca06dc31282f3066620f441a806d00d6008c1cc8bdf07660c2c6048b0d076a0edc1de83bf10320dec1be85050b8222ac3bd8151146635f46114505836e1d9441e883500462d9c39e862f0a0a330a5fac5e317e930ee37180208183030443d4b179abe0082060c0c11095043e3628b16818336444278c3b1106004c008800f021e2084060886a97932f2439b4d9d870a05062da87388183004c008800f10fe07ec349833905e60da41ff883d00461d4c699830f06160e84653877b0f221e543ec87b50fea35b40a080cd027a030439286670862113c60f8bcd05b535b61e9831f031e1d1a653c6cf190a10ee275873482830ce40fd82f306160e8418783690f6a050421d87a5816204f221dc753067234cc01182f306160e8441e87350d9e1e543d6830f07fe20d421d886701a202bc6728c628877210c41e8033005e004c0088023001e03442c380b5087620542e485568283210c19c81fb05e61a4c18583a1070a0c3c3a98d3307fe20f441a802f005a004c0088023001e1ccc6b38c850c92193432584eb10661ddc3bd80af063e33941da882314660dec1be88670a020a0c0e685870132066c095410f909e0ce46c883691876220c1ff883d106a00cc01780231b321d4c6b685b51b3a216c6d288670b82170c2dc855710d61a446998be30f221ed40a0810f1086208c2be83d1155a217a087c83d10ce170c01185c110d634cc03187950f221dec2da8033005e155c2dc885b021616342ac80c1021e001c00587a2821f0bcc41e883500461e9405a877d086210dc24884950a46043c6d547a58e4a16e4179830d0e66198c22487a501ba329c08a40c185e620d4011872b1a62192c3bb80dd019a03026d2cd6d109e36946d4886a9afb14046be4dad82a216ba6d5cce5146536a66ce885b0d220ce4179802d0026004400780310af2161c42f882d01ca0c8443b820b05da097434d882b1b4f191c5414da58b6a229a6d1c3d301c20c7a6d0c44d09ce12426cec0130022003c6ce80209b3f0d846944d9d8b6a0ce41798033005e00b40098011001e00c4176869f1abe09741b0820b105a0c84072888f0af6155a6cdc033005a14dc2bf84b69adb366461d8883109e357443587530026004400787390e6a34cc1d086cf0d8a35b44194d9980260044007887e9b2f177c3a3859d076a04d41be4d93874a1e0c3f24d9180260044007887f10a630ec4278d911096189444180130022003c6c9883f0ea60e3c1e582fb107a008c39b8af91992164c6678d9589de32ba694c02f005a34a26c9c33910f5364661d888310a6213c1e588670eaa1d126c7c38f1631363621784c29b072bec1be4d7d85060262206c40d0c7d0e8e3c187e5074530ee0098011001e35f41f58c3b111e186c6c14d8b82a235fc2d94d898c2e16aa6c3c6171b0535fe35f83829877213c6be8d7f18753616306874e9877004c008800f107e0fac0bf83ff1b0a36043a785d90c1a185c43f800f00260044433883d00461d7c4558b810e721cd414f8c3a9b03004c008800f1b0136160098011001e0fac6c185d9165d35fe6be8d7f07d6004c008800f1b071d3c6c0c769004135fe0098011001e185c30d8d7e9afb35f4009800f00221bc40104d7f902a14fc42f4d7d81320044009800f0dde00826bdc0130022003c2da85ab11552f861e78be09af3004c008800f0c92191c41986f310dd35de37f80989aeb0e3c39b4d7384520f8c1964d7183fa0e541854d6f87a21d126b6c83d00260044011800f0dc21d143a1882b07a234bc3428ab496df1a4c5b74d6b8a4e06cc3174b6f83f62dba6b4c1cd084d357e01680311abd359e34981fb0cc935963a786f10dde183404c4d6381b606a40944d618352101a6afc2ed04c535760098011001e00826adc64b0c9a1dda5c1c82b17062082651c02f005a328a6acc2ed0041355e099812f032a074a6aac5170b61354e017802d038203d40944d518332074a6a7c1fd16dd353610a8651064203a43be46df80e201bc36f4d4b8d1e19da6a4c46b08da28d26a3c537096910fe21f84869a8b178c5d24d4386fa0a8c1c14d41832618f215dc2bb03c209ba69fc39d0362102a69ec6651a771c9c1854d3987e20dea69bc4df089d314647b8017002a218a21dc72b0b3a168421d86ab0be6138c6284d358b5e16cc0be84f500e934ce1cf86d10e6d34c632682f70e5534be01e877b1a1934b6395831f063a194406e80e1149934ae3b58a9c8203066c0804d0d8a1606445194ce5863e0afc190445f8a82117c2b24c91819a0be4186438b80a212ca02bc38b071e03bc686805694db005c00c804080af347c0778369071632441d6876d071e0f2c1da8b1314da321c02b898294db347c0778369071632441d6876d16260e3c1e583b512f6015e536805719c929b61c58a6d01dd34a60e681329a1b29b42c38ce5925e249c643c34d190d32ae29f872a99230e2c1c783bb1922341464389a899230e2c1c783bb07960ed468f80ef0eda3244536c38f05ea18941a5889f19ca316450088b511f229b2648cc91190e0cc41a68423039a24ba564c531159129b66558742871703bc1c58a1f18fe0d342c38a6d126131562f9874294db2c1c43e890d11920eec1e683cb079e16142bc89c713b21a5c0248a6d08ce))) (q (q (ReplayFast.packedGroup 6 0x215c09083b510fe0e6460441218182003c0098011005a219c017888f01fe20b443f80318022003c009882f10ae01b403583b3006222ac57340318732219c43580130022003c58c8c09106600c440c837b0506026426b860f1af62bf2018c06b001e0da41dd8a9502aa220c2da86110b5d00be06d8011001e004c417806d00d6156408188bb0342066c5fa881510fe0ecc2d7837d0b6a2be4429402d90d600440078013105e215c060802f005a2e144378bcd0b0e15f4433885f024204a406d80f517ea205443f8399163220cc0188327046a213c04c403190d600cc060802d002600440078031076a0c9420282d304b2208444d8819155a0fc44414bf58a7e176c2b14121818201ac09081d3032e0ca25e6c011001e004c4178bcd10ad2e16008800f002620bc42b8b85179b229c5ddc5b51af92e1643586470d0a16242be885b1506217a019c0130022003c41f882f00660d2442b403380260044007883f066220bc1a78843069a211c435802d0062315c41586850c8e2e145fa8259041619dc01985890afa216c233885e806721ac0098011001e20fc62b882b0d0a0cc4417834d108e191c0168031069e210c5c28bf504b2082c33b845d179a219c0608033005e04cc65188a70352217c2da84670c5e2eec4184bf5805e00b4176841d17ea04ca62bc33100260044007883f105e0d3442380c116ba2ec25c2c0130022003c41f8331105e0d3c421834d108e21ac01680310d0a191c62b85890afa2fd442d885f05da119c5c2825898af003c0098011107e0cc4417834d108e0d3c4218bcd10ce0304017802d0266328c45381a910be16d431585d90bca2b3c4414bf580260044007883f10d6191c342866d005a00c42c4857d10b61a8442f8467170a097a5e6c5871b3d2ed60088d7708c52d7606083b507ce1d144414b0581f216042b94ab98b1634a2427c4d70e7216d40c2c51f0b55060e0c181850e8d0bc616182f08fef1c3c3a7478d86ba1e2607c8ab08a0b03e42c08aa288c70b3c11b445181b62ac2200c237065d0ade2da87348487071431e423f857e08fa0f1c1e303b60c2a11fc2b7080903064258b5d10be3644433823f1106030442b8ab9109d08fe0078013002208fc40c8d9110ce141442180c110ae01b4035802f005a20fc3b2824308020ed42288b05025511460608b5d10be01b403583b31b5510064278d910a0a210c17980c110ae0ccc035802f005a0c7c06d878d02550eae1ca8c56852b0e5418582950809090e42780c110ae2d7442f8d9110ce004c008800f107e0ccc6da850510860bcc41e88350b12216c12183bd07561004003854301d20c842b185650bc6119c6dc87a088031d9441e8835176a1e2465a8a330096148c2318bf5198232dc314856108021a4427585410f5e1fdc2284bb5907a20d43d5840117ea2ed45e64401836a1004068830c979b1eac0098011001e2f340688d5f06192f3602f839705b2102a1d5c0c110ae213c00780130022090c1de8b5d10be3644433883f0eca36d42828843107a20d4017802d047a0d8c1d58cb51466118c5fa8d630acd0eae060823d06c6003c0098011047e206412183b51b221414421806d00d600bc01683ab01b604a4582c1d303260ecc1be43ab84860ed44278b5d10be3644060885706660bcc41a80230642117c10a820d10de1de42a185630bb21d3c37487728487213c6c8886700260044007883f0182215c3b283330a0a210c179806b005e00b418f80db0756090c11e836302521e360d481d3032e064c58243ab8eca0e5c0da84068487030442b80130022003c6af8b5d10be213c17980c110ae0ccc6c888670eca0c7c074831d1b6a141441e8835061a090c202423f909e2d7442f8d9110ce141442182f30182215c199883d106a004c008800f076e0e1c1d58589107e216c3b28407036a06bc5c5830d185e0c7c20280af047e090e1218bcd01a21ea43d7879d0f1a012c66043ab801e004c008883f018201b403583690756215c1c3884f076e2d7442f8d9110ce14144218333005e00b43b28d6096bb141442180c11b222d7407b8d50960b030442b884f0666004c008800f080e2c141c28da89aa301ac017802d0afa04ac6a8857096bb364443385051086030442b8033005e004c008800f16ba220c3ae857d0aae370643f8dbf8b6a2bf26dec283070536c6285867296bb03046c8806b03a61414421806d076636c42be80c110ae1414421884f05e60ccc017802d16ba04aa6bbc6fd1aed36c60608857109e01b40098011001e0ed41db88191b620dea6ddc5810ae136e63e5821e948b0a0c5224db78b6a18fa6b0cdab1ac204aa6dac2f306660efc075831e84870b4c105802d00621a0c121825d108d36ce2fb84630ac12c1619983b7160936c616580990df20a226d7c7d705b136ae427855905e6030442b83330026004400780db0212066c18f81a1076e36a61be88189b43192c3be4d918a0a210c060885700260044007858710fe229c2da8ae7107d1416427850510ce36442da800f00260044060885706660bcc41f887f1b4a217c072839919220c2c5ef831f19ca0c841df81db0b6a369442f883d106a00cc01780230aae1614435885b03fa1a4422f87790efa28cc3ca84631b413696019802f0af2155a6c8c0c110ae003c0098011107e35f6573887e9abf0e6443f45058026) (ReplayFast.packedGroup 6 0x4c008800f0b7221fa017c8a710ce004c008800f018200b458b883f105e0d7c416806b10ae21fc1cc8c09076a216c018885f005e004c0078011018221ac41f8bbb8d0a191c5dac32f16bb082c33a403190ae00440078013105e219c43f839918120ed406080310af603fc309857090b701ac42b8011001e004c060802d162e20bc453886706be20b441f887f073230241da866d10b600c404a80ff0c262aae242857690b7216c03588570022003c00980c1005a2c5c41788a710ce0d7c416886b107e21fc1cc8c09076a217c017846715562e72453c86b00260044007883f0d0a20bc03588570c8e2d746d288a710be1614541885a96bb004c008800f17752c5e007801300222c5c433882100d6215c019886b107a008c43f8b5d021620bc0fd8b4507321b3c368831306162f9c17c8a9e96bb0d9c0164b1780d6215c01680130022003c41783670b0e21fc6df88a695730e7445dc5bf0e7119f62fa874680d736640078013002200b4060882f06b62084435883f0c8e359c362887710661b9c060800f00260044016882f06b620844358033113e20641ed806b111e19b411b867d108f03fc197467d8182003c0098011005a20bc1ad882110d620fc3238d670d8a20cc65b88768ad717ac3a1406b80260044007802d018220bc1ad835d105a156403588830cfa15ac40a467d81820f9c0098011001e361c06083e7001e040c5da832e8ad703041f3886b0c8e14fc698872b05f219f42b180e30ad519f606083e70bb2176c3a7876b10cd15ae33680c1107a20d400880230ac6158406d8d49065e0ad411b406b90d6004c008800f005a030441f83ff105e0d74416835b104207ec32380331ace32642b58cb309da20f4011806b049e038c0c18ba70ace0454235844f019e33e22b5c02d01820d6c1ff85f70bf201ae43580130022003c41f864710421a140608315107a20d403586750e8a084c3f5424f90d6004c008800f1abd07461d080cf062501ae39f80130022003c410882f00ae1d12016c02d0182093c44183e706520c9c0358d810e9e068c5da406b8026003c008802d03a201aa127c06b005a004c008800f049e074604c81d0849f004c008800f0042004c008800f10423664035802d006621ac060824f0d3220bc44f881907b6118c193424f9b3201ac01683ff006603040098011001e19f441f824f10320f6c193882f041615ac55c88668cfb3664035802d07fe00cc43580c100260044007824f10320f6c5588327041620fc349882f03f615ac122886705a6366c3b68103038a109a2b5c86b0d2620f401181fb194e34cc5f382450f321f7416d82b914b1093e6cc886b0066227c42541d1802600440078b1681331a7c010406d82aa16ba035cc4700260044007802d018201ac03680990af2219c0e883b507b60f941f3815511061d1c2ec85df102a152c2d741d1813215e4009800f0022211c060806b06520c9c07f856b03a2093c43f80130022003c42983850e7219f445548538846107c390876e849f03041278326813300440078013105e030445385b510fe2be440c83db15620c9c07f800f0022004c43f88a70b6a01ac39c838506fa0dec0ab85a5058e15bc28e8098908f328c060406d805a030403680db16ba0ca2036c02d00da22ec43380c11aa6004c008800f10be20bc623885b108e220c1f3832717ea214c40a48bb8b0e34a2429c85b10a603042ec8615174e026411a886e90a703041f3824e908f117c085803310d620f441a80130022008c00781b1102a21fc6998847114e161c43385e517ce158c67b85250f061ca42a187770f5e07d466848478b922c94433467d801e0044009887f10d60e1458c8739106616d42d584d7059e0262036c0130022003c42f8c47005a03044168c57179a036c08188bb064a066c0ca806d10fe093c44181b1102a16bc2da8d82849f1d3c3b4867d0d4101b6008800f002620bc016803310d601b4035885310fe0ec444f841f049e211a0d8c53f03612f360098011001e20bc019886b005a030441e802315620ca442983b507ce2c1c4418a99155a21fc699838f0e722f346ba4c578182003c193832b07ca040a623c87b005a004c008800f188e2c5c4234c479096216c6ae803310d61a4401681fb18ae330462386649abf34cc43f4cc190d607ec0098011001e33044398d518d8a21fa660c00f00260044435885b0d220304370882b19820c9c1058b9d0916091a660c0c107c60f9465bc6e50131311e43580130022003c3238c46994715f46514c5790d607ec0098011001e199c6598c478c9221bc5c2c6e11065213e224864b0ccd06c62f7856282431e1c025402d8022003c009882f10ae04840168dc11b4900b609086250026003c008883f005a20b4435882f10ae00cc41e802310be21fc1cc8b191066213c1da840703622e144418afd14a62a646998bcd8d9e32ba5c2c0c107f20fdc37c8098909f004c008800f10d620bc42f8399163220cc41680c1109e220c19483271176082c3a787671af21bcc51286751055213e3128011001e004c417886b018220f40118afd14a634cc2da86cf114e161442d884f195e311c588484f907a20d4011853f153216fc6d983c3078a1e4a090c013001e004441f802d105a20bc42b8867036e048443f803301820e6420383b5065104864338013001e0044016882d105e)) (q (ReplayFast.packedGroup 6 0x1e643bd880d0f9a18d446f835b07b6029c5d8838511fe2f3456b8a33035a17ac31687470a4e32e4247848d0cce19dc0fa821c95af296415f8d7c8c6b0d3c443809b0c6921ce03488f70eb22f9c1a78887013620ec39b8735070a1704053877b11be18d61798da31b4a28ca053c0a9014e0d6c1ed841e8267036c548412b80d223dc4858759025615f447780691a1104ae085808b0112021c656890b00d223dc3ac806511ce221c05380a5013620ec56b88ef16be2ce459b88df05e604cc1b088d703f6210c18780cb02ce155c095844701b6243c3358ce5063e34cc39983d318c504ce05480a7014a04c409980db0c6a2d6c18f40679216019447380670d061a4c46b836110e62c9a5fec2f317f9366e00e80d89b070a6414f840a96fb13bc274862e95cb0a5c16c4a2f8eba240e2f5873c9027204c477890b0d0a2b5c47f8b7d120d204e409890a90e72b9410348138d061a4c342869111ae23fc51788ea80cb01a447b875d164a01a447b875d0e8601a447b88730776238c1da8b5f07fe0224043808b0bb2177c47985af0b5612e4032837b04ca294448184d9102501960338065076535f632386749af708cc69fc20903d934a62dc8b8695e7191c3448b3e95cb02a4052826303ce098256cc26304c2079c1034813810e0194409801b050a0552409c08900ce204c0a9828691b7110c242487380d223dc3ae8744873715f42b8406992160e6c475858500d2029c055863d11b6022c04389131afa188c47d85d915b221cc483876d11ce2b9422e856d08f623fc5ce820b14e21d1c53988de95cb2b64483839b11d6161405580a50e1e12d21cdc90f15ca0e6c47188db1b32244a574c165080d236e5748ad88c6b032c18688da87372b64579890b10e601a405580a7073623bc2bc8d2887372b64572890f10e601a4312888701360224043808b15ae161c31a88d306aa1d0c52c883d0bee17bc1da83c31b361e7447988030fae16ac5258d8307361ce427785c500be34fc0b4816515a60b621cdc09b10760e141ce839b06f61dec3658d7b1205360e0348ad90c6a292c2d5890f14b20ed44398737070a360c6bd837a962705a46574ae595ca2b6605580a700d2190456c860112261764439874295b3241c589857911de021c044808b11e614fc05580a700d21904311858511d6176456c487380d2243c05580a70112021c0458751162615e42c2890b11de23ac3a98913120e21cc32088f30bb214fc56ccaed15b136d63a3818d0ac536ae1da8a589b5307ac1c14da587a229626cfc0e30bf2158a6cdc88701360f0c1e28a329b330eec6514d7b89b235ea6c8c3890e6d361e26c85aa9b07240c3a28b71076a238c1bd82650d6a360625c85aa9afb02ac053863d0bfa2b5c4774d7b850a204a6bcc1ad0c55101614c84049aef054c1c04d658d8a19926b1c83b01361e544438d63041e1df25f8c3a117e20c4a6b1c887013620ec3ca87910efa1f3c17b8d6184e60792683cd070a4d357e40585269abb054c2d84b618d8a2d826aac0a9014e2bda684cb2511ed2dce1a68b7295af2b5c47b85e51a121d0a56bcad71625354e293862c9aa3199c393830e95af342456b88da9a6b12d421f84b695af2b5c48788e70156029c57e85b51a532d4431e4d098ea21d6458988f68abf1ca42af4cf9850a1b025acc5e516b1339e27e817d00e931ee2a28c7a8f6f168c2cd818902be1eda590c5370b0a18ea292c6cf1641148e29286290c56148c0b1879299a30fac3a74cc191be005c00a8019111132de313840699471d5c3a24c8b98ae26cc3ad8a2298af1d4c3b089b4988f14dc3b68644983300ac014866a97e7018c41486d2979b197469d4b859aaa16ba416c8d3002e006400a882c965b0bcc55b4b1785e60ccc18e4a6d885a339a007c00f1a69229e0078a6c9107003c645408f801e023a046c00f0119010600780408123003c0484043801e010a43dc00f18310116007804490ef003c5f94075801e01d2439c0ab014e2cb2437c72b0e6a2f9c21885c1179d13ee27d845a90d717bc3a148678b1204aa42bc17102a9212e14582b290870ce45a6483d8bf21cf61e28748898f0e6439e40c1898e10f2019c2130ce900be1ad83db176100b6007804300820bcc17a888917122062011c1f505ee0c3a009c3e700230d6c196400f8046004c008800f10fe00b442b876110f500b60078011002621fc011802d11061d4c43d402d802600440078021005a219c06083e700461d446b2402d801e0044009887f00461d7c43d402390d603040098011001e00b4011884306be20fc4178821005e21cc3248d511acd00be017803310dd008e011884a849f1b441cd87368047093c0078013002220f4011485f8336040a41ec83d10fd216e3858640907b00bc437885b147100ce3708876804700cc0098011001e00b4060888b10d60d6c41081fb10be0c3c06780cd004520d63bd87950fb21fd422780491a12307a011c0130022003c445887f00260044007802d018220fc435835b10421a4c0fd802f10de20f441a802310b61994326864b194e290242dc00f0026004442d886a90bf004c008800f005a0304445883f10d60d6c410869303f600bc43787270cca366442dc6c5170a21da40ac39503fa0c4a035c467006314fc2ed8560805f003c0098011005e20540358857114e219c41f882f1afa) (q (ReplayFast.packedGroup 6 0x223a710c0151c3f005c0104e1d8ec2283270dc6ef121d229e37886ef114d38664de89c713822c6c4d0424786ae01241234e178dfa1bfc5ad4e15916604c26e5c6031b950bbe1b081cd02590b0616082ee9c270d745584e118eb223ba707c6f10dde2d6a390c7210e320aca706c5af0b56052c26880749c170e642038afd035236da704c1c307f203d40d34e078baa21da241c4830d0138161c782f50b262be2701c9db0e8a28ec1da897515ba24fc02b895a9c0316fc3c94dff80a612ba140c281002d37f638f863e9bf70ea41d380749bf30f6c1934405853e10126fbc6e50dce00526facdf5128a1a344fd4df58d0a1a4c4a34ce794061a4c4a7406580ca339a007c065001d229e03288a6802f019400b401580ca005200cc06500312e860328ba090ef019443b4adb80ca2b6a029c06500a50156032805494ab019452a407580ca01d26f9c29f074537c6032837b06fa09f40a580749bdf0c2c187866702ce13b43ca4ded8d0a07f452d829f061537ae32386850cc52cd61af8b349bd301942e885cf00e935963248d649bcf0ab41034de59512181c2bc80fd01fe15bc28e8b5b1baa0b2c1c1817102ad378e1af8c5a9bc31d9c54e4c9b80ca006464d4b9180ca185430b8b9098570194615861b0c320052615c0650c36186400b8c2b107d377e487832e9a97352c39383209bbb01943038a9d07ea29542b74ddb8f561efa42dc70910b532a6032801919512aa6032832b15521a020b9c17316c1376650c875f13e5375e3b089ae9bab0fcc165837a97ef06945fb4dd380ca174c2ea80749ba3173c2d842878d820b2c1434dcf80ca005c00a80191031293e19f8a4e9917322c50f4dcd93121d6c4cd4d4b842a352a26ac01f09aa0a226e5c06509a201d42e681450b5d299634e8a649b9303f41974b6183362d8238ec63f0e3a18f26e3c4810af215ba6e2cd0912da0ed44b48a5912d5244e34f89129b870d0c4a94dc1834a06742d74d099a12259a68cc1cd0c8534264b583b51a1225a446c884905a21b8c37486ef12ca258c65683eb07ea0fe44ab895512a60e2417d8a2714c62a546c88cc906e20c7c277815f0f22165c68c4dbf92b21a444b04da192c61a144b047a58b42166c0c587a49a1325a46d0896d12d61d843af895712ce257c68483eb07d21bbc6564db98d3e1c8a684cda112da1d44684874e9b4325a46b9c75312d5358e467896481f703ec0464d55834203226a7c7550e8535260d181a5065135161148adc817b02f409e4d3781f6053c06445698bf21d1c0c685689a1b2e1c4b24d098a3e18343788cac981719246054ce188ce1a1c55a4c7192aa0bec4a94c6389ea1372630c99303f624e2626c5b30b5605cc0aa4c1f895a110c2434c0d92ce2be44cc4b61818e05525afc06515521d3a5adc065002a229a5a6c50d09e214f20eac229064d05d60e981d502ea01440974b3782f60eca593c2d10e012c5630c8aff88ee15ba57ac065002e006400a887e95c31bbc50d4aa983422952521c05104c5244e0288260921f0b3c2eb490b81fe15c22ebc0650bad208e3aa8822920f1aa460648ff8d92353a47dc06502de01d202bc23d00ad23de01e8d4891df1cfc07748eb80763182473c86d18e10eae1a283aa912f1a2444b48e38d2e307a46fc6891899236e01e8d0c91af1d5c57e48d386b635ca443c42f1a6d220e28a88da8203031c080450f8966143c25b487380ca005c00a80191055217e0328017002a0064445483b818e217a41ac94d045a282a409c0651551175e00b888280cb019447d448f879630ba0f4c333169904ae3e185aa81570fc4193408b8eaa1cd2044c225064d021e2d4837c80d311b46a24065921e241c03289130112021c045890b195a2d8403440a9836e0e64053c40708160ae416c4069920e01a447b875f1aea1cdc51c88e3070a239c3b48d54814b0bcc190409b8c9a076c332406787ce2b72032c0a9014a0224043808b121632b403286830d261a14348881300ce235c47f88eb11be234c57a82f301360c2c1c280a7063e0c841da83cb0416238c12e81e906f5029e06d80e514d623ba04dc06500ce234c40988df1216241c34888eb0d0a23fc34988d70d0602ac05480a503de2c9c12e820b162a0394477847b0dc2290c25a4065811602240438cad1216019404d883b0256234c1a780a711ae07ec24787250e52359c333830b061e0a7c2768431019e20d2247c48f11fe022c0448087195a029c46b890b121e21cc3938d670bae241a439c83b0136242c0458089010e32b403488f70256234c1a78759121e34cc5f380a711ae329c3ca8d3103f6221c187872b019a3682247c90f091e022c0448087195a029c46b8b4503f6242c65984ed0c8e01a447b8759110e026c41d8be71a6634c4395879105f21ddc31ac42d0ce5123e0458089010e32b405388d7168a07ec4858cb309da04ac469834f0c8e00cc03488f70eb21cfc077872908620c2c187829f019e03346b186c5121d029e0458089010e32b4485806911ee1d64443809b1076029c5f08635091e243c6708ad70f39123e03488f712161d6405388ff091e28ec46f448f80ca239c05480a5091d18d60348aa511ed123e57f8ae0814f242c03488f711c62a9c485808b0112021c656806911ee04ac469834f0eb2243c6998be7047a01944738887013620ec43986cf00c6) (ReplayFast.packedGroup 6 0x15440954edb92f60ce44b04ed98d3e116a76bc6c109ae29647174ed394aa3b4a76aced513ee287c3b289b29dab3b544d8876313e93b563af8761134d3b4e308856e9da306845ad4ec793362be44b44ec38682291a760c5cd00e938b604a8e2c9d7b07b40474eb7981a286a6ebcdd714313ab650c8eab9bae286a754c1a1033a03240464e9f871e0e244ab4e9b93262a544d44e719d1603bc4cb8993133a31846b24e2d812e0ff2647caf5021f006400b8015021d30ee39b8a1a980b286c739873487f739cc33189fe86f339cc69682398e6a286a095cc3b1b820fec60282d10a2e04ac11c83b506f2115472f437999de0de261dc74d180b37041fd812b0472361c5258c05106e023c0488af5076a296464d4c05847204ac1fd8a4b1b0e30ea1bcc6c106f216c2206cc0500290fee168812b1b82323c2a783fb1c5a147c00a43fb87fa0fec2d584d71026373c00a8b5b15ea38bc64d832b0ea60d6c20688ee9c5b176416882390256370464783b51cce115471688369ccf33bc2d8815500de0a1a647c2d1047204ac6e083b5147e373c00c801515ea3714016838f0e9a323a72fc8370bb238b620787468823292c20885aa8a2f005428b8d5c9a3f3a74748440f9d1617fc7178019002a3ab457a440d881e1032666c99b12d20bd41b847b38f66210254dc2f5199928f64b38d1f133128ae077899e825708e41da86831b8204ac7258153082216ac51583dd07c2176451e85ff153638ba51ec5d91c5928ae09582391c96054c20885ab1b820ed42238a2b0bb21a0c74f4a2b8d060fcc51e8019145538b62238ea888231f0c22080908257370411c83b51d6e3af4716841107fa04ac2ec8a1b1d36399a208cdc107c6104475584110bb20ed42238ec298c331844aa44119cbe10442538ec6882316ac3e1850d0821397e1f18dc1076a111c3418ed11d82397c7388e7e9d833b0425386a09da326642d58e5f19de1a740774e2d9b823adc7168ecf85a20ff2766ca01138a275c6d38a0a9d970ce41864ec9930e0ce44b64e2d9c5a3af475b8dc1076a0f8c76485d90bfe38bc00a8a9b95ea2a6c64d4ec99d7a38b43b68b211d8f33bc2d54ec5940a276c4e48da7141d38b675b83b5088e38b42ec8ec38d063aa2716c3b5088e1a0c7458e7f1d862e3c7168dc50b563a5434f8cee9d873a2c22386830d3637140778997132631847324ec18ae215bc5ad80fd08fa011275fcd7512cd3af66e08eb707f604ac2ec84470d060ed474f412b812e04aa75dc0c702053ae66ba89649cf71d4c73d4eb78e9a3aca75ac9671332286c4658d749d6716ac758c5190f853aae2ff8eaa9d5f08141594ead8ea620fa755c0191c8d28ae57a810f9066043c41243339456260c19989b09457289c5154ea99cfe39f43a34e93818a3a4a753c8cb0e6d3a6e74d8a189d4b26744b589b31136253a751c7371d4326a41cc89609d3f322c715ce2b0e8e288a715c747181d08e611c8dc11c553a7650c8a1b1d371d4c50e4e998e6e264c1c789609d2f09fc0f64e8d87e60fd400b4e739196286a72fce73143538b63a28a208473111c11c8e5f1d1a129c2518e9709ae38b42d54e97812a006c1da8683170a05540b68e990bfe3a5a74cc63d1d2f39fc73e87449d2b23bc4ce893913263a0c4cb4d7b8d3a35ea749c16f02a93a4607789989d1f03bc4ce4e8b9cfa28847458a229d1b025411c801f0036116c038815517092c8e4ed8a0f16462722560c2f51581104631d84110c793a2e3af89f89d13285c511890714093a1e4fe89cf13f639a65f589bc9cbb199c483896503f6252211cce5d0a2e33e434184471cd208e42ff8e7f1cfa3a162ec8b569cfb3a1473e8a1e9d0b1d4c3ac89f69d071b146b34c8b98ae322a73fcc0f144508e65c28097003e1a0c1f88a3d147e132422d86990d3e2e3c11c8e7e9d031d9c31d4e7f87e20de41da84471a1207b40f78b430cce28044a2897b1866398273cce7914452d0e4a38b4313f539f63aa89f49cf7284c4838a009cf328844a88a051826359c4b64e77944627642f289f69cd739ac4e74e7593de17944e84c4f989e28225c7cb8f13fa193c4fd4e73943a1d544f94e699cbe007c5c28e69099216a4286845b094e39cc31d863d08221dc2739ce5f170a39a428a85a9003e132422d84a70ade0ed46968a1d1ce327544f985e51ccd39be50d88cb16dd39b64eb85e513e92dbe508894b13fe28645b789669cd3397c2d585ff1cd139ae2f289ec9cd334b42ec83b51ccf1d1c50e4e658c92199a731c3491cc30bcc5234e5f8c2a397628c85aa9a5b376450d44e789ce32ba640cd2d0e560f446404e5b8342066c1c14e5980e201cc1d84d198eda346272bc6851af939561e383c91465394e30486051c5f005c7174d218eda3482728c2e11c9f0f8c2134e4d85da1a6c1304e4b970a1f0c2d84e498dca1b9c5ad4c5798ae26c43ab8a20959b14dc5664c458ade15c424080f716b52fde09b8c448547067c1c18bf705460a226e4c015046a3722723c015004139163da813c9c8715ec57f4e4184520cba71fc69b004138f61168a649c770fe471cc0f5065938de07f8e16908f0fe44234e358732101a719c3db06f938c6116835b0d362ebe5548bae9c5f005400c88369c5b147c0d28e2b85a2005a714c7c70f29389e26c82869c4b11fc24080150089388e00c8015002e))))) (q (q (q (ReplayFast.packedGroup 6 0xa141c14f1593521b144d64f13941a276450a8beb138d3c4656b87929d2f3a5c00b4e818c023a026e4cdc9020522fe04b88be9e1f08d41934f0d926a2cfc4a94f0b93f6251c4d5889b12c53c2639c8e9f133e255446b89888677085419d4f078e723a7c4c88955172e262220dce9f08362552780cefb14353bfe07a8b5a9df7266454a89ae9dc717f42d54edf91d619da765c327023e0cba75ec16508153aee4ca8d7512c539fe19c896697f30d3c49647b38f662fe2736c0c7008137260d18dc89c070f044c44dd19cda28826e4c19b0b59214e30185af03261c3c388864084af214c12b8424830b135c0c24a4785be0aca140c2fb0682291a021c28103d900460208043002135ee4c885e5131935064b683491369347e15483b097f3333c6574a7d89ae17fc2d54705921e3af4382476f8b5e16c430a87c2894f062409f436580aa0d9412c44a386e60dc415e8270883b051403a441b87322622162c17117f10a2e3af8af4850f310447a4277858a172413b860309f216bc25384a31a8109de143828b058a1dbc13b85d91d3a347a20bc2cb0d8109de143828b058a1dbc74e85c90256111c34184f91de616ac2d784a709461dc426b84d10c7a05b420d8417083a01d45b08ee7065209dc15986f703de29f248cc339069e246253eca1d1cfe264c51d897a8edf17243008a3f09f216bc25384a30c7a064c0b686a78df63b9a162c2871a5a0b1435387218bb2347a254c2770952023a353c2c5050e0a2c37c86170df63882254c22303d912764bd8ecb12c10b764c08ecb12cd0b16143828b0d4e1c84350849d094e04ac223868308b2374450c85510ade16ac2d784d714fa0b1416e80748637080c0f642dd82aa006c0958287051635ec16e81350ede1a8425484470d060c6c0f78de704aa108475d431b9af609dc16782dd06360acc12c8361075929f6049870486371a0c696828d026a1a8411e86a90e0635ec0aa846d056a0b7413b80ad05660b3c1c283ad1b9200ec4cc8a7d1c060dcc1b881e104e21f543e987810f96087410f831b08d61b72162c1350ede05140b8814902da35ec0478281044607b416281ef084a3aee73f8a051dee3b7a6e8c5511ba13a460a7808c9cff199c3238a089ba30a2c3538721050e1a8437c8459095208f409586830b5616bc2aa874f0df61afc3b98d7b0326066c0a2814f10ce01d4046828d05ce080c15981ed070a082c1128a191b93372445a897b13f6258449388430cea0ce464887749b9335f45044d7b881a387a390c69d0dea33bc22d84f91ba201c437b819f1dcd1a9e14582870d4634b43798e9085170a1c09584470d0615443538d7b1d3a3aec2ec87210c0617fc2fe87c30b620a2c381c7031dc5347e3a18a1c8e43111c6bd8ebb1d3a15443418e4b0e421a7468f4721833e111c341845b0d4239fc0388c110e42147c31047218bb23a74341860f1b921c8275dcd7b088e1a0c27c869d1d753ae675c89969d773a7468f4d7b8aa2111c3418eb30c0234b464786ff1a3f2e3c638ce731436198c74c470384520c9c197835f1d751a9e14386a70d4604ac22386831df6392c75985d91a3e17fc63887031e022d8406382cb00de35ec0204efb888e3acc37f8c8e9cbf39cc61d4e2b9d3e1cda638ce9d05171c8450e42878aa20a1c715828b088e397c66b84d119de3b64253869918e2399e0e28c4698e33bac6384e5f9c560a2c09586e70e1e37dc372890f1c92005c7178af51b9e20fc1978e670ea6222434f80ef0796397c7794eeb9d1603ba73dc38f06e5291e1e58a46850f15441434af384f61b02143c28b15e63b6434f807100e613cc27c85b11822006c1434af39c560a2c0958e410d322bcc3878e7b0bb2180c7754e7b893a129c645856f1de639ea579c6e71bee1b944878e49002e32a44398825065e2bcc6604eeb991603bc3a1899e9cf703bc4c68991164a267a720c6e10d4938ae371828a98e3264c49c8c61196626525cac77719ed11b65ca8c7085173bac341828b1dfe38ac25384a30d321a7c2fe85c90bb2111c73f8e410ea2322c32281a9039a11b473d8a1e88db2e3c3a9899d140621f44868a0d129e2764498835719fe199c6be874b08d611b412083cf11d6317408d4e41888e2d4473f4e2b9dd60a2c77f85fd0b92176409584470d06116c0388e411c561a6c5c78e7f1df639ec782c9c7141a3c0e54189d89c5717fc30185d90d061a9473f87210dda005c20747219c561c847384e418bfe1f0c3018f030d4a16c45b08e411dcd3c0e2d88b611dce3c0611a832e9dff0a2c7758e8b1dfb176422386830e8639fa77dcc0b0e421d1a738c99d07962612390c50d07961c82145ceeb051613e434f8e710eda17247794ef98aba1caa779c4a7094618ea605c99d14762612390c72113251436286897a8e43302c4cb450d92fe3084467428b9de617242d585af09f21f0c279850d094e1a7c04a8097164218f40b683ad00ea055400d820505161c82551c57915453bde4c983bb13513bd60a780149de713e434f8eeb1ce31a0c73844f999de116c27c85aa9de326741dd89b29ddf265c1dd89ac9ddb07ec4b54eeb8256111c34187f71dd31bc4647c6150c2e323a773c01502a93b963788ee38bae3b865ad832e9dbf264c4d48a9b12c13b763788014984f07ec7324b9992fe2e646134e9b9d361ce45c38b988257) (ReplayFast.packedGroup 6 0xffc52888c9121a28345018a15129e25ac3a18e57042608547988b4e94a304941ff8b8f0d4a12243418a51120227f450389651292359c3678e5d00661fca799c7f9089d3a0e2e48b208fe71d0c3398a5911b610b43f9844e9aa720346a94a51971e3a0c5288315171e12242c78f331cba359453d8b871632295c275829b02d6221c3f887f9075e018c03d8d8c9e6b1b1447f8e5d1aca2e1c58c84eb02d60c144378cae9e6723e445a894512c21d0c5a780331e631d14285819100ae1faa741c94712c63a0c4fd4a5194a2251c4b189fb1de307ec6b24a51971e1d0c2ec8275148f251459f897a824b2e3c341858f0e8a04944868a0d1406285477889b3129e1d0c4b58c15169e3bb41b483c311fe359c28588db0cce1b1c3e887e7085a0aec2618a50824b1a0c3a28c35171e1a940928901117a21c44fe8a07135a25944a48a471cba2b5c1e28d33194e0e640fd85b5088e0c4c06581690aae1dec2bd8a331932274a092c6830d4a3cbc5a7874308ba17646c085d9024a09d47354d818af615ba13acb871b02295a092ca810a6e16142e48b2104ea1c640c9816d010e073c25781250aad3cbe4b189ab13f63cb61cc8b1a9e57036c08c4f298d622592793c7750e5503c6078804097db194433944a18aee12842b84b6d88ce2db45f64ebf9d7e286a790c785101a3c82792c38f05ea0dba6a6c6531a993c8e1a68357122d33a61098ce89e43125424b84e50a513c7e6fd8e329e3737ec2d886bd07013726197832706ba3722152c3a7054a0dea27cc4f9144134fe6f485ae99370fd41f883f3002a0ed41f983f5198221cc64d8ca91a7e32b278cc9c708ce2762789c47308893bf62d785ab0296133403a4d818b6a3602279c15309e6292a007c1511a86003c1be44ab8c8212ac31f447188e2024276cc5d9002e3c7a762c01519353b0619788889d67172c7604e898b023462731c8830aed2aae00c8b5b155504ae1ee812a99e70e7c6794e6183e20bdc10781e49c83134c00c4dfd839a09d2202c4050e6d35fe506894f143e26cc4c28e6312d5358e15683b29abb2fac4ec4d3f86823982641c64913fd309e00c81510b6530463678734970726c41cc89689687085460a4a47942e259446b89ac90af1b144d442059bf609f45e082050e0b0bac6fd82b2810f154404345a58b4a13ce6a18de88883358c4678c85129104ae1728424810f021c220812b0b55103e176835b083d09d66fe863c825713cc13c8275010e110400e812b0b62335c60888570e0a05b4745840f191529162778736881f1db42ff842505ca006213ac087088216c40a58cd7003e13cc13c8705081e1bb413a47219bf60dea13ac01f0e0a103c13c8c8b05ca1d44095845508ae1a9403a8dfb04ea095421047058e0a09e213acc8b081e37ec13a44f3810e110466b84f30c2a006439084550dfe1a82390c087088213cc66b87058c2a1bc400c427584ea291a27cc983078226c2279c08708820ddc77e441784ea0dea1bbccd7030a105c00c42318cee1c945764087825608c4043827684f33a743008d2c84ef2fbc74e4087846209e413b812b010e0ddc70683a70dc6322a1bbc12b04ee09e4118808706ee13cc6fd8c8b0c023b52043cbc1010e292c41f887f0ea61b8c41b40879782021c6ae8cd7107e21fc047875f081e1804431423184f209dc09582310e0a13e4382812b04ee09e4118876f184e04ac13b808704611c16382812b04ee09e439082308edf33e42d48f168e430ddc2d48d7e8e0b09e413b812b178208c413c827702561b8c2ec870509e637c227cc37709e60ddc2d48f17070609f4141807502f6008427c85168e0b35743a1883686ef16c41bb86c089f3068c06444118c2e054c5228516846309e41188277025616ac2d78e0d09e6135c13e84111db20dec13e815114960ab438281510df6387a208c27904ee383413e85af02a216ac26b82310256111c1bd8a4b055a104460d8016882320bc5c1882484f309dc13c8c8319ae13e439082310ede104409586831d16322c2ff85fd002e09fc1bd83a7121e34fc34f8ec51d9a1d4c78944f98ede09e42ec8231088e1a0c3a18e8884f31c841188277082204ac223868309f23c6434f827906f60ab45a1820b1e352d0e5c786751686258a390c76f1d3a08c43b78277082204ac3908e409cbf0894193825503d9390678c827906f60e9c35186830636082c1128e408edf1dbc3418eb3088e3ba2647c0e501491dbe13b841102561dbc0a88eb30c2a005c13f837b070a18046968e5e882309dc20885d91906357466b808f191e20dc78fc40f0e85323e13b84111906357404784470d06323a78cc5ab0b5e13cc0a580749c833a7472087451e323054725c97f078226b2720ca0f182a285a613cd5d004108c613b812b04621bd437b8e41184e0a1400b81510705390634c869b1c81309e11882770dee309c01081530a2e068c2aa80c8984f292c010423184ee392c34c8cef19ae1a0c34d8d5d184e116c03982090dd608c2732ce65119e1b147764f1d942627f44b2894912fe07ec4214c27888e309a725c2770256392c0a881531e3a0084737869d09f23a7450d851f002e09fc1bd83851d4d3c76759861500423a5e37f801684633a5c11880169e3709e40f64c27905e20944108c2710653bb6776894e97df1d445f78d2c9e3326ac1e0897c9e2f)) (q (ReplayFast.packedGroup 6 0x37a469f85ab029601d427889651a661af43cfc871117a24042ec86251e3626b43b6863b0af22a0c4e940d9840a0a3448088bd10e2281c4e0896508762b5c06c86bd8d7a17a42f58f3a81b3259443888bd12020ba4037828d0bb2163c31285c91e36292c4d683a70eda1c1406c85570af21c6e6d389d28e333b8c387c8830add1af64f789f110ca23d46444257812213720f4c1e90e1e1b0c12b8e991405095e38788770db21c6c38c86c303d2176409286831bd234fc2d58d8702e205140a4816d09ae1af43208257141a21fc57a8a5b04461e7a12bc6830e6e1cd44478d751d3e371412b488f932225542f485eb0b8234cc6fb470f83d217643878d55111e37a469f85ab09a201d40a281490fe62092447c70f03d21764092869f0d0620ae6aa8de91a7e16ac26884d700ea05140a487f3105620c4047864715562a0c4474e279a661e423f9c6e50fe5355600f8e268e1f07a435485d9051a1c3c43488f91406264c42989ed19fa258457c8d750b822fca387c08703d21764092869f0d06214c3878a0d1cee191c4458d5510fe302c07e85770dca12126aac27b0e8a0ed472f8e70911713645a584448e1f17640f481251dae09462d78d550b5e361c174806f02aa222c0ce8193040609ec431870f075a109c12881ec9daf17640f48853051a1a0c2da87390e6a1b3c76b85e90bd637dc57c839312c6236442488951e2137de4288df69daf264457c895e9bef255444e88e104aa2652429c06f0b922a044298df702a935560a78df6911702340364863840609ec159470586c2073421441e98bb207a436c8f6483d317640928dd103d2280c7b289610e0a16d452585af0b56222c412482f89a233e2382c07304fa2bf439c89a9070a1c146bb8203104907a62ec8dd1024a1a7c34181e91eca09f44178a0d12c6218c2da8a4b0b5e16ac415888b82a2135c3f9486380e62bf439c89ab070a1c146bb8203105520be2ec8f6504fa20bc45f831a905f17647b282e904fa0a346e8882f02a613cc6bb85b3074e0ab426b82d11bee35541f780d504760d92417c863105e00d43f7881110fe17a42f5843b04ab2f9c78841e98bb2374434f86830b1e18942e48a8114fa292c7068151051a1fcc41580350fde20bc418881110fe07a478d888a83d3172453e87f3011e0ba413e808703d21db41d3870504aa10841da8ed69e37191c529834915fa1b3c6578f4303220f0c3398a830a1617ea76cc3b5070535562798d550029374626c86e50dce309a45fc20b1cad1fce373801683d314d47a24125824a07a43618401929a28043b78a0a83d304940f484010e851dbe5a28968880328045098a1f040b176413a41e9824a253450086a512d207ec10281e90802266c3f98eea880307a43528125129a28044b481fb040a3d7a0f4c6a5024a2534500896903f6287c4d88b83113607a44cd8dd11db23c4c45f86e50c4206940d1876f08013c4e78986e50dce003c7624f1387de0fb43728ec49db33b64309860f152537462e48f5d14fa180c549c6e71d8908163fe8a1f010e17647ae80ef1ba2266c3728ed91e2637ec1028bc115253c4e4b48b8303d13b662508e4981fe3922549cf13107e054c2798a930706184c14180148fe71d1c3f9805713351fce29b8f531bf63d843a341e9936207a44c1462794da113a102c3dd07be3b12092c6a5024a1ff43f982050d861b6443b8a031bd2258451c8d7513523c6c4c942058e861fcc0928ed901de264c50186a50ffa17643138a59076a08147b2cde91c19189e3f9894512c20d340928ed913da280c45a88f910d226a43a28a3911ae0f0c31385c11b063d32789c4d91e253c6e0a58f1a9ebf1d1c1da8f5e8fe71fcc3a14f5f8ffa37ec6f84f3b97ce1e4a76cc6a50b923d7453e86030dce3b623f9c6a5024a1fcc2ec8f5d141a3cec77589949e77176437286e714b221cc1da8d8a8ffb1b5c268853308b2173c27f47f38d4a17647ae86830fe6253c4a18f5f0bd617a446a889115ae02143d087ed0ffa3cec77589389e770ffc323848906d235f43a2867307aa0c6679d83190e553d7e46a8891108a24ec6c0c43b049e2b5c7a647f38c8e1a942ec8f5d09121a0c2c78a7b1e823d243f983ff0e8a33c43398b3f08ba3d7c46f843b1eca23d42f28d8111d93d962858191010a1e843f687fd07aa3cec7ac872b0bf60c0447b47f38d063d243238f4114f61a942ec8f5d0fe626cc4d388e511be10ec2f485eb14661dec5f389569ec7027c05084088fe71a0c68a87f29ec30ed46f847f38d063d243238f4114f61a942ec8f5d091219cc22e8f5f11be10ec3f98f4d196607ec4af4f5f8bb2360473b4f5d8b921c3c5904f5b802a32a2281c5030ce53d6667e8c48979737ec5e54f57836e2df431784e51bd53d5652c82b9057e09126cecd9d0c813d4e36b80871e8935ae4048d6a9ea3149c3174f4f8e72058c3174f4d8bd217ac519877b1e97170c1ce87389e93084c6be4f4789de198a7a2c6d709a2172c27f4f43873a2ba439c443b8d9e10ec6f54f41807a00ec33b4d1591b20d3468a4f3f8d06111c5a080869e7b14246c64c899aca241c5c38b19169e2b5c3a2829b09d605ac69747fb991210d423784c30fce1fea79dc50b0ab610dc2374f398eda2b360e68acc839f064c0b681ce9e6f14dc2bf863a9e632dec1934a5185761ae2092c683024a) (q (ReplayFast.packedGroup 6 0x259c1a48399061a0bcc7058981076a1c0a254c349122d094648d891d152a24c20c3cd870952388206cc2510bb203645028a0f0c8e2884466888112221a0c2c78a230a061a7c4e485a71d1627e431b882b133e2e044b6838f05ea34cc58c872b19ee1ed43e7883713b62c8c5d38ceb0a86061c3bb81e11cf520de4b6858f0c1e184c71782b5106e0cc4764834f07c6316c499483785ea0e3c52f830d03ea347405a84a3094e3c92415ca05141e191c51189c91d1627e42ec88cd110224444b6882b13b62c8c5768ba719d6150c10580db1a6633dc3bb8219130e0d6c1ed832c90570da44e48a051446191c74589f90bb22204488860f0c2638bc15a86e71826285c699866519ee07d43e78dfe8ffb1cac18686d7816a034231bc68301b2281412885d90a061a7c4e485a714423a2c4fc8a23141e191c4da88cd110224444b68d41073234cc31b89db16462bb467581e30a862e5231bc3991636285c30786130dce38ba177c58705dd169e28180d904a21a7c2fe85d90d0627245078d0113b5140e06c8a2304a22544281899f1dd6281450785ff0c0638bc2d386d68a071a9424480d912a2288c12885d9140a283c3238a2111022444341850310563a2c4b68e7903f60d346b387fd0d861b3c3688dfb010e199c445863713b629b4417cbf1179d18de30786130c6d20ae06c8a2304a217fc3018e2f0b4e25445028a0f0daf2d144b645a78dce304a281c6a5091203644a88a2304a217645028a0f0c8e288444089110d0626d464583531e7e237c2d389f90a0624cc2c4896d073207ec18980cb0b9b2b9c2da85568a072d9c0db85c10b8618b43bd880b0a06149a2d3ca21140a25444da83531446169c2c2855701962ccc4b645a78bfe180c71785b50dce3232128c0d9140a1a0c51185a7133e173474586d70d3e25b46ba8af90d86304c2da825110551b5e06c85cd0b4e3bac4cf45cd81b2169c4cf8a2310a62814510876d0b923a0c4e4896d0b9a37f449945cd85ea0e3c2e48a0f0c8e233444089110d060d3c3958f3f0a4a37b46488b0714be0c343c881f501961ddc2ab85410af2276a2d3c0d910a6283c34185a70ea23a2c36b85cd142e3a0c4e4871917d6276a36bc5a70b923a2a2d3c0d910a6169c2e68a05144609d450b45cd949635dc6c38dfb106e1b5c41745a781b2288c42985b51bd217341d386d904fa37442d3838095271e443bd879d101606bc7a8485381b2281442983ad1446322c1c28b19142e37445498c8b0282288a2d3c5a702a62bcc41b4a93949620dc6d687f290a703645118c8b136a2814510888112222a4c706899f0712364458c86c318261b3c36885af026a214c4fc8cfd0f221e543bd87cf0f5a1f644b68d41190e0bd418680a9187a128a429c6831eba214c4154e0d81b22a4c6bb80d91446304c64589b5147225b26ffc26f0d6535de5258d87106e0a145e08381033a1fca549cc8b152626d2646ca2319161732549c5b514462bf44b646378fe638bc41b82831aed1736609873485930694646412585920df206cc637140203643418e8b143e04942fe8ecd14161a7c4a68a931c19049631b8a1f01b23a2c50085cd01b23a2c6458dff01b23a2c31b8a0114161a0c09285fd13ae3a644e28a9317d6284a549c6030bfe2a4a74cc6030bfe3b1450f8a0b0d3e25343738e0d94261dbe362876e824b03647458637143e322c50087511d061a9409285cd94261b142e48a011416191c2d581e989721ac2092c2ed0b9204940f485af0b9a072c42980748b9b0bb4214842506b6067476741e98b9a361c70686d903d117362e68eb310ee37440f44dfd8b0e37f26ffc125150237ec0b88853076118de06c875319161d447458a030c6e271c50686470d061c647814637941a191c2e486830d3e3a0c29b85850bb217f432289d919fe3cfc22e8637039a37fa628c01918a1397e6fd83dd084937de3e887e705762c2a008c35b011222bc0084d698cce13b436a4d558a861caa681c165014d3046368866505361cda447cd01139d20fe68189548e3317242fe86bd8af21c62102c0a3013a23b4233849681b303643a141258a6a3d4a06cc0d91402287c09282051425049606c8a1f0bb2049444786bd1bd234fc6c385ab09a201d40a281490fe620fa35ec5d9051a214c4fa899b1212231443c8ec70b821af2447ca1f0bb23d9436c82e91e2637440f483a709f326c427c8ca287370e6c1b248638b8230423cfcd7d0e3f0afc3a246bd8bd23d643a241e984fa35dc431883e81b3049434f823d0d06163c0f48b8f01b223e445a89fb137a27f45018c15169e1d1415f850b11b611840c887a10fa21f9c3e58b0b03c208741e582bb0d9a0a4439b40d983d22e3c092869f047a1a0c2c780d9119224345068a15138e30545a78745057e142c46d846103221e843e887e70f962c2c0f0821d07960aec364828f0cc903660f48125171e0362278c965071e265a06ccf3f0d3e1a0c2c780d909e21b1475d86c518322c6464487450d660dac47044f18d3e1a0c48088bd10e2281c4e0899712ca0e4427882ed135a360478d43918da20e42278c683120222f44388a071382265c4b2843b15ae1af457c85b505ea0e3c21d8871117a240434186250f3e3c6c657871f135a333c0af8331069e0dc449583b51ad103662ec858f040a240445e8871140e270421d8ad701b2) (ReplayFast.packedGroup 6 0x12ac35041738b5605cc2d94d5d87d20fac7624d098a32137219dc9af13020cec4a54cf7995a217c5818dce99d713ac7a34ca992c2191c4b14c9b869226ba646c85f076e330261ec095187932263b58ace91471dac668486f8032387a35fceb31b9616aa0e4c1c90c7912ae2e48a811de612ac0c988a2810f03ac50d80c501d6021c3a782d110de291c1f5819d0d7e16ba437c6f90a3239cc15b85aa906f2ad44ff46db832e068409846bf8b6a3bea043c83701d61a8435f86db010e21bc4518c3d81261c02437c0eb143603ac3b986bf1ce62e3c41b86a109121a8c3418b270e020b3c61e85ab09722b742368c7110de3ca261ece73056d1afe07586bf14352e561f483eb15e91afe06280eb0d4620dc50486830df6291c5ca8d870b5e36240a7814509a21afc04680750636082c5e7cd7d13fd2e562da8c0c96670fa41f58a4780323882483c9991b2226ba41bc0eb106e1b6c04380950d42228c28c85ab06f316d41bc486f80561cdc6ba839f11c221bc4c842399ce616d411c48a38b922a042c28e930aad20de37c80c487ef0fdc3fb44f387ea13cc046416d8b5e19040c9816d1dcd19de327867688a713d42d941f1995a0e3c6e740eb81d603140f8845317221b9c50983f3143e282c500864714f520be4d88a1f1402284c3628a3912d1114e06287f701d603140f883f307ea114a31acb45129907c607580c50c6a03140f880eb0e370fac1f484528bcf150c2f38a4c83e303ac4cd8a1f13620e245008b1903e118d63fb86278de22e4228bc3f907ee114e3778ec483e303ac06286e3142503ae06284530ed2128453e8b8f0d0618d428b89fb139e280c07586011d0639a2075c9cf11f221a43b4868313da07c44c98beb137a1a7c4a286270bb2185430b80eb0e3625ea075c0330682085407541f18d0622d447c88690ed233f45f589bd0d3e251431385d903e2258233bc341042a0bec45141f1869a35d41c782f518fe297c36581f08c4f2b3c523451788a6031441b86770c6a1da453e8b8f0d06145c506894f105e185430b8626905f2b3c59f89848a2f03141b483ff0d061b146b28907170e2c6460c85b509d605ac14d82750c2a185c41785170032005c654881103f60e8a41bca7d018a19dc35284890c6a12845c78683106e28344ce89d9129e2c044a7890d10fa39944b58eed069a359c17a8def0d8e1cac3fa8541089d20de06286350d8a09d430a8617106e20be37880c48cef031434184a10d3e18d433b8a0d1aba271a33bc0c50d06128434f8635166609d231aca7d142a27f45c786830cee1a942448a071292237c438890112ca39741a681fb1ace2fc436780630ff218d42274677818a29f44fe86830942274c503869f1b4e27022afc8fd040a23a2075c6770abe298c2b182fd05fe03aa38dc3f11dc903ae07588f68b4f005c00c882488a703142d38601018a169c30b861508a6189e3788af488a71a0c53e80c50e361a7c25084890b4e1764417858f0c4e21a447c89a913da258457e85c10b8628e436687950fea114c77446278c4e2e1a2d3c71b0d3e03142d386ef19361fda38dc0c509421a0c38d8b338c2a185c591471b8d0603142508a7d0e362ccc5068a03138e369c4ec4b33818a128453e8b8f0d063cbc13a89bd1506273a38dc9fd140e1c6c4e04b018d92225a53dcb190d8a0e145804627971e3cbc72e8b1914f613ac0b58b191aca0a6c72e82871e6a1e544ad87f50c4d20be61a8b8f13fa281c50a8965120221c44d6894913a6397446f8a3903f629b4367882e965326b41cc8f1c96471bc44398017002a006471188311b4e2092579cee700322ca254ac6ef1645169e06285a70c0229f42e48a9491372d7c2b845a78b4e280c4d9899d15e61a7c4a7889b12d52c8e3fb86f107f22bd2579ca7d171e169c34180c509423c12447ca83138d169e44785d9018a128453e85a6911f031453e8e9b0b6a2bca250c6110dde1fdc37884a11da615ec55544a18c2206840ce84a10b65169e2c78e9b171e1a0c2d384890d3e30d4447886911f222d44a289a9132627b44e7896118fe0e1c5818be70b820bd40f8c30d03e21e443958c5d163d223e72e888f1c563a7c362866117162592447ce5d005625544708f35132d169e74d882b0e660a1c70c85a7111e27ea2d3c6c50da2281c4b288bd10e226b44cb89f113a62bb45818cf719d6169a54ac5af026a2bcc4d9899d12d62a5454d4af38b5e04d43fb83b51a122b044c989971e5a2622250c4a11cc52a561da87f694fb1b8c062488b8396190241bc83715e9214e1b08426906f373c6ba8cac905738ac4aa8a39131118de1c78c868b4f07d42a1877686ef13641bb449f81e60102163c955069e246a12ac2c703d608ea0c3c9ab0692258a06cc53d095d031606c80c5143905be39b830510dd031606c89ff01b2031474e8a1913e6259c5048a1b0d061d0c4608875120a17a42f5843b1a660952062c0d913fe036450480d91436127c06c8e9d14321a8435187430bb216142e48875120a191c3418c8914223cfc53e8d870aae2a042d5816f018a3354268802106c2073402880750262080c0cd81868a070a140f6449f81b23a7450c849f13fe282450d8683120a21d446089af13e636043a1449f81b21dc474e8a190d421a8c5a885850b923bcc255863b0aae127c2968a81019615bc0c98a1b135e)))) (q (q (ReplayFast.packedGroup 6 0x1d3c38a8673182a2cfc22e820b129e15dc2b783650246096a52ac7731cc21d3c1f88b2714aa3b4c28c85770afa3a62415c0c710560de41f980870b9e37a42da8b231d6e1da41758f5916aa14e275bcf071eb13a5e3458bea9647031c41585b51d6d20ae1f980c710563d8411c482b818e16d44154287850e3b3a415c3791055229e18a8d430de21bbc0a88b8890573d64797882b0e722e1c750482b93a6270467089fc850f1ce439a8ae71d9a3a82063c3f306f216ac2d788831d2e0a1c2bb80c70336229a143ce9710562c8c1438d0d87e62ed62d78a9b033a1bbc0364a9b8ed21d3a143c3f30b5633bc14343f7936626144b5899d076e2a6a143cb2307e616bc09a8287076a371454d8d0d1d362b0439989931632265a143c3791d2e2c8c5c7882b07e616ac25c85af0dde01b41fb819b1ebe2ed42d584b907ee3d7c5c7846d0e563d9c14386730ab6273c13a89d29ecf27644e38ce114053d863b48ee696473a5c1f985af02a20de45914f5f8d0a1a2c4de44f3802e13cc42f4b238dde2c8a74bc3f31d2d20ae1f986f11d2d1636362882a850f2e3c2368a2910561cac7838a7f050e13bc3998f5f019605a405a85570b1a042c06887af0f061b4436689fc9ebf28a424e830d1d993d7650689d91d7e271a145c28b18a10fce1f986170c2a3d743788ec49d7f119c75f4f2f9e5e281a7aec61107e60de430a861716471bc459185a70d0a21ca7accb8f141a2764746cb69138d09fe00b827f1d1a0dea75fc68b19fd2f262118d1f084d0fce1f98e7304f23afc4cc43f386f20fcc30a8701059639cc13c8bc914350fee22383fa9c433d347104f579bf60df2350c9f70d422672752ca0312d6359c4a743798de60de261dc385187513de173841f049a0aca19ec9d913660cf44c243798dd213dc2e4837889ef13dc74bc5ab097239cc5088c830d6113de37484f69c8f3a6c7528a029a1b2a6c51c8d7513112a6e4ce8a9b13652ca65948d0c89ef185c30a8e970dfe13da594cb8716512dd60e08b749847284c50086c5143d12765018ea1093915363488693127913ce57a8cad0732308a083c01d02a613cc0838a4b0a9a0322082c3f502a2041227bcf4d1c8d10fe21f84f69ea720ec1974f4d8c2a185c00c4e5d9cba1bec37c8cac9e8f005400c803e9cbb025472e4c8d991a373a7a2c6fb148d0fce30a83f29e7f249c4bd8993067a273a79ecaa917613cee28c84431e213cd60498e689cbf1bb400b46398c72397a794c9b307822612734ce6907052ff64b089cf12f62ff44934b6583f624f2229c1531496114c5b24f1d94aa3c420ebce770ac22762082c10503ae069a78dc019002e3b5a789c96105e625ea788c90f0d013c2e28e86809e0b37ec2114f038a2a12b277ec64f0d65392e4ed898712da2ff449948579842392c1e088569df70abc1034417882e01d2779ceb31df90b7e16f8e5e9dd3060c2034ee787c21d3a730c09507ea398461e4ee590e222f448087929dc721a445a88f90f253b5e02280410aed0b8e171822904c1049609283809d9f26a45c389ac9d9b1b144b24ebb81fe2d6a755c56f0ae23aac23b8eba89ef12d425984f70a79380e18f8bd11c053aee0808c638b66318c2d741d587da0752755c56f0ae2110c74cc1010b6539ee2b788830b5539e637d80171d1a39825c4c5d716b62e246604e699a860a225f6c46b17d9399607480a49cc70fd4730c1511e2e3976049861709e6136461343f387e60fd45234e53940e1bec439471b9432189e31387690e361d3a728c9970df6373a418c0150032005c4184bff8b1614dc5ff45178a2e1d3a662c755198905be014816e81531d8c0544b6d8d162db2715c7651ead10ee3a9843a848f1a5c1234e118c4a3842151c1a50545093e3ab824e998b310466245239882148a70cc75d1e9902a61a380a89c1b0f046514bb398322eca06cc03f01b1015e39f80568547024c1514d4b842a352a56bc68515ad2cce5998eaa9c171a247a44e098c9e00ca6f2c3f11bc9228e30688a2882310445254dfd8ca639826e8c2f51cf52f562bc8bd49b9718347044dad86b6394263ec58118f9369e26f8f3c9b1b181c72944d5812e1352684c4df1b190196158806494870d845214c93813e0284205474987861d225f7c21b18292c7e05884a294fb2e3c39545398e46300429c4a5d890a29e23fbc543163d1dbe4c2894f1dda297227ac6f11b9d0cf61db82fb067a2922036c01500323134684807109ea01b2350c9b3192625aa19dc9990676282233bc2cd04750366022809101b1169e00a85a689573c2c4ca41738ae215bc441817287ef27ec5038a571419021e062808707ee12ac37c8ead16662fba255ca7d07ed12863b289aa87ef021c3a880c50d061dbc35084a107ee1fdc6d384ab1aee362444786771529369e3fb86a4952b27643af89cc911f26143af89788cef19dc3af888f142919de4a1867713e1223e33b894e87ef1d4454a876107ed1fde3508b8f018a021c3a884a10ede1fdc4478d769b1326743af89909aef27bc3af8a0c911f1a7c3418d77111e27626bbc69f0ea21fdc341875f139a2a0c4dd47f78b921bc438886ef02d90fde56783f70fee1bbc1fc885e8d43021c3508d2c8edf282c5098a1f143235dc4a6876f1401360619a89689aef031425089d714161a0c34f89c51b4e2802350c0870ea2) (ReplayFast.packedGroup 6 0x180454080c70b9228fc6c386fb0b0a155c66a8e1f1cc6228c0ce819b0de62a24043848709660144093815586520cea06cc0d90296055419e85510df628fc77a85ae867b05540a586150c2e1bec00a42b380a234d2143c6931295055606380d908b21154223814b08860ecc51286f90aa2153c2aa86fb0b5616bc70f8e63011a080c6e081930336021c13d874f0ae21aec3b9843f02aa014c143831a82ab04b45cd81550662105420c82b303de282411c899914be32a47864239940632cc4a74203883a34fa0a2c33d1339048e5018ab5141903660a5844301b21bcc2e780c707f6152c2a98123003a08e404386f90a7a00542568d37090d048e06c854b0296110c37985cf07f6048c04380c7028a14f4256845d040508e637c8e630029080e5128837141105b64ec893112d626141a78c8e828b025426b8c4c8247052c06386f91cf2398c11c40d9888616bc0a586fb01b2053c20640d9818e110c2d780d919aa155c2bd814b0df616ac5a684d11b0e28fc09186f3010e289424384b102da00fc00b814500ea080c13d81ed050f082c5e78a088247110c0a58d87147e0a1a06cc0c70b5e16ac5a6814b09a2361c51f85890246155c06c80d71cf22d843798571010e121c2564445866628a44b444438c2e185452383fb8df6052a1ecc9191b86245a1d9c6f302950e6e4b4899b04f335d450f414b818e052c3a882791a5a3ab42e48585150213242d5863b0a5a1f0c66a855686f33cfc4d442578a2a110c631414b82963ad20aac361180d01c6238807100ea095c0a2801880e301c4266808d02a908e600c80d8820f031c2bd85890036041a0a5c239029616ac2d78a4b02a239cc28c83790e0230ec6ea43798dfe21ba0a5ca190c2e185471086ff018e1d340a584890b1e16941bc414b85961bfc063874d0912163c0a58abd06f1052e37f8a25171e0fec37f80c70912163c0a58379944a2e3c6028c7109d62824339842d089e1fc41d783790a0e34221bcce730d623ae450d414b8dfe2894165874d06f60e141c1814b0b521bfc5c78e730c2e1854487861112ce0de4339845d088a023c60d81ef1ac6210c3328dc912f50de64fd8e5314f6283213bc4eb09ca18a20b9ca150c92280a0b6c6a300a612c2091c0d50b12155a063c0c70dc6286406386e30246031c69685c9147e2ccc13b4123818e1b8c0918173018e172451f85ab09a214ec540839b032618f41bc8719144a157c2c38d87029e02340ec8e63012605b43b586bf051a05fc09a86250d521cfc2c783b3141214e44b38e9f05ea2be46ba8dd11582128c27782bd0fa21ecc3f48a2706920f6229cc98b132633844c643b39ece28321cdc1730b92031c51f8f44850f39e4010417382e61b8c06341738736048c063837907660a1c0b986f91556152c6c385af090a066c53c4287850e270c4ea8ce113fd129e3fb872a8767048c0638f6500e60ecc1f083a71be10ece063839b06f2129c1d986f91cf2398c72e8b5b00322e2400a885f005a00d452e883118a2157c7118a8f1a022fb45b685e3149d129e06383790df2398c43943f3894e0dca1cdc6fb018d0a1e1bc8a088247031c3718a190c220de450489c30bb23afc4ea40c786f20fcc063875102461d3c16882871a5a0e6c76a42878b921af2091c3f3018e1d440918539050e286229cc6f11dce145a143c3791412284432789d51386313c345867282470fcc14385c90b562a04063875102463ab21b2ce1d13550a1e0638d2d1daa189c1f980c7152a047c14380c71daa34b43788d0c850f0fcc06387511daa047c6c48379010e35dc69685b51bd2173c17585390d862e3c746875f16c6257a08fc7511dce3b52063c3f306f2031c2e485ab11062f5408f871b018e047c1f983650de20a1c28bc6ef00da0fac54d44c98b0e1e9a1b2c0c707e6047c644862506f2163c14389811422286c504836507671a2c4e14365933230342af896706720e3c4218d75151e333c14e86cb195d0a1e3b58ee6823f0fcc0638a81026a047c50f89b114321d9c14385171336260c1c482fb184909fe4fd89bd16d2273a08fc3f3018e17242d58a81023e1d9c091c27f0a6a14c426e86f11c8206743a7411f818e047c31283790b1e048c2c38a111386266450d8a090d163c0448389670d961b342af89af06921eca091c3f30b9216ac5408379024630f4749411f87e6031c08f8287950205442e485ab04fe14d429884dd0de2390213fc7671502172474086410b0e073a08fc11f1421048e2e48cef0aad047e1f980c70b922a042d58151023e048c0a581530c4a163c13f828d050d047e1f885191d62243c1938703065e0d9c08f85870aad0a1e5148981135e259c51c8afd07320bcc3658c9305ba21d4589427f9de60ecc03a84c904fe0082091c3791eb1031e0638a190c4e20bc063c82b018e16d41f9837902460a1c1b28c0d0de21da43a7839b8dde0fac555436594361da43a786ef17290a1e09180c70b6a0fcc7b08c048247031c41583f306f2048c2a581728247031c2da828707e6031c6f48379105629541748a150246280a174c3f1114d048e4d9896b0692271c1bc8a0d0d16193c486887d0ab20a342c7898505e6048c0f7830f109e19946f7872b016a1e6a091c98506f228344e3868b12d626cc0758123076a35fc58b8b7f05d2082c06d839a824726141bc8a0d0c9e)) (q (ReplayFast.packedGroup 6 0x1746009831b90be328c57a40999d8a004c42f875b0132006400b801516b6175c538874714e62222145c3b507823b0201fc7450e860f442f4879c802700fc62880131c5e3b143ac8743013317642f281d31c45004e76280130636291a009c0170032005400988730dd20082009c28b10622d6c2eb8013007e178c4168019002e00541458831013217422f1ccc100da23cc6288017003200540228b5b075a298471145d18cda2d6c2eb80130032005c00a8d5902ed0a2e03688f3007e314400b8019002a01145ad806b1c46155400c8017002a008403688f3007e31440358e2303a617645ad85d7002633047628019002e00543f780350dc609445f78af5051616e45db87390c560a7c0d6c1ad0a4515b63af8d28807f00fc7118579007e388c00c856c8b5314dc34f84b4807f006400b8015007e00822d2c0170032005437982510c92209201fccad007e1a6c4398019002e005441286470b4a38bc03688f30a7e00b4395403f85da1694717806d11e614fc5ad85d7002633043b580170032005401f826104ba0d8441680e50b5220c45b5827a8b5314dc77d87228b4b3b1400c8017002a00fc2eb85a5106216a44398a470d16119c17685d104c20d6c1b08cc1105a039436e45d18b4a20c42d48873018a300c47945a9802e006400a80450bae38fc34045a5802e006400a8045007e291c29b869f0b0a12d22b6c015002e21ea257c537095d1556565882c8aa7150432a872a81e715fc550404181ee03cc72f80408aa315b40d18f108a9f0e64191c7610e6d07b619183b516060e1c17a81ef06de0c3413280cb03da3aa22a5cf2d136914f625f86b08a7701b4299c9e50a5b1b8c4f1451791e201b4488450784d60dba27bc6eb16b513ce4e689d90b72272a272cc21130913366098a22898f277c4f486c513c512ce4bb83c1134912c6303863a894b08a4033449d9a862cdc1be447188c2119451a446f885a11ba229cc6906560ca430486051025110e3bb83970f2110fe63d87a08833068c20e420784c2097c1738206854301441b0841905da393452185d7038210fc15782a1055a13dc2c486da887f014417683611c9a290c113820682ef0d84028817704c1107630e806d0c41071e0e38bfa818b01b4062441984560b84130441593ca27cc5fa89d48823151c395440d869e0be4066830e880335940fa88ff0c922e1c58c8ceb060a0e84395879518f632ba1fdc51307ef147c32143b98ae203dc0e943b392de35d44a943ad8a7e330a1c5c3b5039a214a1bcc64916790d8e684833b84de1ada174c13f09450a1e36586cd0f29095e1f8874e84a3006400a8017106509361688a9c83cf2a544eb41d3802a3c6a0cec13f03ba0dca0bbca4303ce08ea0a7ce7f130103ae4d6864f01d5052e50c828713fd047e50c89ff0d22270a082c421084e37ec1588177076103ae4c48c3f12ad03667af89bf018f1a444fd4087870e321a036c0c7010e01b430087671d0501b604386e3010e01b476a875101d617442e780d90de2047c3778104828b1a145ae825c821f27b43af8a02820f046446840eb810e01b476a810701b21bc4075410780da047c06cc08700da3b5430a86170c4e1bc4145406d821e01b475885510b5501b608780870296036428b806c820b334457940eb976a021a036c0eb00da37a414685cf0ba216d406c814b021e021c0638489020a1ba43778af3020e15ec48541078212041c1288e9b10fa243446489f7140626744ec896b136628345b3834f077238ac2f18b07152504267638a1e820f094474d86a0820b043c0a240eb818e162403685cf0ba216d406c814b021e021c07586ef1c8e2bcc19e8051096e1c4c3a78b5f032e154c433407184ae16ca036c0d9010e0eb40a5810f018e03ac2d585af020a33542ab857b1076041c377806d029e06743a7832f06521c2438a8367044a09344258070820f031c08785af010e03ac06c85ab020a33542ab857b026a11b41fb837904ea2e62082c5890aae0ecc06b8e9316c206742b8874f0e261ba460f40d9821e021c7b0814b021e031c04380eb01b2074c2e88de905d20e2c08386ef020a1002083c087018e041c08441d38296043c2d585af1496054428c840081b3043c063808701d6162408480d902a20fd42d9874f04ae1c4c256410988a6054c1d985b281b3043c04380c701d6052c2c483fb1bd20ba42e885b50b12074c200852f096e014406c8e4306c6032c084812c81b30cec06c8b290ede25aa200c01909e50fee2d585af1496054472083b3002e13740228f470a6622da1d9c52f1e0505160a2838b818e15ec755414584a23a6c0a2433d8b120e2a19dc969143e308c26389b082ab308c20040eb8d3203aa087c0870c2a185c76e86170c2a021c0aa844702962e4457a810f0637169c342827b8dd221ca0c9ca13163228020aac6170c2a176404380c702962e447a68c5115ea005c41985a7002e3d1c0228cad0c921b146b388210d3e12c42908737070a07c41cc862d10be06a43b482ed15ed052e378808682930d7c02882e281b33c4c24e40878296036430085c9150228fc04381490822053c3534087829603643008a81018e172451f8d870df616140438e1f1cc61afc0468dc10326066c13d86f30c7a18fc5448a25094a1dac2aa886706360d9c0aa431b8636082c1128a091afa0de2043c14b01b2) (q (ReplayFast.packedGroup 6 0x141a16fc5d31ba618c431982de91e716046344837804e20da0a2c647028922be4578d2c8a7b193c29e4157829a3cd20a3c06d1bc902360a3808c829b053404640fd81fa023206ac0d50119054e0a9808c815b02b4046401d803a055a00dc01b02ad040e00d8102848f253c12389c6916f298c508460b8ed6182a457c7511d3a182e37d860a9157014451848a793d227dc2ed89d891173ca451148339066254a444c9f7136606dc498487f8df60fe400a4089915e0224046487b8ae215dc2bf848489fb13f4211842102f20aac03a487382c605ac315486f86720bcc433c39f17d21cda229c0f908a5217e29f8b2c90a716e4045484b82721e4a41bc59d0b36056c2178a4089072cb450442078906081a419c957078225b2418c0f5152120b651c89ae87eb0fd400946f98df21bec009482b844e2992412c20f18e920864ed853f13d5206604a80930e0d0326064808c9023325c4b0480587d610923f8cd2713bd1fbe470889d01091fa6284826f0faa201404285f51b4d1f0e0e6876d08511ece378860a8f4f0fac38dc6ef00250fde1fb871b07ee24d43d389410f6624e44a18cbb129d1ece1fb8943186630d41ed8331126a0d3c48a8c5b127e1e9c4a08e1301b62fd23d3c3f7128601b44a88c33186a24d4077893907b60cc41a7891518b624fc2f2806d0e8625423cdc9490d8a25121fbc935069e30d4619833107ee1db44a542c185820c9a1fbc94b122a07343a6879b0b0e374c175842707ca004c29883f68f3707343a6879b00260f9407a8423084e0aa43d3858b116604a40bd8e1307611e9e0e68c471c291e6e0e685310edf161c322474d85ca393a305cacf1146182a38dc9430ebe253a221c023102a110c1894719826e0dc2305c60b00251c564ad8c390bca1836036896c83db182c0f6454b8a3e10720f6c60d002501c634d86e1045a07b419780db0d0211742d280ff0336068c4ed85650a7e01c20f6c54b0e120d6c4da8a2112da08b434d86811e163c745d081ed133d01c603889ea83db0cc40f64709845a1a6c79e454b8d3608b434084750b4a007c3708a0512da1c244da854b14411c4e1af8e388e1308b434d82ed06b6081c1f2808f00aa379c5ba454b942e0ffc2a58a228907007c24147038fae029a069c119023602bc06946dd8dca1b6e3738012832f065c0ca832e88971de4225877a8d7f0d6c55846bd87da36f235dc3b51761186e30d80128d5710ec39b873915ae1b447004381850a0e02353c76d11151a863288c64806b0fac1f480348c4f11d4310c4550959090e30482428c3b11fc30bc56f0c0a18562b985510add18460ca863c8baf147c78845d187be004a048ca2113ae06c44f3408f8d360bb412d408d811a024404780128b531b8474e45a79bf60f7c21245a58dda1bac009455b92a624d410a8b9c8aab3a5451542c58846109c1628d1e8683162c02885a8863707d400380230616059c54f4199936a01b44d2417580a231a407c8b35033205d2128c6ab0b3507c601c803b014a2262022c361152d005637c80139d8a2bd40098f5b195a005412885a700431a4c77840198d961cd200bc30f0616059c14f8d92802b01144398019002e00543708020808b006400a8017008a22242eb81f1076a3b820f8c02d1c5e00d418d40e980923c82022cec5006a217c0168bbd1c5d00d600b8019002a21fc0f8803505e632b201acec500263d6c346802d1c5e1d4c0f882150aaa0d040748019002e005440887ef006a1cac7618d6d0ca619441e8855b0f4201143be45558e86142c33c40459c46004c7ad8ec50032005400b821506820c840228b5b01ba15522adcd6d1a9a32643d043bf8e4e0be4475867483e3006400a8017111203a476280131eb600b4717875310221fbc5ad85d7195a0d342ad8727077e20640f88e1100ae38145608c5915f235d4186815b1b29156e61f8819077f0f6c19743898e4a1a3459f40e98e4a3b140098f5b0d1a00b471787530032005c00a88110fde03a47118c990a8615041c485f90ab63b7a1c4c02d1d8a38bc145c7530e85074e2c28d4681d33b140168e2f0ea6005c00c801516a23b5a016cec516b6006400b801500da23cc412802d0a7e388c5448c5115ea00842b686e304a100b600c8017002a2094323872b005a32b2026c21506821a3433a872706420c740c686510cf233c45b680e501d223dc3bb804d19d1004e2d381d3051638bc03688f30026217c7628019002e005457a8cad0ec220443f78035069200b414a8afd073228e47a185bd06162f343ca827b83ea31ec39541d39d8a2bd41458e2f04f6388c036801310be005c00c8015008a2d6c5448acb18a222ac0e9882d0bb22d9a13dc019002e005443f828b1c5e01b4479853f076a004c42f823d1d8a006400b8015006a2d6c2eb876104f6206464683891b220cb4656833106be33dc016882d053a1cac64885a50eea21ca13dc01310be0a2c717806d11e614fc00c8017002a2e241de83bf0ba20944656802d148e298c13d45d18026217c762828b1c5e2e2419f806d11e6005c00c8015102200d437988730bda1e742e846018b7a168427187348ba3005400b80191d8a004c42f828b1c5e01b44798cad0ec220443f78ae7005a0e6451c85bf0b7a0c2c14e87908517004c42f8019002e00545ad85d7051617422f1c53f0bde1edc2b084350989) (ReplayFast.packedGroup 6 0x21461a68c22903f0f8c1f28012900b3b344b047ef92561b1449346158c0a371a00ec01d0336006a00ece6d0336007229cc76b15d509d60e28804837b1bc40f641859b621d0a054caa9064d010e0c181bc807f02a44c5899b10a2238444e899d12aa264c348803f132a010c3128275133e26643a98401132e18540ac83a110ee1ce42da85bf131e0ddc0c2848517aa14e2351c1f50ccd18564c9803f132a191c4cd899d04ea267c3a980a913161a444aa889d11c221446998a75041226640218625080228d44cb450b86720bcc6b644f585e60ce4229c3a117ba1ce213ac04314ba01b44c78043132600fc4ca8647133602a44c5869112aa0bcc395853f131a15e43038b4b0add010e4c9803f132a191c4cd80a913161a444aa899d10a2238444e89910086362419c82f30a4a37b45f3879104ea267c036898f0ada265c371899884eb18546b684f4807f00fc52a899e807f00fc4c9899d13361d4c5c38a46807f266c4c98955133a2144470889d08a6263c036899f0ea634cc13a862517ce1704021879106720bcc6b6803e89eb2a943ce427593362674229898f00da267c3a9827488a726744cd85b91322114c3b087531312289c4cf4453933a16e44cd82758152262c4c9869112aa2144470889d149502a628580a90fde2652054c9550a1602a449c869f133102a6285866d018a263c27a899b069a207c18a80430c4a1a8c054899f18aa114c13a873d8bea1cf2229c989133a266c285868309ea0d343518993047a318433680c5131e207c18a80430152267c62a885111c2227446f8ef1132e1614435898d08a6246c0e88209146b05fc36e46a38a1608f433686a2903f266c4b782151cae264a3f7c699133113d64cd899d1b1226643b08753131213d44cf450b9336142c3f7899f133a36244cc8761131213d645186ef09e91fbe2858a791335142e4aa850b1339185638f8e568a1718544ca899b1326142c51f862514ce267c4c6885111c2227464c8ad7146a262420d8349107a1ce435587ef0f0a09d43ee881f087617146998d02946b28fc2c28615132a266c4c986850c4a299c4cc8537133e2144470889d0eda10044cb86dd0e86071451a4a679326142c4c6806d131e14fc51f8615132a191c4aa8b3d14bb2664054c767015128fe285898d0c2a26542448043062a29744cf806d131e14fc4c9864708da1caa285c615132a122451f899f0a1629764c9899b13221d64021885111c222744ce843b15ae2f8c5528a330f0a20342938a5d0ef6170c7a74a5d933a266c3ac8d3312a9142e30a8995147e267c2bf850b062a29745338dcd167617642b880db08da380a53dc1cd0eda0112533c99d0c2a265451f89551336264c342857f0c4a267c42888e1113a1d4c4cc876d0a6e10044cb86dd038a299a285c99d0c2a26544cd896f13261a143238a7b07fe189451f899f10a2238444e875313322b5c4aa8401132e1b743a187450ce605fc28587ea88a70d742294a7b933218544ca8a3f133e37345a8857f0c2a26544cd856f0ae2117407f8a7b0d0a264a53dcb4f0dba265a51fc57b14f6181c2b78571147e2d7a53dc57b162a01b44c7899b1322293c4ce85b913261ce44cc841b0ed200d42b68b931ca1293e6c4899a8c2b2664527847b0dd615ec30a4a4f933629544cf8a4f14f31d4c4ce4a5d93360ce44aa4a4f93322974527876d0b4a14dc0e2899d0b0a311c32185b51ba6069439c82eb15dd29764c8898d14aa267c449899c94ab1ba44cc4a278dfe289a527c99b131226744c9841b13322c6c370899694971004523c9970dc2266251fc767133128d62ec8642946306343a34a2b83962d82338c7270ce20c82514c1cd06ba109a513c6fd1146373a4e1c22d065d1c0e1f3835b084115562bc863e88c71a4446742758d1a08f44aa88e1113a264c63086471c162d14333879d09da205c42888e1113a26741cc88d70d560c4c0b485c4845f0594381420988762b5c3c941b987861d12054c04312de1bc40f6874f07f21bbc6e74043933626744c8896f1b1206e42da85b90b82170c4c7806d133e270c0548043164a2632054c06d1b56267a021cd8900da267c4c9804301522d4437b8275132d02a6054860f0c26373a054c5ab0b5e02a428c8dce815303fc2bb8ba908fe3a42021c8e110a236244c9895500da2644699877b0fb2267c44e899515ae289c02180a91b9e05fc65040a980da267c470889d0a0215ac5194043932626543238d8912aa26446998097012608bc193832f008608f41ad80a91311010e2d78b6100de01b42aa82091b0e010c07e422f845e08a42314a2780da2d444cf49c392de26444ce81b90b72263c036899f123628ac6c487428373264c4aa899d1b1226444b7885111c222744e1891b144e267c57e8989133228a44ca8e3112721a4c39c839f0742329c3bd87bf037218ac515c5d90bca31ac4c641b9830606e2514cafd08762f9c6998ad7104617ac0c1862a944f25546c48afd131226645cd835d07ce386c19349c3932626746c48991170e265c4cc89c318e61b8c4cf49c3933a26446c489550e6a264c5c388e11a661b3c4288be70ef626644cb889d0a76267c62589c314662b5c3708994938717ac6bc417586be160c0ba487f90fe1bec483c1ed0e9d18ce64a86650cc607d4225463183160644666450785f61df43bc87a11caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d618f87ef0422003c5c784cd0e320614465876d0a2a1b0c56782b50e861d140c88a8f0aca20120eac4f503a91aae29b8db883ab1abc0e581c511960bb4266831f0eda18941088719001e2e3c56285150e2e14d429b853100ea289c02a8013051a201406382b51e8206143f8890113fa07541c283a10842291c1ad850b09c90756108800f171e133438c81851e822b144658997018a131c35581d50cf9265e17682cf04ba09840f7835b108613920eac4cd04221c6456286ab07a60f3c272870906b607523f8c6c50e861d145a788f91506064469785fb0ec716fc5f24719801e2b2a38bc8cb05da13343b68211001e14543618723018a1d0c26385f3046a17d43a2891b15de18ec2da8739070a10841ad84e5100a0f441d08a8e8d5f232c176876d042213d42128427070a0d6c27286af02821902357c211099a232c29a8dfb14761c2227ac3b5099a08443a2431f91961db410881cd063e2b3427a84c905d616d4357871715f61c1238bc00f0422232c36186a50e722b3c1c282d108491abe465876d063e13242c38d190a6216d427a82eb04221bc40098afb04e90c7e46581bd0bb20844172c74309990846465875118461d4c52e84cd04220bac17281ed063e1fbc27acdd309910c7e27a8a2718461d4c2668a5d11960844169800f063e37d4428879b100a1d4402488e3049207ec4fd867f842a2af227acc230ea6133452e88cb04220b940f682eb0ea210e629b85851ba618ea108cc23001e0c7c3a984cd14ba1d4446586c30dde1bc40f68013038a084432187230b0a1a92108cc2314ba232c0078753099a1bc4377801307d6201403684c7171e039c38482f504210c7e6118753099a232c37888cb184629743a984cd05da1bbc402806d098e1d440078b8f002607141f5842706b6139417982118e5614fc695891a801f003c61142079e2a1d84103400f832a003c46586e9099a215c52c400f801e295446586e9099a2be40ca84e50ea605fc28a874314b217a41e88a8f17ce2012007c8cb0dd2133457c800f032a13940e288cb0eda1d4c3618a3b0e861c242ec80e70c820836550872281cf07143b687170a6a169a007c8cb0b4a08442ec819509ca083403684cd0ea6039c3a283cb001e1c22108c20d00da0a2c266420d91962aac145867f041a004c0bf84c71196065427285150dd213343a985f31b4a13d2106c6eb1195039e46580e707be1692073c3b511961a6c3cd88510cfe0654272870905f608340738c2f04221d8c4fe86d1076a145403683eb098e004c2808ee507261c62073c9fd0da221c438483b509ca14540bf83fd00da131c09c808305f60dc41ba8c2f063e1ccc1c981e101ce063c2cf859d087232f2106c4e50e120bec1da85151b56133403683eb098e004c280820d02720c7c1b88375031e1ccc357859e841b1b1447c8869116a1b3417d8c67185e08441068a7917ee0e4c1b8476394b2133227ac4f5151d1c264cb86c5132519fe37688ca89eb13d440245658742033c39c816515a9145636786cb13f911d628d85150b55081e2dc8afd1009074e30286090025065646585a5032a246c07f81d314aa18242bb88cb0dd2133461185a5032a246c07f867f0ac9074e46586e9099a308c3a985a5032a246c07f8bc3098e2a1433f8a730e89065646586e9099a15642d281950912308c3a987f10d8a224c3a2886b0e8629541da84c70bb22bdc4cb81d31dde1a6c116871306b6015410341d398461d4c579879a832b232c3758a27032a232c37484cd15ea246c61181d30fde12d423a8a54896b1d4c592447591961a6429b858b0c4d074e46584750d321ba42668af512361c2408580531126074c52a4195944e2c4c384819500a6232c34c8c2303a62bd4549891a846b1d4c43541959196065458b869916561c24402876306520cbc1ae82351e2a308c0098761162a14dc2c581c3096a049c72385b50c7a067c0644b159e2a1d8452a8afd0b72131c06a8e9101911d8e57a891b11960ed440f8b151e2a29543b185a507f22ab42664b178d322cac58b832f046a055c0094b1787de169258ac8cb1846162c29b85a507de3c543b081c3034a0fe431e85b51e112c4e5138c23032a232c374867f099a15966d5832e832b2bd448d8b1308ba11e423a80db0aca14fc263856700da17642668a67119614dc29f84c70b0a172431e81951cbe39b45404b1395ea246c38488cb15f203d402986e9099a2c4c52a8a671a9d2c4e34c81d295f316944654af5919629ac07f85a48e131c2471e891a8e13232c37484cd0b4a05fc384835b1e2a308c3b0880506be1fbc57e84ef0e8a1d0c1da83c30bee270c54780db16211fc6244875311961d143a183b50bb21fc47358af71dee2bd43b681c5128a01141ad822d00aa393257bc1511a863acc2d74af58ea6264c579c05710092bbe2638bc30af22952063cf5f018d2bae309860f00252b3e6008706959727ec3628a06957b1ecc2724a9391962a4c555c6e909992a861758dd2953f15cc2b780f70bad2a6e3768012808311fc2408040952f0d244024a5594aa27b2549ca6705152a3e53c89fd0da23b9253cc6cd0d8a3b8a533c5590bca29547354a5d821e1d7c52ac6c513e1292e2c58c46948f1b1436889010412281a51fc5f91b69246e4e986c5139d214648d879b10a22012513c9c10d8a26f248dc94f12d6) (ReplayFast.packedGroup 6 0x4a0dbc3f50e9d06ce0418c22835b084454440838106073c00784cd00da131c0d98a270e32145446581b714aa14dc3b38585035a16d431d84b103da246c15a85ed151e038e29f85f101c6158a041c1b3144e1fbc2c480831e2a1d8400784cd0366289c46581d514aa14dc3b3880515fa16d40de863a83ab020c78a800f099a01b426385b9172e20120dbc00f099a01b426385b901063c545b385e1001e133403684c70b72073c0418f150ec206cc562851506aa06dc5b385dd151e01e43178d831a0d073e00784cd00da131c0418f150ec22ae2007c0831e2a1d840d98a270e32003c5c788cb039e1a0c062869f030a131c3cd873d157210420e7c0831e2a1d8438c800f171e073c3cd8df503aa061420883c514b1075600781cf1bea06cc51388cb040e295429b80831e2a1d8438c8b8f073a1ce42da85bf0b0a131c3a186730bb211742d58eb10959073e0ea81ce840f020c78a87610372145455289031e962a3a0e7c71901063c543b081b9001e2e3c5628515045e1a144fe88f90d9a1d143a18b71078a073c3c88a8f1a5e1f3c2848a510cf5073e0d98a271196020c78a8515158a1c64117868513fa1b3445a88f90ec206e43a18e1914aa14dc2ec839d0e7216d42df85850c7a131c5408207039d08be11e880501063c543b0800f171e1c640c28f41037214541cc8afd1926328c1e28a8f0f3a017c117431988e61882172c6051c8509fe304890a840f020c78a8761119606cc5138bff0e7e020c007874510ae052428e8706836706cc26680831e2a081c124c3c51945081e38c80831e2a308c3b081b3099a06e4244800f018e2e3c53a8f4104fe156428a8a8f00b20e7439c85bf0b8617ec3a141b38912003c61180c70e322e3c12488cb040e29543b38489001e308c06380831e2a1d8438c8b8f0a2a06cc1aa8de1049a1bbc1da80131e8619cc33a817f07f21194547821b09c906ce1038a550c0e232c3b387ef0366160444d420780da131c6118083040d0b4e1e28ee884ff12240078c23018e1c645c782499506246a108cb5f0add07560418a971e2906b60418f150ec21ce40418f1507322012041cc23006b06b42ec8083001e2e3c38c80351ebe289c5418673123611740d9c7ef0afa15ba0d6c0830fde1c6401a8f5f001e2e3c46581ad04921b14378827f0ce606042be8bd8835b1c6401a8f5f144e003c5c78a7504221c6401a8f5f03aa29545138b81099a0b4c0078b8f1e822b1452380830fde084438c803503aa2954513874717c60ed40c684e5174e0d7462d891a8107084417284cd0e86084438c80351ebe075452a8a2701060b942668ad70d8a06b4480800f171e3d041ff8ac50bd6291c2e181b319fa1ce431781671e8219cc3a2848d0fd60d0c08d42e581061b14124c21103aa01b45d5873911961da41248ee709e106b638c800f171e29d2041c00f171e1c6401a8f5f0422075452a8a271e822b144fe86cd05a6133403684c70b721ce417281ad0106177429142e593fa084438c80351ebe075452a8a2705a6133403684c70b721ce41c288cb0ed238245f7879b09ca0bb438141ad93fa084438c80351ebe075452a8a2705a6133403684c70b721ce4366800f171e3d0456282e5035a18aa172c21103aa295401a8a270e323d7c16984cd0a2a01b426388cb0ed217642f08ee7151e33f438442d393fa1b3447c8719001e2e3c562851514ea30545a787430e8a2f0c15f84611a5e236c67e8df6806b075452a82110e32003c5c78489006a133416982e50d0a27f445a88f9154a1d0c3a285df0bd60c643f7836d057e0af433d87fb0d710db628a8a8f0f3a170c6b5431983aa295401a84cd0e320b9434289fd04221d0c2f58aa5001e37d434182d3123614544658319100a13945f38d6f14f10cf606a812e863f11cc22a833c8633160c028814916720704634851100250b9601a84cd0912075452a821107fe1c640078b8f158a14547a08aa505ca27f447c86cd0e8630543a28b4f0bd60afc697878519fa1ffc18c87ea85cb075452a8035099a084438c8aa509122b1428a86c50da2240417281830412170c0b1873885cb2b5c55282e50bd608243ce85c310123d42172cb811a0e18b2169c1d5006a133453382110e8502e62ed85b9017100d646582490dde232c3b48719006a1d3a124c5d903aa295403684c70b72232c108800f171e2b1428a86f10302246c05cc739053e02e20c0c6190c3502e629f856310e618ac665872b0b3a060405c879106da39120eac8cb03aa06f410881d50bb20b920eac8cb0eda084438c800f171e07543788439144e3d7c12486ef0026071413a83850e722a0c2da85551235092638c84391ebe0c7c3f78a27119607543b682d305da1e6c42880490cfe092221cc1d511961db4108853709ea0bac21c44f58de21db43778013038a367413a41db8eda0bb435541d591961db410883ff0e32003c5c786c3099a07543cd8df51e8206140ed8a270a6e15941758723018a1d0c3a28675167e131c27a8213082201642df8cfb0fd5159646581d503b6289c3b6843889eb06443a24411801e2e3c38c8f41158a14545478a471c1227f20edc00f1bea08444288b8f099a1c640c28f410f360c7c3f7862507fe2b1428a848900921a9427a82d311c609240ed821504261d0c3a28a830ce60644547805908e217ec3f583010821)) (q (ReplayFast.packedGroup 6 0x1ed62cb8cae8f530bb440f8427020a07140ed801300aa0b8a3bfc6830c361a6c6b289e71416284c323872b0a7e1b144eb472d84f6024462b84a7047a0c5417a838f17160c44065870907fe3a2c085829306b20ed43f08ac10f56056c65247099d16315c3a88331069a0d3c3a983f71d9224cc1768c7d052607343e1881f0df6186c34d8821140a2adc50746fb9802147c032885a8caf35d417a872b00ae1ab4792441d869a0fdc19c897912e229ec48c429385da04463b68a2881230bd41c783110e7205a46ba84ef0d86129c0138b8b04f607640d98657016a0a4c068834f066e0d1c088834b118a2884500898313622534699809906e2312420e858f185a0244362c5790d8309fc36e441d954a32ba04cc7830f7616d409a8597195e04fc4f3862502fe0ddc2d78b850fe6107404c80fd11a50a4e1c787391aea13bc13d81d905ea1ea43d787b50f0634cc1498cc9140a0dcc1e78597027d195e17a838f06221ce40b48d7509de009c5c581d90e56195c1a780cd118a28046ad8e268caf0bd43958d7503661aa41c783110e7205a427784a7004e076432b88b517e60a4c370837313f602c432986510efd195e1c7873902d235d4277802703b20bd46998656894f0bd41c78311004e2e2c13d81d91d3a28646ba8739069e13bc0b481b3094e1aa432bc7830f321ebc3ea84108a27189465743eb871e1ce42df8d7509de076417a86c10cad0b1668e8f2484f70bd413683eb058a3ab42898c9b14de0e3c39c8ccf03b235d42778a5f053a018c41487950c4a32bc46089af050e09ec369465789361caa289c3eb14310b161f582c51431005637d8014858b09b428982c5002b228c00a42c587d60b14508451387d60b1437d8a10858b09b43b583eb06d2195c198834d06720d3c4a58981125a0f9c0e68a29058a108c6d682e71b960ec40f6801302fb05f428986408caf01b41f5838f13ca21d40ec8a5f0cae1cec2de85bf0d8a1e540fe89fe8d8b0fac03689e510ea230417a86c119061caa32bc3eb0d5239ca143c1d9071e35d439c85bf0cae0a1a355c6ab1ae9195e27781d9071e0bd432b86c10e550fae1f587088d571aa40d946578cae1b3436241ad8c0e15e40d641058842396408241cf8de21bbc0e7885a87d709b403682f50d561ba41f586af0dde2a240ea8de087d71bbc37880130dd21aac136806d05ea1d843f781d507d626ac5318a890e591fbe136879b8de21d9c483472d8e2e14fc4d146af8d5e279a38bc9e70ec22692283c8c510f2279c4c18a0b18ce04e409d8bf70a0e1b2c29e46ab8d561b8c509876113591aae136806d03b20e3c17a86ab0366278c45e887113fa1c5c39d8a5f0b7a16fc0fe87950d821ba453e46ab8d5609b238bc76714261c5c1a781cd12551c5e509834d06720d3c1fb897f12560f9c022426d8e2e09b44f6426b90f223140ec8f25158209ac09b884a8e2f01b438b87190ebe3b546ec875105ea1fbc50986ef0e591abe4eb86af14151cb66ae874f0dd2282c3788c2b0d5e275a38cc9e70ebe2772362cc670d5a1c62360c59718f607746e8426d80da1b0413689e713ba1d7c384426d80da1b041c7826d0b721b1439d426d8e2e01b41c789f50f361cec13681fd17161cb447f8a5b17561bcc6bb426d871e1e6c39d85bd0b7e2194458806d03b20bd43ca87ef17561924395859518f609b435b47ef80da1b8c360479b80da1b14360471997ee0dca38bc06d0d821c266ba86c58dc606ca13dc38f05ea0d245818bcd04f51b061c78d2d0e7230b44f986a513c91abe29f8a62894f34cc4ff449b853a38a40ef424d91ae0eec560815f14a613bc3ab82f511de1cac31285970b89080e0ef88c1094e27520ecc90900ba016403c807b00b601dc77180a1013e0e3c17a824d03b223941a4840a83b3017402c807900f6016c03b8ee305ea09346ba8905071e1ce42da80830d8618dc46a81d911ea16e447885170dba23d404f80a3071e335c268820311da1794316420381260da457582030b5e01bc09a8b61175a11d446e41d98b6a221403d807900ee017441c805900b60da431281db11d21aac34889110dba1b840e288e70c8e1cac35788f10b8a0ddc301849b102e2a044768e9103b21fda357ca830b2e23b45d6857904fe2372126c07b00f201dc02e805900b61d443a987610ebe244428b88e511ea241445186ab1dca1924395853f11da09343778b5b15111aae45186dc8d4b1d7c53b467f869a0ce41a788d511ba234417683e71451077e32e81de8cf701b44564433886210ca317c4ed09d61cea310c26d1bf9186e34d80c48c331e0c3ca87bb0efa10bc3d245f19e1e3bfc194456582c6059c08d42ad803e15920bdc2ad02f601d223ac35b11a60ca4575881f08ea15da2b2c6c10a32136a1f6c37b07de0fb400941ab878a06ac71a449b8bfa15e42e4863d0aca17f454085c90af22f545518e7b02022d8424d80d70aad15962fe8a810b9215e413f856f1cf63a4c2aac49b0aad148e3708a0e8a2b0e7c67a8d3a89eb2d1c635851b103e316a160c58705822752278c69d15bd0b0607c827f18d6234c302801285530f9c1ae81cd1452108c15482c089631cf462a879c8873335424e41998bb617940cc441181a2001c58f43f588ce2e921b6c46713410d0e4b6822f90661d12108c1ed036d081e2df879483ab0b4476841cf838a) (ReplayFast.packedGroup 6 0x35d41c7873909de0a740ec807f000601f43c187e30f5e042c1ff82f50796015c24d83590ff901f650c838f05ea0da40ac85c302be333c4fa837106621db40e683b51791000e03f83ff01220e3c17a87531aea1ce404c80030b86057c66782d106e2374419883f7076a0774176841d022222c462d89cd01fa27b2001c7531aea0e3c39c84ef01220a7401481d905ea1e0c3ca87990f761f1c3ea810511de08f424d872b0006081c002800703ba0dbc1b983cf027d00160488d75053a0e3c39c84ef03b200a43cc87d50f2a1f1c3c187bb05ea080458c84a3017e04fc04081890589000e001807d000a22c410086a516320ba2082c7530c4a0b4417740998ea601fc4608d1b040e02644f988c106d228f46ba838f0e7213bc048829d0052076417a8caf02d2057c16e8dd1058207744ff80fd853a00a458c865d09461cac3ea85430a821e0204cc7531a36230410389e506d228f46ba838f0e7213bc2da8091053a01fc085802903b20bd45f387830f2a1e643c887af0f8e1f544ff81f51632080c20882dd01f211d203fc091005209ec0ec838f05ea01fc74e8a19118224b468d8d750e72081c1a78bdf19220a7427787830f2a0414657407f871e01fc73e809911de08f407e81a114ee22c410341a1871e39f439c88ef047a35d42778091053a00a40ec82f5124627741a78bdf19221e0c3ca8105820a1eec3e38b1904022f840ce40fd80fe39f46ba81b30d52163c04c88ef047a0e3c39c84ef01220a7401481d905ea03f448c830d199e1e0c3cc849b0f5e1f543958411016a041207ec07f1cfa35d4361838f0e7216d40d983770d520264477861b0b1e0bb42778091053a00a40f781d905ea0d6c12d8225015a04144468925124e2f9c0fa865d0f2a1df43958541124203f423a41059aea0e3c39c84ef01220a7401481d905ea0d3c5ef87830f3232bc5f987bb0faa07d42518be1027d026603f8e7d1aea0e3c39c84ef0b6a024414e86c3005207bc13d81d905ea30b44fa858f02522f9c3cc87d5020a253424d82ed0e5606844c1835b04b608945008c2303ea2c641bb84a3015a02620d0c091005235d41c7873909de0a740ec87830f760da45d680bf027e18c44634105847a3baa03fc31103420c44497807f020a0da44a6850113060cdc21f45018eda0d6c3d4443f862224bc1c782f519222f7c462807f020a1894048802903b2260c5d683cb1e4a0774147843f0e7614043ca8caf0f8e1df42cb82010c961caa280c38f05ea0764048810500fe0c444978bdf1922260c5d683cb1e4a0774147843f0e7604d42de89e70a021ee46d1813e8a03231401487c70efa0804325872b150215042fe89d6887f253417688c503de1b0c0ed805504ba243c0bf843f094f00a43c1879509361eec3be872b0a8a04fa188c07f020a18941c783690ea61ce41688311079b333c17743118eda0cc448c87a907ed0bbe17a81d9012200a41c787391aea13bc24d872b053a1e643ea8625195e081c2cb80050d56128a168c0910ea635d414e838f0e7213bc01481d90c6e015c1a68ac1199e2fcc3da865680ff1894177875300fe015c3a2407f8ea601fc4468915040e186c4914207812235d414e838f0e7213bc01481d907d6081a03fc0910ea635d414e838f0e7213bc01481d905ea0d3c5ef82d1195e1e5403f83ea85df1a0c048802903b20e3c17a88c50252279c0d0894d0d3e1a6c50089c5141607f40fa86a10c8e1cac2928c7b17ee1f4c3ca84a30b7e2c720d0ccdd012104163128091071e140408282ef03421cec18889e70253186c0944311918a024401481d9071e0bd42df85bd04d60dc46e8828f189109ae462809105ea165c09d8cdd129a1a6c5008a0b03fa3c9a0d0c1050c4a0bbc18888c50a02025439781a113ce0f3409b826b087f1b3c50043cd812200a40ec838f05ea0dc46e88741079e0f340ee843f0b3909ae048829d118a00a40ec826a862323142808095012200a40ec838f1aea1ce4277829d0342279c2df826b989209ac3b742ef8a02024401481d9071e1d4c6ba873909de0a740d082d1111a248c14385bf17e61e540fd83ea85a302443a98d75053a0e3c39c84ef0d0600a40ec82f5069e2f7c6578593079e015c62483cd09363d04448869b11cd068606286f50365041608287531aea1b940d94105925e14c404a876d012207641c782f5020a260c5d683cb066e04d479281dd051e0684500889f129a0bb428c87230d861b942d2873b142616d42d68506834324bc2ec85ff0c0a279c5a489d6820b07bc082812999ba2532082c76d05da0d6c131851f04b6015411686e505ca3a0c3578a12812309ec17a838f17160c4406584a701221c247458c570ea20cc41b4810513060cd419b894d125e0bb40e684271c5a04a40d082ee825324bc0e682ed084e0b44009410585ea09ec1c78b8b0622032c25380910e1228047458c570ea20cc4082894d069624bc0e6874d025203d4009872d0d0635943b7c6dd142504a6094812d0b1622ca396c27b05ea0e3c18880cb01223a2c62b8b8b094e1c245008105129a0d2c4978751066214c413482eb1ba607343b74269839a1bec3e1410584f60bd41c78b8b0622032c25380910e123a2c3128c570ea2009c19881d906d20bb4396892f019e1dfc3d48c010d8604143728ae30e7619a41da8a130e5618bc7928ac104d2))) (q (q (ReplayFast.packedGroup 6 0x76c17686ef0026071413a80650c8104d60d088e503ba067428b88f5026a24320cec0e111ba0f040ce41dd91ca077448242038ece1bc4377821083bb038446e81290142027c20481d9876a0f043cd89108343241404c88d5027223440d088e10cda04a404e809f1e56026446a813911a2027c05181d911ea18b403485d919a623b20ecc09911aa1a7c3b6853711a201a4476857f158e377448883190e86176443d413985da04e20d0c90d000623620cec1291ec504e61b08912811b023403a406981c22374094809d013e01a2070c13911ca236409480e10272057e472876112190386070890c82771d7c486413982be244409c88f511b206741ed813a833b026446a835b121a06743b68904833b026446a8753120a0bb42108427070a071439b86dd001d057e09c88f50132235446c876b094a07b4773813b91c2000c4864139921a026446a835b11b204a404e809f120a04e446881d911c2114408c41398ebe027c0518139122204ec31641458bb6179428b4129825223941a488d882532414094890c827f06042a5412991b20ce446e834f11a204a447a875f0272244409d812911ea1d7c620413b8bb21794671413981322354176873f0ed21c0c28b838514ed04d63af85b9199504a609488dd06722362094c12911a20d3c46c4129920a04a419888d90692239404c88d500f601e403b805d00b2016c176876d14f61f0c33f83b507b6207c1c2891111c209a417a869b0c363b8c47388f10c8e30fc1b885990e8d04a646c834911ca1d44482867f1222041e3a9890c820b036c08340e18732324a04cc05b00ba01dc03c807b00b23b8c48486931a2902460d9873480ff1b84482407d8ba611642ab406981ca0462022c0a1013e0edc2014007838a1b72002c46701ca0cdc0528b0f08be0fd403485e6800709ec0018a21000a32c44a8400584f608f4022800500fe315c1774005808a08f413d80031442024401481d9071e0bd44fc8e8b0d4a35d439c829d09de1e0c24d87bb0e5601f4002800703ba0fca03fc27b000628741768045144202440ec82f50eda01fc198834f1d9224cc149881f076a09a47928ac10c36077414789eb0276041203fc27b0006281413d8003071e02440f78a1d05ea0c3403f80b10eda0bb402281d903fa07d4082809912660d8453d826904b60ed440f820b063a261a04cc2f503b209ec0488003143a01140fa838f061a01fc05881fd020a07bc510813513921db4176823d119a00a4085805504c609741ad820b130e029418e809901c20f1c4ed81390af204a439d81c50c1236da09ac0cb03b61b0c39d85b50b0a28142ab8e67088e16946f58a0e80ff0e3c17a830d0196011413d8003143a288404881d906e237441da81dd057a0a3c53d8933192201fc0e28105026a076c2c286c30b4a281439d8a0f0b6a37ac09bc4470aad04d60e283b514f60bb401481ef13920154131825d06b6261c1e4809913b615e450281298416233434880a501b604a45078227045638942b9412988e22aca082c23d119a00a4341861b0d3e1a6c4f58a050252272203fca7b126632443b682ed047a23340148427084a0d6c4c3807f13d604444e481050d061a6c5028129941e1dd435085251481041608882ed03de041404c89da8223076c03280fc820b15e408281db00ca311a082c76d05da015412e81050b6a1cec5028a21028a148c0d941058af218fc1678d8c80ff1db4176861b0b921bec03f80fd0132276c2fe85790e3903f62c28c46813324cc07281ef00aa097410580a480ff1724499876d05da07bc0ed805504ba082c48786030c7e15e464789da808b09ec0018a1d071e0bd4022875118ae3a2c176807f061a2c1c0ad893307160dc203fc27b000628740228c5705da3a2c3a88a2106620d3c764893305260ed440f8ac104d204dc30d89ea808b09ec0018a1d14420e3c17a873919fa057c66789f906e20d3c6a08ec9076a0a4c499400380fe01141c7827b0006315c39c8e11186a23bc16883cc80ff01141c7827b0006315c39c8d7501220bd41b4823d00fe057c66783711ba20cc41a7833306920ed40ee891d1142316c4d180fd1ded01fe13d800318ae35d41c7873909de024414e802903b20bd43c1849b0f761cac03e83cf077622841038005000e067203ec38f0e7202447928ac103ba165c002404584f6000c62b8d75071e1ce42778091053a00a40ec82f513620eec7928ac103ba057c3cc8783104e2074022872b0b2e001411e824c808b0a7432e86ad0da5000e13d807f000601f43a88e8b0132280450c81cd129a01141da8ac1026a0d84176809103de0444082813713ce04a4134825b102606945404111876a2b0450c82f5017e2b8c3954105812228640e6894d008a0ed4792828f03ba2b0413d88c503b20e3c17a8369020a04440bf81a502721cec2da84c882731b3c2534111839a253402282cd06c20bb440983fd04d20c941298587026104164a68361012207bc50c82ed118a07641c782f51226096c04789c50d0604a450589e70eea04e41358525094e1cea04cc0910006337203ec003118a01fc048802903b20e3c6ba8739053a13bc03e80991e4a0774082823d03f62fcc04880291aea0e3c39c84ef053a076413d82870a263baa082cd75071e1ce42778091053a00a40ec8795118a0bd424d83eb000a1caa04cc0910052) (ReplayFast.packedGroup 6 0xb3602280351c310b2602280351e410b1601a8d5a858300d40228c80851f01146f94287806a01143db4285806a31ea13dc04511b509ae02288f684a700d464a424d806a01146634211808a00d46244207808a32ba102c035008a208a0f8c0351989076601a80451969003601a800c833b00d43bc4199808a00d44004195806a0114629415f806a1df20a2c0350eed050e01a8045146504ee01a80450f4104d602280350f3904b601a80450f0904a601a80450f2d021601a8045010904760228782823701143cc4063808a018a08bc0450f290446022877a820f01143c84105808a23aa079c045149903864d38199134502863478a82813f147c31140998a9a31bc4a2407993de1284505405b8d3e12b201dc1c101ee04b201cc6ef00b500de0e68a4a806b00d41988079006e2284462803b117222541a683391122226434e822d175d00d601c88c9006e2284462803b117200d437088c0807300ec45c8079013222a45bc85d9118a232401c88b10ebe2edc456806d0e86233204cc039013222c201cc09f112200e444a409f918201e42c28037114200ec45c82ed0eda020e29b85a5038a044403dc2c90c8501e644a88c9006e228401d88b900f6224403c88c1006e228403d8891007622e446283391c62226203dc8c5069a229434b8d1680f3000c44e802f03e1016e3788012807b020c5db4039916a23143498d16806f2254462803711320cfc0f84037807222a401b88cd00da01e201cc037119a231401c88b1007a22341aa807a807b00ec45c857d0dfe016a01cc037119a00ec45c8e37151100de01b8891118a0d4c45a86931a2e225201bc8c5116a027c4528691007622e401b888d06be02845484037912a231445a809f114a1a441a4873f07fe00ec45c8037007200f403d88b1092a125c08b8119088e148406581a901c222a42b38bdb0bb222b42e4864111921dc452986e1032903862bc855700fe2322050c037007200f407c88a9092a125c04c856717b6111c29088b10bb222b42c385c90c7a04742ab409f807622e4116869d013e028423c80e101e622341af8aa90be103ce45488c5007200f4085835500f620ec458856717b6176454088ac81c3027c454803b117223143ad8037007200f44e18a91076a0cc41af888d00f62a6445888ad0b0a17242b381170232176406581a90aaa18f2050c03b11721a74516409f807638f445c409d9736169204cc039007a159c5fa85e50cf6233203fc5b511ad01ee01b803918d900ee462803b007a2e7445a4079915a14fc68740778e2a257a02ec28504fa05340a184cf00e9016e0c08c44804b0114012878b009d01660228025006e1e4a022c90900fe23d409d807f11ea016c02e807700f201ec02c8ee3008a1a1447e869111d204a404e809f01e623b423d8c410bb215bc2bb8583020901fe02d805d00ee01e403d80591dc60114482868511fa1a44474809911aa243403f88e505da1db40d081db122216943618753038a028a03fc90d120a038446e812901421d8403f8911040630a4470407f921a1d840ce4045920a01fc0af807f008a04ec47a4045820e2444022811b059a1e9a08dc09911aa01fc3a8810712220684474805b00ba01dc03c807b00b21ba454e820511cd041e083807f808a082c09480e111ba046c486804501322354105805b00ba01dc03c807b00b23b8c03f8ee5026a305447e8227045624140a28b870dd616943a18a5702ae176425c8591184e23c209ac05b00ba01dc03c807b00b23b8c482807f028a3b944888517040604d20a2c05b00ba01dc03c807b00b23b8c7728649008a082c07088dd0252238417d848f06421cac488851701b614fc4768a89026b23d42b6890c80ff016c02e807700f201ec02c8ee3008a082c03f8e5711cd046e1da831d05e62362051c73715e22962022c90500b6017403b807900f60164771804501c2237409d88f5121a1d4c48885170406238417d811b195623b42bc80a28237191c37488fc8147011409d88f50ea624443b088e50ea2181c56d856e80d314c428f863a808b23e4486804511d21a4404c88d503b2028c468836100d201ec03c807700ba016402d807f1dca24146b281ef011d028e02288e903b201a40a288ed026a23d407088dd0252027404f80a30af2046c08c80cb01b62a242b982070ae2244422e84810c120f2c249801311c2111c16f855683b30514476813511ea23940ec88d10252027404f8119033a036c544891083b304d447a80e111ba04a40ec8f62840f2a242b88abb122107762e98d2083b324141da809911aa29ec0ec88e480d301dc03c805b00f6016402e88e7120a0114474868b01460274094849708ba0514476813511ea038446e809911aa027c77180690bb2181c2bc89110ae6036c5388747023223941da8a7b11a1051602288e90ab2026446a809d00f601e403b805d00b2028c02d8ee30d22157c24b845d0d021a6c482413581e631042ec88f900d323b402288e90252027404f80a30d22125c22e856f0afa04142bb40458132235409a88fd008a01a447a80f314ca23b2079c145188101a6482809911aa04d447e86e912220114094809d013e0674472813911a21d0c03481190bb223b406d80f2826b04d4022c13b11ea241408389110ea2038446e81290132235410188e10342239446c83870089068629b86f103da)) (q (ReplayFast.packedGroup 6 0xe601c86f1030100e63b48cd10071006e0b8801a82cb1ba44f241218416211a039c1b31b21002600489eb12ba0ef40e740098012277a02ec13502420b22007c69709d213b424c400980e626944f3875b001226e434889e9001e017404fc6e113c901764f48073134a279c130800913721a44127875b0c4a21844f08647087629d456b805d070a1ce404f8207078a05a40a1813510061f5c2008b3112b901764f489e113ca279c130800913721a4421d8073134a093c13a898f0eb6003c312886108ca1ce439b85b5013e081c36183b502b22f041be837b04fa017403a853509fe115c0a686dc813f10147a18a45040d002603989a5001227944f4809f13d612cc651409f813e27a43b38b210b6a01cc38b89a508ca1ce2004c9e513be027c4f4826113ce01cc19a8315080627842c28489134a189443086850c8e128c39b87390da21b3c2da820716423d0c0b282950ece0ae44f58185078a0eec09d80850fea1f74053800903f62572004c2c30cce113c004800b060610ca251c07313d22694232c39912b9100e03989a513ca0cd44f486e1098e100a007c9df00e62694312824f001d100e51c895c801f279c4ef886113c6003c0488b190806233a200c75b0e7210ec12785c505b20a5213ac3bd12b9073e4f28203131d071e1f681bd838e0e0a04fc09f13d607b437889e4813f01cc4d289e70eb62d42039c9e513ce257431288610eda01cc361870b13d209d42da81bd039e190435389eb038a027c43b87530b4a278c4ef873713c210ec47f83fc837b176420081bd13d510064f4828b13cd09d6039870d0eda279c200875313d61bc437781ed0026073c032827488032d54039409f93ce07142d284ce80e7027c2da89e9080226e40ed876d13ce2574001898f0946374c4f583a70ea61cd403981b2813f10044dc876d13d22574001898f08ca128c07e8b21038a027a232c9e913ce10044dc85370eda15fc2528b530c7510064f489e713be1a44312846513d61d4c3a184d513c21b8420089e289ab29640c887530d22191c6708ad7030a0b42232c6e90dc627844f1864f13ce25743128003131e2fac60a86731396119425287530e861d140c882bf05a1132e3a2845f857a117a046cca707f90176141827d00ba004c26584d50119117e35986b50caa1384284845f0985139e1ee85d0880319244ef852510c2278c0488b1908023592267c9df0d0a278225cc29b052e238a258c6ff11461bf400942a7971a103a149c647030a0822130c33113ce25741a48339069e248c14984b112b9035e2c480d7054e098224dc5890d3e126a153c1c1054d12c638c8977134a000c4c7878913ca12c44f58c310e8512c65588b9b1c1d0c1e33283070e6d12b60e988f28527279c1a78923067225dc1a68941069226944f2829307b612ae001898e894f0bb43e144a593d61d9c0db449f81360bf418e43c1838e0dea1dec00313d10a8e1f886ef0a9610640cf82a286b3068c30842518b72166c25d85b9176e094405c4351911e260a147c4490cc507c65c086290e6a1ce40f884e9051d0d1665589d685470a8c6d4832e85ab086c1de831c852b0e7475e40af867e0bcc186829516fe302408b80af19bd076619f83c1196e29c203cca0b047a37d42528a0913f60ffc2558079141a13bc1a281fb0b6a21b41cc86d1061634ec189872905ee0be433380cb02d2111c1ac81170aae1eb40af80d1089210b44df849f0af627bc4e88c0906a2158416a81d880f30ffc3ad80790406283a252c9fb094a07ec1a28d3b1ace282a252c39914190fa61f487a6894714dc2c286f103da190c250c1c50e35127e2c2862513f607ec244834f10da0bbc6998ca7058607442068a070222018c08389ab058a1f243ec87f90cce113c005843305e625f4691860b1eaa283a24dc0f10292004a24bc2ed0e0912562e086cb01150c46427831083870a0c76c4131838603d409840ed8f6217742f0814301da33920dbc6f10dde06040db44938e9e35242a54481834a204a0e3c171003904be06a849f025d035e06b81c688f32de423d86130bad0cf639382f705f2199c0068f32838f0d840e342e182361f72161c399062634ec0658667088e1732130c05106be03c4009822904c20b841618ecb1aad0a9e07a88aa81e301441af847900ea143c22a825f044a03c419e425f84be0a9c130447988b214ac25b43358e2e27a2156c1fb05e60cd4185407380e60bac13e82ad1d5d11d63aa886284772de453586990dd6154200fc0950126121400f823a88e3018c3fc445f875e041a228c3f11ea62aba225c7ad022d110e41f896c887f27642bc89f6882325646ba898a880713ac1fe440185360ff60b5820687eb284c4b2833912fd0fce5108a051cae283a1f5c6cd0d96041a1e7c5a30b3e0a142dd8116879b30cc4a68d8113050f1e0af813a877f256c29f895c876f05140834045826a041a002c045000900d601a80450c310e8e02284e6871700d402284b086ef011401a863286e700d402287ea8413011401a820886e300d40228836809b00d4022804c86df00d402287e886b3011401a844a8637011418d4333808a00d42214325806a01142384311808a0efa17dc045006a178a177c045006a100200bc045002d03a601a804501d10ba601a87f685bf011463b42dd808a0e8a0b7c04502dd0b4602280350bf5) (q (ReplayFast.packedGroup 6 0x22bc756410f821e2802112c365141507ae163899a838f35dc50541bd9db628020d1cec91441067e6738a1e83373074510418b87ee25320c0c331088a30d44ab834f123a20c42d289ae827b378c240813c81c3262400189b280db01b41a489b301c206040368349134e11140018989030e353c6a041878dc6006a070c06d06920d3c48e84450bb231ac0704181993601b20bcc5ab001104ce2d6800881271b0c0d1406d986a1114198895712be0d5448b813312b601dc0c0818b00da256402880930d3a2a440bc82e309ed01b6099895b030201b2099cc35088a255c1aa89171b8a378a036c95f12ae1d9422283310ab201dc0c389630ab230d4222833100da04cc2b1406d986a111419883bf00da350435d8746830f15645d380db065a2bb41da83bf155a18320c0c55900ee30d4222820b045a061c0c089590d16119c1184181986a1114116818112ad062e222834906aa245c07a83311c760cb43b28349088a0fbc221418186aa245c049c09312cd05d62d9800882930fbc194409381261b8c6a0813f186a11140a4895f02ea224c4ad4179845a13c412f82f1176105260a4809302ab1b8c4b34149888a30d44ab8355122e024c062895b027e1d846a087450e862dc443583b50bb225540048d8b0dba259a049c95706aa245c61a844501260524062c8f303a608a409e4093818a00244af8957027e1d84222809318e63502049c01b012505260a480c5818a259a0a4c95b12ae04fc0c38c35088a00241aa89170ec221ac4b689651d2e25644b3869f02921d9c0bc40c592ca255c09f876106aa245c0c38c35088a01b46a0815512b606040628e9712b1031606280510a6e162c25b8447036637ac4b0418192b62d644af415581f214140ba89590d162f4c5a7413f92d6287c1a489b2827b03e41af832a81db111c6f540df84ba0d8402a40bd91a603ba055c59b0b42062c05e409f92d616e44af4087943e26745018087129d024e036800908361a944c8826d12bd019e19f86851bd6191c33282f31ace07d40fe872b0d420b542a38285033a1ee43ed811705b216dc71584df161203b409e859e809f2a546bb888f10be043a01ec69f056500b634f80510b1634d200ec9d712d2217c500401b803600743a88257012604fa00ec02d143601b41f8801b012600740de802d1ce6013c01e806d07e2006c049801d033609940de80ab005a39cc033835f013e30f438081030a3e051c3b98256813f02ac1af8e3717721142033c36704ce03d470b404f80ce2dba016c01b04060fc4036802d012600740cd82650dde004c07f80de805b024c00d80db07e201b400e81bd0156013c12b86ef0ed2004c07a80ff005a0d9a027c06d001217640c08c3713b1006e00d86e900360fc4197822d1cdd00f66118a1f143201b40048203176e27d200dc3f1065e082c0368009009e07ac11283830036067c61e825704061d4401e8154809f024c5c783f1065e082c11b86bf009e3ab47398c3d013e3a9c1c28b831d4234e472b82650d66281a0d1c4470cc5024e049809707e201b46ef82cb038d04fe0d181ed027d099e5c786b3129227f46b389648327064c50f401d9cd200741e0404f8d7e080c76a83f1065e08b40368009009e01be0d982a2809f280c0278a0c807b2e3c6fa8675141a00f44f7401d9cd20a24037801c8337396c00d40df80da066c27980de8337036c0368009186e2fd44f880df0b221ae432789ef0dd2105206fc0db00da1ce41c28415155e1bbc0cd8012813f0fc41978ae1121d006e1bd801b0705013e5dd8a1e80633a9450f402d943e08f449889b306aa276443e806d001214fc0168ed513ee22244538b670b7616dc0718563173e00c431680df0dd22834576846b013e149c58688091016203409a81450f561e3c329821704ce079402782f701a500b63748a0d066a1bc4377802c866b1d9c1fc8d84864f0d6c17685390de212820bcc05106be14dc2c581ed0262190c31d817909350c0e1f384930e9e0c9c167818081e70f2407942c180da002215cc3cf0b6e167a0dec1eb037a2f1a151cbb70e6e257c1cc89a684fb130425d83b6849f0d246b841198f9e0ebc1378d090d69027e0888d5e8013279c00489dd013e26943b2895d13d22bf44f3809f134a27a44ef8119001227743b288610b82328c12783c3059a1d0a13bc26b05f2355210ec4ed05bd078610e81e100162c2a13ac3bb0eca32dc63c411982322572006c00d0f45098613b844e823327a44f581190a65059617c815e82331aa404f89a50732279c00489dd0eca131c39b409f823227840b289e9013e278c4ae80090e32279c08c89e10006263c13a8d6f04c109d600489dd13d21c644f3811913c2257404f8be710c2278c24a8cf30222000c4c7818d17c609864bb802f128200844ef418d8e8617a40a1409f8232027c4f0416f83f63d520b2c16513d504664f4895d0956002438c826113ce25744ee886102de27ac5f38aa513be11d46998209022217ac5f1818310161d1c4bb83b5031a18b42938ba713961e344918119091a01245ce8b771281073e15f837282df073c39289e713ca00e44e5895d04ea278c74b89e300121c644f389dd13be131c3428d651bd634cc0b742758dc627920e7c95d039e0bcc4f28a630a59073e4f280390ed200244bb853b04ae1aa4151417181ba0b0200cc5c10031) (ReplayFast.packedGroup 6 0x26ea147c1f50509031e063828e84d3256c2f7844284b703841aa84a884b30d24070425585e632aa0eec86b0e86177c4e641d58e5216820dec20b106a1a1c60a41b199c2282a0d1c1cd0b0e077203ec5851bf6335403e417b87b6073451485871a22077417588fb1e3d00de01b8aa11451053e2668a39144503de2f0814281cb047440e4097865205e202ac0e5036100ee12c825b0d3e015200fc03b003e0b040de403b829e11141ea8331079a0cdc25381cd003e29ec50f896900761db419a8e590806139a00fc14f143e053c07b899b088a0f3419b82a112d20bcc1ea801f012e068c176833102f6282c34d81d514f609a427341d593ae17bc6a789f482f7053c150801f003903de0a78456812f1b8c66c8344803f11141ea8039012e0f3422283d5066e0cc407b86e1003e06f201dcdfb08a1007e2c08a7b094e0bb436e86e503aa18241ef803b0aea3a2472c817b003e1c4412d41bd829e287c0d1896910f20a844fa8e8b037a0946552847517ce35bc5f181431a6604420e0c6d103fa199207bc1a307aa053c19b83cd088a0cc46118255077227d41f58a1f03821694376885301ee0f7c1238250838307042d243eb829e0fa64cd83d981be25a21dcc69b05da29ec13485a503aa18246dd4255829e25a412a899b0006053c50f4255829e287c0d183cd088a0f5419b82550ea239f40e68a7b0b020fec2734255829e282c61183f5012e27144b48a010c9e1a1c1834097879a11141ea82ed029e25a419b80970d3e04e40bb8a4304aa088c33b8a1f1bce000c23243398652139a18bcbc5062e19440af4317978a19d4339821b06490abe2c086f7055d097e2c082ae84a305440d3414f829e0c5c22282a1066e0ce41e68251070a0bb43758a9b1b8a2dd204bc25f012a025a18bc14f05420ce44b183170d0a06f218bc2a10672258c0de83cd05420ce40aa896d04a20e141988337088a0bb43e1895f0eb235f418b8744855f074c1dc425185420ce40aa896d1ae60abc22282a1067205544b68745076a0942157c2a1067225ac150833902aa25b44af87591476255442487370e7229643a18be30b6a027c2e183d10bb217a409a83eb077a259c24683f480832a7c020857084c7014434f8ad9055e098a19bc2a107b20cdc4b443d5829e28621a8c32906ae05e2150c983029e0a844c181bd07b2254c1e6844506620bb43e183d5130e1b8c3b483f508420f844b7898506a2363a1eac3e9088a260c1ec833105420f3417687c312f21d644c281c10dba02444c183d906620a8422283cd05da1f0c4bc89850b7206f43ac8475109a254c6998be7020e1f7c00183ff0dba29643a183f509ca064422f83d487d3260c1ec8331054211141e682ed0f8625e43ac8b7b083d0a864c181bd12a60f642228385130212544bc82a107d2068c4c2875302821db424d85d90991126e4c1875316ad0fa61f48444892b26141c2898312a611143af8b1907ea000c39c896f0b6a16e46fd849385e20024246c1510db90946128814e89031bac12f40978d3e0bb404b85a502ed0d361a6818a88f3261400d899c88db1274064415382a60ef2232c37b1335115e001896888a3000c4cd441d9806271220acaed138910160a8835f0779100e29883570c8110061e8813487f30ed453d4337866e24ba06fc003143d023e17680df011d085e3278c15178a29a410b81e087ef0bcc4cd801b13050db62ef81f0868305441be424786ca0c6c00941af850a045a022c1b5035e01120c7c247126105560aa896912c206044ab82c112ce25ac1a087610366063a1a0c96512d2255c4b587610b1908fe327823f0ce908ce3278a74831f1cd4101809e83030b040c789670dc625944b5803912be25a4424895b00ee06020c7c967046e25a44b3818f046624d40d08dbe846725a44b3818f0d1a08ca128c3d914f60f320c7c96712a6063c49a86e312ca1ba45a18962831f063c01c895a831f06844ac8953058214fc0c78a7b122e03945b582338dd2258a0c7c2c10dc60f842368811195506063af853f04a103ae1a781eb000624c2054c233015103864ab806d088a30d41a7891d01c203144d140e180da30d40c08957069e24744d7855901c2268434f80510682162c29b851d1a6903860368957135e03ac10180e081d701b422289571a0a0d3c0c089ab135e30d448e836d19161a2c31280eb136a063c392867287e317e45188ba6831f1a2c5768b6b1b66063c02e871f0cf103ae16086e30a7e080c075436d88ba2c141a0836d134502e63af80b887c71a24678400185ee0002055c72901550f3e7458e8e80331d7c00c41ab8eae06aa1e4c58f0c450f062c7861e877f163c26d40098b6200221dec5af0011054e0a98008876f134c00443778b9e00220a8c15100110d96309800886bf180c00443578bfe002219fc5fd00110cd62e5800886571724004432989ae002218dc60f00110c6626c800885e313440044035804e00d2057c765015d028e3a980a28003000418d41d98eba0762171cc1906ed0b5623c8c5e81e3162407842698eda09a20d5c3470355091e1238a1e858f156c4b4416d82da287a159c19b11850aa61ab8ad285471a5c24c42a186921072144c76b055109b63ad81b884bf1a74150425d87c635120d0c7690341095e2bd831880cb019427e42378ed21eca0efc29d03bd031e24480c68463))))) (q (q (q (ReplayFast.packedGroup 6 0x4de14681fd102a374c69d80cb026e19a21a1cbb712850b7615b84fc852319b439a85b918320bbc132894b0dc22522132c7350b7e30642de8d33022e1fd408d87dd0f9a044451c81fb00163d54157424581de286c110c03103ab1b840b940ef805603bc0ea81b304421b840a542218d9e1b443368763004e04441108ca30e7a0f0c14f42218da21b3c3b181170fea046c3ee87cd1276002c6b782b883ab03bc015887d1436067c4a78eed1366021c1b4816102b605bc05981b501ca177c315416180c213b427784e30cce3544392864d0c961e942d087b90162057a0adc6c904c902ce39e887d00e605bc1cb8bcd16620c2c33380b302b6058439482f703aa101c2ce842f078617cc1e3416f90fa041c0dc838a80e721f4072807281df00ac33683ff048a03bc0138291036605bc11082b98da21d8c367811b0fba045c3fa87cd0222002c157c50b053f31540a14291804e3bb40b48985151a210c0b3829f129e286c1ff86c3041a011c4e386c709da13a44358a15054627644988615055d09160cf84f1029503be18a83ff005619b401380ef0ec606cc36886cf0236045c3e687dd0fea002c110c6e11295002e0fd8f5505b60914110800b00021934471844f0ccd03be0138eed01de05a44a78a1b07fe1b0c148820d138e22cc0ae8047053221ac4718d2482bb033c189830f02ba058c394859d055217bc69240cf8196033c49885871a2108363b6869909fa14dc10642918d8e09963708a14808f286c16f811b022e19243ee86671a16111c023822f138e213c0248165002e0ae4395422f8d3214dc25040ef9dda286c01380ef02d331cc4fb40ef81ca13bc2da862509fa271c42785c700e6206c14f83d481cb05a40b5831280e703942e3402b805601cc4b68343045e08f44a9896112d603bc34884f70e6a259c4ac83ff12d616d427e895f0b82170c39b86e1109225944088a3b0d660a4416e40ef87fe259c4a98961109225ac33684f70e6a1cdc0b580ef12be170413240ef92d61cdc39a896701de25821a1c96700e60d0c015823d00e6254c4b6896112d613cc1e5869112b20fb439a40fb94d603ec2d243ed8b6a13f404f43cb87fe21244b5866d0e6a16f42df873704cb099414d8d6507d9099608882dd0f920f2c2478d6f093e087a015c07312da08bc132896712c224d4349884912d60ffc27b87350e6e05ac24c8eeb12be170401582dc893325ac4b087370d261cd44b380ef90921894077426580e625b4117896712c224d4349807312a625b4424896b07fe13dc39a87370b7a16fc132802b80560fb6370896484cb28ec16e40d38bbe2e02039c96112d6259c06989570dc21bac4b28811036601cc58d8955070a1acc13283ec81df12e4370881081a7259c4b08e31126a1a4c1ff896712da2584424896b126a034c775895f01de11d41ed84f30e6a1cdc5db85c3070a0b741be802b091a2592069c93512ce2584424896b0c4a13dc39a87370b6a05ac27e89591166034c25c8131122e126433588e3089a0a5c10341318eda0d740e685870e9a100c0988012893305ac14d865f0746126225cc16b0cca33ac14d820681a725640b5862507fe21244b585bd10d6256c6898917009212e406944fd8b0a399c2d244f792ce13ce4b584f18dc206ca069c111022e1efc3d6804301a50fde66c83f70e5513963c6892682fb05f438044df80062662153c2a71c6512b63b681cd0e9a12b2114c2ed0eda0d6c1f2803b0452243c0e98afe84c7098c0ed44dd8eda0f6c0ed82ed06b62b7403283e500d2243a1fbc2f507ed136e1ed899a84c70bb41b0826289b30e7c39b44d78d0a1cac69882f9020912563b183a1067e1ce42468494820b018c083880d028a14a422484610921012e342875315ae0614699846709a615042a18ab30e520fc41048135059204142298787069e012a21acd3115ae1d4c699843b000617bc3b18a99020e08241438145086a15a226ac5410a86018c08387f9028a113c35144d38d0a1d4c56b872b1a6228fc17c826b156913460aa8f1305ea006c4c944cf891a0ef2263cbdf022d12de79b84b38dce074a255c76d05da06fe1ad83e50db9028e3b681db05da1b0c43b86dd037e028a254c4b1135105be6b7816f126d129e19f8570894b0cfc51b44a39352280c0d98a3888971db4176835b07ca1692010ca23140a25440108a16884f001c21242b983f61924015866717160c3c226838d08961b5a0cac6890d2a282c11d89c481df03bc4b640f78a8a151c0ce819504fa03dc15c40ef92aa1d6407743798a7e0de450243e5838a0f9421344a18b0a12da24ec247069112562da83bc8693025c1a44483910605e2129c2530cc511ee791818a88cb2604241896688bf22dc50441f98432358207bc5dd01ed00a62f485eb005101160b2872a8057192436481f90cc900a604280450fba0faa013c02b004e00a46a8884888af310c424444590d6256a221c95b12c62a0c4ac40f58662096c61a8a9101ea16921bcc987142e0de44b6413389ba04ca062c9b1068e341449780c51299107e12d80c51869073e0c881ce88130cfc2b743f58afe1a0c512847b0c2d0fae2048ae5080d0f560b2830a86ab1bd41dc8354879b1af400943b986be004a1aac6f70dea0d2600981510779037606680dd0229059617b8164866f300c4e6433582ce0c2a150c9ed0d22) (ReplayFast.packedGroup 6 0x30c195869b1c621db4278812b00830cfc30a85790dc2187425380410c76040429a813282570cac27e812b0d2226dc4b982f30eda1cdc2088385092e247c524815b876a0d042d2412b865613f434d862507fe1cd40018c191a661cdc17784b907fa1c94275866b03de023c105822b02b604ac6b78743076625fc2ec83488257306451f8c990e8a050c1b98e6504a5030e1958a1b0d3638c427e898504be1b0c6b7850b02560cfc2bc86e10c3a01042b886df09f6030a095c9c70d222614179869b10fa08f433689d90102082c04d808f043e07bc3e487cd109e0c3c0ce80850bee3172040c98502da0fe418e400f80de00ac00789ff128a04ac775808113250a8e25a89ce8103280c4ff84f113da21a41ff87350b82170c39b839f02361f74151823b137a1b844fe83550102142c15482db12f60c2447184e486ab280c39b839f0e6a170c2e08869154e1d0c2658ee28553060c28582a909ca25ea151ce6b0e8504ae4a28a0310d21894195876d09fa26f40018993004e1cd439b8385073e0e841fe83a309d60a8c49381cd0992100c09583b8804f03bc0d9400f8056003c013814b143621d44a589f303f634cc1e58be71eaa041c2b58299954a04d2013c00f1dd601bc0158355053208ec04c823b09e21cd42da873707420e7c1ff80270796045c0318107040e1fd440383d507da19946b28727058a15ac18780cd040a0ad47aa803f093a25221f6c1fb0dc211044a48449154e130c52b43d596ca2eca14cceeb0056067c4a78eed053208821afc6e709390a664ce887d07fe1b8450a86c7002e0b544e3884f009321f41ff82f302ca26143ed878d1262012447182991a150b5634c82d486ab003c1ff806f00560d5469984f10e6a1cdc0b5835f0d22009c1e583fd02360eb43ee893f03f6342c7aa856b009208121e5c475194e250a1d6c7370e6a34cc25a83fc86bf0d7c349893f16b2250a1d5c1f50cb60de618282e90e550d7e39b873502d634cc013835f127e07ec653847117650d7e39b87351a66098464284b5128509860b584eb07fa045c2f287f514da09821aac00f053f39dc3a1400f80de00ac007829e862718ec264863f08fe14d40e5845b0187030c2ab429f80de0cac312802b0296286c43a8a3d05de0a5e0778a1083bb039410340ef8dee0d52007c32b09fa026400784f10e6a34cc013862501de1cdc1fe844d0dc21102077c2ef0dc22702007c027065613f445983ff129e3bb44e3884f01de0774498818f11c61034007809b190a34f40af844d052e045a0eec76d0656073409884c9080626142ec835f1086231c009838502562672007c8e30532003c02340ef819e261442181671519033e1958131019e24c459880490ac901be015806f01de047a09bc6e103661cda08fc9ff0dc2128a077c0ef00de27fc502802b1c6225ec50184f10dc227f450187630e6a33cc6b7850b0b7a3154771406f81de01bc5118a1d0dc206cc08f8a23176e27e208fc02b0dc2285c4408a230c4a047c4ed80fb0626272208fc6e100e20de2037c13701de00ac08f829f03ba1b84037429f9a661d8c43a89af14a6328c39e86cf07860a7a0eec62503ba03ec37081b314a621544d08343935a0c4e34882ee85c72684706897283bb13c451c886b1345047e09b802b01de047c0ee8c7313e5077608f82e303ba08ec15084f1176d0b8e08f802709e22edc16ec2ef055f1b844f8411f9a660b7434882af023e0fd417142af8ec638c427887350b6a16f427e885912e604446b782ae85bb189469987630006009c17782dd133200bc4c08d6f0a160c4c39a85bd053d0c4e367829f82220a7a171c86b13a90b76176876d09e21cd439b85bd070a044416e86150af21d0c2ec85f30bea15c40a18ad1056a004a16ec86b02b71b844e9413781de00ac0ad82dd1366286c43589d9026e1a444e38b5116f104de0b4873d0d3615e430a861d0e8617642f980410ae224c406d8b11026e0c4c0a182e305f2151c2068c91015a1cac0f78387044e05cc281899c86270ad46b7801301fe261209bc395026d0b7650d80ef06261a444e3834305b90c4e50d80ef1c622614015815b02d235bc28582f3143621f412f83131ba60a3436c8173142a199439581f5050a28ec3e9813b04de12fc35b431394361db431282ed0d3613f443589d9087e185430e84fb0aae032c18686ed070a004c0e98ad10ae1056e077802b062605a450d815b0d22271c1a1c0fb02df21ac4ec415b8c4a26cc50d869b02b621ac4ec843f01f6271c3a185d90ade01042b8845d1262036c588816f09da13a424840fb8d36161429b8627105603ea189ca1b0d8638c44c2825f02d10b764fb8e31130a120449883ad0476276212fc2ed0d361db439185a501ce28ec4ce40ef805603bc5018a050686097c75141f780be07dc16b83ab0626102c17c81bb1bb6034212fc9ff1406097c04c82dd176e27b216ec2dd1405097e1ff894513fe280c43480030e6a264c2da85b90b7a16fc4f6873709fa0e141cf89bd023604443ee87bf008621ac4e7861504be249c02482a90612342a12fc76d039a04ac12f434393fe0a462788a0281df00ac077819b144625447788a170dc22872122cca71a661d8c08e87bb022e000c0fd884f009205940008b7306160a1439987a481df00ac07782450522052c349809906860b741e3ca391275)) (q (ReplayFast.packedGroup 6 0x32cc43e89d900ae3c644e385690621015e4ec82f3130a1db4223887d0912161401b833d00a610ac21684af17b6121c60b832b012d009643e802518fe0b7a015ca0d196613b43238a23030a1e7c43e8123142a1d0c3a28b3f19e22c040c8805706e609dc05982d0801f003c0158a03021e1d4c3b084a9140900ae015800f0de616a2023c99d07fe21f40248161002d00ae007804700561ba4696402b808e003c01586e90962375a015c02b008d01562c2806e808f003c3a88e8b1d3a322c023875312da008417680550d2227242c2808280ab0084038898705e6285c02a89c900e2261c179869b142e1924440872b11fe303c6b28525086607bc0fa808f04160c7405283b5017629ec0af84c71265015632480fb09fa276c655832a808f003c6458e9d1d16288c0b98a15008e38c44c280730d22271c07d84fd090227641958055126101ce0078e9d191638c4511896b1d161d4403986c312d62614179869b0e5619940f7807b011e082c1158081014a15e40e98cbe80f703ec27e89d90a7e0caa039c98505e60bb434d86250e461694073899d1ce21cac3a58bd10bb2036c2ae89d9087e15c2023ca2312d6003c6458e9d1d16253c776819f008e359a037c53709fa08346e982b1055616940e2807a808f253c36186c70d9208344e388b310fa0ffc3128073008e01bc4c2815d019d01be17983351519003e043806f001e0b0437489f30b721bcc048408780de003c0aa8099010e12c441640998dd2003a043c6f3036501be007802b8dd2286a014c9d90a7e009e3958c3f05e611e2012c38d190d00660e9856e801f00ac0078a23143a2814440802713f200944e486911a662f9c014869b0dc201c450b8c0f029e261c32480191aca11244da82f30e56041c0f781f5011e051410580bb014900a650e86e100410096007802713f222045028a1d144600ac2448029047a1b84038823b0366285c4c389db1aea1cdc32482f307320e7c1d085530e562e1c4da85430b821204012810709aa24cc72587df028a0eac65c83d7057e0af40f24029801e009c4fc8881140a2874511802b12a2066c0fd8d3317ce329c08b87f509e22eca013c00f1102281450e8a230056189401389c90d220bbc3708a16804f01bc195800f143a288c01584fd136a13c42a7400f8056003c08f8027001e01bc0158029143626bc1cc808713e61ce42da827503b21cdc6518999130206cc1da822d0dea1bdc197849d08320d22043ca1b0056003c4d7839900de0cac0018ea701de2662014c027001e01bc0158029024e02643708369025606cc04380d50e6e115c0618399073e0e8417189ad12e21a446b2847508c62a9c6b781f50232041a043c1b3010d04ae244823b0dc234cc0d980910e6e294c1d088551346269c4d6826108ea192446786690756041a093c32b011a0262061c73708ae0e641a182e28133106c09b4029804e003c037802b013227dc06189c7053e1b844d98a2f0d2201041b48a1511fe00a40dc812a805326cc43e823d0d8e03544c2888b14e235bc01440d5845a16940a880ff06ca0fbc0cb81a6818708ec14f409980de003c020832b011b10142d2404193662dc44ce4027801e009c50189ff1d420a4439b4027801e01bc01580270296286c43a8a3d129626bc0fd83990a9e1ce40d986d10d9e16d407286f71a760c2c7aa8207022e12743338165059a29b44ea4027801e01bc0158027008213c4043823b0132023439a87370b82170c1cc839f183224ec08381fb1eaa359c162856b081a0812043ca530e6a21544d189a70b820eb2020c06f001e021c01382d50082222c3a24041808232743a1408780de003c14f80278056189401384a5067e18542bc80990ade11fc061808709e20232043c0871365030e1958153077a054472f40278c4a00ac01384f1011a1a4c1e3408d8e6a30645298d330e6e023449d40a9800600fa013c9d9044226cc015832b0dc205cc013898511160bcc5388ef916fd009e77680271dda067c4e3884f136621f40b98a150cce1b1c22380410b0e155c065830f05f20cca020ceed06ce063c1058f30804f067c013844703aa199a013c6990b0a14dc313822f0aae014c09380a901a9003e037802b001e009c4348a0313fe38c44bd804113da13c439b839f07421cd45f18d6f0b82087a020ce310d360cac3b68041140613c43b68e3105da1cdc6ba838513261c140ad8bfc804f003c037802b004e030c09989f310ea000c699847517ce2664088802f13022f8c6b7818c8267009c099823b09e2055c11d8e311a6611d45f3816d05e62f8c6b78a7f043f0a64083416d97ce11d4699884d12e6041c3708691075e25fc2868649154e3424358415790ca055a099ce3108ae34cc2788737074204cc23a810702da0eb44ba416d97c635bc14c4133804e13c439b87351a6638c422b83fd09c204ca0abc2a105b904ce52b82ae818700ac037800f004e286c4fb8e31130a0a7c061823b138e1a446b78be314761b84095c173142a199447f8aa703ea050c3e88dfe818701bc007802b004e286c14f8e31130a27dc16a8d6f17c60bcc50d869b10fa08f41ff866d147626743708a150d8e2a9c00b808503de07d43e6808f043e08ac11380a5063a091c06d83b50aee11fc0ab8e24804f04ac43a80c3065618940018d331332009c39a873707fa138452b82968257) (q (ReplayFast.packedGroup 6 0x25ac012823d0c4a1e7c0158037143626cc354896b10fa015c01f89d9012e0cac19f84cf0081025e4d986470d0a06143cf896b10fa1cf409d82850e560bcc17c8985156a0c9404b89c6807f1a143cf883d007d015e323868510fa0bdc0fa8023049e0c2c52d866702ce087201fc6850c8e09dc55a40378c4a08f450686850c8e288c3cf802b007e286c2bc804d138e02843548a0d0c8e1a140c2879f00ae296c333884f09da030c43e812d027620a40b2803680af1aa450686470d0a21f40fa80c3025204ec02b87bb050a01842268ceb0e5630fc05584e30cc5030e28584ab1309015e0fe81f5141a191c43e812d027620a414286d50e56031c0b2404d8eda12dc70381da807f189411e8a0d0d0a191c511879f0056286c506868502de0cac01a8f19024500de6f686d4806b161473386dc80572834511887d142a048c3a1874508ba17640c8827b0fce00ac4ec843f0add00ae0c2813b0f9621ac10b8276804b003c012802b006e00fc3a9895103f6283c6458e9d0ea2000c5a288df1966267c39787310d9e02941858b310e520bcc17b82f9130e00d41b881d10bb224cc79c88b302f500fe01b802b004a003c6fa862510ba34cc01f8a0f12a2191c0fd8ca7009a26d41cc8afd05860c2c07285790b0a1ca410389db139217b426b404d941e25440fd8a1d196637d46538003133e34cc42e83ff0eda02943b1804d0222276c3ec85790106342c4e486dd091609fc159404d83f6191c653853f00ae1caa01fc025006e003c6998df510ba00ac312803f14121e7c21d894b03f601344d788d701320772026c00f1bea00940158037007e28244a58003133201344ea80c30656033e19f849d02f20a0c1ee82f10e41030e6998df5016721743b1806f852617d43a1404d83f610ec699885d0c4a2fc403c403f801e34cc6fa885d000600fc026806f016624e449d849507320b4c14940b38af234cc00181fb0586262424a8071946a0a4a037c43b0c8e06143cf8d330c4a01c40fd806f0b0e2fc41498079134606ac49040798c8e012c26a84d280e334cc49f893b107a235c10481351b5e0a52037c00303f60b0c4c489a301820292026c9ab128e01e446b403f9bea21743b6803f009a191c0c286dd0af234cc0bf81c50c12082431f87630655013601f83ff1bea21740018947132a07ec7aa804d00e100fe6fa885d000618940598647030a00fc49c893f018201bc025893c807f37d442e80b30876191c0c283ff00061aa40fd8b45007e263406189b7109e02940fd8d330ec6041c08883af0fb213141228d0a818707ec659843b1a66000c24480c30ec60a4c08b85f50fea1d1c1f1888703120a142d1403f9bea217400180c10656014c01f40c380de00fa060c6470a7e1cac17c843481670ffc0018947132a07ec7aa804d014b0cac029c4050db9013615c8264806f00ac012800f1bea259c654896300a600dc026895a81430cac19f870f02f102663a9838b1572041a04bc57904fe0b9436d404d801e258c6548df50d8a3c3201bc95512da1d4c0c28ad7126a237c424803712ae20f41048159073a3d0c39c83b50b6a16fc24684931a8601d201bc955030a24d442486250eda00dc4598959009a119c4a983f102f603a448b403792aa21240378a990a7e1cac01b8953058e2e8c17f82fd04d500de1da876d07fe0c5401b837301c6245a037c76d0656101459083570db5014e4b6800f12c624d44b3802b0502254c3628369004a003c4b189351bea25b446f843b0ea632a4424896700561aa4312895b00a6255c784841b04d20eec574820680a724d414089530ea6061456b862500de32cc2238053116625642338c0307e20cac0748131122d014e3b689350502254c2c2809700a612bc22e8bdb19fe0cac043c5d9164101be14089530ea6061456b88df0c4a07cc037895908ce2e741f88241059101be3b68ad708761d4c42480870e56025c48b8d9f00de082433083930e6d025e3b68f391d0a00da043c53f0a82150c195819d1642093455d406f8e520c0451f826b025a050c5ed880701820672015c025001e1894015806f0ea60082040c2850fb501ce083827d0f9e0cea037c1b3171e37d46b3884505de2522015c1b3001e25b44b18965126a1d4c72b874304ce084c1078deb112e1cdc52b874506d60dba012c00f1bea25ac5068eed1446009474e875b005601cc040806e810712dc6e985d305d6001e00385a70db902062bc894f141a21f45a28cb309da005c17986c1130901be4ec8a0d00e61d6c4a7887d168a32cc276806e80e71aa4039894e80f73ce401b851f103d01ce43e8b45196631fc5c584ed071a0b7a015ca23004a1d6c6458eed001e25ac0158073133a28544a78a0d10fa37d45a286c7002e012650a8a0d168a1b1c659887d024610b4024833c80e728544a78a0d1bea276443e8b450d8e01be00b80578c8e02845f6833c80572854506894f10fa0bd43238c3f168a32cc5808b8b061e10c4363838d016a045c412815e804b003c506864714463bb44a7896b1bea1894018802b14361aa4506894f1dda32cc2768647030a1e7c4b58625004a267402b89b300de20f439e89d900e30cac19f84ce80df04b441486d5072a0b5c6c1881503ee044c125405792d6253c5068eed196613b43548025133a21f41ff801705e626141ed86c50e5228343238185129e) (ReplayFast.packedGroup 6 0x1a140038e8b0f3e191c0c289f712d621f41ff894f1dda00c477583cf047213b400b872905e60bdc17c8985004a01240148047891a3c7c015c377092500a643e83ff09da005c17c87290bbe2a2c143842f008e0cf2012ca2310fa3a2c4ec81d7147e09aa003c00f000e0b040aa80250d0a00a40298ead10ba00ac3b184df1a6626bc51c86cf022e01bc4ea8579028e0b0c147846480a700a400381550ed600ac02986071dce137a039c3b516fd014e01580070ed600a400782c113aa14fc232887f02aa000c232801b133100ae50d8029801e001c0aa80250dc61d9c0158029036606b437181550582014c00d86470d0a296c039872b0a7e268c79689d280e70bcc182832312e1014e20d80030e6e1d844c44029800e1d9c0078155004a06b4371864700520b02015c007001e0554015803900a6068437181b3004a191c34282c10c4a000c42e8a5b1bd601e4395853f13a626dc4c6807300b6248203cc1f503fa1b8c0d982c105e60be4182873b0c5e16fc0838145018e262c0c3897280a71b8c0d980250c8e0b040018b45127200e40c3893f04aa24da015c007001e055401286470d0a00ac0d089c70dc6285443e87670582009c394853f0a8e151411989d9151206dc19380db133a26145bf80f3064100ae003800f02aa3bb44a786e3142a0ffc01286470d0a2d1447f86c7142a21f416080270e520c2c00b838d0c4206ba012ca09141a1b8c0d980251356089451c40258dc62e3c50682c10006265401c818713a209544be4007801e009411e802b000e3a74512896710ba282450e8043135e28243128e9d144a2174177800313322844011832b019e3a74512862510ba191c4ea8037806e114c39484d2806f10ec69980788047289474e8d330165001e0158025001e001c64580230d0a217401b896d136a000c0a78afd133e16d4029868514721b3c3238c110ec6045c03789db0af20b0c0fa82850e560bcc360898680df1a14323853f00971cac0b2846b0ce500de342823d0c4a00dc195804312ae000c1778989135a101424683bd0bb20d5c3a381c30025010e342879f0876191c608804303060f147a182e107d5010e3428647030a1e7c1498085073a1f746818738806f1a1432381850f3e10ec60886250132255c1778763012e26b2011c007191600ac0078a0f001e258c4d5839900062c6446b8995140e16d4029800f12c626ac6998a530d9e1d8c1cc8ca305a60f0c62a88e6800f003c01b80230086001c19580351392026c67089da800f010c4b68023006e009401588810c8e1a141768003133e016c02589db0af201344e4852500de0704003406f92662f7c17984ab130d001e3238625022e001c698872b05f20594082844908c212f421e40078eda001a025c64705da1db429f872b05e606fc4c3404380461a1401b80250056189400780a310ba010c195809b00de000c0298647131a012c4c5406f81462564670895a80871a143238753182206140218763012d010e02186850ea6191c0c280a312b22554601805b12b6245c0378097946a0822037c5790b7e1ce40b38163096632fc08a40438ea600fe01f8393117500fe3a983910d0a191c0c2843b0412084433e4023806e00ac00789630006008c0528994804700ac0078a0f12c600dc012802301460362011c003132a016c49487530ec634cc43683ff0c4a028c4df886b13a215e4011806f0e6a16f408e81070f820b1402180dd007d01be367865d020e10341624023800626544368525022e21b4176876d00de1cac003c28503ea008c33380cb088e155c2e9800680df0bcc01fc4ab12f900de3b6800f007e00dc195833f00822c842414037807e003c01580370ea6283c50b896d03662e3c01285790d0a2204312800314b623fc4cf81ef03ea016c4998073139208a44c38a5705e612ec03740738d0a296c0fa853d11fe149403782f9060a04142df873a80b71db402d406f94c62f7c0d740198af2097400c403f801e00ac01b8753141e009401f89da80b7125c0d18dfa80af161429b81db04c6016c2ab851d0dbe366c243403f8d0a2ad422e84671392161402b4037805606cc0078b8f0c4a00dc342873510ba296c675873705360ff40b580a10d0a01ba01bc02b001e21b44b18a07007e003c503896310da01cc2bc802b171e1db404885b500d21c1c52b82b50b2a00da039c02b0366003c5c7862500e61a1439a885d14b633ac39b829b07fa025c050c96d05de285a04bc685030a111406082ef13a501ce015800f10da258c5078a0713a221ac01fc1b30c4a34cc048873707fa138452b40378366000c698872b1a6602443b182f90b7a01ca015c02500563a74645803f001e00dc50686470d0a19cc22e809681370cac19f84830081025e2bc84b30add024e323868510fa04b409d882902ca1cac6f6828503ea35a452d4037801e28343428037024500fe50a800f144600ac6458e9d141a1a144b580250246117401b8041007e15e415a8018807f1a1401f40578a6e076c02d86c301d901062bc8408807f15646be820b008200fc29e82330d86076c4e340418bea1d2c1da83d315ba261201fc8ff0c8e21f4096813b02861ffc01f89c708c2059439582850046026c0f186c702ce044201fc48903b611bc5a0403788ba003c50686470d0a3c642c2853703b6024c02d402b801e283432386851446)))) (q (q (ReplayFast.packedGroup 6 0x3c4fd896112f63c4c4378a030e561d4c5528da51ada04a464f81430f8a0e241008a8d016a2f5c2a44001801e001c00082c1000a071c50689ef0b722824005c6e3012100160058005143500361798647022e046c14287d503ea07e2002c685001e001c0058d2d10ba00040aa82c1000a27cc0aa82c10d0a1d8c3238c1110c62edc08b80b913aa003423280171301003637c81211af9002e00081550016001c007800d149e0bd476a864705821cac29f803903cd003676a82c10072061c027400b80021b8c323868502aa0b04003800f10ba00144fb8a15004e23fc394800b136600341cb81b5047e0c2c20581fb03ea020416c400d85821a1432386e3004e14fc50a88ff001a267400d898500ce1b1c08b8017978a0a12006c685070e2c0c11f81f501ee0a1429e86c7022d002e00380010582055434286e3001e21740028647004e14fc01c89d8800b06cc5db82ef13e1000600780011412001c000800f12ce286c50e8a251d1621744f98d3300dd00060038e8b001e000400289ef12c6283c4d58017141a0e640018b9714a626542da85b903b206cc029897c800b00040038e8b001e1a1442e8005144625b44fc89b500062f9c4318b97029e267c2da85b9091a00241de83190652002c12380130832069478b846c8017288c001899f07321af4141898707060ed405740059d161a14323800512d6257c4ab8c11145e3d2c14940059d1600144fb89b3001a002c012400d8d0a1e7c3238185145e04d43eb8143101e04ec02f8061072e06d405381fb168a32cc18586d502ca10b45a7400b8d0a1e7c3238185145e050c3d5800b072a07f46f688151a7a0be46768d8280171a143cf8647030a28bc0a1811119d638ac49886851586261466d8ab4800b00145f383a1134e1ce402181fb01c90016342864718220a4c0028249134d0016342864700f100060038e8b001e003400586850c8e21746088029000600dc4fc899f17ce218c083802113b6000426686650e6e07d41bc4001820e045c3428647009614fc26a82e9091a00ac0008f1f000a261a010c68510c62f9c001899f0c8e304442e802100663d244a880630062261a031c21b07e500ce32386850e5630445f3886300c6201c08d87ed0faa045c3fa8107000600cc2668a17181e19945db8431089e07d411983628067191c342872b0f5a267c3548273010a2544019898701260ed418e8b7f043202ec5eb815e81270ffc51a83d7063a086414280708067392435f402185e6261c1ed868510ba191c08b811102ca10ac0088951004200cc3428a35028611a455a40858e522dcc04986d6806f001c342800f10ba191c608803700df2f9c0374071891a00ac7ab40378d0a191c60882ef13e200dc042845300e1024e0fd8dfd196610342188144810b1a1400189910c8e30441798979010a0e843b18739091a16d435e849c810b1a1403840378c8e1a1401b89cc8053003400586850c8e001c7458c11001e21741ff896d12be061456b80290e5201dc2ac808519fa170c4aa80910e720e14069848d1c660e044a98d6d028604a404987c5193e08f40ff86670862152405681f1012f0c642ec81748127254c3948935058e085419084370176152203bc6850c8e061421d895f182201dc4ad8b810526018c0c183f11aa500a6003895f12da002c342800f1d1621740068029010a33f42e1895501221ce41c28d97091a0df409284e7048e02261948174810b257c4b686850c8e3a2c03ccc1100df15ac1494053893a123435e402992be1a143238c1100ee256c5c08a3f0525002e00680071d16003c507800f000e258c00b89ef0052002c06c857b1bea000c4ca80530e8601646b7897c80b30d6c1ed8bbf08e60222029c00f000e258c69989ef08ea2f9c2b58052801721b423a8d3317ce045c3fa81110fb21f2408e8003132a15641ff800b128e31cc02c8d6f12fa0d6c1ed878d011224a435f842b01b6152405a8c91022a0e140d4840e80b315ac699847517ce014e55388e680171c940fd800b1a16359c4218f550ad601643998c4a8053003c0038963002e00a44f7404982ee088c0974029805237d4436800308ea2f9c6998995022e01243958b8f0cb21cd45db85b506bd00a643683ff000611d45f38d33132a045c014894718e601243958b8f091a15ac3a185d90bd205d447382f11ade3c7c4be404990da0bcc0b2897d08560d6c1ed8088805311d46998be7022e1fd408887d90f92041c0fd800b1eaa2a342b582f30e560b140668204802f39d43a1400d87fe001c745800f12d6283451186850c8e06143cf80170052156402487291bda014c1b4816900de26146b68129025a021464f88070faa09bc03c86a9091a00346f584310a9202d405d830d16fe0e141da838106fe02b41418319048e05d2006c6850c8e06143cf87291ada04b44148129193e1f946f6887d0daa01841d2830d016a003421b8ab480f328540918437161501be0188a0c80a726746058a0d0d0a191c0c2879f13ee2f8404287d5025201243948ded0ab208f418a80530d5201bc64f8ab504e2117421b8b470a9224c405a80bf0176324408a8375070a06a41da840e80df15140494053941a061409d87cb025a201c50a8c7303c23052024ca0d0c8e30fc395899d05e62614018c35b117e37e2014ca231d1627dc012cb2513b1005e511800f141a) (ReplayFast.packedGroup 6 0x284c01b800114422804505800d1d3a002400589690076275c2f7853f0066266c596898315da2714021c58509b900ee0008a21003a284c6118a011416191c0068e9d00121d440058969143e21e4019899b0032260c179803b0b6a374c146853d1dfa1ac439d84bb0742041c3e782bb063a0f4c200403b801615e456484e7001615e400082ed1426280450f801303a600ec29a8638807715e402d801303a6191416582cf06f60bb4209803b03de3592009cac90c7e18ec0e581c50a6a004c6fd8416803300641ed802908fa0042015c05b0af23cdc03481d309ce0b2c1bd807d070500760008a01141628840068e9d0012287c0058969003a253401589d70a7e227c4cd8b2d13060f6c02180490069010e20e89d680571d442bc802b13361b740e2860907be012431f402b8af225345008a1f071e0ab43608982803b00045058a21001a3a7400487510016287c176804d13ae17bc015804310ee072c1d48429084a0d6c00e849a809b003474e800b0af200ac37284e70dba039c024824280130024012c00100160cac4b480df011a266a004c0010012308c4b48a01141618d4004800b000e0cac012404b800e0cac07e8b2103b6015c0e5835708b201d427382a4804b000450589d719b2308c0058a010cc62a0c22380571389001e012800680730bb41ad881f145200ec196842107ca040c6f3400d807200040068a2114320004004886b13ad01263b68dd305d60e9c21340438002275c29f800b03b61052004c001143e002c4b4832b00121142006c00d007300044b48879001618945008a1f05de284a012c76d0af20cac19f84a508120c4c253400d8002288450c8039001600044b480250dc2280413c8a1f09b2282c36289830e6a1aa450f88790b7a16fc006403980022864370800b0002287c5008a19004a1b3c368896900720424362898306d2282c3548a01143e21e43b1800d9ade0bcc323800c807328045058647143e286436786d10d5221e42df80030d8a260c1798d6f001b003439540258eda15e4195833f000a18fc1de8a2b0ae1002e0008969004a002c69686e31daa0b0401c89d70a7e0fda005c001143200044fa8a1f004a0b042dc800a804b000450c802500023a2c4fa8001143e26c44b48a0107d2010c022cc231471010e4b489b11442287c43c80430bb2177c246807f0779010e5178aa50e92050c699847517ce0442012c001004a01064eb8e8b14422c944fa40379de22532018cc7300e100960008a19000228040128031032a2532018c001140200940188a0b13ea288474589691c62260c50f887904a100ce00083d880633a2c51089f512d21a1c34489c5129a15ec0188c230736271450f88791a6611d45f38111154a1d0c3a285eb00b2050c1e88982806325a450f8003133631cc00240298d7e097475d40259d1600044fa8a010052282c0128c23142600c40008a0112d2287c5c38bb70b6a35940f781fb129a1a6c11d808f0456089c12383bd02f2054c0a88f3a80633a2c000839a804b0004012402b80020fa2014ce8b144227d450f80251846284c4298647170e16d43a185d903d205e2012c3e9000a27d45108e8b18e50016038848d09ce0c6c0444001800200144ff4017865600941a482f1179500160008a03000a1b8c0d9801713523a84191401780020014371800f171e134400b82c11956273a00bc039000b00044b08a03140a1d4c00b8005094500961958178800b1aa40008025139e005c4d480050c4a280c502896115ce294c27780030ea6328c64c883d04da050c09a87e71006203c3de86d300be360c14e85c50376103417d40258002280c00b8a050ea6258425180011406005c4d48a05000a15e470686c112f500860ed8e070069005e0008a03002e00844e782351409008600b8001140628140078021171e27f40d98024804f06cc3b1809119e61ac42de81170982165402240258ea61d0c39a85910d610086002800f000227ec0108df5009a3d7a010c017000a1db40008a03140a1d4c00789fb12c221a400187631326315404189bd004217d4362897b1e2636940a1813b0f8a0c5c2a3872b0a2a3b8c2de86010e6a02c405b830f0ce2352c0ef40218516280a00bc0050eda00045018a050ea6003c4fd89610656001c01080171ebd0086195876d140628143a98003132600247438017810e1d0a004c48d00e20ce4004400786561db42bc8041067e18fc31d84c91642072c2988abf090a366c2ab40058002280c502875312c227b400289a9150e000450180051d4227b45028961054626a44f68a03140a1d4c2518a0300062b9c4c985b503b2014c4bd4005800227b45018a05054600044f68a03140a1d4c6398001140a280c3a9800f13f627b400286831bea3d7c0108aa512c2000c4c989270d1a15644348007002e011c39287270cde25ec6d18171064100862bd82ed00a20d8409c80d7063e012200bc00113da280c3a989610006264c015848d008e37ec4bd8f130e56219c501875317ce2a946d28d6d028604a477187ab0f8a327c2e0820101162a3405a80d116fa0434039837c800b00045018a050ea631cc0008a0514061d4c00789fb154a258400189930ab221a4003802b091a011c6fd838112f63c4c0028da51ada19443298143033a02b404b8742800f280c502875313fa06cc3a185eb06a900160008a030ea6)) (q (ReplayFast.packedGroup 6 0x117a004c003000e07341b08009000a3a743a8823107ce004429c8dad08460b9c0f68012801b00140018967000e3a7400684de802705f41d840118c16006a006c3e11a55000e00289670002007c43a8a09000e189451289ff05de000c50889990c160f6c50e802316a2005a003c00512ce0014003800b97f20002003c0070013007c0004007800e0604004801b17361be2003c00512ce001450e89f3000e000c4cc878d11262752004c0050152286a003ca1b000b002400f80050cda001c09f800b12d226c468283470dd216944a68835125e288438983ef1b32266a005c009000e007c07a8004800f001c0048005003e38c40c589690696027449740078012001400f8e31013a11ea002c009003e001437181550036001c09f825908a1001e0038005001208dc00f40078012007c00286e300360554003806d08a204fa003c009003e00143b4833106050016003800b001a00144eb8a211402004c4b48009125e0d1c4d8876d069625344eb8879143e007c198802103b616140218a1303d60bd41c7801100d216d419580650a7e17bc1da819880230024198876d003e0bb41f2801c801b002c4b48009001a34144a6800513ae001c00f8a010022004e0d889c4801b001c3b6800b12d2287c004801f00921142005c009000e003412d876d000a002c4ad896d1952368400985d90bde0cac590844280270a2c4b5400d801200340708353186a042c005896d12d61d4c002895b12c6001c312801f12c23684008895908ce0fc475f85f715ae0172008c587004a1a7c07885d500790036003876d000a002c4ad896d001a17642f7832b0991003600589630012001c002895b003e3afc4ac876d00f5002e0038009069e0d3412c800b125224cc004834f069a096400589310ea6007c4938685069e210449883310eda0d3417683e50c4a0bbc016400b8eda002400f8a7b039a207c2c383fa800f00140208005000e258c745896d12c225ac4248076800f00241a6834f000a01b4745801f0016001c4908925126624c449489270bca191c3428747060e0ed407580310365002e74580d9001628145118a0f13f227244ed8647000601ac183899f008e1332005ce8b01b200340058e8703662e3c183400d9cee3d72005c003001626544e8886b008d002e005804718e60cdc4dd400b931a35ec75f898a800f1a7c06b40058012007c002800712d203144b480090662007c256892f0696253450f8019000607aa003c0050012002c006896312da25ac3a9884900120cc400f84ad08f6001c4b08019007e07aa006c009000a002c00f8331095a11ec00c80ea8017107c00f4005800a27d44b48e8b0012007c1988a01006624bc1a58347129a26c40068011001627140098df9004e06f43b7400b8d3e00ac2bd825714c215bc297800a8023004406f84da801b25a4004892f068e26c41a5894d143e007c001899b07b600a4006801106360edc6fd837702f100ce1988c6b168e146c0198d49078100ce6358b470a36091c0198d05027a2532019c0f91d161e3405e899a805711cc23b881f00210016004806d07fe3a2c002802b109225b44b5895f013e0db2015c009005601b400f8331069e249c494868501d6009c6fc820b182a00b636e892a801703fc1e04005801201b41ff8e8b003e0c54016884912da25844b58ca91b42257c4b18c11154a00cc4aa800b000a2592019ccfd17c20a4a016c02b001201b4745834f124e24c449486470d0a0c1c0758005036500ae004806d003e0cc427a402781fe0522012c5370059004e50f85b91d8d00361ed878d054d002e3a28743039e3052004c0010012002c01982031335002600480011442002c5008013001a1d440128c8a801b004c00480011442287c4b48027001a26c2013c00b000228043b68025804e38c44c180331336016c01b804f0049009e3b6894d00aa1a544e240138012000400589691402282c32386870d1227144a680130ea2322c0ed802713060bcc1ec899b0042012c40c802b068a374c15282e509cd00ae29b8585005618ec03483c8804f002c0008969143e010c228401d921e00e2009c0011442287c00984f90002287c4b480091416000c4cd800b14021a1c4e28689129a191c43c876d003a284c013804a803b076c3618a1f056e00d2009c00b000200245008a0b0d0e2714344894d12d2287c06f899b00862e0c0c98a1f170626c44b4894d0b0a037c4cd86c500a200f40268a38801300040048a18801b1b840224009800200244d88a21143e00340008a210012322c50f8969000600ec00989d71336002c435801c80a3050450f404d8a6e007436186dd012a0fbc1ac84390aae115422c83bf19f20534064403d8a6e1a7c028803d01e214440e4401d8656007201dc001105d0076202848d06a20f32009c001143e25a400489b11916002c2bc801304fe28e436e8c22802726c45108a1f001b38344c14009800225a400687511d3a002400e801313ae00ec0268982809f275c29f85ef165e24ba026c2f30dc23364655403b8002003474e801d001625a4225894d0dc2280401d8a1e80930f6c0e681a306ba3c12009c00b000225a45008a1f0066266c01b894d002600ee7788a12802715e430a84e700921bdc0e98012806f185427385791c62016c01b80130ae2374c0808d42806f1bb40e9401d800225a45008a1f003a) (q (ReplayFast.packedGroup 1 0x259c003801f000a000c1a6802f09bd001e0078003800a286c00180050016259a001c00500063a741608967000e00344ea853f00120a244c082f3002a) (ReplayFast.packedGroup 0 0xa28640028967000609640004003800a28640028a1b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h106 h119 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,(R (R Z4150 u114 114) u124 124),Z868,Z868⟩,Z1590,Z2411⟩,⟨⟨(R u7 Z295 7),Z3937,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1043,Z1789,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z521,Z4005,Z521,Z521⟩,(R u57 Z1235 57),Z1958,(R u119 Z2855 119)⟩,⟨⟨(R u7 Z691 7),(R Z4073 u56 56),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1479 u89 89) u125 125),Z2256,Z3325⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,(R Z4166 u124 124),Z924,Z924⟩,Z1635,Z2433⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3953,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1089 70),Z1833,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z560,Z4022,Z560,Z560⟩,(R (R Z1346 u59 59) u155 155),Z2011,Z2903⟩,⟨⟨(R u71 Z729 71),Z4090,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R (R Z2301 u61 61) u173 173),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,(R u65 Z1673 65),Z2485⟩,⟨⟨(R Z391 u137 137),(R Z3971 u56 56),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1142 71),Z1869,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z604 u5 5),Z4039,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1384,(R u57 Z2078 57),Z3221⟩,⟨⟨Z771,Z4108,Z771,Z771⟩,Z1541,Z2343,Z3472⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3921,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1002,Z1749,Z2560⟩,⟨⟨Z480,Z3987,Z480,Z480⟩,Z1194,(R u6 Z1914 6),(R u119 Z2833 119)⟩,⟨⟨(R u6 Z644 6),(R (R Z4056 u90 90) u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3277⟩,⟨⟨(R u1 Z804 1),Z4134,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1564,Z2386,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z897 u90 90) u114 114),(R Z4154 u56 56),(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,(R Z1612 u160 160),Z2415⟩,⟨⟨(R u71 Z302 71),Z3941,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1053 u69 69),Z1799,Z2651⟩,⟨⟨Z526,(R Z4009 u124 124),Z526,Z526⟩,Z1286,(R u7 Z1973 7),(R u119 Z2887 119)⟩,⟨⟨(R u7 Z700 7),Z4077,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1485,(R u106 Z2264 106),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3817,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z929,Z1639,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3959,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1097 70),Z1841,Z2700⟩,⟨⟨Z574,Z4026,Z574,Z574⟩,(R (R Z1371 u89 89) u123 123),(R Z2035 u56 56),(R u57 Z2928 57)⟩,⟨⟨Z739,(R Z4095 u114 114),Z739,Z739⟩,Z1510,Z2317,Z3412⟩⟩,⟨⟨⟨Z161,(R Z3907 u90 90),Z161,Z161⟩,(R Z976 u148 148),Z1696,(R u57 Z2493 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3975 u126 126),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1150 71),Z1880,Z2760⟩,⟨⟨Z613,Z4043,Z613,Z613⟩,Z1388,(R Z2086 u42 42),(R (R (R Z3236 u55 55) u59 59) u191 191)⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,Z1546,(R u106 Z2356 106),Z3500⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3925 u114 114),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1013,Z1758,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z490,Z3991,Z490,Z490⟩,Z1202,(R u6 Z1921 6),(R u119 Z2837 119)⟩,⟨⟨(R u6 Z651 6),(R (R Z4060 u90 90) u124 124),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R (R Z2196 u59 59) u171 171),Z3299⟩,⟨⟨(R u65 Z824 65),(R Z4138 u126 126),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,Z2390,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,(R Z4158 u56 56),Z903,Z903⟩,Z1623,Z2420⟩,⟨⟨(R u71 Z310 71),Z3945,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1065 6),(R (R Z1820 u44 44) u164 164),Z2661⟩,⟨⟨Z530,Z4013,Z530,Z530⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1993 71),(R u119 Z2891 119)⟩,⟨⟨(R u7 Z706 7),Z4082,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,Z2278,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z937,(R u1 Z1649 1),Z2464⟩,⟨⟨(R u1 Z373 1),Z3963,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1103 70),Z1848,(R (R (R Z2721 u55 55) u61 61) u181 181)⟩,⟨⟨Z578,(R Z4030 u126 126),Z578,Z578⟩,Z1375,Z2045,Z3173⟩,⟨⟨Z751,(R Z4099 u124 124),Z751,Z751⟩,(R (R Z1532 u90 90) u126 126),(R (R Z2327 u105 105) u125 125),Z3424⟩⟩,⟨⟨⟨Z187,Z3911,Z187,Z187⟩,Z986,(R Z1718 u42 42),(R u57 Z2502 57)⟩,⟨⟨(R Z443 u42 42),Z3979,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u119 (R u71 Z1156 71) 119),Z1886,Z2771⟩,⟨⟨Z622,Z4047,Z622,Z622⟩,Z1392,(R u122 (R u106 Z2160 106) 122),Z3264⟩,⟨⟨Z787,Z4126,Z787,Z787⟩,Z1552,(R u106 Z2362 106),Z3519⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3929,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1027 u5 5),Z1773,Z2610⟩,⟨⟨Z503,Z3997,Z503,Z503⟩,Z1213,(R u70 Z1935 70),(R u119 Z2841 119)⟩,⟨⟨(R u70 Z667 70),Z4064,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2219 u105 105) u123 123),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z847,Z4142,Z847,Z847⟩,Z1573,Z2395,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,(R (R Z4162 u56 56) u124 124),Z913,Z913⟩,Z1631,Z2425⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3949,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),(R (R Z1825 u44 44) u164 164),Z2679⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4017,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1333,(R u119 (R u71 Z2000 71) 119),Z2896⟩,⟨⟨(R u71 Z721 71),(R Z4086 u56 56),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1494,Z2289,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z949,(R u1 Z1658 1),Z2470⟩,⟨⟨(R u1 Z382 1),Z3967,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1118 7),Z1852,(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨Z596,Z4034,Z596,Z596⟩,Z1379,Z2059,(R (R (R Z3181 u58 58) u61 61) u190 190)⟩,⟨⟨Z760,Z4104,Z760,Z760⟩,Z1536,Z2332,Z3445⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3915,(R u6 Z255 6),(R u6 Z255 6)⟩,Z998,(R u106 Z1730 106),Z2542⟩,⟨⟨(R Z468 u90 90),(R Z3983 u90 90),(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1186 u56 56),Z1895,Z2783⟩,⟨⟨Z633,(R Z4051 u90 90),Z633,Z633⟩,Z1400,Z2170,Z3270⟩,⟨⟨Z792,(R Z4130 u126 126),Z792,Z792⟩,Z1559,Z2382,Z3546⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3933 u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1035,Z1778,(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨Z510,(R Z4001 u114 114),Z510,Z510⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R u119 Z2846 119)⟩,⟨⟨(R u70 Z674 70),Z4069,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,(R u106 Z2250 106),Z3319⟩,⟨⟨Z858,Z4146,Z858,Z858⟩,Z1579,Z2401,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,(R (R Z4151 u114 114) u126 126),Z872,Z872⟩,(R Z1608 u160 160),Z2412⟩,⟨⟨(R u7 Z296 7),Z3938,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1045,Z1794,Z2647⟩,⟨⟨Z522,Z4006,Z522,Z522⟩,Z1237,(R u7 Z1965 7),(R u119 Z2856 119)⟩,⟨⟨(R u7 Z694 7),(R Z4074 u124 124),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1480 u89 89) u125 125),Z2258,Z3327⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨Z925,(R Z4167 u126 126),Z925,Z925⟩,Z1636,Z2434⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3954,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1091 70),Z1837,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z563,Z4023,Z563,Z563⟩,Z1353,Z2016,Z2911⟩,⟨⟨(R u71 Z730 71),Z4092,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1502,(R (R Z2302 u61 61) u173 173),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,(R u65 Z1679 65),Z2486⟩,⟨⟨(R u65 Z396 65),(R Z3972 u56 56),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),(R Z1874 u5 5),Z2753⟩,⟨⟨Z609,Z4040,Z609,Z609⟩,Z1385,(R u57 Z2080 57),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u191 191)⟩,⟨⟨Z772,(R Z4109 u56 56),Z772,Z772⟩,Z1543,Z2345,Z3488⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3922,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1003,Z1751,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z481,Z3988,Z481,Z481⟩,Z1196,(R u6 Z1915 6),(R u119 Z2834 119)⟩,⟨⟨(R u6 Z647 6),(R Z4057 u90 90),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1423 u90 90) u124 124),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3280⟩,⟨⟨(R u1 Z806 1),Z4135,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1565,Z2387,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,(R Z4155 u124 124),Z898,Z898⟩,(R Z1613 u160 160),Z2416⟩,⟨⟨(R u71 Z303 71),Z3942,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1056 u69 69),Z1803,Z2655⟩,⟨⟨Z527,(R Z4010 u124 124),Z527,Z527⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1976 7),(R u119 Z2888 119)⟩,⟨⟨(R u7 Z701 7),Z4078,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2267,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z931,Z1640,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3960,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1099 70),Z1842,Z2706⟩,⟨⟨Z575,Z4027,Z575,Z575⟩,(R (R Z1372 u89 89) u123 123),Z2038,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z745,Z4096,Z745,Z745⟩,(R Z1528 u90 90),(R (R Z2323 u105 105) u125 125),Z3413⟩⟩,⟨⟨⟨Z162,(R Z3908 u90 90),Z162,Z162⟩,(R Z977 u148 148),Z1699,(R u57 Z2496 57)⟩,⟨⟨Z421,(R Z3976 u126 126),Z421,Z421⟩,(R u119 (R u71 Z1152 71) 119),Z1881,Z2761⟩,⟨⟨Z616,(R Z4044 u56 56),Z616,Z616⟩,Z1389,(R u122 (R u106 Z2155 106) 122),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191)⟩,⟨⟨Z781,Z4123,Z781,Z781⟩,Z1547,Z2357,Z3501⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3926 u114 114),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1019,Z1760,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z493,Z3992,Z493,Z493⟩,Z1204,(R u6 Z1923 6),(R u119 Z2838 119)⟩,⟨⟨(R u6 Z653 6),(R (R Z4061 u90 90) u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1430,Z2203,Z3300⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1570,Z2392,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z4159 u124 124),Z905,Z905⟩,Z1625,Z2421⟩,⟨⟨(R u71 Z311 71),Z3946,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),(R (R Z1821 u44 44) u164 164),Z2662⟩,⟨⟨Z538,Z4014,Z538,Z538⟩,(R (R Z1295 u58 58) u154 154),(R u119 (R u71 Z1994 71) 119),(R u119 Z2893 119)⟩,⟨⟨(R u71 Z714 71),(R Z4083 u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,Z2280,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3896,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z939,(R u1 Z1650 1),Z2465⟩,⟨⟨(R u1 Z376 1),Z3964,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1105,Z1849,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨Z579,Z4031,Z579,Z579⟩,Z1376,Z2049,Z3178⟩,⟨⟨Z752,(R Z4100 u126 126),Z752,Z752⟩,(R (R Z1533 u90 90) u126 126),(R (R Z2328 u105 105) u125 125),Z3427⟩⟩,⟨⟨⟨Z188,Z3912,Z188,Z188⟩,Z987,(R Z1719 u42 42),(R u57 Z2503 57)⟩,⟨⟨(R Z446 u42 42),Z3980,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1163,Z1889,(R Z2776 u56 56)⟩,⟨⟨Z625,(R Z4048 u90 90),Z625,Z625⟩,Z1393,(R u122 (R u106 Z2162 106) 122),Z3265⟩,⟨⟨Z789,Z4127,Z789,Z789⟩,Z1553,(R u106 Z2366 106),Z3521⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3930,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1028 u5 5),Z1774,(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨Z504,Z3998,Z504,Z504⟩,(R u57 Z1220 57),(R u70 Z1938 70),(R u119 Z2843 119)⟩,⟨⟨(R u70 Z668 70),Z4065,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2220 u105 105) u123 123),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z849,(R Z4143 u56 56),Z849,Z849⟩,Z1575,Z2396,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,(R (R Z4163 u56 56) u126 126),Z916,Z916⟩,Z1632,Z2427⟩,⟨⟨Z315,Z3950,Z315,Z315⟩,(R u6 Z1074 6),Z1826,Z2680⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4018,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1339,(R u71 Z2002 71),Z2897⟩,⟨⟨(R u71 Z723 71),(R Z4087 u124 124),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1496,(R (R Z2297 u61 61) u173 173),Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z950,(R u1 Z1659 1),Z2482⟩,⟨⟨(R u1 Z383 1),Z3968,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),Z1860,(R u119 Z2729 119)⟩,⟨⟨Z599,Z4035,Z599,Z599⟩,Z1380,Z2060,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨Z761,Z4105,Z761,Z761⟩,Z1538,Z2333,Z3446⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3916,(R u6 Z256 6),(R u6 Z256 6)⟩,Z999,(R Z1742 u114 114),Z2545⟩,⟨⟨Z474,(R Z3984 u90 90),Z474,Z474⟩,(R Z1187 u56 56),(R Z1900 u69 69),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u6 Z638 6),(R Z4053 u90 90),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,Z2181,Z3271⟩,⟨⟨(R u1 Z795 1),Z4131,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,Z2383,Z3547⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3934 u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1037,Z1780,(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨Z513,(R Z4002 u114 114),Z513,Z513⟩,(R u57 Z1229 57),(R u70 Z1950 70),(R u119 Z2847 119)⟩,⟨⟨(R u70 Z676 70),(R Z4070 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),(R u106 Z2251 106),Z3320⟩,⟨⟨Z860,(R Z4147 u114 114),Z860,Z860⟩,Z1584,Z2404,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z895 u90 90) u114 114),(R Z4152 u114 114),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,(R Z1609 u160 160),Z2413⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3939,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1048,Z1795,Z2649⟩,⟨⟨Z524,(R Z4007 u56 56),Z524,Z524⟩,Z1274,(R u7 Z1967 7),(R u119 Z2857 119)⟩,⟨⟨(R u7 Z695 7),(R Z4075 u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,(R u106 Z2260 106),Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3811,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z926,Z1637,Z2435⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3955,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1093 70),Z1838,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z564,Z4024,Z564,Z564⟩,Z1365,Z2022,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z732 71),Z4093,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1505,Z2306,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z973 u148 148),(R (R Z1687 u105 105) u113 113),Z2487⟩,⟨⟨(R u65 Z399 65),(R Z3973 u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u119 (R u71 Z1146 71) 119),(R Z1875 u5 5),Z2758⟩,⟨⟨Z610,(R Z4041 u114 114),Z610,Z610⟩,Z1386,(R u57 Z2081 57),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u191 191)⟩,⟨⟨Z775,(R Z4110 u124 124),Z775,Z775⟩,Z1544,(R Z2351 u42 42),Z3489⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3923,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1004,Z1752,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z484,Z3989,Z484,Z484⟩,Z1198,(R u6 Z1918 6),(R u119 Z2835 119)⟩,⟨⟨(R u6 Z648 6),(R Z4058 u90 90),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1424 u90 90) u124 124),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3283⟩,⟨⟨(R Z814 u145 145),(R Z4136 u56 56),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1566,Z2388,Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,(R Z4156 u126 126),Z900,Z900⟩,Z1619,Z2418⟩,⟨⟨(R u71 Z308 71),Z3943,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,Z1806,Z2656⟩,⟨⟨Z528,(R Z4011 u126 126),Z528,Z528⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1988 71),(R u119 Z2889 119)⟩,⟨⟨(R u7 Z703 7),Z4080,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,(R Z2274 u124 124),Z3355⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3854,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z933,(R u1 Z1644 1),(R (R Z2460 u44 44) u176 176)⟩,⟨⟨Z368,Z3961,Z368,Z368⟩,(R u70 Z1100 70),Z1846,Z2707⟩,⟨⟨Z576,(R Z4028 u56 56),Z576,Z576⟩,(R Z1373 u123 123),Z2042,Z3070⟩,⟨⟨Z746,Z4097,Z746,Z746⟩,(R (R Z1529 u90 90) u126 126),(R Z2324 u105 105),Z3415⟩⟩,⟨⟨⟨Z163,Z3909,Z163,Z163⟩,Z979,Z1705,(R u57 Z2497 57)⟩,⟨⟨Z424,Z3977,Z424,Z424⟩,(R u71 Z1153 71),Z1883,Z2762⟩,⟨⟨Z618,(R Z4045 u124 124),Z618,Z618⟩,Z1390,(R u106 Z2156 106),(R u119 Z3257 119)⟩,⟨⟨Z784,Z4124,Z784,Z784⟩,Z1549,Z2359,Z3505⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3927,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1022,Z1763,Z2594⟩,⟨⟨Z496,Z3995,Z496,Z496⟩,Z1207,(R u6 Z1924 6),(R u119 Z2839 119)⟩,⟨⟨(R u70 Z661 70),(R Z4062 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,Z2214,Z3310⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4140 u114 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1571,Z2393,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z4160 u126 126),Z907,Z907⟩,Z1626,Z2422⟩,⟨⟨(R u71 Z312 71),(R Z3947 u90 90),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),(R (R Z1823 u44 44) u164 164),Z2663⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4015,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1322,(R u71 Z1997 71),(R u119 Z2894 119)⟩,⟨⟨(R u71 Z717 71),Z4084,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1492,Z2281,Z3375⟩⟩,⟨⟨⟨Z88,Z3897,Z88,Z88⟩,Z942,(R u1 Z1653 1),Z2467⟩,⟨⟨(R u1 Z377 1),(R Z3965 u114 114),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1110,Z1850,(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨⟨Z580,(R Z4032 u90 90),Z580,Z580⟩,Z1377,Z2051,(R (R (R Z3179 u58 58) u61 61) u190 190)⟩,⟨⟨Z755,Z4101,Z755,Z755⟩,Z1534,Z2329,Z3441⟩⟩,⟨⟨⟨Z189,Z3913,Z189,Z189⟩,Z992,(R u106 Z1721 106),(R u57 Z2505 57)⟩,⟨⟨(R u106 Z451 106),Z3981,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1168,Z1890,(R Z2777 u56 56)⟩,⟨⟨(R Z627 u69 69),(R Z4049 u90 90),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R u122 (R u106 Z2163 106) 122),Z3267⟩,⟨⟨Z790,(R Z4128 u56 56),Z790,Z790⟩,Z1555,(R u106 Z2368 106),Z3524⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3931 u56 56),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1032,Z1775,(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨Z506,Z3999,Z506,Z506⟩,(R u57 Z1223 57),(R u70 Z1940 70),(R u119 Z2844 119)⟩,⟨⟨(R u70 Z670 70),Z4067,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1454 u61 61) u157 157),(R Z2221 u123 123),Z3317⟩,⟨⟨Z854,(R Z4144 u124 124),Z854,Z854⟩,Z1576,Z2398,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R Z4164 u56 56),Z919,Z919⟩,Z1633,Z2430⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3951,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),Z1828,Z2683⟩,⟨⟨Z554,Z4019,Z554,Z554⟩,(R (R Z1344 u59 59) u155 155),(R u119 (R u71 Z2003 71) 119),Z2899⟩,⟨⟨(R u71 Z726 71),(R Z4088 u126 126),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1497,(R (R Z2299 u61 61) u173 173),Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z951,(R Z1661 u161 161),Z2483⟩,⟨⟨(R u1 Z385 1),Z3969,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1124 7),Z1863,Z2736⟩,⟨⟨(R Z601 u5 5),Z4036,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1381,Z2061,(R (R Z3184 u58 58) u190 190)⟩,⟨⟨Z763,(R Z4106 u114 114),Z763,Z763⟩,Z1539,Z2337,Z3469⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3919,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1000,Z1746,Z2548⟩,⟨⟨Z477,Z3985,Z477,Z477⟩,Z1190,(R Z1901 u69 69),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u6 Z641 6),(R Z4054 u90 90),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,Z2183,Z3274⟩,⟨⟨(R u1 Z798 1),Z4132,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1562,Z2384,Z3550⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3935 u126 126),(R u7 Z292 7),(R u7 Z292 7)⟩,Z1039,Z1783,(R u119 Z2627 119)⟩,⟨⟨Z516,Z4003,Z516,Z516⟩,(R u57 Z1231 57),(R u70 Z1951 70),(R u119 Z2849 119)⟩,⟨⟨(R u70 Z679 70),Z4071,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),(R u106 Z2253 106),Z3321⟩,⟨⟨Z863,(R Z4148 u114 114),Z863,Z863⟩,Z1586,Z2409,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z896 u90 90) u114 114),Z4153,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,(R Z1610 u160 160),Z2414⟩,⟨⟨(R u71 Z301 71),Z3940,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),Z1798,Z2650⟩,⟨⟨Z525,(R Z4008 u56 56),Z525,Z525⟩,Z1280,(R u7 Z1971 7),(R u119 Z2858 119)⟩,⟨⟨(R u7 Z697 7),Z4076,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,(R u106 Z2262 106),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3816,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z928,Z1638,Z2439⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3956,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1095 70),Z1839,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z567,(R Z4025 u114 114),Z567,Z567⟩,(R (R Z1370 u89 89) u123 123),(R Z2034 u56 56),(R u57 Z2927 57)⟩,⟨⟨Z735,Z4094,Z735,Z735⟩,Z1509,Z2311,Z3390⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R Z975 u148 148),Z1693,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),(R Z3974 u124 124),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R Z1876 u5 5),Z2759⟩,⟨⟨Z612,Z4042,Z612,Z612⟩,Z1387,(R u57 Z2083 57),(R (R (R Z3234 u59 59) u61 61) u191 191)⟩,⟨⟨Z777,(R Z4111 u126 126),Z777,Z777⟩,Z1545,(R Z2355 u42 42),Z3491⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3924,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1005,Z1754,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z486,Z3990,Z486,Z486⟩,Z1200,(R u6 Z1920 6),(R u119 Z2836 119)⟩,⟨⟨(R u6 Z650 6),(R (R Z4059 u56 56) u90 90),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1427 u90 90) u124 124),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3298⟩,⟨⟨(R u65 Z821 65),(R Z4137 u124 124),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1567,Z2389,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z4157,Z902,Z902⟩,Z1620,Z2419⟩,⟨⟨(R u71 Z309 71),Z3944,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),Z1812,Z2657⟩,⟨⟨Z529,(R Z4012 u126 126),Z529,Z529⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1991 71),(R u119 Z2890 119)⟩,⟨⟨(R u7 Z704 7),Z4081,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,Z2276,Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z935,(R u1 Z1647 1),(R (R Z2461 u44 44) u176 176)⟩,⟨⟨(R u1 Z370 1),Z3962,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),Z1847,Z2710⟩,⟨⟨Z577,(R Z4029 u124 124),Z577,Z577⟩,(R (R Z1374 u89 89) u123 123),Z2043,Z3172⟩,⟨⟨Z749,(R Z4098 u56 56),Z749,Z749⟩,(R (R Z1530 u90 90) u126 126),(R (R Z2325 u105 105) u125 125),Z3417⟩⟩,⟨⟨⟨Z164,Z3910,Z164,Z164⟩,Z984,(R Z1715 u42 42),(R u57 Z2499 57)⟩,⟨⟨Z433,Z3978,Z433,Z433⟩,(R u119 (R u71 Z1155 71) 119),Z1884,Z2770⟩,⟨⟨Z619,(R Z4046 u126 126),Z619,Z619⟩,Z1391,(R u122 (R u106 Z2157 106) 122),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z786,(R Z4125 u114 114),Z786,Z786⟩,Z1550,(R u106 Z2360 106),Z3517⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3928,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1025 u5 5),Z1768,Z2598⟩,⟨⟨Z500,Z3996,Z500,Z500⟩,Z1212,(R u6 Z1925 6),(R u119 Z2840 119)⟩,⟨⟨(R u70 Z664 70),Z4063,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2217 u105 105) u123 123),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z845,Z4141,Z845,Z845⟩,Z1572,Z2394,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4161,Z911,Z911⟩,Z1629,Z2424⟩,⟨⟨(R u71 Z313 71),(R Z3948 u90 90),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),(R (R Z1824 u44 44) u164 164),Z2667⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4016 u90 90),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1327,(R u71 Z1999 71),(R u119 Z2895 119)⟩,⟨⟨(R u71 Z720 71),Z4085,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1493,Z2283,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,(R u1 Z1655 1),Z2468⟩,⟨⟨(R u1 Z379 1),(R Z3966 u114 114),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1116 7),Z1851,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z590,Z4033,Z590,Z590⟩,Z1378,Z2054,(R (R (R Z3180 u58 58) u61 61) u190 190)⟩,⟨⟨Z758,Z4103,Z758,Z758⟩,Z1535,Z2331,Z3443⟩⟩,⟨⟨⟨Z190,Z3914,Z190,Z190⟩,Z995,(R u106 Z1724 106),(R u57 Z2506 57)⟩,⟨⟨(R u106 Z460 106),Z3982,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1174,Z1892,Z2782⟩,⟨⟨(R Z628 u69 69),(R Z4050 u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u106 (R Z2165 u105 105) 106),Z3268⟩,⟨⟨Z791,(R Z4129 u124 124),Z791,Z791⟩,Z1558,(R Z2379 u126 126),Z3545⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3932 u56 56),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1034,Z1777,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z507,Z4000,Z507,Z507⟩,(R u57 Z1225 57),(R u70 Z1944 70),(R u119 Z2845 119)⟩,⟨⟨(R u70 Z673 70),Z4068,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨⟨Z856,(R Z4145 u126 126),Z856,Z856⟩,Z1578,Z2399,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,(R (R Z4165 u124 124) u126 126),Z921,Z921⟩,Z1634,Z2432⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3952,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),Z1831,Z2692⟩,⟨⟨Z556,Z4020,Z556,Z556⟩,(R (R Z1345 u59 59) u155 155),(R u119 (R u71 Z2004 71) 119),Z2902⟩,⟨⟨(R u71 Z727 71),Z4089,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,(R (R Z2300 u61 61) u173 173),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,(R u65 Z1670 65),Z2484⟩,⟨⟨(R u1 Z386 1),Z3970,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),Z1866,(R u119 Z2742 119)⟩,⟨⟨(R Z602 u5 5),Z4038,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1382,(R u57 Z2076 57),Z3211⟩,⟨⟨Z768,Z4107,Z768,Z768⟩,Z1540,Z2339,Z3470⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3920,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1001,Z1748,Z2551⟩,⟨⟨Z478,Z3986,Z478,Z478⟩,Z1191,(R u6 Z1912 6),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u6 Z642 6),(R Z4055 u90 90),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,Z2185,Z3276⟩,⟨⟨(R u1 Z802 1),(R Z4133 u114 114),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1563,Z2385,Z3560⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3936 u126 126),(R u7 Z294 7),(R u7 Z294 7)⟩,Z1041,Z1786,(R u119 Z2639 119)⟩,⟨⟨Z519,Z4004,Z519,Z519⟩,(R u57 Z1232 57),Z1952,(R u119 Z2850 119)⟩,⟨⟨Z686,Z4072,Z686,Z686⟩,(R Z1478 u125 125),Z2254,Z3323⟩,⟨⟨Z866,(R (R Z4149 u56 56) u114 114),Z866,Z866⟩,Z1587,Z2410,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
