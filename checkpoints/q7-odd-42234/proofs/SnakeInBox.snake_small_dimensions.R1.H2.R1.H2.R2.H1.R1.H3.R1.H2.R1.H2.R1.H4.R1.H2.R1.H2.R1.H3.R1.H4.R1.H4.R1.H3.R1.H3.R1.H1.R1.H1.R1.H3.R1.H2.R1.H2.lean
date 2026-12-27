import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 128653061865496) (lf 548869) (lf 548869)) (lf 16040468655) (lf 14027448519) (lf 9372026984762097385646)) (node (node (lf 1319057) (lf 126456722931776) (lf 1319057) (lf 1319057)) (lf 31339772715033) (lf 16711885001) (lf 1925339)) (node (lf 120407194820755) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3162407)) (node (lf 88255274378863047984037892) (lf 127007083520195) (lf 136905372803273) (lf 13422878792))) (node (node (node (lf 1122437) (lf 16107044904) (lf 1122437) (lf 1122437)) (lf 1080969475564863632) (lf 16174948553) (lf 958547)) (node (node (lf 46732801187861) (lf 14362001492) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719513) (lf 68725718605853) (lf 2089199)) (node (lf 14832345237) (lf 140200551866551) (lf 1062977070777794724) (lf 3309935)) (node (lf 88859811120685952352403462) (lf 3837319124235667931144) (lf 68726792478821) (lf 16912539772))) (node (node (node (lf 237585) (lf 138550545711156) (lf 237585) (lf 237585)) (lf 4279896855820162596884) (lf 1761367) (lf 7852564565)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 12913148743045081579550) (lf 2072769)) (node (lf 14966579355) (lf 12953575585) (lf 1071984270166769830) (lf 12885991488)) (node (lf 3837174991453258285064) (lf 8560262142083443753096) (lf 139104396091621) (lf 13422960712))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4353710854812276670486) (lf 48934106603593) (lf 545000433883217976)) (node (node (lf 101715094462601) (lf 136354877866086) (lf 101715094462601) (lf 101715094462601)) (lf 103916399665325) (lf 1827025) (lf 3260685)) (node (lf 12953329821) (lf 55531042054213) (lf 66527500738633) (lf 16912449541)) (node (lf 11879686315) (lf 7315628109) (lf 69826438324271) (lf 16644186232)))) (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 16040714443) (lf 508967238281003056)) (node (node (lf 1812111379) (lf 138551351017536) (lf 1812111379) (lf 1812111379)) (lf 35737953542169) (lf 1117012018962432152) (lf 2072701)) (node (lf 981886983952621714) (lf 69823216705591) (lf 4280131071041755430948) (lf 3277119)) (node (lf 125906229502117) (lf 118211393151171) (lf 1117024664621465800) (lf 14362402902))) (node (node (node (lf 73735) (lf 100067638165556) (lf 73735) (lf 73735)) (lf 3557187603) (lf 5704933443) (lf 974899)) (node (node (lf 99516339658901) (lf 15704342612) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184565) (lf 14832853197) (lf 2089213)) (node (lf 4228128799) (lf 9371810785588751548574) (lf 4353927054535982596166) (lf 1089543)) (node (lf 127005875364007) (lf 119310502125765) (lf 62129722662989) (lf 10201735192))) (node (node (node (lf 1286289) (lf 109963377180726) (lf 1286289) (lf 1286289)) (lf 103916265447573) (lf 4353854988144777773078) (lf 8121147495)) (node (node (lf 118209782210711) (lf 131956025983066) (lf 118209782210711) (lf 118209782210711)) (lf 33539064504349) (lf 14967070879) (lf 1974465)) (node (lf 8191210140627843104918) (lf 12953559201) (lf 66527500755045) (lf 14362001413)) (node (lf 10994736874783114616866) (lf 129206509478091) (lf 139104127590573) (lf 14362484822))) (node (node (node (lf 1302663) (lf 125356808634426) (lf 1302663) (lf 1302663)) (lf 104465954168998) (lf 48934106505241) (lf 16712016089)) (node (node (lf 7969714099905612644488) (lf 136355146301546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557138589) (lf 1810593) (lf 3211535)) (node (lf 3422871587) (lf 125907840311491) (lf 66528037642281) (lf 10200743943)) (node (lf 12684992677) (lf 14027432133) (lf 132507192090855) (lf 17046839422)))) (node (node (node (node (lf 1335443) (lf 12885426216) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 8781650092566125297862) (lf 508966138500743216)) (node (node (lf 10403111059) (lf 119860189937736) (lf 10403111059) (lf 10403111059)) (lf 66524279119897) (lf 14832853195) (lf 563013732344234044)) (node (lf 6241624093) (lf 69823216672799) (lf 130307766132933) (lf 3342673)) (node (lf 1026919682631049348) (lf 7896134315035445444742) (lf 495455339820105770) (lf 15435874311))) (node (node (node (lf 1122439) (lf 12080283700) (lf 1122439) (lf 1122439)) (lf 31339638579221) (lf 51133264076821) (lf 531488534281470002)) (node (node (lf 1237015) (lf 17046683732) (lf 1237015) (lf 1237015)) (lf 1116998273120780468) (lf 16980353181) (lf 17114800321)) (node (lf 4228112407) (lf 35738356260921) (lf 4353927053985891008550) (lf 10201636888)) (node (lf 1035927981531652230) (lf 128107132035269) (lf 68726792429645) (lf 12080783412))) (node (node (node (lf 1679493) (lf 125356540198966) (lf 1679493) (lf 1679493)) (lf 103366442524820) (lf 119311441649815) (lf 8523800663)) (node (node (lf 7896026205551422750854) (lf 126459138850916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738221977645) (lf 17114587343) (lf 3195139)) (node (lf 10625473221738958618640) (lf 13624713411) (lf 62129454243913) (lf 15301910628)) (node (lf 1053937981860438178) (lf 129206509461699) (lf 69826572574827) (lf 15302008932))) (node (node (node (lf 1695903) (lf 136351925076026) (lf 1695903) (lf 1695903)) (lf 1515577) (lf 66526426865689) (lf 136904768684216)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9298023808194401697964) (lf 6913040483) (lf 3211543)) (node (lf 93469629776035) (lf 1026930679425286276) (lf 136904835916005) (lf 12080021511)) (node (lf 1433647) (lf 15906611405) (lf 140203907735759) (lf 102264782405656)))) (node (node (node (node (lf 1089541) (lf 14630469672) (lf 1089541) (lf 1089541)) (lf 62126769446953) (lf 14027448521) (lf 16175145137)) (node (node (lf 46732801122323) (lf 131954818023496) (lf 46732801122323) (lf 46732801122323)) (lf 66524279021593) (lf 51133398294605) (lf 69826908110942)) (node (lf 14832345243) (lf 106115691372703) (lf 129757943210180) (lf 3309923)) (node (lf 56628003282983) (lf 1646665) (lf 62129722712165) (lf 16107233392))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 31339638464533) (lf 4280059004650550607892) (lf 8121131061)) (node (node (lf 100615582834835) (lf 128657222615126) (lf 100615582834835) (lf 100615582834835)) (lf 279256166205636634) (lf 69825364451407) (lf 16980582641)) (node (lf 10805829783) (lf 292766964886405152) (lf 131407143297191) (lf 12214255621)) (node (lf 57727649128487) (lf 7969930299079227113608) (lf 132507057873101) (lf 12483436602))) (node (node (node (lf 918828892453732484) (lf 136351656640566) (lf 918828892453732484) (lf 918828892453732484)) (lf 4353710855362368127014) (lf 118761685827734) (lf 7986667575)) (node (node (lf 3246879176145877762056) (lf 138553766936676) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 68723839311901) (lf 140202699579551) (lf 3350935)) (node (lf 10805829785) (lf 46734143692867) (lf 57731273269289) (lf 16107044869)) (node (lf 4094009387) (lf 1679437) (lf 69826438324327) (lf 15704662122))) (node (node (node (lf 270353) (lf 12885590080) (lf 270353) (lf 270353)) (lf 66524279136309) (lf 14564384921) (lf 2072763)) (node (node (lf 120407194837147) (lf 139654889193596) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808193998979228) (lf 7181492323) (lf 3211553)) (node (lf 29140078370853) (lf 56629748359235) (lf 136904835915977) (lf 12483354682)) (node (lf 7449600047) (lf 7449747535) (lf 140203773452463) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131951596797976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452199) (lf 16040730831) (lf 1974385)) (node (node (lf 1450129) (lf 128655746220096) (lf 1450129) (lf 1450129)) (lf 66524279136297) (lf 14564270233) (lf 1925307)) (node (lf 837756402579759250) (lf 69823350956087) (lf 1876069) (lf 3309863)) (node (lf 99517413499043) (lf 118211393167559) (lf 1117024664621465828) (lf 688135))) (node (node (node (lf 1220741) (lf 16643981352) (lf 1220741) (lf 1220741)) (lf 3691421747) (lf 8855378520966094717072) (lf 958515)) (node (node (lf 86321931657363) (lf 14630469716) (lf 86321931657363) (lf 86321931657363)) (lf 136902151184567) (lf 68725718556749) (lf 2089183)) (node (lf 14832607389) (lf 140200551833775) (lf 1892455) (lf 3252619)) (node (lf 100617059360931) (lf 3837319128084159971336) (lf 68726792478797) (lf 17046683655))) (node (node (node (lf 368657) (lf 139650057355316) (lf 368657) (lf 368657)) (lf 4279914870218672078868) (lf 52232775721031) (lf 7852564533)) (node (node (lf 100615985488019) (lf 125358956118106) (lf 100615985488019) (lf 100615985488019)) (lf 35738222026805) (lf 14967070935) (lf 2040049)) (node (lf 12819095703) (lf 106115557171377) (lf 130857387475110) (lf 13422862408)) (node (lf 3837174995301750325256) (lf 12175256455500821782594) (lf 132507057823949) (lf 688145))) (node (node (node (lf 1302673) (lf 12482936890) (lf 1302673) (lf 1302673)) (lf 105015777091735) (lf 66526426882133) (lf 4464643554372395663416)) (node (node (lf 119307280490633) (lf 138553901154406) (lf 119307280490633) (lf 119307280490633)) (lf 103916399665309) (lf 14966988961) (lf 3293453)) (node (lf 12953329817) (lf 55531042086981) (lf 66527500738601) (lf 16912523388)) (node (lf 11611234469) (lf 13758980293) (lf 69826438291535) (lf 16912449553)))) (node (node (node (node (lf 1204359) (lf 12080021544) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 14966972615) (lf 4169459615997977296944)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 66524816023605) (lf 1794139) (lf 68727262249052)) (node (lf 6241361947) (lf 69823216705583) (lf 3984965149814424109092) (lf 3350935)) (node (lf 810742502000967812) (lf 127007486173379) (lf 1117024664621449416) (lf 14630838362))) (node (node (node (lf 188423) (lf 102266661453876) (lf 188423) (lf 188423)) (lf 3959873587) (lf 5704933395) (lf 811091)) (node (node (lf 702645114753925252) (lf 16107044948) (lf 702645114753925252) (lf 702645114753925252)) (lf 136901614280857) (lf 16980353243) (lf 17114833089)) (node (lf 6375612447) (lf 9371810785588751483038) (lf 4353927054535982596134) (lf 1089553)) (node (lf 819750800901554310) (lf 128106595147973) (lf 62129722662957) (lf 327697))) (node (node (node (lf 1417361) (lf 12214501430) (lf 1417361) (lf 1417361)) (lf 101716973625493) (lf 4353827965996922093590) (lf 8121147479)) (node (node (lf 6715326495144419672198) (lf 136354072559706) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570860085) (lf 14967038159) (lf 1144052860462170304)) (node (lf 1318945) (lf 12953526433) (lf 57731273498697) (lf 14362386518)) (node (lf 96218878664867) (lf 120410282221763) (lf 9298240007368015970476) (lf 14630469649))) (node (node (node (lf 1433735) (lf 126456320278586) (lf 1433735) (lf 1433735)) (lf 104465954168982) (lf 66526426882073) (lf 16712016057)) (node (node (lf 7969822190145161576596) (lf 138554169589866) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139101174472885) (lf 1777873) (lf 3260687)) (node (lf 11208532131) (lf 125907840344261) (lf 62129453998121) (lf 10201653272)) (node (lf 15906218149) (lf 15906513101) (lf 140203907735783) (lf 10200875032)))) (node (node (node (node (lf 1597587) (lf 13422362664) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 12396576851988690042896) (lf 16175194345)) (node (node (lf 84672462880915) (lf 125357748158536) (lf 84672462880915) (lf 84672462880915)) (lf 35737953443865) (lf 14967070875) (lf 2072813)) (node (lf 10805813403) (lf 96111964126363120197550110) (lf 130307766132901) (lf 3277149)) (node (lf 1368103) (lf 8486430125394151096454) (lf 16040960235) (lf 15436144742))) (node (node (node (lf 1237127) (lf 117659824472116) (lf 1237127) (lf 1237127)) (lf 33538661834789) (lf 48933972254741) (lf 8389599349)) (node (node (lf 47832447000599) (lf 119861129461846) (lf 47832447000599) (lf 47832447000599)) (lf 1116998273120780440) (lf 1135028616763637916) (lf 2089201)) (node (lf 6375596055) (lf 292768064666533936) (lf 131407277777095) (lf 327685)) (node (lf 26940786663461) (lf 128107668906181) (lf 68726792429613) (lf 12214255633))) (node (node (node (lf 1417373) (lf 126456051843126) (lf 1417373) (lf 1417373)) (lf 101167217803412) (lf 122609976533143) (lf 8523800631)) (node (node (lf 1253401) (lf 128658162139236) (lf 1253401) (lf 1253401)) (lf 35738221977629) (lf 122610245099727) (lf 3219847)) (node (lf 10625612834976808796176) (lf 13624729795) (lf 62129454243881) (lf 15435874309)) (node (lf 1053944579064430763) (lf 129207314800843) (lf 69826572574823) (lf 15435874321))) (node (node (node (lf 1695919) (lf 138550948364346) (lf 1695919) (lf 1695919)) (lf 35737953558581) (lf 66526426767385) (lf 2089213)) (node (node (lf 1269787) (lf 139654083887216) (lf 1269787) (lf 1269787)) (lf 9298023808194401697948) (lf 7181475939) (lf 3195163)) (node (lf 1351717) (lf 1026932878448541828) (lf 128108608659657) (lf 12080701492)) (node (lf 3288719399) (lf 8707854109071898132676) (lf 131407411994831) (lf 105563317338136)))) (node (node (node (node (lf 172037) (lf 15301640232) (lf 172037) (lf 172037)) (lf 132504104607917) (lf 16174948559) (lf 8892402629997261095088)) (node (node (lf 29139004497941) (lf 136352864600136) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719541) (lf 68725718605909) (lf 69826908110910)) (node (lf 10805813397) (lf 140200686117047) (lf 129757943210148) (lf 3309933)) (node (lf 56628540153895) (lf 44535120453701) (lf 68727060930667) (lf 16643981319))) (node (node (node (lf 40134926082057) (lf 128654940913716) (lf 40134926082057) (lf 40134926082057)) (lf 2213861519564692815892) (lf 4280040988602572242964) (lf 8389566565)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 270248416591036442) (lf 69825364451359) (lf 2072825)) (node (lf 12819112095) (lf 106115691421881) (lf 130857454854342) (lf 12214902838)) (node (lf 2066251531580122365960) (lf 8560226109437932765320) (lf 139104127639781) (lf 12885426193))) (node (node (node (lf 253969) (lf 138550679928886) (lf 253969) (lf 253969)) (lf 4353710855362368126998) (lf 999917878962077846) (lf 2039929)) (node (node (lf 84122774184073) (lf 139653278580836) (lf 84122774184073) (lf 84122774184073)) (lf 68723570810925) (lf 9371950412022486253726) (lf 3178765)) (node (lf 12953329823) (lf 55530236715075) (lf 66528037642341) (lf 16107217008)) (node (lf 3288703013) (lf 6241755211) (lf 61030076833871) (lf 16107044881))) (node (node (node (lf 401425) (lf 117660629778496) (lf 401425) (lf 401425)) (lf 35737953558569) (lf 136903762043081) (lf 2089195)) (node (lf 102814874558611) (lf 1564735) (lf 6913024067) (lf 3277089)) (node (lf 55528357437477) (lf 56630151028807) (lf 136905372803301) (lf 12885426183)) (node (lf 11879702699) (lf 6375989319) (lf 9372026984762366017742) (lf 119856968712216))))) (node (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 13893198023) (lf 62129856946281)) (node (node (lf 1712273) (lf 131954281152576) (lf 1712273) (lf 1712273)) (lf 66524279136281) (lf 16711884953) (lf 1794235)) (node (lf 981871590655615122) (lf 69823350956079) (lf 59930162274341) (lf 3195179)) (node (lf 125905692565667) (lf 127007486189767) (lf 1080992019110461640) (lf 1106004))) (node (node (node (lf 1351813) (lf 16912449576) (lf 1351813) (lf 1351813)) (lf 3959857203) (lf 5839167571) (lf 974947)) (node (node (lf 99516071190675) (lf 15301640276) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297241) (lf 68725718556701) (lf 2089151)) (node (lf 8117414157133615939732) (lf 140200551833759) (lf 61029942616103) (lf 3187075)) (node (lf 127005338427555) (lf 3837319128084159954952) (lf 68726792478765) (lf 17046757502))) (node (node (node (lf 630801) (lf 102266795671606) (lf 630801) (lf 630801)) (lf 4279914871868140847124) (lf 52232775720983) (lf 7852433461)) (node (node (lf 118208171532435) (lf 126458467762266) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311931) (lf 14967070927) (lf 16712081601)) (node (lf 14966579351) (lf 12953559225) (lf 1908841) (lf 688133)) (node (lf 3837174995301750308872) (lf 113813212455107) (lf 132507057823917) (lf 1187924))) (node (node (node (lf 1433745) (lf 117660227125306) (lf 1433745) (lf 1433745)) (lf 101717107859607) (lf 48934106603545) (lf 545000433077911608)) (node (node (lf 119309428007061) (lf 139653412798566) (lf 119309428007061) (lf 119309428007061)) (lf 139100906021045) (lf 1826977) (lf 3326221)) (node (lf 7084274890716363292816) (lf 112713432342723) (lf 57731139051561) (lf 17046683653)) (node (lf 12684992683) (lf 14832738507) (lf 69826438291503) (lf 16912621692)))) (node (node (node (node (lf 1335431) (lf 12214255656) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 16040714439) (lf 508967238280806448)) (node (node (lf 10134659219) (lf 13422461000) (lf 10134659219) (lf 10134659219)) (lf 31339638497305) (lf 52233044189259) (lf 68727262249020)) (node (lf 4093911069) (lf 69823216705567) (lf 4280113054993776934948) (lf 3342667)) (node (lf 1026915284114751620) (lf 127008023044291) (lf 1925227) (lf 15301640199))) (node (node (node (lf 319495) (lf 105565196386356) (lf 319495) (lf 319495)) (lf 1482805) (lf 6107619411) (lf 811059)) (node (node (lf 810733704834072708) (lf 16643981396) (lf 810733704834072708) (lf 810733704834072708)) (lf 136902151184537) (lf 14832853149) (lf 17114800369)) (node (lf 4228112411) (lf 9371806279240076607646) (lf 4353900032388126785574) (lf 1187973)) (node (lf 1035923583015338118) (lf 110514274869385) (lf 68727060930637) (lf 1187880))) (node (node (node (lf 1679505) (lf 117659958689846) (lf 1679505) (lf 1679505)) (lf 103915996881045) (lf 4353854987594686316566) (lf 8121147447)) (node (node (lf 7895918115861830975622) (lf 138553095848026) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570860077) (lf 17114587351) (lf 3162371)) (node (lf 35736342749209) (lf 7121298999747529801888) (lf 57731273498665) (lf 14630821978)) (node (lf 129204361715875) (lf 129206375243971) (lf 1957999) (lf 14630920282))) (node (node (node (lf 1695879) (lf 128655343566906) (lf 1695879) (lf 1695879)) (lf 101167352037526) (lf 66526426865737) (lf 16711884985)) (node (node (lf 7969822186296669536392) (lf 139653681234026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100905971885) (lf 1777825) (lf 3293455)) (node (lf 11476967587) (lf 918844288368394372) (lf 66527500509225) (lf 327687)) (node (lf 15906349229) (lf 14832738501) (lf 132507192058063) (lf 98966247473176)))) (node (node (node (node (lf 1597603) (lf 688168) (lf 1597603) (lf 1597603)) (lf 62125695672361) (lf 12396716465226540220432) (lf 16175194321)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 66524816023593) (lf 999920078253801626) (lf 2072797)) (node (lf 10537361557) (lf 106115691405495) (lf 128108474179749) (lf 3318163)) (node (lf 30239321546787) (lf 8486466154191170060422) (lf 1071986469458493610) (lf 15704342535))) (node (node (node (lf 1368199) (lf 119858847760436) (lf 1368199) (lf 1368199)) (lf 33538661834773) (lf 4280059004650550607940) (lf 8121131109)) (node (node (lf 84023517438318590189256710) (lf 125358687682646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116998273120764056) (lf 1826911) (lf 17114734785)) (node (lf 6375858207) (lf 292768064666533920) (lf 131407277777063) (lf 1089576)) (node (lf 31338833174565) (lf 128106595131529) (lf 110016382146554406048989228) (lf 12215001142))) (node (node (node (lf 1679517) (lf 128655075131446) (lf 1679517) (lf 1679517)) (lf 103366241058964) (lf 122060287959238) (lf 7986798679)) (node (node (lf 48930482233367) (lf 131956697071716) (lf 48930482233367) (lf 48930482233367)) (lf 68723839311925) (lf 122610245099679) (lf 3227907)) (node (lf 88521357631641) (lf 111063963566275) (lf 66527500755017) (lf 15436128358)) (node (lf 1053944578930204834) (lf 981897982156300482) (lf 69826572574799) (lf 15436226662))) (node (node (node (lf 927837191354318982) (lf 139650460008506) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772813353) (lf 14564384969) (lf 2072811)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9298023808194401632412) (lf 6778806339) (lf 3277083)) (node (lf 29139809902627) (lf 1026932878649892996) (lf 136905372803303) (lf 12214255623)) (node (lf 7449485359) (lf 1695823) (lf 131407411994799) (lf 109961363914776)))) (node (node (node (node (lf 303109) (lf 15435874344) (lf 303109) (lf 303109)) (lf 864788446912544912) (lf 14027432137) (lf 974965)) (node (node (lf 46731190542357) (lf 138551887888456) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 51133398294557) (lf 69826907979838)) (node (lf 12684894365) (lf 105015911309487) (lf 127558718357668) (lf 3342701)) (node (lf 56628540137507) (lf 57729259987013) (lf 62129722712141) (lf 16644104312))) (node (node (node (lf 684626317392527492) (lf 131953475846196) (lf 684626317392527492) (lf 684626317392527492)) (lf 4279914871868140961828) (lf 4280059003001081724948) (lf 8389566549)) (node (node (lf 100615985504407) (lf 136353804124246) (lf 100615985504407) (lf 100615985504407)) (lf 12819341499) (lf 69825364418639) (lf 16980582593)) (node (lf 10671579287) (lf 12953575613) (lf 130857454854310) (lf 12483338298)) (node (lf 3837174995301750325284) (lf 8560262138234951729288) (lf 130307900350669) (lf 12886089792))) (node (node (node (lf 385041) (lf 139650191573046) (lf 385041) (lf 385041)) (lf 4353683833214512447510) (lf 122060220711062) (lf 545000433883349080)) (node (node (lf 119307280507029) (lf 128658296356966) (lf 119307280507029) (lf 119307280507029)) (lf 68723570810909) (lf 1827037) (lf 3195149)) (node (lf 106113677893785) (lf 55531042021443) (lf 62129454227529) (lf 16643981317)) (node (lf 7315267629) (lf 5436448837) (lf 61030076833839) (lf 16107315312))) (node (node (node (lf 663569) (lf 119859653066816) (lf 663569) (lf 663569)) (lf 35737953558553) (lf 119311441666201) (lf 2089179)) (node (lf 120407060603027) (lf 35738356244535) (lf 6913024035) (lf 3178789)) (node (lf 55528894308389) (lf 56630687899719) (lf 132506789388489) (lf 12886007872)) (node (lf 11879702695) (lf 7449862223) (lf 9372026984762366017710) (lf 125354526933016))))) (node (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 14966972619) (lf 508967238281003088)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 35737953542185) (lf 136903761928345) (lf 1144052859522465978)) (node (lf 981886983952629915) (lf 69823350956063) (lf 4280131071041755430980) (lf 3309867)) (node (lf 125906229436579) (lf 127008023060679) (lf 1117020816129425608) (lf 14362001415))) (node (node (node (lf 1613957) (lf 17046683688) (lf 1613957) (lf 1613957)) (lf 3557187619) (lf 6107603027) (lf 974931)) (node (node (lf 99516339626131) (lf 15435874388) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703129) (lf 12839352759550854397980) (lf 17114833137)) (node (lf 2214846487) (lf 9371810785588751548590) (lf 61029808365607) (lf 3219847)) (node (lf 127005875298467) (lf 114912455614661) (lf 68727060930661) (lf 10200743953))) (node (node (node (lf 9887797121271134814212) (lf 105565330604086) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103916265447589) (lf 4353854988144777773126) (lf 8523817079)) (node (node (lf 118209782145171) (lf 128657491050586) (lf 118209782145171) (lf 118209782145171)) (lf 33539064504365) (lf 17114587355) (lf 2040001)) (node (lf 14966841503) (lf 12953559217) (lf 62129454243941) (lf 1089620)) (node (lf 10994520702001000833058) (lf 120410416455883) (lf 139104127590605) (lf 14362001425))) (node (node (node (lf 1695889) (lf 119859250413626) (lf 1695889) (lf 1695889)) (lf 105015642742935) (lf 66526426882121) (lf 544999333566283832)) (node (node (lf 6789122479188201341064) (lf 131957099724906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557138605) (lf 1810649) (lf 3162383)) (node (lf 2617548835) (lf 125907571876035) (lf 66528037642313) (lf 17046741118)) (node (lf 11879686309) (lf 15906480331) (lf 110620845065368920025317422) (lf 17046683665)))) (node (node (node (node (lf 1597575) (lf 12482723880) (lf 1597575) (lf 1597575)) (lf 8781505959783715651750) (lf 16040845519) (lf 508967238012370992)) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (lf 66524279119913) (lf 52233044189211) (lf 68727262117948)) (node (lf 6241361941) (lf 69823216672815) (lf 4280131071041755185188) (lf 3178833)) (node (lf 1026919682161262724) (lf 127008023109831) (lf 495455339820105802) (lf 15301927012))) (node (node (node (lf 581639) (lf 109963242962996) (lf 581639) (lf 581639)) (lf 31339638579237) (lf 51133264076869) (lf 679987)) (node (node (lf 810733705035423876) (lf 16912449620) (lf 810733705035423876) (lf 810733705035423876)) (lf 864792845495992472) (lf 16980353229) (lf 2089209)) (node (lf 6375596059) (lf 1581121) (lf 4353927054535982366758) (lf 10200743941)) (node (lf 1035927981061849222) (lf 128107132035271) (lf 68727060930605) (lf 12080021521))) (node (node (node (lf 1417349) (lf 119858981978166) (lf 1417349) (lf 1417349)) (lf 103366442524836) (lf 122610110881943) (lf 8523800679)) (node (node (lf 7896026205551489900678) (lf 139652607492186) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723570860061) (lf 14967038111) (lf 3187075)) (node (lf 35736342732825) (lf 13356277955) (lf 66528037642343) (lf 15301640197)) (node (lf 837765199746654370) (lf 120410416439491) (lf 62129856929895) (lf 15301640209))) (node (node (node (lf 1433759) (lf 131953878499386) (lf 1433759) (lf 1433759)) (lf 104465886920854) (lf 48933972287513) (lf 136904835801273)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100905971869) (lf 999920078052524192) (lf 3326223)) (node (lf 11476983971) (lf 8412634141899923931268) (lf 132506789404901) (lf 1105960)) (node (lf 8707709976289488486564) (lf 15906480325) (lf 132507192058031) (lf 100065759117336)))) (node (node (node (node (lf 873787397950718084) (lf 14362001448) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446957) (lf 14027448525) (lf 16175145169)) (node (node (lf 46730922074131) (lf 128656283091016) (lf 46730922074131) (lf 46730922074131)) (lf 66524816023577) (lf 1810525) (lf 2089087)) (node (lf 12684861595) (lf 106115691372719) (lf 130307497435301) (lf 3342687)) (node (lf 56627600613411) (lf 8486466157489704943750) (lf 1941613) (lf 16107044871))) (node (node (node (lf 1630343) (lf 125356405981236) (lf 1630343) (lf 1630343)) (lf 29140480991253) (lf 3394597273064513765396) (lf 8121131093)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 1531963) (lf 69825364451415) (lf 2089153)) (node (lf 10805829787) (lf 292768064398032928) (lf 128108608413863) (lf 12080685108)) (node (lf 31339370061863) (lf 8560262142083443769540) (lf 132507057873125) (lf 12482723857))) (node (node (node (lf 1679533) (lf 131953610063926) (lf 1679533) (lf 1679533)) (lf 1499191) (lf 122060287959190) (lf 7986798647)) (node (node (lf 3246879172297385738248) (lf 136354743648356) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 68723839311917) (lf 140202699579599) (lf 3293443)) (node (lf 10805829789) (lf 1613893) (lf 66527500754985) (lf 15704342533)) (node (lf 1053944579064422562) (lf 1053955576194228418) (lf 69826572574767) (lf 15704342545))) (node (node (node (lf 139273) (lf 109964048269376) (lf 139273) (lf 139273)) (lf 31339772813337) (lf 16711885015) (lf 2072795)) (node (node (lf 87421711769747) (lf 139654620758136) (lf 87421711769747) (lf 87421711769747)) (lf 9298010295745849426076) (lf 6778806307) (lf 3178785)) (node (lf 55528894275619) (lf 1630279) (lf 132506789404873) (lf 12214919222)) (node (lf 4228243495) (lf 6376005711) (lf 140203773452495) (lf 10201235480)))) (node (node (node (node (lf 565253) (lf 15704342568) (lf 565253) (lf 565253)) (lf 1080961229026328720) (lf 132505178579145) (lf 958563)) (node (node (lf 46732801155093) (lf 139651399532616) (lf 46732801155093) (lf 46732801155093)) (lf 136901614297269) (lf 68725718605901) (lf 69826371108926)) (node (lf 12684861589) (lf 105015911309471) (lf 129757741613220) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 3837319128084159971396) (lf 62129722712109) (lf 16912449543))) (node (node (node (lf 900799099506311300) (lf 136351522422836) (lf 900799099506311300) (lf 900799099506311300)) (lf 4279914871868140961812) (lf 4280059004650550493204) (lf 8389566517)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844155546) (lf 69825364418591) (lf 2072817)) (node (lf 12819095707) (lf 12953575609) (lf 127558852591782) (lf 12885426181)) (node (lf 3837138962656239321096) (lf 8560262142083443769480) (lf 130307900350637) (lf 13422362641))) (node (node (node (lf 647185) (lf 105565599039546) (lf 647185) (lf 647185)) (lf 4353710855362368028694) (lf 1777753) (lf 545000433883349048)) (node (node (lf 101715631349911) (lf 131956831289446) (lf 101715631349911) (lf 101715631349911)) (lf 106115557187765) (lf 1827033) (lf 3244301)) (node (lf 10805813401) (lf 46734412161093) (lf 62129454227497) (lf 16644087928)) (node (lf 7315365933) (lf 7315497029) (lf 69826438324303) (lf 16643981329))) (node (node (node (lf 1187977) (lf 125357211287616) (lf 1187977) (lf 1187977)) (lf 66524816023607) (lf 136903762043033) (lf 2089147)) (node (lf 102815008776339) (lf 69823350956091) (lf 7181459523) (lf 3227941)) (node (lf 55528894341157) (lf 118210990497987) (lf 136904835899593) (lf 13422362631)) (node (lf 12819243183) (lf 14027448523) (lf 9372026984762365821102) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11dc22b86c70e5a1ef43f2804b009229943d8829f04a21a1417a49eb89e2153452849718f922a344f58970951715b43d649eb8f8a27ac3f4864715161f7426e84e70d92115c3de80c115252a56319899e92e31ed43f284dd15322a543e284e708aa0e1c3e0846d12e12a563da8a9913d61fa454587dd152a0c0c54b4a9995161f7413f8a978d921ef254aca9501621ed43f284dd08ae117c4b84a9593d61fa454a87bd0c8e1ed413f825f0faa066c3d64a9595161b243ee4a938d9e1ea24f5ca8b13d52a463d480c10f692a2e2738a8a951f169c3904a8b89ba2a2c54687e50c662a3c22b80c10f522a443ea86490f8a11c432e4a91951e137422b80c10f52115454583870f8211cc5198664951f2a343f28a8b0f6a1934319865f05061eb2546c4ab0d292a2e2b38a4f0f811a56024804d0d2a12ca4c3c5470c9e261a544c5cd0d352a1e17d8268950b15c429e4a8388e61992540c64b0ca21f8435787e8949f021403f85450a9e293c1df4a7f94e224ea53ec09108ad29ee2b38a7988da24ea53bc2ff0d3528a63208a2894eb1ea42b384830f81270e4e187d494e715bc28c4a718ad21eb2537c5d90d3129b6184869c94d709fc4b84a6988d625a2533c5a70d15299616a8a638c7e1a3a530c08100fe030452fc2a501dd29762e78a5b89f214a252cc2230479295e0cd81bc94ab190c0be894094a70d5c1dc4a5182fa1432527c3870fa929361c3857908f60efa525c47b0ce1292604f8240948f05f411e4a4584320cca521c7090f6929061b0850a947f13c43184a3d818228ee15080ee9473025421e46cf8c6e11c4367472d80921cb406080c7015527a632a89e8946f195421289e8946b020403f8271052e03bc3d44a3385321eb2518c17d048128be0be823a945b08640e149f188ca19144f84a2b84321822514c3610869289e2e6861a944b16842844a23884a10d2510c5d10d31287e2798a1d8b32142250dc357087528662128438942f156c3324a158456284e21286309423069c2a14a0f834e14fa506c5d90a51282e115825a94130a7c1274a07852a1eb2502c5d90a55280e14c866494030bf412d49ff8b421a324fec63509e616642ad85068da31c9c36846dd8dba01824fdc377089527e6111825a92cb027c4b249f78c92198a493c28b044a0b0c49346db8db6011a4fac2c10d1d27ce165868e93e310944f7c09f087127b633286470ace1fa44f5c6b30fb91b3e14b86608d9b1b3c36649e986fa111a4f3c2d50d1d279604f823e93c7166c345472186c2141a2f3c0610bce1bb438a87208d3f0bfc34f49e18b42141a179c35107c60dca178c2f300a60bc24efc3eb07d214624eec5ef034a14f24dfc38f137d276e1f6836c93b30e344ec853b08ba17bc2f680c900e9276600a838d0a7614fc2f781aa93af120423b888e93ab0fb41b949cd939a2754409855f112527562b5855d103527364e688d493a7151401280270e8615944e8c51d0ea1273e146803b01b1273644c85651041272e175825093930e1429d49c7852a19924e2c5770a79262e233898a9387155432e49c189960e0c22d49bf8bda14ea4dec5970a3126ee22f86649373139407749b78c96197a4dac56d0cc926ce2b1865e93630c0c34d49af8ad2197a4d6c47f0ce126ae18182588e13194c384452d86fa14b24d4c2ab0ce11c26181869c8627018418986eb0e3e1c224d3c4b7134b0bfc34e49a38c9613e42a7837d0a512686148896c933f191c33043f987ee0fe238bc387077d1bbe38b86d980c21b64377499d844a254a4a2c63f1289266e1a783929327193c4c94999853e19c24cbc5c300b126562ab865e9327178c34c49918c8e197a4c7c64f131b174c34c498b8c9619724c4c31b12ad261e2e9850f89e214a2285c50b0c3e143a4c2c31504d5260e10c81c493030e1c29d497f841201d21fcc3f90d3125f625a869892f7130c22b49798ba61a6a4bbc38708b514c62ec853092eb08ac12c4973896a1a724b8c64d12dd10fe34e83fd0d3510de21b8621087d25be31986608de71c9c379496d8c7219824b5c5d50d3125a6325866092cf12dc34e4965884a10ea4b1c29f04d52586162868e92bf172402c495d82da07424adc38d08b9256625a845692af0a6c135495589aa11724a9c01d003609024a8c37b0a5109163228240847708ec3118244929f18dc331494d884e10ea4a5c29f04d925261c385790a7d251e31c8662928b0894165823c928719041b0850c928313c4284493f8a3a146c1f785c500b124f628e851b07de0db249bc40d126d24ee31b865c9273191c34d4937841a01d248fc63f123d24d60cd852a9267166428349199232000a498c095048124be059825a9253066c12c46e9800605fc49446dd8dd21b4e02386d30db924b62e7852a8d9b1b34001492b800624a602386cd0e4a1b6a493c639047924962a7865c9247194c184869a9243169c48fc2d50d1924761c3845492371954294491980c21b4439386e8922f1ba4030466781e6199a48ac27f0cbd199e04a80928ccb199c30e86649227030422c49118a9e243e324865e921b18d42ad865e921718dc33049098516211a483c903108e241614a880c92070a0c13f8810920323fc423828b105123fe13c827f105923f647e88d711c2151c47748fd91fa23442a788d491fb15242ad88de91f7197431a86371149) (ReplayFast.packedGroup 6 0x2dde5a6865e8fa71f4c3c886dc96eb15b44494b738182115a5b8c56d0cbd249e0b9892696df147428c81eb03152db64118b5b11dd2dae1508b69818209aa0d0c1c50386059c0d04b67833628125b2c85d0f16222a5b1c35702e614725b0c1ab002a05ac49e4b5f884a111a5aec8f1131a238a5adc219050e0cca5acc30904b52d5e206839096ab15c429d47cd861a0c2c36e40758f9a003c005800d00e92d4e458865111412d4646d865111692d3e5a782950516202a5a7c811051e20b25a6cb4d05060a3c4144b4d901609e44064b4b851e19823ccc2c30f312ca656e8b289693135c26c800e968f0bf41628332968b2d1440682990fdd2d1614282830fd52d0e42a85a110a12d0632e86470c9a217259fc8db0ac6209a59ec207041605c259dc1a50a852ce62bb853a95b32b6432e4b37806e00cc22c4b3588160e5a502c4f90c9e2812599cb2915ba29b4327885296630bfc184884695bb1a745368adc96572cac597c8ed0b42236a596ca6d10ae288442a4b2b91da2c9c46d49e195622782594c85f0e122112593c4f30a0d2c7658e88e70b422352536c65314d92c96012802304a52c8e2af856911ad00fe03f803e96432c7c406827d0fd52c7e149827b0fdd2c762cd85a711a52c6e3fd80b3109d2c66063826a960301540814abf806e00d42a1478982da1e224dbc569136d291e0be89448f4b214415287fc8f43094c12881e903191e762bc86708f3308941438a468f270bf413d83328f1f15fc338478b8cae1e123c4c1e303151e1611582fd04f624a23c0c17b12811df63208abe8ef3153c332477788c228da298c64f0a611dce3198990802f1d6c00b476f8e961de23b5c7470eed1d8e3a087728e9b1cec3b747278ec61daa392c75f0e4d1c8e3b387248e3f1d0c39147198e6e1c7a38ac7310e311c2e3aa87148e0b1d4438547018e6a1c1237fc73d0e0101d63a686fe80630084018403f804200fa01ec0210079003e0078074801b003403a400b801601d200bc799002d1de63c480168eef1e1400b47738efa005a3b7c777002d1dae3d080168e4f1e7400b47258f4a005a391c781002d1c7e3b980168e331dac00b47158f26005a385c78f002d1c163b780168e031de400b46ff8f16005a035c06b002d01a60348016806f00dc00b4035806a005a018c031002d01b60368016806700cc00b40478e16011a030c71500c1000e38a80028dc31c7c37046d78e3e1b5a36ac7230da91bb639186fe8dd71c9c38246e58e4a1c02280c7190a01018637680608dc31bac03040478dca011a36fc6df008d1b5e370804680071b5c00146d58daa000a572c6570a5d2afe2a58abe93b3003c4ec4ad1806e2b42490c63b1241026e31f809a95a7196456949ff8c7627fa4d1c5cf134514c627c8530959f151c5724ac9806e2b3a530c2a1159127ce31f89f294ab153452a40b5805602d20a9c07902a5054603c8150830300740c0419f805a067a0d0c02d0341104e03e8412882b01f420a4a4b8afe292a4edc47f14c1266e01b899a93ab009c4ed4423804e27521cbc037072d0e4601b8390872b00dc1ca4393806e0e4a1b8c02706e100fe018803e843f021421140ab804602aa056c0230159020e041821e843b020c10e4221810608820b2c08102c900f6018803c926f00dc49b40cb8066032a066c0330199033e01980ce836300d40d841ab806a06aa068c03301a10db6013836c815f008c0574191804a06420d7c035035d06b601a81ac86e7009c1b9436f804e0dba1bac02706e90636012818c831f00940c7418b804a062a563c02316010f5e1f183d6958b2b1c56242f3804e0bca58bc25f04b6064c31789fb0a812c562de851a9627015c17c4b118ab61972587c38f0a852c3617d869a9617064c1bb853e961312dc34c4b07896e228a373c6e700c1296e1be8a5a8137026c16e823e821f043c11f46e3808e1c543714b058b361a32581c37708a91b4636880029603023c08a80ac95ff05cc11e4afd8ba6229a57dc68303a12be632b819d09fa14aa57bc3e70b952bd61b3851895e70dfc22a4af184f22432577c4670cb92bb62d3868c95d7132c22a4ae987a20d52573c36b0a31265e2e2899695cb13c432785d30a552b8e2af8a2a95c308ac18482b895bf248c34d8add85fe211a56dcadb0ca619644604adb909a194442e4ad98c9619344264ad791ca194445b4329834e09ba193c32900de0c9a56ac4bf0d392b4e059846908952b461c88401081a186a567c31f126d12c615f8683040e0742257c4af09620162566c14706552b2e129824f023e02aa564c319017a09aa563c67d0d0a21d2562c8cf0cfe219a561c65709f218c2560c86d058a220a49ec93d004e147255fc4f10e412af627c852a9577190421a4ab980760e8255bc6570a5125fe01a897e8a4315ec2904ab5844a088c4224ab382861172558c4f109e62372557c17d0a111b9e39286e6955b089431843d786a20f5a555c64b0f8a2aa6231893a954f18d432e4aa5844a08f2551c0b108952a8632a84469537278c54b469595361a0434a4a9f8c7a299a54ec6410e412a6e36187c50fb22a343f287dd0b36125c54cc63d0d15163e2e7858e92e31a54255897095271684345497192e21f8434a8a930f6a1b0c35786c70fd21ef432983030d361f742e88a978d021f62549c7c912e21f8434a84dd092e)) (q (ReplayFast.packedGroup 6 0x1fe424784bf0dad026e11282cb0392026c165822517c21da43fc84bf094d0226165822501120a1c15d8bc901120a1c13a8bbd051a2dec25a89f317ea128c25286d3021612fc25e8bf682170f843638b7110f50226371810b13e612944ce84a30596126c112812f01120ae2085c99d02161b8e3638c070f7513fe2a985d31815123e25e8be10ff1026e11282cb03921fdc45084b701350b1e07a82c7059627cc346849b0b361b1c17f88830d0221f2163c2ff16f5043e16589f30d1a2fd42d6810f058d0f8636387f2858f2f0c25c87cc81eb1f6c3ac8797115603d414383e081eb0b2c4f9868d0946129416386e30e3603d452385b481eb089427f823f013203d2085c2cb13e6123c085412d96f21214377869d044a0b2c0e4812d051a1da43978b8f0fed04b611282cb0392254c0964b7b8d8e21e20e4c7a717c21f0a096c2cb0d1a16b45fa89f3021e07244f9849b025907263c1874503911bbe16582250ddd2de634e8b7905961a342d38bc716b6263413886710d8e2dea5e3cb5b178e2f2636387ba978f0b2c34685ad13e62fd45ad8bc7177a043c0e44bc78d8e1cfa5dec6c70ef504b616589f30d1a2fd42cd810f0b5a0c2c0964b798d3a0bfc1f0c6c7110905d65b6817516f22f3c3ae879b0fbe0f845de8bc7051a201423c88bd115a12fc25e86d793e62fd425284a30dad2ef65e78bbd0e252f1e5e78bbd0fbe1e6c3ae82cb044a042c5f084a7100a12fc23c88bc977b1f7c3cd875d0596089445686f3097a2fea1f0c3e116f22f3c13a8859051a201425a8b73117a12fc25e87df0f361d7416589f30d1a2fd42d688ad094a1b5e3698bf687c30f8436b871385962f9a36bcb79179e1f7c3cd875d05960894085812f094f300c5de43e196f22f3c253828d100a27cc5fa830910b21f7c3cd875d096a22b41f084bd16e622f2253cb79179e0b1c18488590fbe1e6c3ae84b5059608944f9868d021e16b436b87cd0e2612e425e84a7117a2f845e44b7991de22ac4f9828f044a0b2c11f8431169505d65b68c0516f2117c0ba8bc697f72f8445e847910092f1e5a588ee96f32db45bc81758d3a05d414787df0f361d744568b8f8d321754379c9f317ea0f8625284a30f9905d634e8175135e0f8445641758de62fec0ba46f3935e1e6a0bac6990baa2884185830d128a05d41638225059608fc5e389af115a2e3c3794bfb935e1f7a5bcc8ef17f622ec455828f0596089411f8be1012a200c0b18b7914da215a5bcc2a116f130661478c138ada1dca5b6cb6d18261aec4124c1785122792377c80317c222aa260c6ef09812ade27c85d9156d304e5b68c130d7623c45ad888898271b1c5b64a1f82fa287a5b6cb6d104a2084609881105fe1a6c2e88675103d3056236865c98272db436088249823133c2658b8a981f025421d4c0d9442207a5fbc917178e2fda605c07d00f6183a601c30b17ed257e2e3895e82a72e740be87ce824f049c0a94a3d82c611e451e4a0d89f228325fdc8ab08c62d2a5b6cc0317f62db25b8cb73108d2db65b88c09135e221c17f8b6c96e330244778b71113130166048c0b180a301e17f8c06981726944424c0397f61b2c6018c09851e0a1c4434c039806302434d85d1135e19d44744c0985fe2f3c4434c0785862912602c9af110d300e477828f0cbe23bc44282ff0a8a155c46f8b4b17fe22ec600ca8913012ffe23188aa97fb027c21d491d88ea24725b6c88705862db25fdc6c111ea2f3c4784bf98aea19c25fbc5d70d352fd61668bf38b5e1a325f8c9a510592fbe0cd897497db13f40cb852a97d70d441f1836e97d32d3c32f4be793e6123e112848f05712f96165822517c11c1e243878e825b1b8c38382cb044a04b25f1c51b0a3e15fc1b64be1851a27920e4c96b0f9904b64a2812d03910aee00d801d0485072615d817503912f7e2b8867097bb15e44c04bdb818609aa3cec4870f39297e060847f14bd2f6623d891c96b70bfc1618b5a97af16dc28c4bd58ade170428d4bd38162096a5e8c1a90a852f3e14789ae979b068c134410f844a043a164c5731301043e164810e97970b0c15c4bc996e620125e3c30d0616245a3c0c5b30f012d661158b58978b1ec4005800f001a1c621f0c49b13e504b609680888217089416589f30d1a0f841638bc302160ae204dc225059627cc34683e1058e026c5e1c4a70dae1c4a5e0c00d0e012efe0068724954b176447046f5818203b207acaa5058e05d44954089844a0b1c11f86d701121bd407a412f825e0ae25dec43f0dce27cc25184a5058e1b6a5ddc47f16e5085610a8608977312f44c94bb7907a174c41c4bb59076174441e40d9813a03625d9c36107412ec62bb89808da313dc27a86d0975f2d541c6893c975b05bc0e7495984b61a74058895897570db428f4ba9884a23025d3c88b05fa21725d2c0c117412e8e5cf81a708ba134c5c54ba188fa0e1c22c4b9f834e0e3c5c54b9d80ee01ec0e24b9b8f6a1ea44ed87c89733174c4404b9790fe2dec2bd85d311092e5646a85d111a52e4e44185d111092e460c98a04858f0b1c0bc8aa489ff10a427f8630971f08941648b8d814208fa5c5c00f001600d2379c6f30dd6072415d808901e92e262db8b878ade146a5c2c9a510f12e0e2f4853a970317444914b7f8ba6248a5bec225051a29225bdc87f0ae222025bcc0c101d5) (ReplayFast.packedGroup 6 0x30dc39242778e7609dc3a083031869035606a8c4185621cdc1388b24986f00240038005186e30f631b876a986f197c39a856313421d42610c63d0373126c34740d581aa30843af40d58e76096c12c82b10e6e09dc3a08023004a09541608335066603540dc86649867109c24d843898430ac439b82770e82008c0048007000a009412a82c10e020ccc10c86c30eb52f9e1be819b0ba62b920bcc2d102f208f25e9c2d1047a076c1994a01844609cc50043fb87f614a2158cc3d0ece2f4c39d82b10c9a30da5e9c2770e821cec0048007000a0bf433f86fe85631cec11182770e8209cc0028007001230cc3938c210e620ac43b78bd305aa11e4011802117cd30f613b8741000a001c0048c330e4e0b54610873105621dbc23c873b044609cc01180210ca60c0c12d80b117cd30ce13b87410e761aa43b38653184619140028009000e09cc35d86bf18661c924e8c46d0cc10ac615889d1186b1abc3b349d18012001c0028c210e620ac424289d10e4e3084398873b04ee1d0418182d504e6008c0108c3d17cf2f9c0744b8d893629924e8c6bb05611d1e16a833285631d1c39d865918421cc413b874104e6002400380050e4a118c158848313a2251a169c64505a62e324e8c743004e00942a2856113a106e60dc8734856308b413b8c210e6211041588c34987f174434d4c3d8e76196411182770e8209cc0048007000a02c412d82fd06061bfc33f8766986b008c010800501da03c409c80d0985f1a7421f84c098430014003800904ee1d0439d8c210e4a19343678746984f0b5431f89e498431d1c13b8741000a001c00486bb0e4e0b5431f873b044609cc4f24bf3813e091213bc27713a71b1c3af4279890a309a13bc2770046009413c873705be0952188c1ab0a8509e639d8c350ece002400380050e020c443a886c104f21c9a2efc5df0dcd0fe61fc841284f309e43b989a1804e00942a2851c8623158c13c86390ca6197a099c6530622096c099869c8e7b0b6c5f942778e7630d439e8277185e268439887670012001c00287250e4e058c0038005001230ac38c8279061208ac32980230042096c0588c2101d2117c38089d3128d26860048007000a1dac002800700121c9c6158009000e001439287190ece11c432989a0985f0014003800904ee1af43934c27855a123a611c009000e00143b542778e7a30d439d82770e6e309c611875e984f1cec61a82770e6e1d9c61386330ca630bc3304c3b89461a2a617c0230012001c002802504a60a9c617874684ef1d9c1158009000e001431f82cb04ee1b1c3928c3b047e27cc0048007000a10c43b54c3b8c7e194c330448f80460084247427780460084138827704f21cc43af8c39890a123a19dc25306760952619cc33002d30d661a873a986f1abc3af4c35800e00140048c350e321aac35886b50e4e1c9400b863f0c9a309c619cc330cbd30d6011802504a60d1412a4c338a8a009c012855b13a11cce2af87329847008c0128c22986318cc32f4c2f88e21c52616c657050626ba615c023004a0bac12a4c2988da1d1a613c27104f23096592873698470aa41294c21804600840b1848301d1043619b810d066525ae25e896a983f11c43b54c1d8e8e18dc32f4c1b89ca03a2523c027004a291a06ac14b0162008c010845f01aa03a43984c198c7218c2603c5e9176130162b1873497f70a3c39a4bf78c7226ca5f3c14b06692f9613d8a4497c314ec29f85ef03552f3e10c8b4692b3194c4ac44f78d761c9a27ac4f509ee1b32122c17d048906f610c81bc9793002400380050d8e1b0c3a08921002d2f1e10c85d30c111bd601180210de92dc65b88714978711dc33846698cd213ba5c7c2190f252de63a082870e692dc6146873496db191411f499d86fa13e44ce491b86fa246a577c5a7002d2b3e1b1835d1255291e2cb85a70a3e1d4250fc659125d273e319829912d126762e7891a85df16fc2de805885db0bb4177805892a710942328bfc925b10841df4397869e0e5a3e6c55f164d1cce3218a1e8e5f0b640a783388a13142438dc62d04791ba60bb86e88e27064c543439b89e2151c32785d3073614a2379c29f04d10e6e2e9864f0d320fec1cd802f0d361bcc09a854709e2169c31d8c0b0c0e1b9c387850707f60f74209439b8ba6151c27885a70c76181c1cd85068de707dc56746ef827a032a371c4f912591b5e289851507e5129e006800f0065123e0b180f0858f12e44c942bb88e6223207ac2c705fe026c24780f50d92221a07ac0f505fe026c15d8c190d9221da15dc0f505fe0aec59887f3051e1dcc4b7855708c622045d2887a891f0b1c5f280f487c317a429e42c785fe21e415dc6c90135072623789ce82eb12e434c410f896e22d207ac09b05fe1afc364888881372db4044882101361a7434d85d1103e1c4c340881881370bfc40886c705fe2044184880d1042208c07a809b096a0c2440688210eda1ccc3d5810f05221fac5b98817097a1bcc40a412f8ab6206a087c10f096a0c24406876d0e661eac37984bd102e2dcc3f5812d88e22682087c76d0e661eac087409b88be198414887eb0906026a085c2910fd503d641088150eda1eac3998b8e813700fc4098a3d0ace2bbc40b408996da08940ba812d01ea0b1c044848508ee026c397828d12a5026e11282cb0392026c14687690fee))) (q (q (ReplayFast.packedGroup 6 0x28cc3e88b8d0f622a542b8898f0fa92a56338829f148526f61ab89bc946729d43f286c3153e1f724f6c7a9146611c44b887c914ea1f94042808113da11d454a84ee93db1f043d48a3308e229d43f289ed08e225ba54ac4cd152a1fa2548c2c50d1928ce51987a887ef0fdc1fe8606951b174453b4a758d761f8435486bf14e924be181892e94eb1f140408a8d010a2f2425a84ef08be1b043de87e90c8e1f745488a7512752f263f486470fba288433a87d89747021404084ef098601343e44a918d9e1f1251ac27f146a0a5c5484b9f8ac22a9a5c5c253011a112a0eec1dd06652b2e565897093d3119c4f44a998b362a625bcc49b0d152dc63278a76966f169c28349e18c7627823b3c6410aba1d9a026cacb009a1f0432587c5151624ea555c0f101de023406843978b2e186a026c64b072e1f4431a804d0a8a2cda026c397010a01fc02683bf07820d3c1b94397872e1f54042807f0ae60efc1e087c506ee0d5c31b84250c9602140408447096a13bc24b8434872f11045558523010a01fc03385450aaa0e5c3e04b378cba2b2e23187c4872f0efc1cb83c092bb0c5414d8053157e045408d82bf069a1a0c0fd895d049d2afe14d825093a70b1442249a7908a21d45b3886c933f09b4290826a933b193c34d4997802602aa0f6c253049e047c0f6495f849e0b8617082e300b10fbe129824f0a36147408f83ef03db07b402c493f8d161a3c2d682cf0db5243e106832d00e217fa3c0c46913d11d9e2cc87208ebf125434281370226040a38dc71b0a191d5631d87808e3b1ed4006800b001e1d322dac0470e3a16d23a8c7a9001a003c00587148e97088c13982588e37187c38d47418b9e20ea176c3b313a9001600282ec8e77001460844a7800a129a39bc00512bd0bbe00282ee8e6b00145cf4731800a2e2a392c005174501ae002806a80d300140344033800a00ca036c00500d900d600280348dd3001459b4037800a00da271c005157d12be0028996891f0014257444b800a2b2a224c005127d0166002805885a315444ce427987c60f520ebc117020503560eb81ee804f078c0e74023800a008a012c2711321008e2e685d3157e1c2a010c18d04a900661b1835d0dd1002604f8244800f0324135400581aa002400380050032008439b8023053e0a7439d872480473094010c01908be008413880230e62123c5bc402380461d2c0048007000a11943b5402397f61d7c1388009000e00142258b708043006422f80d5004e008c0108009000e001461182790e4a11b423884630e3e1cc43b780c101d200943aa838708b6138c1dc4025804a1d440048007000a09e439287010ac6190c4874279804a1d440048007000a1aec5e44019804a1d4406a8009000e001413c844900321cc415282d0803303542248279004a1d440048007000a006439b829f05a11cae32589a680330014004800700321daa394c13d01991c6625b8a20803300943a8844904f203540048007000a00643b182a305a31c9438082418ac6199200cc09f004a1d4413c82d104f2027c39a8241004a1d443218019087509162b28244848300943a8817d0c8618bc120401984f2027c01287510e6a05f41978449045a034c15a864306c60d7412080250ea2190c3958009000e0064002862f0e5210e436d84a509ed0b46168817f04751bd632187988d57032413744498e820024003800508921d9c35886f488931d044e98449004a1d4431d8c0488931d0413c80250ea2002400380050e4e30ac38c86430d561d9c35e899f0e4910b62168448848b05f4122862d12851ca639480190452089c3664741800e001400487410deb1bd43924449896e1122602c279133d2c962a286648e830024003800509ee001c0028009164a1c643a086c3002e0094490875097932f24393492b860e1b7237ac279004a1d44602866484f30024003800504f21daa225c0d508fe1bd213cc007000a00241388b250e322de4225875f04f209c4003800500122c945b8871888971cd422580250ea203540048007000a158c14a893b0ec6191c495444b81aa00943a882710012001c002826b0e02158c14c893b0e62192c060876e825710942254129825204ac34e4a4785961a324d0c2a1018226123adc0c108f225ea3a1c46312d100963a1875f0d760092290c2090359014610c85530c11013e23b80cc804b001c00280090e861d7c0288719004e0094393863f009e1d9c2908a470ae21c04385864f01121bfc4d0851e8a43001400380090e4e1d0c3af80510e32009c01286c50a421d042cb891e809f1d0c3af804f0d5a1d6a027c603004e0094027851e9853082c0d6405181aa008c012829f04a5013e02780510cf6172a60ec66b04d1291e01380250a39268602780510d0619e42e54743983a1d5401280270a3a15cc3a18009000e001438089a1148d307e15081630699291e5238c290cc930760048007000a1c0452389a10c92307258bc4630ed5291e138828f1849056e0ad84ee92570c6c3b3473b983e1c52172c1f705c9059e0b4816704790b960f9833285630d6449542778cb22c5a06ac0d50e7619343af865318690356002800700120ac439b873b01aa08ac37f82770e4e188c011802504aa0b041728017148e1a32172c2e50d861d7a172cc41186d09de011802505ca095206ac0d5000a00240038c4104ee) (ReplayFast.packedGroup 6 0x10fc2f341dd83be077262fc2710cbd317631d863f106d316e1388253169915262a4881b0aae23422a4c5490ac620720f6c8d90ac62092012c02503d9257e012895e87df00941f74005804a001239dc0250e75129e01284a68e6f009439b42ef804a0bba39ac0250e691c960128724801b0094006400b804a002a007c025001d2d260128b48895f00942574ac9804a2b22247c025091d276601289d8889300942244937804a24da02cc02500b12656324899498b315dc2f683850a81315e466896711f1315631c828b122128962798a24977f00940078bbe98a7102c2078a1098a323cc1818884989f18744bc4c4d8c7e026a170c02505c1312e50b86651036159c1648812978300940078bc095370094136853f153614f2624c45f08ea11e444a87ff0ace0a5c3324c478b362a42622c9e311b924963248924988715142b685690aae227447888e30bd62602528c54d09e2190c5284c41841606aa61bc025001a002c00786fe986b08140e743d5880a0d4c1ea4c33818e09ba615c06f00e60e4400980cc973704f45cd4c278b3620ea612c56f0a79308e2b9853c9823152441c4915884213ba37ec6e50df90b5e3268914842f0b5c10b8332818b0314034403d804a00f2130c3090456098205bc0b700d130161cd883c97f7078410e4bf788ee11525f9c1a90a79143e1be85d90a1d2f262a5850e975f278c41d4bad905608ac4144ba390d205f44074b9f90de169c4344b9b8122040a5a5c54b0a8e2262588c0250016129a57dc4f115f51d0641e874110712bee294854d0a8e2082565c0bf08ad1c9e012800d001e002c39343bd877a0efc1f483729537050c49b4a9786ae0ef254ac20b0e612a4e06484568e6300943984a8f8b4e2952545c63b16212a061468bf28f9b16643e6409b8d2e026a52cc64f14dd24be13e892e93a3191c4e84a0d8ae229624f0c58d13c117f63278a0c8bf717ec03985fc81131a5c0444a7f8b4e18223dcc63b166d00762ae87b88033007400c4a7588da2e7a497c651125d274631b89d08a13190c28449538c8a254a538c28f17ed29661648bae8fa71d4c3e94a538c8e1a624d5c6531355293e1448c268e7b18fc39e4179850e05e24e7c46b139d1d562a68754949318ec549476789e61d9a523c5d91339259e3288966948718f4619442d8ca210b23a1c6370e8528d61018bac80cb1014032402782da009a377c0910ddd1c2e012800d0016003c3854a338b4e2a423b1c025001a002c007876293932724505472981221ca2505c0250016003c00684e292ff00944bf4731801a1cc2503c2a50e0d263e16a8289131d27b6184897493b700440c3844a938b09cc52c49c38606066c3a541c580760a4c0e249b38c722d2a4b8c0c1053a09b23f4c64514911f962258b8b0022267a3f0c2c5171d1f7631f8a468fab18cc34547c986061d2a3e2c01101591f0617e8a0a8f7b00440b5844a84bb088c12e47b98c762a3a3dac29715051eb62f589c48f5313c4295472d82d6063238bc29500fd02162d586da8103194c278854d126901fe31a89b280cf1744571406586a60e4a012c0250f89018e319865c809b15ac024c59b1455009601287a9010a0204032806300ce109421387c912e201d423c84c309dd009638b87ad0fd21ea453a87e50c7a009424284830fc21f043238a8b0cb9009638b80490f7a1eb43f487a914ea1f9431e808100fe019403180670d8e1b243f087dd009a25c45d18075093610e404a80f114e2009238bc0490f7a29d43f287ad0fd21ea431e808501020194031806708be1b1c36487e10fba0134565846d0f9213bc5d187c100ea293c24d8427004a0214040807f01e203bc04a845314a610f234ac63d05b20d7e252868e80931ea402484830f82117c3d687e90d2a1f843238a750fca18f438b89c2809718f4251835f086901263d687e90d2a1f843238a75065e1ea4042808100fe01940258049009a1f244b884ef096a1cb4384869d0f6a0bec17f80c1053a1ee407482f9158e02b415f801115f51cb625a804d0f92020403f80f101de1cb452146958f5a1fa43d480850102018c0338695090a13bc3ea830305fe1ed43dc89db0d0a136a3eac7ad0fd21ea406987d50ca62a045cd47d581021ea424287ad0fd21a54042897309dd1ec615286708e2f29d43f2863d0e2e1f242318a0712d11c5e3d687e90c8e29d43f287a90c7a021403f8479146a274432f87c10a8a1c5a3d6c7a90f5a2a043d886af0fc21acc53f87dc8f5b1f2423c87ac8f631abc3f0845f08c61eb604280810f9225c426684ee8f531ea43f086c30fba1b1c3de8a750fca018c03280670f5a126c03a87b114ea1f9431e87d50d191ec616286850f711ea63d88a810f52119453a87e50c7a27b414b87bd0d921f74538865c93db29d43f287b10f52119431e8968931f027c11d47d1830e09523d6c7b115021ea43d687dd0d861b243e847ad80c6019403387ad00ea29d43f2863d1535260e2b587d980760a4c4c147d58b362a5a3d6c7b115021ea43d687e90d6e1abc3e8c7d50f791eb653a87e50f621ea423287d10d8e1f844e787ac8fa31ea43d887bd096e2a043e887d58d9e1f823e8c7b115021b0c3ee869d14420bfc3ec86830f711ec653a87e5010a0204032806300ce1f244b889ed0fc211dc27786af0d8e1b0c25a84c30fd21ef43ee80750936)) (q (ReplayFast.packedGroup 6 0x23cc64c8329028a2c4464b8b3d11da05cc50e4c99881e051c106800c829f15142b68a0f070e227a06cc14f01b13216592853e98970c644bf829b062e2c441364c4984ce32542a14a178c8e00e408388090c92239441382990c9623046258a17190a0e1c624889e990b2024413829908ba115464a845f190a23ca64bc5f50be62c4264ac5ed0bde2c4250bc647020e00e4404864b118219244728827142e150c29e8387113e11cc2a28a02942f2024625882703521cd429d84550a8a285a625c8270192115c22e8387113e15b450bc45f1405041e01c8649020e285c06484d91312312c3f988811022115c22e845f070e21dc2b68a029897041c1928a17019209ac138826f00721acc3548c4a991b15a423886649897325c64680c909b2115c22f845d0cfa19fc64b8c95070e312c3f887fb190e1fda625cc4b1042312444c4c4b990a312a64bc4d9019223c441285691376115a64ac4d9019214e422e4c93895e186a624c56d1505310e6218664942f192c50b86a9117d285e3258a170c9619fc33d88b90c9621941628c9309a3187458241078072192c083898909a20bec1908c490ff221ec4328297102e1aa445f82c506660864649c6b3117531262688323020e26242668c49161e1174648c38d071e002c01b4b0f834e00342fb8b0e989319246248880991f1aa44714c87858a3082624c4cd08ae192462487b58d66237a3b7c00f001600343b744d1820e09ac138826f131200e4325861d190e06a439884d10cfe19ec64488650d521acc45c887b0f6a22fa643c6490ffe207445384710d66321a646c649114e187433f867d10d62314645c2c5037132260d4873508b9321e46f8c858ad21992641c5691039041e35981069903165c28d4c7f807a0efa636c49b13c5041e324810711be1aa447186b71102192430e867f10d619ec1628b0511b92bce58880c703462bcc01949c788e6280a083c107018e00e463b89c70a7a150c228838d071e0e1c2298033162219fc635829b0ce631b40c3856f02e2072c63c825518fb31f409080aa98fb02ac63ac055023631d263cc2f500aa04740918c75843e13ba4e3cc77020e031c01c82650352069c2538735138e31be3d0844b0156014c0c64c6d8cb631fa4e3c4d708aa117c29d85450ade1adc4e388110fd6208414b8c4a938f117c35b8a03138e1fca568c53d03522722083c64b15a221ec08386a9117e31b4325861d0cfe25844324c6d898e22cc24d88a095a3041c3258649116e0a6c63584d116210ebe0f38082820f00e4066808d0022192c32488b7075e041c50bc6b710f50ebe63b8545142e223c5f983af070a2c4250bc56d102d041e01c80cd0026041c5688405142e0e42568c64b0c9222dc01c87f9052e03340468011075e2a0c44743af98ee2f442a18c6304ca1e82083c64b0c9222dc63b8107111e0ebc50b841117a22c4250bc64b0c9222dc33f88650c3a0e1458881a90ce619ec3d688bf11721ed662388ba875f192c083888f0c9222dc63b87b5070a0ebc5f98b108f6b192c083888f0c9222dc63b8bd108322c42083c64b00721ed43fc40db843a2b4201cc64b053a041c6378c75007202f40608c7718d6129c06d806d034e14f42a18545070a223c63688a108da199206ec18704a5036e01c80bd18de0a740838c7518d6129c63b80c1142e025405480dd01b6134432588a1071631e263bc5f70bf22c4250bc0390182041c14e8a168daf094c12887a10dae06ca50bc64b1142192c30e86730cfa094445f88b3058206e201ccc7518de041c14e864b131209b413581930352069c192803512fe0e2c2fb8b49142e205c43d84ed052a14ec2a28b39090622ec07682190072070a50dc03f01dd285e083829d04da09ac192897f09a2192c0838c75053a09b40d48c6f034e00d4135832512fe0e2c5a480a9012a262443d8817052a17dc29d8c7708be286c59c8c631176285c45a4a1b88be192c450865b18fa286a63fc6b30b15286e313861d143531de0838c75053a09b40c981a904d60c9463781a7006a25fc1c58b490c96262443d8c77114202a404a85f718f314ec32d86270c3a31e4447846d18fa286e50d835498fb0d441e280590d66162c63dc189004a147a63ccc630832104417983b898ef192c40b82950bee0e2c29d8545007200fc59c8a2d11752d265a4845c98eb192432588b7020e0a745b4832506461c2c26b8c7388f22dca637c29d002202e44cf8c6f020d13b601f84ec98df0a7405c826d04d60c944bf80a509da31bc1c2803e98df029405c829d04da09ac192897f0bee0044276803f0a7615cc3d044ed81da13b4073410798e60a7432486470c9623044728b6912e203040d481a718de00d40528ba5012600fc09f80e70e4a0cac0ae810698df191c32488e50c962304060838d18dd31ce14e86490c8e192c33f88c111ca2da44b8831f03521cd4638c0c118df11e422c4bd383fa020a4a7c56d129d177e2f085de8dfb0a844c242e781520942172c48312e203045b48a61138225fa0d9c2e905ce01620cfc2d505ca0ccc31f823d17a606cc0cf86fd0301149e18186530a4e1a6a636c27104d20c6c43d8c6d0d5e22f20f2c1e503a531b614a881698d70c8c634c1a904d12d5e29e8b570a7d319e0e6800c98cb069c2c44c638ae62722630c8170ac622d22f3c817052a21ea0efc6471272) (ReplayFast.packedGroup 6 0x333c43d4cd191c2208c44388e911ea333e10c85cf199b166c304496991de23c44108885117618cc231829512d1332e07680ef023602b265ac039196a22f2664c8ab084a22ea65fc8f511e222bc412885b11c618dc6164cb18d0a32cc03880730cfa0cb465884c5197d331e0d9829b049d3316432842510c532f600a836d18ca32f265fccbf00e200540088681092a17ec081805506da0eac1d88410998700540088495020601541b68cc187660eac22a4cbf8a2a01cc00a86810ae6069c1b68cbd82e2015c0e94cb18d0a32cc00a857d06da01c40088cb09977040c02a811319730db465bc3b3076213ba65ac0390caa2382659c68500e20bcc008801506e632c602a8103098a1252657c8ed11f2278446d4b0f98ba2caa56bcb0f15ae2302656cad70d3932ae32e8ca98c6618d446c4a258c762892653c8e9148e2382553c69b194a2a9c552caa511d1329646985d911a1328e3198b40993f227464f88f094a32364471882514a22102547ca8f1085327e45f88eb05a2238a647ca3711c9321646f8a0511cd312646f837d11311e0644f88e50f02202256bc64f15ad2ac655888d309f22342621c8f911d628144714b0f8caa2b5a538c03914e12bfe45288a9115627f44564ac58c7618f44524aaf955e196432b88b6955f213432a885294ff0df452e4a1d8072216432c88bc9407173c53f49bb87d20db2130c65304c126d6471849b11890bde02a805705ed177623184c3118114a601c85cf09f2153c294452b8332177429547b5801a2872351c6410a0d19365118435084e22ca325c05903660b9a323c3e9043d049e24d8a988073193401c812710ae191c42e861d0d52216c35b867f0cf6211c4228c4710a9134610481aa8863136426b8730824f00e4323864d0d662172085c6250c3a2aba01cc10b024e192c35988bb0c9600e40858833024e19fc4328673117e0b2c33d84d11171042e09380390862196c35286a3021606a4635826f01821adc15a46a3824e1a8c35286730192115c135845f04e21ed462188248f6b187401c8127086219fc33d86a50d46032422b845f04d609c422e83870f6a191c4da8ac510da26ec53289e310be1ad443749bb8936218a4dac61d0072049c218867b0d4a1a8c064845708be09ac138845d070e1ed415c85370c520b2c3ee85970d662c7457f851a8f6b202c4da882e821700e409384310d421a8c5878c9108ba115429d80c108be1514085880b14061fb2085c7b5051e042a3dac545137519260d4826f0e46114c59d44318c92049c3da8649024e10c435b8880886300e43248839190a238c16a881d0ad2312414786290c3a08fc3328431114d32163548126989319240938c8f0072192441c81270d6e29944404b49801e0e245a44b2588ea1162575c59b123d2a0e2cd87dc924f0e3401b4723857209bc6198c770d573124019466788e211b43fa42b9864a1aaa093c6470c92239432588c115060ae4064812703521cd45758730824f0ae4323864911ca192c46080c11012049c44f83870e4611c445841278572191c32488e50c96230406088090072210c093888b0cb611cc33382b504d11c8e323864911ca00e4421812711160a2c64246678516098c5928a9a8573192c32388c11506115c32488e508b20e3464f826f028e0e3c01c8843024e222c145866705721c8a333c00d063a081443a892702e10ae617d86290c3a002c18e8875058608fc33382b8993f191c32488e50c9623045418457193b06a40d3873a950700e43238843024e222c413845f0516191c54186470c9611d44604c8d856a09b2541c9b5113d285e54a853e824f191c32488e50c96230450b8a83024e06a40d38c8d137e1cc464dc0c919331cec22e4c8d8c8e19244728827142e2a0c32588c10a8a15dc44f8c8d08be11cc22c80c11011323601c8647191a210a093ca171506191c32488e50c96230464d8c9d024e28742f78542824f191c32488e51506192c46081270542202413885ed18b232642a04c9d8a8617b42f7800c9937032418c826e9507191c01c88430c92239432588c1070e227c413828f0ada326c09382a11505326e323864911ca192c4608387113e15b401c8843051e06a439a8a6115072a0c4044c99913e15145414c8d851e1992624c38d0a85285e32388f30c92239432588c1007222c44218a171012209c1488c8c942f2e940a7c03f1479049e136826901920c5c624838f1621041e09380d680731924323864b0072041c40488c111ca053c1c38c9e829f191c083864b1182053c50b864911ca326464e8723193630ca64ec1070c8e00e44048c9d193f327c44f4ca18a2a2e2a64fc827138f15b44e34c9d942e32740a286470c92041c472864b1182326441384cb001e06a413485430a7e0a6c2e68c95192e15cc44588f311da236c2cc8ae2993b191c324810711ca192c460814f1932285c1378c9b83521cea64cc647020e192c4608a17028e3264265897e9933191c0838a17029e3264324854311c932660a3840f041a2876005800f0e45053e3238649020e23940d38a170c96230432d8827029e287444f8c99071e114c1378147001a08140b88173030e236c3128943116132660d38a0f0a86103c64c8329028a2c4464a8b3d030e162a50ec647020e192c460864911ca053c0d38a170c4a18741c38a0f0a8615cc2bb840f11b6)))) (q (q (q (ReplayFast.packedGroup 6 0xd441b6477999da1d6c69f88e311ea23c4420880705221de269fcd0d0cba2a0a690c4571a421152541c87111d223bc541883e9a7b1b240484d3b9736125269ccb111336117269bccc705360f8c1298969092934d608185150a8a15bc648845d08aa099c13180c108be32c46768d1f9a2a022643988f911ea209442080390111345668a865d10e223dc626883e9a2b00e468a88e90b3623ba048c67701212d7624988788123024425a867d00420bec68f857b0ae215fc2618b5c9a632194626883296bb2b5c6238b5d11f1311e56b8c471a621a74699c89f08c22302623c8a910c621e445888ab114e313c6234d3195ae1a746474d2d8b3622e2647c89f191e230268fc091096a19f417d8d1f1a5a342c34e8d2e9a5b130c0484d278072197a68fc67d01220f1c081832b0412083403983270042145417d85450986347c68585431a4e0a7412980a500d60d9c66b85dd170b18dc31988ae8bbb12d432e85dd09262e144314d2782060cac106820900e6347c2a18d0b064e12d428a82fb0a8a32c41388cb910e622244d288f89973342c6188cd699632e2c1364091820619dc0484c8d91da166c479410380e20f5c65840918cfa0c9c01083c705f60cac039820d04120f5c24a89690206004c04880fd04da323468f85430cd609c428a8545194e095414e8cf302ca32e2653cad719da34bc32f8ca6979708945e54c8d8a2a117422b83ab0cde0db467982550eb60ad2081c32b00e60f5c24a89690412083428a806b0ebe040c1a7836706d2045c2a182551a5a32342bd821f0cd1323617d8ced1a5e32346534d17915e1d0c45f4c8d92d20cac10483270a8a00fc6468d2708be345a697c8b11116230442188f705161d0a68bc0e904c603c2646cd17191934b62a1832705f6115422e845f018211dc6944d2b91f2193c4714d298a8a33b46868d25194e349e686865c9a4b22c44218809025a23da62ecc5d1a492e8e5d1882a9a4b236432188409a4700e44b74d21818e0e2401b4b0f961e236442086431265347e1d58d189a3b220c2ec88809a3715dc2a18d19869e0e4268bc0910199345601c8cad90e21f7441f4b0185a222d2484c19b0dc50086342802091ff23fc42c8273110d23fe47f890889272aa4236888e8043008466f8cf105e60f1c68a813f092633741d983b51602104424984550cfa04fc195832d1a2e17ec29a833f04da02443af8cac9603003c0058b0106e5345e33e832b065a15dc2908d130c26104268ac02105e6345424a401d91b622c4476889f11f223cc279801c9a2b19f40a3832b065a13144bf8d1396220cfc1364d118c8218dc46b4d0f91b623b447989fd11ed342e01c8d0b11ed343601c88e10c9e23da578c8f715e2210a4b4c08f12d1342e32888bc9a1308ac682c425158532b604880cd12d203c2010c0210d8e32b2681c8b1113e23943bb88c0995b19f41938cf1041208342a18677158a337c17982fb06ae15146808d03076632b46824d07963a1a32682c49509de19ac3af809104d9340e2a283570cee2b14680867d19e20824106854300de0bcc17d8cdd092a32b625a8cac9a0319dc33e8b2a804333c4104820d0a8600842c14cf9873623ba010ccf1041208342a182fb00421b242a2867d0cee2b1467c4cff915e2aa445f4cfd912e33ee23688a899f3335c670c03917d133761b8837500262c02010c67d004233741934cdf87620fa41ba4cdd867a19f46788209041a150c33b8ac515620bec1ab8545067e093c0b98cdd19bd00866788209041a150c33b806f05e60f1c17d831719f2015402b8cf30042338424a40218206023c0104cf999e2150c179837306ea004c1d983b119c233de3af84ee99c319f466b8ce1007225ca67acaa9115133ce02a805705e933c61d5834f06e12c3e34e8b0e99df21fc16a883699b3336442e865711c933b667686330c7e20fa676c8f50c722102656c4c3195933ae10c887e95e300e446d88f315e22172674c6430a19339e261839099c72c7467188d899cb00e43298858878f1a141e34ce391d616644784ce18072314c46d4cdf91b623b4279850c99bb143466dc8d1148e234a595cb2b11f132ce40b871710f5314e413871711150f1e1e38cb30a2a314c34083d699ab022441f4cd1904e23dc421828f19a1334e319863d1159334641388e5132a23da659c3c719660eac00a835706e60bcc658805518a6004408184950d0233446694a03904e23e446d88e511da222c47982191405334e006820d05f619dc66a83270d8e334a66cc64f0ca6214a669c00d167605cc6694aa795622b1455345dd8bba22c266ac20d16760bec18b8cd499af329c47b4cd5956219dc56281730a8a334c2c0850d10d2234c46c887f188e2352669cab1158a15142618aa78a1a2b5c45288b511b62a9c2318ca699a3004408184c709292b1656288d90c8222ba499c8d911e224cc4754cb3802a0dc41b6851507c6314e6298cb1828e04fc24a4c53801a25fc102817092d30454081452d80721972203c07300e2004434081a702e2314c0e9805302061254202840914210f4e56b88c111ca14b444f43c78d0a01cc03880150a8a32cc28a8cb1078e10141e983ff080e2f8c1b683b30ae615f44b4832b06830d04277496988aa1aa435b8969115222ac4538815115e333c43c4969996a25a4668893b08c6205c45f88b71172) (ReplayFast.packedGroup 6 0x104409b8011001606bc0ea820e86df208c4438799107d00d66a68d0b0a8a0d5c4998d01006a15dc1b78d5297d721a417f887e86df15141b982f300aa12545cd8c5f04d500d65f5836f092a01541f48b9b04de161c19485370a6a06a401a84110202002a6aac87305fe22226a9c871110e0bfc66b4d5190da0bfc4414d4f90e221641848cd69a9b33045f5836f0b0e01541f684951736117429b826e979721a443f8bcb106d352e553868f14922b02010c6850041352634d8d479a8e174c2e888dc9a8f237c2ec88e69a8b13142084d41968a197a5d7cbaf11e934c60a18b109a2b3434474882311c223bc4848858999f21542cd8856975f23a441188e111de0cfe66788868677173c51540218d020082044ca7f19aa0224193caa9043734c446040d585062652010c0d509ba00820ffc4ad00b103560ff851500420fb424b83570a8a0cfc009834f06ce19f433b80d5043615c41938bf715ae339c69c8ad714fe0cec6998d3108c2218404d882e94ff218c458809b10610cee56b833b144634c219dc8ed153223ca193c49705f6345c19d8327053e27843f282c11776112e225890f0c7a3452487c8ab1162313c453444b95ae1a3c475889d117e238c53f88f0843719dc33e851507da1514225821b0b110cb65d7883c84371514248845d0286086c487832d12fe150a10dc4970922339c10d449199ce02246858cd501221244698809b10623504417421b86ae11543ad845f0a5a086a225c4971a2e112c19d8326889727846a2875b08ba098c2254d459a163514457889d117e350447a4d4599a627d24f0c255049e0a7405540d5867e008400986770cfa07fc1b3834f0a2a0fb417d85450ade15ec25680d5064e0cec6738d0d19ae2d344f0433b867606cc0558d2d854e093a06ac4ad00b200542908013092e34b427380d4843722b4402883f013e10da06ac01508aa339c68682fb19ae12446a2868f05822aec10d831701a912464318861092211844324d2d85f634b43ad845d04c632c2696cd0d19ae2e1469680ab053a093c4fa8d45915e227445f8d4188c224ea696c25304e2343432f4d178242048c12a4d1591c623c462788f8988b311446f432d80e20cb2668c86501661fc219fc1ff0a2a00841f689d505da2f8c1da83ab076215cc2be867d09560cfa51dc6390c6e20c2248c93b10c50cfe68683ed09220c9c65f8cd308aa0cfc51d81b3049d28ee5618cd089230fb424881210d96331c05680af011a058c51d44918bf6343436583170632124261bc47108c61fe2248c4910676104461b8727178a31343da4d1398b6197a682c82311de01244434cf9853a094a0ffc68103fd2fbe0a1813f012601a255dc2cb058a20b2553c86912c221fa4f0c65f10e2208c4708bef10b10cb6039832c92db21cc42d888911c61e2c41249339952235c31d88f4840b235c47489e111e907fe01084ab004213741ab802107da0bcc6788cdf08460dd41d983b5158a125c2a281ff040a16042bc8ab11265081622a867d092e081446c88af117e23d421284631575081656282050a8a15dc30980150822003c09d8143158a0bec66b868b165e25b418c833f19b603bc2d08b451152268e3a188b892db2cbc193899f04e21dca0ffc02107da0dd46788357158a125c2a2820d0412150c55881ff0b0224ce102893283ff00841f68375076633c422a867d041a08242a18ad70a8a07fc45788bf155223d2102cce30d1507fe01083ed041a33c4104854303fe08141ba83b308aa0d5c33e82fb0a8a2b1424b8aa702e612b402c89f503dd008634080208ef30b8412a434191ae23dc47a8cf911c100863428020867b1764024419f8cae24220b3c167033d008633b8020820723b444f88f311ca268c4604091913e209c42188c1051e119c4b640218cfa024401085150ef20d042bd85710afe3364081833d19ce130c5618d04867b0aa419e824e9a1333242128d2c997323ac42d88e316ce2092081c103065a01cc4cd83d7092a25a419d8cb91a11341643a88ed1162210c47288c110ba08946824d0999ce33645618a8299cf339c45786451081339e31f863d10612b0e5618ce710652b0e55a809b10da33144228ac310d5339e4158829107620c468488389973117422a847f0ddd0f1e58b83c6950721d447c884314fb32343ee43418cfa1de4048834119da1b2458b8545078f2ddc66a4341878e0084048867d0ef20d04081832d00e608241068a7d0cfa0244010851505f6151419e824f04e2130c54149e9884a27a2541ccd71972345a53ec5730a860d3c6734341962e040c196807307ae08241068515092a25a419d8a7d0681269e4d3880e94fb15142b78a830a863454493845f14f92c5e01c8ce511ed1de604886c701220c5c33e8103078e0bec2a287790986342c6a08ced1a26351466b865d098a003c0058b170edd35162628d438bfe282a66ac87111ee33544114d13804202443bc83c7062e15bc0d68103062e13146894d41898a312a69bc03900c51de6048867d0206008428a8d370ef22a0c1a0c6c90b120ecc1d883409507342c67685450ade15cc68a8d33150634d669a887295072a0c6988d3d88ce118c4464d339a6622c268acced1a2a34e643988f91a6b026c4204bb5976a210a3bcc0210a2a040c04883c71a6e0c5c33e8d351a7a33042a28d391a42117c3bc4d3f87c6)) (q (ReplayFast.packedGroup 6 0x174c47a88711a1a14546698cd512c2221c6638d0e85db19f4041803513aa0bb41f685150a8a0eac67b832696831a3c55d846b9056299442f432799a6343467f832717522e9c0d98cc7168234b42354ba98cbe0a544f04ba790f22aa443d4327864e29fa5c7cabb19d620aa596c961110d2b0605e8b10956f1a3c3458ac10b3621bc4b0888493ef203c435886f185a21124f0c817155220524b7c8b11a6624ea392ca77110d020e33b808288cf202c5c78828880f174c53b4393934a2e6434c41b194ee20b2056c8f711ca209c44f885d11823534141846713ed020e1c98035010615bc2be80ad0d0219f428a85450362334c69f836d00aa101a299c82701aa2172203cd0d098612544b48b9b12f6117422f8377080e14cc47488e1156e2162299cc5b0cc5101e47b88e518b627da1e9c8e9104623845b38858878f23b4472882710ba066c27c83d2872700d4041856f0afa02b401081b109860e4a1dacb690fc90e4e1b680551a7e330c24a8b9b08ba09bc1c9807303590d166a988f68687218417f8876836300d4041857d06da34fc33e856f015a1a0428a83570a8a06c4364834281eb21c44118cd701ea20fa1a1c09119a634342a28be91aa5075634e81d51aa10246686809111ed06c66698345012a25a424a81b10d92334c68685dd1aa507562ec8d58836322c46998ba90875020e05686810cfa00d40108083076a06c428a86cb0b120db402b80551a7e334c2a284c3092a25a45cd8cbb08ba004429b85331922075410783c704a60d0c12a43b5876a21c447488f711de2e0442c43b583622c5c1da84070c3312d4271cb2d1a9e21b2203c5450a2a2c5c0d88d3f19a612544b48d12876b23e44138d3310ba0a0c4b741d3962e21c447488f711de2a3444341b18362130c66041b18a8a15cc66980af1a2a0dac58b85150d962b0c0d981b11a5a033a0d8c57319a632fc58b80af15860ed41d981b102c618620d8c545186e328a057c8f311ee23944138c2d10b9020e05686810cfa00d40108083015e162428a80210362031c019840707ae350c59e84e308a6330a0d8c1b10e4a09ba057c5150a8a0ecc1d5857306d633043cc8cd31a1a09c40578cc703a502be6868cd3175d020e340867d004202b4057808289db21bc04d883c869721b404d883a85ef309c41e40838d960db41f480551a7e334c2c48d0b0a8a020c5cd8495098a350c0d4826904e20a6c0e9c65f19a9020e02b81b112ae350c04182f7098a307c1358489069613ba0d8c1a904dd02be33e80350a2a15141b586cb198e02266698d0b011102b6340867d006a14542a280af0afa15bc0564101974e21d2056c07107ae056c1c9895500de0db402b83e903a602b40d881711aad02b6364806f00ae074c02a815b19e6132424a8101026e01a44f084ef02e202b46978489032613b41388ca71abb35446adca051ab321ac17f8880815f1a0433e8035004202ba0adc14502b532f643a88f9111632345484103820623da0adc13d092902be057807107ae01bc28a8cbd06da015c1f481d30d96162458b8cd30a8a13240ad849508be040409e806902e214dc22e8d5897532ea44584d598912356447488f511de3354153824f05822c126acccd3168132f61d983b102b61b2a057c06f0a2a1b2c6ac836d197a01540348a610202030c0498957015d35661d983b102b5355e0348101099212526a7ca2110dd353647b863311f1343e491885897332e644424cf7898611520adc4c902b530de23588bd115a1194402446b986e228423587f699d70b5442f4baf8cbe2eba669ccd3170a23d201ac67700692cee675881a941708ac42c44e394162cec2714c338c8608fa5e5c08d00652cde31a88a493fb214442a885913fa215a01ac68100692cce2788b3695ff236c5f58bca95e304040344ad98b4e1f724bec8d7164e23a236bc8510736215a309c39b110913566a38698806b00d4010867d06e6015c02a842306ae184c2e686d7032213546858ad912fa343a26ac5830a6a162c1d583b30a8a330422c84d509a612d46a18b3d006630cc05d8b1715e2346c5a28c5e8daf184c2e682f30846162c1ab86d7096a130c68586991a1d1b5e1d883b3092a13bc67b86cb0696004404786d68c270dcc02a84230b160eac2c189330a8a150c3098ad9099213142618a0b1a1606a466a8b4d18bd2b66179858b07620ecc4998545092a13bc66086cb17360d2c685816304d6335453f8c3715b1184e1b980570b06162c1d585430e5a0bcc21183b107660d5c2a283451a9a004404780a51666125425a84c9098a2bfc6a18d0f0352346c61b86129a9b138c59d8cf709921314006434584a609541a28cf29a83217c1818844806b1a0401a4bad851e1dca599c459011a1ba255ac96904a92aae55a8bac834709ac134803303462c4230cc2a701dd1046184884a806b19dc33e802106ae151401a84b50992130c1b883b3076a15dc6a082050822342c62f861904e22aac0b18b329a830d5c10284c31a160dcc364805719e6317c1388b4f04d21cb41274d1b90e229b442c4c5f9266197a253cc5f0016129c398826e98bf17bc0d48d1a8f33134c26a845916322c445e686e88c3334344998d411a9d184e58b8caa806b1b2401a441192662caa01ac67d0042108c01a837107660eac1d8857709de184c30c81af86e60bcc02b84950ebe) (ReplayFast.packedGroup 6 0xd04671868b19fd040e1ab80210d0200d433e83ed015a0dd466086850a8a2b145958d0d0d920f4c6a94083910e0b5441f4021806a12ac1a286af068a00d41f6818d0d0a086c1b3834f002a004c28a80ad00422fdc34084ad0d8e151424b80590206020c160844b05e21cb46aa863d10f20bfc43142f1835e2adc6aa41038a8a0bc46738785183a040c0d64345806a12ac1a244a7966204021a2c68504360d9c2c4867d0d021a1410d80ad006a15141a2834f09ce1152248c817116e22e4426819b15790f4e66983d289132cb443843458d923434669834507a72ea45d343b38072238432b8858876320540cd884a875720ec532888286df168443f41d799b2075a0f7c8ab107a191427641d791ca209c476890910b90756478863b11a906362bd858106e9040e10181ee819b225423688a6815b137401a40919a222cdc4564035804200d4009801506a20d3c04886810cee040c361867d0d0a12543af85450cd22fdc1d883e9043e337c03880730a2a15c405681ad19ce1e141378269054a0332081c0910d5e1a1408180350d02024401081d7096a0d5c26181d506de15e426184b50a8a0634657436f86ae161436383aa83ab0d9c26184b50ae20752188c40f0bfd075e26284c9001d075656b84d51a05074e56d8cc2831b2b5c26a41038d86024207ac0e5111e11bc3fc40e588c211943fa4091806a040c048801306a21d7c65b8351092a19dc340868500261d7c1ab80e519ba01c407a845f0c8e13ba07ac54503a6338c4998cab12f903961a886770cfa00543408685092a004c3af834f06d21624072807100de056c10f85ff12aa13bc18886cb14c21222072c67719a6145433e8545015a039422a845f1a3d039633b867d0a8a1242056c1d71569024601a801306a2040c3af80f50766040c01a801306a21d7c07a845f0cee0244499849501e619f400a8685069e1514056815b12aa342c36483750912015c679818d01ca2bfc32e836f10e103d630b84ee815b12543428cdc8123008401a8013002a0d441a781030d021a1428a83670ade19f46868677092a1514048845d08aa056c22f847903ae25a406582550d920ad413481931a52357469240919a1a334c24a8545012201bc0ad81ad04de02b41e986c90cbe27845d48283108d02466868cd30a8a075c4b4809104aa03d43648be8820719dc34280350042075408141d399c624cc31280390a0e235a081c1030d0219f41a8801306ae151426284c30992003c2c1808909c624cc6858cdb13fa317c14189e082070da41b385150d0219f425a83510026151426284c30992003c08184a70112074c271c1a904de2c3c13441d39a16334c2ee81d2894f342c4b78d0b0112331c2714493915a109445e41038cfa342c34084d502050dce141884a83ab00d4342867d0d0233ac25a83570a8a130c68584930aee1b240ea8372892719f42618d0b0992131401a86850d0233ac49984b500420d5c2a286c906e6124c25385dd1a35124e68584931aa533ae2a283670ade343466984c30d9217741a240f59a1a03d24b7c96f11ed024612a809083ab075434c4cdb91d2235c477859912f907be0fe81ee99871a7465d8a21185932fe4558aa9117528de42c8303110d27a643f870910a1143e0be8a24892728dc4f4850f092632aa287c8a1111a143c45349e991a2224c45a89e9114928de44b88a911ba22e467e8a369977220c3848854994f20742ec881e991f2154181888298b715c42bc8370988f23c42e888f8985b314442b4c2791020c0c4294b3390a221fc1818cda965321fc2d08882806b1a1401a40e584aa03941274b0f853a0332561c8e911061c5c40f4a8f914e118c45b4799909618f442d472d91f218f4458461986fa2b920d7c8f911ca23cc413888b11da323419d4035806a1aec0d740cd82b60332211c39b10d10eae2a2837307562b6c59443ab8cd631a21b9c68111b623e431d8d0085e72a3c41341af806a1b1c0d7803504360dc42bc858107660dcc02a8cf105e6108c56283ab00420d5c34085450c32280c5618cb88c33151433586811a0209a41358ab103262e6c24a84b50f322b5c1a58d5b161d06be01a821b06e215e42c083b319e2337c1d580210a8a1b1c1ab83730e5a2ccc66c805704421a042fd8619084606bc2774b33958a236c47c88e5166623ca396c057053e1bcc363872d19e6093a10dc21b0d7600d260fc5d30a5d2f8e4228baf8ba626c25b2cd55189d2b0e66c8395067a31343c0c839101620b43c588288cdf193c46f88dd11022bac41c433d901e21ac43a886f10be0cf4436444f9106215446e878b103d0e5643a88e516ca209a10dc0350afe14541d5802117c6275469f805507d21a0456186c719ce15fc2b8857b0a8a086c3c284770f01086e2bd8ce70afe15c42a2839508be19bc134826b03262e6c24a84b5089e2b5c2428a7f043634d46474395872a1e062618bae872b15ec67385710bf615fc2a28ad7072a3514335826904d6064c0ad8b9b0346125405c84b51a72086e56b8a7f0436311c21287811ab60d2a561c5150d8e2b0a5d7cd3b08ad2b0e679866b049d1e1656b8ac3078d0eae357803485db2084442878510ad020e12a824f055602aa01ac0830956020c01a82ed0ae62752176c083006a0bb42be89d4864f1e1442c42ed8cfa020c1f68497006a0bb447088f711de))) (q (q (ReplayFast.packedGroup 6 0x2bec43286990d36300c1fb830d09812bee1be8afb14ba21b257dc37d14ee2bec05882d11152118409588a895f7112c3638882956b165c2cd851f115222e40c38d0906fa1184551899e94b7351c45d88e714b62262225c44b1295280e50188d9154e23c455a867d11f2174c69580350b0a11ec22a837715f529e614f8a78940719f401a8aa70846280c46a88db0c9e174c5874b2d97961e82541c361113d280e55380350a8a1a043638a8314060e6c47388f310422d9c42b4ab5806a2ad445f86af0caa2a9c47c80350d8e046a55acaa7006a1a0457f8ad708462ad446d8a55161f29dc363887e95ff1abc01a4aef958a22c444f836116552ad6553842315ae1a0401a854515061b1c55a8a02950700d455385450d8e2a0c50145878b0e21a2211c42310e92af61ca8ab587360bb2558ca91111524d6410893510ad108e211886e95070e6c54188e688d3118423487f68ccf199c12741a39896068a553c6c300692a0e5028a4703260bec3794a7997761f92208c41110c529be409889716ce212252acca511b528ee13a883e9427284c45e4a3785da237a4fec1e9022e01624fbc5451a4d23ee01c88fa936f218c3a18864932b1034204835500d900d633e80348b1f13e42c7497d80722e9a09dc13b028603ba4b7caa712571a2c3478b9f0b4e0b144424903801600345778704876700e467f432791c20ecc19340638072151403147a995761a3238ac0bb0065006627889410032141a2c1c5d314ee21c208dc8f11112101c4394089823604741284035806a02242c1471391560e6c45746eb91760e6c45f40358d92022401a88db11ee3434629466782e6250a32fc0110155161e53b887e85170b0c1458332897b2fc4415435f90760b2c43642cd8b660b3434641c790d6258444040358d7e0d7c6868681006a238453788e8806b022446b88f511d2168441188e10b0e151401a8887038e295441f41c791c223a45b38859053628143898a46806b23a447085d91a1a29dc4388089096a151415b81c7006a22f20e3c8e111ae23a42ec88f50eaa13c43ef879b1a1a12f425f8cd7060a245c375865f17da071a32fc5a10b2100d623a845506ee00d215dc30505750c7618f831d06e9197603c807b066d0fe60058bc086bf02240488d0d07f2229440d854506be2aa426188b487f302240488d0d07f2151432e86c910211976197865f12060a5c40687eb0eb62ea230bc29b07060dfc6258b190345144616c868e87f302240488d0d0a8a1c5c32f828305321b2443c83f9155232ca0ccc1990bca1ea21fcc617108d0fce25483f286bf197432f8aa908be11c414188b50ffa2dcc42842f185ba0d7a15dc695125506de1b185b10a0d04de53b8868815f04dc089816481131a0404488ed11ca0aec4798d0d0cee353447b8685150623e46468545104e02bc2c485cf1456222c28881b6857702242a28d0d11ee15f444f8a791161022633b86850d0234342a2808911ea21c415d82f11a2a313441f88f511d223842ec8a77110e334c1fc8511853611d417284c312f611544ed84e3818e0dfc01b42f18b120aee04486c90d021a146a940ad8cce0aec3fb40898cee2e1417886770d0a25bc34080890a8a3434288829b0b12197c38a84e301591c5614d882519fe0a641728806815b343432e86810d0a19dc28880ad08be278440a845508ae2dcc2388714815b197422f865f0d0a1a0414c897d015a115422b8b730e2b0dfc06389db0e2925f643187f115521d6c432496f8d920bc24b4cc4b04d51d7e02b8c7a85e3343417886770a8a2e1434286770d021d7c2884785852a0a5c3f5475f8ebe204443c865f15520a6430b887a8ebf197c4b78ba88a2332e4319878485e319dc34085450afa1444342868105e218cc471875f11d50bc63408d0d12d20bc468e496992d229dc43c8c1510ed0bc632f82f112df0a5414b875b0fd525a633b868510e6217c4078861052a304a288c5111971253e4728c55108524ce51d8ce08a5321bc4918856836f23042e78abd199a06dc4db4443894a128c36d43f9917a0e6447788e90b3623842e987df0f3613546018bb9097e1b6445687110c0e30ec1fc430b817200ca056c0ad0dc6135465f830d0616197424589330b360fdc26084430a5113063e38787098124ce67a88b8804b144c2de80249213174c42940d59042035446f4785891632e44fb865d1a8e1354371892306160c343ba87b310ae333c42583f708c61302044cced1a1a151427687851212026c41c880b01121d6c3fa8910921313b4435880f10560a3c48843dd8db21c441ee47f5851e0a643f643dd87420e8c1ee84148ebf3554523451199461dcc28882830ebd1446424846d1095008628880208f0b34345bb475f902611b440a46e39a8e24e2334ca3711ed192e18f831d0019191e1bf83548c2f1d6c3f945dd91d6297447844e3896a1352225c1930dc50d261a484ee87a70a9c325437580162efa1a2c46d129d07fe25481fe85f319743328633104a0a6440342f18cba2ea45ae421b91c6209447a8889031b0a544ca410383d20be201ac8e10bfa23a2010c03509560082056c8a7155222da010c1030d5e02b401a83ed00420dd40818cc1031a0d5c2a286850d022b1456b86c719c62ac45018d470d36141c5f5410380422b1401a83ed06ea02b424b85450cfa1a046608d0d0206) (ReplayFast.packedGroup 6 0x190601084c70e5a22c44608ad7096a190414f8d030f1f12043c74641942a21720d7c1af1102190435d88e28c83229c46886411522169c36188de835f1aec01084c715ae12d43618393035d184e30785a90825151e309887e835f008426388db11e6151c34081ae897b00842638ad70042131c42184b509791c7e127818907a51bb6408819f108d13ee25e884282f305e437684fa887310e443546ed8d8e131c56b84b50dda23946ac869c8ddb12d42638ad709f2160c3408d510d39160e34088ec89fb2a4444144fb82f2131c27d88a7116e109456b8645155a21aa27dc179098e2b5c25a84fb087321d4361843889f71aec0bc84c7096a1b1c1168ce715ae13ec27e88c1134a21ea27ec425044a2b5c31844fb90f226944584439931a21ba19ec00b001e003438f41818b9e22a20bcc021196a05e436488ad0c8a08b435b8cd482f305e4010888711c232d435f81810d5223da0c0c58311dd05e601088e1067a13c427e84fb11ea21c444382c3044a22b4322879b0fbe1d740bc8961094612940c04243894a10e20bcc02110e222b4112864502f2208a0c0c6450db61b7c36686ed013208fc121828703010cf601088ad0c8a32d419e8870927f2fd449f495d81922bca2fcc3230bf106663278198833f154c0cf434580720d120ebc60303ad0b8e171895c8033190c00c4a7580723062225c64f089529be328898c94bb09ec5164a5b807230c24b5c65112d5068e14d81a285f300e417c49e180722782324c03918a517e62fc8648946f048463a471b8c861c6a485c0391215284e01c8a7a9403191460b4903801e240a166c63b059906662a68198836f18ec0db42f18c7e0bc2295c4f90a550b9614e82e4939718f45bc49bd80722a2a4d9c03914e926be01c89ae83af148c0eb412d807204b24c3c0391551251e3298b5880ff00e403f471780721c5a39ac1a90e6924ee01c89b28d9f00e4367490d8072251a331c0390cc5198601c866091ff00e449d474180722432253c2b7094d19be11688fe86a30a6c4e5427986a209e2271c07900f60ce219ec2251425008635d802083df11ec22b84e308a9046e2a98b668043008408d8bf708ee1abc36383770ce21b0c0f7829f0d020e5466c8d4715be21ac4378845101e066c2a98ae483df1b0c36386af19ce1a0430c89870cde07bc3a0886b101e154c19e4741989a1d044164987908629f443a49658aa614ba293c5270ab2154441045279132154c409440790c6229c45088b10fee212c1d880b304c10bce0c383ee85db0fb428c411b8d8e046c1798021080e1b0c176829f0f6219c4055848109ce125469f86810ebe2bdc28c42ed8d5e1b0c56b82ed10d6217c43a8be310dd0bb635786c314021abc3618ad7072a0bb442988df0fc22072176ca770ba60bb2203c2f30042339c29387b1137a101c3f8886310be20ac14482d5013e11944b28b630475101e3578ad70d86101c4168c4d1115101e67386af15ae008417985270f6226f43618987080e20e24c3c7b1189a22c44c388088f6312143d845278d861abc56b8ce7155628dc4358cc510be21d441588450606149a51bcad7146e222c5cc8ade946f2b5c51b8839189a239251bcad7146e101e41e8407108528de56b8c4d0729149e31885270e952806423888b1732248a3a0c8430e8229da4dec8a110ca21ec4198a5b0ff1261e4a989bd0fb919560b989c48b0f061c49e43c785561c1a179c2f3078e1abc5fb837711b2238c361844f91f2261c47843c78d8e0bcc08dc8bf11c6195435788f90d86046a179c6c70d5e1b0c51b82f311a221fc46d844f16e10bce3618ac514ba0f1c23b845701621b0c56280210d5e0bcc66c85870736169c558458791e6221442b8587100628044d4883c8b0f09f45ac43c78d8e0f1c45a88d10caa1b0c35788db089e161a1e3c6c3078e28de43586af08450f1e3618ac514ba28dc3618b4b0d5e1a041e34a378d862b1451b8a5d91be28cc4404a5b858a089460b4a3789021b0c0108a370d5e0bce338829f05e528de55786c30d5e2af2004c28d001127c64f887f294071c4c45240f381e62b824fec22b125d02ae047825104a633cc4fe408f811e045405549a7844a293a49aca3710dd008601086bb0069019e2cc8066804300d43578aa70042238c47288df006a151434088dd1a8e166c40e8a2b0d8e2202010c0350d5e00821a5cb110016332a010c021154e339c1a586199a5634e21a5c02119ce00d455385450d021b1c19e8619035e075c327834b189a166c4058a2b10591866479864f03dd14a60cd8618878f2b5c49a8d47078e234c46a8b0111250f1e375839b113231245e442f385e6193c1e38d2a85e731740f78d39084614a417941ef83de23ca49acaef11b514a61cd84c1989a20da248c8f10ba623e2227c8d50ba6236a1e3c8f305e70bcc46d41d79a8e173c476402195fe00843408035154e15141e3844f03ae23ca227ccd91a8e1b1c5fb83770a522974227886c878f00d40108a030afe2a9c14f8bbb14f2276c0c4899f018e2eec14f86c708ee348463c8c7d04a100863408035140615fc5538c9f0d0200d4501857f00422a9c2a2848b09820f1c5378ad7134e351c49a849105a21b1c227493591ce13e449a44c1898223cc460889f05a223b2260cad71a8e130444b869b05f62e4437944c195ae296c6a3829f156a)) (q (ReplayFast.packedGroup 6 0x117c006800f001600c4588876b1a821dbc2308465067a1d442c080ef0696058c4a58b910ec6351438e4581801a002c0078031006e117c49d876b1a821dbc230833d0b02005c23287510e0209c415682a505561d8c38e8bc507f208646a6857f0af21c14385817d14ad353649d800d001e002c3b58d410ede11943a882a50e3a0ab43b18031006e117c230833d077a34b46a2c02100ea24b435787b4925b12dc38445818b0224b26a1c66b09c20efa6a0c00f08be1ba6005800d0dd124ee1ba845f001a003c005876b08c61ba43b7470192761c2c006800f0016350400b85530e0135066a0833d08be0034007800b006e1514018892c9a8324ec385800f001a002c2ac87009277002c398800d001e00dc2a2853e8347348c0d18d410ec5068e007800d00161c04007800d001624ec1418bc503461d326a0cd23052a0fe269dc5d314a525de23a89768247048c259473b870e0ef400a853b0a7e2474105873a817702fc05d89dd006534d62298145081134ce5a58409028a1162697c2a90de6255c0d3808c949b0e1c5268bdd08062b82696cb551883310429f4c9597422ec405f8c9494df12dc5374d29999e1a2a692c685119d2f8662b88be811b1e840468c6e96bf0d3c5f049d3896e2d7a253c84713a6216a080c101094e35025a1cb4310b52cbe59788f89a43230c46685a1118d2c6e58d88b29a3f290c21d8d1d913a0d8446c46a39186228c40c88c71122159627983610aca1a8a68dc84f060621f268ac889093621e2573c8bf114218f4573425f8ca60c0c12f4d138ca633fa684c4cf1a0711dc22b4d018ca61a6a0aac0bd02aa02a40734cff95be350434d45a9985a221441e89f910ad02162d4808499eb11bc21d4cf18312016248cc01502d62d5a1bdc37906f6246254bc377152d33be1608c2095cf2194548887a87530ea41b643bb87020d9c1dd473780b21cdc57344bd897a2302675c9871175337e2b9851899bb07f430d46ab81761aaa66dc49b153d335e16a8a44999721ec2318878950722c454188da9947328c4564721915e15142b88579158a338c62488d90e422272662c1890a35330e3a188ba940308945004c3b85062082303c81105321fca209c4130c0d16b62d68c3a99830a544104cbf9152118c45c4cb984e2348a65bc46314d532d614a89ae996722ec4c38caf8aae20825facbf5115530760d38c1d141d17162e2861a97eb200c096883c927f15bc29d444397ea110c49f416f82de06aa655c5490a59078e0f181d0983302f460c412b805e00ac0958786842b167c10a4ca5930e1e1a62ac5670ad2204a591c12f11de315446a412f964604bc4114c1791aa158444c4c05982e301444d4ca391360d8446b4c178ab6305a482c27f1209327e2b88408991b2a7c43f4c7d9522218a63dc37716bd31d63a188ae880b101444a856711bd317e2a48d2698ab158c4104901904a169c410466f8cde240441f4c53830e147a59ac54505f10d4e1a98b34989323ac27988d898870e041aa4c31807a0eea0fdc61b03f6009a4cdc99b0a31306614e826a880b153c2aa889887cf10141eb851912be0f9a60bc567112530565a78660980b157446b4bf191e2156c46c4bed91d2235c2d088f497d315842b1881297c70e041db4bdb85860cca5e4cbdb00d12f0614387ea977f0e442044bbb927a2dbc0c5805706d9012642f886f101e21b4024887297532184437856b101d2e9e35d8ac4973f18f454844df89be19c25cac5970a32338a4bac86f12ea215a5c8c2ab0f392dde2fb838b0a7527764ee800c96bb27fc47c4b5991120c0c42d4b4b8816103c29d4b378d1e169c6774201869e2dba0fec20103fa14f2103c203040e14f2598c83d11562c4e46a88031042002444c4abd957a22aa587c38f17ed2b965128ae4960322642e8889695ff2e5446d4afb80aa2c4a57bc36109e61a8a49bc40912fe24dc29e4af3841a17fa577cc8f0d352b96520889695c314fc29d820b0bfd2af62e888a8952b1ccc44144098a7e2a5429d44058812101429d41798a7a103429f402182f2130c34280208b2313e42c84aa991f22224554885a956b23e446c88f11112209403388ea95630b0434649c3938623e21b7cb43191e0c0c1b741af802a2dba0bcc65b0d0a05e40d743e7955614641f38058897b12f445b4aaf8ffe200c1cd87fc8a8f151c4404aad8aa217f2094c12906692aae28e81eb0a312aa66a389b08873217421c8852954f20e44218841180a20da545c19b18851b763ab87950fae1b723a7c74f0f1a1f3c36e43f187e2172a524c0c1054a29245b449c391c6210444488251386216a540c19b135529f61118a8094f703245884a4f8446293a4d6c2ab1359252e4a5897f12c5149e29388df103a15ac44a4a7984e609ec40549f984e627e2524c97f04d91c1e1568706942b2924473433b8aa60cea36bc6d711c9280e43c88a5115622c445480671029108e21188a6931b170c573495f80aa014c2e546eb80a6062422446d791e623b442e819f104d1906170895f04a2062405480588b07216c503889c898f21ec53288be897b1bac45a44398dae216a211ca03116106be3638021098e2b5c25a81af08710e4e35d886b10e61b0c21141af8042131c56b84b5097a06bc35d83931102269447243938b0600842638ad7096a1b0c1c945838042131c32084f90b05) (q (ReplayFast.packedGroup 6 0x297c06084e508ad2a2e357872c889700dc31e86bb104a15c4471854513762bf4341867f11d61cb42258a8b0f31112e060844a95fb1aec2b8802115fa1abc3434afd8ae21aec01b863d11c626ec33d872d0d8e2d92559c5cd19fd161e00a85869543146452ec36900b126ee01b863d0c6e26ec4778a578d7623c24ddc6bf006e18f431b86c311e9252e0f3821c9277087430d490381520a741284037806e240c5c286730cea19e44588abd10c624ec43c80370d822e1249dc61d14ed243e05380688b9317246624903806e1afc5c2461f874e26ea01bc8ad0b7a00dc45886af115915ee14f8cb083f70aac2428bde806f15ec43c88ad03f622a42e880370c3a29dc510869b10c60c0c342884b114612dc45084770d76339c5628571133115ee36388ac806f22b4363803688d302c42164037915a205436188ab10f2086435d88a7102a1b0c455855303f600dc4548ccd115d0ed653788a083f711a444683b50d76339c0fd81b3158a20542bd85710d86187c3cc829f07de05cc455887913061ec43fb461f8d76339c1da81fb036622bc36188ab102a21e417087e110c516f636188aa8af71abc35d8ce7076a07ec0d9887905c2218c45882ff0d86243a234c6bb19ce0ed40fd81b310f22b141708863102a15fc457848108d107ee40a86bb158a15ec0fd857f09021abc2de88630d0a228c67386c710f2266442588b106061b0c4558c4f114e0c0c30e869b125a17345ee88a08b7b15ec0fd84810d76339c562857f0d8e21e445784699332212c36184688af71aec5628ce7076a0aac2bd855999e2093a234c7e111550ec60b987d883f7156436188ab111a20542b587f7076a11a40b983b103f60db2234c56b0d8e1f6443c43b18d76339c5628815049e147c28e82a90b2e15c443c8afd145507ee00a86c31156223435d8ce7158a20542b587f700760d3c0fd824f053e0aa4425887914ba0ec445385711a5907ee34088a31a7e1aec5628ce70c3a145c28a81fb1a5a2d544cc85cd08ee2c2445041fb8d02228c44686bb19ce229c0fd84e108d22fdc450457b85560b9a1dac6bb158a16f41da836b0afe14621dacac5120624ec58a857b115622341da85598d5e22c21dac8a7102a156430e85d30c3e228436388790d36339c17d83030f320a7c1da493b958a24ec2bd88ab1206229c33d86831162218c363887905fe313a48dc0270b29187e30f891a92772b1467389030b7a14644ef83e303f7229c4468021114619ec34188b110c607ec23488a108ee1874338899905522b7a234c62106fa12dc2348aa083f719ec45886830b9a174c2ca81fb115511a622f89a908d1240e35d8ac5102a1b0c45588af0cf61a0434188b11146218c3638879058a086417f893b12062f7a49dc2710665240e23b8967114106be0bc853f16ae34640d747b592ce22ea26cc83516f220c2195c07100e60caa26ac899113a224c1cd889485eb136400542b18d86060e34184d4828733e412887a103060bd2027c29f05e602744cf804f1331027614f899f00de050c0d686f2809718f4213846f148610d4025809d012e0ac23bbc68107aa1652244c48911e9083e00581a518ce17d4107476f834a2cf429e476b871a1d8e69984548e63116469a84548d3f133c22b8139827213ba1dec8090ba22002065c80308e222aa048c727186e1cc422f845908aa12d40a287510122130c26584cd077a002c065874d17a215142bb85cd0bea2bcc63482710536349c47788d7115a23dc465888711d2166434f8871139619e447a43bd8e4e117c3988c3708aa11640a280130ec6031c0088751077a235c45688cb0ed623bc66d88f48ed72cb436082b2877b1c9c1de8c3708be1cc422c80c7168a151422a81450ea2024469343bd88be1cc461b872708aa11640a280130ea20ef23b1c7510aee0ef601e83bc8ea315cc3a6cb4b08111cc661b83870e4f02b440288ad08de226a38ec8f90e5a1a2a385c5f30bea002a09dc13b12fd17fe29e81790bfd1c160a38ab280db01b447d406b8ba223ba034c06900d501b66028c1680d701b4035800a8e0323043a188b08dff22b424d88ca8dd317bc2f6800a8c8b12dc4664447870a2ce2072c651088e11a4072888c8b0323642af88248ac30a745b4450f82ca220227bcb4b1a6905962ab8810811302240b243f982d606aa1eec5610cc50e864e5887886eb00ac016825d0ee907e634c81f90d390cf62b58a2d16160e820d1ccff10b90606192800a80eb12dc3bb4037830222aa018c29f04a1008e42a876710a1005e2b1850e801f128c2d1868a8017005c1ba80310046002c360876280170fe400b8375052a002a006c03b07b9002e006800f0016005c1ba8031187a1982011c1a30e4d005e006800f001613dc35787b50d8e1d8c5888075178a252c38e83030b021dbc328800d0016003c3618017006e008c19e8d2d12f21c2a19ec023162201d45e2894b0e3a0fe435787b50b021dbc006800b001e1b0c00b85450ae215fc3858be70679008e1fc86af0f6a1b1c3b1800d0016003c36180170e0a240c0118ae280eb16043b786af0f6a1944006800b001e1b0c00b8b110e6201d43a68023161a09ba03ac6c70ec616043b786af0f6a0c0c322896700e91916005800d001e1b0c35787b50b021dbc328876b0d0a191404d86fe8b0311dc00786e88697350c3c740319276) (ReplayFast.packedGroup 6 0x232440c8bc710f9249e4da88a68f6b1ed446447a191f234e4329885a8e2723e469c8651117d192e4588987118103f607e80688b5326bc40e444d85e6243c1284411915622c42088979114d11163f68c4d0fe10ac61b38be284e7058c24184ee8287002c2f989c8810311d44e040118d761abc3638011006e22ac01088c911e2126c442808102861a0c4b0886e828723cc1b88d488103050c41e88f306e222ac00880211192109c040889911be0bec61689630162030445d837d096e11320a1c8850022008446489311155020636386af1042004446f827310ae066c4428b11185a02043a583c71079020613988f31042004446f88570286235404086831a8d09ce52b8a0704e620f435780110042232446a888505aa004446f868911e6308438942738022050c0ea88bb0042232458886af11e612dc15841d5854a121c0608561133e270432541439622004449a801102860084464414394ae1a2450381d510de22144b080d1893622aa008c6af11e61b1c13988bb002222ac230889901a208b42bc83710f6230b42d484450d3903465c8883c802324ac41e8b910556121401f81fb11aa1aec49388f10d8e226413988bb115633241b08a230876126c04a88c901e203b4342815f02b2050c06880110f4124ae363822d110a22ac49588c90d7624c65c688f0925700dc35788f306e224aa321c17d0c862712495c68509d9091661c80950489249e478863f03aa20f41558bde84e72a0435786bb04e626b42b888f108fe2084479861d10ae22ac363888518a209ec493849b11921a144d5886e924f075447888d5124e1a0c50a492792562352139c61d10ae11fc41e822304e60ab435e8bdf18ba2354410803f04ea05f44988c3884e7187423f8857107a22141398c510446256447947e9802a0e3469646678af230021b8c03911de23cc32786510ca6237c45d885706e21876152847f16e6244c30e8b19124d187623f8913071e2dcc0a38a4886e323cc32988570ca222ec32788df007223bc1b8861d165a15c431480c91a1118a649b81791696099c644461d91e6193c46f865310ae194445d803911de0a7c4558b111132189423b899917be151435d88d511e2199c16088ab0c3a3084683868111910dc64798651117600e4477847706e113de174834c86e30dc4479865310ae194445d864f11be00e44778629165a115422c857109ed18a64cc829f0ae22c6460e8c6e86e323cc32988570c9e237c01c88ef0c520dc44cc85370de50dc6314880306e223cc32788df007223bc59685710fd12cb65888b308fd320f432988570c9e237c01c88ef17be146415185970d26221448f88f08c5323cc32888bb007211dc477437191e6193c46f865111760e343298857162200e4477837118b624f40b9862908a20ca44b18bba8c5322ac479865310ae193c46f803911de18a45ef899904e21fa441e4927924e114c1944b15828e24da588cb11151623ca588c0390d5e23ba545c03911de193c32888df11762a062bc840e94971b0c2c249fd91da2d7446d49fb951214f24ddc82d0606210a207c40f130126564ca8884935708ac4ac402390ae008c424499591e621bc45d880313fa215a4c6c38d0a75252635788f28caf195c5d7492f8cae148c4168843176e26c23a3c21904ea1d1a494c6af11c91e6623b87988a8f151c4444799855e19c23afc75f0fe62f043f6475f8ebe0a3414488108ebf20b4149880a8e5b00dc45888a70c9e29fa188c43106211bf6445865110f5104620888b08187088c13a8a808127024c0344033818600ca311c8b7096e2312087c10f1185103e23d8579070e2f642078730875f032406080c704ce06a40d38735001601a41d7853b127e32843af835517a60f1431143af80d2002c3748535132a0fbc1b483af0312188e0d9805902c20d32310c57d13190d1e1a3861a8523207c2d0881a83c300e44058639169e09c45a682910d92208435b88270136203c31087eb16d2205c342868310321c6440f40b9869a188c02981e1057e1a1453086fd01720412311cbd304d1188618d8315104e026c4074239928608e421d444b9042203c546881e8763310429d40378762334c01b8637089619e4438457b8ae62b82225c0370c6e0ec466989bb0d5223dc22588e90ba21874360872488970ec433a8cd287632e9c1d886bb19cd0ec61d883c7006e18f435d88250762112c525827105520a7c44487990d5e1cb401b863d0606188c30e89ab1252064c4a488e288971aec01b863d100e22fc36380370c7a1aec44483b10afe188c24089990d5e1e64497872c876315ec0fd80370c7a1aec44e89bb104a15ac2bd83b1117e112c2c388070c420a7c1f781730d8e1f644444621806e1184310861d0f3234b405989fa8af700dc31e86bb076222fc01b863d0042233447189bb14de2a2a1d8c44b0d7600dc31e889d0d8e22241d88825137600dc31e88e30aa226b42bd43b1806e1aec31e83b110492c2e37783e703fe12521d8c0370c7a1aec3638889089626b4403889d137615ac2c38bc3053e34b41c683b11279112e35d80370c7a227422586c7006e18f435d88250ae2238c2a288890af700dc31e8807052600ec4dd87d9145a05cc0c9819b0af61e62225c0370c7a1aec2b888e3113a112c45f846106fa00dc31e8021119a18744e98a8a95fb1a0c4394a5f88fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c94434857103f61fc4394c46f06791c964308361101e1b0c43780370d7621cc3e6849b10da1a04433433d852600ec19e8b6313051c1601b843a80930e4c41580490aea15c443788690d8e217c49083ae809320ac1c987250e0a219423b86af0d761dac43a88730936219c261897b161e02c4363885f00922114080865313f101261c980c70192069c4ee853d1752173464b80488e0b20ac1c986bb10e6126c433867d10ea194436389770f620404382872892ef1aec42f897710e51c9639286c710bd1c961c984810d7621cc24d88670e76219439287b112ef1fc44158953131e0d5c0b9851d17451cee1c38cf68e4b126c433867d10ea0cbc4158393108a0404329874b0e0b064c4fd439390c60084433873b0d8e1c941c987050afe21ac24086af10ea193c2e98977133233fa382c02110ce218c382873b89360eba382c02110ce218c38282c118420eba382c73b12ee0a7c361886f0d8e217c430802110ce0e4c4358a0902e6061c407899f13061fc435780c10e0a21d24bbc6c710be20ac35d8a6510e5255635788748e771b1c42f86c310de211443586af0cae21d2394c84510be04043a547258d8621ba1c9c6af07251c1653788648dff11c4485469388c6219214bc7f1052e1d021fec3fd03ea1b9a2d5c55d0b5605ec520460588da01b22c9c47b007a15e439d43af8d7621ca18dc5630a590aee26780bf12ed003e34a800f0db60aec2ef89388623156c4c3415b860e2b52097c8ef025e23dc33988f50cf623a42cd867d006e056a139c3671885056e37f868a825f23bc09786970a8a2adc47788230aa615ac470889b0636056c33a88e90ba2343c44d88ef0cea23a42e8869706222adc139872486a30e1c23a876284e7172439b829b06a20bcc48783670d26337a0adc5450d2e23bc411855311c215ac44d831b006e2adc47a815b0d02232c37f827310b2164c45e8961110e0a6c17980fb0b9a14ec5f98385070227246258bc884e723d401b89230c0a1a2a0adc5450d2e23bc411855311c215ac44d831b156e0adc474868707ce17446878ab711de23a42e88697062229dc443815b161a255a0adc29b07de062434b83af03fe056c13983850016312c634427382b614ec5708751080612541398728875f0a6c1c383af0a7d0c466858b17070e26045d2853f141e082c01e859306222b8422e84030776031a2c9c3870a7e26041058a0f0286164c06487050a36146422e826b04960d9c0a08092863700dc55b82b7107e33546858b17070e260429f8a0f04162dbc1b380c708ba1d3418889550cea0c6c16588f4962300cc07b8092956f21c4342868311d219e447a88ef006e1bfc4f146678ca6199a53fc2571a25086e676821a867f149c19f495d8c7e08f2221c63d08851f6601b8a7e80db196c03646b1850e335a23fc01516bd10c63288718801f18f400741058c7a16b207dc651161101a607d806881ef03dc03440ff81fe01a2063c0c700d1028e0518068814b0294034401380260412084c01302110cfe40e87ff112a237c3ec8880864b23c45888824815b1334218832504d603240058c6b0cfe11fc35980dd0ce602b4339895d0d6219ec01b833f18891ac633e86af0dfd0cfe01b833f0d6223ba19fc527156e1abc47486b7067d2ade35788228d631ac455b41bd90260a4c0de495d8d5e23d2056c527015a0be223fc431064a09ac23a895c864b0c944bf443180e601c406e89db0cfa10c40638069071206b422a86730cfe31dc5bb845f16aa15141d7847e963323c4412888916231f6444e447f85f211fa524c819093620524e3c807104a271c44e4a159a2a21f223fc88710e223d4162831a8863037403889db1912267a18dc8cb115a308447a40dd8ac203044b8831b064a0c8c1908b4912fe10c422b89e7191211fc0d6818701ba0bcc6328673049e02a42578cf31755279e1c1847d08b5270e01b86608e8f24446578d268823104447c45bb91622e34445441190b612444d88888809f00dc2dd86af009e16dc20886198d061862208c681009e165c208872d906a272c418441188221d1c39686810b2e247c3c782a3139621f2396c6af009e16dc341872c8e8f1d1c2db85970a4e270c45588a7102a174c5158b7a938b004440149c38b2e16dc34087470a4e272c4648819118a174c51589c18d8e21f23a3c5bb0d021abc027859711f2210c467863f0e8d25e64bc88c48e8f2de445844118d8e10421d0ccd913820e844e189c51086209c42e87471115271666c89c3138a1a6c5db85d3124e29924e2cb990d3510462db86af0b76013c3408597138210441d0c3a109b32d6447c43a189b20e8461349bb937620a21d0cd1b0742174c18180511019136601b8843119e222c458849b13cd10462db85bb009e1abc66c89c1006e1a042cb89c308221364413885d111629e466b49c191e2004441e880310ae221452788aa936b2c843f988110502211a498c18702e1013e3578683009d24ae25b884d060621ea3dac66d09dd10464bc803711c6229c203c9b50d15029e3da88f2809f16ec34082ef0b6e165c20880250d8e10445e1804f11e223e445f88e314de2332027c4110f1e19c42428bc3006e101c02780a715620942203c527006e0e54203868b093624ac4da4411806e0aa414f839512da1a2c49384110936232440c85531255104666c84109257) (ReplayFast.packedGroup 6 0x12435d86c700221abc0da80df11f106d606189ad007e187423b86bb009200dc2a282ab0d8e0044107887f10ee2044423888910f2169c1b081b50a0e251c3158220836b21e41b080371482141c0da862b04c20886058897b01da285451c420f8c3a00fc35d80490022083c11088510e4a216a110c27b0442206a107c61d00921aec00884770d5e083c59d88d9168e2142107c20f043208863928824841f040419984a7128e02c444b40c38d761b1c06140df91161c9446d40c3841e030c2c2861d18ba0044357822100921e841f883a118ba037c2d043f190a2211c49088288443088435780c307e200441d0c88b11b6248442142218d5e030c1f880110d06338c1d08221123e114c405422190222a54416420f818611dc35786c70d7619c43d8820f04420fc63418ab484431abc23b80c30d8e1aec33887b10022083c11083a107e2222c42182d50d0627f21f8c9cd07e220b4405868308a7019c41d43f18442247c408868302fa289444143a1906e21fc48f88d884431a0c671420f98ba004406980490f421ea42d388db0f4a20dc06fc6530135030e1d084770ce200443d880c30ed61d8c1c7821f124e1aec363803f0d5e2eec49e8789030a05ac1108a8507e21a7c49b820f0d0e037c272845301d21f14563811f057d037e23b845701be1ed21f8c93d030a13744ea845715961464422820f07e1249e23b84c312f6037c3da81ff13aa2aaa061c6bb0d8e1abc06143a188ee00fc00886bb0d8e19ac44b80c10d5e15c4061c03700420e843c0868319b22aa436b82f7199e166c40f88dd0186220a3c0ccd900920e5404d8780912f26e422b4867907224bc41448658b360cea422c20d1a611f3640b8bcf11751ee63f58a1f102d1c9631d8a328d7b04343ee45e390361f8443f421f93be087a100c8e311be1a2401b88dd124e278a0d2c1af0bc601cc03781a5177e080464f45e396c206ba025c49b0095168641b883d0b4e31743d486c70b4220fc41e88370b4e1a5c5538831139620d439d8a13105d168641b880b18ba117c23b831b107d130662e84ed00921a5c38984c10b4e1b1c3d444f58886141c21d809709e9130634b8b51098113b634b837109d90dbe34b882d0dfa026a148c4cf152504a61838128821b1a24086829085eb135c17a410d8c66043434485e318bd0b5e2f18d26821b1a24086829190ce2fb2086c689021a225c597410d90ca2ca43448725168609fc3198b1d0b2e0dbc2d082d70522151435e84211272173430d821102190a464328b290d121c945a1827f05211686432872516521a245a18a6b10ca1c941b789390b9a2ca401c843f12aa2c743e685a102b61ee45d888450d791f36432872506de24e42e68b1d0bc233ec35e8bb10f9a1ee24aac5b10b46234a44bc6b316390a46609829090db099c2a14725963a0a4439286890d662cbc2f186c310d921a6508898d018e21a2436cc1317d921a62a081a919311c9635e8b1d0d861a245f6868910d21ee42f187430e4921a658e88618aee0e1c507886901922182434c38716491ab6356848517f22c72356c65b10d221b424280210d5a1a245978a550d3212d45b9810e90db2344344864f165e1ab63568b1c90d31a245f68b1d10d21ab459748698d122fb458e86c51665219e3618b1c90cb1b2458e48618dd22634063484588da1c923f8c4cf001502ee1c6838f017516862d088d30b661b722d0c5a50b421d3a3e6c4630e491ee645c85a111691c9645485a111491af644b85a11125178e2f186c919c518b618b83190015189662585608bc7338c2f1882511120a543618bec8bc70a4431285e310fd189614885a11106178e14a846b97da1b0c67143fb9096272c42743af9326178c1fd4393953609a2180c5e312a1039625d83070d39012635d887301ca0c0442283930af200dc024848113321b1c5a040e586022114361886f10c60e4c430846b0c3a1fc4237880f01ca15c4363833d10bd039643086c310de21a42ae886306c203943dc83ae88d7218c18088450d8621bc02483930d8e1aec42f8873153e21a42b887b10fe22194431886108c201241c986c310de2a7c434857112ed03964aa862d060221141c986bd10d215c423587b10c4a219c07288650d7611dc363876b10e626643af8b8f127a20ac0b9895c8c4b1a0439240e587261af4434857108d60c0442287b10c56189425b86990b9a2d541bb80e48e4b21b443186c310de012435d8a9910e511ae35e8869060221141c985710092120435d89990d8e11ac43946bd8d8621bc43180490d761c92180c3af0d7a1b0c1c983010ae200dc024896e8d7b0c0443183930ae221a4361886f00921af4392ca9f10e50c06363825707261aec43987250d5e21d408086530f9a0c0419bca8905910c0635d833710be21cc36187cd0d5e0e4c43a865304ae04043f8827d10de21844078ba9060125de19e880e8f9b1b0c437886300922a7c43447258d5e218c19b87f110ca1194668825710be09f443a81010f990cde19b882b055612143384337875e1b1c116803700922d02180c03b145a064c5448a84829b0c040a6833680930124431418b82d6062a024c39300921c942bc8b9109021aec4cc86af0fe21b1c4398845136a040443a849b10ce1cec4328cd108ca1f364228653072633fc2e682768e4b1b1c430839300921b0c437885f101e)) (q (ReplayFast.packedGroup 6 0x29fc1fd885a824715fc0c3851d002a01243c783870c3e2b6c3da84b515b9033e2bf86bb04161a0c080804901c200f4240827903461e3c1d586811a5a0e041c3838515b6048c0d58255019e062402c80f7001617d410387770b2e2b9c10788cd10b624b4444420f806e083c5488a148357092c48782ef0a35033e04980cf00de06ac5598c2282472b6c1d582470246147428d861f05de04744b987b484f310741b583c0841b2c1c450420b890226620d1c68301c21aec027857f0a3614640c4818704160dac01e81a304f216543bb83ff041909e62068403041b12041df420b80420eac13c8683078e068c2ca85cd04160834379869e8347012401083ab146a30d43798cd912da040423381a31269119e4238b991a01068e01b82c5034629244b041a399b208643c9890903450d2e23d834b08a90f1e300891a81c30f1c3838a070d761c7456d80e1002200dc1d5868300921e8404d836f1576119a38ec0e10afe2f741c382bb0be6285a383c6bb01c2281c01b86830f011c0e45588a916a6288234fccd919fd18ae10e80570eed173e4b080488b0727cc02443ab87561b0c47943ab8c060eac34088cf0c060eac35d86c7111623e401b88b1090f1a0c645804884431a7c53240e187561c0c31585830e0618ac1d5814d140e121c2bf87070442213c42380210d0a2f7c070804915b629da110c3ab0ca6004438180370c56053450384870afe08845c88bdf01c2173c38e8685009229dc1b7471d8b3621f4575872c8b0700dc1cc8583119a194c0108685172234e2381c6c70e060eaa2e7c5cf10a91c0e0a68a07109613f443c462b806e0eac008862b18da0eac0a68a070732160c32986c709b21a6a315c14d140e215436385cf8ca62bba2d6c84f1a363402070c387149a2b840708b4b13cd13f61818d0089e7346c4bc43ab91620eac47688f30b361a2401b868b0936233c34286c719790536030814d0d5e23b41de86890b361b1c01b88b10e3a32f424d8d24877b018435783ab8d7623e21afc8bf11422a7c45a42178a3a05ac5b741d788ee2f7a0a6c94900c3018452b801d8d8e2af403089c50d2e00745da8b93134e0b5443786851842075a00ec69700c20dc40088d47003a17340a68217150a064c3638b93185a0d7c34280a71786283412383f9040e082415f869d0dde12d4681435f938a215c13e8697185a0dc44ba421780c227140a68857042e22ec0598abd08ca0d7c342842d03ad0d7e00886970d8e265210bc69715fe2af403080111a8e164c580836111ce13cc3448ce3006e2734283414d80c205343448ce311ce1a5c57f84f3003a266455e84811602273454e414d803a00dc34480610022351c2e68b55029a0d3c5ca851912be265c5588030829b018434b801d053e1b1c5e18cc9117626642408d470b9a2d541bb845f06e20e440a68aa312c5053634b82fb06561a144b381d680c300740a686710ba21aec4758061029a085c40f82ad054a2e4c64786b0842f1a5c00e89a91769053624280618ba2207c00e8d470ba20d7c3638b930d2e0ef43eb87950baa175c2918293029a095c4cc848108ee2c0445c856b0076056c10c80610e0606820a6c5d10d8e2e4c42a85d70baa1aec4758697077a00dc55e8c8f052608640a6872f042e16b436e435f957a174434b83bd0d7623ac5da83ab0936231c342804906be28043638b928757174435d88eb0d8e0eaa0ebc8c90ba2231a00ec6bb03ae15c4315801d09fa17442e7889903ae18ac33e857115fe338c2a284f3153a2af227ec1d70ae218ac33e8aff19c623ac31d868500921b1c27e44f588de0d84212863b09e918ae0eb85710c5623ac35788c711da239c469863b157a1bb624d8a668c5718ac3578c468c571abc0eb857119c6173c2a28aff0c56174444c863b164e0d84455462b83ae15c42e7889f0c562bfa356c1750db51a7e24d88b082b719440ad41d78d3e351c49486af03ad1a7e6a389488b9f15e46a389490af2351c2e786af11d9173e2bc8d470b9e24a2315c8f30ece22c200ec67d11e6075c47285790d760072248c49111c518766548d268c0b15c43f445df8ae214622c2c51905d20bba272c90f0125129e2b682990cc5114e1cc860487e30c142f0869a82eb039437385df02e90e861038bfb0c350cee5d0847d017e1d4422a42af84c20cec41f42618d5e210c13082af106a1b0c3408bb4855f20b415783a1105229e41f884530d8620f2229c833106211dc5ef88370d76336c42043f18fda20a441680b30cb21abc42189bb12ce20d434287c100910e8635786c310cd0e56525867086771fb441686cf1061098634b89bb1a0220a2100c2d5006e2c1416a88a90277308446340df8d1208045328a4901be126c4648865118d037e45588651151030e06189ad08ee1aec36380110d5e037c28181fb007e0984024813b19b20e544b68cff0ba62e5c40e87e110a504ee15580c112c625c4195813a84c307ec35d80110d5e297c66c86831552088666c86d7036b06d4423880d10a62154667833a836b352461383030dda323a06fc037018626b42a286bb0d8e1abc06f8683156a06d45418b2a836b030c35d86af01be1b1c00881b504421a0c50142218d0a08845248a150936019c34188c68443169c107c0370d1506d6342803705562294461849b0d161a0c35640df81be030c2c289ac81bf) (ReplayFast.packedGroup 6 0x2420c8c65b00f606442a285690ac615b43ed87cf0f7e02441f7851b0c420a9c14e85c10ef21eec3d987e3168e1eda0c8ca5b0fc6095416082eb09c61eea03cc10d0d15009633a87e3004a01e40c881bb0d8e1f7c319852d0fbe073c22f87df0f86024423187c7070e260415d874d192e116a0ddc19107fe0644012867500f21f8c2b485630ada1f6c3e787bf0b6e18846038cc507a61f1c4e787a6832319d43f187bb03221f7c3198295135e1f6c693856d0f7e301c3e387430f8506463dd8025032209c41498671090a1e9a0c8c7bb0cea1f8c27182c50d061eda03cc6750fc601ec02f805d00b60114020807d008606443ed80790e9e169c2af861080f306443ed86750fc61ebc31f807907aa1f7a03cc1910fb601e4012807b00fa06ec28d85cd0b2e18320ddc1910fb601e43d786750fc6009403d807d0a36165c33d86830fce1edc62686510c221f1c2b58bdd0f7d064603c87af00be017402d80450082010c5c4874f004a06440c983e0832305f403d807703760a1c14787bb0d8a1f7a0c7c563175901e6012805f00ba016c022804100861e2403c874f031e06440b5805703d60ce43ed85e90eee150219cc6750fc6009403d807d0b4e157c1e8853c80f319d43f187af00f601e41f187bb05aa0a1c19c43c98b6e0f245eb43e38f121ebc012840707c62f5c3ed43e38f5e1e2420386750fc6009403d807d07c61f7c2ef82170b2e14f42e6860c880f145c33a87e3004a0f243ed83e307ff1b1c3ef43e38c7e0f5614789ae879317a4340859507c60f545c141538f5e0a3c0a940258cea1f8c1e48043008a016c02e805f008200943a783ff0fbe0a5414c82830f761e9c3d9863b080e169c36487da880f151434587c309361f2c3ad89870f8d0ffe021804500b6017402f8041004a1d3c2a2807b00fa15d41ff87da8793010c022805b00ba017c02080250e9e151403d807d07921f7c2ba87db0d761f8c1ffc5a70c210f462e6860a8793010c022805b00ba017c02080250e9e18d42a286630e821f6c2bb81cf87f61efa013c4630f8500962b985710fbe151401287af051e24343df83fb0fbd00962b887df0ae61efc2a2802507f6009a012c5710fbe0a6401287a6804f19943ef402587fe15c43ef8271052a0a0c3dd87b3004a29841e88535034e06a4013800b04a609440c482df0366073c1e4859487a3150c64b826c804f14d40d381a9014a002c1e885950d0628d40138057198d0ffe1bb85730f7e15c43ef854507f601dc03e83a287f711b43e143c78d9e20221e0c4750e750dbe23984a6869711e424940e781ce03ac241803e85ef00cc0054279914a126c461427796962c52125c6af0fcd085602b80530965083e4b8852116d1082e2ab8a5a84031d0c46041ef875623da0eac85d0506209a0e9c5191556172a01ac5730069048e060826f0352048c00541a398d22b04135412388f20a4208fc1e9023e0162030c6c701be048c2bc8b910416164c03080a7814e1a144ca40618756068c03086810756068c2e6812301be2e442c986c70af2082c0e984d9117e259c46641d383a600dc0ea88b519b622ca0eac9b503aa12dc5bc85a713d1075668d884f0ff62c6c232827683a721e445088a3035724b442541a38246037c5c885930d8e15e41058adb0756068c0a1c1430d31068e1d58adb02771a1467f41238d8e037c01b83ab0042108c09d81a303561a6432781231a5506ae21180370922174c09141a388460eac2a38021006e2324478849b12c201240d1868300c1068e1d583710d3104ee06f842307561b1c2a38021006e04ec3cb87590fb6208446a88c911e2237c2a6875509e212ec25c849b036e066437385110db504ee25a80df08460eac01080370276068c0d58123824623420d5c0df08460eac36385470042193c2e9839b1186126c0d589b1087106ae2a3803712c2012414f81ef03aa1ef458686f28347120406f88e311b22c0c227413b897a043c31184b707362332091c39b0b4e101a070c62d1a5d037e36380cf8d7615fc01b83ab01c200f4067875f024611ec13c80df081e013c30c851b0d0605cc3c4834b00921ddc2e68945105a2dc441c40df8d76048c06780e108f600f42bf8037075601840d180210276037c3b0879f0fc6209446688f1115e222440388eb1a56238c213809f0aa608540d5852b093a126435641ab887a2a5c2ee40df8356037c44241ab8356074c093820110f1074e100887c83570804441413b908220c441a82f71395048e07080cf0d7600dc1d5812300c2074c34281ab041e04ec41e8833106a10c441d420f919a23c445f843111d504ee107813b1612232209dc13b142a27c443c413b827622a421888a282770b54575813a841f228443d8b8d116506ae3288a8b0dfa06ac45f41d387560184024871309da0dbc53b8651035720cc57588b882471a0406786bb006e0eac34180490e2613b41b782ff02461f6404d8c8b1069048e32888330d62205a067c0e1007a15fc1d5820b019e018409180210d0a068c0248adb15bd048e1d580cf00c215fc35d820b01c200f409181a319b22aa40da8c2d0d35068e2bf8a4c824715fc1058adb0756033c030812302871a6c4958d1a814f30b40534123819e0eac2bf820b03a5033e2bf86bb0416068c1d58683019e061c28d876f0b2e0bbc34081431a2e055c0918b550b9a))) (q (q (ReplayFast.packedGroup 6 0x2763618060805b1e1c32c802d0f9100be070879100561dfc2bc86af09021aec4cc879f0ee21b0c06f891f0f2e169c3c6402b80521e1c3c186af0f46194404e402980561e340708791005200bc36186bb0d8e11dc3cb879f0ef61db42af813b0af2030c3bf87830ed211bc5d9413b80561e34016802912421dc44d68999163e28b2015c0e10f2215c409d802b081e0a8c3bf876d0ef619b436186bb05221d8c3cb879f0c521cd42b5853d04de173464b8a2b0b361e52015c775027609c401587710d5e1e8c32983748057050c09d82a90ef609c4016802b04bd04ee07081d70f21038609d879b02a605e435b80e10f4505e60bc815382a61e7c09d879b0d521afc3d180e10f2d054e3bd813b0f36064409d879b0c66054a0c8c2950ed9038601c80e082f31b243cb41539a4e155c3b6413b82861db409d86c30f2d04ee327802d005e04ea0a1c6af0f4504ee2e9896482571abc1d540e1805a00bc2a78c1e813b1104230812a80fb15cc1c38981076e100c398407b9096118c42640779a7a223c23688a080c7151428c88fc80bf0c0c64684d880bb191445f40318062216a02dc045142a248413c4045966e1a2a021c13b0285010628e834f127900c654f8850804f00dc4884017870e0cea009c7ab00261f7c03187c7004e004c3ef8031052a1eec02d805d0086017c0208045002e1f4c2ab86c11a6e1f8a031c0130fbe00c414c87a705061ecc14787af04e2016c02e804300be010402280170fa6155c4b8820f02d607ac3f186330a5a004c3ef803105321e9c14a87bb05061ecc14781bb0f5d00c6031805b00ba010c02f8041008a005c3e980130fbe155c01886bf0ee61f8a018c06300b60174021805f0082011400b80310fa5018e03b87e300c61f6c35387e680ef004c3ef863300c61f6c3f3805b00ba010c02f8041008a005c3e985571a4e0a5435a87ba80c71f9c03186b70f75018e00987df00c61f8c319805b00ba010c02f8041008a005c3e982951221018e35487e680271abc3f380130fc6005c02d805d0086017c02080450fa61ae4018c4ff0fb5004e00987db00b60174021805f0082011400b87d30aa601ec03e86af0fce174c3074025813e0722009c3c5002e0a1c3d780250f8600843e58c2104f61ecc14987a704e2005c1608331058a28243db801306421f9c4b387c7041e05ac4b84025850e1ebc00b84e30cba0b0416282fb0f6e004c3d983030495004e50480310de6258c0b581ad013a2f2c10182bf0d0a045400940178086011402d805d00be0104031874f002e1f7c2b1815300c6005c3ef8043008a016c02e805f00821d3c2b186351a4e0a0c14a82990f661eec3d381bb0a59005e021804500b6017402f804100c61d3c00b8173004a03845ce40258086017c022805d0082016c01286dd00c61d3c03d807d00ee15142ba87db029a166430540778086011402d805d00be0104031874f00ee03862af83d080ef005c0b9807b00ee06fc0c982710ce2117c031807700fa14fc0bc837707461efc3ce87a7051a0a0414987af0f6603843dd4063804a018c3df83a50fbe06443ed814d0ad6302a0c8c3a503210f1636287ba874b018c3df856d074a00dc69343a5874a1f9c00b8271051e0a0c14a82990f5e1ecc3dd87a70312061c4c48c6b14c20f4c185800b078a0da41c58354874b018c3df856d0086017c022805d0082016c01286dd074a1f6c2e88c0a874b018c3df856d002e05cc5ce856f002e09c41478283052a0a643d787b30f761e9c0c4818714c20f4c37489df0b8614ec1a3851904a20d3c052406380c6005c1d286c30ae614fc59c85cd0dd217bc0b585eb0fce0fe464d87c70fbe00e452984b70f961a143db8a770d921eea1d2c173074a0f543ef43a58fb615cc2b4807b00ee14fc0c981be80c70e1403187db07aa0e943ef43d58d5e037a1d2c01702e615a403d8077173a06fc1388283052a064c3d987bb0c5a09a2031c06303231b0c3ef4063870e1f1c1bb87c300c61f8c23180390cee1a9c3e589d30fcd018e1c387c7002e18841c083e10f5e06240c38059121e1d0c138829504a20ba43dd40178086017c022805d0082016c01286dd00c61ebc0c887df07aa1f8c00b83a50f9d0f86021805f008a0174020805b004a1b7400b87cf051e18e44d787db07c20d143df43a583221f7c03187af051e18e44d787db0ade14741d2856d0f7e1f0c1f0c12d0e861e9c3e382bb85761ba416443a586ae06443ef80630f5e0a3c31c83d50fc626bc3ed807b00ee070c0c983a50f7e1eb43b987e6874b01dc03e83fb07490f5603187af03221f7c1ea87db051e010c02f804500ba010402d8bd50e9e05f42b18b9c87ab18e41ea428785aa0a1c271406380c61f7c0c8c02503220f4636187da8323010c02f804500ba010402d86dd0c06053403d807d0c1a302c2cb85990a8a146c3e740638086011402d805d00be0104031874f07a21f8c31981910635018e1e887e30322018c65c83ee87a307ac0c889c2867318d418d41eb84e20a5412782eb0f7506460c88283052a0a643d987bb0f4e06ee01383fb0f8e0b943df41918cb6010c02f804500ba010402d819107f61efc0dd87e303d601fc3a741eb812215cc05485c90e6d06ee1fd87bf004e1f1c22f80250c6606ec3e1873b05761f2c24d81cf05921ba44d787da839f18cc03c41bb8cb6) (ReplayFast.packedGroup 6 0x80c44e88f111c615443578d2b01861774027851f07e71b1c0b983f288070d5c38243c187820082101c6c70d5e100a0b7c20302dd06b60b581ac881f1bd446c4407920e00d2176c5c305d90f1604c80a107890e261c48ae8822703a4089809287ff156c69343fd914600dc1e888cb11fe349c4c3846d0506224445982e5109d0f46357812b87a2012436386bb10fa2334162812a87a31a0c1e8412b8256230c466863b0d862bb446443d18d7604ac69083fd106a0ffc43e83d10d450ffe09588c30d76348440c86c31192053457143fd918e0ff409588c30e662062152c5d5067504ae4e0812b054a0ff636188c8854b20641fe8407118a154c15243fd865e0ff42e685d3118a15c40fd853d0f6220d40c9884f1a360df6329874a854b0cbc30183fd080e23141ff864f140e0a9444880c311660df42978193150e101c4ce88c4880f0ff419785710f6216b21fec7fb10320cbc34b83fd0806224401d86c3119223142e9864f0d360bec14983ff0aa6260c5168173032609a43358c811455100e36180ce87ff231432784f287fb206436188c90ff61a5c2b888a301be1ca444843fb8ade0f221fcca350b2a14d461443f7905a260c41743f39632201a1f2c0b101ad0f8e063899e87b701cc2f8893a87870994049432380a617140f3844883e733c46634181864606020ecc9bf0dd22fcc00540018a9e0004088c5d30c9e0fdc34c40018c9e28842a781f307c604d4175870d067618cc2e9858f0b221a34345811103b20f6c24682a300020f0a1f1c5d3133907ce2e9860903e62812035c14d00d50f863b287530bb21d5a035c06b11d10f562d285a3050d076e5a68823147621620e1c19b00760a040e081c315f2076c02543d18d8a01821e2c347050d0e9619882868747004429383a30ba6195c43d88110a5221da1d1c8b7184e259c4624013802616d2014c029002630ba1cdc013005213d20bac029002605d21bdc01300520ff2189c02900260c4a007c0290026003a042c01301090dd6014801306f5012e014801300950d960148013159d0036014801300190d5600984428033004c014801883bf004c01481de86a700a436840038052000a1a8c0290da90d1e01486cc867700a400989168663004c01486e685d700a400986d885cf00a400986e0808f004c02342a980261b7a151c0130da50a1e00986da84f3207440d839b1041097e53b881084a3131c419424b97d22dd440d4215890630c20f5ca0b10e1075e4db887080fb265c5e5402b83ae01f4015803713ee0d420ebc07d006e00ac0eb8d270366058c23e82a70a8a152417981bb06ce2aac0df41d780fa058c01b802b054e1074693854906d611f42a2854905e60edc1bf81ba8393155c46f41bf85ce01620ddc0a50e2a03aa0c8c71508ad05e62a78cae82872ffc45d40d181a2232203ec6c900f9038e40b85691175038666d88b480fb00ac01ac037006a205c4d788ba806b00dc3a18d27102a15a4455402b81c600ac14186c910ae15a435b884b00fa213c01a81630906050c0d986c10e76038421c4143883a12a4277407d80fa00ac141884b0d92215c360885b0d6e2174319849b096e21340a18a6710a1050e071802b05061b0442d863313ea03862418163054e093c1288189030e02941e9836506fe10741aa83e509dd01f6015828310961b2442b856909061b0442d86b710ba18cc01c80e1028601f4427414380560a0c364885709061adc42e873b1a76214a03ec07d10ad038e01582830d92215c2b484830d82216c35b885d0c6600e425a884b01c2130c427807d89361bb442880e303661a641b585d300fa214a071c2a7049e09440c4818707a602941b5837f06aa0f3469440e1909600d64c3884c80570a9c40a802b08be118c40b81630d82209401a86c910421adc41380e10e76130c40e84ef0736107440d81b30e3d0386015845f02c600d436486c1104a00dc1538a4901c213bc20e81b301c61c7c40d40e3904a240434540e180721b2441086b7104e12d4606880d0d0629b44074035806a1adc4134035854e00ac22f881508c6205c36488210d82209401a873b095207fc40e81b30736206c0c4824e806b00ac40a86c1104a0a9c23188170d92125c01b8819042a33bc34589011036093c12883d3030e0fb41f28647014900be26587f0805700ac47d881b0ab61b24410402b80560a9c1278251030e062405283d30c42208440a803711fe24942a2881d13be0eec07182b0805700ac0d982eb104a0b0432d836b006e1a343478597092e292466f803502c6107424183f309de0edc261835280570bac41281b305822054015881f11fe206c2a2855b0a9220842f4841f0b720d1a015c9ff103500a63b6878300521e6c0708791005615142b685630ad21dfc3c68797005e050c3a182bb0f0d050e014879b02861dec3c186cf0ed1050e015854500521e6c2b6877f0ac61e342b48797005e1e0c01b81430ed2054e2388660828703843c8802b0a8a00a43cd856d0efe158c3c685690f2e00b43b8802f00720dd4530813b8dd22b42017c0290f360a6414782950ed21dc43bd802d8c421bac1e9402b8f0600a43cd8ca500521e6c070879100560a0c14c828f052a1dd43b487710ef60304312897100e60e3c0d38c98805700dc0148d270f3500a65de802f0eea00ac3bf80290d5e1aec3d1802d0ee2)) (q (ReplayFast.packedGroup 6 0xf4424d80850d06012408089ab021d02163448687010a115c25a89e31975021637780c5192224dc10382be80cb11dc2b8868112f6130c58540438d5e003456d86c30756010c1e886850d02012400e8ade8087003402d802103f626d40214021808a1b0c35783ab0042149c1e881270022030c1d1885314de2132006c04500b61b0c35783ab0c7a00340fd80110186008456b83d10936026c03284b712c2060c0244065808a016c00681fb0d86004406186af075618f4022802107a2026c24d88b70ba62584024881704321b0c2938ccd0d0622e2006c05b053e1a24361800d0ae22f7c1f784df1786139c0b9808507a2019404b88ba80cb1abc1d5865100c9025e43d89d70ff2260c40b40858ae20a7c342868101560f9c24a406580b60a7c5ef845f0d5e0eac25b80850d39003602d829f13b6011436186af0756008429387e5133e0f440b980b100ca20844018899110a0dc43ac88df052600ec23780d7038a070416380e5012e084c0cb800c80cb00841e8849b00b60a7c02286c30fca06244ed86af075618f40c288811732026c32784770ce2144c34d869913c60bec25a88830de611543418064830b016c14f80450d861f940b985270d5e0eac19f864f0ba61a6c53b82fb00921bcc0c98185140a1a0c400418580b60a7c3f28173008a1b0c29381bd00420f4424d805b053e1f940b9863d1306278c341881e824f00841e880450d861abc1d5812710221fcc43b884711021cfc5cc81c2824f1abc1d586c319b2049c410885711be066c49a86831909049e3578cd900420f4436183ab0c7a121c0da410f90921fbc4068983108d010e3578adb0d860eac021814d0d060124080896710f61f3442640df821e27a2057c159017a03ba030c4cb161d016e36180610d5e0eac344805b0d0a012426085a10d021af202dc3d1015e018402280df0d8e016a06fc49b106e2a7c41e405b8c7a1a2402d8b12815f011436180c300221b1c03086af07561a2412284c080c301841e8849b0c7a1b1c36180af01be1a0c5a040df8c7a0cb2057c6c30d8e1abc1d580df189a01243418b8d015e221206fc6c30d8e1abc24d83710b06298c34182d5015f049c441409b90f629bc4404061808a1abc1d580210d0a15c402480610d8e026c3d880af035e069c10b8bbb06ae0d3c5aa85cd036229dc3f9895310f502be010857101361ec402286c700c21a1402486810d5e0eac31e847709861154361804109da0534626844502e60fdc12f409b808a008436380610d0a012435783ab01361b0c0618c4d04c101860108571008a1abc0308adb0d8e1b0c061879880c31b1c36180210ae21a24022868107ce18f434286af075613b43d8804900c211dc4bd84c308aa1dac5e18b0f0082031c10f818503fe125405787b480c3194437e883316b6205a022c6af008a1b0c06f40458d861b1c12983c107a21a243578061008a2e3c61042538d121abc030804509820eaa022c6c70d5e1a2436180610d0a0f4424d8045107a299444242458d0a0f44022c63d0936011204ec6af013906962fc82f483330e3c436845c80cb01941fc400d86ea0032095c46f1299026e2b881a4810b0bec234826a80bb1aec027c6c3115e1abc02e8085078204ac2138037009e236447c80611082026c42d86530446066451f88e28333216c04286af11f2199c36384d8813701740428a8104ae021435780611082013c46c88f10b02209402e83c102560e6401b88f91a56238c248809b09e20ebc0cc86990d3612ec189833115c60864387861280bb017434286af11f222fc3288085006e018469c405d8d8e1abc47c805d117e2224357812b11f219444d280fb10e61a0c1de40858d5e22bc01b804f11b223e43b0889d1a3a09140958085104a1b0c47886c70186222445f805d0ca211844b585ab1446126424e82a301ca07e419d4085915e1abc122812b084e013c68e889d006e201c237808517fa2102042c04f0d8627341f98085009e1abc44e824502560a7c457880708de109c68e8037181e094a122c6af0d86013c36382e6810b09142428084848b209435788f910b609f41118275064a1a14122888909b21c244ac805c848b216c042827d04ea0ab401f889d115e013c12288d8864b09f402483250d8e2222192c04f081d09f613e808510820aac3388325119a1b0c34087208407080c0a843258916021435786c30d8e030c26c8be084fb22bc02780851a3a294402782ab0729021642d88070d8e222435784d9113a22bc47c804f1a3a00dc46c87610d8623c455a88250b020c940958afd08de00ec13e80d90ca60cf41a980e501090d4e25c8a6c867b175c6804085884e0cec1988085153a0d4c04b8cf4864b1abc02786c305cf1a0455a420385ce1bea0a3c40b04da051c4bf404f8d5e23e402788bf0ca21b0c10183250d02053434d43258406013c45f86af18ad080e36386c311e2080c44e804f117e22bc23083250ae2222435784d90f62209419e8806864b238c02788bf0d5e23e4010812b0d8629bc478404f8d8622bc4788203113a030c403846f009e15c43638889067a2092027c6af0406227447888e30aa234ac0618807009e1b1c4448411053e1f940b98324809f080c0618807113a209401d88af08de2104146809f07ca080c45784770186201c44e846f0d5e008409584271082027c201845906ee) (q (ReplayFast.packedGroup 6 0x136a1cdc48b0d0d0e5624584b28213122c084402d95e200b207ec0fd00590df61e7802c81f303e40164375879600b21b8c4c900590d96262802c86c3130c016435f895a00b21aac4ab00590d4e254802c8697134c01643438cee00b21a0c68500590cf6340802c861f00541c683b0803b16dc00e42a1861e0cf205cc2a1017108161028d1e867f271c0c9432d869e0ea210fc21f19fd006e00d83c4841f0a741074215842a0eda180c64f0601007e00f8364864f19240f743258ca627b218ec29b12d10ac62b982b0863717b422343138ae60eea17ac5eb1849038e071818280f701ec0cd42e78b7e3312065c0cb032d0b9666581b0857733f40d741ed83da064a15acb3f03dd0ace1a7861e83c307840de42ad930e21e2155c495005900360068aa4853f003433741db801a076a13fc00d164507ae00681ea84fb00341a541d7801a075a031c00d00c504be006812e84eb00342444267801a1c9a048c00d012109860068cac84bf00346514253801a0c72122c00d064d086e006821a845700343344083801a020a10fc00d19c9085e0068b1684270034686420d801a0d02103c00d1a1508160068d1083ff003461b41fb801a2b0a0fbc00d19a9078e0068a1c83a3003460441c5801a0aca0e1c00d0569070600686ca837b003441141b5801a1d720d8c00d110d06be00688e88337003442c4197801a23ba0c9c00d11e90616006889a8307003445e417b801a22b20b6c00d107d059e0068804829b00342c44145801a238209cc00d11ad049e006858a8207241c62f40cf801a0812061cbf10c3902760068d0511d1017600683b311e9012604a8124801b1b1c00640238cfa00b2006c05d001a008c0248879102a027441886af07562d6c2de409d80ba003440a8023009221e416286af07560bfc34480cf013a030c3fb82930205030e36180c2819f017400688790046012435783ab16a61b0c4558a8d1152017400686af16a6008c024887907560bfc34080ce82071b0c52288aa81eb05b40f140cf841a1a72027c16f09a20afa026c78902060afa011c6830d5e008c027800d102a0eac07a8127065e1b0c02680cf1502108a026c00d111a22a44558abd0099049e011804f001a2dea07ac6850046013c1d5800d041a00341d586c30e05022e024887080bf022c02f40d1853a00144818558818b15840c080c109ae279a04bc1f70625021e01b852c810b0a6c134402d87a2232c042887d005a228c31b8cb5103100b646480c501a200b41e888cb0ee6025c068802d010e213c46488a307a2232c07a88c510c2049a07ac3d101ea232a043c3d11196228c31b808510fa09fc33083d11196228c31b808510fa118c238846d11661fec0438890824f274444840f58aae206204bc085012e21f206fc2d506fa088c0b34085810a1b2446440d78b620a8a04dc09501cd021604283d1119600b4319809a81a3233435f88c8810b1b04466402d91460f4446580df0ff6034404280f501ae230c40c802d07f9043e601833106a903d61e888cb08c611b423888b31122029c3fd40df8532206206bc3d1119618cc18d8818810b0f44465808510f900b640c83d1005a232a068c83507a2232c1478818805b15142b4856d119200b4448409787a2232c4598819052a025a062c6b3119d029e172802a813726bc40c40978e86228a043c08710320f444658d270e2e26bc2ab88c311920aec462408787a2232c042c295103101963a1883080b7016c15f40618dd2309202dc20703a101161338a9a808717a430d4031828a04e2011c68900b900863c28606803b0f242f483a08023058c14e82df062a1b2405c400d8d8e1b0c022800d002211dc061801d07a21a144bd8049139a1a04010810d01621b0c02d80450d5e0eac5728173171609c414f894700450086086863d152221fa00ec49b0d86003431e80790d0625ba008c00d0d86004445d887b116a010c2d389cb07a1004600686c3008a18f4010801111aa226407a8361003a0344326401d8d86008444286af0756194434280490d020bfc00e402180b6008414f800d0d86011435783ab00620bec13580b100c20f44342804317d61a041a189cd1106169c57b4061808a18f403084610dda224a030c6af085a0eaa021c00d0c7a1a140248681021a2a42018c6af075619444b383d10d02007636186af0756007434d4021801a016c02286af07562b6c0108031090a0aac338854500861a14024810100c202144288739109220342d38064810b1abc34280490202018456d80450756178c2d3872510ee1cfc408806586c22a7c4b58c03094a128c34e850b097e05ec1d2406190f6213440b82c517c9017e043825a80870f4424d86af07562a7c06f403180421abc56d800d0d120eac02183d109360d7c01884b700be1a72021c68500920084006804310a21c9442340438042010c3f9800d10fe011443b855d0b4e21ec39f868507360122021c685009208ac357810100421f844da87b880431abc3618011014d0036361805b008a1abc006802103f615c42c38d2d06ee010c4018899110a215c616806119922b4c45d40618d86016c0fd80450d5e0dc42b885871a5a01040c48689075618f403280d10d36053434185ce8087016c022800d004215c434486c30b0e34b4020818902e607ec4da86af075618f4021847717861814030824700ca) (ReplayFast.packedGroup 6 0x1b2435f846b0ade01d406d80f90dd624fc2f581b1032600c403780f503de06f40b681d102e606bc08f89450115046601680ff073503e62cb80ab0d921afc235856f00ea036c03881b1032600c403780f5023217ac53983d703de012c0d78033141e047c1cd8371055603e452e802c823f05ec01b8341063e126c15f8175028204f422e8182806701c41eb8539023e0c7c01982be823f0e6c1b882ab01f22e6c09f826e823b0acc53941198ade036c0378071043a186c21084eb05220a7a06dc6e917e6002c20d894b0c3501d635f846b0b2e2e1a019c13d04dd00c635f846b0b2e2e1c35f846b0156012c36485970ade29cc01889bf03b20324267829108ba036c196403194e607a42b7807500e20f5c018827306d20d3c14f80590a7e17ac08b818b05c20e6c1b882aa806307a453980750ade00cc2108621023e016408e8b11030e283c1c9832d075a070c01880e8806701c448c836d0066036e6798afb04a6091c13540758ade1ba449f8bf3139234641c580da80971afc35981ef0232106c364859708d601d4006804b06ca132c16c407580e617b42b7861b06460872025c1af01561b243598145042607bc27384e9048a061427c81930b4a125c0da803702f609d42138631067e01d40c181690096059c14e80c1143505a60b48b030a6109d6364849705f90916364846b0232106c24b80ab0b2e00dc13a8341092e00dc13a857d00e6091419f821d0c3610341df83b7007a0dac1cac29d0c810cfe0c981b114ca05b2176c42709f218c4025843502d228141ce853085b303ec0c1411989ba046435981ee848b015c02983948233046435f8193030600dc24b86c9036206bc0ba896103f30d0404541758ca206d425b868f05b20f540fc81748233046435f846a82af099c21a41198d7e02ac0bd86c9036206bc0c9833f04b6046400581d903e21acc0f78213001a06d434c8149897212ec19882448233165c05586c9067e096c0c98037092e06c403780c9029204641ca83ed04ea094c13781ad0a3d046624b8118829302ac06486c9032600dc24b81b105da04660ab81190292094c4b0808a85db15bc19f825b05da0e5219fc49700ae014c1ca82fd806e0d0413a41d98ade076214fca731a3224fa12dc35306be0162079c4270e0902ae05580f3068107160cc81ee81e706bc0e2819301e6096c0cb86a903de085c1158c3e84b7071435f819281e703cc0e2c3bd0d9207120f6c04b0309078e16e80a116d907160e2821703de05ec0d781b50362078c0f682458d2a0f520f6c5e102e9078e10b81ed03dd071635983bc81fb03e415540ab81561b2405583bd01e71b040c940ab8116066c0d781b105fa03cc055829f02da066c04581b105fa00dc0d780fd08d6140c35981930362066c0f78a4701bd03f604581b1015605b4161819b006e06f407e878b028a19545ea40fd837a022c0d882c30336190c09c40ab815602ce23586bf078902ae0458597015603f45c380b3037903f60cd808b03620bf407981ae8157066c04581b105fa06bc05580f3877a065c0c986a903de085c61f40ab837a022c05580b3848a06c2055c1b104f6061c0c4819b011605ec01b86bf03260b1405980ab030a1acc310821700b2243c3e080b101261a3c24d80fc8157022c35f80b30362064c162827b030e066c05580a50d6607bc10b87c1016203cc04940b38b2e0cfa055c3990b2e15bc0d8827b0116066c0b380ab061e060c0f180b30f8102ae35f81c50156059c5398d3f036209ec0cd808b05fa07ac4ea86b3042e096c059818307360d8415543b3853a0bcc107433f8ade11fc28c4315836611340f942f58662072a168c2d103050b5e4b38182857329dc04541ed84561a6a0e5c59f0b3a0a1a004c009037906a61468166834b29dc0d84199948e05120c0c1d1037902b61d9867b0ce619fc0cc86a105ae1acc16481810ac2069405681a9010a1c8c13782b90a8624c40c384510016072c63c8255146e197a0d4c1810ac202440d4800b019226241e083bd067d02b60d2838f0a86117413280ac833319cc33d83b307920bd40f6807100e617dc63180770b2e066418a8633074e14b218ac3a7117e0c5444e41998bee066449f42f5876619ec33983c903da1a8417a43c1874e008433243a798aa20842b6889885eb0ecc352867b0ce60f2417a8bd10a76002c2a28c1901220be217ac2f500162fcc0d48c690ae609bc14e8c2a85eb165c17a83c9183202441d38d19166a2e521d3c57319be308c1c0836b0a36069c0c483c085eb17ac17a893f0ade2fcc0d385190dd6002c1a78d1900660e9c4c4893a8793165c0c9846b077a17ac17a893f0ade2fcc0d385190dd60d3c0cc8391001618841e0c059121e2c420ccc4010d6a0f020c0c1810bee06940cc43c5835e065c2cc8138878315bc37583da85af11ac0f6c10d158a07b416b43bd835e166c0cb43bb917e31d40c943b387661acc41e43b382da202c35b8b4f006e26ba1d7c4f90bb625421d5c6b30d52339c0b686b7107a20e45a789108753261c418427b920a066c13d81bc80c325fc03041478182244c0a38b72847f19e40458225012a00dc0d882c3037a074411f4393834e0e4a104c971041215821d2c15f06be13ba18ac037131500762b7801c81730c5405c4205884e0812022c263008900062cd800082ab0a740aa43a38916))))) (q (q (q (ReplayFast.packedGroup 6 0x22a0aec2a702ba02a407841f5932e0f8a0f8c9af102907b61d38d26827b18b409e41ad841206b44b841e98c5a068a0f3c8ab08da22620f2c7f503c1018e360806283bf05dc11e41cb8496198a0e2c7670309018e3548062834b17a461241a19ab221ac41c81df127207d41454191831a203a0a3c561053a051a0c5c8630e5622820b9c07f1029050623683dc8257304441b40d1806e317a033c0770cc1018e35f812b00ce018c06881b103de065c33a8135028a00142e9805180a206f2068c6750256019c03181350cf200dc06881730282253c4454141969e062a068c063028219e40958067006e04d4068802102e2062e3a3818a81a3034410785c706d6314a0c5c0391ab235220b9c4ed11e5050633a814081b3036469341418cf2018c033812b026a040437186d6826b11d42b983870ec5035606a8856821324442d440638256019c09a8679021219d41038063036206840f74063969e0504103802101a2171c1b5806301e6179c1568295089505062b98b4f0042172406880550e6d042601a86790cea07bc0d8808b05fe065c1038108826b036409a81ef030608ac0a041358cea04d20b8c8e5026f244447941358cf21c0410f8101040e04d466185d1134504d64548c3f1155025e09a809681f30d8422a40678cea04ac33c817100ce064407c827f126503e601c813701f22e4c44188850072087c61f82fb0ac200843a040f981f2062c2e8803914ee087c61f82fb0ac20a5a07cc03910de29dc6a3886f007203e425a891c82e305c40b981ee82e3081c33c81710362068603582b882e3081c33c81710342156c09bc87f15fe04da0d0c0371a4e06664be829513c1064601b80f311e6236c1ff81ee831700e40fd4067836206bc0f7819700ce04e20bacceb115505ce45888f311b60c444604171915622ec0b4c27f130d055e5ad816c8283259c1a1406d80ee01b209fc371001504ae33a812b030a065c0a081ef036201ac09f8196825704ac01b815710ee32d44094157942600dc43c8cb51029052614a8814825722ac44c846d025505062b581bc827f001451581bc82570e9c043400380061402091c207106612dc27d411f905e11cc3f64109987e06ba07cc9a517261a62033c067037903ce4458295104d036613d8907036102ae002856481132e04045407588f200bc024819080e3175c152404988f21daa018c5530a9e06f2006c22d051e0782002c17b001a0ef40c986a9001a0ef40c9800503de01ac1038679011607bc36081a4800b06bc00683bd032600c403a84cb000a11d422a4005835e02ac00683c5077a064c0188075099601cc038859701b203e41ab8049000a05b404480c102ce027c13387048113132c22e4005800a1172024c42706850016060826706ae1aa40f7806b035e1b0433c81b1011605040248b8b04ca001412a8343012a03ca002c00503ca0da40b880c6809303041ab8515030e062453b85ff018e189c1a1826506d21c14084808900b2001402440f9830a06f40cb85970a3e05cc22e80c102ce1b044c181b081b306f401b848f01b2147c0b9818902da31c433c816716fa022a06cc355084e125c01b835718e2055a03ac377071e0e0c3548197030a05142a88074806300340cb83c5077a064c05585970062036407c811f029a15141bb838d0a6e09bc1348123018e1b040e18c5306ae04aa08fc18506ee266c28c81bd06ae15ac091811e827b31a409e40f986ee1aa40d78387028a07bc2fe81970aa606f206cc00d077a064c35483c501b215ec00683bd03261aa42fd86c1001a0ef406c81930d5219e40d881ef01160bfc07c40d9801a02ac1de8193030a06f436081b1027e0364638816681b300341de81930d52084c0a281970ad607bc0d781b5052600ec5238305060e11bc06c83af05e905060f782ff038904fe055800d077a064c01881af032e1b040d88185037a15ac091816704ce00ec09181670526148c10c8257036a04fc06c80c90396002c37281f1034104fe22e8c9d04dd04f653d826a8063003405583bd03261aa40f781af078a0bec57980310332150c4368a1117a2326207cc00d03de06bc1e282c9033100c635482fb03de165c0188387033100c61bb86a90c5a06c4129808b05f607bc0cb8185155a05141c681bd043200c40608263018e059c4ed829317b605b2018c2fb0c5a094c04586a9032e07bc1bb8185155a05141c681bd0ad606c401f803106ae03e429b812b12e211e40b6823f1836115a095c1bd030a047e0b38267157103e601b853d04ee24dc0d38c7317de059c1a18095025500c60c28197037a08641bb8aad028a147c28c81730a6e09b41388333058605b414e898302cd00360bd86b3035e02ac36481b10062051435f80f9027a07bc109800d023e29dc0fc411f83de064c2d2811f084e18f4639816709f206d4318813f052211540b4800b070607b209fc49b0c7a06d422f847505da061208fc19303de06c40da81f10292047a09ec145035e12d4266811f94b207ba07cc031035e1b2435f81b10d6605ec0a2818303de291c0f78307060a064c0da80f907aa2ee419840f98d2a064a07ac00d14ed01d62fe81ee80972e340bd4033984205ea018c6c90d7e11ac03a80f90ade079c02b85970156036c03780f50062012c08f80710ade29cc196834f05220e4421086b30066186a08fc5970156) (ReplayFast.packedGroup 6 0x4c44538b8d1101034e36481e3036e00a4364823d0ee6155c5c68810816b126c5314029868200a2032c167031e05b404582cb044a06dc4f2817a805300a4045802902da063c19e80050fb900a61a080650e02019400480290ade06dc10f8239113e20241b7882680cb00a405a80d300ca20ca069c0090ade06dc10f8239023e198205ac1b70d92091412a817f01ae02d40e082c3134a29dc0ad822505160cd41bd86f701a629a40bb40d381a60544169815284ab091401486c9001206dc033856f0842094e4db866105ca0bfc1458a77042217341cb87dc848b0914014423988f208e206fc0df02a60d140614245801215bc1228251843e117c13382398ec602ec1074029868200a2101c743116d06861338244805306dc01488e503de1b2411c4029805205b40a2817b01161b24094c18f059606c417889a705fe29dc0948335087e179410140298052068403b8245836e19820d0c029001210842be86c90342090e0a9874301ad06865c78009036e26dc330845f03fe0b9417f89a514ee0ccc25a85cd04220e94649412d8aae030a014c6c903c61b240148839105a06dc08cc18d101500a63648b8f06c211040db812d1a4e064408c88dd110235641f88028825b1b245c783610c0606dc2c68d270322046444081290341046608c8557101a2054639812d0fd500a60948028847f155c2aa8812847b21e40c688148477239411cc88b031a209a0c8c85f032221aa04bca4714b2025c50242378c2a13ba11ac4bb0d39046649185250649018e03181188467018c1cd423180c60eea026c063009908be031825083a7018c0e9422980c61682113c06309a9086e0318d14840b018c102421980c612f2106c06307cd07e6031842283c7018c10d405d80c601720efc06305f107460318ac48397018c10641c180c635520dbc06319cd067603181c08327018c42d418f80c6064a0bfc063111105f6031884082ef018c403415380c622ba0a0c06311e104c603188e28257018c47c40df80c6227206bc063117d033e03188d88187018c41240b580c621ca050c5b301ad01fe031807f1049026618180de808f092c52d401b884215dc1d04009803604e4004819702f605b403181930b4e272c031819315b207e200dc14100c6002400d8ac504fe338200dc6b700c6006c0048ac5001a011c46d827f1321011e00d8009008e1d04479818f1041011e03180c2803f09fc693401b9086018c004883d106e210400d81db003e11c423187ed106626842d0882a803f018c4de8840803720dc004874110790026004812b0033072c0b6400980c6006c0958019027205ec0b68ac5001210cc00f400980c600240958139028a05b456289eb0379007e51881bc8037018c0958009028a04e4562801902a605b400d8063028a007c0bd842f032625041198690803f018c113822902f610cc0c985b30a0a007c16e823a803705b40a284f119d205f40de401980c604ac09c8009028a13c40bd816d158a00640c2825f0a96033c359801b03b608e4212842703060d846398167051a06f200dc063028a152c2788193036a180c10981ef008e10ac214801b128605dc1a8809902fe06dc25182a881330b74619401b80c6180c0da819303de011c213842503060d84214842b013e059c13e8b7303361df404f80a10b6616c4151801b0de2067412e8259026202d2023c54b09e228a40f185070876128c2d980990602250c0bb8046819f152c27880cf045e1432067c17b0c5e10ec2a58237046a1c6a00cc6b300c60024095814502f605b409c8ac50426033c13881db003228fc2128427030611d41b0829101f2083c5b9837f0706059c063800b05122f3418b81b0803305140a98063045e08a411384f102f6064c28681d10032007a0e8c0630c5e08c41218192819f04ac0048145027205ec06781538a9a06f2067c0630426051409c8ac5019e054a0dbc42b003e10da0a9c06302da064c0a98063032613c40db816d05e206d43648083147e10ac21482a903be0d42067c06302da04e40c980cf02a716cc16d817f0a11033e0318139158a064c0b6862f0452089c067835d06c6007c00d8242819f018c0b6822501161a0c06740198b660062023c047050e1c441a3841506b60de41cf412b8d6600242a48063158a04ac0068d2682570024031812b108621043648b4f0ee50026004817b02da054c3648063032606c4532849b0679072e0de86c903a1054e004800502da1b240d88063123e064a004c0090283054c4184009801205040e5846d043232544498a711025086623188b514e2205a0e5c141001a072a107c36108ad072e031820e828300240a0846308da20cc64a882e828320dc19c880a801305040bd816d02ce00240cd813914fa06f2004c14102ce05ec10c8861030a05b40048138828308f40a08153914a29c440a414180c608640a08c0704ce072c11f414180c6072c0ed8ac50282054c3fe414180c608f40e581db04322b140a0810d048a117c133838716f203e2122c063047f076c107414180c62b1442d8c49044629d42138361123a050444e423d80c6072c0ed8ac51062054c3f6421f86c224720e5c21910c2099c0318861158a07940e5421980c61b2410c81b1032604e40b6817b02ce0b54144809f145e06f210cc06303fe2d3c107cac50cc1053e09a814e82e705cc45241fb96fe)) (q (ReplayFast.packedGroup 6 0x80444580ff078d009600c8025010a22044538853012e32dc45b409780320214440886b058a229c01281010c660d840e3833513a2198424b814b112a117c48a40258032021444088a7040603fc012408f80ee348a042c01900721dcc2ab833d1022203c6538a768033006409886c9004f009c0a040198c66006447286c9026d020e0048163054e11e407740198d92006401a4071867a0024029829b1a920bec27b8bd301090066004863301a21dcc2a286c9080a029c00c800905360bcc01e40198cc200642a780ca80cf07244104055847e22542b6881c807b0024090829b08ea0a4401e83e30c2e0d9c22a84e1077100ce0048361053603fc00989db00660154174835f157e023c487814d05560cf40e9837d07ad00ce00480ff0536276c1b081f306a60cf46a482fb04d6031c5cd83750555006600488a7019a11c401587fe8027002423a82910c2e03e2006c22d001300240c7800d0106004c0f780330045004e0048013025e00240de801900ce1a0c0454067802600240cb800d02ae06c200cc009031e0034009806b013900260068b4f0012004c41e80190ad2202a004c01300120504033804b8ad2030a004c00d169e004c01a8071013e025c00480670ace227c4468b8d0045002604f8071009600345a78009036e26bc40a80170d9e1faa04bc09f012e01c40068b4f0012140c0258523036e02d404c8066816b027c025809700e2002416485cd00ce15a427e880c813f00345a780090096004c0db816b17e902662b380991091025e04b800d169e048a04bc097001a2d3c025801300ce15a41d38815174a1bfc3f54097813e01c40098096813f00345a78013006a019c0258013043e0e9a038c00d0026221403385691021019e00689328097003403880230756019c025818e812f2e34455407180ce05b4006818100ce07bc0a2800d02da084c0bd8129011605ec0c7800d036205b45c6834080cf00345a780b4804b1b3c3ff4019836e349a006c6b7001a00640c18207002606dc0fb809706810066033802503b60034004814f0031019e35b800d004a00641098013001a00940ed818f036e058c0fb80b905821a0c1de868c80770e2c1854019803206f2012c6b7001a063c009802502f61a0c1de89cb0681009600680670426081c10b8071029e059c0de8013032e05b40da818f065e022c0bd82f1013e27cc130849b094616bc10f82a3030a099c37c803b020e0092038c067002600340cb816d031e04e42d381bd04fe042a033c00d033e019c0388183012f00340f78013032e1c6434181ae80e300340cf8009012e004c0cb816d036e01c40bd818f03de06d4069819b05421a6425c84bb02b5034e09a81aa80e300340db81ef0026025c004819f026a065c0b681b5031e05ec0d5819b044604cc06980708357063c0bd849b084e053c0b3826713dd06a64e5817a833f0d04033417d814625ac0874097802600340cb8145006206f403381ef056e004c0068197031e0cbc34183bd035e04440cf809682b7034c19d4067801a004c0db81f6801b1adc033817d001a019c0098141036e0472033c15b00ce004c0d4883d106607842b483a8835300340ad41a1861a08d20adc0670247004c01a40678026019c09181db001a079442189a1029e08a441541238342056c09141a18026019c0048017036e07b2091c0130246004c0338009036e05ae330801703cd056e0db815b0dfe07c20adc9af0fd5048e40186ff115504764d780c280cf02d4033800d1071019e08e8067024620cc2a783a8824702d40ed81e5024328f4060803f010218b45b5411d801a02d2082c0770a5903fe1b08c7281a71cf408282f1054502d603381b70211019e00981b711be019c41e40a3897e0c3434e4067801a1d1a032c4051a4d00663fa81a902d9004e009801900261b245a7404d859e128434740138d66004a020c18d018500a663d893e802700240db80290c4e00e410382170426063c0b681ef03b2032436481b10106004c05a817a802715bc0da818f0a06180c1a0820f0472022c22f816705fe05ec04f82f10fba10ec00283df03ba1634009402980521b24020812b0b76210a020c6c90052028c364804d008200a412181b700ca126c3308463045d019645081ab10f1013602080d3005200243648065009a070c01e80670ade0e4c210813b06260c7c5e4404d80ca1b240698041001200a4026806780ce028e0c7804b02d9019e0db8077182901362b784210636120c158813b017a0c7c194826f034603fc1e180a3009a1122032c0410d92019401481b7023a048c0908067009504860e0896701ad047602086c900ca1084020800901a615bc0148123046206dc129804a80cb1c040f740418012034c364811d008201940e18007055e04840cd815b031d001e18f800682b706c40b38a4f02f5048600480d3023a01042b780e90341019600480d3023a01042b780e904ce06dc330806481d3108423a838718fd0106267806f0ade325423c8159017e01d422d8041007e05ac0748c250f8a048411b411d801215bc4df86e9001610244ee82c9131a07f4004856f023a170c1b68b6e823b002408cc56f023a186a069c02901a6063c0b686c90097012c0d840d38d92034c09588431116088401440d38d9206dc0698839023220b20a8c5570fd5047e0a986cf02ed034e364802901a6) (ReplayFast.packedGroup 6 0x6401d8001120e034c31980230086017402a809d815a0272021c009003200ec024804301a6000401182710afa18843758cef037d017600c8271008600ec483800103320374004404380760004011801903a2034c0218049093625ba021c6b3000100ee35b8001803209c401d80010042241c02e80b7074e06640218008816f02dc02e80190002241c010803b001603cc01c8ba501ae179c043856910220bfc2258967067902de000801910be0a54407405d8032000401d800b009a066400c8001120e03540104049829221e2005ccc111090006004803b003209c401c80370016000405a80cb168a01244ed80b700ba024407081df0a8a0e9c071856901ce126c38c8a191446207c04a83570b0a2afa073c009067a15cc106827301ce01b4316831d18d20bda073c31500110386004800100ba002c048803b026a0e9c0ef405d803200ec000804900ba02ee2a78c8280bb000402e81ff03bd02de40a82990fed01c600481f302c201c202ec009003209c4005800113b600ec0248b45009a077c01e82668003002401d8019000200ac02e809f1426204c1418848813f0dcc40a4079801206cc2ac405d9876215a029c00902c60b9c179847902ba06ec1778aa0800300ec0008141018615a4090805c8003002c029803700760064138800103d2053c03683a7020901b620b8573070a0dac10a40018076048400088e5118201b44584001807601e4026808700f2048404f8a8f000232fc19e83b508c61d2401c80a7858e02860d0810e80f3048401d88df196622aa036c179130d014e00481f300a60f4a026c1791905002e004803b003209fc00580b5017a024447d404990060a64410400b801200ec026802b00da002401d804d0056049c01f801904e2029c0b184790092020c07881bb017e01e4004800b126e07f43b7824d069901e6265838f08a9013601d827f0242192c090803b04fe017401d827f11f6029c00c827103d2048403b8419013e00ec0a1845f07ea01cc0b18037007201e405087450099028623180e0809b00dc0268c030342043c19d88a5014202ea03cc0b709de125c19e8078814f002401d801903f2039c10c8121014e0754229822681cf05a40fc40bd81962abc14c827881770b34345804d093e0a8a037c227113d00ee00c803b0d92241a030c4e50011011e0c9828502ed011605f80bb0dd214ea01dc009008e006413886c9004201bc2b7807b05e602f401f803b03460184022815902aa039c2578059014a0da4539403b801215bc17985ed065624fc01d826a817b00242b782f30842120c09d82b102b202f405280ea80df0064364804701d2008406b80d30c6603cc01c806f001209c42bb8483063604ec1c981a302b202f417d80eb014a0e04544853a81d300243648047003209c4010804396d208241958acd0182256c021406f849614b2023c0190d92241c36480190042035406b80d30012006406f802104e2011c69b854500aa155c17986eb0c422044407881500b202a40af80e7061601bc2cb8b9e81bf207414a888081af179c231814905c903560048209018211e4017845681a705fc14a80c2819705dc14c80c2818b064c14180c2817301dc69b40b786ca04fa05ac82705322022037c57d15e9011e3198caa804f002453d831c804b32540134019806e009400c811d0281006601280df004a00642bb81530e86035c64a80e8804b009431981ed0d66009431981ed008e006403782330169027604e868a813300242b7858714e634fc04c40b5808e009400c856f016a348a04cc56f00f6096c5c38a7301b60dc404c82ab00b20da403140b584a201da042c1e70b360aea037c56f00f60fec51a81a480cb002414d826d12ae117418c8734808f00940234043801215844b881a712fe02945f74025808600d4004801900ca005c0124065808609fc52d40438d66002400c80250d9200640218c950b2e348c31982e51522027a021c0090032009400c86c900ca10842bb8c95008601bc03dc6eb001101be08080391a460b9403d809f14b62d1c15a8211144e1a6a021c0090906006464a86c9003601942108577008618845c382b100b2061c042806f092e348c31982e512c2027a037c00902be0294277806f043a186c37480b701ee03ac123812480df01cc03783a2810b0e941b883650dd2337400540438c66010c0428d4a8087096c691801905ca01ec02184ef02b21ba430d8211168e027e349886280870dc4374861b04222d1c0eb401b884215dc2f480431706006c0fe862a813b086c24d8c7c80cb002400c80650049026612d837101f9021610d849b031622c2032c00900321b24210857709060a7409d839300de056460c80bd159a03ac27780a5092e0e041588b83039d009e2bb80e8804b02446914019804a0064013813080330094319801900c90106004814d0765006600c80990c66010408480250416237a00cc025006a00943198019010a042406a40998d6e0062042c0c5001101063f588150d9e2042012c6b3003300dc012801902fe01040984025804a0064042887511160b1461088b0810b00943198019010a21ac44082c50372229a042c0250c66006404c8085031a322c40a4081810225fa04cc1650ee50216319801903210096319802502e2009431980850212237a04bc8a708e21ffa012c6330032009447285331162))) (q (q (ReplayFast.packedGroup 6 0x4c00c819a80270d040008005000e072c0f78017028a00c408882130026060c1cc85d30116300c03880a305d60f643888412802f00140048001067a0ef2007c683001d004e00080130336005c0d78007000207bc00cc11b0379005e00380010026066c0f7868303f5003e000800703f6066a003c0050002065a002c6b30002003c00b817b03de001c0c18207003a12dc002818508c203ec2e68028800b000400e8019000a00d200cc6c9001e005c2db801a800f000400486c903de005c007817b000e085c115801d0d361734612816f07f6006200ec0010d9206c401b8341067a022c0028020800f005c007856f003e023c364801d000e076406484cf0466276404c802d00c212ba00fc025002d003e004800102f6003c24d80370d160004059868300020024364817b003e003a01ac009000206a2010ca910011003e000800f00121b2400b80ad000200240d8803706822a44045400f830a06f409c817b067a003a00bc6b300020024010817b002e006600289ca802f1a0c00b4011808a016402e8011003100861a0801780021b2401081b101160cf400b4021801200040bd801f8362321c0454017800207bc10980f4801f02ac0d7400d96ce066a005c001036900260c78001801a0004004804b0281002600086c902fe002408f4001801200045a2800b011a348a000c001001600240468633003e008433040018016002404680010042348a000c009001602340008b451a450006000800b001a15140048059130a0e4c043400b801a002c09681308017003c00480211a46003403b8009001611c40a8400f801a1b2403340078ade01ec0ec8861063e032400384cf011e09bc4ec80630786013c02d400d801200d40bb815308e200dc0078035001205dc0a9800d003e005a01ac00d0012296c5a28021003f0004022800900b2017404e807f00fa261200ec56f0bd200745eb82b30a75006604e807f03e9005e367817e801f011c331400d801a00240bb815308e2033c06180cb048100360068009011a23ea006c00d0cfe0002006c00d14b6002405e80b4801b1b24004802114b5002e04b8009801e00240a0804b0012003401b80d31a4d0026006800f0012101c0058545006a003c000803904fe005c04f8093010a0fac28b83a7042a2b440368ac90345005e0058545001e000413f80a90a320dac1d3400b8c6600340058987003d002e00b800b0012006445040178012000400b859b00821a0c454881f197e0a544854041801200344be4035806a003c0334035802e0024319800d006a035c49280de806b00240078034803f012469340178012003c0ba4009801e007c0208009002e0e9a004c47900120132020c00f00ce0004007801f00820132033c0bb00cd01060408040803f18cc006800f00de007a026c00d009901be05c8479001e000401c808100ea2da406080a5000e00fc190897f01da00bc04a845b071e07e4037846d040902e60078023001a067200fc907003d021618f8084801f1acc0074009828e002205bc15d001102be629800881530e5400440a58412002204fc3ef001100460088008813b2afc00440938c820022048c1bb0011023e2c38008811b02440044087811a0022042cc19001101fe4ed800880eb25c400440699716002202ec2e30011016614d800880ab093c004404f84920022022c2df0011010e0c480088077061c0044039853a0022015c2a70011003e004800d000200ac00780d3007215bc01d8243192a00fc2c38042807300dc00780c3001a05fc0c68130801f00240078001005600fc00680390a8a015401d89070b0e010c0474039800200ac319800d007200ec06c4043801215bc4df8479061e01d40228731014a17bc0fe8113095e046201dc0090ade0a741ca83ef0b8600ec06d40398c66003406c8009001e000414e80b9035a2da415e824e801f18cc015800d0002120c21080390476000401584830842003c01cc009008615f403d82b10c420b8402c80a90fa201a40278c590072308c42280928073002417084b11845003e021805d001a01fc00580770a1e00e421f89390d06329c1f0855711ba00e407289cb0b4a003a03fc50f0606309c2ab880c80ef20542ab88a680bb00ac000800d008601364838a5a8087002431083948057003401580cf01a601fa015c1d1001a010c12580d9008600ac125803f00ba23ec004829d08be01dc057897101820824026405d80120a741258001007202145b482fb010e1a6c34180cd0bb20aea026c1a70e6a3262021c04d0086003402e80b7120e126c0b940438002010c04080858a92003404288fa8103002414e897116d203040038080810b074406b8c5e809b00340268085120e348a042c04d0002010c2a488fa809b003404e8085001a241c0268c95013e1dca05bc7d5015b165c00d810c813f027c2318c60813f20542b188a4813b000400680ff01ae0344021c0430011021619388da80bb003402640438aee010a026c1d10205010e09d803b863e3062015c8db113e26cc458400d800219fc0048001006e0034061812b0d9205042b48011018a2642006c00900021b24008802b074e021c00480010d920044015800b0d060214006801989361f52006c8151162223404f8c1280170d04000c01900760084006803b0002008c00c890701a618cc021800b00ba02740264043801a) (ReplayFast.packedGroup 4 0x6423c81630056020c05b80bf0e1601e400e8015007602bc02a89d51a7e0fa41a48595039a00ba00ec00d00ae02fc38580910d560f341fc4011800e000400681bd030a15ac01f8019011e14641d8835706ee00440b3808d1571006e00082d7001a0cdc00c400f800a0674000800703de003c0c1820712d6000419e817b0116001c004800b0141003e00680590032048409e807f00e617cc265838f00ca21a4007851500d100660038001001205ec09c85a713960cf200bc21f0019004e291800d8002004c006867f011500360048001001a06c40098023190e05ea009c001000e00340d8814503de174c028800500020024003814503de174c109800d077a1a0c00081b1057207ba006c6b70019003e0638389004d00360008007028a07bc00781850aa200340cd8013035e2d9c0de40118056014a006c001000e00340a281ef0ba60b6400080050396003400980110465004e000800d03de084c00080070012002c0a2817b0d06029c045400d8002001c0a2800f030a15440f7833d035e06f4006800700020cf40d7800f030a051416880050002072c0f78213002200ca007c013001e00140008009077a06a2007c001028a005c00781ee802f00140008007002605140f785d303960b6402c812100fe00f2009c001000e05140f7833d035e)) (q (ReplayFast.packedGroup 3 0x5ec009800b8002001c004800b03de060c103817c80270004003801102f604e400b81c48023000c00081ae801f000c004800500020ef2001c6830cf6001c0048001011606f4007819b00061f840d84003800200240f7808b001e066c18481eb042e0cf401b817b084e006c0c286310006058c0158011030611842168a430162026a008c001011607bc007819b042e0cf401b817b0612006c0c2842703d618c4001803f003211e405b82ef0021000e000800d0012004c00583090936109c00c8503037a16340b3808d0502290c21a832500be0d640ca800280230004006800f067a022c0f7819b042e0c2400d8011007e) (q (ReplayFast.packedGroup 2 0x31b40bd400380460004007800903520d0400080070022000c0cd808903dd000e0078009000206a41a08001001e00240d48003000e003c000800503de01ac0de800b036204bc515400b8002022c009817b0016003402c813d06960194060807f00d2031c021837d04b60aac5cd8115022e0272009c0010116) (ReplayFast.packedGroup 0 0x110012001c0008003006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  intro h84 h106 h112 h122 h123 h125 h128 h173
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4027,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1146 71),(R u71 Z1991 71),Z2857⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4096,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1383,(R u112 Z2266 112),(R u125 (R u121 Z3148 121) 125)⟩,⟨Z619,Z1540,Z2511,Z3498⟩,⟨Z868,Z1775,Z2690,Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4044 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1215 u84 84),(R u112 Z2054 112),(R u57 Z2917 57)⟩,⟨⟨Z440,(R Z4113 u106 106),Z440,Z440⟩,Z1407,Z2339,(R u128 (R u125 Z3239 125) 128)⟩,⟨(R u70 Z677 70),Z1573,(R Z2593 u122 122),Z3824⟩,⟨Z924,(R Z1823 u164 164),Z2758,Z3976⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4061,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1293 u154 154),Z2170,(R u57 Z2954 57)⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,Z1481,(R Z2404 u48 48),(R u128 (R u112 Z3306 112) 128)⟩,⟨(R u71 Z727 71),(R u128 Z1623 128),(R Z2645 u123 123),Z3914⟩,⟨(R Z975 u148 148),Z1851,Z2790,Z3992⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4078,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1348 u155 155),Z2225,(R (R Z3075 u64 64) u188 188)⟩,⟨⟨Z561,Z4155,Z561,Z561⟩,Z1512,(R u128 (R u112 Z2469 112) 128),Z3376⟩,⟨(R u112 Z781 112),Z1707,Z2661,Z3935⟩,⟨(R u70 Z1086 70),(R u6 Z1925 6),Z2821,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1153 71),(R u71 Z2000 71),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z373 1),Z4100,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1387,(R Z2273 u106 106),Z3158⟩,⟨(R Z632 u69 69),Z1547,(R Z2563 u178 178),Z3610⟩,⟨Z889,Z1783,(R Z2698 u84 84),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1226 57),(R u57 Z2072 57),(R u57 Z2922 57)⟩,⟨⟨Z459,(R Z4118 u106 106),Z459,Z459⟩,Z1414,(R u112 Z2357 112),(R u128 (R u112 Z3293 112) 128)⟩,⟨(R u7 Z694 7),Z1583,(R Z2615 u179 179),Z3897⟩,⟨Z942,Z1827,Z2765,Z3980⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4065,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1307,(R Z2193 u171 171),(R u57 Z3001 57)⟩,⟨⟨Z519,Z4136,Z519,Z519⟩,Z1487,(R u112 Z2412 112),(R u128 (R u112 Z3310 112) 128)⟩,⟨Z735,(R u128 Z1629 128),Z2649,Z3919⟩,⟨(R Z1027 u5 5),Z1881,Z2797,Z3996⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4083,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1370 u89 89) u123 123),Z2232,(R u128 Z3095 128)⟩,⟨⟨Z575,Z4159,Z575,Z575⟩,Z1519,(R u128 (R u112 Z2477 112) 128),Z3384⟩,⟨(R u1 Z806 1),Z1725,Z2665,Z3943⟩,⟨(R u70 Z1100 70),(R u70 Z1944 70),Z2833,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4035 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,Z2005,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z405 65),Z4104,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1391,(R u125 Z2310 125),(R (R Z3183 u61 61) u190 190)⟩,⟨(R u6 Z653 6),Z1553,Z2579,Z3696⟩,⟨(R Z897 u84 84),Z1794,(R (R Z2722 u61 61) u181 181),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4052 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1272,Z2130,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨⟨Z474,(R Z4122 u106 106),Z474,Z474⟩,(R Z1423 u84 84),(R u112 Z2371 112),(R u128 Z3297 128)⟩,⟨(R u7 Z703 7),Z1588,(R Z2620 u179 179),Z3904⟩,⟨(R Z949 u84 84),Z1837,Z2770,Z3984⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4070,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1318 u89 89) u122 122),Z2205,(R u57 Z3011 57)⟩,⟨⟨Z526,Z4147,Z526,Z526⟩,Z1492,(R u112 Z2416 112),Z3319⟩,⟨(R Z761 u48 48),(R u65 Z1673 65),Z2653,Z3926⟩,⟨(R Z1053 u69 69),Z1890,Z2808,Z4002⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4087,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1375,Z2239,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z579,Z4163,Z579,Z579⟩,Z1529,(R u57 Z2490 57),Z3424⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1743 u106 106),Z2675,Z3947⟩,⟨Z1110,(R u70 Z1951 70),Z2840,Z4018⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4039 u84 84),Z35,Z35⟩,Z1181,(R u112 Z2042 112),(R u128 Z2903 128)⟩,⟨⟨Z431,Z4109,Z431,Z431⟩,Z1395,Z2334,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨(R u70 Z668 70),Z1566,(R (R Z2588 u113 113) u122 122),Z3773⟩,⟨Z905,Z1799,Z2754,Z3972⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,Z1283,(R Z2140 u170 170),(R u57 Z2950 57)⟩,⟨⟨Z503,Z4127,Z503,Z503⟩,(R (R Z1451 u61 61) u157 157),Z2396,(R u128 Z3301 128)⟩,⟨(R u71 Z717 71),(R (R Z1613 u64 64) u160 160),Z2639,Z3909⟩,⟨Z958,Z1847,Z2782,Z3988⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4074,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1344 u155 155),(R (R Z2220 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨⟨(R Z553 u140 140),Z4151,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1497,Z2427,Z3328⟩,⟨(R u112 Z772 112),Z1695,Z2657,Z3931⟩,⟨(R u6 Z1065 6),Z1905,Z2817,Z4006⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4091 u106 106),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1379,(R u112 Z2256 112),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z610,Z4167,Z610,Z610⟩,Z1533,(R u57 Z2499 57),Z3470⟩,⟨Z856,Z1749,Z2681,Z3952⟩,⟨(R u7 Z1130 7),(R u7 Z1968 7),Z2850,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1148 71),(R u71 Z1994 71),Z2859⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4097,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1384,(R u112 Z2267 112),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R Z627 u69 69),Z1541,Z2541,Z3505⟩,⟨Z876,Z1777,(R Z2695 u84 84),(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4045 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 Z1220 57),Z2060,(R u57 Z2918 57)⟩,⟨⟨Z448,(R Z4114 u106 106),Z448,Z448⟩,Z1408,Z2346,(R u128 (R u125 Z3240 125) 128)⟩,⟨(R u70 Z679 70),Z1578,Z2594,Z3854⟩,⟨Z935,(R Z1824 u164 164),Z2761,Z3977⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4062,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1294 u154 154),Z2175,(R u57 Z2955 57)⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,Z1482,(R u112 Z2409 112),(R u128 (R u112 Z3307 112) 128)⟩,⟨(R u71 Z729 71),Z1624,(R (R Z2646 u113 113) u123 123),Z3916⟩,⟨(R Z976 u148 148),(R Z1874 u5 5),Z2791,(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4079 u106 106),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1354,Z2226,(R Z3076 u188 188)⟩,⟨⟨Z568,Z4156,Z568,Z568⟩,Z1513,(R u112 Z2470 112),Z3378⟩,⟨(R u112 Z784 112),Z1710,Z2662,Z3936⟩,⟨(R u70 Z1089 70),(R u70 Z1938 70),Z2823,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),(R u71 Z2002 71),(R Z2882 u184 184)⟩,⟨⟨(R u1 Z376 1),Z4101,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1388,Z2276,(R (R (R Z3179 u61 61) u64 64) u190 190)⟩,⟨(R u6 Z642 6),Z1549,(R Z2564 u178 178),Z3613⟩,⟨(R Z892 u84 84),Z1784,(R Z2699 u84 84),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1229 57),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R Z469 u106 106),(R Z4119 u106 106),(R Z469 u106 106),(R Z469 u106 106)⟩,Z1417,(R u112 Z2358 112),(R u128 Z3294 128)⟩,⟨(R u7 Z695 7),Z1584,(R Z2616 u179 179),Z3901⟩,⟨(R Z945 u84 84),Z1828,Z2766,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4066 u106 106),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1309,(R Z2194 u171 171),(R u57 Z3002 57)⟩,⟨⟨Z521,Z4137,Z521,Z521⟩,Z1488,(R u112 Z2413 112),(R u128 Z3312 128)⟩,⟨Z739,(R u128 Z1632 128),Z2650,Z3920⟩,⟨Z1031,Z1883,Z2803,Z3997⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4084,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1371 u89 89) u123 123),Z2233,(R u128 Z3096 128)⟩,⟨⟨Z576,Z4160,Z576,Z576⟩,Z1520,(R u128 (R u112 Z2478 112) 128),Z3386⟩,⟨(R u65 Z821 65),Z1731,Z2666,Z3944⟩,⟨(R u70 Z1102 70),(R u70 Z1947 70),Z2837,(R Z4015 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4036 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1168,(R Z2033 u48 48),(R u128 Z2890 128)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4106,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1392,(R u125 Z2318 125),(R u128 (R u125 Z3186 125) 128)⟩,⟨(R u70 Z661 70),Z1555,Z2580,Z3746⟩,⟨Z898,Z1795,(R u125 Z2728 125),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4053,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1274,Z2132,(R u57 Z2947 57)⟩,⟨⟨Z484,Z4123,Z484,Z484⟩,(R Z1426 u84 84),(R Z2380 u106 106),(R u128 (R u112 Z3298 112) 128)⟩,⟨(R u7 Z704 7),(R (R Z1609 u64 64) u160 160),Z2626,(R Z3905 u84 84)⟩,⟨Z952,Z1839,Z2771,Z3985⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4071,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1319 u89 89) u122 122),Z2214,(R u57 Z3012 57)⟩,⟨⟨Z527,Z4148,Z527,Z527⟩,Z1493,Z2419,Z3320⟩,⟨(R Z763 u48 48),(R u65 Z1679 65),Z2654,Z3927⟩,⟨(R Z1054 u69 69),Z1892,Z2811,Z4003⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4088,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1376,Z2243,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z580,Z4164,Z580,Z580⟩,Z1530,(R u57 Z2493 57),Z3443⟩,⟨Z845,(R Z1744 u106 106),Z2676,Z3948⟩,⟨(R u7 Z1116 7),Z1952,Z2844,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4041 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1204,(R u112 Z2045 112),Z2908⟩,⟨⟨Z433,Z4110,Z433,Z433⟩,Z1402,Z2335,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨(R u70 Z670 70),Z1567,(R (R Z2589 u113 113) u122 122),Z3816⟩,⟨Z907,Z1800,Z2755,Z3973⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,(R Z1290 u154 154),(R Z2141 u170 170),(R u57 Z2951 57)⟩,⟨⟨Z504,Z4128,Z504,Z504⟩,(R (R Z1453 u61 61) u157 157),Z2398,(R u128 (R u112 Z3302 112) 128)⟩,⟨(R u71 Z720 71),Z1614,(R (R Z2641 u113 113) u123 123),Z3910⟩,⟨(R Z972 u148 148),Z1848,Z2784,Z3989⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4075,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1345 u155 155),(R Z2221 u123 123),Z3052⟩,⟨⟨Z555,Z4152,Z555,Z555⟩,Z1499,Z2434,Z3372⟩,⟨(R u112 Z775 112),Z1696,Z2658,Z3932⟩,⟨(R u6 Z1069 6),(R u6 Z1914 6),Z2818,Z4007⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4092,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1380,Z2257,(R u125 (R u121 Z3142 121) 125)⟩,⟨Z612,Z1534,(R u57 Z2502 57),Z3472⟩,⟨Z858,Z1752,Z2684,Z3953⟩,⟨(R u71 Z1139 71),(R u7 Z1976 7),Z2853,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1150 71),(R u71 Z1997 71),Z2860⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4098,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1385,(R u112 Z2268 112),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R Z628 u69 69),Z1543,Z2560,Z3519⟩,⟨Z878,Z1778,(R Z2696 u84 84),(R Z3958 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4046 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1223 57),(R u57 Z2067 57),(R u57 Z2920 57)⟩,⟨⟨Z450,(R Z4116 u106 106),Z450,Z450⟩,Z1411,Z2348,(R u128 (R u125 Z3241 125) 128)⟩,⟨Z682,Z1579,Z2601,Z3866⟩,⟨Z937,(R Z1825 u164 164),Z2762,Z3978⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4063,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1295 u154 154),Z2177,(R u57 Z2956 57)⟩,⟨⟨Z513,Z4134,Z513,Z513⟩,Z1485,(R u112 Z2410 112),(R u128 Z3308 128)⟩,⟨(R u71 Z730 71),(R u128 Z1626 128),Z2647,(R Z3917 u106 106)⟩,⟨(R Z977 u148 148),Z1879,Z2792,(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4080,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1356,Z2227,(R (R Z3077 u64 64) u188 188)⟩,⟨⟨Z569,Z4157,Z569,Z569⟩,Z1514,(R u128 (R u112 Z2471 112) 128),Z3380⟩,⟨Z786,Z1720,Z2663,Z3937⟩,⟨(R u70 Z1091 70),(R u70 Z1940 70),Z2824,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4033 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1156 71),(R u71 Z2003 71),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z396 65),(R Z4102 u106 106),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1389,Z2278,(R (R (R Z3180 u61 61) u64 64) u190 190)⟩,⟨(R u6 Z647 6),Z1550,(R Z2565 u178 178),Z3670⟩,⟨(R Z894 u84 84),Z1786,Z2700,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1269,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R Z472 u106 106),(R Z4120 u106 106),(R Z472 u106 106),(R Z472 u106 106)⟩,Z1420,(R u112 Z2359 112),(R u128 Z3295 128)⟩,⟨(R u7 Z700 7),Z1586,(R Z2618 u179 179),Z3902⟩,⟨(R Z947 u84 84),Z1829,Z2767,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4067,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1312,(R Z2196 u171 171),(R u57 Z3003 57)⟩,⟨⟨Z522,Z4138,Z522,Z522⟩,Z1490,(R u112 Z2414 112),Z3317⟩,⟨Z745,Z1634,Z2651,Z3922⟩,⟨Z1043,Z1884,Z2806,Z3998⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4085,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1372 u89 89) u123 123),Z2237,(R u128 Z3097 128)⟩,⟨⟨Z577,Z4161,Z577,Z577⟩,Z1525,(R u128 (R u112 Z2480 112) 128),Z3388⟩,⟨(R u65 Z824 65),(R Z1741 u106 106),Z2667,(R Z3945 u84 84)⟩,⟨(R u70 Z1103 70),(R u70 Z1949 70),Z2838,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4037 u84 84) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1176,(R Z2035 u48 48),(R u128 Z2893 128)⟩,⟨⟨Z421,Z4107,Z421,Z421⟩,Z1393,(R Z2324 u105 105),(R u128 (R u125 Z3187 125) 128)⟩,⟨(R u70 Z664 70),Z1561,Z2583,Z3756⟩,⟨Z900,Z1796,(R Z2749 u113 113),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1275,(R Z2138 u170 170),(R u57 Z2948 57)⟩,⟨⟨Z496,Z4125,Z496,Z496⟩,(R Z1427 u84 84),Z2382,(R u128 Z3299 128)⟩,⟨(R u7 Z706 7),(R (R Z1610 u64 64) u160 160),Z2627,(R Z3906 u84 84)⟩,⟨Z953,Z1841,Z2776,Z3986⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4072,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2217 u105 105) u123 123),(R u57 Z3013 57)⟩,⟨⟨Z534,Z4149,Z534,Z534⟩,Z1494,Z2421,Z3321⟩,⟨Z766,(R (R Z1687 u105 105) u113 113),Z2655,Z3928⟩,⟨(R Z1055 u69 69),(R Z1900 u69 69),Z2814,Z4004⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4089,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1377,(R u112 Z2254 112),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R Z602 u5 5),Z4165,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1531,(R u57 Z2496 57),Z3446⟩,⟨Z847,(R Z1745 u106 106),Z2678,Z3949⟩,⟨(R u7 Z1120 7),Z1958,Z2845,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4042 u84 84),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1210 u84 84),(R u112 Z2048 112),(R u57 Z2914 57)⟩,⟨⟨Z434,Z4111,Z434,Z434⟩,Z1404,Z2336,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨(R u70 Z673 70),Z1571,(R (R Z2591 u113 113) u122 122),Z3817⟩,⟨Z913,Z1802,Z2756,Z3974⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4059,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1291 u154 154),(R Z2142 u170 170),(R u57 Z2952 57)⟩,⟨⟨Z506,Z4129,Z506,Z506⟩,(R u125 Z1458 125),Z2399,(R u128 Z3303 128)⟩,⟨(R u71 Z723 71),(R u128 Z1617 128),(R (R Z2642 u113 113) u123 123),Z3912⟩,⟨(R Z973 u148 148),Z1849,Z2785,Z3990⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4076,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1346 u155 155),(R (R Z2222 u105 105) u123 123),(R (R Z3073 u64 64) u188 188)⟩,⟨⟨Z557,Z4153,Z557,Z557⟩,Z1500,(R u128 (R u112 Z2464 112) 128),Z3373⟩,⟨Z777,Z1701,Z2659,Z3933⟩,⟨(R u6 Z1073 6),(R u6 Z1918 6),Z2819,Z4008⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4093,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1381,Z2258,(R u125 (R u121 Z3143 121) 125)⟩,⟨Z613,Z1535,(R u57 Z2503 57),Z3488⟩,⟨Z860,Z1754,Z2685,Z3954⟩,⟨(R u71 Z1142 71),(R u7 Z1978 7),Z2854,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1152 71),(R u71 Z1999 71),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z370 1),Z4099,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1386,Z2269,(R u125 Z3155 125)⟩,⟨(R Z630 u69 69),Z1544,(R Z2562 u178 178),Z3524⟩,⟨Z880,Z1780,(R Z2697 u84 84),Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4047 u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1225 57),(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z453,(R Z4117 u106 106),Z453,Z453⟩,Z1413,(R Z2351 u48 48),(R u128 Z3292 128)⟩,⟨(R u7 Z691 7),Z1582,Z2607,Z3868⟩,⟨Z939,Z1826,Z2764,Z3979⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4064,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1306,(R Z2191 u171 171),(R u57 Z3000 57)⟩,⟨⟨Z516,Z4135,Z516,Z516⟩,Z1486,(R u112 Z2411 112),(R u128 (R u112 Z3309 112) 128)⟩,⟨(R u71 Z732 71),(R u128 Z1628 128),Z2648,(R Z3918 u106 106)⟩,⟨(R Z1025 u5 5),Z1880,Z2796,Z3995⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4081,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1365,Z2231,(R (R Z3078 u64 64) u188 188)⟩,⟨⟨Z574,Z4158,Z574,Z574⟩,Z1518,(R u128 (R u112 Z2473 112) 128),Z3382⟩,⟨(R u1 Z795 1),Z1722,Z2664,Z3938⟩,⟨(R u70 Z1095 70),(R u70 Z1941 70),Z2829,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,(R u71 Z2004 71),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z399 65),Z4103,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1390,Z2280,(R (R (R Z3181 u61 61) u64 64) u190 190)⟩,⟨(R u6 Z651 6),Z1552,(R Z2567 u178 178),Z3689⟩,⟨(R Z895 u84 84),Z1789,(R (R Z2721 u61 61) u181 181),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1271,Z2128,(R u57 Z2928 57)⟩,⟨⟨(R Z473 u106 106),(R Z4121 u106 106),(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1422 u84 84),(R u112 Z2369 112),(R u128 (R u112 Z3296 112) 128)⟩,⟨(R u7 Z701 7),Z1587,(R Z2619 u179 179),Z3903⟩,⟨(R Z948 u84 84),Z1831,Z2768,Z3983⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4068,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1317 u89 89) u122 122),Z2203,(R u57 Z3010 57)⟩,⟨⟨Z525,Z4139,Z525,Z525⟩,Z1491,(R u112 Z2415 112),Z3318⟩,⟨Z751,(R u65 Z1670 65),Z2652,Z3925⟩,⟨(R Z1051 u69 69),Z1889,Z2807,Z4001⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4086,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1374 u89 89) u123 123),Z2238,Z3098⟩,⟨⟨Z578,Z4162,Z578,Z578⟩,Z1526,(R u112 Z2483 112),Z3390⟩,⟨(R u65 Z830 65),Z1742,Z2674,(R Z3946 u84 84)⟩,⟨Z1105,(R u70 Z1950 70),Z2839,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4038 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1178,(R u112 Z2039 112),(R u128 Z2902 128)⟩,⟨⟨Z425,Z4108,Z425,Z425⟩,Z1394,Z2329,Z3211⟩,⟨(R u70 Z667 70),Z1565,Z2586,Z3757⟩,⟨Z902,Z1798,Z2753,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1277,(R Z2139 u170 170),(R u57 Z2949 57)⟩,⟨⟨Z501,Z4126,Z501,Z501⟩,Z1428,Z2394,(R u128 (R u112 Z3300 112) 128)⟩,⟨(R u71 Z714 71),(R (R Z1612 u64 64) u160 160),Z2630,Z3908⟩,⟨Z956,Z1846,Z2780,Z3987⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4073,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1322,(R (R Z2219 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨⟨(R Z551 u140 140),Z4150,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1496,Z2425,Z3325⟩,⟨(R u112 Z769 112),Z1693,Z2656,Z3929⟩,⟨(R Z1056 u69 69),(R Z1901 u69 69),Z2815,Z4005⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4090,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1378,(R u112 Z2255 112),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z607,Z4166,Z607,Z607⟩,Z1532,(R u57 Z2497 57),Z3469⟩,⟨Z854,Z1746,Z2679,Z3950⟩,⟨(R u7 Z1127 7),(R u7 Z1967 7),Z2849,(R Z4021 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4043 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1212 u84 84),Z2049,(R u57 Z2916 57)⟩,⟨⟨Z437,Z4112,Z437,Z437⟩,Z1405,Z2337,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u70 Z676 70),Z1572,(R (R Z2592 u113 113) u122 122),Z3823⟩,⟨Z921,(R Z1820 u164 164),Z2757,Z3975⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4060,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1292 u154 154),(R Z2143 u170 170),(R u57 Z2953 57)⟩,⟨⟨Z507,Z4130,Z507,Z507⟩,(R Z1475 u89 89),Z2401,(R u128 (R u112 Z3304 112) 128)⟩,⟨(R u71 Z726 71),(R u128 Z1620 128),(R (R Z2644 u113 113) u123 123),Z3913⟩,⟨(R Z974 u148 148),Z1850,Z2786,Z3991⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4077,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1347 u155 155),Z2223,(R (R Z3074 u64 64) u188 188)⟩,⟨⟨Z559,Z4154,Z559,Z559⟩,Z1508,(R u128 (R u112 Z2467 112) 128),Z3375⟩,⟨(R u112 Z778 112),Z1704,Z2660,Z3934⟩,⟨(R u6 Z1077 6),(R u6 Z1924 6),Z2820,Z4009⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4095,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1382,Z2259,(R u125 (R u121 Z3144 121) 125)⟩,⟨Z618,Z1538,(R u57 Z2505 57),Z3491⟩,⟨Z863,Z1774,Z2687,Z3955⟩,⟨(R u71 Z1144 71),(R u71 Z1988 71),Z2856,Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
