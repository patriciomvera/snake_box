import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1825502 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131956025983066) (lf 286739) (lf 286739)) (lf 4362543145) (lf 123710025195727) (lf 141304359002305)) (node (lf 1269787) (lf 55531042086981) (lf 61029808365639) (lf 3309861)) (node (lf 1008911880453079196) (lf 1513262256791076940) (lf 130307900350669) (lf 3440987)) (node (lf 7315267629) (lf 51133398278171) (lf 132507057856721) (lf 116558433779736))) (node (node (node (lf 148439304618014) (lf 138553901154406) (lf 148439304618014) (lf 148439304618014)) (lf 8389107757) (lf 9371954918371161194654) (lf 9482770506746634698944)) (node (lf 6241624093) (lf 58829979623499) (lf 62129454243881) (lf 3309873)) (node (lf 10773348923201055662114) (lf 51132995510293) (lf 69826572574827) (lf 3391845)) (node (lf 3288719403) (lf 53332555816989) (lf 8389566565) (lf 125355600674856))) (node (node (lf 1946361877) (lf 8523358271) (lf 141302345490649) (lf 3244301)) (node (lf 6375612447) (lf 14027432139) (lf 61030076801099) (lf 3440961)) (node (lf 1384489) (lf 52232641470487) (lf 140203907735787) (lf 3408241)) (node (lf 8781505959783715651750) (lf 123709890977949) (lf 2072701) (lf 139650862661696))) (node (node (lf 14429708439) (lf 106115691421873) (lf 13060772241828668530722) (lf 3211543)) (node (lf 8191210140627843104918) (lf 7449731143) (lf 59930565189677) (lf 3211601)) (node (lf 792726454291169416) (lf 53332287332377) (lf 9372026984762366017710) (lf 3391869)) (node (lf 132504104607917) (lf 53332690034775) (lf 2089087) (lf 128657088397396)))) (node (node (node (node (lf 1376393) (lf 126458870415456) (lf 1376393) (lf 1376393)) (lf 1405158271937216536) (lf 123710025162911) (lf 141304358904001)) (node (lf 6107127827) (lf 15369674949) (lf 108203214755541699262988326) (lf 3309863)) (node (lf 2886000675) (lf 5839167571) (lf 139104396091621) (lf 3318163)) (node (lf 11879686315) (lf 12765570287955625000986) (lf 9445818464107210014928) (lf 125354526933016))) (node (node (node (lf 13825851550) (lf 139653681234026) (lf 13825851550) (lf 13825851550)) (lf 68723839311901) (lf 53332690051153) (lf 3219847)) (node (lf 12684861595) (lf 14698520779) (lf 15638257893) (lf 3473717)) (node (lf 15302230181) (lf 102762974708232082422267924) (lf 62129856897103) (lf 3359079)) (node (lf 4228243499) (lf 68725718605853) (lf 958565) (lf 138549740404776))) (node (node (lf 10182981046451145187346) (lf 12953575583) (lf 123709622460577) (lf 3162383)) (node (lf 4228112407) (lf 15906513101) (lf 13355938164155175485482) (lf 3547567)) (node (lf 26940786647049) (lf 103367511432038389123694614) (lf 132507192058063) (lf 3539313)) (node (lf 62126769446959) (lf 139103053766861) (lf 1711436585126035516) (lf 1835104))) (node (node (lf 18143619768329) (lf 141300197728417) (lf 107598382910851810972958756) (lf 3424537)) (node (lf 35736342732825) (lf 14966989007) (lf 62129722662989) (lf 3424597)) (node (lf 1400875) (lf 123709622509781) (lf 1974385) (lf 3506557)) (node (lf 1080969475564880040) (lf 69825498701911) (lf 1720444884563509310) (lf 119861129461846)))) (node (node (node (node (lf 147339658756124) (lf 139653010145376) (lf 147339658756124) (lf 147339658756124)) (lf 172627486801946) (lf 140202699612375) (lf 17249050817)) (node (lf 1286173) (lf 56630687948871) (lf 131407143297191) (lf 3162411)) (node (lf 1351717) (lf 5839151123) (lf 139104127590573) (lf 3440993)) (node (lf 11879686309) (lf 122060556427418) (lf 9445818463007429755056) (lf 138548666662936))) (node (node (lf 1812127763) (lf 139101174472861) (lf 12986944728738600517712) (lf 3449251)) (node (lf 14832378013) (lf 1053962173398221003) (lf 15638257833) (lf 3359035)) (node (lf 56628003266595) (lf 121510330671253) (lf 69826438324327) (lf 3309929)) (node (lf 12819243183) (lf 68725987057741) (lf 7986798679) (lf 117660629778496))) (node (node (lf 1237015) (lf 17114325167) (lf 9445746397716005126304) (lf 3293455)) (node (lf 12819112095) (lf 1695823) (lf 129758144315562) (lf 3162439)) (node (lf 57728186064937) (lf 122060287959238) (lf 140203773485287) (lf 3473779)) (node (lf 62126769446953) (lf 139103322218701) (lf 141304224653501) (lf 1966192))) (node (node (lf 84628054252200188107210760) (lf 9445602264933595480224) (lf 128108474179749) (lf 3244315)) (node (lf 10625612834976808796184) (lf 16040714443) (lf 68726792429645) (lf 3408215)) (node (lf 7181000739) (lf 123709622509721) (lf 13577312605488510992464) (lf 3408255)) (node (lf 1387172460931514388) (lf 69825364451415) (lf 141304358887615) (lf 128657222615126)))) (node (node (node (node (lf 13691617436) (lf 138553766936676) (lf 13691617436) (lf 13691617436)) (lf 8389140541) (lf 140202699579599) (lf 17248952545)) (node (lf 2214830101) (lf 15503909063) (lf 130857387475110) (lf 3309867)) (node (lf 3020234789) (lf 51132995624981) (lf 9298240007368015970476) (lf 3539297)) (node (lf 15906218149) (lf 1810525) (lf 974947) (lf 116559507521576))) (node (node (lf 1220629) (lf 138551150084252) (lf 12986944727638820388896) (lf 3383707)) (node (lf 1302559) (lf 5436448837) (lf 1080992019110461608) (lf 3522875)) (node (lf 127005338443943) (lf 120960574849172) (lf 69826438324271) (lf 3309933)) (node (lf 16040452267) (lf 105180088500219139439820828) (lf 2097368) (lf 126456722931776))) (node (node (lf 1252047977422446610) (lf 11806208975238779568176) (lf 6778806307) (lf 3195157)) (node (lf 14966579355) (lf 7449747535) (lf 68727060930667) (lf 3195211)) (node (lf 89464347826477860678582280) (lf 1777753) (lf 140203773485231) (lf 3449251)) (node (lf 106114751783085) (lf 8265136760400524181660) (lf 140754468831420) (lf 119860995244116))) (node (node (lf 972865490711134356) (lf 1663173) (lf 129757741613220) (lf 3178785)) (node (lf 106113677910169) (lf 8781650092566125297862) (lf 139104396091627) (lf 3178841)) (node (lf 15704899755) (lf 15101272217) (lf 132507192107241) (lf 3539327)) (node (lf 1564823) (lf 69825364418639) (lf 140754602934462) (lf 123159932829786))))) (node (node (node (node (node (lf 17314365458) (lf 138553095848026) (lf 17314365458) (lf 17314365458)) (lf 4362543129) (lf 140202833862875) (lf 17249067249)) (node (lf 2080612379) (lf 178126521466949) (lf 61029808365607) (lf 3162407)) (node (lf 2617548835) (lf 1513271052884099148) (lf 130307900350637) (lf 3490139)) (node (lf 4094009381) (lf 52232909905947) (lf 132507057856689) (lf 117657945423896))) (node (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 4362575917) (lf 9371954918371161129118) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 58829979639883) (lf 62129454227497) (lf 3375413)) (node (lf 125905692598437) (lf 102762974726248130400632900) (lf 62129856929871) (lf 3424613)) (node (lf 3288719399) (lf 68725718605909) (lf 8389566549) (lf 126455112319016))) (node (node (lf 46731190542357) (lf 8523341871) (lf 123710025179297) (lf 3260685)) (node (lf 2080595991) (lf 14832738507) (lf 61030076801067) (lf 3473729)) (node (lf 26940786663461) (lf 103367511432038939215151174) (lf 132507192090831) (lf 3441009)) (node (lf 1450033) (lf 121510733455565) (lf 1711436585663037532) (lf 1736788))) (node (node (lf 117658348617879) (lf 106115691421857) (lf 1876069) (lf 3277079)) (node (lf 1318945) (lf 7449862223) (lf 68726792478797) (lf 3342673)) (node (lf 1044928033423917192) (lf 1549291054346977364) (lf 8855513644349823500462) (lf 3416479)) (node (lf 132504104607913) (lf 69825498701915) (lf 69826438225983) (lf 131955623329876)))) (node (node (node (node (lf 368669) (lf 128657893703776) (lf 368669) (lf 368669)) (lf 4228358187) (lf 140202833862863) (lf 141304358772929)) (node (lf 10404368998033204142098) (lf 125908377247941) (lf 108203214782563847118569510) (lf 3408169)) (node (lf 6644097059) (lf 6107603027) (lf 139104396091597) (lf 3342687)) (node (lf 11611234469) (lf 12765570287405265141786) (lf 9445818464107210014896) (lf 126454038577176))) (node (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 8389107757) (lf 53332690051105) (lf 3227907)) (node (lf 14832345243) (lf 14698537163) (lf 128108608659625) (lf 3506485)) (node (lf 1368103) (lf 102762974726246480931749908) (lf 62129856897071) (lf 3408231)) (node (lf 7449468971) (lf 53332555767885) (lf 958549) (lf 139649252048936))) (node (node (lf 117108525703317) (lf 17114341567) (lf 9445746397716005191888) (lf 3211535)) (node (lf 6375858207) (lf 14832738501) (lf 130857723322570) (lf 3178821)) (node (lf 57727649128485) (lf 122610110881943) (lf 132507192058031) (lf 3359091)) (node (lf 35737416605737) (lf 139103053766813) (lf 14020088509751603462204) (lf 1867876))) (node (node (lf 31338296188951) (lf 869299194305052832) (lf 107598678058756990325784612) (lf 3490073)) (node (lf 53328528777241) (lf 16040730831) (lf 62129722662957) (lf 3490133)) (node (lf 3020251171) (lf 14564384981) (lf 62129856946281) (lf 3539325)) (node (lf 3825508373) (lf 53332690001951) (lf 1720444884026638398) (lf 123159664394326)))) (node (node (node (node (lf 1417373) (lf 126459138850916) (lf 1417373) (lf 1417373)) (lf 172627352436762) (lf 122610245099679) (lf 141304224686305)) (node (lf 2214830107) (lf 179226167328839) (lf 130857454854342) (lf 3195179)) (node (lf 2751766563) (lf 6107586579) (lf 9298240007368016167116) (lf 3473761)) (node (lf 12685025453) (lf 999920078253801626) (lf 974965) (lf 139648178307096))) (node (node (lf 5570224147) (lf 105565801250972) (lf 12986944728738600517664) (lf 3482023)) (node (lf 12684861589) (lf 5436448843) (lf 16175145189) (lf 3391803)) (node (lf 1324083581899038754) (lf 120960776315076) (lf 61030076833871) (lf 3359083)) (node (lf 16040468655) (lf 68725987057693) (lf 17248887001) (lf 119859653066816))) (node (node (lf 47830433718291) (lf 17114325151) (lf 9445746396616225063072) (lf 3326223)) (node (lf 14966595743) (lf 5436465227) (lf 130857655943338) (lf 3227975)) (node (lf 89462576903014139050622984) (lf 122060287959190) (lf 131407411994831) (lf 3506547)) (node (lf 11215908654132681343016) (lf 139103322218653) (lf 141304224522429) (lf 2064508))) (node (node (lf 119307817394327) (lf 1153027620231053472) (lf 129757943210180) (lf 3277083)) (node (lf 10625756950164884652056) (lf 14966972615) (lf 68726792429613) (lf 3424599)) (node (lf 10994736874783114616866) (lf 14564384921) (lf 13577312605488510992432) (lf 3441023)) (node (lf 1387172460662915092) (lf 52232909938719) (lf 141304358756543) (lf 131955757547606)))) (node (node (node (node (lf 385055) (lf 139653278580836) (lf 385055) (lf 385055)) (lf 499757) (lf 140202699579551) (lf 17248952513)) (node (lf 6241394717) (lf 127008023109831) (lf 1908841) (lf 3457325)) (node (lf 55528357437477) (lf 46734814781461) (lf 9298240007367613317292) (lf 3162467)) (node (lf 15906349229) (lf 53332555817045) (lf 974931) (lf 117659019165736))) (node (node (lf 1677893651) (lf 1564735) (lf 123710025212121) (lf 3227913)) (node (lf 2214846491) (lf 6241787981) (lf 1925227) (lf 3350935)) (node (lf 15503532199) (lf 990910679573102740) (lf 69826438291535) (lf 3342701)) (node (lf 12819226791) (lf 123709890978005) (lf 1900760) (lf 128655746220096))) (node (node (lf 10671562903) (lf 11806208975238779568160) (lf 7181492323) (lf 3227925)) (node (lf 12819095703) (lf 5302214727) (lf 62129722712109) (lf 3244363)) (node (lf 89464347826477860678565896) (lf 53332287348821) (lf 140203773452495) (lf 3187075)) (node (lf 106114751783081) (lf 9298167940976811278492) (lf 140754468700348) (lf 123159530176596))) (node (node (lf 972861642219094152) (lf 1663175) (lf 1062977070777794724) (lf 3211553)) (node (lf 106113677893785) (lf 1712209) (lf 132507057873101) (lf 3277145)) (node (lf 1417261) (lf 1008925627905638552) (lf 141303419363565) (lf 92369177608216)) (node (lf 1368215) (lf 69825364418591) (lf 140203706269886) (lf 125358956118106))))) (node (node (node (node (node (lf 17716936713) (lf 139652607492186) (lf 17716936713) (lf 17716936713)) (lf 3825541145) (lf 123710025195679) (lf 17249067233)) (node (lf 6107144219) (lf 178127595208773) (lf 108203214782563847118798918) (lf 3211559)) (node (lf 2885984291) (lf 123159329751244) (lf 139104127639757) (lf 3277149)) (node (lf 7315234853) (lf 52232909840411) (lf 141303419314385) (lf 119856968712216))) (node (node (node (lf 1695903) (lf 131957099724906) (lf 1695903) (lf 1695903)) (lf 8389140541) (lf 9371954918370892693662) (lf 3187075)) (node (lf 10805813403) (lf 1486237360290627659) (lf 1621357445551800420) (lf 3391797)) (node (lf 11544101029) (lf 102762089264516544363790356) (lf 62129856929839) (lf 3457381)) (node (lf 4228259887) (lf 51133398294557) (lf 1024117) (lf 128654135607336))) (node (node (lf 5704458261) (lf 8523341855) (lf 141302345490593) (lf 3293453)) (node (lf 4228112411) (lf 15906480331) (lf 13355938164705535475786) (lf 3506497)) (node (lf 31338833174565) (lf 103367511432038939215151126) (lf 132507192090799) (lf 3457393)) (node (lf 35737416622121) (lf 139103053766869) (lf 1711436585663037500) (lf 1753174))) (node (node (lf 1253401) (lf 141300197744829) (lf 107598678076773038304280644) (lf 3375385)) (node (lf 35736342749209) (lf 14027448523) (lf 68726792478765) (lf 3375445)) (node (lf 1044931881915957384) (lf 1549287205854937112) (lf 9372026984762365821102) (lf 3441021)) (node (lf 1080961229026328744) (lf 53332690034719) (lf 1720444884563640414) (lf 138552693194836)))) (node (node (node (node (lf 630813) (lf 131956428636256) (lf 630813) (lf 630813)) (lf 4228358171) (lf 140202833862815) (lf 17249050865)) (node (lf 120407194837147) (lf 125358554316997) (lf 131407277777095) (lf 3424553)) (node (lf 6644129827) (lf 5704933395) (lf 139104396091565) (lf 3375457)) (node (lf 12684992683) (lf 122610379350219) (lf 9445818464107209818288) (lf 128653061865496))) (node (node (node (lf 1812111379) (lf 139654083887216) (lf 1812111379) (lf 1812111379)) (lf 8389107741) (lf 53332690018385) (lf 3326211)) (node (lf 10805813397) (lf 129207314800843) (lf 16175145191) (lf 3522869)) (node (lf 25841275035683) (lf 102762974726248130400518164) (lf 69826572574799) (lf 3424615)) (node (lf 4228243495) (lf 68725987057749) (lf 8523800679) (lf 1572928))) (node (node (lf 10470228117) (lf 140200686117039) (lf 8302034753247350751392) (lf 3244303)) (node (lf 86441664369572614550798358) (lf 15906480325) (lf 130857723322538) (lf 3195205)) (node (lf 57728185999397) (lf 119311441649815) (lf 140203907735759) (lf 3391859)) (node (lf 62125695672361) (lf 139103322218709) (lf 14020088509751603462204) (lf 1884262))) (node (node (lf 18143619751945) (lf 1153027620231151792) (lf 107598678076773038304034852) (lf 3162395)) (node (lf 53330676293661) (lf 13893198023) (lf 68727060930637) (lf 3539285)) (node (lf 7181017131) (lf 119311441764505) (lf 62129856946225) (lf 3359103)) (node (lf 1387141674337337364) (lf 69825498701903) (lf 14093884494345342271550) (lf 125358687682646)))) (node (node (node (node (lf 1679517) (lf 128658162139236) (lf 1679517) (lf 1679517)) (lf 1548349) (lf 140202699612367) (lf 141304224686273)) (node (lf 1946378261) (lf 179227241070663) (lf 130857454854310) (lf 3244331)) (node (lf 55528088969251) (lf 1744981) (lf 9298240007368016167084) (lf 3490145)) (node (lf 15906250925) (lf 120960977551514) (lf 958563) (lf 105564391079976))) (node (node (lf 5570256915) (lf 138551351550124) (lf 12986944728738600452128) (lf 3514795)) (node (lf 14832345237) (lf 5167996997) (lf 15638241449) (lf 3440955)) (node (lf 1324114368627269666) (lf 120960776315028) (lf 61030076833839) (lf 3391851)) (node (lf 11745452199) (lf 68725718556749) (lf 17181769944) (lf 123158187999296))) (node (node (lf 47830836387863) (lf 1144019871287591070) (lf 6913040483) (lf 3490067)) (node (lf 10671579287) (lf 5436465223) (lf 1941613) (lf 3342663)) (node (lf 89464347826477860678582308) (lf 118761685827734) (lf 131407411994799) (lf 3539315)) (node (lf 11216124835161333678124) (lf 139103053717709) (lf 139104127525053) (lf 2080894))) (node (node (lf 119307280507017) (lf 1153027620096835744) (lf 129757943210148) (lf 3490077)) (node (lf 10625756967207516225564) (lf 16040714439) (lf 110016382146554406048989228) (lf 3473751)) (node (lf 129204361732267) (lf 15101272277) (lf 13577312605488510795824) (lf 3473791)) (node (lf 1387172460931350548) (lf 69825364451407) (lf 140754603065566) (lf 138552827412566)))) (node (node (node (node (lf 647199) (lf 128658296356966) (lf 647199) (lf 647199)) (lf 499741) (lf 9371954918371161194702) (lf 17248821441)) (node (lf 4093878293) (lf 126458200178887) (lf 62129454243941) (lf 3178801)) (node (lf 6778331173) (lf 51133264076821) (lf 1957999) (lf 3195235)) (node (lf 8707709976289488486564) (lf 53332555817037) (lf 811091) (lf 119858042454056))) (node (node (lf 1946329107) (lf 4362592303) (lf 141302345490653) (lf 3178765)) (node (lf 2214846487) (lf 6241755205) (lf 61030211084331) (lf 3375425)) (node (lf 15503581351) (lf 1761367) (lf 69826438291503) (lf 3285391)) (node (lf 16040452263) (lf 123709890977997) (lf 17181769944) (lf 131954281152576))) (node (node (lf 118208171548823) (lf 11806208975238511067168) (lf 6913024035) (lf 3277077)) (node (lf 14966579351) (lf 7449731147) (lf 68726792478821) (lf 3260747)) (node (lf 128104984289447) (lf 48934106603545) (lf 140203773452463) (lf 3219847)) (node (lf 132504104607919) (lf 9298167940976408625308) (lf 139104060407996) (lf 125358553464916))) (node (node (lf 972865490711134344) (lf 13557612740) (lf 1892455) (lf 3277089)) (node (lf 123708011454617) (lf 62128917192783) (lf 132507057873069) (lf 3359067)) (node (lf 3020251173) (lf 1794139) (lf 141303419363561) (lf 105563317338136)) (node (lf 12819161239) (lf 105784551419033653416149022) (lf 17249067261) (lf 126458467762266))))) (node (node (node (node (node (lf 1245321) (lf 125359358771296) (lf 1245321) (lf 1245321)) (lf 35737953443865) (lf 123710025162959) (lf 17249067201)) (node (lf 6107160603) (lf 14295867589) (lf 108203214782563847118798886) (lf 3227943)) (node (lf 6644080675) (lf 131955422773452) (lf 139104127639725) (lf 3342685)) (node (lf 90673421238059478307651620) (lf 12765570287955625001034) (lf 132506789224625) (lf 123155503644696))) (node (node (node (lf 1695919) (lf 138554169589866) (lf 1695919) (lf 1695919)) (lf 68723839311917) (lf 1843297) (lf 3195139)) (node (lf 10537361557) (lf 1486246156383649867) (lf 132506789404901) (lf 3424565)) (node (lf 15302197413) (lf 102762974726248130400632852) (lf 69826572574823) (lf 3539301)) (node (lf 7449485359) (lf 68725718605901) (lf 7852564565) (lf 131952670539816))) (node (node (lf 5704491029) (lf 12953575599) (lf 141302345474265) (lf 3326221)) (node (lf 6375596059) (lf 14832771277) (lf 13355938164705535475754) (lf 3522881)) (node (lf 31339370061861) (lf 103367511432038939215052822) (lf 140203907735783) (lf 3482023)) (node (lf 62125695688745) (lf 121510733455517) (lf 1711436585662906428) (lf 1785946))) (node (node (lf 18143619768341) (lf 141300197744817) (lf 107598678076773038304280612) (lf 3408153)) (node (lf 53330676293663) (lf 14027448519) (lf 68727060930661) (lf 3391829)) (node (lf 1044931881915941000) (lf 1549291054346977304) (lf 9372026984762097385646) (lf 3473789)) (node (lf 1080969475564880044) (lf 53332690001999) (lf 1720444884563640382) (lf 139652204838996)))) (node (node (node (node (lf 630829) (lf 138553498501216) (lf 630829) (lf 630829)) (lf 172627486801962) (lf 122610245099727) (lf 17249050849)) (node (lf 10604478619) (lf 1630279) (lf 131407277777063) (lf 3457321)) (node (lf 10699552938607316860963) (lf 6107619411) (lf 139104127590605) (lf 3408225)) (node (lf 15906218155) (lf 122060556427466) (lf 9445818464106941382832) (lf 131951596797976))) (node (node (node (lf 5570207763) (lf 139654889193596) (lf 5570207763) (lf 5570207763)) (lf 139101174472877) (lf 53332555800657) (lf 3350935)) (node (lf 12684894365) (lf 15772377291) (lf 132506789404841) (lf 3178809)) (node (lf 56627600613411) (lf 121510599237829) (lf 69826572574767) (lf 3457383)) (node (lf 11879702699) (lf 53332555767837) (lf 8523800663) (lf 116561118134336))) (node (node (lf 14228357269) (lf 140200686117023) (lf 9445746397716005191840) (lf 3260687)) (node (lf 10805829787) (lf 15906611405) (lf 1071986469458493610) (lf 3342661)) (node (lf 57727112224777) (lf 122609976533143) (lf 140203907735727) (lf 3424627)) (node (lf 62126769446957) (lf 123709890928797) (lf 141304224653533) (lf 1917034))) (node (node (lf 84628054252200188107210772) (lf 1153027620231151776) (lf 130307766132933) (lf 3195163)) (node (lf 53330676293657) (lf 14966972619) (lf 68727060930605) (lf 3359063)) (node (lf 7181033515) (lf 15101272279) (lf 62129856913489) (lf 3383707)) (node (lf 1387172460931514404) (lf 69825498701855) (lf 141304358887647) (lf 126458199326806)))) (node (node (node (node (lf 1679533) (lf 131956697071716) (lf 1679533) (lf 1679533)) (lf 532541) (lf 140202699612319) (lf 141304224555201)) (node (lf 6241361947) (lf 15503843527) (lf 127558852591782) (lf 3260715)) (node (lf 6778298403) (lf 48933972369429) (lf 8855504637150434525356) (lf 3514795)) (node (lf 12684992677) (lf 122060489179290) (lf 958547) (lf 1376296))) (node (node (lf 10109185061857406386195) (lf 138551351550108) (lf 12986944728738332016672) (lf 3547567)) (node (lf 14832607389) (lf 7315497035) (lf 16175145129) (lf 3506491)) (node (lf 11745435815) (lf 118761551593620) (lf 69826438324303) (lf 3457387)) (node (lf 12819226795) (lf 68725718556701) (lf 2097384) (lf 125357211287616))) (node (node (lf 1252017190694215698) (lf 1581121) (lf 7181475939) (lf 3178773)) (node (lf 12819095707) (lf 6376005711) (lf 62129722712165) (lf 3162443)) (node (lf 89464347790445215167578120) (lf 122060220711062) (lf 140203773485263) (lf 3252619)) (node (lf 97318524526761) (lf 139103053717661) (lf 140754468831452) (lf 117661971955796))) (node (node (lf 720660063086346376) (lf 1630405) (lf 127558718357668) (lf 3408159)) (node (lf 88521357631641) (lf 16040845519) (lf 132507057873125) (lf 3490135)) (node (lf 11678351531) (lf 14564368537) (lf 13577312605488242360368) (lf 3506559)) (node (lf 1564839) (lf 69825364451359) (lf 140754603065534) (lf 139652339056726)))) (node (node (node (node (lf 647215) (lf 131956831289446) (lf 647215) (lf 647215)) (lf 1024061) (lf 8265145767599913156766) (lf 141303419248833)) (node (lf 6241361941) (lf 1663051) (lf 57731273498665) (lf 3211569)) (node (lf 6778363941) (lf 48933972254741) (lf 62129856929895) (lf 3375461)) (node (lf 1433647) (lf 68725987057755) (lf 1666396741098553426) (lf 123156577386536))) (node (node (lf 5704425491) (lf 4362592287) (lf 123710025179345) (lf 3195149)) (node (lf 4228128799) (lf 7315628109) (lf 59930565173291) (lf 3408193)) (node (lf 126455515512999) (lf 52232775721043) (lf 132507192090855) (lf 3375473)) (node (lf 16040583343) (lf 139103322218715) (lf 17181769944) (lf 138551351017536))) (node (node (lf 14429659287) (lf 11806208974138999439392) (lf 7181459491) (lf 3162391)) (node (lf 14966841503) (lf 6375989319) (lf 59930565189709) (lf 3178833)) (node (lf 128104447402121) (lf 53332287348761) (lf 9372026984762366017742) (lf 3375485)) (node (lf 106114751766697) (lf 1826911) (lf 1153060608667254972) (lf 126458065109076))) (node (node (lf 972865490711117960) (lf 1613893) (lf 61029942616163) (lf 3457315)) (node (lf 1008894837821505688) (lf 62128917192781) (lf 139104127639781) (lf 3391835)) (node (lf 7315234859) (lf 52233044189211) (lf 132507192074417) (lf 1245208)) (node (lf 12752044182) (lf 123710025195735) (lf 141304359002353) (lf 128657491050586))))))
set_option maxRecDepth 524288 in
private def p1825502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ac1d880108083010411681f0937f027c0f8464580221c2432249bd87e20c3c1a149bb89b217123a2c39f0fb1112622485908e271d143a387129373034c13949b78ec21bc2313c62700051b363ae86cc8de71d6437983448edb1db42b949b5873e170a4d9c5310bc926c626c87e0935f001c0b3493d896a16da394c93d0e5105760ae8272935b037401449ab861e1f624d4c5730b8a14563b087408a27144c00b85148da31d6c36849a7850611a24d2c4550b5a149c24349a3894624924d0c8230b5e1fba4cfc0150026145a4cec3c50bb6266e1c8838f033602a4430801881b7036c06f886e93331e7c406881103a2090412c499787ae0f5400c43d187a20f4c00c499587ce10dc16a83429327005400b82329323037c12a498f8c0616d24c6c2190f750b2616483048e9b1d342cf498b8a9e26124c4c4b70b6d261e301898312fe17e442f898584a600a24c1c54f130309442fb497f88361064014497d842e1eb24bdc41b005125e62d585a90fb925de163858c92eb00a4129841b0bf125be08e896f126525ce22a8457103925c605483948c931d6c324496f912a07ba463c485118e11924b6c0b311b524a62cf8929068525ae1b5833492d3008402b864f0e7a198a37ac5b10de9259e2fe85f492cb13742e149638b86235c19146e98eb21ba24b0c5510be91c8e3ac87228cd31d64334495f8c0e16e24aec61b0b71256e25985ba90eb139c23688750b851bd61a184850e5e1bd24acc8990d85255e49585e492ab08942d285c692a71dd42bb88998e8e1d12375c6eb113207c24a8c27f0645253e12085e6929b135c4a5c45708cd193632680209293180447547158e2e1c524a3c4d90b8521a643484c6928b11cc246827c9287135423a4941843e171a49fc5270bc921d643a875e8edb1db449ec76f0e7d24ee47285e4927310cc2e389378ec21c3a49ac51d0bed24ce2d4811d10e524c61b985b88287050c2b9492f89aa1192440c881004124b61b080ef086524ae3b9872d8eb21cb2494c6f10ec61d32493c5ab121924960e8857292470c2419149218a42179246fc45709ae148446f8466923f0c24193491d877e176a454c241115117fe2ff85d88d8f1de412d86378c6e1b1a48dc531090924661f485e4922f0c241d6832711ae172a318c6310e4524562988486922713742e244df88ae137c1408464922318342db46278eba189a425c84b00410ade26484c7056e0a92487c04103e122fe02288be8c7b18f4008490d8612189602283268c471894311490b808a07c2484c16d02e20e241c3808501120a8442249058b32164c08e8905112a119a483c2410bd524162c986d7808a047410281f2846f1d6c36b4235846e004c11a48b38c2a240c450850b1165240e2ed85d907ae236a480c13b02c9228611888a091fb23f447fc3d10a1e175a47ec8b90bae17641e988a091f7201c1b787ec91f31f2447bc36f0f8923d63e8879709461f2a479c7ed093a1fba478c8ed0a1e1444478450d91da143428588f190a60064477c2310bb523b62eb85d9045e214e1e5885291d7092c2fc45498a961522461c0b1059e230a474c4d508e51116222807c91cf065c00c48e591261d7a2a0c54110c9238e3ac86f28ddf1dbc377485790ae1792463c8750e3d194e32f875b0cf10b5e16b88c68c5f0084317865291c3087c10848df91ba1792373c6e70ec61c3a29dc5ad0a761792346c7590d192376449871e91b7142c46148d98c621a9a46bc6310dd111b62938455090911a6234859508d9235609d849491a70fa42d785e891a31064467c55b0be92336449870c837706ec014485790ae1db2465c6a50d7d232621b88c785b21792352c7630d4923161ff83528e431d8c39048c38a1a0062335c7170cd519b63ad866c865b17a417185e6864b0c942cb832c91830084045864b0cdf1d7433748bf86120ca2347c2190b8d18ce319868e917b167c351876f0e9522ee20782ad072d22e62888018916f12c42db48b58a8e17da459c3d50bad1d863b18760916318742da48af91261a8a456c36b0b7522ae1b585b891530f8c2f448a788260d5a452c3bb07211ab631b86ac9147153c01448a1845e006231ac6350dd5227e30885b8913b07cc44dc6eb11331c5c35548978ec61b9a44ac7250d51224e3b7876c912310441ab488f873e171a343c7570d0d223630885b68d63083c31cc6390d61222e30085d6911312a42da488789fe1762442c6f30eb21dca441c61b0b6d220632686d38eae1b4a43fc25310fb0944014487b8c3216d243cc6730d2f1cf434b4877843e07ba43ac76f0e5121ce22a846690e30de42dc486185862182437c36b06a5219e17a886690db115c26b84c68a931524014486b88ae137426248698ebe1cce3b7873290cf06fc01448658c0617d2431c5a5107d218616285d690bf15342ff85f48e5f1d1c397483b9076000a392c6330e49217642b86ee90b7105c42cc4150051215e31c86e490ab11e423984b50249210e001811f1085214e1e4801890a30b1400c484f8ab221362ab80289097192c314c0110c5218fa424c51f090d188e3118002908f0abc26848458006210e00886230eb618f2283c5070a0a0062420c4e7107f08942e2483d855609f241dc0210c4e1d7432548398c960082318c6310ec920de13c84ca906b017c1aa48338276125a418c0a70031) (q (ReplayFast.packedGroup 6 0x283c44b86c90dee0c9c1918387007e0ad450483430dde1c3421882d300061b6c40940038aa2205422f828500061b3a504c39b06460ad4193803f05b62822507c30907361bc43878343068a10c421980bd141e194437283270646011401f82b9050a1b2c32f8056941f0e6c21882d5140e1b9435c8389070e02241598a0994121b6e22e845b0db528264098551102a117c4fb4a0785aa0c9c191803f0572281a329c7c30f8a0c2432987ff8f3a200c4b387ff0ca21a8c4ec824b0f651ffe22a84570ffa15443ff46538f92194c3cb49f5900a27d43f387dd0f321f643eb87e50bd2278c18787730ee21ebc47186550d92115422c84570fc227f41cc8389070e02244fb8a01068527d640287c50f8e0c244fa880710360e6c1ad85e90ee61dc437488e30caa1b24191891f06860e1c15a803f141127d650089f50bd2204432987aa93eb0c243b987710dd2238c32a86c906861f241cd838705b627d2345c5f90d15283635c87331212131a345c4e10d15282e3f385af0fad281640d85af0fd913863e285af0fa9061e04280870e1e10c421980e305660b4c07886790cf609bc13982370c9218a410a81c3054e05bc27081868e6b115422c89f68d17201434587e70fba1e643eb87e513c61ebc50087d9061e1cd436486f708aa116422b87e113fa0e641c48387010e022431389f7068619dc3bb85e90bca090c16e883893fb175c2ed82310a0d1cd63ec830f0de20d0c14787348d1720144fe87a1100e206c3f687fb07360c3c1ad868b112e1b2437b8323123e0e241c38045007e021c15a8a050686282616d8a07850a1b2c368862308ba0a52502c6770dde1ddc38685e9048609044f24a03848625a2345c35b061e0e6c34586f10e1e1dc41a284330bd2014407180bd048609043db89e504e6081403485b703fe070c24d812b02b127f63e3879713fa28061ac85b893ff1bdc3b849fd900a1f1432987c88e6b27f445085db0e6a09ba4fec86104fa0b3416585d693f313542eb465386160e6c4fc86f10e1e0d0c1a2843108660b5405e89fd0402081432983890e021ba44fa86548ca702f4042808901e2194c02b49fd85aa047418589fd08b227d437286ed0d721ab41c4838703de021404482b313d127d622c8455123e00fc4fa49fd823a0c2c32a86750b3e1c0431a86ad07120e1c48f89d903de02141598045043627ee078862d0cf927e61cd830b112e1a9436486f70646247c4ec8389070e115422c84570502011c022803f010e27dc1a186ef0e1a10c421982d30dbb03c415386dd0cf927de16d89f5852a27ce00186d493e3225c35286f703e607bc22c8047007e086c311863d07560a0419146db854e18ac36d49ef88aa1bda4f6c7db0fb20f843eb49eb8f0e27943c249e9843621124f3c67901e12796185839b086210cc16b86430cfa03c4049809907120c9c374870093c709044ec88af0bd12786337883893bf116441d49dd8db20a9a4edc30f0689276610b871a900b20144ec87f907e21faa4ecc3e307d21fa2402c8110fee0f8440249d782ea133a4e5c2ff05fa212a4b7c0d301fd0bbe01382ef122f134c0c78176922b116c2d689148eb71d6c41484dd103523f628f84c490630364047475b90521d6c40d476f92e61374232475b88ae11923acc75b104a137440b471d8e3a1d62246c41d05ee108c01180dd0ace12341aa476385ee159c210c02308491076210802508391d7606e80628eb7136427388148eb30a2415783390996063c1ca850110611d5e3aa83db06651d5619b80b506651c761e1871c8ea7087c2e2475183121332143c279050e1d2a3a7c21f09ce1cf446c85c48e9b0054047474b8996063c28d47478e0611e239ec11d10ed1c761c683c7031e006238dc201023a07ba38bc2af04f9063e265818f09a51c26077820704bd1c0e0c581248dff127c4b746fd86b6245a35dc61711f911b624e846c835f06bc4e540118d760042001c6bb0005008638480208c871cf4321462d8e7a18b236ec73d0db918ae3ab862a8cb71d5c32d463b8eae18ea230c75d08c11b663ae86d88d271d7434946598eba1962323c75b0c8d1a463ad86908d071d6c341465f8eb6197a32ac7590ca91bde3b1874c8d931d8c37f46b38ec61aca328c76f0ca11ae63b786fc8d371b2435c40a38e2e028a01bc717006d19fe38b87028cef1c5c37b41878e8e061a087c747021d167e3aa859e8ceb1d4c2cf46558e9e167a328c74b0b3d193e3a8859e88c31c7423046478e3611820c3c69b030d043e33f810e819b19dc06640a38cea028a01bc655006d008632880208c87193c01040118c8e0042320c641002118b63218010800718b4001462b8c56000a43ac49d10e925be2d4896e918f115446349178b46245a286c6150a1921062d088408083169402049d58b4a270a4e9c5af123111b62d6846c9227168448949a5893a26924e8c5a5128124ce24f893289bf169c26f48778b4a21da4e7c18b0251273625a85ba939706240f349c981de080c12d48c3918609d24e3c2f705d2163a175c58b05d616424e0c2ad0aa6132a39bc7470e6d1cd605883d88d4f048c0b3464b8eb21a9a31fc7630e691396052826e89c7270c29b80210c961d7431f89c109ca138c00849c5807601ba461c5d91186176a27dc4fb09fa0062324c6490041270e1d9822d0b8d27062e285c3045a) (ReplayFast.packedGroup 6 0x83625484b31012149c40640038faa28bc001820d147d1bb61d783ab0c510c6e2ce831b08d5083637687e510060f8c51485e9041a27aa514c39b06161dcc374862513d724c43c846ed948a28ec3e385e50a3a17a41208243048a1f0c185839b149e08342dc835906e61e244f58a290e221c3c3c686550d9213041c3420d87360c2c10280450c4a1b9437686b90d5a0e2410681f0949f04742dc83730efe2936102889d808a22743124a45948a1f1a525c30d0c4529163b986e90f860c2c1cd862514892926102877e948f1edc25487b8948b16e41b9877e94870c2c3e14a3f8f521e741f1879907360c2c51f87a514861b9435c88930ca20e241c385e90bca022404382430a3a0b74514864d0f4211643154a43948616e2312c3610c49290e1ac8373064e2906022877a947f284c3d18a3f0ee61dc432a86b30d92117c4848389070e0214044808705420a8c31586410c9a086c121820e947f248409687a6947b0c4c3154a3b87c61f1a51cc36b0b6928de1b68a3580be0d4a519c0f10871049623b847303320492518c1d104b11b4636886ca945f22ac0014a2d83a21c222efc4ff0bbe265c2eb46538626021c41d45df8a2217640cb828908f108de11b863c819325ac199803908de07c410a85de8007000c06486528db70d6c18487730eee1ba447186db0ca928ae38a8430945313fc26585d70bb2218451246538ca61f52380c6b50e02242410746538f8a201432985b6944f13fc2eb85d908e60b2c512c0b707b1194e3298a238f9227961ad87c28ca7194c3e34677910a1792329c7c9061e12cc2318a1d0cee194c1a146778de219dc44b87770bd21794120852713ca1f8c022839b064d194e18787c30fa20e6c29385e50ee61ddc37486550e2a194a4f2c6770dde1ddc38685e90bca0914121852713ca1f8a064c00301921f4a50fc6370ef103263ea87c9100a03243e283590f8e0c3c50f87ad0482085c46987790c6e16fc25987d10f2e28860e8820104b1287e5048a130b6a287625487cc819320143e280c90f8d286e3b987710ef2192c3598637143307c410889c904b6024c01680bb1423022c024865b0ce1032618780c914321e54120821711a61dcc3b8877911c619543598637068a083c10889c9021a021c0448a1094331ffc3d28a13141e1e8a509c45b0a6227de37b87710bc90326187831501920904100821711a61dcc3b887790c96238c359863703de07c41a282111392044c0158085142903264fb80c9141f12a42db40c98192116c3e649f794121eb2064c30f062a24a437b86510cea0a3c378870f0ee21a8c33f83450bd21794064851d022227d44fb89ed141e149c41287ff0f79283e3dc87ff103927de490853113da207a4fac4a9092527b628484b308e90b9e144827c821f0b9c18240038f961074087800293d30914121884a821f201408787c4873b17944908531030f1fcc09687ee821f043c3e3412d895a16da087ca01061e1f240c3823b021e1ea4417811d11a61dcc32588e30caa0d1422c89f707420e744f489f90f21043e11d830f13da194433a86f70c9e1c7c38686a30cee19fc3b883450bd21eac08e89d9142627d41cc8997070e10cc1c4890902f60a8c15080bd010a022431486410c5620e4096810e93eb04744fc8793040a07bc10a85df0b6e135424d846693db27b44fa87aa93db115c22c823b13da284c4ec8201042e1a8c35286390d7e08441078259011207140e5862b0d2a05ca4f6c11d08b208ec18789e311a61dcc4fb864b11c60e841ce834513d2283c22b89f913d9285e0448844830f0c3c0c387ab0f5227d437b87710bd209043ca87ff0f4a22cc49087a693eb115c3d287ff0f2a090410b88d30ef218dc4e489f90ef5061e187818713ea285c41788d30ee627dc32a4a17861e285c32886750dee195438686a30cfe1dc435a843313b217a407187c114262424107821504dd285e1878457142e0f5c4fb85e9142620a44cb89d90a0e1a8c2ec86b9031a0e1c14f84d093ef116422a830f0ee61dc447186c906860e241c3808913ed27d61878a190ca21bdc38f87710bd227d250cc39d07420e6408e830f08b2285c41788d30ee627e432588e30f220d144f4c20500a627a40f74a1788ae285c509882913b2080410b86a50bae1afc27c825903a220b250bc459023a0c3c46987730ee2192c47186b3068a176c10a81f503de08440158205010e2846313866100ad27e61bb85b893db1ffc3c64187823a0c3c18a89ed0ca219d437b864f12521c7c38686a30cee19fc3b889d9068a03243e0818713eb27d4417418793b204741878389070e10cc10681f500ce061a4fac11d073216dc24d89f908cd032606482430bca0b8432186490cba19f45088389086602144fa4a1187420e7431e821b03ea07bc0158205009127b63e98459023a0c3c18a89ed0d4a1b245088389010a022410681f503de081450ac0490c46195a509c8290ffe1f02508c39913b2115c08e8a090bb608540f78205141f16e41bb877c94131ffc3e749f5841a03c410281ee93db0c3c3788345068603243b884550faa220612185e505c2220414a47ff93fa0f5c1ea868b8a0e22842ec40038d1608ec4fa800313da1ffc40387ed07c21fea3ffc7c506121f241f087fe8db71c541a18653940e10c2001ca010ca61f7440c88070fda1fec4b3839b0612))) (q (ReplayFast.packedGroup 6 0x1e3218fc8ed14de23b426a831f0bb608540f786a90e4a27f42db849b08ce115c3e7431f91da0c7c2ea85e904762a1218fc4d50ee61dc4391864b063e07ca536c79713e2068454083df07d2178c5448a6d0d6a1b0453d85db042a0844548c081072129ee1e58a7b042e236c5484a898a3a17642eb821513260f2c0f782330d461a940c9818d0c721afc10880811512147454887bd0a4213343dd4a91939209640e88a8c9513163418282e5072d2a063cb81a115021e5c536877314d529ee46d850714f529b6391864b03de085410b8a6d0bb52a062ec821503de1a8c4498a6b94e217a20d0c11d14fa068408e8a8107be0fbc5448a6b0a22214c4cd4a6b93360f2c46d8a6a9513047408885d90bae0f2c1198a89151f1edc53f84749517149c3dc4a898bb2064c2eb83cb042a178c1f483df023a147454786a50d7e272412c8a8903a22a2c5464a8f8bb2064c2eb83cb042a0464089811d0a3a0df44f081f1007e01145448a8b151a0744290852f04b21afc3598211041e21e6045887902e52a363c78a630fe52a2e259858a95131fb45318788950317a412085b714ff1edc52384b30a4e1ef20d0c11d14fa068412283ef150129f64768a6f94e623c42868a6b8a0e205c290881483430df453583df07da0fa40d04a6b8ee21acc3b9811d14d61edc53784ff0a1229ee3dd85210f7929be08e8a7e93e31e5c4f883df07de29ec53785e704762a242f38a7184821eb2537c7730eea1c8c325889913c229e40f78215042e176c2ec83cb14da29c43b9864b03de08542ec84d5042e176c3918a6d079629e44f087751132296c233845709aa14342838a6f104929ee4f883e907da0fbc1ef8797023a044c08c8a7d0bce08ec53d8a8991da2a1e4cd85d5150b09b40ca885294f7179c12082430f6e1ec432688390dda266c42985110bb2085453d804503e21aac31a8625061a18aa53ec797023204744f883e907da0fbc1ef87730eea192c44c89e1034223b45388a73879623ba538c8f10a1a23d453841a18ee6192c39181130342090c120864d133629b42ec821503e2071601f862a83431dcc32589e10e460df40e281a114da266a0e2c7730c9627843b886b306fa176410a81f1042200fc022808b0cde29f43bc863704b2071441c49f18f2e17943b987710ef21c8c325863714f229cc1228a5d150a07bc0f98215008a176c2ec839909aa29b418f86db08d323c43c489310fd90c7e52d846708d2167418f89f0950b09142f28a81023a2a0e47887ca9503044c08e87790c6e29743b9864b14f227843bb87150ee21acc39187b7150229b428485db0f7a08540f88211007e02ec315864107560bfc21a4a818ef218dc52e8a7e94f3086c53bc11903dd29ce1be87970bca1dcc3b886b314d6192c4f08a77150229cc0f781f3042a176c2ec8399079629d453c4a738bca047447685b709362a0c2ed823114e52a0e1e58a729503090c1be85e50ee61dc43598a6b0c9627843918a8103de08542ed8a6d0bb12a063ba8899023a1edc53f84d50a121ef44e5814b8ae2052c2ba4a7f8ee6192c2ec85d7042a0e640f886db008a29f63d88a7b92621df253bc37d0f2e17943b987710d6629ac32589e114ee08540f88211007e011404586730cda19e407887770e2a18b41d58a01086529de1be87970bca1dcc3b886b314d6192c4f087230bb617641cc83cb14da29dc0f98a7911b623c447a4a5b88c6296a53cc04509aa1ddc38a87730e4629cc234831f050227ec2194a778ee6192c4f0811d14e629d624d85b694e71dd444c8a7189aa236c478881714df15cc2b881c7139529b626a83cb10a6141c46d85110f761ef43db8457023a128c2334a6b8c962784120821703de07c41088113007e022c534c62b0ce1299e25985b694cb01144e488cb03e1298e1b9835306a201740478a6184f60e5a52fc3090689297610b80e704b5296e28688f494b30c2432a49e1843a011c0f841a18ef218dc3b886b30ee6192c12082170422083c0f88259005a022c0d089e094af07c404a821094ab19bc3498173042600b40454a538a0611e2253c4a708e9286e27482ff0ae12866078843492970474234410f8006043c3e948df8ef218dc3b886b30ee6192c12082171431043e087899d0fcd043e1be899d0f32237c1ef83ef07da0fa43eb899b0792214c50d894b0fba23c428887af0482085c529810f0bce1b0435f864b0d6607c4108820f005a0254460c1ab1181294e10b87730ee21de432586b30c6e07c410882591392096c0168093038a012432d864c943708142dc83730f01252e46f83df07d21f5c4cd885307960f244a586c10e861dcc08784d50336141c46d81950fc21f8c29085e7134608ec13687ae821f176410a88a103261ebc12082591392179c0e887810a3a1f8c1b9858d021e0d424cdc5db1336175a4a5c11d0e46192c0f789d9042a1ebc2ec85db0a1a13541e587e30a0e128c4a587e091bf0df446f87dd11e21ebc12082170402286c2f44a11805a284246fc11d13c61ebc28687e30946237c3f0868b93fa0f241e5868a94a3141c2ec4a4f872a09e419c4a3f947608424cec3c50bb6175c0cd899d147e02cc00c8861148b20c41ca4a3f83360f1419c82cd003209e44b8400380061f2251dc69b0ef128be08e8a2f03e628a60228a28945f0814514c5b906e61e1a4f5c5b70bca) (q (ReplayFast.packedGroup 6 0xc7610f864b03e200ec02089d102b30ec454341538c96087c0f8837d02a61da438a81590766026421983df07d22a640eac5b9030f0dac1bb878282b3054c3b487150ebe224c31c864b14f20904121824502b2056e1f681eb05ae0ec44fd843682b3087c32581ef02261cf40f88a790d1a190c010864d1072197433e86890d421cc431d862914aa012407883b1005e10e432a89cb08b60754002815882a7087c32581ef022607c453c8241048609144e889d50b8a0ec44a1863d0c5218b4348867b0cba03c4024802f0c9219541f6810b04261adc34d87150ef22322085c4bf02e501a61be86b50e221d943b98a950d521a8c35587250c6619ac18e89d10762087c2e289d506fa10ac2f286ef043e171426a89d107620e644ea8243048a0df4271847f05ae14ec170852d086e0b041208243048a087c0858119030222ac0c3834700d229d40ad410b8c7a1914320866d0d061a8439c81d509ea04740858187068e014c034808b02a618ac084821282170dac51c8333093609fc0aa810b08d50b0616087e088ff090c1228643107219cc23f42c18a3a0b4429d852d0fbe1f8c256858909960b04182442b848609141f683e90856190c41c86730cc618a40bf82130116298c4e2431d86fa2a5435486330d461d944e883b10732087c2e289d50ee61ad41208243048a0c7454d82e30bca11fe4e883b1043e17144ea8243048a18a4271811902fe13cc0c08213011600d4000865108c211fc24181549537090c122821f07be0fb441c862902fe2a441094a998f0229f43eb4a958eca2a5229bc53702e52a5e32188390cba2954024802f005a19542618212894b14c40ea8159894a04d40ac4a958ee61ad44e883b113aa090c122821f03de29e44a181130c52191410988390d320fb40b984e30bc92a1e0f78a7902262112541c31100620d12514c2890665042e0858134928729e40f8862d005a19cc04542e38ee61c4433d82e310710c763b987110ce619b4321867907da0b8e16b80f1086d08363ea8003043e0b8c541879f041a006c18e82050f0e24c43f5830907f62a542f4431d843e250c2f487730ee2192c47187610d6607c44e88211008a0c6418e80c30f0e0d1449887ea9287087c06383fb04221fac35a864b145207c2106c79f06fa087c1068943040a1e1c49887eb06122a1c2f387730ee219543b086b30b8a083c26a84bf02d2211c4054a878a5e14f4406812d1011250e10f8943150e179a4a1c21f0a5e14f40d5880d1012083c25686b50d36192c3b581ef0e7a17140888943100d08363cf837d043e2a24102878712621fac184820d152b1dcc3b886550ec21acc4e885c5041e0ed41db84bf021a05fc322869902e5083610f85e7065a190c01086490ce61a6454989d10b8a0ed41db863d09e608344034a938eca1d7c32586550c720844107810d098605cc005811901162a3601f81f49513087c542832d150f1dcc3b8864b0ec21acc4f08a7913a208441da8a7b0cda18f2542c21f0c8619243398a8513a217141da83b70c7a1ac653c817f0d621a8a542c7650ebe192c31c8a7b04212a0e50083ad13a21d7c44985e907da0fbc2f3821f0c72083c0d582110eca192c374837d14e6190c41c86730116011c0fa8327020a2992540c04703e929f61b98a3494f727840f8803f011529ce186803f064d0b8e00187c90f2e28045378205075a274410f877f0ebe224c3b4871503d61d94471864b0dd2090c1228a73023a07d401f82e307d20c24501834485c71f143b287230ebe0dcc2de849b05c620e2539ca7307d20c242188343140e1942539c5b906e61f12537c3ad13a21da438a875f11261d943258243048a087c0f781f1022600fc536ca01145d0b6621985e50862038c16c826f04e619240c98679047202440784a2f907607ae1f681ea93db08542ed42eb85d60c124ccc5db0bb2144442942e386361944087c4590c4d000e001810f101e0b8c4ce87da85c720443cf837d145e1ed41208217040203cc4ec81ef100e044410685e70ef218dc4f68998841b08342db40f38402085c12086a30d561a9431c88930c6a1afc108820f0bce17a412d8259018e06ac17180930396192441c862f0cf218f4337870b01e6022c1fe804506ba0c4448f82bd065128be4788807023a1434476868b101a135440584a308ae119c38f87270ca21ab41848a2f0fd5043e08787d294cb0c343134a638062016252dc29913e9280e1228a02949b103c0d0c2470051043e087800303421f52440c21714c9120618487f687571bac48f431f863e0d5c1cec40f00510c7e14d802883d70b5c21841a18f2e068410082050f5a29cc0f5831f07be0fa42868a6311d90c7e3cb81eb040a0eac4768a6f13e21c7c37788930bd2091418f835b06120d0c328848111010c7e539850d0a0e0c7c290839d08d324c43c743ab823a29f20f5c20511da07ac1ef83e908d204744f8871f1126179c11d8a8683d723b42f287730e4607ac4f88a8283d7081408e811903d61ba42dc835908d2247c18483af07560ca400886cf050927c626a8a7314b6119c22b85070f9d0c7e3f889310f1906863cb89f1034229b418f83df07d2178c4768a4d0bb608540f786a30c720844040839310c22282526c39914de118c26a8a730a1a298c0228a4d03e61674354872511ea119a531c507151a14843f8850714c6) (ReplayFast.packedGroup 6 0x81410d8731040a29c446985e70a3a149c348864b0f5a22044ec87d70fbe296c3ee46918d821a4210dc7e30f7a0904440404b8096086c3e9470d8d721c32104c205041229e4314421b862a000c308860d0436277c3b987710ef2192c31b89e513b627ae12089e7842e28824f2c6b30f7a090410b820104b607c40f7821101da00b40898a1493bf086c4ef82410bd20f7c1f18805146e1e124efc9db000522a640088a90f7926fe12085e88437000c308821b0e631de431b869191921eb210dc2050c1a18444ef85e90bce0cb41f183ef0f66200410b88c90d2214bc36086430c9619cc10481f10076022a025c7d313ca0df418a80030c22012c2f387450f59012e001860d0c2226fc1e2837d062a279c3a287bd043614841bb87bb066a1cc402582af1489279e1e285e911a60f7c0c3838f04f20cca4dfc0030c221eb41e2837d062a1d1434885e901020f7c1c8421b937e1ef20a9c21b02a5279600187d313bf09044edc6110f5926fe1e2851d0a4226fa4e2c96b0d420e424dfc7bb0e620bbc157839501b21a844b584248dbb1b741c749a788f2243e38184d086930e841a448c98482230610b89c88e8b080446f4349810a0e22015c04900560a541a4438b854e0e2a398c3c50e230abc1c747058d420e5236ec0d907291ac64e58a18886f10dc15d84328d5f04f424c46a1814e0132348c21713920844344c6b30d7d195e3be8a370f61162627f85dc863f08744df42dd857e18a216cc83905831a4c0b94209843a243a083c05f03fe04f418f8299114d030e4e58a3280d708842e2817f041d01a612282431071019e3b2875f0d720e241c3808905ba277c32a40038faa01a4001806701861e7c3ce839f07c6197c4e88245048609043b2875f0ed21ba447186b911261c54083879913f21dec2dc835906d610cc3cd806b13b5041e1f185e5061618941c382dd0c921abc10440c380ce01a40018205020e0b643fc878713f2030c3ed85e907460b0216cc65f0f0a0b64061806d0cad0b0647289d0820f019c10280690006091412181070ff21e1c4fc80c30fb60e8c18589d10eca1d7c32a86b911260e1c1c485e505ba022441c810f13d6201a083c067040a080403480030582041a16cc9f90f09041e12182450476170403689d10eca1d7c3b486b911261c5416c83e30bca162408387ae8b130f8c3748245061619541c3838905ba13040428a01064610cc21882b90db90b663d987850186041e50082d8818724c4402406d875a1d12033c0690006087c036879f0f3a0e7c1f1865f13a2091412187650ebe1da432588e30d72224c38a81ef03e21794061879913f216e43bd835906d610cc3cd806713b5030e185803f0caa0e1c08380c280db01b43e4402f8d6600ba036c069000601b432f84a50b1227e43c2847f0d0717a43b88761017501b603686ad0ed619ee4e88671873e1f1a036c5890482090c122821f03de07c4089806d073e0f8c4e8875f0ed2224c38a8671007629b2338c9d10ed21c543af8893140207ac21986490132279a036ca9513f21e142dc835900d9162610f85890cbe1f641d689d10ebe18e4449820f0bce17a419681ab07de2a1232fc39f07c6195e4e888e50bd1162653787d9073e0f8c4e887650ebe192c449873d0bca1f742db84a909661f7c29387e281e303c4324867881870b7441d4031818600c4045406980d21f5229cc0c5128500be016802f04261bdc0d4810a80d301a43e4420d843e27442e282bf0d62075404b809f042207c432586b483ab0ee4316870480d30834001806903aa1e5a29bc01b02e5075610f87c30a6e08140ea85e90ee61dc432588e30d6608441078761043e27444ea85c5076205fc2dc84e386b2061c320865b09c507561f481d48a6f1f0c1be821f094a02ec3b2875f0c9618e444981f1042217a401683ef011619c432d847f009102ee252821f13a217141cc83b10d620d1c2f487730ee21ddc32586b30e2a07bc0f88211041e044c01c833506b218a432289430dc21a6400d801d017605cc26c8536868f0d1c252c21f094914de181843689c72a0c02481f5022618aa252c9d50eca1d7c325863914ad120e4ea88d9008111fe1f683ef043e0d1c3b2875f0c9618e444981f10422083c2f3803b11810d1e1f683ef043e27442e283b10d6218a432288390e720d1c2f387730ee2192c359894304210d1e10f8539035614bc10784f50d6a192c39e406980d21e5a0adc6610cf620e4078848280670d1c1a1803300ad01a6106800300d2056c10282c18b720ddc3bf415b80d208143c089310fae27941f482410f5e090c122823b043e170416087650ebe1da432588e311261c542f282d907620ecc0ad811903ea0b8c02486570cbe192402b82e1068d0b8e01583110689056e314815b10710b061f482410486091410f89d113aa17141d884d508fe18a4330867b05c620e407888e305821ddc38a8483886e265416a831100ae0d1a160c5e509c60b0223fc4f309de1f7453387e28873139c4d3431d8c862a5c32e80010091054e08c81f480d328041be806902a601b610f864b03e200ec02081ef02261cf453c868d0486091418e875f0ed218e444987150856179403689430c7a084c34885370c9101b62f282410486091410f83b103d610cc2188021107201b44e586890d421cc42528a548857090c12283ed1075)))) (q (q (ReplayFast.packedGroup 6 0x178c1f68243048a01a4326866f020e046401f80470116084c061816b0c55030e4e8875f0c72087c122804707da01a433783e3007e022c10982430c8619f43b287690e2a090421580c3021a0c5c32a41358d221e3a08cc1f5029a051c0898a65064e10b42bb87d0820f087c43b81f1022600fc21540f1875a2a62015c8d903e1002e102821f02b2081424185e307da0ec41d6842902b61f8a002c21f068e1294002839f0ebe224c2f287650ed21c5435c86390482090c122800b06160d2432a83870a721a5c260800f13ba01a2005c5e50c96090412182450fc624842968364800b12943b487150ebe224c2f286390eca238c325868d0482090c122821f0766002c007811902a6041c015803f0d2e01a4317864d01e219bc371863b0d0e10d404580050606084c29381cd0ade05ac09a81568057090c122823b0fc61e0401587d8820f090c122823b075a01b43f18781005714b429380690c5e1f7c32c86d5020e01243eb831100550ece25287690e2a1d7c44985e5043e1d9432583b30f861ac4006804703ea044c08e86d30d2e01a2369c6e90d9a2994142832a8d6317941208243048a14e634b86b10fa10ece1d985388d2f14b43e8453987620eb44f4852d0fc512964e883ad0f850d1e1218245043e081424183470eca1d7c3b4864b0c72224c38a873d10ee07c453c85e50226011401d87e30fba2484296852700d227a43ef8a55074e12a451783590b750d1e10284830486087c4e885c507620eb41cf87e309b213bc4f486450a5a1a642f287730ee2192c35980bb90ee14e451940338096087c2e08003062a00cc310834707be0f8c1f783e90d2e11fc36984a501761d943af864b0c7207c450882108da7080432b447f840a120c1f1847e8d2f09043d987b10d070dac51b8351138a0f1c21cc04d04ee0cda1a3c315043e0d1c538865f0bd21dcc3b887450c961d843be89d106ee0e6419a803903ea04742dd84b30f6d0d1e1028a710cbe1a0a019c04b000600cc1a384388cf70004016815302e519c60a3857689c71fc43f682890e8e211a21cc3e907be1dfc51b87c4885f126c2dd434787de0f8c30d821f040a120c3e8842f068e1d943af864b0c7207c443b8a790422083c01d8113011619cc34b88930bce14bc2908172885f081410f842f02b327443b2864b03e2056443b442f8bc6081424183ed076210a40adc06913d208240e684ef0d5222642ba41598076044c2154033809600cc0ac87710ec219ea0acc15b0bca14b42f48243048a248402580330006056412b8315043e10bc3b2875f0ed2192c31c86b90e2a19c43e383658c8601a437d86930db20d9404980f086cb10d421982ff06ca0c3c1538386885f27444ea875307620bf627789e882b7000c30d87d082b3186c10f820509061f440ac82050e9e17a42f289210a5a149c4fd8243048a081424188a90c9629e44e58909073e02664e88937086100ce001861b04ae012c10f89e300661dcc3b887750eee1c8c32588e30e5a1d8435988990e2a27444ea85c507320ec404c821f0b8a139c27789d107620e644ea837d062a056c05d821109c60cd401c81f5029a05140a3811313ca149c245857705fa10bc32086d30c562a0c149415b843e171427789d107320ec44ea82450486056c0c38335139600e40f881f5029a051c2bb852d1101056e1218245043e056c19a803903e207d40a389cb029a15dc29685270871056e1ac862902b502663c78377066a00e40a981f103ea19140a68145023a1ce440b84f5122a16ec254881e806717a412182450bca186c12b87d1124214b4019818711021d943af87690c9618e438a8243048a0c5410f80690c921a4c37c8a21076628ac049c00b0132024c0fa8a338426044c0b94a218c921be418a80f1144228ae1b2843294430e641d883350072054c3144881843e2202019c61b0fa217a42f2852d0a4e2884471864b0e461474121824508720d641bb85b30f16190c3318493051e00ca21cc3150b76126c0348a2b0d9a003450e87cb023a10e2515c5bb0936090c1228315043e01a431786590daa28743e5811d09ce07d4233859d005528862f2852d0bd2090c122821f0eca22064e889d51101286625487ca93c7012c10f82050906278c0acc7730ee2192c3b081f113a200ec0ac49e38096000c30d837d0bca1f44293852d124208143a785e913f6278a50ac4a90b7527ee1ac89e58b7628743e549e39152192c484c20510ee044c53c821f03e2090c122848300d2272c1048a55076228ac35b48a9848609141028483043e1d944e888818b8a19241d884ef0c79086e101888080971e5c001804b04361f4a398c3090685086e308860d04361cc43d68241042e08040e882590d821afc35e864b0d66224c0f881ef14f208442f485e7065a025408980c707c614bc43cc52114aa20e2398c7e310021ef445483e306160e6c12082170ee2278c35986c9102e083c484838702d2209414f84ff09a1086e1be821b0e621dcc3b887790d6618dc43c89df93d61eb24edc05f06e601f2358c8390c861bb433e86b090f3192c3f187bd0482085c1008a5d03e207bc108802d022629a453d473186fa1cc453583ef0f5a090410b820103a2179c12c852f0a421b0435f864b0d6629e40f881ef0422083c0168095022621e2398c7bd0f1e09042f488d307be1a4653e87f28437) (q (ReplayFast.packedGroup 6 0x24840178205048609141b2821f0212139c3b2872309460474233859d1296192c0fa875f0d7218e441c814d0cb21b6403381cb057a0e2a0a6c72309460474233894b0c9607d441c86cd021e00f418e800f0505012e1218365043e27442e2830309da139c26c804b07520b94322863d0a5a1a642f2842f02121dcc3b8872d0d6604bc0b98213028b0224311404b843e171427384d909da0c0c4e8802f048609140a683b7068e012c31686450ce61a6429685e50eea22643b886b30ee61cb41b2842f021204bc0b98213011600fc0fa8145028e122c16a8576829b0d9421381d5013e025c21781090a4e17943b987710c961cb435981f5025e084c16c8147028a05341b2852d0bca1dcc3ba872d113215dc16a848b021316e42dd861d148d00be1218245043e00bc3b2875f0c9618e4449887703e229e42f28921022614b441c869302e6084c0168626805f087c2e284d909da2744181810913d21904322852d0d3217943b987710c9621dc0f88113005e18aa0aac21f13a2171418184d9021213b41218347009614b405d8a3b0bc904261218245063e025c35486a30c6618e444982130bca14b42b6856b05b2044c08481548987087c2ba85e90ee61dc43b086b313a2171403582110cde0804261466f812e0afc320864b043e21dc0f88113005a18aa2bac24109871a443de43a787ee0fd410f89d106060dfc1d383a9042218a434d88390ef2130225ec21f1512250c51f84c088d3087c31c88930422130419680c7150908764f4821d029a19c2006c66f001a0ae4195803f14aa022c086821282a315c40a885748857083c25e85e6806300c452f415380960c242f289210a4e14b40a98383007e1d9450186f287072744181834682a701a410f815303ea044c08e834713a21d942308654868f0edc1da89e885cb0e9c1d489e885831d7c35c838683e71a6c3b541cb81120214024403380661e5a064c0fd089d0256101890a8067056421581f3012a20ac3df8241042e0804019409587be183c06480f306f20dd41b781cb012a1ec43eb8783042e08040d588cb0015072e1df85d70bb6264c0cd8233015202bc1c9845105ca0c1a0d5c241068d03ce30785b8812b0fec1fc83f10f66090410b8201068e1b0435f86bd0c961acc44981ef03e229e410884c10bce044c04a88788193109c3de821701920de41ba836f0f1e1f8c3f9800b07e203ca064c7bd0402085c120860f07be1a5c40083f507ee0fc43f980c90d461a9431c88930d7e083c10885e704b20e0c0d581cb0ca220e4261810d0581032630785b50402085c4ec881701921f8c00584688d2f0efc22785d70bb602bc343c19b046507ce0f987d285fb20e403482fc88ff0eec19a41f38c3a109c3e8869106f20dd41b7868711ea1a5c47d87830fae0474102804508fe07cc3f886a90e4a1a3234bc6870d220dd41bc861d07e21a5c10287890f021e1408e847f061223b43c689f108ae14da34bc6a10d621aa439286968d631ac43b987230d2d1ac629085e70f96047434681ef0e3e082c399886c8d4311fc3e746878d22109c47c861d07e223c43e3448389461a32215c1590856120c41583650f7d0f4e1e985da8907120c3d6836584020d92064c3cd0191120e30787bd0482085c10085e90ee6192c0f885b906f20dd4241442b82b21f443e9842b11ea19f434387730e46192c348837906ea1a5c40a878d0dae1f8234bc68d0f951a4630e85b88d1b04744a6468792421f3a33ec61d08fd10d644d8328885710ac30e865f0cfa16e41ba836f0fae10d43f887ef0616284a33ec65f085618742dc83750f9e1f3450983090f85197e30e8a0e88571874215463b8bca2484293881c8a731b7c180447f93fa0f4c23f403380660d1a29bc7250c9d1306121852f0bcd129628788b889071e3c02287e288ff27f4528822f845e0f4221ac8f10fd110b622d86f6843b0874540442b910e08c435d43b389ae11921b2c241068e287c2f440338d821afc35e864b0d66224c53c81ef042200cc1074347842e28c218bc4ad0b750bf629781c705f90c0e11084ef0b89050e4d284e7028621ca17ec9530bcd0976254847482d7081c077825c825f1174097848682b71a8419c415980061f520abc3c50669042e086810a826b192c0f84107848a090c32486df076a0edc4f484ef039a0c042ba40c3823a2a3408740bb8c8a1a6410f80ba8097087c35186ad11261dac2f289d10b8a14b41da83b705f9000e00187c880670cb4002c5e70226031c0d588390a420b02001c7970096087c0018033000a197c061861b020e0eb44e8875f0c72224c10885e9065a179c0638020820f041c32f87af0402237c2f4811991a604d2083c21f020e081432f87af08fe237c2f440c38cbe087c08c83ef07da030c1d689d10ebe224c2f380218ebe18e410781ab04221d9432580210c8620e434c867315260c34532808b02262a02061c0c302320fa409ac3df1531046610f85e90ee21d8435989d10b8a083c1d6806d09aa05a43f184d9108e1f82061c65f018611fc2f44107875a002c078c8d913a1030e1028483043e1dcc3b8864b0ec21acc005887714f227442e28211041e1f8c08983b109b219144a186990a6d001612080050f59002e102890a800b186c00283df07d2002c0788a9907be0f8c1f48135043e27443b2864b0ebe18e43b388990dd2) (ReplayFast.packedGroup 6 0x1a420a3c6e708650516328875e8287154c48b412f81a60402089c3690669043e2818501003104362ec85d708ea02dc473410986120d7402286eb0651041e2d082250402047406440f593461c843a040e98b52115c29b868c819708a4074825e8193192c0f740c7856a0a0a061c53708c902ee05980188147045c421409f8b4208ac27985c480cf139c2d08455093a16b429380a30bce1794065809f00ce121446388750e561cb415e87210ec21d0c43985c50ae202840c1863d05ae1922033c5270b5a028c2f3809f0bca127422a84e70b4202ec3a187410e461d8443984650b86171415e80a10306019a05dc5270b5a028c2f282df0bce027c065849d08aa139c2d085710c9218bc36f86d50176119439287670b860aec214830081770b7c15c829307d20c02051c527093a115427385a10ee61dc43ba87230e5a1d8444c887308ca26940a185c30b8a15cc0c182bd03460284314869f10c6074a033c62900cd027e293849d09ce06b40d289a50e5215ca049c1f111360c9a038c6071261019e16f80cb1071016609d8162809700ec0f840418c36299a01fc45b109100f607e807e806714fc24a402f84ee0d52010c3750b7100760f0858c801f00143cb400d820a05f40b9400580660564213802f0fa20034002837906ea0dbc524821f0f86003c00e87650ebe192c31c8893001608442f38783018e0fc4010401d843e274401f83a3076a0edc351800b0f060fec25e4005800a0804102801d043e00f408e84a309ce17143b2875f0e46192c31c889308ce0844260832d018e030c41c403d800a0804102801d043e00f43b2875f0c72224c10782110982179c19680c70a42149c0108839061619540868460807b00141008205003a0f7c10f842713a2171418183b5076e136400886290c7a1b8c03383fb07f20c2441c852f038e13043b987710eea19543598899041e04bc32384a10095007610f8427007a1dc426085e7065a007408e84a309ce17143b2875f0e46192c31c846703ea083c108810d018e00b441d401d8a4e054c00e8108807b087c3b086b313a2171418183a7042213b400fc09703a900760aa8a7f0b75001601e821f003a001401e803f0d7a1a8c0d5801e807f27441d18468803f00f44e883b70e9e0ed410f85c509aa0e8c43b8111097a031c108869b0ef2179c3488a8e803b007400f83f5151100f610f8427007a00fc002c7650ebe192c31c889310ee29e41078005042100fe1d3820c807b0fd419688e5041900363e8802f084e00341bc837514921f0c007803d0d5a1dac1c1403d8486091410f887703e2044c01f883a801f0fe447c400d805e1f4401e821f00b21d94325875f112618e43b388990ed201c410282410486109c0a9800f09da13bc26c8041001a0fd403489e90d26011c049808501450036213807100b21d943b388990ebe18e4449800f09de13b432582050bc60f7c04f83f9001a087204fc24100cf054c3488a350f6101061ef83990746019c020400f8dd208142f18243048a054416b81070c921b7c37c800d07e20c2c18082b906ce0c8a006c245048618bc385864d043e178c08380690dd20ff41848655001e0ae4006832b08be0712007c243048a192429c400d801e0032038c5e30486087c02c87650ece1d7c32588990c72224c4f0887703e229e4089803f00e2052c27684d913d20fd405d40718486091416b883a80b30f7c10f89d10b8a0e641d184d90d22010612087bb0e221eca01ec7d1005e01042f1821f00b2047425184e70b8a26a43b287670ebe0734391864b1132224c233894b03ea054416b82b900d218a401e810e80b3090410285e307be087c0a9814d085e03243b287670c96226403883f1013e11fc1dd803903ea051c2bb82fb00b2187422540c9848205341ef89d107320164033c61d019101661208a290f6d010601785e30482090c12287d107be087c213874f029a019c3b2864b10ee07c401c847f013e0fd41f880690c92190c33c86f90cc601c4104804109da03d40a2805880e31a4432b40598cd200ec02c836300e105160a781491351027e34887b280cf09040a6824307be087c21389d10b8a0c0c1cc84d509da1364033809107520c7c04f809b012e1a8c35586390cd6084c0a283f900d21a4c0b9810d0ca20cfc1a0833300de054c0aa82890f6d055630e89f882a71a443be414d8d221eba0a2c14512d628dc026414589c61fa2033c1d507ea27a2018c6b50ee610aa017c21f005e0d641bc837506de1f4403385e90ee61dc432588e30ec21acc4e885c50606083c10884ed09b2025c3168673028a08143c08783074600c20a2c21f012e191434c8877022605cc00d894307461f0a033ca49043e0d943a780670eca1d7c32588930bca149c084800b02a61e0a084c7dd0f5e197c3ef40678f8627441d18154805f087c21384c3005e17a43b987710c961d8435989d10b8a0c0c107821109da139c26c80970c5a1914314863d0ce61a6437080670746042409781731496006c32a864709420c0417e412f8c96044c08681f506321952084c01d003e19ec045406786ca025c31e872d084e04240ea84a10a4e04bc0a2404b860215da017c4c3009600bc3af88930bca14b410f87650c961c8c12182451072019c08e84a309ce030c233406780961d7c44985e50a4e0d94084402f8ebe224c2f2852d0a4e))) (q (ReplayFast.packedGroup 6 0xecc3ac89fc8767206441383b31055295e3ac85c494ab16b43e6475b8eb620ba3a6c74d0519294611287b68d13284c34488e09493037c06b8390947f07443db4a33848e2782235c5a908d528c63ac8a31103111fe2d0847e9463209c26b882a93cb17a42f389e30a4e27924dbc1bf036e13322d3c9b71032169c3f24a2f81be035c1c94a2b8ad62062053c0a7011d28864ee84b5142f01ec3e9407d93ba01ee2d28158809f01ec03e80ad009d284e40487b911821e2a508c7bd101a086c3c74a078fc60c243f94a038fc622fc3c749fd88ca170c4e2c9c50fb927ee39187cb0f4b25cc2d2846b0cb204743d249dd93ba26843fb463b92e61d643e887d5134218ec3b987230b4a27c623287ca93cb20241f487ee93c720b43f983e9101926862d689a091bb20ac41787f5104e20643f2880f09ae169c23288dd0bc525ce4b9881508b6204a4f0c6210b7127762d889a093b3237423249c5875a201a4dbc5a10b461f724d4c7eb0fae1fcc3f889a3875a11a24b2c3c712d5258e41083a30ff908e600a801704711aee03f89cd00110f4e30b83d30d75255e123827292a709e41ca47338aa217ea332c7330cc912ae2558494929b021450b44678b32164c08e84669297136411140f58906135c07a4905827a24124a3c21f0afa07cc10849438462129249bc39b0c49249e19b87550099246e4bf8915826e07fa486c441087a0cca485c2531213016c0ff4155808a05520c0c0610301241614c849891f70c1c22948e989ae24120d0c2490341239e2aa855300511b86157817685bb07444d4425b8d1e08440e2c3991521058e0b281630322079a0c0c55b0dc102fe18485af1251026e11286c10eca1dcc0e2825b10c625540c080bf01360b7246fc36b06a10cee252846f01660cea421c251108522e6298895712291ffe30887fe915307440b5489d8c8616a422a88bc8b0b15742fb444f8b0a113a425c2a11095226e17b80289103150c2a2802887870f1c1e1801881071904041864c88ff115c23f4879832e04a238dc5930e3521d62d2800e90930bc41cb8891071e2116055876e82ef134426581b902ed1a2e308868a863b186c18e48438aba17ea3b7c0d5011d1d3e1d185c28e8f037c375474588b613123a1c54d0be91cee20b80288e53253c472883e8e170dbc1a846ff827a125237dc6f70ee217b237cc93b0cad1bce20580288dd7100401446e7907e1b8e47289be8dc3157401446df86b60f8421846d786121b560a285c28da70e5c1c780ab011d1ad600983dc8d6312743e8406d80da1f6c1d187f88d4309e41cb838f01560b2c1ee414786c203bc0a3862480df0114101806e8d3f0944349441988321a5e2ab85f48d2715642fb468d837e158a33dc4d509961d6233cc1b102c919ce0de80288ce301841a9466f8b3a19ba002c1410009003e2f0800e8cc716b450946598976198a195c49d0655120e2d484828ac316b432c455f8abe009c2b0466f8b2a281a002c5e100090fee27383fa88bf168422f466b8b562272001c5e1000506962d581a4819316a406441098b56042210dc5ab0435198e2d0876e8bc716bc2f1442b88ae10aa17dc20105f5046e2d2811a82fb16840be432b8b420caa0e6c20103990c6e2d3831a8c4b16ac312400b8b56002a177c2f705dd196622d891a8caf16844b244298a6210a216cc5af05b107862d181e085bf16bc16f46478b5629ca321c5a913b105fe2a88498821705fc0854633836a05da317c4ad0fa1182630885d68bc70fa449045cd843e05522bec5a50ea5116630389f88207116408184668aef16bc1f48309075a0d0c4db85c28aeb115424341ab840606aa2b6c39b086515ae2d481588a7313ac31e452d89f2175a143c289050d14061db85c686cb07241b244ef89de073c2b9413f827e07fa271c03900ed07b602281ec8987168c3b987710dd21d8419185c304fe23a2260c11110e512f60bb84d2891712ac419447f89ba119a22fc4e708be1192234c4d90b46258a230c3ad128d117e39287670b85112e18789ff05b110ae26b84c4885316b42f343fd8d12083a1aec35d124d0fee2d089a887f30dac19943f5859e02dc00c43a98b421d3a1d3c13909290e2e014841b065b093c2fc41a78aba09342fb40bf8bce0cb405f81a710710e0e008873b09e9011e1ad85ab008e0da4373891e86d303b41d7843286cf02cc0264365839e212a1b1c6cb05090d1e1f885e4868306340bb433f8152023a195c4e710e50ca60c58176863f02c407f428187d210c208dc2250b99028e14080a2822b046c08a8844863b12dc2de43038c3a0082078c0f110ed0c062a885f685fb104c1a942fb842e1bfa172c3f90a750b7e18783f1068901be077806e85b30fc42f442d7861e0f841a242bb875a248a02cc4b100b10a0e17b84ca8183155c20a85fa817f02fc06085e8848b17ec2be85f88457017c1b888c4845316b40ac42238b4a08760e88225135108363b086be8413182412585f683cb168c1d185c683c30c2c1d18326839b088c53b41cb875a27420e3c6bf0ec225520e2c22504b106b625885ba835708942d28045075a07c4325876512a90696022835d0dd624320bec4e70b9905562d2802b0b8900f61bc803c82a7195438040e9894603a20a8c1b303c90276050809d123d053e0ed81c0829b100c2fc414b826e091c0ff414986de) (q (ReplayFast.packedGroup 6 0x288c3e984b5043e084c35d85b30bee14744e487650ece1d7c37488990c720aec55588e1152e08fc0b687d109b215c411189cb0f3d272643e89c91015084e51187d30e8e087c3e789c90eca1dac374863704262aac50188bf13fb06ac3bf49c9956a26ec55e474d8c0e2b6a272c9fb04f218c400e84e50e9a10fc1468015157510fe3ea84b5087e268a3a6c4e513fa09e44e480230e99272625a83ff09521f543e989dd10e9139613c8289139213924fec3df04fe126c3758ae115c628842d388dd09621f5441289dd151a1f441d987cf13fa1dc4105863f10da1f2a46ec49b144209fc53788dc95c7103c2098028944312a45104ae18dd609e414484e494df296c51881590b32281423287250ece15f24b2c2f70ac9139613f849b072a2a5406c883112ca16cc2728a6f09621d6256fc3ad0f9127c64f8876495bb157435749f18e4627c2546c9dd15a527ee54689fa948b104c1ce49fb84f212cc4fd828d002a29124fdc01d04f218c456e84ad096e12cc1ef827f093603641b585b3158627ea56ac95d02b127ee56a89a10fa627ec3b98ab095bb186c1ca8adb89ca20c2546c60d0bad1d363a6839493930dd406c444f904e1eec405878d131a2a344e4444d889e113256ac82f15aa08643e04ab19562179256cc11d0f3128be3f087bb101601bc3c646318dba28ba1d9c97315aa20941d985e512ba16b440e863110250ece3b987710e461d8452b83b295af13743e74ad5903620a4318882e8f4b20843d2881295a720942f2476d924214843b6486989b221a44dd4ad1844a1eb255ecabd0fc52b3e11289ba95471f241d687e08c6319643188912935326a441085b10fe926a64d485b1103e1f7c40e8aa308d10b7628f82dc8acf132c5508566959b08141d44421804e1082565ca9506692b2603387d0958f09e454a469186f21a42562c8130f46190c3dc4ac38bee105c20a88a29447288c3e24ac18dd21d944a087d2957f2a943fa4abd90560eb44064aa39546208255dc3950dba023a0a6c60502991b8e371868e91cb1a3c472894e9573149c4a74ab78fa62ad62e385c3131a136434787bc9567287c4a74a8b937e2a2c2f242bb904e1fc440582bb0fc12ac62f48a8d0a622abe12087b894ef20bc3e08a77107d120624087e69233253c48c4aad814a023a141c2ad05052a2e54587bc95571ebc3df87b505761ec2554c67303fd22fe3c08799145a1eba109c7db0fd622fc3c341a9842608440d48172954f2a944e844e58152139242ec85d14bd2a963f583ad0fad28fe51f87a095470eb44044aa1899606e42684a9f8ab2275a54ec4e70af929ae03387bc81b329ac4a980d906691bae20286ea953729ac4a98335082e029a54bc21f042524663e087b112321ed254ac38f01b20e523adc7f110162a3446940d981b2029a32bc81b105220bc3ad86310cad2a4e12087be951b09043dd4a8183ee171c32b898c904b209429385211039209640f853110490e761ce88de9407280c3f94a75872e02ac1ee426590ea1fda0fcc2af14fd007600e8265150209dc1448a7503f22a34547c43d087616e2546c4a901be10940138255144223c630888f083f312d425480df07be118c1cc840f07fe00a40fc8373048e291a544c7ab00161e4a523ca47150f29243e14a7394921f9a523c59b14e616b45234a7390221f9c3e081470f25291e3ef878b1012051c52343c18782006244dc00f0fcd18ee2d287d2887f16b450e42e9837e17d200ec265003a2a0406f838d087e226c41b41f78d1e1eda00ec26504ee126c53983bb078a0f0c53a8a8107be037c5438425004e0ba417b8255003a09fc0fb84990c752a1e132827714e60cbc0fc4a858fa61f4422f87ca803b186c00e4a7594ea2a06132827914ff1a241cb4a7384ca2936165828c83f307e41aa46898156035c04742658d120992517c395011e004c0bb468984f228bc21f802905de0e3a21fc1bf09950996344843f0bae09942ee4a33940e0c24519487d8b8e0eb43f089bb0fc51d1e2d285ab0fc910fe344824710fa29cc21f84a914d629343a38a208d1329cc13c86890bba0cfc1ca4689887e0a2453583df14e621f412a8279087e08ec13f84b3095212d434489dd0faa17a43bc86370fa21eb453dc9e70f2d28ce26c87f08d1308ec1ff8621146624c41ac839501021a2253cc92b0ac129de41484d9105929d620a887e94e709e45174a63842e0842344c6891347268c3f28a498b5605624d1c8750fce168c0ac46898d12257641785ad10411a262cd895d0b5a1a224aec7e7105220444d1882c887f298c524843f12a6175c05385b302ad10fe531887d087e25741818a6b07be292413f849b149a29bc258863b8c761f4a537c4e114db056452dc5a514d925764ae843f0606298a4aec43f10fa298c4ae836b00fb12dc256807d14b629b62d48818887f21f45318a4904aa29ac21f8a6f06ea29b2537c0270c4222ac212443f94c6292443e825514d606c40df802714de10fc536ca6d066910fe21f84410b1929be212896b14db029c4a9487d92a6035c535841510f91d663e987cb0f5a1d644b985a108ca1c943b3883e94d709e41c74127824e0672534c5af0f89298e13c8a2f0e9a254a52ec415071d237640c882708ae237252dc9dd02b1185630a858c80c7018c053807e93fb25cc2d387d50bd21dcc3b887230ec2) (ReplayFast.packedGroup 6 0x1f343e982450faa126c259844d0f4a1f2c1be85610b5a0a34050456191be0a3c3e785ad0b4213742988561118e1cac13f876107f20e642e147a58f9a12cc25b8245089a169c11487d48a6f0dbc2dc444d848a12dc259876d014e1f1429b87cc814f0eec4528375089a029c19a453793ba169c3e989730f961e5c3e787c3061214dc26e89328edb0dbc46286d786a209ec36b47598f9e14c43ea47438fc214c43f342458c060912309c5f50c2617e237cc50f0792175a309c6130d191b5e1c78845072d167e2d589e70c6e167a1fdc3ad0dad07260e4852b07f51b1e40687e30f7a01bc3c746b5933e177234ec0250556023c1cb41c58ec21acc4e881c511c1196601280230ac5182e305832c8c63116c328461385ea21222c0c711006a06720c5c19d0a06294c0c58846833b0abc388819d0dc115d622d88fc8a8b17e40df89848a7b0ab43a544fb859e0e3a053c0cf014d029627d80a48a772a8c41345018f861f141848650848b05f42fa898b0489139641f87b689830abc318426b8fa6063413541a38e5e22642958575034615ca232ca9506710a4e4f9829288531b1c21441d389ae22e44d9876d0ee6068c0e987230dd21a740818a4b0c49028e22a887301461192238c30913ed10fe42985cf03be09b21f6c4d715a622e43b687730256070c39184c102c10f06495846c877b1df455c878e8767184c48e42698b0209a446d42d38dca0d7215dc3c51206175c46d896d0152293a159c4fb0a8a275a152c7cd13661f3a146c7c507d21f22050c7cf0a6217940508a78844704dc014408387da0fbc4e182230c7a020c2f34283855e063a135c68f0f5909a60578450846f0b54242422d8a7627a42f44223938627a20c1c22d0a0101e624d827f125e01e2050c5e50ee218fc3b087730e461be423f8659122621ac15e818301420b6c11b82a48427047423f41f784561e7a0cec3970156043a0adc19d0786056a0f9c21f041d07662378078833b0f0c1c8418d8fa6062656f87c282fb10543a14151877a0f0205ac27b06ad029615685430995020e29e8648806b005c35a401d814a0b2c03c803501220f1c13c801d072e1dbc04185fb091e07fa041c079014a0b2c04883c704f200d41cb832f011e033c13b88df07760f141e184ad003a09fc0418847031a06243d24083895a12c425484e109ca28aa03cc079014a0b2c14680a5010600d41e58279072e1dbc25a808f0046007409f408384f201e401a80a505960074041814d14e9020e05282cb006a01e42388279010612d400e83970156023c00c83dd004a008c067856702f202d430e826f032609ca05ac1e9046a067203cc035014a0e6400e827f09360cbc1e3833107860f1405a85f9048a17ec303851d051209dc46f8279072e12e4040876f011e009401180cf0ac601e4423800702d206240c5816114b604ac3e981d902a211540f985b108be1fca0a8c81f0f7208940a8817c83e715d43958761128107660fb815183e62a5a05ac035014a0a2405a83c5078e0e6413f849b04f20e5c04780250ace25cc54240b5806a0294259827711be277425b83bb078a29b2048c4a90519020e259828c80fb06342684035810600d420883ff00fa02941ef82cb07320a3423184a9096a002421f83cb11da04bc4ed8a46810702941e283c306620f1c197803508220ffc03e838d0732007413f849b051209dc52283551542024425885b914b618840ec8009010609a403f80b502b216643e5845f0fa502d63d3882b102e1e3c08e820501e1024624d84b903ae16e43108a5b07be0ecc10a808384d6017c4b74035814a0f7c1658399003a09fc141814d082a105c01a83c50bfa17dc339828d073a1f1450e85b1010601440ff408394461f0c42e8922806b02941658759051a0294165801d050605343ac83dd016e02c405a80130122105c20a807d071a0e6413f849b095212d40048151144600a40cf8aa10fa61d1c1098223128201fc3b28767143a2b042d988990e6e0aec55585f70a3a00d42cd89a8806b116c10f87d10caa1364434857109de00d4262817105a60acc31580828eb30a0c20a8277082e1d6456e80288eb301f41418289014a0f0c1978417082a0e341cc827f093600a454f8a3112e6296c4af89f1156d0a0e05282cb05060f143ac828c939325e40ac48ed8c2223b23acc0a505060efc1e284a90e9b12d432bc9dd150d0e762d587c285070294165839d051a1d34052839d00fa0e6413f849b0eb212c41418a5b14de195c46ec7a909c20012141c74d014a0f0c197807d003a211c141818d0312109406987a584d627823acc74d014a0e7403e83df073227743b188370fa61f543e788250df21f2a3a6c39d014a0b2c1dd828c873b01f4052838d095212d41ce876309960a2446e439d951e029203ec0a5071a0b2c1cc801d04fe126c25984b7095a09dc14683c507761d3403e8413073a2a8452d8ad50cae25040ac87650b5a1c8c3d2474d8c062b0a03ec0a509660b2c14683bb078a01f2138c1070ec9029613c8271014a0e3a272c49b14dd11361ba844c84e317741ca86dd067d02964fd82790c6200742728415082e00a4052874c82a3181c13881510bed1d364a98831002a09fc24d828d153616cc2c28adb0eb1029620a84170052067c4a98831014a0244040814d04f22a54208827f05121d34111c49b0e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x16b40f580830f0d07ae37685ad075a25043b3875f0ed21dac39b88930e2a18dc0f58ab1089e0fbc22d85311126179c328824310721b645328171056d1bb63e0882f0eda2042318c61d0b6d0c4618886228b030b843ea44c3859611ca0aac7d30f8a055405080810b6e187430380410b760d643a387d50f9a1f0c050858105ca0e6438842e5861227744e884c30eca279417286e90caa01a4323845d0c4d16064ee88250f9e116c146442d8a6210b43b885e682ab05543e9417782ee1bb20aac7ad0dde02842c081550c6216ec2db84470e211ca61bc85ba8c63087c4ee87470e8620743188a07090228cc3d287288c6320743188825129e16ec3b9877106f2192c21680950f192076411881d103e2094424463194ee20a4318875e8e871f7c3f387e30fc21d0c424c4d90e511bbe2c08605038905560aa85808ddb13dc239847504f2243a1d5c21706120d6c07780450406086c04a83ab047e08f435186ab0d4a1bbc38a86bf132a097c41c81cf0dd916063e985810f9905de27b847308ea09e409181768b031f2404087c30b02168c1d689410eca1f142d883091091217630185b69093195422d87ce8e9b09e4550832909a109163b2875f11260914240882908b61952041c21f0f6a020c408469b8fb61f5c3d787e70f0209044648a1f11a5020604087d28b7f187421fc3790b7d02063e6843f0102071430288488a03281c033848089e70dbc2da444983c6059c43c812904ea066422440838482020a21fc08102ab028430c85b6803f01ac00f821081030204190815485c3181c2db41558fa60b8421f856106e61f443e1874d100e05543da41ab8fbe20243dc81ab0f1505563c3821f09ce080c0aa44f1918e1f3221fc7cd0a020b8604086030bf205f443f413594b21dca040c0810f99026e05088a48103020442e40838406011409a809a81031f2445c82e1010220843ef87b9035629f43c5408185c222e4040895d0b5a020a040c2e11172028404087e5105e1efc549821b114a1e42040c2e111720204041c7e70f8206ac53e879281030b8445c885f014202042dd85a7075a0dcc21f40818b4e1f743d782410722020447089470d661a6c27884f30ee21dac04189be91fb0c244ff89be91730284441485f90be1f22452c3730b75217e170856105c20dcc0e2861b0732169c21f42e1838a186c170476d83561e4a21fc43f0e9a22e4417474d93fa1eb2342ca550fa910fe3f287e70f021ebc4a0820d11910b864ee85a70fa61b5c3ea41c58b6e028605081c5133a0f142d98335158e0cca0e2c0a1038a0b842fe899a85c310fc0e280a10bfa26640ec82e088d71f5c3f587b104361e0a21fc1c5087e02842fe899b014217f42fc8253096e259c235868d05e229fa235c1bf109910fe21f84b888a328443f1443f814207142fe85f910be21fa1c9c5b900ee0dea0e2c0a1038a0e4c30783bf123a175c25280a907210e4e05081c503b21d342b085b31332266c170c8530baa065c23c4269815202bc1c98451055a0c1a0e2c0a104d2071417080a108d60cf453e85610b66266c21f86848eb71edc40d87dd100e1e24120821a8d0b1f542b5864d8fbe184e404878b0b3f1ee4557821a8ad716b429384710a831f24244ca710efe086c3d644718fb61ebc54c894f143e232221fc85307960f2447688a103be10fc13a824901fd11ae3e582e10f9a27743ea83b38b52149c3e18455051b1f14146847085c3071425b87d084d3183c1df899a838b1f340e2876d04d2206c2d6813284d315ac2d687d4838b028425c860d038a0ecc1df82690bad07164ee89c8829b1e5c17d87ac8267206c4bc800281431f343e9813303b2053405082e1064212d43e88797043e16940e2823b0bf216cc1998337073200e44a087650c9607c410087ac838b071435f89e70f590536050813305c2184c25a84890fa60c8430285f50a3a053411d874709361f442a0859f0b6211aa2cfc64d0f3511ae24d846b0f2e126c32683090f5a1f3c22d859e8c9b1ec44a587f088d726c423545418c0a1502244c7d3014204cc25a82e10642126c3ad858102650b86170868305c204cc25a80a10eda1f542d689a285c31f4c0508133096a05ce4ee88750fa904ce05081330c262292099c7d30f9623f445280a10972296c3e28321093600fe2d884e708aa05043a987650ece1d7c391872d034618e41958117023e1954188862b0c4e1a5434281330912121c01f82e102e61eb4326823f03e523f605087d0918f16c43e246138c2615842d985f90d3e10644c240f1823a080407845018f96296c3e285b10fa2139c22a87530a021d7a462c7e5105e203c45cc7910f7e2a4c10d48a581422172434c2cf0a3521763e9884982121f52423c7710c7e15d2422c7170d3a0a723d3c6590bf51e96412851f105115062a085f887770eec1ba83328c2715842d986128eb71f443e7851f09b21f0c3cb87ad0b4608722a0c5f50ab2155c4c2446b8f3208743d7424f8c0e17e42fa824d049e2132190c60711d5042656487ca814f081408440a18f9a02842a087d50fa6028419080a70b5a1d6a190c4b30f961e9425985a708aa1db42d684b709361e5c3e185010e3e1d7c351821f023a27440fa832108d51e962d680a10eb7150425b84b314d91b5e3d68189051a1b8a2b0c6d706a5113625987ca848b1d6c29889188143) (q (ReplayFast.packedGroup 6 0x27c1da84e7045a20b2107c17d0f861d1c4ee820f05261134122429380821fb2122c9dd06121bdc3b887cb0faa05dc152420f8f8a0c2432886f70ebe1dc44e88183013e0ed411687d483a7112418e417d8e8e2774213837d003e05f43fb87b10fea1b8c1208217076a0edc4df87730ee2192c32a87610d660c3418c806b041e07d432081050c5505f618489dd0dee1dc43d689bf0fa9040e3db80950f11007e3a387af0fce1f9410b86e304821b9c4df82bf0ee21d84359801e813301bc08187cd01320a4c2ca859908aa05f404c81d307be09143fb87f30fea149c49d8aa6848b16640be80990b2a11540e981590f861f2c25a87d30f92288c3ea83ad05c9074e3e584b302b2186c0f189c7084a037c4dc4133896605da04cc17d0842116c22a85990b2a0f7c099876302b202642c787ed0fe21fd425a84ff07de0ca4266409982fa16542cc813302b2116c22a809903a612d409a87ce83a7206c0e9881681331f0c1ef8098826705f422d84550b321654122810d12e604cc25b82ea848b1f0c0ac84b708da05dc12288270396202a236c8190dae206a149c8f10d1625ca0bec417082a05f42fe845b00520b5414987ce85ab11543e5429389fe15644db85f682fb1f0c1ef87c501331f4c22a87c90b3a16642ca835b075a250404c87650dd2238c33783428207040c3e6414d8ee226fa081c06f07be05340be85ff13ba19943fb87d70fe6149c2d585e513ee1dcc3b88775061a1c8c396876111322a9c3fa88f111da1fb447984d5134a11b42b8810305aa0a4a332c7c3061216ac2ff89dd02fa199434586550ee627741ef8ad30fa917fe20a84170c0e092c2dc80290bee19cc0d981ff04e601cc3ae424d849a1a4a0bec61b0cd227740be85fe8ccb19943e946698a1a19a43a386858c3626240ac4669882a17fe20b80290b1b0934135414d918e0532135c6030a9e17da0a6c06f029a1f0c1ef826b0f8a16ac18487d513fe2a2a135c06f0f8609ac1ef8415082e1f142d58a230fa617f4184802904a217dc33981ff00a21bdc3788a5e860b232c321414d80de1f0c2d5826b07be05340ac86470b561efc3fa88fd105d0536135814d021a1f4a0a6c06f04d61f4c323826b082a105c3e987cb0c0605341e483cb10a60c1446d85ff0326228c2c6414d8bae13540a6410d89660432323c60d1311028e32380a284d71f0c3e285a50b820c24328875f04d5163e2e08abf0fee1b8c3d842c98b160b242c746658612113c3e446578ee2253a326c52713ed185e275811f10e5182e2f0860a8aef168c2bb45318ad214c220dc551060223442fa841b0c990f4e30b83d311fe2282326c1bb093200a40db861f84f6134a309c5ab0db50a362d5828c814716a405144498c3e11221fdc5a307f5182e4ee89e4885b16b421645e78bc22a32225c5af0895072624e81c8834712740d1406381aa018a2eac55d12090ebe25188e8808f0ebc023432588ba0c9204ac5ab0129060e2d2818286630cc4563433b8baa0cea2cfc5a30e9d16461cd86de8ad7177c51342b380260aca2b0c40d0c1514c623e87a483f307e43884509861624da243c3c50665033e0678aac88e317844d043f583360fd2235c6290c7a20e41928622889f16ac1d6808087df13fc23a43eb87d6039e0738432864b14ac098c131090d09a62948838813700b40d44081828a2502037c09b01020fbc0378269064a15841b9868b0c9a0fbc040806f0d1609a4192856106e6026c228833d0ad50ef63bc863707671f243d688c90efd09a6345860f077e24742eb899304d2141a192c3ef010201bc192809b014204d44ee87d10f9a074e1d987ca826b13fc239874d08e9026e19287d480df01bc04d8081038a0fbc19286110faa20944ee81350f5a2a44120894f1476298a05ac5750f9d01be09a8081038a183c308832507de02840e9833d07220e3c14f80b500a21dbc05485dd09aa16ec1ac806f104a113c1de85ad0c250ef62288825077a11ac2cf880888d729c42f387730ee219a431f8575145d0ef63c5878d108e0ef2227c7df0b5a11c2037c7e710461e4c41487c1102220b42ba866500dd0eae120846a83a70714040860f01420dec2dd4135838a02042e788530c1e0c94050813503a629f4227865683a704d40e280810b9e214c1cc860f0c220fbc19280a103a60cf423a81110246142441283ab149211c2284c7e70f261f044088a730406166c33541d393ba1a6c2d5844f02b104d604081c50c1e0c941f7897312f204d453e89dd0faa209414687c2826b02040e2860f064a10a41928081038a183c308885302f60e641f78141026a0cf43ea882503a60eae2d6864c83a725e423887ad042e253c3b9864b012a1dfa09ac9dd0eb625e434d83ab104a11444bc8973026a1ed43be87bb0f620fa43dc849d03a504d6120894f026a11aa228c7bd048211421d5c7f70f261f0440883ab1059113e091847488531a144e442eb8c1a14b41df82ea821b183408643ef810218340e242eb87920f2c42988db0bb2064c1758590864b02042fe81c4856f085c32886a30129043637c85090219090e0f581ab01061f6c3d787810fc2087c12080ef085107ae37687e682ab1f44250879681031f4c0aa8081014216ec1b98359067a1f0c47c83ad0e8e274410f87650dd2192c3bf804503ea0c94088827f08ed020e37687470356) (ReplayFast.packedGroup 6 0x10541c6829d05cd023e04c86030bfa144c04783770b76007419980a1082a0e3414e827c811f026415585fd0c061eb4083810d1462023c14f87cd10c61d9c39b80b50fa1023e04c8603071e0e5c1e386890f4e023a086c415082e17cc014813709f1041e518810d10c6041c3b241c186ee2732086ca5b14a20432080c723065502b608080ad01620cd20bac0290ce60bea060c17503ae070201fc5a1007d026604c869f038a17e4060873a838b1a7c12981c5109a17d20e2c25310b1026604c84150389026628080990ac61cec2fa40998a02261404c85f88a1b2a042e485a114a114064c089f9004606fc33985f9082213e63ae81fe89db1054467402b8b4a00aa250c51300390aae19684a1082a0aac36944a188b20cb43038321049610442fb875d15511216125813e865b181c20b832c88db15541d344538aa614f2228c60f0b690b96172827b05d902460378091003911362aa84d2852f156c14b8492889301143bf443f8c3604b2166c2f305ee124a048c2cd012106e6212829905d906d60da81b9092903d607a881888531d9437487c506ba1dfa202c7e5101e0d6c3fa4307860e1f3a0ddc2ed0376219c24a4401837e15921f6c29710790ede30888b6876b1f143e487d10bc61f3a1d8c497092606f42b243618f9e0c363ea83078a421f4217fc4d70f9d0bb624b867309250b9617882ed09250b7624a82f5092d041e083879680f3186425b843e80df01e400f83ff00dd06660cc87908567128449241d38c3212dc0e9843f000d090e30c8988844712cc30c843e83d7052c428847283331e2c3c780670f1105f60be87b8829711dc0cc8472821b28c416e881680f3007c03c841100dd01e603c814b003e186c498806f0826103c086414b803e01bc03c81eb05ca1844209840f0b7216dc1a5814b097107ae03c88f1003e01bc209840f03d61f5452a89a283d727341a5814b829600a2099c04503e9043601480af83ba091c0574083859e146203cc079003e0df4099810d010612dc45282430b75043608680790c8e10a2099c10d003e01bc209840f00f204cc111801f00120c340f58a5514d9088e209840f096e088c2dd41338c1a14b4429838d056600a2086c01f00f20df4259810d02660c1c041c74715aa007c1be8009061a07ac041821b05fd0c361b9830c860f22944e6824386b22314041c08304861ebc101878084ab169c2e385c50a7613744e2421b8f860d843bf41ab8fb61ed43c38217012901e600f825506e6086c03c8747035607aa12ac07913c106ae56a82290355086e03c8621127a0b9203cc30700f2007c03783df04aa0dcc10d4255860e002403c806f07be007c186821b8faa095410d82ff8fb616ac17f42558f5e16ac12a421b8f86086c2d683bd15a50c3602f804e860f01e400f806f0826103c1ef830d06e60d2c00383b1093612d418343b1805204dc33c81fe861b01e400f806f07be27342dd89730faa126c41287cd0b5a2b4c3b9872d090a0a3c1aa805f060f001c3ea87cd0b5a25e43ad845107da1f3a17fc2291011095611487b880f3007c17f8429003e01bc209840f00f2088e1a5822303fe09540db81bf030501e600f82ff00de0f7c57185bb060e25e43ad87d508a20ec403c830d0f9101e603c87de876301e43dc430d843601e62d6807884372abc10d878a80f3126c29384550bca1dcc391872d00f212141478716860f017c48a8355036e06fc30f42ff80de103c27f81350ace07641c6847910aa065c2c440f5904e1efc41580f50f5105560aa87cc85f706cc0b240ff91322492057c27304da02bc07f402b8056171a175c61b13110b7640987b70f42206440a84a105b90b963e982a58faa042608487cc85270054009851884cb11e400e8474848b0894516422d8fa212cc42e420f8c0626220cfc57312b2097a08dc4ed05fe0ec42b88515023503ae075843283070abc269417d94d61eda0a7c6e9064d026620b8415013104ae128826a813300a443f826a803f01bc04c812b0806007c3e6859508aa1f540a782d50c3a27740bbc93d001d053e02087ca803f100c4ee840107be007c1df860f123a175c10a819b132608cc057814f02ee1f7c41187b915161dcc32580950f160de447d417788b60b5427f87ce829f04342968972803f165420189dd0802101421383df06fa007c0a7802910461ee4410819f155e1b8c37385e9076a0edc3b887610d6601ac0f986450d32042a0a7c3df080627742ca840108aa116c0a787d5001e1f2c25a87d313ba2a2c3b887610ea6135423982790ace1f3a0a7c7cb096605dc3e7412b8f9a01bc04c840313ba100420283df02fa060c478868b0a1a25e42af87c30f8a0c243e8864f0dee14c439787370ee21f3c3ea80290f9603a443685ed134a1e5c0b4823b0256053a0c1c60f077e175c2ed819b042a264c11980af03061f0c183845306f2083c3fb87b10fe61e0c2938095115e241a107c5ab0489060e30783bf0bae13544ee810d09f225e40c187c506121bdc3b887ad0faa1d6412085ec83071ebc3ee82fb13121e620bec06f01321f4c202840108060f7c0be87c30e8e27741078183045a09143f684b504c909164ee8244845b18744ee85bf045a16f422180070052076c13981bb02c9091618487d10c9a1f52116c21f001e120445e8a888307140432886f70ebe1dc44e881830afa))) (q (ReplayFast.packedGroup 6 0x5e4014420d892a0b742b2414380520b940a140ab827612bc01940a591760ab4207838f0156154c4e0818f014a141c43441db8fea076c3c1879b12aa083412243978c66134a1c5c38f0dba11040dc436d878611921a7c4ad0962003a19bc4b505c10cd6014840b0d2d0cc61b78450865b1ecc3ce86430ff50c26303824d08320e2a17fc5a109ce26d211fc2ff0f95039628f82b2819b13fc4d3404b87360c2c335403b810e039411f83f300aa0cc40664037861e0224029803b009600dc35542bd8b5e0b7c1f886768553092c0ff42838b7216ec25b8620835f273c0d78160831b1eb418a84270efe0a0c01a85fd0f8e1f4c0c6850911ae255214bc34f01ba0bb2141c4890fa904564cf81148087010c19342358532122a10ec2a30a66131203ec3f5016e11e4165827900fa00620ebc1d70775079e1f187d483b71fac3fa839f0fd107661f488d3110a1cc2097c481006a041e09781070fad04be08389aa81b7186427940d5896e16ea047c36b0b7622ac30786110bfa0dac047805f146e035401782f30eaa121c097842313b6036c0af81fe811f0dac49381db06d612d413c8157096200bc030827f1156126c30786110bfa07641ef848d0846009c0f383350b9e20dc3ea8235043a1e2c3c4878f011e1e3211ac7bb0f721edc3de808f8b5a16a4047421d904a08742d683bd1561079e003804d0026079c09481fb02c1087655788090bd6287c460415782ae0f14382402f86d600ba0f4c0dd03b709dc46f41d9896e183451c41c789d214e20d3c37508a1032608e80c881d70e84075406d80da200c407839b0fc9062e10d87c882cb17cc48d413981ba048e20f80350849045616783d881c3041c0708326820f0c2c18487e881e304e40ed816481c301b41cd880281ab0db441a40b5844a07440e38258811f115c26b89d9124100d601a84030c0a17d4047806f09da1512058c7ad043a1e5a050c4fd0ea2162a046c5590169020e26f8114806b023c07881a700de00d4046808305050236078808f00de00d40508337034e0a0c15689c109f6114a01ac0b101e2023c03780a1006a020e047806f09520a5a01ac1a70052023c0378337016212a40f580f1071e0e5c01a8083011a130c00c40b1811e01bc07881e901620af41d340b183d203c405882530bf102c61e385f10c0607a41968337011e01bc0d380f10d4202c41cc83910dba09ec08340b1811e0cdc07886a10a3a288c0f4832d0b4e01bc0d387ad01aa041c1cb8391053e0aa40c583dd0cce02c4070805100b60dec363818b0e8216ec518849b0962048c0ec41078a26023411a827d0552006408383e7896220ca06ac1e9011e01bc078849114c203540ff43c783d203c41d3c2530bf50e36467802883d3023c0d3833700de03c43508166820f07a4083433781e217f42fc8253011e01bc07885fd119e069c01443318d66298a164c03510d21b8215ec18105322242149c7db0f5e23043c04283930a1cca12dc29104b5073e0e784db0ae508f610b823d02de0ff44f3426b827612aa12dc3e70e6106c6077877e834f023c03780f11085060e10c825a827b09ec369412789520bb2078c85b01e2023c0378127060217f41358559027a125425482af05060af45508869157505e6258846c824f15640db818281e3023c078806f0c0e069a08ac4a3022a11fa078c415011e03c42a7806f04d6180c25681b1059103c6149808f00de05e407885fd024d03c63e587ad0f2e063407887d28527023c037855d082e105425489f5037609dc2c282e508e6052c2fe829301062aea0bcc4b102f10bee2ed82fb0bad035e06b8a608657080c2e64317902e201c3c487a1147e1c243db42bd802a0abc3a542b9857a0ae421841df83be1a9a03bc00900ed0bee4cf868685570cfc35a883083d709e4239829303d5076641587a9124a1efa0ebc46f0039062e51887610c7e062c52b898d10d613920c5c82b104e10ac40c41798aba0e9a0b3c3ed0051058e1e283388133190c44a8482811f023c04c84110532237a095c27b0925048e47a850d0ece226439b89250f9e21ac3d0410d8c0604b2050c54710c9026604780990aa20abc48b818f0d3e04ac1e185fd050e119204cc08f0132001c05084a90b6e0a24092810d0245028604780a104f20cc40b3832f071e1b7452e816304ee0bb20b3c3170b76055c25040a1811e026400389270142105420b81630b6e17bc37f802882c7105c20a85b30052049e12885848143023c1558843014216dc2fe86030a2603040f48235020e056a04cc08f06ee285404c410782f2049a060c13b02c5028604785b309da15142fa4099811e0aac1bb89f9062e06b42dd85fd1462144c00e833700721f4c3d6879704021732047c08f08221a0a047c0990bfa1f4c050808f013203042f7871c81830a240c540a1811e02642fe8603014210542f7829d050e1c5a050c0990c06028404740b584a217ea050c0b5014216ec060832f0e21030605a815b00262112050c4b9021a028205ac0990c060ddc2dd84b90142105420b85f30bde0abc0148acb026e03041e1408f811e026405a82ab02ce041c2d9810d05120492083c7ad044a27342dd81d9020e080c0e2c2010ef5059e04780b50142059c0a5815a82cf0a24047412382b6048c0b3819508f5041e1998337073200e401540b586ee16ec0ec83330142) (q (ReplayFast.packedGroup 6 0x1bac1dd806f095206d4226417f831e05fa0dcc3d7094900f6004803c833704d4027419586e60a6441a40df81be06ea0c8c22512aa236438d413d86e62734037815b027a029412241678d961b3c324862300220f94189834881ab0dac06a413d809e04f41ee82f8827b0094095c0d701a1033e25880ce81af0ddc0d6402580de12c446a8025025601bc09e854b01ae15220adc37300ba0bf206bc4b1006a04ec48488331322035a09ec025025601bc258804f006a22dc3948620804b04ac175806f096216fc03784b1006a04ec01282dd037212c409d813d092d04ae03780d18962001c067c05912020644094402591aa0094011856481530dec0d640638fce20443fb86fd105d013e17c80a9009e0efc031815b08d902a602783bf00c618441e488a110a623b40ca827504da034418f4063809e0f24429815b00de018c47888ed0c222284526819504ea09b407c824702cd018e02783bf0796214c05f815b00de00d40cd806309521444239827707620b3434e40638f861f3c3ea839d14d2018c3de881713c6281c4df845713fd018e3e5852108ae0a32027c0a90806056c0378035009e002445b84b1027606b41f382dd04f60e2a027c15b00de00d402785b70b76018c1c782cd0715018e05f812a809f02fc0ad806f0152066c254809107da013c2d985db05f6228411888611575013e02781390722033c031419b80de0dcc20a816380be002402740a982c62aec0ad806f0336058c25483950dba0e3c05483a7059a266414c860f0245066e05f81630336267c4b885dc83372aec0b1c0bf02b601bc01a812b0336056c03784a909620ff44768162833702fc0ad806f006a0b1409584b10952145c0cd85db0c1e18440b1c15b006a1d6c3ea854108f104ae0b1812a84670a64249416385e2159401182e482b702fc01a83c5133a183c155848707f2058c1bb85b3152a0a7c11985dd09aa0d34288815b07be10844b2812b0faa20942f387710c7e1f3c3a287cc869b0f141558163090e0ddc05f834c84670aac243837702c626742d98611017e1744119847b078a0d32119c0b3032e08ca155c289078a254c05f82790dba0aac1c7434d809a0d9c35a42f9806a1f52064c20110820894064876482fb05f43df42ef8d7e27aa0ccc1990f250b1e1128094838b0b1c0e2877c858f0814101879485770e743f387df0b5a226a159c2b30f2d098e460826193ce1dea08ac11505f5063604787c3096a0cc43e480b7096a22940c6893c84931e2c3fe8937101108be151884a84531f042d787b084170c044b080df05de048a05fc495116602fa0dfc7ab0b5208a20cfc5a90ce903ee25687cc817f1f0c24a89110c1a03ec2ec85d7045e1834488849501f6175c2dc8315057612b425b80bf126202bc2188861058e067c09f834b00c20d34014831f05f215fc139419f88562444244860d017e24c40cf8315092a12b43ea82bb01f629541ce8249037e22044b986750c6a1f240a7c77f0a121f1a07dc50b0b06228446140bf85760c5424a860d0b72067c4888805083a0dec0a780fb00e6016c1058029017e06fc2858583114209d205fc60d092a2444256819f0b720d6418a839d085609bc13988a10b0e160c43084cb05f225cc3ea828f017e1f1207dc14f092a0c5415d8911095a12dc30680fb0bae10c40df82c7027e077430a40fb892a18342dc831506f6236c07d89110b06125418a84b7001218341c9896d04e906fe24a8315057618342ec85d7086209844bb414f892a18342dc8911062a0dec15d819f100a12b44ee8359073a122425b8009085614742bc857f0bb2175c1cc81bf0956150c4b987d5095e04fc11d82630bda0e4c3b98039029d12be18a839d00e609cc11d86fa837f06fc0de820b00e607fa255c02900b6092409f419f892a244425684b70c1a261c2c683210412067c242854d027112862ec89930861125624a8987122212b43e687c50b62122425b842b0919125648884b70faa12b43e685ad08561234244c2bb091211fa248c79d06161e62244c48906d618342dc4489857612243e2448d8f961e5c3d6889d0f990aee48884ad0c1a0aec0374489861e1f1a240c6bf076511fe52187c688f31ebc3ed87990f02190c46588c880970474025446d8a821f0a232c5f701be17d2229c1470f1501de03b837a81e70dbc07940af804602ba0cfc983033d106620b85f6841707744ab419f91d6158437940e583a203bc2ca851f01ca067c3a087490c7e18dc263820b1151033620c869f12e901f6066807c88a316ec2db836f0c4106c621981b10f590d0e3b988e306861f12218c5d7144a1762215c60d14cd0f462ec85db0a220f42206c40b08191096147848a80a3014415e44238bfa107e2fc85f70cb2105e17b8122816f184449e407d89fe221c2eb80b70032065c03e441589622292066c5050bae218416580cc881b103401444118cfe1ada179c2f31359103e1ba887a8807183c43843fd8c1e175a160c2c10b8508de24e8529046e15c21fac39f0f9107b611281ec87e3115418585ad0ca90f763e887d30f96019c3e643478a4e0d1a1ecc1470f59028e390889701450f1e46885f90b0a25ea1ddc375145103863748a230f9203843e141e18b3e235c0f0429785320d442038355052e0d421d3c2cd05d905fe2a8839702fd0e8601385530979079e0f387c8848b) (ReplayFast.packedGroup 6 0x4844aa809704821f4412389e7001a1af400d852f1126022c1bf8906800b1d844318955057e1acc12088e1012e1694035821f0d4a07cc07e86410cb61914340802d00720e6426a85e1062a25ac024820310ee0444082817d0282190c002839304ba27720bec12109ce1f4207ec5a503e207d410081050fa2191442080fc82d70c7425b81e306ee26ba0b0c6950351057e1c086f6822700e40fa811104c904061c38731056a1cd416d82850da20a52029c0eb00a611aa07ec681024102ee0cb80ba81cf019c27389630b8502ce1f784ff0e0611cc13c84d0807b0bfc0808764803303f4139826f0472064c00c80b30079032e4ce806e80ab0154029883a818b0e4448081b3018102660b0808386c202640c4851d0226057c0be80c507220c1c0978361006a1f443e487ad00da288c1ce87cf0f861f143cb87c70fa61494291846907c2136413a82c10eca1d7c3b482a10e461ba435c8715123e0e242c8836901ce00b42b7864901060d8a062c361006a05f40af81130fa2026428e8313072206243e487cf0f5a1dfc3e287970f8e1f4c292835f01de074410383e1061e13641cf84330e1e1c643b086c90c6e17241c4838702d6032c11380c5045d06262fe85b682fb0c1c04c858082c30c1c134415f8226026428e8232826f17f42da4099860e0262094c56d0f8502663ea80990962044a04cc0991432044a04cc1290a3a0ab412587cf0fa21e5c04c87ac825304a418382f882531f3c3e9811309621e5c186810f022612a43e887c70f921f2c17f87650e46120a089c7d10f9a147c3e740f5895211ca04dc36b06de0622048c09105321c5a026c53f0999005645b813b0c4203c4157820c80030124000809a802702841b78537002610f41e7843911bd004e1fc82770142044c1fc82790a6e183c30e836f021e1c2c02684070812005400980290a3604a42dd803914b6001c07a84b1026e05840cc81af038606cc2678a3102be20bc19587c082bf05f410b8241040607c4465825881eb00e40e284b90d5e14742aa80f514621732050c4030fa6094c0878729053a09f4258836f0b720e2c02f80a105ca094413d83df080e057c13b802903fe243411d8867036e19ec26982130ee21f5441285ea853b1874498427d8e52094c0ca84b884d3043c3ea425386de2734004887100be09462228352824f14ac134410f8c0a16e4093810f0c0a0944129840d0719049e1b781270f8906963bf87ad042e080c0d24127821e1814093824b0bc20dbc1ba812f073a0de43e187cd0b621dfc3d687cf08b60ada109c761073a20fc3d6420f87461a3a087c8f7021e17841b78375025e0de41ac8035041e09f410987cd073a16c43e385c1043e1f3c3e1877f08b613641d180450ca20b1213ec7d30426083c087836f0c0a0ab42fc840d081610ec22181b30bb6175c14e8569006a09cc17d8993056216dc237827c842718141cb420f8fa2043c3e7820f0f9a181445a420f91ee16c422d836f06ea083c05f85e1025e0b4c24d84b308b616c41ce86510fa61c7c10987ca85a718142db420f91ee0de42f0836f06ea04bc01a820f017e0e743d487990ef606d432882d2872f161420685f88463296c3e885e104620e4c273800f0afa16bc3b2879b0e46128c23343938bc2281443a439189622352104c5e10452003a057c4ad0c3602bc242832104120bdc09c42718f961e5c13887ac868b0c3c1f9805506890e2e204867086e316bc4de436d8baa25fa0fec1fd09310d9e56b87ca81430dc441a403380660284319434d844a0792105c41b04150346258872901a10d1e1ba88b0855f1c4415782cd0dba048a0b1c37302c50cd6259887a863f0a24493428185020fc43b9431386ee16ea06cc377078a0364243427184e2218a17ec64b01290bc606e88e685cb0dc451a42c5873a1b943af83270b961f92156c5fd0bed03861ce80e0846f115411b42ab817e108a146c39d10f902d610080b4850316b41a3417f8aa205fa0f6c20303d9087622d821c84b70d6c12d42758b461182099c5ab0265098624e8616848f169456742458d16013a11ac19503b308d406841bb8f021e140f28790836b1e741d18798833b1e3c130877c81cf0e6c073408d804e008c091808c831f1f241f087c682b71ecc18587ae82a324943d64127821e1a7c1298334821f18142fc85f70ab2103207bc9630fbd018e0c7839d037600d427f84f70a0612a407b815b00c608c414c819d0826049a031c4d50afa1d94031877f0dd200d41ce815102b613fc0ac859b03761354031810f0f860eb4312415b82a206ec0318503095203dc0bc8029035a0dec209819c821f203c3c387db008a17341028a150f3e08d41bd406383b206ec27f84f702a2140c08784d50952018c07b8029036a0abc22640f7855a154c1cb82dc80c700241ce803501ee056c1188245043e016c2718062848b1f141ce85af02b108c646e882e83b306ec01a84ff09ee05442818231105e203c3f2813d080a1fd40bc85af048a07640144245855a0e82118c0350faa13540a884f70afa140c11887db027a288c3f5824507be0672122c5af0eca238c212873084631f0c1d684d502a213dc2be87690e2a1d943748463027a288c3e285770b5e0a0433783fa83b3122c147813b046a1fd40ec823b121106ee037818f8a060abc144836c82a3140c0a88711055e)))) (q (q (ReplayFast.packedGroup 6 0x129428784ff132e02641fc83390eaa02ec1ac82e70bb60a3c2fe87d5100a0d0c2f240ad873a18ec24d81a7015a02cc05b80f50faa032c0e0808f053e164c07b880501fb0ef44df40f7873a0f1402786dd072a0cfc2c440f58c7602b405985fd1279037e091802905d217e2065c0b70f5902ce1ce863b093602b405986110b6a0494145832f1142176a059c39d0c76126c0d380bf015a164c06581550f9202cc04c804f0f5a283c45685fd0faa20142f280d58ef218dc069c24111920672065c39d09360c4a056c63b093622341ce80bf0f9610bc1bb86b111ea001c06287cc813f1474135409b873a180444585d9012f0f54450405582de05c402a408b8b521f2a03ec56b096a01f200dc01b0fdd01e640b80bf103101b622a844a80d712d41ee40678f2a006432b40598c1e032a024c6cd0db20a1426e82a680670ddc51b89db01a602b2018c29909320d441788354803f09ec2bd82771289006e22a87ec800300043ea801f0ec21704087801a803f00d400087d48033000417c80190f8d007616680de803300043ea810f07ea1d844e8400d8bee12142ab8138800300340008303006100161ba833480031f2400c8001000a01043d640018ec2169410f85c7073215f415f84d513aa223c00c8569001a00143528367097600043db87fb0c360e0c0c281f500720ce400e85b680031d842be83670976169410f85c7057e27544478019001a001404f801f0f661914316861b0d3219740008111023a05ac3ce4001862a1acc352821f0b4a07bc0fa8001040a26243ce401f8ec215f41b385a5043e171c1cc84d5098100663b08019153a1f4200cc7c90032042410f85a50ec2223c2e383990afa135400686a5043e16943e3811305120ce200cc7610b4a087c2e383990afa1354006801f111e00643fd84c114ad006600687610afa135400c401f8ec215f426a880700330a2407a400d8ec2087c2d2800d00de00c400c801f0066072c4038049101a26ec2be880b09aa013607a874d04c901260208806806700640188761153a012430d876100322a7401980498b822af44e84033801a01bc3b08a9d0c5e118c00c821f0b8215f412a84d50a7e00ca00fc019006200340378761043e17043ed857d09aa007c2318a9d04aa1f8c29f861b095a00ce01984cc803f1d8410f857d09aa01bc3ee80f5095211d4507861b0e9a0a3200cc031001a01bc30e8019003e283c3ee401f803200c4006806f0d4a1d842318a9d0fc612b42df81d30f02007c1028798803300c4006806f0ec2012454e861d00310126018861d001a01bc3528a0f043e012425684b10f42002c1c9822b0f11012630e8a0f043e16fc3c481330016001c08880590f4100360068031800a1eb2006c7610b82003400d401f843e16940f888770e7a290456c400d8ec2003430e8a0f0f962a7400cc12d0fa1003600286a50ec2087c00680190fb21fec3d9801f0c3a1a443c2800b127a1e7200fc5c1003701b44e840198f861d84008c21f03c900363e680050ec2087c2d280670b5a115437b810702b600343ec88010022124418e809b13a100463528721023a127c18d81f4801b1d8418587e313a2186c18581070d661a9410f85a50b8201b41c0809b04220c7411d8ad9036a00640f782050f01001635987610b4a218c120895509aa07cc4708169000a003423183670022013400d87df00de16b422a815f0fb1006e2d2876112aa218c26a86b3048207cc0b48005001a118c1b3804d00221a9432188e1012e0afc03582570bc2006c1be801f158a075421381be803f090435985a50ec2218c006846306ce006c0c183df09aa07cc0b48005009a095c25b80d508e226fc3bc86370b760dd41bb83b280371d844aa886309aa1acc12081f302d20014006846306ce013447082570036118c35285a5065a2b141c085ad13dd006e00284b701aa103c00284b70ec2218c26a86b3048207cc0b4800d08c60d9c02682570bc211c440289bf0ef218dc18983b28023095c3528761043e0c540e5809503ca0044026806e80231a943b0821f0b820cb43fc80790375003600285690ec22554359824111c2025c43182bf09aa169403586a5043e1704006887703e21914088873909ea12ec1b384a700220c5418c806f085a03da008c76110c600142b485a50d6609040358955057e238404b86a5001a191439c84f509760d9c26a88770222129c0f984bf0d020414090814100221c1c10f81f100720e642f0801b0b5a27744b587de80371d844aa86b30482238404b8863057e169400186f7084e0e041dc400d800a1d8443184d512aa095c100800d00361e640e287a106ee256a00dc76112aa218c26a8005001a080c2b486b30482238404b82bf03e61694035821f0b8212dc0188079114a0c4c3ee806d0036007a018c6450f021e244e687390c7a061c27a85af02e200c425f83110ca9003610182570d4a1d8410f85c1062a072c006804902061e1c30c893c809301e4036880700de006e245827701e900361008257038a1e84111879e800b1d844aa86b30482238404b8863057e07cc2d2806b04ae1784352821f01fa00b432286410c7a1a0434c865b0cda00143e88841001a07bc10082030092083c0e583190116006c08586f70b5e05f40da81c503ee1e6a0bec17d154a28143c18379139905f604d89cd0f1204f43fd400d820a) (q (ReplayFast.packedGroup 6 0x1cd4337406380c6025601280350f8e0c2c3e483ad01a1018e012837300be0c54498816302ca28d2012c7c9075a0c543ea8063004a166c2d68095013e02a403784710f721ff43d183e3028e06443c58111102502a605481950f920eb4012859b01a30c542d1821b12821d9437480d08153018c256809f0f920eb43ea8025012a16bc2cd85a3062a08a43cd895503221d9450286e9024a288c4a8409f8f920eb43ea8063004a02542d784b7013e08d43e2409f8b5a166c18a806f08e21ee43fe88a507c6114a04ac5ad01f6220a012c0630b461a143e483ad0faa168c3d680250f8e0f8c37140258f921f541d685a3062a1704037815911ca027c012404b840a012a031c7c90faa0eb40318131012a11c4152846301ce018c098809501521f52073c6130f8902ae2e08230812b0c5403180950b4613840ac40958b8206b409d84b1116e188405581ff05ba025402d807501e200a2055c4b102760b740d040a98fa211c407a85e480c71f241d685a3062a018c05487650dd202ac0ca818b02b2166c068c449064d02ae054875f11261d94374872300c61f243ea83150b4601bc3e387d106160f8c05582490b5a24fa055c7d5114a126c0ac85ad0f46287440984e708cd02a60e587c880c71f243ea85c1062a018c05481d900de1f1c1f187cd0fa21dfc2d6852710ae1422054c5c1062a1f542d181950fa20dcc09e80e7139a1f2a031c7d500c606541b989cd07b9018e3b286e9062a0764037814e809b01bc031804c812b08d4054405983561e7c07f86a8808712e410582fa8043010c3e980bf00421f4408787d50806183c05f8103073a0164534817680d31f5425a84a913ba003a02cc39d021e1f5410b8241017e0cc40c684a9001e0aec2d6878b0f46025446589e68043010c3e9860f00421f2c1ce810f0faa02fc07987c300b20344534800e80b3085c08787d50482100c02c87c70f8a112c16c84550ee60bf43c540438fa61eb402183d30f95010e18187c308061dfc08782450f8e0c2c1ce8463017e19f404c87d50c1e1f443e7823f08ae010c3cb83af01d1010e18588b70b721f341ac85ad0c9e1cdc26284c705460a840b7816d0ca21b940348629074a010a034c06910720fdc37d402580de009409d84b1015603440bc814b0286037400e81fe80bb28d441a83df051e0f042f2401f91aa007c24540518a3a01440ff401580ba077c1e1801480bb075c1a3400d801a093a017c10f010614741b58121005e0b2c493402f821e020c28e8035050e044a00bc017050e00bc4274017821e00d408983f9002e0b0c43484cb1542155c4bf802900ba21ba0a8c0190e82048a0a5c2c90e21050625c8312826b0d9412f40c18962180c421813b035a03040038075072217c40ff413387d20f843ea80350f8d04c63e481310faa0fa43e241318f8a00d40c7412382a21e5a063c51f0aea286c0b380c682430a1c1fc411386d60fe43aa83da82230dcc4e680090066058a085c0ef1271041625480bf11aa122c09d82f503fe04d4200400d86120934087824b0019009e08780bf049625242dc82ad083e25fc1a581bd0551008e0138023024503de110862881d70d2438680ea81eb149c3e640e58c2227e2059c375015b18642dc402f83d200ba042c0850c75026e2d487b6812f283439f4085811602fc05980ad053e0e7407b809b0faa03940818805012e03d430881050132044c2f387751132021426a87d102a227343cb40858136025c05f80e501660a7c07b839d020604142ee8399132e05ec3ea80b3100a179c3b886c90ee61cb42cb87c70f9a1f3c0428388820b0e7405f84ff0ace132c17a82e6812f039404d829f01ee0e740818805017e02cc0828111012e044c27f810a82270e741bb8359100a1f5405980ad0b2a164c04c87d10bce1dcc3ba877711c61cb444c87150f5a1f243e387cd0f8a1f3c15182a105be073c3bf834500a5025e308809682231f5405f84b50b661f4408880979286025a088c59315161de431b89df0f2d041614f810502222a841a084d08223044425a80e501360a7c07b839d020620143ea80bf0166164c08983d50ba6228454587790c6e1eb43e489f901a5044e05f84b5020a1f5430485e70ef218dc3d687d113d61e5a088c10501ca026c14f80f7073a040c40287d5017e02cc2da86110216179c3bc89cd062618dc3d680d30f91042e55084d106520fba082c39d067617442da4103879a0dd430781a707a20cec1fe40e5873a0dac44f808f001216e43078033063d026e08787c90bfa02fc1ce85df0136040c26a893d13f2071405987cd0fa202b43d687cf0f2e03943bf40df821e0aac2fe80bf01be1a34232410381661f342fe85d7020622ac1ce4103820a02cc14f80f7021e17f404d839d0bbe03d410a83990f9e265c0bd80bf0f620aac3f487f30476040c1c28a630d661afc49e89f904c5040e2cb8102820b02cc14f80f7021e17f404d839d0bbe03d410a83990f9e265c0bd8597067a0aac11d87c70f5a0f84081c7010e5a02141c4841114c5026e300809a81eb0e742ec81b90bb5026e1ce809b094a0f5c4774085854202b42ca8593010e2534042822f0a6a04c2059c0b30952022a04bc39d0bb2025c2eb40cb8aa2245a059c0b30c7501e62d48078817716a43d040b381160e74144829f01ee0e740d380bf0b2e164c239814b08ee) (ReplayFast.packedGroup 6 0xddc4c4805900661eb2059c6030152263c25b800b00b21eb44fc8032816308fc3e840a1810a0282056c005026102ae2dc80cd06f5028603787c700b200143ea80ab07c6086c1cd80a10fbe1e0412085ad01de04a446685e88157016403787c70faa0f8c10d87cd0b5a2a2c3bb87150361029e05387130361029e47a823f0245025e1cd823f0f9e1e5c3e5892508ae025a04ec35f0efd0216002808f06d60a0a039c5ad015627aa02cc0050f91014e00287c900671f343e280350f8e00cc1f087d10efe02fc10b835f01de1f4c31d839f127100ce01a87c707c200cc3e98219073e1dfc31d835f021500ce2b481550b6200d43e3830f000a17f43cb877f091a01f404c80df0f9e0b4422d80ef06be16c41f08217145a00ec36086c30d8a238c39688990e2a073c16b843700a500b60e287ad001600243e84025801600140e281110282058a004c009000a00b401988ab0bfa0092016c0350f9a002c0aa800502c602140c585fd019a026401784d500b20acc4ac802c805f001425040258fa60dac493800b02aa00643a08289005e0092016c7ad02c60e7401a87c7042e22fc185839b0027112404940119426006435f400b802202fc3e9809d0015004605f87d300021f0c05f87d3001200143d680190d7e22ac30187d514da09042d680331425001605380b30042170408787d506ea00144e6802c800b008408787d500e61eb400987d100220dd43cd800509520a5a008c0210f5a043c00887d48157149c55940138042043c3ea80130155005e04781c1002d02a605f8084814f002c01040a18f5e0e6c3da409f86661d5c16782c3099502761b5895a801f1f1400782d8812b0c2c1f183d90efd021600587d280ff092c30082a901ba019a03bc0850c7e1322039c5af10e901a610e80c680cf10644754005800a0082026c4b9026d00160058375015a001200dc0190299003e4428370800b043c3ea810900160dd44e6800b000a043c3ea85a5003616b4007401b8016001408787d5103e1e8c008c01905dd002e3e1800180021f2c03387c70746013400d86191312002c00887650dd2192c3cb811d0efe0d740f687c502921eb2008c0110f8d019e026801b0c320c54096806e809b000400d810f0faa1704026806700d208c41b783ff05320d42034c001009a002c00d87c70fa211243e584e704e2078430e8a0080cf000400d810f0549013600580070002006c08787d50b82033c1ee400b8002170400d810f0faa0de44388619001600b60d683dc8017006c43886190142000408780ab0fa9000600d810f0016000425985a300d1000600584b300021f1c00d814901421eb425987d1069a1dac31b87650c9612d400d810f0faa0b1c4f5877a8017002c00d80db0c62170408784508017006c318872900021f1c3d683a308520d32000c3150036043c3ea806f09520134005865f043e1ca4016812504fe09dc4fa851d00ce00043b8894f0efa029c3d8402d80360c5403784a90016013408787d501b621d2005c01b021e1f542d7859b009a0c5403784a90b461ca4318821f005a0cd406d83590f061e6c0928045001609fc21a402d862a01bc25485c10036043c3ea804d0fa200b435f84510b5e08a44f5879a809b0c5403784a9009a006c2e0824303d624f40d6844708820e3a016c315000100a63f6879b01921ec2012c12309ce1f2a00dc0250b46006c014802d049617cc507820b06ce043445b87d111ea0264058402d804a006c04a802900c60e4404a801b005200940398195026200d43e387c9075a168c016894100120c54511802306161d943af87690dd21ae438a8327070e10cc01c829f01c601fc0bf82f300ed00b600d8095032a0c5451180250c061f44303813108fa00d43e3830b0f920eb42d18099156a1d943af86e911c61ae41938323071200b43e287cf09b228342cc810080e7009400d80950052018c2fb40658ebe115c5064063832a17bc20b85b7091e242a014c01b012a06540988025006a1f1c18587c9075a168c18a884300c6151c2a8855b0fa200a405c890b0642274410f813b14461d943af89390c961ae43d687970f9e03b41c381cd047a08ba031c01b004a018c43f88cf004a018c125801b0182009430187d10f920eb4125823b0f5a02d43cb40638bf6009202bc18105320d5a024c87f053607f41ab401b862a018c00d837b003600940248215044a1eb4125860704da015c3e8826f03c60774039848480af009402482250f5a181c01a87c70f92015c17f82750f961f3c19b800c80af012400d80630f8a019404f83590262009401a87c706161f241d685a3062a17043b2875f0ed21ba447180e10d721c54191809d14be0b8c1c38433056a02f402b80f70cc10126031801b0f8a1f34032809f06b204c401280350f8e0c2c3e483ad0b460c542e080a903ca24e43b287670ebe1ba447180e10d720c8c52f825b05c60e1c15a80bd00ae25a433086cd0092068c14240a98f9a027c01280350f8e0c2c3e483ad0b4608b43e58455028a171a04fc06309e1006e031809f09e2006a04fc02512be2b4200dc5c1004a018c4af8131006a1f1c3e483ad0b460c540f287650ed21c5400d8a2301c21eb449c8039125a038c35d877e8037009401a87c700c604c418587c9075a07943af86b907120e1c3b487150eca238c374844f00360d6c39885911506))) (q (q (ReplayFast.packedGroup 6 0x9ac02887c6801b001421f87d1026600d43e382e10c0e092c187839f095224d418087cb0f9e0d9c03282fe801700243e98005087e21d2004c7d3067a0014278800b001211644fc87d50c3621d2004c00b067a13c40028427001a002444180af14d90036005833d000a109c020800f0c0e092c006841e801f1f4c002804100160cf40b9400b8f9a1f4c00282eb0fa2002419b87d50a4e00643b889d280131f4c3e8833d09e21f343e583dd14b6139c22a87d5006a1f1c187839f0da900160088059062a004c03787c70736003c0028163004a007404a87d500121eb2002c00f0022004c00087d30016063400283730fa2005c3ea87cd0b5a149c02e87ca800b004400087d3001e063418a801300de002c00280a10bfa006a009c00f032a1dfc0078011062a065411a81c500b2086c00087d3073a0114009801f0f8e0c2c1cd897d0125007e048804e8027007c007801100021f4c00987c7009e029414c82ed00c2229a009c011001e065411a8012803f003c0ca8235002200043e984a903361f1c009c05907360c2c0e287ad062a086c1ce8217002500463e1800f003e00441b68057009217ea008c0110f99007e00e80110f9a00143ea800f06d6002c02c8029032a071400f87d30c42087c44480190d7e0c5c06983a90f29007e007800b032a00a41b5801f0056026402c87d50f8e0f8c3d687d5001601640698a1f120d00ae1b58299006207ec1aa401f82ae09e4243401d80161f4200dc02f0156045200bc05f06e628d40b285b8802311f400885ad0faa007400885ad0faa00d43e38599001e002c02c87c30f5a1f4410b836b011e22b44e687d309361f2c1cf80191082072401e84e708be1d043b3875f022e047c13f87370d7201a449380170f9d004623e800f0016016400287c306d600443e9821f0036296c00f8283115a1eb43e887cb006a1f1c24d8019108211540e4803d09ce0e7c040872b0e821d9c3af845f022e047c11b8a3d0e6e18e435c865300d2058200fc01108fa1f4c002807b003b003c00587ad0fa20094004401b801e0dac00289cd022200b450b401188fa003c0058005011e0044088802d0f5a1f443cb80730fa90046007808f0b820dac23e800b009a00143ea815900f2026c03980ba801f00443e1800f09e2003c3e687c500021f4c008800f00de1f1c02c839b00161f44083839d000a04cc1ad87ad042e011c00d87d50bfa16dc017849b09aa007403e87cb08aa028c327870f0e4a068c1f5859104c2272a00ec2ab0f9e08ec22d815280370e6c54582810c25003e00887c300220014511839d001600043e9801b003e1f5401584b1027606b41c88033019e01d41f381ff051e0bd411d801d080207e400787c6806706b409d84b1020a0b7403a805b02e900ae3ea800514d2056200fc00b0fa200043e98059000a178401a87c70bfa082c09785b7116e283c04c87c509361eb4099809680370044002837b035a016400d80350f8e0e6c0d287c480370e7400580050faa056410485af0755004600587d1003e006c0058005002227e40e0802b0faa188406c87c70f8a29c4045806d0f9500ae00d80110626126c0e089f9003e17f43e987cb007e1f12008c01f003601640428033006a1f1c00885b7127a126c05687c50b620c3c3bf87ad01161f2c0158203007603ac10b845509d213ac0e380370dee24a431486230e560a44192883880570c3c2d8877f0f5a022c3e5820301de00ec075821708aa067c061865512521c5415c86c1052204d2008c059010a001401a87c70bfa0042014c0d7000e00a200fc01b003e001c3e68029801612c4062401f81ae1f3200dc01b003e0ddc18989f90f5a010c01a87c70bfa1f3402c87d3073e0014098821f00161f4431d868f0ed618dc029879b00520744100825f0056038c01c86ba80a701641cf868f0ebe1ae43b388990eca126c18785b106920e2404380890caa11743158627024e046c27786408087006c3d6800b0fa200143ea82410c161de431b8a7a803f1eb402c801f0266006c029800b00b21f544ee80d51515007e00d800b0fde1ec43cd87f300e6014c3ea401b8036007c254831300671f143ea87ad0b5e0164099800501f9007e00d87d5000a002c3e8801f0b5e022c0ac401f8f621e6c3f6830513d5006e005801b0952007c4fc87d10bfa1f4c3e587ad01921e5a00fc01b095200d4002801f011a154410580cb0bfa16cc13c809e803f0164042849b0016001401985fd00860e643e28133003d021604e87c48067002c04c87d30fa228c40a8401b806a002c02c8005062600cc2fe87d100361eb404e81da80670c4c2da83590312006a00fc00b0132016405387d0803700d43e38059000a00463e98131073e06c400c870e8017002c08680bf0fa60014008807b000a1f5400580bf0fa6000400d87af1416006412081950d7e0a4a00dc00b0faa02fc3e984ad0626001400c848080231f5400584ad017e1f4c00080110b5e08d44c487d7003e04aa008c7d5017e1f4c000805900221ebc00c82410d7e1dc44648119137d004600584ad0256007c4c4400b817e02a4019800b002200143ea87d305060dac098801b0f5900463ea808508e1002e00280330faa02a405f87d3001602cc2d68aaf06260042059c005006602fc50b400b800a00cc3ea80bf096629b40058470806702a430180b306d6) (ReplayFast.packedGroup 3 0x1c00287c506d6257c3ea8009000e1f14002800b0c22186c3e9863b0fa222b400185ad0f9a28740ca82350f961dfc566879680071f4c001834f00d5002e00388ab0f89000e2d2800280130c0c0024007800a001c18187c8800f00140998427067a001c05f82450ffe18440728a09111a020c3e3809d0efe126c18780090f9a009c22d86f50faa0a441da82bd0cc61dc402a80768013001412287c7061e02fc3e88611076e283c3cb87cb0162022c102848308ae047438f8727141a1ab41cc89ed03dd001e3e98009001a1f5400385af0015001e3ea8005087e0cf40d680d7096222dc09d8359000e2404067801504ce)) (q (ReplayFast.packedGroup 2 0x2dc16a400980061f0c00080210f921f4c00387d5000a09143e38611073a0edc3cb81590b5e1f1450789310f96012c3bf400780061f0c00087d3000a1844010824b111a252415682f7000e01c403180670272008c03f80f902ba04fa003c00500061f0c00087d3113e092c308802101560dec1e380268007) (ReplayFast.packedGroup 1 0xa000c1ce87c300021f4c01080bf048a1f443e3847f000e1f540f380090f9a16b4293815913ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825502 : (runProg 6 (evenMask 217) (s1825502,get4 s1825502 0) p1825502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h60 h61 h64 h89 h91 h92 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u90 := (R u121 (R u91 (R u89 Z1246 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1255 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1257 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1258 89) 91) 121)
  have u26 := (R (R (R Z4051 u36 36) u90 90) u100 100)
  have u29 := (R (R (R Z4078 u36 36) u93 93) u100 100)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4136,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z1386 26),Z2410,Z3294⟩,⟨Z580,Z1710,Z2606,Z3495⟩,⟨(R Z789 u72 72),(R (R Z2033 u8 8) u36 36),Z2785,Z3737⟩,⟨(R u6 Z1073 6),Z2283,Z2897,Z4021⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4156,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u29 Z1490 29),Z2431,Z3314⟩,⟨(R u6 Z653 6),Z1860,Z2654,Z3550⟩,⟨(R Z868 u2 2),Z2135,Z2808,Z3776⟩,⟨(R u7 Z1113 7),Z2333,(R u57 Z2951 57),Z4041⟩⟩,⟨⟨(R u26 Z433 26),(R u29 Z1538 29),Z2467,Z3375⟩,⟨(R u7 Z695 7),(R u70 Z1935 70),Z2712,Z3616⟩,⟨Z951,Z2183,Z2834,Z3827⟩,⟨Z1158,Z2359,Z3158,Z4101⟩⟩,⟨⟨(R u91 Z519 91),Z1615,(R Z2511 u33 33),Z3424⟩,⟨Z735,(R u7 Z1977 7),Z2760,Z3690⟩,⟨(R Z998 u92 92),Z2236,Z2854,Z3874⟩,⟨Z1204,Z2383,Z3211,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4141,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R (R Z1400 u27 27) u60 60),Z2415,Z3299⟩,⟨(R u29 Z599 29),(R u97 Z1727 97),Z2618,Z3505⟩,⟨(R u1 Z804 1),(R u57 Z2067 57),Z2790,Z3756⟩,⟨(R u70 Z1086 70),(R Z2299 u61 61),Z2906,Z4025⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4161,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1497,Z2437,Z3320⟩,⟨(R u70 Z667 70),(R u97 Z1883 97),(R u124 Z2675 124),Z3568⟩,⟨(R (R (R Z896 u66 66) u81 81) u90 90),Z2141,Z2812,Z3784⟩,⟨(R u7 Z1124 7),Z2339,(R u57 (R u26 Z2955 26) 57),Z4046⟩⟩,⟨⟨(R Z443 u2 2),(R u91 Z1566 91),Z2479,Z3382⟩,⟨(R u7 Z703 7),(R u70 Z1947 70),(R Z2726 u61 61),Z3620⟩,⟨Z963,Z2196,Z2838,Z3832⟩,⟨Z1172,Z2363,(R (R Z3182 u61 61) u64 64),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨Z532,Z1629,Z2564,Z3434⟩,⟨Z751,(R u71 Z1993 71),Z2765,Z3710⟩,⟨Z1004,Z2250,Z2859,Z3878⟩,⟨(R Z1214 u72 72),Z2388,(R (R Z3234 u61 61) u64 64),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4146,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R u29 (R Z1451 u25 25) 29) u61 61),Z2420,(R u124 Z3303 124)⟩,⟨Z633,Z1763,Z2639,Z3517⟩,⟨Z845,(R u57 Z2080 57),Z2797,Z3760⟩,⟨(R u70 Z1095 70),(R (R Z2325 u105 105) u125 125),Z2911,Z4030⟩⟩,⟨⟨(R u1 Z379 1),Z1523,(R Z2456 u64 64),Z3333⟩,⟨(R u70 Z674 70),(R Z1902 u69 69),(R u124 Z2682 124),Z3589⟩,⟨Z911,Z2161,Z2817,Z3799⟩,⟨(R u71 Z1144 71),Z2343,(R u57 Z3013 57),Z4092⟩⟩,⟨⟨Z474,(R u91 Z1578 91),Z2485,Z3388⟩,⟨(R u71 Z720 71),Z1958,(R (R Z2751 u113 113) u125 125),Z3642⟩,⟨Z969,(R (R Z2217 u105 105) u123 123),Z2843,Z3839⟩,⟨Z1181,Z2369,Z3199,(R (R Z4109 u36 36) u100 100)⟩⟩,⟨⟨Z552,Z1637,Z2583,Z3445⟩,⟨(R Z760 u8 8),(R u71 Z2000 71),Z2770,Z3718⟩,⟨(R u29 Z1022 29),Z2256,(R Z2880 u64 64),Z3882⟩,⟨(R u26 (R Z1292 u25 25) 26),Z2394,Z3246,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4151,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u29 Z1485 29),Z2425,(R u124 Z3307 124)⟩,⟨(R u6 Z644 6),(R u97 Z1786 97),(R (R Z2646 u113 113) u123 123),Z3524⟩,⟨(R u26 Z856 26),Z2124,Z2803,Z3764⟩,⟨(R u70 Z1102 70),Z2329,(R u57 Z2920 57),Z4037⟩⟩,⟨⟨Z421,(R (R Z1532 u90 90) u93 93),(R Z2461 u64 64),Z3341⟩,⟨Z686,(R u6 Z1918 6),(R Z2696 u100 100),Z3596⟩,⟨Z931,(R (R Z2168 u105 105) u122 122),Z2821,Z3816⟩,⟨(R u71 Z1152 71),Z2351,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4096⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z1609 u64 64),(R u57 Z2497 57),Z3413⟩,⟨(R u71 Z727 71),(R u7 Z1968 7),Z2755,Z3663⟩,⟨Z976,Z2223,Z2847,Z3861⟩,⟨Z1191,Z2377,(R (R Z3206 u122 122) u125 125),Z4114⟩⟩,⟨⟨(R Z576 u92 92),(R u97 (R u65 Z1673 65) 97),(R (R Z2592 u113 113) u122 122),Z3469⟩,⟨Z771,Z2005,Z2781,Z3725⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),(R u124 Z2268 124),Z2886,Z3886⟩,⟨(R u91 (R u89 Z1360 89) 91),Z2399,(R (R Z3260 u123 123) u125 125),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z4138,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,(R u26 Z1387 26),Z2411,(R u124 Z3295 124)⟩,⟨(R u29 Z583 29),(R (R (R Z1715 u2 2) u33 33) u36 36),Z2607,Z3498⟩,⟨(R u1 Z795 1),(R (R Z2034 u8 8) u36 36),Z2786,Z3739⟩,⟨(R u6 Z1074 6),Z2289,Z2898,Z4022⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4157,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u26 Z1492 26),Z2432,Z3317⟩,⟨Z656,Z1866,Z2660,Z3563⟩,⟨Z884,Z2138,Z2809,Z3778⟩,⟨(R u7 Z1116 7),Z2335,(R u57 Z2952 57),Z4042⟩⟩,⟨⟨Z434,(R u29 Z1549 29),Z2468,Z3376⟩,⟨(R u7 Z697 7),(R u70 Z1940 70),Z2713,Z3617⟩,⟨Z952,Z2191,Z2835,Z3828⟩,⟨Z1163,Z2360,(R (R Z3179 u61 61) u64 64),(R (R Z4102 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z1616,Z2541,Z3427⟩,⟨Z739,(R u7 Z1978 7),Z2761,Z3696⟩,⟨(R Z1001 u92 92),(R (R Z2244 u36 36) u60 60),Z2855,Z3875⟩,⟨Z1207,Z2385,Z3231,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4142,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u29 Z1430 29),Z2416,Z3300⟩,⟨(R Z602 u5 5),Z1736,Z2619,Z3509⟩,⟨(R u1 Z808 1),(R u57 Z2070 57),Z2793,Z3757⟩,⟨(R u70 Z1089 70),(R Z2302 u61 61),Z2907,Z4026⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4163,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1499 26),Z2439,Z3321⟩,⟨(R u70 Z668 70),(R u97 Z1889 97),Z2677,Z3569⟩,⟨Z898,Z2142,Z2813,Z3786⟩,⟨(R u7 Z1126 7),Z2340,(R u57 (R u26 Z2956 26) 57),Z4047⟩⟩,⟨⟨Z460,(R u91 Z1567 91),Z2482,Z3384⟩,⟨(R u7 Z706 7),(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125),Z3632⟩,⟨Z964,Z2203,Z2839,Z3833⟩,⟨Z1174,Z2365,(R Z3183 u61 61),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨Z533,(R Z1634 u92 92),Z2565,Z3437⟩,⟨Z752,(R u71 Z1994 71),Z2766,Z3713⟩,⟨(R u29 Z1009 29),(R u124 Z2252 124),Z2860,Z3879⟩,⟨(R u26 Z1283 26),Z2389,(R (R Z3235 u61 61) u64 64),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4147,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2421,Z3304⟩,⟨(R u6 Z635 6),(R (R (R Z1768 u3 3) u33 33) u36 36),(R (R Z2641 u113 113) u123 123),Z3519⟩,⟨(R u26 Z847 26),(R u57 Z2083 57),Z2800,Z3761⟩,⟨(R u70 Z1097 70),(R Z2326 u125 125),(R u57 Z2914 57),Z4031⟩⟩,⟨⟨(R u1 Z383 1),(R (R Z1528 u90 90) u93 93),(R Z2458 u64 64),Z3335⟩,⟨(R u70 Z676 70),(R u6 Z1909 6),(R u124 Z2684 124),Z3591⟩,⟨(R (R Z919 u3 3) u27 27),(R (R Z2164 u105 105) u122 122),Z2818,Z3801⟩,⟨(R u71 Z1146 71),Z2345,(R u124 Z3095 124),Z4093⟩⟩,⟨⟨Z478,(R u91 Z1579 91),Z2487,Z3390⟩,⟨(R u71 Z721 71),(R u7 Z1962 7),(R (R Z2752 u113 113) u125 125),Z3645⟩,⟨Z972,(R (R Z2219 u105 105) u123 123),Z2844,Z3840⟩,⟨(R Z1184 u8 8),Z2371,Z3200,(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨Z560,(R Z1638 u92 92),(R (R Z2588 u113 113) u122 122),Z3446⟩,⟨(R Z761 u8 8),(R u71 Z2002 71),Z2771,Z3719⟩,⟨(R Z1027 u5 5),(R u124 Z2259 124),(R Z2881 u64 64),Z3883⟩,⟨(R u26 (R Z1293 u25 25) 26),Z2395,Z3247,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4152,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u29 (R u26 Z1486 26) 29),Z2427,(R u124 Z3308 124)⟩,⟨(R u6 Z648 6),Z1789,Z2647,Z3531⟩,⟨Z858,Z2126,Z2805,Z3765⟩,⟨(R u70 Z1103 70),Z2330,(R u57 Z2921 57),Z4038⟩⟩,⟨⟨(R u26 Z424 26),Z1534,Z2462,Z3353⟩,⟨(R u7 Z688 7),(R u6 Z1920 6),Z2700,Z3613⟩,⟨(R u91 Z933 91),(R Z2169 u122 122),Z2823,Z3817⟩,⟨(R u71 Z1153 71),Z2356,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4097⟩⟩,⟨⟨(R u91 Z506 91),(R Z1610 u64 64),(R u57 Z2499 57),Z3415⟩,⟨(R u71 Z729 71),(R u7 Z1971 7),Z2757,Z3665⟩,⟨Z977,Z2224,Z2849,Z3866⟩,⟨Z1194,Z2379,(R (R Z3207 u122 122) u125 125),Z4115⟩⟩,⟨⟨(R Z577 u92 92),(R u97 (R u65 Z1679 65) 97),(R Z2593 u122 122),Z3470⟩,⟨Z777,Z2011,Z2782,Z3729⟩,⟨Z1057,(R Z2271 u100 100),Z2887,Z4015⟩,⟨(R u91 (R u89 Z1362 89) 91),Z2401,(R (R Z3263 u123 123) u125 125),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4139,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u26 Z1389 26),Z2412,(R u124 Z3296 124)⟩,⟨(R u29 Z590 29),(R (R (R Z1716 u2 2) u33 33) u36 36),Z2615,Z3500⟩,⟨(R u1 Z798 1),(R (R Z2059 u72 72) u100 100),Z2787,Z3746⟩,⟨(R u6 Z1076 6),Z2291,Z2902,Z4023⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4158,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u26 Z1494 26),Z2433,Z3318⟩,⟨(R u70 Z661 70),(R (R Z1874 u5 5) u33 33),(R (R Z2668 u36 36) u60 60),Z3564⟩,⟨(R (R (R Z892 u66 66) u81 81) u90 90),Z2139,Z2810,Z3780⟩,⟨(R u7 Z1118 7),Z2336,(R u57 (R u26 Z2953 26) 57),Z4043⟩⟩,⟨⟨(R u26 Z437 26),(R u29 Z1550 29),Z2471,Z3378⟩,⟨(R u7 Z700 7),(R u70 Z1941 70),(R Z2721 u61 61),Z3618⟩,⟨Z953,Z2193,Z2836,Z3829⟩,⟨Z1168,Z2361,(R (R Z3180 u61 61) u64 64),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z527,Z1617,Z2562,Z3432⟩,⟨Z745,(R u71 Z1988 71),Z2762,Z3707⟩,⟨(R Z1002 u92 92),(R (R Z2247 u36 36) u60 60),Z2856,Z3876⟩,⟨(R Z1212 u72 72),Z2386,(R (R Z3232 u61 61) u64 64),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4143,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u29 Z1431 29),Z2418,(R u124 Z3301 124)⟩,⟨Z610,(R (R Z1745 u66 66) u100 100),Z2626,Z3510⟩,⟨(R u1 Z811 1),(R u57 Z2074 57),Z2794,Z3758⟩,⟨(R u70 Z1091 70),Z2304,Z2909,Z4027⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4164,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1500 26),Z2440,Z3327⟩,⟨(R u70 Z670 70),Z1892,(R u124 Z2678 124),Z3570⟩,⟨Z899,Z2143,Z2814,Z3787⟩,⟨(R u7 Z1127 7),Z2341,(R u57 Z3010 57),(R (R Z4090 u36 36) u100 100)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1569,Z2483,Z3385⟩,⟨Z709,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125),Z3633⟩,⟨Z966,Z2205,Z2840,Z3835⟩,⟨Z1176,Z2367,(R Z3184 u64 64),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨Z538,(R Z1635 u92 92),Z2567,Z3441⟩,⟨Z755,(R u71 Z1997 71),Z2767,Z3715⟩,⟨(R u29 Z1013 29),Z2253,Z2863,Z3880⟩,⟨(R u26 (R Z1290 u25 25) 26),Z2390,(R Z3237 u61 61),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4148,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1481,Z2422,Z3305⟩,⟨(R u6 Z638 6),(R (R (R Z1769 u3 3) u33 33) u36 36),(R (R Z2642 u113 113) u123 123),Z3521⟩,⟨Z849,Z2117,Z2801,Z3762⟩,⟨(R u70 Z1099 70),(R (R Z2327 u105 105) u125 125),(R u57 Z2916 57),Z4035⟩⟩,⟨⟨(R u1 Z386 1),(R (R Z1529 u90 90) u93 93),(R Z2459 u64 64),Z3337⟩,⟨(R u70 Z677 70),(R u6 Z1912 6),(R u124 Z2688 124),Z3593⟩,⟨(R (R Z924 u3 3) u27 27),(R (R Z2166 u105 105) u122 122),Z2819,Z3803⟩,⟨(R u71 Z1148 71),Z2346,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4094⟩⟩,⟨⟨Z481,(R Z1584 u93 93),(R u57 Z2490 57),Z3408⟩,⟨(R u71 Z723 71),(R u7 Z1965 7),Z2753,Z3651⟩,⟨Z973,(R (R Z2220 u105 105) u123 123),Z2845,Z3841⟩,⟨(R Z1187 u8 8),Z2372,Z3204,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨Z562,(R Z1639 u92 92),(R (R Z2589 u113 113) u122 122),Z3456⟩,⟨(R Z763 u8 8),(R u71 Z2003 71),Z2776,Z3721⟩,⟨Z1034,(R u124 Z2261 124),(R Z2883 u64 64),Z3884⟩,⟨(R u26 (R Z1294 u25 25) 26),Z2396,(R (R Z3258 u123 123) u125 125),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z4153,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u29 (R u26 Z1487 26) 29),Z2429,(R u124 Z3309 124)⟩,⟨(R u6 Z650 6),(R (R Z1797 u67 67) u100 100),Z2648,Z3545⟩,⟨(R u26 Z860 26),Z2130,Z2806,Z3767⟩,⟨Z1105,Z2331,(R u57 Z2926 57),Z4039⟩⟩,⟨⟨(R u26 Z427 26),(R u29 Z1536 29),Z2464,Z3372⟩,⟨(R u7 Z691 7),(R u6 Z1923 6),Z2704,Z3614⟩,⟨(R u91 Z942 91),Z2170,Z2824,Z3823⟩,⟨(R u71 Z1155 71),Z2357,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z4098⟩⟩,⟨⟨Z507,(R Z1612 u64 64),(R u57 Z2503 57),Z3417⟩,⟨(R u71 Z730 71),(R u7 Z1974 7),Z2758,Z3666⟩,⟨Z984,Z2227,Z2850,Z3868⟩,⟨Z1198,Z2381,(R (R Z3209 u122 122) u125 125),Z4116⟩⟩,⟨⟨(R Z578 u92 92),(R (R (R u97 Z1687 97) u105 105) u113 113),Z2594,Z3472⟩,⟨Z784,Z2019,Z2783,Z3733⟩,⟨(R u6 Z1063 6),Z2276,Z2890,Z4019⟩,⟨(R u91 Z1365 91),Z2404,(R u124 Z3291 124),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4140,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1392,Z2413,(R u124 Z3297 124)⟩,⟨(R u29 Z596 29),(R u97 Z1724 97),Z2616,Z3501⟩,⟨(R u1 Z802 1),(R (R Z2060 u72 72) u100 100),Z2788,Z3749⟩,⟨Z1079,(R Z2297 u61 61),Z2904,Z4024⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4160,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1496,Z2435,Z3319⟩,⟨(R u70 Z664 70),(R (R Z1875 u5 5) u33 33),Z2674,Z3566⟩,⟨(R (R (R Z895 u66 66) u81 81) u90 90),Z2140,Z2811,Z3783⟩,⟨(R u7 Z1120 7),Z2337,(R u57 Z2954 57),Z4044⟩⟩,⟨⟨(R u26 Z440 26),(R u91 Z1565 91),Z2473,Z3380⟩,⟨(R u7 Z701 7),(R u70 Z1946 70),(R Z2722 u61 61),Z3619⟩,⟨Z962,Z2195,Z2837,Z3830⟩,⟨Z1170,Z2362,(R (R Z3181 u61 61) u64 64),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨Z528,Z1622,Z2563,Z3433⟩,⟨Z749,(R u71 Z1991 71),Z2764,Z3708⟩,⟨(R Z1003 u92 92),(R (R Z2248 u36 36) u60 60),Z2857,Z3877⟩,⟨(R Z1213 u72 72),Z2387,(R (R Z3233 u61 61) u64 64),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4145,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R u29 (R Z1450 u25 25) 29) u61 61),Z2419,(R u124 Z3302 124)⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z1746,Z2627,Z3512⟩,⟨(R Z814 u25 25),(R u57 Z2076 57),Z2796,Z3759⟩,⟨(R u70 Z1093 70),(R (R Z2323 u105 105) u125 125),Z2910,Z4028⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4167,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1522,Z2446,Z3328⟩,⟨(R u70 Z673 70),(R u97 Z1895 97),Z2680,Z3581⟩,⟨Z902,Z2154,Z2815,Z3789⟩,⟨(R u71 Z1139 71),Z2342,(R u57 Z3011 57),Z4091⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1570,Z2484,Z3386⟩,⟨(R u71 Z714 71),(R u70 Z1951 70),(R Z2750 u125 125),Z3641⟩,⟨Z967,Z2214,Z2841,Z3837⟩,⟨Z1178,Z2368,Z3198,(R (R Z4108 u36 36) u100 100)⟩⟩,⟨⟨Z550,(R Z1636 u92 92),Z2579,Z3443⟩,⟨Z758,(R u71 Z1999 71),Z2768,Z3716⟩,⟨(R u29 Z1019 29),(R u124 Z2255 124),Z2865,Z3881⟩,⟨(R u26 (R Z1291 u25 25) 26),Z2392,Z3245,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4149,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u29 (R u26 Z1482 26) 29),Z2424,Z3306⟩,⟨(R u6 Z642 6),(R u97 Z1784 97),(R (R Z2644 u113 113) u123 123),Z3522⟩,⟨(R u26 Z854 26),Z2121,Z2802,Z3763⟩,⟨(R u70 Z1100 70),(R (R Z2328 u105 105) u125 125),(R u57 Z2917 57),(R (R Z4036 u36 36) u100 100)⟩⟩,⟨⟨(R Z391 u25 25),(R (R Z1530 u90 90) u93 93),(R Z2460 u64 64),Z3339⟩,⟨(R u70 Z679 70),(R u6 Z1915 6),(R u124 Z2691 124),Z3595⟩,⟨(R u91 Z929 91),(R (R Z2167 u105 105) u122 122),Z2820,Z3806⟩,⟨(R u71 Z1150 71),Z2348,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4095⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z1587,(R u57 Z2493 57),Z3412⟩,⟨(R u71 Z726 71),(R u7 Z1967 7),Z2754,Z3661⟩,⟨Z974,(R (R Z2222 u105 105) u123 123),Z2846,Z3854⟩,⟨Z1190,Z2374,(R (R Z3205 u122 122) u125 125),Z4113⟩⟩,⟨⟨(R Z574 u92 92),(R u97 (R u65 Z1670 65) 97),(R (R Z2591 u113 113) u122 122),Z3462⟩,⟨Z766,(R u71 Z2004 71),Z2780,Z3722⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R u124 Z2265 124),(R Z2884 u64 64),Z3885⟩,⟨(R u91 (R u89 Z1359 89) 91),Z2398,(R (R Z3259 u123 123) u125 125),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4154,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u29 (R u26 Z1488 26) 29),Z2430,Z3310⟩,⟨(R u6 Z651 6),Z1852,Z2651,Z3546⟩,⟨(R u26 Z863 26),Z2132,Z2807,Z3775⟩,⟨Z1110,Z2332,(R (R u57 (R Z2929 u25 25) 57) u61 61),Z4040⟩⟩,⟨⟨(R u26 Z431 26),(R u29 Z1537 29),Z2466,Z3373⟩,⟨(R u7 Z694 7),(R u6 Z1925 6),Z2707,Z3615⟩,⟨(R (R Z947 u67 67) u81 81),Z2171,Z2833,Z3826⟩,⟨(R u71 Z1156 71),Z2358,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4100⟩⟩,⟨⟨(R u91 Z510 91),(R Z1613 u64 64),(R u57 Z2506 57),Z3422⟩,⟨(R u71 Z732 71),(R u7 Z1976 7),Z2759,Z3689⟩,⟨Z987,Z2230,Z2853,Z3873⟩,⟨Z1200,Z2382,(R Z3210 u122 122),Z4117⟩⟩,⟨⟨(R Z579 u92 92),Z1693,Z2595,Z3483⟩,⟨(R Z787 u72 72),Z2025,Z2784,Z3735⟩,⟨(R u6 Z1067 6),Z2280,Z2892,(R (R Z4020 u36 36) u100 100)⟩,⟨(R (R (R u91 Z1373 91) u92 92) u123 123),Z2409,Z3292,Z4135⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825502 ok1825502)
