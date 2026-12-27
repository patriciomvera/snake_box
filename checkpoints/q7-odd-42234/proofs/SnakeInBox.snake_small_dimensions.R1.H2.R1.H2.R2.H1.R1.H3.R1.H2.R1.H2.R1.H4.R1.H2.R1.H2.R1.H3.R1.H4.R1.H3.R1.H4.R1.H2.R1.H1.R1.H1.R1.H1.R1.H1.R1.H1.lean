import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2314365 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195229) (lf 286739) (lf 286739)) (lf 97318524526761) (lf 6107603027) (lf 62129856929895)) (node (node (lf 101715094462613) (lf 3506559) (lf 101715094462613) (lf 101715094462613)) (lf 4362575917) (lf 1117012018962530504) (lf 9445818464107210014928)) (node (node (lf 106113677910173) (lf 125358687682646) (lf 106113677910173) (lf 106113677910173)) (lf 13758963909) (lf 1004422578034032798) (lf 141304224686273)) (node (lf 128104984289417) (lf 13893214411) (lf 9150666052579048063144) (lf 3162411))) (node (node (node (lf 1679517) (lf 3408231) (lf 1679517) (lf 1679517)) (lf 169328817668132) (lf 12544200348022960848916) (lf 110620845065368920025317422)) (node (node (lf 10671595675) (lf 105564391079976) (lf 10671595675) (lf 10671595675)) (lf 1564735) (lf 121510733373595) (lf 141303956054201)) (node (node (lf 3020234789) (lf 1917034) (lf 3020234789) (lf 3020234789)) (lf 1468220762757857351) (lf 1603340847750594596) (lf 3416479)) (node (lf 4094042157) (lf 6241755205) (lf 131407411765419) (lf 3424567))) (node (node (node (lf 1677893651) (lf 3375473) (lf 1677893651) (lf 1677893651)) (lf 8120705081) (lf 12617996333166656897046) (lf 140203773485231)) (node (node (lf 14832345243) (lf 119859653066816) (lf 14832345243) (lf 14832345243)) (lf 1144019871287591070) (lf 12839492372788972978204) (lf 141304224522429)) (node (node (lf 6912532515) (lf 131957099724906) (lf 6912532515) (lf 6912532515)) (lf 48933703852103) (lf 1612345298024710182) (lf 3162383)) (node (lf 1433647) (lf 6376005711) (lf 68727060930661) (lf 3195205))) (node (node (node (lf 5838659603) (lf 3473785) (lf 5838659603) (lf 5838659603)) (lf 136901614182553) (lf 48934106505241) (lf 132507192107241)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 9445602264933595545776) (lf 52232909938719) (lf 141304358756543)) (node (lf 97318121824421) (lf 128107668906181) (lf 132506789404873) (lf 3277083)) (node (lf 12819226795) (lf 16040714439) (lf 130307900350637) (lf 3342673)))) (node (node (node (node (lf 145138219417609) (lf 3277151) (lf 145138219417609) (lf 145138219417609)) (lf 132503030849705) (lf 6107586579) (lf 69826572574823)) (node (node (lf 119307817394325) (lf 109961363914776) (lf 119307817394325) (lf 119307817394325)) (lf 68723839311901) (lf 1117012018828214424) (lf 9445818464106941382832)) (node (node (lf 105563922088092) (lf 136353804124246) (lf 105563922088092) (lf 105563922088092)) (lf 15369609413) (lf 6913040483) (lf 1157564759124345024)) (node (lf 8560118005452542083208) (lf 14698537163) (lf 9150666052578913616040) (lf 3211569))) (node (node (node (lf 647199) (lf 3359083) (lf 647199) (lf 647199)) (lf 4228177943) (lf 119311307415701) (lf 140203907735787)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 122060556427418) (lf 140754200232120)) (node (node (lf 10773348923201055662114) (lf 2080894) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 15503794375) (lf 130307766132933) (lf 3547567)) (node (lf 7315365933) (lf 13758980293) (lf 129758144315562) (lf 3178813))) (node (node (node (lf 5704491029) (lf 3482023) (lf 5704491029) (lf 5704491029)) (lf 4362543145) (lf 122610110881991) (lf 9372026984762366017710)) (node (node (lf 12684861589) (lf 128655746220096) (lf 12684861589) (lf 12684861589)) (lf 11806208975238779568160) (lf 139103053766861) (lf 140754468700348)) (node (node (lf 11678318759) (lf 136355548954736) (lf 11678318759) (lf 11678318759)) (lf 12101460473106039095364) (lf 128108608413863) (lf 3293455)) (node (lf 7449485359) (lf 7449731147) (lf 68727060930605) (lf 3211591))) (node (node (node (lf 10604445847) (lf 3219847) (lf 10604445847) (lf 10604445847)) (lf 136351858360472) (lf 66526426865689) (lf 141303419363561)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 9445602263833815416992) (lf 69825364418591) (lf 140754602934462)) (node (lf 101716705222823) (lf 8560262142083443769540) (lf 128108608430249) (lf 3277089)) (node (lf 16040583343) (lf 62127843434569) (lf 132507057823949) (lf 3473749)))) (node (node (node (node (lf 11275534473) (lf 3342691) (lf 11275534473) (lf 11275534473)) (lf 132504104607917) (lf 51132995624981) (lf 69826572574767)) (node (node (lf 6789122479188201341064) (lf 1245208) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953559213) (lf 52232909905995) (lf 2039929)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (lf 125908377215173) (lf 6913024035) (lf 3187075)) (node (lf 1342097980676988962) (lf 1053962173398221003) (lf 13355938164705535475786) (lf 3375413))) (node (node (node (lf 1695903) (lf 3178861) (lf 1695903) (lf 1695903)) (lf 1396149973103722518) (lf 120960776315028) (lf 132507192058063)) (node (node (lf 4093911069) (lf 128654135607336) (lf 4093911069) (lf 4093911069)) (lf 11732696719620923834398) (lf 51133398294605) (lf 68726792364093)) (node (node (lf 15302230181) (lf 136354743648356) (lf 15302230181) (lf 15302230181)) (lf 14430101703) (lf 1062977070777794724) (lf 3227913)) (node (lf 15906218155) (lf 14832771277) (lf 68727060930667) (lf 3277119))) (node (node (node (lf 14228324501) (lf 3473779) (lf 14228324501) (lf 14228324501)) (lf 8120639529) (lf 118761685827734) (lf 9372022478413690945710)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (lf 106115691389105) (lf 1135028616763703500) (lf 69826438225983)) (node (node (lf 26940786663461) (lf 139654620758136) (lf 26940786663461) (lf 26940786663461)) (lf 128106595147973) (lf 1071984270166769830) (lf 3277077)) (node (lf 4228243495) (lf 14027448523) (lf 110016824881924623630434348) (lf 3457353))) (node (node (node (lf 18143619768341) (lf 3441021) (lf 18143619768341) (lf 18143619768341)) (lf 1548443) (lf 119311441764505) (lf 132507057856721)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 13557612740) (lf 122610245099727) (lf 141304359002361)) (node (lf 128105521160359) (lf 8560262142083443769480) (lf 136904835899593) (lf 3309861)) (node (lf 62126769446959) (lf 114912858317001) (lf 139104127590605) (lf 3408215)))) (node (node (node (node (lf 630813) (lf 3457381) (lf 630813) (lf 630813)) (lf 1080969475564880044) (lf 51132995510293) (lf 69826438324303)) (node (node (lf 7969822190145161576584) (lf 131951596797976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091037) (lf 12765561280206010400794) (lf 206716306915384)) (node (node (lf 10699552938607316860963) (lf 138553095848026) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 47834058006599) (lf 59930162520133) (lf 3260675)) (node (lf 128654538801323) (lf 7315497035) (lf 13355938164155175485482) (lf 3506485))) (node (node (node (lf 1812111379) (lf 3162479) (lf 1812111379) (lf 1812111379)) (lf 466969) (lf 52232775720983) (lf 140203773485287)) (node (node (lf 6241624093) (lf 139649252048936) (lf 6241624093) (lf 6241624093)) (lf 140200686117039) (lf 68725718605853) (lf 1711436585126035516)) (node (node (lf 3154452519) (lf 131956831289446) (lf 3154452519) (lf 3154452519)) (lf 1035945575865450695) (lf 61029808365607) (lf 3244301)) (node (lf 12684992677) (lf 15906611405) (lf 59930565189709) (lf 3408193))) (node (node (node (lf 47830433718291) (lf 3375481) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023577) (lf 48934106603593) (lf 1657386792662171728)) (node (node (lf 2080595991) (lf 1638472) (lf 2080595991) (lf 2080595991)) (lf 141300197728433) (lf 1135028616360984732) (lf 1720444884026638398)) (node (lf 10920724719606218145828) (lf 119310502125705) (lf 136904835916005) (lf 3490073)) (node (lf 11879702695) (lf 13893198023) (lf 132507057873101) (lf 3342667))) (node (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12819194011) (lf 136903762026697) (lf 132507057660081)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042054213) (lf 140202699612319) (lf 141304358969537)) (node (lf 101716168319113) (lf 58829979623499) (lf 136905372803241) (lf 3408169)) (node (lf 11215908654132681343016) (lf 131955422773452) (lf 8855504637150434525356) (lf 3539287))))) (node (node (node (node (node (lf 17314365458) (lf 3277149) (lf 17314365458) (lf 17314365458)) (lf 106114751783085) (lf 5704933395) (lf 69826572574827)) (node (node (lf 101715094462601) (lf 3539327) (lf 101715094462601) (lf 101715094462601)) (lf 4362575901) (lf 977398781112287384) (lf 9445818464107210014896)) (node (node (lf 106113677910169) (lf 126458199326806) (lf 106113677910169) (lf 106113677910169)) (lf 14295834821) (lf 1144036915530088606) (lf 141303956250817)) (node (lf 6789194545579406164104) (lf 14698520779) (lf 8855486620552901755048) (lf 3195179))) (node (node (node (lf 1679533) (lf 3424615) (lf 1679533) (lf 1679533)) (lf 169328817668116) (lf 12544200349672429617172) (lf 110621361578709332567638062)) (node (node (lf 14698127515) (lf 109962437656616) (lf 14698127515) (lf 14698127515)) (lf 4362592303) (lf 122610245001371) (lf 136904835801273)) (node (node (lf 55528357437477) (lf 1966192) (lf 55528357437477) (lf 55528357437477)) (lf 1468229558850879559) (lf 1603336999258325028) (lf 3449251)) (node (lf 7315267629) (lf 7315497029) (lf 130857723322570) (lf 3473719))) (node (node (node (lf 5704425491) (lf 3408241) (lf 5704425491) (lf 5704425491)) (lf 3825541145) (lf 12617969311018801217558) (lf 140203773452495)) (node (node (lf 10805813397) (lf 1572928) (lf 10805813397) (lf 10805813397)) (lf 1581121) (lf 121510733455565) (lf 139104127525053)) (node (node (lf 6912598055) (lf 136355146301546) (lf 6912598055) (lf 6912598055)) (lf 44535120453641) (lf 1612349146650951718) (lf 3211535)) (node (lf 3288719403) (lf 7449747535) (lf 62129722662989) (lf 3227973))) (node (node (node (lf 5838725143) (lf 3506553) (lf 5838725143) (lf 5838725143)) (lf 105565532782744) (lf 66526426882073) (lf 141303419363565)) (node (node (lf 6375858207) (lf 136352864600136) (lf 6375858207) (lf 6375858207)) (lf 9445602264933595545760) (lf 69825364451407) (lf 140203773386943)) (node (lf 101716168335525) (lf 119310502109321) (lf 132506789404841) (lf 3178785)) (node (lf 16040452267) (lf 16040845519) (lf 139104127639757) (lf 3375445)))) (node (node (node (node (lf 145140366901257) (lf 3318163) (lf 145140366901257) (lf 145140366901257)) (lf 132504104607919) (lf 1744981) (lf 62129856897103)) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (lf 8389107757) (lf 1794139) (lf 9445818463007429755056)) (node (node (lf 105563922088088) (lf 138552827412566) (lf 105563922088088) (lf 105563922088088)) (lf 15369674949) (lf 7181475939) (lf 1157564758855909568)) (node (lf 8560118009301034123400) (lf 15772278987) (lf 1925227) (lf 3260721))) (node (node (node (lf 647215) (lf 3391851) (lf 647215) (lf 647215)) (lf 170428463513638) (lf 121510330671253) (lf 132507192090831)) (node (node (lf 1946378261) (lf 1376296) (lf 1946378261) (lf 1946378261)) (lf 69823350956063) (lf 120960977551514) (lf 136904768684216)) (node (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 118211393167559) (lf 128108474179749) (lf 3383707)) (node (lf 11879686315) (lf 14832738507) (lf 130857655943338) (lf 3195197))) (node (node (node (lf 10182981046451145187346) (lf 3359091) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4362543129) (lf 122609976533143) (lf 8855513644349823500462)) (node (node (lf 14832345237) (lf 131954281152576) (lf 14832345237) (lf 14832345237)) (lf 11806208975238779502624) (lf 139103053766813) (lf 139104060407996)) (node (node (lf 15436415143) (lf 138554572243056) (lf 15436415143) (lf 15436415143)) (lf 12101460469257547055112) (lf 131407143297191) (lf 3326223)) (node (lf 3154468903) (lf 6375989319) (lf 68726792429645) (lf 3227975))) (node (node (node (lf 14362542231) (lf 3375485) (lf 14362542231) (lf 14362542231)) (lf 1564861) (lf 66526426767385) (lf 141303419363537)) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (lf 1630405) (lf 12913148743045081579550) (lf 1153061708313116862)) (node (lf 97318121824393) (lf 7969930299079227113608) (lf 136905372803301) (lf 3391779)) (node (lf 8781505959783715651750) (lf 62127843418185) (lf 132507057823917) (lf 3490133)))) (node (node (node (node (lf 13423018121) (lf 3375461) (lf 13423018121) (lf 13423018121)) (lf 132504104607913) (lf 46734814781461) (lf 69826438324327)) (node (node (lf 7969714099905612644488) (lf 125354526933016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953559197) (lf 12765570287955625001034) (lf 25233924184)) (node (node (lf 6644080675) (lf 126458467762266) (lf 6644080675) (lf 6644080675)) (lf 125908377247941) (lf 7181459491) (lf 3195139)) (node (lf 11745468587) (lf 1679437) (lf 13355938164705535475754) (lf 3391797))) (node (node (node (lf 1695919) (lf 3244397) (lf 1695919) (lf 1695919)) (lf 1515577) (lf 118761551593620) (lf 132507192058031)) (node (node (lf 6241394717) (lf 131952670539816) (lf 6241394717) (lf 6241394717)) (lf 12953575599) (lf 68725718605909) (lf 208915598770268)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 15503843527) (lf 127558718357668) (lf 3260681)) (node (lf 11879686309) (lf 15906513101) (lf 62129722712141) (lf 3309887))) (node (node (node (lf 14228357269) (lf 3506547) (lf 14228357269) (lf 14228357269)) (lf 8120639513) (lf 999917878962077846) (lf 1974385)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (lf 141300197744817) (lf 995415378645057692) (lf 210015244632158)) (node (node (lf 31338833174565) (lf 139654889193596) (lf 31338833174565) (lf 31338833174565)) (lf 119311039013063) (lf 127558852591782) (lf 3211543)) (node (lf 7449468967) (lf 14027448519) (lf 110016824868412175078228012) (lf 3162443))) (node (node (node (lf 13745439023113) (lf 3473789) (lf 13745439023113) (lf 13745439023113)) (lf 12684976283) (lf 136903762043081) (lf 132507057856689)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 140202699612375) (lf 141304359002353)) (node (lf 128104447402121) (lf 8560262142083443753096) (lf 136904835899561) (lf 3162407)) (node (lf 62125695672361) (lf 132505178595529) (lf 139104127590573) (lf 3424599)))) (node (node (node (node (lf 630829) (lf 3506533) (lf 630829) (lf 630829)) (lf 1080969475564880040) (lf 12544200349672429731908) (lf 69826438324271)) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139101174472877) (lf 12765570287405265141786) (lf 206716306915384)) (node (node (lf 1351717) (lf 139652607492186) (lf 1351717) (lf 1351717)) (lf 56630151028807) (lf 59930162520101) (lf 3293443)) (node (lf 1417261) (lf 5436448837) (lf 131407546245323) (lf 3522869))) (node (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (lf 991289) (lf 52232641470535) (lf 131407411994831)) (node (node (lf 10805813403) (lf 109964048269376) (lf 10805813403) (lf 10805813403)) (lf 140200686117023) (lf 68725718556749) (lf 1711436585126035516)) (node (node (lf 56628003282983) (lf 136354877866086) (lf 56628003282983) (lf 56628003282983)) (lf 1646665) (lf 56631493189671) (lf 3260685)) (node (lf 15906218149) (lf 8707854109071898132676) (lf 59930565189677) (lf 3440961))) (node (node (node (lf 2080579607) (lf 3408249) (lf 2080579607) (lf 2080579607)) (lf 106115288604825) (lf 66526426882133) (lf 1657386792662171696)) (node (node (lf 4228112411) (lf 125357748158536) (lf 4228112411) (lf 4228112411)) (lf 141300197695665) (lf 1826911) (lf 1720444884026638398)) (node (lf 10920724715757726105608) (lf 128106595147913) (lf 128108608659657) (lf 3162395)) (node (lf 12819243183) (lf 14966972619) (lf 132507057873069) (lf 3178833))) (node (node (node (lf 84628054252200188107194376) (lf 3408255) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1400987) (lf 119311307448473) (lf 141303419314385)) (node (node (lf 1297054836638056472) (lf 139652204838996) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 55531042086981) (lf 140202699579599) (lf 141304358904001)) (node (lf 128105521160357) (lf 58829979639883) (lf 132506789159081) (lf 3424553)) (node (lf 11216124826914795126824) (lf 131955422773448) (lf 9298240007368015970476) (lf 3359067))))) (node (node (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (lf 132503030849709) (lf 6107619411) (lf 62129856929871)) (node (node (lf 119307280507017) (lf 92369177608216) (lf 119307280507017) (lf 119307280507017)) (lf 8389140541) (lf 1117012018962530456) (lf 8892402629997261095088)) (node (node (lf 106113677893785) (lf 128657222615126) (lf 106113677893785) (lf 106113677893785)) (lf 15369576645) (lf 1144036915530023070) (lf 1157564759124410608)) (node (lf 8560118009301034123428) (lf 15772262603) (lf 9150634525732254580904) (lf 3309867))) (node (node (node (lf 13691617436) (lf 3457383) (lf 13691617436) (lf 13691617436)) (lf 169328549068820) (lf 121510599237829) (lf 110621361574202983892762670)) (node (node (lf 14698143899) (lf 116559507521576) (lf 14698143899) (lf 14698143899)) (lf 4362592287) (lf 122060556427466) (lf 140754200363224)) (node (node (lf 6778331173) (lf 2031736) (lf 6778331173) (lf 6778331173)) (lf 13893181639) (lf 13134568224772871192612) (lf 3482023)) (node (lf 4094009381) (lf 7315628109) (lf 130857723322538) (lf 3506487))) (node (node (node (lf 1946361877) (lf 3441009) (lf 1946361877) (lf 1946361877)) (lf 8120639529) (lf 12617996333166656798742) (lf 140203773452463)) (node (node (lf 12684894365) (lf 125357211287616) (lf 12684894365) (lf 12684894365)) (lf 35738356260913) (lf 139103053766869) (lf 140754468831452)) (node (node (lf 10847144907794660253730) (lf 138554169589866) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 44535120437257) (lf 13208364209366475784230) (lf 3244303)) (node (lf 3288719399) (lf 5302214727) (lf 62129722662957) (lf 3342661))) (node (node (node (lf 10256777031044749778962) (lf 3539321) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 136352328261800) (lf 66526426865737) (lf 132507192107217)) (node (node (lf 10805829787) (lf 138551887888456) (lf 10805829787) (lf 10805829787)) (lf 9445602264933595480224) (lf 69825364451359) (lf 140754603065566)) (node (lf 92919941079177) (lf 128106595131529) (lf 136904835915977) (lf 3211553)) (node (lf 12819226791) (lf 8781650092566125297862) (lf 139104127639725) (lf 3391829)))) (node (node (node (node (lf 145140367032329) (lf 3342687) (lf 145140367032329) (lf 145140367032329)) (lf 106114751766697) (lf 48933972369429) (lf 62129856897071)) (node (node (lf 119307280490633) (lf 117657945423896) (lf 119307280490633) (lf 119307280490633)) (lf 8389107741) (lf 52233044189259) (lf 811091)) (node (node (lf 105563922071704) (lf 139652339056726) (lf 105563922071704) (lf 105563922071704)) (lf 117111747322053) (lf 6778806307) (lf 1157563659344281792)) (node (lf 8560118009301034107016) (lf 129207314800843) (lf 61030076801099) (lf 3309873))) (node (node (node (lf 148439304618014) (lf 3441003) (lf 148439304618014) (lf 148439304618014)) (lf 170428463513622) (lf 120960776315076) (lf 132507192090799)) (node (node (lf 4093878299) (lf 125355600674856) (lf 4093878299) (lf 4093878299)) (lf 8523341871) (lf 122060489179290) (lf 1153058409375531192)) (node (node (lf 11544101029) (lf 128658162139236) (lf 11544101029) (lf 11544101029)) (lf 127007486189767) (lf 129757943210180) (lf 3178761)) (node (lf 11611234469) (lf 15906480331) (lf 1941613) (lf 3277117))) (node (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (lf 8120705081) (lf 122060287959238) (lf 9372026984762365821102)) (node (node (lf 14832607389) (lf 136352327729216) (lf 14832607389) (lf 14832607389)) (lf 11806208975238511067168) (lf 139103053717709) (lf 1153060608667254972)) (node (node (lf 15436464295) (lf 139654083887216) (lf 15436464295) (lf 15436464295)) (lf 12101460473106039095304) (lf 130857454854342) (lf 3178773)) (node (lf 4228243499) (lf 7449731143) (lf 68726792429613) (lf 3342663))) (node (node (node (lf 14362591383) (lf 3391869) (lf 14362591383) (lf 14362591383)) (lf 12819341467) (lf 119311441764553) (lf 141303419363505)) (node (node (lf 10671579287) (lf 1736788) (lf 10671579287) (lf 10671579287)) (lf 1663173) (lf 12913288357382577569822) (lf 1153061708313116862)) (node (lf 128104984289447) (lf 8560226109437932765320) (lf 132506789388489) (lf 3178789)) (node (lf 1450033) (lf 1513254010252525640) (lf 139104396091597) (lf 3539285)))) (node (node (node (node (lf 13423149193) (lf 3391845) (lf 13423149193) (lf 13423149193)) (lf 864788446912544936) (lf 51133264076821) (lf 61030076833871)) (node (node (lf 7969822190145161576596) (lf 126454038577176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16980123837) (lf 12765570287955625000986) (lf 25233924152)) (node (node (lf 2886000675) (lf 131956025983066) (lf 2886000675) (lf 2886000675)) (lf 1026937276964864197) (lf 13060772241828668530722) (lf 3219847)) (node (lf 15772000427) (lf 5167996997) (lf 13355938164705535279146) (lf 3424565))) (node (node (node (lf 13825851550) (lf 3309933) (lf 13825851550) (lf 13825851550)) (lf 532537) (lf 120960574849172) (lf 140203907735759)) (node (node (lf 4093878293) (lf 136350717116456) (lf 4093878293) (lf 4093878293)) (lf 12953575583) (lf 51133398294557) (lf 208915598770236)) (node (node (lf 2751782947) (lf 139653278580836) (lf 2751782947) (lf 2751782947)) (lf 15503909063) (lf 129757741613220) (lf 3178765)) (node (lf 12685025453) (lf 14832738501) (lf 62129722712109) (lf 3350935))) (node (node (node (lf 1237015) (lf 3539315) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 122060220711062) (lf 62129856946257)) (node (node (lf 4228128799) (lf 117661166649416) (lf 4228128799) (lf 4228128799)) (lf 106115557171377) (lf 1135028616763703452) (lf 210015244632126)) (node (lf 26940786663433) (lf 114912455614601) (lf 130857387475110) (lf 3227927)) (node (lf 7449600047) (lf 14966989007) (lf 132507057873125) (lf 3195211))) (node (node (node (lf 48929945346069) (lf 3539325) (lf 48929945346069) (lf 48929945346069)) (lf 1564843) (lf 119311441666201) (lf 141303419347153)) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (lf 46734412161093) (lf 122610245099679) (lf 141304359002305)) (node (lf 101716705222821) (lf 1663051) (lf 128108474212521) (lf 3211559)) (node (lf 62126769446957) (lf 132505178579145) (lf 9298240007368016167116) (lf 3473751)))) (node (node (node (node (lf 147339658756124) (lf 3539301) (lf 147339658756124) (lf 147339658756124)) (lf 4093943829) (lf 12544200349672429731860) (lf 69826438291535)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 139101174472861) (lf 122610379350219) (lf 141303956185305)) (node (node (lf 2751766563) (lf 1867876) (lf 2751766563) (lf 2751766563)) (lf 56630687899719) (lf 55531981545509) (lf 3326211)) (node (lf 3020251173) (lf 6241787981) (lf 131407546245291) (lf 3359031))) (node (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (lf 4362543145) (lf 47834326425623) (lf 131407411994799)) (node (node (lf 10537361557) (lf 116561118134336) (lf 10537361557) (lf 10537361557)) (lf 17114325167) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 6912548903) (lf 138553901154406) (lf 6912548903) (lf 6912548903)) (lf 44535120453701) (lf 1612349146651181126) (lf 3293453)) (node (lf 15906349229) (lf 1695823) (lf 68726792478797) (lf 3522881))) (node (node (node (lf 5838675991) (lf 3424633) (lf 5838675991) (lf 5838675991)) (lf 136902151184553) (lf 48934106603545) (lf 1657386792661942320)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (lf 141300197695649) (lf 52232909938767) (lf 141304358887647)) (node (lf 10920724719606218145800) (lf 119311039013061) (lf 128108608659625) (lf 3195163)) (node (lf 16040468655) (lf 16040714443) (lf 139104127639781) (lf 3211601))) (node (node (node (lf 88520954929301) (lf 3441023) (lf 88520954929301) (lf 88520954929301)) (lf 104466222497946) (lf 136903762026649) (lf 141303419314353)) (node (node (lf 1297071879269629980) (lf 119861129461846) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 1459212463857270853) (lf 140202699579551) (lf 141304224751857)) (node (lf 128104447385737) (lf 1486237360290627659) (lf 136904835670185) (lf 3457321)) (node (lf 11216124835161333678124) (lf 131955422757064) (lf 9298240007367613317292) (lf 3391835))))) (node (node (node (node (node (lf 40134926082057) (lf 3162463) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 5839151123) (lf 62129856929839)) (node (node (lf 119309428007063) (lf 105563317338136) (lf 119309428007063) (lf 119309428007063)) (lf 68723839311917) (lf 1117012018962432152) (lf 9445818464107209818288)) (node (node (lf 88521290514584) (lf 131955757547606) (lf 88521290514584) (lf 88521290514584)) (lf 14295867589) (lf 1144036915261587614) (lf 1157564759124410560)) (node (lf 8560081976655523119240) (lf 129207314784459) (lf 9150666052579047833768) (lf 3178801))) (node (node (node (lf 385055) (lf 3539303) (lf 385055) (lf 385055)) (lf 169328817504276) (lf 121510599237781) (lf 132507192090855)) (node (node (lf 119857371906203) (lf 117659019165736) (lf 119857371906203) (lf 119857371906203)) (lf 8523358271) (lf 999920078253801626) (lf 140754200363192)) (node (node (lf 6778363941) (lf 2064508) (lf 6778363941) (lf 6778363941)) (lf 14430052551) (lf 1603340847750348836) (lf 3514795)) (node (lf 7315234853) (lf 14027432139) (lf 1071986469458493610) (lf 3522871))) (node (node (node (lf 5704458261) (lf 3457393) (lf 5704458261) (lf 5704458261)) (lf 8120639513) (lf 12617996332616565440534) (lf 9372026984762366017742)) (node (node (lf 14832378013) (lf 126456722931776) (lf 14832378013) (lf 14832378013)) (lf 11806208975238779568176) (lf 121510733455517) (lf 140754468831420)) (node (node (lf 127005338443943) (lf 139653681234026) (lf 127005338443943) (lf 127005338443943)) (lf 48933703852041) (lf 131407277777095) (lf 3260687)) (node (lf 4228259887) (lf 6375989323) (lf 68727060930637) (lf 3162439))) (node (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (lf 136352328261784) (lf 48933972287513) (lf 132507192107185)) (node (node (lf 10805829783) (lf 139651399532616) (lf 10805829783) (lf 10805829783)) (lf 9445602264933327044768) (lf 69825364418639) (lf 140754603065534)) (node (lf 128104447402149) (lf 128107668971721) (lf 136904835915945) (lf 3244321)) (node (lf 16040452263) (lf 1712209) (lf 139104396091621) (lf 3424597)))) (node (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833321) (lf 51132995625029) (lf 69826572574799)) (node (node (lf 119309428007061) (lf 119856968712216) (lf 119309428007061) (lf 119309428007061)) (lf 11658900736126696652828) (lf 51133398278219) (lf 24831082578)) (node (node (lf 2617548835) (lf 1785946) (lf 2617548835) (lf 2617548835)) (lf 125907840344261) (lf 7181492323) (lf 3162371)) (node (lf 1400875) (lf 15772377291) (lf 61030076801067) (lf 3326257))) (node (node (node (lf 1433759) (lf 3457387) (lf 1433759) (lf 1433759)) (lf 170428060712982) (lf 990910679573102740) (lf 140203907735783)) (node (node (lf 2214830101) (lf 126455112319016) (lf 2214830101) (lf 2214830101)) (lf 8523341855) (lf 1810525) (lf 2072701)) (node (node (lf 15302197413) (lf 131956697071716) (lf 15302197413) (lf 15302197413)) (lf 127008023060679) (lf 129757943210148) (lf 3211529)) (node (lf 12684992683) (lf 14027432133) (lf 62129722712165) (lf 3309885))) (node (node (node (lf 10470228117) (lf 3424627) (lf 10470228117) (lf 10470228117)) (lf 3825541145) (lf 122060287959190) (lf 9372026984762097385646)) (node (node (lf 8117414157133615939732) (lf 138551351017536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208974138999439392) (lf 139103053717661) (lf 2089087)) (node (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (lf 12101460473106039078920) (lf 130857454854310) (lf 3227925)) (node (lf 7449468971) (lf 7449862223) (lf 110016382146554406048989228) (lf 3424585))) (node (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 1548459) (lf 136903762043093) (lf 141303419347177)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 1663175) (lf 12913288357382309134366) (lf 140203706269886)) (node (lf 101716168335497) (lf 8560262138234951729288) (lf 132506789388457) (lf 3227941)) (node (lf 62125695688745) (lf 1513271052884099148) (lf 139104396091565) (lf 3359063)))) (node (node (node (node (lf 368669) (lf 3424613) (lf 368669) (lf 368669)) (lf 1080961229026328744) (lf 48933972254741) (lf 61030076833839)) (node (node (lf 7969822186296669536392) (lf 128653061865496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980091053) (lf 12765570287955624935450) (lf 206716306915384)) (node (node (lf 6644097059) (lf 136354072559706) (lf 6644097059) (lf 6644097059)) (lf 1630279) (lf 1876069) (lf 3227907)) (node (lf 15772016811) (lf 6241755211) (lf 13355929156955920744490) (lf 3473717))) (node (node (node (lf 1543675923) (lf 3342701) (lf 1543675923) (lf 1543675923)) (lf 466985) (lf 1761367) (lf 140203907735727)) (node (node (lf 6241361941) (lf 138549740404776) (lf 6241361941) (lf 6241361941)) (lf 17114341567) (lf 68725718605901) (lf 208915598639164)) (node (node (lf 56627600613411) (lf 128658296356966) (lf 56627600613411) (lf 56627600613411)) (lf 127008023109831) (lf 1892455) (lf 3195149)) (node (lf 15906250925) (lf 15906480325) (lf 68726792478821) (lf 3375425))) (node (node (node (lf 1677910035) (lf 3252619) (lf 1677910035) (lf 1677910035)) (lf 66524816023593) (lf 1777753) (lf 62129856946225)) (node (node (lf 6375612447) (lf 119860189937736) (lf 6375612447) (lf 6375612447)) (lf 141300197728441) (lf 1135028616763637916) (lf 210015244501054)) (node (lf 26940786647049) (lf 128107668906183) (lf 132506789404901) (lf 3375385)) (node (lf 11879702699) (lf 16040730831) (lf 139104396091627) (lf 3244363))) (node (node (node (lf 84628054252200188107210772) (lf 3359103) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1564827) (lf 136903762043033) (lf 141303419347121)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (lf 55530505183301) (lf 140202699612367) (lf 141304358969585)) (node (lf 128104984289445) (lf 50033081294923) (lf 136905372803273) (lf 3309863)) (node (lf 62126769446953) (lf 114912791199944) (lf 9298240007368016167084) (lf 3490135)))) (node (node (node (node (lf 1417373) (lf 3359079) (lf 1417373) (lf 1417373)) (lf 1387141674337337364) (lf 12544182333624451366932) (lf 69826438291503)) (node (node (lf 1270031589472165906) (lf 139648178307096) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1135012671898615964) (lf 122610379350171) (lf 141303956185273)) (node (node (lf 6778298403) (lf 1884262) (lf 6778298403) (lf 6778298403)) (lf 56630687948871) (lf 1603340847750594628) (lf 3350935)) (node (lf 3288703013) (lf 7315529805) (lf 130307900137643) (lf 3408183))) (node (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (lf 4362543129) (lf 12617996333166656897094) (lf 140203773485263)) (node (node (lf 12684861595) (lf 117660629778496) (lf 12684861595) (lf 12684861595)) (lf 17114325151) (lf 12839352759550854397980) (lf 141304224653501)) (node (node (lf 56628003266595) (lf 139653412798566) (lf 56628003266595) (lf 56628003266595)) (lf 40136939708425) (lf 1612349146651181094) (lf 3326221)) (node (lf 8707709976289488486564) (lf 5436465223) (lf 68726792478765) (lf 3547567))) (node (node (node (lf 2080563219) (lf 3449251) (lf 2080563219) (lf 2080563219)) (lf 136902151184537) (lf 66526426882121) (lf 1657386792527724592)) (node (node (lf 4228112407) (lf 128656283091016) (lf 4228112407) (lf 4228112407)) (lf 7121298999747529801888) (lf 69825364451415) (lf 141304358887615)) (node (lf 10920724719606218129416) (lf 128107132035269) (lf 136905372803303) (lf 3244315)) (node (lf 11745452199) (lf 14966972615) (lf 130307900350669) (lf 3293521))) (node (node (node (lf 84122774184073) (lf 3473791) (lf 84122774184073) (lf 84122774184073)) (lf 1548349) (lf 136903761928345) (lf 132506789224625)) (node (node (lf 88521357631641) (lf 1753174) (lf 88521357631641) (lf 88521357631641)) (lf 1459221259950293061) (lf 1144036915530088654) (lf 141304224751809)) (node (lf 128105521225897) (lf 1486246156383649867) (lf 9150666052579048063176) (lf 3522857)) (node (lf 11216124835161333661736) (lf 5839167571) (lf 1957999) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p2314365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc29e4b53957a1e425a8c6030da52d3e26284a4969b14845a5c813168f1cac5a34b498bfe1b925a3c84b0d1d2d1613f86ca96870ffc20e4b4195c2148259fc9c90a41259e34789670d311ef637986c68e531ca43de4b3d8c2614f24b4c969102d2cee18e85409673184c29f4b3785ee147a59ac5b70d692cce09e85409663142c2dc82fb0a3d2cbe37e86c4965b0a9c391c22b0f421c8c43e86d49657142c594c5af0a3d1c4e43487128e871d0c0164b27834a067c1674b2580ba08ba591c2950d8d2c86152806304592c7e2cc859307320df258ec5b712f12c6e3098ace94cb011c5324b198ad2153239ac73500392c5e4b5885c962b0ffc023841c93330be428f47118e222662589c31d087d2c46431872708392c3e14286b6961b011c1114b0b8a3e25ac40b4b098b622c1e359886d0e42216c3494b0585f2147c40c841a960700b43108749101620f23e9c8670fa52c063808aff147229562f68a5495ff1b2436384cf154928e614e8a3895fb0ecc1d7852c95b70cdc56d4afb866a2be62a685530c66052257bc47311fd2bd6319868895e32bb42f885f315e12bce57685ef0bda2bc6414802515df0a743644aed8d8a1b1c14d882895d7093c003807a95d3243423788fa934b039c07982e49053132c4d246b98d7221ac395882910961644248868e8ddb0ae431b86ec95cf0cb42a64ae588e211424e3c9c70d3127ae31989ea95c7218434a4a83818e0ee45414ae193921a4a56fc87d15bb29dc34947d190921f4256dc6310a992b662d6852c8fd71fac34a4ad7862e155256ac13304552b4e517885a95a306e40124acf854e1b52566c4770d552b2e3598ac9944a21aa563c62913bd2b1643c881295870a9c36b4ac1941a10fa3f9c85f0fe52afe4d7843e957b21e43f74abb93fe204a3d8c74710761ec23d5c8690f552ae62878a8b863a14f2406c3c11515201e43388068e97203438fc02d0e3e1d2a55bc2950d912ad630e86d295670c9c2284ab18bd200923bfc7290efd1dee42f877a955f28944094aad95461ada555c32f08a12aa6188852c954f17b43454aa58bda2a0a551c9690f292a864b487e6953f182454ec5090a792a6e284854095332a143bc4a9789f62a5632186e495270cbc2a64a9183ca00d24d4c9a910ed2a3e2af86a4951b0c5c29e4a8b87861b4a544c7a9051d1e4e4378792950f289436a4a8590de2052541c5ef00491d664078758950315dc35245458c26151253fc87d0e461e841154a7d861a10b253dc79d10f21eda53cc69514ef1c8c42e475b90ce1d6a53ac85d10be1eea539c0f7058129c636b83cf0da929be153822a8ebb21a43ae4a6d871e12aa535c43f079a1b4a534c60f0da5299e43089c10a7d29961ff841e8efb1e5c0ad87258e4a1df2531c68f0f2221e44254a6189e2297e1c684ac94bb17cc0124a5b8df229662b3825d0d4d295e31786e694ab13343624a538d6e294642d8a4f90de21b2526c46f0d55292e23786a8949311bc3524a478e422082522c4db089d290e27a8454948317fc2a74a3f871e12b23cdc7290f3528f631786e4947718dc01a4a398536009251bca270d2d28d634c87eb90b621bc3c982248e4f1c9c3f54a338dfe1aa2518c41f1033206442487e88f331fac4078798945f21bc3f24a2d936a1e5a515c30b085928a6304869b0daa289e42c8a2590f221da511c9ff10b1288642e885f1089287e2798454943b0c6c29e4a1b8a12148a50cc6f50d89281e1978a06942f15643524a158bba1b1a509c4790d49284618f843f079e14f2507c43f0db628363f9885f10f9282e19785528f97215c3e54a09880a137418f843e940f11b42284a05938e1e4a501c32f0aca154a500c237027a08942a0879113ff21e440f49fd85f2148a4fdc5090a4127e606684d707560ee42d449f788021a3a4eac3ab13a927d6237844e80e321dc43e872b0e461e443db87a104460b24038822c93e714cc29783b70bd600924f0c3e113c127c632289ef87c200d24f6c50b0b5e164a4f5c631006927a631385aa93cf142c2db859093cb142c2db89790b2221ac4f1c879105127860f4803493bf1bdc37249dd8a1616624edc3ad036200924ecc601123d275e13884aa93ab0eb436249d384e212a24e8c19304f9273e15f82bd0069273631a89cb8de61b924e4c815138f21bc42d49c580c601844df49c3808e22424e0c849104926fe0a0814312df25bc00149bd844226ee08d853493730afc27e86ee936f09bc36549b58e4a20624d9c05d045926c609e822a935f26a43f749ad89f226ae27b803493531cac3f149a78a6a14b42b9812c9323000c0938990934b132401249a3853226024d0c6f10dd1267e320863f00691d0e3a18737803a1c5638a8736933b180429f499b8e22010c4ccc70f0005265e1c785a8932b01244c9c0031323007438788670e69263e433870e931b08ac4c5c859131321e43ce49878de21b9a4c2c7ef0e56216434949838fa6219c3ed49818bca178c012497f871a25f627b84a492f717044bcc2850d6925de197844c92eb0be446c4973864a25c61c482f092df00b438988690e8525b63a1802c92d71acc4b4c72310e1259e425887910b1259617685a292c70dc41b783af07f125864ae88c292bf255c34b495d84821a524adc45712ae10b4188895991fe117c46c4957924a23b44aac45b11fd) (ReplayFast.packedGroup 6 0x1dae40787f68d1f2154347474990a61a3a3a3c84f0d1d1cfe428868e8a2b204428a41198ed60462016c74900591cee3a3802c803b1cfc00e47398e72007238ec73b0039000e38e80028e371c6c00147198e32000a38bc717000527de28589f680e308e403847b18c121ec2615c45f18552fae2e08bea9577142455d495f92be2492677c25316d12bce3808af292b71a444ad4c1b8a12306a676c60115711516287854498e7098463946ed8df61bb2675c2410d2d33a62b88b6e99cf1bfc591470f8a12144400181290e1e219c3b64ce583560862671c0cd09b2008c14f4ce1801e026260cc3370aa921de43b86d4909b21bc4268c18991b09746464cdf8bae1b1a66ec38d0b45336e08282e899b30f8c1ea868899af1a0c1eb868a99ab0a8462c86d499a70cf432c498b93161a5a668c1330e45333e1c6863b0b4533363048bc299970cac2264cc9832a16a2663c2391365212612e8703170d20be424882e90db21b434b4cc582ca0db2661c00f01353306095818c997f09745c34cbd84421e5642f87949977216c415c86f105532e6502869682c305842a7486d90da216a65bc40511d12a0e3638a830d9132d62ec85db004932ce0d0819f044132c64c086c68e831d040164caf83620662656c31d187d32ae31486e6995317fc26d86ea994f0a3435b4ca583aa074c1154ca3808a0a341114ca1816e088a39ec01d10161cf264fc4df193b101421f4c9b8d1a147a64cc3350aa9325e2d68534992b16c435a4c9381d60b9a648c05d047208bc3d28444991f293c3f84c8d8af21a9a645c0c70049322623b86a8990f01541174c858ae61aaa641c3350a991c4e38980028e2b07e400e87150f111f0e42b87c29903051c2a94c7f838e07141154c7d807e088a3e0c8690f8131ee2d788f298f302f40294c77862e154263ac3c30cbd31ce007847f013131c656486b498df0ca42a6486d90de21b435a4c6d8c721bba635c0f500d931a60cc827c98cf0504288853e8f63182c306802d0f620ac2632c3ad0bf5318e30986d298c3065413e4c5f835a04c262ec3050a59316e3698c5990fa217642f885d18a5315e27986ee902b20544378c5590b6314e11d869498a315f45b74c4f864e1132623c317188d313607280bb020d312e5118692989312bc5d14c3f987e14f2623c3e706d5311632d811b03da060a5c3c5730d4d207e5c3881e98870e2c1784c41880a23aa61fc68d088530f632d86b51877293c4214ab1861e14b22fbc5eb156117d62fa80230bed1f1e43387c698730bf42934c378a12182429f4c358042007c2fc4c33894a06f4618c0bf185f27540124c2d81e603dc4fa4c2b863a1a4c5af844498530abc613c4e90dad309602e84610885308e34b8c21940a088260fc4cf099a00920bcc17b02f20dca60ec3bf087d306e34a8a230a813066287868e982f0ecc1fb4b058a122c12608cc110dee302460ac63718270af43734c1189f62732607c47315013036237843093ef0be44fb851f136a2142605c3b10d0d302601a89cf09fa1ba2601c12518062dda603c0f308a93016284850b126d1d064338740980728b41104abb8a7a2aec28f4c0181922a925b3c68f16ce10fa5ffc6ef0dca0adc386483990ce20e25fec12117f70a041104bf9883620642914bf784ee12b25fac6f10dc92fce37b86a497e316dc3594bef83ee197a5f6c5c117d91f9e42f87e697db0be44b5c41b12d61f9a5f5c6b312d2148240bc85f102d2fa608d822497cf1be43544be5854e2f7a5f1c703151d2f8613186aa97bf2c3c11a8bd897bb170454f8b8b0d651f3e42f87ce97b711b44bb4bd990e21efe3d0822c8f4f1efc3d34bd7866a01a422a4bd58c721b925e9c5090b8226625e8c25b05bd2f3e37a8ba6947b1bcc51e4bcd93821fd25e5c6931793289c3694bc790961b4a5e2c5590a9d2e5643785ad17292f0e36a8bc1944e1a52423c849108d2b7632c8add10892efe3498ad308352ef62b68aa8977716bc5da4bb98c120c745dbcac10da52ed628585209767157429642298452150a5d8c22d138a08aa3a2c74500592ebe18e8442975b02ac04f4bab8aae14b25d4c31d104b10fc3fa8849104a14f25d3c2b70dd12e961298696974716c43594ba194f22c3a5cfc38f132e09ec2564b9d86162e6e296854705e12e662e0851e972f10145ae4aad955a088258bcb170d311c863908b9590da1aca5c9c82117231c84426868e931f000c4c78762971f18243694b8d8d2a170458b4b8b93fe21aa5c4c8750f36088243bc877170f21e44204b858c9e168a5c1cac90d6d2e063598b7f95921b4a53cca7910e12df6300850f0a792dee2ba826896ab0c5c5aa4b79807e0bcc2194b77824a27ea562c2b70dcd1e76562879c96eb054432d4b738b5a147a5b8c32f0aca11cc1b84b6f88e61aaa5b6c047044929fe09e853e948f04f4347853f148e21324e3c2a714fe2b0a3d0c85f0f41212e43e882390be208a395c125044228b44fe44178d1e212c39587911026089420b85228fcb271c3f24b6b90b61a5a5b4c469008e2c46588869884b311a412c86968f4b1fdc40787a496cf1fc4437884c96cb0ffc18e82f9087e26bc20d4abf957e2d0a5b1c1f702b92d8618b836a96bf2af442c4b5d80ba11023f7c7e300ba1cac3f7844096a72d4c1114b5b83ee196a5acc27f04412d5e1ff841a96ab)) (q (ReplayFast.packedGroup 6 0xf2c1cd83ec8f13182428485c110fa21ec43f88171046293c42389fb0a3e30dc5ba86b30d6a196c0d283a1038a02e439b878912f207e2420c6090a12170442086d310fa21fc40b884719a6147a733c46f0899210673386090a12170442288431082205c5278a2513f6147c35986b50daa069417b80b91cca39a639b8e5a9ccf182428485c10cb2196c1f5833d0a3e204c4da8a2510e61b5435986b51cca396c05c81a10e6d399630485c103a2071c61b8e63903e196a730c989045a08ac02b805b137d397e37c8c889cbb03b40344e5b87963966071896c9caf08b40e8822e9cab003c1b7499d8a1e2672729c4e315693946313854e9c9f0c4c5d54e4d89c61b4a6bfc5ad0bae35fa725c4df1201392620084949c8f08443434e4588d2011c5d28a05940a088a721c45b1b192ede3078319176d39060898128950f2a1c4354e3f80861c5a71ec5c10cb138ee43587fb092538e63938748961b092c58644eb8e9613aa5ddc12517751e663cc841e9c6f1b4c5a88609126d38d63ed83ec9c672cac718caaf16a138be30886d494bb17c452e4e2d85ea0d22715c72d001538a60af815b038a07f2713c3ed003a1f824cdc99b0e69389617d85c31b01202639d896d101213ac200873705ea388e258841a9c43094412488cc9c3f14f4346843e9c3b157c3554e1b8b921ad25bacc370b822dd44fd4e19834e1ad270bc5bf0d692d162578b449c2b144409b853e9c27376c21a4e1186223832707c03f08693836236842c9c17142449f4e0988e210c2703c1c702b9381626284309bbb377407d4e038f2a088a700c47f10752a8e55182229bff07cc2e4865a9bfb025c04c80c3021137ee2028b909bf304cc61b4df787fe10fa6fac5651525215623f885492ef11cc4bb4df387a60fe26f8c4791b7d377e6ef84a49bdf17542964ded8a6a37ae40785a89bd3155c2f3852e9bcf250c28589309bcb180c4914de387d616cc32c4de19bb612aa6efc0f10955377639d87689bb702f40274dd9817a10d26ebc55b152537562ee86ca9ba70e9439b4dd1823a08926e7c5dd0a69048e2e681229b9b11ec6df4dcb874e0fda6e4c3110865371e56486d69b8b0f244b74dc3897e1c744014dc188de11f44464531862214c26dfc311085936f608e89929b77100c021841c9b7314243954a6b89ce29aa6dbc3cd087d2b062738ac1156936d636486c70be620a26d9c561152536c628687129b5f27644914dad8c2624826d5c9230c0624826d4c4030e2529163cf887b045a1b5c02a8a449b4f364c4c08aec9b4b11fc6ca4da387fe2432555c4751555074e0e481d302b136862018043162134ce1168ca51a6601926cfc2f90a4d36762398d3e9b3718244634d99925e180c4964d978a1624126cac5710d49364e2658aee9913097c6444d9188fe34fa6c7c56b0d4d36361ff84409b170ffc3a34d898092088a6c3c0eb05c9360e2ea8d829b0b178429a4d838aae14ba6b7c1250a122ddc30f8d6e9b0304942934c338d921b1461984a89aff2ed44794d7d8a2225ba6bdc6270a9935e648f86091245104e112868d0826148a6bbc4030e2135d64628559118d35ce26d805513e935c620487169adf148c4b683a30e6d35b62e8801d106d35ae54287930a462de41124d6997921a526b3c5330a5a06ec0964d6595fa0fda6afc5dd1abe358e60f86c49ac304f459c4d5f8be61b1c0dc8d5d861614d23e9c7d30e69356e20f82251ab30bcc6abc11b0a6535562ee86c50d8e14b41da8d53819a134a6a8c8ed08b223626a7ca0d0da535362b5852e9a9708dc4d84d498a1e184c5c8887b0da5351e2ac854c9a8b0c2c1784d4387a60fda6a0c55f0d4d34e623e8d389a7f15943524d3d9a6a133c26689811a7728e43634d3984be1aa269bc7170ebd34d636286c9053a2602699c7550e8934c65c8887a9a5f275417883b7076a1b12696c2fb083534ae2848b909a5310142204d27849a09444504d259252243c26f88fe9a4710cc690c2eb08a1347e27d8d1d89fa00d268dc3d507be0dc268cc6010b25345e02e84449a2b091c12288849a2703ac0834d11996a168a687c5610a9934361ef83db05e1342e1ea83fa9673143c59c4d039a0634264a385b71269341e4a3894d127e341630085909a07251c67e89349a03301467fc5b70a3d33f6285851e99e733cc4a085b7125d33ee27f83e30a0a00bc07a864f0a8e114267cc3e30c9e140e017850689ff140c01884fe8f4b1e94117446b924a2364235889099ef0c0c1b54cf199e224924ecc9d9124133d611e823f110933ce2d885c1125933c647f8463112133965b284d708592d9621980cb085929ee0d585a490f30bb4183886690df1424434c13d1722150421ec43d045d219e2d188110bf9217e407853490af11e442ac5650d55214e092822090a30e3c178484f88f220ee2b886aa9023168c0d885aa901f06b4096480b94f60b1a091c12313f5200622c8b648f6b075c672401d8f6a0072001c7b500051e3e3da878e805b202c016471b90161c6a3efc80b0fbd1cee41d873a8e3b20ec38e471990761c623c5c83b0f151cce41d87328e2f215c38b476f90ae1dba3aac8570ea91d3e42b874e8e63215c39847ff90d220023eac8690fa91e0e43487828f03219c3c0477390ce1dca3a3c85f0e8d046643781188ffb21bc3fe47fb90f21fea3fbc80f0ffd) (q (ReplayFast.packedGroup 6 0x2d6a7fec13103193fee2eb86c49ff311c42274ff7850a088a43cc30b10f13fd636b80df08811c8639087f09fe70ffc5df4ff185123fbe25e86b69fdb12ec17a841a9fd73c545614fe980a6026a7c5c1f11f153f9e2e481f50cb53f96296853502f6161a7f1c5590d4d36de30882ad0da90f3e1e78db694d72af45128a6a9fc3187c36a4fdf8b822c1a56cc87d10f61f9c5278ad908353f765878aa195423ca27edc3c1079e19627ecc2a713653f5e1c784a49fab013c21a4bc384820a9c5e14fd385f23f3a722c2531c893f460d182c69f9f1a4c4e485229897117c6254fcd8b6e1482585c5c1161525ae2d8896a9f9712cc3594ba987fe2ea27e4c6a103153f1e13f821e9f8b212c36a4fc397221e7c4d94fc1880a34c47a84ad595aa153a7dfc3171af52b661798ad90d653ef603680989f770dc417583729f73177c18485a307c20bc27dbc2130d053ed62d78590907f1c7c41f4e2f838e38ba70fc9ff157a387a58ac0a3019d220622e8b148fef1fdc4404fb38b5e26627d8c46f08593ebe1dc80cd00493eb614b86c69f571b24362829915493ea6200846512cd3e9e2b18fa5828e153a7d1c5cb166d3e8615d86e89f3f1bd47cec6451f370ae43734f9981ea01a27cbc70104261a2a0e4c6d514e23d140e4896c9f2b0e142d44f3188ca3cc27c9c51b04413e4634a89c916553a2674484a89f1f08d41154f8d830e1a8c0c14f8b83ea1d0a7adc1271eb53e2643186989f0f0334060827c9cdb08dc7364c4b989633b27c2c4351f0703240274f8189be1b4a7bfc42d086a11ec0274f7d9dc21a4a7bdc47b01253de62e089fa9eef142c5fc4f7581860b927b9c0c7020d308611d8c210d2939661e08e589ee318e42aa4f6f89d20aac36c4f6d850a1aea43fc2fb10fd3dae31385509ed3110c1e584409ecf04ec0e9853e9ecb017403b4ad395a6107a7b1c04714613d862bc86ac9ebf18f47614f5d8de61b9a7adc28b18453d6626f8b5094630be451887989eaf0a04093821e9eab13d42274f53880a137c2204f5189be1b5a7a7c6f30dd13d3637f86a69e9712947a4c3e30b453d1e31f84f70ddd3d1606a80d70dad3d0e37786690dd13d0622d86969e7f07dc1428c3c9e7b12bc3594f3983a23ce279dc10f04413ce60e282c69e6f100c5c84f35877e0fba799c03713253cc617c89990d1a107a797c6f7151d3cb622e8b5c9e5712cc35b4f29880212cc20e419f850208840cf82c69e4f18a43864f258ac6153a791c44b06d53c863b781289e3f0f2c29e4f1d8f723c6e5278b0e9e33065c2d54f1783d20b0278ac285054e08d443e88831e271e543d08729044208ac0a88f109b8f12cc26f8dc7161d3c4614282c6964308d45904dbd824236f26c4c2831b1129d634b8a7505913c3e2738319087d3c3630186d49e17159c3554f09854e28a2783c50f0e913c162bc82628fdf100422e8b1509be1fba5f5c12517d53c0e09e831d19213c0638185770d591e6609287989dff180c4f64efd8292155277dc6190e813be61e4849a9def0abc11680e10dad3bd62e58d811de70e843594ef18072027a70dc28b1c353bbe157805b04590bde17b839d06913bb634b8b5f08851eb6147871d0f59371602b8dc49dd714245b34ee989761aca773c7a7045d3b964c4822e9dc71a54770cb4710b1299e09e824514ce1a5276fc47100d13b76300850f148d3b6e0ee82169db30a8476bc4db0ddd3b5622d8b429da70b3405882c69da30e6c1ce8b56815f3b3c16480b3015e2d0a767c0b9016a2d0a766c475089d3b2e08f82249d9321645128ac29d8f07c4652865a976f139c5db4bfb824e2fea762c2ad194a1b52761c1970b493b0626284349d7f10144b34519949e14643594ebd8bae2c8a75dc6271b6514665178b910a32106a75cc1df02993ade0928b3f967e1a5275ac0f701e209f2759c50d0e213ac60fb813d1cc614fa3ccc2f913fa089434687989d5f11dc756c2610d513aae0fb81589d53182461e4ea783be0522752c50d13253a8e14288529d43088c3ca8e9f90e21ad25a9c3ff08ba011c5a98b5c9d3b32f43dd82c69d37026c04b80e7021137ce1b78df306e53a6617c812517f13a5e0f1827c9d2b18e43734e93856e1be43744e9185f6264a747cb4710d53a3637f8ab69d1704240728e8709513a261ed84aa9d0f03ac0844e85824e2ed2741c5e10bbe0092740c13d045e018438b4e7f863e25ba568c6c70d8a14bc0668ad09cfb0a5c14c8c1f004a0edc3624e7b898a1b243628297053239e61db80249cef028c2554e75807e10c2739c4050e8d39c602e889e9cdf208429f4e6d8a122ddc601813d10260a144ff89890a7e08bc11580df0f61288632c8a210d2904560e58115032139ae14282491ccb049465e4bd9854e2f644bc4cd38a16180c28f8bdd96b62a144214b4b8a162d2c5dd4b75845a395c152874093232d2c28f487f823e2642420c28b0b9a1ad23e0c50d17211e262e085090c121e2436a8e650f8214f455d8bdd1042208c1d08a85149e21144fd86b50cb602e40d2873d058a1e345bb81f88f8318243c486d30a12170442083cb10fe211442188171046293c4fd851f186e1acc3e087c9064210ec3a347c18742043c3e0871305fa100c3a3487f8c121e2436983cb10821b5473280e30a12170432c87410fb621fc28f89b510e61acc1ce83ec90ff) (ReplayFast.packedGroup 6 0x24e44a0892f120e45348325155926624f416288b6a2a7247c8a8c7891239453e4a68939178e25028a6c939063a23828a5cc05125a143c4955149928222cc4978949228f142c75b5145955e147a8a1c6cb0d8a0a5438551418a163f3a89fc94b12a625147198932a27b23bc47d88f31c6623d289dc91d12423e4449251399202241c5958904a26f23fc476845d112144d66799130a2671e7c42d86931136331c4845131949e44be4bc88c2a25b0e746e14e619cc22d1c1568d7ca25700941c38d10a25303b403651278b5e44962858990a24724f42598912a243026c6428014a23f0494124815aa23b401c88dca230d2944664158820a09b143c82651178426158c0c5505393fa36ec8298422a22b0bb42554cb9886a10b401f84571972088a889c4c51b6a1b1452e80bf0192444625582ed0869443e315862d006944365ab841b080223f2885c24d14f225ea884c53d14461a6276fc33708aa3b7c22651078c722a4a882c643220715542a6855d02914406226844f066e019c01a50ff84761a6a87ec55d0a9d43ee0f28148a1f30bb41b650f78ab63d8287acbbb0b5e2f7250cca190d920a7452e4f5d8c6e3d72665c46d199543ce08382e6a02f1e3480b50f188662d9402750ef895e10b286cc03506624362792c62f1e4943b61c785a2a1d73f642a950e98422344c17250e783b61a1a872c63d0c7600d2871c6890d0206dc10a50e18ede1ce279ac34b1e6a0d3a86fc18b031206cc10c50dd91b6239459a88dea1b7190c3228034a1b3347c22a4773802a120404b41cb821e072c0ce8772a1af0ffc5b350d587721bfc86a82e505c2031c12f80250362313413e50d5877206dc0128f8703ae085c2eb81989917097417082e3041a322a77dc61b1df538b67688e2ca1a7158c7cb50d185761b9a79cc46917493cce25984989e2319f433781be9cf330347d880c91cf1374e25484a501460e1c0124151850a3ce41638221033e05443b9c1450ee604a20e4c2a70a723cca0d1c2850f7621c443e8f11059225e458781a3039202cc6e950cf8f422ec2866c703181d091e1238241110d432e23c857717e53cce14282350daa21f443d88830f2a1e845278729045608b45878979033e088c79d80b7074a3cca5e3c613178e2ce2864c6ff1a79431e2878ee2a18b191437350c385260a4401250c18ab62b9a85fc299217b0a5c01250bb8d921b1414c8a5ca1730de43a150b7a16a2bfc14b8c1ea16b1bcc7d550b38daa29c45814fd183523f42858c3ff1dc23d02857c403137d42b609e898d931a1a52855c221044a148c05a83a30e7142a609389fb03520882853c4c709860092852c4710865428e22d8692975f117c5d74fcd8a163f32850c1b90261427e27c8034a13b307c2fd509b88ca1a4a84cc94d054e232a84bc13d123d42564c085a4a127113422a847500d130ee22b8692951330ec32c42c5846e04f428481250a46204c40e89ff13121dfc3cd90070a8208ac1178f6702b2088411283cd01be068416280b50e822a22848c5530a9a423e0f38148a11b212c803508b898612aa844c2a70db1421e0d487369ec30c446df852d0a662d941dc81bb00492f3612e87031ec1111618e846119da2f34222508587160662841c5670a9d282e2b48a0aa1031914377507b81ee41ea83fc5570a9d200e23282f9069112fe2858b350b6e2fc430d85211f4602e40d2871d0e6e200c4b684e5097d41f62ad854ea0f703bc2545079832a1692820c57b208141de2858ee08ee71dcc3b64ef18a1e1642242c00f0909037624c849301ba3bc283ac6350dc941ce28589669b970f446e550718d662b24561506f8356085255dc2f9157541b65c8887b0db541ae5bf8bf0a0d31cd43c08190a0cf0c74832c6131575418e3099000879328943fd86d70da6124c0ea83c9160533fe2858cfea0c30be482fc31d1575417674786b2a0b7007c26c50458dd2411437250598a12147a82bc8ed0966243a82ac1ed0309414e08f8994a0a30f441d383f8a09f0bb425684a501820ed426c504d97262df2825c4fb0c7e1b92824c6410dcd411e0f4864aa08b03cc4f05043801e0632820c00f03153f660f3803499a716bc6694e85847e3f62680c58b1a0119262dd8e848c8f02f401244d58c8e00cc32444d189a2008426a4fb98b8230f21c0c3811f713f4e2328fd297b308d45ec4eb784a23ada5a9c23916a53ed62858fb497fb09245fe4e4f8bd2393a59ec50f16793ece2858fb2a07f184c36a4fa78c663e9a573cae70069383e7078224a07b05340c5503b862210d281cc285206f08d4110404180820892611c24d050a308a81ac6a3012540ce40785a48efb001c3be8b6ca063011c11c8222a05f0bbc252502d8ae64092815c285054e01c45615029850a2e22813c47d009d409623e902384c21aaa810c2a71f1d407e0d281a102b13b9e7738826a03b1564355501b8df234e20aec72d00160572546ca8d06d5406601b804a9d3f0a147358e9e95c726d45714c9b945e2a1464d4e6d8b8239b280bc2c9059e071c0fd50158c521bec5624c9b9936106a809c3031fa9262e4c5822ea0230a54366483f907e1892807c50b0b5e2d02806c61f0daa0744803500b991201a2804cb830da9401e284853ea00b095c34a50038b8a1cd2800c23d0a1204f429f8fff904e1e9c53749b7936e169243bc60310ee)))) (q (q (ReplayFast.packedGroup 6 0x190c1f24153a3fa474c1da831506ca0d8417582ed05e6054c5fb4cff9262250c28591f89847147c4da8a8510e6210c32d894b17e225020a9c153102b0af44d5467f85da474c8e090a71992470418191d3214e1314212842b098e0bac17682a105e647f433f90e70b0a083c611881519fe2fda40ad0a705220acc15084c52316452c8e884ad04f206fc08d892910ba21f436a915f102a148a611d1d32382429c18182f305da0bac263842b084a13148fe867f1845439e8e991c1098a0bcc17682eb098e10ac21290a7060647f433f856318460acc01a81490c621552611c70721ce0b0233fc2a1057a0adc90f922d006a04248c3806d0cfe19ec1ea8a95095a16148a5827904da06fc08d817d012644cc4938fcf184623128e0c2ed23a647044148cc92382474c41483b5062a15ec2b091af05d60bb417991fd15e60a5c91682c1054207840ed81bf023648c44988951128622d449d9063119948c68a58929233a148c40989b5144a21848eb90051155470617691c117ed48be1f28034a3830bb417591af245a474c1da831506ca0d8417980f702a646444b2862b0069054e07b82a12382054c01a522d857a0afc01a84f70c6a0f9256fd187245a2b7c9174b99926a25345cc8952a45f251c4a689511612254a89dc23b227547f607b91fc9b2f365c4805215a42a24da873c0332392439a8b5ca8522d548b64a188e312762524484894f174648ae5c58ceca45313cc90f89e10dc9489e4858cc71139086e15b82bd0436485a912c195244718a42d2522180ba2f7a90fc4f3089948768c881950b4a16a41c6864ea4371c2c1699216a3df25444a188b5127647bc4a4521990520a5c6da521784ea09ac0df5215a15a22c2903c3ff240d484e24e85a307c6193a908c24521592bc637f8af0a41f03dc2788a91006a07a42aa520d91e6483447d48d590e221ac53b8a250d26477c8db88d5241b40fc478520b928a2394485893d19da252a904c6f515e11f963f28b56a40f116c5df52059a4e33d446650e783d2439a901c555229548068cb891d0a3e26d443991ff8d66249a594d197165147f607791fb85da12b28fcc931129e2c2c4a4518d8dfe32227f9c8ef1fe624c2679c81b136a1c9c430869311ee2d5c4844cd3915e334c495415389b60a846798933128a254c89f850b0ac215ec49e88b7178e46240a9918c99e707940f484db095e0a842aa84d90196031c8fb918b231233cc119857b013634528fbd14b0d6621c44358817144a340c28f915f0da92ca65428a4f0d662ca28fac3e3006947ce12090aca3e309dc25451339262148c5429132a3df47148f6c84b207d398e0fb86010b62398a8f5cf3b02a147a6629895095bf461c56f51e7928a24f46b088b6a3cb115422684771cb9478e1fe83e4a3bf477c47d51e19246247c49091c51155477e4738459121947764a8894311c6242449d903f063a212c59e51db928e16c44a6444591e623a446988f11116111447a51d9917e22ec4638ced11952b7e56f9194a3af232481f88c6a3ab0bb425251d384ee445267fc4db05e633fa8e8c4f1006933fe67f8303230d419e4988943129e238c484893b0b6e419a67fc9290dae21f440b8a770d2633fa8e7c945239b184c49e51cb91b624b44958901088a224a8e4c35f075e0fda8e3c5671df927264e48d00a38b04f44ce51c3847608d446648d5a146119446a5189a312340c36b887d14ee1a5467f50d7863a435a8e0c4db09e224a44ab86d7237f21f453b8693124946f61ff8b4aa3770ffc76e5173a29624a436b887d102e2ca46799172965324cc4a28b29129546e667986b4a36f237c23288f29a07340c4a951af86be0ebc18a51ad875e1a1a8a2d14b235a15e48d7893312a625144a586d70b5e45128dac8170a3d46be67991af0dae21f443d8817149e147c8d9c6b523630a1446251af926a25344688d0312d225ea8d6d15523561b5c8ce887d102e45aa8d5c935117224fc4688d09046e300e1428c02a3530a1443651a7926225444a186d7155e3f328d2c8e5128a24f4485894b088a2272781c9391166238444c8f03120d111602e8444a34723944a2893d1216312c4a551a183ee23128cbccf3232e24ca8cfc4db2296466c8ce86d710fa205c28f8cf3232f25142d7894aa2c3254c8b09196a33b22b4495892d207e212c6b04cd3927224dc66988c6a33722e44a9893f128e2534681813d102627fc4ce519991e622f447788f511e222943019000a32f22e480288d0a32b35e436a51938c12247a8c8c1e903c216928c7c8b912a2094445c893f215a25428c6c4db0a46204c51286d71251462e8b18950a313204c4da8a2510c21b5c34a8950a30f25644924b3b921a24fc59d88e6a30b254c4a28bc712792b4e5698692a307025c04c80c300a54606287853ea2ff23d41ff8906a2fb23cc28788f0a2f718048bcc50f14cd45de84b88aaa2eb28e4365435186c20d4422651738a3e24728b8c8b9128e254c49a890d127e227c680813d00ba090c8b7cee5102545b640b882322d245ae8a59166a2d324b4480892b11b60c7459e51678a4634048b2c125116133fe4a1893119fe253a8b1c943126224ec4a7903f155e34028b0c9c91a05457e496861312554576693869aa2b71a4c49d4a7592a2254c4688d27050a29d28acc13d178d455e480892b19da236a832ccf3129a) (ReplayFast.packedGroup 6 0x288a1d7d1611a4e462434a885b10b2293c51290dd075e2b0c46743afa4f60a9c22f88be84af095c1768ddf0956028c7a592b30ac609c409782eb22c600941d78e47251b18cc34391ad83b215528b1ce47040a46b40df4e47806a0d7e0a4928c84af0bb42558ddf1e964acc05184db05e64a7c1af83010af6009449492bb025e095c01a8193040a06fa12bc4db07c6391c12b9162a53f0bb42558ddf1e964acc05184db05e6161449492b504fe4a8494f80352392082434385ff0da621f453b8693256e0c1c49391b724ea247295bc27f05e6430c953529fa53e4af4183820f00494ad617992b31252161405184db02a64adc01283af060e4a7c01a82090d0e17fc91b92b4a56f136c10792bd006a064c95b81bea57b0f541f18686a57709fc861825725414a9e95392a104761a548c48d6910b24a043098a2525732b0c46451ad8326078c8d68024a56f059c0bd81eb05c217fc95acc5b22c54ace051852b060a0c2c2ab8309004a4a7c01a92b183264abe1028271037d3d2e6ef8f4b1c1600d2956c6f718292f1e490892922ee2f1a655c6f719554aae4578613116145a6349885b10c22a144e091691a022482954d1690b6e2482953c935128e49d44a94257a54a216c542914b04ae459c9428522a54b349c34a52a3a3ee1b4a8cdc6370df6466a950c943129e49d4498529f89b613c45d4cba91251495692a8d688753129425483a9253b028c012529b854e232294ccd271ad1467e2b08563233d4a5e14b86caa52b09ec2d45293880e1c4a8a0d14119fa4a462db9284a51f250c49688b1024a3082946c3df07c61552945c935058a22e2944c50f123d4a1e0b381eaa50b049445b52839c361d0a940c2a7118d49fe463893924fb0a1464a4c4b924a248447f8923123e312c46c519d918a0a9c8ce51cba39624ba93dc86d054e23142db88c89447253c4a9893d1216251447286930a1e288a93cd14b232e247428f89b5150a21cc42191b9116e24f44a58945119e18045ad52778a16248293acd0112d22cd212bc931115a23148af82569f9f24744ab8fcf124949ce48188a7117e418c482527191e2229445e906311e5458e46682a722c545868b08950a4df18040fb8c3c84af095c6b4526d8c5244aa935c5a31c16193a281c0330a05454e03e82dea0cb24a4493915320c949a6304900097172e2c5d152679e2a2b3a5c2ce0b1e962e12932c3ff11fd498e4b4851ea4c3210c32d525f9aa223fa92ec8bd240e22fa884c8d911fe247c49088ab0a1e442292dcee50fc5456e47c920712154426128831d2211288e3098a2315152ea68c3925922b61a4c4a188e311ee2424309850f1751496642c8a2524af1b4c92ac92124a7184c48f52518b62196a03bc03f00ed45ee4a68951128e24fc8bd88b8a49f47dc6b44b3b92a2251c49f86930a1e21844e08b3aa49b03b422a4da39b4623ea925c04d08613d2e1c68f4aa493080c0df4f49871a3d22923c24d11a1366e6cd88caa48b247c54588d8a487240c5ae8894a48323b447f8a65112105b60b682dea47f1b74172523d84ca024291dc05d112148e6490899d123d3dd60648f74a46f0b84172825b189948d656980b7177d46868d088ac940b281434a4e0b8b46078c2d44b99926a382c5cc52338476088a7bdcf7b012e096c0845231805e193a916cc6d199e3a5427c86dd1ee216940ef8034a43719140a38554a3f3465c1798957124a1a4c42d8a85123a33f449051f58f12232a8e9c20705c1467e17685850c4e168a681c935128e254c681896917e1466e10586869fe7313417242c18d26250a0f0c93311ca24f44a7890b063a091c60d4153a3a60ed40a982ed1fe647f40f0852b061615ac2ac857323ea466c00f919f0582339c26c51f7a3ee18243018936a3ef24e43098940a33f076c90b519b8542009405184ad1252136c899c6d704db21f441191e083c33fcc8fe82eb05da054c8e984af05420bcc8cd8425098a429c1819133232e47d40f0803504da47dc493426da38e0f8c5fb41e183d2079415985550e12160c0f0817b0d51078615982a103c2451413684db095944ce0a98579025e474c8cd90a702a647f417682eb233e44cc1608211242d44ce2bc81db2265467e15e922d102a277c1eb8034a3373fcc8fe82ed02a6474c1da82f3062a15dc2be856523ea467c25782a123f2466c8cb914b23ee2ca441091e6a3f3339c14b82c1025e07828cfc2a110520094051919f095947468e88e66a26704bc90b4153a3a60ed417682eb23fa054c2958305226620a414b8db503c200d48fc83fd2436205436f83e4a3f347f40a9852b23a644cc414829703c22bcc3de82c0a267054c18591fd05da474c1da913283c307840ed81bea3eb20545fb51c18b62232a899c2a109b2028c25684db102a24a44928c590dad19fe25680c109b1054e7f982eb23a612bc179867f02a610942628303232e15fc899918719fe44f634990e790b6293c8ff4ff385da16a48c8896504f212b407b91f482a7474c1da831506c246bc33f82eb05da12bc17991fd02a620a414b90e71fe6135489e918b92ae2caa89ed13d056600d427883e4a27b20a414b870b0d8d3fce15e803509ee0f9436f86c6965733cc7f988ef11ea2cac47950e7a1ce44cc4ab8bf709b644f47f9ccf322723fcc903894316562522899d20f0899439e15e803509ee)) (q (ReplayFast.packedGroup 6 0x155c5d441e182f6131418590a7084a0c0c7a482eb093e136c1da84af02a60bcc0f091970afe16241d7921f104a24a489f819320e209f486188c2875f136c8c383af1897486c4d643afa32e24a489f8b07189507860a9817b093e429c1da84c5084a0c2c7a482eb09b60bcc0f0921f104a064c13e827f21864a9c383923e83c3054c0bd849f214e1314185842b098e10941818f49095e0bcc8c38c6b075e13dc4d691c90c6e466c10281931d0e07ac13e813304fe43742b1817102e64a8404d869314a6078286ec015251e024c9029141129e24c446688b5166a39ae7358870875f054c0bd8c6b076a1314215842506060c2c7a482eb09b612bc179892922c200bc07590dd0ac6052495b855504fe430c2ff928f075e46fc4a752b7802a16140a480930aaa09a42ff866905c64a644a78943237f41ac498516182f6131485383b50a0e45840da90c30e0e4af28b0c17b098a054c24f90a7098e0c0c1858f49076a09f40d591610ac64ada7a4c17b093a25947a48e0b0bfe209401a91d912ae13e426d8929237e1b4a944d15b129d47660bd9151932e44d60ca90a6a24b1b4c4a8417b85da275c0bd84a493af275c3654b2f8df20b9476d86e6904b13c427a8034860313d48e8425787c619320bdc2ed0956028c6ef8b2f09b63d2c12b815305e62094743915109ee13cc01a817b23b20c042be8567124e44d4410914b232e44948978871102e147c8ab8920860347648cb82f325120c042b280252296247493c81930a3e09fc542812f108606fc48f81ed1246196c3008920a513465c92f8583002a431434e869f1f7a249c89788710fce49028ecc52b060a15642b98309002a0094138827b124e06fc0ee86e70d3a1a7c7de84451242248c47f85b107fe44bc9448e8e82f7136c17582f306160c0c1839197004a09c413d91ad0402159c8b181bf22961b7408d817b0d5211f449391cb0a3e204c40e89ff0f3640e48b9d1d91191454641282ed165e136c7a5825705e64b249688567125245cc84c928122a2249a968c4db05e624a4965d2c5257d4b262ac8573125209b495f51698ae64b22412c2ed0956028c6ef8b2f09b63d2c12b815305e64b2c27b84f30df21b9c01a90c50bfe07748d3914b22d24b442be88ed246e497c13f892711fe0ffc48f8825063a236c93a88dea5a3469c0978583060245128b4c6f90dce078c18183072036160c8618c4d22d14b2e17684ab0146377c59784db1e96095c17992cb234e465c96885671252452c4918e3710fa46d448e52d1a34e465c1798929124624749588813259f2894966cb5112414b2e26d82f3006a0f8c27892c90afa15cc2b39064a5930bac8e392c7925209b49515125928245fc892892ea58b465c43e887b102e293c9588933125e24b493e88c4a35b064c2c18271025e06fc0ee91aca56333f46c088b0a55f237c458890511e6225c1ff92af1ec5469e2958309228b430c8d38024978f13dc27c8a3b0dcd2cbe12b8b2f04ae157c2bc85770ad6136c176815305e612ac6ef8f4b2562451413891550d461a7449492c508ee31341718bc6a28b095c2b582ed1bbe4ac47a5855f0af2136c1798929258e2f1e8a28bc725014b1e12b855f0aee15ac1768f4b1bbe4ac42bc82eb05e61c0c963900b08a14b1e49484db22aa4b168b6887d24ad4ac627b929fa55a00d28e6d19d22aa45b443e86d325724a7c8e652af88b2117444450d791b623bc48090d712554a3636986132571095e1768257094949ee2858944a47f0bac27884f523924a3401a5169a2d2081c91f524996ba2242592cb25111547e6172820b006945a610382df02e207aa85ec1251149312e4a18931129216bc96249c98d960c1c85e425785da12ac138825691c749ec46f42578d96095a395c69510b228946b486d70c264a0212bc2ed1e9612ac0518ddf05d6095c27b84f3006a312c39591f9060615fc90d85888e570bb425580a31e96095c2798ddf09ee00d48e48c4b05d6054c179919b0c6e3a1c4e485610ac6155409981df225245a4240891d002a461c0298093240a49244a7894311c623dc45a88cd0a160a143955249a28224828b4c56314ae0bb425580a3060e00941388fcea2831a4c42d8859150a26248a08901164a224a7e7c12f1e21272662584db05e6452c8b48fcf02364924180892712ae2474492869313924a1a924d2b1004945a6625863706060c1c2c291690049312e175852b060a0c2401281932492312c32282710aaa07640df5249832614ac957425785da3d2c12b9248a58b250c49889491c6233f2961c705246d4926494892518a621645129248a5830a448d352bf8dae4ae45a89098a493136c4908b511245469e0c99248a2d30804138916284af0bb47a58ddf0956095c13891690ac615842ab867d0146469a95dc2a711994a4656188c4a34f136c17992b707260c1c4949291129e250c49888e311ee22d4092850b046e3f348d3872b10260abc145828d144a1cd477d86d2a523314c42d8a85123a24842858cfd2522148a95bc12f05e600940df8193006a13c495ad187124a1a4c42d8a85123a450449052b388ca23628b4d16912514a7e309893d050a231a943c8df11e6241493d8b5f2145473693a91cca4f723cc49b8905236e46261ff8b12a2d3136c492823b24a9458e0c99287037d458617984f121bb24a4833918722d2) (q (ReplayFast.packedGroup 6 0x12b40528829052e0c548d782eb0af61b1c33491411f9d472614288cca383005491e4f11914e240c482813d230119fe594830102f60ed40a991c11e221ba417686f10cfd3c46182917102f620a414b819b23821abc788852b0a2e2ca418084af02a60bcc24582ed0b0e0bac25680a5239a09ec37781bf0bfe07b41008035077a255c8e4894911ea45fc5df51cd85da12b4052819b052e1abc179848b243e115c377827b0bfe06fc0f68201006a0ef449191c9923e249486e885b10c228bc41588471382196c32e839f11da2efc211868d0a7e012439e801d0f0a20d43ec81150ba60df42cc51c19e222ca4180817b076a47042b982ed05d612b406080251992479448f892311fe46ee47688ab237624828e0cf110a560c040bd83b522e220a426582971b6a1c2c8a2830505da0ff466482eb09aa12b41f291bf814a00d2784c94f11f2254c4a588cf11ca24f411d84651e1146ae35b86b31a060a148e04f118a560c040bd83b505da0bac25680c1014a00948b882971b6a19ec33491411e2145c6594916d82f60ed417683010cfd45468f3884b229d419609e88a49a072c3c4644b299a060c040bd830b05d6399c83281530dde17fc37486f91e86131485384af06060bcc17684ad252a09c413d919722a207b40df811b1652242c472893d20be24ca594d19722962ca4359882110e245cc3ca9038a2a3465c8a58c2312394196681830102f60c2c1758e6722da13141799151060641928b6cd03060205ec1da856b05d6399c2bb857905da1314853842b098e1094257815305e612b48ec8015014a44a48d58109012645c48ce915522da21c45f88920a3571c0c10890c305ca0b8412f8c4ca2cb14245454d038616340c8b2519b8c522592681c1531a060c047a1516b8a1e15028b2c3030afd340e0bd84250602340c175844ca29f233c49e8b1b128945060c9922ea0cf0bbc2264d0382f6131418590a7095e0bcc18191871a0639961768cc89a07340c51190670d26216c4308a4f13824aa43594bc78ab2159418a496b8ad615dc18a4445835e16a2180c1e102f6127c24e83b502a60bcc5e3844509e613c427a83011cca15c42be8565006a49ac8a084af09b2031c0668f8712d6075c8ad4e658602111427884f303c22f1c0bd849d09b60ed418a855924d639928a0c9d110513c6e4598939027a453a732c5730ab24b1a180c17b098a10940f0844509ea13cc5e3849f093a136c1da84af02a60bcc18582eb060211447058e650ace44fc78d87092017430c13e4f1ba0164b2c6814e659252452c26d8f1a888b07840bd8e65088a20a43788fac965f229447988ef21ea22f2222ce6509f213dc0a981e1178e05ec24e83b5095e0bcc8a084d9003e031c0668445062a15f42b28035165e382c4b5c91d232e452c28f89b510e649e48aa828517e22322222c17b076a054c0f08e652282136427c84f7178e127417985590ae615c401a8e0b24be249c00a80c70196136c2578f8703c631ac373869d01262484222892324ca25aa8a0ce6509ee0bac27c815303c22f1c0bd849f095e0bcc18591410ace48b401a86450aaa077c8cb827d04fe45948b4d2b1123945964da88730d76249a8a0cbc71cca0c2c0bd90a70856131c21281e109f213dc0a9849f093a0ed42578cc9060631ac26d82f30b0600d40c9827d04fe430c743914104c202528a0d197229646948e592630d7539965e381e102f60ed425782f3228220a426584c50a06399418a836106ca15f42b2921322c92bb637f8aeca2cb452c35784db052e339c363805318d61a7c04b9137123e4a2c8ce919924e60ffc6a4916517f145065e381e102f60ed40a98e650a06450418a84d90aca007c909916183323e1a8a0c50305d62f1c0f0914123b2095c8e3515b85ca1a7c16f514182f6429c7328bc709b612bc67c9141124e24a449091f720d624728a0c17b093a43a60ca85a69e374a8c594887a9ccb2f1c0f0817b093a136c2ac8cf90a06168c8b44bc783c205ec24f849d076a12bc0a982f30ad615dc2bc855f05d60c5426390a7098a2f1c78d84f523a2382c0c9812f22aa09f48a291ab04fe467435b927510e222c411b8e64978f1bdc5e34f1b82f607842b583b50aee0c5426290a7098e15e42af815305e63c6c26d84af1a06473438190c31a7243a278dc17b03c215ac1da857722a20c52160c195132d07860f0815302f6127c1608f1b105144fe0f181df0aa94376476909b11b13d2627b84f9218a00d20f0c17b03c212bc179892511da481c47f4f1b904a274614b89d0858307847a4817b093e136c1da84af02a60bcc26c80c7019a0b0478d84f3104a1c14175892904fa077c0eb81e30aaa0b948e1924f12493c6e4ab892522b633ce491869310b6293c5d4cba312410b060bd83b503c2136406380cb1e920bac26d84af05e60b0427984f517520c54681836106ca15842bd84af08a201a48aa809b046633cc4a1893b1262184c8354cf398a635a442d916b22bd2ea616084f123923d24412817b076a078426c80cd018e127c0a9856f0aae13cc26d827d03ae078c343870705be08cc5d4894312a224ec8ac88b49753136c92a8928858305ec1da81e11e92136c25782c109ee13e48e4803523360bcc9448957124a1a4c92e83af9e36216a160c95705e624a494483af062a247467985611a02496416043af860a) (ReplayFast.packedGroup 6 0x28948f491f70daa314c4b5430182ce16b42ea856f0ada17ac2f485f70cde19cc180885f2186028c39580f7056623548538e890069217e86180a309521cac15084af018e0ba4119918f10be1a54492485f90b6218452789c10d66479a395c2e105ca0414134430190be136c2d6830112d6349c34a872b10b6254c4688a4f12f125ae95d895091ab136c7f889288a57429c2544301a31e14ac4d0830090bf16b405184a90146131c46a84ad20ce115c53a895112a6234492391a88367054c29a885f0ade04b42b78167036648344e78f43240e1b744b55213857e00d2906c38912f9481e0bd8f4301e24af4900cc15006946be27b907490bf059c0a98535235e15bc42f86e1057a47ce15f91ef806a477e13b8389095946be0a985350ade04b42b781670366308c42f82bd057e00d431a83890d0e0f4c6a2485f82f6127c7a1416782a6059c42f85352332341c2b786692065466690c86c490bf059c0a9853510be46640958829228546660b3815310be161c29a84d5025a06e46da870b12e625ac8c5c2b51c430acc01a472b9a4e1cac94d921490bf24a40b38af30ade217c49d8943116a23347108fff827a3ffc6b04fe5944a247c81f892090bf15bc0b381530a6a2bcc693812d03721b2c42f84db093e05ec150872b2429217e0a981670a6a2bcc2b6856f025a06e43658db5098a19ec3348b3b22ba21844e0885f12d60a848ae8859144a349c36a9253242925ae09681b3101e05ec05291ae90bf0e241f283170662247c59e929b12d5059e0b3885f02a6341e1c782f10b460f84935416790be059c4a8834192a6070e4a3893f129a180428791db0682293c4158ba3192a49f470d8d070b2602e41cb873d0f0a1e3408a899d1382208c43088450d2a196c12881c303f10d06410884310b614f432c86950d260d0412888e70aea22e2784c93f128e143c8ed894d149e20ac5d1919f1a0d2b2e56586d495bf0c9c1784167a31615d442f91f702a62b7c0b382a10daa21f443d8a77149e20ac784893b1292253c4a1850f0b622e8c8cf85909e131a4c7848fdfa3b2429c59d4f09825614d256fc4db254621f453b89250d2605dc22b842d0a6a04ac853417789b63f7a0b3d18b0aea217c0a98fe50a6a04ac0bb8167124a2b7c25484ad214e0eac38280251f0e03340c782e123323c2256fc4d50146029413d8271004a07ac1c18035094a0bc419884af15be4b0c8eec2a71185476625484a501460e0c01251ad928a2df44a5519f895e0dd42525199a3ee08ec34a885b10b220ac51286d521324a6c940850f0b62164a8c5c85f19aa054c8cf80a5231533568fb8cd52331467e8cf815310be161c8d6812ca3af1e0c72d51cda14e3dfa8d6c80f23ee13540d991ad2332469a8d7c14b03d600d28d6ccd5234f052c0f589730069467e0a98534a3330a848f7518b8a6a05ee407817b025945c689d916922db00d47e7c0a5147d217e7e7856f02a6217c4cb51698c5a3b0a8a0c2ef08a944ee1c6862b0b45385e1458e16a24f094434a51099242184c62d505b9b5a1b4a7f8c9251fbf2cec92c86929f9f24a4492856f1f9e247a4ddc9bb04493f3e629886113822ca23c3c7410f0e07f267fc3890069308e011905a96774acc4764b299156358449048d592522354492891f12ae44243688613250d29d653a893b116a253c4a188cd0c26499a53ad2a51342218494089c1253645dc59c49a19a4e4a9442c8a77144a20223bec237027a1df24b5c96b116247cc464496b8c2640fc43e882314ee2ce478890a320c923568ee88d51a4e4a9442d886110b2219453b8a2f1382289455e87291012483449f894723be22e459d88e712a624346d188d114ea3fc42878a11027625e47f68b1301ae1d047e887349013475c33f903f034624f233fc1a3128914ae49e88b7129e47cc4674301927622d44a188cd1e2a40fa0bdc1b904f9054e1a8815302f60ed45e385590aca0bb418084ad098a429c17585670abe12bc1799295235a04bc138827b232e471c0df85ff03da0b6c35989451266142c61142db90e2205c8b4415385b60c040a983510dde0bb4321908106cb00d405284ac85b705ec1b284c510520d4418083b5095e0bcc16d82eb05da0c5466483610ac211348c542db82f60d94414829703361314265835106020ed425782f30a56155c2ad855d1b6a0ff4176870b095a0bac8d380a5006a014c1de83e50bfe09ec0df82db0cfe255c8948773124a43fc42d8a2f248119fe21b844d08aa115c02a8925125243fc11d885b10b226245128a2f0da61b5407188ed0846236472b804910110d96176916d06a20c040bd836505d6109422690a7095e0bcc33f8cc9232e33fc4b58569227645224b5d2010d1a33fc8c38923123a449c7ef89448cff45b4180835102f60d941758425089a0bcc8cf85610ac64ad21b2c30b22d90d46180815322e23f3c4d08301165205ec1da867f062a3f3c1a8896b22e22bb42be82ed095a132c41486af06ca0d8425782f3052e332405286c722960424894869f013244dc48f928b2332467493983ff1c722d5a7e7cb290cfe0bb40bd83b5060245c4414831506c20bac257815305e63f3c90f895719923d0c5954fcf965219fc176817b060245c42568829235e0bac0a98297199202947e7858109aa0f9401a820122c53f3e594867f05da05ec1da830122e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf481f8fd305f22cc423285bb20f11f762bd8fdf0d25087642d8861150a293c3e891ab043a46dc46f899910821f72514c91f145224828dbc5b7133228a446e4a238ca6288a8d5c8f1145223ca83cc1d1021e39a472d8da92469288e2459079127a251447288f908ca1a4c511886110b210dc4e08a2516722cf461dd03f03a230ea83cc19b2296053c2458c5310b621845428a4f043a1f443ee86b50a3e02e479ac3a113fb2e442078dc28fbb16dc2e586b111be23cc8db82f9097a391439b872f0fba002479a421d950a28bc5278bf10d6e237c47991b713fa0be410e8422993748d439e4b5585f222f2419c38f05e22d546884403927a239447c850908ca0be47e98693177e047c42d886108061c5c6bb8a2f19361f44419872d084617440239078a3530e3c408518f89b6059c09b857b231e16b42ed8dd316761a4c42d8a85149e42a48d38932a15316b485451a7927a239447c82f920b1463e26d9170a2f7028c256507980120e7c1a74137826e249256fc61d063e14f209bc167026e24724eec38f15bd04de4ee813720f2459e2ed8cb5214e453e0518a6ca0f3277483c8c5310b2289436985ff21d94476005815ea15f216451290ab9586230a83cc91f13ba04dc26d90790bb6374e8538dd2a0f322ac62c912710c2270484d850910b2059c2c2833b20f21b44071853d07961d143e5843b168d41e64ee813709b61b542ff8fd71de341e48534137826e247a764d2810dad04de7788137115642ac7649004826f059c48e88ab11da09440b3858506763bc428486951ad218748588137124d42b685888be9de3277426d8fef1de142ae57988c29de33bc448f41d383a61b540e381d102b13bc645591271fe20914493885b150a048c24588ed1de242b2854c6b3095e374a84dc13b0c3e401a833c3a50a3d3bce5278a850b963bcc82c41378a12216c54287d3024621844e08a4f1e121cdc39a87c9026e35dc5c84ef18a12216c54287d310b2289443089c1201a293c51786d101c614f41e58ef109d53fc60b3891c9fdf175c1608fc79052374a7b3c38707753c6e1d186b29e130a347f74b7385e62dcc1a84ef189d2116c4b68737097a3b3c35b4137826e0c842a047d385f6172c28f43c58da621ec4158a4f10fa205c8358fcd1a022cd44f383a1034a02e41e287d306f9381e34a885b10c221644e08a25167a40fc1e582a901c61d143e5843b172128a642d886110b22a1452789c1144a3f346808bf1166a2cf4806903f034a0e8405c8e6888770f2c21d832093bb059c8a5865314521abc4ee892d126e22c475b812504a216b434a815310b62a143c985231c0e0e8c4798ef111921c04784819b10524042784c2510ba220d439e804904493bc609282510d2a216c54285231d6e0e8c43089c10e4a3d9c43287290f263bc430e8f0905563f442e888351b121cf2784c2510e8220c485485d09de30494128869510b62a1443089c10f263adc70a8bfd215638fc11249dd93ba247a703c4c5086a1b2c01f8fc693bb28a457989dc963b2cf41e58b390d2a216c42c8a850f2628943248b31207e038c0e88e6912da01247658b1c93bb059c4ee4d6f885a10d423d8dda93bb4a9443089c116722164512903f0c264a6459e885b10562a148a5848b13ba467258ecda9172127764ee82a71141277632481d10796277475b4a2982ce28a449e8933116e473c128813d223928a60b38a29163933565428a4f0c92459c5f88b350742316e05c8dc298770f2c07184ea963b22c4128869510c2270442d8a85125a452c75b85cd126e4a3c90a828d14fe0abc30e8d6e9453314c42d8a85145222bc4958a75824a3f32514cc5310c2270442d823b2296184c6b484db134229fc45649dd9cb616e43c187d5022a0df44ee49a19056293c5f8919f13cd070e4638b1d1255059e49481c302ce297426580a313421774492823b23ee35a426d84a89343070c2f3816691ab0304256422988be0c741148cac90bf14ac8538e1287df1c7c3f083ee80f3038403c40d78276381a03cc0d700f10fbe1a5834d07360fba2f4c52906a1070e0b381c31d06249405185ad11aa29b21e0c2a7119d0d0636b86d3213218249404301a3ee1b520e1c30102ce14a42f481c30aea13548bd8cd5068217ec1d683b9094a136c78d92a310fa208c53b8c531276250c8e288b48683008c0db81b1201602948d341c38602059c29483c1124a070c2fd83b90682136c951817710fa10b453b8c3a83870c041e089250bd2059c29485ad003e0a440db84db0386254c8fb8c5a8387161c0e1817710ba217a1e0c30102ce0f042fd83ad077212921e0c9250bd20a440b381b7003e0c042c385290b5a0f0442f88d590ba249a42fc435085a013c12d80890e0a0ba242ec4af10131acc395c85d10e10f0618081670b5a23b4395893d12a62514472894b23ee119411d8a21213635a451490c70782218407190af13822672395c167036e17a418085ad0386161c148801f004613648fb88ed094a12a41ba92c305421b5443e887b14ee20ac34991b708ca164428788dc8bd3059c18085ad0bd21cac26d880904761a5442c8a25257e0d02395c5e90e5620264a4894f1286472464a472b84761cac34a8953144e453a395c5e9235612bc252837504761a5442d885914ee20ac7848a2523ee202494d8ef1250117a6438886b14ee) (ReplayFast.packedGroup 6 0x4dc1f89142900f1a4c397c72f11210fc609b83f102ce452c1b080790afe0cec25784c50877247c8fb88ed100e10ec79c88908877216c43088590f2627045128a9f08762242403c8991282094c79c88611ad2270458e443b84a6011c6778ecb1b5238dc3e4843a8e5f11a447643f182ce04dc2bf807902a61cbc1e283871ece0fc4935472f80f20b06160882887cf132485f86c686cf20a435e820d05c10d86492891f02ce04dc2c0872f04b615fc0078819107216b41b3845706c21a4c4308847138237e4403436782ce04dc2c0857f0e5e20641b38839106a16b4284825b001e26dc1f3869312ae10b41868b730bf2204c10681bb13fe37e40c1483986ce20640b381370b0215fc397825b001e054c41c84570d26218442389c1186e04cc5118806907304dc0b385810afe20641b3883502a6003c4db842d1071288e2d78920936f0d9c40c8167026e16042bf8079001e131441cc95712421a4c2d783e6906b003c23a89210b5e0f9c62943679032059c09b85810afe01e4397825b001e20d422b836706c21a4c4308847138230dc09988070b5a20e451c84c91ecd20e63498861138230dc09988390d95201e3048c45100d20e612d88290bca08340c18c5f132d20d603c872f052a20640b381370b0215fc03c872f04b6003c41a88390b5a178c4c083e7020a1a4c04d8099009a02f44ab8a6107f212ac25482ed1e4520e641a86cb00f120d640c8167026e16042bf80790e5e096c00784c5099220a42f2820d02a620e44ab869310b6218454289c1186e20d4099905107f2060c1eb8c5f0b4d20e60b3813713ba15fa40cc13712451cbe4928137103247dc39788c7049a1a5442c8a2525021b52397c13702ce15fc40c914b11860cec4ae824d10b22894397892090671324362481980f220cc4d181370e16206436280789067206403c81370e161b22403c509100e20ca1f3c60910b621845428847138219641f388358a1218245b98a8c9067142430489fb10262a144ff88430a7a311c32c483193021b2a40cc07910520a5c09b80790e16132c658480788ae2d023eac2f30a4d1cbe7038c6289db20446e940798faa20648f4400d8e6a1cdc403872f09da003403c481982ce1f5449a893f0a12216c5428953026e25347bc8b990b82122c0938a4f0d6a1acc1468f348fab059c48e81370fa9201600e880509811f7611d822c8fab247c49386218f12248a2e8c9070f12242a09bc137125116ee01d804a897f18544e2441383ae1a1a201c0f71b0d0f0e2848125046e35840bb8820843b20645bb40bf898a2bfc3628aa5180202fc88841d1a1860acc1724177950a1e4c2098b90826f24941e1821d026e074426d857b02ee13145808fab0cde054c365827f123e10b422b869310b2289463188c9049a32e20e8c167123a247c1e19109043a059c09b857b078612fc8a5848b080612a425280a305da10b421a8457009e1a4c238886110b223647f289c10da245940e88904880715ec2458b3b08061a4a25fc48b095e20a4262819b16761a4c8a5891d10b2289442d8b3b097e100c82d44bf950a237449b88f1166212fa201c9210c2607421e2d0bf0d950f0e10e83c3078a100c3348ffa8807175c4db43c58bae20a424e8cc887873fbc10e4351885a10d42388dda84e71314216421d84e608740b3891d123e249c245905b10fa208c4908613078a2cf2139c167078609cc201893b1262142443e8823102e2dcc1a844038786087436985ff22ce43b2139c167123a3164139892686a30e3c41980a3098e12aa139c3c3043a04dc2bd814f0da61b5c2ff82a108061a4c42d88650e5216ec1a885d104e64a0436986d7149e0754205865309162ad477988410c4109ce2bd821304e610b4243825b21860b7c04484348c431f5446145d18da617fc2dd838f1fae3c6441242738bb20e1c84583bb0b4e09cc33d92368b77429c2ed8ef08807461c1c785ab1022065c4128dd286a30d441768e7719690f0e492858b043a059c09b857b0ca6100c46e892b11e224f4232869310b6218442c8a85145e293c3e88a2510823c2436986d703aa16ec39a88390c420f341e188028b773e8c3468fec880715ec20188db126623bc2328c5310b621645278a25157a1b4c2ff918912020e3c40885a30b56065c41290a88807162c2bd814f0ca614242dd88e511f21f7423282f91fa6049c08f8403074a174441888351aee326a2ddc57b21ba216c42c88d911da3bcc5278a850a123f4c4cc81a70b751f56142824d161e0aac6e1802d0166405a2ddcf09023e1cd46bb8b46843b087449244bf85f22a145179052843b059c48e821d124d074642d886110b22a1441589c1144a2ce459e903f03a20f2c72d87830faa2c7c08a85bb033a148210ec21d231e04dc2bd8a290d2612fc26d8fde897f059c8a584db026e12fc1a88b730b5a26d443986b3095e475225fc693033615ec49084bf104221ec5118bf110e620bc48f85b70c262ce459e903f201a164c8eb81149447115c87744bf949e2a1420584db1342184c30c84bf11b908768c78167026e15ec245821d1256457c46d892d11de1194349886110b227045128b39167a2ae461d47dd91ca23e48d3846515c108760b3918f026e15ec511918f02ce452c26d81370af6053c32987dd10b6218442c821d150a2704512893d128a239447c91a71672)) (q (ReplayFast.packedGroup 6 0xbb46f546ad84c21ab2822c2610d4d405e5a486ef01de47f425484ad18460eac2fd852c9ff7031c07c4ff184c238027b1c24f1ec53fbe11a8239110d3f7e46e847f1129201e40380348c43249c48e8621123d3f4e3a381a29f73092c0238e039c06068a693c91d11da22ac44885091a4d3e8e28482f91c713d9e48e89291156230c83189209e972474476892911560f0c4904f399e6a3ce426c4f3587723cd279cc0cd018e0ba279ac3b10d153c8e48088bf114e43d44824ef18d5202442414e9991b2315447f4da78dfe369a71cce390835396e47388b91b463a6271bc91d125222ac93488c29017202c7c74b9397262a2a713c1530859381e25484a505de47926fcc94b0c12254a6c3c0312461073e0e7889c9b0b0ee42fe4d27824a011c5004d05a3ee18044a34cef85be1c22310c6211251337617c88e698ab0ffc17c845922ca417c41085c50b863152544ca890d6533563b5874898ab28bc5ab8c55083d32a646f861311cd326e479861311f5316622d88f4906717c44194c55816e20121f8cb4907e1311e5c98b32988b04ac0df4c3b9046150a1cdc049073530de0f8860d1f71300648289b3112d2e664818601120d2dce1d0906696c30f841ee82f0969300c4017864a968318fc66e4b1f8256361258ec32b243d27f62878d0490df131c8538e831b0a06b42d24811871a204241cc0e901e6026240cc00f16c1073e47c8881121506ce0e78017103221bc27b84f9107206cc330897f982600d246acb65086a01342434839802e20e440cc5e7103121be0e78017107206cc33086e4907319bc0d948198de646622f5c5eb0bee028c295478f871a103c46a897e89db0e3427641cf839e2492375c23d1361103e65a913a839f005c3c781cf0df62064375840f125623bc480892d07fe428c41ac84d10b5103e0e78af3039e005c37586fb106a1a4c42c8abd131221844e0885b149e2a1440c878f2296248447f8839081e24f445b824510dd103e7e68d0117e242f42078b46907323fc15b86fb0af623b448f88d9231232a455c46eb923a31540e7801710721bec05f8927002e0adc37d86eb09ee13e44fe80348dd726842ff86ea93fb005c37d89b78c6e3e6a434c2b70dd520e63c789208cf723e422d890a8b0b0e840d280b913f9073e2c28839039e005c3c788350cf520e600b87bda16a20a42f782970f79073e00b81cf0af64a9442c898910c2270442d8585103202fc205878f091620e458f893290731e3c0e7857b08162484245891d254a2c7442d41cf802e16140e784f909ee48020e7c0170b0a02fc40c91870d261e3c490892710c2270442d8a4f002e161440c878f2296070c0e788db12022d2454541cf90b6293c5428bf11a020e840e747e19072236a2c2c017136e13cc379878f0b0a255c33dc921124e1a4c42d8a4f180224722c2c017136e1b8427984f909ee136c379866f0cfa19a433d878f2296122c20587e110b6218442c89c1131216142bd8d2710d22c7e4908d2716e62c768a58cd48b0b21844e0885b149e452c49089270386161446d890115160c746158615138a15022c2c9270476216c5278153163a2c7c2578375077612ac94e8585166a09fc8b18034839f293c5f884af166a2a147e681a5017216dc41589a1094a0dd42cb8111039e41a2514c73d0f0926de48e80170f1e1bcc33489b70af62e645148b40980316dc8974b999372315c4e78a8d8656424a434c92b115a21a44804a2994524a9442c898910c2270442d8d2716e612bc2528375254a216c4158a4f150a452c5464a29a54a21644c488611382216c5278d271452293c5f88b73927a242c43788b69683251459cc8c9050a4a3a4dbc9b7002e19a4379878f229608ec4908b41094a0dd459c4b41a3e2315a59cc91d163f1a5458e8859131221844e0885b1056293c5428a8d127a233c472890b22ca0c745908ca50c2a15045c8896d02824a4a546c6490386340459a85b713ce3f341d0828d0b2e185c08f9068936f12bc33480170f1e26dc3f0885b149e2a3258ec859131221844e0885b149e2fc449e88cf11ca242c8b2831d164218542a08ae19722101c4df4a8d8de624845468a29945224ca546cbf1124d26de00b89b918ae0a8415e823b0d2a21644c489b694bf2fc4514cb0f118926de00b822d00aa436241cc92b11de4624480483588ae255c90f84f3208a113a40cc4f3087646bc7a18637006a13cc403c0f301de450425647e18d26461c2bd92a48fb7096c173478f802e1e3c3378c150c5226b437247c7871e3d2a3c7c78f002e49b405180170c521f1c27b84f90b4a065c01a47c7802e3d0c52f89ce8f1f489400b443b89e61b921f8c2bb09f21baa00bc01712510f9e1798fd4838b2704423860d200e071432d43bf826e0d821cdc04310fd0d861f386c482cf034c07d40179fe2005c49241379302132c03cc9a30d91005e48f8167026e16042bf833b00f20d841f8843b0b5a053c40c91f712460e6c00b869308ae10c441a842c8737201c8fb814f002f218442c839b108e27044c480170032196c32c8a9f186e07141df83ed0fb61f843e387410f1e0c840fc8241054a2ec241acddb222920660b381370afe0cec03c83f10b5a2604054881918a60e6e304885b10c22a1442389c113f6416432c8a9f024e0e6c1df8e26887712bc26288290bca452c21d43f180f2) (q (ReplayFast.packedGroup 6 0x2bcc32982c307fe247449489270a122e445a387790f3e20844098c8d115645dc09282372136048c0ac822b15be0abc3c34c8d8e06323262ac35d000a352462a86f9056e1ba437384db0bfe414c8cb88ed07fe247c48e89231242249c8308e6d11b222ac426915f0fe244dc9245053856e1be414a8ab70992364e64586c298ab0d743108d4906ba001424586af0dfe2bb414a8ab71b2620a40db891f11da247449189d91e96315412e836711b20ba415a915f020d35261ae80051b4e352437c926324d24a1a6a4c35d000a369c31043f1871a12aa1aec00507e21c0c1ae8849a3e24a221aec00507e20d7442488ed07fe247c4948921109a20845944a6584be120a424c84900090d762b590ad24ba175482987030ad6084c1ae8d650d150fc648f800514ca467437c83f1056e1ba427b8cbf2375299648f88ed000a2bc48ce89231252248449385b10a1e0ffc5328d490e8e417415782ad09ce21c425d84bd25054676002919d0df20adc9349247244b3d1c01a519d923e24a491289230c120e3c8ce85ad1d06028c25584ad095e136c5c0526f81463a0a912c00515e2249a90ec25f1c0146761c78b9f19f2168a8bdc92b118a22b4499926f125938de48f8e37124543b68ce89348db347dc36c4abf87fe2afa84fc021003e17ea831c31d166538fe8e2881f903e2d6a1c0c5df070e0e049354005800a23fa1a5c829032a332490e800d894209f2002c91f11da003400285ff1a0a355c494834b12464ab437b89df235e427a1a5c8c3124e0a141a5860d0c1644bc438886b0f2a1e841ff823516422d1c11187450a2238fa6abc5ff0c12184c49189210baa43b2221c061088534162ff9063176234144a691f70bba355a682cbb10bfe145c30086091a0a48b46abc5a30b4a0bb40ca89a6800b230c002887d10e2003456789291762249c4bc834b22f506d613186a6826f06d47d54005918623b400287a1125204dc455824922ee29ba09bc9290fe61e841ff8d5708b23c3c09b4d5792521e8446c8e8524da22425a0c72d0e6a002c090815e800b00345d88005124d1f3e030822e800b489400688ed0696001479f88aa869716b42d8892124d22d0410fd16d00690016142865310461f3c2b9821f04c23fc492f88d9063a33b42a18921026649a486f80051aae0bcc1a5421f850a2244125821e9aaf1e546ab528f85e6359a912d22522f745ec4915289a35e4a1e92380349aaf355c81b525d8ad637ba912c00d0f4223b41ff89291246418c4938fd3846a48947e9524789f23a6615f86e89b1b053486f4bdd914a09248328a6e97631bc46da8833906642fa006c91d118623fc006891e8eaf003c130847f230500364769247001a24a43ab887d13230a9c8ca47578a12362a1b0cbdd16ed04de15382351761003648e925d0de20d8409b85ad248e122c46188ed22961bc436786af123e23fc49189d912420ffc62a8e99001a2d2c455400d91fe0ffc0a7857d22be1a9c4489137046601745a38b911322413440987910eae1fc417d831f231e36240068d8ca4bb249c92e891ca4f345b4939d2690069497692388ed24ba247a8b6c02f09f245b292ec8c324ba23fa936c47f204715f481152698c82499e0cb9265871e16aa931c4f71e8e0e3431f897d095a308c6c282790b4d497628483ff12463a3c4bd52599846361292ac8230f422c843a384071cfe1c5c29e860b0e89491e923924f8dfa3eac26484cb217e2a943635247924e23fc476917b1252247448f83ff0a12230c7e9c2a7046a3f4a920ce8f161d45ee95686f7235e427c920440f871a45ec20752418dee4ab490986e88ba31744480523f831a06240ec814ca377248c8dd923da09200d291bc821166548c68e288a086fb3ed4598837ca45b24d42ee8946a44b07245374b0d918a2c34449521984be1a9a649c70304ba084c66c850701ee324a90ac689182f305c341504985724122780c25f08fe3c02907c881113d481e5ae889ea3e30ae48f4c6f70c6e1b9a8f3c4110445475e1308b86a0c71bf42b59062a08b1bf42bc9044a39f15dc23f8bf287670ecc1fc51b7845e14ec22151ab841a04ac82142278e6a1ce4388876f0086088c113824902512a9e1fa8aa6a34f012420e518f8b8a049c4fd4fb9850a3ee2740c5111d013dee0078f7a90ef16bc43b46c38d86339a8c4c5e51991459e19a920e9e6710047994d058ca6341273ccfaf1cf1457e2be847f0d59448636792be9ef711ec7bd480b846a202a86ad137248138b622c8e2c95830c7c5604d6f898a35ba1b3cfaf06cd3ffe1248ffe8fcb116c3f24f639c024482361c6c321a904fe288813e8f1f13dc3c74d5f88ce3d8a6aacd5f1aa944ee22c91889a0b14dc682481581ee205273cc1bd1cf142761dc909c9ba309446e8511185863fba842c03321090e561ca837c9f5f06f47d751098e6e1cd44b6813f0e21410e12d9042a1df1774297413f8c1a04fc29f50dd8c1625b230bc61702864602856c5d5227542a685688cca0f30eb42fc50699c720ffc45f41b58992132c4148aa50d8e06d48334f4b9e96247a833c68b19ae0fda831c8330bce2b42403c6e50dd246bc31b880698cb14b463282f0a0b7101c3884d59876a14b25e6c6f90d4d2996309845d909a21ec36a435d8e062f34109835d0d15087e023845d0fce1e545328d59043d414e2ea852d0a5e) (ReplayFast.packedGroup 6 0x4dc8618035032e09f41c7849f10910d760028f4b1c0d0b4e1608137000a1bfc3618c89056a0b4c2398ab285a7001409b86ff19120b0436182b500d20acc1698317104a1152169c13705821b0c1508da705a623c447d8b1511e50b4e09b8af305821b0c1508aed0b5a2bc46d3892923ee135448f8abb162a237a160c005026e0d7412e8c5105a632341608621190a15cc23b8449002648fc09588250566209463282070612062c861802503be028c13e436784722db2160c005026e32341ae8621000a04dc12e8c51190a15cc16084770702004c861923f0256009405188250566065c13e42d3800a04dc12e835d1c0e0d9c16986210e06084c2bc8f3885a7001412e8c511c0e0d7465f8c850ae611dc0098fff05660b4c81e4fff800a308c56480692282115425680a305d613641dc852c959300c401780a506ca06641d5900a86cf001409b835d04ba31447038c2315923ffc00983670af242221b3c36700093ffe002813706ba32fc3818e0707023d2e26c8d07814628fa564c005026e0d7412e847713ba32141b3d04f1c0e4964683435d84ba1bfc5768295156e32244148367041a0d72361c6ff0d862ada4eec57904d91ed64648bf1118905f656491e6826f1ed40be813713ba3ffc7a55001a4e223ba7ffc5771fd70c146b349dd800a1ed40be924f13ba3c661c788250c5a3c624eed04f13b91a2e345868103ba0852413c82711b5321e594891e904f2374654900111451ed6494817d249e1ed47f58137000a11dc413912b11e223cc7ff88a4904f231c45088c90c26143c11b813d14fe456441384db0f4e321c227512b826e05f49278feb000a454423b891f1242143c8564feb82fa3fac8f687b49fd705f48f680051f7204dc8aa912b09b6230c7f588aaa0530494814512b800a11dc703844d089e308c1778067221e12b4051912aa2ab23e449988e505f245528f6c6fd077d04de002817d0af204dc239826d20c213d4559c069156504de09b8928a3cf1ad48ccc92122d316dc48e5133a3ca12b209bc13702f929165278a44a15b0a141538235148a293c3c98b9123ce1ada09bc579026e001413687b4a11304c491f41378dfa04da764d28d1d913f1608d81869f7349742ea82ed22d24a5441284ac8f6b23b4461892711220a9c7dc466d8bee14b2160cb870af209b4009925d0baa0bb48b485a3029a19b40c5426d84c22b320bec005058209b423b892902fa47dc461917719ea2cb20bec2c102fa24a43da84db068221ec7c6ca4f1c6f230c49189271ab349f449047b582fa0014160826d0c4211dc7038c2319c6381c2b987b5228212b40518025077235623dace5d00d200bc0798c6884db05f431082c102fa1c24352857312521ed426d826d0db11ed600286a50bd211346a482ef184612b405180250772269a3bec945119e252c87a88b682fb0b043be817d125238dc00284730f6a136c36c887d102e38fe48e892111da248c7d988d88f6b001470384c91c7e42fc18b87b49c7f230c48f8db592420a9c58a47b588ee11cc00991e508aa01a401780f304fa317c3da814d1f19341625283e509920ff20bec2c10efa00140be906109b613d40348451062e24a436c887d1046247448f8a9f12452cbe59788f4962b47b459e44d5925624b47e28b3c82fb1df471b82c10efa24a426a817c90771b2c1dd90be82fb47dc0028261159a3ab48a5883b09b613d441286d910f620ac0be85ad186a1af458a892100a63a2c1ba8593013612ac0c7818102e609dc0f5417d84c2275c2658829093e014c08489d10402485c0be809a962b47dc36c887b10561644490483b889a113c6a482ef0662019c01a84c9105242fc35e84ad040209dc8b146d98db24a0436c8c6325351df64768005058242b441d847708e6014468284f5021620943be8a5d09962c523bec4db2332275c34e8829093e14bc4e8811b05421df2682ce07099242fc6da869d1ace0bb425682eb23c920ee85680050582498c26d88251a0a132c414849f14ba274471f82a103b6485c131811b10761df6899893f1172239c3be889e9c7f001416090ad24c6136c9418d058a2e275c2d68a5d014612ac177845100aa422449f88d1129a22e49168d051c7d42268fb908922b3231c4509159119142268449293854e21f43d09289846a08b2941d0ad000a498c41282c10992132c41490bf093e014c743819304fa3d8c1508233124624a44ec91770e45275e4eb86cb24df0e0c85f5263889a113c83082eb05de019c6b384a5095a132426590bf18f204246da869f1ec542b60028573215a11dc02891bb1c0e13d4085924914ba2c5614c8b14a49314b43658309217d46ee265882914ba4676095852ea15b15cc64286a504c2014483084f5021601a422882eb0a5a297435f86bd16294186226844f05de355e72e84ac9a9340bc2264c5583ba062a14fc1bd053d0d2e1db831485830d2c1608620970b11cc56fc57d0d490b061df838f0582260435e8e7685830b043e3434b86961c2456f88f1117a23d447c88fb0c120a1415382350e461b54832807123ae222a56fc34b0e122b7c48f88c31252355c1538fb9046a1c8c44891d722ed2b7e1a5892690932e1493784aa86970e042ee90bf06961b2a006c00d1991001600288fe86bb0ba415a8f7282472a8c35b4005800a31543818849123e23b462a835d000a)))) (q (q (ReplayFast.packedGroup 6 0x333c7785069800a274c6828a17209e40d492c902f1de3308c19a82f1075613647c3913f0331341600289d3206a285c7788337089a11cc6824ef1801a3bc419a91fb23f23a2a81ac4a91de30cd48f249d393a640d4778904f12e53bc677884af000a274c0198031206a1594573863b0bfe45ec0999185142e132c0a48109095a44a46398973226e0bcc83488fb121a234444f8b572222017492d5069a26e248448e850b242e41a445e5217a2222cb28acd185094940d64e980051de20ccc50b8d05006600c467f904f05e1341600280330062132418a8b61066633fc6824ef19902274a6cfcd9f11bd3206019803119fe1292585c8fb11ce22e444f8d5f1269274e4e98a17000a320492c8b0b0aca3bc4817cfcf1eed2c2e50b89d3190212bc92f8927123a248c46c88ed17da0be43468b0a9eef3d7c01a4c81800a3f5c64085651de30ca4745c5530a9a079c3264c81a05e274c50b8fd70e1200148ec84a9003e3a2c052912918f200d461980152122456481a8ef09867159c64049d39eee00144e98565065242424e9c9d3001a001441484cb0992285c7bb90bf00a6005418a8c3323f215242a382ef06ca12b40178193225204240f581b70d8e1a740499158a3f320a400682f1094227447e2c64d238d30ce4e9800d000a20a450b8f77025e132485f91f906ca30cc2a785ff165e248c47f8fc5124130ce0c9813303b206fc35e86a7046646f461951f58c0623ca8decdab1251396e49a850b1cb530ce5978c33117e228446288cb237a2322619cb2d1251274e00289d30aca44ca4e9c9d31eee285c00a8005186612a4899869d014644a434f8053012e45668ac8de519eb232467a8e209bcb37944945159965e230c67a8e21124623fc7e2c8ab237a24727bbcf77000a159c7e2800d065247e42a9814706c9003626490bf1052132c4c0819500193f168ac800493a73f1c4e985e50d953dde0028567142e456425784cb105247b48fc836523ea051c100826100263f147bb51f990520bbc250854d13a219328fac0050ace0d940a38201030a046c7bbc91d11da497c47f88d912420ffc17c8f769447248c511891ca3db26045cf51598ace44ce25284a905de02947a3c5531fb2153250bc0050ab2285c19a85530a9a44cc848814707ba0e3c3264a17800a15648ac870923da00cc8bd8f47000a285c24191d7029147b6002855922b21c2435391d31b4a098c8ac8709000a474c2ac91ed184647bc2248c5ca3df0ca41828850a3db00142ac84a9014a00d40a384a505de154a8e9c0050ab2285c24191d722e345c46b3518587ba0f642a6517b8a9e0f842a95151a2a220a418283bea2b300142ac915922a200142ac8829077e45c61759090a2b300142ac9155a37645468ec85f3249144ae422887116b62e8c458511987ba2fda654cca911b93f267e491b0a1b3003c1309182a02f143c2c94381927a254c4a588cf116e25141c0884b238921de4a989331296233c45b88771289202e49f894d11a222e414281f7027a202a7ffc93d12a6233c45b8df9046a3fce09e87229f9347d44634361927a24cc4a588cf06c222da7dcc3ff1e593d2e93f8936853f427c14f4f47860a25ca79cc18f03d53c6648088db1256418c4564e21a55e24b2703c051019d31c663886d69b4f231c45083c31191349e48588f91266239445b889d07fe357a64dc1bb0261302e02e8886962b241445f890113ca242a579c25d23a52bc60ca8e830b512bb63c89036906720cc3644a61877e14b41d68024900f44642c845d180460eb44d344d58ba2240a21dd28121320a9c3c488c4877f14cc0dd852c870347dc567417d846a048a09bc26119090016002813702fa11cc193921e843f465c8bd892e82fb001409b84f31d2605f437b880682fb001409b82d3043e05f421d83bf070211dc0348a1f062e349c48f443b800a04dc10f82d3070211dc34e806908760f8450f43bf806609b403490d8843f001409b84f3043e0b4c703817d006a0af49348c57229617fc0f1891f1f0e13641d59133062e14f47c6882085a700c44dc916d1691087e27986f117ea0efc3749247208e27841ee913282fb001409b84f31762381c611817d05a61354424821e89ab001409b84f31762381c61184d490933d1c13b8a6087030cc490f42d3976249a426a417d800a04dc2798bb10ae609b4830801302fa0b4c019814d21be1a8421d83dd07c244ca169c4f3006a0af462b86e91fb207747e4417d806245b480b4137800a212427a817d05a604dc866838086bb24f445b813d23090b0664d88f082fb001409b82c105a60d7442484db258e1c0c64484f515da01a4278915502962094159820b02fa07ac90a8af11ee607441dc8c0a95e30acc137827b05c212ac35182ef08a105f615985ff03c605f413f8ff304f905f6494817d0da52bb6002813705820d7442484db258e1c0c64484f10ad62094159820b1ace3594344830903c60744626900a957711dc2264849826e212416980051c0e308c1ae870319122aec15a82b323dd2aee3818ac91ee601a48a08455095a0cc413891f890930b4c0028e0718460d74160862109ab1124096852f0bd2269a224c3b90bf50e062398ab3243a18821aec2d3000a0e0478c835d0bb245c21c0c2d30c4200141698fb907020d7427a84f1026e388400282d31f720e041ae84f509e2) (q (ReplayFast.packedGroup 6 0xaf48404a658d4202424f2c0a318f2042404949d789062f821afc3b107f109e60b5923f210200d20b5c64323f505867d78684801b0014006816102d600bc13c84f50abe324c1af487796a622421afc7030abe05242a98329151e2994353416b800a05842af89e482c309e41af80f710ee0014006903502c215642b2838f1706377c2a38c231b0a168a0b0c279001a0d7c07b887701d603d427a800513ae0e3c6ef91ef02d60bac299852d1ace3a0c7d7825d1f0e0b7c2ce816082d740d42a9909105e209741848c852186136424182df019605ac04849d784f20d7c27a800d10ee001407b903509b6338c7bb831705de377c2578c231b0a168c2ff89d69eef0d7c671887717070e3c1788d051bbd28fe5c186d293af497c49489270da621f443d87f3149e275c51f891c9a0b0ed418a4ce390ee0e3c13c835f000a003407b90351bbe308c6c285a30bfe12bc27a84db06520bc4179885511da248c49491370da621f443d87e7149e2d5c0e78901147f17043594877800a003413c835f01ee40d4075802f10ee159c2ac85651a0a3ad48ad81ab033121de13c835f09ea001407b800d206a00c426d8e8b06520bbc92f8ddf11da12bc611844920d2465c4948927124224748358a3f0c0645fa1afc00504f2338c43b925d006a49742b3835e99c7003413c800519c640d4159803504ae0f7c8e3885099c7001467185590bea054c0068279142e00d47bb83350a0d3dde159913f05e23cf625183832015338e00289e590ee09e2006c00504f200342af8851249e136c4f286271af6153c18b813319c613d41c783291bbe168c92f84af0b5a3cf44868da311a2254c21f8c8f1ed93cf6855887d10f61e8452786b322cd338e92e803493cb0014006924f04f23cf401789e505de377c6118ce303323ad24f2c00504f2003479e802f014a03dc927855f10a2136c2a685531eee17fc099814909560dd4176902f12521b4c43e887b0f42293c8b391e72362230c4f28920a2cf40844674f3d8abe21de931885187be0f8c2a6400d800a214490f827909b621dc01784f5014a03dc006864d22ce471c2b385590aca0c5c177925f1bbe12bc26490bf1d6a063c79e8e5b91f6396c4a3400d801a29b28b3c85104f2487c43b84f5000a00bc26d864d1d16153c18b832905de05246ef91bb099242fc75a818f12523cf692f9121123a21f443d87f31056275c77f892093af241c8bf843e90ef001413c9263006a141c19a9167227e275c4e8827d105221dc85f49d7800a127c25189d705e20edc5e34877870612aa428c005243e3cf42ac887724ba00d41c78ddf24b2168c0a9854710a121de13c80051e7a15942ac856709b621dc92d91b92362465c4bc88bd11a247f48904f3da43e09e400287091e7a498c27a91d306520c144288e8a9e7b487c13c800524c63cf413c838f1bbe49642d185ff09b60e3c6ef84af1246249c93392718d661adc2e091b0a4cf21ac51286d31251498e28383351e8d3cf690f8279000a3a2c79e83350a053cf690f827909b600d4494912110f6293c8cb82ef124e3cf46ef525d8c7a499a0ecc1dd03b2153a92dc87110d6205c512912111f625344a389351f66239a916c1df03c6153a90fc00504f20f7c1f1854d0066471a907c901198e224a3bec77d12653c8e7918906a3fb465c43d92c5149e0be44bc88baa3eb23d48bf892f113222cc6af88e0a3db47d447a4b25964a23a286cc8fb241e2432586cb0d11dd367e0ca85db0b4936667e68d9e90ef21dc4a94b159b3224d243bc8cf054e21da2a5c54b0d09146667184a8881f3e3c46142db9e2a1b5213cc00504f2157c90f8279249e0b6c002855f247e0ad407980a5081e0a848fe84ad09520dd425782ef0a9a42442a98a430bfe23b48178929162a146422b8d5121b244da28cc6d5162a247443e887b07fe1d1c28c927aa05f157c299852d02c6198c353440f800a157c20780051f9e48fa7e2c5af1165215612f8854947f1acc43887e712ea106a13cc2db23be0b6c13b800505b6496c13c91ed095a0bbc9168fc484f300142ac902f05b628fc13c8fd724b2265a92dc2db000a48fc7e78e8b014a492617784aca47f3d1c54889e10a9d40be16d902f000947b60f4864ca05f40bc13b84a9095a132c8f682ef1f8a07a4916c1e50aa940be8998277099612b48f682ef1d150b6e16d80050abe40bc90fc63123f70ccc2a6502fa3f61c0c92780050abe40bc8998c2315923d1c01a8329041618cc90a521780d6043407c51fba49e00142af902f22663ddc1778365095a18cc051854f09b207641dc83b10d0947e61778f46a05f40bc6838cb49eef493c61180050abe154c2a686331fb206640528ccf99c609f24e9c44d08aa11dc03442db800a274c81a82db000a413c50bc33312e10b6e7bb800513a640d450b8c23089241a48cb84af159200d416d85670aca249c48e8ccf0d650b6e8cb8e8b06522484493891d17e223644388817026247e416d8fcd05f242f28fcc25d028e081c0c250698ab214b41758e8a9eef285c00289d3206a3f3c83492591eed41a68178e8301463e1c2cf84aca06b1b0c778c6ff14b1285e6408a169a0b249c48e919704fe479c667c2db11b20be44764a1793a6001425284a9014a3f5c01a8e8d23b20bbc7458c330ab204bc2fa92c093a7001450b89d3206a341492c904f20d2) (ReplayFast.packedGroup 6 0x249475b88aa9547205c092852083bb13dc27c870d025f25fc32289ac818b031423c81dd0aca432c0978b53154600c43218ae695470c0c21684c307f20ca41b4412f83ba03142b284f709f2324a062c0c503ba13cc19a8e66818b469409780c503ba15645d8830b077e14cc2968d67214e058c81684351e4a427c02740c583ba2a8c79780c505da04bc0ee8af317d62d4c71bc16b06c92fae09780c515e60774532c4f709f22992579c69f02a639ec2fa4aa383ba031409786a10d463b9c9238a6585d63d1a13cc1470aa103160ee80c50dee46bc317924712fd031609780c514ca09e4139842d086612bc01f8aa304c2249c0be88cb17d62312551ca6521e209e60ee812f0d421a8c923827894cb07740978a6504e610b4219803f154620547a44aa3893e031427c84f7025e08cc0ee869f0dc200d4916827d04fe2a8c71b4a6589f213dc0ee86a114c904be097830b025e077410d8af3084a4754175912a95e71aa435586f115e544ae0ee89ad0c8a0af47a4869d0a99378637780ef095a1df6177854c84371bdc6a0412f83ba04bc2ac901d077e1a9c23e8d67214e217c36e90fd241a13e40a38034825f086c27b84f9253e1df410d90f103ba13dc27c912b03ba04bc27c89ad057a4314378869d157648b40ec91a11bc210d28d0c5f5232e12bc85381bf04fe249c35d8871102e24844918d499a922472895c5670d4e1b7401a81472105086e0ee821b1edb18bc4ef421b8efa44ac0ee80c510be086c8d0477d83ba031423e877d1e162d9427c80151d0e3ef210dc6f10bea007c097821b16a61bbc3218f6d006946860ee918596a63b9c943512b83ba03142b3912b02d6131c899512b84f2428615f8f6d814a485a6bac28521411df60ee8537018a11f470e8f0b0d5609cc2168433232e0054257803f20d220e437785ff0efa35d40be88ca9aeb3db46ba8beb919222842858bea9edb44ac40b8f771086293c7b65069a2323ef27bbc9210cb646846a4cbbb1155087e124888483bb07743788927043e13cc0ee86f10dee0b4c8c2846f018a41846a484af1eee0c2c852803f20a705f44614f779cce0bac852803f232e3ac65bc88c282fb0a140be4b79850a3db411a8aa2843f087c5bc8e6b88f215c47b04b79a34a2de2601d05322cd2de648f81dd0dee031437890691245087e0ee86f7018a2de410f88cb118a231c23c8e6d1142408c8dd421f96f2077437b86f1018a469423c91971eee408c10f8e6b22963ac4601421fa362087a758ceb11cda22c2758c6011d6222aa601c235125e300c45951bb860643c261bc4af08612de606288c303ba1bc461b80c50dee2de48d2d053230b49a48b3c03509ee18fc27651198212030c879c0c70861414e018916c96f311f48cb828520a624dc5bc892aa0a711f48cb906920a542865518f6ca0a70a14497894116f308d493a8b791d4130de0ee86f71246247c47f891d12f64444284828510e230dc829506991fe2364490922b1c6d39ae4578e6b1e95315601a8fd918a9414e65e811f24a907760ee924724d248940ee88150dca369631f89ce982711f41314b8385da16aa0eec1dd09ee1ba488c86e486c311f475641dda50e305460980c50bfe07a40f186e909e6077423e83610bd339ec139436188fa2e0c354803f04661a9475685e91b4a465c2fa836102a610b4257849f04fa09fc55186ba8bd30ce42c185e9085a413e24e8d4497071a94702843317062bca0eecf8503ba11e450986a50bea054c87841dd805e17fc0f48fd903ba078c37484f30672004c7c286e909e6136c06291a5209e414c2fa91cb20d2054c87882f10d46128c0c190a104f941a67c291972296004c35381870466046c09890a1003e09f4027849f086a0bcc2928813103a27fc3cd9173050a0882829c57306160efc632504f89b641a46a2830b0946127421a902f9f0609f27c2c4c50d9239ec7c24adf88f22b7a5c1c6a50bd210ca062c6f9018a2e0c773c4f715292e0e37c80c51f3a2e0c01a4a138ae2284a689cf75009d2bce2fa8152818b031427b8e92818b2e0c37c923d01890b9e6cc831d0d1a3092062cb8320363b9c01a825d0df20ae457982070dd20b9c0628d129dcf3b9c5c1901b0df200d415c86e90dce136c27985ff03ba40bc19c904f20a641a4840c30b1acd41a68a591cb232e22ac48f8a7f10422a145bb504f8b0635142f4849d086a10b47ba86a321e540be80d8f77860611e48784ee797061be48d791f10069366618e813d048601747738b3297071be427c8fa0961b18f47d24abba30a47e24ebc33515762f5a4d5c63d0b550036002800d135613e415f92471d2631b43788519814a0afc27c802f095214646118c68935700344d586f7255a46bc01a49ab93ae003400286f9056e3a4c86289aa93af00345c184f300da00144eb85650ace00542ac84f7006a0af493490c50de21a7434f91831246349c67a88ed232e2c348d88d99136a21cc71b4b0d992a21c440b8795161a36667d98d9919c704944514ccf828e359a4ebc00d170613dc00289d70de2299601a82bd2189275e0068b8309e6338c03684f7000a00d432282bd0a9a1b9c177854f245a051c00a8ccf14ca275a667cccf095529960518c7913ca3a1c5324ce3801a2e0c27b8005192700d45f0c64518dd2e0e002800d16a600d400680050c86285c5fa904e96a7))) (q (ReplayFast.packedGroup 6 0x58225fc0c5124a13b427c84f7097e1bec90044bf8a92445418580a305e613b409780c5036602fc279918709f213dc26d823b0d2e216c4308a85149e270451d84bf060e0fdc01289ad040a1a142d681c320b246ca0e1c1c3126d1526276812f018a06cc2798549086a10b4243804d0cd912fe8a5893d121623944a28933063a30ac54584bf1535152627980c509da04bc0d980bf230e13e427b84db086a10b401f8487009a023c046854914c2009453083f7230e08ec34b88611382452c51d88d515bb083c0c681bb0d0929868c3823b0d2e21844e0914b0046422446acf19102a16dc73d4815926e241446f90631161152649e890b11ca251449988cf0d260c74615824d10b2387c25f8c1a89db04bc27984f7067213b482784ed061613b440a89ad086a13cc062842d090e0234026808f025e13dc19c84f9057a1524178838314c21c3401285870dce04ac1008fd9030520562768d0b09e603141858435085a121c026839489db031427984ed095e131456e44ed818a04bc40a914b09e6461c46a86dd09da0bcc6f08e7d0d9113b6062812f102a235427b864b09e6461c19c84ed232e2494349885b10c2293c4e0920b12f2152446148d5818a04bc8a584f3230e1b9c46a82f3176237868cb89250d26216c4308a85138244e428f892b125e236c676892c97631b9c46a911501460bcc062812f09e6461c4e4827b135a0c1c2d685f9036e07ac099892522961a4c42d8861150a270428f892b125e267449648d5935a0314276870d09e604bc27b83390a930bc425183832016064c46a802489db04bc27984f7067203147608273090e01344d682f109460e0c4e88024825f04bc2a4863909e62d4c27689b90069152609784f30a922ec4317855718ae2b6c6f0923e976315240978edf0c861914279833508aa0c2c1b28383006a019c792885f0aba2ec42628e369dbf04bc27980c517fe13145d845498a9204bc31784f316a626e476f803494cb24cc75b88b68a9304bc2a484f3018a2d4c532913d0c8644cc85384c3098a249433e9247057e029438690c320160cd40d58455089a154c02a80e708ae04cc16f8233131544f62798b53018a26e45ff8035098a45622a4c0c5227a131409784f3232e12bc5ff8547089a115c2a4513d825e2ec62798bb0a2570bb4296909f14c1091e123869682c7083416f8163037d3dde8a48f7722ba42d64a18931116a43d44664f7790b6218454288471eed3e9629481529e931bec7ce40bf8de602fa77ec6451f492b768c391970a9344f449242fd8b5e2b72097d1a505fa18bc2a4812f1e860afc5a98563006a3d241ec8efc9e930bf42a4812f17ee3d0a33eca170069152609782fd0cfa429c24e862f102a26b452b8193040a19bc0f581530a920bc233ec2fd216a04bc2b185570c5e031440a89ad14ae1bec33e866f02a6461c21a803f169e128c177855503be39ec13e8ee704fe08ec65c4b4f85e212ac2a4827b03d50bf609780c505fa2d4c5a7855d1762429c26184c517fe190c71bc0c5061600d492382bf014a1c340bd900b189706c429a4bb196a612a490691be969f0bf40978bb102a60bb45a785f4976304bc062858905fa2d4c0628a1706ca00d41c19247057e0294254852b098a1c34861820d17610bf627b84f905fa00d241dc5b114410bf617e80c5025e15748c38d0b0c8a0af486281dd061610d4216803f090e023c0268089072a1c344ed812d0a6a20ec49249db8522080c16f483b8b5a20ec251838313b6402a41dd0ff0476216c527840b09160bc4255854904f607ac10180250726248c49089271d42386c584828d1b850e5652e834d8d9649bc41d42fd825e03142c482fd05d6312a17ec4f909ee00d406282bd218a07740978589028e19140e0814f230e342c26d848b24360c5c17784ab014638dc7cf82731d8220ec243803f04f616b403781eb040217e41c989250476230c48e869310b61e4c42c8abd10c21f444158a85081632e476582831242142c67e86490e721cf400e87350e621f0c3c287d900120bf40c8834d072a241c82d843e872b0fa41ca85969c6f17d438683bb2186081c8b1802483bb429c26184c5093e064c805870c825f04bc0ee8a6596a60bb471b41dd94ca04be0978b5303ba18bc37782bf1e5f05ac01a4b3997e22ce2551c9431262253c45a8ee70a162fc455188709e4b14b41df909d23b107760978b5303ba13145e8c4a9094a029467f41dd825e03140ee8bff0c862d4c5e891bf09512f4615b812f018a2ffc3218b53214e130c1488035014a402c25681ab05de42445d8c97f090e43c24bfc10317a107760628bff0c862d4c3869286825f031427b84f903ba04bc317897f006a1bec37986e102c2461c21a803f1f4e39ec773823b0d2e216c3c98c93176223242db88ce9dcf250c49885b7129d39ee73d88cd118a23248a388a09cf727c411d869710b61e4c5d88c93926646c49194bb1a1fe216c3c98bb117d74a141124bb1850a28124f8c94f046a47247504161a14e130c24f8193040a0fdc0b0827c83bb13e427b83bf0a663d1c09689ad13e2051c87e412f825e077415b80c509f213dc21a842d090e023c044803515760764255827105bd077615b90a70986127c8058193135904be06281dd098a13dc27c80c5025e342c36e80351576153c41d81470b5a2474490850b15e7) (q (ReplayFast.packedGroup 6 0x166425686e905de19ac1b44205830a022c04480c503260d5423d8bd1098e12bc05f803507e6332c1b9806d123a003c04a91c3007e0814493869514a22ce22ccc2bf0ddd0fee044846d20c10256084847b01290dae23d8e5486ab022c0c283fa840b253c77388cd238635d20d9c18506d5064e2b081b2830b022418184f909ee00d40458089032615b47b08aa90a660efc22b847b0b5a429c21a8f83025a08240c286fb0572344a0c2d0a7086a022c1048ddb007e031405f8089057a09f413381df030a201a0c9c08b0c6e064c37d8f9a832716642638e87032502567bd82650129064e0458599214e081424e849f095e18dc27980bf0112031415e819318d609f40f5858105e209fc7d7813303660c5c342835306aa43c42198099007e08cc40c8809129e3b9c7504819824624ca404cc1b123d16660448f7f086a02f425582ef09560dd421a803f011210b423d8457011618dc06280bf057a2984373818f03be1bec90185991dce201e4f888cc8b33091c42d87931056324c49389210b6e165a045c08b180649a4045436b83c602221adc945129627f449e41dd8ab60efa077cb4901de1bba083c25b19c1022e0ee8089018a022c18881e3095e429c262835b020e250c4a4894f12762e8c4388823238a0dac45a41078112022c1888107086600fc2cc85ad04761b8e29a86bb82361faa2ccc1dd0116022418881e310ba1662083c08b020e02241888972820f022423d81dd01160c440f180c5098a0d6c85384c717fe2d243259047020e1ba41df870d0aea09a44ed459986b613148538089062225144a5893d0a1e18041b58a67116d0dae2ba83be86b70224188855b1e49022e062808b1249078e25480a31efd022e04483030116078c2629197095e249c8788457160d022e0f181dd011211ec219808b06b6031404481dd03c6131423d859917fe0f841eb836a8b3303140f184c503ba192c5ff435b83ba078c045808903c612bc26184c508f600cc1fc919710120d6c11d911a86b7452c8cb8a65127a20648d6408b811211ec26284c3214e03145ff864307f20d6c15f80a5248e12b438682ef19ee402c8618103011606ac16f435b96a600d20f1c1dd0952028c04491d51efd077635d81e3093e130c853808903ba0c441ad82b7201606b4625435b83c602240ee831106b643c424e90a701120c441df83571a890d6e0f181dd011211ec24e84f909e603147b08d450aea0d6c132906883c707740448311086a36fc23d8ddb095626b42cc82ef018a0af40f1831114c2075c0c984351b7e11ec7bf8f8301860b7c5bd8c6483c70314386808906220af453081e30dcd1666491892103ba13cc4ad80891b7e11ec18884351bb612ac1ba84f922261b7437186e114c2063c2cc4185848e216c3c9823b0aea2fa40c24599923e22444ec850f174a32ec2cc46e38ab641f466790c083bb077435dc0c51249077627c84f7006a077432281e301121b7437185ff15160c0c8a58807232e127424f84af04fa08ec13f869505e2216c4308317149e270435d853d12792a2e044830303ba078c04486e314c310b421a847b102b376c8174807898a1b143648815037a17e20eec9ad100e031415e81dd0dcd297e2b48be091ab251428589328b030ca4178436b86d20dac0078580900f13e427b803514be235453080890606452c4039197057a10b47bf845701461a4c255900b10b60dd40c7882b0b2e2482530c02301120c3401091cc94bf031440382bd14771c3437348d5900e0af404480c50dce1c3418183290aaa0bc40ef8f3c900f201c04486cb217e0a5c14c830d2399201e2fa8c35057a201c0444815861a0eb46b784aa900f0c0c8e68d6f13a1152670984a885a723fc8b2891c8113152416980891f9e459a3dac4c50bca4a5a2a4d269011113b637a8d3c85a7022427c84f724e5080e28786010b62201c67641c3863a01746128cad0d1a101c30585411366058615289be811303140448924825f0834660408989da031404484c50386130c85384c7095e058409782b70522023462b82d3124e152422b846b089a113c1f082eb006a080c219808122a515262a4830b16c20efc01a85870d2604ac42d8b95228913b60628089098a070c85384af02c204bc27681b30f6a08ec40a892114f2297a40ac30b077d1ed604484c5124d13b6062870d17fe0b4c374904713c248a41ee845508e2355a0e1c0c5025e058404481c3011a131425784ec8a93465c58344eda346461c67944bf949e24845d189228387022425f80c5230e1314257812f0616070a25fc0c5230e022426290a7095e12fc09780c503660efc0e1c23b0d2e216c52781c309da1ed41d7c23b075e1a5a276d14b10b2262442d823b127a242c4728945119e24cc30a8b21063a2b8460d41c390c2270442d8a4f09da070c52f890511be459449644ed927a242c4728ab9128912fe0628089098a461c11d86971f1a216a046c6fb174d0226044816117a102260b0808d094a0bb425482b9086a10b46ed808f0112276c8ec408d811a05841fdc637057a1bba046c0c5011a1c340b08395857a1ba2046c03307f6058425282ed095204bc0628ec104e602f422b804f08e2023c0468395057a00bc019914b0afe1a4c43089c1123e1bbc2ff8c550a7a3ddc7918f19102a16bc8a6416189da04bc06281b3097e26b427b8637057a) (ReplayFast.packedGroup 6 0x4640c283fb069a231c464850f047642a21a6c241069a24821fdc08911f222f427c83fb075d13e6044816109e7146401a44a380c2395a0c2c08912ae04640c2892111861a4c42c8989017e18bc37782a109461a4c42d848b149e2a14493891d0b6e2fc459a8fcd0a16161467e44a3a0fe04cc7c7418582321c3405f9184823302fc5e78925030a04643de89408233061408c87bd120d046608c81850946230c120834c894702243de88f4830b0614490448582860a8c11541f5a2962e420c2c18511fd077e0fa85b50cb5061608c808912ae02fc11d869710c227040ef834d03090fee257920c869b247c28790b0830b194c04488f1238a06141a688a483bf02244ab81190916194c0ef439b8286401a0efc1df11d9046605f8bcf02310bf62da81f30cb507063a0871100c23da208cc161017e47cc08c418f81123204682867c823302fc17e81190ab6454208cc2fd017e1bbc2ff86e9147a02244ab816107f6029425484ad05de12bc360882904fa066c0c781c10ad212145958b2f129225048bf892f116608ec3498b110a160bec1cd8da10092216c39a8711026a04620e0c1c1212112164ab8569216a1a4c42d8a8503650fee321803485fb02fc37786430dd228f40b082fd006a029425484ad0d7e0bb435e86c10a6a06b413e42fd817e05840448035014a12a42578957165609e6476897512390586044800d02c224920e0c2ed20a20fec242836882c302fc15e84f90ee60af405f816101122d4c93481c111da249c491892113b2143c3748a670e1a0b0c11d869510b62184527884717463c2470d925109761c520b0c77304f202fc25184f305fa08ec05f8b5324d200bc47f8923118624844ec86950a1e216c43088591e6e27044c492390a7a0c5c50f909300aa2364116831b02c11dce05f8b53123d1afe41491d88bd70c9c84941df83be248a27cc6370ddd13de4f9812b004913ce15e86f50dd1077e3498859157a21844e0885b10562a148a5891d12423ecc0ef44a38c6e272a17ec925011210dc4ab82790d260bf41ff926909030df442d43fba0a243e21a6c57522a90bf605f8b52840b07dc88e40bf89f213dc01a9269017d064e2b38b0c817f022405f8193000a1be47ce4193924a13cc0c988fe83cb430c1704193832609e449082fd2145064e27988ff124a09e48518279011202fc7cf86451e9213cc4ab84db03262f8426d8859157a37dc18b82670ab6465c10291488327255c4908859157a390c6fb88610e4a216c5278a2f150a0c5c1ff86450382248c71f88d9124e0d345848fed063232542aa88ab097a04cc1228063203e1d0a05fc4f7011202fc31b8193000a47a437b855f03ca076c5478551242a0d4c57a4193924a13cc47f808911da428c044819311da216c1ff837d923e0d564268920832713dc27c80bf0326155c7a382eb1f4e359a0c9c0bf06aa064c5f04355811213cc05f84f906aa0af47ae826506fa33d4693891d0a1616dc579437d802a12047de8109018631ac3b943558ac63bf205fc089001a02fa1a6c55d1df902fe492892109e623fc04484f312ae02fc13c869305fb216c1ff884d123d09e604488ec83bf0ffc598891f13b228441be82fd13060fb205fc645017e0224279895709b609e40ef894312922424466893111ee0d3452f88b4869b2eec092824903ee204c40e8abd0efe056409983ff15ae10fa18ac27f206d09e62ad8be083bf248c04484db09e6255c3498645017e08140ef42678ad209e2102c859157a216c54288ff03660ffc2b4814718ee10fa0efc69310b62a1447988ef1776297c45241b39a92248205fc4f309b6022415e80bf0dba19140d981df12ae20cc492869310b62a1471f41b392ae23b449288c3234633ac47f885b10b20ffc5278abd1e96213447140bf857a1b9c38681df017e06ca0efc829093e27420d9c4f30112255c26d892504761a5c42c8abd02fd02fe27984f9017e3bf400a8089090215342a78abb05d604cc255806d13ca48146b38e2123ea249490289570d26216c42c8a8513122c9448e8fb319c6403a05fc2bd1476342c05f81530699061647488f511a633b4478417f923e23b446c913b11fd03164768b4311fd02fe15e86e70d7e02240628a5d017e15fc01189d1036e0c542518b4e818b16b415e808909e6255c26d80a3095609f41ba82ef031e077c2aa89250d26216c42c882b157a238c2ca8b9911da0ffc21f89d9229902fe279808909020af44ab84f914ba00942c4857f20f20edc0368b4f02fe060449291830d26216c51788ed11b2247417c90d4812b1bec4344089a34a0222046c02f006648fc636408b9ee60b92044c18501120234045408983660614045808905da18dc31a8364811302240d9831105e6031404580bf030a064c13384af098e10ac2cc8355012a0fec67886ef05420af42f58205100d17ae573808886ab02241aa82bd006a332c036435598ae01b2133c18523aa06ca102c23b048e216c42c8a851312483c9138d01180106ce0c2808b040a02340d94205818a022c04481930bd62aa20d9c355030a022c10281b3098e0fec1338635214200d2133c0c50112022c0c281b3040a0d542cc8267214e064c01a83f310322024878481980220c941b6480987e62b741ac8cff07c9201e4a78909119a488444d4205830a0314044808b032611ec10280a5057e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91443089c1045e08ac06f85431c2a2af4392822900ba018473f87111c56035a5f8c1b704312f8603091b6975f09340d1454194121014589831d175e13842a04bd18aba154a5e7c5631ed52f2e7a984df1a9d2ee620284df17712d2e0928d6a8f4b10145a542e7827a08dc02e87a505cd284623c8a1097630a9c11a89ca974b137c4e34b99803e065484a4b958e02337a5c7c42d093a0bc25bdd0e524c92d8635486ab0af21c225afc433076a30324bac9751e81150603089c50a812cae2888b908a83150c2a0860d1af92b8690a8b2b21c518ce57081d90c66305a225c44b01ea3d1a5a7c8511e8e03d4228499b849207dc09282a71586271c43e8e9d026a205c3ca8281050638944cd822496870cbc5b88df507ae3a2a59ccd47211e154a59acaab1b66019c4f54b318c122f2a597c37b0c2a1642529ca530d2911167d780cd0a6a0ed417684450049173e5278a2f08023cac359841b035202d41d18735003a20dc517841b074636ec2e78710878f00e47998e49078e0dfa4b4c6b312d23602595c3f700460852592c01f09ad2be61758af8963b23fc1ff88ec961b137c6fb4b099b46021447e4af38292154247ecaf311fa23a2583cd0912a52bd615388c095e723f46204ae9919e12cc45e4ae183b22bd256ec9531bf21b4a18dc13d0636182c2a14ac9a5262b0a52fc46f159210cc1758a5f1a452b262378ac909b6399c56bc2eb21e12b265648791144a24a423786ab04ba42aa564c46f0d56097446186d908de1aac119803f04460a144934a8b866a1142540c45114bf3e6422646d98db209b453d46d99502297c2b9856714f609ce1398c1f1f6230340268307004909ce37886ff08de2a2c228844d00aa019c26d827312521b6455dc87d0f422ae646182a7251109ce00f89811572054c1394ab98a0a0f6c8c44ab1895e3ec2545c6f10dfe0c5c17782eb1f621af46648929229647dc5458a8da3ba1b52545c87d104614f448f4a7b88de29ea530ca6108de3482540c46f06c229ee8788d2114c301a407a82eb1ccd297e2bc86fd149128ee2e190028387208c3f987a108c2070a518c5e71779289e205847d1ce22ba250fc31b12dd1dfe409881d13121dfc3cd822f02b601cc1124a118e062a024f9c923123e2e3c49449f1a0ae249a4f2c8d908ce22424edc23b1f51173e3e085cf13a3144c5c849cb850a380a2a5c5670d4d0db60c58189041a04c2103c329060a0db20b1c02514ba2ac204ac00f04b6081c1099117208600d40818095037606b40dc82b502c50256007821304b6445c821854b0206081c012813106520c141b689cb012a0ba407980c90121272e33591028a97008401183f502620c3c2fb854b06d926b612d800f2079260e19383250a031404042850692fb0ee4269497596be390a00bc085002d23f620083ff11f9081e0a38207031525ce019802f040e062c54882de89ab1354486404184a601024b8ca851f9a047c3248a4f0a162fc459a8b73051a2e4439c8d711b85256e2ad852c91c7100448d4869824a2fe4518804300923a9242ec2611e15212614281f71e3a0b1a419c285054e2c3c0d18f1310e9206612582a71d0a20263d081a28dbf1b7436f80f881a70354069822c8fb724943ed8922900f0c0c70647db89b61ef411d8695259e21623dec08512511e3e45f845b11791dce47d8cdd12691afe13f8cb88c97289c4ae45998bb629ec34144f98b7a16fc39c41ef83de1d02279c45f0d250d367ed8c1d0cb10cde2e38ee8831f191437240bf90e2208c5be409582061f6a044c4571a7e497a042c089001a24940448085069a025405f818f056e315c1ee84a5095a028c26c83b516c1063e04a80bf010a0d340c78c570dd218d4386418f817e477a0b0c5570a9902161a6809510920d3404a80bf006213e48498095017e0d340c784f9089a115c50f8161066e48244e684f3010a021c4b8823b1f4a1a5c6c688611382478227cc3e107b22fdc62b4337866e44120c7c34d017e13e41a68031012a02fc0c78a8d09e702242449060831f0d3404a818f08ea2c720c7c34d012a022459d869310b226240c782a109e6287c02a87dc89e702fc1ec8bf6831f0d3404a80bf139a063c0448b3b0d2621844e0857f179e452c0b08c570bfe0f8448f853f143e113453f8133010a021c86f8f7711623f14456418f812a02fc1a68337143e00c40b08069066e11340188475031d0d360b0803522da0d321fdc0671d990d3604a8161017e02249098c570dd216641a6864b0df613ca1a6c0bf02c2484c04483fb0699166605f8161012a00d405284ad05de113422b8a4300ce2f3c123885b1056058404a8c57017e3d3c32585ff0112248401a8923014a12b417786bf06ea0bb4521844d1f6a019c48e81dd091116163778f270dd10e6e306839a812b161404a80bf0b3218fc3c78bfe8b33166415f81610069166605f80951f9e058491244f98c7e13e43724585812a161431f92788b0b02fc2cc809502c21b9427c80348a3314245a344f9871a25f47e386bd21d1025604a8924894746044a2409591fe02244ab809511da0ffc48f869306aa216a0c2c50b1ef9046611d90b0812b046404a818483831ce439a87170946070204ac089017e02540b082b717fe190c1fdc035014a12a46118ac8812b18bc04a434d8dde1ba4317870c830b249447f808912ae) (ReplayFast.packedGroup 6 0xb542f785d7154a485431b80350dfa3a6407b9160843b33644e641d185aa175c5688a0f22961bf435284570d4e17bc60f8aa5018e20a47d784af0bda08740e8825f08ee23f46928e5b2002435c4f082a71b4d27868a5906d21ae38e417c8ca883a31a9c13186a509060b940e88a2d006a3364034845507a62784344421d8bae2b448a586fd0d4a1a9c2f78c1f154a031c4148faf095e17b42d6847308fe23f4692821d04c60b940e88a2d054200d41f986890bfe41b210ec8b9126a24fc10e90d8941f1bf435386a505aa2a9406380c10bde307c4148ad10bae3ebc2578a0f04c60b946a684731a922b6c90a4d4d8906352434483531a1d352615a89ea941f1a9422b86a708ee364404388fd21220c5c19992150bfe18bc4f58d2509fe03e41508e5b20da283c6cb48e391c623ea671cce3112934c648184df12251a2e725891085ab1bf436286c7217e1bf435380231e6a13341d882d502de1a2a568c5e70ad61bf45684ccf88e61594197897707c6333a697c4731b3a159419787090dba1aac22990db00ce098a663c6f91589308e3748b71857600d24bec6c912fa1b1a0dcccc70371258e611844c87af11cc2b88b71065e375c1eb89629a4f03dc2804d238d8a354c3634d219ace0bac59c4d1b88e63652689c6f10dd22d263738b491a170f8c2804d098dfe32fa682c5d51a99111617182e903b6085a0dcc5dd142a1b14066802503721112680c5a9101e42fc0b78dd499ff156487785dd217e14b436582ed02de37aa67ac56704d9331e2f186c517f327541da8bf8991711e47b04c518aa60bac6b34c199c761aca3cec5090a1a05121b1cb770f3a26c21acc261030e004c1ac836305e10f762d283dd0b51303e31d8c1897ab34c45614ba58dca1b9c60a8b8781ee00d25c2c9e5181e44da52ad0bf0dfa2952582c47d04be1aaa52cc00d1a49282e47088e511b61e2446e416f87f20034268816f0de21bf452c84af029e23b448788c3125210045c288910496011c582887d11061f9c3ca87a10e5210744f28ab9054e0d9c53780570e8e067c38781331416247a582c00d09a229640b786fd0de20fe44618b051252248c46c82a70daa17fc3048df5123d2c1647684af001a134452c816f0dfa1bc41fc890f08022e144488047118624a44918467083a2c143f14b859252248c461826108ee3214785891d123e1824573c5090e8e21f4567435f86be3eea3f7c6091f010fe6476800d09a205bc37886fd14b212bc692890f1186248c47f8929159208d45d28b05054e3f04561806300c2045c3c8887b1b121ff47248d37013d05be52c800d09a212bc645816f0af20fe447e88ed11fe26bc130915f0a96236448f817f10021fc448e884d18aa24821fcc8ed0af21a9422b86a7046630447578b85121e230c448892908020a9c62887e3144a26243fd8b470db62ae45378eef0926045c6528dc482df23b4645800d09a212bc0b783f922be3abc47e891f124623fc46c831d1002413448e87ef12410fe60b788ed001a134425783f9170a2e1c487891f11b210047d18c51123a1f8c2b98b4718aa143c49047ef8ae635521fcc8ed1916003425788fd135d05be476800d095e159c2a586a504c2331c24187ef15ce2f54373864309a20ca42a98d2f02de134c85f83f9040e30d43634bd5857e0af47974ae78ace18e45ea81931d2a03dc57349af91fe224444089af1e591fbe0068929121e23fc3f78890998f00342b386a508ae23b46458a59095e2e1454b892923ba33dc36b887d0fce314254bca97139e2a5c37490c51a39322e47684db001a13442578c8b0dca1ba40f482a1057e00d432189cd0c7e33d447e891f1246248447f850f0d1e1cfc3d389c1198e33b4448915f11b133d65c28b8719ea33de200890e99eb3144393891f1e0e2482645c929001a13446928b87170a2964257890f0802139427188c3054e08d462887e30fda2624582879b25123e3c4918133208a15e4448801306ce40c402b811b04fe39840c386c7123e199c8414c51883a106c023827923ae22425c3cb8508ae3ab44f24b05854e28944c486d51f1e17fc30481332106247a52cc00d121e003426888ed0dfe296467383b9052a322c15082b704ba134c06382e90426247c2d684011252248c3048b050db621f443d8747109a14244908a1512392c1620084d10dfe09742578d2518a2322446c89e5170e2c1448e4cf3a1861bfc6c94ceb852a3a3467386ff0d86178c6454ce3800a23c448987ef095e3a348914ce1850a3f2256ecadd1279337e47789fb11e12a865508fca85730aec15c803481cf039c0674cdd86060da2667c45108961132397c72f124933064288f46995b0bbc6564cbb8a9e45ec326444f88aa113c1978488980f03dc6034cad8b3615325e7c133179d0e9e31385d90d0a0e9c2d14a2da1860ad41724799808e119c092823716da28b43cc4c958abe4862649cb09121a43644d79206972f118c5cb4c819ea228347a94c7b803e013a63bc6d303aa1b5a635c573179931962ba8aa8972710145c94c57856e1b0a62ac5dd15a31b1429683b515a1312e32b82ce98830edc2164c2b983e10c2612c42d08620edc3234c239a36258a60bcc7b11dd300e25d85bd0d651eb61128221016a06a43d64c01956a18741e5854297ff008c0964bf98bba37b25fbce810e8908a642c8989027a)) (q (ReplayFast.packedGroup 6 0x862100c085040232ea0c4c5670a960624384418b8f4600342f4813300fe249c7f788c300fe02140c5879f0f42293c14288d30d6a0a9c8b4867e831708bc5378a268313062c0c4820f02611e8e3d185ff001a159c3528f0b04ba17a403f8085124e1c244f580851116136c0789267115212bc3f048d391a22c1c4bc48a98d661adc6818b0720d646c2445c0a510d312b417690f08fc3445421647a3801a159c2f48ad70a9917a623e885c8a0f11dc0338f548a07333c54943c592f20a148888b8885d300cc579427385d20b840748f7280ff00342628e8d1186248403f815b1245042602e8ac880ff1314042807f08de11f40848ec10a92376c2818e890a0e41ec0278f83003e31a2084c7bd098a0bcc88a80a3078a0bb425284db1c66247203fc7bd098a3a340ad8085085a38141799115014602946ed8109078a1e8c03f82730db231cc17684a509b64a8c43e88231c66455a139d0ed0b5e334c1539059155e0c0203fce05098a10b488a8ddb00fe02042f480a51d1a028c08483c50f46056c7de827315991e8e262842d222a028c0528e8d0bd204247028ddb0f7a475426d830305d6330434f8567002a026402a8ac88f2f12941768548878b0c4c52e83c48bd300342f4847d1f091dce130854a831f1ba454a818f24251bf63788ab719ce0adc1dc8cf28c9b42ec60f85f31f590fe60ed83f9217518de2b58bf28bdb0a9c7f945d18a6e08d41538fff0e460a14832813d201212cc454436385f20d8a1e1c24910650eee124902912f50d8e2e08968867f035c734424fa0ae3f72125c8ab1abe247210fc24b043e221a125c24f04962282184c6a51e0a1aa216ac4fb20e90b4645589211dba248a162c44d08a203d467d850507b6168a12bc46f061643c20edc6d90ae609b412b81db0bba43bc296830905da340212bc473064e113422880f51565076e36c88ed0db2076c0028cf704ae056c2b9826d1a12076c48f89210a1e2794491889111862764023824b083e0bcc299852d023616b45b68797138220bc2c8837505e20c5c5be425782b61b642b9826d1a12076c002891f1242143c0a785170fc61fb44f1879b12462244461890f13b2092c5b6811b0a5e16b452e90170b22067408881290ede02a41bc873883b70aec36c857302de09b40ad83350a9a30cc12b81da85771bc454b425799fe17741848afd0ba20eea0edc1db0c9a00c45eb41db9a3e095a0dac37b2171056e15d88ed036a076c37e815b04be0b54673415b95a206d42bc855f0aee056c16283c30a120b442058b0b03b61bf45c8833f104212bc69a8c86867f2b440da857702b6102c37e8b8504f238e2162c92b058a237216ac5ed0ce628e454182e885a306d42bc8c5703b7076c60881b505a2136c7a189cd057e18da0edc1b50aee076c2af8ad10af21bf416a42c5915e357c44a41db867e06d42bc8ad10d5e076c46288a105f20b120edcad1123a06d42bc82f915a21abc4558235027a0d8c537928a82b7493c0da85770abe15e456882bb11fa304447187990f461f84414815b080204f40ed918d118208f41b18a6e83b7056c20081b50aee493c15d857915a2076a0adc1b50abe493c15d88290aee1f8456887a311fa30442bc8773117a42f40ad47738f32238c1b18bdc82b70aec0da85790abe493c41490650aee1f843cc88fd0dfa32243b98243000e056c3bc924f057606d42bc879915a21e8c0928a851afe339a414c913080223c23f0c8d70802234a3d1c911080223ba3ccc8a9080222923b9c88b0802223a3a4cf9908a10f0e568891c85a32b4448e82d1067f06d42af891e85a31bf456881b50af2157c2bb82d118220b54357833f11420b1415d8b54867f0cfc28481b50af208d41688c110aee2b4435783c305761dcc94543c3854e26c492781b50af222a45ea84010576229219fc6fd15a206d42bc855f0aee0b4460882d507861e8c4e087250f3e2a1428488a1027a2ccc0928237067e056a1e1c6fd15a206d42bc855f0aee0b4460882d5036a15e445583638f462704392879f150a142409e8b33024a447c19fc33f14350b5646d88a3117623744738125046e04f41538a6f06c61e7c2d6879316b21b1a168c2bb11da06d42bb88d90dfa3eac25781b50aee497c2af857915a20b444568901118a24ac3f08237063a1fc43fa87f9157e28bc3c987d113821e9c0248e2d17fa3c64740873885a31bf47d584af036a15dc92f924f11fa15e435782f9221a1f8c3f487ed157a26d43cd82d116260b1445342d1836a0be4927855f0af21bf446388af1b022ff411a85ad10d20e4c69142bb8dfa295457f41db9222235c454888f0f3223aa0dac6fd036a3eaa0e8c031005e19420dac2d50bde1bf460f81d10cce06d437386a705a2076c0b78214836b0b542f78c1f02de2b4416a85d70bde20a40da8c1f0b5a1bf415d84af0d4a0f0c8a588fd123a1cfc4da8749217a337a3a4c7490e4e1cfc4da8457110238e417c88e916ee3f7a474c88508fe228a1e1c90d11d2229c48089030786241215dc2d50bde074437e8d410576076410a41b583a21bf435381b5191a0aee16886c2836b0b542f78c1f02de1bf435284770369074616a85ef183e05bc0e8421d8dce03dc37241d18dfa1a9c16a81d1182208744f091cf057618de01a85010c6e277a15dcaa5018e3ebc13182bb05c9278637e81d1043a) (q (ReplayFast.packedGroup 6 0x95a05dc091205a024405d85dd0baa16b408e89231fde07ca08ec11d08ae024405d872b0baa097463582179246243c48f88d911fe2ee449441f3924e247c46c88c3112223fc4bc81c310e104765a58e82817715cc6454091812204742ee85d50176254c49e88b71bf2238a05dc11d0bba024439585ad125202ec0f986d710fa1e8448f8d4b115507ce3958e831a4a11bc5b28529210102ee4f888ab0d6621c43d082371362247a048c5d1023a177439585e11d06177c2ea85ad054207cc5c280910c8e13444f890c30636359c17682eb00a224a405d821705be033c3508e5d08a23494493827b0b5617fc5c040bb87fa27c42d680bb0202402c0cb859d006a0f9426d91ff101721ac51289f2842f17842ef85d521860b946b382171db6075c5c1464781222e140f982a10ba2047439585e11d06177c2ee85d50a52430c2d689f113ca0c6c8ad80bb0202402c0cb859f006a0bc419889231a4a324c493919317010c6e4f289f1042e3b6c0eb8033005e16ac282806906ea450447e89231a4a324c4938c191702182448940918baa0a842e885e11d06177c082809104be430c16f8445042e075c34e827d0c8e3d8a048c5d104be3a0c0828b85002a07cc15085dd0e5617842ef85d5159a1344861809105be31e410b81d7201507ce73585d51d06047439580a90bba16b449389291156248c487891f11b2182415682af101612dc0f9873712da394c425831a83e707cc1458ea890170ab43598a89170221cc1f58e59108e37fc39b45d1823a24a42ee811d0b5a17543958b850ba247747ff880b1066366c46388a111c708dc7f948339246202c4bc8bd9050a21ac02a8c71144a136c36a89f5162d174649188e31ffe2ccc7ff8b59046a174430488af165220ca2e8cb59159617445944b599b3623045748aca91c72d641e088e325022bd430482a7117a228445d8ae91f9604f45448871067a30ea5accb5907830f044a94b5991c64a043048af5054e22f44508b5915d23f2c156813d046e2e0482e8a8910e2144472c87e70f421c4c210891b806e08ba471c93f123622e446888e311f612cc0be82a51e7e0a8c82e80430c1635f2599c91b1172234447d84b3109308d4424411d8bba1cac59985d50b5a2dec5c4811c982310044764b599182100445e411d93e2248c493891f1156230c4768b59046e0a145bc88490c1618345568043054a04744b749e593ca23b25eec8ed1122230c0238d74971f347c2264b898df241245b8904b1a392dee5c28b330e5617842ef85dd0baa16b45bd86f92092085c5c44b718df2412437286e90c7e2dc25c4c6f91d26331c86184031a152e162b88fea96f7248c4f888c3124e22ac5ac86b3049217fc43888490fe60a8476b817e96b3248c4558f3f11852cce7358e83166611bc5a5c30b16c92cce7418b33169611f4026801516b2026c34f908096b33a0c5a58b5588fa01348794b4b91fe236448f88ab05ce2242599ce8314262ccc5a586e70c7e166c19c8d448127013423e8092969b490c2208b1300ba22225a5c9cf0c7e1b941ed83df1a890246067912901212cf626f82a7117d2cce2378a490a522d92594d12311e12c5e3048d30960f04cc2aa4aff9b222154384472b8e562c1c006472b924a2c1c585808515fe136c74185ad0e562c5c6388928962f08ec05185ad165229b424e84af04ea2c5c2d581e910492ca613f85ad04fa065c2cf84ab104a12bc58b472b9d062bfc5858b07014616b4150872b04fe09f42cf84ab095e08ec58b819710492c5e4ab8b168e572c2c2d6872b0d692c1e74180a30bc22c1a585c5dd124d2c1e8538a6c95ff341c7414afd87fe116c5354af39b7a0892549ca9312992bb62ff8cc695a31e847e94ab38a1e213491b4aaf809a131c2184a93810a2452541c47d0d552956284823716951de609e87790f3e208443d81591dee426c6008786901320247c749e1847a2782513ca27052e268c6b14a278d92133c6584a1b88721b5a507c5592101273620289cc93c3049447349d7824a2d1c57649cd8a1625a60928b4c9223471c2a648eba3ae23a62ac8d208a0f11dc12f86ab203a28cc283833513ae47445c7913f02a62dec2fa48e783460a1465e48d7866a2ce2469c5651b3a2a4c3788d2e915315941978a930aa617fc668488b81ee48fa0c5c6d90315210e04289290d5632140028fa5085a12bc2b5807f1246247c493892117162ca23d1c36d0b05152e48f8dad125110ee0ba92528313318c0c48b3c86db05d4042807f0c41076621d8ce118e1062e2378a490d560974384418989b60c5c73341758ace00343d184790bd2004c0ba825d06da04cc64682c3029e01fc0428189031a046c098819b0316251c44f893512a6289c11c916f1f99062e03f9197124e11e446c8923124224743018fcd102626d45428a2513c621cc42186d51dfe46e435992511bc6073405c8714831300340ba807f191a07b4493808500fe465c20591bd1246248448e897124c105d600685e90f4611e4009856700fe02140c581890d4207640ba854b03b119fe4f585508a97004c0c3820f214e153c2a989eb05de377a0bac1750403326c098802320cd076600981d9030e046c098801f232e0214493854f0aa617fc175804f086a12bc3598871102e08044a38fcd126908068cb86b310e2205c565929b1f9a24720ecc20103b2) (ReplayFast.packedGroup 6 0x87e02c821f125112fe59e8af4843f1c244f889271a36349489084bf10f5020e041857106522ce2041c0590106085e2b8809118b901662b88929118226a402c821f1156248c19d821719d208cc45e82a70bda22a4478421f84c633a202cc9290ae200344d48dab1182284c89b821f1102243c45588ed112223fc4e18f81179612c425a887d00b21e545794a138ae226a419d89231156085c47649a9a1de1774407852d131f0bb42d44881921e23b444888ff1f0226a444048c1801a1bfc67382951d1a346c2f98a5d095e031c47e8d25088a097c3bdc9af11d90f1e3eb83c68e930c2c29646eb886210b40268981139111fe1798dce85b711bc3a48e6685a3098c7f1408385a2102c041847f243a24a449182d10816020c11f8ff105b6003422188c088ff003448c42db91924a6c16d88b088870a9c543927c85a30d1c47640839252248c490892709662e8c4358a251eb2020c491847f204648743754083925211fc2b88855203a408c04188a7078622fa10bc07f08861bfc1684083865e2d0c745808310a2085a168c14f00de24a411f890f11b2230c20081f704920b4448f82a70e461b54454813510fa220c69288ff0f2a1ca45648d89059a059c030898e8887053c03f890f11b210046c8836f85a2247a1a3ca13068e487438443479426213c384825d00220dba11fcd1311fe2bb43bd823f1a2636bc4918d03237a021452d88c324da243c20289211ab20d1c4388747226e142c221891c95db17fc57691bd198e230a576c8ab0ef6248c11f8d131b5e17fc8de83bb123a41f43dfc1490f4700cc017850116a51dee2ff8d031b5e344c4938d212379163e6fb87f1145e2d5a2c6cbf51116261a221c47921ed08fe68988ff0bfe340c6d78d13237a348449389231b5e2bb46818d271186248411f83478b6217fc6ac887110e61d1c3d087f3105e144c2c6858f164215343d18317088508fe49189210b6223646d78aed1a06344c461823f08ae497c35585e9046622ac6ac8d1d10e221cc628877b108e04cc5b1834717dd08fe57688c3237a344c2ff8d031b5e34844938d270bfe248c8de88d91ab221c43f98891047e017423084411db21efa693cd13237a021447f8405121d34865fa898701ee21442804ca191fe243c650889095db2bb48de4d1da37a23fc04287a4959b097c5664d139b5e340c684c5ff1905341e237918d066a2a024becc3512f9340e6d78d030bfe46f43788cb11a0646f42ff86f1043a2fd4280803307be471a3d2c90f115624843d2891c994310146504d039a062482640c4611901340e2ff8d03198e3792681cdaf0ab2159c4918927115624741dd88c29a0324f44a58601128933fe463928113c133ee1ed85aa99ef15642964cf38c4e1692670c6031f69337e1458e190441261622f8985162533764268b6a99b30aac447c7411df6393205fc0bf17450dbe188857108f20dcc1b783d3111d334e30784e31ad1334618e84611a2d333e197855b21212aae5558475065e375c2ad8067089a0f8c87548d78ab2235a660c335089932f62ab8afa99631b9437382bd1a3d2e2e09581868dd71bac94082a725362e2c91846eba3ee0c04565887d0b621e8446489370dd622c2522c2a7148a25e24fec1b104f9123e415848f13f932a67318cec994f183486e4ca184723f0a558ca85149e147c35982f31561324e46d88a31d3e22ea2e7c4b30b9d322e1938cdc98f3187c1544c098dee4ab452fc2d5181129562bc89dd14bd1de60928a550ef131ce3498dfb10b531a625c8ca698c747c416a82b894c7298c8184a8f88fa2a3a62bc2631a8130ee37b818f07aa2e92619c3df07b21292328c68319ae1942613c451089a019c6604bdd87620fda5ecc9eb0d0913a62748ff4958b1bec3178ac4975f03b40534ab58e6a28ec09385268c3b2ad430e8f1e96f715a400b4b599e8a03f25a6c55d002d29463498a511e112d2e11d8ef6966708ec1468ca114a52cbe1538bae8557139415586d696530a1479542b98572347c3744b17808e093a56ec3db1a4d258e239832f12c6004412e8f0a87af33a41eb825d00212a2623c8d3e94d3139c53447ef910226a43f748e382360d9a44fc5711551223e1d98aa88bdb18242f6424384862dda425c53b045d17b612485ec82ef047c0bb87c0878f100424a8493078e027c014837e8fcb3d0442d8a4f09763c6c3f248339de640343a148278556309a154c2a90da9173e51785cf1e511dde021822482ef1a340bb41458eee0512405cdb10a42047c389480988da3d823d1c5950c0e18144b7442185fe10823bfc0f521c9150622f85408c8f08d4404424384861dfa0e1c23f03851786367882686831b3c1a045df886e2d32294c15b1a2503be07880ee89a31e8c00b44538a1e2cba044c08912ad0cae31c85a2842f0cac23a8452839f13840318e42823b16b42ea85dd0e56024405d811d11da073c4f888fd0ae6249c35988710fce1e5410b8ff11186497c20d831b85e614cc08d9038842f23f489b81f3938610720e7c57304ba31ac4f886ab08ae073c4938923042e1acc700886b112a223c446889f144a1fba0e7cd2513e201bc0e7880b0d65073e0e789a915b904762ee8927012216b42ee872b017627c42b9826d0d6621c43f3811d04ba33a447689e51122243c0238f28823b27c47f78bdc817702442b980bb04da)))) (q (q (ReplayFast.packedGroup 6 0x40c434845705ba0b8413481e104762492134c0850e061a741b6826885bb115c11982dd03c2097423c86a320ce09a6848862083c3249c1c0887114ee1a5c4924187856a03cc052808f0952130c8058c5f0a5606ac2138085098a12b41768291095e03e451682df00aa08cc043886900d6115c23686a100261c141348731030e04cc0f0898b129d07861c088710f4208ba043c087010210ca047c427056a029407581e11bbe44541c18435085a0664861900b003e06ac027808f05bd078604284f5084e03ac26d82b5014a00bc0798031095e131485384c7098612740cd8291201606c40d58a2d05be08cc1a981e1029205c412e897f0e0a230467883f70d0a17fc1ab838110e221ac53b8a250d2e44921abc94f12a62f2434b4353895e109435082f10e0a0d742c0835706a60744342435d88ae08cc161848704b62a8c34b885b149e1e4c1c0894511aa24cc532928504cb16e43d641e181d60b7c119808501ea13d426d802f06ba12fc382826503c215843988433230e2a8c01f869710b6293c3c9838117d624ca132c2330aa6153c19482eb0bfe461c219804f04b62a8c34b885b1ad22a1413244bfa2b61c0c65d435d846600c404281d106ba1c0c310435d810a0b0c38280170ca61a141fb88c1020e0d748cc891912a224c449d87791169109e15a80a5071e377c84590a7032a402a1c0d1990d6509964a38935117229d44a940f381e61cac0eec997226a1f1a079c30b03ba03cc0528265033214aa132c3bf169a09920ccc02f214e06646ef84351d6a0e0c25f41dd814a00bc0ee90a70a56377c185843507060e3c012819901923ad20eec30b014a07741df857304cb05ec29a81bd13f907760428929014a0a8407b82b5185a12a41df84af098a15642b8856b0ae6361c437830107023f9443e886b10462c3c8b940f3814a03dc295830b077e005c07b80a50a56099418583bf169a10cc15a84a901e603a444081dd238210940ee848684cb029415a80f7095214ac213842b077e005c2ad8913169a005413288389227029425484c7009d23762df85bd0e69236e11d82371169228e42c8989048a08a47408ca50e89222602e88c311b20a9c640475788fa224202cc9291a4a0d0443e87a10fe623f455c80550e8e05fc49189290eae01644428509111106e66aa8573037122565768902912708d456881a2911334c447888c7133622ba442c92b118a17b4456468f99e624aa173ca7905ce22244498885063a142462342e780ba0b9c284868f17221e9c3f8822f19a204f445142e7915a0b9c46d44619762242a0f6c8dd1206244c44a805d08c22f2a0f2c1ed03c9020e26a84df0106245268bcf67123d344e43e8abf90461fcc66891651125116618e8459157d33fe46288ad078624ca679c8af19fe24f2500c12514011bb635386a908e6160a1b4c57b06d10b5637d82d50dd92ebe5d7845098b3316448346ed8dda00d2648c5570e912d7683386cd0422307a596c33502c1258e2b4832f08ea309a356c5670d5921562b2885512c52176298812b183d20660ca80a1070a00923dac701164516362bd8fb68a07003410f443d98be326c2d241938b5a0caa0c5cd1f220104260c98567021224a40428a5b0c7205ac48788c30a9a320c2c68035046a0c5c175832905de23fc49382bf065610141428c6d0b5a136c4bc8ea110e200fc3f9843f192210cc6a841098ace053c367810911fe33d464183350a0622442ff86270aa608e40c58133001a23b40b789e5138610f47468b2d118510f648788ed0802248c11c892713e23ca40918aa10fc61fb414685c7168e1e6c0d383668213042412e843c8213230c3da88c30212243c1538ac310fa1e843f98ab92476159c42e8457193e0c5c2a98133081d042600685e9021222423dac4370d9e136c692800d0bd2374c44887b51032249a21ec567086e1b3c21e84db1a4a003442b8dd3173e08340dd818d0bd2004a21ec2c319e6344c43e87f30f42159c21b82c304ba3d346798f0b08ae34742f488911a2e2d7418b8553026608e421e4d1d924e21ec527800d11da27c447e86b315b2170448e4c9188ae159c2a6854f062e04cc6fb8c9111d9344e12e8567179a24a478584571e9a249c36986d718ee17fc30782af12da15342a78317026632444768d13001a23fc681890e9a27159c6414d03993e1fc45178a4f1e563f2c19b8ecf210d324622b85e908de224464888fe99e7230c6468922897712ec6964b95852a2e52674c6011441314660f86ca96c7084c12d904095d71bc45134467808e119c5754b53860610b25a1c5d519e51dfe0998e50869b0cd42aa844d0efe11420fcce2f03f107be32d834d03dd2cf6853868a85130a2425c84b70e790a2635b86b30512172c39e4b3981761d22100c25d0e06084c2bc820103192bd61858cf70a6616b408d83c495e70bcc2174aed8a1224024d4c56f1f6d069e0d390e11351222e428888a950f09746424a79846e08e44424a138ac63eda4d4c51b1c81246653c86b286bf003c4d6803306bd2306181804f0865220619a8a428f5f102c00647318ac6005a345cddf0a021292102c52d077e17ea03cc0790d8902c639e87390f5e1cc4102828e80f702c405a807a897f0324012421f8da612fc36a408389aa1a2c69884df0f12246202cc08300b215c4131800d043e317408e87091fc5) (q (ReplayFast.packedGroup 6 0x1b5415085a52016361c053401796020a540cc84ed2192450c6ea85ad121e005c4914199898a453c4184017960234f41af832d21921a4c42d87930afe005c009889104a60dac14d8199015201144c08831183e08340ca8be9037d0a6e14d82d905ae3ff20ccc69310b62a14430884704a6334c48f860903322cc432c84e5123a23641f58741231e1cd21b5c69310b62a1448f891d16ee22aa1afc4ed1251005e2768b01124624a458080b1065a0d7c48f88d906d64324598890912622ee40258017122d0dae27690c91a4a247400b804a86bf247c46c86090a2e432416988ff124a270443084f2865b4324580846b0162461a145c313197102c669e84ed08e2109c0588c1f098a1b040ca8cc905de0e2c294844c816334f421384ed2192450a04bc3311885012e2ee87488017115c348895912ae33c404b825100162474188804b08661a5442d8793007e013452e83111375012e348895712b2002c48e809704a2115c4938311086600fc34a885b0f26089408d8dbf095e325c48c400b8016248c04b869104a2255c22b812515c6012c49385c1171a083c29384af007e2bca025c8ff0d22025c12885170d2a216c4ab8457041e00fc702890f1bf6142448f81250f26088405a8859144a218439286af0016248c0a78cf115c606cc03789590676012c276863911862e645fe8c1f016210bc2e187d4809723fc348895708ae381448789291f0217fc5cc8c2a80172564348809708ae255c0058bbd123a0c0c219803f041d002e348895712b20c0c22b8b650ca6025c34888ff19e201bc4ac833b12aa17dc65a8aa5123a2484493850b14ea204c40e8b470f36101c0928251044a088405a828b050a012c3a687511d661e2c399871d0016172c7148a990a41083e12887ea812f22ac22b89590d22255c5a988ff0d22255c678809704b6083c19684c5121e10144ac852b123a230c22b835f168e21644ae435f803e008c00785090a16247c490856913020d7c7328df286bf15a43138d1105da0bbc1b5432d91fe230c2578927097e0214587892910d60a9c5f28a251435083e3488cf1012e096c461823312fd025e257869119e2256400788ff12ae115c1b88097214e307c012890f124e0c341d8840506e615d42bd8569123a248c48f81ad8a12170482e40978d76115c4ac869112ae33c447f820d012e06b41af857516f624744878405123e142411d8ee2835b008c0078569060637ca04bc6bb0d2233c44ac800f08ae15ec04b832d0129025e35d89590d2233c42bd91ab123a003c10781bb035a046c5b1813308ae255c48f85091602249c25f898b05e610ac2918097102608ec02a8ee49317247c48e836b062e2a6c4108a8513f6265c8cc46bb8d2233c44ac800f08ae255c1b88e9b0856262c011803f11fe230c12686bb041e37cc2ba856916f61a5448e891f121e216c4cdc5091bf5083e2bd820f03191aee12686ba93171a44461824d12ff12bc4ab8c1f1742249a1b8c04d018e330a196c32d07e60dc23f5c1250fd503b607280ed013125f6744850092a325f4363493b8c1e25b2495c3ab0b45245684686d4922731fc38a483985de20e245cc149178922062b98109167121be78a86470daa04cc2ff907e90d31b94374863f057e0d7242ec6e715ba168a41cc33124d506c6019802f0a0103be0d88085201603bc05347e194621f82412c26f1f2a42fa225cdb317b6281c2b0863108951f862f387011c9e155c51c8b5c8fb7097463544a789b6129c6924779803a1f121eac6f713be2b841ea90e28e6304f44d88a6f054232ac49445b9832a307a294ceb50a09087629486f102b60d74823821c81b7036c24a452b8aea133c52e885c898713ec66544bf80462c9224ec63b0b55109e35e924b130106fe36581bf183d0fde019814922f50e5644888ff00ba2ae21aec501072a00d21abc3351a890d4e185843282f30c441dc83b102f214c215ac1b7171509a61888d66848f1d0471a41e1809a033a0d5c30d1c190666304886110b2211c5128e2f0cb503ce090828b1841023e0f080a5011e131403f8ddf095244541c187db033242fc2f786ca811f078404780f3014a00bc0d5826909b6091c15a887b149e1f8416ec4af0702249a15ac08512524ae476491210da610ec16e424783c202940178269010a06ac12384db1252023c079803108f211f449382b51bbe12bc212838105e221ac19c8a2502ea448436982dd8292157c52042b583c21274176843518f60662134c02f014a07840d58247010a24a404780f3095212b492484af098e0bb4134892723320e0443582b508fa043407c82a115963f942ff823f0abe153215ad199086600fc758426980d611f40438b610d521c2470e8d16848f20949248e668357078404780f3014a00bc0d5882509524924257802f104a0214521844d00aa019c22b8269048e216c42c8a4f13120e041e087dc84d3253c466896b17bd07867e7838f1bbe429c0ca8cc9037a3ad20d5c08501e6023c49291c3014a06ac26d8927118612a425684af05da0e044388a770d2e115c4948433054e00fc4e541ab924e466449291c3035624a48e186d31d9244842ff81e1230e21b414288c283c30ca468741ab90fa21ec53b8a4f0d2e0e0422b9187030f12bc5a9408f81e6029404282b5084e023c254852b249212bc26284c30522402c0d881ab030e) (ReplayFast.packedGroup 6 0x23640f98621123a0eec5f688ab08ae1ab20f9c6af0d9e194c38488c323ae0f0c45540db8d9e12cc200865311b2102c35781f301b6188448e8bed06c6497c67a88aa81b707cc36784010916194c20580db0ae6156448f837108ee0dbc08e88390589036e259840111b2102c566925f11fe02441b88bb7123e2b647c08f5118ee17fc6a38317161a340c3f8896d0ffa036a0f9c4b308022364205889103e627944e18bed083a2a8448e87ed0b5a15643cd88e30a5d0dc646c925f177223fa055d21d11b2097c20580850df2397c5e6890f20ae3f8c92f88fd11fe02442b5891f16260c7422c89230fe21fd42c787fd13820bd424a8ced165600e405587190e2e1d841e3436b8816001448784b308020dac494833f06cb1be468d836486d7224448f840b000a243c25981f3050e1fbc57b41f391b2102c002890f13ca07ca19fc085121e100420589e520ae0cfc1b2c0910ef50cfe4488085121e1004205905713862c5c20e88c30fce2e244388ba883e71004259833f0fce07ca19fc8910ca635e43678401096621c443e8fcb1e560cdc4f986d50b92011c20e87e30fd21fb44ff87250f360d9c146833f034e2d1a19fc91f1122001c11b9097067e150a086c0c302190d7e7c582c6868f1f8c3c88d5a85af278c5a3849119c10b4e42a87091b3904e630881390e450b2e7598522850f2a1c5c242558c7231ba0e5c62f1eda06c41ea41c38dee295a0ceca4b149209742c1413b8666440a048c09114b2023426d8e928123023426d80911d263492048c08d0122097405f8c8d06da15cc427902d002604bc85384db0752217a048c085125202fc490808d09b622ac09d8a0f123a02443818d3914ea26d44398381095e1e5a09dc8ab010a023405f89291242136c48f8613027a04ec48e830b1ace067412f86a321e10676042892909b602fc49088ab123e184c09e813b123a0c2c6b3856b1246143c421847d0a7e20845278c490a9104ee28789a11cdd02fe04684db16e2349449480bf0e562e7a05fc91d0d9e349426d800d1ba6065409d891f0f1202fc491413b871e12744d583648123248c3c4891f0b821b3c69284db124205d44558bbb102626d44f1887319c2467c359408d8386243c04888ff09ba138425c84b7011a21c43dd88c3033a22ac05d8d250dee248c0fb82850492386c163873505461d02048c08d10e22c3c461408d8176070c69286f71246067445588c309b602442ff86ef054221240e18d2503960b4c0ce84db011a02442ff86ef0542243c47f84dd09c202ec37b8923123e18343a08763194e230c45581f7096e12e439b828702761ee45278e1a82770b1c165825501f5024647f84db038634940ce81cb05a6023448f8091121e13742708823118622ac05d86f7124607dc16b9057096e12e444f88d9063a150c09d87410e6a0a1c2e48c3c811b156431c808d11710b5e0e1890f11fe137427081cb10461e84461819d115602ec69286f71246136c1248849054231b448f8a7f05462fda169c1c31a4a230c0ce88ab01761bdc169892284131e0c4b641cb8176070c69286f71246248405d81c31a4a1bdc11f819d1156230c2d88f3e833b02ec0e18d250dee243c49181cb123a230c0ce88711ab22ca444088ec833b230c142819d123e23fc0e1890f080a072c48e85730f2a40dc3a3811b0a1e248408e852e8397067448f81c3121e02ec69286f711861424491897b10e239cc47f419d8176070c692810912421bdc11f85670a6e053c46189230b620a146ac887110e61e543d0882f046a40e47fb82091f6a16442ca81cb0a2606741178129006e1c443b642098236248405d81c31a4a1bdc11f890f11861abc1bd848d0d72142c289891d0a6614bc84f83b7004a066c094876d0e2200dc5ba4203808626520e1c8c301761abc0428709001a070c101891f0abe08248128af502e9082605d86af0e12157c49488c31156420415389e11239080e042892911860a9c05d86af0e1200340e1892109b6184c81f887b134224742b588c3065a3c5454182611155070e26d80be8177136c0e180bb12422b1c69280bf001902ee0e184db0406230c0428929054e082445581c301763c54006903f123e1a9c547826284130b5c04289290386162c05d88c3001a023c56f8361054e0824019832d0daa40fc21d891f061619f2104c8c3054e00d410492150bfe1b54196c34710f90b5e0e184db04070cb469241458e3605120e1c2d70176230c26d81c3010a003449486a508fa080c4908fd7095e1acc1aec871068f1e841ca42038386021449489230c06110a0e1c4db1a4a243c0c786e90dca0afc1ae863f124223fc491891f080a0d1c352847908fa23644488203038612344388ba2868f143c82b905c85af136c2d689230b6224845cf88691a4902ee46184db0176157c2bc856b05ae0cb637486e5057e18d41ae42d7923e136c692800d1ece02fe6e985db173d02ee47f86af09b6248c16b891f017e3494310800d068e15cc46c88ab1952248405d8b9e817f23fc49182d7123e136c042890f0dd21b9415f85ff06ba18fc49085b105b215f446c831d0406123405f42d9924622ac40f91e085af159c2ac88ab05a70eec48e429b831e34920dfc2290d31066646c82d3123d005e8648925052a06641af832d1a7a13b4580869310b2289400b84cf183e133435e81951af2))) (q (ReplayFast.packedGroup 6 0x15d40b14595856e2d245d345918642150a077cb01052a13b437a82b7156e1b1c60f84cd099e03ba2c7c6f50573412c82482b88aff1bd450c457d861626ea2bbc2ad1fc1159682d876c85ab1bec16a89b71a3d0b5637d8fa105a914c68c5827c8a370f8c6c3850488871bcc52b41678886059a279c45b1daa3d5c20f83a11b121cd2162c5750589124614291eb0c8d12361f181e9170d101e2038b90890700841898fd488e7065c0ca8819210a00d222ccfdb09d5110e38e87688877016c3a0442f854a25b21ebc5110e2d0f4628e8b46879f216455e8861108e0f3c7ed8c1d14410ece031822d01c625d2134c69710b229ac3f28742840f001449341658ab60c4413483b30a660ca4103816517a10ece19482690ab60c442998aa902c22f443328cc483c7136c69290a703c5081e188855b1552081c2c083d1076509a62ad826887ab189c34243c7879e181c4b643c38de606d21ddc6f50c990ede2b7830b1bdd0ec64bc85ad061626f21d4c30b142d0dc62ff8b99183e1baa1b5c57920490d962ab888a859f06d42eb862910ba1b92069c8650e5221644c482a501a60b2206ac657194e0b1c06a82ce821f3f9c29f8739021e3c821b1c69510b61e4c75143478c82347a19fc0eb1d0e2d54085431b805a1e3217fc25b19b50bd6517868d22fa106c20e82f50406144c288893685c70b7c33b82e285a71abc0028b61046623b416984db01222b5c22642d3800a230c14288ed05a621f443d8795149e2c3c2578c7d08610b4e4618ac312510b1609585308313208443d8188850f08cc11b8c85114109565068c9e849f39d45d8424b854e191a01bc037045909262d2906f0d0d085e0928366840310f42d18bf1031907ce48088a7077622fa0e5c37f01b907264b680651cad06d660a8a5e835b1de417f417d8df22a5a09bc0391759048611f8b7f0701036e03580f881573a3c79540058816036c09b8923000a15c40558929170a3fc444889c304722ec4461828706d60f5c22b8af701222c741a38abd1f7102ae00280db0816021482b80ab0fb63fc446189c302f902ae042890f0802036c00281370156085c1b740ab81b600142b88255124204dc49185b1000a22ac042890f0802102c82b80db046e06b405588c311a62de414288490122012455682a3054a306409081b4835b021448784010816415c00280db13860d94758417f9246248411f85b105b1001620580db02fe1594002890f0802247448f8509026e15f445589230b8225a20bfc91d081605fc002891f121e415c2008137035a248a0bfc7af121e10042059057026e247406d86af02fe02440e48aff135d072648e840b0f5e415c4878401026e248c2e080db04aa2484285905c82ff04dc49185c101b61abc6ce82d30df2441c5b786b3118608fc1198873108e2d6c4558963138635d209bc0db0aee04dc2398bf31252433446182a716de08cc5d88647138649b44549176826f04dc494840b02fe001482b809101b6473c2058b1d135d05fe20587af20ae2c7404880db026e24a437b8d910ef504de1b1840b0f5e415c58e809101b63c043bd40db8816003409b80db0e06102c0bf90571912036c20581c904f224740e588d924be23fc04882490abe3efc2c740db839604dc49187af121e036c49486f920922dc40e4891d11b205fc12f8e5f179a09242b3863921a2391a0e4c13702fe097c20580ab125208040e441cb826e05fc12f81cb03e608063818d8e83e705fc09b81cb015608020e5c1cb012223fc205925f12422364357891d04f209240f989231c7e204c40d8a250e4e2d5c4f8808516a224a2124c40b000a247c82b82c483e704dc3818c9502fd072e0bf813703961c0c64441cb82fe11dc09b825f03962f9c49441cb881607260e5892282ff102c0f98249125204dc0e487031122011c20589e508023ca40bf87e30fda15ac65f89ff0f360d9c08d8d050a662be46434249826e0724381840b010a243c200817f0c6e318c24141c99122011c20589e5026e072410080850df2243c82b8f290fc61fb43fd879b198e0adc5d384db206226bc24a827f1a3e027474b42019246102c49481cb81b607ca0e4c40b080207ca0bfc01311222364100824a826f102c461813713ca270c006840b049e243a09bc1371246230c46c840b0392021437b890f0802302447f81cb0636475c11a891f02fe22ac18e87f915661e9c39889208397102c09b89230392302404290570dee230c14288d9123a0b1448f8773123a230c455824911b236e448f855f03950726494836308ee230c1538235215a191c4738a450392146c48f891d063704dc49188c306360cfc494836319ea22ac153886e86c7230c20588ff001a243c1538dc6867f1bdc475431b8816279444888c30816003458b890e858b23fc0488800826f230c09b891d12f621c440b82c4826f102c09b831b03e70034487413791860a14329840b000a243c20080db03e62ca449488710f2a1fcc0bf8477026e0dbc11a85d1067d05fe048817e867f11dc4de82ed05d6382c5c7431b91862ca44388817058a1e543f381f30966122c18d88d70ab2102c92f928f22190c6e2ac813704da115c18d910c858b194c46c840b123a38fc1dd8bd31156042448f41f381b60cfc49440db8916102c06d88c303e622444f28b1683e71abc367865301b61c2446184b30802) (q (ReplayFast.packedGroup 6 0x12bc60f8317064e0cd401a806713ea136c1a380eb1252146c36989dd10fa0054411809904be33fc54e868e81ff0e1494a408780fa11bc0438e650859021e135846f00fa020414b81950046265c26b4081832a09f4664899705de2eba03ec46f004209ac06d859d1cf209f40498025130232d40db892700fa12bc0408433007e376c25f849f13ea414c0439152810311bc175844d093e12fa03ec46f085a30341758ddb08a21134040807d068e33bc3544093803e3e1c612402184d60adc0ca8197057e09bc010846f012616b406d802516ca0c2c1758451089a2e3c16d80f512520134704849d095e307c179892710f227748978e470d1e21c467f85092369036e1dc8c408127168c4b2838516ca0092010c2b704f609bc13582bf032e065412180210b4625944d3838505de0e2c21e8025006a2d9423c847d00d616e449380bf012613fc07c80c7018610d2049c90f124e004c37386f70d421a7410c8923031a1534041c1f3080a0b9c48f4021856e09ec13582bf032e020c01a809305d600844c382cf130213fc21a811d0186036a010c09305d60adc0cb8083006a090c13d826b057e06540c18435085a11e423e833900d6013c08680f9004213fc0e186e7021203fc2fe418381260bac15b8197010600d413d826b057e06541dc85a7004a11e423e80c7067201ac07c84ff03861b9c0848d8501ff1a748b84093856e065c04180350b3e16b4121827b04de09ac15f819505e20c0c183802503b2249c43c80ff095e109406380bf012601ac18480f90dee13fa049c36b002a024c07a86ef030624a207fc20101fe0782100c06b04020c2421886f701860b8627f80f8840310a4067833f0dde24a41ae912e83b30adc2cf8d45032a0bc4183802506060bcc0cb8083006a16b4121827b04d60afc0ad8987144e0b3c253892909fe0474035801301f2030c21884570d421a741009091124622141a0887d102e1fcc28f90590d1a490a08ec47d0dd5020e04185ad04860adc0ca826b023a0bac1ef84350dde12bc60f8929124e02fc0c1d0711185047615b859f048609ac15f82f106060c1c08e86af10f2060c37b86e6830724a42d684ff07ca44bc33a867110e21a943d0847d07290476493815b130e13fc8f14083856e167c121827b04d60afc4878197032a00fc041815b130e289c16785dd1302178c10c84a709fe24a421e804d023a0bc41f2830307f9047618b832505d60ccc009842d1d720d0422b86a110fa060c3f98c9f05c1020e15b859f0b5a090c13582bf124e118443c8d0d05e21bbc1998929023a020c0ec4461924e00fc2d6890f1a22032c026867307be18ac377890d08c222fa339c2f108520c2437b867509fe0f92315c31705d60f7c21686ef08ae24a464f8c8f225d090e15b827b04de09ac15f890f032e06548648cc7124e02fc27f849d08ae11f40358243007e10a40278021018603e401a838b0b460bc418b8333023a219c64682e1080a2474775891e85c3240c48088a7112a2802121c26b056e065415f826f093a11f40358cc709fe09ec0cb82e1086a090c2d18385071600947fd8034848709ac1708435095e0adc0ca82bf04de127423e806b08f2115c66384ff2192249c05f827b121e065c2d6859f07720bc401280c701f200d4199811d1b0a3234315890312022234453813d024a090a315c4050e42177a170c26b056e065415f826f093a11f423c8457198e13fc8648927017e09ec4878197060e109443c82ed05d625940128c8d0e06033c0a481010aaa00d41f2867905c208cc47f84050bbe12343fc87a722ee08ba24ed0c90b4e0c1c43c8965093a00943818431018e1a94339915a8b4f10b467283b912551276864830710f2259401287031eea19cc352448d80ba1d5a1f8c40519aa110215fc197032a023c853803504f63a2215bd265057e0adc13585ab05da10b423e8814857f09ac7c383f10b4a260426b42b7857e0adc1f8c3b90756169a15bc26b057e3e1c15b42bf970610d215bc025212a367c43c84d7086909ae13b83f1056e09d41358c2d091a16ac177838b1cce273c282426b84ea09ac15b83f1121e0a8415f8a2715d6349449486d710f61ff424e862b095e1af42d4837509261bee20288fe8c572bac49486d710fa1e8441881e107291276074911908fa042a15fc275056e0fc4493849d0b5616a42ff848d0b5a0afc494821f226221ea24ec2b707e20a841c282ed0716273c6728929124e11f405f832d0dad0ade15b90c923160e2c13a85ab0b521274315811d0c411bce2378b5e891b267c78b43f18de6462c1f8838d214e12b424688108de7023c0428f1714da46a485344d18ae615e42b384d08d7f248448f88ff0a1e491214fccaf053e09f20c4cab103111aee7188a7484ab09547a846b9a17e268c4ea85a28d5b248c461891d124243d445541f580fe243c20281f48d4710b4813843486f30de44c94691983e2d4a343c11b1b9d09361268bfa8ccb0a0c111465784422d1420d428b8d9609fc14590be8c8f3e3c0998f70880f101c73f463588da372228ec68d0a3a2b4a306cb990b4a09bc62844438d7e1b2a1b2ca3d06ca110a304c6f3216d0b3e51386bd059d16e636582cf8b72169205bc0b7140905c637982ce82db0cd42aa8c8302e205b2303cf9f1a3d176e37a8f9f152a308a2e8c2a12316303c099898c8b93) (ReplayFast.packedGroup 6 0x13e0418021005e339c027816f00f21bc44948051801a23f4487803d1185013e0178021001a013c02886f1123e0cac4ea8d2280a3020c010800d11fa243c494803d005e339c461403d846a2b0c5648bd5138e21f443d81170f2a1ff424a803d01b21c5c3af81370cca027a027c021001a00bc673815b009e1bc4363827f00a1020e010800d09b63494036cbf50de23694374405182b6013c3788050809f14dc027405191fa06e448e88c3115614244eb402f930200bc03c80c10bba268c0ad80510b3a09f40f48da500da020c01883e307c2274a041c59d0b360084006864f0a520282036c021001a243c0288981005e01e406089a30b3a09f46d2892903d20a842cd80c702de12bc2f185e50bba23f4692806d01121dec04e88ff062e0952036c00d1a4a23f449485ff02b6013c327844504be0ef483686db0466225443e90cf19c501460178079004205bc0ad800d00a201b4041804f0dce2fd413a8cfb139d020e361827523160e2c2d5406d80a2268c010802f00f205bc4c080c10106056c006855505de16ac0cb8275206a261c036405193460084017807902de260406080831962326402840839d4e43ec13e4051804200bc03c816f0bba056c3768051064e0bbc2c185ab0d4a09d423b8ceb04c501462ee815b004200340418093180e0142049c50513a5020e0ad80210bba00341c585ab04ea01466758082805f17740108051005e00cc04940518042003437886ff0bba268c0ad859b0b3a026429480510106028619a897706960bc2028c021001a056c37886ff013216742cd85ff121e24a435e89a31302178c2ee804f0a0618f443e80350fe6028413e80e9019e014404e83170652497c056409d85e20d2c5e3926d2121026601883e307c218ec4e9804e805f1774010802f032e024e37f86f102b600340368083066a2442041c90f125235e4476891d1186247c2008ae680fb247c284891c80db24a4487804f12220c5c194925f11fe477412a404f9a4a23f44948059068244dc7f7887d0f421fcc48f88ff01d6110456089c4805f0084006890f0de224a435e86ff1302268c0ad85290b560dd4177802f04fa02748f288fd1a4a126c3fe887b215500be0068277009e00bc0748c07019e01444888058809f2a442aa89d300b2042c703402180da09ac13d804f0b520bb40108f871bb10086036827b009e16a4176838506ea077404e86a3121e01f401085ff095e135c57589291a4a125c3fb86d2809f09ac036827b009e3e1c4c083b90b5a01f401085ff124e12bc05f84d717021ef2027c06d009e10d421680bd204d013e2d6806d04e201f4010826b060e0c0c18582eb1936020c4c08cb5004a06dc0498431009e03fc04c8b0522b6039408080a6813301f401089270bfe1c2431c8099225d03fe027892700fa00842ff826b0d4a34e475685830c7618f401a808f017e03fa049c92700da09c403e80210bfe09ac23e80bf189a024c17280ff011e04066858fd681ff249c05380f1225e1ba493340938026115c49386a10d3a0b7c0c690911e06230c0f98f3f225e324c4578abf10e1020e010859b00da09ec03e85ff04d6007c73b8093014211f44cf910f125234942fe90c9021101b6010826b00da16742cd827d037a3ebc4d18083060e0c2c012900b0bfa04c406489e90c5a198c33386610862053435383591825020e21a842d0192409a036c26b00da020c0808433086a03fc043c087144d04061838e65004903fe23c845703ba243c493807d017e00842ff842509ae0e14178831707c20ce431c89290da621f43f980ad993e23fa041c26b00420774487806d00fa00fc027847d01fe249c05f8083020206540cb85a1004a0e4c18382f1085a269c25780ad2036414a056c3e1062e17fc0568b051a7219a42a3864e815b24a420289270da621f443d8b81147e1fcc3a387fd035246c422384950a1a01840568992820309f42d489f905da10b207fca270dd6021e3608c61183d020e03e88fe80db09ac010807d00da0324065804d018609f43e386cb00d6065c2d0808305e60c0c185808681d729bc1178c0b117d021e49385ff010e0cac314891d11fe236448f89230b82417a043c927017e17fc49484ff01f2443c01a863b0da607b426a8d131415020e135802100fa0bc45b283e108f20ce401a863905c101b6135802100da0bb42d08f87086901b600f826b004201f42d48e0b057e09bc487806d08f211f4009808715d60cac4cf86290c7e249c19c80bf1a8a0bc462f8425019e03ac08086e912460864350869d031a020a043c07d04d60084036847d00d616a415f890f04de382c2ff892909fe349404386cb019e10d418580ff0202042619686d281ff24a422b85ff221e00d431d84d501eb12345e54087884a031c17880f913dd01b613580210b520afc705801f00fa2d942188353060612bc60f80c700da021c27f80f9221e00d431d8620810f249c2ff832b133e18a436f86a90d4a160c12e80fe80db249c03e80210bfe0154036806b006203d40438b71065618a407fc92324e2026643888230331021e49380bf0bfe021c35486ab013619a400a856724d5021e494825f15761b4a03ec02100fa021c2378b6505da0bac16d8e0b08a211345578b8f00ce0f8c282408780fa021c01286f301fe11bc01085ff060e0e147d882f1012e269c705908b009e))))) (q (q (q (ReplayFast.packedGroup 6 0x14493816f1d1a0084006890f080200bc8a58929172221ec58d88c2802b020c00a80230113056c0364023801a243c01780210045020e00a81db00d9008e608836e802b0084237830b14562d94219803f04ae40b46b385710ad60054011808300fe193452e8ce70de21a7c29a8929011203b4616817a811300bc01080a71bfa05ec02a82a1060221f43d0822d25120a1a011c02301b6269a041c4af005e008449384d71086097c8294051925211bc52288c2805f00bc2d6808300a20c2c67b4083805e16b4041802123320224493408d847e1ab2044c15b047e339c35640798b5e22c2017c08300a2283c028802f00f20224487808f0106157c04683f701262934280815b124e2a0c4f58af90a9e152409984af015a1aca049c051010600bc046809300f224a40ad89270abe00843508afb15f2024421684af05ba33fc83888711142232440b8a7481272a3c62b408d80a2023c4f5855f01062844381808d0d1248541e982e8811b0144047855f0106082c1088149006a429c619867e80f32b1403c4089805e056c493855f0106014448e88ab024a08dc044847d160a2fcc4618929054e239a044c48b005e056c493891d010622ac09280211242142c2af8051078a230c3818be31492024c22b88ff091a0fc2017c021011a01fc0178083011102f600f88c0811b00bc0108083011a0214044408d810600bc4938091004217d411f8929024212bc356808d01130224487408d81060144047808d017a10d42a480bf9bb625f205ec2ed02a60fdc345408d88fa389c582402f804208fc041802f121e1ab4028808f08de141c0348a8a805f008411f8083005e05f4356402f8042020c494808d124e248449188ab123a00bc0d9408d804208fc04186ad1a0e0142044c0891282241c49789cd1165020e2b380510bd200840418ef104ba323452d8a4d10ae3c2c4948013011a44ac097809d07522cf204ec021047e243c47f845701e9023602880830ace09745268a5b12520084646823f1e16115c0ba890f01ea23fa041c083011a0274028856714922954384409d80a2023404189270bd23fbc0108079013a466489788710f2a028401f8ff7118502862378a6108650236010808d02ea02f2046c0510bd2020c493856701421a9404684571fde02fc03c8929018201e4494808d00a217a4067887d2155033e3d087f301d604cc87e8bd113d60c5c0478c9f121d030645f902b111902fe041892700a2159c05086a5011a115c54485e9004244ac0608929224202fc43d8905117e241c527927c8183014401087a3031e0c2c44588510a0233dc078829e817f004c7f786cf224221f43d087f301d604cc87e8bd119762e7418b81b1056a327c22491d9121d0286041805100420284042808f02ea1c241858fa70cf9028605080bd80a217a404189270042243c8cc912f017e04cc43887f3011a159c47f84050aa60c5c05e8446817f00844939199225e21c47f787a1045e02f691d88fe815b21c43d08fef01d624a2050c90f00a217a40b2809d0dee24a447f888911210276041856700a217a4010830b19ee08141dc8482810701442f486d90106026637889290042056c11f807f065a087a041c02100fe014436c85e90ace193435284570105024e26d829a8107243c0108921123a23fc448850b00ba32841f882a109b61ba4692405191da0014493805105761bc40c784db010605bc3b986c904fe21dc47f408380a223b400289270de20aec37e802102b60034041892301131e9447f405191da0014493815b001a00840288089206a1bfc14a918b12a215641fb4089918623b4002892702b624a4010823f054e1b5443e88ed000a249c0ad8923102e014401088e903650146494802111da0014493815b047e003448784011de2024c0ed85031a4a21f443d80510f42230c04484b1096a23fc4908ab900c227441408992812723b400289271de2230c4768005124e3bc4010815b047e0a9c36a887d102e1e8471f840f24da04cc5018394810723ac16840798abe18bc7b686f7255a2e9461d90e304361a241ef81690aa100be35d850b05ae204a010c021005e01b6493800511d9013e0cb8f5f195a26aa017c021009e024c4948083005e339c0ad806d00f20284365816f013a21f404c800d0f4224a4461890f007a40842009065105102860178824813b0d043698f5f0bfe052464c407980da0084006804f012624a4041802f19ce056c0dc80790d8e05bc13f809d0da617fc35c409d801a21f444187950e52248c04e88a1118a08dc429409d921e0a9c11a82c703ee1e6401e40938de232c46d283470dd101b626d809300da24a2049c04f005e339c0ad80211246230c04986cb0d8e05bc45585ed123e02667af8149066a0d3434e9090812700bc6738021001a243c46182a7046a1394271815b124623b413f90bf0726024c36a887d11061e543948d8906bd024e14c8092810700bc6738021001a243c25788c30d9601e413f8299217e1bc41c98929054e020c36a80938bfe09bc84a408391860a9c43e88830f2a1e8439488ed157240c425a8235033e059c164404f805e339c0ad8021001a020c02784af0d9601e413f86f11252230c1538ac31246220c3948089046a0b1c0fb88aa811324a44618ac311061ca443e87a10f2a0a9c1ca840f206e08d402c82610266046c163856720a9) (ReplayFast.packedGroup 6 0x1b3c2c582850d6e12e425b891d0b9a3e4c1448739107a1a5442c898910c227045c884851ae205046338c1b079a188a027c04f0c523d7c195877d05de158c0a48f70809f16b4047862900fe02444dc81b50cde19dc33a8099009e0274050845709f60cc422640a188ae18a44dc8171010a273c01a819703d616ac0a582ef05da0da42d38b3a813305c4493409180fe002c2d68171011e01c4042890f01320274499890b127a1014048409d85861a4c898885a813301fc0478629010a243c3d180990a9a0c5c04e89cf0dde136c16180a0815b327447f40a1800a002c47f8405087e1dac8e18f88813b1e8c0b580998c52158c33786e50dce03dc723404f809e2b6c01a409385f22efa048c5091ef9023e80a88c2811b002c63988be811314340e0407180e209d403886290baa168c23980891bde14d42b7817a811317548cd40839372065c1c5803480ff001449240718baa488a036c30305e101668cc912e80a3169423985a2807b0cd4881402f800a1c3474a402388f63d82010c02106164292010c03f009a2974365842b0dc5005630385da80270214487400d8f7621f476982cd14e20aac6ee4005801a008c381803d124e00140098015005e008447f891f124223b4455850f142234e446c8d991121008e00a803d124e02440068013005e008401192c6807b0034009802f002a00840ad807f0dfa1b0c11f890f1252349415086db10fa208c788840506dd003600688c280270034461801302de23b474682068027003400a8021007a11f423c801311860974646802312520274047836d09a204bc18590a7086a02fc42f403d801a00f449388c304ba28ca01ec00d005e1abc461825d150e32340494023802a00bc01086f90b290036161802f002a00f4006807101060014493815b02de01b401185ad0d8a1bc402c80988047008c0108920804700840418005124e056c11f803d001a248c038890f002a23f40178051180a145c011821d0de20ef44a890bf072627dc3a38b91105a211441089ed0cb2077c4ce81150f0a1f7c1f64083807a23b2038c03d11da0084028851705860014493815b011900f6044802100a200f4036802f180a01c4041831d014236d449440a18af200540ad8927012202144878bf3080a115c5b34083807a020c49490cb11b1020e01e801502b6249c048802100a2145c8cc82a7050a31c2038c015007a056c49380910042014428b9199005e0b0c0388083125217848388479030d020e0ad89270042145c8cc90cb192501c6010805100da00bc18e8071010a243c2028921109a20848bb8a9a80e301b402880210a2e0b0c7b3403d802a23fc0288517004201c41b6890f080a01b4491803d047e00bc60289210e8e2e4439f904d105a21143cf8821038a0c7c80b81df1642319c03cc209032100f649180510a2e00848cb807106da243c11f806d005e301400a85af120a2e4c01e88df12521bc456f4071804208fc036802f00a2301428b82c3002a01c48cb807f121e3c8c2028a4700f222ca038c02f004208fc16c4051805e247c48e808302b6249c00a82c300a224a437b80bb00e2432c042890f005e008431b845708fa022420285df06aa1fc2044c01511fd020e00a88ff00a224a4042890f00e2020c48e802101120284491840511b20c748268920814315cc23c8df1109e0c440bc8ce48113014449480710106249c017802102fd020e378864d123901c60288929011223b448e8005124e00540428021005e1bc447e83f906dd014600a88ff00a201b6017891e80a30084028892700fe243c01782a702b6465443d840506a900f6010807f121e101400a802f054e056c8ca887b10fa208c3678d25047e00f425781f51be21afa028c2a70586014443e887b11061e543d08a4f0e5201b45878235050a3c547c79039033e1244257807102823f4c094824f0aca3702036c005002a00bc00688f111fa3f4a028c02f002a00840488ec8802b008400a805100da056c604892712524664050846f010602b446288ad047a2912056c083002a01b40ad8c0912520144017868f00a200840368c09125200bc05692ab0106028400a815b124e46648a58613027a232494d8ab1047a1e7c43d82311ae64ae2056c0830142008400a806d02b6249c8cc8c09125200bc8a580ad0182062446440c180da056c49380a108de008400a9199181224a41538acb095e093a056c06d02b6020c00a802f181224a4028868e81070284036870301050286010801500da056c4938005005e3024028914b058223cc47888a511de29fc4b888208107322453d406d802a008411f80510d5a0054041846f00da003401082950dfe2542041c051002a0084041807f231a0a5437f86c312a230b4050408380a200540178927000a020c47a88f1114a39b44774083805e00540418620814301a456b84508107005401786f91d26406c0ce84fd00d2260c228405181061b64493846f00a232341b58c0905a5014604186d9005e0054237805104ba024e5f3862080a30054010836d047e020c36c8927005e4664237914b118644bc11a828510e60144750882f007e1bcc219843109ae031c050826d06c20984175809b124211345c781730302164c36e86e11e71020e4768021124200bc48f8005124e05bc006802f004200548a580230de23abc364827f121e100453188908047)) (q (ReplayFast.packedGroup 6 0x14dc0c4902100ae083c0a241e1925201fc0df81e108ae042421881eb0859078604681bf03c2136c00290af0d2d07ae02682b7060e42fa046c92900fe02340df810d000a06f651b82bb05a61b44855408d837a02342eb86cb217e01fc494810d000a1a5c42c8a2503320b141694199833201440f5408d80fe24a4168810d000a1a5c42c8a2505760b4c36892b92522142c561808c85a30b0415b827f037a2a944e4800519710b0605182d1086a10b402680be837b03d4494810d144e01fc0028697037a21640df8a25058106f607a8a2712520434002869710b228941608005021a1a5c42c8a2501ea289c49482dd03790b7e2ce8197245d0b7626d9120803f007c14b8690803f20c400f869085b7376c16842c58bfe0e142d142c185820b1445f42d980f227b216bc921123e346449142d39f0223fa168c2ed03d50ade36482b70d9500c613581f300620f6c5eb42cd92520b26461854b17850b1e494869b10b228948de8a8c853b0a7449088d91246247c5be833d19d10b0634d8859144a0b04162c4df22410b064828907057f0a9c78642bb9ea223fa073c32b0c721df2034ce5d01ce01a215bcaa501e90ad6284860b14390a8e5d9825f0626307c8ba429f854610ba14ec921123a3e44491429b8bf203260128c1f08620324365429986061602149c1bf0137026c41841e183ba07841768350837b1b1436481bd03c230c40ee4291969e11320b3c23b00fd050e156861f02862452082cd7b074e350c1ea40538af605d40b38025020a014a007c0cb001d0a262008420850f0f740e1400f88ea003c7f441c3832a33248c581c3201509ee0cb86410b4909de68f83471d8509d6633853f0a7a050c50f42399b6e1b4c72c86d4841b083414881951889040e7af82730c76462c01a8103047109ce0ce85a2836f184449d4095812a00c40db4051814a443c028426f83ce1632136c30512b5093e5128afd185225b20ddc213154a1c04127418d801e15ec7fe81bb0319094e1f5865e820f167c1c585308137028c0ce81ea80cf17dc082829305c5014e23a800f00ce026c01a8053019225ca033c06708ea041a128c1ab03c1093e14e82fe8473019c05280f8846b37540f08199147108ce05181dc840b0cd46134163853a058a0f3cb630af6084c0f389ad0c6202520dbc57b042600cc1f98bd9135903fe08281750b91033e12880fe811f01fc04780cf0a5640ec18885750a66046c01f826d0046040451a40cf82ca09b401181b72076376c0678929049e15d41888c65040a0eb425392a310fa29dc349807e836f15d47b080cf02ca09b4011831108ae01fc0db82c50d2624a442c8a2503c64a8a0dbc4af00fe03a42d684491f5e06dc8738697000a08cc13940cf802605941368023019e023c03f8253047210144828907046a1a5442d848f1231094e0b2891e847301fc047826d0046431c48288970d2a017423188591dc63bb44c4884a811f008c11d8239011d008e2ba8022819f004c067890b128a24f444e840504a6431a136c575101109ae19a82f084c7144c10141dba3160b92078ccd71ac9029e3268013099e1334360813b1aba0c2c4e781f3101e09f45cd80a701e21bba0bdc53505e2076c0e1918b02f504b6297852d076a07d400f812c84c342ec36381b5217d0196117836700c9073619a909080f3073403c412b8256357212fc55d2339097607a864c848b0714122425787f617aa12ac5b50b661cd2127c457026236fc0844245836a009211fc701202106c63808295047e434c366863117b906a60d881a90069090e36386c5036a28e211fc701142508f623d8a7c846f35c439c406d83e60c9c0364235920e24142d8890a84633a9c7b8421f80aa019c11790db160d04fe19087c90f9a1c4c09f871e843b05c423690bf0d2217942dc421b86f2126a10cc52d0a6a15d440740838b4a020c2d1421190b22af44ff85408417018c45140ab880202aa0ffc65b073e1972044c68d011107e60fc81fe8413007c8b0413b8c8604ea103c01f15e1080624584d683eb122c26940a78916029a0f9c48b072107b624584fe83d712ac48741e1894a243a0eec4a9121d076e1c4890e83b3131c48741c58996243a0e1c4a1121d028e051890e814b029448741bf898a243a0dcc383121d06d6264890e836313d448741ab871a243a0d4c4f1121d06761c7890e83330e1c487418f854e224a0c4c23b1d8904e61568138830f09140df4183806618ca0c0ca65019d024e232809282ff15bc27b413b806604ea04ac5690129031605080c482fb08d47fb417988da322a0bac575235505ce317907e82e313340d5416f809e24a207bc78f01ed05ae33d80ce81ff08ec07f4169895a243a0b3cbbd062211ec5b285f682b71a14340820b01c9001600291c282a7001446d414d800a113a0a5c0051bcd04c6002872e825f00142c24121800a452208ec00512d504360029186821700148a14109800a11aa080c00519e103fe00288b481ef001446640f5800a1c2a076c005128503ae002894881d3001438240e5800a1c1a067c005129d0306002870c817f001424340bb800a2422050c00512ad02760028488813300144af4091800a23da047c00511350216002858680e300142c4404f80e205c4047804f0ca601fc493808510b62572042c0050586470c48f82c3010a243c527912f0f26) (q (ReplayFast.packedGroup 6 0x2f0a048c091125200340fb81311676230c491896303e24a920fbc8c3000a1a5c494892303e3216451282bf124107ae4b18b3a817721645128861108e216c41580bb12410246494800b0122001434b8859144a078e8de82d2812303d404881e1a17609840e28a5c81230034511800b02ce1a5c42d8a85012238fa0c5c00d11d90616002869682971004839412b880212d48d3411d8b5a2a94290851f015221fa08aca2513120aac76290b281ef23d4722889881db116c08c851117c21c5a075c3a11009039e1978554815f139c30887410da2428c432872910b628bc22d80af1476078a05dc1770219024607380ed0122052c05d8d8b10fa24a4075811d1e19039e073894711f624d4584890d08b60612073c0e7120a241c4808d970229039e07388bd1192231407b83ff0309039e0f0833b025623bc22d80050d2e216451280e6825707ac095845b07fe428c42d886110b228bc4238a250cb619647b781f11da200140c5412b825623ca0f5d1ed000a078e851885b150a1e4c42c8a25145e0ffc308860f104e06dc3a084f30086202a0f0c94111ea24bc28581bd800a42c20c5c3cf048d045e1f583a50cbd0196652883e8003145c2c582f31b9e145408d8001022e01920bcc035014a07720a3c40105f6388a0a2c2f901260d3c91a83eb0981050e1158b9115aa1e740a780708277044c365827103b904ae60b88ef0a1604560028695167e216c4308859024e047c4158847144a0432089c23314b904365a88f0d0c063f6c07182d881cf23144968935057e24ba006c00d00fd029e1858bb2801b0034461406d8c72169419580e705de1574118404d87b2440a006c00d000a01b402680a70c1205942ee8c650622373c08d869510c21c9449188ab22ee3aaa053c06d001a1824026808f02ca248c48f89d9124245e445540819732307c086404d801a0014036804d0102182408680a7010a4202086c5dd0515029e60f830b163d02060368005001a013448f88d90c12248c34a88611382211c42d882b13b2248491c81df1bc6143c04091e1051604ac60f40818b5a29742c980a914520452026c04d01020c2c6ae8639176640ca040c30b08862ecc053404d8c9a1af42ee8a5d0be2004c185813b145610d40f9804d04d602fa006c00d118501ce0058a3705a5003608680730ca602040028929123e1a5442d885910ca29dc3c98a2513121ca472982ab18f200b43c681130b1605141539211001a067c0fd4113923e24a458d8920821b01b403985e7000a06fc145408180e601b42ab85e70e9101ce12e806c8007044c38780030e2607dc41b8ca70cb607fc2e9406d80fe01cc086808108da01b4513821d0dba313a036c171098601b40094081923a230c0a38005021a01cc304814301021a5443089c102f102062388a27084e1bac60f84cf0d820654040898f012e273a0bcca230539050e0398609000a051c46c869510b621644c488611382004c4918793150a0934448891f0736142415a8143172205e4152805b0fb905e620485090e8a44246b880451d9505260a482a501c21f720a4c74b09dd051e48e8005021a01cc0a384570212062c15e90c50292109c7af414988ae04240c586450c1205e20a3c8c3021a01cc30481490c7226e419a8c83193201c40a38d1f171e11c45eb414980e60014304810d029211c40c5864502f31a5442d8a85124606cc0a38c988293236493b801312461a5442d8a8502861a5442d8793049a24844488b91201e102408f899305060114502410d80fe0434039800502f2002c34b885b0026247447f81bd00161a5c42c8abd002623fc202843f062e1e8c0f086391ee22c640a441e1923a06144904179800a0434039800b0d2e216c009891d11fe05e40dec99b123d05e647f891d09b6002c0098405030a248463682990716273a086c10d00fd050e2e18b36821b230c00280730d2a216455e898910b6050c0868013123a23fc46c84051a5232744c287c1062e0c6448f8013080a01840c2871312420a7c3234143800a01cc34a88590026247447f84050286146448f414380e6247400286090d2a216c00988ff080a1f0426e84e10f26248c12684db1056050c150807918da1bbc49085ff13d9050e039891d021a004c47f840509b6001434a88591312103c0998185124231b47b88333139d032626788c080e724a4039807e811b1b4c2ff85b880e700140398bc109b642aa039c073011a05c42368bdb059a289c07a85d701922e64334866b02f102360468005001606f2046c073037e050c046846d1c1a0b6c218408d80e60014005869710b22894046414388f608f421890bf009a0ada046d0ab037e136c0ee80a3056e0a5c85f830d03c501ce494807f00e60784046800503d611c40a183711ad1050e23884db09c61394660891d123e1a54284814310b621646b58b470e8a047c6b841eb800a01cc51380f50bae042434b8859144a07ac36985ff0c1907ae00281090d2e21644c48a2500e6289c07a86530b16078427184e5112205164618ab900ae0a9c0c49021137e42ca039c07f000a01cc857869480e700140f0808d09b61a5442c8989157201cc02a8ff880e72244084800511b21a5442c8989144a21843e884e509c6136c1638ab9028a194c02a818900e6115418b83ee828b001434a885b0f26247476588591312289446182cd1572) (ReplayFast.packedGroup 6 0x99204dc06918a6216c54281b3011b01a404681310175023604d80f509be023447f409b813604c403480bb8d26216c3c9891d11da224410b88aa813703d46298859157a02344488b9711fd02360018069003e01c40e6801680d30234034813102ce1a5c476885b150a247449189211446192405d408d80d223b40468024812f09440bc408d8262059c34b885b0f2610040b3891d1122270c5b6851d12cd00960438003038a06d44c08025032a0a1a043c003052a026a034c06908ae002c08480c9100d01a60348087011a06fc0858c35202502360b3869710b228940f1846d02e202f414d408780060a5414981670d2e21645128069003e0b4c2ff8d7900d70ca458c401f88da032400f40698006036400b806b02ce1a5c42c8a251a7a0a5419a8a8100d21af4212808d012e136c8c584551cba021a034c0d90006005c035829502ce1a5c431875910b22624512885b150a042c41885ad01ea248c6698335058636dc2e88ef70e7625b43b480691ad217fc64c816d0266030c117843505e6247403b8057112101de6d8851e80d302a426d8455112203f402a807700d101ae0b3869710b2289405f8003052a03d416982bb03da17fc1508b99059e16e4612842d086220c406d827d05da030c1fe82eb00d603e416f40f580060a5414940d982ce248c34b8859144a2184423885b10562a1406c8c1f0336248448e8a23201e047c08640d99242247408585ad186a0f9c67e40d191ea1194470409180060b0c35780430eee088c0d2828e81133df44b687411b622ad41e8877681071a6442c8abd039e216c517812b028e26243fe8793150a2e440bb8089024e171411287770a4e106438b80f50ebe1f5c26e81ca80c3100465b400d80c23d4a001c07f02ce000c0c28091001a04c40508b3b010603442ee81ae81a3004c490809f91da247c20090c68107000c00680a102622aac0c24027945e04646dd8d36800701fc0028b6b0006062c0138091002610040278354804f009c48f405f8e26017a001c8c3004e0244002818500260034476891f12461a5c200885b10c221644328f7d218e28bc3c9884713122af43948921025612142ee809f000603440e7899f010623fa04fc091002610040c287770086046c23f841e8007024400987fd0802001486381850a2e1abc0cc87670e8a027c7228c2101f62c9c001409f8ebe0614048801304fe0a046ea809f0e7212bc1bb8498804f06140488365004e230a02fc7530391009e01381eb1241009e0488013000a1a5c42d8a2f031604ac20088650e52216455e89890ffa1e4c36789d1037a009c01482a5039e0524116819f01b2017c10d41bd9246062c04880130802001434b885b13a22e44517812b10c2211c3fe8793037a0dec30281df03e23684249871104aa3f6a0f8c091002604ac20081850a2e12bc2588263044e1ce420f822504fe1dbc0d686cb02520fa42d68bee837b024400980050d2e216c517812b10b226244308847037a010c6d08a05095e12c413f82810d961cd42d68ec70e8107ae0c2809101cf177431c832b05da2ecc07341bd8e2e1c443a282551d8d06be13b8256830b01fc0028091002600340c284570262028459d88ed0802247434a885b10b22e444c48509123e0cbc10f845083330f5c5c841858026304400988ed000a259c48e88c30d2e216c3c98a2f028e09343e081158406147411240f5945e36ec20087c11a6e0462048c07f1252230c07a8199030a02442eb858b0ca6003408a81af167504560b3869710b621644768401131228940b382a720421b545c88539022906660c2809101ea003403f892902ce162c32988c311da2474200895d054e216c42c8b910a1204520c2c09101ea175c0cc80f50122175c02881bd030a46445394185a17e09f40ca81850d9506f62eb8051015d06660da8198830b07140124143895e2c4209bc62704e503d607a807e82331004517813681eb046407a800d028604c459d80a11252248455588ed0802230c2a5891f054e11720a1c921030a216c3c98a2f023200340a188fb080206f4426893e828704640c2885b0f2628bc00688ed028606f6200809101ea179c6f48bab02360bcc20d84af11860c543654119925203d400681190262028459d8aab0591046649089290232062c07a81430122001434b885b145e1e4c34685e71bd22eac08d82f30cad046608c8928835f15b462e41439186247c1208a37163504660c588c3054e090434b8859144a262485586d514e2186c08c8b4b09d503d603f80f5125104de3fe841d026e392207ac8c301ea192c85540f5859a03d40068921123a137c46188ff11da09040a18259200a1a5c44881eb1155050e200907681eb03d449080050d2a216451288c3159e10dc30c861b09d6038442c8989157103d649088ff001a247428581bd11d9024603f88c3000a1a5442c8a250122264449440cd8bba1b1450a80cd0b4a168c0d78c2e81cf17742d285a3101e0bb46e740af833a05a2048c09101ea02bc2ee8a1518aa1b142ae8bf9217d02be49488c312c221645128acf124624a430885ff123a003447688c321560a9c4ae824110b6218442c87d1131202bc20781330aaa039c18b88d9100619545178a8506763cc44cc80370d1a36c43ba8142815f257442c8abd048223b40058b1d11fe13a4057409180fe230c494809123ee)))) (q (q (ReplayFast.packedGroup 6 0x248c000800900060eec367800f1612002c0b380150dea004c34b885b10c221644e08abd002f1e4c48f88ff06fa150450a802111b1003e0008009002e000c2bf83bb08ae04c459d825b01fe003c661401782ce1a5c00180010dea002415c80150776004c6088480802b000c000801502ce002c34b80010026000c00483bb0afe12bc00a86cf1612176c26d80e710b22af442d800b124223fc47689d1039e009a004c923002e006c0b380010006004c48e88ed123e1004284800913b62e445a38747086e163c4108813105a288c49089d90736463c22982d716fa319c19087c90f06064200dc01702ce000400180130d9e0054584800980162474476800911fe162c04140178002000c0778001000613b40b38013002a0026005891d124223fc2858ebe800324a44918017003e059c0008009124246f44558d6902721a5442d886110b2211c3e889c1144a26248f08b4b008e09b40048001008e042c25788ab05fa28bc00d88ed167623646f18045163a03144e88202808b000c21b84eb101a0f2c19a834905e605ea00bc01f02ce000400b8009000624840228175048a1a5442c8a250216011e0f08b5109b602d2022c01b11da007c8de8921029e059c00080091676236434a885b10c221643c98847138228944c48de31e1a3bdc04b810b095e09146d0819b04be247c17a8274803f000400f80088043000c13f8a3904420c3c343401f8bba0114001401b8002005c00481bf1b9a00040048017037e042c5158a5d08e20b02000c92302ce000400f801b002e01bc0048921237a23b4455807308021a5409c8cd31ad2027c21b885b10b21394517879313a226243a0805f0f5202440958aab167500060b380090bba007c00d88ab02721a54669810b10b6218442c812d138228944c48ef70e821d1438f873b0f521f2c3b080010676156c48f91771af208a42c8400191da10045c880091676000200dc1670042007c00b806f124246f447680730802027c21b896316761a5442d8859145e1e4c4e88a251312334c0958db71dee006a010c0090bba00842ba8c5c8043007c476816700122cec46c869510b621647d48cd3144a26246db8ef712da1d1438f875d0f5600063aa8a2f02561e4c20085dd0216024425781990232106c26f8000803f007c0108167002e46f40398c531ad2218426d89c100d24782010c01f002e002400185dd0162002c87f8859144a0b4c2ff85a5101e373c1898a390b71007e001829502ce002404d8017237a008403940179246007c00b8131011a345434b88611382002435791e101520cd4667809d1501007e00480030bba007c022c087048a06d40e181ab040d007e00485dd002e023468a8131112223b402384010286042a00bc01f002e0234022404b82121a5a022d1f711560dbc48f868d14cd007e00b808d1a2a00240b281090d2e2164512801f037e04ec26d92cc803f023468a800902ca042434b88630eb221644c48a2510c2211c00b8cd3000f042468a8921112246f445588d9169636dc17e80071bc625b439b804500f6281200bc08d0012000c2ee801f001643fc42c8a250096005c18882190b4a17fc67c82d3037e08d2025c009001643fc42c8a2501ea177416985ff0b4a168c75382ef0aa9007e0468d150012000c02585dd0d2a216414a80810d96289400f85ff183e1b4c36a8085032a136c15090e50a8e493413e408d8d5e024c046808f015102d635e81128153002c0b3869710b61e4c5178891237a23fc86a88ed00e6011c81883671daa3b3c0d280ea811f0234049800b02ce002404780bf0d2e21844e080a923ee1afa054c00900060a8c2f9909d1455026e2ee800318ca0a8c00b409780060b0c2d68a5d0cb602a40e38cb30e29024e046843702ce24848de8093123e1a546b4850f199a431c430885901c60ab44e08a2518ce18743a28d7109d5024e448808d1242059c004855d012604c447686971386216c42c8a2f0f2628945b68b510236136c297853305e6108c20f84af0802044a049c009011a46f40b380031ad2136c326830b054617c435e8031022502360b3889100121774001869510b6218442c8a2f0f26270451289891b6e2d2c046891f1af20834012810b18ce334c2578c1f0e8a04c44768dbb0e2d02362ee80030aba0a8c87788e311d900264918009123901a62388cc0801300240b3869510b6218442c8a851056211c5128921237a288c32489ed176a0444086401b80be1d043d48090801324740b3800900d21a5442c8a2510b61e4c037800305861abc45581250036183c4068a210b861eb200dc69510b228946db898910c21c94423885b150a000c16186af169604941078741184202d43d4828f034228ec00d815f0cbe36041a28b408013059c00440898352025a004c69510b228946db898900d22d2c004800b11fe29a44b6802510b22af442d800d1b6237ea004c69510b226245128b4b10c2270442d8003086e02c44768009167611944b1891f0a122a7c79b861d027d002634a885b11da05dc42c8989144a2d2c6db86af00121b4c012869510b226245128b4b1b6e216c3c98a2f150a138c0a3812b08020222004c8610fa2216c542814f00de183c6bc81b70e82258c3ff8da90e5a236413c8009012648d455a84b1028901a604680691a2a000c16186af18a6216c3c9809b125e25044598121024a) (q (ReplayFast.packedGroup 6 0xe601c86808033002403585630816466403c801908ae0814084406b889601ac03c407d91860a9c0d1407980161a5c42d8a4f00b101de51282a715861b5453880e1087234ca00cc69710da216c1428018804f000400780030a6e009c499892f118a01dc4bc887110ea1e5439482a7092101de00080811265009e000800f004e252c45983631195009e000800f0012000c20580e500f6009c2d691990c4e16942d180770ac2372c209824880ef16942cc868303ae0852013c6951232216c5428a4f12f2210435a88a11dea316a007c91d010e000c03d89230012158c10980270896020c004840b0d2a246442d84af12e2003c490402780161a5c42d8a4f01021ad4359884110b2262451288610fa220ac5428009081623fc62d818916960e5c1d0802711b225c403e82f712421a3418b8bcf00ed009e2b18027112226cc02e8079045e1dfc49040798a16279c29285970c32047c03c40778d2a216c5428859157a262451284e914d625b43e78076810f247449180090006021c040840b0d2a246442d8a85149e2104045c08b0d69003e09b80890bb232d41598197001d021e0008009000622dc942869510b62a1404381811b022354179820f026e00fc65a81d90869021e000869510b61e4c16185ad026e021a045cc5b1dea22aa043c2651289000e48e8003129a0004042c16f128e254c004840b0d2a25c442d400380061a52035c62700d500e66e585a2803325c4464400380f60064491856310b614dc004840b007225c40018920810716b408291988073216442d800b12e223fc55e8a25080a137c7c08a6b09d231dc5814019923a24a400c807b1156246425c869510b612dc52788410e6a1cdc42c8989144a218439287fd0f26049475b81d30d1a3acc5a5822512da00e42718ef91ad1006604280190a6e1a5453b8b2f0d2a21644c48a251142062404140198002021494288cf0d2a216c4328a850f261ff43948019010e000446783c11fa1006600c83a3074a0e6429182250d1a143406e84990ebe00e438b40878d2a2164512885b0f26021c1418220810f0aac6b687351df60aa466c40858a6e0b0c34a8859144a262403d81891156020e2e6869510b6293c63485cb0e7a1e340fe87390e6e16dc42c8989144a2184392812502b230845a581350d6225b46b884e3079102062d68137233101f605c852116e606946e14061957a289422f84051ea23e042748f0f03aa2c0a004c00900fd012677b8db712da06dc4068e3c801323b4004891c804b10040cc40098012009403d8167000201240098620804b23b448e8167004901262598b8d1245009603d80250262028459d896301010026004807e804f018404a400991da059c48e800916760122012c69710b628bc3c980268013059c476891d0002002402488c3124e0a140128929002601a62598a52804b000449388c3014204c401288ab12c6247c28480691761002600480490142247c16a80010a12249c494869510b6218442c8a4f138228944c488411e12187477b883280931a5c42d8a2f0f2601ec013cf5b00fa1a5c42d8177004d00260048131166a0282004c69710b628bc527879300f601247ad807d1722020c75d838112421044004407d8d1a143403e4083a16223fa040c025115501f625d811480f700044934069882a103492040618426096c0c64049851a12f4024812280bf0a3405b8a5280a3028c65a8050808f10345d840458a12187441940278d26216c5278841150a29443e987351aee3df2012c125224e216c5428a4f0f2605dc4208f091dea1ddc39a8e910595008634b8859157a28942748268803f1a5c00ac5cf10b5002652787931e6e300c765899280070cd46bd400180fe000c00087010012179c00a40098002000c58080010012008200bc131166a2cea004c00100061c040b38009123a22ac47680171d7a248200bc401024a142c20b814a802b2c8c00140098006002400a85e70ade3e5c380821300be2a9c69d401580060024580801f002e018400a891d1242142c0b3807f003e002c4b340178042002200ac00300122c0400a85d700fe084c380802511da08fc023857b154e335c0fa80c7002d008600187010041007e00180090e02084c1e1801f0bce15bc62a8f9700be09bc013804480bf000c38085e701e1009e004801f0ade179c0018f970e02084c66b89a90fc227ac12f8d6502c6009a00fc00900062c040018009003e06ec3da8002808f247448f88d90a12276a022c003042615ec3808aa71472163432886cd03a207a4045401f82620114023807f11da247400f81670d32216c542914b0006002438082431e6e0472023c01f00fe23b409881670d32216c200807d172101160048b950005007e0018009160200242b1800304261c0400f8963065e2a9c51c802713d61a2413383f30069009e4d284030299007e0018009004e027400f4027837606c2010c2430bde2a941228aee803f158c00dc3350521005e001829503b5005600187010c4e175c509400f8146402a004c07f0003000c00086f50d9e00241dd8015001e033c00d800b1612005c4598939120e33740c389410bfe033200bc0010006002400a800f019e006c005869710b22af443089c110b60eec3678b090dea005c009401b9246000c00086f50572003c00a80090776004c455891f11da24842008edc801f) (ReplayFast.packedGroup 6 0x2024c033006a02ec2b780af02121a5c42d8a4f018644ba019c00d006a013c009804900a202340488083008a143c09e90051dc2218442c840113822624043803322d5014601a800d009e004c02a892111860a1448f850f00a10156024806f006a003402780130816248448f8053a54a216c5278793225e31a427c884d0e9e35c42dd817d1ba22282024c07b123e00d4006804f00260124490850f11860a14028c0ab11d9012605d856f009100d603f800d158a247c006804f006a248400586970026216c37d884c806b0b540064033845e0c5c02a8ae4804312cc5b4401b89660eba00bc76516b1003603f892900f6003400ac0790d29003601980bb0ca601ec4948021001a019c490801b11da005c05080150131005e01a80170d2d00d6476807b10b621645278a2513123f2c634803511b9006e05d8033125200840068067124201ec029869710b621645278a25131231a470b801b006b06245a5888e8037237439a84b70d65003603d80bb0ca600344768047003d003605d85570a6e194c0b288d900361a5c42d8859144a262455e8189169600d447f8061080a29ac00689d112dd00d6727855715b60edc0f98356804324a403d80bb0066155c038807311da1a5c42d8859149e28944c48abd1e12008403381cd124223fc58e8e1709d20624134402180f601cc34b885b11da293c7848859131228942ab8051124200d470b88ff163a06240104071925200cc05d807101760594727855702fe006c0ec869710b2289405182c103ba136c05c40359f4e06a401a4073802e0282038c165197a32442fb81d90581019e5a1880f1b05014e0b2855700160424024c30b017900d656d918b006a02940b481dd04120eac02440518c4e1754139404781422cec55581308037115c00d800a806701fc49480470066247c03d88c300e622aa023c929006601c405d865311da247c03d88ab0d2a216c4308859149e1c944e08a2513123c2464385d5008e173c8bb8577169603cc60080510e821cd43f288fe808f247c455807b058611a423291770aee2d2c0798c010e821e1c0ae403380fe24a40388033123e01ec04088c300f623b4023818e806701c447680330142247c03d88ff163a1a5c42c8abd144a13a442d8a4f1e121e4c2bb8cdf04d100ce5e0807111da01f4490854b00f6247c05d92570daa0a84019869710b6218452789c11e12300c70b87350aee21347348d7702821512019c2130ade2cec098825b135a079c0338033016e0fd4029407d91da01ec05d856f0ca6175403e801f00a309cc31681a900a101f61098b3b026226b40f38ec280e704f4125407180fe24a4038807300f6230c4558079200901ce494807100f601cc48f892111561a5443089c11ac101ce05d82c30ca6175448f88ab22ee1a54079886110b2484439289c1144a0ab41578c010f0e056408d8d5c80e30304005869710b6293c03980bb0ade01f403888d112f2030e2d6874880fb01ec060800b0d2e29dc039807c8183030c03d40af815e02ea039c07b01760c2c0618073017615bc49480c104b615bc6f7800b0d2e21647f282a100ce1d22061c0bb061601cc05d856f017a0306084869710b61e4c52780bb0a5a14cc2d6811b0d6612bc70740bd88e22d943364073925202ec057800b0d2e216c3c9856f062237bc05e854b00e502f6188856f155214cc2fb811b03b2089401f903a815f15bc4044097a09632c44e78347012d014602880ae8177002403f40b99a121b4a000c001040102de000815a805f000401740b580023402058c001078102a60008ae8813f00048d6409d8002128a04dc00106b5025e000812e812b00040b54093800217ea048c0011289023e00080e8811b0004467408b80020302043c00111f10216000894a8107000449e40718002254a035c00111c90166000890a8093000426c4045800222da004c91d0006247c0008927008a00242058059124501160008045009e0024205869510b6249c4b88920808b01ec03589290d2a21844e08859144a216c2848a85149e01244c4805f16960112035c003123d0166284869510b6293c4208a850b822e346958f790d6a2dcc08f80b9046e316a024c5cd0d6a069429040398f26213465182368007247400180130d9e14dc004840b0072194c34a885b10c221645428a4f108e262403d910b0b82003c70d8c6912e21ce43e189210c7201240a78026809322ac0928c39067601c42a78c830f7d00e603d80030d2a216c5278923009e2b1402c4003800624a2013c0271226196a013c73d107a329438a8c750c49000e48e8001004e00e403d80030ca6002420585c1171a1a5442d8861149e211c70d86b5051a316c89683931c7a17fc0ce8866807300e403d80270006194c004840b00922c540008653232e1a5448c8a2110b60e745278e1b18b646e2024c0010ca6465c0a7910b171a1a5442d886110b2293c4238a251312386c8dc8c5b073a38f432f86110c1e07e477b831a80732474001807b0d2a216c5278e1b150a009c004840b0b82022c5c64027800601ec48e8b8d0d2a003c25c885b10c221645278847144a262470d87370091006611c865c801f171c25b8918800700040018935010a2532001c91d12460004013800f000600242b1807b01ca01ac00c8627007232d40ec808303060222041c00b01031a5c03cca7700f9))) (q (ReplayFast.packedGroup 6 0x216c5278e1b10b2262443089c10f26017c009800f0012145c45f84050092014445d88a10082008c4434019800200340458096802f21844e08083001a02d404f809d0a763b82008c8f518b2006a005cc4b01aa02cc39b400780fe24a40008005002a000400680b100210006000807e8007007c55580d0800301ec01582c3000e004c00081670016042434b885b149e31a400180531c362244010801711d9000e0038167000200ac00581090d2e216c52780030026224401088ed003216b4185835710da1acc1d6827f095e00c470981068033004c03680a7061635745ff80308017059c001801302ca224401088ec8003001c009802b0a6e0b0c0b3800100161a5c42d8859145e293c3fe8abd18d2014c70d88ff080a37ec007801d0e6a1f343ec875b0052005c4768f290966046406e826309ba0dfa00bc53711fe004c005869710b6216455e800f003a1f3401487350e6e10144c48861108e000c3678017115600640f783cf078e019200cc5ad0b6201b44904017802610143678537029e029c2d6802713a20702000c02b02ce000c00b80070026000434b885b145e293c3c987fd18d2014c70d88d90072003c47687351e5210047d484b30eb6037413186b306ea064c49040018026115c59d8357061628ac5b283ab0001005e00380130d9e0034015833b02ce000c28b81651556002c584869710b628bc527801718d2386c4768337096606b420d40178b9e23d2003c167000e002c006869710c61d6442c8989144a216c3c98a4f0056000c49482c3002e248c44888ff1c3636dc5a58a6919461cec4b68769006a1cdc5ac88ed0b8e3d940b286b3007e02fc61b4017800e002c006869710b2262451288610fa2211c42d8793149e00ac001892900de005c49188ab11fe386c6db8b4b166629a439d896d0ea200d439b88ed0b8e059435988d907420e7408b834f02ae05541129019045d005e003800b001a1a5c42d8859131228944308847149e24a4161814f002e248c46c88ff1c3636dc5a58a6900be00b44b6878d0e6e07e42e38252802f001c005800d0d2e2164512885b149e00ac001892902ca23b449188ff006a36dc127400782ce00ac001804b008e012c01580030032003449482c310b6218442c8863149e1e4c4238a2513121d6402a80531c36236444888ab1b6e2d2c599805b000e01744768035002e119a02ec19d06ad001e4948007124246f4406883a80af3d7c04440558056000c00c8cce809724a434a802b0006216c42c8a4f0f2628944c480531c3636dc5a58b3300b600e44768035036e08e43698a2109b616b42d88103124100660b3802b000624a402a8019008f1a5c0258165008d006601580030586216c4308859149e1e4c4238a251312014c70d8db716962244651805b1b6e00342ae814f16660064476830b014e0efc1ab81b9033a024a02ac02b000624a402b80550d2d015e01580030586216c4308859149e1e4c4238a251312014c0a78b4b03122ccc00c805680b7334c007874280af00e447640199c36006202ac55d08ae0812029c00d1245014609e885b10b208a45c889890c16082c117404988be084434c4029880a00a427080631a52111c22f832280330cdc01a81b7003100862008020806b386c19b8f090e6d00ae03d802b001a0b0c11d8035123e248c455917711221a54079921110b6218442c805f149e27044c4822f00b6015c3d88c670e2e1ce42e386b3073a288201ac02b0476002428b800d029e00d4009891f1246224434a800f10b6218442c805f149e1e4c4e089891c36010639e87390e6e1dc4024812900821c5a024c14118ce08bc02d8ca6806b0034494802b047600d4080869710b6218442c89c1144a262455e8d79123e248c44888ff18ce01746db8eef045e30fc29d8406806b0034494814f04760b0c21b8d79123e248c6b48695199a038c42d886110b20ab402f8a4f108e289470d80190b8e003c22c402b80f600d400682c302a601243678013123e248c45591770d2a003c079921110c2216402f88470e4a27044c4873d003a08bc3d987cd01be1ec415882290a8600ac63f80d706420d0c32e404982a600344948d79123e248c45591771ad21a5466680f30452038c4308859055a017c4e08a250a863004734800f09d500d603d80350026059c004800d123e248c34a800f10b6218442c805f149e1e4c4e08abd1c361ce4024804f11da00e447f80230a822362027c4b31b42009201cc4710071012602f8013001e1a5442d8a4f1c3600743e287390f2628bc28b8457007223b423284b30512010c0124039945612bc48c85ad06a600fc2be403580f60b0c006808f1252059c12d814f1af2247c4918ccd0d2a0ab4150885b10c2216402f8a4f108e289470d8019072607940ff40198e6e1c5400c401181063334042400d82ce01fc00680bb002218bc0b9816102660c5c01a800b0d2e216455e8989002608ac15086ef09b602b201ac011017600343178b2c8023003402780130022002c34b885b11fe10141be4033802601640488083080a20d2008c07b006600340098653002204c434b885b0b9e23b2008c033006a003402780130176102c024801100a22484084869710b6218442c89c11312247c527912f18d223742de85bf00a6185c01c814118ce08bc30a843a80a315b4236863506223844065837307ea) (q (ReplayFast.packedGroup 4 0xbc02689ce80170004461400780fe000400280070026006c00f800b0106021c4ae840110b2262455e8485001e025402c8a09076603b43a2400f800e002c009801f010e100400d895d0032005a005c01f00360004002800700260a14005806911e1002e003801b050a000400280090a2e004c011895d001e294c42d886110b2219425c8a4f0f26211c4e089890e52386c4bc903902fa002c0108dbd027a246a011c01b003e001c1428001000a004c006806911e9007e00d8001000a00240038013001a007c041808512ba008c02c8033080a0124585805100d631940224023801a007c042801b000e020c4ae88611382004c42d882b00460a041418019016a024400b8c6708120de438882550135008e0008005003e006c041800d12ba21644c4848510c227040048a0501a600fc31a806b004602d404f801718ce00ec50f40238032001a010c1a7021d007e00080050012006c00ec28512ba216c3c98a4f0761006e00080050012145c0038013001a023446388cb0d2a003c42d805f145e293c70d87390f86006c45e80a9009e009423280430511006e000808d118e003446580050d2a216c415800710c227045278e1b00be004c00787350f02007446480190035007630085b1202e185c63381908037001c000808d001a232c00288c70d2a) (ReplayFast.packedGroup 3 0x3f807b001a002c00b8003002a00441428001000a0024003869514a6216c527897924fa16b400c80130966003c4794019802a24a2008c0111525000e00a8003000e005c005828500020014004869514a6216c527897924fa16b400c8013096623cc31c8f5f007900662d684af000e003447d91db0966015a001c01700160a1400080050012001c00688f50032253407b800300250056000800500290066367800b050a000400280090a2e001c29b800d2132068c5d8824b0f2a1e8453b8f3b02a24a2401b86970f6e01d403b401780020014004801d0015003e195827b0c72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314365 : (runProg 6 (evenMask 217) (s2314365,get4 s2314365 0) p2314365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  intro h48 h52 h58 h59 h61 h64 h89 h93 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u26 := (R (R (R Z4055 u48 48) u90 90) u112 112)
  have u27 := (R (R (R Z4069 u48 48) u91 91) u112 112)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2314365 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3743,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1190,(R u57 Z2070 57),Z2807⟩,⟨⟨Z556,Z3885,Z556,Z556⟩,(R u26 Z1492 26),(R Z2270 u112 112),Z2906⟩,⟨⟨Z768,Z4125,Z768,Z768⟩,(R u97 Z1720 97),(R Z2430 u112 112),Z3305⟩,⟨Z996,(R u97 Z1879 97),Z2695,Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3786,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R Z2142 u58 58),Z2829⟩,⟨⟨(R u93 Z609 93),Z4035,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1534,Z2311,Z3097⟩,⟨⟨(R u26 Z856 26),(R (R Z4142 u48 48) u112 112),(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R Z1768 u3 3) u33 33),(R (R Z2563 u52 52) u58 58),Z3331⟩,⟨(R u6 Z1071 6),(R u6 Z1923 6),Z2742,Z3575⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3826,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u27 Z1382 27),(R Z2193 u59 59),Z2847⟩,⟨⟨(R u70 Z668 70),Z4093,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1585 u91 91),(R Z2353 u48 48),Z3200⟩,⟨⟨(R u27 Z913 27),Z4158,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1804,(R (R Z2618 u52 52) u59 59),Z3382⟩,⟨Z1110,(R u7 Z1967 7),Z2764,Z3633⟩⟩,⟨⟨⟨(R u27 Z490 27),Z3862,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1421,Z2232,Z2886⟩,⟨⟨(R u7 Z704 7),Z4109,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1635,Z2395,Z3247⟩,⟨Z978,Z1839,Z2679,Z3446⟩,⟨(R u71 Z1150 71),(R u71 Z2003 71),Z2786,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3754,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1196,(R u57 Z2083 57),Z2811⟩,⟨⟨Z566,Z4020,Z566,Z566⟩,Z1497,(R Z2275 u112 112),Z2910⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4129,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R u97 Z1725 97),(R u57 Z2490 57),(R Z3314 u112 112)⟩,⟨Z1001,(R u97 Z1889 97),Z2699,Z3546⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3801,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u27 Z1339 27),Z2158,Z2834⟩,⟨⟨Z633,Z4039,Z633,Z633⟩,Z1543,(R (R Z2325 u105 105) u125 125),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z868 u2 2),(R (R Z4146 u48 48) u112 112),(R Z868 u2 2),(R Z868 u2 2)⟩,(R u97 Z1775 97),Z2579,Z3339⟩,⟨(R u6 Z1077 6),(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125),Z3598⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3830,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u26 Z1386 26),Z2201,Z2854⟩,⟨⟨(R u70 Z676 70),Z4097,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1610 u64 64),Z2363,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R (R Z945 u67 67) u81 81) u91 91),Z4162,(R (R (R Z945 u67 67) u81 81) u91 91),(R (R (R Z945 u67 67) u81 81) u91 91)⟩,(R Z1820 u52 52),Z2630,Z3388⟩,⟨(R u7 Z1120 7),(R u7 Z1974 7),Z2768,Z3644⟩⟩,⟨⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z3868,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,(R (R Z1425 u90 90) u91 91),Z2239,Z2890⟩,⟨⟨(R u71 Z720 71),Z4113,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1639,Z2401,(R (R Z3260 u123 123) u125 125)⟩,⟨Z982,Z1846,Z2683,Z3472⟩,⟨(R u71 Z1156 71),Z2017,Z2791,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3774,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1204,Z2124,Z2815⟩,⟨⟨Z574,(R (R Z4024 u48 48) u112 112),Z574,Z574⟩,(R u93 Z1509 93),Z2287,Z3052⟩,⟨⟨(R u1 Z798 1),Z4133,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1733,(R u57 Z2503 57),Z3318⟩,⟨(R (R Z1025 u5 5) u29 29),(R Z1902 u69 69),(R Z2721 u61 61),Z3563⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3810,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2166 u105 105) u122 122),Z2838⟩,⟨⟨(R u6 Z647 6),Z4043,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1558 u29 29),Z2334,Z3178⟩,⟨⟨(R (R (R Z896 u66 66) u81 81) u90 90),Z4150,(R (R (R Z896 u66 66) u81 81) u90 90),(R (R (R Z896 u66 66) u81 81) u90 90)⟩,(R u97 Z1783 97),(R Z2590 u113 113),Z3353⟩,⟨(R u70 Z1093 70),(R u70 Z1946 70),Z2755,Z3610⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3839,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,(R u26 Z1390 26),(R (R Z2220 u105 105) u123 123),Z2858⟩,⟨⟨Z686,Z4101,Z686,Z686⟩,Z1618,(R Z2376 u112 112),Z3231⟩,⟨⟨Z952,Z4166,Z952,Z952⟩,Z1828,(R Z2643 u113 113),Z3417⟩,⟨(R u7 Z1127 7),(R u71 Z1988 71),Z2777,Z3656⟩⟩,⟨⟨⟨Z528,Z3876,Z528,Z528⟩,(R u93 (R u89 Z1460 89) 93),Z2253,Z2897⟩,⟨⟨(R u71 Z727 71),Z4117,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R (R u97 Z1687 97) u105 105) u113 113),Z2419,Z3291⟩,⟨Z986,Z1850,Z2687,Z3495⟩,⟨Z1172,Z2038,Z2796,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3780,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1213 u72 72),Z2135,Z2820⟩,⟨⟨Z578,Z4028,Z578,Z578⟩,(R u93 Z1517 93),(R Z2301 u61 61),(R (R (R Z3076 u52 52) u58 58) u59 59)⟩,⟨⟨(R Z814 u25 25),Z4138,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1751,Z2547,Z3323⟩,⟨(R (R Z1053 u69 69) u81 81),(R u6 Z1915 6),(R Z2726 u61 61),Z3569⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3818,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u27 (R u26 Z1378 26) 27),Z2177,Z2843⟩,⟨⟨(R u6 Z653 6),Z4047,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1569,Z2339,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u27 Z903 27),Z4154,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1797 u67 67),Z2607,Z3375⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),Z2759,Z3615⟩⟩,⟨⟨⟨Z478,Z3858,Z478,Z478⟩,Z1394,Z2225,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),(R (R Z4105 u48 48) u112 112),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1628,(R Z2381 u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z973 u52 52),Z1834,Z2675,Z3437⟩,⟨(R u71 Z1142 71),(R u71 Z1997 71),Z2782,Z3670⟩⟩,⟨⟨⟨Z552,Z3881,Z552,Z552⟩,(R u93 Z1468 93),Z2263,Z2901⟩,⟨⟨Z735,Z4121,Z735,Z735⟩,Z1707,Z2424,Z3297⟩,⟨Z991,Z1860,Z2691,Z3509⟩,⟨(R Z1184 u8 8),(R (R Z2061 u72 72) u112 112),Z2802,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z3746,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,Z1191,(R u57 Z2074 57),Z2808⟩,⟨⟨Z561,Z3886,Z561,Z561⟩,(R u26 Z1493 26),(R Z2271 u112 112),Z2907⟩,⟨⟨Z771,Z4126,Z771,Z771⟩,(R u97 Z1721 97),(R Z2431 u112 112),Z3308⟩,⟨Z998,(R u97 Z1883 97),Z2696,Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3787,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R Z2143 u58 58),Z2830⟩,⟨⟨(R u93 Z616 93),Z4036,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u27 Z1539 27),Z2317,Z3098⟩,⟨⟨Z858,(R (R Z4143 u48 48) u112 112),Z858,Z858⟩,(R (R Z1769 u3 3) u33 33),(R (R Z2565 u52 52) u58 58),Z3333⟩,⟨(R u6 Z1073 6),(R u6 Z1924 6),(R (R Z2747 u113 113) u125 125),Z3577⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3827,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u27 Z1383 27),(R Z2194 u59 59),Z2849⟩,⟨⟨(R u70 Z670 70),(R (R Z4094 u48 48) u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1587,Z2360,Z3204⟩,⟨⟨(R u27 Z916 27),Z4159,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1806,(R (R Z2619 u52 52) u59 59),Z3384⟩,⟨(R u7 Z1113 7),(R u7 Z1968 7),Z2765,Z3635⟩⟩,⟨⟨⟨(R u27 Z493 27),Z3863,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1422 u90 90) u91 91),Z2233,Z2887⟩,⟨⟨(R u7 Z706 7),Z4110,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1636,Z2396,Z3257⟩,⟨Z979,Z1840,Z2680,Z3469⟩,⟨(R u71 Z1152 71),(R u71 Z2004 71),Z2787,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3756,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1198,Z2117,Z2812⟩,⟨⟨Z567,Z4021,Z567,Z567⟩,(R u26 Z1499 26),Z2276,Z2911⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4130,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,(R u97 Z1727 97),(R u57 Z2493 57),(R Z3315 u112 112)⟩,⟨Z1002,(R u97 Z1890 97),Z2700,Z3548⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3803,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2161,Z2835⟩,⟨⟨(R u6 Z638 6),(R (R Z4040 u48 48) u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1544,(R (R Z2327 u105 105) u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z884,Z4147,Z884,Z884⟩,Z1777,Z2583,Z3341⟩,⟨(R u70 Z1086 70),(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125),Z3599⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3833,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u26 Z1387 26),Z2214,Z2855⟩,⟨⟨(R u70 Z677 70),Z4098,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1611 u64 64),Z2365,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R (R Z948 u67 67) u81 81) u91 91),Z4163,(R (R (R Z948 u67 67) u81 81) u91 91),(R (R (R Z948 u67 67) u81 81) u91 91)⟩,(R Z1823 u52 52),Z2639,Z3390⟩,⟨(R u7 Z1122 7),(R u7 Z1976 7),Z2770,Z3645⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z3873,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,(R u93 (R u89 Z1455 89) 93),Z2243,Z2893⟩,⟨⟨(R u71 Z721 71),Z4114,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u97 (R u65 Z1670 65) 97),(R Z2404 u48 48),(R Z3261 u125 125)⟩,⟨Z983,Z1847,Z2684,Z3479⟩,⟨Z1158,Z2023,Z2792,Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3775,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1207,Z2126,Z2817⟩,⟨⟨Z575,Z4025,Z575,Z575⟩,(R u93 Z1510 93),(R Z2297 u61 61),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4134,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1736,(R u57 Z2506 57),Z3319⟩,⟨(R u93 Z1032 93),Z1905,(R Z2722 u61 61),Z3564⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3813,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1375,(R (R Z2167 u105 105) u122 122),Z2839⟩,⟨⟨(R u6 Z648 6),Z4044,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u93 Z1562 93),Z2335,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z898,Z4151,Z898,Z898⟩,(R u97 Z1784 97),(R (R Z2591 u113 113) u122 122),Z3355⟩,⟨(R u70 Z1095 70),(R u70 Z1947 70),Z2756,Z3611⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3840,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,(R u26 Z1391 26),(R Z2221 u123 123),Z2859⟩,⟨⟨(R u7 Z691 7),Z4102,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1622,(R Z2377 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z953,Z4167,Z953,Z953⟩,Z1830,(R (R Z2644 u113 113) u123 123),Z3424⟩,⟨(R u7 Z1129 7),(R u71 Z1991 71),Z2778,Z3661⟩⟩,⟨⟨⟨Z529,Z3877,Z529,Z529⟩,(R u93 Z1462 93),Z2257,Z2898⟩,⟨⟨(R u71 Z729 71),Z4118,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1693,Z2420,Z3292⟩,⟨Z987,Z1851,Z2688,Z3498⟩,⟨Z1176,Z2043,Z2797,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3782,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1214 u72 72),(R Z2138 u58 58),Z2821⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,Z1522,(R Z2302 u61 61),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨⟨Z845,Z4139,Z845,Z845⟩,Z1752,Z2548,Z3325⟩,⟨Z1057,(R u6 Z1918 6),Z2729,Z3570⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3823,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u27 (R u26 Z1379 26) 27),Z2181,Z2844⟩,⟨⟨(R u70 Z661 70),Z4090,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1570,Z2346,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z905,Z4155,Z905,Z905⟩,Z1799,Z2610,Z3376⟩,⟨(R u70 Z1102 70),Z1952,Z2760,Z3616⟩⟩,⟨⟨⟨(R u27 Z480 27),Z3859,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1418,Z2226,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4106,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1631,Z2382,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z975 u52 52),Z1835,Z2676,Z3441⟩,⟨(R u71 Z1144 71),(R u71 Z1999 71),Z2783,Z3689⟩⟩,⟨⟨⟨Z553,Z3882,Z553,Z553⟩,(R u93 (R u89 Z1471 89) 93),Z2264,Z2902⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4122,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1710,Z2425,Z3299⟩,⟨Z992,Z1866,Z2692,Z3510⟩,⟨(R Z1186 u8 8),(R (R Z2062 u72 72) u112 112),Z2803,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3749,Z141,Z141⟩,Z1193,(R u57 Z2076 57),Z2809⟩,⟨⟨Z562,Z4015,Z562,Z562⟩,(R u26 Z1494 26),(R Z2272 u112 112),Z2908⟩,⟨⟨Z777,Z4127,Z777,Z777⟩,(R u97 Z1722 97),(R Z2432 u112 112),(R Z3311 u112 112)⟩,⟨Z999,(R u97 Z1884 97),Z2697,Z3524⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3789,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2154,Z2832⟩,⟨⟨(R u93 Z622 93),Z4037,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u27 Z1540 27),(R (R Z2323 u105 105) u125 125),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u26 Z860 26),(R (R Z4144 u48 48) u112 112),(R u26 Z860 26),(R u26 Z860 26)⟩,(R u97 Z1773 97),(R Z2566 u58 58),Z3335⟩,⟨(R u6 Z1074 6),(R u6 Z1925 6),(R (R Z2748 u113 113) u125 125),Z3578⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3828,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u27 Z1384 27),(R Z2195 u59 59),Z2850⟩,⟨⟨(R u70 Z673 70),Z4095,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1589,Z2361,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z921 u3 3),Z4160,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1812,(R Z2620 u59 59),Z3385⟩,⟨(R u7 Z1116 7),(R u7 Z1971 7),Z2766,Z3641⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3864,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1423 u90 90) u91 91),Z2237,Z2888⟩,⟨⟨(R u71 Z714 71),Z4111,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1637,Z2398,(R (R Z3258 u123 123) u125 125)⟩,⟨Z980,Z1841,Z2681,Z3470⟩,⟨(R u71 Z1153 71),Z2005,Z2788,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3757,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1200,Z2121,Z2813⟩,⟨⟨Z568,Z4022,Z568,Z568⟩,(R u26 Z1500 26),Z2278,(R u57 Z2926 57)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4131,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1730,(R u57 Z2497 57),(R Z3316 u112 112)⟩,⟨Z1003,Z1892,Z2712,Z3550⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3805,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R Z2164 u105 105) u122 122),Z2836⟩,⟨⟨(R u6 Z641 6),Z4041,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1552 27),(R (R Z2328 u105 105) u125 125),(R Z3103 u123 123)⟩,⟨⟨(R (R (R Z892 u66 66) u81 81) u90 90),Z4148,(R (R (R Z892 u66 66) u81 81) u90 90),(R (R (R Z892 u66 66) u81 81) u90 90)⟩,Z1778,(R (R Z2588 u113 113) u122 122),Z3351⟩,⟨(R u70 Z1089 70),(R u70 Z1941 70),Z2753,Z3602⟩⟩,⟨⟨⟨Z460,Z3835,Z460,Z460⟩,(R u26 Z1388 26),(R (R Z2217 u105 105) u123 123),Z2856⟩,⟨⟨(R u70 Z679 70),Z4099,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1612 u64 64),Z2372,(R Z3210 u122 122)⟩,⟨⟨(R (R (R Z950 u67 67) u81 81) u91 91),Z4164,(R (R (R Z950 u67 67) u81 81) u91 91),(R (R (R Z950 u67 67) u81 81) u91 91)⟩,(R Z1824 u52 52),(R (R Z2641 u113 113) u123 123),Z3412⟩,⟨(R u7 Z1124 7),(R u7 Z1977 7),Z2771,Z3651⟩⟩,⟨⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z3874,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,(R u93 Z1457 93),Z2251,Z2894⟩,⟨⟨(R u71 Z723 71),(R (R Z4115 u48 48) u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u97 (R u65 Z1673 65) 97),(R Z2406 u48 48),(R Z3262 u123 123)⟩,⟨Z984,Z1848,Z2685,Z3488⟩,⟨Z1163,(R (R Z2033 u8 8) u48 48),Z2793,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3776,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1210 u72 72),Z2130,Z2818⟩,⟨⟨Z576,Z4026,Z576,Z576⟩,(R u93 Z1511 93),(R Z2299 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4136,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1745 u66 66),(R Z2511 u33 33),Z3320⟩,⟨(R u93 Z1039 93),(R u6 Z1912 6),(R Z2724 u61 61),Z3566⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3816,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u27 (R u26 Z1376 26) 27),(R (R Z2168 u105 105) u122 122),Z2840⟩,⟨⟨(R u6 Z650 6),Z4045,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u93 Z1563 93),Z2336,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u27 Z900 27),Z4152,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u97 Z1786 97),(R (R Z2592 u113 113) u122 122),Z3372⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),Z2757,Z3613⟩⟩,⟨⟨⟨Z474,Z3841,Z474,Z474⟩,Z1392,(R (R Z2222 u105 105) u123 123),Z2862⟩,⟨⟨(R u7 Z694 7),Z4103,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1624,(R Z2378 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z957,Z1832,(R (R Z2646 u113 113) u123 123),Z3425⟩,⟨(R u7 Z1130 7),(R u71 Z1993 71),Z2780,Z3663⟩⟩,⟨⟨⟨Z531,Z3879,Z531,Z531⟩,(R u93 (R u89 Z1465 89) 93),Z2258,Z2899⟩,⟨⟨(R u71 Z730 71),Z4119,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1704,Z2421,Z3294⟩,⟨Z988,Z1852,Z2689,Z3500⟩,⟨Z1178,Z2049,Z2800,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3783,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u26 Z1286 26),(R Z2140 u58 58),Z2823⟩,⟨⟨Z580,Z4030,Z580,Z580⟩,Z1523,Z2304,Z3095⟩,⟨⟨(R u26 Z847 26),(R (R Z4140 u48 48) u112 112),(R u26 Z847 26),(R u26 Z847 26)⟩,Z1754,Z2551,Z3327⟩,⟨(R u6 Z1063 6),(R u6 Z1920 6),Z2730,Z3572⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3824,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u27 Z1380 27),Z2185,Z2845⟩,⟨⟨(R u70 Z664 70),Z4091,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u93 Z1575 93),Z2348,Z3198⟩,⟨⟨(R u27 Z907 27),Z4156,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1800,(R (R Z2615 u52 52) u59 59),Z3378⟩,⟨(R u70 Z1103 70),Z1958,Z2761,Z3619⟩⟩,⟨⟨⟨(R u27 Z484 27),Z3860,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1419,Z2227,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4107,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1632,Z2393,Z3245⟩,⟨(R Z976 u52 52),Z1836,Z2677,Z3443⟩,⟨(R u71 Z1146 71),(R u71 Z2000 71),Z2784,Z3690⟩⟩,⟨⟨⟨Z554,Z3883,Z554,Z554⟩,(R (R u93 Z1478 93) u125 125),Z2265,Z2903⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z4123,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,(R (R Z1715 u2 2) u33 33),Z2427,Z3301⟩,⟨Z993,(R (R Z1874 u5 5) u33 33),Z2693,Z3512⟩,⟨(R Z1187 u8 8),(R (R Z2063 u72 72) u112 112),Z2805,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3750,Z161,Z161⟩,Z1194,(R u57 Z2080 57),Z2810⟩,⟨⟨Z563,Z4019,Z563,Z563⟩,Z1496,(R Z2274 u112 112),Z2909⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4128,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R u97 Z1724 97),(R Z2433 u112 112),(R Z3313 u112 112)⟩,⟨Z1000,Z1886,Z2698,Z3545⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3792,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2156,Z2833⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4038,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u27 Z1541 27),(R Z2324 u105 105),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u26 Z863 26),(R (R Z4145 u48 48) u112 112),(R u26 Z863 26),(R u26 Z863 26)⟩,(R u97 Z1774 97),(R (R Z2567 u52 52) u58 58),Z3337⟩,⟨(R u6 Z1076 6),(R u70 Z1935 70),(R Z2750 u125 125),Z3579⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3829,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u27 Z1385 27),(R Z2196 u59 59),Z2853⟩,⟨⟨(R u70 Z674 70),Z4096,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1609 u64 64),Z2362,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z931,Z4161,Z931,Z931⟩,Z1817,Z2626,Z3386⟩,⟨(R u7 Z1118 7),(R u7 Z1973 7),Z2767,Z3642⟩⟩,⟨⟨⟨Z507,Z3866,Z507,Z507⟩,(R (R Z1424 u90 90) u91 91),Z2238,Z2889⟩,⟨⟨(R u71 Z717 71),Z4112,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1638,Z2399,(R (R Z3259 u123 123) u125 125)⟩,⟨Z981,Z1842,Z2682,Z3471⟩,⟨(R u71 Z1155 71),Z2011,Z2790,Z3710⟩⟩⟩,⟨⟨⟨⟨Z187,Z3763,Z187,Z187⟩,Z1202,Z2122,Z2814⟩,⟨⟨Z569,Z4023,Z569,Z569⟩,(R Z1505 u29 29),Z2281,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z795 1),(R (R Z4132 u48 48) u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1731,(R u57 Z2499 57),Z3317⟩,⟨Z1004,(R u97 Z1895 97),Z2713,Z3551⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3806,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R Z2165 u105 105),Z2837⟩,⟨⟨(R u6 Z644 6),Z4042,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1553 27),Z2329,Z3158⟩,⟨⟨(R (R (R Z895 u66 66) u81 81) u90 90),Z4149,(R (R (R Z895 u66 66) u81 81) u90 90),(R (R (R Z895 u66 66) u81 81) u90 90)⟩,Z1780,(R (R Z2589 u113 113) u122 122),Z3352⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),Z2754,Z3603⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3837,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,(R u26 Z1389 26),(R (R Z2219 u105 105) u123 123),Z2857⟩,⟨⟨Z682,Z4100,Z682,Z682⟩,(R Z1613 u64 64),Z2374,Z3211⟩,⟨⟨Z951,Z4165,Z951,Z951⟩,(R Z1825 u52 52),(R (R Z2642 u113 113) u123 123),Z3415⟩,⟨(R u7 Z1126 7),(R u7 Z1978 7),Z2776,Z3654⟩⟩,⟨⟨⟨Z527,Z3875,Z527,Z527⟩,(R u93 (R u89 Z1459 89) 93),Z2252,Z2896⟩,⟨⟨(R u71 Z726 71),Z4116,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u97 (R u65 Z1679 65) 97),(R Z2407 u48 48),(R (R Z3263 u123 123) u125 125)⟩,⟨Z985,Z1849,Z2686,Z3491⟩,⟨Z1170,(R (R Z2035 u8 8) u48 48),Z2794,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3778,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1212 u72 72),Z2132,Z2819⟩,⟨⟨Z577,Z4027,Z577,Z577⟩,(R u93 Z1516 93),(R Z2300 u61 61),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4137,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1746,Z2541,Z3321⟩,⟨(R u93 Z1045 93),(R u6 Z1914 6),(R Z2725 u61 61),Z3568⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3817,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u27 (R u26 Z1377 26) 27),Z2170,Z2841⟩,⟨⟨(R u6 Z651 6),Z4046,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u93 Z1564 93),Z2337,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z902,Z4153,Z902,Z902⟩,Z1789,Z2594,Z3373⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),Z2758,Z3614⟩⟩,⟨⟨⟨(R u27 Z477 27),Z3854,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1393,Z2223,Z2863⟩,⟨⟨(R u7 Z695 7),Z4104,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1626,(R Z2379 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z963,Z1833,Z2674,Z3432⟩,⟨(R u71 Z1139 71),(R u71 Z1994 71),Z2781,Z3665⟩⟩,⟨⟨⟨Z550,Z3880,Z550,Z550⟩,(R u93 (R u89 Z1466 89) 93),Z2259,Z2900⟩,⟨⟨(R u71 Z732 71),Z4120,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1705,Z2422,Z3295⟩,⟨Z990,Z1854,Z2690,Z3505⟩,⟨Z1181,(R (R Z2059 u72 72) u112 112),Z2801,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3784,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u26 (R Z1290 u25 25) 26),(R Z2141 u58 58),Z2824⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4031,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R Z1533 u90 90),Z2306,Z3096⟩,⟨⟨(R u26 Z854 26),(R (R Z4141 u48 48) u112 112),(R u26 Z854 26),(R u26 Z854 26)⟩,Z1763,(R (R Z2562 u52 52) u58 58),Z3328⟩,⟨(R u6 Z1069 6),(R u6 Z1921 6),Z2736,Z3574⟩⟩,⟨⟨⟨Z421,Z3825,Z421,Z421⟩,(R u27 Z1381 27),(R Z2191 u59 59),Z2846⟩,⟨⟨(R u70 Z667 70),Z4092,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u93 Z1576 93),(R Z2351 u48 48),Z3199⟩,⟨⟨Z911,Z4157,Z911,Z911⟩,Z1803,(R (R Z2616 u52 52) u59 59),Z3380⟩,⟨Z1105,(R u7 Z1965 7),Z2762,Z3620⟩⟩,⟨⟨⟨(R u27 Z486 27),Z3861,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1420,Z2231,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4108,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1634,Z2394,Z3246⟩,⟨(R Z977 u52 52),Z1837,Z2678,Z3445⟩,⟨(R u71 Z1148 71),(R u71 Z2002 71),Z2785,Z3694⟩⟩,⟨⟨⟨Z555,Z3884,Z555,Z555⟩,Z1481,Z2269,Z2904⟩,⟨⟨Z766,(R (R Z4124 u48 48) u112 112),Z766,Z766⟩,(R (R Z1716 u2 2) u33 33),(R Z2429 u112 112),Z3303⟩,⟨Z995,(R (R Z1875 u5 5) u33 33),Z2694,Z3515⟩,⟨(R Z1189 u8 8),(R u57 Z2067 57),Z2806,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314365 ok2314365)
