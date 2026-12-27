import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1864535 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10200743941) (lf 286739) (lf 286739)) (lf 11611234467) (lf 118211393151171) (lf 128108474179749)) (node (node (lf 1234000593027235859) (lf 105563317338136) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550824083) (lf 62128917192783) (lf 9298240007367613317292)) (node (node (lf 1269787) (lf 119859653066816) (lf 1269787) (lf 1269787)) (lf 1414164371881811994) (lf 66526426865737) (lf 139104060407996)) (node (lf 11208532131) (lf 105015911309471) (lf 139103053717661) (lf 3424565))) (node (node (node (lf 565253) (lf 15301910628) (lf 565253) (lf 565253)) (lf 11611234469) (lf 128106595131529) (lf 62129454227497)) (node (node (lf 46732801155093) (lf 116559507521576) (lf 46732801155093) (lf 46732801155093)) (lf 828761849185206420) (lf 8855446076609906933904) (lf 141303419363561)) (node (node (lf 981886983952629915) (lf 117661971955796) (lf 981886983952629915) (lf 981886983952629915)) (lf 1548349) (lf 136903762026649) (lf 3219847)) (node (lf 55528894341157) (lf 141300197728433) (lf 69825364451407) (lf 3408201))) (node (node (node (lf 7379454313395251101828) (lf 12483354682) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 6241787981) (lf 16040878251)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 31339772813353) (lf 12544200349672429617172) (lf 15168323762)) (node (node (lf 14832607389) (lf 123159932829786) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 999920078253867210) (lf 3162383)) (node (lf 1368103) (lf 8338874188302428700867) (lf 12986944728738600517664) (lf 3391835))) (node (node (node (lf 1695879) (lf 10201735192) (lf 1695879) (lf 1695879)) (lf 132504104607919) (lf 5302214727) (lf 16175177957)) (node (node (lf 31337759301641) (lf 136351656640566) (lf 31337759301641) (lf 31337759301641)) (lf 101717107875993) (lf 122609976631447) (lf 140754200232120)) (node (node (lf 35736342749213) (lf 16643981414) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244535) (lf 105180088500219139439820828) (lf 3244315)) (node (lf 101716168335525) (lf 125908377182403) (lf 15369789635) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 12080021509) (lf 1335429) (lf 1335429)) (lf 12550791339) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 14161191059) (lf 119856968712216) (lf 14161191059) (lf 14161191059)) (lf 1387141674337476644) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 50031738707987) (lf 131954281152576) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 119311441764553) (lf 141304224751841)) (node (lf 11476983971) (lf 864796144030826654) (lf 9298167940976811278492) (lf 3359035))) (node (node (node (lf 1613957) (lf 16107217008) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 117108257235091) (lf 125355600674856) (lf 117108257235091) (lf 117108257235091)) (lf 101717107957911) (lf 14295916739) (lf 132507057856721)) (node (node (lf 6241361947) (lf 14227914836) (lf 6241361947) (lf 6241361947)) (lf 68723570860077) (lf 8265118743802991411352) (lf 3449251)) (node (lf 125905424130211) (lf 9445602264933595480224) (lf 123710025195679) (lf 3162443))) (node (node (node (lf 9887797121271134814212) (lf 14362402902) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 13758980293) (lf 130857723052202)) (node (node (lf 100615985504407) (lf 138550545711156) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542185) (lf 121510599237781) (lf 1040471)) (node (node (lf 6375596055) (lf 138553095848026) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 990912328639266970) (lf 3358995)) (node (lf 100616656707747) (lf 46734412128323) (lf 141302345490653) (lf 3408225))) (node (node (node (lf 927837191354318982) (lf 13422362641) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 14027448519) (lf 16980484325)) (node (node (lf 84628054252200188107210760) (lf 109963645616186) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288703129) (lf 972895731106496662) (lf 2072701)) (node (node (lf 53328528777241) (lf 16107159664) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211759) (lf 123709890977949) (lf 3309861)) (node (lf 101716168319113) (lf 125908377247941) (lf 1876069) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 12885426181) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 99135754527527676485861384) (lf 1908841)) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (lf 11363464596172608667668) (lf 132505178595529) (lf 16175194287)) (node (node (lf 102814874558611) (lf 117661166649416) (lf 102814874558611) (lf 102814874558611)) (lf 105015911276699) (lf 123709622509721) (lf 141304224555201)) (node (lf 8338730055520019054755) (lf 11806208975238779502624) (lf 53332690034775) (lf 3375425))) (node (node (node (lf 1237127) (lf 1089662) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 14698520779) (lf 136905372803273)) (node (node (lf 99516339658901) (lf 11275321384) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 14430134419) (lf 9445818464107210014896)) (node (node (lf 10537361557) (lf 119861129461846) (lf 10537361557) (lf 10537361557)) (lf 68723839311917) (lf 1558297154291458074) (lf 3383707)) (node (lf 125905692598437) (lf 13356277955) (lf 122610245099679) (lf 3342673))) (node (node (node (lf 918828892453732484) (lf 835591) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688745) (lf 14832771277) (lf 68727060930661)) (node (node (lf 118208171532435) (lf 109963377180726) (lf 118208171532435) (lf 118208171532435)) (lf 35737953443865) (lf 990910679573217428) (lf 712759)) (node (node (lf 14966595743) (lf 131956428636256) (lf 14966595743) (lf 14966595743)) (lf 139101174472877) (lf 68725987057755) (lf 3211543)) (node (lf 819747502366670982) (lf 55531042054213) (lf 141302345474257) (lf 3514795))) (node (node (node (lf 663569) (lf 835601) (lf 663569) (lf 663569)) (lf 12282405043) (lf 14966972619) (lf 16980484269)) (node (node (lf 101715094462601) (lf 125356808634426) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280857) (lf 53332287348821) (lf 208915598639164)) (node (lf 123705863954585) (lf 69823216705567) (lf 139103053766861) (lf 3506473)) (node (lf 6789194545579406164104) (lf 8412670172895966150788) (lf 1603338648727093284) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 14362386518) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 128107668906183) (lf 62129454243913)) (node (node (lf 29138736029715) (lf 100066832859176) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 132506252353737) (lf 13577312605488510992464)) (node (node (lf 120409073901723) (lf 13422608456) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221082) (lf 123709622493385) (lf 1157563658807279808)) (node (lf 55528894275619) (lf 141300197744829) (lf 69825498701911) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 11275395112) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 981897982156300482) (lf 16040960171)) (node (node (lf 6641530511650192507012) (lf 109963242962996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552431766) (lf 1531274456747122756) (lf 9445818463007429755056)) (node (node (lf 12684894365) (lf 131955757547606) (lf 12684894365) (lf 12684894365)) (lf 106115557187765) (lf 122610379350219) (lf 3244301)) (node (lf 8412490009117514285188) (lf 13624729795) (lf 1008928926440472734) (lf 3473749))) (node (node (node (lf 385055) (lf 16912539772) (lf 385055) (lf 385055)) (lf 62126769446953) (lf 15906611405) (lf 68727060930605)) (node (node (lf 7895918115861830975622) (lf 123157516910646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 1761367) (lf 141303956054201)) (node (node (lf 12819095703) (lf 131956697071716) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 53332555767837) (lf 3473689)) (node (lf 89464347826477860678582308) (lf 117111478853827) (lf 9445746397716005126304) (lf 3457381))) (node (node (node (lf 1712273) (lf 92369177608216) (lf 1712273) (lf 1712273)) (lf 12550856883) (lf 16040845519) (lf 139104396091597)) (node (node (lf 7969714099905612644488) (lf 12483280954) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7084382990303170461848) (lf 53332287348761) (lf 139104127525053)) (node (lf 8264866511433774596240) (lf 106115691405471) (lf 123709890928797) (lf 3178801)) (node (lf 1342097980676988962) (lf 47834058006599) (lf 128108474425509) (lf 3506557))))) (node (node (node (node (node (lf 548883) (lf 10201636888) (lf 548883) (lf 548883)) (lf 12550774955) (lf 927851487757353094) (lf 130307497435301)) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 53331750395977) (lf 1957999)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 11584834534455803985946) (lf 48933972287513) (lf 1153060608667254972)) (node (lf 11476967587) (lf 864796144299327662) (lf 9298167940976811344076) (lf 3473717))) (node (node (node (lf 1122437) (lf 835589) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 8855446076609772716176) (lf 132507192074417)) (node (node (lf 981886983818403986) (lf 119860995244116) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738222026805) (lf 136904298930377) (lf 3227907)) (node (lf 88255274378863047984037892) (lf 7121298999747529801888) (lf 69825364451359) (lf 3424585))) (node (node (node (lf 237585) (lf 13422362631) (lf 237585) (lf 237585)) (lf 11745452199) (lf 6241755205) (lf 15235375275)) (node (node (lf 84023517546408279781031942) (lf 125356405981236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 31339772813337) (lf 119311307530437) (lf 1040505)) (node (node (lf 1302559) (lf 125358956118106) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 8191345281055680184474) (lf 3211535)) (node (lf 56627600613411) (lf 1613893) (lf 12986944728738600452128) (lf 3440987))) (node (node (node (lf 1433759) (lf 12080021521) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 6375989319) (lf 16980517101)) (node (node (lf 31338296188937) (lf 138550679928886) (lf 31338296188937) (lf 31338296188937)) (lf 136901614297257) (lf 122609976533143) (lf 136904768684216)) (node (node (lf 53328528793625) (lf 16912449638) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244527) (lf 123709890978005) (lf 3277083)) (node (lf 128104447402149) (lf 117111747322053) (lf 15369789603) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 12080685108) (lf 1597573) (lf 1597573)) (lf 12550758563) (lf 99135754527527676485877828) (lf 1062975421309026468)) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476628) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 10404224882845128286226) (lf 138551351017536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648923) (lf 136903762043093) (lf 141304224751809)) (node (lf 15235080355) (lf 1581121) (lf 9298154428528259072156) (lf 3391803))) (node (node (node (lf 73735) (lf 16644087928) (lf 73735) (lf 73735)) (lf 15906250925) (lf 1663051) (lf 136904835899593)) (node (node (lf 99516339626131) (lf 11275124776) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091735) (lf 14295916691) (lf 132507057856689)) (node (node (lf 4093911069) (lf 131955623329876) (lf 4093911069) (lf 4093911069)) (lf 35738221977645) (lf 1794139) (lf 3482023)) (node (lf 125905692565667) (lf 9445602264933327044768) (lf 123710025162959) (lf 3342667))) (node (node (node (lf 1417373) (lf 14630469639) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 14832738507) (lf 129757540335786)) (node (node (lf 118208171548823) (lf 12080627764) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 119311307415701) (lf 1040439)) (node (node (lf 10805829787) (lf 14630764634) (lf 10805829787) (lf 10805829787)) (lf 106115557138605) (lf 999919527894007962) (lf 3522835)) (node (lf 100617059377319) (lf 55531042021443) (lf 141302345490649) (lf 3440993))) (node (node (node (lf 139273) (lf 14227767313) (lf 139273) (lf 139273)) (lf 8855301943827497320592) (lf 14966989007) (lf 15906676941)) (node (node (lf 84628054252200188107194376) (lf 116560715481146) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184565) (lf 999917878962077846) (lf 68726792364093)) (node (node (lf 53330676293661) (lf 138555109113976) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956087) (lf 121510733455565) (lf 3408169)) (node (lf 128105521160357) (lf 7822338331541218279556) (lf 59930162274341) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 13422362629) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 114912455614661) (lf 62129454243941)) (node (node (lf 14161240211) (lf 138548666662936) (lf 14161240211) (lf 14161240211)) (lf 101716973740197) (lf 132506252353743) (lf 131957436039342)) (node (node (lf 120407060603027) (lf 119860189937736) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 136903762043081) (lf 141303956250849)) (node (lf 1351717) (lf 11806208975238511067168) (lf 53332690034767) (lf 3408193))) (node (node (node (lf 1368199) (lf 139271) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 13893198019) (lf 136905372803241)) (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552530086) (lf 14698569923) (lf 8892402629997261095088)) (node (node (lf 12684861595) (lf 123159664394326) (lf 12684861595) (lf 12684861595)) (lf 68723839311901) (lf 12765570287955624935450) (lf 3227913)) (node (lf 125906229469349) (lf 13624713411) (lf 1008928926708973774) (lf 3375445))) (node (node (node (lf 253969) (lf 1106022) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 15906513101) (lf 62129722662989)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 972894631594852500) (lf 2039929)) (node (node (lf 10671579287) (lf 138553498501216) (lf 10671579287) (lf 10671579287)) (lf 139101174472861) (lf 68725718605909) (lf 3277079)) (node (lf 819750800968704134) (lf 55531042086981) (lf 9445746397716005191888) (lf 3539297))) (node (node (node (lf 1187977) (lf 1187942) (lf 1187977) (lf 1187977)) (lf 12550840499) (lf 16040714443) (lf 139104396091621)) (node (node (lf 101715094446217) (lf 12483084346) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184553) (lf 48934106603593) (lf 141304224653533)) (node (lf 106113677893785) (lf 96114251527134608588390430) (lf 139103053766813) (lf 3522857)) (node (lf 8560118005452542083208) (lf 8412670172896167501956) (lf 13134568226422339960868) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 14630469637) (lf 73733) (lf 73733)) (lf 7315234853) (lf 128106595147913) (lf 62129454243881)) (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 103915996881045) (lf 8265082710607389065360) (lf 13577312605488510992432)) (node (node (lf 120409073868947) (lf 131954818023496) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 136904298930389) (lf 1157561459784024256)) (node (lf 29140078370853) (lf 141300197744801) (lf 69825498701903) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 12080021511) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702699) (lf 5436448843) (lf 15906660523)) (node (node (lf 7822122132367603810436) (lf 116560312827956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855784546461073558) (lf 1531274456747122708) (lf 1859795)) (node (node (lf 14832378013) (lf 136353804124246) (lf 14832378013) (lf 14832378013)) (lf 106115557187757) (lf 122610379350171) (lf 3260685)) (node (lf 8412526037914533249156) (lf 14161600707) (lf 1843297) (lf 3490133))) (node (node (node (lf 9961593105864873607174) (lf 1032199) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91880723694654925561987088) (lf 8707854109071898132676) (lf 68726792429645)) (node (node (lf 7896026205551489900678) (lf 125356540198966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719529) (lf 119311441748119) (lf 136904835801273)) (node (node (lf 14966579351) (lf 138553766936676) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 68725987057741) (lf 3490073)) (node (lf 89464347826474012186542088) (lf 125907571876035) (lf 9445746397715736690848) (lf 3539301))) (node (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (lf 12282388643) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 109964048269376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 48934106505241) (lf 140754468831452)) (node (lf 8265006124671624773776) (lf 106115691372719) (lf 139103322218701) (lf 3211569)) (node (lf 102816082665643) (lf 56630151028807) (lf 130307497681093) (lf 3539325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274616837) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 963880284776317062) (lf 1062977070778040516)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 50029859676187) (lf 125357211287616) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272302936090) (lf 53332287234073) (lf 1720444884026638398)) (node (lf 12013838499) (lf 864796144299327646) (lf 8265136760400524181660) (lf 3506485))) (node (node (node (lf 1220741) (lf 1089638) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 83418980732527781374738436) (lf 119858042454056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163456660) (lf 14430150867) (lf 141303419363505)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 136904298930329) (lf 3326211)) (node (lf 95119098552483) (lf 9445602264933595545776) (lf 123710025195735) (lf 3457353))) (node (node (node (lf 368657) (lf 13422878792) (lf 368657) (lf 368657)) (lf 12819226795) (lf 7315628109) (lf 130857723248842)) (node (node (lf 100615582834835) (lf 12080431156) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 117112149942421) (lf 991335)) (node (node (lf 4228128799) (lf 14630568026) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 999920078253867162) (lf 3244303)) (node (lf 56628540153895) (lf 46734143692867) (lf 12986944728738332016672) (lf 3277149))) (node (node (node (lf 1695903) (lf 12080783412) (lf 1695903) (lf 1695903)) (lf 132504104607913) (lf 7449862223) (lf 16175177933)) (node (node (lf 84628054252200188107210772) (lf 12214845494) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297241) (lf 999917878962176198) (lf 1153058409375531192)) (node (node (lf 53330676293663) (lf 1032294) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 123709890977997) (lf 3440925)) (node (lf 128104447402121) (lf 125907840344261) (lf 1859779) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 12214902838) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 99135754527523827993837576) (lf 1062977070777794724)) (node (node (lf 12013723795) (lf 125354526933016) (lf 12013723795) (lf 12013723795)) (lf 1387139475112755220) (lf 132505178595533) (lf 69826572574767)) (node (node (lf 10404368998033204142098) (lf 12885934144) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 119311441764505) (lf 141304224686305)) (node (lf 12013887651) (lf 11806208975238779568176) (lf 9298167940976408625308) (lf 3211583))) (node (node (node (lf 188423) (lf 16912523388) (lf 188423) (lf 188423)) (lf 12684992677) (lf 1486230763086635074) (lf 136904835899561)) (node (node (lf 117108525670547) (lf 131952670539816) (lf 117108525670547) (lf 117108525670547)) (lf 101717107859607) (lf 14698602707) (lf 141303419314385)) (node (node (lf 85837127663781805736280084) (lf 138552693194836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 52233044189211) (lf 3514795)) (node (lf 125906229436579) (lf 9445602263833815416992) (lf 123710025162911) (lf 3178833))) (node (node (node (lf 1679517) (lf 15033491552) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 15906480331) (lf 130857051963562)) (node (node (lf 118209782161559) (lf 102266795671606) (lf 118209782161559) (lf 118209782161559)) (lf 31339638497305) (lf 121510330671253) (lf 843863)) (node (node (lf 10805829783) (lf 125359358771296) (lf 10805829783) (lf 10805829783)) (lf 106115557138589) (lf 1810525) (lf 3227925)) (node (lf 100617059360931) (lf 46734412161093) (lf 141302345490593) (lf 3473761))) (node (node (node (lf 270353) (lf 14630469649) (lf 270353) (lf 270353)) (lf 8855301943827497287824) (lf 16040730831) (lf 15906676909)) (node (node (lf 101715094462613) (lf 119859250413626) (lf 101715094462613) (lf 101715094462613)) (lf 101716973658265) (lf 999917328870719638) (lf 208915598770268)) (node (node (lf 53330676293657) (lf 16644030584) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705591) (lf 139103053766869) (lf 3424553)) (node (lf 128104447385737) (lf 8412634141899923931268) (lf 1603340847951945796) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 13422862408) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 128106595147973) (lf 57731273498697)) (node (node (lf 7748434236364146507923) (lf 10201579544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740181) (lf 132505178579145) (lf 1974385)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 119311441666201) (lf 141303956250817)) (node (lf 29139809902627) (lf 11806208974138999439392) (lf 69825498701915) (lf 3440961))) (node (node (node (lf 1630343) (lf 10200743943) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 14698537163) (lf 136904835670185)) (node (node (lf 117110136316053) (lf 102266661453876) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552530070) (lf 14698569875) (lf 9445818464107209818288)) (node (node (lf 14832345243) (lf 125358687682646) (lf 14832345243) (lf 14832345243)) (lf 68723570810925) (lf 1558296054712582170) (lf 3178765)) (node (lf 125906229502117) (lf 14161584323) (lf 1008928926708973726) (lf 3391829))) (node (node (node (lf 385041) (lf 16107233392) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 14832738501) (lf 62129722662957)) (node (node (lf 118209782210711) (lf 117659958689846) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 990909030104334484) (lf 141303956185305)) (node (node (lf 12819095707) (lf 15033417824) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 53332555767885) (lf 3408153)) (node (lf 819750800901554310) (lf 97926681079912863791333380) (lf 8302034753247350751392) (lf 3391845))) (node (node (node (lf 1319057) (lf 1032209) (lf 1319057) (lf 1319057)) (lf 12148170915) (lf 14966972615) (lf 132507057823949)) (node (node (lf 119307280490633) (lf 131953878499386) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184537) (lf 48934106603545) (lf 141304224653501)) (node (lf 123705863938201) (lf 106115691405495) (lf 123709890928845) (lf 3162411)) (node (lf 8560118009301034123400) (lf 1630279) (lf 130307766132963) (lf 3441021)))) (node (node (node (node (lf 172037) (lf 15033475168) (lf 172037) (lf 172037)) (lf 7315365933) (lf 128107132035269) (lf 57731273269289)) (node (node (lf 46732801122323) (lf 105564391079976) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571364) (lf 8855378520966094717072) (lf 13577312605488242360368)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 846779546229620890) (lf 136903762026697) (lf 3162371)) (node (lf 55528357437477) (lf 106115557171377) (lf 69825498701855) (lf 3178821))) (node (node (node (lf 6198790635083801870468) (lf 12080701492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 5167996997) (lf 15906463915)) (node (node (lf 7822230220957683957892) (lf 117659824472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1515577) (lf 1531272257522401300) (lf 1859763)) (node (node (lf 12684861589) (lf 138552827412566) (lf 12684861589) (lf 12684861589)) (lf 106115557187741) (lf 121510733373595) (lf 3293453)) (node (lf 8412526040113556504708) (lf 15235342531) (lf 53332555735073) (lf 3539285))) (node (node (node (lf 1302663) (lf 1106046) (lf 1302663) (lf 1302663)) (lf 97318524526761) (lf 5436465227) (lf 68726792429613)) (node (node (lf 1253401) (lf 12214648886) (lf 1253401) (lf 1253401)) (lf 106115288719513) (lf 122610110881943) (lf 140754200363224)) (node (node (lf 14966841503) (lf 15301853284) (lf 14966841503) (lf 14966841503)) (lf 9298023808193998979228) (lf 68725987057693) (lf 3522841)) (node (lf 89464347826477860678582280) (lf 117111747289283) (lf 9445746396616225063072) (lf 3309933))) (node (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 1712209) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 116561118134336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399003) (lf 53332287332425) (lf 140754468831420)) (node (lf 1335331) (lf 106115691372703) (lf 139103322218653) (lf 3375413)) (node (lf 11745468587) (lf 118210990497987) (lf 130307766132933) (lf 3359103))))) (node (node (node (node (node (lf 1204357) (lf 11275378728) (lf 1204357) (lf 1204357)) (lf 11745452195) (lf 963883583311200390) (lf 1062977070778040484)) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 62128917192781) (lf 62129856897103)) (node (node (lf 50031738724379) (lf 12885737536) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 123709622509781) (lf 141304224751857)) (node (lf 15235063971) (lf 864796144299262110) (lf 9298167940976811344028) (lf 3522869))) (node (node (node (lf 1351813) (lf 16107044869) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 8560262142083443769480) (lf 136905372803301)) (node (node (lf 99516071190675) (lf 123156577386536) (lf 99516071190675) (lf 99516071190675)) (lf 1499191) (lf 14698586323) (lf 141303419347177)) (node (node (lf 4093878299) (lf 125358553464916) (lf 4093878299) (lf 4093878299)) (lf 68723570860085) (lf 136903761928345) (lf 3416479)) (node (lf 99517145063587) (lf 9445602264933595545760) (lf 123710025195727) (lf 3539273))) (node (node (node (lf 630801) (lf 14228185172) (lf 630801) (lf 630801)) (lf 16040452267) (lf 14027432139) (lf 130857723248810)) (node (node (lf 118207768879251) (lf 131953475846196) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558553) (lf 121510599237829) (lf 1040487)) (node (node (lf 6375612447) (lf 131956025983066) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 999920078253801626) (lf 3260687)) (node (lf 96218610196643) (lf 55530236715075) (lf 12986944727638820388896) (lf 3318163))) (node (node (node (lf 1695919) (lf 12215001142) (lf 1695919) (lf 1695919)) (lf 7084346957107568115856) (lf 14027448523) (lf 16175177901)) (node (node (lf 84628054252196339615170568) (lf 105565599039546) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288703145) (lf 999917878962176150) (lf 1153058409375531192)) (node (node (lf 35736342732825) (lf 138554572243056) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 139103322218715) (lf 3277089)) (node (lf 128104984289445) (lf 125908377215173) (lf 1859747) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 12483338298) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 99135754527527676485877768) (lf 61029808136231)) (node (node (lf 14161207443) (lf 10201382936) (lf 14161207443) (lf 14161207443)) (lf 1387141674136010772) (lf 123709085573321) (lf 16175194319)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (lf 105015911276715) (lf 136904298930391) (lf 141304224686273)) (node (lf 15235113123) (lf 11806208975238779568160) (lf 1826911) (lf 3350935))) (node (node (node (lf 1122439) (lf 1032197) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 13893214411) (lf 128108474212521)) (node (node (lf 117110136283283) (lf 138549740404776) (lf 117110136283283) (lf 117110136283283)) (lf 100617327796375) (lf 14430134467) (lf 9445818464107210014928)) (node (node (lf 10805813403) (lf 14228111444) (lf 10805813403) (lf 10805813403)) (lf 68723839311925) (lf 1558297154291458122) (lf 3547567)) (node (lf 99517413531813) (lf 5033730115) (lf 122610245099727) (lf 3211601))) (node (node (node (lf 1679533) (lf 15301927012) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 14027432133) (lf 1941613)) (node (node (lf 100615985488019) (lf 105565330604086) (lf 100615985488019) (lf 100615985488019)) (lf 66524279119897) (lf 990910679573217476) (lf 843831)) (node (node (lf 12819112095) (lf 15033221216) (lf 12819112095) (lf 12819112095)) (lf 139101174472885) (lf 53332555817045) (lf 3277077)) (node (lf 783718705347707014) (lf 55530505183301) (lf 123709890961617) (lf 3490145))) (node (node (node (lf 401425) (lf 15033573472) (lf 401425) (lf 401425)) (lf 8855301943827363070096) (lf 13893198023) (lf 16980484301)) (node (node (lf 119307817394327) (lf 123157785346106) (lf 119307817394327) (lf 119307817394327)) (lf 136901614280873) (lf 1777753) (lf 208915598770236)) (node (node (lf 87046200935750735069642768) (lf 16912466044) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705583) (lf 121510733455517) (lf 3457321)) (node (lf 101716705222793) (lf 8412670170696942895236) (lf 1603340847951945764) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 14228168788) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 110514274869385) (lf 57731273498665)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 102815008776339) (lf 125357748158536) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844221098) (lf 136903762043033) (lf 141303956119745)) (node (lf 55528088969251) (lf 106115691421873) (lf 53332690034719) (lf 3473729))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (lf 4228243499) (lf 14698504387) (lf 1080992018976014504)) (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (lf 828762948696850582) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 10805813397) (lf 14362132566) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 122610379350227) (lf 3195149)) (node (lf 6641602578041397330052) (lf 15235326147) (lf 1008928926708908190) (lf 3424597))) (node (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 15906480325) (lf 68727060930637)) (node (node (lf 6715326495144419672198) (lf 119858981978166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 990910679573102740) (lf 141303956185273)) (node (node (lf 14966579355) (lf 15301656676) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 68725987057749) (lf 3424537)) (node (lf 1384489) (lf 97926681115943859833552900) (lf 9445746397716005191840) (lf 3424613))) (node (node (node (lf 1450129) (lf 1187966) (lf 1450129) (lf 1450129)) (lf 12148170899) (lf 16040714439) (lf 132507057823917)) (node (node (lf 6789122479188201341064) (lf 138550948364346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 53332287348809) (lf 141304224522429)) (node (lf 7084274890716363292816) (lf 106115691405487) (lf 139103322218709) (lf 3309867)) (node (lf 8560118009301034107016) (lf 56629748359235) (lf 128108474425541) (lf 3473789)))) (node (node (node (node (lf 303109) (lf 15301640197) (lf 303109) (lf 303109)) (lf 11879686315) (lf 128107668906181) (lf 62129454227529)) (node (node (lf 46731190542357) (lf 109962437656616) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163571348) (lf 8855446076609906966672) (lf 13577312604388730732592)) (node (node (lf 981871590655615122) (lf 13422805064) (lf 981871590655615122) (lf 981871590655615122)) (lf 855786745484361882) (lf 119311307448473) (lf 3187075)) (node (lf 55528894308389) (lf 106115557171361) (lf 69825364451415) (lf 3227973))) (node (node (node (lf 7379382255801213173892) (lf 12214919222) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 5436448837) (lf 16040878283)) (node (node (lf 7822230220957885309060) (lf 119858847760436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737953558581) (lf 1531274456545656852) (lf 1728691)) (node (node (lf 14832345237) (lf 14362329174) (lf 14832345237) (lf 14832345237)) (lf 139101174472891) (lf 122610245001371) (lf 3326221)) (node (lf 8412526040113757855876) (lf 15235375299) (lf 12986944728738600517712) (lf 3359067))) (node (node (node (lf 1433735) (lf 10200743953) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 7449747535) (lf 13429734148748914294828)) (node (node (lf 18143619768329) (lf 131953610063926) (lf 18143619768329) (lf 18143619768329)) (lf 136902151184567) (lf 119311441649815) (lf 140754200363192)) (node (node (lf 1318945) (lf 16107044966) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 68725718556749) (lf 3162395)) (node (lf 89464347826477860678565896) (lf 125907840311491) (lf 1876195) (lf 3285391))) (node (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (lf 12550824099) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 117660629778496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414164371881812010) (lf 53332287332377) (lf 140754468700348)) (node (lf 2885984291) (lf 105015911309487) (lf 139103053717709) (lf 3391797)) (node (lf 102815948431523) (lf 118211393167559) (lf 130307766132901) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p1864535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24a258bc651161d2c565888928962718d43724b118d8e24ba587c69b0dde2c364f687e096170f943024b09863e0c5c099898a8cef19a432346758cee19d2583c62115152c0e5818b058d961b4449f4b0391aa1b244724b0192ca2bfe364893695fb129c2b686ff14c62bee2a082310266267c028438582b205744d34383870a018c1c1412b8fea1f2c2ae86f102561702546c2790d820c5c18e838115192be62c0857f00a12bde2bd857d00a107ae0f581e908512bd6026804f06b12bce0ae838695e30a8414e813d017526964d280290c112a0e3198a82942300cc5084aef89fa2a22576c51314092bae313860c95d3129428584d095cf114435a4ae5833e271454d4ae382b213b2509c1330a91076e50981da8e831fb43a049c5938a0a22570c025027a285256fc025005213523ecc4b90fb217c2205c61307a2102c4e584b895bb096434f4adb8c2617b214cc2990c112b6632883d10dda209c25c47b78fd61eda393c6990e4e1f8256bc2790d812b5630f86ed12f217ba3ebc7eb0fad1d5e3f5875695a71c545054ad18c86152a55cc7f50fd62ae2567c6270dc51e8e3f587a2959b177c3024acb8c860c7a564c09102392b1e13886c0958b194453a4ac387a2130243bc4f710ed2b061af82b28fcf09e451847e58fce1f9255fc48908152af613986c09577129427249cd89761eee3dd89cd05151f46191828a8e8b1d1402d47a98fda1ea421647cf8fa21f3a55cc78105152ade35f8437130e0c542a54ab584160c7a559c6510bd91fc619386f08e4f1c9c3f886ec95631fec3c38288955f1a4c3224aad84e60c62555c16d065e2aa62e086f1154f27b43e44aa585ca03f2551c1010a612a7604b8a9c954302bc1514a9f819a278254ec3c309a52a6e0cf85ee946f145c51b4a998c9e17b254bc5130dc52a5627f8a8e952713f443bc4890b7d21ce43b86c710e52a460cf8289138a26a2523c6630df91ed652387b483bb09640ee4a8f82da1702546c093023d2a2e12c869a95130f4425c4a87896a0472542c2e3056d2a0e17786de8f33159c37f472f8e5e1e624bcc9790fad2a0616c8271053929fe244869894fb122434f47438e86016a10cc219042a0e5253dc0a1097929e62a784b88e6b1cd40244a77814212ea53ac3d10bd91c7e4e985ec8e3b1c7c38e4a73865e1bc2538c0a1051529be1e885ed0fb212e24f9c4ad13e529b60cf8a69138a17ba535c3670e0929a6050819f059a0a32533c7ed0f5129961d9844907e1298e253854494c31bfc37e85811429297e04680d693b70d4c4ed4a5d933e10e252dc45507d529664a6850f1269295e22a83f09497292c52b889f0c42245a52bc6250c3e22a252ac91f0c462572525ca4b12b1294e528867b0cf2263c02883530dfd294637d86fd06a2263a527c2cd007203aa526c93f0a1624ba525c91b0c4622b2524ca491232188c4554a498c2a185c44f498f8ae6263a4f0c50d13c1281e09d8459140d291e3938a458f921702521c1c9056d1e963f387a49483173407e4a3f845a014251ec2f10dbd28ee28b86e294731fd43764a3785e21b8251ac25903bd28ce33186fa9463177c3604a2f8cc2181a12fc25f074527be010801d13dd28b61398339053928ae1938300945312242e24a278d7a191a512c11b0a9528262568a088e531ca42604a238f6a1fcc3e44a218762100a50fc2d90dc519d633a80508ee71cbc3b9476d8fd61db250ec15d04920e1a50dc9fb0de128664e989a8942f0f9c3024a158cf2281a4fdc9790f01209e4bc87b690230dd44fd48058042007c00d86e10dba0b8c16f86110c6218ac4028811104e207c12c81df0be2284e3ea876a9423092403447298f6e171c39487ca941f0b643704a0d8efe1e4a505c2eb0dc11dfe3f9877e9413169427347d58fe61f52503c67b00a11d6e3e8875a940b18c436e475f8fda1d7a501c635138d280632886130bdd27fe1a782d3074d27f61a2831893f709e415a49f98536182a4fbc3e900a127d613882d905691dbe19286f08e571cac3b749f38b5e10d42a549f18cfe01424f7c557098127b63f987f093d71c5c36e49e98a161b8a4f3c50b0dc1279628586dc93c70bac36f49e1894a13a24efc4a70ac615123c3c72f0f0d2776179826503e9276e1a8805093b309c416a82b68e5b1cb43dd49d78e161b824eac7090dc1274e25e87d98fb21f9c3dc49d1851a273e3dd89cd8fa21e124e5c7a113931fcc3da49c785de1b8a4e2c9930f051ff63ff87fc93871af414e49c18aa21bc23c4c2df0dbd1cc63988788937f007c00e828c937b0b7c37049bb8cd21bf24dcc51d0db926de17589b58e2a1b7a4d9c4a50a1213a24d8c27105b20ada4d7c7130db926b619382889357115402849a987a217c24cfc44b133d269e252850b09cd2696304860708ae0faa4d1c477049a01a24d0c44d0a91267e22686fa86171afc1858544933b178c360499b814223024ccc0970975265e0a08318932b046c2a249938e561f624c8c60b0c0a18b40db498f8ae201424c6c3491305262e323864d046211340284989832606423a1c7430e6f0124390c7210e6d1c7638e8004930f179421b864a930b0014024871d0fda1cd24c1c6710cde01424c0c65112ff0cbc377497d87a224524bdc74300b525e639487f492ef0edc1d9864492eb03342744973834e0a824b8c0b509a5) (q (ReplayFast.packedGroup 6 0x2845a48a0d05152e862f382010c8d2e7e051828a973b004400680329737177c336860a973300e42084afd8cd22572243c653090e1a6257dc6ff0df62bec2a247a986a615c42b987a895bf260c37e4a138ada1bec334856d0dfe1bec11884a715be2bf4509813d00a2267c2a4808515a9284e11884a70ada2b7c26884d50a3a115c1f680510766284a5cbc5170dc12e56334860a8aab15642aa873697270f443db84b893a302844e88b8a9723188c4d44b8f952622425c6c4890a0a16fa5c5c4ff14ed2e2643888510e852a760cf87d50efe17c454e828c970f12942868b85819a139a5c1c4830b7d2e060c9860696ff056c2db4b7d8c12181411781b696f709641c64b79819a0ad25bbc19b05112dd612c880694bb19a452e8af90df52dce47d82df11a1297633f85df0dfa08b4111860b0c8e192c1f0847314b92dc63138b650912257a5b7ca2309712db62ef86690df61bf4302845516d705042c24b6996d22494279891496d313c427b890e96cf0964164838c96cb18ac48c46e785ea1b9a1b7c37106de1d0a5b1c52116c30b943704109821226125aec52116b92d7e1a985810afe1ea64c189db0df90f561ea879d8f521e725aec2f50dc12d6e36488bc96b32574364893486a71bec37f835313052d5e13d81ce96ab0c8c40b459f96aa2d5c4a0859f12652d5e2ca859912612d564aa893f0b22252a0fec1fd0c912d4e2358475084d2d461b0832507192c261058b088903121c2408742969f02dc1a6829e969b055c08f4b3d92aa15444a54b31848e092c0c8480b80ce11c4326880b04192cbe01a803109d1036e0ad80da965b1b2c572c6c711b92b560ab811c958b2594516c6cf11c9217623c85b710b3018c349485788f21a4c42ac0630b71214e2f385b584ea1b022d9c5b500ca16ca353c06100ba16e2350c6a10d4e1912427c4a9109b1794360484982b60362423c2750d82061c14e4073853e0a9413a81b8804701cc011484589a604fc267484184ee12ac360483f81a60ad241ec3b307ba20a2410c01304ee208241cc7f10dda19444614837864e1944412882d93f61bba415c04d023920a6322880b0d01200e0c18802904b067c4d64821815e2076150829f045a06e240cc4a7086e10c429c83ed099d205e164819f0511205621b83c0901f1474406c62b0dc5202e32282250c99201e0b682d10729200e11081b68fff06742f747f38c2e2b9200cc82900311fb640c88388fd3205c41b47df901a1ffa3e0c82d0fe51efe40e87ec8f3720ac3f4478f90621f7a3c5c8150f811dd640587be8ecb200c3cd4077904a1e3a035c8210f1501a64038774807f203c3b24027804e28b2017c23b00ed008e011802e807b008c01e403b804600fa015c06b005600ea008c01100d1003e0078068801b0034034401990aa006241cc849003120de42380188fff20fc00c47f390b200623f6c84d00311fa642b80188fbf217400c47c1908a00623dfc83d00311e6e41b80188f1f214c00c478b909e00623bac83900311d96420801880bf017c00c405d80ba006201ac035003100ce019801880c3018400c403180620062024c78f009100163c7800480b71f7c02d47258fbe1c92391c7e90e451d363f4874c8e671fa4399475d8fda1dd23a5c7f30f811d263f9878a8e771ffc39d47478ffe1efa040c79b01011cfe3cd875c825b1d9409640818e96020239dc7490101016e3a3805a80931cfc02447398e720122392c73b0091001639280048e471c8c0024a918c462a42537c65115a9281e30a8a6e80eb01d45034a5f8c322b12529c70f14a5296e2ef8b3c93fb0bdc597425b84e627f20d1c617153505be036816e814b0074052406f80de096a061c01f034500b601680c287ab00841ea43d780420f5a245c071091500ee00d803a94af18ac54b4a2d84422cb2510c70b1661087e1758a2c80ef01dc10f44a3806a2882014c02914b512860148a56880f00c452f407980f21282202c035080d100e01a840487df00d4201404180520fba017c02f0081127e03c84a2893701e424d449d80f2127a05cc0790939009601280b88177009405d40bd804a02f2134c07704d1099e03b826684db01dc136426f80ee09ba0bbc07502ed00f6017803c807f00bc01f417980ea05e24d1c0351345035e01880d681b300c406c40db8062036a0e9c03303a50fae01483ea817f009405f426b80ee09aa0dfc027037d05ee03a817a83a300cc0e841d5806607520e7c033039d0fc601483f087db00a41f643f380520fca0dec027037906e601381b88377009c0dd41b7804e06da58ec075163929960148a64969718b4371421f843e09aa5a4c16d05960e3a5a3c04f06b92d1621a8540968710d432546b788f211ac35b46b18d6211b435c4b4185e62c6a3f5c63d0a911e063f58780967f04bc1d348d38d96234a59ec66b0c8a11243024b3b82ae0c62503c6fd140e1bfa333c6650cce014259cc203062d1d063a0805a8f8f057c2e343378aba0cdc378473d80921f1c39e4b378aa2248a593c15107551dee59388d28e43096c02487210ef5289e51383168f3f1fa43cf4b3584120c5a599c09705152cc619f86fc965f18d429386e4965b060c0de4b2b8bbe181a594c5510dd92c9e365892e964b082c18b4b2387fa13a2590c3fd09c92c7e25686c0963b052c0978178963718b436f4b198d8e) (ReplayFast.packedGroup 6 0x1d96430800f002200343b24cbd8d7e0acc15b815901b131162148c45084932ee09e80249973231436788b29357095c3a14007800e26aa620c0071881310e0038c42980f001c6034c23800e308a4f8c00713e131260038c4895bf001c56f4b5f800e2d7a51fc007147d27de00389f6873f001c1cf4afb800e2bea2dec0070b79278600389e08f53001c3d44a51800e29425cec00717390d4e003835294bb001c52e4b09800e2c2202fc00700bd1a9e00386a680bb001c02e4031800e00c2030c00700c100ce0038032965f001c5974035800e00d203ac00700e92be60038af88ceb001c33a4af7800e2bda333c0070ccd2bc60038af094c3001c5304a15800e28524edc00713b5294e0038a52931f001c4c74991800e2642028c00700a1262e003898a9307001c4c1498d800e263265bc141026a0c6a65ac45707d932ce3998cad18a7314c3f64cad800e1afc6564cb1889210e2657c22904d532b62858b2e9957088c3254ca984420832653c34f02761bfa652c13b02f1328e09a811e99431a1403b4bff853e0a8c17781b88e23001c3888bfe993f18c464ec5230db92e460508b90993718cc3724c1d8e2e307264cc633135d2fae5f589ac992f054c06c4c9582a6047a5c8c3d113a62e42649c255033a0762647c039191d324619187f2991f0fdc2064c8d8aae12e2645c541191311e43224c6d839e092c6364c8785ba03344084c85819a14445044c838492073a640c24b039d31fe12c832f161d31f612c838d0dde31ee4f68792972b177c5ca4985878a261263cc345054531de2a986f098eb154c25d4c7384b22dde244869c813b0cac5bb4081813a0202638c5570fe11cce03b86c50f3500ae399802a98df1e4c4f68a7298db090c323419b849a0e220cac19b03292e7e1968b9e98d7082418f49cd865e02842ab84ff139931a631982f8975f140c5d74ac38a062b0a146c0a105192fde38a86310dc92e460cf8b90866b0cd45fb4c67894e1352632c55f0dd921de2c8887698c7072c1bd82b898c309143264c5f82ba055c18d4c5d8a1e155638b8a0a851b067c2aa828c948f0c8452348318a2e002e17b86e080130cbc12c8685161d001e0058009000e20c262dc5d90daa1752416c82d051531663fa86ee906320c436380768e3f0f4438f4c5789e229de0b687b514ed31561e887d898a71b3403b4c518c6a1b8a627c4710a9131361f784ec989705440bd4c038a0e300a624c66d0cd60142623c0b5053d31161dd84690809310e1aa835700a126ae37e86fb06aa0d5c4d54a3f8dfa1bec3038141147d3106509856d0dfe1bec1a3834908ae014261fc54f171530e61168c38987b04542a447bb89ea02843dd84bc98770ec42024c3982660d7261bc135063930d627a8a7698670c64111831e986306cc3034c2f833e20623d8c7d50fc1110637786ed06660cc422087b090331f5c2f7446b894e302c2b18bc30a8a20642a4439f8aee1bec37f823108d6014422985d30bba0e7c616c15102ed11ae09c813d08d521be437800f001a1efa615c3350cba1bba614c2d90565309e19385531399273e4e784ba984b054c06b409981320a2a5dfc715177d27de26884d3028227da611c00f002200c2610c4e908ea128a60fc4770945307628d89bc8d531aa42ee4c1b8106009260cc71716b9305e38b89bc982b1cf432f4c138fde1d1c2974a71859629c2235c7090aee135c2ee85d708d6113c36e841d0171304657484d30aea303e20a8c0d87620fb2605c4a70ac61342604c52317512ffe1a9857d17fd301e2d685ab173927c633e89f0980b15dc601c4a509a130063f0869897ff0d4c56f835115ed1ec624580490f612ff65aa894297f7193c3804bf985a22f025e2c27b17891e7e1eb879f0e712fde32c86ee97eb0b440b6839297e70ecc5f8c44907d91cce3998738975b064c5d64bef894a14242674767894e15b4268416f8ece05ba406c52710192fb6303860b0c560faa5f5c9fb0fe12fa61668a7091bf237c4488947151224e25f3c4ef0dc52f9630886e28fbb1fc455385be890301c4240465f8fba197a5dbc2cb176d2f8e24486850d312a96066851715492f861b38b6786462d9a5efcad50a912f7628e8bbc97b72ba45e18a6297972f2c2a04bd98cc218125ebc60b17ab200c3254bd3896a09f43604bcf89122f3a5e8c36716930c8c5a44bcf8c4a2e625e6cbc30a912f2e0ab85488ecf016c3b34bc984f62f1e2f386c0978b07341594bc382620214012447f8cd21c02194c3290dde084c17f43f988fe0fe420747ff8cba1ffa5e0c367071f0c940b6838e90cb21940068011001e1dd259bc557166d20ce21687ab009220cc00247c58c2e17c211bc23703f115862b087250f8901a600780689707003c3cd455b8ab62e0a108c17f042207e24f0c50d13c12efe313878893c3033415a89e1057209ec13e84cf076200ca5dec3e7099d06560ca898497770f842674a89895a145c5c24a4f813a12ea3a2c09f01d516f637f86fd0cfe263a2aac7850eb61cb43c187a5014213fc01c83d11512293c2de841087931d044bd87450e461cd42aa83c897731dac0ec4bb786462e8a5dac90d06c223925d9c51716c12ec613d827d0f1d2ebe1e884bc87930f2425c4bad8786182a2f9c3d10be52eae3428906975318ac36e4b9785ea2e5a5d3c6690df52e9628984289747))) (q (ReplayFast.packedGroup 6 0x2dbe2a783d116de16426fbc1a90c112fd612c8bf49beb069c14e4df38dfe1bec33c8c429be31c2c5af4def840e003a6f6c9371bd71b1c49f46ad8d5a175a19ec31d02aa047a19dc33d06760142664c349068e014233bc6bb0ced1c363868cc89bd3082c0c84de7823e01440aa834703fe0c5a666c9830e0121ce4398ccc99a721cc6694cd590e6335266cc87319b133264398cc8998f21cc6634cd790e6335a388c8730e21001e4398006988321cc6204c4390e6310a603c873180d27c643989f0989321cc6244adf90e62b7a5afc87316bd28fe4398a3e93ef21cc4fb439f90e60e7a57dc87315f516f643985bc942721cc50947a990e61ea2528c87314a10d4e439835294bb21cc52e4b0990e62c22007c873001d0036439800c802321cc0084af990e62be233ac8730ce92bde4398af68ccf21cc3334ae190e62b82530c87314c128564398a1493b721cc4ed4a5390e6294a4c7c873131d00f6439803c807721cc01d49a390e6268a028c87300a1262e439898a930721cc4c1498d90e62632651c31d062e05546514de58d9e25926f1c8730ade15ac0284de1894a14342694ddf816a04e409d8c470d7e13426eec133023d026616580989bb708bc1514b8390e600445c14dd990e606cc618860908ae335206dc4e301b5375e2eb85db08a202e26eac4b101ad374e3898aec868721cc1a14dd1845a373e0a0835a9b9b08c411782a49b9731ec6834dc990e6260c323406990e600440344dc7826a36226e2cdc309ce129425880ba9b87020c06b4b3b82ba2cea0edc1db0f89370643985750af201426dfc56b0a9136f63258645048e08326ddc6450c92179c6dcc245041936de43985710ae6310c56f4cc590e6331437d4db5827e0a7a6d9c87307ce2ef43028609108a1164117805099370bcc38a8c9a88df11bc1dc84389b6321cc21880510ad2043c2a24daf81a60aea6d6c01501b136260a98d889b570c4c3254da9826e05da6d3c24d048a191a6d2c1150639368e1ff84e49b4311c432241ef90e607bc01e4ad989e62b626cfc0b90ba5367636388ca9b37365c4654d998d9622ca6cbc6c7118936561e884fd16de2a4a6c9c51319d1364628784e48b2313c42c885be9b1f0afc16488989b1b012c2c64d8b91ea19444784d89811604726c3c2c706c20e3a6c2c651118629cc4824abf8c3e0f4427e8abe9b071854309891a984721cc0068c229abb067c6ae4d3392522314699894e9b032cdc49285531281111e2338447093935fe532854b0a8204d422a858c94ef13fc53b4d7d83960aca6bdc13d06b935e6171831f0312073a3e0c873001e004400687c09aef067c4e84d7584962e726b9c0d509cd2e764398b9c9a67223c4e68906851b0b34146483f84fa20fa2c3c873026201422c1c583009a161a3d8c61f0f61347e30f8d32851b188c146483d876e20f25c4c823171132461648c90813b0b2404e49e1894a27821fcc4f707f1202e23c880a8fff185c3ff4cdb8bce336a631c2db18c530162838c0499d311bc68f45fb8bf633a2654c183195130960458c249ae311c43264d6f90e6003c006801100ed35b61648a90992f022c64b4a1190e628425cec00f173935ae12c877f0f26201a6b4c2e51019359e19f86fe9acb155c4e84d6381a6320a6b0c013035a2bc26afc32f1abb0afc14443b5876a12941f54d5b84fe1b026acc5950aa216fa6abc03905a2077a6aac271019a0b5c15b4d538026009267ec27115e233f40098c829aa3200c3234a398f6e28e26a7c3271059353605082c30515352e3db8b8a9a93021c3604d458c5a3512558c32f1561351e19386ee9a8b14846a1c2f70dc51b9e38a86e69a83060c0dc4d3f868a1c0269ec77f051134ee105864698b30cbc6178c589a73272425c4d3783920aca69ac01303022bc2699c3d11a63155c6764d2f812e0c8414f4d2d89ae134425483ec9a5700540124d298aae1bb22f5c62300720b440b68259091217143e587cd0eda1e8c3f281df173217ac53e49cd85962732693c271185134962568ad69a47195439a4d2183ee07d40c081bc9a3f0ee41f74d1d89621b0241ec3e11079346e34986469a33004c08e455f8abe0f3425c4d1785ca1b8a4d5c25313552d5e15a8b57057134564d883889a2712cc3604d1183261db40ef4d0f81420a424cac4b5132934363128a3580720b4451a4d0b94e634264138c749a0f0c943774d0586620e32681c4370a81340612c839499ff0ed43604cfd8542020c5784cfb82c6170267cc3bd07dd10161de840499ef046c18e4ced8ca233b42f64cf58aa61bb2679c5b709cd33c61db83f094ff186453f4cef823615223d8c48907a21a643d885ec99db264c3fb86ec99d70edc1f64ce9876e32d2673c0b509a133962138c3b0851338e3198ce185c61b7a66fc34504e60c5a5f8c97717e13376397838c99070adc64182b499b7082c3254cd585420a7409e8cd499b309cc14e834386820d0c0284cd784ea178c150829d0c0e182409e845719ab08c402847df84fe0a043ef4cd385de0bc401e4cd1894a142c2674ccf896a12cc3ef4ccd88b205040284ccb84e6311a664ccc70afa2bdc50a83470df9331e37f86fb06922852662c98306ae1bfa433c867001e003400887de9987056c06b4cc19002217c39e4cbf815e02dc08f4c4f894e313c5314861944612ea424c08f1091) (q (ReplayFast.packedGroup 6 0x22da4d9c8f10ede2412415c30f08aa303c415815d0a7216bc74c801118460fc44d983ec905712b41878455181e20ac20f84e4905712b422a83f3098e1392399c27b04fa0182188c3110a951b0e38589bc8a871c2c5cb4311826a055408e430f8a861b0c41585f71b4e1ccc1f084a71cb60c4474b80611d06189c349830f0c8d0c462538a63062228c2399c82b0e6618ac4b047338e660574361882b0bee369c7498b4508f23a6c7414733905617dc30086c31a061ccc2188bed12c10c3e1878a3097070d0c151482b9056396c3618b831b723a5c25385431c5e107c1ec8c531d2e2cba717ce5b17e62d1423c879b1c5d36e6361837f0c512e0e41584a70d86150c68189950a8200c401a8bf3083e13ac629482b8d86150c5328e7b19de1ccc4158b4508f200440208061170636ae3188692968b191432486bb06261522415c24d12ee017a399c5410a8e1aec6d546c390561ccc1f085431cb617dc6d386c3101600343c7879b8d8e35ba361c4a71b4e298c2a08b45023a10d40258db90c8e1e3c361879b1d37189c3494733905617dc6d385430e6605744058011161a18ac0ae8e829d1712b47454e83801a2e0a399c82b0bee369c2a18d03161a18ac5f88733168b12d45a2800c97e3055402e84b50a892c367498e9b07d520ae74185431056396c2538ea1161a00540068c4f08f239c474f8bf0961b3a0c2a1882b1cb6129c74e841f07b23a2c030878f0d922c3274ecbf30a920474026804b19d636f25f8cbf11d3a0fb2750c4a70a8215145f98e711d3f107c2684e838a8620ac253824d1d3225dc5f8805f083e1054268808313663982415ca651cf63a644158e830a82202c23c8cf11d3b013c6dd482b94ca20ac008854907e21aec74dc04f1b793a6612681fd1b753a5e006847119df12d46774aa184ee2a8274ac4ed09ca145c61248e18d8a23844b64e919d2224ba749c44907660faa4b5c6c512d53a4648f84f3127d3a3e4b786c712c53a2613882a08a0f141c7444e8d8e2a26f2745c5af002200345974e8989ce2aec61180d3080200d2743c4fd12653a160188c829d0712cc25a806090570044006882b07e13a0638786b49cff04cc6c449618d8a2584363896c9ce302147384e798d8e24a44558957123223144a7828d111d107620e844f07e52f7e026804f06b518a65968ac48a87150c3148e5b17be003a72dc15d02aa298a5efc5e71b4d238636286cb11c118a62a1801717be396c2f18601040a003c08c815d0a8e10c410583eb0c8e18a4349420584fe092410281909cb7396c5efc017002639e435d85f707e229940268bdf0a8139e62a18e79082a107c73f862b1b4e003c0ae8da7001e05642758e6e9cff150c5328e7b001e09343224e7d8d96237273cc01700820fac2f18601009a112473c8e7b82ba05542a34e798026003c508811d048a152435f81908a87150c25385e7086a19143a285409ce304c408e4543886a150a05ec0fb01fa04dc05e4b49929e23cc48388c51692223a737c6c5127739c449d4e5f91ea24244638951176e2242644ce65127d150e72f8e6f0bc632242a14e779c1a39d6169829c8a8701947308017002612b42a1811d009a0fac739c41f082a1392738c6c50d9a2582737ce5f00ca2994009801707e2013408e804f0a8e11e46dd4e619cc237b2736c2e9188d39ae362896c9beb0bbc6fa4e6985de0a72733c9630d9e238a732c6cd12c9398e3638b009cc31b345804e5f886a336a72ece5d1cbe221427c89249cbf13c427a888a9cbb24cc49084ff110d396e5328cda9cb325fc37688fd0aae240a5c1c6c5170536961a18da49caf09241c44e558ade2ba2729c9630aa62512728c0ff1696008a681c4b31a05058e0b185c1029203a2727c5ad0b5638b60078e2c9c9b0dec1d54e4b86aa19ec37e4c7984e631e25d3c56d174d383e0288e0d1c1d392622a8e0c9c8f1b0413a82770069391635e82a09c8712c406884ec9c8306a44d2416b8a1a042405a84d108aa2be462181af054900ae0b5816d0055042605a8de0820f041c084416f828a05ba71fc27b00b90b7606682dd0571368e4c985f08a1314246d14e3d89a621140124e3b83960ae22e5c5cb0b92133a70ccdc109a238640124e398a9e29da71bc0c9057138d605088e7184e242a717c7451c5d38ce1ba83189c631ed425d4e2f82ba11e41268e2d801a00443c7474588f20574126800e82cf059c3a24e2b81a612c42764e2986fa284413882d306f6308c15b4e27896212bc3c74e25886e36f266eccdd0ff5388e12c8b0e9c4304e40bb4b0d8022003400787ec8d372c3434d4e1f83ea07cc113826a9c3b09c416a8d7c9c3701441f484ce9c33013409b80b90ba9385e57880bb009606e2134c22704d138562a9876e9c2706b415046c58d8a1b0c4b24db18b5236c265bc27704ea1e3a58ec23d04d10ea622c870b196e0ea41d2813b05ea0144112831b062e2c740a582810ace047a65bc4590456014465b823b0cc609a2708c2f3074a0e9c131813b00a1063e3248645031e0832707c0b1053d38361a6834b00a1382e5748cd1027a115c0284e098a8a150408a843100a1381e25984b500ed38161c68a0d0511380e38a8aec9c030b94171803c9bff142c55d4b39868e2ce26fec6350a3a30b617186e28bbb177461685d29bf732f40e480329bf327c42fe813d09ad) (ReplayFast.packedGroup 6 0xa0402f44a18e162942188ce0706161154250831110aa13d46788ea289eb0c441858de31c0e215c185853912ee1924101835686231284185853906220edc76484f48943381c18585390bee128442b8644894317dc703830b0a721282703c961061614e422a86270c62303c67583f3098e39842d88ec91d4930be61787f49b5709fc0ff831e9a373a3c36388f3064e2312667c5af0b620042645c5b10b4f142c75244f58b4e16a400844f389e62444281888689e713cc27a8882944f245c493850311191ab635685d486170c2c1db83b308911fb645d819f114114fe1a18316889312cc5e58c8b1d920042185c9610fda0d5c29f8a27132a15042a28e090616046411684491d5610d469885e71cf51a9e59786a6944f0c3c1ab8ccf1b5614fc1878357199e346c1878357199e1fb42388acb06121b0229fc7ed06ae0c3c5928e070a7e2654704805f00c2080c3498a268a7f0c3c1ab8b250a7e346a18ac64b062a1b0229fc53f06323a861408d309c0f0c3c1ab8b251b57258431383570c622fcc68dccef1a61333e66d853f15692b2e35e853f15952c9613f8b2486130a04184805f1a352ad613f8ab497430a0436047ed86ae0c3c35d86bf094e12d43f68a6519b63b24019803100c2017466747ed894e3b0425a84ad06ae18ac7498cdb0fda381a586c6cd127d2b5608c85a90a8d1fb636687ec8943169c20ac6451d921a4a1abc30f12c2202c20a84a10df61c0436a86d70e0e1c24385835715ea303c1f883ed094e1d9c31a8eb3027a3a8423880510c523ac442b85b9174238fc0ad8c8286af258420a880b09421bec36a8701188611241ab84a71d661d9a1abc415101612844b0870106ae310c2248ac906aa1bec36b80410c6a2b543608eb31dde391256ac6bb1b55105676f8961161a129c40584150c623aac5f9804d009e115441b850b0a8215245e58ad50b72004c033868f1df521560338854882b3b7c4b08b0d101610545f983ed009a013c22a84a7106e142c2a085491796215c56a85b900263ada77dc20d0c9120de2538eb309a1105658684a712c20c3c20f8415106e39843148e7305be3ac2698c05f00c201743cd483792c218d420f8edf10161c6477d8d311d1e1b1c37088f312be255c455883711893bee76f8961083e1c6477cca0f0c513bde36588e29dbf2584586851b1816202c18884a71dbe18c477a4edf92c22c3428d8c0b10160c442538edf1deb2fcc7594edf9016258458683e30a360c442538ea11d9f16947304ecd9da2320a698c95d11f225bc4b2896916d322c44658b6912192c3640589610786184402086311a622c3474786c712be255c4948ecf19d936ae3188ec9155e19146de864b096a36ac0328ecc9a63202c0208edf1cc12c364ae896f12d224bc698895490172c344b085f7094e18a4360827b10152abe7648c8b155d2c364b0862b0c4e17dc0148b0c9de7255c455890716aa231241bc2bd106d24f6366893c9de309c416c8e890d823bbe0c3881c9d0f13c43ec4b698ca23242490cb6912223a1c4904eeb9dd61b34776cecf12513bae769893c9d9f3b3c4b14ee985460a7417880ba95931afc2a48bcb15912d163788b45116a29cc4734ed7968a3b5c45a4ee7895a16942a04ee584e22de467e4ee389ce3b8623a83ee9dbf12b42d28e729dbb022c0184bb5976a23e276dc8f306ce241a76ac5a90a8e052c2ec4c8b886a322a73dcdef1cf52eae5d5890885ab09c416a829c961b3a4c1f58b0d0c8a192c764804d00263b3403286929cf7191c6ba8e7b0d251a7635f82bb173a3b5401942178d3a085c34c4ed9910a22845ba88fc8603241c68088aa846f0c1411b83009daf0cbc4734b3f82662cfa667cd6f05761b3c6674ed58d7e073415d4ed39266155c4904ed1810600c2767c557129d3b3608e8def08f2151a765c5a51cdd3b2632282470c953b1e36588da9d6f1924033820c9d43150421a84d11d42216475b4e3f84fa38fa762c6511a8d3b0e0d7829c9d8312b47374ebf89d2020c5974ebd8bce37bc3234ebb8bce080432548678d96219a75cc4e90d82034c2f380309d67150475985489d6f15147508587010a2e8402e4eb5856a0acc01881cd18453ace0ab8e709d6316bc2d884e9107e308c5e28b2e9b732fcc1f684550a812d0e47b8367121512862b684a08623158c250430f862236e41874a25952623ea187c96106220c3c22a8eab144a17dc3008bed1686378a512c30f08aa25847558311181e0fc41f684a71bc6080c5a185e7144a14e4757cdff1cc13ab61c0837f0f371e6c7164a258c9209346d58479144a0182752c4a71bfe3a942744eab8c4e18c41f64ea9848a08fc1194db9876e0ecc259864b1b4e25dc189854b02ba36e2753c2030c953a962d78c2298a717dc3604b8384e62e0a5a1cda7040620ae323864b086a1a4a188c30f08aa20ac2fb86011b4e0c444b08bed099a378c31484a71b4e314c3608b4310172ec413e8cad1cc50c4600b8311101605740084ea38a72191423c8692862312cc1884e9f8d82214c13b805c8623005421b83109d3b255449788cb121a29dc44a4e9b8ad2014274cc27504ee2cba74bc13f02820a8a741c2d51d1139de1388e769cf7064402f4e2f85ae3a226dcc479002120ae4158e6098a72f246294b438402003c2f38b4298a705640aa805d04fa02525a2c327064a)))) (q (q (ReplayFast.packedGroup 6 0x26c2137c6c712b907460e882279cc2089c314424f87a2247a113c961095a214c31a82710d8217946988e2b01a633a41f789b10a9601940f18e711d050746730835b01a318dc25689610a2613941fe83ff164210647398f1110a61b046e380d103a23b4431f864306160e0c127826f044e08a41514f1d8a46283a78dc6c711f13c56291855480d700340354b938326025c744435b92c218c478c8b9312c2189c4b286330c620d6c7308a091e1a145c73c435b92c218c474389610c66189c3188e611e2a0d6a5c9c9610c622e4c78ccf171cc12e4e4b0863117263a1e5048e609727258431386c712ba18c448f892f07a225bc47c8633116218444aa85571726232c193819f051a2a447438895058224fc54488e497272584363892f12de25542ab862711f218c448f8f19121a2e4c3fa876e972724bc4aa855709fa2e4c4ae4f1992c218c431386331e2a39821adcf0d0db60d6a78bc50b1e193c4e2928b6094330f4414f829d012e064c50c49c3830200ca1adc4ad10a63c447898ce90a96150409a83570cce0d6c0dc89c31b793c362568f0d09cd3c4616c8f109e2b12b417588531e223c4c674854b0a8204d41ab8667037238946de8035010a3912789c4ad10a635fc2768e95102a371c2a28ed108620d5c2c6814100e53c4642982711de21b0464185e51da13c3e00a80d69413143c2568a091e1b13946748dc69e1719f42b886fa9b8f15046e3854a962f094c3448b169e1319fc0d5860a93f3263c37981b50c150526633814913e227e43804f0793e21c04305822d06b11a860d98e8281a3106435080d118451a86350803108313c164c786f71e0706bc16a4f018bce2c7a6d5cd0306ae10dc6818dab1c49362e0a7815901f926ce6c589b29b1315142ea8d8902ea30926c5c6ed0de2362c328832512112a1e0268459150d25e625a89788a7704cc1ad406b801e004403543f18a760fc2224c5e5086e1122568c6bb02362b4442b41498096052214ac295109d205625988149d673acc6334eff930615cc77ec98d0dfd3bee10188569ddf263c379826307493a66116822903e10976338802f04ba37243258da588e61a4a3f5c1150fd63692736c4ad04e22e146aa8b790b5e16c45084db79b6e33126e6cdcd1bc539263278cda8a3f1454084851f07b23a6228fc1090a3e39247364edf907e34dc6984dfb896612d46fd4ecd826e04e414f4b2196423a6228fc51f19cd3b0613f831c9d7b091418c4a878a822a1c2a341fb83f60c5a33dc56d14650d4633d83510e0521be008886e9d6b199c34881fc9d63129c2674eaf931e14e429d8eab868e080c75386bd063934de13d8d369c670fcc597433b84f20dd419d8e329d4b072c5ce43f38bce0fcc752800e9c4b005c2f28e249d4b1a4475e41a5834a08041194e2391e61dbc48347bf8fd2155c3df4da584e636940284569895a046c140856913e60c7c694c5b104120032584c5e704fe2c224bcc2810ad1196e32d8e2312f234a2350c5e5086e1a82034c00d00d13a6e62187009c670c6418b81151c65039606080e49cf70b4c13883ff07fa38a441f8eb4902b179440a4e3384060142682c43108b5095612a8d04953318441e18a99023935061108d409c470f4c32d85ec825f052c09781769c1f034c1fe8034990b32144534e099c1206d44c7847e9c1308b433485df035a310c2188dbc9c0f177c21b88551a0636ae2a58135189136361928e22818b03140184cf784e2182c15085e10bc63b32678c5ff0cd633524b8c4a712e120ae6368cf1039a20aa20cc4ed0832139a3efc4ad158d052625380b70fbd051e0a4814699e3062463642ff864e0bfa0a3c14701d1322e2fe811c98a709e47194b359bc6298a528c347131d261e1c0837f001d215e1408cf690ab10dc1e0864508ee1052405c24b0d251f7e6f184d48d430ff41e045698236265461983190a96378c20f814108961632174c2e91c1d159613c87de8a7b1a44104864689eb369c59a441f8aca3a6a20ec011184631321f9c4350d1e1912188ce2b06210fc66198de286af013c6c6431189da0c3e2f085e300610c2e175881c861312cc00881190a95047608e896106220c24185845506ae0fc425984f514ca152c2b9801519e20c3c184835714ca0c2c22a811d0a7a263a08ec30b08aa0c241ab83f109660c446bf856914ca152c00a83f3083e1074678880b023a01940a585db0d421052405c30b08aa0c241ab83f109660c446bf856900a2299429eccf11d4d0d5e185845506220c241ab880b09660ecc4b084f5002a17dc2a58135061d0ede4928489121d0d5e30085f706120c44185845512c218ac5f68e930966152c09a8ea700a10c26188830b0a7a15bc253830906ae00541d983b70a960c3e08e806508290c26185853d061e378c1848203130d14fe5c18273044214fa29ec9610c4e0c441858455181e3aba184cde306121af42f38c330637046c69843099d4e080c29e84351b5630cc184831a8a6f00d401884ea89eb189c31883f286232584185853908aa381c18885af09ea14dc3158cf1082914de27a83110b5e381c185853908aa0fcc2fb841489eb0c442d2830b0a7614dc18784c71bc613d41ec8357186636ac14086a689eb0c2c4b083110a72115427a8c0f19d63b2464544f58616378c2d789610a7614dc1878c5307c2128c1ab8c8b1b56) (q (ReplayFast.packedGroup 6 0x367636689329a0323fc36888ce997b06b44d24b439d2626d67648d9c92cf0bdc36f493d85e22032457c5df158d120624085c684df178430242499d1e09240688e610a1e27ac47188af04dd238e78d88f2915f3984124850f115e0344471895f1252241c32883251a0e1fd43c086291512223c5388a1f1189238e73082490a1e22bc068862911c61b8a47bc2d90dbd238e17182d916d122be124871301a2398441cc50f0db916360a68176871f0afc161888086c3259c485895311ee0d8444982e51ccd0d8619182bd02da2edc05083610516238c3bf82e30f2634044574249849216346e78839071e398241ccdcf1c5620e447b892d12de242c5a1893d16d238fc464493d85b23bda41ccdcf1c56209c5b482f70d8e32f2413c2d90c5116361248e2b0b1a1c6406886de8b1b0924068858d12c624a44ab895f16021b8c2898d1f123116361248e611d1e18a4363858d1e362a244978969119622542ab8b8b104e20e22c6c0d10dc6144c2c68dbb04e233da2c6c4ad10a60344371851304920d5c5368e251a6209dc360893d089616347068db4849326d41248e61071e391c6f9438f857a3bb4711838e9c8f398412489b51d1e18a43638a8905b232f271fcbb705ee224a124c2491c57253c6f9c6c712a909264da82491cc237cc4b18929120e23144e68e469c472a243144df39cc209244da8e8f0c521b1c5448cbd925e14ee4868afb119509264da82491cc2034437185170a2612b46dd82710a8a1b0446f8e45053e3bc40d7853a95e309c425a84b3197a270c57849b5936a373e16f8628936b03444da48df810a04c405d424981a215341ab88df0e2a373c7308e8f0c522a241248b450fea1edc69986c7125e255444a8b8b1195092616c86e30a2609224ccc999053d0926138829f027e02ec00a8e2b01a620fc1f789b1049201941c34d9d9952192a5cdc95515f7273444a4a63859a225246fc54d01a2237c36f82bd1cc21b7428b838f0d8e3a3c314892f121a255444a82d9139a36721c7c8f312c625944a789071db6223c7118c7b071d284e22c84510d71237e06887890c51074630e88a881a325840e880d1094e284c2b686d509a2298c2678131130604722dec19f1c09106672f892a81ef1b8407b852881a307444b080d10c56322c73084ad1e1a1b542de8afb131e08b45cd43b98b7a3c2c62142279196247c458828d11290346314896103a20ee431a82e3044e25841dc863511be03440e88e61095a2a2478684ef0daa2bec2a684191be637ee48288f111862574493894d111a0d9c5db4df3991a35b636388f31ac324a4462894f111e241c76d8bb6991b232c48f892f121a255444a8ac387a21224250c0a102da1ca220cc98f0ae615c417184a113b6098c77783ad06fa05e2137c26f12ad0ee646f869512c218dc73084ad0832144c0698dc709ca0ee401a827b1e01294e2938b608f531c2c3d448df81a225840e88a530c6a18cc171892b12b2231c46f82278e12159c504822691bf23d44b4891b07a2258415381d10c2214ac4a88d6109b212b478688df0daa028457d854d15861ee43de89930e5e17b45e88c8c9ac325a4364893894a703444b081d11ac223cc4af892912ae22ac462863114a6246448383231ad935864b08e611ac218c44234d6192c22a2425680d103a218dc3838a5315f615cc50a86fd064209bc6ce86c7123e22c4497890d112a0b445484c8d8c9e12844844a878e12159c3cc86fb188611342298ed5150d089e7898dfb15f5034611380d094eb1c2478e40d192c207441ad80d11cc110764aa86cb11b10d6e3838e4b131e37ca0e8c96114ea129c20e81d11916358458086291512142c4d380d31c7907461ad841d12c629d447989610c22255c0e888c5191a18d478b8b0097d309647024a75883a24a46b088c517d210744b08a7512ae18ac5048b0094eb10744b188f306b6257c4b086110ca2351c3fa87d7191a18d453a8918991b257c3288d470fea1f5c71f4be9883a23cc4b18d61118a0c9c1ad892912be258477687f10fea1f5c3db8781191a255c31688ab1cc22fa4723c6291512223a646c94f0c22194464688c51c7f2a6c4554c8d8c6a24641e884fd191910764b0841d0c56398478b86291cc212b44b0841d0c5628246d3c6c70bbe36ac5d886c0908f1b1c4b4441d92c2107473089a70a16129c6b088471ce6134c0418629151238f2423c9611e3210763148847083a369a6ddc4ad0a8a15046748e949b4f340c4b086350e66398467bcd03095a15043608ce90bce13b4715803096d31b1c747896911f22da44ae441d883a18a256cc9670d0a25ba42cc06510b124f62f384ad1b8e13b467c84771d6d10764b088470c6a0d6c1718e8708391cce13d827d1a6110762a68357127a29b42568e251dbe10742f38d311c5633a467c84771b7510763608da71c7e1ccc20e4a6d88b21a0249ec93d0d8e25a4497895d123e2b6449f48478c5235841ad89610c223a3c3638e6112d224bc4ae88b111962a243288a6d112916d62f185b48bf309d442386c103163a622fac5f90bea33da614c27100c60df40e78c289c0f129c2b1851b099d35864b081d106b60c2c314482b8bbe12b47868e071d3e1b0428b8e47080e13b231fc2751ac10e0e1788525016205d4728430b8bbe18b464582d904e22b1c67884b50966182c41581ad0062) (ReplayFast.packedGroup 6 0x27cc03c8cf90dea13a4272885702b608246114d058bce179435e8d25095a364c08d89f300f21bd442b8ad10632009c01785b11cae07c237ac6f719921bd46824d93965e00cc02f86d51c3d202e69284ad0d8209fc61e86d50db2144c01d8ba7004e06f402586711d4e09746e48435101607d2692c2791a4a0b8c5fb85e71afe20fc08d80d3070227cc6c4ca11056d35fe0188033056d35e674782f70a2e12b400586e30c6a30f458f8bf70bce2cbc063811b09d227cc1f74c3d895a09fc1408b2f156f10dc55b89830de630f255bc4491d5e2ada6bbce610bbe3494314413987560e9409c817895732ae43784d638c2a286268ac8b11aee2252618c7b71869203617a880c96ef06cc734429b85360c72557c11b0d762b44557854a8fd709cc1a287eb1df62ce4019805f00ba00c468a47eb931e34fc33787ea955f10c41a149a18d0229b44d04855896610dc55788551d923a8c6bf4a3d8bbe09cc0d68de891cf18b41778dd88617177c16c88af17a62fdc473830b0c4e198466b8c311d090c2e38c830b14792bee305811d0c0d248630c8b76872724846b48e5c86d32bec4b7425386d2094c1c94d618c9e064c5954d4384f20aca689c91f1ad2239267bc6050c9e1c9a5d2c627174926ae4d5872f0725338613c8a8499633bfc528c6fb14a21bf2653c527191f18d46a14309886e0c22646c4370c990d5e1ab8a6c98f709e415a8d790575313615a82bb05c6073a5fbc5e51a252fc673e896497b318b46184bc18366335c5d34bb5988a1b025d3c1f703e608f40ea4ba58bbe2f625d1c2ef0c6a1b7a5b7c8af1e212db61708e3a96270bcc5894b43921a29c444a4b27920a29c444646b78e2a0bcc13286b70b7205745934b2185ea149c5fb4b17986a22523f4c6d111c9004600680110fd11e2e0068011001e1e2a578c2cb10f92bb617b8b1a8fd3003c3f44a8791fa0c8c4508ed9141a2d52532c63519c129762a68a3294130c8c5388b5510f1259e383863312cd1566229849c8147028c2ac84ba89e313c45b741238026048a2f5c5050bd50e7e384839e91cf12b457846f980261be22fac5f70be90526473814880db16c4745401b80da006a1d4c3a914410bb63388eaa82d70bb40b546b1834a1ac24fcc27d1b5d11065d38a5c80e301c422047eb8fd601421d0c2cb17450b4e16983a08247379c09141db8c2e076a1cfc51b073d1be613e8d628a0f184c58b402b894a141a00dc01b00550ea637c83a891eb187464748e793f20ee229fc04f0a7d21fe0ae8bf090e7140c5c848498df237e20b5c4a502d516462a78590905729745b647b185ae39b23bac04b1d69147e252851e86231aec188470f84ea37d2358c2311c15142625285088ae7129c6df45478d963792270c39b194d0b1e1c582c686a31c3c1a844478bc63c2220cc56d1d61092613a8e1283df138442441eb876632c20d2c23110e503c63348b2a812301fc11b403f807e0344048854701e2126c73081a50c5236dc25682711e223c1467b41a5895a144c27386e31b8e334c2238a65085103c6068803f0122151c73084ad0f5203c4786857109de145c6fd81a5061e07ac47988eb11de239c43f88b511d21a14244816d01420f443d887290c9e15342a085450e0239fc20c41eb834a034401f80910a8e39840788f0d0a2e1ea46b086c7034b034401f80910a8e398407885710f523c3428b8dfb09de24bc47c895512d23234124854d176a340c5d88cf681e312b42a387a90a26139c27286e30dba371c1fe8447086215cc5328ba51c0203c417c8c2503de07ac2a2898f0dee1bcc0d282330a6e190c0468b1e8ae7177c3348bed163e023415481850505151e3d487090ace2a1c3cc86fb15ea260c09981390dba151c2ec8523086a02e22b8c5df0cd218145a18606861f0c3c47a449b8bbe19a470486068833139c6c984ec8827144c2738e0f09c90c3e48483670831092644a88cb176e2432113c22712b9024601f80d10e0e28cc2b3809115da3982048c5710ae6263c50a86fd045201de35c86b1093500fe1248e61095a00fc28780770bbe282459086c080ef398412480d1007e143c37184ad09ce01dc15480d3061e1b0203bce61095a00fc28784e7049203446c885df14121b040468283030a182430384130cda107c6c4403f80ee373c03b8e61095a092401f80910db23c345908a3086c31dbc63d8bc0812300fc73080d10dba144c048807705b23984256882b04910246730824901a21b742898e23007f01dc6dd803f125a0d84464403f9cc209240688c4d00ee0af425685df1b561b044d280910326061401f87750f7e2faa6ddcc4d049203446da4c4d9cc2034428986dd0e323984256851309ca0ff412480d1095a139c2ef86610d82181c04681850a6d2e6e5cd892e80ef398412480d10dbe313438a807714ae12b4457882b9b5636ec014882a874306cc16a83a103ed369e6d3861d0c3222b26d3c91b0c36227a626c0771cc2092406886df14ae388c38c40779cc209240688a57095a177c6d586c1134a061404882831b4e01da048c4ad012202344f98c4c973724344658b9b12dd335e0d68cd69b6b36d4712438f8a4a0e3a68bc5251a2d38962ef86610c0a181c7498bd4871f0bdc37242c7871e0b1c43d4e238bbe198430286071d2606d40d68dbc9b6b177c33086050c0e3a4c0d881a91b79))) (q (q (ReplayFast.packedGroup 6 0x6408d862889c7186c54541d19492245c0e88956886b08bc0de44158fd224fa1f5c27905c6338450882b4875300ec0fb430b86161814226805086af1b1c447411b84f22fdc5b68d31023625e42a584351d590c2e304822f0c090c2657288e4851b0afc55c413980c60194184406b85ee2d2a00cc7090ace1e645288d6706923324229899f0bb2174c56a852502ed0046730830b007e16c42d780330f52004470180191b9e0d5c31440199b9e295a008c62900661ea4730830b007e16c42d784ad05be00641ab871506ba2e5c788801100d309841bd813880231e2c437801100d21d94432828d00d50d5e3cd837b107e2f146988bf70bca10dc42a83571592017e026804b0d01006601982df1cc20c2c01f85b10b5e12b42ef86c117a609ec00c8c8b0f36017c1bd8437102a138c1f540198752398425685df0d8209ec5e980330f5222bc5df82df061600fc2d786e316fa137474984150cd600641bd83eb8572090c125864c8753398425685df0d8209ec5e980330f522efc16f830b007e16bc5a5862d09ba318c3498a5b00310c2e185862886bb0bcc38a86330dbd00662d885af199e38b43e0878b1ade21bc00c87bf07d618642448ca119ed0d6e2898c50861700cc1ba827905be39846a1883f095a2b5c0c58bf71afd0a6e38583a91acd00ce019862881b7258c5d4895a8067036c7308033053600fc2d785b106ba09c41ad84ad06163c421aec633138e13742e2427d8c66091206dc62901b6398414d803f0b6216bc01986af04fa3a3c1ae89a113b22e6a1aece6100460d7473c8b9a84fb16c42d7863305c609f437146af8e0e198c51986fd131e14e411187750c960e1c5ce8c230d7a0aea06dce61053600fc2d880db00650d7628b87b081b7189c25685df1b6a2e943308bd30a260f6c719400d895a09cc3608b6d006a046c55785b101b6003404a8297062b3af418e429b8c52398414d8513006618c43718a4305b209e47308513095a2db45fb84130d4e0d7400742678d721abc12082668537398452183150c5212b413986c10dea0b6437c8cfd030e35fc2f08ef11a82237c14d431580662f1c5218e6115a2243445888cb12de0cbc48f82c9125e2a4418a895c95a3290c0198e61062a39e47308a4315a12f1e3838cb096472cbc06b8b22975318544d44b6d84fe2f1a5b4c70719c514f629e890f09fe220a29ec4fd0a0a22120cdc4ad09ca139c674819a862b12b42ef8ba50cc23a4c29e83150a9615246678028884f109c212844f09392c7e1788a3a806700cc3144a878c6a091617b8a3a808318b41778bc08067010473080330e3209145438513141e3a3c58f8d3317522da258fc513095a033417287b109d2106c3724a879cc22c7c28b8245006612b45b78a86963f091401180330e32398450787b1150f2e6c74789d98d8e34ca122c0330e323984020803f0b6216bc171879b0396091426e86e09343144c25680cd05ca28ec3d8841b09d10c3e18789b08f631ec406682e50df202f22e2c9d9061f28444fa40339cc2010401f85b10b5e12b42e28513001e26444d08f11006637ec18788f9125e24344aa89691162225446583231ad629a2187cc3d008239842e28513132212b401f85af13423c445db85b1001e00cc1878dfb163e22ec54388ea963f39842e28513008200fc2d8800f132200cc25685af13423c445b640338a2612b406682e509d2091437c83fd039a00ca4d0c4ad0bbe19a458f8bd3082a09ec21b8b2e93230b8c62845c58082398425689910b8a3c4431b822705ca28ea113ce79125e089c4aa45c59cc2010401f85b10b5e0b8c2e2827d89ba3a94122c2b705721af413d827d070e09141268c8d00bd17161718e61008200fc2d7858f095a003c0e589a10b8a214c13889d917ee034c6bf45c59ada23e4497890d12aa25a444a891f11960c8c0b684ff091229c42e287cf0f0930f6363894e976f1b1c4834b6d8d8e3b6c44788c5176e23ca4d0c0cd16da13a4122824d19d233e43264991807e16bc25688af0bbe19a42b88b1f082a322c13d85390c162644116847e90af369c4af88ab0c4a2462036c2e31635003e2d785b1001e01b22b4c27906fe35f21aec11b095a1bd4069837f012a0c6409e80be833730942a540419cc212b4020827310a628c43608bf70fd634c42b4811b155e27cc2d88ead001a066c104885706860d0421889a10c91010658a8e6100821ba41ae85e50bce34c42b4811b13e63ab43144ba1845a06fa568c6f50c512ade2898a898c6a1b72521ce611a4a18a2433c36912190d760208d771cc212b41ae8d5b095a2e84698435d8dd212b421b885506ae340c2a48ccf022a0824326824d06ba0c5c13c862886bb08c41ae480b8c5215960668a42808335dc73080410aca3a3a37ac279151203341728b790b5e261c6414565895a32c437a86c10aca144c61e46f5996212b435e880b02361bd44f9831d1a522b42405c5e70bca1af459780330f1e0184018805f00ba1b6415b88668acb202c65884ad0d822b5c20e8227156e1b2c2b2480b9962145c2568c3d163e2fdc2f38b2f018e046c37a84e713e634a442b40419cc235e47478cb11cc234946bb84ad10161af42f285e70082144c597811b0dea215c5688319041216c41c446f58dee33242188cee808339846bb880b0bce1794256803b0082341436c8b2f0236) (ReplayFast.packedGroup 6 0x97625282831d762cba01ac8650dae18d43848ab30a16129401a8cd114f2106457c86f70de63b0c35e825d134e13a442e8b9c84bb00d46688af90a1618d453c88650dae1bdc76186bd035e0b54252803b0bf221143858ab3080e018c0ea825d03e100d643286d70c6a18b44c78adb055e09c401a8af90dee3b0a01ac50b094a2194385862d0c6a1b5c4c780d301aa00d427282710e122ba405b897718862bce761805092ef09c422b83dd023a34fc6bf85b71a6e019c5794035981e0ec425180350afe115c0338d371a7e0e1a157c635131e18b456d80d3055e37fc607804d0afe009457442af894a142c316863517e62f344c78adb01aa219436b87090e162acc42e85b700ce0abc268857f0de625dc1f642af81a600ec012804d00960fb4675826b002e06f40f882af0d812f363b3856d1799263e28584a517f5219628584a510ca2794370898f0c5a0bbc1718a7915b62fee61089a695b7142c2528adb168701940ad84a31bfd2b6e6e180d709a200542bf83ec956718cc38389e494f312942698e3d010600544d38ee109d126e629084ab1371297e37e86ff0ce22be2143c2871cd526a63298d22850f1024127892f12ba1edc1438a5f14f225544d4819f156526a63db895d125e1024127828714be29e44aa87d713522954559c8b1097a12e40508557112a259c4b74a7997f6297e1438409049e25743eb89690f3229e44aa8a5f156625ba53cc92f0f6e006453c894a94bf1f5c497895d050e102412787b70e1212e42a686fb12ca193c56d42878fae32341438a5f12dd0a1e4978503112a13f44aa84091d2213bc4ae87810e122d0c5cb82871219323649784fd12aa2fee204824f12ba350c4b24a5f925e25744b48a5f12c92d0e3848f13172e002c472890d1aba22c2143c95d125e1b144b68409049e0c84197832312de23e45a18799050e13f44aa8709191a2f1e37f867115ed0a1e19087b70fae12f425c82870a9a2fec2f94b43864623e4197896f0812093c49787b716862f1c4aa894b09fa29e25a1cd33081224bc4ae838b0fae2d0c08d88b1033e29544d44b438f022d0a6a1c92f0f6e1f5c30a89a9033e22c408d88950142140c25e4d33865e0c8c4b7870d11f134a606680bc87372a941cd8b789a4b06ac0284d058a36205267bc1b500a12b261408ac899df134c2528c449033067c3108651103133863c08a71125d281638a8a0499b3249c4a1854f1299333e35f84af13860a7265bcd811292254c2a7892c996714f448a8503111532c646189431c722532650c41b004532363848c6f8dfa1bec1a38af6961701444f88b0a98cb11642c24c418a361b7438b897f12192dfe23684790bb51406280871b16fe2b125d4c4a909561e3a5bfc0b705b2287c744829f0c02050426b471b896e399452645ff8da22932280c6bf04e232dc1f088450a162c0a1dcc0b705e214846ef80fe829306b40c9838b0b7605244b2862b0c4e17fc48f89690912310428083b9161a389c5bf85c702da1c6c44a4b7f8c4e25a412c85bb0c56247c30887cb0f9a1db43f28d5718e6225434185171752191427284e908e22dfa620c1b512ca2be46688b0c82930524019471b871625a471381090a2e24bc1dc8a930b1e2e1451643b9925e16ec2a7894b077200cc38d401b8f7227243d287c90822006c2e34c3b869e1c2c37e47c78f921f1c5524b9f897224ba4eac57b1885140648f892f09de140428184fd12da22544aa82f113a90a3600c82ef119624bc17188e505ee225405082f3121a0af44a58b9f12aa20544b7832f0aa60a325cfc6dd0433232c4868895125e216c41785bb02da27342a78c3f09fe25bc74e89d10f7a272438385970f0e1cbc3e48969173e094c10c84808b2326446fe85230a2600644978955127e16444a54c23925e24fc5268cd119161b8a600c273053e336405b822f00a111de2ef8669175211dc3498ce91d912ea62ef8b9d99d219125cdc50d12e92e0e35f8bba871b0cbc12c8c6f07192dee2ef8c490c1606d40d68dbd089601425a3c9611916334400c424f925e093c4ae4b178cae3192038c07115b92c1e74b8ee895e3028455c4743879a1d0a4bec92512fa25321dbc3b712552b966ce894e8c5f18bc6fb4087810e32ca56ace9b1886376a221c443087e16fa359caf50e0108ee5f983ed0c92113c11d86b295a304f456841ab8bc606ac3034ad193e20144380822d0c0d0d060578340959309fc659434184e62e0c1a0822106392abe4a68917171a2232548cc3b084d296e164887894a30cbc1464a4992be215c56e88aa94871f5c500417b82f604dc09d84d09467188467649d98bbe36ca141c015002e0a0c42749b98152134a4b8c521094e339c05a82f11b9a14841788971023a1b8a499c9330da223624d0c51d140517ee5f9864917e617ec326498f8a42002a4bcc9070d9a23fa456cef311e521be620841890cb147454448558faa1224600483f8c5626e240ac7090db91f0670b881c8f7f3b340bd47b18e2a1e223ccc96912ba187c48f478b92b22244456887312351dd64b488b1160e25723b2c92f162e24fa37acb27124d1abe0268b4683ff07fc18e45c5921a2dec45845698e16359a2b3c92f123e232c458889510e625722a5c6710e010fae1638af0871f00fc61183ea82371c4c319838e807f0b8c2b44019802239842d2803f095a)) (q (ReplayFast.packedGroup 6 0xd1413980b10e121c2c38380bb00260054049814900ba12ac057808b053e2ffc16c8cd30dae1b6402784d306820fb408b8a9100ce0e2202ec093029202c405d870b00ba09cc1a2825b11be022404183150d8239840c1838900ca2cec721822189ce144c67c4183868a02c438380bb0306024c12d8089010602ac4c18d3f0a9a09cc73084d905b226c4788829d03c6271c1ad819309de1b1c4ae8a4d0f32093c3ec41ed87a2220a049c0bb01621c1c385870900ba09cc1a28b77044200f40f68093062a2ab423f86690bbe28c40098b77039e0054044808f053e26c436b86d9071218140328a910051024e13980bb012628c20f6c273017612c45184183817609cc0f684b1146207b405d818301621c2402e8d6f0116096c04b80ab130634fc44789651252253c4a2854d02da13fc2ca8e3084b7060c05d801301621c24139834517fe013c025858515a9022e0a480bb0962060c058870b0e1209cc1a280af1542142c01a83851de235041c4831d00ce022c67941ed83da24da112c2d9053d088605d80b104e60d1425580af15420a7c0da86d915f213420f6c0b10e12060c2cf80bb00ba09cc1a28d6f0d9225544a5889502da13e40f6892f0a9e1b442e088e50f960b643db899883db02bc14f82d90fd1060e05d8015002602c43858019094e1faa0a4c0bb002609cc1a2825b010a14fc5ff40bb81621c1c384805d04e60d140a48d3f030600640f68827053a0a7c04b80bb11be013418e8aad0c7618e4105863d1a8234c43148381071e2b5c25783bb1cba16cc23d847d093e2c046f586c9125e25544a585910a9e21820f6c1490cd234fa0c1c1491a7e02c41a2818313e219f405b8c0118f21b6430184d68307060c0a48d3f04e60d140f68221044a09bc02880b704162ffa137c0b100ba115c22984191af200f441086d70851089669f89830cde02dc696422181620d1436c8d7683db02c40c181491a7e1c1c3858709068a337c6bb8273063a055416c8cd30dae1b641c480670ab207b425484a5094e339465f8cb509ad07b626784d108ae161a0c1c1490ce234fa0a4c0b100ba09cc1a286f3044a328c0a4820315f105265838183044234c40f6813f02920a7c2f086d719fe18120f6cd310176014414f8bff08aa1b5c13740b1868a1bfc0f680b1044b15b400c41ed868a1bfc6b3827300262b7c0a4c04b027e2ffa058c3450dfa1bfc22c8d6704e6328c1128af900a22c1c09f818317fd0176139834505e2332c14e829f003202c405381ed0442014402e86fd08b21bfa02ec273068a0bc414f80a7053a332c00c80b103da060c384814900ba2c0a030c273023e0c541c48aac80bb09cc178829f014e332c00c8517067a018402e85b70a6d0cf613984af109907b6139834506790526383870b0e1209cc1a282f1053e029c0588ccb00320a740f68ccf030608846bf8051194224fc4978955129624344b48d7b1a8222c44f885e107be05243024d7b96ee329c4ae891f091213c2667c273068a337c18e8381023d328617883450e121c2c139829d053e029c73181ed963e145c17887bf1aaa03340f68ca1199e13a2410c273068a0a7414f88211a8202dc19ec33d19bd35e61a282ef1aef19bc6004d6f8e1635b65db890c96a72d4c2134d6b8a9e2e345118aee9acf0d144dd4d578ca22ca25d6cd57175a2e626aec16d0a0a171a5ebcb1f0a2e1efc6aa80cd03ca3284275426b8cd2177c5eb422b845609aa5e3cbc718dd356e2a789d0978f26345e34d438f961edc61f49dd8c66277269bc51d140928be3138a2e9a47348c3704d3385ee002c691c6e30c661c620cdc47507fe066a65dc4d308aa2ba2013c027005e07c2655c92f0aae25ba646c2711bb1308648f88b911f612dc44180191226153c2ca8a768f7f0bc41388aa516f2053c3df4b519b962d42605c5d30bb604ec0bb4bfb92aa256c282860e8e0715dc6028cbb0e052f361718b4a96271c5c2918b12973b06940a085e50c1611541d98cab00a12e0e25483e109aa06943054b2f894a21042da86c1157a2cbc1f08b7b17052e6e28584ad19a213444c784a31b8616c455d460f84b21864244803902da171c3e587cd0eda1e8c3f281dd081e183c4904b4d9916381a56dc4a50a420ee44b8810919ce11542c44ab38a36302a4f0c04b0b1126e62528b02929325bc2ca894892ef2e4c075495b967a25ba466c81d01061f02432c7a3173120e663a84bd0fa324741e8895a86d7235c1b589008d671c4c41c45f98c66271a251c98f094601946e1440785ca2e1c4f080cd173609ec23a83851b110ef66198d7b06310b5646c859511ad031e28584a5018e025c268854d168a0b543fd42ed8d96233a063c0c70f2a1b2c3c088b3119e1f4446642d58e5e031e36580c6850706a4078425d9686370a063c0c711b100d601a850b02d71b8c065c2e30c51031e459887d119e2f44466403590ca1c24385850b094a18b431a86d7006a05ac06380cd170e2e6c4c78475108a106462585b7154a0e140f282b8818f1c2c28584a5018e2be46688ae9016602a4028845707ba2cbc5b686b2818f1c2428584a5050613a427280c70196012c4c1825d023a106212ec04b13062d342db847105da0972157c54d19a10a0e027850b094a33a460789b919a21bcc1418ebb1d4e0ef459741ff84fe07fa141c04f181e3344379850b19d2) (ReplayFast.packedGroup 6 0x87c19c82eb1a820a7c18b8379063a0dd41bb879b010a04c446f8c25023e1294285819b09d1212e4398924906312c42578d3090570cbc687480786fe31aa3e9c2590c4207623c7ccc90e0e15fc6634729925e148417a86e28da3133c5dd83e9189234943c744818a9a308c59e441d85ea275a1d0cc7312190dae0328067070d0bf6486825902da13fc2dd894b0b3e17043e487d30e961cbc298880705fa2fd219fc2590c4a2b743278bac865b153c4a542ed85da24bc6fe803516050bb631a84b705da0b8c146851316050cae3848c9c85db0d6c73042d5998a275405d42538f961f243db89ed107234bc63b4219850234720d0c0190b0601746cd8e2b162a398400c8583083a1c1c19f805d0a9a068410c825305aa242453b889085ab00642a6858300ba0cfc20e87070de6398458a81a10432094c1768b8b11020b5429e8861097218b41e18acc85ab144c4c882d485db27243e48a931842144c4c882ed05ab1b2c3944219921a252c4b48895059630fc10c89c911ca1f24171886d06b63082129c595128e2224050859512020b2c0b684ff1096206c2ce86d11226144c4c882d506d60e84196832b09761ef44e4872f0f92094c24046d190da352c3e541a1962a398400c8583083a1c1c19f854d03ae0bdc543851714762d2c30886d10c7a06843bdc5950d9906864868969123e25941278aef09fa12243ec8a070342006e329801a8da3166c4b4891f050e1f2c54946cd8d8e25122cdc6c712be24646ca895689e31b1c48c44a1863a0c5c0aa8388883b0cfc00c858300ba153425084f116d210744998b15003215342c1805d067e1284278841d16d2166c68087290a9a00642c1805d1a021b4445e8a77110d166e00c858312ce13c220ecb690ef620c45b4841d0d9a22dc48088cf0b362202366ca210e51166e61f87bd0f0e291c6a644f189420cfc00c858300ba153458a882b09e220c4366859b05c6233c394c8b314ee21f22cdc6cd0032160c2788831162a166c55b84a1067e01742a68b1b0f6a1ca448d88b9144a220a430c7b50e5230823dac88d19622412394c7b50e52231c6b588be8e530f443da8729120235ac48447b59b2a2242394c0a102da1ed426046cd8032160c2788831162a166c55b882b067e01742a689031182236448a888b00da1ca44a687bd129e281c3c3864f0dfa0c8453844f195ca20ac58a84a1067e00642c1805d0a9a13c44fe8a6510fa233c4598c5711a913c64158b1500321b344a2895f126e246446e848909e201b45ac46cd90562c54250854d10c21b3448848618d9a235443087cb00da1edc5778934905720ac4188b0490c32a4c49c482b962a128419f80190b0601742a68b05156e166c430882b12b2231c45f88b7117235ac658862d030525661538b8b0f7a1e1c13783210dfa193c512891b12be281c4dd8958944b2e2c4e487c914ee2892415c88b1122220c54987cb0f6e2bbc446862d105528863658e9c8ce722fc480894114ee2222250c019094224944918595125d128619f80190b0601742cf859b0942252c4aa88cb1062225461f89c90f921ef43c38ab7123e153444a89ab16d223946a683210ce61bf24d5c955121a25a4436c4891ab919ce3278ab7123e19cc4ae8a0712c9128600c8583067e01742a684a10b2a30f2394c4bb097202844be8aed1115166e55b84ef001632ca250c59f156e22fc4808941122613f42508ce3176601b44a38889158618f2250c9410b3a166c48082d506d60afc250894712ce222452383a089430dac55b891309fa2404425886d1036122425082f7111202840b683a11aba1ca419687d3079a26aa250c91309fa24043708b1b0a2e3b1c44483d109410cfe00c8583067e288438584591c220dd43144569867e15a4510870b053619bc7084a918a3620842688bbb015b02b469849959a0626546984a89865e2eda53dc019121a252c44a832f18ee28fe67087f4941301343578c950631278e497892512460edc6ac499985b2335c0d988ff04e2320c50f80d909b62b1a4c2cd0919e923fe13882d91906018c0ac81cf1a4d10ce28b86db0a1618fc36a82710bea1be467e8c29190634c40da860109b6137c1e088d10866349c58e83aa91a33b340bc4433886638a2430c2a70839157e2818c750972157c04f809b13090a5e04b829717ce12ea426c20b1d8118be25584a91a621aec1f3862e9043370470d47eb8c0e18140da83e900a11e3605b857909a108be11781b88deb1b2444346b58b2a249233ec9150b2a247a31ec95d129a16544a1437986f20c5a31ccd8b142112ce25a84b31a6116460ae8ae28a7f1c2c4f142e785ce2d3c7068af28a6f1bb44b7410f821e152228cc64f0ca228844b744f985ae2de2271c5191779127e083853488af1b2447f44539bc63aca1dfc6bf07c238f21b9c78d12f60dcc34384e2877712242a88726853318ac40783e7107e334c21485d117ba135c35d8298868b143c58141838bbe19a437d860508aa28fa0a4c14903050d0646786cf120d060e388870901760c8413787850e5a02840c1433d8a1e2052137ca711a9a233a12dc50307a229ea0c1cbaf11a21b3c48c41498e12148c3888a8901ba0a1417c86e081771bfc2be8ade81630a1419182890dea28243f6409392022ff4452408b8c92262c35a83bf092610e2044c2eb13ad020e22b84ce80bb))))) (q (q (q (ReplayFast.packedGroup 6 0x61c38389bd006618c425b852905be18cc381868f01911c0e126824b0d4e03bc15c40c98f3603241be8b56830f00cc31881870c7b2464363891e89b71b1c4a54187896e18f401986330e521c1c3818e610c520b64507827119fa1be43e08187030226c426d86c08e0718f43838a371cc11ad636389568c7b12dc33d80330c6218cc39487070c5239845d98703118624140678a27111a1c34050863d0d6a1e143968a5d09751c0e38386291cc22ecc01986330e0623144558873111d1c0e39480330c6218cc25b87070c5239845d986c70acd1ad616580b08b0b1ad44914351809e012c2c283508d5315dc60287031b521aa235cc98f055229843608af519d519ee383867b0031198e383878f14c118f645a88eb11e2226c5c888e88067198c0194095812a34c22e7ca77111d033e31e87b5124d00c60678030873b3454465435985de0a7a019c7070df61bf40a086dd06b201444ed82290d72173c03b851d006619721acc7070dbe05040278a130af615fc228839d04ce068454183588e53189c38381828dd7230454788b68da3375c026813b1b3d01a60318068829b09c415a89ff029a2342353c2611c9907b60f688848b231bfc63286fc80e71c2c1a7835318762b7c3388072894312842c8433f8eda1e8c3f2833e8cff1b8c36f850f0e31173628b8a3705e218b41388aa5019a35541cd84f919e2320c0c487bf1b1628442e6806109cd109e5a9842709ca13ac0328dd48cdf005c2f18cbc8cbb1bec5b586fc836f178c0db465984ea09dc69840079ace19a466289bb000e05045bd45ff8dfa1bfc33f8af68b5302ac69845a58e162d0209fc5df145d01ce09f82eb174601ca2c8c5df0cd226ec37d814100a208b45ce8bec8ac3132c2ef8019199210e423f847303423542265c5df0c9626d44018cc9034211fa250c66f0df6267c22a826a893318ac58540798b06116c03c806708da32a4324448590ca1f2a226c2e11c6d105e28d89ae86e718cc17186e30a1639821b1c96f12aa252c4ad8b29013b2a9c43b4025813a051448f88f90bd212dc36e81ab116200943278afd0cc23124336896f12d221141938d470c4a0f0c3fa87810f460b3c2688dc112aa1c642448729112a14145cc42cf812e02cc531828a804b06ac2ef82850c0a0fa4012896f07e615b43b38ad108fd00962ef8607032606ac458809d11f212dc01288950e5224341648beb0a9a134405980a90da1009647c83270bbe181c0c981ab11620274166828917d61e042a687f509a21bbc012804b1a921b42098c7130e2e25a4686890c804b177c3038605050a06dc098802507e506ae5e68628828b14744ec409d8bbe12945d4893f013a06a430484c3179a1fa204ec8f9094e177c14288b1059e25bc19383f30c9e02743048193028a1fd43c08289057a0b34371852111290516377896e813b3124092866112d2193c19388b1094a21d442d882f07ce130c48f86dd0dc606ac31282bd0e2e310448687f50fee1fec12c87810fca1cbc5a8869f013a0e542e28485028a0d8c39b837312c90fce2ef86050c0e26d440183bf83d611cc32342cf8bbe19a40788605136a200c0f584730ced0a06142895d05020b3c2538ba907120de457e896e86f30a1416784a717520e2415e8dcf06f10e2610585df0c0a01840f58cda86f32434197864f0cc231244b4897f0ff61cbc2e2835f164a04cc55a4281850a257425b8d4505c623944dc8b6d14620a0469885ff077d0b3e2ef8b6d14622df414083e11a6106ae34a86dd0dd21c6416f8b0282e31b8c37086310e31052e34786910f35009632780170026132c2a6811d0296013c02581ab07da00944ae865112d20fcc24c81710b5217520a5c4c50c9e15340a5895d0ca225a41f98db11795052e26584c50a56193c08e85bb088a004c2a684b710ea20bc1f486d10b0e04944ef85610b5219641f9896882631bac222854d0dd225544ad855d0c9e04744aa84c50996025c2f3814b089a04c409e80b30a920de444a828b0efe1e4c362896d0d822f240c288e50c0e361c4ae8bf3121a194450289688297193c08e84c509960a1415e814b0a8a0e240598895059e1b8c4b643898c9e047400984c509961b444ae865112d20e241f9414b8c9e047400984c5099604c45e186d112ba19444b483f31796054c0a5815717e603f420b84eb1cc11136327811d02fa004c26284cb012e21d441786d112ba194432e89690e6a0fcc3ae8e5b089a23e408c8ab4889b0a2c3be8731046e04042a283898b6239821bcc84d11f10dde0e081c511ca0b9406682b70d7e2ec41fe8974862b09c41728b791aaa28745eb422f8e123c4a0fec7090df506e660986ec8337148c38c41558bd21a543ba88b108be188456e40618d76191c239864a801b05540cd827300ce082418a831706fe0934612806105460a7c19c8b6d0d8200340dc822f0bca142c02781fd003210e219cc6bb095e12b4110c6470c9a113421c400d80ce09cc5b686c109d206e411785e5001a013c21c81fc80c309cc18a8209062e0dfc6128063010a04c446f8061094a142c42789a70b4a2db4353415584e6088414e829f1a820c5c18e815506721e6a110c19b04e60b642508d4104160a8c41886c10bca34c4768808506320ddc3cd815d044216421bbc06507110ce6042813111be047c252850b0b5e3c446e2419b84e6) (q (ReplayFast.packedGroup 6 0x5f40198227196e14f40b288fd110a24bc2c28aab125905960be8033044e32dc43381651216224c4a48a7682cb05f4019822702ca165448089cd1111059601980870a7a05f41138cb70ce60a4c0fa81c7187e293c25c80a313de29cc313818f134a20d41e287ef0ff205dc0c987230e8e1f3c5f587610a6217040b2810a852700cc65b87b30f6e1d1c3fa852f168a39642158e48844f32dc431883b101222dc43d88bf118222ec45c88cb119213fc2ca86eb0f961f243db89ed0abe0cc437841ef83de2efc314421992aa24bc4a58d5b112907be1ae80db094a089a0f6c88b122a229c425894c838f14f45c584b903da223206dc50f01b6305c31440db8a1e129425684b1095e20c406d81ef0b5a16ac0e3833d0dc6032c14d8276838f036c2d585ad0f3607bc41886bf0432071c54286288433036c2d585ad0f3607bc28784b1095e0a4c38982190d3a035e12680d68527036c2d585ad0c6e00a425284ad052609da14dc2f9130e1a72149c4ad096220c406b8745156a377459240db81b618a2097c79317c1036e287803b094a12b441886bf0d7604bc389870905260b8c0e48bcd004e064458a8d9b032604ec050829b123a1f4428189d301b50a6e6cd8b150276028453d8bb709e22a24165850305221e1439684bd18ea0f444a14293895a129442b827705362204448887b111e22544498879065e1a1412c8b0f0c9e0a4a14dc4ad094a09dc14d8e8e852712b425884af10621afc35d82928537215c2568831094a12c425786bf0d76366c155892b11fa24bc494829b11410aae6b684ad1062366c42b84b1095e1afc35d82830aa6394c4a3894b114a0a6e3428c7f0c9e0a4e1058cdb0c8e018467484390d26093450484ea8507028453987f50f6e12ec281863c84ef05dc7478b15031a04ec1498b450fea1e046cd826b865e29c20bbc1771102296c43d417782ee0b34165889c82ef22dc16888968277223c3638894825f143c25786e105c609dc13584eb01aa04bc09d8033094a143c37082e30dba12bc13b84eb01aa09ac097813b0c4e1e6c25688310d7e1aec0bb804b037e2cc406b417782ee1ab42ed84970b1504ee6eb86d102ed04be28786e1057a1b7430884a5095a1afc35d813b0ba6175c23e849308ce11b40978e210dfe0c64747818d05062c54149c55309b6394a09dc50f0dc20af436e84a5095a1afc35d813b02ee176c24984510c6e00a42c5413b8a9a18442be813b026a05042ed8b7f063211f424984670506063647e888111f6140c0c642839d1e2d143fb87e50c8a193c52488470e4e2b7434288b084ef0fbc2348065181509ae27582ab0dc10986481888b11de0c8c05089cf14e1096e1a082c707d622ca10cc6dd18d21b820fac8fd12062e2c44041e18c2218646d38d83031e245a0c6c8fd110222dc71a890081af20c46f78338811b0cb449740879842243a014c0f70066177c3348087011a006406b84a10e161b5438481e1031a20c425784b100523a4c5ca880300c2191c21c8693009a112c031824d023e2ad47834029895e20c4334826b19b60ed40148af508fd078633485df19d209ac60f8644831b1394274815b10ba36842db40d7811a021c2ef8033000e1b5c36a84770c7e20c45188ac709ca13a413b8cc2811b19a4019850b094a28c40468cd114f2211402e8b7a811b177c1f0898f011a32b413d818d01ae192c32380631b49021e33480f7067a03c40f081f50a1612943718a31052606140438ac90ece0fca0fac5df0cd2181407885711d2601745ea41e18bbe19a430280f107c20f7c1d9857100ba132a07bc0350c5a0cf412280f70bc207a401d81e10cd203c430283df0766132a0f4c4af002e00541ad851307fa0b8c27284e902b62c8a0c3c907111e25144af8929129e2464064854f030d0786316804105de323207bc0f70c5a00d42ef80f103c2270c1ad82190ae1063e2f18e4081ef169431680f7048a00cc171835b007607d470f823f178a27e46984187944621b207bc62d01ee00d42b88035006600643168245067a0d6c28985df0cd203c430281e9136a0f94237842681ef177c3168219050634c2064c88f128a253c61f88c480d300cc28d839f0dc100ce383803316be01a458a40338c5201a43838e6109b200cc507850b16322932019c7070c5239845d98069006618c43198729019203dc494888f120e23cc77988c512ca142c3bf8a790f26263c5e880d301aa1aa44a740f781921c1c3148e61176601a401986310e522c4428584a50dc21ae453c40ef8eae03a2064c7070c5239845d98069006618c431987290e1a198c73c892e80eb096c43c40698c52061c16f80330e0e01d437e86fb00d215ec4ed40698e0e00cc0c382df00ea1bec4de84b70cf618cc0648bb300d219744cf845101de2d5c26e80d509be1e6c652847b0d460eaa077c0330e0e061c16f807506fa052c1cb40758cf21aac4ed80750759032633d84b7030e0d4416f8707137a00cc3188529019203dc077818f072e19e435589db0759063e383818705be1a9c019863305360e9c1d589db0d56267c0c740f78192061c16f84b70cf600cc319870701ee1bec32e839708a22d5c1308e8081ef061c38389bd006618c425b8529142a05cc01986ab030e0b7c25b86310c66008c38380f715c20eb21cbc187096e19ec38386fd0df619741cb8ae68193) (ReplayFast.packedGroup 6 0x1bb43fa87f70f6e1f9407f80dd01420e7c63a8173128d03fe65b86ed0ff21f3c3fb87e502de059407f8173928a0e9c4a0416f9106222c1748b8e81ff1fd43db82e502de2d8438c8173154a03fc1c9809718e905be28b8e60804b18a4334800f0156312409286610c9e25bc4b288cb12960094167892f0aa605bc27786ed0fea1edc63a80a1112a0cd628b8c8882df252c4b78553123e232c4b289690dda1fd43fc87b70f9e05bc4aa8b0d152630fc043858f170a22520b7c96f0dda1fec39787f70fca25a44b288b10c3621d442d85bb182e243419a832f18fe0b2412c838d08be1a24141816f07290b3e4658025123e19a44b788b10cc225a40078c490c9e0de42fe83ab108a021c49f83b3137a24341b1897f065e15e43fa84d70f020b3a1d9cc490c9e1984334800f12de232c1d588b112d20d8c38b8579121a135c19782c9012e20b21d5c4b7075625a21bcc4b71196009448f86690cc225a4007864f06f21b8c1d5c51b06c629321bcc8cb004a247c458866912de19844b4800f057a0b9416f8379112a2434155851b17f50096007894b0cd225bc327862b0756203c28e837900490eae6b4889512de24bc2a983ab121a1bb41978a3e875735a416f8a5714721d921d3cbe312250e7e29e8cb312490e5e45f8d4f11d90d466b4862b0a3a0f9c01e8c45028908162bc8a9083a7177c0d68a3d161208140e94341835a064219fc5d50db2176219cc523091e10a219ac61b15ba1c9c5d5890c865b142c25289e50bfa2112055c0ab04e218a2174c88b0b2a2222055c6690cda312433586610bbe209c6788cd5065a3834174829f01562664314432d904e19fc73042618262225208ace531251044e1d68261074d003e33681150226003c19a832d00210cd600785df11c21f7c737433199562552196c5df094e0cb4420833081672f4c5e48d30801f1b14624800f066a129c05985210a1a24ea007c00f066b00644b0400f8cda378c19a89611cc2142c0078bda866b19b408a832d1bc6129c624806712c22f741f78e61094e142c72a8b9b17923afa198c5b51a61044e16381131cde12b45e488e0865b129c21b83e108a5044e163866d083e044c6988ecb1a05044e336841f096a312408985451d960b1e163866d0cd6161c5598018858f0b1c2538018858f19b420f8ecf0a890aae01288ca822b258400c8c49022a19b42538de30a9210dc14dca31052709fc75042698d7a0adc0c58c8284c308fc13440bd819a0b9401186f90f7e02f2059c0b30ade1342128c3b900a1089e05a8e2e842f03344c741f5823a20f465a41ef8582185c54e41ed94be0d1c4c68af90df5078650d8288831f2ac4539417d87861f120b4c32f14e627ec40b4165838e25a206dc03501b5037e28e817081b7142c4f286e305e61c62067c88b0586236203bc435037a013c03b40a385de25ca04fc19f09fa3152043c00510621afc17280870aca008a04dc0050136027c01180870c51027e41886bf05ee1594184409b8d9e001441886bf01360bdc405409b800a008c5f880878a2e129425882e51a5102064c088190fe9001606d8005129e036c6f98005894a00144978831095e12b40b2809b1296225461f89c90f92247c4b48489011a14f404385bf0b8e164c2cb809f12ca05a44978c3f0f721e943f287bd123e25a4244887510b620bc0be81e112421a6410b80a31162061c4ae824f0a32121c55f89a9082223e41fb871d01be041c04040a384a21d0c5cc409f800a225425684a5011a14f44978831095e059404d894b187e27243e4891f12d212242e381690b7e165c2c987b70fea21d442d882f12ca1a244bd8741013e25740148ad9162e0cd439b409f9352281a002c4a51632001425686cc800b20c425784ad094a059404d80db0d76027c2ca854f0a7a05f40c781ed106a217c400889110f22a4c24487cb0f921f343db874b0fca028c25c8a4f0a5e0f141e680050e3a1eac067873483db16542a78c3f13921f2454981c78d8e257a0c7c54f0b2a063c29e8883113e30fc16689c90f9216fc36389d116e2064c4d2418f838e1ef44e487870f921e2c5498aaf110629a444f409f894a12bc41881870b2a153c2cd409b8a7a05f4431883b1012231c43d88bf117622e446584890a9e16545c68d6b0f961f243e688c30f6e1d2c3f284b9097614bc1e283cd013e026c002871d0f561cd40678897030f18b40c740cf8c4a085c345842c810f059406d84a5106205f425686bb010e22dc463887b117e230445d88b91196089c24484ff0a9e07b443680f70f961f3419f8896810f059406d84a5095a033c04381ef0d8e061a0f7c92f129622540468d43135507b62a7859510c1033e06d84a5095a240c4458925128224540508cb303de254c0f688a710e600a406741ed83da036c25684a502ca240c492894112aa222c0508cb303de254c4a88915007620c435f86bb01ee33644be861f097a1ee4365899311b217c417181c90326009c0c841ed81b612b42528165120624944a089551116028465981ef12a6254448a88310d7e1aec25d82610f72264c0f686cb01ee2364067897d0392187c2f8820b131107b625280db124a32cc44580a1095a240c4a081ef12a600a40f641ef9b02342a0b2c0db094a20c40be84ad095e1aec0198cb703de089c0b28903111624944a0895314e602846598d0882cb))) (q (ReplayFast.packedGroup 6 0x12e43dc89c90f4a1f240a2827d11622f3c4b4427d8b2a2e340b242419356247a11fc5950a5e35645c68443075e11741ea42358a1e38aa008c50f0a163604285850f0021089619081c883e30d3c089829c83ab2f0c1de41bd837a06d44fb84d3053e0f8432c41bd854206f415240918d321a7c10a82350e4100060528001012106de1f3862b0a3a10a42128469036d074e50f88af0c6d072e0c987c4839309c411241bd8d7a2e0c32c402b95f20d5401540658bc609f2015c58115f227c40da802b05461af432c83e10c1500ae57c81b50b0227c4266860b088e09f2013c4a50016143c0158065004e17242ba8579134e37fc60d8c0d09a5009e015800b19a2300c01383b107da01346a98ed1131d009e005802b180633445f980650e121c5c252850f1b2213a40e485ab0b5a0134025879b1b861a041f68ceb002e06f401386e305521b02040c6c7010222aa0d3c96f121a257427c8968804f00ec36b8637039607c401382410c910196252800b0a1e069c6c884e90b5a074c0328dc306f5074e28789e503a61b820e4cd2b1aa60d420d3c50f0dc227940e481a703a70b8c31b41c9894a143c60841a78016128c287802b001629e2015c50f0056279437082ef0c6d0196252850f1b2213a42d6802f9b863c3c1f684d28057143c252878d001600ec0158d9109d216ac2d685c90b961e6c6018dc305b2287c31b81cb1c3a08fc0f881af034e01441ee80d28057143c0158a1f0c5100ae28784a5001600ec36b81d30b96134c2678dc1005e12f431b82711d863a640e581c9005500be703857508de143c252878d1b821b5c2aa803b1b8a0194031863707de06bc00b81d503e21a4c115802f0c91074e0058c0f076215d422781750b560fba0bac50f094a1e342aa89a70b1a316a005c00b0a1e14241b1806b0706008c0ba862905e203344fa8d5506d618e20bac50f00d62c7c2e682730bbe28c441881ad0416074c59881750d250eae4b7895d049e252c2a98cec86c7002c58f82f10c6e18a41b183b485731c245e3400b89ce138c17b850f0016026c2a38309097a033424983ab09ba33a42d581e519f21e6c15c89a318c1142638b8b9689c7139c271863689f3020445844e389c6139e68b862889c7143c03580230136128436b84dd09bf033431444dd9482139a250cf130c51001e00384a089b7143c60b42af8faa27b42f686ed07860aba265c5ab0a1112f62d68d72896b115467542d785ae311a24bc04d092e11542ee44b18a160b9416c8a78895b142c3718a1f05ca29e2255c50b15a512a60c98cfc893b16c42d7879a818f142c61680c686f715d4574415386f60df43cd4013893a054c009449d9dba054c00a44938a2225d2247c0d51cf5121e1978c7688ff146c4f544778c0e1fac0da81ad040911b60ac80d888cf214c057445f8e12060a229ca571cc110d63898c9e817b145c05e4433832604fa20fc62b142d107631389ae8827057c552440781a6263a0dbc3e70ab2127450b860d009e06da1fec3e717490fae29086e684fb1784057425b85c6348a063c50b04fa17e41ae863304b61acc06343df8a4e10721e2c5210dc5095e27e861f07a2195412b8d390fc229f21dcc61f0caa06742f943b5906235541d581cb180d0ece2ce8cfa817302e423485ab15750eae2888b84874f047c360439798ba10ca058c38b01610b3e42b82ce84771a4411d43938e663ae21c6c11f15210de62538452840b047c1024187802e061a1b1c27b0ac90d464188ebe868309d41a040a384ea028a19fc83108250cb613c880685d309c427c411f8952047a057c0af1a6104460888d30822f045c69840d381a634c2054c0a91a61029e0538d30823f12ac6984085810a34c2047c08f1a6101ee03d8d30802b005408f40138026047a06cc01301b10b3e455888f1232257c51a8906855b0b443074281910a222463b8892835722942a988a08323342463b418f87fe14542754175989201820b9ca57010d05be0b7806081af0dac06b838682df19a44b58115822a398209bc94b11ca24bc4868553057e063a08ac0dd001218b4055800f0cd219843278245022a32dc7478629179a13bc28986ed0fea1fdc3fc87b70fca1f3c4f18145026e31d44cd8c3f1b3504de09b894a828b05bc44a4137928e25144a089130d0a29fa08ac0090a1e06aa06ec0090c5a02ac624866101ba3984122850b14f22f344c780db0af2300c2518dc30b5a37fa07fc28105550376316862f028900266248629001203742bc80ff06a2129427140ff8cc23124314800901ba02ac3368e61094a081408a80130a3615e42528c0301fe101c6ff8e19026e11a419f41158c5209ec2ef8c49001203742bc8e6101fe33442d685ab0c06263c6f782ad0321037608a86610cd23124004871901b90456624862900120b7c73080ff894a142c42285fd0dc503761968e60801319a474780250156365c01286290156003c334864f0bbe00246b4862b162a1b1c4a288ab022a223c67a80a1059a1fd44c287b70f0213bc25f80c90786305c3048907032620aa004cb150cc2215c01180250c5219a40078c490c9e037400486c7111e05d45528afe8013193c33086691892003c31480250046215c06e80ab0bbe028400489850d9203fa004c85709de140c60b891b1232227c00488fa81ff229449882cd010e2b5c1cb40dd996e) (q (ReplayFast.packedGroup 6 0xe1a05cc0bb024a1c5c486869500e2257409085df002a247c4588625032206b413a86070c161b5c124829d012e0c8409e8131098a0fa405a84cd10422254562820100720b441a081c1039a07743b8872b0eb61e5c2e2835f13ea030407384fb127e02e472781748263177c305801717da3a4c66d8bde81770494038895d0bbe04c40c881cf003202ea0e7c11f0a0211dc41086d7036a06f430583e1015d02ee4a5807112ba048409888b1024a1c5c486825912de177c00a891f0c4a24bc2a980bb0dae073c44a803905a232244188abd11c62b1470a8cfd1a221fd20e7c695002a050a05dc92f0322049434a807112ba177c00a891f1162287c30286070786064c05d889504c2140c69c876a832301c4012895c826301c44ae80250d2a0054098814380163982098c07112ba04844b781250e2e2434465832f11620b242ef8015123e22540a1860b032604c469e876a82872254038895d024225bc0928717121a232c1978015123e050c0aa811f02c30f8414d4155925e006405085030322252a0a1c3c300e22574090896f024a1c5c48688cb065e22c41648015123e238c0a1892f1d2602843dd8503184e2ae449f894b0a9a3b9a0a1c01500e225741f08629080e3982092ce6100e2257409280150c52146c37084a509620f845e48406824b01c44ae812112de00544978125112a398428780191296154c3148c17141e243414188ca824b1a5400a800b1e262c0a090c7090882001a038c695002a247c458807112de1c2415c871105aa238c48688cb033e2d543c1872b1a1a2254081c22f0177002c5814071802a247c45886250dd217a4038892f00320eaa038c695002a17a40138c88802b02ec389896906a22574384896f0ca21c5c48689651162185c20485bb105e00544c987d50fee1f840aa8070802b25941a880bb0e261c2438b81a71196216c4178875116216ec204895d12de24344b4810304e6194430b852314021ffc2f68193078600543778321053a1b5c1788cd30672109400684051769005613988b112d2243412c896f0ca2259430b8875105e216c3fb87fb0fca1cbc152869f02aa1a0c344843f09161eb43d787410e6e050c092816106660e541c882bd05a20b141af82a1112a23946938b09016a029c0e78019002a0cb2081c2590ca2185c47183251a0e363428387f50fee1fbc34387d70fca1cc450087ff0bda1a7c0cb843f09161eb43d7875d0e821cdc0fc836502060c0a05dc52301763be446540bb8c5225941a88c9d0c620d540d3895d1162243415c88e31922193c0fe857d0a460c2c142822f00d21b8473080bb0d761af42f385e5017e12f4069812101290d562918c1715890d4660485230e121c5c4b7890d0bbe009420f8019125e252c2a98ac50c56287c6b488cb112a0cbc51f8a728447191c3258473087102ee64e862b086a02ec111857703f90d3613c8ad7109e047c66d820b00c210e435782a8817702ec21a8c9d0c56088e6cd81a7176e3a3c0e1c1c701021ad205dcc9d057a18ac30884350a4631bc471862914a620140b2810b10b621d448688b112ca232c4a5895d125e225405d825914d20c8c67087f3033e1bec3c187c30ca619542a68af713261cac11187c503b2192c1e581c30856127a085c4350c52148c363810a86232cc4349430b90de0062154cead062d0786293841d164224340f0893d119507864aa8033057e0cbc5d2813f07ce064c65581e0853f20fc14f880d0e310a964b48a8b12190a8e1778b4a853f20fc407871905d60bcc01e81b681e718ac1f389e901e637820a7c70b05d60d3c1d283ad029e13840bc42358a0608d213ec2e5078908fe252850b15d212d4269423581421c7a0f8c32116ed03e6290817b015203e20a6c271029a07c41be88d0844b0f4428184b8843b146c2aa406580ca17dc269412784f22fdc093418f95b2258a093c4a715ae2f244ca831b065a1524627879b10fe2b2a089c279019a2de464182690416261c0c787451ae1042e483895f132222ac12c822f102a1c2453a862b118a05dc4ab819f01762f1c1908edb1c09000e00180498d9a252a001c51702760594277850b0a26145c2878011046a000c0a283c309120124497824f079a0f44010858f02161f2c3fa85c713561bc4376815f05be0c8432785df0c16181436a8112821722c431280390a1624bc244851709de1edc3b687a3187e31d420788cb012e0fd413882d90c7e072418882a11062064c2768d0d01a624341e08397069a0c2a010cb8d0f961f243db87a313da1d2c37886ed043a0082024c4890b2a35643e587c90f6e1e8c4f6874b0de21bb46ab821d0cae008619080210a6214bc09383af009221ac3cf4049891230fc63a80970392218c44b8049007218943d5840f08c210b2001c6e90b06246c33e891f113e243c441800302161f2c3e487b713da30fc63a86f1117204ae04b822482170a9c2e0810b02da2dca085c5c102da23ec2df847d0786042c3db8c3f18ea22e404b827103920a841908e0d032631dc3f787470a5e10ac22d864f02161f5c11f86210bdd042e3e187f51aae08fa001c1451086246c33e881310d2247c487888309721ecc4e487b70ffa1d1c3e487f5025614c429785bf07661bc43768b1708ba1a5c10e87350e0a1d7c533836f085a000c0854145828a22141db892b1142278c3128484828b) (ReplayFast.packedGroup 6 0x25740cf895506462d5473087830efe1cac3c987d316ea044a042c2790406213c1548a8d063a01842f3808509a500de458895d0042232c4b280ed000a147407d890d034e25a412c80790592185c0cf801512aa1dcc3c3872f0fa6077c5aa81c1038a00dc47188e503da09e442781310b022be437b86f304062ce41548a8d063a0d7c1c080610bce3b745fa80f9112904c628e81310642332414883e3012e135a098c279109e1c046668671037e04c435d8de9023d04c65e480ad09a101e630b819f0ada129c20c8079078623943e281270fb6238c3c38b5481f703b407d8df112dd03ee0028021119603b428e8a0512d22594458895d033e00544aa8651140203ac4c9894b0fee351c4718ac5067615ac09340ed802a2574458802111960014076896f01f60b24166890d07be2252095c3750ad1044e1bb889481f722c44ae8021119624bc00c8015000a03b44b7803312d218a44aa808d12ca185c0cf839d0a4e0b941ef890d04b239841bb811303b2238c3b5877f16a903b64aa8019129625940cf80eb01da25a2075c0eb1aad03b64978955003202340b4890d033e2c8444a82cd1ac900860108005002a18a473082d904e2144c0b8805d062a3c4425288311a6a26c469380d501ad00864ae8965000a00544aa88b105d639842898e030112282c4b4896f0c5209c4010894b12b6355c51987f507861f5c5008193053a39dc1cc89f505d23b9406a803d094a133c73d8451084503ae52187f48043008400c40998a9a15ac3938683105100862538f10800b00147304017816a06f2002c023002a001428b8021125e12945628b6304fa085c1728a9f154a03345c2884519d20544134847518960fbc0a985b70e2a204400b82dd06f218dc3368c6c80f30714160819f03de2ee2016c0ed131d00860028015096e008400282f5096e2e5c38a801512aa247c4b48489005a0cc44b784fd004612dc28b8019129601e463a809709be03ea03cc9c90f8e18a202dc019011900b60028543002a12dc010c0bd0c51001648f801512aa22c444a8505013224bc016800500661ea43858969011a001c312848912ba093c57789cb173100163148099002a0cc44b7802d125e255448f88950a0a22c416f805b0786093c1e883cd177e25a42ef8005119609c400c863f1296000c41880210dc62b5c2c78cf119fa23fc64184e511a2034c674840100f21e6c0a98e0d1a4e08f41d1400592de225414282cd0142001456b80e791c60c9c55c407d83261f6202dc099002a0cc44b7802d125e22c448f8895007225542828d390eaa01f402d88ca80fb0b7c16680a101ce130406087b710221fd43f888e280b700b416f8099002a0cc44b7892f12aa247c44a8505116200644a5814509722efc3dc895d12ca33f44c981ca805b0264497801512aa247c44a850509b222c443a882f10b6243402d803312de0cc431482a700fa257452a824f024a00b203ec01511620b444aa816d125e247c01c85050c4e04943aa80e901d6030405088cb05b209c43378c8280b7225448682d112aa05b4497891f0072141443a882f10b625a4312848900b600a44ae824f0bd62e643d087a70f461f544e4873f0ee61cbc3f183b902ce03a4075814703ba34345fa83a100fa08e40cb84650791016e4aa850506620ab44b2402d85a205b401c85050eaa1dac3c987a10f92059c07480eb02c610345cc85c100fa00b423184830ea21d4c39b805b192608e412a4125806625bc49789c913da27344658019129602ee63b812b18e90266458891f112a00e400a89550a0a21d4417885b0a16129456280bb09d237fc060858f024a24340b682d101d21d543ac87570efe1e943e58131006625bc2ad85c112ca15344ad855d19a22ba41e1809711ea05643138a1f11960cbc1488099032905665f98127106d04c64aa8a2912d104966ff84a50a1612dc4de82df1d1a1c2c4f4896f002a255448f89690912163c28284d90c6e177c2408ad711c61f740e988ca81772b14252850b096e22c448f8895007200544aa850509b20fd405d83c3076225944c7861d018210343d087a713da1cfc074890d137a0b7c746870b13d225bc31b829b09020fa430088e31cee04863f888ca81d305b416880e8817712942858ac514f23c4428584ad094a189c0e940718a1612ac53c402f894a142c6ff84e902b600ba00ac07112d21c4c05d851b12ca00545078a2c802b398445888cb00e225a405d84170c4e25740cf803312de259428d8713002a247c25286e1057a048444a8a7900720f0c0ed87c5038a1f6c4728787183a209424b88e319d62b5a090c07112d21c4c7898ac4817702ec038896901721c4c00a841d0942159a05dc07112d21c4c05c8a0f158902e62878e6080e301c42878c8880e301c44ae8025026202e405d8017024a1c5c34a807112ba04842ef8159003209fc1058cdb0c8e088c23986af09ea1a4a0acc0b90d2a01c44ae81210262049438b801512ca006413b800b161904c634a807112ba04844b781250e2e243405c88cb065e22c416480bb04b2177c01281310326200c0c0818502b22b141558e050dae2b020acc18519b6191c2398693049a13d461c8ab4826302ec00b807112ba177c57d860b07d204c41058222826301c44ae85df0c160fa409286070dae2bec05d80170e2e2b1413d8223040e062415982b702b2)))) (q (q (ReplayFast.packedGroup 6 0xa24147800105860b3446b8ce31149007e4f68d47064e1bc42a6864f008a014c3bf82fb094e112400f828f012e135457484d1023a14741f68bf3047636e4026804f026215cc5e584791a3208342fd401f93da351c32783270de215342248053094e30ac22283371382004402187490326007c0cf81990e7a1c943bb8763046e1b2c02b8bc900f6043402c837103f20bfa02bc8cf008e2262022c9ed008a3b140b24045987a1ad4596832713da2704378854d1a8e193c02986c7128a129c02240558bbe02ca029c01913da0c9c363892918ee2512008c01100a617a402a80571631024e37184d1057a2cca02bc0530716015c2f4877f050a0bec36388ac80af004417d8e630c66031a02ac38b0efe27b419384b718e229c463b80190efe27b419386e90126250408d828080a7004434a89ed14e61d241b38a2b025225fc222832900861dfc02989bf1829014e00889ed14e60e2c14282bd0592014c02a88a102ee22a42908ace80ab27b4539897f00220b2c15e86950e920d9c5158129088a0ca4374863300aa046c51d83c51dd50156660865e80a70b2c15f838b0efe27b419386e9096e31c4029805510fa2c9c445871300d9015608d8019196d014e164838b050a05dc45488a70a4a1072008c9ed14e61d241b38a2b025225fc22282ff06520e2c021877f064e0a14029801d00fe1cf439c87350ed21ddc3a6875f00aa05944c0805705120af416482cb014a385463886c9002206ac6c78177190a228a008c0111da62c0c5ac88870a4a2f32008c011169600644a1405782fe030c539812906ce071c5b382110f22016434687fd021a14b4535405593da25fc53984450e920d9c51581290652010c193877f05fe014c04b854d15d23982029c28b051e0b2400f817f02ca1cf44c08124808f326c31982f304ca148428e83a8808b177c22480848087015c02a8053008e010c0228b890d8e21d204cc629000a02641b98018813300140a3895d12d2056430886350032247c2b6856312de2554328848901521af43998437013102a60a3800502b2006431a84a7109e1b04054823f1cc102a600282e302b200646f184a71792058c46589690c6a247c2b18955091215b44b7856b0a9a13240548d23112a0cec28288f901a2163c3ee4163835e09c4150884f015d056600c8147000a25a4171895d0a9a15b46f1856304fa37f44b786df123e00ec38c826303ee064c53741478c52051c7358005179a177c0078605098e00620a3c961028305040024145803239aa0a0c62d12c104f626684c7037904c65e585b90a8104963b480c282433bf437d411392b61bc44b7410f8966050409e810f086e025207dc0a909a503e609088f8810b1ccc360407380e603e438c80850a263be207cc5bb00e600dc204800500322edc58a80fb02ca03e43638e8f1156255c12c86210ca21a6c07640f9962a063c34586851ca622ac4a289570c42194407681b90fee1f9456e843b09161eb46768a6701f103ee0b28037162a00140398bb7003216ec2048e8f01f6394c455894510e221444ab86210b46168432880ed0fee1f945458add0d1a1d043d6848b07a628ca07dc6c70009035e69a80d71a4d01ce78a807281db1b1c3288e530dd901ce01b800501da184400c8073162a38ac65b80f11d1e059435a80190d8e19444558945104621c442886ed0fea1fbc3eb87470a62196c67685ef0796064c0cb819d043e041c47140f9879610b2078c77b1c5503b61758a97010b398c0024037802a001459682df08a500563158015001200642ef8607006e181200ac62b002a18a447b819b143d00de40183e507b6088a00ac62b002a0064012c5df01e219a44018605077e192a010c62b06550056315805d0936017431585df01e219a44da860503d60f941ed80671952088a002c8b1002a255400280210c5600dc4b485df010a24bc01286050c0e0f941ed80ed03061c2c07c893d00ba06d40d68e09188600f444a88e3136a12642d4808d05fa11bc0e48513084d03e601b8005004218ac07685df004a181c30283db07ca0054042856100320fca076c021000a18ac01b85df004a181c30283db07ca005404280ed1006006411140ed800a00840768d69158903b600a8005004200dc042892f12aa225427f85df0c56009430283db07ca181c0da8051035a16a44b78331078612e43db87f50de20c840e48628804b009401040858bbe18ac14f8669142d00de00280210c5600dc46580850a3a0f9c407850119a619d42148aeb092a33da042c015000a008401b88cb010a2434019862b12aa0cc400c86291ad20b6450f889514ae13bc0b6859f024a2912042c62b136d00de0108005006e24345df8e03082900de019896f004200142048015065e0ff41988a730fea338444a81e11a25008600288b112ba0084465819f12ca03b407d890d059200dc019863112de2b1413e803d010a238c4d68beb1cc21e0c2a6899302fa3342042c63104fa232c486803312de0cbc28e82c9033e01e41e189c50f8901e613c8cef08522f0c24883bd065a0e043cd403781f6243400280ed0a3a25744b288b10042232c0cf8969034e096403c80370fb6068c3e2864f078603e44718a2d04f2021438084cf17420d2435d811f0416262c0308310810b160457c8347010903e601088cb116203ec48682c9002a0014076851d12ca) (q (ReplayFast.packedGroup 6 0x129c0ae815b07e22f2c08c8319186610c455a810f00a102a62538160814b0a7c01b40998d8e22aa049c2b708da0aca048c4cf092e0fb2046c64d08e20882042cd850dd901fe01a850b1a4501ee07787ca80ef09c41a78e7480b712942908b87154a05440bd404d87b2133a023cb3f0025006e38482d4800b006c023852300b60014589890d05da25bc026832f125e00644a58c770fea3384647889480b70014023863500b5013600280470036148c50188ca808f001402685df008e232c02ac0ab17b1011e026801b008e177c38b8055000a18b403b896f00f6225468b8019026e04545c0407b8036011c38b890d009a01dc4b7832f00aa055448f4047809a0014036801b0c5a01541a2804680ef0014316845f003501364ae8055123e006c4b286151cca24fc287804d12d201dc3708055125e247c00d800505de0bdc17188cb112a08d40a4865112dd011e0238004809b006c0028713009901de4ae891f12ca185402a8019125e006c38483aa80af181430383e9035206c4102805080ab006c03d8717121a1c244b7805712d2146c0028077138e1b8c4658055130203fc4ae4055800a006c28d80770dc60b8c47289c7119601ec38b890d0e1225bc02b80550fea1e046af81931656006c002851b00ee1b8c1718057004e2c0a03bc01b00ae01dc002407b8036015c28d80050dba01de316806e80ab01542f4801b00df009c730405b8036146c0b5800480ab04544ae40538036014c4ae82c7000a006c2b18045035206c41c640538036381c2b185e917e63b9c644401b9cc2259400d807712d2014c4aa800501b6129401a86110c5a18d44b7895d123e194402a8099099e07d454c868310a9015603b896912aa001400d80db0c6a247c244862d12ba00d44b786510c22014c0eb882f10b621d44a5895b1aae03ac1dd8ced055e1fbc3448687079e0f1c3e487e10e8e29f402d838b10da015202dc215012201bc3bc8a670e8210b408285970a65006e03b896900a6255400281d7125e0064046805b05ee2594035895d0c2601ec17689d7123e093c48684fd09122bbc5038257003501ee03b896912ca014c002805b191201ac4ae861305ee0064497835b0755016e44a895500fe016c03d407f80a6001414686e280f701ec03b896900a62554002862d0c6a257448f8019050e252c3e587f50482355c17989d712dd01ee4aa892f09fe01dc4b48053000a232c17789c714060a8c00c8611049e02341d584b913ae27243e4824080ef014c4aa80050066326c02b892f00ee219c2fc88ca80ef015c02980050c660a3451d8e6080af00141b9862880ab34cc44a40538e36014c2898e6080a70cd402a891f125e13bc4aa8005105e216c43a889500a616943d480330e162574127894b011a25a43cc8aef09120d4c4b287b30f721ef43db81a1140e102c1fb83fb0e8e1e943c388f90fb2193c3298655082230ec37e88cb064202840cc828b020e038c070873b0a6a04b441940538076001402a82f3125e25bc02b862d00a62c6c465805985a62f0202bc96f123e2554002895d00ae347c4b4405785e61c54132863313ba2a0c0fb818100ed015649784ef12aa001448680551196015c17787cb0f921edc4f683350a5201644b783310ede1bc447c832104e600645bb82531295016600280f7049e016c5cf4055866a243448f892f12aa001429480550f960a1c07b836880af247c2778629066a2254465892f12aa00141388965003202344d580330c66015c19081130fea1edc57782970d42257202bc00511960bbc6b18b7712b9015644a892f050a255429d896f00660064046824080a713bc0298e6111ca1ba4198892f0c5a091444a80a1058605142ef894b043231d40c987b70c0e1fd4327853680a71ba4198892f09de0a1431682e31cc228ec0b98895014212ec3db87f50fce03e2000c00112c101162ef8afa8003014c0228043000227b419386e912ba00146a381130ca225a4319841680a7011400089ed064e252c63b892e809b18cc023c28d0dc90116021800112ba02643bf87d5064e00642538045099e2a640494045808600044ae89ed008a3b144b44045896e29340268004808700043bf8043008a011a026c3730fd1011600c8521112a00143168327022a177c57d8605008a064c47282c30511011e021800113da0c9c374894b022631dc28d892e808b0f84261808480871dfc4f680430dc60af46a38d611359010e000814080230bcc5a5400180222edc0008053003f3074596401d8a361072000c05300221dfc19380450002240c38a801d129a007c1448043114e18cc67183eb019d010e16682c111162d8c46c401f8326067c02388a6803b0114008800112061c540298627177e27945814001808a000421980450002189c02983270efe0a2415e89e9051e00742f489ed0de2351c222833713821a5425b801100861d2460a820f0652084c1b8836d060a040403f810d0ec21d3405282cd003e24045df88d6803f2e941f08627094e2cd402a88cf0d6e2262000c9ed064e1bc42a68d47088a193c19b89c1008a1a54029801100861d243bf8001120a250c40f8715182a086c194828f06da025c46d8c67023a1e22000c9ed1a8e0c9c3788445066e270402280530022010c615801f1036240439e87250e2a1ddc3a780010326067c02388a4800312dc3a4877f064e) (ReplayFast.packedGroup 6 0x43c2a9803700060014374805900d6143c04d86b30cfe2f3415e806d112e22dc46382590bbe2b5c4718b451dae0d9c66e406d80061acc02c86e90cfe0af468b8553000a1b1c44780a10fce039a035c00300b2345c067800500ea01ac22b82cb0de901ae0878553000a1b244bc8887065e2bc202cc7170f1100de25b80cb0dd2000c291806b0022107425b8073006e26440028ca70c5614ac2a9806d03d2016400180050dd212dc0358523083a00dc008899100e6329c6cc87f50f021b2c467887d065e09ba02ccb450dda0a6c327805880db2d6c37a8553014234042438a510fea30c446a406b800601ac0368b030a46305a036c6e9096e000c291806b086a01cc00c810f0aa601b40b280850fea1edc6cd8c8f021e37b42a98005186a0d5a036c003000a1ba425b84350a4601cc0368d9a80e7280c039406b80d610d4001406b8dd212dc001806b0032043c2a98523000a01ec5898d9b176e29cc19787f50f02264454383091a9a04ea03dc6e9096e000c03580051b3618a426d806d83862eda035c5231406374c0394059871220c2001c0b10aae12dc002862900061b1c02c806b00da00647318907128a2314455859514ee05a4447812512ad01b603580b10aae0014314800300b218cc36384b70032398c4838945118a09142ca85ce80d702c42ab80050c52000c02c86c70dd212dc13882d90032398c48389450b2a01ac31985f906b60914277888f152a05b412981f1155101ae05880050d8e12dc3148003003225142ca855700b2241c73182d904e222ac0358627024a295c66b853d111e24646418a9502da0b4401c80c100f501ae05880050d8e12dc3148003003225142ca855700b2241c73182d904e21ba44ab806b143e28ec54b84ef111e094c54a406b85b212dc3088631123202f427e83d100fa33f202cc6c7096e3a343d882df177e1c541ae84ef0c2218c44ab88ab1232398c1e8805917661f6425488c480b3188c04f4003826618a40588005096e155c03582d90032043c2ca800306b6166c036805900a9000e00c82d904e21ba403980030046287c50786370e320e6c31f80c9906222ba035c0db0ff21f3c3fa87b70fae01ac31480b1000a12dc2ab8019021e05942ca8a93019200141728a3b0c221b1c45588c516ca255c3288a9a81b718a405880050dd2155c37880db17661c646438d1a81b702c400285570dd212dc37883210c52006408785951b3604ec68d8a73187e2edc3d98c530e8e2a8a035c629016200142ab82e306b6036c03584f10162001425b8019021e16542ab816515261f2c3db80c98d8e0322035c6e9096e00140b28517003203b403586b481b7001425b87f90f9e059400c84f101e22a4a067c4b70031032e00c810e816330f4002406980523a3a00dce8f01b601a4002801b01622d6c384850f0dc2032c19e80330c6d02c6079801b005201d65ad800480d304fc0858e8f01b600cc034816501e6033c730800511c60c8c1b380f7162a1b1c44788ab14e228345b34069821604fc74780db01e61c240a08069000a238c191838b01e61c242dd8075124e2c9c3bf879317c222a408e8ec680eb238c730800506460a141b387090a1e1b8415e807511a60b8c3f68be9114101d6384850f0dc20af40798075019602c203ac7090a1e1b8407980050f0a1dfc39687930d962f8403a82e3029221f203ac075113d0506747803302c904fe15c8e8e823b0b8c37086c914b1042e747871102072edc00240f38066040a06dce8f01b608bc31440db9d1e148c06d86c30216001206dc7110e12148c37088150c6a0b5417c40678a3a314202fc50b094e036c12d8bc9027e101c08e80f307ba303c358805f02f2019c2d3413f8a16334453c856b04e20b9a052cb4d08fd0046315813f140a0044052413f8e2e3272074c03901d104ce7318004802704cc00941398032129c5b74137929e24dc2cc8004824715fc57c856d1992048c0ff40c585c2031415b413198ba3982096c651185e3b12023c2df10220dd40238c528253194463e41138a3a09e442784a507262f241ff833f01a616dc03183810225041e668810715d1046e252850b19a221142c440f58d8e001202cc2eb14ae18b4122803b00b101560c382ef03660a8c08d803b01ea391402a41259ad2145c5e6802300b602f200ac713002a18ac28e83e701f210a42e88cd08013177c004834c823706cc31682ef03e607dc11e8caf15022e9a08cc11f1461008607b80330042005208ac6c90009044e0ab8c7a821f1b34002410d9902192203bc03305b201dc385814f03ce0532059c3af087a1e74059410784ba263a082c51b0e26283a049c27b0125040639980d3190503fe05788ff1b5903e61f38425085211a42028c451b6503ce5a1898e81cb1154607802e812f2ba4668809701ca263a077c27304160e9a00bc52105e2005a075c2f1078a0f8c210825081c721641c340cf8aee146c3848d050bfe21240fe4021806a00cc01081b7019e00f2022c04f13c1003e2ef800f136a011200bc0b5002e092408f40e19d5207ea067c0f3036d01066a282f3101e00ec5a082d30081031e0d6813e818733dc73b40b3887a0f5a033c06705b6054c12f40ab8156129c09c84370bca2f2c6f182031d4e08c462f40ab823202ac59a829318660e04470811901562cd41498c3307020e1458140ab8526))) (q (q (ReplayFast.packedGroup 6 0x3a3c00980351cc1004e009802504f20024747805500ba00c45d0854b037d00c62f380588027009413c818b0d821294730400980120b7c40880251cc2129413c884f16da034a004c0051cc6009413c800900ae1ba4009871916c6213c252850b13ca0e4c5b6825b141e18dc1ff833f008e0e042db401380ae0024374802504f2213c0098061069a179c03786af00620f8c5f9844f080e16cc201803b062e0c641048edd189900ee1c0837f00f900c6037802500261ba4030834d0bce1aec13c884f001201e401880fb099e011c53c845108960e041bf85b3080601f2018c6e90012004c03c806f0d5e0094030834d0bce1aec13c884f00ae142c29085b3080600ec01884d517860754196831d07021e6c321864100d500c601285210a16013c13c884f08a2112c2648031012a021417186db0db2099a042c27919060ad467186331a420c4c35286488063325c018832d00fb052c23d879a80df009400986e900c20d342f3806f1cc101e601280df0a3a18c41728e0100f101be0128279109e00243748113080e046a030c057004a09e442786e9001219947308113196a046a009c05700121ba401282d901be0184009866506863002030c02504f2213c00486bb0bce119c788823f06b216cc201834300c200c41c7814b085e01ae246847a80c309e44fa83070129004e0128279074e1b040778061130e004c4fa40578dd2009413c80dd0bbe0d341d380c700ad018e28280e88013009460e851b0dd2018c5e68009004a146c5e6841d05b2287c2fa8057804a09e406e80ef074e015c1a04063804a307401b8063000a230c03586c91bda1294788403f807e1a4a035c8c3020a00146fe80271cc5018e73080630bd200942528ad700d6307428d81050e2610d47898a79092e33aa035c0250a36129425e8c1d004e132c3cd837f003a366c693830f0486004a031c025183a040a012c025001500fe1bf806a804b3984374801b0256017401f801900c60494012862b005101b647e88a11256249448782ad1109018e03e85130dd2006c02e8033007e0064042806d15ae2db42f2833f01a60e4c1ff806f00c60e0408b8c7a80df1ba400d85b680db00cc036883100de261c0358692810b19c44c681bf010a1aec41884af04160164592898705620ffc275885d011902164c6898304f22b5c5b685e50c76044418e407d811601740438ad7007e1ba400d812b017a006413c807d16da179404286d901a61bf432e8349133e02fc04a8307061a043415d408b80ba021c56b86e90036006413c808b01221bcc0d285910c7630da048c1210db201f2045cad7007e02165b685e5020100fe171803f00161ba4019805d0256006c0d08121010a1b5409980f706b6091401d808b199a1c04025822b1a41022e1a38caf1a41021600589910103398403ec05d010e2b5c5b685e501a63b8c1c9407b81ea24a2005c6d300ea002c7474075800a25b2026caf9009901ce13882b71a6a320a037c5e71a7501b6418820b00c101562c08122809b047c0268054802709e41548013063d01ae13c824704960cb418b80130575016613f8de880af192c323885908e635d202ac11f099e13441f180ad00a1007600e801a808f075426884d308aa162409a8996806f001400e8bb6802b146c5e6880f107e380400a401d800a2cb400e80f512ae003428d8005006e2644040843512bd00de07a801d12ae0014006851b050a00dc3648937004e1acc3898ce30c221b8445688ab09621e0c0cf83c31b4500de006801d0a3600dc64c806e806f003400e803701ea255c00282850dd222ac04081d118b2257c32780470d760d32023c279109e00dc3898f130a362b5c04885750af2370467586670406134c5e1831f063a0e04114814b011500de2b18e071566129c0938ef4803b003400e862d01ba177c02b401d800a1b1c314800d003a001414286e912be22ac02188e3006e0022021c043025d00de0548e06801b0014005cb19000700dc001804700b2003435e806b0a4a0bc400586e300aa179c2f280a70c6e391458181e3018901ae02a8059008e00dc001806b0c22292c05c89c680d7001402a803709e20d5c28184b70032043c314855300d61fd43db806d0d6901ae25b8019021e011c16c8005006e13c400686bd18ee0c8450c86b480ab177c006c047000604c425b80cb006e0164001806b00160154002800d0fea1edc35a8037000a154c036c357044a13c2006c553008e00dc02c800300d6002c02a8c7713660c8455e800d0e1e20c2035c05500b2011c01b8b0305b2045449c89351222033c328861f07a2043c67a85530fea1f5c3db85f3172612fa02ac629006e01640018143000a2edc25b8019021e011c16c863f006e01544f6806b1c2a13cc03688e280ab011c25b82d9006e016402a8cfd032600143b586c7059d01b64188ad680d7011c4e489ed0175016602380030e2639842878ef8808f00dc035862900b2000c00284b70dd20064087835709e2366c2a980a10a0620e43db87f50fe229cc63b88e3176e0c8438b804680d718a401b8003000a3c4c389800b1cc501663148e6100b218b431380cf021e00dc00184b70dd2026c26d800b02ee366c03587e7031901ae3138553006e121c3fa87b700d6224448d80a10a0612ea035c4870ff61cbc3fa87810c5a1f9c00288e304d62f8443c4059819e) (ReplayFast.packedGroup 6 0x3c0c31b400980260004001850b0112001c00882eb13d212942048009003204f4266863717e608fc0518a6d1b79006600980010006142c0448e8f043a03d44a78551000e257c252800f0022339c574888f016e2e3402887c907d227b46ab8956801f000c009800105d600242c7800f003227a4002859501a2012200cc0f500260004001821d026d003e07a80130002000c10e894e801b000c00080130e160d3c01586fe801718b402040078026000400184ab1cc1000e00180130016150c730400380020034009807b00063a3c29f80770c51000600080071cc20064009871516ba0044204850b00e2279c4f28e8d19160394016400780020024730800701a2006c0078539168d006e00d8e61000200240028019000e034424e850b00261ea4008840900522cb402f80cd18c5006e00080190022102400980a51832146c235400780020014009801913d20b7c5964001800e01ec36980751cc6006c2dd804900221024009800911c6142c00285950c520b7c3618e8d13d23a3c2a880f5118a257c00084890f922e342e1888f02be033454f8b8701fa11d401181e502a611342db401b8da6015c00380f51252001400f8012800f000c00d80b10092004c0018e8f0e1612dc002801d0d6a2d04003401d800a1654008854f00063a3c0198aef13921f245498164802300840088e61000a2cb428980130d86002a008c01d004200146f686c7002634dc4af851d00220224747821d053e255c32886291c5600bc01389930fee355c023402780260bac4f48611005e147c01e851d141617bc2f68193078639dc5408bef08a20e64211848f13e9004601780131a6e14740138013002200a2017c01305e6019a014cd9b1d1e0014009800911c6071c59686c701320b7c4ab8be50259009e6f88012804b142c252801305d606f405b89e900ca2cba010c4f10009007626c8e60802b37c474740138c520054012800911c6398400980031d1e00742898991000a00840e386c7118a241c4ab88ab1db60c8c1648036803b3984369801d00aa009a00ec01300063a3c73080f705c60054014401381ea24a407a8e61002a004c00480051db600bc13e812505ca007401f8636805f00944628015002600244718b490f2a1e4c3c080011d1e00d401e8027036e22b200ece61002609f402d841b153d00560178015000a18a473182e3007d00560098005005e00cc74780250012238c00a86c70c523b6c462827d003900560028631002a398a017c033001500a601f802e804b18a400488e3004a006402480590086004c01d853d005200cc7478cb7000623f4442832502da2aa42ca8004805300ec0128029005f00640248043000a01740264029807609c416c80250032016400985df0c7e239c03988ff005e00a45188dad011d01762a78b18809b010c00c8049000a16542cd8b188077398402c802505b209c4004835b14ae01cc78880d501ae2332012c059001200944d0851d007a018401d862905b2287c02e804d0c621aec0498181031207347448a81016e262c07189f510b20362030c4a50c520176012805d13423c4202ec51d0c562762012c05900ba00cc7308035094a00a442986371e2200944f48295015d0176730805d0a163be202ec0130e32209c730803f002901667308009000a004c18a8b2c80af253c02ac6c700e90136138881d01fe320a023c1390091010e00980b0807f004c03f403784b216f2013c0150046004c00488e3120e253c455895f0c52009c01b88c50f7e223c5fa836712c900de00988ab129e241c00488e306460b245ba83010826223a013c6290026002447187950f261e0401388c5115a00040928068804f1db43ab8629123222ac009894f120e005401187bf05b2223c16782d102da141401c8976802b00240198e8f002a189c07a80051db618a400189290a16004c00488e3024a287c462801d969200043c9401580663a3c001802300260024471801511fa24944508019121e249c59b876f0fea1d5c3c08b55117618a43df82d900e622140608062802b00cc747802300261b4c00a8adb01ea241c4a788ab111e2464282807502da0b4400488e317f20d843ca854d0eae025a00acd9b00663a3c01180130012238c6b680010f2600141b386c7165a016c5a4401380260036006801a8027005400981050c51005600a81150026146c4d082a3004e37b200ac0371ada059400a801d112d005600488e3003635b400280150086365a01bc0150c5200fc7304015802a009c4bc8165006e0054013800911c6006c0028367064a1b244518129126900de00a851b057a18dc37140158a36006c37480050012004c00a8bb701320b44314813b04e2089c16b80b51ba208b407584d6802b005400488e3003600145db8165064a0d9c04c81290d69004e009801a802b146c00d8299006e005465c403f894a22ba016c50b094a1344668802d020d00ee28e862b01f100be1cf8e8f196e000c0368928804b142c252802509a60fb41d8802e8063116404140258a1632ea009c0371b3500263148279004a002425380ab000a213c5e4831b065a1e6c4f98e628013001401280090a16398a004c0091d1e004c0188081004a09e4095805d006637f428e81bb009a0d1c338820304660384136403184f2009408c801380123a3c019827900262674105816f007e19da009c0250012)) (q (ReplayFast.packedGroup 3 0x1c4af80130002000c10e894f0022154404e8d56801703d4002893700260004001821d129e004427b800712be122400784b7081217a400b800b001a223c42b88ab1d1e00e42a888770f961f243d1874b17320fe4059852e801303d400180110812014c57f8005800e004c0008003043a0bac00884090a1627a4044800512e2009431b805f0c51001607a800712be004c0008003043a253c28580891d1e001417589e9094a003c00880490aa2006400481090236223c0188b8d0f9227b46ab8e7d12ae019430581ad0191006600980010006142c04482eb13d21294003821d00221024027804b0696011467381070186) (ReplayFast.packedGroup 0 0x12c2000400480488003004c001801501ea002c4ab8005126e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1864535 : (runProg 6 (evenMask 217) (s1864535,get4 s1864535 0) p1864535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h115 h117 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1864535 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3903,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1037 117),Z1783,Z2583⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4019,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1261 121),Z2019,Z2805⟩,⟨⟨Z580,Z4093,Z580,Z580⟩,(R (R Z1451 u25 25) u61 61),Z2237,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z821 65),Z1572,Z2374,Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3926,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),Z1841,Z2660⟩,⟨⟨Z437,Z4037,Z437,Z437⟩,(R Z1319 u122 122),Z2062,Z2890⟩,⟨⟨(R Z630 u69 69),Z4113,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1481,Z2265,Z3320⟩,⟨Z863,Z1628,Z2396,Z3653⟩⟩,⟨⟨⟨Z190,Z3952,Z190,Z190⟩,(R u71 Z1146 71),(R u6 Z1920 6),(R u117 Z2739 117)⟩,⟨⟨Z474,Z4055,Z474,Z474⟩,Z1377,(R Z2143 u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4132,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,(R Z2323 u125 125),Z3382⟩,⟨Z898,Z1687,(R Z2458 u64 64),Z3735⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3980,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1198,(R u7 Z1971 7),(R u117 Z2780 117)⟩,⟨⟨Z535,Z4074,Z535,Z535⟩,Z1409,Z2209,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z742,(R Z4155 u115 115),Z742,Z742⟩,Z1535,Z2351,Z3445⟩,⟨Z979,Z1727,(R u121 Z2522 121),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u117 Z1045 117),Z1799,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z403 65),Z4023,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1291 u25 25) u58 58),Z2028,Z2813⟩,⟨⟨Z599,Z4098,Z599,Z599⟩,Z1459,Z2251,Z3302⟩,⟨(R u65 Z830 65),(R Z1585 u127 127),Z2379,Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3932,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),Z1851,Z2685⟩,⟨⟨Z451,Z4041,Z451,Z451⟩,Z1351,(R u121 Z2098 121),Z2897⟩,⟨⟨(R u6 Z642 6),(R Z4117 u115 115),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1490,Z2271,Z3333⟩,⟨Z875,Z1637,Z2412,Z3661⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3960,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z506,Z4061,Z506,Z506⟩,Z1386,Z2156,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u7 Z704 7),Z4138,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,(R Z2327 u125 125),Z3401⟩,⟨Z926,Z1698,Z2464,Z3759⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3991,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1212,(R u71 Z1991 71),(R u117 Z2784 117)⟩,⟨⟨Z552,Z4078,Z552,Z552⟩,Z1413,(R Z2220 u123 123),Z3158⟩,⟨⟨Z752,(R Z4164 u127 127),Z752,Z752⟩,Z1539,Z2359,Z3495⟩,⟨Z991,Z1736,Z2541,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3913,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),Z1825,Z2647⟩,⟨⟨(R u65 Z411 65),Z4028,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1295 u58 58),Z2043,(R u117 Z2836 117)⟩,⟨⟨Z612,Z4103,Z612,Z612⟩,Z1466,Z2256,Z3306⟩,⟨Z840,(R Z1611 u64 64),Z2383,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3938 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),(R u117 Z1886 117),Z2690⟩,⟨⟨Z459,(R Z4047 u127 127),Z459,Z459⟩,Z1365,(R u121 Z2106 121),Z2907⟩,⟨⟨(R u70 Z664 70),Z4123,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1496,(R (R Z2299 u41 41) u61 61),Z3341⟩,⟨Z884,(R u65 Z1670 65),Z2421,Z3696⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3967 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1170,(R u70 Z1946 70),Z2764⟩,⟨⟨Z513,Z4065,Z513,Z513⟩,Z1392,(R Z2166 u122 122),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u71 Z721 71),Z4143,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1522,Z2332,Z3424⟩,⟨(R Z948 u115 115),Z1707,Z2475,Z3763⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4003 u115 115),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1246 121),(R u71 Z1999 71),(R u117 Z2788 117)⟩,⟨⟨Z561,Z4083,Z561,Z561⟩,Z1417,Z2224,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z772,Z1550,Z2363,Z3514⟩,⟨Z998,Z1744,(R (R Z2565 u49 49) u58 58),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3920,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1074 6),Z1833,Z2653⟩,⟨⟨Z424,Z4033,Z424,Z424⟩,Z1309,Z2054,(R Z2880 u64 64)⟩,⟨⟨Z622,(R Z4107 u115 115),Z622,Z622⟩,(R Z1477 u125 125),Z2260,(R Z3314 u127 127)⟩,⟨Z854,Z1617,Z2388,Z3619⟩⟩,⟨⟨⟨Z161,Z3946,Z161,Z161⟩,(R u7 Z1127 7),(R Z1900 u69 69),(R u117 Z2730 117)⟩,⟨⟨Z468,Z4051,Z468,Z468⟩,(R Z1373 u123 123),(R (R Z2138 u41 41) u58 58),Z2911⟩,⟨⟨(R u70 Z673 70),Z4128,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1508,Z2304,Z3375⟩,⟨Z894,(R u65 Z1679 65),(R Z2433 u127 127),Z3712⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3976,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1181,(R u70 Z1951 70),Z2768⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,Z1405,Z2170,Z3097⟩,⟨⟨(R u71 Z729 71),Z4149,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1528,Z2342,Z3436⟩,⟨Z973,Z1721,Z2485,Z3780⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4015,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1255 121),(R u71 Z2004 71),Z2793⟩,⟨⟨Z575,(R Z4089 u127 127),Z575,Z575⟩,Z1422,Z2230,Z3204⟩,⟨Z787,Z1563,Z2368,Z3545⟩,⟨(R (R Z1027 u5 5) u53 53),Z1751,Z2571,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3904,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1039 117),(R Z1795 u115 115),Z2586⟩,⟨⟨(R u65 Z396 65),Z4020,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1263,Z2022,Z2806⟩,⟨⟨Z583,Z4094,Z583,Z583⟩,(R Z1452 u61 61),Z2238,(R Z3210 u122 122)⟩,⟨(R u65 Z824 65),(R Z1582 u127 127),Z2376,Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3927 u115 115),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),Z1847,Z2663⟩,⟨⟨Z440,Z4038,Z440,Z440⟩,(R Z1320 u122 122),Z2063,Z2892⟩,⟨⟨(R Z631 u69 69),Z4114,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1482,Z2266,Z3321⟩,⟨Z868,Z1634,Z2398,Z3654⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3955,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1148 71),(R u6 Z1923 6),(R u117 Z2745 117)⟩,⟨⟨Z500,Z4056,Z500,Z500⟩,Z1378,Z2145,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z686,Z4133,Z686,Z686⟩,Z1513,Z2324,Z3384⟩,⟨Z902,Z1693,(R Z2459 u64 64),Z3737⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3983,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1200,(R u7 Z1976 7),(R u117 Z2781 117)⟩,⟨⟨Z544,Z4075,Z544,Z544⟩,Z1410,Z2214,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z746,(R Z4156 u115 115),Z746,Z746⟩,Z1536,Z2356,Z3446⟩,⟨Z981,Z1730,(R u121 Z2523 121),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u117 Z1048 117),Z1820,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z405 65),Z4024,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1292 u25 25) u58 58),Z2033,Z2814⟩,⟨⟨(R Z601 u5 5),Z4100,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1460,Z2252,Z3303⟩,⟨(R u65 Z834 65),Z1587,Z2380,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3934,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),Z1852,Z2687⟩,⟨⟨Z453,(R Z4042 u115 115),Z453,Z453⟩,Z1354,(R u121 Z2100 121),Z2898⟩,⟨⟨(R u6 Z647 6),Z4119,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1492,Z2276,Z3335⟩,⟨Z878,Z1638,Z2413,Z3670⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3961,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u70 Z1940 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z507,(R Z4062 u127 127),Z507,Z507⟩,Z1387,Z2158,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u71 Z714 71),(R Z4139 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1518,(R Z2328 u125 125),Z3410⟩,⟨Z929,Z1701,Z2467,Z3760⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3993,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1213,(R u71 Z1993 71),(R u117 Z2785 117)⟩,⟨⟨Z553,Z4079,Z553,Z553⟩,Z1414,(R Z2221 u123 123),Z3178⟩,⟨⟨Z755,Z4165,Z755,Z755⟩,Z1541,Z2360,Z3509⟩,⟨Z992,Z1741,Z2560,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),Z1826,Z2648⟩,⟨⟨(R u65 Z412 65),Z4030,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1297,Z2045,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z613,Z4104,Z613,Z613⟩,Z1468,Z2257,Z3307⟩,⟨Z845,(R Z1612 u64 64),Z2384,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R u117 Z1890 117),Z2691⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,(R Z1370 u123 123),(R u121 Z2107 121),Z2908⟩,⟨⟨(R u70 Z667 70),Z4124,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1497,(R Z2300 u61 61),Z3353⟩,⟨Z886,(R u65 Z1673 65),(R Z2429 u127 127),Z3707⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3968 u115 115),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1172,(R u70 Z1947 70),Z2765⟩,⟨⟨Z516,Z4066,Z516,Z516⟩,Z1402,(R Z2167 u122 122),Z3052⟩,⟨⟨(R u71 Z723 71),Z4145,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1523,Z2335,Z3427⟩,⟨(R Z949 u115 115),Z1710,Z2482,Z3764⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4004 u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1249 121),(R u71 Z2000 71),Z2790⟩,⟨⟨Z567,(R Z4084 u115 115),Z567,Z567⟩,Z1419,Z2225,Z3198⟩,⟨Z777,Z1559,Z2365,Z3515⟩,⟨Z1001,Z1745,(R Z2567 u58 58),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3921,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),Z1835,Z2654⟩,⟨⟨Z425,Z4034,Z425,Z425⟩,Z1312,Z2059,(R Z2881 u64 64)⟩,⟨⟨Z625,Z4109,Z625,Z625⟩,(R Z1478 u125 125),Z2261,(R Z3315 u127 127)⟩,⟨Z856,Z1623,Z2390,Z3620⟩⟩,⟨⟨⟨Z162,Z3947,Z162,Z162⟩,(R u71 Z1139 71),(R u6 Z1909 6),(R u117 Z2733 117)⟩,⟨⟨Z469,Z4052,Z469,Z469⟩,(R Z1374 u123 123),(R (R Z2140 u41 41) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z674 70),Z4129,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1509,Z2306,Z3376⟩,⟨Z895,(R u65 Z1681 65),Z2435,Z3713⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3977 u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1184,Z1952,Z2770⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,Z1406,Z2200,Z3098⟩,⟨⟨(R u71 Z730 71),Z4151,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,Z2343,Z3437⟩,⟨Z975,Z1722,Z2486,Z3783⟩⟩,⟨⟨⟨Z368,Z4016,Z368,Z368⟩,(R u121 Z1257 121),Z2005,Z2794⟩,⟨⟨Z577,Z4090,Z577,Z577⟩,Z1428,Z2232,(R (R Z3205 u122 122) u125 125)⟩,⟨Z789,Z1565,Z2369,Z3546⟩,⟨Z1032,Z1752,Z2573,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,(R Z1796 u115 115),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z399 65),Z4021,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2023,Z2811⟩,⟨⟨Z584,Z4095,Z584,Z584⟩,(R (R Z1453 u25 25) u61 61),Z2241,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u65 Z826 65),(R Z1583 u127 127),Z2377,Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3928 u115 115),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),Z1849,Z2666⟩,⟨⟨Z443,Z4039,Z443,Z443⟩,(R Z1321 u122 122),(R u121 Z2093 121),Z2894⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,Z1485,Z2268,Z3327⟩,⟨Z872,Z1635,Z2409,Z3656⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3956,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1150 71),(R u6 Z1925 6),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z503,(R Z4057 u115 115),Z503,Z503⟩,Z1380,Z2152,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u7 Z694 7),(R Z4134 u115 115),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,(R Z2325 u125 125),Z3385⟩,⟨Z907,Z1695,(R Z2460 u64 64),Z3746⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3984,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1207,(R u7 Z1978 7),(R u117 Z2782 117)⟩,⟨⟨Z550,(R Z4076 u127 127),Z550,Z550⟩,Z1411,(R Z2217 u123 123),(R Z3103 u123 123)⟩,⟨⟨Z749,(R (R Z4157 u115 115) u127 127),Z749,Z749⟩,Z1537,Z2357,Z3454⟩,⟨Z987,Z1731,(R u121 (R u117 Z2531 117) 121),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),Z1823,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z408 65),Z4025,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1293 u25 25) u58 58),Z2040,Z2815⟩,⟨⟨(R Z602 u5 5),(R Z4101 u127 127),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,Z2253,Z3304⟩,⟨(R u65 Z835 65),(R Z1609 u64 64),Z2381,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3936,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R (R Z1875 u5 5) u53 53),Z2688⟩,⟨⟨Z454,Z4044,Z454,Z454⟩,Z1356,(R u121 Z2102 121),Z2902⟩,⟨⟨Z656,Z4121,Z656,Z656⟩,Z1493,Z2280,Z3337⟩,⟨Z880,Z1639,Z2415,Z3689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3964,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u70 Z1941 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z510,Z4063,Z510,Z510⟩,Z1389,Z2161,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u71 Z717 71),Z4140,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1519,Z2329,Z3415⟩,⟨Z935,Z1704,Z2471,Z3761⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3997,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1214,(R u71 Z1994 71),(R u117 Z2786 117)⟩,⟨⟨Z556,Z4081,Z556,Z556⟩,Z1415,(R Z2222 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z758,(R Z4166 u127 127),Z758,Z758⟩,Z1547,Z2361,Z3510⟩,⟨Z993,Z1742,(R (R Z2562 u49 49) u58 58),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),Z1828,Z2650⟩,⟨⟨Z417,(R Z4031 u127 127),Z417,Z417⟩,Z1298,Z2049,Z2859⟩,⟨⟨Z616,Z4105,Z616,Z616⟩,Z1471,Z2258,Z3308⟩,⟨Z847,(R Z1613 u64 64),Z2385,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1120 7),(R u117 Z1892 117),Z2693⟩,⟨⟨Z463,Z4049,Z463,Z463⟩,(R Z1371 u123 123),(R u121 Z2109 121),Z2909⟩,⟨⟨(R u70 Z668 70),Z4125,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1499,(R (R Z2301 u41 41) u61 61),Z3372⟩,⟨Z889,(R u65 Z1675 65),(R Z2431 u127 127),Z3708⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3972,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1174,(R u70 Z1949 70),Z2766⟩,⟨⟨Z519,Z4067,Z519,Z519⟩,Z1403,(R Z2168 u122 122),Z3095⟩,⟨⟨(R u71 Z726 71),(R Z4146 u127 127),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,Z2340,Z3433⟩,⟨(R Z950 u115 115),Z1716,Z2483,Z3776⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4013 u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1251 121),(R u71 Z2002 71),Z2791⟩,⟨⟨Z568,Z4086,Z568,Z568⟩,Z1420,Z2227,Z3199⟩,⟨Z778,Z1561,Z2366,Z3517⟩,⟨Z1002,Z1746,Z2568,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3924,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),Z1837,Z2657⟩,⟨⟨Z431,Z4035,Z431,Z431⟩,(R Z1317 u122 122),Z2060,(R Z2884 u64 64)⟩,⟨⟨(R Z627 u69 69),Z4111,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1479 u125 125),Z2263,Z3317⟩,⟨Z858,Z1624,Z2392,Z3632⟩⟩,⟨⟨⟨Z188,Z3948,Z188,Z188⟩,(R u71 Z1142 71),(R u6 Z1912 6),(R u117 Z2736 117)⟩,⟨⟨Z472,Z4053,Z472,Z472⟩,Z1375,(R (R Z2141 u41 41) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z676 70),Z4130,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1510,Z2311,Z3378⟩,⟨Z896,(R u65 Z1682 65),Z2450,Z3715⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3978 u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1190,(R u7 Z1962 7),Z2771⟩,⟨⟨Z527,(R Z4071 u115 115),Z527,Z527⟩,Z1407,Z2203,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),(R Z4152 u127 127),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1533,Z2345,Z3439⟩,⟨Z976,Z1724,Z2487,Z3816⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4017,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1258 121),Z2011,Z2796⟩,⟨⟨Z578,Z4091,Z578,Z578⟩,Z1431,Z2234,(R (R Z3206 u122 122) u125 125)⟩,⟨Z792,Z1566,Z2371,Z3563⟩,⟨(R u117 Z1034 117),Z1774,Z2579,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u117 Z1043 117),(R Z1798 u115 115),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z402 65),Z4022,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1286,Z2025,Z2812⟩,⟨⟨Z590,(R Z4096 u115 115),Z590,Z590⟩,Z1457,Z2250,Z3301⟩,⟨(R u65 Z828 65),(R Z1584 u127 127),Z2378,Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3931,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),Z1850,Z2684⟩,⟨⟨Z450,Z4040,Z450,Z450⟩,Z1322,(R u121 Z2096 121),Z2896⟩,⟨⟨(R u6 Z641 6),Z4116,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1488,Z2269,Z3331⟩,⟨Z873,Z1636,Z2410,Z3660⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3958,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z504,Z4059,Z504,Z504⟩,Z1381,Z2154,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,(R Z2326 u125 125),Z3386⟩,⟨Z925,Z1696,(R Z2461 u64 64),Z3756⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3986,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1210,(R u71 Z1988 71),(R u117 Z2783 117)⟩,⟨⟨Z551,Z4077,Z551,Z551⟩,Z1412,(R Z2219 u123 123),(R Z3104 u122 122)⟩,⟨⟨Z751,Z4163,Z751,Z751⟩,Z1538,Z2358,Z3472⟩,⟨Z990,Z1733,(R u121 (R u117 Z2532 117) 121),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3912,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,Z1824,Z2613⟩,⟨⟨(R u65 Z409 65),(R Z4026 u115 115),(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1294 u25 25) u58 58),Z2042,(R u117 Z2835 117)⟩,⟨⟨Z610,Z4102,Z610,Z610⟩,Z1465,Z2255,Z3305⟩,⟨(R u65 Z837 65),(R Z1610 u64 64),Z2382,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3937 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),(R u117 Z1881 117),Z2689⟩,⟨⟨Z457,Z4046,Z457,Z457⟩,Z1362,(R u121 Z2104 121),Z2906⟩,⟨⟨(R u70 Z661 70),(R Z4122 u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1494,(R (R Z2297 u41 41) u61 61),Z3339⟩,⟨Z882,(R u1 Z1647 1),Z2419,Z3690⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3966,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,(R u70 Z1944 70),Z2753⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1391,(R Z2164 u122 122),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u71 Z720 71),(R Z4141 u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1520,Z2330,Z3417⟩,⟨(R Z947 u115 115),Z1705,Z2472,Z3762⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4000,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1215,(R u71 Z1997 71),(R u117 Z2787 117)⟩,⟨⟨Z560,Z4082,Z560,Z560⟩,Z1416,Z2223,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z761,(R Z4167 u127 127),Z761,Z761⟩,Z1549,Z2362,Z3512⟩,⟨Z994,Z1743,(R (R Z2563 u49 49) u58 58),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3918,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),Z1829,Z2651⟩,⟨⟨Z421,Z4032,Z421,Z421⟩,Z1307,Z2051,Z2862⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,(R Z1476 u125 125),Z2259,Z3309⟩,⟨Z849,Z1615,Z2386,Z3617⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u7 Z1124 7),(R u117 Z1895 117),(R Z2696 u115 115)⟩,⟨⟨Z466,Z4050,Z466,Z466⟩,(R Z1372 u123 123),Z2117,Z2910⟩,⟨⟨(R u70 Z670 70),(R Z4126 u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2303,Z3373⟩,⟨Z892,(R u65 Z1676 65),(R Z2432 u127 127),Z3710⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3974,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1178,(R u70 Z1950 70),Z2767⟩,⟨⟨Z521,Z4068,Z521,Z521⟩,Z1404,(R Z2169 u122 122),Z3096⟩,⟨⟨(R u71 Z727 71),(R Z4147 u115 115),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1526,Z2341,Z3434⟩,⟨Z951,Z1718,Z2484,Z3778⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4014 u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1252 121),(R u71 Z2003 71),Z2792⟩,⟨⟨Z574,Z4088,Z574,Z574⟩,Z1421,Z2228,Z3200⟩,⟨Z786,Z1562,Z2367,Z3524⟩,⟨Z1003,Z1749,Z2570,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3925,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),Z1839,Z2659⟩,⟨⟨Z434,Z4036,Z434,Z434⟩,(R Z1318 u122 122),Z2061,(R Z2885 u64 64)⟩,⟨⟨(R Z628 u69 69),(R Z4112 u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1480 u125 125),Z2264,Z3318⟩,⟨Z860,Z1625,Z2394,Z3635⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,(R u71 Z1144 71),(R u6 Z1918 6),(R u117 Z2738 117)⟩,⟨⟨Z473,Z4054,Z473,Z473⟩,Z1376,(R (R Z2142 u41 41) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z677 70),(R Z4131 u127 127),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1511,Z2317,Z3380⟩,⟨Z897,(R u65 Z1685 65),(R Z2456 u64 64),Z3733⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3979,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1194,(R u7 Z1968 7),(R Z2776 u53 53)⟩,⟨⟨Z532,Z4073,Z532,Z532⟩,Z1408,Z2205,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z739,(R Z4154 u115 115),Z739,Z739⟩,Z1534,Z2346,Z3441⟩,⟨Z977,Z1725,(R u121 (R u117 Z2519 117) 121),Z3823⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4018,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1260 121),Z2016,Z2797⟩,⟨⟨Z579,Z4092,Z579,Z579⟩,(R (R Z1450 u25 25) u61 61),Z2236,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z798 1),Z1571,Z2372,Z3564⟩,⟨Z1035,Z1777,Z2580,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1864535 ok1864535)
