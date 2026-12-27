import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3326221) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 16107044881) (lf 127005875364007) (lf 127005875364007)) (lf 35738222010417) (lf 6376054815)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 138550679928886) (lf 3154468903) (lf 3154468903)) (lf 40136939708425) (lf 66527500738633)) (node (node (lf 88520954929301) (lf 3252619) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639143) (lf 17046683748) (lf 12416639143) (lf 12416639143)) (lf 5436465227) (lf 69826572574827)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 48934106505241) (lf 8121032793))) (node (node (node (lf 565253) (lf 3522841) (lf 565253) (lf 565253)) (node (lf 128104447385737) (lf 119856968712216) (lf 128104447385737) (lf 128104447385737)) (lf 5033746499) (lf 1144036915530088654)) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 117660629778496) (lf 62125695688745) (lf 62125695688745)) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 3539325) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136297) (lf 14966972615) (lf 132507192090799)) (node (node (lf 106113677910173) (lf 13422362631) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021021) (lf 119311307448473) (lf 2089087))) (node (node (node (lf 79790579942186610048679940) (lf 3522857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204227498147) (lf 11275108392) (lf 129204227498147) (lf 129204227498147)) (lf 918844288368394372) (lf 7315693605)) (node (node (lf 30238247673875) (lf 3375457) (lf 30238247673875) (lf 30238247673875)) (node (lf 8855301943827497320592) (lf 136352864600136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416455883) (lf 130857723322570)) (node (node (lf 1286173) (lf 10201636888) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 12544200349672429617172) (lf 9372022478413690945710)) (node (node (lf 55528088969251) (lf 16643981319) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 122060556427466) (lf 17114800369))) (node (node (node (lf 1679517) (lf 3359035) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 128654940913716) (lf 7315365933) (lf 7315365933)) (lf 98531217821735768159698950) (lf 127558852591782)) (node (node (lf 118209782145171) (lf 3359083) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622757) (lf 131955757547606) (lf 12416622757) (lf 12416622757)) (lf 7315497035) (lf 110016824868412175078228012)) (node (node (lf 12684861589) (lf 14362386518) (lf 12684861589) (lf 12684861589)) (lf 33539064422427) (lf 12617996333166656798742) (lf 16175177937)) (node (node (lf 56628003282983) (lf 12885426193) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117039) (lf 121510733455565) (lf 3326211)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 16912449553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568160) (lf 69825364451415)) (node (node (lf 401425) (lf 3375433) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 57729259986953) (lf 66528037642281)) (node (node (lf 119309428007063) (lf 3449251) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292311) (lf 138553901154406) (lf 12819292311) (lf 12819292311)) (lf 5302214727) (lf 62129856897103)) (node (node (lf 14966579351) (lf 10200743943) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 5973385241) (lf 16711884985))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 131951596797976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 1144036915261587614)) (node (node (lf 46732801155093) (lf 3424599) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446957) (lf 128655746220096) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443769540) (lf 1117020816129196200)) (node (node (lf 10404368998033204142098) (lf 3441023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023605) (lf 1712209) (lf 140203907735759)) (node (node (lf 864779649745649808) (lf 14362001415) (lf 864779649745649808) (lf 864779649745649808)) (lf 139101174472877) (lf 1794139) (lf 210015244501054))) (node (node (node (lf 6198790635083801870468) (lf 3211569) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167022243) (lf 136350717116456) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 61029808136231)) (node (node (lf 47832447000599) (lf 3490145) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482915) (lf 119860995244116) (lf 1482915) (lf 1482915)) (lf 129207314784459) (lf 130857655943338)) (node (node (lf 6241361947) (lf 12080685108) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 121510330671253) (lf 62129856716849)) (node (node (lf 88253503491431971867082756) (lf 17046683655) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956087) (lf 122060489179290) (lf 16980582593))) (node (node (node (lf 385041) (lf 3277117) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 139650057355316) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 62129454243941)) (node (node (lf 7896026202252887867526) (lf 3539307) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 14630551642) (lf 103916265447589) (lf 103916265447589)) (lf 7315628109) (lf 132507057873069)) (node (node (lf 1302559) (lf 1089636) (lf 1302559) (lf 1302559)) (lf 1414164371814563866) (lf 122060287959238) (lf 1024121)) (node (node (lf 56628540137507) (lf 14227767313) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 139103053766813) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3490067) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 92369177608216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12953575613) (lf 69825364418591)) (node (node (lf 1450129) (lf 3490121) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877768) (lf 132506789404873)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515577) (lf 138554169589866) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 69826438324327)) (node (node (lf 2214846493) (lf 12080021511) (lf 2214846493) (lf 2214846493)) (lf 95509714816837451367415836) (lf 66526426767385) (lf 8389501021))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (node (lf 32438613270563) (lf 98967321215016) (lf 32438613270563) (lf 32438613270563)) (lf 55530505183301) (lf 6241853521)) (node (node (lf 117110136283283) (lf 3359067) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645491191824) (lf 139650862661696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443753096) (lf 59930564976683)) (node (node (lf 120409073885339) (lf 57349) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 62127843418185) (lf 131407411994799)) (node (node (lf 2886000675) (lf 819207) (lf 2886000675) (lf 2886000675)) (lf 7084401006900703232156) (lf 1558297154291458122) (lf 17114718431))) (node (node (node (lf 368657) (lf 3391797) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 13208364209916567142438)) (node (node (lf 47832447049751) (lf 3391845) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499283) (lf 131955623329876) (lf 1499283) (lf 1499283)) (lf 129207314768067) (lf 62129722712141)) (node (node (lf 6241361941) (lf 12483338298) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 118761551593620) (lf 13577312605488510992432)) (node (node (lf 99517413531813) (lf 11274616849) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 8389369947) (lf 139654621692096))) (node (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 116560447045686) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 66528037642343)) (node (node (lf 31338296188951) (lf 3375473) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772698647) (lf 136354072559706) (lf 31339772698647) (lf 31339772698647)) (lf 14832738507) (lf 139104396091565)) (node (node (lf 2080595991) (lf 15704563818) (lf 2080595991) (lf 2080595991)) (lf 12685107355) (lf 122060220711062) (lf 1024101)) (node (node (lf 96218610196643) (lf 14630469649) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751548590) (lf 1135028616763637916) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 105563317338136) (lf 128105521160359) (lf 128105521160359)) (lf 12953460897) (lf 140202699612367)) (node (node (lf 1234000593027235859) (lf 3342667) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 7969822190145161560200) (lf 3416479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558569) (lf 139654083887216) (lf 35737953558569) (lf 35737953558569)) (lf 16040730831) (lf 69826438291503)) (node (node (lf 2214830105) (lf 12482723847) (lf 2214830105) (lf 2214830105)) (lf 139101174472891) (lf 136903762043081) (lf 16980484317))) (node (node (node (lf 1368199) (lf 3375401) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 109962437656616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 1585318752055656480)) (node (node (lf 117110136348821) (lf 3539291) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 13422592072) (lf 106114751783081) (lf 106114751783081)) (lf 58829979607107) (lf 1630363545428901930)) (node (node (lf 837756402579759250) (lf 1187845) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 132505178579145) (lf 140203773452463)) (node (node (lf 1368227) (lf 15704342535) (lf 1368227) (lf 1368227)) (lf 9298023808193998979228) (lf 1558297154224209946) (lf 140203706269886))) (node (node (node (lf 1286289) (lf 3424567) (lf 1286289) (lf 1286289)) (node (lf 3288703013) (lf 117659824472116) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 128108608413863)) (node (node (lf 100615985504407) (lf 3424615) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 1053962173398212802) (lf 59930565189677)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 7084382990303170461848) (lf 1540282755513507910) (lf 16175194349)) (node (node (lf 1368103) (lf 12214255633) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 6241820701) (lf 3195139))) (node (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 84628054252200188107210772) (lf 3482023) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1396149973103861782) (lf 15704342628) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 5973401673) (lf 827445)) (node (node (lf 127005338443943) (lf 15435874321) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 8523604059) (lf 3195149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6715398561535624495238) (lf 16107315312) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738222010401) (lf 8523604047)) (node (node (lf 1187857) (lf 3211591) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 139650191573046) (lf 4228243495) (lf 4228243495)) (lf 48933703852103) (lf 66527500738601)) (node (node (lf 84122774184073) (lf 3375481) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 128658296356966) (lf 105015777091751) (lf 105015777091751)) (lf 5436465223) (lf 62129856929871)) (node (node (lf 12819095707) (lf 1187847) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 66526426882073) (lf 1693419987324829752))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 10201366552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1450199766641705027) (lf 1004422578034032798)) (node (node (lf 1237139) (lf 3424597) (lf 1237139) (lf 1237139)) (node (lf 62126769446959) (lf 119859653066816) (lf 62126769446959) (lf 62126769446959)) (lf 128107132035269) (lf 1117024664621465800)) (node (node (lf 50031738740763) (lf 3359103) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 16040714439) (lf 140203907735783)) (node (node (lf 106113677910169) (lf 13422878792) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 136903762026649) (lf 69826438225983))) (node (node (node (lf 79791760533807327459983364) (lf 3195179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 126455112319016) (lf 129205167038635) (lf 129205167038635)) (lf 954873085387358340) (lf 59930162274341)) (node (node (lf 47830433718291) (lf 3408225) (lf 47830433718291) (lf 47830433718291)) (node (lf 8855301943827497287824) (lf 138551887888456) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206509478091) (lf 130857723322538)) (node (node (lf 2214830107) (lf 11274616837) (lf 2214830107) (lf 2214830107)) (lf 136901614297241) (lf 121510599237829) (lf 1974385)) (node (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956091) (lf 122060556427418) (lf 17114800321))) (node (node (node (lf 1679533) (lf 3391803) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 131953475846196) (lf 11879686315) (lf 11879686315)) (lf 113812943986883) (lf 1071984270166769830)) (node (node (lf 118209782210711) (lf 3391851) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622741) (lf 136353804124246) (lf 12416622741) (lf 12416622741)) (lf 6241787981) (lf 110016824881924623227781164)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 1414164371881812010) (lf 1540282755446259734) (lf 16175177905)) (node (node (lf 56628540153895) (lf 12886089792) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117023) (lf 139103053766869) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 89464347790445215167578120) (lf 16912621692) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238779502624) (lf 52232909938719)) (node (node (lf 663569) (lf 3408201) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485877828) (lf 62129453998121)) (node (node (lf 119307280490633) (lf 3473785) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282290327) (lf 139653412798566) (lf 12282290327) (lf 12282290327)) (lf 7449731147) (lf 62129856897071)) (node (node (lf 14966841503) (lf 10201653272) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 8120901705) (lf 136904835801273))) (node (node (node (lf 1105927) (lf 3408159) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 136349643374616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 111063963566275) (lf 6376104025)) (node (node (lf 83418980840616371656237060) (lf 3473751) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62126769446953) (lf 131954281152576) (lf 62126769446953) (lf 62126769446953)) (lf 7969930299079227113608) (lf 1117024664621220008)) (node (node (lf 102815008792731) (lf 3473791) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 5436465225) (lf 140203907735727)) (node (node (lf 864779649745617040) (lf 14362402902) (lf 864779649745617040) (lf 864779649745617040)) (lf 139101174472861) (lf 52233044189259) (lf 1720444884026638398))) (node (node (node (lf 7379382255801213173892) (lf 3244337) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837765199746654370) (lf 138549740404776) (lf 837765199746654370) (lf 837765199746654370)) (lf 43435608825923) (lf 1612349146718330950)) (node (node (lf 30238650327059) (lf 3514795) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482899) (lf 14227898452) (lf 1482899) (lf 1482899)) (lf 120410416439491) (lf 1941613)) (node (node (lf 4093911069) (lf 12214255621) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 120960776315076) (lf 62129722499121)) (node (node (lf 95119098552483) (lf 17046757502) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 1810525) (lf 16980517057))) (node (node (node (lf 647185) (lf 3309885) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 66527500755045)) (node (node (lf 7896026205551489900678) (lf 3309933) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996881045) (lf 126458467762266) (lf 103915996881045) (lf 103915996881045)) (lf 100344827939109294114947140) (lf 139104127639757)) (node (node (lf 2214846491) (lf 15435874309) (lf 2214846491) (lf 2214846491)) (lf 12819341499) (lf 122060287959190) (lf 991333)) (node (node (lf 56628540203047) (lf 14228267092) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 139103053717709) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 98966247473176) (lf 97318121824421) (lf 97318121824421)) (lf 12953559225) (lf 122610245099727)) (node (node (lf 1712273) (lf 3539273) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (lf 99135754527527676485861384) (lf 132506789404841)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558581) (lf 139653681234026) (lf 35737953558581) (lf 35737953558581)) (lf 14027448523) (lf 69826438324303)) (node (node (lf 35736342749209) (lf 12080701492) (lf 35736342749209) (lf 35736342749209)) (lf 95509714830349899516968988) (lf 119311441764553) (lf 8389500989))) (node (node (node (lf 581639) (lf 3211559) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 100066832859176) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 6241853473)) (node (node (lf 99516339658901) (lf 3391835) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645356941328) (lf 116561655005256) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1663051) (lf 61030076604459)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023577) (lf 7583965261) (lf 140203773485263)) (node (node (lf 11476967587) (lf 1106020) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 1558297154291458074) (lf 17114718399))) (node (node (node (lf 630801) (lf 3424565) (lf 630801) (lf 630801)) (node (lf 3288703019) (lf 105565196386356) (lf 3288703019) (lf 3288703019)) (lf 56630151028807) (lf 1612349146650951718)) (node (node (lf 84022336846697872777953286) (lf 3424613) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1532067) (lf 136353669906516) (lf 1532067) (lf 1532067)) (lf 981897982156300482) (lf 62129722712109)) (node (node (lf 6241624093) (lf 12885426181) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 120960574849172) (lf 13577312605488510795824)) (node (node (lf 774711505958748292) (lf 11275477032) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216705567) (lf 6241869853) (lf 138555110064320))) (node (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 117659958689846) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 62129454243913)) (node (node (lf 48930482233367) (lf 3408241) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 138553095848026) (lf 34638307581975) (lf 34638307581975)) (lf 15906480331) (lf 1135039063399416012)) (node (node (lf 4228112407) (lf 16107044869) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 1777753) (lf 1024085)) (node (node (lf 100616656707747) (lf 14630920282) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548574) (lf 1826911) (lf 3227913)))) (node (node (node (node (lf 73733) (lf 3424537) (lf 73733) (lf 73733)) (node (lf 128104447402121) (lf 109961363914776) (lf 128104447402121) (lf 128104447402121)) (lf 7121298999747529801888) (lf 140202699612319)) (node (node (lf 10134659219) (lf 3457357) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 128107668906183) (lf 136905372803273)) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 138555109113976) (lf 35737953558553) (lf 35737953558553)) (lf 13893198023) (lf 132507192090855)) (node (node (lf 4362346525) (lf 12483354682) (lf 4362346525) (lf 4362346525)) (lf 103916399665325) (lf 119311441666201) (lf 16980484285))) (node (node (node (lf 1630343) (lf 3424553) (lf 1630343) (lf 1630343)) (node (lf 96218878664867) (lf 116559507521576) (lf 96218878664867) (lf 96218878664867)) (lf 117111747289283) (lf 1585318752055590944)) (node (node (lf 6641530511650192507012) (lf 3178845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 126457259802696) (lf 106114751766697) (lf 106114751766697)) (lf 12175256455500821782594) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 1089553) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 1080978823360118928) (lf 8855513644349823500462)) (node (node (lf 1400995) (lf 15704580202) (lf 1400995) (lf 1400995)) (lf 1564735) (lf 122610379350219) (lf 17114833145))) (node (node (node (lf 1417361) (lf 3473719) (lf 1417361) (lf 1417361)) (node (lf 4094042157) (lf 119858847760436) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 131407143297191)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661720085) (lf 14362116182) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 68727060930661)) (node (node (lf 14832345243) (lf 14227767301) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433594024) (lf 12617996333166656798742) (lf 16175194345)) (node (node (lf 30239321546787) (lf 12215001142) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 8389369933) (lf 3219847))) (node (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 128655075131446) (lf 3288719403) (lf 3288719403)) (lf 8486466157489772093574) (lf 66528037642341)) (node (node (lf 84628054252196339615170568) (lf 3506545) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1396146674501730326) (lf 16107044964) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 12550758555) (lf 8120901719) (lf 696373)) (node (node (lf 127005875314855) (lf 15436226662) (lf 127005875314855) (lf 127005875314855)) (lf 1581121) (lf 6376087583) (lf 3244301))))) (node (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 16643981329) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35737953509409) (lf 8523603999)) (node (node (lf 139273) (lf 3227975) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 105565599039546) (lf 7449468967) (lf 7449468967)) (lf 57729796874311) (lf 57731139051561)) (node (node (lf 101715094462613) (lf 3408249) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 131956831289446) (lf 101717107859607) (lf 101717107859607)) (lf 6376005711) (lf 62129856929839)) (node (node (lf 14966579355) (lf 1105937) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 5973385289) (lf 16712016089))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 126454038577176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 1144036915530088606)) (node (node (lf 1269907) (lf 3359063) (lf 1269907) (lf 1269907)) (node (lf 35737416605737) (lf 12885721152) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906181) (lf 1117024664621465768)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542185) (lf 16040845519) (lf 132507192058063)) (node (node (lf 106113677893785) (lf 14227767303) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 136903761928345) (lf 210015244632158))) (node (node (node (lf 79791760605864921497911300) (lf 3260715) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361715875) (lf 128654135607336) (lf 129204361715875) (lf 129204361715875)) (lf 954875284410613892) (lf 13134568226422339960868)) (node (node (lf 30238650343447) (lf 3440993) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499317) (lf 139651399532616) (lf 1499317) (lf 1499317)) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 1946378261) (lf 11275378728) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 121510599237781) (lf 62129856946225)) (node (node (lf 55528357437477) (lf 16912449543) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 999920078253801626) (lf 17114734785))) (node (node (node (lf 918828892453732484) (lf 3506491) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (lf 118210990497987) (lf 130857387475110)) (node (node (lf 6715326495144419672198) (lf 3441003) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058197) (lf 138552827412566) (lf 12685058197) (lf 12685058197)) (lf 7315529805) (lf 139104396091627)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 1414164371881811994) (lf 122610110881991) (lf 16175145169)) (node (node (lf 30239724199971) (lf 13422362641) (lf 30239724199971) (lf 30239724199971)) (lf 140200551866551) (lf 121510733455517) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 89464347826474012186542088) (lf 17046683665) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238511067168) (lf 69825364451407)) (node (node (lf 1187977) (lf 3424585) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 99135164195684672269221896) (lf 66527500509225)) (node (node (lf 119309428007061) (lf 3506553) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642742935) (lf 131957099724906) (lf 105015642742935) (lf 105015642742935)) (lf 6375989319) (lf 69826572574799)) (node (node (lf 8191210140627843104918) (lf 11274616839) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 5973286937) (lf 136904768684216))) (node (node (node (lf 73735) (lf 3522847) (lf 73735) (lf 73735)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 6376103969)) (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (node (lf 91880723694654925561987088) (lf 136352327729216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 120407194837147) (lf 3506559) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 7583965263) (lf 140203773485287)) (node (node (lf 864779649611399312) (lf 14630469639) (lf 864779649611399312) (lf 864779649611399312)) (lf 139100905971885) (lf 52233044189211) (lf 1720444884026638398))) (node (node (node (lf 7379454313395251101828) (lf 3309873) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 1612349146718330918)) (node (node (lf 47830836371475) (lf 3539297) (lf 47830836371475) (lf 47830836371475)) (node (lf 1532087) (lf 126458065109076) (lf 1532087) (lf 1532087)) (lf 129206509461699) (lf 62129722712165)) (node (node (lf 6241394717) (lf 12214902838) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 990910679573102740) (lf 62129454063665)) (node (node (lf 99517145063587) (lf 10200743953) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 6241869909) (lf 16712081601))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 105565330604086) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 57731273498697)) (node (node (lf 7896026205551422750854) (lf 3342701) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 846777897163456660) (lf 128657491050586) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432139) (lf 139104127639725)) (node (node (lf 2214846487) (lf 15436128358) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 118761685827734) (lf 991317)) (node (node (lf 88858040197222780681601030) (lf 14362001425) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833759) (lf 139103053717661) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3277079) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (lf 12953559217) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (lf 119310502125765) (lf 136904835915977)) (node (node (lf 7969822186296669536392) (lf 3375485) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 136355548954736) (lf 31339772813337) (lf 31339772813337)) (lf 14027448519) (lf 69826438324271)) (node (node (lf 2214846489) (lf 12214255623) (lf 2214846489) (lf 2214846489)) (lf 106115557187757) (lf 136903762043093) (lf 68726792364093))) (node (node (node (lf 1122439) (lf 3227943) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 102265856147496) (lf 58827831894059) (lf 58827831894059)) (lf 97926681115943859833552900) (lf 6241787937)) (node (node (lf 117108525703317) (lf 3440987) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524526761) (lf 117661166649416) (lf 97318524526761) (lf 97318524526761)) (lf 58829979623499) (lf 1630363545496281162)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 7583965257) (lf 140203773485231)) (node (node (lf 1351843) (lf 15435874311) (lf 1351843) (lf 1351843)) (lf 9298023808194401697948) (lf 12765570287955624935450) (lf 17114587327))) (node (node (node (lf 630789) (lf 3359031) (lf 630789) (lf 630789)) (node (lf 3020251173) (lf 109963242962996) (lf 3020251173) (lf 3020251173)) (lf 56630687899719) (lf 131407277777095)) (node (node (lf 87421443301523) (lf 3359079) (lf 87421443301523) (lf 87421443301523)) (node (lf 1532051) (lf 138552693194836) (lf 1532051) (lf 1532051)) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 10805813403) (lf 12885991488) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 990910679573102740) (lf 13577312605488242360368)) (node (node (lf 810740302977712260) (lf 12080021521) (lf 810740302977712260) (lf 810740302977712260)) (lf 69823216672815) (lf 6241820749) (lf 3162371))) (node (node (node (lf 1302663) (lf 3473729) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 119858981978166) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 62129454243881)) (node (node (lf 48932092846103) (lf 3441009) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579666835849238) (lf 139652607492186) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 1135039063399415980)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 12819325099) (lf 5973401685) (lf 1024053)) (node (node (lf 127004935774371) (lf 819217) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751483038) (lf 6376087639) (lf 3326217)))) (node (node (node (node (lf 172037) (lf 3473689) (lf 172037) (lf 172037)) (node (lf 97318121808009) (lf 116558433779736) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 140202699579599)) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 109964048269376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125705) (lf 136905372803241)) (node (node (lf 17044376608787) (lf 3473789) (lf 17044376608787) (lf 17044376608787)) (node (lf 66524816023607) (lf 139654620758136) (lf 66524816023607) (lf 66524816023607)) (lf 14966972619) (lf 140203907735787)) (node (node (lf 4362346521) (lf 12885426183) (lf 4362346521) (lf 4362346521)) (lf 139100906021045) (lf 136903762043033) (lf 16980353213))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 117659019165736) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 1585318751787155488)) (node (node (lf 7822122132367603810436) (lf 3342685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 128656283091016) (lf 132503030833321) (lf 132503030833321)) (lf 12175328513094859710530) (lf 131407546245291)) (node (node (lf 981886983818403986) (lf 1187973) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184567) (lf 1080978823360086160) (lf 9372026984762365821102)) (node (node (lf 1351717) (lf 16107044871) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 122610379350171) (lf 17114833137))) (node (node (node (lf 1679505) (lf 3506487) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 12080414772) (lf 7315267629) (lf 7315267629)) (lf 98530627489893313900199942) (lf 130857454854342)) (node (node (lf 118209782161559) (lf 3506535) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074917) (lf 126458199326806) (lf 4094074917) (lf 4094074917)) (lf 5436448843) (lf 62129722662989)) (node (node (lf 10805813397) (lf 14228168788) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433495704) (lf 1540282755513507862) (lf 16175194289)) (node (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 8389369885) (lf 3227907))) (node (node (node (lf 1695903) (lf 3424579) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 131953610063926) (lf 3288719399) (lf 3288719399)) (lf 8486466157489704943750) (lf 62129454227529)) (node (node (lf 84628054252200188107210760) (lf 3539313) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11437260579666835849238) (lf 16643981412) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8707854109071898132676) (lf 1957999)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 5973401625) (lf 13724936103171109584948)) (node (node (lf 127005338427555) (lf 15704342545) (lf 127005338427555) (lf 127005338427555)) (lf 35738356228129) (lf 6376054863) (lf 3260685))))) (node (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 16644186232) (lf 1384489) (lf 1384489)) (lf 11806208975238779568176) (lf 52232909938767)) (node (node (lf 270353) (lf 3342663) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (lf 44535120453641) (lf 66528037642313)) (node (node (lf 119307280507029) (lf 3424633) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292327) (lf 136354877866086) (lf 12819292327) (lf 12819292327)) (lf 7449747535) (lf 69826572574823)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 8120901717) (lf 16712016057))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 128653061865496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 1144036915530023070)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 126456722931776) (lf 62125695672361) (lf 62125695672361)) (lf 128106595131529) (lf 1080992019110232232)) (node (node (lf 10404224882845128286226) (lf 3408255) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542169) (lf 8781650092566125297862) (lf 132507192058031)) (node (node (lf 725166411895472272) (lf 14228185172) (lf 725166411895472272) (lf 725166411895472272)) (lf 139101174472885) (lf 1117012018962432152) (lf 210015244632126))) (node (node (node (lf 110512261243017) (lf 3178801) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 131952670539816) (lf 129205167055019) (lf 129205167055019)) (lf 954875284611965060) (lf 1892455)) (node (node (lf 47830836387863) (lf 3473761) (lf 47830836387863) (lf 47830836387863)) (node (lf 1532085) (lf 117661971955796) (lf 1532085) (lf 1532085)) (lf 129206375243971) (lf 129758144315562)) (node (node (lf 4093878299) (lf 12080021509) (lf 4093878299) (lf 4093878299)) (lf 106115288703129) (lf 119311307415701) (lf 62129856913489)) (node (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211743) (lf 120960977551514) (lf 16980582641))) (node (node (node (lf 253969) (lf 3522875) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (lf 127007083520195) (lf 1908841)) (node (node (lf 7895918115861830975622) (lf 3457387) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148056213) (lf 139652339056726) (lf 12148056213) (lf 12148056213)) (lf 7315497029) (lf 132507057873101)) (node (node (lf 8117414157133615939732) (lf 819205) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272302936090) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 56628003266595) (lf 13422960712) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 139103053766861) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 3424531) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 17046839422) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208974138999439392) (lf 69825364418639)) (node (node (lf 1319057) (lf 3457353) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 12483067962) (lf 16040468655) (lf 16040468655)) (lf 99135754527523827993837576) (lf 136905372803303)) (node (node (lf 6789122479188201341064) (lf 3539321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552431766) (lf 136355146301546) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 69826572574767)) (node (node (lf 1318945) (lf 11275395112) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 8120901657) (lf 2072701))) (node (node (node (lf 188423) (lf 3277089) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 6376005665)) (node (node (lf 117108257235091) (lf 3539287) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 138551351017536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443769480) (lf 61030211084363)) (node (node (lf 120407060603027) (lf 3539327) (lf 120407060603027) (lf 120407060603027)) (lf 35737953443865) (lf 5436448841) (lf 131407411994831)) (node (node (lf 2885984291) (lf 14630838362) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 51133398212635) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 1053944579064422562) (lf 100067638165556) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 1612345848116068390)) (node (node (lf 47832446984211) (lf 3375461) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499299) (lf 128657088397396) (lf 1499299) (lf 1499299)) (lf 129207314800843) (lf 68727060930667)) (node (node (lf 4093878293) (lf 12482723845) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 120960776315028) (lf 13577312605488510992464)) (node (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 6241869901) (lf 139654890127552))) (node (node (node (lf 1302673) (lf 3375425) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 109963377180726) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 57731273498665)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (lf 13758980293) (lf 139104396091597)) (node (node (lf 4228128799) (lf 15704342533) (lf 4228128799) (lf 4228128799)) (lf 12685107371) (lf 999917878962077846) (lf 991285)) (node (node (lf 88859811084653856798556166) (lf 14362484822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 995415378645057692) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 3375385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716168335497) (lf 102264782405656) (lf 101716168335497) (lf 101716168335497)) (lf 12953526433) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 128106595147973) (lf 136904835915945)) (node (node (lf 7969822190145161576584) (lf 3391869) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279136309) (lf 138554572243056) (lf 66524279136309) (lf 66524279136309)) (lf 14966989007) (lf 69826438291535)) (node (node (lf 4362346527) (lf 12214919222) (lf 4362346527) (lf 4362346527)) (lf 106115557187741) (lf 119311441764505) (lf 1711436585126035516))) (node (node (node (lf 1237127) (lf 3309863) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 105564391079976) (lf 58827831861283) (lf 58827831861283)) (lf 112713432342723) (lf 1585318752055656528)) (node (node (lf 117110136316053) (lf 3490139) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 119860189937736) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 1630363545496281130)) (node (node (lf 120409073868947) (lf 139269) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719541) (lf 101553901283135817486237712) (lf 140203773452495)) (node (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 1558296054712582170) (lf 140203773386943))) (node (node (node (lf 9887797121271134814212) (lf 3408183) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 116560312827956) (lf 4094009387) (lf 4094009387)) (lf 47834057990211) (lf 131407277777063)) (node (node (lf 118207768879251) (lf 3408231) (lf 118207768879251) (lf 118207768879251)) (node (lf 837769598329962642) (lf 139652204838996) (lf 837769598329962642) (lf 837769598329962642)) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 1761367) (lf 13577312604388730732592)) (node (node (lf 810742502000967812) (lf 12080783412) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216672799) (lf 8389369941) (lf 3187075))) (node (node (node (lf 1433735) (lf 3506497) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 12214632502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7896134315035445444742) (lf 66527500755017)) (node (node (lf 84628054144109948558278664) (lf 3457393) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1396149973103861798) (lf 15435874404) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14832738501) (lf 1080994218401956012)) (node (node (lf 86441664369572614550798358) (lf 16643981317) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325083) (lf 48934106603593) (lf 827477)) (node (node (lf 100617059377319) (lf 1187940) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588483047582) (lf 6376087631) (lf 3178765)))) (node (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 128104984289445) (lf 117657945423896) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 140202699579551)) (node (node (lf 1220755) (lf 3211601) (lf 1220755) (lf 1220755)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (lf 128106595147913) (lf 132506789159081)) (node (node (lf 50029859676187) (lf 3506557) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772715033) (lf 139654889193596) (lf 31339772715033) (lf 31339772715033)) (lf 16040714443) (lf 132507192090831)) (node (node (lf 87045020344130017658339344) (lf 12886007872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021037) (lf 136903762026697) (lf 139104060407996))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361732267) (lf 119858042454056) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 1585317652275527712)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 132504104607913) (lf 131954818023496) (lf 132504104607913) (lf 132504104607913)) (lf 12175328519692063703115) (lf 131407411765419)) (node (node (lf 981886983952621714) (lf 10200743941) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107875993) (lf 1744981) (lf 9372026984762097385646)) (node (node (lf 29139809902627) (lf 16107233392) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244527) (lf 122610245001371) (lf 17114833089))) (node (node (node (lf 1417373) (lf 3522871) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 126455917625396) (lf 4094009381) (lf 4094009381)) (lf 98531217785703672605851654) (lf 130857454854310)) (node (node (lf 118208171532435) (lf 3539303) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608667668) (lf 128657222615126) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755211) (lf 62129722662957)) (node (node (lf 14832378013) (lf 14362001413) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 1540279456911376406) (lf 16175177961)) (node (node (lf 30239724216359) (lf 12483436602) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 105181121517887267174711324) (lf 3252619))) (node (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (lf 1646665) (lf 62129454227497)) (node (node (lf 84628054252200188107194376) (lf 3228021) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1396149973036613654) (lf 16912449636) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1695823) (lf 62129856929895)) (node (node (lf 14966595743) (lf 17046683653) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 66526426882121) (lf 2039929)) (node (node (lf 127005875298467) (lf 15704662122) (lf 127005875298467) (lf 127005875298467)) (lf 35738356162593) (lf 8523604055) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p2223197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x252c1628946891b109423c40f392be000405f8021003a006c079848d0b2a16644ad89571032254c3e487cd12f6222c4b948198042007400d819d01fe20643f288a10a82175c4bd87bb119e25fa246c0f312be000405f893712a61f244bd8bc90f9a25cc3e1897f0f9225ec49c89330042006c5c3856d0be61124290893112ae14d4246888d0fce231431b85cb0ba2152c4b184250c2e11e40408b7b129608045d44b7b926600641e78b61129d24c65c3856d0a4211242f9846d126225aa49bc95f000202fc010801d003624dc4bf87bb12f6067407f881910361f943f388a1118a2dec5c3895b0bae15025bdc5f30c2a18e42e88962926f03cc467c3c30792253c166894a8adf1c5c3d240f392be000405f8021003a006c07989530f921f0c3e6897b12fe25cc2b785950b32256c4ab888b8bae14d42a088a10fca222c461848d126e18da442c5f30ae115be010801d003622144ab8535119e256c2eb854111421f9444588c3091a18dc22485f30add233e29a802100362e1c2b685f3089212345eb8888910b2f245c38b910be614843d4892312521fbc3f3883910b2233c442894a81e7257c00080bf0042007400d80f30b2a16644ad8957033a03fc40c881b103a1f943f387e91142231444785410bae25ec3e389730a6a18f424689378be611242b840f38002008400e801b01e625fc3dd87c112f625cc0ce80ff103620743f387e910e6223c206840905560e344a18947176e2f7433389570a6a124a079c95f000202fc079484186721e32079c01d0036067407f80f3102d00062be8001171d03d63f688408003257c0008953017e03d42b987c30f9a16342c4897f12e6255c4ad8ba5172211a45c3896b089217cc498c7070f4a248c49487ef0fce20e446c88cf12962f7c3288bd30cea1e341a98942919f0cf45d4878d03b22f4a442cbdf05ed20ee484883a84171ea45d888ce80030004105894a907b0b344a747df858a2ed2105c2c5172d03ce3f7892317821ea2000c0c512be03d40798573017e24dc0008931107a0bcc1e483c512fe2fbc5d28bdb0f8201b44b5897b12e6201c2c687df12ae221422e8bcf003e006c5e282ab04162dec327483d8ae62f944bf8ba517b61f044b5897b12e616344ab883d179f250c5ee8bce907b007c00d8bc503c620f25f2cb9717ca2e944b54be597ca250c0f18bec97cb15cc5ee8be49817180c3d64bf38dde2fca5d3cba712a53026383864a97ab2f544a94c078e0e19a43264c0588aa1562601c1fb0cbd30062ff87a897ff11b432e4bfd8f4a2fee5d888c097f3007c00e801b01fe0b7c428881897ef0a5c04048a3914618fc5fac7e71189141e28387a497a7007c00d86670d422f4a428c91910a1234648c88d097e71bc40324bf196ae20e25efcb9108da25ac0f1894317be0d4c3c6481f9196207a5f7c58f12ee2f6c3e0897b12e616342c4852d12ae256c5c88b87089211b42f9861512d6258c38485d10c76194c5e8cb8b118120f610682ab107a2f442064ba58b1a16245d24bed8b12256c5c385f30f522fae49487e710b20bda5f4c85517cf24944374be58b1a255a5efcb8d17bd2f8e3f38906904724444114be1920e24244394bdf92d61a840f1894297bb1a845db4bdb8f76163c4bb45118f5214443d34bd987920bda412c91310492f563e48bd4973f2e7c2494bd78fde248c3d44bd592f61dc44b34bd3841a250a5e8c7e910e92f3e3ba8946979b1fa441e4ba78eea2e9a48bc919122d2f2e4ad877712cd2f263b9895a909f2ec44274bc78b2a1e325e2c6750f8225ca5e1c5f90f512f062f9856a977f185c2b84bbd8dfa197a5ddc3a900c92ee6224856c976f0d343c64bb5928e1dd44bd4bb38e0e1e0c3d38903176324944914baf920e242447a4bad8c2a15c25d5c4530c9520d6480883490c31fbc4304ba9927224cc19e830f07ba0f6c0404ba78f9225ea5d2c95b12ae2e8e2368b90974311245c84b9f907e22463f58890973b116c2ac85110c952e6e454890912512e6623686608c0f181c22d8558972f251c5cac77912cd2e4e2e585b0971f2e3c4bb4b918b2615b25c7c76b12cd2e3623685990ad9211641488ef10892e2e49288d4971302dc1a787c90f3a17b42f582ed00ca0b2c16481d10aa2005c21c804d022a04640bd81a8970f16542b54b7f8a462dfa5c2c2490d912e0e36686b6970307d434b866091c324944704b7f853602025bec20916f72354492883896f30dc42e14b77847a0df25bac0d1019e2dba5b9c85b16e323e446d4b6f83d207ac5a3cb4700052db61f4861f0f712dae09b85c296d3032417c4b6783c60bda5b2c5e700c92d8e1d08b5296c30b4c16a8016900b20143fcc0570fb71f6c3fc4b5f8dfe19323eac7d500052d7626886c696b7000c02b87d512221fda5acc90316af249442a4b5591aa192a5a9c6ed0dd601925a8c4cf169f18642e04b4d879e1e9a5a5c46d0ad12d26265842a968f01b43ec891310092d16402806c968724944814b41884e1b0259fc0dd0ad92cf60fd866096771e642a94b39816e154259bc76b15492cd618e8b338ed629da598c32914d92cbe5368b2d866228ca595c57b0b162ad2594c317063a294a593cb2515fa2c1c3348b14964b2c9457b867115f52c96335867b16092c8e2bd8ada8b0f2c8c2c3857b158d2c8e569857515c52c863b5876d1595) (ReplayFast.packedGroup 6 0x12bc2a486a10232274c19789ce983f27dc2248c1f13f619a438387e71811307e188878d0d2e274c1978325139e307c4eb49ff93be15a43c68667089227cc2fc807300ba1ea4494892b121223e446c88f7181227ec63484730caa1a5c4f384d30d82274c4ff82ab0d9a30aa61dcc9313ad2d8637e86c0968716443c149df87920f0c4ef49838e02322462249078892156246dc8f911ed205633988098af21154403c535091514161e187a6890b1c1c22a817391421e920a1c0c9063631241e48c5305f103ae17c8b7505ed034e403806c810715cc4f9808f011a016402e85cb0bde17c461d80eb0a0a043c2cb85a10b460c444f789e7140e17d40418a0f19361e0c4838909118a3272041c5a3140e165c4f785f50b42279c07785730b96050c0418a030d0e2fd463c40838b9615cc2fa8485180205cc3d282870dfa260c0418c6f0cce1e0c48289031232249445988a50b6216cc2ac8509012e01b440488ef0f9620544f188cf01a512164948923121224944548907118215643c184850c6d20be4918b430f0514162b985cb139e31c4503859f0b2a279c4f787bb0f8e283c2fa807100b624f44c38a030a6a18dc46288c31192242448c88cb115222cc4968c490b621e9462289db09661bf44ff8c6d0d922d8463543fd88aa0cde2ac88ab033f23e446d864a81d702fc64f8a0f01d6050e2fc85731306020c2e580ef0b2e16842d189ef13ce281c2ae88a7114a22b448c8925119622cc4608903125a16cc63c86390c6e30043d28a03028605ac28286fd050e31bc036866710121e0c47783fd105e067a075cc9f141e17e405f857300de261c2e589cf18ea27bc075855d114a22b449288cb118224b419b8a070c7206743e489e2866f02440478c010c721dbc1dd819d13ae278c1d38337083532965fd863899470f3c3d48c5905f1327e2e58c75193d32860ce863917eb2fd43c14c9b8d0e326a64fc9ef0bea1efc4f189ef017e15cc2ae88a5124a23042b987bd0c6e18e4501819d0a6a273c2d089e6993b31e464dc7bd140531d62ca8c749933232c4644c9780de261c05b80b101c9325600981371871324e047808d069e168c63e4c91833a3124647c639191b20644604c3f990630fc625807300de178c3114c8b80de261c082809b01c932263a78c879246321649288f098fb02dc08c4c3f987e31f4641ca0b0ee227da640c78d067a1f3a63fc343022d31f6625807300de178c3134c7b8dfe192a63cc5350b1618da63bc0bf177130fe02c805d0c2a17c46388c3e8fd71fac4644c7598e2281a5cbc0dd172d31ce0ce89ce8fd3236c3f4885b05ed31c63b589f693bf277c16689da98df024c04887990ecd1f9e46c87e712521e92636c07100b6005436482cd049531ae167824a98d3024c0468c6788da1a542cc84ae98cb16643c64c63833a18e2630c1e30c99317e2c28c5d8a6a18da62dc3c917d6233a62cc92910b3242442c4c579252315648488d88fd730ac3f588fa98a722b4465885c97eb2fd44834c51838e0b7a627c2ab041d31361a78118989727ac3bb89f6989303242ae4c4785561d42622c7010f49310e2f185c098830dfc3cf4c3f8f76281a61dc05d00b230ea61ec19d0fbd30ee2a285ee987313542e44c3787862f0a43cc92f08121fb63f68878986b1154619c7110c9530c62ff87a4985f1dc45054c2d8a6a1d3a615c5350ead30a6388864c984f1dac5034c25885e11342474c23819230861de82f8983f023c046806f130e02dc08782cb058a03b260ec5cb085a154a60dc1e30c9d2d665ac82f898331ddc4f5485590aa249440b4c178ef2275a60ac6fd0cb91f6648987d89827066c402c80500d93046064855e981f115429a8b558e9e23c44928b54981b065c1e3840c97df0e0420447f78d3219723ebc7f700ad1f563eb87d497db08cc11b85b30b62048409284b9096a2d6a5f2c3c30f550ed621384ef08890ece1da805f07652f7e05180e497b707ec1154bbb87562eea5eac1fd0cc12f4e57e87430cfa2c9c2368ac0887f13dc21f4bcf802a11cc32e86610e4e080a5e5c4f708892ea65d48bc9147219fc55c4bc98d1619f45204bc5958a1a145804ba997522bea5dacae70b2a2b5a5d4cabf0d0a291a5d3cba715761a145214ba78cda19bc51c4b658bd22d925d2c46b0cb92e5e2cb856c971f0ef42044b898a9212c25bdc2bb0459254e0f88228911f23e44474939879e30023f7c7ef114a156241ec977107a2e5a49bc6cb0ea524c62ff88cf87921ea2451c5ff180222865cd855891172424454483d800224fc41e85a3179520f65e58001127e24e44998019016e259c2a78771171225ea40cc9251149203615582108fcb063c08b450788aa192a282c5050a0d1f8e15c841a800300045c7454185e61032078c06d0fc62032000c0f10192252c2a080008fbf14d431e4541858a251c1938ba681e723544928888800303c40648001129603cc0ce8bd481e703cc4a987c90fbd03ce162894717f20e0441e40f192be000405f80f301e21f942ca859912b6255c2a0888b12a51506010801d0f921f344bd89730bae14d445185408fcb008400e888b12a61f243e6897b12e620644ad85d70a8222843f288c3178218e240cc3110042006c5c3856d0be61e3422486671032255c29a848f0c7a2fd444648198d42250c18f832b1031222e18d83271033)) (q (ReplayFast.packedGroup 6 0x290a4aaca770686288a4a8c5bb0bca24ec03249498b3e251634a878c92830ef418c8406927b1344215493b8d8209a43644935833a0cbc2074933877a0c640f182f717d2101a492c63b11ee1d5a48cc6711765244e3348c08802f25d400b490992c22492480c95d123123fe4aa891291f3253448448ef92fa2402465c97911fd22fe4c088f8916f25c447748b392b2232a458c949117d22b64a088b6913725b4459489792d222c244ac945115921f64a8889a90db259444b4289927a225201ac93b10f9008e0118034805724d40154019803221b2040c28917bd0136011804c8093008c024404b8046012a021c085008501060428040808b02140224043805a010a020c02d008101160168044801f003c040400d801a0202005c00b0101005e4df8016924b26ac00b4919934e005a489c99f002d24264cb80169203271c00b48ff9386005a47cc9cb002d23be4dd80169197268c00b48bf9326005a45bc98b002d22ce4db8016916326cc00b48ad931e005a44dc99b002d225e4d78016912b261c00b487d930a005a03bc077002d01d603a8016807700ec00b40398072005a01ac035002d00ae015801690db24cc00b407980f2005a01bc037002d015e4368056800721b400147f590da1fd2036c8bf00d921ee45f88968fc323bc3f0477d92021df23eec9010fb920c648088309027240440947f392021fca433c9131129210e489884288472424211409992120262431c919116520b648c886290572494458417790f605da410c87b10cd204643d88208ffb232c3fe480f919622da405c8cb115913ae47c84ea8efb23fc3be44eb913613aa211c87d084505de4168176900320ac0bb4099901e02623fec811013101b6405806c80af200402b47fb8ff6015a3f0c7fd00ad000e3f080028fbb1f740014bcf801e2f3a5bac02f16e92dbe0188b6e93ff003c4ff4cdf86ae337a158c08905610abe04482ae8567022415942ad81120ab20e4c01f039107be01881ee83db00c40f6445d80661172230c03308c1117e019845e8087006c021404180360102055c01d015514de0458536808b006c0224bdf8122342a246c03b091910fe014843e979700a45e54b7f806e2f7a29ec0930a7911f601d847c88ef00ec23b447b807611ea23cc03b08f1110e0148442809b00d4026453b812614ea05dc025017502f601280bc8587024416141ab811e06aa024c035009106b604781ac809700d402541a7811e069a223c03b16fd039601b80e481cf00dc07340e9806e03a2101c039040503b601b80ec8583024416041a9811e06a2102c039040911160148444888300a422041d78052111a013c02703ad074e01381d283ab009c0ea4cd1811e3342638c4ef18e10ed601483b49a1b160c6244d0b84c60b02684c19d064e1022683c047022d341626786c69a0711d43324d01990e1e9a67fc4cf0e5e1b02293c4cf0a4d33f618a8b6899f72fec31e48e791f2239a67cc047023133366668acc90a7242442948e39232238a67bc6e70dd20192401c80300d910d62488493083e10d2142c287050a0bda67ac6050f511ffe02b88bf0ffd33ce304855899e317445644cef8c7a23de47b88f9118d33b656a8ceb8ee22b2a674c0c9062a0bec62985608fb31f6400147db855a015c3ed884899cf09fc13e82f699cb1b345674ce38a5211242574ce1990e1d4266fc0470b4a045a66ec5cb0c71336e5cd8c4883d307a43264cd98e221e9266bc4650ad1335630a87b899a7205c07e4cd182f205540d34cc5998a2b4a667cc8314ad33363348aca91532424454855c990b1d3c46acc8511a9332e3508c6499931a843c64cc7899a10aa662c76b1595330e48b88f28deb01b440187f08de71bcc03186f4998319fc6234cbf879e0d9265ecb4d0f4e32ee1e18a6c97cf018402f86f687e7061c0c58b8687e30fcc03d83f0914b0c6c0ce8c4908122f9c4524cb98c221ea265bcc89169932d606485810abd32ce0cf87a691b3236448489290f4d32c60ce80f8995f17b42f58064995b018403183b0995714d437f86730d9e1d3a654c319194f0ef417b4c9f86321fa264ec77714e11fa60f187e90c952fde01c8bf6993700940148550992709b41d84c838ef61de45654c758b2a153a639c9c3010124460c38570900724444014c71884e1352637caf10b3e2ada636ca5d0ef62b2a1ecc7b907b21f4a635c2ab0ead234e48488d29897222c2ac40838106320c2f18c4a9037242440d419f833e24aa446c909111931a62c98b4a90bf21ec42f4c1f80de01645c4c0a5027127fe009847301ca15c24fdc3510835020e4fb8c1913ee020c61349df96e222aa464c8db10e9020e64189f7010627cc61f8059127a01743cc87bb0f8e1f245078a0313c617e446489ef170e277c4ff85690892248c4fd8c6908e611042a8809b020a322c19c80ba924719a46048c570f51232660f8c8313e61eec50785f90f92278c3e38a030106024c047808d0b96232463689291246242449288a910de277c62e89e718d611242b18559017e15f44e7811702221e1c5c44c6b8126023c04684ab095e152435089d3055610343c3811918e531762bc8c5c983f320c4f987bb141e17e43e489e30f8e280c3cc89f7010630fc2e5831113fe27bc60f8c6b13ce15e429a863711932324465892d18db277c6004c6b8622024c047808d0956) (q (ReplayFast.packedGroup 6 0x25341628e72929b00240038005129a050c73bc7c911fd39d63bc88b08a2b12b428a84b09ce722c43bc89689ce3001400380091cd639be3dd88ee9cdb17fc3dd89809cd71dc44b44e69831e18e2733c51d0b8d3996163887c9937165464d4e639c121022730c17f035125764ae877712d1397e2ff8d0e8df3018402f86f89cbb157c72dc9df0c9d03ce07984909cb3078c06484550cf200fc65a88ab115e2f34408885f041e03f41ff82fc9caf0eb41d780649cab04c42e34e53884a11f2728c0c9145d393e3bc8b009c9b1dd458f4e4b870e24ca724c2ab0d121d52723c2f91c7e0f1c4014e4597ca321c660417580661fe40ba4e4391aa1d42720c61d0e6e1ee2286c18101c905d62868175168938fe17c828305f538f60fd8341045138ee006800f006d38e62b68521091938de2c8858115c5095604580850926279211cc09b017506be0d78255047105ce386845102e538d633d8a409c6703f440888ae9c63125c717c425088138b6214851b08ed387e1928e1e9c5731542834e298f4a31143838b029c4f236c3a74e25811602243aa43d187a2388e38787a69c3f0f0c70f8d5b0f51388619683251559387e1c08d6e9c3b1a3c3c64dcd865e3732230c58d08c1386e29a858d1b0a35c431e85dd1bdd38662e58c409c2f0cbc0ce840c9c2b1b7c3a841dd83ba1932709c4271c2313bc2204e0f9bae154a706c3c31b91382e3f987fa9c131fb44664dfd9bfa122a273c53309ce1d3a226c44d0ab105460cd81510c71381e2c9854a9c0b165c2a74e038bc6153a700c4ef0b8d15be29a8a38833f1c5c229819f0add37fe0458d329bfb20644444dfb8d2a2ffa4a2c5a5128931fe06e859d18fd37e636087990b812d2e2cc8b4a9bef02fc3f2482b905623026fac3c31ab30e046ac4df387861ea26f8c63d1ae637be0ca88048a2b145429d4ded9a22171a6f5cc751bae170a6eecddd0b8137962e98de49bd30f0c684c3811a11379e2bc853518ba053431e4de5824216ca6f1c5b309be16e26f0c03f091d377e6eb85c69bbb06142e344e38c7a138c31c4ddb840219926ecc42d1b31375e0ab809d017537560ab85529ba70d946e8c82d10e1118601f849108c2124a6a6c033005a35344d04dcf808212421e9c3d307a22d12295c52b08a212426e6c3c31b970e1c6e4c19d0811275e4eb800b001e00344584cf18bae33c26e3c15f023137160b880970251370e00688949b8300344654d718bb635c204ac0950ab936fe3888b069b7b14ac31e4dbb814e31d26dcc5950b46287a000c01d0036000407d41bf837e2d6a6dbc0970ab936d630788a10add36ce531870714bd36c6530870114c536be3488bfe9b5b17fc2ae4dab836e092a5e0c857124e0be43d480bf178136a655883bd150507fe0ff84751b35369e0428089042136963838aa6908b04a442282389b472bec3808af89b432aa43808aaa9b3f09043614d9d819228426cdc00f001600e26ccc03f0925365e36e85330e9d22f602b88bd0bbd365628e8c709b2736341b24d918e3619726c7c70116993636410892e9b171c1c5a64d89911e20726c3c5d51ae1317e62f8a289b0b14d42c686369b0717cc05f8b869b03015c4764461883e11824c1c6cd0a6a260a6bfc5350e021d3a6bec9f9136a20126bdc68d157135e62cb8d7781ba15aa6bac1e103ba2d1a6b9c5cf1ae314bc31b4d6f8556101a6b6c2ab126935ae0f18c289ad32c3429a8abc9acf326431b4d658e0e2ff462f4d63991a31726b0c5750af22aca6afcb9b0f4935766008d091ab71fb44974d5985560c942034d57879e0be26aac52308ed354e1558c2a9aa30f4c1e888049a9f04945ad4d4d8a6a12426a5c08b010e18f26a4cadb0bea2ba24f9c9f3001e002c006886c92670aac499445f8066142422f8d478006221a6a2ca5b0bea29626a1c82516890ca66a18331065228c26a1ca37065a294a69fcd3f1a8317e42ff8ad89a7f2b9c2fa8af49a7b08fc3624d3b8aa210942b64d398c3a187c0074d378a2e14842574d35946e19fc5554d338a6614b440244a1894212943b34d3181921582697cd2f14660cd450a4d2f86460c845084d2d94f61b5453b4d2b8ba22bd2694c1fd0cc9349e67b86c09a4b01fc28e8d238d9224ec1254d218a4214742154d1f807600dc2b64d1d8a2e14f268dc19d0c75343e65d8d0e9a330f0c1e78a6c99771ea461f8cba9a2f2c4c36a8b009a2b30fc53e8c4514f5344e37f86b49a23061409c4d0f950a233c53549af935e2c3436a8afa9a1701ec3134c3f879e1ea260dc535007e1242604ca4d1616306c5414bdf8c421494313807b03121cfc32a856c9767149439f862580f618a2310c62500fa18825c7c07900ea18a24e5c75b0ebe1b024e3c9c70b16163c50d49c7945616345604997887212aa4c3c997130d270e0c480ec937f19fc3448afc93770bb416481d2809b023402649b7936628cc18d8a1093670cbc18c8a14935f1b3c36d8af89357163c51149a78ba22ba24d1ca21019229d24cfc99b0be2152a4cdc55102c6152a4a8cc3f0bc225424cbc57b0b1e287a089c0b70225264e2bd8908931f1744436498b884e10ec4b8498795c615f4515498594b215ec532497d85ae00dc01c830e92f3018409c4975807600e433249718d8224ec37d496d86220d3c19c8a2914fa06745c7496594260d0c52749598cd2) (ReplayFast.packedGroup 6 0xe3c2034f0187922da277fc4d10b813bf612586c89df7199432e82190d553be62028c2a9def065431c4ef584ba101a3a2c6cb0e8a1e7c1bf84069de7227c29b4ef186fe0b7a777c7bb185d3bb63e38c2e9dd706746524ee98ce630b2773c1370b8d0ff633983fc9dcb1de44eb408f811e02340378ede87ab0f5438787ac9dc720643074ee183b2198276fc119022e026c0764edd816e153a76cc3ab0ce13b5e36686b49c232d047084dd194d62a6c6b58a92887f058c21f8013017925061de89411ba20d8a124c2490d8d388e13f8e229dab1a5c5db4ecf869a0d3c0244ecd901e24b21fec58107f93b2630b81330b853ade2ca854a9d5b13ec0b280649cef1a4c73ac1f90cbd39ce6348ba303120392733c2c9059625a2732caaf1532329c5404e5785960b244ba82c5058e348c27984290cba19941018e458d261bea010c021003e191271dce670b8522b64e7800d001e002c4564d9b86260bda699c19b0bb218e2693c16101752d4e0418b529a3f32bc17b82f903c603245124cf79462297c5278a6314a624cc5284caf96ce2b725f9c2a9100900160028e5697a3001471d41ff800a07fa5ddc0051b3501de0028076971f00145c74b65800a349a4a8c00512a101d60028074806f001401b4079800a01e201cc00500712d8e0028d1e8077001401d4975800a25d25a9c005195d264e0028cf690db00145f947ab800a2eea3b0c00516c9019600280648ce300145a94289800a2d8a004c16502b60df2003c897000e0a242cf80088513001401c803b0512198444d80070ae6225c4598eb7119625a42d187c70f921eec48488ad002e23fc45f84550a6a06742ff891317a218f2144c0070f0a3b120b6c4f90881001e002889702da001c365803b00460a242a7854b09f211043b08bf3002e19c42578009000a347c4848075006e008c3e487bb0d421e1c47f81a9117e225408b8ec30bfe391473280ba8ec305b42a78897017239d2338c005000e01e43b0853a8bdf18243d243d18b4202ea0b6c799000f001401b803b1d9e005c3d585cb000e232c33889931d9a243464c816d121215c45c885f318f222ca0b6c005000e232c76780170ce21eac4c98ecd121a32644818819176201e42f5853b0bc621b41448caf04a2172c01b803b004600ac01a80190bea3a9463c86390c6e22cc0c7816d0bde25f4456819d0332312447f8d3311f20b343df887d07a222fa4bec5a10221001e4b48007121125a60028ed6800f00143d585ed00ea17ac3e481a911fe01e4767853b0bc621b42e58017006e00ec01185f512d222cc2f7859f095e1a8444a82ab022222b40ce857d0c7223343f68e17000e1eec45f4969800a1eac2f1886d0bea172c7678017007200ec2bc853518ba2314463888b11b6301444d86610cca199c34b86fd0eaa22541558e768f5700147678017006e00ec3cf897d11fe25a44368ec50f7622fc76c8ec3000e15c42fc87ab121224a4496888b19323ab445985791ce61562756c59f112e153c1728e749ce7001401c80370076008c22a8535113618f4330818f033a1e143c38117115937b61338e728ce3001401c803b0cce19c47644969800a01d43cf8ed512fa3b3c1448ed90f76232c4b485531dba3ab472b83af09de37b276ec005073e0dc41d085c709de019276dc29f044d25a617289689db3001403a80790fa218a476bc5951a3d25f600283a70822104c1cc897c9dab170c5bc8ed382b204e2003c3c9000d3b3e76788969da31de444b4ecf8f8e0022766c7830ed21dbc47788b11d720b1447f831d11f1264e00289928bdf058c2f785490a8a12aa765c26504953b0e0028ec29d93198444d4025804a2402763c15f034d3af675e8ec59d6e232a761c6fd0e0e25d444d4ebd8f763af2760c535196d3af675c88ff117e0b1447c8ebd05c60d3c45680050f321e2468f854f1212240475fc5ff0aea050a75ec0050dca1bb403b83fb05820a245a983af112e1e6475e80b91d753af60028039112e008c4dd822b0f0a153c75dc77712013ae675b87c911953ade3b58896932715cc68f899296b717fc31b41c1838a07045ad4eb586760c3a759c0c901f13ac62fa85589d5f048c1e0817684130a940e282089d5b25a44654eab83b208a2754c6090ab93a9e30487a89d4b17d42ae4e3d8d2e38f2751c5c11d4314943604e9f8e6618643dc4e9d8eb61ee2425c91710e10a0e141827d080d20d641a884a9d370aac74cc5350ea93a5e2cb85509c17382c0204e9585360fda1e3c38d080d070e18983c701a20be20dfc1c3037d3a4e5f084088c1f183c228855897df0c4c1de8bee9d231c043d34e8f82f603b2746c6970f193a2e2fe8dbc9d1303ec42a82fa9d0f080c3324e858e26200a1ebc3d7018a0be2741c5e30aa521a63f088689d03217c17d4e7f81a2157273ec77111dd302e3868c0a9cf710340a584069cf3166c2b54c418d963102739c36f04950a1615182850ea105ce30781729ce317d462e4e6d83ee0f6c18749698ede22c2012c76d119500263b588ca800f23e41e182cd10f900160048007000a0094465876b12d1326e0c5818506f925764488876804b009464d895c9cd7036c0d44981855608224a6c2ab128100a622a8c7a804b00a4012894d0aa225724b0c119022a05ec0d4494d92ba15cc2d18961000a00240038e6b11de39c44c088ad1cda)))) (q (q (ReplayFast.packedGroup 6 0x3c42418c8310ff52f862688f4c97a311cc23a800b00752426007800b001a2422395c3851bfd1a263f880448b1f163c3448be11f1d1ca6395872917a13e9e115822904d60b027d2c6990cc53e8e39b87391e213e8669c857097c32f843c143e587ca1ee27cfcbfd0c753e760dc81b5044d3a1638a8e849f370e941d180649f3331d475b816109f201927cbc5c30b8204c426480649f2b16542b44f938d42167c1a0878c9f233e4450c831d14293e46199832314d922965718a2b15e22ab454b8a7f077a17d44524c2987d63cf23f3c7110fce30a27c7c2ab1c2d3e367c48ae49f1729643bc8ada9aab197c6aa86609f131dc456d4245848a00321cbc76b15b50e561cb839500c93bd61d089ef873e01924b2c4b5100909861308ef491630c640ed8bd8875316842a5843d0a9e39644f784391162297405a80ef0236294409e81391a2201f403d85c118e219c4120879f0d860dfc1d486fd14a61dac53287c70f761cfc53489490a0a2594493882d197d3e1e5328f858ed6297276cc7710eea29724f7c0af13dd016602c8ed89d5b01647564ecf80b23b3a002c05900092f4602c8bd083ff01640ff4b6580b22d92006c0590019002e02c800a801f01640074d3980b234e24c9c059132521b602c886c8f5701643d5476180b21d82024c0590091012e02c804a888f0164223406580b20192338c0590ce10a2602c82889f0711ac3314f8180b227dc005800f001a00ec3314f7f80b217942f080649efb17d46024f7b816e3de60af854e9eef09c40134dc180b2003c6e04c7380b2186430d8c729eeb13e427d85529ee72c641e48aaa9ee30aac107883b10e6307a7b7c3c905f132ce383867319653db663d8b7305f13dae0b283b69ed309d413982ec9ecf02cc1a389ba9ecb016433886c29b8701640078dc29987330c3a74f6382b63c627b0c09b01c93d7e1e78f5a9ebb198432e8299040537f66fe855e9eaf0aac33f8a09138a25ec0f18f571eb70b1c54c4f598eee2b527abcc0d080e39ec17b838310b6236c5b8864f0c9a143c3858dff168a1d5c36e87f89eab15e46024f538f5a315c32649d38e0e274c6034f518bc2171a7a7c3c90f593d3636386c1052a092a7a5c7c91e6d3d2646e880b0af217fc6024f478bfe12127a2c1e30cf2193a7a1c4550b0200a44ef85609e83146c21484d29e7f1a5c32f4b998d322e62073c01301cd3cf639c87b89e33060478c4f3b8316060c2e14f3988d215a279bca5d1e6b1dc45334f3397f63002298c5310862122a17fc3cf05fd3cc606a80749e5f065c6ff4f2d83ea08a2795c71101213ca627884d49e4f15d42fa86369e4b0c4c6104f238ef22a3a790ca5314a20e1c67b4f1f830e0fba78ec5c90b82056c09c4f1b952a1b6c5474f19814204e278bca53149e284c5288f1586360ef46e548078cfa10cc2c288069e2719b43348abe9e2301640058bd08a27192c3378669148d13b628984ed0a7532c6054832719613c3e0d4815d02293c362ba866908aa10cc29a8f099bfa3012780c059001a003c00588ee9ddf12b425784f508893bb6146822a9d97011c1164e8b808e08aa740c29913ef01644fb4d7d8b0235f272fc3fb1cbd39de18d8f009943163c6504e5980b2055c03248a58afa22920e0c01f038135f618c8e589aeb00c46ba43fd8dfe0ff24b5c96b1af932861998ca09cdb15e47454d878b0a361a295c5790a55117e210845e9a4b149469240298ce600a26f6c7110f4d37663938e769b7b1cb43324dad867639b26d5c2911b55016e28d805a9b3706ec6f641b383663b2a286c0a10a1935fe02c800d0016003c44d48ff80b20034005800f11fd2e965d28bf780b2002c007800d12e92eee02c8bf693ef00345dd405980b227da680c3cf05ed325e1e481e31b351016202863c9827065c6094c8b8bf2174431b4baf975e1e0a61dc5ff188930be2b08b9b1801309e3458d7e983f0e1c4a64c198792366a60bc1b904052ef60ec8bbc941f3a0446f4a0b911a376475b4a078852348a501c1b303a521a61ce879e872321a41c846f58dea01024f7c5a10a9d27ae1a585a1016e33e24f3c409081e09fc157405980b2283c3b58eef140d016602c8c2693c71c343aa405980b2278c3b887c91415276e00980ba93a7315c3d642118d0a00fc197819d055614d431e88c5118e20ec44688db042236643218c2a939f168c70e48a984ba098420744e989d2139431f40738c0636f2038c5f90f4901be2ba8dac80b30164038806f00e60b1477240938dbe1f5a048c3190cde078c32688df10be2f62041c8a91251016661789db00b2274c1e48083125e1fb43b58a070f8e280c1558e17139e1ddc3bc8c3b13d5020e4ed8083182e01bc0388073011a27cc46785f3183d023e3808d01198102362fc88ce80b710a423c4059984e01647768a0280b3309c60c89db00b2279c29a805b13de15e404689cf0b460d5c047408d8bfe0f240ce8bd700bb230431e405b81060244046807100b6017475b859518ea110400a84250ada322c64b878d004e1a5c102822280b3020c4ed83c901260234038806f00b201cc2cf8bdd0d42275c257878d062611241ab89cf1e1227bc63a8f0b813e02ea784c5ff0afa2da46298d309e0f38ac4944bf385462fca782c4550fde2222308c0c70c221572781c68b101b00fc197880c983f170c1638c1e871f) (q (ReplayFast.packedGroup 6 0x2cc47f583b5209e3b9c2e089791c221edc292800f088601e401290838d361a5439f4e118d8a0de42e3497985362d0403b441196623fac4bc8f3b218a38443cf90c708221ed41fa4e11a18a3fac59889791e76431c841800b1c76149482590451c21420e8628feb166225e479d90832192129421c9095171d432670985c70272017c7a65083a18a3fac5988f3b16a2420a708ce110d81431e2e085c31c26412c82250c59fd62cc44bc8f3b00fe0a6c45f8b411c2201dc25284970a9e412c04d85c317221ed431450c39f0a430657e90bf8ef2299285eca770646288a4bcc3b5209e22fc4bc90bb9a4a17024bcc3b512f2171a45fc29b0d8122de47c88bf116e005c44a889b200642e662b8deca16f2dac84485c0a16b002c28e8ee69ad72c445408b091ad6292a859c5710ad216742864dd19522374451a50b18e7a2fda855d0ab15ad36c66d88a68a15f2a443838a94995f29cc6578a3ca15b0d9454b50ab958a15dc57350a996262b1458c8ae71616115437f8336a14f2c745878ac115c62c1c6f6845518ae30ca000c001127d306e60d8ac2a14b2c4c3678b18a1472a8454e8aa700522aaa850c38106c9427603f83ee96632cc41bb8fd0a11331c4213807896633cec59890638f3e3f440ac8b8896632cc479d9063213e0fe48448f3b213e0fe403f8629206a427463a509f858a40ca84ed04b1fa1426e1688078a11f423c2e25099937640ca783c7111e0e1eba7f1c00b1fc63c0284bc7cd20694256309800f00162d8a849ce130b81424624b9086a11f412c2a7508d8ee2422e5478aa5160229045119069a0d237ca844c07f18e21702843c42508ed421658887111611418e3da9062a107003c7efc00b1fbd41c68388f43a0521dc455c8a7715f22bdc56d8f43144542063bc8afea0ff2a3c3b58a96a0c72cc47e8818320961704277842720c541f60ea8276a0f7171c09b907796c62e3a743c6971d0d414e0058016a007078c5af4b31a006414a594cb2914fe0c4c5564b2996522cc2829c3b5209e41dc7fd905307ea41e63e48cc4a0a70ed48278b4f20a625e6007800b12f2111283bc3b50b8e3fec03d80a520eb3b4c3cf4cc5998a1ddc3b68afca097027482543b780c2018c1db504d892e10942214feb9fd63cec0069055209a3f441b6879f20e70b24819504d9fd63cec826800ca0e32b0c5888b0915ca2c5c5168a811e8703247a1506f8aca11da836c2ab154941ae1ed87cea0d3356c6e6505f935e417c57f5067841619145478afb14ee2be455c87011d8141963b88b1ea09b415403d904d002a00447e8813920960184831d045088141861f383e900194136801904ca0bf2c443668b16a0bb290457b8af914ee37b482dcc571ad541665678a71153e2b2c5688acd14761c0404850578f521e9c80d87072039415614d82930d85413600a8445076a018482650538f6a1712828cf8f14294136826904f8316060c2e2504d802204e42e3504787da0fac0064feb85a63fac82384a500fa004471d854f2097055c09c504994be29645348a6314aa3d248204b2b96562b042bc8ae2a08f01f416980150022110403081391c754116252854ea0871de457d504194be2964530802914a940fe0dc8664a07b2a445538a5f1a1228921efc3df0fa540e625284970ad13fae169807f00fa00540088445076a018409c903907ea3fac81dc7c91ff53fae169807f00fa0ed40088015088a018409c903907ea3fac208879ea07318642e25037a0562c7a61acaf915b62bdc61a8ab8a06b3f9c7ecc7691fb140ce76c90269b7f36fc587503195f21c4457b432986521e0a817cfb316393fde7fb9026a02b2b0c80a8b16a05b2b6c57b8029157140ae3b88b00a0531dc457d502795fe40963bc8a66a0472c7c2ff8ae4a0431dc480fc5ff15b540762ff8adca0372c642ff8ae087fb0ff4573501996162a9c56e8a431606289461d90179ab63e3a80acb1f15ca2c4458490139e9200a2808cae116322c14586900d0e220cda807cb19160a1f9c586500d960a115455f43fd958a2c645898b0b07fa28ba801c3b52005402e57c87e715ed40263bd8a5ea00f2c04802c77914d1400e2e3836d0f3e3fea800c5ff15c53ffe58a876f14c53ff65918afc9fd73fdc7f54397872e2b8a7fdcff71ff33d6457f4ff78ee23fd63b98aca9fe73fcc2ba857d14393fce5638589143d3fc657d8fef8eee2b427f6cc831f0d3fae7ec8b1a9fd33f9c7c2c76f1f093f9e57e8fe58ee22c6a7f1c7691b813f861638dd69fbf3c047eec771112d3f6e0c080a101d93f663b58afe9faf179463a4fd5838e0c941064fd391c6235a7d5c00d1f553f4671d8c710b8d3cb60e68f2c9f9f17d42bd85589f9b1cb43dc4baf8d0e0cc41558bae9f970b2c1648fb49f93165c76e4fc78b2e3f0c05b854f09ee2d4c0028fc583a20bb2705c19b033a382a7e1c0b71d2d3cbe797840c975f162c5d78c2a9a9f04846a74fa588da3e927e0cc691746187c30e8f109f7f0b4416780069837292c5168c1b162d3b461688201059e3ed433249d79da2275a79cc5931e713ef62a8899b0175041e2a981070a953eee34c846716793ee6007846f1f413e0e39b8f829f6f0fb406cc0d9061d3ed6239803a9f47038c7d1438d871a10227d9c76b16013ec664c863c9f5f11cc3324fad8eee2b5a7d5c00b001e22fa7d4c7310e5e) (ReplayFast.packedGroup 6 0x14d422a8f08a2472b746248a2484bb1d5412e874ea2232a2c5398aa1077a32ba864ca6f180a29e2836cacd158e3d5455948318bae2b1a0e4c8310391418e55583bd14f92f2e5e58a70875341b45204245a06a413c864824500fa377463884c90f3e1eac3e89035209e09146ee83b51c261294701807d18e213243cf80050c36170c6eb83a90ede1de457e4245a06a413c86482450d46418c3cf843d000a430a886c09b006d418e827912297970ef454f4245a0c640d482790c9004a33fc12291110d56431c2528497179644343145123888a0ed40308b890b8d418e81a904f20c5448653b911f8ed629fa88ec6c1052a1b1a88dca8f169a29da88cd1170e0e29f461f8a94a22f2a4461f8a789a7b1cd469e50f78b82133c2a790c721ee445603d873ea22704cc03a51118d3233fc1228e130882436c3608f5100c21cc40c28b30a21b44347e6510f9b3e0192886ccff0c361ec46de86c305222fda5e5ccff0ad22e8c30b8f111f521b0c332823f1b55091667f8bcb088a0ed403186c71bba09147a6510b8e7207e433251098ee229da1fbc3f71fa243b42a751078a3e31c2874c3f71fa2153c30d904aa19340d482790e921920184881c4ef21f3171c6ee8b88a1d343a487c84a5206a413c3e5879f0eb6440c21e8e03000a05841d882671ec9441654283c914d5440e1da86c0a20315b404d8b62a1ff090436350f5825a04cc87a8064a1fb2ac46188aa0a1f7170487685c6a1f3384c354871b0d8143de2e190c71cb2027487acd9f00e943ce56f90d3180143ae1e78a70a1d340d482790df21d612948778445076a43a2878cd5b1c1943be7e88e0321db061482550eba06a413c86f8e13088243a62e3806121cf0294688457f943e15fc50d50e585a20b3c5b150e395320f3c5404e8f82320b2c7478114a1c32a645848b1115021c445a650df8b820fdc1da50dd951e0f0c55250db9c26110427b85c0a1b32a641e18aaea1a72a4c1e18aa8a1a3071c53350cf8f7a40d2827c5e317952cc6005813887ef1704863837980fa31c214dc3bd15490a3614687070e022c0a146cb050e222c32012c29b004a435c14d90d906f22cc421390d3004a13dc0eb86a1219e43447fd82cd0f920e7c1fb904f051943463b08ffaa19f434486750839f2a420c2b650d9804a13dc14d844521af178c86ac2c72065413e163904e85271a6c220428d85260a3413b50d3804a0fd68628cc486f3109c363905516820de42e4818b07e943461f38619001d433e1bb85c8862f29dc18b8a5ca197090c36350c98d3e110284acc691746420e3098f109663062c598506b85aa0b4c5b1504f85a60752823ca7b0d9e29f245bca6914c6297c52a88b714b141062dd86c11fd7149439f4fdf98622a2a79dcbe91f1d02f617682cb0179380616482cb00e9341600984d11c0125e656b877b14d122fe16482cb16c522de22a8cb28e3b01f4827458f9516032450b44a3a082298a184cb1115862b945848029162d0c1e199858e85370094183829b031616ec45f830916820fd6292800e86130c1c012829b0b7622fc0c583f51efe34142f183090946149c5c744a38bc6062c30c8fde87eb2f2c00a8d25001d0a6e183802509ee38c486584a30e3a178c7bf843907ea25e414d90c5116e01f403d90831b3e01d4293c2cb20650a6e3db90350a4e0a6c79d90828a4f149c8358f011e430b1476c47b7859e1eda682c2411a0a00324bcc5e30d3640d245bd05507f11ede168807487eb009418390cb0e3a10e47bf85e3094613dc71883f5116e0f8c1f087b70e663faa45bcf7f0bc622dc86286a10d2a1ecc7bf85e31b3e25e403a82cb1c233c8454c8aaf14ce0e047084f218eea3c824bcd05507dd22de1f683eb0f6e1ccc8238fde8f6f149c6cf8fde8e3b0ed484a8bca87eb009418384f70e3a2d0422285e30f8240d2184c307004a13dc7188309031616ec30988bf001e3c442228b9108810c2601284f71c620c242528568861313dc0eb85430ad10c1e01284f71c621edc2f18979116e062c86483090c5201fc29283f507f21f3418384391e750c1e16283070cca399e76c90148613432445b818b004a25e43db8f7f0bc6150c2a484f71c62184c5dd856d1e220a6c184906b07e2433c21c8e672065433e71884410cca004c00a86a705ae0d4c866c1d11f360bb2184c02509ee38c43db8543219215b44bc87cd06120fc245bc979004a1edc7bf85e30a9213dc1dd86672192433421c869b0d421a5481987cf06923e6c16582ed039e0b1445b50cd804a432e27b8e13212a1102864c0250f6e43162f19034a13707ec332509580263802827c07f07f125e63da8978a09b003c7f5c00b1e023f760068fdc9c232a645408aaf16122c5c4998a4a92f300944bc8013084e38024bcc7b7166200942f189791c2240d43e183ef1e770b3c84d4e11966231c40058e0188221722598c07d030631c42e44979804a1edc2f2807f00f631c45c485c88f6f009427b83b5209a2f2c0eb8013094a10447fd85c903161ed466287b70c5201fc3e483f48f6f15b418487c907e110460ad81830271009620880250f3e0e7c1d0836d1c020192012c0251e7610443db8979216a2cc47f58e11087239f673e88969c23384c2e383790d8d25e682a8b308f6f3cec2088b311fd63bfc5b585c300ee225c03c836d0f3e1dc478040258822))) (q (ReplayFast.packedGroup 6 0x17942a18fed0c3618642dd85f321aa45440098439001e1a9c69e9033069a0b143e189c31cc2044c83844a785263fb41b884f70cce31343b085e90bc62e3c312801503ae11fc25284a70d421a548208ea1049e1f2473082c3210600143c3827705ce0b1408c8ff3203245ac58c8a0d13922b9c5588a4d15361fc454150839906295c3bb8a5c9d43199c16382cd0f9245b2626cffb0c4a0dc427b8e3105263fb45c78015189a3a843c590829d430dc47bf8b8f08723fb46268697009a15242a182930be6172c0128b4116ba3a8437e824304ce098c314818902fe04448c18fdf9fbe2c645738b01158a2ac45268a2f211b15e41084fdf9fbe24b464c908d15862b9462e8b16a3071e1c20d4c4d86e23dfc5c784390526199c5d98c4d1e0f405469dc77120f62bda626c3710b762d043628243039d2e3e0e782d305aa2e3a149cfed06e213dc34d869d0526075c02680130a8617942a485e30f823c1c30b8d3b20660b143e680e51cc23132783c3711fda13dc34d81d70bc61a7434785f30cce460c86a87cd1e0d460e1b885bb139544965438a39157629bc6548a9ca1d30a54148866496ef0e7c5bb4fed998a2de6862837087ef326462e437196f2004c213837107ee3fb284cc73d2107427c7434fed884e17027ebc5a31db90dc63cf85c71bba0dc476943f796f2109c8558fed002643541fb9183224a344403081d70f0a43a21fbd0d5230e2de421390ab1fda3fec213801308720fda7a1c6171ccf1654841478b8a4a1cf21fbc5f30b8e377487d83f71a223b4c7eb85a30f16017c84c86971cce40541628f42a147428c55451898ee22ae28c3cfed0f8e3fec7f68785230d3c1e81b8d6b058a3c1a8c3cb79084e42ac8c383f69e0f40dc76c8f06a30f3fb43e390d4a2071dc45524f0796222b0c5848ae521b23c1a83ac7a50e22440a7f6cb79084e004c7f690350b8e377483a518388723fea14dc29b151d44f689e87a493df1e7c21d89ee9fdb2de481a8869230610ec7f651858eee2b4a8c1cb79084e171c098903522e601928c0d10b0d5545fe3d49103188a43928beca7f07922ab2597cb2f063a0c8451b51039552233c53d50ab9bba3a8c88e800e8ef7298c3bd8ad0a15342ac854507b95b62ae45808f49186941767a485069d8b1e7c8194b79839e41745bc905d1d8a073c169910307420e7c03287bb0f0a13bc83d517b86f61b1a82ec79f22053b168bd81cf1d8a41741b984ef1dea3fa28bdd05d0f3e3fa21b9c5c706e61b1a8bcc1f1053945de14687a4a2eb29ec1e48aa8a2e70e7c3cf4ec5839e3f4409b82d31d893386622870119c145c629085250cc945b68b69006a2df1de4530516da0b21ddc8275019a0322c2a8a3c7bb2065406658290a720313d1e55e8f47161943468688a4aa16301dc03c80752161440e82e9032a1ef2c5c3808b1ea1cb3dcc53e50a7954e0f2453c505d858e073a827ca77154a0f2482e4f2b954a1b545544f23837a1912499cacd14762a7c5678f2b14e11ede53f8aad0792429a122c6c1223a1cfa0e7c24522a2073c827879f0f0a1f1c3e4837f220632b422284411c060fdc350869521f643dc28e85f30f6e24cc67b8f231a3243843bc892f15f629048a38aa48f6f43943db8628a207073c827879f075e440c002516ba0b21ddc8add0dd20b9110e7d68b00839f091422181cea1e7309c57c41cf848a3fec0e790f32065189603f8624a1e71a6c149869d0f9a13dc0318e13076e45942a3878b137535ae6b58fdf21e6343c388901c839f09147fd81cf22b5459687d854e839f40cc8b58ffb087a09141a48f9b059645942a48f7f05da073c73e51659ff612942a7916522c145ae8a887cea2d32c2457f8b1714962abc54091678e0e02428b2cffb087a12942a780b900ca02c424b915121ee45941649100a2cb2e3c5d98d9ea2c7410c5314dd19c2643ea6b5c9291ad631546e8877114ee0f3c82e500da01a2b82499ca9b16162c645268ab112662a0a8b0d0fb1fa231c48acc07d20954546122916122a2110e34a8e130882456422151618f7609128a8c2450f8645428afc349206545767918a50a2b7384c220915989ee43ec3c2854ea2a309143e091512065455e57b877914bd45468a88e130882018427b90f8a2a31a848a88a9915fe2c2458b8a4b155e0b145408ca922ab0ef418c885910e63d5a8a8c6a1229a0b148a891538ee22bda8a8d0290ee2453e5208aa51c9629da8a6c771151d452e55383bd14f145265478d618eee2a225cecd61156a1614563483190622b923f8c2ab03c60c641de8ca910b6217442c8bcd16e2202c439820f181a385c0218b9d0c9a1fc43858802a28f1fb46ac4f3396562b8c7998b5aa28b2b0458e8b2b15c644bc6008b9b180932a60f18ca8a287356c28250e19be636943d24d6b9ad6315c8704e3795262c445548a451b9a289a2bfc57f1c6e160c55a5141950e0f0c54e513d8f5244f4869513f93ee3c44187513d8e2244ca87ec52108f1345668a90fd152544ee0508036a273224447d4da99b522a6a89aca97226a429a89bca990bae2a2289ac3c3155944ce54883c3154d44c61e48a84a25f400458e512d830215c2895d1190f4943f66228a949fbf43f42828fdea25302d42a74ea3899e3a8a15bc23f056e09da750c4cf1d41449e2ff8a8a9b4b369455551258b86171c30c8c709e13) (q (ReplayFast.packedGroup 6 0x335e49d8f9697733da47bf41cf890e02dc86681cf1efd166e2cd8fc3087222fa3dbccd7117d03de07b902e890f168476e41cf9ed2073a1d0c4490c9d0e3e3af879e86db03745dc41c7868a074411140f78cce071c34f9035071e40045838ac1161e1c4466285e30f962ab41b685f319b21f9c494892d125e206c62a8c990fda044c2838ae307422a5c07b875f039d03de2f9854b0aa615cc2cb80a7145606746f4863d14ca121c16280ff01ee0bc453f43a18bc61d7c012879f10d2152c2a983a10b2e0b5405d436da06a33143e585e3071e40040e3869f0cce170c2e08e1300b61d7c2a9815706da44d4260cf190ae10db62f185c30aa602743cf854b0b8221a409a839f1dea0db46eb8fdf0982165c083810d119624cc3db81f1061d40061c79035038e1a7c33390010be61dac57b8ab915f233644948c5517c630d459085e30f962a942c587831f0a0ccc8c2cfc9144540061c7903505261dac8189001151e1f2c2e18aa521ba046c282875f124e1e7c416837f06c940063af876590d23e121c7d03520022bf48c290bf0dca00948c58765071d46162f19184a00340d4372802505261d941c791949de3022c043863e97c329446f98a52909f00545f046a98396090413b40418082124a29cc4d1127509262648248838f1d7c29c8a49160e1aa40129035231e2c3c38881c7152e213c3d2892f0fda33142f187cb0f3e152c556837f0b4228ac1978e0c909f33142f18e07225d071e29c8b07231e2c3c3889035004a292457e86a9198a178c3e588691c0e299480081c71c421e944278ef0a2d7227c8b5518fa06a009429c8afd0d52463c66285e3231642fa8b5cb450a6e065c31d4539a2d614e437290348a731aa48b58cc50a7240d42f19195a3163e127cbcf7f1f2d41167bf8fed0172411229cc6e7099214e421e85e109f9464e04380890819370e0058dc2a323140c325518f8dca132429c85e709f9463629c84fca31700143cf5187817e03e28bec1e10e3219328b6c0330062193a1c7c4c909f90a96152838e94070994501516b9f0a1aa47ec8cc50ed61f2c2f1903114822a943af8331004a1e7c43490cd06fe2a3c51190f10a093bc62f185530f3e029c778515b8aa616846eb51518162154a89ccb0d1ad21d3a0b8d0a11e4a05c404b8b6ea1e72a545a68a7ca1af239c49550cd8b422ce284cc5730b0e2ce44c3508d81660bb224dc571093615aa0adc15b0b91373e3f98dcea0e340647bf8e0e91370b2c44d4fed81723fb2713c5351c4d419e3d487a521ca1c1c8535041a2fa2c7280ccf7f0b85403e561845515c90916268842b0d82148c1224fed9efe154a7efc5c30b8204c426280649b832c4463d8b1687a33dfc2a983d10a9524ce0058dc0892f016c2b84371899e1c7c36042b18a96154c05b85a684cf200c42382b082f3132c0074113960e30cc587402586e213dc0e78fed0d2a11040098e310226125c7ca85e30a9217942a18697009a384c3478025085a199c2e489331e3204e40bc811104ce3f343dc905f0f0e1f0c37e8657061e3a847ef8a4b15fe2b0c5728a2d155e15e429a8cc1227236627efc77114822ae45478aa514ee14d460f88c918d5099e0e78fed0d2a1a5c026837109ee125c2f28e13022617244998f190a92150c2208013027205e4088807b00fa00547188f950bc63dfc34785cb004a403c5a08b5d0dfa099c13191831fbe408c3b8901f1601403e34790989267073c7f6837109ee435c24b4445801e04d42e442938bc633120ebcac51d322c620e7d00f20321eec80790190f92044c0e7837109ee075c22286a105260ed42e485e90026199c820813900fa091484182c520ce1ddc4998ad6a0cf456c5805041839e0dc427b81d720320a4c80787c90d420ed43b0866721960b34163916ca033073c662500f839e3fea783cd191b513a7651e8add18c229ca6b5c53515652de651d81e314e1073e0898371004a17942a48f7f0bc62de40e78e9d0f721e1c80791510026109c2e4813900fa01ec39d8b5d04ce09941769032839f2de4089837109ee38c47ca8d6b0bc61794333900f039e004c21384390b9204e403e82451e0d403e86b83709ad72de4089837109ee38c47ca869d0bc6199c80790d50f9a40dc84f8d6aa01f2de434d8e1313953dc636a8aa4892f1a540eb42938d36075a105c2670d8d044e7f683710b7a16ec2f980250cce0a4c08986150c26185c1058f71094a125c35086950ada3c44122900f1ff61f2484182c5094e45ac7a1500f9ff62ddc3b04f7184160dc427b81d69e872c2c5268b1315622a0c54d900316e632a2253ca47160a29f40f1900e8417044c30a83710a86082c21c81cf05a60b5483b420b86e2178c7bf85491fda044c30a82930b7a16ec2f984f7004a10b43338e311e86447482f84a721d21e1c3e78b8f20660b147cd82ed037a3dc43b88645163e438c1054f7196022a3c53b83cf20cd3a868148b16989b29048798ab8971f0e541be49c3869e40ca253c6a70f0e1f3c866903282273fb425387bb02251fc63bb8afa82273fec25386192122186c7f6829306e217cc27b86670a8617942a481130d2a1a5c220804d0026003c39c87c30cca376c73081d91386044486a87f10ee22b0c5258ae5162e2abc8468a2c8fe32a3c5208aff15722bec5528a77144626cc01f8f7082270a4c25383711efe) (ReplayFast.packedGroup 6 0x3ac12287c71fdd023e366808ea1672a943bb8a9e9a3303ac12287c723561f247f882c51a322a6c5478a3514d6459c5424d198cce34648598a3b0eee2902859ce9d0eee2b5c8b38a709d3b2c0480f8a7703c60c6462d4d1995622a845368a371b4a34642ff81e31ea509161228292995f3a745b98cae82e30ef40b850318016225a122c24520653f4e2e185c100b642ca3f4cb170e0e2c7a265cafb0e0e2c02255c5c91276029409c841180fa4452184c4fb0df509167fd80eb20620914350834d09560c243c2854a861340c47fd82c5048a1fa407586a1069a12ac208905f059621ec8d386670bc21f0c3c28b39059239f4265847b085612cc8a78771162e2c441848fd31a25453e57d8ab914ee2b6c5118aa515f20a6c22a80c920c70c6c7b64e7d80ea01e403b8b30993f151417647e981d609143508ffb2062199c3f4911320f61dc480a47e981d60d343509031082212ae70990db004a170421d86fb0a923da2208c0eb0d42444c43d91d9127a132c23d4245858a3fec07590310d4e167c12287e90de6009443d90cd0a96154402485e1016210441648e428823132c29d84ab085217242088b890e761ee23f4c66705921fa421c82cb1cf91fa6164859f219a152c2a880490bc202c47218d05127a1ee422486fd0f86327c8008a99149628b45578a81063e0ef43f450018ee2453c5474c9f952a291c53e8aab20c6327a721c03b00f24002668d11b160109167fd80eb20621a9c2cf82450de600942a880b10a961784866804910f6417c16286670f9e3e6c1648e7d099614ec255844908ca10a42e48cd10822460c14f91db23ba390c32551dd851a1bfc58951dba036129a122d0310d4e091421c91d985960b2473e4245a06203ac353859f219a1544058854b1efe0b2473e8d0509a2091417182e50b9209bc668841b0f9d414e0069052a1e729c46b58cb6a0b72c345238a7d20b643ca079c0f30c95475e62a8507158d469e07591a723ab1a843c288e4a34f03ac81891a70d4d46ae35380eb234f16643db508b801646aa818c29301d61f0481b80eb0d3a1a6c8458a9915863fec8898ae508aa292c81982c520622a02845c0eb0f821a6c34e804d1ff6444c8d38771203e40cc84591c5858a3a3e05b834f0b463a3a8d3c7cd01d5467e62c82fca227165447250f58ef22942875c455114540c649c8c571e892396472856a9ec711542bc833696b3004c07248e9a1d62a22472c56900b603da410d0311601125e567871115ad0a4e57b8771161103de2e08f630b9103ae8d380f7233e03aa07bd03516b203ac07b87350e6624cc8ea82c90526100677f91130b8503ae07b80eb07eb1efc81a40eb81ee469c5ac8a970cce2c5487a8aad206a475c57e8b0f0d9a2c1c37f86a3140a27044bb83f50b86170408d84b31a26239447488e310b2315441088f30e9e1d442968497238a2b8c53f8c7b08b20d9420080eaa3af0eec3dc51d596b24302470c8e111e143d681a90f51989474e4308364a3a32a5451a8c471509473e28f84d4a39b2c148e5caab14fa32a452351c996062aa453d8ca91489471e56f8b69144d470e0ce8a26a2b7178c1b84b59a34e456c5ac919f8e760fd48638cc496b3469c351915b206a03dc3338cc50ed63e142f190c7090e2a3c51187bf092e470c4d58f91154a2b6c53b878301920ef45ac449b95ba1bfc57044978b86126c24b8f19233e42728e2d1c3014a3b4c09c909d97ce1e7a66ac07d2139125e24b8cd4a3870fb43dc44cb80fa004c26581390b91470637f8ed6a2b740d46628f850bc6431c2e18eff02662116164807484f7456c2a5416b880e102413d816b108946fe555838114c543d62f185c3218e3bfc2e0812d099219c487a51bd8a46147c21580788e7701f403d873aa377133c49d43df87be1ee28dcc4cf12e146de22c8b74a36b2a3c1c38aa4a3670d140e682eca3630aec20d50c7a18e0dc28d6d1ad160d46be16a8074a09713c42e44cd78b86154c0c1904a86e3170c825855282b7133c1b8815b16a1264e2678cd686e3264c1b851ad995229fa8d5c00d001e225a8d4c01309a942ae5528adb14ee42ac5114c39959a2b1c2838ab296632cc40078c38892f18540c38183092e17228d3d0cf01ed437e5208aa5195229da855c19d1d65125e24d8496a08b0b4c03b4fed89a242aa43dc05f1fd920d61a5811904420bb20f6c0d7006d03de07b902e82272dc446d870b0c9a09f43a840f7a06a03dc35282070d46199c66285e302262bec57b8afd0e0e3e142438a23135641143e88af907f60e9c3cf86cb10f624a4493892b18aa2f8c47188db16be1e0c35b8751064609ec0d88253055a20d40f6487b95f2178c66c85f321be407a089d035198a03dc35282070d46199c2d4876b0ef22c1c58a8a650e0e411458786cd0fa20fec8d38929124e24ac62a88e311b6044c76b8b831b2e1d443a78501084209ec12982ad097721ec25d51a7961e178c66c85f3225e437e70382c721bd469687d8552a08b178c3e883a70f3e19c43769044a34724a442c8e7690f721ec42651a190f237b28cfc5c309360284769519d89da14ec28c86c0a3370a440db8204a333315c48951978b42152a8cac8e317051cfe268807681031bb404082b51eca1b1c28f873ea31f238c76b5135885a191205ec345074e178c3b085e903a202f2800c53b0955))))) (q (q (q (ReplayFast.packedGroup 6 0x33b43e38acb058a2a7c56b83c315a217cc4e98df31252475c5598f4702fe2de2675cceb0f762b528eec6691982235463045078ce6141a67ecc5319f947568a68a98a36f002c00791b682ff169402386a11a6e18a40c4817f19bd22ce005800f001a22ca8dbc00d12012d563668b54a2ff1bfc567517d802a0b5a8b0cdff0c793d5e18c8f56a0af1e8482b42118b1a084282cc5e320b1382e0438e0a9ecf0e947b3514f8dda432a877c66d0a0d400e33a90029f8f0d2c7e34f998e863e62783c87d1e0d43ae00d91f8a16b1e848bf506f8af243aa721c0231c8536d622d8db484f7178c13d41138cd2044a133c08904cd41668778b289c17006c7054ed18e723b427b3c05f1ecd056e30c815a9fe319bc8be4fef8a924582298c67d0a6132c62c48cb09fa700547ae4f278b9a3c9a72fc35f1cbd071e15d81c69f33191c8ee4f7da16a2daa682cd051dfd3c1e13a8f989d9715e47be41ff840207fa756c35f1e0d3aae1fd91e89653178c2a548e585b22ca22bfc77f0afd226e290906e887f152421f487d84ea3ab20f3c7f90fae2d140f387d4909f0d4476545e9810e022420741e78e16079c32644ab83d619321dac5ff19b1075e0758ffb240a48040eb8fef21060b241da82c51fa61e6425585e9059621f22f4cffb240a075c3e480eb2402420c7f782c9076a23941628fd30ec21e6425585e90b963aac2ce85731e0e213c7e985cb11ca16742b9889b01d61c1c909484f959a2a7c50e8d6b0e0e067431f8bfb0a0917a69008ff0876b16642b5878d01ee3b3c27683b5096112ae77f84d1109e17a42555013953a29546f48a1a9fdf460c9008ffb240a3aac7f79083058a1f248099059224619cc7d6512395723c4c8a7505995122a2c54391d5151d404e5ce921b16093fbe07590831fde0d3c8f34fef9ff6420c75592050f9248043bf8ff31fe20b147a38a9115162a1450b8a6b0e0e17fc66d8f4e9e8f3fcc783806f20ae407453c89291116448a037c7071fe632f44948859241648443838cbd125a3264494888b00de28648f28a6c80df222c62a88590e0e17fc0378d4b0ab220f422d91b718463462755d2050885075e0758eab03ae125e904834f2105075e75580ef1ff61f24900920501d641641a1878d0ae616940eb91832436404c24b9211243648641468505125231547a38029157219a47f7521b952a2b845558abf078643aa809ca8b1526404c54352199542428c7a48a9ca1530f0c2828d8d2141075e5738b0b139228345898ab116322b1437f867308aa00a429a90a901e631542fe860111ea075c15582a30de941668c180eb1ff648049028eab20b2420a7a1cf4316154796064806e9d573aac84192190b860b148f28fd2a433420c1628ffb240a1f249008443051a486465e892910b2482c3bb8aa514ee288c6118adaa4333fcc5458a95142e29ac54985ff19b630ea90bd12314f1482e5638a9f143a308c5385207a40e1e7c0ac83b0a40f13cc37b4eab9ff61f24900920501d61d848419207069e0b149049149069e110c7f8828d197a24a462a8eab222a41661a78ff120b2479e2d2878ca0b33eb433491e69d572b34565849720b2301c0e880471d55481e8418ffb0ec2172c3e49201240a03ac90382c524164522907c777151d482e221828d1e0e32f4494885918aa3fc49059115242616142c4920f1445484e90992158eee2a92909ccbd125e1fb44968c991252315442c920d033a3e3c31f8535241e290455c8599176d483e603891303b211242b487890b32012c89281d1045148363bb8a22a4170a345668acf1596416433486cd176e166487952078b961f243bf8443058a481c1468ff32416483490792118eee2b6a907ccbd125a32644948c55111617fc0378b5b1a9618e42ac883d0a5a46dc0ce8c4914d946de5128a15144619a48db864ca41b3fcc5638a9f143a2b3c2ff8eeb1875482e5558a2920363bac28252098b3a1e3261cc7771601125e5668ad7092e2b2c7898c38a0b72c64582828d20b53a763bb8aa51d3a29027a1cb010cd23d0a903ca8915162a1454d8a171d7e29aa902c7bb1ff5480e6848be919f948063e38ffaa3ff208c09451fda3fa19e43398a46a3fb2afc33a8a38a3f72e6c49c51d78e0e19cc8eb4caf95ba2b8451e8675195d47a68f4831b142547e663582a91c1547de88e81b30d8d47d66f48d5b180147ce25784b11ca6148c8f8ccd50f7147be50c83bd142947b65e58a71153e287418d8ac7153e29c450e8dcb9b9647ae5f48c238636308a8f4c313062a28628f3c673157147962cc850d0ad5478e1ab878ca3c329346ab8a329a331ddc53b42458cf22902075c0eb048a34642f187850a9e170c2a58157004a19c48b051df8ef2298a8edc7791549476652e86cd14c146ae52e8a311982294a68ccd19048a1eec07551a79ab637a261ccab3158e3d2461c4d19a10634648c1cacd222b1ddc57b4fada22a1f245ce8fad15722c0480f848515b53eb67d68707229e2a2c82e8a86a29f1c1c8c18cbca22b1f1c7f84fefa3ba41ec7d6914f234e476268ccfef1a32445407582450f921a845ce91ab15722c0486e90eb15b546ae12280eb0d42199c7d691ab23b32a2c5448a8723ab17fc78651ab8f921c1c8a791a78a0a460e4948c550eee30e28a7c707153a41745504fef81d609143e38fef15f544568ea80ea9fdf) (ReplayFast.packedGroup 6 0x2c024b8c97509a225c264ac137192a2daa934d269154949e61aa8944a0971c0486b4c95a09632526b7cab11ade2932223d2651776111c32f52778e021b3486bc6b521ae1e9a93ac2970cc949ce01c803b0cc149c62e085c3026a4994214803a969311c45a442998cc2197414c873ca4df119c7e9526d8e022b3a935c3c917d549a656d8b0114ee48762ff921c893b1e3424e822aa43b228490e52658cc23a0432e4b818d2e11dc5c092648a37147c28d865ca4cf197c2918660a4cb11dc01c8660a4c71ddc8454e8b8d420d5c7455261a46628b292fc675188d495e26284fca49f2c2458f8b171502325c52587e910b619d40f18b710c992e9e0f1870717d509165d38245157145be8b78af8848b091457b4f719a5a45d41e48f709dcb3b9484552398ee22a6291ac04b045948ce3b88a22a42b0a343d34d7d95ca2c245618a2d149635f4540520f80f601f48f2406fa40a01ba4fec06100be1bea4dcc2990d9125be4b789b913fa2012906c967136227d440251e9807600dc2b8406f9ff61f2403751cd83ee08aa8e1cb1f2266460e62c8d0ea2672a645578a4b19522a02037d20100dd44c634e8d32992f2c245338aaf1496325c540511b9dd61ea288cc6d514c141d683a90a70f5143ce05480fea01306f411349d38ad215ac91a846924ad1d763ae8ab30b12286a3aec5850b1a287224bc5690ad6016c919440595021dd452741d78eba08aa037d2251d3a101403781d7153636a45858ab116322a0c5268a2f1e7632a20ebc4051d3a01bc91281d70be642cc494892f10b21fb45bc89d3092d31b631e874d0819127e25784ad09ea14ea24bcaa72266290c7c78a2480df110c24b806f0b3a101474e922503ae17cc859892910b2420c1a7878d093e2de68e68a94893f42cc49787ed1252216424f89d38e0e02444e9877721bd274e4748acb16f2274a24fcaa72266290c53c8a9106320aac6ab840d017e063c2b6849f022d02465428a35151e02445354497880a01bc35384968ef70d3c90444059d3a48940eb85f300de10142cc86a117ba36043bd8979216624a4497881b10b231543f68c6d20120c443c65009a1e6402448984490ada02fc91c911785f2355c89850f391d22a7c50e8a571a122a22859d119197644143d64d818d4234ce1ab9208880b10147fd47f1a3862aa2202d225080a075c74e85f308861fc454f8ad1143a29c46b58ab31512067461f858d19f51fc63f88aa7222e2c1455d8a25033a24b42c285351f611fc63f88707241a16243bb8aa51572446c0ce853519f5101691281d71d3a17cc037859d06ae48243338d33088648a4929828d1252460c62a924f089215b405f840515962b445678a890d9a43ca202d2150fe20a349148929125a326449588db10b2483c6ab87771572161429a8405126d34ce3c7820721060b2422190b30cce34cc5668af7222e2c1455d8929125624b42c284330a6a223446d8c990c7a124c6c391e91c1534ce3338d3311d22b2c5688a711ad62a243838cb70d96248c01284490ada24f406b89009a671fc435686670e0e483c65d892b125a236c64c87771c4a259c53b8ab90b0a14d46c38d33196e09746c086e0a4bb0f346ff525b950e3a6c51a49f793ee3e9a92cc341199147f68fe8b0514861a2c55d52578a1a3ca62e48f290b85470e8e18d690c7949565528afb15f2288c55c819d0a6a48ea929cd1914e149361468af7154a2bec53b8ab9079219cc9265251851a48a4494892b18aa236c2898aa724962c0a927c6670c96460a85ccb0d157a289c1088a44986742e4619524d95ee2be446c8c32a4972c1452186cd1981492658180911489491e1898319146149163bc8a4ea4871e7c27e8ef4a3b34764531524186260be291fca7714f61b3453e523d91c6236c35a9138a47718f45fd8cd8a473293c5368cb1142948a691490a7245233648ba523791b6216a91ac5690ad610a4919c50d0b9148c62b4805b0b8148be147822a97d72fac3d35211a4222b1a916caaf16222a0452586ff23b948ae57b8afb1602290433a904ea4530a343d6522795620674517406f8efe01bc912c2c72105488e6428a9ca443175c6484e998556338246ac8d5188d24de3398e988c6b172c203840d06fe18d449b879e9b9f223c6e780d2a43f0f14151840ca43714d490d521d8bfe3d3a90dcbf30ea9486622c864a8d131a2407e427f8c0218f20b7c27f0e962d140b7863ca42703343ee4199833218e28ebc92911ea23148eb863ca3f3065c31e51e985521b7c61551d78f5a0ffc3aa4c858dfe14d4014867319093976019802f00623972780d0611e0146be16a91d6a0c30b4c8d7503187ce41841f4800f206146be03d861b23ca46ba8f3c5a523c71a848f151e589a211128ebc735048e4114891c4d10d913fde34d91e69fbb002c0078fdc9f5b44245404eb3845a08a4145820480df01bc6624855833a0c6c61188551d6501be81d9183229201bc74ec2c52105320e3f6817f9f1e284a0a1ca37200629b2037c06f1906481474e406f83ae320c0a192051ff61fc40378fad0ce6448c562406f82fe01bc61c4f47944629dc675cc4918a6308a0a1c1d70f821f1c7fb82c50be6050c675817f0ee62c7c5578a81149632ec62c8ca899d73ab43b98ae5163e41bc56141439fe61dcc5728b1f155e2a040a18a2c9907075c6418a5719d6)) (q (ReplayFast.packedGroup 6 0xf41d9c6190c3644fa161c5e30de6009493241bb8f8215bc13c8301007a1f0c2238b290a9615443798f7f07ee2ce41ab80af07660b5c0dd81b504ee0b0c03f807b1a510fde22385510ade09e4180803d0f860fdc4fb82e31f7a375c0098f2887ef111c2a585cb165215bc13c8301007a1f0c2f986190c360fdc34b834d1f7a1ec4009800b08ee39f60fc866287ef246c82f8ba907ed15be2238b29256e111c3e18b2904f20c042b78b4f869a40ca48fc19b081115be1638358888f1e2413cc279007a1f047098b4f0f1a1eec94e4279a22600f43e083010f8641c413c89f70ade1a5c7468573088e1eec82f891b0b921bf473e891f0b96154c05391f29cfb2abc5408ae515862bfc54c8a2d0a6a19f461192370e9d247e8da891d123e248446d8c990fda39f479fcaa5153a3c7633e8c2c9cfb39f429a874f0c7e19f478bc19d144539f65378a1b1e2a2a1a2e4c7b903063ca42e48b31885219722b7c7c104f241c488983010f863cfc3c68b290a96266c2a8905f1236172c2f080a7256a15bc5408ae515862a649528a2c8adf1f0c8da891d1242236c3f6803d0f822ea43e1830113ee1dd478b82cb166215bc03d87b903063ca42e4801508523a1a598cd2916623c7473e87391e7a10a493a4f3fa0e2444c18087c30ae63cfc2a980a70f7647cc5578a8115ca2a6442a8a2ca3e74a848814f3fa22600f43e08279088e01ec3e1830120e2172c2f192b50f0a246c79f91eb95022b945258a99145a41f61de9001a3d63e3a79fc91b20be2ea48da891d11b6305c32f856f8dfa1d3c623856e9b8711dc32e44478f8600f418089f706e217942f0844693ef1cdc8f8444796623cf43c2844684f31f0c01e90710096186430d89f70be6444c1808ba904f22ca42a5905f0b960fdc48dcb17255e2aaa1fbd07d236a246c48f8aa107ee2a7248dd1b5123a247c49088db19321fb480082ab185629bc60f8a8684f31f0c01e90710096186430d89f71a5217cc889914710f60b2c6888dc300ee1eec01e82790ae60c043e187852522171c2e58f7f04a24ad482f8ba91e7e26dc48d907da5122bfa48dd1b51236247c40d888d193200046a686390c6e065c0cd8dfe9e7f4abc58b4dc38c3618642f98f57211622b447f8dc320fa22ca4fbc6970f821ec44fb81f91e7d444e1639146a0e3168c59c8b2920650c0601e82cf06021cb416882cd12ea134449d87c11efe1eec4c591a4860341c401e91131c260b341808619210e47cc2f092bb8f1245928f9c4411eae1ce46ed43019dda0c043c38660a2270ce41a1878905a23ef2838c03d059a41c47098fef22262d3e2a18ddd169e1e1489fd08724c9444e70e878d1c064a72838c03d22260b3402591f320e2186430d87850f6a1ec489f82010cbd41f61088016a0e300f416787c318521e143dd87c10de6480c16182c5076641c4127907ca5672ea4955c75123564aa63bc83a8a40707ec7d351f385a20b147de51139672451a800ca3d18ba28e27dbcc290e6e195c7db8b309ca7394c24f4f79864a284201ec7bb20660b1401e4f578c32186c0074eed884a436a708c6190e66264a5f7c1a902ba3de2507ca550ef22ae224eca1307df1de4511403d8f7640cc16387c10f761f0c95980eb007a168c59c878d06ae384201ed2b301d61f043dd87c3007a16545c38f9522261e3405f844906220fbc54c8b09162e2abc5408a2d15fe0ef40ce866905f2216c42c8b7110e6193c7c78bef081a07645258a67053e12721f7d1031d3e4aa48009152807b4acc3e087bb0f86283c54c8b09162e2abc5408a2d15ca0ef40ce831b0afa308c064920310ba216440f887315fe03f47ab803d14960fbc7764a0fa5561eec5078e9fa56240ca507c59f256603ac3e087bb0f86012450791f309da17042f0853b19aa3a7a955c7c322061f0402592b30f761f0c95592bb1dda40ca95ec01322f93bb6075834d1dda1ee4075922f0a3e17240528f1ca45f27dc740922ea57740cc1f7c0eb069a0fbc776c07b1f4e0b2410243ef99aa0fbc5dd8eeca5671eec95b92b2a57308fc15a829ca56f2ce48194bb9815e154259cc5a31dba02dc1a78bb90b460d3c59c80250f194ace30a85f30f761f0c95992b5a2062aba959d2b315322a045168ae50afa33aa959d14d2466442478a887310b2308c7c452b18b3e2f72957ca2914fa2b8454a92ada3d63c52507d22d25562a9c5558a1915522a8451b8a6d01920c7c0a181e3141d48b682f922d16114aae9549001144a290c56e8a9114f247ac60f52a9945229f454a8b7917d23c52953cc8d0c79480e54c8aaf150228b4533920315c94a962bc8854a547384c364522d962e48b457f52239556488c554438d85f22fa41c652a18ee24a7e5118a77151e215456d51b58f2e1dc48da4dcb936e372a911caa724462a8294ec6f300494a6e22a81e3063e03245078f449ceb1cc473a51b98e5e46e294cc47724c94a5e54c92958eea2942949ca87152a1a2c51a52918a3610a4932528f8e621b22946c2f714f94a2e85c8aa8a5132abc5258ac3042228b2694c015001a11dc39c8d28a50f0d3c4a2449d869a1272942c73900ee119c32e51b7a4c646da941c3e71e7911c639b84710cb94a0642c9240a4ff1484292865c85170a3c145865e852b0a4414a865ea4db49b456846e984861ba4361527d957e1c0455e527b9b46) (q (ReplayFast.packedGroup 6 0xf7e324848a857b0af40e8822c82f32b7c55e90ef15f1028601c90c5021a03dc2e085c300b605e41ef92310ae2165c05081810a1a1ca41f28e1306e10f7e08685c11c2600e40bc87bd07c10f663358677157105e61ec80f7021a170402d85c3007205e491885710b2e0604788850d0a3e0f7c1f283e39c26456a0bcc039021a170407b8e1302f10f861588fe887b301fc08685c118e201ec1b88329858e3e12161c19717e50a5e05b82ec821b06ec086427996122b9456184550b79043601c90c5021a186c01c82791fa240d4052c0a51da64274688410d80724314086427981ee00e430a817982f22c3c58a8afd0d9a056a0bcc2b11f09043601c810d0c320f9c818876b18e5043601c9035021a3f440988d951dce00e407b8615076627bc16386cb1f0a056e5608ae3161e2c546428b06821b00e481a80f70c2a186423d80391d062ca416a85a7076602d47ab842b0b7e13145bb806481ef06ec08680f70c2a3f340ad8d0521b609e20adc72d0c2a4a0c4c98b6d17ed04360dd810d02ab178c181410d807240d407b86150b8605542e08e1306e206042b585731d922efc239803b021a0b24194415581ee043430a803902aa1cdc64a90c505a649c20aac615250600e45b683d91f02178c4be410d8072431407b86150b82170c709810d02aa195489690c682ab18542a6410d8c2a170c2e0803925062dac09a817923d20ecc006873707b103de086872d01ee05547e68d0521b609e40ad84771b7a19745dd82970d261d7c0c183ed0d864064120820284f33f3466b872d1f9a00e47bf85e323760f843e983e317ed0556086872d01ee00e430c861b088a254416187c51bb2226c0aa827891371cb44e584d108ee36f4148875f0d850b0e30c861b1a5204343968951088a03dc01c889b08ee0b0c00984d112e2171c0308d109137460493242c388ee10941618b28821b00e4862810c86b71a1c55c410d81ee0d6c08680391656170470982b1065240d22e4c67d15f90ca62e08e130b8600e43de87bf1d06456c903809d00fa172403184d50dfa005421482d7167a0ca48ec876f161e2c543668afc86532ea47ff889b0652430244dc90b11b64aca086c1bb0072431408643e19e7a0f843e9410d8072043481a454d99ae1ee2223c905247a242a086c03906b6170470982b10b8603dc5948e830f7e431c66b85a7013a04340ab920700fa1ee40318fb722fa13521adc1bb088d055602680132522197432f90fb0b8e1094100854d02723f6c158835b0b4e0554087444780724314223473f953a29bc4a68a38888f111c30d861901ee09e49329291084a4692223c039218a111a2decb1715ca2b0c63c8c4b1189111e223803918e6186430d803c888f03dc22380390c321aac379910b004a11dc21491a4888f03dc01c905923020b0e44d8425085243ec74140f7858603da222c6190c362fda11ed08b0ed624ca07bc0f703771ef418140f781ee06ec11e80251c26310c379423d837600e4355823d218a00e407b8b6b206a0ece1698006847b03dc941803900262d24222800f098a0fa409a85c32032178c16387d3072a0aec39f40f78c3206ec01c86ab01ee4244012816d22163d5a07bc0390c36186407b803907ce08f415890c2847b3dfc2f085e30b7a08f45c787d2837706ec1d9928321b6384c22343b3876606ea4bec51b0b8106ee0dd928300720c0c2f185c30b820ac409a851b1dc91cfe39f85a71f791cfe0d189fa837700e486781ba8a4f2c3c57e86d516350fde3408683147106ee0dd87bf060700e481a41bb860606ec594430380721f4a0ddc0390b4e1f4c2f182b10bc6186430d82d30072154c0578d1d0f623e0403b92910cbe490c0fc86cb1ffe06ec180cb37155906ee0dd876b217d06ee57e8ab9175e290207bcc73007b1dac8454039807a06ec01c861518d100e60dd803d0d2a1eec07b872d0cba197c23381b90a4e00e207bc301007a06ec4a486950f861cfc07b873713ee3e0c18187b881ef1cfc0dd803d0b3e1a543dd87c120be0c044a487c307ee10e47f78f2901ee153c08d85cb12fa04cc0058bef0e7230a479e83bb1776198c24c8111123640cc95892b51c8646d48a68915070e474a721ca8115ca292c54c9001145925f62cf869520e615ba4bad1ef142d1cfe0dd803d0d2a1eec3e0830112921f0c30c861b0f623e041fb84390e7e01dc0dc865e8e7f167c34a894907ee3fbc5f7873f117f2104819473f8d2a25247c092650cbe0b2c051849903f225f41ac43f78b3e152c2f0853b09623b3c81943018376167c01e86950f820b4c1fb830125061cfc03e873717491cfe64a856f8ade10e4011803b093d15be2a585e11c8614ec23384a8860300f416981bb0d2a186430d87b11f020b5494241bb807a06ec30a85951f2a11cc3dd88bf206503de07b84d51e52018478c41bb807a1f0c18081bb0e5a0fdc39f86190c3615bc5fb908721d24a8a39fc72d1f9a27dc68284771b7a197481f82971d0d15be0dd83f7007a1cb430c861b12a234a45fb855321f6027c39f43f7807a0b0e39682d3235e0b5470889751eae479213cc6190c364a620ddc7c107ee06ec13c8301007a1e1c1618eed21b6004c00a8fd3069a0b5a161c27903760fdc709803d0c32186c84382c325750fde0dd8e1304f200f43c383f72506436c223c47108890fde13c81bb0f0e) (ReplayFast.packedGroup 6 0xc8c5a1879f0d96111a0a6c7010a7e16a46228929125624b45f188db19321dac3c18e2512ce0c5c0a68ab8897700a47d9414d8b1614d463c874f0c7a053436886d31179044e465867b16362c3c0148b1d0be629fc1fd85a9022615bc6624113962a1c0457e8c45124e238c5c18ed71256236c4948c550d9a2c9c5838ce11b2e1d3c08989132006094c156852d084212ea2b7cafd161e00a458e8b150e0217cc622892711c63b5c25985e31bba24a44458a7f12660d6c2b78ae30ef229944b88487189228aa2b7cb1506b6199c3098bd30b262e8c84a8bd51c06026c2b749338e02311449588db1252222c3668a7f0e9e14d4560877914ca121c1658a2b1ce62b8c4b88c488cf740d433d8cc51096178c59385f3005224cc3b58af914ee3114494888b17c624f47c28fc91356288c1918782927b2bdc53b895120f519ee662884b0bc617cc014893d0cce0d6c33d8b0115f229dc62289291116254430b846d0b2642547038bd51c0610e4880495196462b6c7c28c4912a10c5e53b8323062e25462438a22927b44842f988cb126625442f1893d06463e143b59184927b25442f180291f0a1dac7e4927b135624f24a8cb330bc600a44a883230ed63e1493d8a23074e0b1c243879f151e2ae43658ec092e315cc4c38edd13092546014876b24f62c8c49ec82f0f4924ce014902e919700a43e8489b863628aa425c76b15f5211600790528fa72b545448a7115a228ec3e2c387183e212c3cb4765905a428239dcaa715763a6c521473783b23b6c20646198c322d12394c0db1cf11bd68a5903c8957192c56642038e1612aa0dbc1b704051a0e73d8f2e8cef0aa436987508c371b343828235188e23845c146199cf60f8a30ac0cd0131172636982a70ea116fe14d8a768b7b067450d44939c16124a0adc54d162a056c57d454d937e38d4524445186b62c5457d8681157d0d6e1ad85c915810d6e33d835a8803180473f43f5863a2cb21f1d19317e61fe41c1840687b30e0c3fc43d188ee19921bcc6971ce90dc61ec8abb0d022bda181ca8923da2b5213dcd35154904e69228a768073476c52940298052481401c40f78a6a114461582c30c7900f66b58ad080733314014c039219e03dc16580f7005204e421e8439007a00e481a85e323160b2475e415b8d06291a0aacafb144629041d48935154904e60aa815b007a2d4477f85c10b86132413d887b22a2019409c8303108a0dc2181c03d007204d41f18fe2827301ec8d7813884f7056c1e8802882b70c0c30a803d005200e42f18b291d0615cc2d0815b21f61344264827b10f619c48c5427b814e1efc13d8f85152e2ab453f8ae310aa28aa13dc2cf013e001a01ec029007200f413d80f707ea100421e8afd06f23f92200c03904f600f42a690c50801153607b82c501ee00e4014803d18d242641fa8ae3219a28ac13d8a9714fe40d401c87bf1d062ab4053885487eb00e4014854d007a09ec07b843d206a0de62f185c30b820de41fa44018b8610041b8454d807240d407b827b0bc63a0c05380390052381c84c87bf219a0b143b58445a53e2a92200c73b03061ee21f2c3511a0d0f468cb813284f70b1c07bc039218500f601c803d15fa0f941e88d95005210f421c827b007200f430d8fd101ee40d41fad18b17ce2e221e8c039007a2bf41e883e58bc63f921f0c1951bfd0f4613d8029219a00f401c8a2b0c2a42642a980a7058e40d401c8a970c2a2b8c3df8aad058a215453f427b807200f486040f79dce0b4c465403d82aa186c30c803d1f0a0b2c18180f70c3609ec0528fd084f700e40148f8507a21efc30a8553058a09ea1e8c667164e0b24942427b890e3e440538987021505e6233842a81ef186c30c803d007240d43b286f317ce0b1c07b410b8f06243440f876b215503de1f38619005203dc08584d51dce4112085c43d09e609ec2e340f7802610e41e8827b16ed00a601c90c501ee00e40858afd07c201f40bc80291dfe0f9486d82b1217d0f8601c810b15fa0fd40bc802907c23f921fac10b005200e48d78e1120c224ca0ddca87151e43bc545410b837605e401487690802042c16483f51fb1042e3b484010072042c7f4440182f200a47cb91af1c220f8c78043f58bc610041f043e59dfe170c23c8181175904ce70785c2821703dc0bc80eb0052178c2e187bf0b820f84264812d080204cc03286710f3e0dfc13682711c260b3c2a9854b037202ec085876f044e33da1f1c5e30dda45ca1f0c5e322b63bfc86d417980720fd40bc4279885a0ac20bcc039219e00e430a8b2b01ee186423d85f3005205e45608c73160e2b8c58a91af0e6a115433985351e0a122c21687d30bc63a0c594893d21f6169c26480af016a01dc338910e82f300e430a8b2b0be603dc1f081790b961da413c43e18bc605e601c8615165603dc2f98f85056210b459381790ed62bec55c8f0915b505e63b58af682b7178c30d91af1efa0b4c7ab8006821b074411340f382f22c0a050c455196900a605080391fce028408680f70072178c3de85c30f7e1704556805b005248c42b885970a1a06041f185e30b82170c1f282c7220e375c741402995822c1c58a8673161e1bfc29a85e3140a27045958ae302b6115401486d30da203cc46e8c551122326447a848b126e3a6c21682a31c160ac4741863d1cda375c30080ef0de9)))) (q (q (ReplayFast.packedGroup 6 0x2a3c4898a90849f22f4859892f0fda3ab437a8de9154a248c55540e58b2a02043c68341176e34cc0728e030bc637ac0c48f6081cb02046998595176e1e341a080dd08720c443e487c701ca3e5424c824f00be17b463a910d1ec201ec1608f9c849f037421e80e51f2a3d04224843900ca028c05f80dd0f761f242ca8b630176153c3cc90ff05a6086c146824f10b224a49148cbd062d093e492911714f229dc53686690939039605f87bb0f9217cc0c480e505aa086c8598929125e21643f69117149e28545368de914d5086e58c8ab114d22a0c54d8da91e4a2fa428140dd8b2a026c314867a81031f243dd87c70b2a1a843c3869701023f1c06b80dd1af22e5c33d852113362ca4730862718fe0fcc10d830e81af1f242ca80d716a63adc63a80b5015e019427c843b16c60b4c656879e81af1eec33387c90b2a0b5c2b68569017e035c06d85f3049e401c1469229125224ac42c88db1196249423c8aa514ba185453b4925a1ca2aac531924114f911e623c8c2c9197295454e8a6f0c2b0f249204479a3b21b3491f917524822aa2127c05f0ce2093c1ffc0251651093e02f86710c4e14748a7824e85af018c3dd86670f921654224805b1c62185475b8b290b961e6416b90cb07fe2c645808ac516162c4c29a8f9916a90ffe146924d08f21e943d383ff0bf22a8a23cc9291256315446d864b160a2aec58185350d9a1d3a1ffc3c921ca45d453a8a6f247e17e429a8ce107fe3e7a16bc0631c623adc3cc859500b611243dd86670f92401c127828d05ae005423c8521170e02fc24e8a8515522544553449d893a24a442c8c550c96429c52f924114f112763d28505062d093e95e90ff16c5020634b86a10cce1f243dd87c70b2a127475b809b1652172c5a9879d0f320b1c16481d1058a02045c3856d0be614845ef844900b6189c360807b049e09dc14f88bd11962c645588b01158a2c4c0ce85350d9a2492465c28d119522f65178a25144628a450b8ead1245020624e8eb716a61a5c2ca86a101361e1c0e882c500960b241638b291336199c3e487bb0f8e02fc5bf807b031208147ca82230892020445e8a2f144a285c51389519d5a30ca45ec5cb117a0a344658317197a24a462a864b127b17e457548cb9a1e24a44968c551932192c5828d85157522f658c8ab116162c4c6d490631505127634b86a10cf618a416286a10d2e19ec31480e1093a3e5471880610bd602ec63a449d8b2a1a8470988330d2e19ec31480e30f0e1f243dd87c70be62f7c313807f117a153c2e585eb0f3211045a082cd200e00e4465849c92671de452948cba27a24b44978c990fda232c8098de91b0a298a465ca871b0a2a5245ec0e1009602ec030805f08820b0400a80270616088a427c7e721a63d4a419ce030bc6377a33dc5951c722e1a314c5950c46123603e8189091a3e52311cf6101ca153c00985eb0881026e2a88fbd0136004c5c390fd0ad9085e064857d1d49037e7398ba318d2026c06f8e030c4e34dc29282171f4918562d18bb881271b7404940a1911602822fecceb150514660fd8b988a072ac41c08d091ade479c51743b385aa0eca154c389064e103c1548b190f8e393227ac53f0b4639445da41998ba6066226ac5350a0618c444585d30b9e2e0c68981b104a610842d787f90ff637fc44187dd08ba025430a44af95961734574446b99e22bcc2e68ad488d32c643dd8ea088c749ec66844378a3613520fbcdab1371040611582290576009a01bc833006e011c1a88115016e04047fd41f38ee22ba20c3c623005218a2080c04706a200dc08a80b720f102b60d28cf8806f00dc35080ad0b36331206acb15160e2d7c58740ad858a02b44f581a3059603b2056c0370d42331201bc0371066068c4f58bdd198900de4198351008e02b42fe80d51e2211a423182cb006d035641985fd01aa0d4402382b9109e08ac0e681f703e6035c232856723d102b606a883306a2011c05b80ad0166040421b910d030e12b423184651e2203b415c91cc886f00540e68953001a00dc2348eee830f443421b8f9b00ca0aec33d40d590660d440238699106e0354788846b0bfa12bc056851918062ffc07640d58d320d440238f2d106603540c381a300ea33e423380b3095e12b427a8f9b2362019241bc1f9057208aa419c5a50b42331233dc6010456106c18682048c0301fc03d82b904562eec20d45fd86a2011c67c84af095a069427a847d9f363f1403241f3840a01fc03d847c806f00dc07681cd03e608a223ec47d002603b2244c0b9069e168c7bd811889030c640f18b7d18c101165418ab1145e0c6c0ce80c9141a27244bf87c7163219ec1638a9b18462154675885710ba216405385fd0c02234440f880b193221cc07e855f243e3e3c20480d3168a29341bf814f0fe60d341f1804505da13a42448481037a1914580467b858e36a22b7c55715ea34fc2e88c9088af1d643cf41ef83de20cc41b87d900da17f422b8558897700a454644478f621ecc0c643178bc617e4546414da06a212c0898317029a2cca18bc5e30b82170c2b98b291c06384c21c8fef013a0eca0a6c14d0ed62be20a6c4bb0226178c465876b029a2c9c1ad8c69203e3114494888b12a105362f185c10ed6053418b901f1c0e3ce463843178e02178c2e084b31c262ca43b5901f1572165c0998a23074e) (q (ReplayFast.packedGroup 6 0x49ca00cc96912123eac2ff87a5125231544b48909243217fc006800b001e00ec01a80190f4a36d4494888b0aba19345ba88f9058a275a011c96912120034005800f108a005c0118d7f0ce600ac7d5870720b900ae006800b001e211400b80231afe14d44b48909007600a44f985f51d96222c4628637131e39ba011c00d0016003c23f896900462e0444a4023801a002c0078845002e225c4b48909004600ac7d5802913e617d410887c311fd00ae011803f001a002c0078845002e225c33e853512d2242401d8035003200ac2ff8ec30a5605bc6cc8431186224ac49688db193209743aa8de70c7a0a846f7416f8bfe19f429a8889111e22345d888c711ea1eb46f3825d1b2e1d543a787f902dd14ae77188890a55008e006800f0016498c48088ad001a003c00589d712d2003c006800b004647124b4d08b001e002c00689691d7523be2fa8c90908b422c005800d001e1dc43e388ee80772d8c01d88450f9a08f25b1c00b001a003c11e8b63115a319c5b18c4b11592d8e005800d001e15cc5b18c728077002c006800f0ae62d8c484803b0af222ca633c34f13ad00ee3a1823d0ae60034007800b0076008c6338787093d319e007800d0016319c47f8eb92099319e63388ad236e0034007800b00763c445c88c738afa2422633c3fb189715cc007800d0016008c7888f0f022d30a642c887308192f5e334908a8b77152c2dd842a965b0d344e743a19ff630a41d087cf0d1e38745968bd70a9d30a681984990f9d2fa622a8f4912252f7e3c6869d0f9d0e8658483030b2a28b45408aaf163e292c0f183a114ce0d6464b924f0f1a216c333869b179a2b0c57f803f1fa90e861818b0915fe0b1c1d04bcf8aa213dc63a43a1949619bc54081e3238644cc2f9885b1f2a2dc41d04b2d860616543c68a2d0b962c7c5578a8117be2fa40248bcf0aa213dc2208c6918ce17cc2948b2d1a352f7e1a680dd17bd2fde2f980e497bf1f345ef4be997ae0d3406e4bdf8f820c0a5ebc2e30f9a0d62181c30315c92dde4378bb10f5240ba2b3c5670312499208ac595069e122405b8b77022a04643e48e6a97ab1dc4579420b90fa059427b8427041601925dfc9f1005228325ddc5ff0bea2a0c0148a7497730fd42c58782975b359c4964b9994f22a0c5c7c70700e12e263838b7d8ce64172242c60909092dde2d1848916723f0c76e84f70be12db643f80290f2d2dae02f85f0966f085c51149cf8f8e273c7fd43d9870a0f62418c68f10612cce58f85f915e527de7a086c0939f0b144e78e1d0b2a1f1c3e087cd1666408c7c485ff15622a0c51782c713ed2cce1628e1d0b2a273c2b987c70f82075c3e68b3306062cdc8154303860628b259bc7cd03ae1f0470e8573139e16541628b33166e24a45aac88b16a31dc42ae8a23019229da59bc2c71a1d2cce5738aa114e61854596cbfb119d0c0e5578303150127ee45e8ab115062c7c5738a2f1b962a6a4c9cb310a36370a4becdcd151d232e6958b1e854b2b942e88ad883af0b1434782a5176e1f1c0eb85951ff520c66c884731195075e15287c70d1e2edc0eb85a31ff5075e3e381d71f59175e3b88a8083af0b1c0eb4303963e408c4be41d78d1e1f3415287c10f8e2edc2b981d710620c0c89b85d7145a2abc8118cea83af1a3c5db8573069a1f1c3e087cd2562012c0eb8993163e2b9c51789f7a55a2a6a4c9d2611326272e54589b9a34624c24c9cf8d130b24c462c8c2283af28645588aa1150a17fc06489391252216444582ff1a62076422481d70cc525f68d188ce854b1f0415249538ba207ca4a8ce470fad13d65168a4b155e2a045798ac315ca067410b803f019238ca152c5cb24020a9470e82e30a9d1186844907700ea42dc84742a58f9a48043e385730b4616542cf89510b3e168c2b9853f054a2ac45418a4d176a28bc56284f5136e067401f80fd102e2d5c61182c715350a962ca85a3054a28645368a3715420c7c06485ff058e343c542892910b2355a152c5950b4626dc1528a73146628542ff9069058e29aa152c5db0bba167c2ca85a30ae614fc16c82a51f11107e01f819d1036216444680fd116212446cc84610182107c6a342a5879224c42ff8929125a24bc40d8859111632643f680011a9639dc5088989143622c4152844d0ff6204c3ee80ab019e36dc04c4951945a292c5578a81163e408c5728ac31ebe067418d803f01922f5c66949258eee2ba2491cca50119232e3478d9105920b2c01d48bd9b523ab488248819a5a2a0243fcd17163d1e5e5748af30daa2bb237ac9a315b118a657487771591188e53a83c91545185650f8c631541140e75682f6893b0e1c3cb44998d3a2eda23ccb1f0fd21e92187c87f1102200c02b850f04b9039646783c9250224a206fc5f914e9037681980818b2a1eec040878d1a662edc1a080dd01be0c3c2f585e30b2a11e493f8627031215b4239844101c911e62ca8f95170e11cc05184411f790c5e4378bb110e621646878d83222d0c3e0408d330f7616543c6834101ba037c5db8eb718ea0b5c212844100c23c2a16bc56d0ad20624311424f891a3d8206ec59501022edc69980dd01cb154404f8fbc81bb02046998595176e1e341a080dd0f761f243e3843901ca2e445c384490be60ecc80390b3125224bc62a87ed05823ab437a824f14ba248c53142c1952a) (ReplayFast.packedGroup 6 0x27a44d2875d173a1cc451d82ab1596420c16382c5151223a46878a71124e24ac497831918b6218c46d87ed03be37946068ba90eaa1d5c38686dd07c62d12398c6971a65130e3e3803d15662b443dd8ad700de2b3456487070ce633dc3d2892b11b61d3c365908319ca462a161c03d15662b444ad89e9134a10fc31e8d730ba60b0a065d0830e622acc7fd84c300de2b2456684db12b627a44d282c70f922a2454f82c514e22f2c3dd8ad70bf2343c4948927125624bc62a886311b637943e38ad1007a19cc3838cb30eaa09740cf81e9089e2fcc3eb81971d5e032c3ea4d079cc632d2398d083058a3fec84187c9153e0b1c54484c300de2b245668a710e6229c454f8ca914760d3466591e724151cc642c8929011a1eec56b44c39ff61bac0309083058e1f245448a9f1a0e13c426384c309921e7c56487bb06fe33dc56b8df30786249c4168363045e3d943988e010045341e37582c700c621961648f4c901f0d942dc880f10c90cfe16a807481b30cfc06c4d05802a3552681c7c7206d1c863c6869b0f9d15be2be856e8e3f1c7c390802299f319a438491910e9d30e65b98c6093471cbc681455f8ab2157c2fa89a282cb02d40b2854e92f311d493f8f9487673a6c55842a99ac63b2a10dc6a112f22b5c2cf878d187229a44bc8ad71f262a0c2cf87c915620c4c3e38b1901022b9c1ab8a2f0192086c1548b2908720eca154c19d15ce03242be8313139225fc57a8d3f042e3244457888b0ba6217c3f688c51c7e070c154916092f314fc4bc8c3998724ac456b4ceda22a2c0457d8d651571339603785cb134a27a44ad8ac915a22acc5658acd19da0b1c3e487bb19ee2a2401e8a9f15ae1c1c0cf90e112563e7c46d81970336339267bc7bb0bf22b5a678d189158533966cb921a99b7202c7524cd78e6a2422669c8f70c6d32d629a803a88f311e45844c9796162ac45418a4d19522a6a64acaa715623f345544c739f4e01ec917417b82f6059a5bdc467095310e425449718ada159c2b4457f8afe2b8c5158581158125a65178701144d074e13981d2922349fc93246f98e5a25a46de465780fe1cbc77e451b91ee1d4a260cb010bf22ba2010c02112cd10fe01e8636857f1cbc3988022857b197410a8664857319748de8298844b2c74571800d15e1087e32f92670e79062e0c589108343001c83c40bd85920b2c85840798e022c5203bc76b15d101d603a807680b31dc45a88a7723f62a3a003c34505920b2c02c92730342001c03c84f90df211f405b82e7043d01e6003805903420b2c1649273068a1bcc15f807909e613ec0bc8553016e0b9c91a4079800e01640d086f30df20b2c1649273068a11f403280b7057a012c23387590cb9001e02c81a105960b2493983450f961f2403c8be7000e1bdc23e8273016e02f2003c4f309f605e400340bd8dee0aec1168225009607e423381790cba146c39e802909ad01e61a284f917ce1bdc23e8273016e087a02cc2c5058e0d1416c86cb0cce1a4c34c869700f213e471880bd00b22f9c23e8fef016e10fc2a387bf05ae25c41fc876b205e49ec55c8afb14ee3b045474059893e016205ec69909f2110434986f31c8a262c02c8657016e012c0e340798d2e1a6416582c9017a018c27984fb0aa602dc173804b000e0ae42158e0100ef01e403b802285731a4c37983450cb2195411182b91cad001e16582c9000e10ac7da82b0817b1a5c34c869305960b1416382c9068a3e6c5bd86f317ce1bdc3c7800708fa0aec05b804b038e196421587bf18e6135c08980bd056213042e14c7380fa1c740d3841a96f71a5c02c80b90ce240d21fccb1d14562bc453f8a9715c6182466d8c3e8343016417382c9017219c405b80b1068a49cc10f81a100ca0aec116804b08ce05e435d865c843f13e421c806500962dea0d0ce7500c613cc72b842b02f2196c025822880b3087c73a80591eea0d147b486fb0e36395a02cc21f068a3da4338805916a60bb48d982c70596001c0d985530872109495186610e5e084c74081a102ce060c20d421f868a3da46398c95192e1efc338805916a60b141768167058e087c20d818307f131ce34983451ed21cc40fc8c731ed21bac5a986651c62154a64ac693192a008c3978c9700b246cc16382cb000e13346914c978d260d147b48c73861231cc37d4c95868a3da40d0867108fa0c24639c4f90aa51c9e39387250045319e5488aa714f2308c5124c4b944619fc5084bd795fe19fc5254b819c2617046ee81871d4613e48dc4b639d6e31d470989f3a1f63f842e349d79d4e2e6c754498f956200a455149699b561b22484c61f0c3a008a480cf7f23490a1e3d282870f5115ee2bd863891ff2a0c2f78a7291f329f453b866914f10fb61f6802291671de457448ada2fe2b4244bcadb154a3d1c54748959e862c62422cadf011e28f2400cf8f14451d9627c854a8a5719c405c854e893f02e433842a1944a2c1461e8aba847b152c2a784f91cb1064e2ca846d0d2a31a40b7cd37093d00ee0ce858d0c7d00d655c86cd157900ae6728aca8047002c11e40198ce21e7a00bc1e317d5003e09181930782182c06387651001003675486091abd002e007800d0016005c7ee8e6e802f008c459800d0016003c42280171f5600ac6bf8707001600340078845004622cc0158d7f002e2f5c00c402b8d2a))) (q (ReplayFast.packedGroup 6 0xa416990b708c217cc21c89ef084a0b3436589110cce1e1c34b804d022e02fc6958a310e8a2972695ce9901ca28ca694c2c70052401a68bcb0d16262b7c5818abd1ad20a342ff86731a2338ac8eb40ed99be496407642b980ea00a474182b9085227ca684c63d191a3122683c70724d533e63238a53146229a46d98cf78792005a679ccf314323de45094cf399e60cac1938a3699e7294c1978a3099db2c5c5578a2d196a2b0a672c7330e6a008a671caef0bf2129a666c2c505963ed47ae4965896e2592662cae1143e084451e447788ee10a400a8d22984f163450b4bcb8ef2284a5d6c4551cb630125a5c53f04610b5e2b4856d05ae06247b0855095a728e451e8c0514852b364598a5a8bfb2a6c51785fd156123de1e78b6890532a8c1e18a8c904f29ec554808d15d91fae518877914811f862cc869508da2d2c29289708ec30f645a247458ef2294404783c9059a293a395c3cd24190f0652286d514810efe1df83c107061caa31ac3c3186e18666ad8e168bb31fac65a45d5833a0c6c68344d5993232d2125c2c90495130e1a5908c895f39c447b884e88070ef442d885911b621cc6158c0d0da218621f0c63907c218da118ccc509861ddc81d8aa504622ae48418ffb058e2a3c2018af700de2ba425787bb1602130461b8929125a21644458c9909aa288c2d28e9d21be1a846c08047242215d46798ce31e4d13563bb858909a9100e26187771ff6100c261877704622ae4841928720762a943b08743058a288c34a8a771d7e2b6c2cc846d17ba01240b745779a92225a118c4c31ff61ddc11884038f762c02118cffb09861ddc5669083058e40ec86e8aa50ec21d14908857702e62a3c4fa89b112ce407c29a8c01173a24a4493892b125a24bc2ea85d9111620b446d8c990fda113431e819717e604a41c18403241a1c3c31a412986ca0d8c6db8129104e20a43ee82310fc12b36261877721060b1c81d90dd0ec21d1490885a91d4e24b464c84af1ce11d167fd87c90ec2130c3bb920516022a948418ffb058e437423f8a8f0e8614d42c28acd15a62ba45e585cb0baa17645d68df3125624b449788db19321fb431e819d14461dec16287310cce29dc52083a918560c643a2884e975b3fec3b084c30eee2a9484182c721ba2a3c4fa89b112ce1d0c2f986030c0a2eb42e18bf30f4e046c493892b105a236c1b28c410ea52f2e261877721063fec1638a8f240a2c0455287610a6a16145698ae90e8611fc56690dd173a17cc5d687a7125624b446d8c99109e32d4520873114452eb637e8da305920b2c6fc84d100e92e765d68df295a730dc2fc85cd17592b3603784c1095e33b250eca591a8a17fc0148a6892b7032418f8c4918a6355a456c0b31b8d05be0b78568887f1a2c21f45bd8b7a2a723b0c4c30eee1d8457d476d95563bac6f9476189861ddc3b6920115f9135655290dd2235130e590802a85871b4c11986b6807b1a345dc402b9ff62b4c01587c715a100ae0158ad7240a2b4a015c761125e1fb449588db1252216426a8ad3007a2b3c38087a105862b2c841802b058e130c5598d6b114319f43a7484f8d163a6a3b0c4d5153e2b4c01e8acf0e0214149128a888a7330ec6438c2689ab40ec56942c395a63fec3e382c2895732d40ce85ab0c790b0e5668acb15a219a401e802b115a3fec84182c7151201bc5648acf12b627a44d287bb0f9233dc56b8a9f21c2213c67083c3179624a449382a31866218c4718b8309aa2fb201ec03d1ff5092e16382cb1e9a109c03a40cb8bea33aa01ec7bb0f8e1f2456b8ad1153e00f406586fd0e0e2b3434a8dfb0cba11248418ac70bfe0b1c9438a891fe622846f940cb807a1f2454f87c715a21eec56b895b13d2269406586cb0ce205045659083058e2a242828929125624bc42c8c5511b61fb42618cc100de2b3451d8ac9180e19a467c834d19ee07643a88d9719960a7c5f98ac71d16065c75780c71439032e3e48a9f0f762b5c065922515121414841892f0fda24a442c803d0f8e2b443e487bb058e130c66640cb807a1f2454f87c715a21eec56b80cb12b627a44d2824b0a5a14cc84182c723162a242e585051252249c495892f10b2315443188db0fda2b2c261806f159a12ac5648cf71bca16cc1618125024610845f98e1503cd130e56b8a9f15120f0c9438a1d1f1e28ec1a682c51996482a161ccf70b61092e01e87c9153e1f1c56887bb15ae032c84182c723162a242e58505125624b446d8c990eaa0aac51d834d19962b1c5ad857317b900f63e48a9f0f8e2b443dd8ad701962acc01e84c31596420c33e82c715120b0c564824b23161d8429c875d173a1bf4398843f1475092e1618ac90f762b5c3e48a9f0196130c84182c715121f1c5688ab3159619f401e86cb0f322f2c37e824b147631ac4788bb11be617cc644ceff11d30b24474424b8dda0b1c34b8e750592197412586c9059610a475e4bcb991214123b0c2c715121f2454f87c715a21eec56b918b0b9614e437e8505087e24b451d8c990d2e00ec5ad8bb7143a167456345398ec214e46cf88e9859601d221fce9b190e1412161c0cb11d233dc3e3803d15661f2454f8ad10f762b5c56590830cfa0b1c0028a891be624ac49688db193210fc2e5879f0d9630ac3a7870d058523a667b80cb09861f1c01e87c9153e2b443dd8ad712b6) (q (ReplayFast.packedGroup 6 0x35e62f985ff1af22a2a6d4c6051ded367e33f82ab181a39ec3418803012631aa6c8c1891f5136062ca81869aff14d458b41e7a2da079a602c5791e090c5e177831689eb26dc27a4b7d96fa2c7a406d1fd1019228e2ab8c048aeb15d44514d098afa3422617c5ff185d303e3398c0e8adf26e42b7450385de140a30dc67f0c3533863968ce0807b081c01e4d7d8b161f7a42ac57d10a9080e3348202827b1cb436040b19f760b4203ac0b100e903860708074815f02bc03a4137826e01d204fc09f00e9027604e80748027004c09e413b802604ea09fc013027d03a600980e88023004409d480d9486289455d8b05101a2a9a4c0c32f130135be5148a191422356450b43a5868a0e926b5caf30bea2b926b3cd6715e911e659984789acf2bbc5758ab70e0e3ba26b2c5f50a6a39c431e85d11aa9358e5778af515d62adc5c48ad8890b2c5c58f8b0915e62b0c5168ae50b0212126afc7a521c242ba693c8a11451317e50d8d2718bd2e9e51f8ba715d51cf639e8a4e9a7334e42b44d55955e06745164d53985a311c54e40a3814603a26a3cd7d155d351655b8a1b14de2a7469bc5d111df15f44774c05a42e43242ae8c050192286a69ac9b710b2222c8888c0518cd1f4e3e98a9e936f26dc50c8a37063e29b2699ca7315ca2b745458a3d1c962a82648cab514362a746488a6e9a5b182453983c91541157e445855e9a572c145488aeb148628945538d29855618d2693c5f91441347658f8a9915022b94525895b1459345e874928e85a30b4416780748caf133c32b4ba59cea2e92613cc27150d2df63838ae516fa2b0a097c12f00e90cfe169833e974b008c3978ba4999b155c2fa8ccd2035338649d86f89143228411845e5816a17942a74ccd80522bba450d1630b4602dc2a888a1199a337c05b834f0b463b745db84f719c20bb43ce8ea099c30744110848900c9337e02681151d1d333657d82c523bd2fde709898b02da1b02450c8a117771f2475041cf839e01ba450d0291556228458b8bbb15c23604523904314c61dec16387bb058a2c6453e831917ee17cc2fc80eb15dd31fe49387a897ef2c645828a7d21ca419c62c8b6697772c5c5a7d1630aae2aac1638a950f762c6480d8df3125221644508b05058a479c8e548a1a08622841184b49875e26ea450ca63250e2284230804d23892cc62d180a50bc6380c05a80189143228421bc695086d22862ce91631daa013408a8230912b48944bc906b08e625c23c5c5cb1b751d162ce8b3f0de70b4437943a5874a106a379c2cf1f69171604082128a7b02dc4b045218b3e1c821fec59522620af404d42cba10a1dc441042bd8b2a126202cc0bb014a00a482f80590cce1a847509033206e0a346788c2d11e22ec471485f3058e03aa02cc0a5169e029481982c900520294118821301762edc9588b39058a012c3798eb303a23dfc02c91510aa621ec03a8065098a495c68e853d1fbe45642e24059805240542b98f8d1c26170416385f300b20ff2109c595017b1e341a987ce817708c405280290d2e1184290859f00961d14596834d1e5a1bcc3e78837017a08b416581d11efe00a403a80bb0426154c21285c10f160af2109cf7f0172151c0328b490a7a495a05ec029057610547bf821f04260bb405e80bb13e51f86682810085ab1a5c1a082d48e8b0294819473d94a60f245344625977629ca290c0a51daa40ca230c5a306ae3a3221bc7e117fd0bae34b834119960b3c02582d59c7a2f6c1358026817700a426280ba85730b2466642718ad63984088426f956229346a98ac483532a4c54a8a85146a2a1c3808e91190e213a08bc3411d190296052823081db01845f3918a817702ec598843681af11cc32e40bb8a3e1cf48e7807b252102962f180d7014a3a0c87d81a90f3e13cc59485a30f8e03b46eb8117017503b63e380a51652167c2d1804b01ae1e142f181a90f3e3a0c87d84f30dee09cc3c4826f045a2ea436584b30ae63adc07687c90052454416482c5057222f444a905b2096345a0d4c0a51652168c06b8e830f921f1c17285e321f6375c05d8cad022f38ec8d4410382c209c417583b0814b035c7f78e030b3e178c7e887c71c26377405285c081db035c3e485e30f8e00a45558aa9156236840768fef1c0631d42cf8aa1153a30ec29a892b11b62a9436688a081db035c3e487c700522ac46d08aa91556178c75b8e83154243ec61d84b3124e238c76b8aa481af1f2406b82c70071035e163916f0f8e035c163916281af0b1c2f187c701ae168c0768e8305aa02ee05d8d27213903b606b859f0f0a168c2ca85731a52178c3e482c70f8e00a47e881351c2617042f98625030e1e2c290865d22ee24b464c904905421de492a40d79a52178c3e482c706be1f1c014854b1c063f440988137026a375c0d4811701da035c16681030102337c70985c10be645dc4948c550ef240b2081c7792455035e014835f058e34a42f1854b1fa204dc09a8e031bae1f2409881a9022e03b43e381050206035c10382ab0ef22bdc915867518fe1e3480f80250d96338206bce03058e178c2a58fd11bae040c08280bf00520d7c6948137026a1f2409881a9022e03b416687c71dbe020490480d714662fdc81c40ed8f8e29743a28a31010203b482441178bc6152c7e88131026a1f240d48e03058e375c09b8d2906be) (ReplayFast.packedGroup 6 0x252454389cf152a371c54d8a6b063e1a2c29a80910c8e253c4cc8a85117a26e47c7805d061f107c43942f3865e313a16dc2c900e906a60d48a950f8e2a6404881d725290b062d189da83532d2c54485cb01220b6c54d82f30352176c2e78a99151a02941e386ed058229ac1678fbf0cae3bfc26891651bba3602160c2db15360bcc0d485cf151a2d2c54485db15320f1c3cd8b31142e1f2454287430b960b044dc8a3515160c3c5b143c785b62a6c17981a90bb62a6426d85cb23164572160ca9b01221a5c23085c505810bce2e581410bba174c54c8a8d014a19c47f688e922b90b6e0148a8d0ba21eec54c42a78d1631aa0d4c1a9150a0a9c3e48a98854f06a45428b4b1512172c2e88a8d05b60a9c2d1854f1ba2152a16dc78f16962a24048915f12910a9e50b8b4b1512174454683c7146a1d0c2e58091129e27744cc8a872526309c01f843514d60c7c1538a8b0b1e11dc16d8a930dfa0bcc2a980a721f63a2426884cf03b20f42179c0910ba22a343c787430b962e02153c31f007e14d42e58c751d6e029c2168d991112224c4478bb1102203d446380ff01f618b41ea87a50f521c341798e1b054e083a21aca8716962a242e88a8d0b9610d463a8dd11d6d10d62e88a8d0b962a2c23b8a9305a20b3c77f84d11a4a10d223bc6cf0a7110d66ee8186878f06a454287a10e862d2c544809106a61a5c23085c512921f240258a990ba22a341e382c503f61f821e3c0910d2e0d4c4a48461009620dc3e48a990f421d0c2e28a8b184e29ac2c79295000e0b6c37e8701152633fc23b865c85b717fc0418c3083531e843a18b4b151202441fd81a9150e1a543e782db142e0c3c51a8f930b8a272c535430f942e1d0c04882070092064c54589b914d602444a4833922b90b6e0488b4b1512252418883fb0f4211849438343146a294453588bd05560b6c187852d0e1a302c49588db0eaa19fc547430f81222d2c5448461146a0aac3c7894f13ba2664187840d080e18b41c487f9168a077c62d430f90e621bc42c8bb117b202340ef85de85b70fec0488c0d10e6216488b81c3017e2e3454541a987f62d2c544809108fe14d402e81a905b61184026830f078e33dc2bc8db515161d1408a8a6b248e0c5a1e3c94f13ba26646478a8e861f11fc3a1809116962a2416d8461252606a429a8a3518d61b2c155805d07f61e842e5894f13ba266446687ed0f9e2a3c647879f079a065c1bf840a85b706a45a58a8900ba14d423f83fb0f421d0c0488a170096309c0ce82db0d2e171454585ff137218f453588c106822ec49018c3b06f22a4a16dc53508fe1d0c4a789dd133228d4949925b18d600fc38782db119a224c67b8491191e0c3c21a42db865e00fc155819d102203d43f680ff1e0624d445482db0f2a0e420d4cb4b1512017429a847f0e86172c048894f13ba266447a88f111f623f44468bb119321fb46da8cf717e606a450b819d0c7a17cc2fc85ff151a2a2c2ca8eb71bd63e542168ed508924a4c24541a988fe2d2c544809108c2168c02681a9068635e431e8a8f031e31f487a41a981222d2c5448461146a168c1fd87a10b9629ac45e8cdf0632023452881a9080e2a341e3837f0bca006454c4db588fe0fec3d08b4b1512024461386330af211845458a35009a1d1408a82ab14d622f4923840c80bb01745478a350e1a180c23f80910cfa496c10888f1142e2ec47a78a6b0e8a2a2c2bc8ee280bb180c29a847f0f421d0c048869708c2171450b8c2715160674771805c99ef18148fc4c8f8cfa14d45f9921b0eae1c3c40180929523038433d48bb8e0e33da28bc5d1076112b66468eca876317d46478eca81232a3c6dd809084db12b454741bb86822f7a048ca8f095a2a6c5488a8f152a45343838a9903762a3404882c521e902468a487c9150a2a44535809104da0204160c9cb142d06ee8a68a990f922a6c548914d153206ec2fc85a9152a1c1c54786692292253c4ee8999150a22ec49489271256315443188db0582365c2248517076228d404891d105563fc45cb86df0d9a1d54545852d0c6248642d885b3097a226402b811f01e1145e54d8573229a2a6454a8707142e309c2be8a8b01023e545c880910092038c3138517132e0b420ddd14d15321f2454d85f915222a5438387a51252315442c914d153245245478a851b96285c6da8081151606ec73b8f9314d5372e5478a951522453454c8a9b0bf21c1c3d2892918aa24ac46d892d1932372c2e98a85058211243348d97111645244a789dd13320ec451a809123a20aac7f881dd172e1b7c3aa8a8b1bfe1fec75292192425372e5428a9115361c1c3348d97129e27744cc86390c6e06740cd81970a5a285c5f983b10ea228d436f8ff11bfd35862d1878c895b1f1c91c43b195222a6c1368a8d0f8e22ec4948c55152a1c1c54782c1180e11240ec83b1010235821d8c357152206ec02385a50d4212b4729807f1f4d09b60378dc31b8e4a5c081c5a30bca0d5c0528b310bc62ca470191650ce2040c1d8802504da08b40238e129b8f1f248ea4dc3967201ba67bc32519ed22ee2fc8d5e8bbf200c45d85de897712ec54d4dbb8f7648e25eec59917ba012434a846d02dd36d654a8707146a19fc15583fb129e26643d28929125624b44978c5511b632643f68ff123a21d540cc8f8f0dbe497265cc3cd1971)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163e0ba80290b1d05d6315817513961f0c87b4a8d8b1a17d46f38df0939705d43e1877124f5163e2c7927a82eb05d4315c9cb162105d6750903315262a3434b86670e0a05d4153ca4b038b1dc45204175a0be0134567897b14122bcc57f8ac3155e1ddc29a82a715aa23d447d88fd066a20ec4468c990fda4a245168f0319da3e3c31581c50ba6173c0ba8c1a959f254c88182ab159e48cc2ec9188959f01341188335869e0cd254ccf9916152a4e7508a891526454c5444a938dfe272a546cea10d2a2a244e5869515121bfc8a94a8996122c5c37f8b108fd31fa45844a858a6a322a306c7011dad16de4b285b70b62049c3068d42931f17d42ff898e94a30b1453649d3858e01724d7c43911d1258622a85811a6125165198a6f109e29b239ec1d90a0511de7c3830f86b2293c51884770e7a0c3c534473d9426294c39e8a550f82298c155868b0f82298c0148a5b14ba1eec53386db0ba21762440c5351a111cf634a89490f1a295c2b9859914b226e450e8a6924421eec5334477846228c45278a5f06b2294c23b859f14ba1e3434d8a6322ce29a43dd8f3488ef293c5188a53248e0d6452f81e31426295494d8a590b2a026c33d878d017e1a9c3af87c1004a29a439e8a5b233e0232187c30f0fc217ba187c23106b2284c5278a53248e1e8439e8a31128e2644323894914aa26e42c68a5908ee165470e8ba914c61c347c78535061d11de50987a10e7a294c518888108ee298c80b87a69103293c52992470f421cf4518888114bd22a65b98b669103005c52745ef8f4217ba23bc35908ee387243fcf6116b211042a8479782c20df22f7ca5314be293c9238cf889372b7c24d8cae8bbf2abc5408b09149630e4654458f8ee22c422a0ca41154a0ea460f88c90ea1139634b8c0285fb321c2f7413b8f1e1da4293813b135e1e3c3b4852714a21e3c2ef8f2b05fa22047b8831b033a1e4c2724539817e2e82272c5df1e5622a48d089ca85fb163c27289af0f1e1da4293869b0a7215cc17e45398b1e13944d7878f0ed2149c34d87730a72167c17e878f0ed2149c4d7858f09ca1dcc29c87c110fe03bc2ef8f2b033a15044a285f90f2e17cc2cf89d2928b163c272878f0ed2149c2cf89af0f8221fc4a287910c7125162ef858f09ca26bc3c787690a4e1a6c39188c1176241d442089448a831e3c3b48527135e163c27287730a721f042ef8f2b10fe15044dc88810d36167c17e460b8c16031c2ae472992123ce439480228a7b0d2c29e46d5879a33d2254c4650951163e3c790351db2163c2a08477135e12644e5872308fe09143c78f210bbe26bc36a904f14a111de2ca823083033c840c043fd859a01721e0c5950f1a21041a1809a83031c8c037858f0a82060423f89af07fa09142ef878f005221fc3b8904e8303163c2a087230f1e00a443f85df03020f047b882cb0f4d0f06391806f0b2a1b2c01282fd8f1e22fa0c0c92908ee1c8c037858f0a8226bc4b085df0f1e00a443f8f711102315442c88a90b1e1504391806f0b2a0f040c081e31e8a31dc17e4961857a03722c7c5df1e561e3c23b888112c21e5c014887f137204ee2c7813a92c31e3c23b8881115211542ef8f2b135e15e44b08eb1111624a44678a518f8221fa23bc775058a11da4e5c77115f125862ff85f516d9177e3c787690bbe149a4a7c4490ad122a645487238f1e1da429387230bbe3caa391ced912c21bf43c789af0e4621fc3b48527129e22041e487a7125e1fb44e78311069e1e4c6e4813a92c31e3c3b48527129e22044d7896110fe1f347958f71139604ec0ce831b14a21e5c046892f0fda1e4c2044a51935e1e3c3b485270d1e08c43e68f2b12c221fc4a78881139604ec4dc85410b2a1e3406b80bb146b23a41ac49cb8f1e1da42938231135e1a3c6b0834f128925864d7878f0ed21f04293430d861a19924a7c78f135e1da42938795128b1dd423b46138c2e184c01148a995ee1b5458147e18f8e40ca3cac339139d195e62c89388c5b1bf400645df8f9a26ba2c7c77f0f1e149c2c7834f1db1163e3c78527046226bc3c78d611fee1f3434e804d066a40ca2a0cadf0daa2b6a29ccacf0daa2b2a272cabd0daa2ae225dccdf0461060682f9097030112261ed83dd004506060c0831120be122457f8a4b155e0cc4192852714ce3fdc02683351eb112260c0831120be0f043b88aa506620c9429384771fee01347fa8335816e168c2448960830306041e0813b065e3cac0c0813b07820cd429387cd20bd11de88c8a5c8303417c5258a2d065e0cd455787cd0a4d04ee51386d51445004609d8181002104ee89d8181027510d631b863909ca304a20fc4f708810f4638b8baa878f0d0c4a242eb8d2a32020b7c2c505d502462cc846d02de01241a98e8c80bb08c48ae8091058a0174136c46103534a1c66f405d80ba0d24542834d1d9e0c441628a6b035209b454a41a9942e067451a81a901221d0c15583c71516064c5439293184e00fc65a88c5119a206c41d87ed01fa150462743c7937223bc25d405d8122252454389cf152a14d46138a17058a29ac0d4805d146a1a5c76a859515160f1c54d8b5b0bfe2314460888b176234c4618844918290f1e0d480290f862a344778a8480bb02444a48c27150e273c54a8a1703521a2c02e87bb0f862a6454282ab1e36176202ec2c50122) (ReplayFast.packedGroup 6 0x293410d8081158a2b9c69f85898ce63d8a258cb0b162605d458c87c915622c04366877923ba29a41628a8288d30cd480341f995ae1f240fc43b3818e030c5a341f9963207e434a8ac50a6a2c0434b804d149a199c0528af5141a25fc4e48b1302ea0ecc3bc88f311f629a44718c99058e0cd45c18ed700ba28bc1198235096e11a45468ae683f302940ba87c915622c640fc821b0b8a1184562804b15ce34fc5178535033a34245418341088713945ed828f240507e658c8a4d03f20d0c5178443158a167c42090068887110c558446995622c640c98ac508871a2c1d9862b11f507e65268ab1163207e45e39007058e1dec76788bd145e064c7c78ac50c5621da0fccae71a7e401c16381a908d105d60fc826f02ea2b9c22187bb15c9110e0fc81751f11097e958823082eb097c0ba826f20560bd63e1910282eb05d412f82f50f164a1c76c417582ea110c014825f12a61dc45748a2311de29da221c25f07f61e3c3e741758f160bd40ba86fd0cba119c168425f85ea1e2c13784b104be110c3dd823112920ce4813444384de12c412f84430f160bd44a48339182912c601480a5163d097e12f87bb05ea07e43c5826f1a7e49ec3bc8a690f924a1c1638469945e15f42fe425f88d22c4438181f91ad62bcc1378b1f02ea1e2c17a905f0b121f0c57f8a810ef22abc4a483110b3e2bfc50489c512f6299c94392b11d9e28b46aa8a4b17ae085c4778d090556229c45785d30b9e14a4468885f0fda2544258840f04be44d22c4caf3150211ac8408a67250e1f0c51688ef155d0bd60fc85890f763e340ba85890f760bd44b98827204d25ce17a878b12e6272c118877508c2337c52a49cb8dfa11a43c58589005225cc0ba82f51512272c1184a898af217d42e88e71118a222c53dc5590892197217ac46905ea1624014897303f21eec53d888195862a046b58a2d1aaa220253dc589005207cc23482f50b1225cc3dd80291a8a15e42fa8a3516aa23124a8c0c90636254251ac5791ac9272e2308cdf0eea296a4e1c57318de288461e8aa292e7162416291468c570cbc01f868b033a163429a881f1122326407f8d99196a029c60e458985ea07e41378175158a2b9c2c4862b12e60d0c51787cf014a2bd44e58b0086870d0c6b0497384de2b143158a4d009a162417a8ab1150625cc5178335138525ce18c84690d160aac0fc826f15ce15e429a819d007e03242c780fd014a207458f88db214a30aa315c58904de2b140fc84690a6a0bd4558878b0dfa1184517819d09ca2a0c02c858f95ce34fc684458984de110a1aac3551ac10bd613782f488071f0c58043058f9240ca0fcc26f03f20bd63e181ff8f9240da0fcc1750b1208c40ba8a7b12e61e2c37e80d70cba197c17a8b870c3e24240ff81f914690bd62ca8a7b0f1605d437e80d720d6017432f81d91bf6163c014897308d218ac3818705062202fc1828a89221a07d41ac840305ea2abc54e8a370d9e1a2c56742f585ea292c51f8a3914660e1c2e883bd0ba90bd615582f5150229d48238a6f0ba21a2c2ec42f5877a3cec17a4403939a286449f89891436285450891ef05561a2c20182f4951316543c581750dfa035c6fd8c75083f107c2a84a7b8f9e163e315878b08d209bc0ba86fd17fe29ec19c834d0f762b145e4927b0b1e110a53dc7bb04de270e53d8a6892e709bc1a789c30f76401a315c62b04de1eec589478b88d209bc54c878b0f762a22413c34f1ac208c23c5c77115251d861a68589978e08c2234c46904df09bc693878b162e2eac53e858915c226e460945898f4209bc3c58b17014a2e843b0926d0b9a17e42c48973152a0b1c41349739a4e1f243b6476184de1e2c58b80a517421e840ba828d0bf216245d58a7d161a1c4c38a8d27114228044b989bd178e17143e4831100920d646d090b503260b1c494892d125e49f402e885919321fb46b9896d07ae1d822c4c26f1a4e228414687a102ea16242c6857d24da2afc57085c50092064a4b4d1a7186d209e8218db08f1709bc814461199722e6c308426f8e0209bc58887711b4509be380828d0f4205d437e80a50f923684118826f12d21e2c27281750e0202943e48da104621e8413789690f162e842fc88270b3e210460acdb114f71de493d48278e02368485c8da28f171e844138a7b22ea24bc4dc87ed15be3e3c2e28a4484df1e840ba82311ac20d3c6d887791b4505d613781750f16304e3e48da0981716044ad478b84de0a3434b8c0b0e02291c693832f0d2a49f401f87a111420fec1188175014a2e8493d85f90b1a067460990b514fa24a449689b91036326466280ff0f1618e2609c26f17571e8493d82c51755302e137828d0d2e0fec1188175014a1a543d0927b009a2e0419a8bab8ef236c25d0caef0e022bb25c0caed0bf24a2a5b9cd2715de2b845318a7d19fa085a5b6ca5b1426293c10b8c5316d109be13787bb02e92d8e0638eae95ab3ec443b4a9395ee2be437f8afa94171de48ec426f96262c6454c927b0d9a1a545628697149a01340ba80a515ea199c29a877715ae2a4c517858d13962b9c3e48ab104de0aac2ec88f50b96282a4e5c5f513952a4e3e483352009272e58c8a4d04221f24558458f8d9a40142ca8ac50a6a29340268115145e0b5c01f858d0892124444688f50f9209ba0bac175005249ec2c7877121ed)) (q (ReplayFast.packedGroup 6 0x1f044b749738782281409b89d1069a16124b7ca01177e28342e8896f046225cc4f083c1140a2efc09b89d10d2e11845e389cd13da23bc27289d892df0f04502813713a20224035806900ce014c027808b00a21bf4396896f0d9e1d4c47d8c991de215cc7464973941a0f043e18a0492a317d42ff8bbe8c87236c4478e250dfa04dc4e8808501161c1c4fc81fb0cca300c224869909222792196ca0705a104de4fa832d026d17a602687c906690cb62f48a09065a1eec506432d93ea019c034805100d6013c029832d12d617a450487c714021c1c33a8e2511ea315463089d9058a190a385c70705f907560da81d4865b1c2c10382c5065a0f04502928709750cb619682c713ba27342f48a0912a2022405287c90f7627c44f08635141925461e08a0490eb10e42a5463b8ee627a2196c32d091d17a6035806900ce014c02780510ee248322d2c325081d16163ba89d489631dd4504432d93ea0cb4103876b140a1f244f084b106220c94197878d13aa27342d2804d12e512c63b58a050f9227842588a010cfe02240438643058e277431d840d0bd20f0c1bf8585177d18ee1968089010a21cc43a883b11b6083c5de8e248b0b0b1c4ee8089010e022c2c286cb0eae23f43f6840d077a25422c2c2c713ba021c045879f0b961eec02185f9078618ec704919289631f1c09b432d865a1614502432d89620c8419689d9058a27522c2c48f09620144029806700d201ac027920d040e1a54026858513aa25ce3e489e1065e273419a858e8b0b123c25883250f922782247c05100a6019c034806b009e123c90644b180a2014c033806900d6013c90682070782281434a89e5009a12c43858585091d254616289d88b0b1f242c2858d13d20cd44e6470b80a2014c033806900d6013c321920c89630144029806700d201ac027920d0962190e3bc89d489630f04502868f14020144029806700d201ac027920d0cce0224042808b09620764107883f179a20ec64c887511ea190c50486db0ead190e04480870f9227843dd840d1c4a352c3d1804289630f04502869513ca1a3c5008667010a022c258883f1076224447a84910892199437e8e2489630f04502805100a6019c034806b009e48343338da7058a276434a868f1402199c47484b1111e231c3b88a090f761e146a5804303fe25ca2c7c77713d112c616389dd13ca021404582550922190c22486651b7a010c37e8cb6891f1dc450443c180a2014c033806900d6013c3b5920c843710e42a841ff88e619942b48d910ad904de3b58a04822f388c1564045a05e010e02180451a062c64118813708c21a5c08b8e8d1daa28bc2e28a8306a62ac43e7819d04362b1429a858f03f32ca47098832826f2c040ff8b0b0462340c0fc8b19008a010c1038669206e086c3e48ac5078225445948e130b82171c8b28bb302622e14247813687832b9c22a8b190a6a15e455889c9141a2bd469f83c11d960cdc0cb819d11561c2c3848dce83ff08c42588042808b07fc0229006826717cc849813287832bd469f8ecb191a0f02022c231206e168c29f8bb50ae601124fbd2010f9d27be268833e939710b42aa497f938225dc5a34315862a328a4b9c5ff13d9254601489510461254e21c89db0aa1254658085e320c9236685b8d950b8d14b629685f70c6d23460cc80c303cd05363c783a7058a00640a648cb9bba061c2e0420b8a9e15441058440914f02bc2a844d3802a134a443c5e30f3d143e3d2850f0f4d21fe7f88719079623623fac4c10ee22cca3efc5f915dd1c865148aab14fa308c570450f9a5a188a00bca3714da2a9c6d2801681f7291c5148a7d12b62b82021cb01200a010c07d869508d30b1493788e880872c0407d8a4d141a25fc4e48b0b0cde07fc55882c5058e2a0c64b88bd03c60c6442d885911b62f345b888730412193c630850f00862b9c3908a2f08d227ea390c3190b4a0d3c3908ff7169e080c6cf404388920b14541831911d2107423f85570b321edc2b6845d0312221c5bf87f501de0d3c0218ff7189e2c62234c7c71f1e2c6207dc1ff206e393c5348469158a03ec5738579008b0b1402245fd8a9e152c05a848f8ce227ba1b9c5a30bc617945988b290ce20dcc213833e88d308c40ff804d08d103ee02680fb16962b5c08a900681f708c45268ac5145e00fc2c6859501f615b47ca80bf0be607fc558819d104e206c4628d0307831f7c58c40fb81f629345628a2f007e163422483c1085a17f4585867b0cf202fc24788931022209c558833d0f9a1a9c5e34827833a0cbc07e45fd8de603ea1e0c0fb0de603ec1e08d030d4d03ee2ca85fd01f63e542b681891ec22f3a07dc5fd149a2f145178a83063e2b1401f882701f63adc2f5903681f711242ca8ac5145e163421684f7091e31d4449888f014e204446380fb01fe02fc0ce856b156217cc3e68d851631209e2248595158a28bc2c685cb1d6e31d42168e13084a029c2478893102203fc0ce8ab120d643ec3e488ca8bfb1e2c2fe85cb1c5e3ada3c5c5951f2a15b40c4887e8bfb29345e28a2f15060c7c2ca8ac5007e16342248d03163214d424888891126223c5c58811118e302423984410aa2029c07d80bf0ad617cc6c244d38d861b1c28f84d284df1bf413789f70cb90bf617e87548963020481b41f9969640dc56b8b1902ea02940fc8b0b0962) (q (ReplayFast.packedGroup 6 0x8561fb8d7b1481032e69380cb15c1073e47482c50cca035c60b8219042a0bb20d1cbb116ae343c64b416fa0fe2c9c09b878312062ec4895902e826f2c9c58a8b0714922c7453f870703c60f3c7a940fd8d322e92008c0110ad903d61d38f67003102a6018823080a70d8c1b481471b8900c647485a1006100ce4748031816e086a017c687185900b6054802d103204dc4d4802f006600c44e48029135a17d42b14031805a206409b8249135100b6016899d0f8600b44ce80f5136a05bc4d0803113220d244a48053134900c6016899d006208c2029c02d133a1f243b989c4806304dc4d489c90bfe03d44da816f13421a5401880330f9a167c1aa87c905d626240298994805b205c0b789a1026e26a407a89b5006200bc0d18995005a2624943899106260bec42c892901fa24c44e440fd8f760952016c02d005e067418d857d01f9068e0d182c51321068e0d189a5102e05bc4d080f5136a00bc65883c71311068e40b80f5136a05bc4d08695026e26a4016802f1f260d0c4c689890afa209a0b7c137135215e40d189c9026e26a42ff8033026e26a401785611156223c20a847f02dd068e20a847f026e26a40178033005226b42fa85790ab622ac447816f9a9a19f44d84137936203d44da8031005a00bc1c687c70f9226f44ce8437134219f409b87450e6226544c68319189e2fc417d4137871a1f1c4de89b101ea26d421b89a10cfa1f244ce802d005e26242c6819d1a9a224c408882701fa263418d816f1329024634a9279012103d60548137135200c401680331362068c4e481cf06f226f43b88669180e271446e88df0f92224407a885f133a3f5460c898d132a02041a089a51996201c4d04379839e1f1c12ac7751389073e4d88991039e068c4e489b100621dc43838c07138a2dc43e482c7125626742828998834726c43dd81a2826f0f9409b89c906f21f0412a89bc86f30de41f2413787ca04dc1bcc3c1138104de0198137135a00bc304856311562dc41bc8415937a1f1c1c643e5826e26b4018802f006617d472d8562826f04dc054c0a913810f0633589b0871b27143b889b084ab19a44d841378c8e01bc01489c9026e17fc12a88ab115e222c5b8885f12520de44de838d131215f41e089950f9a26746f983fc878300a44e48031005e00cc67482ff13a626421c6c343132a1f34498899c86f300c401987070ca5095601489c9049317fc01780330ac504de05489c1136204dc0e7c9bd0f8e068e3b889c4826f00cc01886670c9e23744058891026e264405489c10c8e00bc0d18e5d0ac615f42fa8989135a0d3c0e741a3934215e46a641378ef226c2054c76b1361022e56d8a23182229da044caef0f8e2bc2043c1a31e620f92042cb4d0c4a1e92035c8990979019e20a822b045a07d47bb405180a2118411840518d2e1cb43dd83790f86139432f81f500a2076432e8449005201ac0428ae515e62abc6b58a810afa019c67589d314cd021603586970e5a1f0c272865d0892197c0ec837903ea0144014808515462b6437a8a75255a017404382c714b5021e0ce8053015217cc1dd8fcc810b01ac34b872d0f86139432e84490cbe0de40fa8051005202143128a6d14e617440ce857d0c72157c46240858f86440c03586970e5a197c1bc81f500a21eec2e888ef1f1901ae3dd926080d31dd450940678bea014e2be8ce880a31cb432e890917a23f341f982308037013c00d802d1009013e24780850782281409b89d1046202244f887c9014a178c02789cd1b862cc42d181031dea1e6c70185fd049202ba027c08713da0f045028089046225443e489e1177e1f1c500806700d20144035804f00a602144b5813713a215f44dc8d4b13b2231c3218f930ce62792044c3c1140a1f1c500806700d20144035804f00a602144b5808b141a022433489f481170f043dd8a048113021c4f6806700d20144035804f00a602144b5808901161c2a043c48f026e27441e08a0500d601a40338053009e0144040858f241902164b7813713a20f045028697010e27b404289d5176e15cc4fc82c513b20f3c16389dc81530c4c1c64085810a12c2043c085141204dc4e883c1140a1a5c04389e106a62f1c31d4087810a282409b89d10782281434b8087176e1612043c3fb12de1e841e08a050b2a27da042c96f026e27441e08a05011201ac034806700a6021c02780510f8e28044b987c91d1a27842b980a913d202144ea82c713ba0f0c4fc89ed19960b14398920d13ca27644e684330cfa0c6c12a895d081927e6043808b12a233ec6004085878228143e38973026e27443e480a913d23a342b989e1140225bc043808b010a0c9c18989cd13b2479c2ce89e513da254431e88c70c8619f44fa40a993c225bc3d0813713a20f04502869708c217144a489cd13da012c4dc844313b1021609b89d1078228144b98e8d0ae61a5c3e489e112de021c045808513da254431e88c5119a222c3f68559232611241e48b3d13b1021609b89d10782281474685730f8e2804042806b00d2019c0298087009e01446658731241a27944e684330cfa02a412a8d8901fd25ce4b7813713a20f045028089010a021c188834d06ae0d4c1a089d5139a27844ec83c9081a21cc40d88591cee0be44f680bf01022e344f4875d21e525be1e08a05141a25bc3dd8a0892df28341e08a0512e6) (ReplayFast.packedGroup 6 0x31ea26ac76b15f63e141188fc914460ccc3bf8ab908a22d0c26a890c813305342d4876b1a923e141638098881f1e0c055c1a10a9902663b5877f013240bc3df84fd0d961ef459180ab0ed62a947c2823117c60f4c24382c5112d0f4e3bf84510f060c7412b40ab8ed62b6c57d80ab154a2a3c7c2814d0efe08c443988b5118a23d46f2850b07a61dac29a8ab9154a259c7c287490af6288c199819d081a0efc207457b890e08c2285cafb12ce18dc31e85cf031e06740cb8a230fae1d5c22889eb0a990f4e3b588f515f63e14118802f15720b14018889683cb065c3eb40ab8ed62a947c282310a16142428085591156222c46d88c5005e1d4c31e8ab90752063c0ce89eb144502663b58a8f15b613f436589671f0a1a3404c8af90dca19c43cd8afb076624a4495888b11b602ac1e981e50a16142428085590f021d3a1e9c76b15b61084591855881571dac7c284fd151e1a3404c8af9076624b464c892710c61e6c3388adb029a137c6f1811b01550ece5478c3f04af0b1453b41e58282053425e889910ce015c1e98ea7124e24b44168c9903ca0da412b836483cb046c2d780ab82ce063c2bd40998f421dac5478adb09fa259c7c2814d097212dc25a809910da1f2c0a08aa521ba14cc5918c370706275c4948927091e216441682c50ca629dc0918731063a140c0f2855e8133053425a84b709721ab43d0876b151e2b6c27e86cb12ce1dbc118853f15f649ec6228929124e20b443188e305861adc1fb8235046e16bc1d980ef0ba6123c25886530b0a204c055809887672b6c4b38a23049a0ecc006468d8f421dac56d86cb12ce3e140a68231016e02e4511824d0ce221b457c8afb24f612e425b8c45001a249c47186b7046a08dc1d94653891e194c1b48235046e157c066858482971dac580814d15f212d425b896715f649ec6228535124e24ac496882d11c6236c64c82c3005e2d6c6be86b10b5e052a299c76b151e2a946f9892710c620b486e8967029a14cc1b185af07ed16460a684b5096e1dac5478967154a4374199819d186e24a4493892d125e2f8c4168c990fda1e0c31c863d081210342d7838307b21d341b48849113e08d4157868d0a6d13f67c2814d0b521dac3bf82310f3e462c1d38aa509fa16ac6a48fc90de2288c55c8591066613043de8afb08a22fd465a44fd8ed63e143cf83a710d213f43f185be8aab16842aa47e3858a3e12378c43d1c0d13f63b58f850f3e0e9c552837f23163e14259823109fa1ace21d88e88b0706741998e93168513f67c2876b0462152c2a984fd0ae602dc2948a23033a0ccc56a8408829b1dac25982311fb2053403b80290bc6221c2e085c706fe17cc08d8f85160221a41d38533951e2a9486e83651b1a37ca1c9c3c31b2505367ec876b15d208c425985e30b8e046c2e085f31bba00a43b58f8512ce2c043cd814d0de21f2c43686e508ae1d8c11e8aa502622be42b98a8f21ba37cc494892710b2222c4168369045e1acc11a8237058a29dc1f8831d17b23dbc0ec829d0c26008c56d926909fe1004067842111a105361188f850966178c2e087690efe053437582c5022505363b58afb04623e143cd80291602259c25985e30b8e046c2e085f30ede1da43bf87d107f605341398065047a05040988573058a2a3c53b83cf187e249c496882d19320da41b28257072621ac2ad853309be18da0a6c5f30bc600a43bf82c5029a044c05c887b02620e34176857311d20c441a2816f084a10e43558fd2898b0b1c16290e287731bf4361807982ea01e21cac07f067612243f1424d9446160c56d4135858e0e5419f8015026a40cc3c785e3014a37742e188d9098a0b34089824d1dea1bc43cf4395867e483c2688ddd1efe090c86582751935042608481050aa101e603c8b0e849b005403d8f7f049a37742a98c9b098a3bd40b0839507710d9e571912f0bea00a4578414b86ce0da40a5865292c3066c0cb91ff091d25764dc8aa48adf15bc55149518e0e2ff46c2491f88421424035c05700d523462c780d29177319c56e4893996a287a10dc21b156922463bc8af684cf0e2c48f425984b2099a403cafb0f8e2bfa402c55f091d200e57b8aa5148222ec52e47ff95762b745758a2501921604006404f809e25fa2dbc04f11a100b6027802d0b6d0ece016804f076510d6016804f08691fee027802d12c91fe6016804f191d1f76027802d1b3d0f6602783d8877f00b41df4093809e024a1f0c02d07c104a6016804f025106fe027802d037d07be016804f03dd072602781c887c700b41f14683805a1a0a07bc04f005a03da3edc04f21d5079e02781e68fb3013c3ed47d7805a013c5f94267805a099a0b8c04f02e11f56016804f22d51cc6016804f1a9d1c2e016804f1d090e460278390838300b402781c08cd7013c0168e4687a700b402783d28ca7013c0168d508c8700b46ff4003805a000a31dc02d0fb1163e01687dc8b0b00b43ea4561805a013c5a240d3805a013c069455f809e00b440140f1805a013c078406d805a013c036455b809e1ffa02bc04f00ad12c602787fa893f013c3fc448f809e1f5a20ac04f1ae90fde016804f17d90f960278b748783013c5b7438d8bc6462c24f8e0286f326e450942fb863e0712175c98f1541095662b90ee84930864494421b953a26e450d421998aa222c4b090ef1445)))) (q (q (ReplayFast.packedGroup 6 0xc8c431892d125e07ac2d98c990fda0e440a38408880708c41f6c9af0aa10fae11883d598d211b41ea435b84620b0c333874317a60d6c5938c6907ab2e8c0c4891085871e3c33382310f8e0b1c3e4805d058602042ca8bc70ef61eec5d4827b10820c440218bdd078623e418b83d3100e200452043d387a619fc4ac43d3948e19bc58242c38cce1f2411887c705860f4c2cf85a31e262ea4025834d0f76010c1ea83eb0cfa2aac5708b051372110c53e43eb953a2ad455d89b9088629ba1eaca1b0cfa349a1e9c2c3058e017433387c90f8e1eec3c68bb71082010c1a7827b07aa0f4c6258d2687ab28f433f8ae087a70f4c666857d01f50f4e33f89b914650b0e33387c90f1e201c56d82c30f761e345db884116020d3c62583b392ba29da161c7c9154a08c43c78807058e01742b9859f0b462ae45118535033a1eec58085ff19f637ca0cac66704620b0c3b890352066427c53b81d7069a4ac45db8bc71ac22ae42b98f8d144605cc3e687c112ba2c020b9c771206a2bec29a83d3080617fc0b98c491a12222c0ca88c5125235c46458c3b07aa12fc433856083af1dc484f8a77206a40cc52083b306920d3c51181d715f62ea433a8af717ba0f867c683d38f9e00a44d383be83af1dc4819903507660d3c5118349154a0c44520909f14ee199c0c08af703c61f045808bd910b221cc163897c83031dc41a78a2306922a945208a770462075c1df8adb0f822c040c08c690be641a44e941818ee208c41a4834f1446075c55283bf15b61f0458083110b2a0f245e08917033a2ae42c6818115d21304491418183ae2a944188181112a127454743bf954a2574477804300522ba21d9c66704621e342cf8245139e2ea2027c2f705f2076c0ef80cf01a2013a1c8c19d1a3618e426e85010b1a127c3ea435f94522b845778d3714f90ca654e868b15550c8e0468c5917b10b0e01e8b1b05862c24118903315fe19a4336866f1d422b0c525859f09310b0e01e8b1b046240cc57f82c30b3e2b0c342867d14962cb475042c3a066199c76a88410f1a2f5c1a783491d420a6e3e083a0850f155c44041f583ea341201ec7690ed600f457f414f87d60fb20a6c5350d0e24ac49688db19321d3c12e8c791ae61b842e9805711d9052e25a82c307ee16bc32940c597c229a204cc0b502cd00f60a685a90ed608c47c280990b9600f456d8d49029e031457d814b118a31741af414b8ed600f41188b2317c603147c2814f02962a9401883d2818b3e14118876b0132052c552803d164605342d48d4915b62d4c12885cb12ce1d0c3de8b01018a0ca454783b3173a24a449384dd0a02222c43185591bca1084035414f8ed602640a58aa5007a053456d8f850b96288c4778256829708c404c876b007a2c8c0a685a91a922b6c5a982511f0a172c4b387cb15f6052c51187bf16020a1c12b80c9042e0c8c006888b0f061d1c4628b5a82971f2c11880990ed600f4591814d0b52352456d8f850bd600145a984b3058e02dc1a38a8f00623da41768ab923ee1efc0a5403d8ed608c404c8b5304a2172c7c2814d0b521dfc01e8afb029e0c1c3df8b010722166c7e382c5157211445208a7706420a6a1c8c76b15f6259c7c28231144626ac14382c514461dfc53b83230f061144593833398d22e8c198c18916fd0a1e481890d17623264143819907c10c1e3df84c0829f1dac01e8afb046202645a982511f0a172c0a685a90efe2a9414285f309821354199814f016e3a5c2cb8569084a23a20a7c76b154a29041988afb075208c43bf84d512ce1dbc3b48a231356067418387830776242c486890f0f72236c40f8c990c561fb437e87510c7e2ae40aa84e10b260efc1c8814f230e15aa199c76b04623e147e38a2313560ccc3c1890d193232d455c85930f6d0a163b58aa515f61dfc1188285205e103c5118ca109ab16442a6440f84623e143b5877f1f8e29042a6833105360d7e0188ab8853731e42c58bf4850b1dfc3d087d0807b1dac11880991f0a172c0a685a90f7a2c0426087cb154a0ca45478df3125224b45f18c99050a165c7e382c50066290401e8ab8818b09447c282c701890a1651189ab18c503160a684b50ed62a944b38769151e14cc6f98385124e123c02b886311c623b42d983f70dc6048c38586b6813305342d484fd013203143e5876b1f0a1efc1188fc9098226ac3b58f8504ae1dac7c287bf16022bec1188fc914461dfc19182850f5224644948af717c6103a142c76b1f0a1efc58083cf058e2a3a062c76b1f0a08c404c8fc9144613f4365814d154a13543f18a7706be15ec4d580c5058e0a6a062c19d0ed62bec19989670efe08c41838a410b2232843c185d31216240c486890f11b62d5c64c87ed05f20a1431e8409081a031412d86428b23199c2288b271f8211b439c8e7c8af71dac552835f15f61f8c53b84d51f0a08c404c8fc916020f244678929125a24bc5f18c990fda288c19989ab033a31b43c1435f8ed61f8c53b84d51f0a08c404c8fc914462a9419984fd12ce05343b787690efe21b437287bd02822be44d58b01096a06742c883c906be2ddc204840d0a17096c1c844d58ed62a940a685a90ed613543de84c089ab1dac0a685ab0be63e1411880991f92288c19984fd15f613542c98c690a9e2bdc59280b90ce22be428589ab0f05142e4858b71129e) (q (ReplayFast.packedGroup 6 0x462c17686cb1e4515ee2f188ca8a9b010c2b9805d1a7e343c494892d10b2222c64c872114f6146e50f8aa1187a2ad216ec2c5009e0b3c3e4823106861f1c3c784b30a66012416e81930b2a1eec419804307fa1de44038aa5144629041d4851a87fb29745318a53142628c452a8a5b0bf2084216ec231009e0d0c16785330f921f1c25982dd14ba298c5298a1d142628c410882ab14aa167c3dd883300860ff452d453385aa3e4c02542dd84621e3c3bc88070f922a941a18a230f8e2904299859f157218ac41f88771e060b740aa45338f921e3c40383a9148208c41a18a23154a12cc3dd88330086146e57483fd8c6a0ff2065c08901962aaa285ca7714da29f450a8a330c4a0844537450191ee0bdc49f8a19144228440ec81df129a0aac32f83830dfa1a0c17e438995d22cdc53b427b84f6294a10fc1390e7a087a139c359178d013e01e804f218108b646d88aa809f40d401e84b304620b1c474845f045a0b84173804f15c60ae40e88b5323160684280404fa06a117c11682c9009e09cc8c581a103a509ce81a8231009e1f2c162845f0aae08b417382e111d200f425985ed16a611f4132827308d23f4c36387bf0892109458e80790711013e2ab803d206a0b1422f8367045a0b9c1708a7f11d210741638a97096608c455683bd0a02178c5a98af104ca09cc0e886c7149211a47e98b0f06322cac22484b70ab2314c0274501800a08c42a9918b084a3da432e806508ae03b437c87d088bf23a425982310bd610ec2a9854b085605e405b84730b4d08b64749035045a197c33086fd089210942338473071300f45718ac1058a29fc118836705622cac2ac85cb111623141c48aad0f96317458a43898ab2222c462921d18ba2c743de8b14845b40d4002803d058a29fc1638a9711d212cc016823103b208b4176831107122b8c06b847305721bf42158345069610e45568ac105ae329c2a1885b2316115c46d86cb185a2c521c4d035007a076422f8aad068e0d141c4445f8aae0d9c18882c514fe0b1c54b88e90462329c42e8859101624a472f8b1d00522bc410b8a2b00620d2c59589071fa508b601e82c514fe0b1c54b88e9096640d411880a7016e28ac22f8ae3045a2154556445f846211cc21584390a8e0b5a116c2310172019417180b711d240d401e84b30712068415d918b045a15240bc804a871328ac1628a7f058e2a5c5248469057215fc57183670f7e256c58e4329863200f45608ae306ce3ccc498850112522164445832886f329fc58e879f10d20e9c6878aad208224a418c88591116183c194c44d009d09ee527837914b1076e28d863c832b01741e18de91add054e1948a368157087c6858b86805b06543c78667007a12cc11880ab21821f1c0a9880714ba08945d48a411792167c33a87bb0f1a2bdc02187c9062209ec1d4850b01de2554016843715b500b61e4878f100e259c25982310bfe24c40728c5b1252249c49780cf01a2076c0ef888b10c61fb422f8df504ce1034203855900ba063c1bf83890c662cc4574802d0b662be408d914f16a6026400c450b8f8e089433382311752167c3e4827b0f76010c0a9878d14ba288c419835915d213f64b483fc844b08c433381530f1e201c0408f8b044a2ae4339853515ee11840fa8a2300960b5453b87c905872a944ae819d008634240148d48844b08c42cf925923ce1eec53b8a230f922574021415384621f1c3bc8a630cfa19fc52a8a310b3e49648f380810f763d2c5278a131f16010c4dc8a528157065401e823105862bf40a98ae301562c7401487bd15e22c5422889bf0cfa1efc11282c514fe121c26ac03d15c628ac0648aad06360d9c4c3819d042e342445785011022217c3358688844b2ab42e582c5015229fc4778a2a81570654161803d15fa199c0558a490cde1a145838469158104a62f586ef087a4632055c03d032a0b0c0558153044a0dfc1ce8005152e136c26a803d14562ab41e18ae312ee0d9c4c3819d180218444948927125a222c4168c990ab20d9431c84210b5e052409444d5846202dc221c5eb0d66154a112c03d032a0b0c0558aad02a62b8c57e86670462089422180b7069602a41768ac111d207443368b53160e0ac422b84bf884a1972221c03d15c6110c515446d807a110e4dc83d5858a29fa112c2c3155a11441628a7f015226e451540ab832a0b0c01e815315c612cc1ad80ab15e208943e58b15164e15341628037034229fc51589870d82032431640ab874e0b0c11888870f962c540558b26844b0b0c2d482250a9a1f2c58a422585860d6c3d08ae3006e28ac3e58079130e0b1411280c914fd0d6e3e5845082a700f40ca82c315fa0d6c58a87bd205e0f54560868502a62922207c31b0786067461b8929125e21643f6840d0812339c1f5c3d90ac1054e0ca82311f8e00f45158ac10f7a25dc16c878f09661f2c1c889c7155a06741628a7f20820c6c4678929125a24bc42c8c990fda0f5c17b863900e6138c206840904fa054c2b083d90a150f560ca82c3046200f41ad8b150f7a40bc57e866707d6292433783d5160d0fae0ca803d0cce0fac583803d046212cc0a383918be617e46218af0828f00f458a82310b26100c05c886d028e1bc48c54147807a08c47e38a2b162a1f2c556819d0f7a25dc2e585e316a62bc412882c514fe410418d8bc1119e) (ReplayFast.packedGroup 6 0x1aac3de87cb163a2ab41ea83c9065100ce027803d046202ac07d82c3016e380c57882c514fe3b742a885eb16a6001471880330666292435587bd0f961d6c58e8aad0cca0c640ec832286670d2c7e242c3858a02ac01e82c315c608c47e580fb05ae08c4055803d05860ccc57142c38156155c4c382c70aae00f40558a2b096603ec54b8173058a0b0c53f43a3807a29fc54b855714560b0e1b38ceb155a1efc1fc429580ea153a0b9c2310bc6459207dd0350157013c25982310d2a1a5c34780ab01f60b1466f40fb846203ec16288e908e610ac21d878a81f70b1475080fb03660b1c8f58aae81f70b143e182c700863e3402e80fb0ee228b456190230b02347207dca23148229dc55c901f181502ae02786950d2e013411881db0f920cd414a82c5096615fc16387bb117a1a3c28589b7008634fc687892910b20be437a803d107a017428181d90e4224b464c892710c602ac27086cb0f1e0b6429f88e901f61954215843b000a462c2e58b530a9216cc12882ed024212c48fb877d0d9a471a07dc6cb04621994360842501f600d42a585cb1ce102ae0218d3f009a08c43e48335058e017425989b702e6343c494892b10b2236c39080ab0dfa24ec3608b530a5502ae285802d01561d3c29a8a1a852b08c4162822d9f960b5a0edc787009d05ce2858175005a02ac511893f143247bc6938a211422286c50f8a270af214d461685f5095e0aac25a84b70c3623f40ed85d30fda065c1f18560815702ac570861115562afc2bc8cea815702ac55a8ab7157228e454e8217045a3302055c02d015605cc56c8aa1147a08442d5862c82e716040648173154630b41168ea482e7308c713885a815729dc042cadb0a6a0b0a027c02d009e02ac14a80850f1a210476a8349069e05cc16e8a2d08d2292c5578aff1d422b0c1188d7f0c5623ec41f8c6b0c823c0a16ecea104621dc45118a41154a06cc5ee8ab90c5614d447d887718d61e4c0aa41b38ee229dc1f08a2282e70d3c1a48ed51082060414d4085809e02ac14a82dd139e08c42cf85a30b2a3e342b984b3010a150c0d982c502e60e8c465927f0b810e8e02183a31f1905ce3b88ab9144605cc53b43a3945a2a0457980c9098a275a0d9c2dd139e06cc75042dd8462168c2ca859f0ae60d2419c834d05ba0604181802909e90b7619c83491d42032c01487ce810b013c14a80ab139e3a8404281b380521f0c16280cb846216547c685a30b3e0a1c3b889a714460efc53b4085852a0b1c02782310b2a12cc14a80850b3e168c02589cf01561f3c41b8007036634fc1628f8d0ae6010c474842b0892156444589291a2a2d8406541b3939e08c402c887b0d8e0b1c87c81b31b36327a042c0ab052a013c4e78ea1046216547c685a30b3e15cc01e84b3058a164416382c900ba3d7422482dd00861f3c2b1890111960e8c2a282ed1ed2280c1dc80851252222c04585590ee2408a2b1cf8d1a7e156468e888b0ee2269c4628c5d15710b7611885951f1a168c2cf857300521f0c14387710aed0a56055903281971e9402140ab809e08c416e80cb01560a522a6ca630ef2201a287cacd02720e2410b8bca853308c414ac1b905173e2c09c87bb0f92010c13d877903ab257451141b981022f1c084c7c906b102ae118804f01961f1c25985a306aa35843dd81d5086e087c05785eb0bc62d4c4bc897108e611044538109037243fc05540af886e08c42d18eb70a9e1e7c082856d08e602bc22082d31959087e21b82310b461e6475b854f02da0414239856c83ab08c402785a308c2032c16e802d0b22075410f82778f3244a4338421f805a013c16e80cb04620d543dd8d6106221f1c0218f8b0bfe11842c884b30af607543568acd0c4222843c7803d0d82447436386fd182e008c6cd850f0cc21e7c4948927125624bc22485cb16a6222c43188db0fda16cc12890cb0ac64aac08d805d117a0fc405f883d09c237940c6855b031e23ac7cf86e10e961de42068a5283ab08c423081d50f76010c7c585ff0f8e0d546b08311114204e40ba8299216a1124494892b125e216444588db0fda15642bc8a0f08ce0cfc02e821f05160a5495586cb23b209bc3bc837f154a2534520426f8f3e09dc5a940cb809e08c4065834f1ac1032e2a68469019503ee56d88451541032e2a682b9009e153447482dd05923d7421282c700ba1f2411887c7005a032c2a980b905ca1e7c00c87bb0d9605d40218cbd0a1616bc10d40cb809e08c406582e30a8a1e32065c2310bd600142e584b3009e15fc2a688e905ba0b247ae8425058e01743e487c7005a00f42a885730f761e243cc80431a7e0bb413780fb112e032c8fb86cd170118b615585d88c23333457040cb80ba1f1c648850b019614d46698c2c8b5f24a4495885911b630b4390459180fe305c933457f858e08c42f180a50b8215ec1648d248a9b013c16387c7096608c404092b103ea15fc2a685e3217601622a6c04f0f8e08c495887c90afe13fc16382dd0f7622f40218bb70ae6020402e802d007a34fc2a68d0f112e1bf43978929124e24b44698859105a218c4718c9911d21c844e187f1083a146c6f286cd1706275c010814a8aff013c3dd804304624ac40258bb70ae60d3404087c9058e0b743e3802d096615ec69f854d1a1e225c63989290cb6234c474842b085a10ec2a38543000a))) (q (ReplayFast.packedGroup 6 0xe2c1e687fa809f00f43e4803d014a34fc02187c702ea00cc01691771252315461a90a30ef2013c25182c700ba025436680f2812b00b469f91771252315461a892b11b6365c49388e310c620b444588d3125a359c89c80210ea230b43a784b9096e379433b86b7091e1f5c1fb8ab5046e16140918631029602543fe404f9a4e2afc2c69010807b00f402790c0818309f43ec404f807a013c5788033160e40d406a80c1162a1ef43e58b1d155a17e408980a9145611b40a38ae2822740d4118803d01822c543e587bd01aa00cc58381131f8e45141629040822700b401e804f15e240d40608b150f7a2c742fc8033160e2b040cf87cb1456271c556819d15e217e44bb82c7058a2a5c6878a7f125224b418d885919320f5c271840e8183035481a803d009e2bc401984b304621d0c08987bf155a076c515819d0182172c5a981d1058a29fc18d88ef15c607a456086a3009632d446288cd10b21fb41638a97077a1cdc65341e98462164c201854911d2119421540c1807a40d408980c10f7e076c02782310f3e462c434837f03d22b0437882c5114907a606090350f3e00f40ed8a2b02261efc556874301aa013c5788033160e00b423f858d0d46012c0a088c5118e315446d81e90c9a24dc0ec829f044e0ba411541e9807a00cc58380c109661bf437f86c1161d076e1189035007a03540278af100662c1c0168fc715c607242438ac11d9622ac44782791011072605b8b530f3a0cca060c113206a1efc365803d01aa2bf481a804f15e200cc583802d04622ab406080b706963f1c7b48ae306ce2d4c2438ac1165614d422a8ecb1156222c60288db118a12442988c2b0fb618f2060c03d155a2bf481a804f15e200cc5838977005a08c4515819d039211fc0ed85cb0bda2d4c3388251058a2c3c53f82c7097212dc25a86ff063623bc54b83bd04b603040f48237232a235a12dc3850242374c20441db807a2ab40e480d5009e2bc411889af03b5030624f84b11106163c22e80c11ed9076e23f82070462381c26a803d07a9072601e8a2b0d961d0c06a8afd206a013c5788033160e00b41188ac10d46012c4e385350282231446388d311b61d3c61586fd0dfe0a7c58786710dda02e459d86cb085a4a8c32282c71b5640220a0c5350955044e3a187d1007a2c7406a8afd206a00cc5838231022602a47e38ac117d22b8a089d035074e00f40198b07163a2bf4383804f15e217e43d2892918aa244c224892b11b600b42598231145605043cf86cb185a044a0a0c03d096608c42e58951022723a45608439085503ee30e8f3881ab0b1401e8a49206a013c5788033160e08c453f81e301aa2d4c0898b150f7a1f2c58e80fb155a26dc1914113846240d406a8b53007a00cc5838a4914fe078c2598113163a1efc55681410dfa1bfc58786c10f3619c407d80b906ba26ea0a0c2ab007a29fc57e8033160e00b4630848118aa190447a925e822700f40198b0703c62bf43838c0716e224ac81a803d096608c41c887a481ab00f453f8a49206a013c5788033160e044c55687cb162a03545b8892b0f7e2e3c58e4113807a00cc583903514fe078c0278af106320c8c58e87bd01aa044c46f40d5807a00cc58381e3005a12cc63080d50dfa24ea089c85f235a0b1c54b40fb805a00f411884871dba2b042b9859715c60d9c5d640ab80c62daa027d035007a43041638231007a430425985e30b8217cc2e3811b00522c7454b804f0f3e0dfc1d38aad072637ca027c2310bc612cc87d8553085a00f486085c1152e2bf43bc85f30b8e046c0148b1d00662c1c4bb802d0d961e6c02786e500322c540a08707058a1e9453f81371252249c49583cf196e081c4698c55105a236c1b284dd0c8a07a43a8825b0391013e118803d21821e6c36585e3096643ec2a985c1152e17cc3c78029163a00cc583802d161e1f9c3888cd903b2249c47186b7045e23a4162843914fe044c1e787cb08ae1d8c8a283f1053a184a019c03d0066430402787850066013c34a8a0f1db21a3c2a686970fd602ac01c82ab206600b4259823103b61eec02180fb05861d147c5853506e62b3417e86fd02ea09dc36043738462178c1669164860b1de4166805d21ba35646ad8c36858740cc118883307fa2b343bc84fd144503ee81987bb00863b642a687eb055601341188139248e03ec161847710661de45668ab914460234315892c858740cc3dd8043079208c4161808d0f4e2b341b9817485870f24494892f10b21fb47b78df7081903ee81987bb00860f24155805d02e62b340468635125224bc42c87ed222e37d420680bf0fca284a055c3050067013c0198785015600cc027802d007a12cc1188a2b01f6164c7e58ac1058e23a41628a97085629fc81a85430a8e10ec002918b071e1b2c58a86ab03422ab43e8831b2216073c7d086fd017e30b491b8c2081f702ac01984b3046203ec2a388e902f2169a07dc2c5015600cc2d3803d15c602ac81a80330ae6013c11884a51d060b1c1d140ab806608c42d19035006608c401e85a30b2e0d9c2d08573009e02ac07d82c306530e9c0d0879e8587013c01e80330ae608c42d185970b420d9c25980ab01f61a4c05b87d1058e23a422f8553084a00148c58ce106661bda07dcac115c6292435587bd0ebe0b141bc40ab846202dc01e85cb0bd62d4c00283331492) (q (ReplayFast.packedGroup 6 0x1dc40ea4057809e000c01e82310b2a40cc24c82a6809f000c01e804f00ae03343b887cd154903363e68aae80af013c0108003007a00cc02b8a2d155e2c2418f81e305de1f0c02187e917d640cc16390e280af013c3b88aa50ee20084001803d00661f0c021829303c640cc51184cb063e2fac1e789d2809f000c01e8033005a013c02b8175012b3a84149905f11aa318202bc04f00420bbc4d98003007a00cc01687c10526078c02182cb18722f62027c04f00420bbc4d98207000600f4019802d09660a4c0f1805710ae216c4168b7118c2193c37e84490d821b9c3e09033058e01741fd82ef0462010c1e488e90d9210ac117843906c61e2c1c38d4680af078c5ec87c10085013e0108003007a00cc2598ea1009e0a4c36382ef1366078c683804300521b2c02b8aff23ba1bf436440578d9640cc3b889a70f8a274a027c0031d420aac819803d040e0bbc0108231045e0b1c027805d04d21bec02b830909f23adc8f5404f800640cc01e83fb040e0bbc0108033005a12cc36082c70dfa01742ef822f07f6081c1778775061e0b1c02e804f0556015e1c389408043000c01e8033002f08c42d19033069e02dc6b080170a9e154427b80571f36008423e4057a06608c405b80170b46153c2a884f7058e0d3c6b08b39015617c47b5802182be20d200bd033069e08c400b8ea10f9a3fdc0268334802f08c4819834f1ac21d0c01886a6800700f43dd803d0f8e005c45080210f9200cc02a803901aa1fac15586ad005a010c04a80f30006259c52e8af709960c943d38929125624bc62a88db0fda19343aa8c4703c209843414003805a08c43bc894714be36cc43f87a7125224ac4978c5511b6192c0ee8d97188e11242848421097a1b7c5cb88991f162874001805701e203340c8811d02ed03ce09c85ef0ef2200a06ac033007a005c02a87c70462168c04091e31f16283c3dd8043012a22dc837889080ab08c42d180310bd2072476e4017807a1f243e3878f006600b400b854d15562c14163805d0f76010c1e1805501e6291c06a885b16e2193c0f182c514f903ce3e3823101024ac4570906f157d015601e82310f1e1f1c00b854d0f76010c0198b0501e61f2455582c700ba0f0c69384490c920154523832f022637cc4948859058a4a32089c5f31f2a406a079c03d04621e3c3e380170a9a1eec02182c700ba00cc58287c9155600b4282892918aa192c02a82c5009d01563e380812562403200bc03d002e01540798095807a1f2401c806b07920b3409c406b80ba43741e1893280ab1f24163805d0f760b147564017807a02543dd8043096600cc3e481130e0e00b43d3892918aa192c224892f0fda24b464c888b10b2005c035805515462a8450c821714a101ae16382310bc605cc2e085730b3e17cc28d82c511450156019803d004202543dd804309661f2408987070f4e24a442c892f0fda00b462a864b0892005c21085091256236c4938863058e01743568d3f024a2884511893f00aa37946cb838300d50496118803d004202543dd8033008612cc3e481130e0e1e9c4948859125e1fb40168c550c96112400b8d3f125a326444582c700ba1ab409292b102960b140a1414b956a051e2c6851a828715f445141258e0e1e9c49787ed1f1e0674016892918aa192c2108509125a326449588db1482250c51f8a3d1b2e01542be8b63070616dc006401784621eec02182c700ba1f243e380810b2a15b416280bf136e005c88b905123c1044e163805d04621f1c553811320ae30dc2ca817315d5044e51287c7125a24bc64c87ed1f1e290c04092b115ba40742be82a0812b00cc04a915680ab00b4494892718aa20b4326864b06c60d942848421050206c409281230ac2219c31d8055097903ce3dd8042812b00f411887bb008602540408f8b051641bc7c98a0e812b00f43dd80430e0e1e9c49787ed1256236c3e4802d0fd64aac0798779012903ce0bf8a52812b138401e80210f921ab43e3802d12ce29745528a23064e1eec02184cb0f4e24a44978c550fda192c1338261123d008601e87bb0041023e4549002809f2c1453e8a471872472a010c03d04620084040804f011e00c42f4408f807a1f1c1188021009e1f241638081014a00cc016808f058a416a047c04302ea023c5b8892b0f4a1e9c2fc8828811f010c695805d046216540ba864b089215a42b685f3017e43844948859058a472445e89b7209e050c04791e0809f00f411880210102010c05287c702ea1e3c019802d0a9a45bc56684b7096a17e48bb89291256315446d804f0f9245bc3f591771256236c2e4892f0fda4aac8ec86cd15ee2a948058a2302aa07847c7838b0e55013e8b7878f0f8e15341188595010205d43e492ab0d9a2bdc827836d0c95008601e8043014a1f1c0ba8033005a08c469f804f0f9245dc49488d310b2315404a82c7256200c4695864b0c9a1424210802101ab0b145bc402180ba010c0108aed1552289c6948a448043017402182c5209e22f44db81430d9a023c01091e122220f945194095807a1f1c0199177125e1fb449588db1252222c3e482310b3e02940ba878f005a15348b78acd1f1602548f187eb255647643668aa5060a413a04ac03d014a2b348b7878f0f8e15340ba8033005a08c42878f930fd64aac2e491d90d9a259c57b8aa52016288c0aa81e11f1e) (ReplayFast.packedGroup 6 0x1f0c55783190d362c5c15586951612078c57f8d5503c20b1c81241e1955e2a0402e8e65077a30a20edc03f104d01463e0805082ff2d6447440518f860144561826b145a16346bf80291aaa05fc13582311aaa2abc0288647162e2b0c57f867d145a16346bf829700b61d3c47d8c99196a18f42e585f301163adc7ca82cf084a2a4202dc59500521b2c82f81db0e661cd40118909005a3e5475b809b00b602ac16482c71e99076e82f86cb0052076c14e81e0852f05d437e802903b602ac1848297053b13c4360429782ea1bf401481e197ee07820bfcd6b02fe2b92028cb17158609ac57f867d145a16346bf802901421f0c5578051162205d482f874f11e623ec4718c9902823b5a028c2970b962c24118826b15fe2c5c01480510e5a4a245fb8eb71ad50a5e5848b1715fe0a5c5888175053a239c0018ed6853b09ac14e429784d628b45618297053b231c3e18cec852f0144525803f162e2bfc33e858d1afe2f344478491089236f40ec87c305e62aba147ca4b14ce4344195820c84d709ac13fc7c3155d09de13b8bf7005a339213bc02903c23adc03184f106121b0488e87331212008c06d8b8684d7005c1fd8ff908c2013419a903284c3224c55a422b8d1e2cb40c0c181139d08760e38adc83ef000c86b41c78bfe17d402180290141060e0c1902100850696661849c830700a405085f51f1105be3b58ab8829b354c6168a38821f2aac18e8a7c81eb1f2c3e487bf04c20e9c163814d0f3219c437586ed01720b140b780f509860d1c7e381a5013223a47ed8553021e109c10e83a50e3a060c2bd813e82df02e4351804b02de154c2208425084e00540e9854f068a169c0e38419045607dc10241c782ce18042868d231fd615c20b7c9c701720bb42a9854f11d20c441a28417084a169c0b3816f0a1a22120a6c261058e0e9c13b87bf0f921f2c35688870f3e09045a9827f04ca08fc1628205050e271c02581c7205e0534895892917c604dc6978782829b09ac0a64287868e0a5a13fc261074e1e7c5a985cb110e1efc3e487cb11d21b0c36386fd0822109c28f802320aa0adc14782e705c2154420d8573031e3b1c2cb8d3f194a1e948174137826e2a5a135c26b0fbd05364e385cb029a2c545608b0714562bc42fc8950829b1e3c3b58afb060e2ba44b38ab9029a334213cc5e3003227bc72a42778f920d6a135c707127909a62378cc684c31f2486140ad816a02b212bc0a7139509062f58b530bc6090426940ad86a202b20f9c047069622b429e41d5845209ac11540a183e60226574877f014202245ea40a195d22f543e480a114ea0b1456640a19546010c4928ac9014228fc17783190792075456682c703520174510907d1f1e0c5c56c41e98daa356c60640a18c520284510824f0d3a2bbc2308aeb06ae07a457481f300862fa43b88ad901022bca0f9cae90f762f520edcbf71d6d02864598a5b058a22cc52d92b101de076c2e581f301422b64045ceb7011631d2050cae91166296c1a681e903e62bac3368a750b1a4ac40ed896304ae2bcc2ed85dd04c21f0c3e08aa315de067405085350db6231447a8e6d185609fc3eb42618aae15bc3e68d6284af1dfc04487bb04ae010a0f9ca751166296c1a68697178e2b640f98af3058e1eec3e4805d00862614551425b859e14ca12bcae917d22adc0f48f9306a629d44dc8aa2849f0d5c6b041db83b62b320f4c77f156e31bc66441e18b2a3adc4cd85f083b724945648ae903b602045ea41db95d2076c3e38bd483b72bbc56c892515924ac455b85790a6a07cc57982c70f761f2402e80431a7e2e7455141d594ea188c5d3419998aa141a0c8c53502ff4a9c7aa417788560cfa03fc07f00f6061a0b9c31f16cd055618f88f718b2363a0a5cde5105606620a1cdaf18d22e8c34887250acd04960908123023b08d411987fa81f3417c7508fad245a1dc42a040d58ee2269c5528ae9033a0ec2065ca6f14362ad49568a9c8183050c45185791435022e127867a810b30fc6c18d5680af337c819404f8fd6283c01c843f0a9900ce62a88db180e09740608936804312b473840038042000c019803da13e2a02019c02100061dc412b90328043000c0109032805b123433d4021807a015c001808b009e00841188ea1054e0d34958802d0ee22a945118ab9010a16545ef80290b1a2ba40a088cd0fda3c544e9402d807a08c4001804f054e4ac41a6808b00062abc0108a2d06362b0c02782a700660a4c02b8ea1007a0bbc01684b3046235542c680d500522bcc065828702821e3457288c51036315407880ab061204742a880a701f202fc2b68b870892242488e8dc0823b13dc718878a81e331d475b80a7230e19ea06ac23117be16545be408b80ae013c1778021000600f4019802d04620fec7508293054e4ac40458a2d158603540218b7d0b2a03c424b86170be625442e58c751d6e3d8433d40f18066015c00187e9007a010c750853515fe0084516897b0526013c0168af30fea11e44a889291256137c2e98c5511b6080c49b825d0fb103563e1803c81170a4c750877114462ae42c680d51f1a11545c4808b0086222c01488c51a92269c6c240d58ee22ae41188a230b2a1f0c02184cb01aa125c2f987a512a224ac3c88e2681ab1dc426089a712a1015e01e87cd0042000c01e805705de3e343e080430606))))) (q (q (q (ReplayFast.packedGroup 6 0x3eb406f87bb1505037e09c8a79032228cc53b910915021f1c53e87a1033e29d45cc892918aa3fc449787ed125a326406f8231034e28544a581c10b962d4c12881a914da07547c78d6d1a360b1c1e686430716293a0e0d10915021f2409c910915021f1c53e87a1033e29d45cc892f0fda24ac46d8a790e0e06445198a770cde069c50a8a6d188e31046b6419fa2122a0453b82310bc602940cf859f165210f41c69244833f442454087c714fa08c409c81a70116076a09cca77193a29dc0f08a6f032228cc0f58a7d0d1606a453681390382069c50a859507e64424315819f04222a0443b923f0be60b5c7c78fcd08e641ac45e41eb835204e40c881a70f8e1a3c5408773045609cc53841e1835204e40c881a70d2a31941ac81e10f8e060454041e1834e06a40c88695027231945ee8358827304e488487bb150107565368a83032228cc0d38a1514d622f480b8cba827344245408a8303aa18940c88a33034e285409c82c70f9229b445e90171a1d076e3a18191034e1f242854109821225220eac19114fa1f1c3478a81030210120e0c1a9038106264f981888383070453e8191146629b415581a7009228548848a811a3229c40ea819312921eec539835915060b1c53588bd0c32397a0eacd1914e2070453e8191146629dc53681a7142a29bc28582110b2a17cc5bf856a83831f1c7d64191832207540ed8a6f038208c20edca7703b618940d38a1514e615f429a910915021f24536819d0c7a23045d887bb1506397c02e82c72489077e2f182790f363fb20edcfad0102494a0eaca7d0f8e2cb420241c1a56204e20c8cfad034e2854929808114e615f431287c714fa29e43e48a6d02720674958819114dd06a63e48fac834f04e411881a70062337a0d3c23114ee168c76e81c90bad067e29a862b11f631aa0c4c4d11dfe154c69284251a2e008a0aec0030b6105460f583c505ed053e297862f07b2102207fc0030d6901b6036884c81e30e2456d40e19da22422066cfa30de615c2063c14f08ea0c342b84091808600cc895408f82ba06b2044caa9155629b4553808f146d0146001860c806702443e74027804e08c2016c70f03be2faa013c027006600b2013c02d035228b401385730b1a03845614027804e2b940288595031101460138ae50b2a014401687cd0376292c55781a9145a2b0c01f80c70be63e545c380bf104e20744478449158602245848aff149619bc2ca81a9145a37842168290818f06a4516802d004e2b942ca87cd155e01440dd8a4b065e35540448b1f019a031c3d440cd925224b440d8c9919ba03c2063c02d0f9a01440f08b1e804f00b4066808916122bfc0d3859f158619b40288b1f0bfe067c2ab900f0352012c0168a2d12f6031c525869d004e076407f402786820b3c0ea8229058a009a07fc08916122bfc0d3859f158619b40288b1f0bfe2eb2063c19d0cda17fc197803f0fde230441c88171112138c0ed80ff184a030c0638151082a070410641a780a22c7c01687cd034e23045d88c0103c30b3486c41a7835228b401687cd155e01440dd8a4b065e02245848aff0cde355458f85ff0aae18e42e581891586403c01f87ef102e222407f82571bc1062601680e18d3622fa044c02d01122a043ca9032811300b417780338f9a00b40d4805105361654181402d80a200b401980890d2e084a044c089006600b40d386f300a206a40168033034e0b1419e8bc70b2a28b40248193158616346bf8b1717ae2bfc2b4856d03120b3c07081e10046189c10085bb03fe4a720f0ca4b007e45c469081d9085a2e7c14741a7806600b40d48595206605fe7e585690ada06240bf403395ca00b40d48a2d0afa00cc525869701120d4c05e804b03ea069c54080c921aa2a0434b8051163e01748718939185e24a422488591dc20bfa0d3c2c505a900f632b8d56806700f45728051040e06a4516857d20460bbc86a8d1c805b01440198a4b005a2bfc58b8b090cd21fa423c892918aa318401e408980a21f3a019ce9f006600b40d48051090a16540dd83a08067081c028802d01122bfc58b8b090cd21fa40d48a2d163e25ec1fd8353017a2b0c6bf87f508f22544494892b0ba6173c01940bd8b3e3322016c051005a33c42cf81a70d4202f20d3d0331496014458f8aff162e2c2433487e9035228b41628a81063e078c63088df10be34047ad402d88fe2c240d4805103c2165413f80250d4e3202012c5950b8a06ec167829715220094016843b1c623c1c4fe81a7072a399a14bc59505230b1404d427f80a211fc58481e10b2a06a4516858d162e14d457f8b1f0116172c2f0878b0892244c46e8c990c6e17cc24b41a98352118400b426b9aee2cfc2f9844923321e920d4d09f14962bfc0288b1f150206a458481e304d61f3458b8c0716e224ac23c8b39204909ae0d4826b00a22c7c8138cdf0d3645a20d4c1a9206509ae57f8d61069e40920f0cb7d162d01463e0805103c209ac118859f052109ae028802915020a84516826b0b32167c13f8ae484d707841358bb7206509ae14b81e10f861e341508b0915fe2c5c5258359058e09aa150c297002d09fe235827e8523210481341b7852206da14bc1e100a2409c11892b108d109fe01480a111de09fa0f0c0510d2a005c0f0426b95022abc18c81e300ba455473241e180a21a84525909f1502) (q (ReplayFast.packedGroup 6 0x2902084c09515b604240058af682130b3406f80090212009c1e487c702ea049c0fb8af8824f0b1c00487c723b21b2c00480a500ee025400582cd01be0f243e39057125e1fb44938863125221641638b730f4234fc3bf92410386057441e85cb0f3e0dfc09341098212002409d4109859a037c1e487a10016002457c882103ed02560058009059a042404a87c70f82009c0218177026a075c82741778f9a025209ac0950f8e03963b88026812b096c1638135126604d400481750212096c04a8027058e029403b800b03ea08c416680df02ee010c2fc8ce30bde4924046925101ca1b3429c81ea82ef02540afc7bb004d04d6004810904b60254013800b059a1eec915409584b600240ba810900160b3406f878f0ee22a9457d8a4115ee19d404a41098462020486a400b8016042436580090276009c3e380a50f3e05d403b85cb0f76010c2fc87a5015f249c431815c8017042411880090276009c77a85eb015e1e140058eb7087641aa005c00b015e1a5400481090276009c33387bb00861f1c0ba80a500ee0b1c3e485f90f4a24ac46d91d90022283c450853525521d52057c009021204ec01386cb04623bd42f582cd01be1eec02187c702ea029403b800b058e1f242fc87a5125e1fb48ec837f015e00444508d6123b60c441e4840707520aac3668a44815f2f1c05781b882130b1c3f090d50f76002486a80a5026a05d4163800b04620b3406f80431a7e1e9449588db02be042434a8355114246ac8ed83c903ee45ba0afcba9141e30b48b14135826a01dc00480a521a904d61639147058e40cc21b878f008600240ba82c700162ea43e485f90f4a07ac2a6412b9542085c50c409d9422085c51e400b858e002a04cc5950452154422084250f15018631b86390a6a16f2005c00b04250046166828a801708c423082cd0d2e0a62004c231067e002c04c837b00c21b1c213801100123752008c00b06f601843638427098e12cc09a82c7023607cc03b801102fa1bf42e585f10f76010c69f85b51d9a1e92030c00b06f60b1c04c8061001219c48194061858e002c03085530a96055c1604061887610e4030867121a901860be86bb0d96002c1bd82c700221bf404c82cd01be017c72a81c10256168c672871f008634fc37d87c90f4a24a4495888b11b60784078821b1e3a2dca005c17d01320cfc163800b0d7a0df413a887d0512018421d87590df501862a9854b02c20b02005c099067e01840af81770aa2154c04e85a3001505de21d825700c9002e2cf8573026a009c0088183059a028c0be86fd0132172c2a185f1098e44740bb852308f61cb4021800b031e32943d241918a9e154421d85f082bf026419f8061058e276c2d1815f206504d609a8b5c82bf17f404ec79d16a6090c1be40698eea009a030c2c700c205840b18ec48017009c0c186fd01be010c310818d00161cbc3d287ff1f1a09246784061813205f419f8061084e1afc004855280c30b1c8a38011059a02640be80610b46028c363813500ee0dbc88e82c701be188404e879f004e010c2d185730dfa3e34034800c813b150c0af8177031a148c005406180be0b1c0c8854e802305f4166824700220cfc2ca899b00c210e421384250f1644742b685690bca34e406d85250c4d004619f82d3048e00440328229013a05f437e843b098e0b1c75b817704d244747a889db16a6112423284730046036c5c385f319ae010c0d387a5226224a41228c550c960a4a04ec09d098e45ea12bc33f084e432a008c0990b2a091c008839f0736084a008c24306fa0cfc8658b5d08520042123c59502fa026435e8f07058e0df40e086710425070602f8009047905f6166817d04860b1c19f81c10b2a091c12b8065133610e4212878b016a0644702425789f61d92123c6c11682131c4cd806483830cfc16382cd2066070414585a30bf908962a5899f09f60a72034c0c900d106465a99032826b091c12181351efe008c1bd8e3a82fb05f4891833e82fb06440be8099058e0cfc36484270a96168c4ed8dd70f2d064604c8009044a1b0c33885f082fb05f40c8822589f613c43624191813205f40048065067e3d94374898b0be2154a04cc377013105f62a785530b3e4a8a04cc191059a096c19f837501320fcc11286c9085213347ca82730c4d02661ba836b04b60b1c0c880770776095c3dd8d3f00861ea4493886302fa02642e587990d8e12cc2d84099859a006404c828a82fb05f45f785a3035509ce1f483e70015096e3e48257858e084a114c595179d08966728e9483230b1c0c882139db2009a06ad2611f1a0a4c06a8cf08403118412d41f5804e1f1c1e9880715ee19d4520414990c617440ae412785b2029403b855711c6218c1fd87c702ea000c3bc916f0d6a352436886b90da616e42d88149091e208c2c48a0f03ea049c2be86331446479c1d485a5148107d633a82250fd5049e19b845b241a08d4140812716be277c6db401f832e0f34204401d803a007c16f41f38a960b042a941eb9256236c0a641e187923cfc7b941df80ba2a5a0edc0431639075624f8ef281271b7436f819b12c2024c1b481b10b0907063cc86c304862d4a071c1fb1346122475a82d101c63ea47d741a984ba0ab20d3c5250822189a050c875052901de050807715e1067e01b85a103e6121a0c8c1df067d04e653b911f01bf) (ReplayFast.packedGroup 6 0x2568c18056811f009c02a80530012017401480770f82023c1a68339012a032c48d8d33030628d42bc8d351189023e3e08053011e03542ca80a281ab00243c686a703a2073417385510a9e384c1848f4c814700a402a80530ae60354013408f804e00a402a8053011e15cc2ca80d4811f1f04014805500a60024078808f01720b1404a88e90146004c0d3898b0449069e2238ce480ab00241a7805504620cd46b085a3016e1eec018804d044203c617683b7041502ce0cd81e480ab002402180530166370c03b85f9058a343c494888b00aa03c20a9c1c91fad03c602180531b8601dc2fc91e7069e009c5ef87730b3a168c83640b3858a0d3c02a87cf1fee12ea029c1530f8e014c07886fd02ea06bc34b81a7069e1d140d98f6500be02cc5a441b3836e3ebc47441a782a6069c02941af8dfa035c47441a580ee17e43ae800900ba1e944968c99034a173462f80610ed906960d28ad081e3014c0a987c701e222840d3c2310b2a1f1c5ee82c9058a026416b847300e903c60788230834b2a7c559843f147504762b483310ad903c602981530f8e02042ca81c317ba03c40d382c505ae196415c40f182a61eec021805301021f1c0e18bdd014a01dc2fc803511e22ec416290b4806b2ea40a680350a6a1d541d486cd2515014e0a9877f00a605da05dc6b7023a1ad2029c2c501e2054c05d8a3d00a6287c0e1823080a72a843e38ae10012017406f8319078600b415581e90f423e3c31a887310e221bc41d8859105a2ec42818d57169a3a4428881d90dfa158432f882510861a540298ab5035e3c0a05dc0bb0461060618d819d243e0fac70640bb82a61eec0218ed50ae61f1c07881c3256206042f98d410176178c644418195422b84004805d0a3623045d88c3f17ca037c37e84e482a703c40138f89058a06040a987ce8157010c00480ab00b9054e0d281530d2e01340c080270ee6002401480770ba206cc19a88a115961b6c3e941b382a61a5c33381810381054e16287610ef606043e7802900ee08c45e381b3034a06040a981c185ba009a0d9c9b70462009c2e880df001201741c3800303663c545088c1f12d906ce004805d10e621c442c88631842360c2d84181804e2cb4347879503010696943869503662f740d28c6483674a1c013877301e22b1c4a481c1067206ca078c231038203c401480090386075c16488e90312178c3e7418989a237740c441d7805202943e740f183820b1406f80770012070c0e3855700ba075c3dd8043117a24e44948927125624b442c888b10c6236c64c872101e2085c6f28a19127e078410d85791ae6183c20087f883c301dc16280df0012017449c89291116085c49787ed10b2070c9588695136e312c28041d7858a070c2ab81b3004d070e162826c838306944e7417d82fa23ca0dcc38702bd069e2ca81ff11d106963e38027067208aa0bec003231d058e040859517bd05266fa8707228504d61088af6824f0aac004805d0efe3e3c49a83c3070e05f2092d157058a1dfc09281db15ee1dc40af412594862a9c06f8319001201748a5803f160a0aac0848df51c2e297c51286a70ef50426004886f062e2ec4037808d00ed00fe11887c705261f84162803e81571dc45528a4114461304834403f8f8200fc06f40578012017406f8d1f1aae3674888403f8f8e0bbc01f8057136d00fe3e3804305de015c3e38009062e0bbc04585cb24c21d0c004805d079e02ac54e8a370b1a19e40f18173007e2fac42d885d0e321c5c5e68c99041a083c6d4825881571f1c01380091e2a017204dc2ef1542287c18d800900ba2a841c381831c1a356c65d401185de004404a87bb1f19025601480090f8616543e080950102042404580ab01320c240b185490be2026c27888648213020413b40118022002402e802900ee04243e08175024e28e455e8957157e020401385d10d9e1f0c54e83bd070e127448e891511ce218468986b7024a0d92093c7c30f761f040148077004e440c01385d1004e05d4004805d20be127409a89210ce61fb409341358012017424e891d1242236c3f68c2d024f3c546934109956a1f0456f8029001201740ba8ae10ce614d43e18aa10f76009c15286cf034900463e18109002217cc0f1820705de002402e81270f763e5401384490f8205d48fe865111be315442f88f52396449465591c8824f081c177800900ba2a840c183bd0632009c3e3849a8213004410382ef0f8602540c1815e812b1f0435387bb178e09dc04c82e306b100460af82f50012017401480771952052442b400b815e1eba004c011004e00243e491db001500463ba800b8012002c1638a5280171f241638f36801300243e380270ee20422004c09500120b1c7c54009821203941638009001601640d3813502ea049c607801123ce283a008c2c7012a00420d3c095059a037c3bf8ae11a4e22841af89b902fb009c0bbc7bb03b504d608480090269002e0048109001604d61638a0a8017002c08483d3001205d409382cd012a037c09a8ae10c22291c69384a718c215f4064802900ee336c46e41358212049c16680df23ba0b1c3f541278212002c3bc82c714bd04260058af70efe04240ed87c104621dfc08481db005201dc1fd87bb004e02540c1800902ea0b3406f8af915b604ec4d38afb0292303c1df88d71572288c801859f23c6))) (q (ReplayFast.packedGroup 6 0x3c029803f008600d402486951db203cc2a64049807e003c02180350462014c5e38359114210dc07940358462014c35085c4801f2d2c01f8ccf001e00d402480e1019a031c3dc404980aa012201ac0ab00aa00d4024c03f22ad00d601f8213001e014c3a280690092064c0218595007e002402e80cb01aa05d403b85f907fa00d44788bb117ca476a06ac59505a211cc0ff830b0ad9032e01f81f88157014c01f916280d700fc06e4055807e08c4819800f01021e3c2ca87bb001e014c01f800900ba010c2a680390fd601ac38381490f4e2974497826b1905003e1188053007e003c7c98069015601545298a5914c6287452a85790ce614d404d80431b66344204dc03f00a629642bc8a1d005201dc04d815e80ab02ac0078f9300a600fc004805d0efe01544508aab1a4e46fc55f8ae10c2201bc06181db005201dc04d854c81870f0c6ae405580120174055800f00d23e4c029803f00aa093c333808900861f3c08180771a824384494892b1116315446d8b9501863b2c50740c38e0e2a8455a8adb21520f446cb812302421fe202ac04f0156003c0348f9300a600fc004804300aa030c03b85e3019604cc09a40cb8012017450d8a9d156a45048fa40c38012017402180530bf204d450d8969153902ae0078069007e297c007889100d300fc100404f8f7601a2007c089009e003c051805311420d0c2d180430f9e002402e80530786415c49588db124e218c4948c550006199c01f8f8b0fd6455c0e382ab1c3e1c1c3a8894714ba365c90c81dd0d961b7c05283ff00ed029639885b8814700fc01c400f807e00e404e80a3007e003c509857d033a014c5318a31009e297c33a8947038e33cc004805d005201dc0a58a5d014a21cc43b883b1116315464c86070c163ac42ae84e308b2030c0f3841504110296155800900ba06e449a400f8146071c01f804f014a003c3f540a580a6002402e804321c2356c0ca400f814600fc679804f00a600a403b83ef2086002402e8381038e00fc0ce857d1ada003c5fc814b10e621dc41d888b0eea32648ab86071d6207d427184590aba030c0df84151301028e01f8f8a809f028c004805d0112010c029803f20662ea43c7809d11423e2c0e387eb00d6013c01c8a0f1c3e0aac3d4870d0a6a15e44a38a5d125624b446d8c990eae379c67b86dd0ff1027601f809d2065028e0448053007e0f1c3e7809d8f1e3e2c004805d0086014c01f81c70fd601ac2a680391c3e1ea480b8a12811300fc8a3406f80b6028c50f405b8af2027202ac043007e0024013805d03763e4c2ca877514a6297c52a8a59078641ba029c7c7004e3b6401fc03f015208c401f834f066a35842d180b716720134110815305da23a40b28190807f0154029800900ba01bc01f834d011202940ba805900ee02ac1188081178e009c02d86672206174424e891d11b6239c07f91388177238405d40ab82c608c2052c089007e0af41184089858a0222051c58d156902260378089004e1f1c3dd80d481131e3c7c6800900ba014c06f808900aa01bc09d80cb08aa028c5549223154a1f043368043117a30ca051c78f255a498204ac02900ed02265538a25255a2b7201fc0950f82014c037824500a601540378089004e025401f8d3a812b02243e7806f00a60254092821d01450256044805300de08c41628094813b15f450d4095804e00a403b85d10012017406f80110aae071c06582a9123502263dd8009058a037c4db8055014a01dc03780530f8e47f40ba8043117a416c2fc8beb0112069469580950346078c04588c1142228e42e58cb480df014c0378a2504be014c57b829300a6290c02a8b03154e1f1c0ba8b0501f2492a037c06f015601da037c05500a60024014806f014a010c95880270a4204ec188833901be22f404e83171c6e1c440fb40ab858a02aa07cc8c9024d02ae12f85a900a601540a38a37148229140558a4707a603e4366805502ea037c004805d077a1dfc0fb817681f301540ba8053001203e402e41478b52051c055c7c70f8202aa0a3c00301be014c02a81750302051c63086751d41060602a80530012017446b88df11c6217c8e48b792382437a0a3c78f0f8e05d40fa8c6080ab0154118408f9e2e2a9202bcbfb0f5101561628053011e01549588147013a015404792b1136e051c02980090f8e1eec02188bd00ae415a04ec009004e060c0c0802900ee1f042e8891b1a66027445a815c813b037c004805d10b2222c45d809d042e32a450c4181830602520a3c08f0b3e0154162809991d21edc23283311721023e02a8053011e1f1c0a380810d4e0b1404c82e3178d051e04787bb0f8e015416280d4826b1c1c6af8929125a066464c813481ab002402e804300a6037c45e821b20ae24a4495892d125e216446d8c990fda1c8445d87070ce6035410c8135828e287a06ac00900ba071c301860505d6407c4af8a1f1b2e0602051caa714862aec58281351449026e2e882a90a2e2aac0ce8d26811f009c02a8053011e1f3c051809b02c600fa04dc08f0086009c02a80d5013603c616280de81ab009c047804303061f3c02a80d501462f7c2b980f11252222c1628b5081e300241628d0e81ab009c0c1805300aa0b1404a40ab8156009a04ac043001222f44db809480af316402b40a3808600240298311069a0ce401f88bd0306) (q (ReplayFast.packedGroup 6 0xc640444117822e0aca062c0170189056e04886148133164c04c40138b52004a09fc5a9027d054e2d484d6829716a426c41498b52188203bc5c700ed051e2e080768283170c03b412f825e01da096c12d00ed04c609880768277178c03b41378bce01da09ac61700ed04ce2678076824f134403b4125899201da08cc01508e63d72062c0c5215504562c681408227212c03440678826019a081c103112d04460628444813300c404c410f8006203a056c5a1015904262c984a880ab0d1423e402980520152081c24d007103fe087806881f317ac37840f7935600e2079c693180503c605c801c801300246df40ef8012430a075c00902b50396004836681c300241c840df801204da06ec00908a103560048b7681a3002429340cd801246b2065c0092081031e00482b0818b00247fe40bd8012239205dc009215902d6004907e815700241cb40a380122caa04ec0091df5026e0048e20812700244e340918012261a045c00906b902260048a48810b00244bb408380122ab2040c0090fa101be0048b0e80d7002453f406980122c5202ec0091581016e00485a680b3002457140558012161a027c00914c901260048a2a80870024583403f80121a8a01cc00915f900d600486aa80670024352402d80122c9a014c009130e067c595402580ea0092013c08f0c7d009620f8294803b153c2a9859302d9005e0048f9114fe226c5564011801240d2007c30100131dfc007801d002200d406f803f001e1f24012800900ba0f3c3d4892d193224a44458027005201dc00b85d1042e31746934011806a037c01f800f04621f240248025001201741e787a9125a3264013802900ee00440e1802d002e11fc570806f150900a6014803f1776003a014c049058a00cc00b8535009208c40048011038600b423f806f0052010c012805d01be30fc495892d11b6326431b85cb0072003c3e48027007e00a400b847f0086004402c8723189900e61188049001200440e182c9031223a2019c00f0f920392008c0390022454a016c00f0f92009c0089153009208c42ca81c3058a05fa012c231001e01241a480090be600945e38f950f86010c2fc80771f9603aa012c033001d0046007804904620d2400b847f004a00446dc87c90f1a3e3493080b7022a08a402682211f360a1a012c00f0f860044323803f001e01241188349002e11fc0168f8d178e1a9c1188647002203bc021802d1f1a00fc013804f002e11fc02d802500ee174402a405b81de191c01f8231002e11fc04585cb00ab2544750404f801e1f242f9800f009208c41a48009004e060c5e380eb0fe90046024800900ba0044021804f079e03c2029c66d175900ce0c18032809f41bc00b403f8f9a003a01cc00f00671f24013401d8f86076a00bc231002e0074008803900920b1400787cd00661f2401391530086002402e80df079e003c02487c90b364984013803f009e071438381e3063e2faa027c0430012017406f83cf001e1f340248349178e199c3e4859b24c200fc52381e302e6216c42c8b711252193c0488449022501260169032807f003c1a980bc8067003c3e48032807300b47c64017802e00d600787c9213d007600787c919e1005e007801d0f9233c400787c924f2005a00ec0df001e00743e4800f01be1f0c013800900ba010c93080c905f600f2016c7c9001d0076004805d038e003c1a980bd00b6286c064801d00ee00a402183cf01061ea200ec00900ba3a944458929002224e402140118f86003e051877f001e076c027802c801f00b43bc800f01be014c0168313001201741c083bd003a081c0088adb15f6407c4b3895d127200f462d8a231252249c49780d1019e222c41687ed06c60a0c0d891e7157215e40f78707033100b601f802d006a2972016c03f005a297201ac00f01be00fc0088a59143a014c531801d040e002475591e714aa14d433e8579006a010c0628be9125224ac4968a5f111a236c64c84610c7a295c77c84331b0e1b7c2494035807e00748f38a55002200d2016c03f0022296400780df001201741de801d0efe00b40ed802916da479c52a80358eee295c230809b14bd00b600780df007e004452c8a1d00a6298c4a3800900ba0ef400e827b17c2316c01e91e71252249c495892d019e2954445882d11b6326429a8be918ba19f42bc844d1bce18f452f846114ae17342ba8d87012603da00ec011007e002400780df00a601740448043117a02747c587eb007222840e3893906320aac0168e1f125624bc0f4894714ba236c3f6867f129a39ec1c1864313c61f72008c231007e00e401a8557001e037c02980490c8e004400e80810f9d0076004805d001e037c02480350aae191c0088043077a165401f8053248e17bc0848bc107020654428882d114200746c58d070e7e24a4659885908a6113c0b84049807e015452f80dd007e297401a8a5500a6298c00780df001201741de8595009a491c23b8a3105561dc40138049129a30342068e7b06fe063c598807700d24af403581190222153c0f6821f048101ae05a86710032090404f40698012017401f805314c6251c0ba8a6123b202ec4274049801e037c004805d0efe21cc43788591762012202ac03f00aa01ac3f5405580a6410c00780df0626002402e83bd0efe3564439886f10b21dd45d88027009302140bb40358112) (ReplayFast.packedGroup 6 0xf242f987a90f4200e400b800900b2052403f89b9009202dc243855300ba384c00f8077030a008c069875f24fd034e43480d2801324bc3f6800b00de3f24024819d08120dfc3cf838f08ae21b407880d70011051e02d854e821310f42aa40ff8ed6288a00bc2c5002d014e3cf8029817221b40404009801207da00bc159002e051c0ed401782b2014c00b81091f8e067c02e8059010602dc0b08b530aa610b401481570f7a157407f80dd1156222c46d888f118a20540af804280a7005c08480b702c22d4c2a980530d660012029c01702123f1c0cf80b702c22d4c2a98e130052055c163879f11d213e4212814702b201940ed803900d6016402e87bd05e22f9c0298ce1008505861d6833282bf017429a80951ce218f42e58ef90aa61b2c0058e130279056659a800e82af0394175831d0c49051e3d0801702123f1c0cf80b7001e2cd401c805900ba04cc19988e916a6154c3cf80810ebe1d6421286e50cba007a099c443000904260af8b2f0105001e07783a7000e1e7a082c76b152503ee041806900de002c021804900ba1bfc61688f311f6238c64c81151a25027e01687831216243446d888f103e3264000800f0ed62bec57b8a9300362ae202fc01505c63aca019c0fb01f214ec02f803302120b6c077405f8b26026402f8133013e15ac11c910d008e1ca408281cb03e20ad4111413388ca254c0238996813f242415a81330476027a099c9090f6a1ec48bc809e80c703bc2f58063074e0d1c05b8329137504b65e1813b02c204b43d5839907561ea43d38c010be6051c0a084ef024a3c642a58553051a04d4099412d825a1ea2097c43902f104b65e1813b0f3e17cc2ff8147028204b40978133027605040a38be71c26152c2a985971bae0b1c78c8135242904ce3088e9115bd04be09d801902ae0562096c13b0f3e05040a3816300321bb409981270d7604b40ab812f047a008c2a9801d092a129482b81fd0cc5058e259921518d2407c308927715bd05863d0808082b3384c2a940578b9604ec2fc80571b09052e03b90e7028d001e0038089063e0b2402481d3050d05162f98146822f14d40d4893680db181430187a30eaa0974711806d022d04c60928146825304c403b40d188e610aa061c1fb1d69002e0058038817718f42d6836481670f3c0ef409b80ba021402c80a3089a35cc39840418966051a005cb4b01a201043e580d1005601bc05981db00821b2c041800b02761e7c1bf809b03be0f0c05e80431bda249c41680c30aa6153c0528077023602ea061c1db0106077c1e1806f008637b449787ed124e20b41bf811f01e6152c06181410a3a05142cb80491bd204a20a2c5f30ae6076c1e1806f008637b449787ed00b201fc00f874100ba1684024819d1c1a102c91d832f053e14a4044869f0ecd030e0ef837f02360d9205ec1db0106077c1e1813b0f3e0dfc0698161023e03cc2a580c30282046c78c813500b202f460041358b2e15c46eb847305b5030e0ef837f0106076c2f9851d01861c9c0c380230b2e15940248ddb1a1e005c87840c383b6077c09a8059018602dc07740c386fe020c02480c302530b94027411f828e43b403b40f39b2a31c48ac814081a7076c041813b0f3e0dfc2a9854f014a04ec03b811b01c2077c1e187a9017b249c41680ba814b36542778e13220e05048c584a102b2324a04dc13b10d21de4027401f80de010c00482550769002e068802b01661b2c05280d30016076c2fc808307961eb4493886302ba026c0ef400b81a6034401580a503be02cc0ed86cb0016007c04dc5cb10d203ba00fc06f0bf21e944938863096e16c2005c0d3005602940ef80b303b617e404180d100de1b6436b86cd010a1b2c005804319b224a4493892d125e31544318c990fda007c21a80bd1f3e026c0ea8537113a157c08f85b2817b066c0cb8804813719b4241864a803f020c04285cb0ba61e7c434855b093e0dfc027884d0ac20f340cb801f0816026c157400b81a202940ef80b303b601bc02086d90dae1b2c05e80f303b617e400540bd8bf2020c04285cb0ba61e7c434849f06fe15840b483cd032e1c9c3d680bd10f1034e01580a503be02cc0ed85f900de1abc06980f30b7217e44318c7e81e70b3406540d380de1abc05981db0e2a002438986fd01a200ac05281df0bf2020c02086d90dae1b3404280d3079a0b1c385804f017a211c24785d303360e2c0a285b1116a22e442987ed18a2279a069c1db0bf21b2c3d48927125e218c3f680d3172621a2069c083010a013c06980bd809e02f404d80f30111034e2fc8267093e158400f8e190b61029605981db0106058c00180b303b6020c1e185f9010a01bc36b86d902ca1eb449488e310c620b406880410d961ae42d88235046e172c2e980a50b721e7c24f841d02460d842b080ef01a613fc002805d029604a20b2c8630bf21c4c38a86af02ca174c24f8561024616e20b2c7130e2a1abc2da8123024220120b1c927186d034e36b86d9093e0d8c1b286b1046a08dc09187310ac210bc2258422816701043de80d0808301bc03486cd0071006e29a858b1c921d3c3aa82a30036114c0b185fb01a61fcc0b280b3033a139c02041658c7e13a42e987d6803714d43aa82a304ba39242c584910916139c7058d7d0c7e17ec2fb85d30035058e29a863d1ae602ca0afc3f500d6)))) (q (q (ReplayFast.packedGroup 6 0x543de80dd01261e0c4868c9912062d5c09d85cb058e033c03085f504c20baa014c01516a604ec0048029016e0b140b08215058e02140078bb902dd00a6162802880ef1dac0474029802a17ac01480770a86032c2204077805200542f5813b0012005c16388e9017603440a9807d0a3a27fa02fc5f91f6500a600a85ed035a024c2f5813b0b96002400b81490052023402f844101d2109416383f10026063439380770cba199c07f8ca1001d017e004805b0aa2029c163805e811b024c03f8903121a206464c80770182056a03bc5f50bf22b9a02fc76b022100a602280bd001d005600a802900ee0b1402f40779f92031c00a879f0dca0374004801700523f2405187831206206404a80770ed62ae456d8ecb15ed01de3cf816d084a384c1638ce080bf025400c80b900ee0b1c0a38553084a02347d0807b035604fc0b34029802a1e7c3728080802b0b14014879f0f7a037407680950012005c16380151f92024c3c1890316ae017c0b680b5084a0b5c09c8547013e02743d88571017e3084007405f8d9603747e480930f06240c5ab890b11b6154c055803f00be2de4082814c80bf012c47482e700bd02ae04a82c900ea0344279815319aa390200ac2c700521e7c3de80950012005c06280b7018e03740518783120620645ab890b16e21b2c27c816d01561bdc00a84250bea058401a8f5d214644945bc8baf15a5031606e80a30f06243440f8147014e1dac06240cd8bf244f2014c2c5005102f606e878312062ec406680bc819f1c8454a40cd8c1242d205ecadf14e62b841e48e9081071e0c4818bb117863eca014c0091f6600a43cf808110da02e40a387590ebe028c0048017018e02f470980828197109416b4073812622f45e185f91252249c49680d5103621644318c9900021dac0ae8a23157229dc0478a8f0b9e01cc65383d7081210341ec827d0ac102ee049807f010b240c5d88045117a2f0a014c0091f92024c00b879f010200a4377875f0eb2384c22080d71f66020e16388bd00fe240c5d8913d1786051203fc3710f0500a6014855280130b1400440778f3e00640b680b90aa500864c181da801301dc0048083010201fc04285cb16a617ac3cc81c90062022404a806900ba00d40578059004212bc02186fd132604f2057cfc30b2e384c22084251a7a34e2042c0b7010a0eb43cd824b0aa5026e09e872d13250216243879f0d9602dc702805901ca01a4035808500ba03740518535058e23a42a9841d085a384c2128ce10086303c22a8bad0e120f946fe407f80ee0024040809500d6020c00b804900fe172c5a9879d0f3223bc02c809900d60254024806911de016416381df077a067402e804b196a23343f68f8f081a022414f81d104de08fc48488e901363f344ff84730315026e01f919b044d01fe03b8009010201ac0418017058e077c03f80a10092016404880e519d501fe04a81df00d60ef4024819d00d20174049853500fe0dfc20485d510e221dc4168c99017501fe03580190f3e02e43658553085a05b4709842519c2153c021805b00fe17cc2b8808d8a1a05ec5bf407f80d2017429a809301ba18f406988c510b222341ef82f680ef0024356806b0106005c3de86e503b6032c03b807f02762d4c2f681c9011a17e412880891252249c4968859111620b464c88b1058e077c066871b1eca1b04117836901361a44234409b9c263f0c04d407f816e01ac434918b0f3e38140ef810906fe01640728e5f007a24a4493892d125e033c42c888b105a32643f682f7197e0d8c20484070362066c129809b02d501de3de80cb03b60024372806b0106005c024807f00d621a48c5879f03be0dfc706887110de20b45d88365011a046c0928076801300240ed87bd001601bc04180af0b962d4c07880b702c200c40348089055603ac04a806b00ba00d461588f511f6315464c90031ce2010c02c82c90b2e046401240f1815e172c00481db012a01ac041804911de016404c8049015e2d4c12885cb0012076c3de806900de0254005803900d6020c042805d01ba14d465a80f10bb2230c46387050e06218c16381df077a17540ae83850bf61fec3eb843109d502be00481db0f7a002c0378083002e03b40578031012a3f2402c80e50f7a01a401c806b010a017406e8535190a010c07d86fd0e0a1c0c08a837f073a00140ef84db077a043c09181210ac21f5c1f188c90ead045605b87bd0f3e02762a984f902da1094032809d1ed103ee0be8c2c815f01ac041804901f60164072809119d602ba07dc00903b601243de806900de025400580390106028402e80dd01f603c437e82c711d2035c2398115221600d208ac9091f423c7c3dc40f1985a23cc47d88e31932045476b40a18b260b2405040d380d2017406e80930a6a33bc61640af858e077a004c00b00de01ac04183c9001201e40fb400980d6020c004807f8b9604ec046801f8bf202ba004c08300d6002402c89b9009201fc3af8759090e016401c805d003e02f605b8553097e05b203fc06f010601ac00480591262249c4168929111621644dc8049016e03941e487a10072021400b886923161e7c0ef84db02120dfc5ec805d014632fc1b1801f089a06c411987310179002603f8083002e3f2403583c900de00243d4808d1bda03840a080430a1a2e8c2b58e13026a154a03fc06b0106) (q (ReplayFast.packedGroup 6 0xe9c05b828701ea005c47489bb140600d47e986ed0d8e0ae47164017800203d40e483288007000c0758d2f004e005c3b580f7105e118a00bc84b004e000c69780eb01de1dac53b80f7151e1e0c1e7890312322ec457b8c3f1786407c47482b9024e11cc01a80d1094a0472009c13b0025000e0018b20802700041cc80190252049c19f40038052000400b8027002604ec00f80150b26008c49388e301de0e9c194879f051a1b2c001876b0d6a2be2011cd150c4a008c893401f802604ec00b803b01dd004e013801701de026400f884b00261dac494901f14ee288c56d888b1a19007e019803b0b96007a01dc001074e006405c803e806700040388bc30dfa1e8c895869903420ca436085ed0bd613b402a88e90a8a2dea013c2c701dd009619f84670fed008e1e7812c802f005c077401b8a96153c709811e802f000400b80f501ba0e9c1a283290b9604ec5a9801b120624345d88c9900e22f0c1dd87a31cd246c200bc0ef01ba212c00b801b8ed642f43c1401781ba081c00083fb120a242c48188e311b62ec41638d1508c604b42fc806d1ad204ec00b40139a2a182456f80131515005e622860d0be60102009c7011b1e23fa000c0010461003e2f981370261002684d82cf0659001606e805d00d200e403780e5130500060778001000a02dc0994005858a004c3de8001000a0e740048017001e03e404a876b15b617d4081400f86fe008c007809301ba1e0c48787ed0035008e3b585be803701dc204401380020014004801300020e7400480170036009c022401b80360004002839d0bd60ebc092814a803700040028009002600041ce88bd06fe002400b8023004a006c013c073001d0096049878301fe240c5d88bc3158a160c558402380020e7400285eb01021bbc1d7801505ca154c052814a80372b143408b00802b006c2a7401381f20092000c01500620b1401380330f3217b40d68b530276172c00a8009002e00ec16388e901321074009808d012203a43de81a702723d94360822f04ca08fc266842905da008c04581690fee00b43c18905120624344168b571032207c64c80cf11760004095852d009a329c1de8c210782025c1b4404d942e085c545403b804e00cc3cc82410bda17ac00a8009002e029c2a2807500761ef48ce804d0132014a026c72d08ce2dec7b286650d3206da01dc0330276172c00482c7117a00ea019c027003202e401f8014804f005401882c50066009c3de8095002a002400b803f0bd60b1c474843900be10ac0bc8449005a026404887831216240c5b88b571032033c02688ba80bf018404a404d9f9e31ec56f4033804e1ef400a805f16a617ac162807d0066009c048805f0bd6029c3de80150012005c026807d812a0b2403a82c700c204ba02fc01501421e7c16280270122029c3de8009002e017c075810a80c3054c28e851f23e1017e013801500121ef404a801700be1a64474812f08e213cc0a9405f814e014e048804d805a042a013c0150062009a01dcfb3003e2f0a013c0150076009c2c983ec807f26bc2a9403b802a009c02985cb027600ec16380450286007c066403b801201142fc828480531dac07b4027858a0024012c76b008a288c1d98ada8037047c079854a802b002400b80150b9604ec5a985eb00521bb401287bd01ba006c05b82c502c202bc01a80a30f06240c4868b5719320b1c04d808480370b1401d8017002a024c00480250f7a03743c1890d103e000464c890316ae242c5b8888f179a236c2f681ad009600a45a986ed048204ec2e582c711d2004c026805f007e018403d81690c3e081403e810d01162de417681bd04ca203436186fd224a25142968535004e080c2af801b18c2211c08b407d92062d5c3d086ad053e098c36186fd0f66069c05f813905f225d403e8a9d18422a1a03ec90b11b601f45558937192901f64868c9912062d5c6108cb5152901865bf8ce51f7208fc7b2405f91d21cb42398f65047e073a026c05b01d215440d38b408077002400b8015004a1ef406e80930f06243464c890316ae242c5b888db009600a45a986ed0482172c2a28075058a0b1c03082e705ae0b8c224842908e61b0401f86fd1d66044c89285350e76144c0134025802a2d4c01485eb0bda04ec00480170102009405b82c502c2085402682c700763f0c2cb844100fa036c138403b917a028c0414025858a0054014805f004a17b4049808116a604ec2e58009002e0b1c45e88e900fa01ec0b4808f00fe240c486890f17622d5c40f8c990fda2f0c0008ac515622c045178a8316162a6c3408ca1007605442fb814f0ac1023e474871b08e6073a012cb530dda090402d808f0049017e1628015005202742a280930276172c0048017058e08b445e807f120624345d88c9900be2f0c9138638813b2d4c376824100ea023e162808d827605245a985ed010201f40d682c701d20fc4009818c80fb1c7c5b28f65099a08fc0114029802a17ac2e5800900521ef403e808d1f86165c22084250ad217cc142408d802a00a43de807d016e2d4c0b08035058a037409d85cb0012005c0518783120624345ab881919320b1c04282c91eba11247e78adf15b62ad45508ae1147a1b345d7408596f24444738912480fb005401487bd01ba172c004801701261e0c4868c990ed6288c5528ab9196a2bea030c009002e) (ReplayFast.packedGroup 4 0x5e49388e300a1001e00b8699000601ac000803f03b608c40038037008e018c2d080ad00ce1454338806508720aec354808701f9001e01680590002024402480c9004204ec0098007007a077a010c02d00b200344eb86fd079e00940ef4017800600b4072803900d2000406e805d002e01bc3df8020802f0104118801701dd010601f800303b601740358049046203bc001806900020ca416380b300ad00b6016802f8f960002016c00101de000c3df81db005e002c0378079046201040168045058a0262022c003007201a402e8045185a038447984b311c61832020c231000600bc037800101de1efc0ed8041008a146404c4045807201a402e80dd1305010600085f902760ca2017c0ef000208c401782c5013203d2017cfc70002038c017400380021efc001403f8f7e0002001c003008900ce14381b503a500be000832911d217ac2f6847300aa151408e40238002008c1ee83db057e002200dc13b00b6006a014d09b01860f7415f4027858a03ba001c0ef058a000a00cc001074e02e409d8018804700040fd80c305a203647d4800921364ae42128b53020d000e4258027000600043b58a77004649ec231892912562f8c46d80ef074e02a406e8ab91642162c01787830d960c843cf81c91481008e00180ef015208c400fc001068e))) (q (ReplayFast.packedGroup 3 0x1a400b8c44800f00043e58002800b00bc0138003000a00fc0ed4005800601a4002806f007200b40108058800b000c0008025005a000c01c8005000e010c03480010e0e08c4004803701dd002601680e500d6016404880490192003409d80130076077c18a804e800f000c021805900d2000402e80f5005603947864005800600b4003803f03b6002405880048013001c01f800303b60b3401680590462008c0168001067602c405182cd03f6012c167801b1f7e0b140808029017e039c006807b0dfa0022014c2cd1b5a00a432a8008800f000c0008007004b1efc0ed4007800600e4003806f005a016403480219876) (q (ReplayFast.packedGroup 2 0xfc00087cb0006076c16381df004e01ac61f892910b2001406f83cf01120c7c5b48d5700b202fc5d180350571001e0778231007e00041d38027000a001c017813b000601a4075879f00d6002c03781db0e0200cc0228049058e01bc00280890276077c00a81550b260162003c00700de00e40ed85f9005e) (ReplayFast.packedGroup 1 0x110002009c0778231007e001c3e5800303b60024024800501ca17e400780e1003204ec8c581270039002600087cb0062007a002c0ef0462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223197 : (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) p2223197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  intro h48 h58 h89 h105 h112 h114 h123 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z4007,Z942,Z942⟩,Z1598,(R u48 Z2389 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3641,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z4075,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1803,Z2661⟩,⟨⟨Z554,Z3854,Z554,Z554⟩,⟨(R u89 Z1350 89),(R Z4152 u114 114),(R u89 Z1350 89),(R u89 Z1350 89)⟩,(R u7 Z1962 7),Z2808⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,Z2232,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3439,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z993,Z4023,Z993,Z993⟩,(R u1 Z1653 1),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3708,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1170,Z4092,Z1170,Z1170⟩,Z1836,Z2693⟩,⟨⟨Z590,Z3879,Z590,Z590⟩,Z1384,(R u71 Z2002 71),Z2836⟩,⟨⟨Z768,Z3955,Z768,Z768⟩,Z1517,Z2264,Z3211⟩⟩,⟨⟨⟨Z162,Z3515,Z162,Z162⟩,⟨Z1037,(R Z4041 u114 114),Z1037,Z1037⟩,(R Z1742 u114 114),(R u58 Z2559 58)⟩,⟨⟨Z477,Z3758,Z477,Z477⟩,⟨Z1213,Z4110,Z1213,Z1213⟩,Z1880,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z633,Z3904,Z633,Z633⟩,Z1410,(R Z2139 u41 41),Z2858⟩,⟨⟨Z849,Z3973,Z849,Z849⟩,Z1537,(R (R Z2323 u105 105) u125 125),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3589,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z4058,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1772,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z516,Z3801,Z516,Z516⟩,⟨(R u89 Z1297 89),Z4128,(R u89 Z1297 89),(R u89 Z1297 89)⟩,(R u6 Z1915 6),Z2778⟩,⟨⟨(R u70 Z676 70),Z3920,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1436,(R Z2195 u59 59),(R u128 Z2899 128)⟩,⟨⟨Z905,Z3989,Z905,Z905⟩,Z1569,Z2360,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z4011,Z973,Z973⟩,(R Z1610 u64 64),Z2394⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3652,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1809,Z2665⟩,⟨⟨Z563,Z3861,Z563,Z563⟩,⟨(R u89 Z1360 89),Z4156,(R u89 Z1360 89),(R u89 Z1360 89)⟩,(R u7 Z1971 7),Z2812⟩,⟨⟨(R u71 Z730 71),Z3943,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R u48 Z2236 48),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z4028,Z1001,Z1001⟩,(R u65 Z1679 65),(R Z2433 u112 112)⟩,⟨⟨Z437,Z3719,Z437,Z437⟩,⟨Z1178,Z4097,Z1178,Z1178⟩,Z1846,(R Z2697 u114 114)⟩,⟨⟨(R Z602 u5 5),Z3883,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1388,Z2011,Z2840⟩,⟨⟨(R Z789 u112 112),Z3959,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1522,Z2276,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3546,Z188,Z188⟩,⟨Z1048,Z4045,Z1048,Z1048⟩,Z1746,Z2613⟩,⟨⟨Z484,Z3762,Z484,Z484⟩,⟨(R u121 (R u89 Z1251 89) 121),Z4114,(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,Z1886,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3908,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,Z2161,Z2869⟩,⟨⟨Z866,Z3977,Z866,Z866⟩,Z1541,(R (R Z2328 u105 105) u125 125),(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3602,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4062,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2648⟩,⟨⟨Z524,Z3809,Z524,Z524⟩,⟨Z1306,(R Z4133 u114 114),Z1306,Z1306⟩,(R u6 Z1925 6),Z2783⟩,⟨⟨Z686,(R Z3926 u114 114),Z686,Z686⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2217 u105 105) u123 123),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z913,Z3993,Z913,Z913⟩,Z1576,Z2365,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z4015,Z977,Z977⟩,(R u128 Z1617 128),Z2401⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3658,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4084,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1824,Z2679⟩,⟨⟨Z575,Z3866,Z575,Z575⟩,⟨Z1375,Z4160,Z1375,Z1375⟩,(R u7 Z1978 7),Z2817⟩,⟨⟨(R u48 Z743 48),Z3947,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1506,Z2243,(R u58 Z3175 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1009,Z4032,Z1009,Z1009⟩,Z1705,(R u48 Z2446 48)⟩,⟨⟨Z457,Z3733,Z457,Z457⟩,⟨Z1187,Z4101,Z1187,Z1187⟩,Z1851,Z2710⟩,⟨⟨Z616,Z3895,Z616,Z616⟩,Z1393,Z2023,Z2845⟩,⟨⟨(R u1 Z804 1),(R Z3965 u114 114),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1528,(R (R Z2297 u41 41) u61 61),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3564,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z4049,Z1057,Z1057⟩,Z1751,(R Z2619 u59 59)⟩,⟨⟨Z493,Z3776,Z493,Z493⟩,⟨(R u121 (R u89 Z1258 89) 121),Z4119,(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,Z1895,Z2756⟩,⟨⟨(R u6 Z651 6),Z3912,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R (R Z2167 u105 105) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z882,Z3981,Z882,Z882⟩,Z1549,(R u48 Z2332 48),(R u128 (R Z3315 u112 112) 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4066,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2652⟩,⟨⟨Z533,Z3826,Z533,Z533⟩,⟨Z1330,Z4137,Z1330,Z1330⟩,(R u70 Z1940 70),Z2794⟩,⟨⟨(R u7 Z697 7),Z3930,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u89 Z1460 89),(R (R Z2222 u105 105) u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z925,Z3997,Z925,Z925⟩,Z1582,(R Z2379 u112 112),Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨Z986,Z4019,Z986,Z986⟩,(R u128 Z1633 128),Z2422⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3670,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1829,Z2683⟩,⟨⟨Z579,Z3875,Z579,Z579⟩,⟨Z1380,Z4164,Z1380,Z1380⟩,(R u71 Z1994 71),Z2824⟩,⟨⟨(R u48 Z752 48),Z3951,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1511,Z2257,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3508,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),Z4036,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z466,Z3741,Z466,Z466⟩,⟨Z1194,(R Z4106 u114 114),Z1194,Z1194⟩,Z1869,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R Z627 u69 69),Z3900,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2049,Z2850⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3969,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1533,(R (R Z2302 u41 41) u61 61),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3575,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1069 6),Z4053,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2630⟩,⟨⟨Z506,Z3787,Z506,Z506⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,(R Z1904 u69 69),Z2760⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1422,(R (R Z2191 u41 41) u59 59),(R u128 Z2887 128)⟩,⟨⟨Z898,Z3985,Z898,Z898⟩,Z1564,(R u48 Z2342 48),Z3319⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3619,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,Z1795,Z2657⟩,⟨⟨Z550,Z3830,Z550,Z550⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4148 u114 114),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1950 70),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u48 Z2228 48),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z931,Z4003,Z931,Z931⟩,Z1586,(R u48 Z2385 48),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z945,Z4008,Z945,Z945⟩,Z1599,(R u48 Z2390 48)⟩,⟨⟨Z315,Z3644,Z315,Z315⟩,⟨(R u7 Z1127 7),Z4076,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1804,Z2662⟩,⟨⟨Z555,Z3858,Z555,Z555⟩,⟨Z1353,Z4153,Z1353,Z1353⟩,(R u7 Z1965 7),Z2809⟩,⟨⟨(R u71 Z726 71),Z3940,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,Z2233,(R (R Z3077 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,(R Z4025 u114 114),Z998,Z998⟩,(R (R Z1661 u41 41) u49 49),(R Z2430 u112 112)⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3710,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨Z1172,Z4093,Z1172,Z1172⟩,Z1837,(R Z2694 u114 114)⟩,⟨⟨Z596,Z3880,Z596,Z596⟩,Z1385,(R u71 Z2003 71),Z2837⟩,⟨⟨Z771,Z3956,Z771,Z771⟩,Z1518,Z2265,Z3231⟩⟩,⟨⟨⟨Z163,Z3519,Z163,Z163⟩,⟨Z1039,Z4042,Z1039,Z1039⟩,(R Z1743 u114 114),Z2560⟩,⟨⟨Z478,Z3759,Z478,Z478⟩,⟨Z1214,Z4111,Z1214,Z1214⟩,Z1881,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3905,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1411,Z2154,Z2859⟩,⟨⟨Z856,Z3974,Z856,Z856⟩,Z1538,(R (R Z2325 u105 105) u125 125),(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3591,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4059,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1773,(R Z2645 u123 123)⟩,⟨⟨Z519,Z3803,Z519,Z519⟩,⟨(R u89 Z1298 89),Z4129,(R u89 Z1298 89),(R u89 Z1298 89)⟩,(R u6 Z1920 6),Z2779⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2196 u41 41) u59 59),(R u128 Z2900 128)⟩,⟨⟨Z907,Z3990,Z907,Z907⟩,Z1570,Z2361,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z4012,Z974,Z974⟩,(R Z1611 u64 64),Z2395⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3653,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1820,Z2666⟩,⟨⟨Z568,Z3862,Z568,Z568⟩,⟨(R u89 Z1362 89),Z4157,(R u89 Z1362 89),(R u89 Z1362 89)⟩,(R u7 Z1974 7),Z2813⟩,⟨⟨(R u71 Z732 71),Z3944,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,(R u48 Z2240 48),Z3098⟩⟩,⟨⟨⟨Z88,Z3462,Z88,Z88⟩,⟨Z1002,Z4029,Z1002,Z1002⟩,(R (R Z1687 u105 105) u113 113),(R u48 Z2436 48)⟩,⟨⟨Z447,Z3721,Z447,Z447⟩,⟨Z1181,Z4098,Z1181,Z1181⟩,Z1847,(R Z2699 u114 114)⟩,⟨⟨Z609,Z3884,Z609,Z609⟩,Z1389,(R u48 Z2016 48),Z2841⟩,⟨⟨(R Z790 u112 112),Z3960,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1523,Z2278,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z189,Z3547,Z189,Z189⟩,⟨(R Z1051 u69 69),Z4046,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1747,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z486,Z3763,Z486,Z486⟩,⟨(R u121 (R u89 Z1252 89) 121),(R Z4116 u114 114),(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,Z1889,Z2753⟩,⟨⟨(R u6 Z647 6),Z3909,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,(R (R Z2164 u105 105) u122 122),Z2875⟩,⟨⟨Z872,Z3978,Z872,Z872⟩,Z1543,Z2329,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3603,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4063,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2649⟩,⟨⟨Z525,Z3816,Z525,Z525⟩,⟨Z1312,Z4134,Z1312,Z1312⟩,Z1926,Z2787⟩,⟨⟨(R u7 Z688 7),Z3927,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u89 Z1455 89),(R (R Z2219 u105 105) u123 123),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z916,Z3994,Z916,Z916⟩,Z1578,Z2372,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z978,Z4016,Z978,Z978⟩,(R u128 Z1626 128),Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3660,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4085,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1825,Z2680⟩,⟨⟨Z576,Z3868,Z576,Z576⟩,⟨Z1376,Z4161,Z1376,Z1376⟩,(R u71 Z1988 71),Z2820⟩,⟨⟨Z745,Z3948,Z745,Z745⟩,Z1507,Z2251,(R u58 Z3176 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3500,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z4033,Z1013,Z1013⟩,Z1707,(R u48 Z2448 48)⟩,⟨⟨Z459,Z3735,Z459,Z459⟩,⟨Z1189,Z4102,Z1189,Z1189⟩,Z1852,Z2716⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,Z1394,(R u48 Z2025 48),Z2846⟩,⟨⟨(R u65 Z824 65),(R Z3966 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,(R (R Z2299 u41 41) u61 61),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3566,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1060 6),Z4050,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1752,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z495,Z3778,Z495,Z495⟩,⟨(R u121 (R u89 Z1260 89) 121),Z4120,(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,(R Z1900 u69 69),Z2757⟩,⟨⟨(R u6 Z653 6),Z3913,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,(R (R Z2168 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R Z894 u114 114),Z3982,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1550,(R u48 Z2333 48),(R u128 (R Z3316 u112 112) 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4067,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,Z2653⟩,⟨⟨Z534,Z3827,Z534,Z534⟩,⟨Z1339,Z4138,Z1339,Z1339⟩,(R u70 Z1941 70),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z703 7),Z3931,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,Z2223,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z926,Z3998,Z926,Z926⟩,Z1583,Z2382,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3434,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z987,Z4020,Z987,Z987⟩,Z1634,Z2424⟩,⟨⟨(R u65 Z396 65),Z3675,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1833,Z2690⟩,⟨⟨Z580,Z3876,Z580,Z580⟩,⟨Z1381,Z4165,Z1381,Z1381⟩,(R u71 Z1997 71),Z2833⟩,⟨⟨(R u48 Z755 48),Z3952,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1512,Z2258,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3510,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1031,Z4037,Z1031,Z1031⟩,Z1724,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z468,Z3742,Z468,Z468⟩,⟨Z1200,Z4107,Z1200,Z1200⟩,(R Z1874 u5 5),Z2729⟩,⟨⟨(R Z628 u69 69),Z3901,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1406,(R Z2061 u112 112),Z2855⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3970,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1534,Z2304,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3577,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1071 6),Z4054,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2639⟩,⟨⟨Z507,Z3789,Z507,Z507⟩,⟨Z1286,(R Z4125 u114 114),Z1286,Z1286⟩,Z1905,Z2764⟩,⟨⟨(R u70 Z668 70),Z3917,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1423,(R Z2192 u41 41),(R u128 Z2890 128)⟩,⟨⟨Z900,Z3986,Z900,Z900⟩,Z1565,(R u48 Z2343 48),Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4072,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1797,Z2658⟩,⟨⟨Z551,Z3831,Z551,Z551⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4149 u114 114),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1951 70),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u89 Z1471 89),(R u48 Z2229 48),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z933,Z4004,Z933,Z933⟩,Z1587,(R u48 Z2386 48),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z950,Z4009,Z950,Z950⟩,Z1604,(R u48 Z2392 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3645,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1129 7),Z4077,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1805,Z2663⟩,⟨⟨Z556,Z3859,Z556,Z556⟩,⟨Z1356,Z4154,Z1356,Z1356⟩,(R u7 Z1967 7),Z2810⟩,⟨⟨(R u71 Z727 71),Z3941,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,(R u48 Z2234 48),(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z4026,Z999,Z999⟩,(R u65 Z1670 65),(R Z2431 u112 112)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3716,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨Z1174,(R Z4095 u114 114),Z1174,Z1174⟩,Z1839,(R Z2695 u114 114)⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,Z1386,(R u71 Z2004 71),Z2838⟩,⟨⟨Z777,Z3957,Z777,Z777⟩,Z1519,Z2269,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3522,Z164,Z164⟩,⟨Z1043,Z4043,Z1043,Z1043⟩,(R Z1744 u114 114),(R Z2564 u49 49)⟩,⟨⟨Z480,Z3760,Z480,Z480⟩,⟨(R u121 (R u89 Z1246 89) 121),Z4112,(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,Z1883,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3906,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,Z2156,Z2863⟩,⟨⟨Z858,Z3975,Z858,Z858⟩,Z1539,(R Z2326 u125 125),(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3595,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4060,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1774,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z521,Z3805,Z521,Z521⟩,⟨(R u89 Z1301 89),Z4130,(R u89 Z1301 89),(R u89 Z1301 89)⟩,(R u6 Z1921 6),Z2781⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1451 u25 25) u61 61),Z2201,(R u128 Z2902 128)⟩,⟨⟨Z909,Z3991,Z909,Z909⟩,Z1573,Z2362,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,Z4013,Z975,Z975⟩,(R Z1612 u64 64),Z2396⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3654,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1821,Z2667⟩,⟨⟨Z569,Z3863,Z569,Z569⟩,⟨Z1365,Z4158,Z1365,Z1365⟩,(R u7 Z1976 7),Z2814⟩,⟨⟨Z735,Z3945,Z735,Z735⟩,Z1494,(R u48 Z2241 48),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3467,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1003,Z4030,Z1003,Z1003⟩,Z1693,(R u48 Z2439 48)⟩,⟨⟨Z450,Z3722,Z450,Z450⟩,⟨Z1184,Z4099,Z1184,Z1184⟩,Z1849,Z2700⟩,⟨⟨Z610,Z3885,Z610,Z610⟩,Z1390,(R u48 Z2019 48),Z2843⟩,⟨⟨(R Z791 u112 112),Z3961,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1525,Z2280,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3550,Z190,Z190⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z487,Z3764,Z487,Z487⟩,⟨(R u121 (R u89 Z1255 89) 121),Z4117,(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,Z1890,Z2754⟩,⟨⟨(R u6 Z648 6),Z3910,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,(R Z2165 u105 105),Z2878⟩,⟨⟨Z873,Z3979,Z873,Z873⟩,Z1544,(R u48 Z2330 48),(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4064,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,Z2650⟩,⟨⟨Z526,Z3817,Z526,Z526⟩,⟨(R Z1321 u122 122),Z4135,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1935 70),Z2788⟩,⟨⟨(R u7 Z691 7),Z3928,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R (R Z2220 u105 105) u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z919,Z3995,Z919,Z919⟩,Z1579,Z2374,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3427,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,Z4017,Z981,Z981⟩,(R u128 Z1628 128),Z2420⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4086,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1827,Z2681⟩,⟨⟨Z577,Z3873,Z577,Z577⟩,⟨Z1378,Z4162,Z1378,Z1378⟩,(R u71 Z1991 71),Z2821⟩,⟨⟨(R u48 Z746 48),Z3949,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1509,Z2252,Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,Z4034,Z1019,Z1019⟩,Z1718,(R u48 Z2450 48)⟩,⟨⟨Z460,Z3737,Z460,Z460⟩,⟨Z1190,Z4103,Z1190,Z1190⟩,Z1860,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,Z1395,(R u48 Z2028 48),Z2847⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z3967,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1530,(R Z2300 u61 61),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3572,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u6 Z1063 6),Z4051,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1754,Z2626⟩,⟨⟨Z501,Z3784,Z501,Z501⟩,⟨(R u121 (R u89 Z1261 89) 121),Z4121,(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,(R Z1901 u69 69),Z2758⟩,⟨⟨(R u70 Z661 70),Z3914,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R Z2169 u122 122),(R Z2884 u64 64)⟩,⟨⟨(R Z895 u114 114),Z3983,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1552,(R u48 Z2340 48),Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3617,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4068,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,Z2654⟩,⟨⟨Z537,Z3828,Z537,Z537⟩,⟨(R Z1343 u25 25),Z4139,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1944 70),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u89 Z1465 89),(R u48 Z2224 48),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z928,(R Z4001 u114 114),Z928,Z928⟩,Z1584,(R u48 Z2383 48),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3436,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z989,Z4021,Z989,Z989⟩,Z1640,Z2425⟩,⟨⟨(R u65 Z399 65),Z3689,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,Z4090,Z1158,Z1158⟩,Z1834,Z2691⟩,⟨⟨Z581,Z3877,Z581,Z581⟩,⟨Z1382,Z4166,Z1382,Z1382⟩,(R u71 Z1999 71),Z2834⟩,⟨⟨(R u48 Z758 48),Z3953,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1514,Z2259,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨Z1032,Z4038,Z1032,Z1032⟩,Z1730,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z469,Z3749,Z469,Z469⟩,⟨Z1202,Z4108,Z1202,Z1202⟩,(R Z1875 u5 5),Z2730⟩,⟨⟨(R Z631 u69 69),Z3902,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1408,(R Z2062 u112 112),Z2856⟩,⟨⟨Z845,Z3971,Z845,Z845⟩,Z1535,Z2306,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3578,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),(R Z4056 u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1768,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z510,Z3791,Z510,Z510⟩,⟨(R u58 Z1287 58),Z4126,(R u58 Z1287 58),(R u58 Z1287 58)⟩,(R u6 Z1909 6),Z2765⟩,⟨⟨(R u70 Z670 70),Z3918,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1426,(R (R Z2193 u41 41) u59 59),(R u128 Z2894 128)⟩,⟨⟨Z902,Z3987,Z902,Z902⟩,Z1566,(R u48 Z2345 48),Z3321⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3625,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4073,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1798,Z2659⟩,⟨⟨Z552,Z3832,Z552,Z552⟩,⟨(R Z1347 u59 59),(R Z4150 u114 114),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1952,Z2806⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R u48 Z2230 48),(R u58 Z2972 58)⟩,⟨⟨Z937,Z4005,Z937,Z937⟩,Z1593,(R u48 Z2387 48),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z4010,Z951,Z951⟩,(R Z1609 u64 64),Z2393⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3651,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4078,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1806,Z2664⟩,⟨⟨Z557,Z3860,Z557,Z557⟩,⟨(R u89 Z1359 89),Z4155,(R u89 Z1359 89),(R u89 Z1359 89)⟩,(R u7 Z1968 7),Z2811⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,(R u48 Z2235 48),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z4027,Z1000,Z1000⟩,(R u65 Z1673 65),(R Z2432 u112 112)⟩,⟨⟨Z421,Z3718,Z421,Z421⟩,⟨Z1176,Z4096,Z1176,Z1176⟩,Z1841,(R Z2696 u114 114)⟩,⟨⟨(R Z601 u5 5),Z3882,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1387,Z2005,Z2839⟩,⟨⟨(R Z787 u112 112),Z3958,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1520,(R Z2274 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z187,Z3545,Z187,Z187⟩,⟨Z1045,Z4044,Z1045,Z1045⟩,(R Z1745 u114 114),Z2594⟩,⟨⟨Z481,Z3761,Z481,Z481⟩,⟨(R u121 (R u89 Z1249 89) 121),Z4113,(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,Z1884,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3907,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1413,Z2158,Z2865⟩,⟨⟨Z860,Z3976,Z860,Z860⟩,Z1540,(R (R Z2327 u105 105) u125 125),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3596,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z4061,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1775,Z2647⟩,⟨⟨Z522,Z3806,Z522,Z522⟩,⟨(R u89 Z1303 89),Z4131,(R u89 Z1303 89),(R u89 Z1303 89)⟩,(R u6 Z1924 6),Z2782⟩,⟨⟨Z682,(R Z3925 u114 114),Z682,Z682⟩,(R (R Z1453 u25 25) u61 61),Z2214,Z2908⟩,⟨⟨Z911,Z3992,Z911,Z911⟩,Z1575,Z2363,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3405,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z4014,Z976,Z976⟩,(R Z1613 u64 64),Z2399⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3656,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),(R Z4083 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1823,Z2678⟩,⟨⟨Z574,Z3864,Z574,Z574⟩,⟨(R Z1373 u123 123),Z4159,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1977 7),Z2815⟩,⟨⟨Z739,Z3946,Z739,Z739⟩,Z1496,(R u48 Z2242 48),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,Z1696,(R u48 Z2444 48)⟩,⟨⟨Z451,Z3724,Z451,Z451⟩,⟨Z1186,Z4100,Z1186,Z1186⟩,Z1850,Z2703⟩,⟨⟨Z613,Z3886,Z613,Z613⟩,Z1392,(R u48 Z2022 48),Z2844⟩,⟨⟨(R u1 Z798 1),Z3962,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,Z2285,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1056 u69 69),Z4048,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z490,Z3775,Z490,Z490⟩,⟨(R u121 (R u89 Z1257 89) 121),Z4118,(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,Z1892,Z2755⟩,⟨⟨(R u6 Z650 6),Z3911,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R (R Z2166 u105 105) u122 122),(R Z2880 u64 64)⟩,⟨⟨Z876,Z3980,Z876,Z876⟩,Z1547,(R u48 Z2331 48),(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3614,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4065,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,Z2651⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,⟨Z1322,Z4136,Z1322,Z1322⟩,(R u70 Z1938 70),Z2793⟩,⟨⟨(R u7 Z694 7),Z3929,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u89 Z1459 89),(R Z2221 u123 123),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z921,Z3996,Z921,Z921⟩,Z1581,(R Z2377 u112 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3432,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z985,Z4018,Z985,Z985⟩,(R u128 Z1632 128),Z2421⟩,⟨⟨(R u1 Z379 1),Z3668,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1828,Z2682⟩,⟨⟨Z578,Z3874,Z578,Z578⟩,⟨Z1379,Z4163,Z1379,Z1379⟩,(R u71 Z1993 71),Z2823⟩,⟨⟨(R u48 Z749 48),Z3950,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1510,Z2253,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3505,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z4035,Z1022,Z1022⟩,Z1720,(R (R u48 Z2456 48) u64 64)⟩,⟨⟨Z463,Z3739,Z463,Z463⟩,⟨Z1191,Z4104,Z1191,Z1191⟩,Z1866,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z625,Z3899,Z625,Z625⟩,Z1402,Z2034,Z2849⟩,⟨⟨(R u65 Z830 65),Z3968,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,(R (R Z2301 u41 41) u61 61),Z3257⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3574,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),Z4052,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1757,Z2627⟩,⟨⟨Z504,Z3786,Z504,Z504⟩,⟨(R u89 Z1263 89),Z4122,(R u89 Z1263 89),(R u89 Z1263 89)⟩,(R Z1902 u69 69),Z2759⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2170,(R Z2885 u64 64)⟩,⟨⟨(R Z896 u114 114),Z3984,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1553,(R u48 Z2341 48),Z3318⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3618,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,(R Z4070 u114 114),Z1105,Z1105⟩,Z1794,Z2655⟩,⟨⟨Z549,Z3829,Z549,Z549⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4147 u114 114),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1949 70),(R Z2802 u114 114)⟩,⟨⟨Z709,Z3933,Z709,Z709⟩,(R u89 Z1466 89),Z2225,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z929,(R Z4002 u114 114),Z929,Z929⟩,Z1585,(R u48 Z2384 48),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z990,Z4022,Z990,Z990⟩,(R u1 Z1644 1),Z2427⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3690,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨Z1163,Z4091,Z1163,Z1163⟩,Z1835,Z2692⟩,⟨⟨Z584,Z3878,Z584,Z584⟩,⟨Z1383,Z4167,Z1383,Z1383⟩,(R u71 Z2000 71),Z2835⟩,⟨⟨Z760,Z3954,Z760,Z760⟩,Z1516,Z2263,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3514,Z161,Z161⟩,⟨Z1034,Z4039,Z1034,Z1034⟩,Z1741,(R (R u48 Z2461 48) u64 64)⟩,⟨⟨Z474,Z3756,Z474,Z474⟩,⟨Z1207,Z4109,Z1207,Z1207⟩,(R Z1876 u5 5),Z2742⟩,⟨⟨(R Z632 u69 69),Z3903,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1409,Z2117,Z2857⟩,⟨⟨Z847,Z3972,Z847,Z847⟩,Z1536,Z2317,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3579,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4057,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1769,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z513,Z3792,Z513,Z513⟩,⟨(R Z1290 u25 25),Z4127,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u6 Z1914 6),Z2766⟩,⟨⟨(R u70 Z674 70),Z3919,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R (R Z2194 u41 41) u59 59),(R u128 Z2896 128)⟩,⟨⟨Z903,Z3988,Z903,Z903⟩,Z1567,Z2354,Z3322⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4074,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1799,Z2660⟩,⟨⟨Z553,Z3845,Z553,Z553⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z4151 u114 114),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1958,Z2807⟩,⟨⟨(R u71 Z721 71),Z3937,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2231,Z3052⟩,⟨⟨Z939,Z4006,Z939,Z939⟩,Z1595,(R u48 Z2388 48),Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223197 ok2223197)
