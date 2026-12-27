import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 8560118009301034123400) (lf 16107044960) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 14027448525) (lf 139104396091621)) (node (node (lf 119309428007061) (lf 16107044871) (lf 119309428007061) (lf 119309428007061)) (lf 16711622839) (lf 66526963769431) (lf 1728691)) (node (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 69825498701911) (lf 3227907))) (node (node (node (lf 565253) (lf 3539285) (lf 565253) (lf 565253)) (node (lf 1053937981860438178) (lf 136355146301546) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979623499) (lf 16712016103)) (node (node (lf 99516339626131) (lf 10200743941) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 14295916739) (lf 69826438324327)) (node (node (lf 102815008776339) (lf 14362484822) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399003) (lf 16711884953) (lf 136905708208312)) (node (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (lf 104466222612656) (lf 7181475939) (lf 3260685))) (node (node (node (lf 9740061023700435124228) (lf 3424613) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906349229) (lf 1053962173263995074) (lf 61030211084331)) (node (node (lf 47832447000599) (lf 786437) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 12544200349672429731860) (lf 1080995317913600174)) (node (node (lf 12684861589) (lf 1187966) (lf 12684861589) (lf 12684861589)) (lf 9224227824150620029082) (lf 9224371956382669815962) (lf 16980599003)) (node (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 15235342531) (lf 15772442787) (lf 3440927))) (node (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 1695823) (lf 62129722712165)) (node (node (lf 7896026205551489900678) (lf 1187975) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772813337) (lf 12617996333166656897046) (lf 1007715)) (node (node (lf 12819095703) (lf 98967321215016) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 121510733455517) (lf 8523604031)) (node (node (lf 127005875298467) (lf 128657222615126) (lf 127005875298467) (lf 127005875298467)) (lf 8412670172895966150788) (lf 1044961022799544484) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 126459138850916) (lf 58827831894059) (lf 58827831894059)) (lf 14027382921) (lf 62129454243881)) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 1728595) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 16912449543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622761) (lf 53332287332377) (lf 16712130743)) (node (node (lf 12013854883) (lf 125356405981236) (lf 12013854883) (lf 12013854883)) (lf 12819325103) (lf 69825364451407) (lf 3449251))) (node (node (node (lf 1613957) (lf 3473751) (lf 1613957) (lf 1613957)) (node (lf 7315234859) (lf 138554572243056) (lf 7315234859) (lf 7315234859)) (lf 120410416455883) (lf 16175145189)) (node (node (lf 117108525703317) (lf 12080021509) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 14430134419) (lf 69826438324271)) (node (node (lf 981871590655615122) (lf 15302008932) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665754) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 99517413499043) (lf 136351656640566) (lf 99517413499043) (lf 99517413499043)) (lf 103366442483872) (lf 6913024067) (lf 3244303))) (node (node (node (lf 1286277) (lf 3359079) (lf 1286277) (lf 1286277)) (lf 7449485359) (lf 7315497029) (lf 61030076801067)) (node (node (lf 84023517438318590189256710) (lf 15435874309) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437260579666835849238) (lf 121510330785941) (lf 7584211053)) (node (node (lf 2080595991) (lf 102264782405656) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 68725987057755) (lf 16846119099)) (node (node (lf 56628540153895) (lf 14227865684) (lf 56628540153895) (lf 56628540153895)) (lf 55531042086981) (lf 59930162520101) (lf 3522851))) (node (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 11879702697) (lf 6375989319) (lf 59930565189677)) (node (node (lf 48932092846103) (lf 12214919222) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136281) (lf 118211661586583) (lf 811059)) (node (node (lf 53328528793625) (lf 117659019165736) (lf 53328528793625) (lf 53328528793625)) (lf 12685058221) (lf 139103053717661) (lf 8523849825)) (node (node (lf 8486322024707362447494) (lf 14362329174) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12027664488512300269574) (lf 13208364209916567371846) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 15637979273) (lf 66527500738601)) (node (node (lf 29138736029715) (lf 3441023) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 50031738724379) (lf 10200743953) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280873) (lf 136903762043093) (lf 2039929)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911309487) (lf 122610177982670) (lf 3383707))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 11879686315) (lf 16912466044) (lf 11879686315) (lf 11879686315)) (lf 129207314784459) (lf 15638241449)) (node (node (lf 7822122132367603810436) (lf 12482723845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 1744981) (lf 132507192090831)) (node (node (lf 6241624093) (lf 15704662122) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 121510733439179) (lf 8389615675)) (node (node (lf 125905692598437) (lf 117660227125306) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 15504023779) (lf 3211543))) (node (node (node (lf 1679533) (lf 3506535) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 14832738507) (lf 131407546245323)) (node (node (lf 100615985504407) (lf 16107044869) (lf 100615985504407) (lf 100615985504407)) (lf 7010591510958326464662) (lf 990910679573217428) (lf 132507057856689)) (node (node (lf 86441664369572614550798358) (lf 10201333784) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810925) (lf 51133398294557) (lf 139105067049149)) (node (node (lf 96218610196643) (lf 131955623329876) (lf 96218610196643) (lf 96218610196643)) (lf 14295802051) (lf 13134568226422340206660) (lf 3457321))) (node (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 16040730831) (lf 110016824881924623630434348)) (node (node (lf 88520954929301) (lf 14362402902) (lf 88520954929301) (lf 88520954929301)) (lf 66524279021593) (lf 9076798002144061571222) (lf 2023651)) (node (node (lf 10805829785) (lf 126455112319016) (lf 10805829785) (lf 10805829785)) (lf 16980091037) (lf 1135028616763637916) (lf 8389599345)) (node (node (lf 89464347826477860678582308) (lf 128657491050586) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15503777987) (lf 131407277777063) (lf 3506487)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 129204361715875) (lf 136354877866086) (lf 129204361715875) (lf 129204361715875)) (lf 1044949476048404616) (lf 128108608659625)) (node (node (lf 46732801187861) (lf 1089543) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 6107586627) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 12215001142) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622809) (lf 136903762043033) (lf 136905775325369)) (node (node (lf 55528894275619) (lf 116560447045686) (lf 55528894275619) (lf 55528894275619)) (lf 12685090993) (lf 6510321697) (lf 3260681))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 129207314768067) (lf 16712016041)) (node (node (lf 30238247673875) (lf 14362001413) (lf 30238247673875) (lf 30238247673875)) (lf 846776247694688404) (lf 46734814781461) (lf 131407411994831)) (node (node (lf 14832345243) (lf 16644186232) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 8191345281055680184474) (lf 8255266907)) (node (node (lf 8412490009117514285188) (lf 126456320278586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14161584323) (lf 15772475619) (lf 3162395))) (node (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 15906513101) (lf 9224444023324234498218)) (node (node (lf 118209782210711) (lf 16912449541) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651826838) (lf 1761367) (lf 8892402629997261095088)) (node (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (lf 12685107373) (lf 68725718556749) (lf 139104999932092)) (node (node (lf 127005338443943) (lf 119861129461846) (lf 127005338443943) (lf 127005338443943)) (lf 14295867589) (lf 130307766132963) (lf 3178801))) (node (node (node (lf 1712273) (lf 3473785) (lf 1712273) (lf 1712273)) (lf 1466419) (lf 14966972615) (lf 132507057873069)) (node (node (lf 88520954912905) (lf 15301927012) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974297) (lf 1777753) (lf 2056403)) (node (node (lf 2617548835) (lf 138549740404776) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 53332690034767) (lf 3162371)) (node (node (lf 128104984289445) (lf 14630764634) (lf 128104984289445) (lf 128104984289445)) (lf 118211393151171) (lf 8781695141208057757862) (lf 3391803))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034107016) (lf 16643981408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027382981) (lf 62129454243941)) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (lf 3959873587) (lf 16174948559) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 16107233392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 53332287348761) (lf 1126035161941164210)) (node (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 53332690001951) (lf 3260675))) (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (node (lf 1053944579064430763) (lf 138554169589866) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979639883) (lf 136904835915945)) (node (node (lf 117108525670547) (lf 10201636888) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782372) (lf 14295916691) (lf 61030076833871)) (node (node (lf 120409073901723) (lf 14630920282) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115755) (lf 1794139) (lf 1121531562716496056)) (node (node (lf 95119098552483) (lf 126456051843126) (lf 95119098552483) (lf 95119098552483)) (lf 104466222612640) (lf 6778806339) (lf 3326221))) (node (node (node (lf 11342651529) (lf 3457381) (lf 11342651529) (lf 11342651529)) (lf 8707709976289488486564) (lf 1679437) (lf 59930565173323)) (node (node (lf 47832446984211) (lf 1089632) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947558) (lf 12544182333624451366932) (lf 1080995317645164718)) (node (node (lf 14832345237) (lf 92369177608216) (lf 14832345237) (lf 14832345237)) (lf 9224227824150619963546) (lf 1810525) (lf 16980598971)) (node (node (lf 30239321546787) (lf 12483280954) (lf 30239321546787) (lf 30239321546787)) (lf 8338874188302428700867) (lf 8634112179769926238370) (lf 3211553))) (node (node (node (lf 1695879) (lf 3482023) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 5436465223) (lf 68727060930667)) (node (node (lf 7896026205551422750854) (lf 10201653272) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136309) (lf 12617969311018801217558) (lf 1007699)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 139103053766861) (lf 14093884496544365527102)) (node (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 1062975421309026468) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 58827831861283) (lf 128658162139236) (lf 58827831861283) (lf 58827831861283)) (lf 15638143175) (lf 66527500754985)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 5839167571) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 16912539772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416622745) (lf 66526426865689) (lf 16577781975)) (node (node (lf 15235080355) (lf 126455917625396) (lf 15235080355) (lf 15235080355)) (lf 12819325087) (lf 69825364418591) (lf 3482023))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 16107159664) (lf 7315267629) (lf 7315267629)) (lf 129206509478091) (lf 132506789388457)) (node (node (lf 117110136316053) (lf 12080685108) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 14698569923) (lf 69826438291535)) (node (node (lf 1286173) (lf 15435874321) (lf 1286173) (lf 1286173)) (lf 94905178124558541550600218) (lf 104576584825608357357895706) (lf 8523849851)) (node (node (lf 125905692565667) (lf 138550679928886) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 6913024035) (lf 3260687))) (node (node (node (lf 1679493) (lf 3408231) (lf 1679493) (lf 1679493)) (lf 4228243499) (lf 7315628109) (lf 109412288176133265261609034)) (node (node (lf 87421443301523) (lf 15436128358) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579116744491030) (lf 121510599237829) (lf 62129856946225)) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 53332555816989) (lf 2072701)) (node (node (lf 56628540137507) (lf 125358553464916) (lf 56628540137507) (lf 56628540137507)) (lf 11953868503918561476612) (lf 59930430971941) (lf 3211559))) (node (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 14027448523) (lf 68727060930661)) (node (node (lf 84628054144109948558278664) (lf 12483354682) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339638497305) (lf 122609976533143) (lf 679987)) (node (node (lf 53328528777241) (lf 119858042454056) (lf 53328528777241) (lf 53328528777241)) (lf 12685058205) (lf 1135028616763703500) (lf 8523817073)) (node (node (lf 8486322024707295297670) (lf 14630518874) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12027736546106338197510) (lf 13208364209916567371814) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 15301853284) (lf 129204227498147) (lf 129204227498147)) (lf 15638143185) (lf 132506789404901)) (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 6107619411) (lf 8855504637150434525356)) (node (node (lf 50031738740763) (lf 10201735192) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 119311441764505) (lf 8121032793)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (lf 860289795624386718) (lf 122610177982622) (lf 3178761))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (lf 11611234469) (lf 120410416439491) (lf 16712081641)) (node (node (lf 7822230220957683957892) (lf 12483338298) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163571364) (lf 48933972369477) (lf 132507192090799)) (node (node (lf 10805813403) (lf 16107044881) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 121510733439131) (lf 8523833451)) (node (node (lf 125906229469349) (lf 119859250413626) (lf 125906229469349) (lf 125906229469349)) (lf 6644392003) (lf 15772459235) (lf 3277079))) (node (node (node (lf 918828892453732484) (lf 3539303) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702699) (lf 15906480331) (lf 131407546245291)) (node (node (lf 118208171548823) (lf 16107217008) (lf 118208171548823) (lf 118208171548823)) (lf 9076653869361651925158) (lf 972894631594852500) (lf 132507057660081)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 100616656707747) (lf 136353669906516) (lf 100616656707747) (lf 100616656707747)) (lf 15369543875) (lf 13134568226422340206628) (lf 3522857))) (node (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (lf 16174686381) (lf 13893198023) (lf 132507057873125)) (node (node (lf 119307280507029) (lf 14630838362) (lf 119307280507029) (lf 119307280507029)) (lf 11511308765289750265880) (lf 9076770979996205891734) (lf 2023635)) (node (node (lf 10805813401) (lf 128654135607336) (lf 10805813401) (lf 10805813401)) (lf 139100905971885) (lf 1135028616360984732) (lf 8389599329)) (node (node (lf 89464347826474012186542088) (lf 131956025983066) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14430101703) (lf 131407143297191) (lf 3522871)))) (node (node (node (node (lf 73733) (lf 3424597) (lf 73733) (lf 73733)) (node (lf 129205167055019) (lf 138553901154406) (lf 129205167055019) (lf 129205167055019)) (lf 1044953874094915720) (lf 136905372803303)) (node (node (lf 83418980732527781374738436) (lf 1187845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12550824099) (lf 6107586579) (lf 62129856929895)) (node (node (lf 102815008792731) (lf 12483436602) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 16711885013) (lf 136904835801273)) (node (node (lf 29140078370853) (lf 117659958689846) (lf 29140078370853) (lf 29140078370853)) (lf 12685090977) (lf 106389051217826615441096736) (lf 3178765))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 981897982156300482) (lf 1925227)) (node (node (lf 47830433718291) (lf 14362386518) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 48933972254741) (lf 131407411994799)) (node (node (lf 10805813397) (lf 16912449553) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 9224371956933029675162) (lf 8255266875)) (node (node (lf 8412526037914533249156) (lf 128655343566906) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15235326147) (lf 15504007363) (lf 3244315))) (node (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 14832738501) (lf 9224435015574619766954)) (node (node (lf 6715326495144419672198) (lf 16912523388) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 52232775720983) (lf 1085498367919390896)) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (lf 12685107357) (lf 68725718556701) (lf 1139548160517701820)) (node (node (lf 127005875314855) (lf 14362083414) (lf 127005875314855) (lf 127005875314855)) (lf 15369609413) (lf 130307497435301) (lf 3260721))) (node (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 16040714439) (lf 139104127639781)) (node (node (lf 101715631349909) (lf 15435874311) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297269) (lf 53332287348821) (lf 2056371)) (node (node (lf 6644080675) (lf 11275321384) (lf 6644080675) (lf 6644080675)) (lf 34638576148527) (lf 69825498701915) (lf 3187075)) (node (node (lf 6789194545579406164104) (lf 15301640288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 9076843046387410583718) (lf 3440955))))) (node (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 16912449632) (lf 1400875) (lf 1400875)) (lf 14564253893) (lf 66527500755045)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 16174948557) (lf 132507057823917)) (node (node (lf 7969822190145161576596) (lf 16643981319) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297257) (lf 66526426882073) (lf 16712130791)) (node (node (lf 15235063971) (lf 119858847760436) (lf 15235063971) (lf 15235063971)) (lf 69823216672799) (lf 69825364451415) (lf 3326211))) (node (node (node (lf 1220741) (lf 3408215) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422562) (lf 15704506474) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979607107) (lf 15638257833)) (node (node (lf 117110136283283) (lf 11274616837) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 14698602707) (lf 61030076833839)) (node (node (lf 120409073868947) (lf 786449) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 50033349713947) (lf 1121531562716496056)) (node (node (lf 99517145063587) (lf 128655075131446) (lf 99517145063587) (lf 99517145063587)) (lf 104466222547104) (lf 6778806307) (lf 3162383))) (node (node (node (lf 6198790635083801870468) (lf 3506533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 5167996997) (lf 59930564976683)) (node (node (lf 47832447049751) (lf 15301640197) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947542) (lf 12544200348022960848916) (lf 1076488969238724782)) (node (node (lf 14832607389) (lf 98966247473176) (lf 14832607389) (lf 14832607389)) (lf 9224218816401005428890) (lf 53332555817045) (lf 16846250203)) (node (node (lf 56627600613411) (lf 117661971955796) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 1876069) (lf 3424547))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 5302214727) (lf 68726792478821)) (node (node (lf 1253401) (lf 11275395112) (lf 1253401) (lf 1253401)) (lf 31339772715033) (lf 12617996333166656798742) (lf 1007667)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 139103053766813) (lf 8523849849)) (node (node (lf 6715398561535624495238) (lf 136353804124246) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687883331) (lf 1062977070777794724) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 10994520702001000833058) (lf 131956697071716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14564335813) (lf 66528037642341)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 6107603027) (lf 139104127590573)) (node (node (lf 1269787) (lf 1032199) (lf 1269787) (lf 1269787)) (lf 16711622837) (lf 66526963769369) (lf 16577781943)) (node (node (lf 12013887651) (lf 128654940913716) (lf 12013887651) (lf 12013887651)) (lf 12819292335) (lf 122610245099727) (lf 3514795))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 16712016101)) (node (node (lf 117110136348821) (lf 12214255621) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995749) (lf 14698569875) (lf 69826438291503)) (node (node (lf 1946378261) (lf 15436226662) (lf 1946378261) (lf 1946378261)) (lf 94905178115550791936065562) (lf 104576584816600607743361050) (lf 8389615723)) (node (node (lf 125906229436579) (lf 12214845494) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 7181459523) (lf 3178773))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 14027432139) (lf 109412288176133265261609002)) (node (node (lf 100615582834835) (lf 15704342533) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 121510330671253) (lf 7584210993)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 51133398294605) (lf 14020088513050138345532)) (node (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (lf 11953940561512599404548) (lf 57731139018789) (lf 3375401))) (node (node (node (lf 139273) (lf 3506547) (lf 139273) (lf 139273)) (lf 16174686383) (lf 14027448519) (lf 68726792429645)) (node (node (lf 84628054252196339615170568) (lf 14228185172) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279119913) (lf 9076798002144061571270) (lf 1666398938913718322)) (node (node (lf 10625756950164884652048) (lf 11275075624) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16980091061) (lf 995415378645057692) (lf 8523817057)) (node (node (lf 1384489) (lf 125358956118106) (lf 1384489) (lf 1384489)) (lf 13893165251) (lf 13208337187768711561254) (lf 3424567)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 128658296356966) (lf 129205167038635) (lf 129205167038635)) (lf 1044953874766020804) (lf 136904835916005)) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 5839151171) (lf 9298240007368015970476)) (node (node (lf 50031738707987) (lf 11275477032) (lf 50031738707987) (lf 50031738707987)) (lf 12416524441) (lf 16711885015) (lf 1693419987324829752)) (node (node (lf 29139809902627) (lf 12080627764) (lf 29139809902627) (lf 29139809902627)) (lf 12819308721) (lf 122610177917086) (lf 3211529))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 129206509461699) (lf 136905372803241)) (node (node (lf 7822230220957885309060) (lf 14227767301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846777897163571348) (lf 48933972369429) (lf 132507192058063)) (node (node (lf 10537361557) (lf 16107315312) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 122610245066907) (lf 8523833435)) (node (node (lf 125906229502117) (lf 12483035194) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 15369789635) (lf 3408153))) (node (node (node (lf 647199) (lf 3359083) (lf 647199) (lf 647199)) (lf 11879702695) (lf 14027432133) (lf 130307900334251)) (node (node (lf 118209782161559) (lf 16643981317) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925142) (lf 990909030104334484) (lf 1085498367919587536)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 11658900734477227884572) (lf 68725987057749) (lf 139105000063196)) (node (node (lf 127004935774371) (lf 138552693194836) (lf 127004935774371) (lf 127004935774371)) (lf 125907840311491) (lf 13134550210374361710628) (lf 3162411))) (node (node (node (lf 1319057) (lf 3408249) (lf 1319057) (lf 1319057)) (lf 16174686377) (lf 14966972619) (lf 139104396091627)) (node (node (lf 119307817394327) (lf 786439) (lf 119307817394327) (lf 119307817394327)) (lf 12416639157) (lf 9076798002144061472918) (lf 2023603)) (node (node (lf 725166411895472272) (lf 131952670539816) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100905971869) (lf 1826911) (lf 8389533793)) (node (node (lf 89464347826477860678565896) (lf 136354072559706) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15503843527) (lf 9076870068535266394310) (lf 3211577)))) (node (node (node (node (lf 172037) (lf 3473749) (lf 172037) (lf 172037)) (node (lf 129205167022243) (lf 15436071014) (lf 129205167022243) (lf 129205167022243)) (lf 1044953874766020744) (lf 16175145191)) (node (node (lf 99516071190675) (lf 1089553) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 14430150867) (lf 69826572574827)) (node (node (lf 102814874558611) (lf 14228267092) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 14564368537) (lf 136905708339416)) (node (node (lf 55528357437477) (lf 119858981978166) (lf 55528357437477) (lf 55528357437477)) (lf 12685025441) (lf 1859683) (lf 3195149))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 1053955576194228418) (lf 61030211084387)) (node (node (lf 30238650343447) (lf 14630469637) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 51132995510293) (lf 1080995317913796814)) (node (node (lf 12684894365) (lf 16912621692) (lf 12684894365) (lf 12684894365)) (lf 7010609527555859234970) (lf 9224371956933029609626) (lf 8255135803)) (node (node (lf 8412526040113556504708) (lf 131953878499386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624729795) (lf 15504007331) (lf 3277083))) (node (node (node (lf 1695889) (lf 3506539) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 15906480325) (lf 9224444022773874507946)) (node (node (lf 7895918115861830975622) (lf 1032197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 47834326425623) (lf 1085498367650955440)) (node (node (lf 12819095707) (lf 138548666662936) (lf 12819095707) (lf 12819095707)) (lf 16980091067) (lf 121510733455565) (lf 139104060407996)) (node (node (lf 100617059360931) (lf 125358687682646) (lf 100617059360931) (lf 100617059360931)) (lf 15369674949) (lf 1062977070778040516) (lf 3375413))) (node (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 16040845519) (lf 139104127639757)) (node (node (lf 119307817394325) (lf 15436144742) (lf 119307817394325) (lf 119307817394325)) (lf 12416639145) (lf 66526426882133) (lf 1859795)) (node (node (lf 3422871587) (lf 100067638165556) (lf 3422871587) (lf 3422871587)) (lf 34638576148511) (lf 53332690034719) (lf 3195139)) (node (node (lf 8560118009301034123428) (lf 15435874400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044291) (lf 9076870068535266164902) (lf 3473723))))) (node (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 1032288) (lf 58827831877675) (lf 58827831877675)) (lf 14564335815) (lf 57731273498665)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 1080978823360118928) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 16644104312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 66526963769429) (lf 16712130775)) (node (node (lf 11476983971) (lf 12080382004) (lf 11476983971) (lf 11476983971)) (lf 12819325111) (lf 52232909938719) (lf 3416479))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 4094009387) (lf 136355548954736) (lf 4094009387) (lf 4094009387)) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 99516339658901) (lf 11275378728) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 14430134467) (lf 69826438324303)) (node (node (lf 837756402579759250) (lf 1187936) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665770) (lf 104576584825608357357961290) (lf 136904768684216)) (node (node (lf 125905424130211) (lf 131953610063926) (lf 125905424130211) (lf 125905424130211)) (lf 104465954111648) (lf 7181492323) (lf 3211535))) (node (node (node (lf 9887797121271134814212) (lf 3539301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 7315497035) (lf 61030076801099)) (node (node (lf 84022336846697872777953286) (lf 15301910628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437233557518980268054) (lf 12544200349672429617172) (lf 1974385)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (lf 9224227823600260169882) (lf 53332555817037) (lf 16846250171)) (node (node (lf 56628003282983) (lf 119860995244116) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 59930162520133) (lf 3457315))) (node (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 11216124826914795126800) (lf 7449731147) (lf 59930565189709)) (node (node (lf 13745439023113) (lf 12080701492) (lf 13745439023113) (lf 13745439023113)) (lf 66524279136297) (lf 122610110881943) (lf 811091)) (node (node (lf 8191210140627843104918) (lf 116559507521576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 139103053717709) (lf 8523849841)) (node (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687948871) (lf 1892455) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 10994736874783114616866) (lf 136354743648356) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15638077637) (lf 62129454227497)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 5704933443) (lf 9298240007368016167116)) (node (node (lf 32437673631771) (lf 1106046) (lf 32437673631771) (lf 32437673631771)) (lf 101716973658265) (lf 14564384981) (lf 16577650871)) (node (node (lf 15235113123) (lf 131953475846196) (lf 15235113123) (lf 15235113123)) (lf 12819292319) (lf 122610245099679) (lf 3547567))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 7315365933) (lf 16644030584) (lf 7315365933) (lf 7315365933)) (lf 129206375243971) (lf 136904835899561)) (node (node (lf 6641530511650192507012) (lf 12214902838) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995733) (lf 8043744303020015894674) (lf 132507192090855)) (node (node (lf 4093878293) (lf 15704342545) (lf 4093878293) (lf 4093878293)) (lf 94905178124557991190806554) (lf 104576584825607806998102042) (lf 8389615707)) (node (node (lf 99517413531813) (lf 116560715481146) (lf 99517413531813) (lf 99517413531813)) (lf 5570601027) (lf 7181459491) (lf 3277077))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 13758980293) (lf 109412288176132714901618730)) (node (node (lf 118207768879251) (lf 15704563818) (lf 118207768879251) (lf 118207768879251)) (lf 135802505322647) (lf 990910679573217476) (lf 132507192107185)) (node (node (lf 6375858207) (lf 119856968712216) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 68725718605909) (lf 139105067180253)) (node (node (lf 88859811084653856798556166) (lf 128657088397396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13758931139) (lf 59930162274341) (lf 3408169))) (node (node (node (lf 270353) (lf 3539315) (lf 270353) (lf 270353)) (lf 11879686313) (lf 14966989007) (lf 68726792429613)) (node (node (lf 84628054252200188107194376) (lf 14362001415) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279119897) (lf 8191327264458147414166) (lf 2056439)) (node (node (lf 10805829789) (lf 125355600674856) (lf 10805829789) (lf 10805829789)) (lf 16980091053) (lf 1135028616763703452) (lf 8523751521)) (node (node (lf 57728185999399) (lf 126458467762266) (lf 57728185999399) (lf 57728185999399)) (lf 14430036163) (lf 13208364209366475784230) (lf 3473719)))) (node (node (node (node (lf 873787397950718084) (lf 3375445) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082649251) (lf 131956831289446) (lf 102816082649251) (lf 102816082649251)) (lf 972891882010476680) (lf 15638257893)) (node (node (lf 46732801155093) (lf 1105925) (lf 46732801155093) (lf 46732801155093)) (lf 12282388643) (lf 5839151123) (lf 9298240007367613317292)) (node (node (lf 10404224882845128286226) (lf 12080783412) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622825) (lf 14564384921) (lf 136905775456441)) (node (node (lf 55528088969251) (lf 102266795671606) (lf 55528088969251) (lf 55528088969251)) (lf 12819308705) (lf 122609909481630) (lf 3227913))) (node (node (node (lf 1237127) (lf 3539291) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 129207314800843) (lf 16175145129)) (node (node (lf 1237015) (lf 14228168788) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 51132995625029) (lf 132507192058031)) (node (node (lf 12684861595) (lf 16643981329) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 9224371956933029675210) (lf 8523833403)) (node (node (lf 6641602578041397330052) (lf 125356808634426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 15369789603) (lf 3490073))) (node (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 14832771277) (lf 9224444023324234498250)) (node (node (lf 118209782145171) (lf 16644087928) (lf 118209782145171) (lf 118209782145171)) (lf 9076626847213796245654) (lf 990910679573102740) (lf 1085498367919587504)) (node (node (lf 12819112095) (lf 128653061865496) (lf 12819112095) (lf 12819112095)) (lf 12685107381) (lf 53332555767837) (lf 139105000063164)) (node (node (lf 100617059377319) (lf 14228111444) (lf 100617059377319) (lf 100617059377319)) (lf 125908377182403) (lf 13134568226422339960868) (lf 3195179))) (node (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 16040714443) (lf 132507057873101)) (node (node (lf 101715094462601) (lf 1106016) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974313) (lf 9076798001593970114710) (lf 2056419)) (node (node (lf 1335331) (lf 136350717116456) (lf 1335331) (lf 1335331)) (lf 9298010295745849426076) (lf 53332690034775) (lf 8121098337)) (node (node (lf 97318121824421) (lf 138553095848026) (lf 97318121824421) (lf 97318121824421)) (lf 15503909063) (lf 9076870068535266394278) (lf 3359035)))) (node (node (node (node (lf 303109) (lf 3490133) (lf 303109) (lf 303109)) (node (lf 837765199746654370) (lf 131957099724906) (lf 837765199746654370) (lf 837765199746654370)) (lf 1044953874766004360) (lf 132506789404841)) (node (node (lf 117108257235091) (lf 1187973) (lf 117108257235091) (lf 117108257235091)) (lf 6863008549520194945170) (lf 14698586323) (lf 69826572574823)) (node (node (lf 120409073885339) (lf 14362001425) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399019) (lf 136903762026649) (lf 136905708339384)) (node (node (lf 55528894308389) (lf 12214599734) (lf 55528894308389) (lf 55528894308389)) (lf 855787295642878112) (lf 6913040483) (lf 3244301))) (node (node (node (lf 9739988966106397196292) (lf 3391845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906218149) (lf 1053962173398221003) (lf 61030211084363)) (node (node (lf 47830836387863) (lf 14630821978) (lf 47830836387863) (lf 47830836387863)) (lf 34638441930775) (lf 12544200349672429731908) (lf 1080995317913796782)) (node (node (lf 14832378013) (lf 1032209) (lf 14832378013) (lf 14832378013)) (lf 9224227824150620029098) (lf 9224362949183415074970) (lf 16980599019)) (node (node (lf 8412526040113757855876) (lf 136351925076026) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14161600707) (lf 15772442819) (lf 3326235))) (node (node (node (lf 1302663) (lf 3342701) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 15906611405) (lf 1941613)) (node (node (lf 7896026202252887867526) (lf 1089662) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772813353) (lf 12617996333166656897094) (lf 1085497268139327664)) (node (node (lf 14966579355) (lf 10201579544) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 139103053766869) (lf 8523735103)) (node (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (lf 125908377247941) (lf 1062977070778040484) (lf 3391797))) (node (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 101715094446217) (lf 15704580202) (lf 101715094446217) (lf 101715094446217)) (lf 12416639129) (lf 48934106603545) (lf 1859763)) (node (node (lf 87650737709102135901454371) (lf 102266661453876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705591) (lf 53332690001999) (lf 3219847)) (node (node (lf 8560118005452542083208) (lf 15704342624) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023109831) (lf 9076870067985174806694) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0628a82dd0e0e1c82077c8b90a2a22e438380e9016e007c00e8b1d164e22a4456827b11ba03bc16082a70fbe1e1c3e78b1e81df1c1c58e88a9164e22b413d8021003a006c58a86c9162222d43ef87e50f0e1e343da881f01de131c2cc88c08fa31c1c38e87d1153e2c0c58788ac81d32cbc0744b4586c61d6a590cb2d155d2c66092834681d303a458c47d38d06014a3c7c36d0eb11c963c787d281d322e407484f90e0e2c744548b27115a09ec39282c116421f3c3c387df15391c9627c80b701d21c9458a4b43907a17525a0c4f90e392abe010801f155d2cfe1ee85dc967b1a1c36f4b3b86da2ce63408756966f1a1c58b4b358b3e17a2594c59f0bd92ba616e870901ca2a2c59488a895171c241468a8b15f22ba41c6871f0c722cd431088c8966b225c00c85e703ce00440c082b3056e0dac28d80b096672c0445a4b05870e2c12598c1db0bed2cbe06088ad09f2141446a8a9f8e122a7a596c83f0f9d2cae1fb85f496530bac56788a4964f0c043878720964b09840354b238b121a9c3b14b2189f22c7e383871d1607007c00d86010c722c0a58ec30d0e412c6e44387de95db2bb446a4b118e0e2a7600f801d153a1c82587c7070a2a2c3c38e4725963213e40e08707161e2a1c39288c9062e2c32364c7070042007c00e8a7f0aea1c8438e830d062e180458888a9114a23440e488c90c2a231415387dd0fc61e443c5888b10861d8c36485d6907f221c41f4b1991aa14344604b178d12014a58ac01f00361c1c390871d061a0c5c30088a9114a09ec0f982c314961f323dbc83b0f6d2c4e319871c961f07045438b0e8f7321fc3dc4b118c3618d458688c8961f232431c8b0d83922292585c29506ba0d02584cb010e42146c45a4b0786da0bd41d14b05852a0b52581c1f311492c06010801d15f52bfe26786f90ea92bf61ef805295f7122c2614af98e120a3417d82d495ef1e2c3e84af58dda1f74446886495e71a340294af187de13ca577c62315792bb63b688c095d7159c3aa4885910e2212574c2fb0e412b9e1fb84f295cb188c571c3110e3d2b8652587dc95bf18e455c4add8e8214ea56dc78710952ade31c8ab695b30a3417a82d495af09d41d44ad58d3217da569c3050e122b3a568c4390a81291e1f88a46959f18e438f47e78f1e1f9a566c31704ea0802565c36f00a52afe31c8abe95931e3440f4ac79086218c40e4ac5854e2b0e40f8ac190761f9255fc707157b0c5c38f4abb910e206255cc7070e3d2ade1888722956b29bc3f14ab38e0e1c72558c88d11152abe2cf85d4955b1c245544aab871e0b6a554c3010e3d2a9e28a871c954b0c9c3fbc7910fed2a8e17a82d69543007c00e82a6953f0c043904a8f87ee2a3a54ec30d054e22a254dc67b0e7e1d5a54cc51b0e392a5e26f8763104e21dc4484a95861a1c7a549c3f70bf5204643888109523169c3764a8f893a143c2794a8d86da0ea2545c28d0e120bec16b4a898c361c72543c70b07ee188428a85fb0dfa13ca542c27d069e0a8a424c88d10912a0e37a86f309a2134c15a814508b6014a540c59f0ba5296e2288a5a94ff127428884f094fb17842ef845d0d0a014a53ac47b14e929ee2d086610c9929e6382870294ef1684332864a90ab223442a4a7584ca01aa539c5a10c9d294652889ff0e66281a52dc4530ea9030e06280c314b529c64a88097130d29763f7884f90c6213a52dc1cb039a2906520800294b3023c2604a51940e29845028a5114b2086c10e82150e52249c47b88c30e6a29744f58439086e10c452d801700d6014c092829d0aca0d040b2853a94af049429d4a5194b2087447b88c314a2296c52b4a6f8f16210a536c0c1058929ae0e482c294cf14844a84a6394ce208a528ca5904360854394892711ee230c5318a070e561cd450289eb0246049408f806b14a2292402986570ac611f429b4a6394b2087410a8a570e52249c47b88c30a7e281c3958a0514c615940294a698f0e1f7c1524a678f22205a526c00303422932531c5630a7e296e25684ab002d296639489271186296452d86fd0dfe0d145318a070e561cd450289eb06ce0d9429f8a658ac6014a531c72914b2296c37f834514ba281a52dca5b140d297e1b38a4894b72964394892711ee230c3958735140a27ac52d843914ba0d1414d829d002d29763958a0506ce297252dc65b14920d9c2b283450e0214fa52cc9271186296409b8a070e5629745028a4914b5296652c88c311ee297c14d801714ae1ca449388c3023e294c5248a0514c31cac5034a5f918623dc5288729124e0cfc0ae8a5f0cb219742298a61002e295c08f843700a601ac11f82610321298621c8a5694bf057449388f7118609940358477140e296c3958735140a27ac08f8a4894bb249c461872b0e6a28144f583650862014a52dc72911ee230c32d85bf0b82005c52cc12514af27ac3d3c735140d1e763d3877f808e1dfc3ce4a558d3617aa3bcc7790005294e2df84390cb529462df85c1002d293e0018a4d808e1de443f879a949722343f44a498cfe19f40294a478dfe1bd451b4a4587ee13b2521c3ed08660f0a520c0570efa22043d348898f4e015a3c4c789111128fe432888d10e528f61dd83b70cad28ee0ea85fa947303542794a3783b617ea519ca33146a271428089c8946b141c27e89da9467274c4f284fb1405) (q (ReplayFast.packedGroup 6 0x1be437784f09817087419f44ef8de613ba604c7070e45301e1f784ec980b12943814c0382a604cc0ba4c018c6a1c7a5ffc62f0e3d2e9e3b389d48fa7124c4e3469187b61772342c6850fa51a3e34780510d21022e0458ba6901b21fc4064bfd8e8a19625fdc1db05a52fe6141837f06512fde0f082da97eb013c026869297e7127c2af875916aa2fc629b8241026e296c0294a7f87ea17ea16cc16102ca29fa168c2d90dea0b42598c70d16612df62de870d16f92fbe2b4856700a52fb627d8b8c97d70adc159814101612fa61c780d105a92f9e01485e097cb219c3764be3834e177a592c03916492f86012802909a52f7e31385e497bb09f413d89969723167c2d08a1496cf2d9c5c88b8e8f4b21fc3d24bdb876e10f25ecc6ed1722137a3d9c025005213523d5c057018e1eac43087b297af09f41514bd5897e2b1c2ea4bd394ba0b0a5c3c633170d206e43b881a908321dc4204bd18ed224f25d9c50f17652f3e2d386a117391fce40387f2979b02240934bcb862a0e7a5d9c70b17652f2626f85e91053213c4144b8780f201cc470805d083a107c1e88400926301e403b86990d421b6c33a8930923701dc03a837912362e1c1d34a898e0a2a2248dc07700ea246a5e3c07900ee189c36f4bc5893a13b2560c5b1036618642f0481f903e2b0415248199032221c5e1c8750e292f063308bb8977f2e541624a8d80ee01d41868a8c895f004400a84ae977b292c40b4bbb86921d5a5dcc5a10ba5030e16280c305851ea63d48056976f184c2ee4bb58eda24e241cc83b10712ece24e8a4496f7004c0928b7a86771c0421c8a53067615025d8c493171d2dde16e831916ee0b125d7c301074d2db62cf8b6c975b0a3c1a04bab8d36169c2f44ba9811e0f142694ba797261c0a413c19f15011fa641387e8974b1c1c3198aa6974701e40398ba187ee188428a841c973f025c1534b9d839217aa56dc1c90dda17ac56d8866973722443f6c8770fd92e66448884d90ee21325cbc6210e391e4637688650f221f7441e82a70976175243dc50b012e21ec38a4b95905620ec3f84b938022004c2e14b91904a221c4334aed95da2e025c7c0c109c1208e40b80c10f22208c2704b8b97160a925c6c48b097d2e2e57487dc971312b40934b87860224625c2c7050e3d2e0e18282d69703122c2604b7f8c0a28fe3768a3f0e292df60f085fa96f710f42a04b7980ee01d402d80590e3e0e9c384839296ef030448947898f12210248dc37906fe0e941ae891a96eb1a842f54b7385ea0ea25b8c6fb0eb12dbe1e284d496db07242f64b6b891e12445274b698b42199c1e485d096cf1cec14186ec96cb1d0c19f477d91021df23cec79d00ad2d8e5938926884f193c3268447084d2d8604a82a495f7025c57d4b5f924e1db44a0479b8f36011a5aec48b0ef7025c26047798ef61de243dc87b159213025adc09705492d66103820b0a52149c0888115084a10845274ab5956a174a5abc3b7089e0f825aac49f0a752bae5a98acb0d0e2baa5a9c7590eae15a459b4087810e036a565c37115952d4622c84550bb92d3e35b81df0bed2d3617e82d29697296c21d478d87fe1e325a4c01507fa17d42fd86b703c92d1e28a89da9667116c1f04b2f8e3e1c1c45d892113d227643b7876913c62c7c4f34b1796221a2c3468b16964f24d43b78940964316c42f04b1f96221a243438b1794ca014c58ac3710eb12c463aa875706de2992587c9e90a22275a586c27b13592c063a08a2f0af627d256bc15502c20e92532c56514c92a0e3b78a2e918b11dc23586dc917b0db415a48b987ea17d245ac6fd09a522c609f845f162d22b613a83a091530f4c2f048a5834a226e0e881fe9087074c16b478d8d6a17d23c5c23d00a51e1e2ce81c10bed0afe44d8019057e1ca446e87370e561cd439988b111b222f4466835d0eb21d5c2b28a4889b70c4c39042bf91aa1e1c16e88c515ae1c2445682bf09b622a416f86391149136e46e870511921c1c45c80e911421484010801d150622d424584db098620743c588430f19136e26d86330f1a234441e869f11171e44445876295af03a44508521155f0b7439048c585ba03a458188a08f1b180431686210fa11e1e46a8787115203a4450801f003a2b5c45c8319161a1c2438288ad119209ec15387e30fca1e2c3c68843103e2c043938601155e18b44624b0d81d22284584c3190a421c82580c4f90a3e2cca56bc0e911421464383872101d20c644504827911a20f23efc877104d1e1e56b80e911420c4c00f801b0fbe2c0c3008b09163a1c243828a83115a232445a8b01103220743c3878b0f9e210c55788c50c5e22940e481f2961303a429088a0960714843934aed94c6137a574c88d10451f7e27c83130e421c9c3848705115a232431c8b0d0fbd2a0e37a889b003202ac54182b5047a0ada56bc8b90e0e03a44508313153b14643904a8b909220f23efc6010c5a18843ef8b028fa31f4446447df91922c8446247d1955e2312364c68906e61d5a074c8dd01d22bb22ccc30915ad03be1478357056503a605b80ef018222b457480e9016e03bc06088ad0b3222a41808709160a22c413e801f003a0a9c3f2878d103e2c222ccc0ef018222b405b830101ca2a2a160c4930aee14a2077c0b7117203bc16085150dca1c1c54e87e30f161f42077c8b901de) (ReplayFast.packedGroup 6 0x237c4a08a2519131cfc63d85690ace2924643cacb0ead1eee41785290f76149a491c923001e002c006883a990b0f34001880a990709f44184c8186321c8263fc80710aa2d6432647bb89be138463a81491062045c13f87810f7531d62cf85a518e931f639b873d13f131ee39f87550eb20dc45244c79852e079a63bca5b0786117422d875498eb00cc23283eb0006204a639c553079212fa638c59f106131be40d883298db31b417382ed12f931b64b082e312c531ae39b8735136531a66348c6b13d616144ed4c6b8af616044ec4c69940e27a42bb89f896032c045014c6785060b0a632c46f08f210721e0cc03078213ca631c0ad06d60ad22a4ca070a9227e2630ca130c2225ea62fc15902e931761ef85e298b7097c131819098b3077c2ff48db8cba236c10f4c578c3a17d2628c47908ea0f0a601c03b006e13ca070c16301c12dd62d38b7497ef057c0934be7804e2f9a5b6ca1312f628745b689ac8b2701942cb45918b26019c2c84be580c6017c2cb4b7b8e621cac4e14b1f8dc61b94270899d972a0b1a4a7c3d9082d23f61e8841691f323f447c490f8b7617d2485c2b505760a440dc47ef82fe1fba483c94f0182267247ec8fd13b614144a8490389a6050c26748ff81ae0b5247ec5010a1a253247cca0313ca140c4ad48f7930e260c280899091e7009c01282ba91e300ec01c85fe89bb137416348d38306234a476c19f150923ae301897091d30adc15a823d0371239e28d86210e4523960cf82a291c710e41e148e18a3618b439148db8cae08dc32e48d3846606da467c19d15011e962dd87a491971d245bd48bf8e822c7a00bc8d3002d225e45d88e0911b22dc44b4887915e2232440c8db110d21fe461888090ef235c43f487191be21da437c8cf10e121b6455886e90d7228c4364869919621aa432c8c710d1218e453886490c322cc431483b917e2182402c70d17ed099e1c3826680db227c41d4035804600d2015c899005501ae00c8804808b009c601404180460112016c06d005900fe0368040805b00b401f4041805a0102007c00f00d50036006806a8017002c03540179206005a470c8f1002d225e4768016911b23a400b48879216005a440c8f7002d21fe483801690ef243c00b487191fe005a437c8e7002d21b6471801690d723f400b486991f2005a432c8e5002d218e475801690c323cc00b483b91c2005a030c061002d017e02f8016807700ec00b40398072005a01ac035002d00ae0158016900b225c00b406380c6005a01bc037002d011e40280468007201400147bf900a1efa3c2c8610f091e0e43087828fb721843ed479990c21e623c0c8710f011e5e43887968faf22043eb47d590fe1f523e3c8770f8d1e8e43b87a29063221c5f2482f910e20c23fcc8870ff11f1644687c4900f223441747a1900e1e82400c807100120d641d8834905720ec415417f90c605fa376c86f0dd91f2643686ec8f8f21a437647c590ca1bb23e0c86b0dd905fe3e3817e8f471f140bf47a18f9205fa0a8c7c102a1011e3d180468f3f1e7c02347858f42011a001c78500051e0e3c180028f031e040014c1788be014a5acc73b16b12d263a18c508f4b003c5a4408b80ea1e92044c089011521ee177887a96f712b45bd433b8e8a0cea5c3c51b170d30563a18758981f0c6c60b4abd8c5e2af25fbc29717ed2fee18d8c0e97d31c345fd4b4f85fe2fa2413c607104d2c2e2de8b4e95df1c1457742678e862c2a064c02f019105b6038826680df01bc0b6409b803a026a063c02f018d073e01881ce87d300cc1f443eb80660faa1e6c02107990f2e01083ca807f006c01f40418036010253bc72d14ed300e1198c1485b31c1c16c4b33861a03ba547c02916652a0e3bb8a82810f00dc04344878e162a3a200c03b080101e603c8486815f009405740b1804a02c2059c025016509de03b8276808b00d4022417580ea05d253ac03b14e9036e01b80da81bb00dc06e40e1806e038206fc03701bd07a601c81e883cb00e40f240e3806e038a05ac025016906fe01381be83d700e40f541e78072079a529c74514a50f8601483e0837b009c0de41b9804e06e20ddc027037506de01381b697b701d4601444f889e2f6a5abc02916ad30fe0d281af0441300648e88b713ae30043778c1f04ea30e44ea8c3f18a13156021810898a7120420b4c5186ba1e941d44c4f87fe17fa600c9d7180230fe18b8c3e952318dc36f4867910e219c5484c01983e275c4e4876d1802274a626c3171801312e33a8756989305cc1d44c4788fa11bc36e4c458dae11c436f4c1b98362742621c743183131061708a6c987f30844e94c3d93aa30ee4eb8c398ed2272259cc74306ba2ce242dc86310b530de021810a8f1b1c2c3c64c358dde2af2595c70b16551f8643b87e090af221c42b413382660e8a272c58109c930ce09c834082a7054c1a04c3182be0d02458c49313891e963ab88b10eb119de33b867900a5015e3d28056985f08dc110425184a2093c1614c2d812a0d4c1524c2b8b0a30a624984de984f1b9c2e849c78a92271a612c159074d139613d80c105c20b1c5ca84e49847167c4e54c218eda27223bec77d0005307e4e88c1d93ae306e3b789c898330d743ab4c178c722c0a60ac1830379304e0218102831306240c3833e98231a641f185f4981f010c2908108981b))) (q (ReplayFast.packedGroup 6 0x136413c87e7054e025c6614be78012001c0028be70c66366a5f3c71b0dea2a9a5c5c48b09fe025c5c58b8e8e371c6c46f88c3000a001c0048d8b0dea18cc38f471b9176237c6c887010e36146c5f0471b918622dc24582dd1b32150c13c86ff0012001c002831910d6367438d8be7118e367c186886d053e2b14182819f10c5367e0048007000a0a3c14a886d1b2622ba6cec8c30dea36360048007000a363438e4d9b802e1d9c46f4d998b02237a6cbc3c9078e293a6cacd95118536464618005000e00246c888811b2b1da446f4d9389f6122c5c78a630ef5364637d8d911b0e1d626c8c007000a002446f8d8f91862ab46c6c6331b171dbc00b4d898a422a7a23ac4750a7d361e003800506da0d7414f4d858e0214445f04d83913e0024003800501820b143f8882b171e32ec249888d0f6620ea6c0c3730eb21d7437d823f0565305e37a86ef056a0acc3ab8759014e08fc60b4bb983422ee2414c0ab056917b627188290bd935fe319841e877f0efc23684009afb0dcc1ba80528f171d5c3aa85df028a1e2a6bdc7f30dd935e63d9855f0eb21d541b2836708ba014a6bbc48d1a8715143bd47179a86284c38b83c50e1226b413d8705143a1c1c4f482dd07ba275c2458319062e257c4bd80c109fe025c0e482c7177a130a6bac48b09fe025c40f84c29a871c5c1e287090e0a1c1c4f482dd062e350a1dac3b50801350e50e859f0b8a26b413d893f121a25ec0e4819f0c0e342c41e88471092292c3928b6d0bd60b1c0f983e704a203140608d428e2f0c6438b4d73909617aa6b7c4ff16b929a653487ea8e2f1bcc38c895f1ade1c1c4f48709135a030413d8705143a0b7438b87dd14960b1c0e4831712f51c5e38489ad04f61c5c37882dd054e064c2f08a13062e067c4bd4d71868208d41a34d6f811e025c26989d69adb2eb41a2825d185d35260d985de978316846a48bc09ad71ba41514d6985f60be447c4c198df630626b3c927001a002c43f4a4d83322932658c5b9196135962d2827f1061358e17d82d29abf00cc3bf8d5e95870a9456184c081df0c2c0774d6182b6036a6afc469029e2222126c2c5049a0b1a57ec4d109a6051457e4d5d8086106a52ac5a714a9236e37d86ff11b5356e1ec8d309ab3003400780369aaf09cc0db4d33878a34ca6aac48d0a51354e2e984490ba933fe13986da954313f465d42bf803a006c15f8aa119fe22826a8c8070a4d041617f81049a9f2b243e44d4d8c1e2f026a5c34917ad2f060cf8bc09a9329bc3e04d47833e07ca579c68b15e52fce39f8bf29a8b00cc01784e29a87015c3c9802c848f1d0458b41f583ea07cc123816c9a8314bc2938115022215345274cfb84fa0d3467d4d3f8df2134268ac5b11a2934f62a684be9a7717a437384de9a7316ac0e285ea9a6f146c31683dd116a178269ac7970f3d34ce04784d49a63127428784ce9a5f18b42ef4b5b85d62d6a696c49509bd34ae3828709134534a624584de9a4f203c1f44a458a2a2912473c70511cd349628d8cfc9a33346429b4d238ce61772690c5e311a6196a68fc6130b621a042ef4d1b8a96346a68eca210b42283a68dc1110a5134660af853e9a2f04d404080ae9a2b185c5954b6184fa0d345b04d1387060e0444448cf8cde233a649c2831925245e48b800b001e00344364d118a0227a24e3c555138d343e17f8d0d81aa1c3c16a446788ce0ecc5204d0b8b3e181c2ea4d09801a218a683c00d10ed01ee03d849709c134163138aac9a071a8450c40e9803a006c07480ec9a030f742f24ca78e1e329a67fc7e50f6e03b267ec3dd099d06565eb819b032a293a552caa50fb933ee04c82a899f3124404984c099ef213c3e04cf58e0a17fa679c5a1131933c64c7869f131533be4c6869d131d33b62a183490eb133ae30e8b2a99d3160465d4ce793fa339635089fe99c7280434e89fe99c3123c248877c99bf331c5248b1099bb14846644cdb891627a266cc81f1701335e3e2883d0ba5335638680d515cf145c573424f83c20ffc65942498492093c0f84cd3876220c2652c70f19492c463a08b1099a314545cb4ccf941a1a745054ccd8b422782665c3190602251a664c62d0e39331e3a08565162933163838aa6998722ec4518a9d86321c1c54e4cc182920b1265fc521172d32f624785ad0f8d32ee24584e09973122c3e34cb784fa0d3404c82a4996b05641d24cb3801e002c01c4bf78b62184c2ef4bf18e821d643aa8bf10a752fce52487568f671d042af87590eaa090424f87b317e632cc0a0805314b614fc0408bf69967127c2af851b09a132c635785f4995f0bb40cdc27d033512e615386e709721752562c097158a1dea656c48f09221de2082c0d502091dee284877a90bf126c3c046718ce2011c42f4a398e1e28e2559c511156532ae0ba83a49953067c5d4c83f163617545d482a6994f12742898ca581aa13c2651c5ad19431264418480d838e0714520419b8696066c1514809901a20225a5c73f0cf62d2c5f78754993f126c24c811314812d2e34685b30e7e1d5c11e82350bc6196432d83d708ee2d2a64ec7fb10662d641934c9b8b661cfc33d87550eae177422d8c99828a15b264bc5450981325618c872699270dfc1624c91971e269a647c38307021e725cbc705172d0c1e384851f060e1c82646c115149d320628f8c809917) (q (ReplayFast.packedGroup 6 0x2fce0028bf298070014644478b800a1e2a57ec00515f92fc60028bf097df001466f4b11800a2c42127c005049d2fae0028cb297cb001463d4b4b800a2d2a030c00500c12d4e0028be480bf001402f4037800a00da031c00500c500e60028038966f0014601403b800a00ea478c00511e10f0600283c0811700140454b17800a2fba342c0050d09091e00282468cef001433b4aeb800a2faa565c00516a529f60028b3694cb00145754a5f800a2c5a527c005159522fe00288be949b00145324a49800a29f2029c00500a522de0028a48855f001452f406d828a04e41a14009800a1bec036800915d6005a004c2af0a360022157c005116e293c52686fb00da305c59b8a49055e1d6260bc701149e305c26848b7949e1c0445b8d2510ed305e37d81410eb122de5268681116d2a8e229843c855f0904380869317ea0f6426784d50a3a0abc0574a4f800a293403686fb0ea62d4c46b4a4d949a159c03680050df6321a526c6fb0ea9237e09b81268053293c00b8029061a00260048876805300145268a4f06da0184036802915461bec3ab88df0476117c13b80530d26050c0d982ba9547001400b806100da0acc15a8239028609dc5f781f910fe02c460b871f150500a60028a4d149e0db403087591b021bec13b82b310e207e461a8028949b00141b6805f007200dc0308cc3149a1d6437d86ef15462d72526c0051b1e0db402f8039006e01b452683a91b220a3416b8c1702e93646002836d149a0ea40368d8f17e6330c527801700be01845ae875715e6117c349823f05660aec37a817501fa21fc58e877710ed363e661836d072e29341d4439786da0e5c09f813b0eb2363637d82b499870db41d0830d10ee293c45b4b718eae2d763a18392969304fc0ba4a4f949e29361868a4d10ed2ad609c8128949b29344384a4f800a01b41b6805f007200dc0308ab504ea09cc5a4875d0eae1d0c4388bef0df61bbc527887f056a0e8c0a180b101fa2c743b688769693001459b86810372242c159814316e12ad6002836d16920e841d48a4f01162cdc37d813b0569293e3ab86fb0dde0b5c1c94a4d8eda21fa479c2b505720c440dc48df8cea235e00b88710ede21fa463c3c9078e2932234c4e308d21382124c1c7049217aa461c19d032e293a45dc2750dbd22de00480168033066413f82a680131dac438400785fa0b42002c007000a002446f88f311be00640048007000a363a457c6211559227631a872690db1d1c2dc86bb1985218e37085d286a7056c06e409586a60254155482389261614270481f892615dc270471b8916138a2ecc771002d175e17f80d516090b1613081e682fb02dc582417982fa05e41514287850e1244418417b8e5a219a025c4ff171d0126246854f098100a600b876b10ed009e3a1875a804b025c27f881f16b9008e24684ff16ba161441140198032001400380091b2a22041ae874302f6235c3ac85431886009c599886d11be22bc01480251186175c011886b0092134c24e88bb0a060b12024c2e11186150c32f827b0e36012400480070096001445b856d012e363444b8707094a1c8438e8703062e18042ec859d10c6231c0cf8ab5054d175e4618007000a00246ce84f906ba1d0c3ac8543000e00140048027166621b46d082c58b021d0c13d871b0012001c00282e101823634446889d10761cd424984e1104a20b43f982c5105e175a6c6c5811b25360e319872697c307942fb48b383ca17fa453c6a700ad228e03e8116913f0e1405e82c48b9b1f24376883115921f9c43a84c3054e173438a489d805200942af8899893e13522ebc52906f2119e086834084a30d543c2880280330064128444b8896175a0bdc17b1185094646f8005000e0024479417b8eda237a00cc005000e00246ca88811166237c4578d9110da230c44f88a305c2360c44b8019111a144424e8be080330b842bd873706fe0a0c44e889900321514246877b158a205c5588a4b100e1f143b182c50a4e05ec12880bd0172119a451c8a30a42008a44fc8af000a001c0048d9511023644436889f05c20b7c4518c0f114d227e00280070012365444088af113e20ec3d988b71b2221b44598d8d1b3e025c6d04d8d800e00140048d95110222bc46f88c3004621ac6c188970e0e36326c1c8b306fe0a0c2c08d8280470094011800506322a74085810702e2038a6cfc8c311be367c6d0c5211145367e003800500123644436883b0e821cdc1bf82830e36367c15283490eb2150c6d0877b102e292c3e282c50b3a030444b8707180936860048007000a122c6ce4d9f800e0014004837f05061f7452582c50182367628a88969b371bcc3904d838a06360a6ccc0c509c12f063078bc09b231c6c012802706da0ae256dc69b0b4e2b6a6c3c4fd170104c6098812f170136160eb838d05a1330e10d8658896b184425a4aa78d5e33aa2e3cabb1062171c25f471b91be002400380050e3623ce43b876d118512d6176819f0b42174c41e884714de1f143f38879054e12d438a48ab82ca057c1a1471b8e362a9c4558005000e002466188f306da366c4404cc3954e0c34455471b974a1c6a5f3c5a30b4a1de2553c6f517ce2a9c38d4be7800a001c0048be711021c6c37d86f50a2a18b431c86210e42231c4318869033e330c42388270cbe1d5c1808d8699870b7438d8d85116e) (ReplayFast.packedGroup 6 0x292602c8a48808301640204a7580b229d2029c05900a522de02c88b6855f01641574ab5868a0cfc0ae8ab49c2b18140d08a81045e0a8a709c61d0d6a0fd42fc4e1180b22b6c005800f001a00ec2fc4e0f8b3e18142e84e0d80b215842ae80528a27127428984d29c171c0425084a3056e069401b4e098e8227e26d7c5a11b5d381e11e81bc9c0b016463d8757047e0ae2683c059001e341a701c7450cad1a5602c8b170d29352622e845f09a90d8602c81b31a92178422e83609c03267c0e489fc9bff1bc43798de086bf01641af4dfd848208fc15d4dfb814e0c2c4854df980b2188420c84150a4201026fbc4ed09ee145c06d433380b21d0c1b383650666014c52684310a79342602c800f1a11310602c870d05ae17ec62085f69afb04e46be47719bee1dc43b98a009bef280c3ba8a269beb01fc06d4c3182ca30c26f9c6f50dfe17ec4878df184c607926f6ca310ede2812397cded14621cbc4fc4ded8e561cd44fb421f80b21ca46f38de91be219ec33a8753116e19fc09c8143043e0a3c1a28a51043a23cc6f6877714561cd44f94ded93ea1cd4517421f8e52379c6f68de9043d37c66f687291bce37a43ab8363043f31ac4e141678cb6195c12f821e81bf037c0b34def80b20034005800f10c137b63948de71bd231f26f5c25d043d37a602c85630aca31ec5f94de780b232cc3aa4de580b21a04348878a9bc718e43934de180b20f7467e85dd0bc2240c22f823f00a5227618b889c9bbf005421a82209bbb1c1431185f6952718945494ddb802603726bec15b1af9376630b85f69baf18144c548a387e613b23eac63717150ba6174897c8a5b1f543cd414b8a5a149c0a588a2947f168451f4dd582c202325dfc37f05062efa6e9c775131d37464c3876913292d360eb8b4c9b9f07540ff4dcd83c617da6e5c37f1b9320c46e3c88f0ec537164bf828312f9370e228843c9b2b26dc0cf89649b0b01342b94d7d810a049a60bc0590016305a4e3c9c71392153c4f54d6188d6113403c4b5796ae150429b813908b615ca67bc0d309e12eae39c8cf7175535060eb82d29a37122c27d8bd90dda0f9c1f287f3018529a65348a6c99470164006800f0016220263ac40118b3106c20e845507c131060b08a74984f067c5624bb98086080a5c5c04304012dde1318adb80b22dda461c73d118523fe3048ada918f09ec5c546bf8cd22ee21e0c6f107811af614c88fe8bfb016409a80528bf317f42fc456f8d7a01a435f456b8ad6013c2b747bb89261eea461c48d1a81007e00f88c2901b007c4634031806220325c5c2e1171530562d08d94980b1cf468d43b3876631d25fcc73919450f0637e83c08f4b1c2c3d248cf8c0e233a573c70b15cd2fae2de8c5891ff1c3c47f4bd38e6e2fe25e8c5c11af92f1e17e8d84976b02146b04ba3883611b420f486980b20034005800f10d122e645c8b8686a702141a94b8780b2002c007800d11e12de64bb81db14312c9602c8b2496ef00345f54b6393aa28c467489e696bf06dc2f14b2786ba3052546c555158924e61bf8c6692531d04602492785361c0a02cc92712722d8c02c8bc71251249e4938b62927b0a3438780d505f20b5a49ccb5f127102be00880ae924f01644948681124e24f24a0c627152924c604b82e10549137626e8b8e925b070456a49279b86250202cc059128124860c181b8923b087432c4913957620fc489491b83a60b4a48cc30f0a3a02ac61b4915802206045754913984e12fa03bc01507c101d613d82c680b3249c02c8bb480e709ec620405d802602ba02cc059123a249c02e8b27174a2e1a02ec059123a016e28d8b9680b3249c5e88073125a1c1402d805900ba2a3448d8aef122e24545b1861b0e3e067c16e830106322464489827b173e1f745d18a4b16ee2482039cb6300ba016c02c8dc3127a2a3448b891b126201dc03a807307520d743198b7880e70b74180831712322454039827b0c0e2f4c6e04dc38ed2249a498c92712622f426e0c59f0bd5358e1468d6299d313ec6744935830206e2498c69f126224d26dfc203040206040de4dbd8cea1d526ddc14d09c131e616a8c7905a136e630a871e8b1702fc2c584e09b6f0bf45f44db5895a04943a4853a9b6710e429b4a378c3228da6d8c125068936be33285d28203040405a4dad87760f826d5c1250a7d36a641887eb14d901ce03b80730382072448a83170c6a0802085c10b021201fc07145fd8de217f26d3c0ab09a10ed620e83b5083d369617a82b49b4709d436b4da186e222da6cfc7090c6a3676182871e9b2b198432544dd8dd613726c8c2d7058a0b526c7c013016135f63a3821d0cb50d8615b82b3028235f21afc35f06c2014a6c0c2910b6e0adc15985df0bc2050422e8d7d8482014a11ac6ef0dea0d041a38145046a014a69dc84915d234ea6bcc04108313566132839300ce1b02696c45f028a014a42fc49910bd337e1b2875699871d0c3ac875506ce29f2659c73f116e0dd43ac4c8983b217da63fcc7f074605bc0294c7f84e60e825aac73918fd221e48c800d0016003c44348db852616e437a829111e20a3414788db08a60edc1de85f50bfe0794560861f0d2d11d624f847516a921ae489800d001e002c43543bf883e0efc20d4c87828202ba1d6c3ad1a5900160028d7898f700146be4c17800a3562579c00515e5)))) (q (q (ReplayFast.packedGroup 6 0x2e3c4ab4f0d91fe250a57dc9c913b6261c57d8950841f0cb4194824b041d04ce09b81329e17276c2aa89c49e130e841d2831517b53c1e14189a897d72e1c5f588f09e0b01fc01b4f0386120ada780c2e305de251a77fc1a303f53bf64f389d513262bec4ae4efb835e0aca753c2231d4d08662e0821917f93be62e082130cb5371629b815f0a7d2f765ee8dc483bb0b54169803703ba305a77bc37f1331057e0af8ea497332e643b14ef59406256c28489d29de727041bf89aa9de3067c4c94edd9dba1a7c34e8a149dbb285c3508a1e9d530c3415a4a3d852a0ede384870286730eec1db84ab0e92196c7548a3d067215040b28edc9ddf1c2c2764ccd999a2772776c58d00193bae4ea848b13cd3ba637a829105262cda773c2b905660be40584ed98286051415c4ed180ce3b6217bc2f71da13b964d880c1129139d67148e749d330a3474c4ee390322e32770c28311fd3b7e17c8ed09dbb11f40074edb9c520ad276cc06907253b26502850113cd21de2528ec88bb3176443b4dab8e9212b46d54eb1938628944eb8a2b12f6265450e89e9135a09f47584eb39306263c4bf897d131a26044b08eb313153b5e3608b8699df33bc4ca40e981d2228276ac76910fd3b4e35087629da30a3415b4d959b2a25fa767ca231356264c4f38a1b12ba1a840398ecd97361d8a765c9ad05c62652764c58d0e1e003c0058b369d8f288c3508a1a837706ec12148b38c461c144594ec58016005a52ac1c914a93afe5888ebe9d870a3445e4ec18eda28023bbca2b140e1ddc5174ebf8ee63af63198b909d7712ac25680629d7328c47428a2a9d6f3adc39b873313753ade4e1873b14493ad62458bc09d4b02047524eb385063ac624588fe9d5f12ac25680609d4f1bdc7534ead84ae099436d4217842e0642396cb99179d1cae396872a9d572dec39b89c09d53099412e86588e571cac51845398a721be429e4ea78df60642752c135024d3a8e4ca8ea18ede263a084c76913f502ce0838109027602ca74fc5a70bd53a764e8848b13c53a6e4e785a713993806700896c97233a2c5c84e999c523a5e17a82b29d2b26c424589ae9d2722fc3b94ce78ed2339a395c72b0e66288a748c30b1051340e6818a208ee71dcc3b2c765145a1db45024773940e28bc3b98a309d1f3a3c3b2c7650ed2280a747ca070ee628ba746ca3113ce16045024ded9456278c2c08a0094f316f453c41e983d206425c8cded1451282e5c88a0b0b4e2822745ce8914561da45004e898ece3a12743ca0713ae13ec4f44e858eea281a396c72b0e5a2892741c9e50b02280a688ca071a2228ba740c2b305720c3c0584e7d9cfa39fc4a58503139139fe27d84ff12a139f64ed89c50a1225323b8c771145228b43bb8a049cf71c2c2794e799436153c4f74e778c522cfa6d9c745095636ca52bc4ad14ad0dee1bd837d111139d60d98309057539ce0e386a50bd539260068e489ce309d430f8200970b186c5c24e6f949a0dbc2b28267070e048c736c3a1074a0bfc0ba44dd904a1fac26e4475893e11d4227853e9cd72e3425f848d13b139a61e78419089a0f0a733c0531c5238aa6e7c1a51b9d399622d8e289cc70a2c3e24e618dfe0ada72fc1af0575397605585129cb716c430c85f6991b04446464e5984c207926f0c5b10c2e378272bc75906e22bca72ac0d505fe0b42451c50f1145291e3128a469ca709a40fd4e5187fa00ea721cb770bf528de2d88a369557036455543ff87fe0e3c1c68e428bff0ff42ff4e4f85fa13d2726c3870681392e0ed82fd0c3e31046db4e498016003c4384e47871e2c9414682f5071a305c16b4e43801a390a722c6b50d6e305a0b3c43902cd390e1fe83ff001600ea44bc00f0016003444b424f83c6093c27b4e41828602c271fc5bd0b7600da575caeb016201340dc4e3d8bee078c45c4e3b847209da71cc1ad056d38de149829110e138d66c98b9f118e15542ab855303420942719c48b17b138c612a82768e9f117c3a78e31074a0e8409f831900a608dc5ed83429c63117c3a7823b00a604e4036834104a60a6c13b8675044138be18b83a1074609bc09f8052914f1aa44534e2d8c3e22ea715c0a7056913d60ed870d05ad13be27784f49c530dac1b480529c4f14ec29b811f0862014a061c7ed0f8e16a406144db8a42136a4d9c73b0e7226ca712c7430e05388e1b686f50dde0acc3ab878f047e117c3494e218e0a188438f4e1f834e178270ec7590eaa1a1c63d42198432003270dc70103520dcc15c4c5d9c360dcc1ba8c5c9c371c0437c82b91c361324579875a9c371c0405682b886b70d6c1ac805286cf0d9c1b280529c331d643aa836715e51e76210879c98bb1bf40298af318b9385e1c382d29b4336844b7860b14113686302861112e1016602c8da098ff016463f4d2d80b234b211ac059046935e602c8d78996701646594cc380b2330a6c0c0591b01001602c800498f7016463d4af380b22bca5f9c05917e5300e02c8c028f1701643c54afd80b22bf25f8c05917e11ece02c87b297df01645f74b1180b22c42127c059049d2f9602c8be4969701645a5400d80b20032005c0590015003e02c800e962f016458b468580b21a12123c059048d19de02c8676959701645654a7d80b229f2532c05914c9297e02c8a5e949f016452748bf80b222fa526c0591499) (q (ReplayFast.packedGroup 6 0x1b7a0b3cba502cd1d163b489c282cf136c55681671f5e2f743a285430a46259416e83191b2a28144e489b5130e276c4a8834f004936565ee8fab1f9e3efc74a897f1b2a2b144a44fcf94623f3c4f34965955a2f74393852112ca28144e489b5130e25b44ed8951069e3f0c012496597ba3eac7e88e9512ca25fc6ca89491f862b127e8cfab17ba2cbc7df8a311f9f3bcc7e74fbf9ba21da47e589ad12f60b7c7df4fcf97ba2364484893b142228c44d589791d1a264c2cf8eab1f9b0b7c68d4fcb869e37427d5cfab13a92d5e6e8899282cf1d1426d8d85152a0c3437886f30e0e1c9c5ab852100823ea433b85731f22059c242840108313ea61b581431f15136e6e28fa90f66136a7e4c2df15893f1639083a90a4205d27aac7410ac6293463d8d7d847e1d5a26dcfa90e82297c26d4aa387523b440ab8b2489b7136c2528dc50e0e3ea43a08f550a2a35f427683bd08e62c445f78aa289b7371431c84db1f5237143198eb51f8a285a79aca4d0aca158c1828a4f04de39941d4838f02e93ad679a8bef183b307475b8eb50ede270c4ca897b19b6289413e8bc09d6b3d944b6898713b63ad44ff4fc79a9e12fa7e2c4db1f52371431989bd145628344c789751d3a1cdc2cf827d0f8a20f4413865f1621379e3b789fc89b737147d48de701073f143a08b11061a331c1b6878f1c46293426d823f1bfa020c1594de79bce3ea27e2c7410d92293470e4083810602c27e1c2df05d6251a7e0ca0d0d3e284a7dfc9d713d200944af469b9dba1a6c5124ec5801a3b127decf0511d13e3e0058f8e9f533ea45c84fbb8ed227f27dcc9fd1f6f1da450e4fb590561f227d9c16107453ec60c080389f5f27f450e8fad8ed2286a084c10914253eae3b489d69f5318cc6e24ef79dee26ba7d3c239047a0e9240cc4fd1032361a7d2c68b0ac61d5277cc2df132135f629b8d7d0a8114c652685310cfe3be2760c0991d8132e665c89e483571a340d585e29f4711dc21e4fa193c229b44ab42f783660bda7cfc99f133225f43bd89469f3b26242cf898a9f370c240d282ba9db70c2476d4f9984de0e7a7cbc04f08be14f27afc4ad1ebd1f662d987d89f2b11442a04f93922e0d3c6f74f918cee1f625c4c73b17113e3e006800f10c93e3618a83a69f171bd415a48e38956238a749c0cf006d37167498dc50eed3b06049880c9b8b3a4c7608a270ede280a44cc55f093e1d043ac875506c631ec22e84531b8a22627c2c59f1f093e2645b85650e823e1e15787589f0b2a0440685d08a17143428589c89dd3261c28689449ccb293413783a09bd304940314c838e6e320a6f3c7411bd2379a72ecdfd1c19394e28b8e5d1ca60f4477447678ece2802729ce5d1efa399474841d183a2394a7c1c13b027a0ad2603c6f5180e3ba25d3cba713a13e064f1876713cd3c261ae83891e120d027bfc75d075205cc53e4f7d8a3a369a731ccad1cc61de210cc74904323924438821b1b613dee14d83449ef30de46e44cb582ca32d27bbc27b0e66167c0cf82df179e12e44254f7584ba0d025c4c27d0f8914f629b8b890a793dce56388269ee31a241b7875c9acf003c6b34f6f86b60e241d244b9907e2c6c25c88309edb00440584f2b861206bc0fd4b9397263caa7b5c49f099d3d8e1bc837f1ec626a27b4c91b0d7a001a7b3c9b104fa260a7b2c9b504fa261a7b1ca4f05fa22b248dc29712352dae26384bf01322daa10cc5c10fb2086400641678e8a00542df816684331acc10c4dd58286014a52bc29d14ae37540054f61823e1502605c74517a2302c218835a9ebf0a7452b46ab8d560f9c2f445d78e1e175a490c28f06be2482684c00b1a1124863a28341067e047c49041dd85ea0a3438783f307de391c35e81dc91c716fc47141c7838e1ab46e04921842a014a405c23312410f2e40583ca9b5f067c6d74f5d87de00ea7adce4705a93d6642d88929eaf033401b4f5589ee102c27842f185da0bc44a24f5386b208dc19f4e4d852a3932733c337086615026d8c29d1b61295e0928a571ae20d042a08e0d028a11442b94a439486018a701c30b1ccd341e0058d0697fb1acc10d8bfc8fb310dc3588e0284db0e24136416d80ae1f640b64bc98d422f226c2c0511b092eb65d6834504ba08827a8c30d11d13d3e255800f024615027a6ccdf14993d2e38384f69e9325a44ef89e11336072474f4f47807600dc277424384e60d6c1214f4596222e427a1c35b06853d063bb8ec18ed63b02773c28d1dcd1e263c48dae9e7f0c341594d638e12358a79ec99f0aaa266279dc28f06ae0c34129c33f04a60e82136c26d07492d3637786fb16993ce61ae875c9e6f26040cf896696eb1da44ff8e0116ea27f279aca131e671dbc4fd4f31934a2784463895683d328f40f44c0b8536302a791c29b1e453cbe52580749e5b11bc23e86da9e570a743814f298ece2892793ca2b12f626b447fc27b11fd3bc677889789e4b0184031805f1dad3c8e10e83468a6b14d41a34217842e0032790c37f133d164e0348592979b1bec5e64f1f893e371423a844f00ce3a9278ec3a1074a0c640ba4f0b9e16279a78dc2b905660c4c0584bcd8e0214fc68c8bcc9e332aec5c64f178182324a042c085006d3c564e089b50aaa26ba741ce83145d3c4e3b489b499b7336c4eb4007806e00e40034f1193be2e3c4aa4f0f93c2) (ReplayFast.packedGroup 6 0x2c4475b865f0f8229bc7908c1d0ede2fec4fd4c1d94262fee5fd8c1c9e4328345fd8f3a9d6b09f424582a11cfa2e441238bef16223adc32f88310f8220945378cbb016e3c841c987091b3a3ad45068f3b904e25d20accf2b0b26346c2ba816502c60564790831917222c441d3823b17f609da790c27d091639f45c88bef1d6e1f1c4188891104a3cec5d3869b1dfa1d8c3b78f209e771c241808d9d18f13cae68d8c1e91bf1dbc4eb40898a7e022446f4d1b917e059c68d8f23863214846c14f1f917e30f268dc8bf0aea30f468d8f158c662ab2789cd6f12bd346e73e8d1b1e2327a4785c9db1e131da44f34d1b9a362544502899f069e231a68dc27d1e12236449d89091462257477989ab0e6e346a784c48b04fa1cc44188769104a3bf64af8b8f13593b8e005800f1dc52fee29080430c7231942cb816302b22fea676c8c719da364a771c00d1119367631c8d9c9d9f33e47c2429f8026005414f4ec388b201e224ac49507ca2f62759c26f03621a92758c85b0f813aae01e8e9f94062a0c74f8772967b121459e4e9f917e289a739c0990aae13026fdc099098107a614d81e894af1d2452b4bad8e862eb23a2c27b0e8921de2c788768e9f1d3c6214de58c5237921b5c36b1bf539963a48f5e94ab182452a469b8d8e1a6a71ac2e11c69327639c8c9c83d329e40f44a57824a295a5d5c5a717552eb61348f0895f739f457d416d8fb23992038c07102d9094e1c482528ea70a3c5d644fd89fa3b8a127c70f049d1d3e3a9874e9c0b01447024dfb809a37ea6b6c28f1ad9394e1c48f3a94873aec52141c78c0e071a121c051048538e63a48f4e9c6f133478f42178536085a713c5a71ce537ce3a38e26993700546f940058e8200125a5cb4b1935301e3808c069bdb127472945318e7e14c26efc26f1e551a6e2f3869a9bb31a2467f4dbd8e7e36f2451c49d114536c62d88dd89b2b181438a4aab8e1e2aaa34ac45f0d292a4e3858a92835716dc0d54d818abe3daa5a6c38d169935d63a48db09a5b1d1c7914c9185ea3b0a51bc70d146d2ef61488e38977301a46ef4b458e862d123ecc2411a591a9618a8bb8839b1a940e68e9e89b719cc3ec403d807a2fbc26d4ba79cfa3a744f189591bda3242551cf111345297e22986928a7b1c1c28c872289b7136c556803d0e822a8c52f803d09b62fc4379871f0e821d543ac8241095612945d38bf50d26296c22e84590a7a019c2008319062e35e2551c03d0e82297c26d8767007a020c2a18ba7007a136c5518cc517792a8e5268b11047608fc2b18a4f062e399455181fc977b3adc7588ae11d661dbc4e889e312b2269c6f68d92974f22fc01e4ae19fa627f255ccb890fb929a63a08fa50d021e2a533c7b9023100f601e870709b61c7428a803c92cb113c0d988c5840607fc13481ea807b00f45c8444f835a360207ec1b306c217841e98e36807b136c01e844f061a2a5407e86f11f521a142b9888388b61772227c4db155a113a3a2c09705c229a2227cb91089e279c4ea8a0509f626ac4c9803d09b628c47468eab1de61d142d986730bba1d9c1e2895d1dfa2ef403947459de61d9c767444f972200f426d8259089e3ee212ccbdd0b6619cc2ee85df078a064c3b387c304b225244d789b51e2a3a544bf899705c22b1212ccbdd04b23c2c7df89da84b337443a28c390ed2267c12c89508f87227413a87b5881a1b7a3a2c9d7132a26b412c895e889f113c2adc7451369113e22789db0ed227a2227c4db007a2f745bd8c3b0916156c22787678a423252227c7691ba2267c4ff895106fe05ec3f58072826f2af413a8317186a1bc43798fd10a6e14ec4628bdb089e0ea42ee81370d09156e5038e87132a28942aa834f0b4e3f1c3e283c5102e220c3bd874d12be197c18c85dd0de21c7a2accaad13550966141834f05c235d2093cf8113d103ae5d389d6817714844aa406f940a1d9c503403d9722049c26d80fd007a0b7418b830106323ebc0378a0513f626d4503898712da267c70088ed06fe2b84633406f998a3eac7e785551b2900f609380fd09b61c9c27c896504b2281446088f5124a27ec4e489b513fa281c530898713b63d941a7859f0916320c3e287b5104a205c3ee8a670ab61564290895115f6025c2c58b5b055225b40c981a1101a09d4101877f017600f43e1806f01d5299e4c38d6f14cd09664b282591f5d259626d8ab884b3136c393812701fa148c78986f30dde1c2429d853717ba2594785852104b22364484893b13aa28445188e8d132625744d58ef30b3e3aac68dc2e11a35259639389650a4209d45ed88c507520e9c09b815d06ee2c9411e81fc9e27136c38f42598aaa3eaa07ec4db152a0c3437986ef0e4e14ec29b8f1304b203f2789cea51f160966714843108a6121421486d50dbe09643624ea5810204d405840fd9f1603f4752815d0745296613c86eb14b20ad20b3c9c31e262702093c54309b62ab40b3812705ba0c3418b83191f5e3f4c5d28d949fa727ec4e48a07130e25b44ff899f1eef181c7bb412789b6049c13a8fd19ea23f542b94f5188be3f42093c4db0e3e1c1c37785430a46049c4b28fae824f136c38f86ef0dea1bcc0b38fa90ae6117c22884570a821b5436f82590d8a019c752812700223d420b3c4db02ce09d418b8fd31fab051409f83a89fa719dc2b98fd188ae))) (q (q (ReplayFast.packedGroup 6 0x2cdc06d8af0860b1c1c182835f070a1c1c182835f0821138e20e841b08aa01e205ac1430169136e1828bfe886f15046e1853a882316342c784e715b62e0a121c4a509e2090c5da80db0a822b740338dc28723106c1dd8c58870b16342c7800d10ed0d7e14a83911a8109360d885de8487129427684f1077a2ed42a04219847a06fa0d1c0d5108505ee7c48c7e816702cc4ed89e902f622fc784417b81662fea084c3a907162d22070cd4f0ef502ce0bd830d0e2204241478357056a1d240598e53166603840d18219068a3c8c7524219987e202a0d1c30d051e0d5c15a8b330e923c8c3198ea5152a0d1437886f30432202a0bdc0b3117e3ebc0d180b3117e03843888109063a090c61e872b1416122c1af8987118224944fd8a0713fe2814570899f0d42227413d84f902f61f0437687c50fd6209442d87e7102e3c8c53b8afb12a2111417080c1171e24c45368c2d049a138c1a88d5e86bf122c3958a0b06be15543b48995135a09ec3e288171e463c4a121cf150165068e05988bf03463eba10cc8bf0e9209d431a8317184a3f4421b8df30a76013433c835902462ff41d48adb0faa05d20d1c0b3117e30f40598f1501c222fc36387110212122c10c898714a223d44fd8a07140a267c2cf827b10621f143e787eb109620f40d1896d1c02067c30382df038e233c0f882c30d560e1403841a3917e09d431a8317184a3f4438f8db51b661bcc43f8df3043a068c33c82428433122c0598f1501c222fc3888109063a0d7c2aa82191ed610442c0899512f626b40cf82df04f62b14791895e8823086427d848b1ba21da47918b0d1339086645f874904ea18d418b8c250e3e3f446d986f10de610dc6f9853b0cf20d64091876904310d7e4c98a1111b23a34791835e816702cc0418b9086bf24ec4d5813712b902ce5c8833901c21c440848b1106ba2c9c6638a4d047639bc0598ae1062e05b41d4838b181e05d2059c0b311be2742059c71102122c9c5888a4d047639bc2a18cc7067203843a4848b06be265450989ad04f602cc16e8317063207a64bd8c2712bd02ce5938b11149a08ec737835d046e35d411f8cc70e920e841d4838b0712038c5a48fc51c92148460786f10de61c9c05981e90822290a1afc58106be0c643b7898f134e33b44ac435f86ba282c1d083a906f20e2c0ba876f142e287c39988d1120224cc4c7858106be09ec6078fcd12e90d7e3b789a686732fbc5c8413784f6122c0258825163638d2070c71102121d24123813716660d5c18681ad036a10c431389411a0a1bc472980e10ea60d7c092868316a2177436a83d500c61b12070c1b5035a136c691867306721d9c3e1876910fe03846b347c390e2038410c47679102038465141378862091c38881090f8604dc61e8d050c4e122c46989fd130e27fc502896d1c02267c13d817b05be1fac03a80c10ece2542469cd0511a63edc68288d30916189c4908dd10ed209ec512897b02f60b7c0e487eb00ea03043b3895e826f189c1238c250ece04da490cd051241234e245872b1436264c7468a23135609ec2d387c91056012c7a747c39a0a189c12385b309b6348c3398bfd0bbe1f0c4698f231d820f4c1ad8d751816375452b8ee315da22326eacd6715da21fa52bc48b0b6619cc2ef819314ae15543b4899512f6257c13d8fc89817328c4408aed8716302a3e1c6270f85295e4d589218ed226b2218c24717210ce61ea833912410cc62458aec81c30494256828f0e92019c21880e1056235d4618833081c30494256808d01c2295a218c09d01960232198c125095a0a3c3a48df31cca150419884311baa0ad2760c6830d21292602681b514910d7e1af874900a6047c3a94e9f8c5e0c441b04b038c5a2c0a6b8cd710441374e384829505a5348e313816697071c2414a8b8298ff1d247a68754887310e471c4c1d9d820a8a21bc749086e3d847c84b2f9c520ea22adc7310e6e28c2084c1091d3d059e2d98d22821305640b38c1d1f5e05646e98167183a167401e859f0b4e04245088a2317220c3463f410982b2059c60e8b910ab63c540ac81671ba6167c18686e90dce00f429181090c4e250461286ef1de62cbc4ed4ef3861a189c39384f9007a15d4791899d0ed2267c4a88e0112da0dfc1728b8f172a0b0a4cec9ad12f6257c77e81c905ca03044ce4c7f8ce6136c31385dd0b2e0f6c0b28e2918fd374e0b38c1d130e3bcc6e9899282cf3c7c0418b910106059c78a80831e22020c01e8f310aea122c7af86331e6200f418685751e753dae3b48a129ebf281451889ab09f61cdc75a8f4f9e46257279dc48b0e4e13e479187311e9e1da479d4f4f935a3ad44af4f3b933e3ad44a84f31987a020e1238bef01053cae29089529e3f261c7518ef3917e2d5a567c311159d3ad61418fb5171d05660ac8e9e9bc70c5c6f14eab8c5a096612c871c9a371a7c3b142598e2e1c9a0acceab02b230747d78c1d02ce1b9c2cf85a7172215d445f8f1f1e463c4445f82a11cfa346c68286271d6a0964518895d13563bcc5c78f21972a01ca75aca23069e3cc2612c31704ea311c2cb81651849346e0848a10983b091c5f78a0a82b305644fe8a1d1f5a22fc3b78a1682b33aac68d815917f727a44ed876f13c5056668d8159137a26d43b789c282b33cac24585931a3615d4150827d02b23ad45c8824717de) (ReplayFast.packedGroup 6 0xe82405cb4907491f0e3f580748e4714746ae46bb8d0a39da2f9c6311c3d0ba678082e91289164e18a8c548b1f0fc41e1458d8b7616f403045738c4a07f22b7c2df135112562d484948a8309c40d782028a770c3c1b045358b7616f402f453382e22f2a298ca21141e199451643bd83b217e2112c3bd121d06ee11281ba89cf147c24f8da701560c4c72e851f06263afc3914005800a3602214c49f0abe22643ac8005190e13521fdc51b0c721c721c2c62d15310ce635d8c8886671c14522425f88e60ef43a7416d95d623a2080c9b1135e3a544cb804b129100f63a48007007a05b42dd85bd0b720404091816504bd040600383330c362ab400383330c3605b42de86fd007a1c146268a950e3e1c7419c83850b1a139c08043858b2e164c0f28e12867316f42dd8e3f16a600e454340f78b621bf438283f70a2a0e44279872301ee0102199c00702da00f4199858d0672002c1c488e2867316f42dd88d68667001c0b685b90b7a16ec01e859316a62e44588835d185e35d212dca5b1b5505b601e85750e92001c382816d0c360e1454a825b0b1e0ccc3808aad0e3e30c418c834908620fec19c8dd0866700f412d800702da186c2c78c2502ca048c03287490e0a28f419986af1a5a2f82199c0070e9205b412d8065007a163c09181650c36309451e83330e0a249c12f43fb91a2275219ccc3b0ed2276c4cf88c712a1097e032805f053a097a199c61b0e0a00540f283f10bf5096e003816d0c361c1401e83470e9e0fdc2cb4231846208820b6c03d02da001c0b288e282db0ce40038621007a1d240038705068e3b5c08f825b02da1c0429a416d800e1d240b680070e0a00f41a3811f1dae096c2b78332868f11e423e85f48677188408f43338b2e39443a7425f9ae20d1a12dc25b04be17da0bdc98913ba26840398952824b1f0c4e8410993ae3c4c4f440df999e284a01ec749000e037c1c2803d0dfa16f42dc8109024a36d40bd85411b0a01a4214833a82f71d2409283331b6900f600380df0c361c140bd8b0b007a019c35a88b8873717cc36c433793aa084650284fb13cd05ee00380df0c361d24382817b007a1ad423985f50a820fec6f4403d81be00f400387050c360e2c08f40df8e92001c06f806904221bf42dd85bd0b72018c0928db50a82114419b8d85067715cc11081451ae90cde06f874904221bf400385bd0b76018c09285411b6a11442dc806906ce35d46178f4484232e4419b829b000e1c147128b270a660a6c3a48563149a0d9c1088344866f001c382803d01be2e4475d874906763894733806281bf037c5c843339f2a232a0bdc4ab095a21c208fc74f164a29d42fb40df807a001c06f85bb0b7a0e2c1c48d671c92002c6c540df800e188401e800701be1d2414d8a79023e05ec38285f707162c920bdc2650d81047e14d8749066614c410e875b068a047c45b40df8e0a0cec06f84ab02f63c9206fc7050676037c3a48e25147a0cdc2a08bef1e4a0ef4405826504c233d219dc4ad053a389206fc7490e0a21c42558e250a760cdc2b2854106760ef443b403d8e92001c38289210c360e1473280df094a22cc3c6803d02db0a6c53c40df92420e1473280070c361d24382810901be1ad453f85f507f611b403181890dba0e6438f41098b7616f408440df870a3994003861b0e921c1401e829b161600340918341155a1c7c18c839b01bd00f61c28e65000e186c382803d10e212ac29d8d8502da0fc43a74871807200ec2fd453b8e9214dc29d81230e9e0ef401d403d9cca1d2401e88710d5e19dc5c388f1023e3abc568493187ea37e2490c00711c72e4446fcaef0609234e041895091a33a344f389ab12ba231c4c948b38b7616f406d487f931209ec4d048719cca00f4436800f001a00ec43848778bf617d413186c090e3390c5f5484387e2326a405c6c111651f0e34e89ce8ecf338c503433b916e0cea3a7c5fb16ee17d2239c47708e617d218dc63906362e2a2b7c7490add1af62d3864c8cf3122c025456f853a2c6221cc23f037910c64eb89e9135a2654463895e816704ec1d44089944a3c9c4ca408384f624c201ec03d02463994696805e807b01940338438800f02cc5d28b91086202cc5d28515000e15bc75b803d0b1e15d438384a51622020c6638a9d153e1c846f1871d0cbe02245708bdd18be0b743008a4d0fb2307c11d83a506f219e450e8a2b12f6265451289ad1426209c5458a548cf3282c76e876f0ec6263c5068975111e067c25c443181662e9421840898e821d641b78a5f011115be0598bef0add001e00380b28adf2e945c842439e462e42080c749053a0494005808d08220504080410990e23b5444040db807600dc27b4007974a2e4408480070e9202cc38384a517de091c1828a9d17260e2c1c4851501b63bb41214433942e1dbc50e43f985c22e7a084c0b30e0e31340848b9082db1d2403380650246017c71c822108a23d0a084c31716220d745938a9d149a05b41378108800f0e1c0038295060202cc6868dd30e92129451e818b03ce095412d834717b60e9a182c74f164d001e059870706022c1406c83870d7a374c14a8d0d0e921294182835f12362b6c003843307f2150429b811f1e6a15cc22b845b08be11fc471856f04ea18d436f458184d613c60eb820088233dd41a2438598fe330c2b28a7c81b7)) (q (ReplayFast.packedGroup 6 0x2c9407d40e389de0fbc7a34039981e032c01b8043062a041c04e84710ee20c54021827509060804352841d03020fb401c40cd8196010c06684e918c9033601b859302e2010c18a8107013a165c0778f5d00860c5401b859302e203bc2cb80cd01c503be0d281d10019038e0658043062a00dc083809d01560f0401c8881152624f407186370c721762071c96518b103362cb84a709e61c1c6e285948197010c18a8037020e027405583a701ea00a41b6859302e2032c1f6800f04d203343ea82611159033601b8043062a041c04e80ab074e03d4014859302e20fb40078269019a2c9418d80db9e82289c5418a02819b00dc2c98043062a041c04e80ab074e03d4014817107da003c134836d01f5032e0218315006e041c04e80ab074e03d4014836d0196014c0d78ddf04de3a64352862503d6098407d40cb879e106c20b8637090235847618457055900de18a804301e6036c31c8dc5019a37b406780d501a60e9c071836d01ea00dc1f784a70196301c6fb88bd05661bc407881af03f2014c1cf83cf01de0b3c20b40cb81e6032c06d86391b8a03346f683a701c6033c07a803707de034c06a80430b2a01a423781eb082e377c1e780528217117c2b640ef819a034c06780db0c72371407983a70252035418a804301de0eec134826103f6377c0d28053006e0f3c21783ef02160f0a1ddcc1707260fcc1ab828f0e8e0d1410a821d00a600dc1e78c5281df034c06a80cf062a129c01b81a503a203bc1c943a7862a029c0b98c36859f103c1e1844d08d610fa085c0cd094e0fbc06980d501b618e46e280f300861bc41dd88c7082e11bc2ca40e389d2036a066c043062a03cc06d80e3019a0a3408583a7014e03c4274836d01ea3b9c78281af03f2014c1cf83cf059e391c1f68c5289d318e4238c6370ee10e9e07180db0c7218dc6488770821703cc18a80ab1c16134c76d845b1ef9038e06d86390c6e03cc18a8043074e042c07180f105262b821d3c0db0c7218dc18a817102c21dc41c8c36d07450ab63ad86f70df20f0a0ffc1d7163213020ebc48d0916276207ac1a505220db474040db819603cc18a804301b6019c06980d102e2259448c80f5002a31d207ac0db01e60c540b88c370086032c06888c502c20ac41d140db81e60c5402180f515ba2b8c55b80db182e0fcc1f68b6903fd036e0798ae315ba032c18a804304d21a9410081a503ae2b4406783ef09d213ac06d40f5819603cc18a80430156027405380f1055a3c1407a841b07da0fbc60b80e304d213c2156c015034a113c44d800d03fe0fcc62c40f59e0a0f3c714805304de2bb2065c0f3062a010c3128dcf1726032c60b83f515c6107420d80ab013a3c1423883d307222cc459580e28197189418a80431b9e03cc065816102e2017c61b83f1014e107420d84551c523e6402940f3862a010c29082ad0c4a373c079806715d60db471483a7171503ce0218315055a18945c980f315ba03d460b83f5158e38a459782bb03ee17ec37f8eda958f0ab43128043074e2b1a5c9c1d904d208025c5c0cb00be0fc420c8b87890a1dc2575c0f3055a189456e83150086373c07a82bb15d6305c065816100be38fc1cf83f1170707dc2fd4ac787ea120420c43a781e60ab431283150086373c07a8521079e00dc1498ac7019a22f415a862506ae2e0c10081d9074d2e0e13a8770961b27cc500881f13c50ab618a80f30a420ab415d853386da1dca156c3150a4203cc28b8b8717061dcc71488bd19220a4c07181610a6607e41568b0c970f1bfc5a94b838a421dcc0d28b83006e145c079831500860db445e8c910e02038c0b0853303f20ab47344b8381e6148418a8b6985262d4e45e87729633271c2a289f6961b145c0d281b301e603d428e8315008638a45768275161a10641f080131f66038a586c51700f2019c58680e305263b6a586c28d1db52bb65758201073e0b340f54aeb80d201941348201164a0e7a571c315008630dc20e841b02e61154452ce291cbe014a156c31500860ab406783f307de034c01b88a5182d0ab656e831500860ab410086a503022b8c5688b4f019a075c60b83ed03fd2b460f5806900ca2b42571c293051a07ac03280e2855b2b7418a804315c62bac149828d0522231407182ad02c205c41d14aeb84ea0c5457041ff806e038c0d281d303fd2b8645e8770874f0e4c1d34add862a1bd445e8c0f0ee52b46200801301c52b1e065817118252a6637d86f717d2076c6204a8b8b62185c2ee4a798c5a146c6ff47b58f6a177253bc48d13f1297e1b6875694af1c9c38bc311132a1c5c38e40fd8c720c4407e4a518f6638840034a45838217e2521c5b10c320c3c1b086f50e9d28f611d8241074926760da85de924f003c762486f801e002c006886e8f0f20c43c382c2924305c47c6490f89f22e5a478ced91e3523be2d886130be9142e285894b0a0e2542471cabb1636307425f48d78d4a06040f548d18466088238dc1b3061e0aca2bfc3e70afd00ce6398ac716d100be019802f0e3623ba2bfc57f1a5122ce44b800b001e00346f78f8f122e122c459886e918f004c46348cb935e141c4da48c787de37da2c1c5831b3122e639d85a117b11eae30a85b10e9d0dde01787aa827b0e841d3835b1c52090409e8376916716845c443bd8c4a0ef244cc9c91702276a07dc3a501f6) (ReplayFast.packedGroup 6 0x26184800900b21174229845f03b201841b682b3034a04f2030c00900b2117422f81d915820c2403081d5034a16f40c881f30d1e194c6ee877083e7187c13a81fc83b3029425184d4827b017c2dd84a10b1d018e3828ae480c3018c02fc05f00c1018e00484a100b2117422985bb0b1d01661848c631c5207ca004c6ff0dea0a44149862510e20f4431286f505260a4437f88710e020164031862500122b0434782750dea0a4c14886ff10e21c041848e290b1e04f412f40638c4a002437a829305221bfc43886fb0e020c2453283d115820764349823f00c5076622f833880c71a4c13781fd03b20fc42c785f508e61b02030c06300c2002a19cc6fb0f1d04f61d481570279002600482910dea1c0405285b910e20f441f8858f0ca217d202cc4530b1d00262dc86250d0a1a4437a83390012352402c469186120ad476d87d908ba1352342c6f30e02128c2508f03034a21c202cc3091bfa39d476d86970d5e236a004c3091bfa016458b88bd1f361c04149800907a21352311c6230ee50d6e1ad838b0749188e3bb861b8d5e187c33a8da28a7b0c6429e45fd8cbe19ac6218a308bd7336c4f4810914c63bf22ecc6b70d6a002a2d5c3f518ad14162828bb08ae31bbc37c8cf68a930be468642b185621d722a0ce0d1ef9039e5e78a5d01cd14ee18780430c6206cc29d844f12ca2c8437a829307a621c226dc70909b50e4618583908a6b16145e4438594f20e12278c5b30cf61cfc3aa85dd09df116c3c544eb92b2303c4ba44e389d6138c1868d9a89932c5c2648e1a89d71bbc58e44e389c602b42758b1700a61d6c22e84ce89d70c346be82b289c713447028b168687133c268845d0bf902061b187430eb202041a182518abe00f2040c3630e861d5c3ac845f04a20a3c008849517e6014c6b680811c091256026814311e50d0e1b187430eae1d6422f8251051e2ad411b8b1700a623c40a1818311e5094614783630e861d5c3ac8a9b15e61a3409c8ed9035a1d4a117c73f14bd08063088dae83af0a9c151812f045e0942073c2e7039224e201dc6e904fe0a043c080310f521ab42f540298e72219a00bc67b0b663482007c59f16fd002e0058342801b15142468ac48017003c006800b005213ac00b40358f9e212c0f886cd1b8100ae40d8d7680532b6c007800d001600d401d802b122e392401481d6807718d4566402b8056392401d803d12460034007800b111a3c544438f231ace165443585450046225c28a8f4680773c544438d0905be0034007800b007600d4035870510d207243198f230a36106c53c886b078a21940cf860701ce342a035c51b162500ae78a88871a123924271800d001e002c430837f005601ac2778c81112e21ac03980c10fe220ac411883b117e075e65187691acd01ae78a8887001e002c006886106fe0b7c13d82a10dde1c145328869194607247c982c30fd62c6c54288ed054a064c7c7808f1a6d00ae724800f0016003443087371e2a221c1bf8d0905be09ec271806b0056223410087050e0e21a400388970392248c0eb8585058613c424a87eb157620bc6418e6b19f2149c2cf85ab088a3212100c00d001e002c44688611e2a221c68482df04f60a8401d85410402186c65888650e3e067c18c886b0a6a2e7c45987dc8a830034007800b111a3c544438e4906fe342416f827b054221a400381c912460b0c24687eb190616742cf85a71f1e21bc31386730e3a177c6ab87b489df14442774535982e2b6c54344f1800e248c006800f001622342a28d6689c7138c43584eb124e3c8c1a144e38016003400784f90686138c27888970a06359a278c70709df127459b44eb9c921dbc6b344e994f22382271c00d001e002c44684e3112e13ec6b344e589760a9a271c00f09f2002c00683430e0e2cdc25285951e8d120618687268687359c724876d1a0d0cf61a186fb067911be4eb8555146111ae146836082c71c2c27581630e9d11563b7895e887b37c42fd43ef95ce33ac0698e4487db108c351864a879f12841eb84d50fb2178a1e0c04d0ae10eee518857b13ed0ed62de85350b1a018c70843a78a9228c20b6c8e900fe05b21cfc03d02050e6e4ed848b13910b3e16781d713890c6e6338ee505910b3e0eb87d2855b1c1430d8a9484031c1447786b50f5507ee399873513e107ce77d805283d71c1c1fd41d18182140c40f41bd836a014a0d7c6811ced039e13d883d108e292c39287e700ea07cc07382a68283272c4f6854513f5040e4e389f7140a15144ea40fb8b5e20c207ac7050c461c7a079c9c31362265c4da897f09ca2522077c4730879038e2d88b31146e0e3c53a40cd80a62bcc348403980860c545c982751ce21a9456d8171007208f41d44039808600dc13a83151ce21a940ea803902e2014c49083a902c205040814039809e014424281bd07b61a141cd8418806f033401b80390a42036a01bc36d006e00e428e831504ea18dc45f8a7d1efe22ec22b856c819b00e42908772806f00dc18a80a702e6304a065c3150086235c1004039806e0c540218107074e164c04e81710196033401c80ef01c603cc07a80f3007200dc2c9817100860c5408380ab0c4a290c5c9800f18b103d627483b50836138c22a854100a503ce06584e9006e164c0218315020e027401c817101de00ec1f8800f178e09a446282010562))))) (q (q (q (ReplayFast.packedGroup 6 0xd1411083a9002a1c641f0841480ff00bc3448b17149a02c433a8a7d00fe08f22d4c5a912a91e2e39986a10ec63d6435e423d805e1a2458b8a4d0e0e0b3c058867518d21c1450587090dea29f40a181390fb2150c241823d0862125418982b5002a010438c8401083510c638382cf18d21c2438286f507320d042088062881b1c144c5827b1a550e665058eb717ba1f1c3e48891159220ac7918eb71cfa3e7c0808aa31e1e1ddc188c37f1da508f62a18433181e03d475b8e7d032a2f743e387c911222b244158f9f02022a8c1bf8ed31e1d065618882b480ff1c1c1678c690e0a282c38486f5027e04e43ec8543078a2a3c2418015092a0e94791807f1cfa0d145ee8eb7081a3f1c435402f8eaa1d5c017845b149d00be11e87550eae1e2c2218f510ac6159c22b8a5f0daa1a6438382cf18d21c241a485430162310c1cc82750e4e0654635802e832b3c8c218402f89f21c245ee87070e0a00bc4c589cd13be34ac504892b11f625c44dc82df19b20dfc4718dc6805f1c24017898912de26dc4d082df03920dfc7668c66805f13e43848bdd0e0e167c3e487c510622b2441587dd111e1d8c77b8fc7005e00841e3886f130625a448f89b113360b7c65b8cf9032921be27c8d2907c63c8c6bc478b949e1d5a277c97d134223944b1423d8eaa1d5c527871f07323d42058c6270d0208f405886f10dee1c7c1cc875681631a0431385dd09961bbc058871c899713bc3aa40b189f208f431386810bbe064c2ee83c514d213c439486ef0e86250438f82dd06020c641cc8bdd0eba150c2658515016231a4167840d10d63f1c3c5898d0b4e262a435c9af138a266474d8eb48f172b14025899e881b252c4ab89550b4e3f1a11ec6810c4e1b7c11e8b510f161bbc3da871c847b1a0431386df0de21bdc38e87550eae3d440a28053081a08f45ef425584c6095436b48698c523b02433c28d05aa2c1c0aa83f08bef117c3ec85f690cb25b43b6897a887b10f42fa467d906a2172085c75902161d5a328c3750ca108be1b68be5045e2fcc33f867c8b0303041728bbf171d15ce2b9858081670db453e86890da202cc48544058cea08ba11cc75519321d5a058c6270e0a16c45fb8a8b1512103420287b50daa17ec05882390be206da430c04d0ad921462db81b6852716c45db429185220a4c02f40a7814e0be415a40a18142017a41dc68d13391fc637887b4837b06f415947e9972a0742189c3131c5509de1d183a904ae09da33ec143061a3ea4567890a8b031cfc2d9867b15361d540a28053047a34ba2b9c73f0cfa1d5400bca5b08b6005a21cc62d0199102641a87fe853b0a7402f426b83b6187c5f484f502c2310472285bd03b6187c2fc8e13001609ac2c08573081210e436c46b385de0b845178d9f135917c600a80111f6217c42ef46b18d621acc00547ab940e1364258824713f2151427d85770fd20dc41b7862d0f561bc406647e99536289412389f90aee13ec2a284d9091a12c431680f50f562ab44bd86f10dde1c144d68de5143a28ac52a885110563bf43e9c31916051eae3168cdd152a2ab43bbc5eb13291d6e5098a1d135a25ec392c2df04f6209c3f48a6a8e2f0a3c1a246cd8ed225b235bc2831af6319a356c9eb0ed227e2254c6b9189d129e25484a700bd1a9617e8b048d2f147c64a46918a8a27e207ac63901ea265434889d70a360962348c31709621a4401e8a508d2312c456f863901ea26543488a0713f231a42a2871f0e12303c2f540f58c720c440408adf138627a407a8c0f15a61c9c38f8a1d12be26b427c851b0de2336c00380fd18d231f4509859f1d691a4631c84f91d0e1c5c56f4685907e2aec767465197ea1d5a025c98713b625446b78a63009511562d3827b0e720382219c03d0ad60c5c1ae8c4308be15b409f83a904ea10cc4fc89eb0ede27ca219c03d0ad602046008aef1886117c1ae8e2f06f20e1c18b856d027e0ea413a8433091a11545038a010f4e261c4cf869f04f619443b18891111e1f1c014859f13fe2a6c4fd4651862e194222ac03d062e1154328cadf18d1115660084550a12039401e85430ad602045778c4308be0d747178379070e0c5c2b6813f075209d42198685112219444ca8adf0bd5194624687350ca21d8c3b7859f19e2269c13d80e08d0b206c6bb8ea288ab00f42b58c4308be0d7418b856d027e0ea413a8c0f08aa2562328c7350ec63f0454d8edc886710cc4fe45618ac2001a2fbc3411ea604e402945f386ba2c9c62183050cfa38ba051c0a300bd16a600389cd13de008c2a18b271cf1142e1ae8b6487f309ec1fc447392ce272c4e6859f0c0e174a1f8cf8302e90d863a3821d1ef50ce62d48ca084bb128c250805f0dfa0f742f941df8b7a077c62d85f683fb39ec0b18eee83f3257c34e895683ef142c77a41d98b62185c08f41a5847e06e208fc3470e9d02c60fc8b8280ff37ac12e80638716002a004c03706da0c240048293117a0acc050807f047e06cc45b8a7d00a6393c711845f0f1e2c9c37b862500c602c41d0826903ee17dc53f86c08163055c768811e80c70ea41d181f71ab217da004c06306da0c240048d8d0f1e117c452813f0b32036a004c36d001202c4720813b196606942cc861917e906961b6830919661e3c37b86fb1b1a0d840588bf51f06166209ec4ad0956017a030c3f709ed) (q (ReplayFast.packedGroup 6 0x28ac4f18735092620c43f5884b05870b0c3af8dc086270c644c78b0916062e44166c22f1c450a7e3a1829f06ca0abc58b8754853f1d642b48bf284bf09ec0cf8cd684b71c146dc40cf819e38fa127c3ff071e17ec08f82cd049d090628d8720844b27f46728a068447146c44e421992a20b844cf4191800e03ce3828c4c81df2bbc00340e9972202c607480b10ac629342a1802f04b6001c01e8251048e2c44527823b15de077c180830d17ba03bc2ce819119a22f74079419193a228044ac898f01c2334474e40ef816203a42b18a4f149a2c4411d81df06020b74017825b000e2bbc11f8237048e150c382803d0e82094410c8bdd0e06122425584ad07c20d1c02f8191038203bc50f89bd141a16841c540ef81de0d1a10cc0b101d2158c5278a4d162208ec0ef830104b6001c2b28705007a1d04380829f043228f4768833b196a057421b421998be2f6c5a48067086d077e1d483a102ae2d22058c0e9016103ce0798cdb068d03ce3b7839b01df1dbc4c389fb12da2f044ff40e984b632fc00340b1816212b412d80070e822c44577875917e201045278a5b08ba116468c8ba115de24c42cb40b184b6001c310802f04b6001c38282410e8203bc01e824716222fd45e687030956017c2448759149e24a41b78aef0f1e08641a48251155a1c7c38e81df17ba0b7427c82230322070412f887707c603cc1a380b1044a0c6c08685390aea0c4c5ec807f0b42037a058c0e906fe1d844d0899b016238ca1a3ca25132a28ac5098bc112f50c6e5ee83290ff61f843f6831b09dd097e03383471f2d09062dd85bd00bd08964cd8ccd0d6e26c2077c7410eaa00bc12d80070e0a1d0422980ef0c2a1a4c120875881df097c11283b501dd097e23b86c11f4601942c6825e84b71ecc3a0800484a31ca436d872b1d6e0016128803d000a1d6428f836704b610a2370c9e112ae1fa47d04415882a2c5c3468cde8db707ec512873913f11a4650389d713f2257c23f89ac8bf32574502877b13a912564cf896d13fe23fc500447f84f60032239c69113ad11564ab8f0d12a911064d689d713f2257c0ca8a25132a151422a44319aee12346a744158e863862206c95513de27f46a1898a83ab0754549439d88461e721cccc03143e1dbc4ff402f8c6600ba1cac27d0f910e2e1bf86b686b731bc293423d81160ea2068c00b01a20e3c63c420593de12344e6418d80a201342b68f70828337d4269410193d2124c4fc40e99dee275a05dc39d02e21ac436d40b18dce33342d0807e805f00bc377871d0a3600bc377871d0a4200bc377871f061a00bc377871d0a2a13e438f82dd0e7e1d0c3a08729016230d40748e09132a284c503840712be25ec05d89d681d331a416782dd06022f740c687c9159220ac080814101d2260c4e289d913b635dc4a640e997ba1f243db80e90f8a1f74418888f10562b2403f84e11a8a241c10289451296251c4a1891112a2066c65b858306fe31cc3cd88a70ec508165b3897d133e35dc4cc414193f626244e5814113b906361678ccd082a01fc2d089fb139605064d089530282364a03fc9a5137625cc2c08956805f00bc53e807f1629042603380650d8902ee0cf800c811b023402f407f80fe09d4058802f0cea1a245268ba5162e01fc36986cf14fa050c09c87d90d0e197c11e8aad01760c3448540bb98d20b3c2a1820501761c7408483988177063450582cf06b626544fc8a250e7202ea1adca0b059e07ec418884b017626244c68961131625f43038bce817702ec4fd89cb01c23caa05dc7c114de02ec79b847281771f2456487c114de35bc1ad882701750d6e2908942831b27a44c189c512d227744ef899b1eee2782084ca0b0b2231a416785430dea08d42088345072a0e2c11087270016005427c844108fe14841f1810903f62f640c6420584f22f7443f831d06820d141bc8395040a1c7c393840d0a4204243c588cd125e26944c689ff13c2255c09b89ce847b02c401786750d1229345d28b1700fe1b3c2a18b85055a243c16e870518d20b3c180839506320c145ee823d031a0f841ad8a13140e07a44eb43e1860225f44d0899f199626941f0899886b72f741ad8b8f104a20b455d88310fe610546b78ef70f0d1056679898886b725244a9895706fe168445c86b707c629120c6c983138a276c4a68ccd01c105ee2fc85f50316079203fc07f189a05ea036c13900da0d040c6822082f700bc0bd807f152a2ab41ad43b98e4a25aa1adc6750162282c38e8689162e29f409f8a4d0fb2150c343865f0a2a14841678c69021201041cc81fb074a3dbc1ad83790016120c36e869908f6372420c82791b5a2a3c1dc8e24821326544bd8a13143a3dcc0844407938609f44ca417b955a05ea0f4c1e913290c4e1898dc882f701fc54a871f05ba1c740178a7d027e1a2458b8a4d016219d43ec8543197e0e9428a817a87c31684070417b89f205ec36e840718ae17e42de8e5882f70b3c1bc86990bb231a41c58bdd047a1ddc3b18dc91122206c3f68f9f02f616847d043138dc22a5c666423d936626ec39e89f0832b29dc4eb407f805e29f40a18689162e02c43ec86870dea01fc11e849506260ad40ca801500821c641f08d7e847b01fc36e802f0d122c5c5268707059e02c433a8c690e121c1437a8a7d027e04e43ec85430d0e10c41cc806908f6) (ReplayFast.packedGroup 6 0x37428a87071639037606e8f2301ed03761868a13143a167c4bd860712be03744d682e503920f3c28d8d8301ef28ac044822f01ed0f3e4f480c1140e140c1868a1d13ae336c00384730bda31a426e8b1f06e72aec4188eb514b20d5c2ad40dd861a1c2414680dd1ac62be41b9891502d90376186838f079e376c06e43cf851a1c2418682d71b2224541b9c51b1639037606e84fa835702ac0d542fb868e212a15cc2b9135905760ae80108577196432d847708750ae613d87c483f312544fe412589563d2207bce851461022604480f71721040631683dd0c2a03fc28940f793ae03dc50e8a2b144a03d44bd812513d21c1c5878b1d0201049605880f513f2124c28d8125132a2c741b686f509c5049628d8a2504a22a7c7934101932a28744eb89e9161e127454f89ad14aa212c1a38385142503de02d89d681d30c341b683a10752055c1cb8174811312c450380f701d206542398b91155a26b4044870515de2a5438f899505ba0c6413d81e90202284a044c195143a03d44d68a2514560944044897a82031eac66889e881ef03dc0588eb881ef28943168a2b140e12c412881950eea28c431c897b01ee26b43108a1d0113022477080810ab503de38484b1140e11cc0ca8a13145619843108a1d01ee265417d8b09079d03de4bd8a13140e209c4228ac90ef62c244af407f83f201cc4f4876700fe1dd406fc07301ee049406f40f7816228c206fc1f900e6040415d837301ee1c1403f80730572094451289ad01ea037c4bd85a10cc2183c12f8a9513290dce07b870500e60ae434c8db106e61eac4eb45db9a523c6441243738a3637841ee812903022c8215dc073146107e666880f780fe01cc15d407f945601ce15c8edd0e0a01fc2568e8b145202c42ed8125134e07e407b89e30182161424984e1105a1fcc38f8a9505ba33bc6498073137a0de446f40f7957e0dcc76e82b90d3203dc595437385722aca0fccedd0e0a0ae45a0412585722ab203fc69d06e602c42ed869d1dba1c1415c871f152a2ab438e8aef063233bc27c81f90bc6049403f8cd113c101fe24689a50b0a008c03f8543164d178e15c8aad134a3b743828a9519de09ec38e84f90e3e0c6416e8aef0162176c559876718d22784370849306f20c1403f45db93e61a744f8446d895a27cc500846d13c5163e25689f31402278c4c7846d934e3c840e8441b930a25144be83d783a22e5453643cf851a219c12b838f07e10dce7948a2285771a6c50e42b98c423b74515869b0c42287215bc5c50e223184302862314390ac630580291785095e1b68257056506ae0d581b515fa134c15a83d7052106ae15b81ab057501e61ee862d0a36107c20d846d00f106ae37f83cf0521017e02f80ad962e0dcc0d5405f8b1a017c57980ad06ea13542ed83d70b1d017e3f482b900be0ac42f1405f8b6e017a3f4c58d09aa0ae61ef8c7b0eb906ae2b48b1715e606d40d582b90dfe0a441eb85e283572c5c0da856915e613342f181ab00bd1e76028868b16bd07663858ae70a2e034c0ec8eee8f1700f42ad478794ba29aa3bbc9f3095a35dc4c7475f892636a2395cfc3128a0b944be47198ed2267a362c2f910510a16241800a810b1ad4042411f8dae311436240fb850a03ea067c70b0e3239ec27680d3019e047a38cc70b0dfa28ec25346d98bb21b62373c9fb0cca27fa1c6c38d071e002a371c28d1eb51b6e3878e4709d507fe55d81fe82b70a0c1738368810b187424186d48027004c0ad8010802702140ad80128d8309c454846958e7e2992349cc4105a519ce30f8da280f30f747618079167e179402888508c2b1444604405f8b6a017a240c6330901180e1868e228ab7270c4da876f0ed2156c4e04597833215cc6b2458f85220ae22c6cc5d035a04a2225c44b097d038e0718db68b0f02dc40f457f8502024c15345738dc61b9c37584b88ab700bc4de45498df21bdc1e9858e8a830bf454c453982521c0a166c02f059907fe25881fe806b180c01a45358b4e14d2188c7330621147e0178f6289f70a447de40e78c16039a1f6c5a707d913be27d857e852f243c51941a3852e068a053c28d014d13ae146854889cf1c447a044a3948e029214ccbef016104a62508298814b0a5c094405f814a017a08ec11d00bd0486090805e81af035c02f409f813e017a04ec09d00bd0a66251805e82530a6402f4013802604a2008c0110251037600880dc818b161c0628aa0895b0b0c4ac44ab93be18244b4446f9cf2273222eca31138226ac4f389790b02257212bc3a904ae0e8a229c46f140d10de2aa877a885319ec3398b90882b1c3c7b4429d8ab62dec4e0429b85360a721f0c3870e860d74593838b0ead0ed61b6878f0eae050c7aa823f116e117c34a856c8717117c1d183a1027e08ec02943698c2228fa1b3c36d00121d5a1b2c6f10dfe0b5c0c58d9084af095c71d433b84a2087c2b943138e861052161ccbf062627cc00382c3060e269a161c31313e632fc003831909d2283419d898f142e127c29080e5058613ac1a3c27b0b3e0b7c3038ca885870c4c4f98cbf000e0cec4c7827b063213a45068a2b142e03943f5884b09d6072416f860705850cee24f83190a82139c05583691f150c6e0e482df0c0e351a189ccbf142e0c645818a0d0b3e0c4c29087270c0236244d380e509d60b7c0e4827b153a))) (q (ReplayFast.packedGroup 6 0x15bc5278485005e0d744df827d0692300c4e9867516b60aa44ad808f0a2e02ec082414b83d200bc4df87370c0e067c2f3827d13a62354363874b09b2122c65c81590f8a320c3fd8441107a1f74412884b0b0a052c2e98cfb16b60aa40e386ab0ce212ec049822919760c9c0a68376829707a40e485850e6a1234303827b05be067c12f87c910621f14564882b106a1f3c3f587dd0cf20c6c0f8893905460a9c016822b025e12f40a5444d8c6e368a224c02f0b3e168450c8a21088b187412c444193e600bc4fa403f989a280200dc1e9003634d401f443786ba312a1e6c4a703b30fdc0ec43b384ba33f21d3c275074d0ace31881b305661bfc4548290874f0c543ea435786ba1bbc37a8b270bee1d5a14fc11d00a5074e13781d31dfd07a60f4829e869f0a5470b4307851a0db474b42e387a2133a14fc93f053e24da15ccfa7036d0a7e3b6892483d324941d9893b005e07a449941338c221c52009c1330025096e228865a84b316e4357873f0cea195c36a844d149e312a0f4c76f127d05f63b7808881fb0f4426940f58b722a9a04aca070a0e275a044c0950112295c31c809481e70a7c3d940898a36025407a829d146214844af851519b6275c27c8a070112284c0798995086e205c564847715d2025418b8cdb13d22874003859f072a27e415c89c3103e1c240be40f3812a0c5c07a8453053a257c66d89e90c72275c50380fd01e62ab450e8007135a167c4fc8c6903a23ad441289c3157620c41ab8a5881fb025407a8b908113025407a8a3104b226540f480890b6603f212cc2a10c5e136c12c8a071d16096c0798429143a146c60780070881096e317825b1d150866171899e840b167c4ee4195920a235452041918c56368a077c19101de08144428731069e0654509809513f2275c2a7874d0cd628ac31a8a56832b06441028abb13f2275c0ca854f140e1dec290895e832308140c840ef840a0c1c04a82190a3603ba183c219040a1cc41a788850e96025431783a70e9a3a2c32f825b84ea1fc46264219840a3aaa107c2a10e56258c1708942840b081458d834f1d161da410789fb04b62f5c183896d0c6a367c34b8218860f0bac16f8951060e267a12dc19f044625b2107c385040b2c6c1a7874b040a001c61d820f0ed22e444fd8d0504b6267c18c88d2841f3a2c58d8205000e1da43828b85189a0b74476896c840b08144428731069e1d2c08186ad0e9a1da461d8e8b11ea2304246820f13f616c41e642058d5a081461c848d0ed2320c2ce8e8b079b12342a789fb110a0d3c398874d0cbe2c6c55d86270bba177c1e28193097e2f5c27c82dd0e4d08164428731069e1d2c1e688c9139a23ec4f7846f040a1d34107c6650cda19bc1d987f916361cc41a7827d190635942d185c9191a083c67d852c879b1cc413e859f10621ab42468c3a876724943b4893e875f0ebc66943b18762149c6948445076611941e6880907d5111e2538cd482971e4c3ca87b90efe111c224814b0989128e146893d058a343224ac28d1b4906460c882991721064624a819101291256111809480bb0f4402e84d281e703cc04a447795de0252071c6190946038a239c7110ee50f3e04a897b05da28ba030c70b00c10ede2d282890f890cee3a38f870ea90b3604f84d2857700542e082ba84af02941db40e981ba0cec310800717220c341b6822f059a2c2407482570df61944085425786da095c15983f100ca38ea19dc0dd06762e4214ec72f007a0a7219dc30d059a2a52123c777140103765c88073879e091c06e862d012a310c182835d164e13c419d8aad03fe1a3457983790a8604fc03982cf18d21d8c13b88910632206c3ef8f9f174e10ee3b783e1809627221e7c2470c5a02542ad87d3155a07fc1678c691cfa0ed43b7899f12da25442c089da876b25d44ac89a70b02278a0ffc62d1989037631680dd0de22a5206ec62d107610e41ba80dd0bc20f4c1488f3e81bb18b441d843906ea03741868a95076a3e2a06ec62d0dde2a5204ac0950c5a037404484f11722037604a80dd132a07a6156802f0c5a281c1868a951a0a3c8c5d284e90de21bd44d6895f13d23a1c4eb800710d203044fc8e29103e3aa4412808f03fd03760178a31012a281c4bd81e91a0a3c8c5d284f90a3626b47e1895f13d2275c229827b012e364c66c8c69069e1e2a04ac0950a3603744ca81e901120f3c6018a30879f03744ca80950a363a2c0f4c63304b1025650983cf143a167c4bd860701ba26540cf8a07127e237448689d7000e27e4239819503d228c45c88f2312be0bac54685091aee0a0413f8bd5103a20841e483c714de1f9c3c088cf012a1e7a0f4c3cf000e06544eb897b142603744ca819f005e11dc51581e90d2210ec2908c7d092a156a0f4c97b01ba265423b83cf000e0654503847313ae284c6c4830103d20f842034495805e022451583cf01ba26545098a9f0be617f41bc875a88ef0b7c17589ad1b12257a21dca1d0b3e181c0cf89ad057209ec0e484b904be1f340f8884b0d962e721e7ccd10e0a2c244f4870512f6284c06e8995033e281c4af82eb0a060f3c017806b1462275c66d8a8d086e101c13d8817007a26b457489f90602161c58243cf92f603744ca895f05d618843828a13033e02245c88c0305322aa434840dd81ba1c143108a9481ef0a34421829081bb) (q (ReplayFast.packedGroup 6 0xc34249816101121c1437a86f106e621a42278a49026a38a40298ea901420f4c0b38ce71d8d0dce0798161061a360c28d810309f23c8c36384930e5e1c1c634825b0e0a0e8c50d8a0512ba2754172837303a10e8e079816102060c34397870718d2096c04487050ed230ec4fe895113f619e41b9c59f06e6209209ac0f302c20c346c1851b020613e479186330e5e1c1c63480890e121bbc37a86f11d3e21a42278a491c52014c7548f830142023c09a83a307a60de40b387630ea6224422e881b0ed222621c8c47708a50e2e5ab816184b60224017816104f60a0c2ad80811d42261a0b0c16104a2300c079808902c21cd46358081130a1c144f7825104b60e445938c43071610cc32f83b913d9069e26d87bc82c300bc38380f301121c241c88161059e069c2c782690b1e124c3b789ea834f069c601802f0c050586017839102c201fc601870701121c2438284390f9220ac1ce82c3174d10e6079802f0722058403f838b01121c141ce8429805e1d2c50b859f05c90e7634f8de68723096c044837906fe0d5c2ad41618e0e03cc634825b01121c146e487631122206c3ef839102c219e44ed89d9040a35dc1ce898287231c141c88a0b18060e4e61189cc872303cc38281a71d360e2e3168b4a834f069c3778567162e293c346875682c300bc256870701120e440d3854302c209a63b789da834f1bbc72b875482c312c444880f30dde1bc40b08239009e014421c4161805e12b412d870515e61a2c214868d028604fc09c8161062e0c6422a41618fb210a425887df10361c1c0798c690e121bd437986f107160ea413b8269086618bc1c98ed10e4e058421f84f909be12fc1f183c5078617840d3808c873b1bbc1868a5f0f1e3ea4579439181121c146f3859f1e65081610289de86b30de4091434388ea0fba172ca0d005e28420f4c05707dd0246217809108ed048e5cc8dc081e71c14003812301e602245c88223046a3c8c0f442358d9a25e20f4c7050e0e001c09180f31722088c12d80890e121bcc11a876913b627f4700895101820b9453c851b1b0627ec18681e9130d08d63838705000e048c079825b13ce257406082e504b61c14003812301e6286c0e48b910de629e428d84811422264c0f4c3470f85048e382800704b6022437980b117220e4444e812314363b1c51189790b4e072453c84811422264c30383471ae5048e05887050e0e2e441c8889d04b60224384876913b625b470081e910a61fcc0918761046a0b267918950846b030417282c8824707a442788930e0a0d0c044876913fe08944fe80b11722001c70682730aba1584128825b0ec60c441bc855b046a048c1ac8f1c83d302243b4870501622e441c8889d12da27f4003870916ea181c53c89fa832b07a40ca414d83d205341ce45df829a07a4342403b83d2053401d45c9829a07a46cb41d783d2075a2d9c1e9029a238a09bc1e9026d0dde0f483768b4b07a4338459d829a398a038c14d00e1161e0f4814d16d50dee0f4814d06f515c60a681e9191915be0a68be68a9f05340f488a6818705340f480c28a6705340f48b548a5b053442f401f829a07a400f4521829a07a44064513829a07a44614503829a338227dc14d1959138e0a681e91a2513760f4814d191d000e0a6800289b705343c144bd829a1df225dc1e9029a3272255c14d03d2327a23bc14d0f0111d60a6877888df05340f4888888a705340f487a880af07a40a68056889307a43c2404783d2011a217c1e90f3d105e0f4877e87df07a43cd43db829a1eea018c1e900610dae0a681e916b10d0e38280070dde1bcc1c884cf09a211d41a18ebf0e4e0c3418c8d1686871bbc38280070de60e4426784d11c6e11d41b580b10d1e0d0c11f8b331e46345a1c8c7050a36001a1b5c70514f2001a185c30b1355096e384825b13560224185c02f134e1dbc4cf425b8e121c640444185830a060c12d82ba843f1d1c5e88451057507ee78389be831b0a441ed407780ee06e2078c0f108e503e628b83ef07ee1e9473d85bd1d2503c61b5836d03f6145c6f680370616139c0c6821f0df636347018687090a1d7422d80f107223ab45b881650ae103c628b817101f203c420b8c0d07e616521edc09d056907ee0fd847306d722fc27341fb87b61c44273842f059e28cc22481fb0ee600dc4bd818d043e1ca437b86fb0e861cfc70189c3144a21a40ad8a1283f71c4451982cf006e11cc0c681fb0eda25b410f86f70df61d0c39f8e03136a27fc434815b13f5087e59d836b021507ee10f81fa88931c44299442f86161c4428e80ab01fa2d4a1edc99f059b1db44d6423b875208ec13b40fd85221c0405580fc856717c42fd41598e1a2d3c2ec8e3c81ef16c407b88691492380a0a6c90d029a056448240cf8c4a0fdc28b80ce83471c3c18181a284570c24159862b036638a434183db0bc906c668081b1162d05663b688f4829b243447a876f120200bc3b48908824316dc2da82cc8237087410a8121023610bc02940bb8cea1cfc0178a5f13221d5c5278675005e12140a58a0f088a286405d89770c6e22ea0a5c73f0b66379205dc02f145e0d744df86c7117e110439e8c0313a6123413e8449033e181c05d81058f8a2d0a05dc19f089200bc60189d30d8e293c45f8441091a0d744df827d08860d2431d8737029627943e287dd0546) (ReplayFast.packedGroup 6 0x30ec4a8855b1eca0bac7e580250e8a2ab479e40fd80ea01ac003409b9d1e1d2c75e400389ce1c4407e88f7020e0bb4256850111f228cc27c809b07a21284082809f13f6067c23984d3011e000c42387e7054e0aac7b283490e862b2a001c1070e2203f447b84ad0a0213e451988f9020a027c4fd819f0c22026c1d588c1146a04843748d530005048625685010e2203f447b8107013613e451988f9020a027c4fd84a107a211cc269808f1b0227ac3d38493099e067c17682a70fba1f140c2859f13fe11144fe40038dd209fc14085d500060f2a082c7111466026c25083d109f2240c3888a7d0ee5026e3888a3302e6026c3b980a98ad229f204dc71101fa12b42808a3301363d94239874314c9027e1ee8e770dfa048204dc1730d8e041c38880fd11ee12b428088c111f2039451a8a3309f2027c05489ff020a3b24530809b13f60f7445a8e7681371684100883d108e1f143f38497013504162af89eb09261e9c08284d30df22992082c3c507ba27ec308819f0b420412054c71114661a54239409b833e184417682a7054604bc1a8809b0f5a1ebc2b787db0f321124016866d03ea2cb42e9409f82e61c4407e88f7020e0bb4256850111f228cc04780a9013e06ac4fd819f054e1f8c3ee8a6f030a27fc3b98567162e157c39f82130575061608386110e2203f447b84ad0a0228cc6d785a11d92157c4f584930f4e1f120b9c71101fa23dc08382ed095a140447c8a3302e6023c054809f035627ec0cf81d3054e1f8c5378185020e1c4407e88f7095a140433b8a7d13fe080476441d39eca330c3b94185820e1c4407e88f7095a140451988f902e602a404f81ab13f6067c389808f05da13e415387e314de074c4ff818513fa342c1e28aff0ee5074e083871101fa23dc0cf8a3309f236bc2d08ec90baa0f1457f41ab8b6e1aea0c2c61d04b21dca0b9c711146613e43b98d3f14c9041e256850109f21c4451988f912da041c1ec818502e5041e256850109f21c44519896d020e23e4021818509ae02a402981d303561dc20e9c637090a107a0d5c1850e2223e451984ad0a0225b408384f909ae02a402981ab13fe0ecc4fd804301fa23dc6c084cf13d6122437c812909422994500860d03a611644a7841f07c618944fe84011756019c13d8f650022099c4cf41d3895a14044b681070ea906ae256850109f21c44519896d020e23e410c8ec90e7e074c26b80a9035508660c284ad0a0213e43888a3312da041c47c80430e96074c26b80a900a6086411989fd0c4a2e1c20f42338e96010c388823308e22e8a119c5e7002a1d2c388840108e21c8a10cc129099d074e0c284ad0a0213e43888a3312da23e41ec817380a602a40b98315186d0616256850112da1c440c28772835722dc3aa41858e22041c7b880da820f1c4447c83150e2223e40218a3309f206140838b1700a60f6422b8471083d041e2568501020e28043b58a06820f1c4447c804309f218dc08383f50071041e25685010e2223e431b8eb313f6010c0d5823f0466064c1d381c104de13e451980fd11ee27f42cf860504aa3b241d18271078a0f4426685d503a6041c41e899f043202dc797427193fa27ec021872317460f8c2008b29109620fc5408a530dcd095634a8255023d06ae31b827104050616054813f186d03f625685010e2223e407e803712d903f63888a3311f202ac27c80fd095a14040f6841d1ad21b1476f8487035623a41a481930df2127c4fd89eb0c221e9c26484d70a861f641dc81851d921b9c4ff87890e9913263888a3311f2107427c80fd0d8a0f64714441d8e2203c447c43f587ea120c20e44ad93b61db44f4448789f2369c6b481ab01fa02ac4148edf11d2134c0a281a907b2014a0e9c303020e074c7ab44418eae2fd4085416782ce27aa009c07506022c141c380131c99059e04481670e221dbc22043fb8f2e114a1bac07507f50d962db85b106c90ad60a18375056912062d881ae88ef13743b1416399d62ecc243861d0d6a058a22ac72d0621081e1048207029910e60aa82d4877f0dfc12ec78714a903fe1ee84e91a4a18b41df84d704ba03fa1e9c8ab0b2904060f5802f00f2040402041b18c6215a457981b0878304a426a43b9899204a21b2c5b51eae0d921d1c051078106ae05581ab177a04a21b9c20b0ae10406080807886b329f43ae8b1704e6077a1a3c36d00120d9c3ae86fb0ace0162164c2c90c1e23aa164c9750c0e285a07fc0ff0081096e1f18bc484871e342ec8dcd001502762da85b70139088e03a8abc83a30b5c16a81c106b10586602814c826b14bc295852d0a9610ba079cc6d12ee3be44d440a194ce0fba03ac1610e0e0224785816100ea0dcc05080f304862572079c161140a1c1450d849304b609ec079872f03a2209455d8d7713aa29e46388a1080eb0584044807517221da416440758142096c17080c1026a0dcc249827b02c21c1c0798c6901121c243828b910ed201d4270882d0fe60b1c1118e0080eb02243b481611722028412d82e101820e8c09a87090e0a1bcc27c889d046a380453c807513f60d1c3f543a381121c147dd413581e6058408180a106e6124c12d82a10e0e31a404481351e461da41f0437381e60dca1c5c7690111028607980a106e727ac0b0808902cf1da44fb40a1871605840508b90826b05845c840a18c66)))) (q (q (ReplayFast.packedGroup 6 0x1d46018c81153e378c07e407980fe02fc002855b1192285c5048955131625c450a819f1a9a20f442388550fce305453d819b054e2d8421284210416024201dc03b00b601be03a806b0a3606ac1808005061a2f740e9831705ba00142ad808906fe28044fe896d00de097460189fe807700ec28d8a9e807701d464081d3000a156c03a871106ea0104035851b030a1d2c14c8c0300f22c7439080df00b60b7412c803b06fe085201dc12903a600142ad828309b202fc2c7841b0dc20f5c4a188a112a600ec4aa405580aa046205fc0050ab61c4439b8214817b15c404040b18a6620f204dc49304e21f1c05f885900e5020609a85470a5501ce32682070c9500f6089832a80270a0c0b480bd06fa044c16387ed02a1001638880050046004c3b48214802700f40028023002601d403589c8807b0904002c09b000a0204039803d0186094401780b1060a01fc094808918d20de423687631122213409284930ede07e204dc375040902060408075013618cc54a409b810200bc6e88022810f060c4684081972202044c3817d131d01f604d820c807b2e940ff807d0a2203ac01e80c30e860d74220407d843a07fc03980c3172202c40408743153a0d7459383051886110458b82d917ea127411b808700ba01f410d4087893a001403a829b010e2bc210ec1eb040b3004009802308662c9a08ec02f04a901ce02d811d0026008c3a1802f007a030c577835d00e6110208ec11d005e30ec011411d98360222061c0c30046004c1378c3a8187310c10e8081005e09bc01e874700ea0abc45b867f023a0cec2a18433027e030c38182350912129c01e8005011231a41bc858f03a609dc18c843a818722dc19d8139055e00bc0028701053e194c19e826501860814033847d08f6087a102c65304de00f43a386c307a60a72061c26f053e22dc19d8139055e194c19e826506f209e409f84330cfe19ec06186b900c5030e01e8c69059e04a404487350d320204017800503a61c443618277063211846e4876305ba39f41028f9d11220afc06185a8853f22dc19d826f08660874157811d05361d1c182833500c610d432e429d8e020cca08ec7470dfe047210fc07509da3d2c28c8086843b087415788b706c204e4593421d84de00f43a3821d043e1d52138c4931f6a1382137cc03030909067458022800b0c04002807504810966011802f05920b94504860912dd05560aa8174800b001412ac023048f004c61d42358e8630cc0854233848e274208ec5bf0caa04741a240eb8046004c075407d80fa0cfa10dc0750b8614e210cc55b137d08560448a2e84271094210834281472c5c05141bd851a0b5c48a8d9082e7170448e40a785f20a3463d80a7037902762db85b10de202747ab82f902e508461f9800a841f1cfc625416785ea0a34169412993d6059c4fa876d13f1028e09482e301450596132816508fa002a08dc21b042a046c005842b17720a7a031c38900c5080613a8309074107d6251870f01aa1b6c27583ff094e314427b412f8c6206cc097846b0a75028e09484cf09a20f64051805283cf09d41d085991b46055c2ec41d3935a1c641854079805e01e428d83dd015a1634267409f8a3a027a0aec63b0b4e34744778a188053274c2468028825f0274730412d884215342934117862a3122081c16d0dc503be13d8a17058625645068975033e167c57a83f8805b0fec016407d82ba0d12024c8071aa9009603e812d022d004e1c58e8b174a01242588007138e0e6c012863300ea3c8c54a8aad002501264ed80491e4639fa024c4b101de059c1cd802513b618cc03a8f23152a29c4024881715d2040a077c4b1073600944ed803d055a156c4c380ef104a3c8c73e81038c663c8c4a88b8f155a267a009c3e1133d00163a1800506ba004a07ec98313c2278c4cd896913be083c1df40e3897a138c3b1403b8cc235345e0883d0926126424d884910aa2cd469c83ed025d008e5c8818500460ab44c9863313aa038c5088a3111b23c8c4ae8cd113ce3bac5028e8d01fa25e42ac84ff0b0204da011cb910c6601d40118a951325008e0c289d503a608444f38007140a0eec0818167091a038c5088a1b0b3e2e4414e8a310542008c4bc8ef10c0e2f541e38f23140a275446c895d0bf2025c07088170662212457483e70b1600ea011c1d313ce06140038103140a27540b3848d01c6284450d859f053a28c403a8c0f12ba17e401180e1102e26ac13e8ae913822d8c05b86a483a7079c28a8185000e040c50289d502ce12340718a111436167c5c88633053a14f4393895d0602074c07041e78a2a01d458e8992806b167c03a81c9155e09ec418803483a709ec4d541ab80ea1c820c2cb9100ea01aa0c0c59f05f62e7207fc47905ae059459240e383fe03fc5c882ad13260e1477589d501c626ac4f38a051d1a0cdc07e8f2312ba11741cf8d9281fb03f45c840e381fe0c0468280e311ce037207fc62d155a01d466e89ab13ce01d44ae8a051d1a060428d800713aa03fc6c9899312822e420c0c075199103fe2a181030a3603fa0b9c2f71b2104be25e8d26824306040f341078d06220a082c0531c52050c6c640fd80ea313204dc7d708dd00fe04980990685009674780751d1202243b4803f0e963a3c6348b9101121da404d8075152a374407e89db0ec208d402d8f23007a) (q (ReplayFast.packedGroup 6 0xd243a8836d00d609f401186990d4e190408887ff106a00f422680de82230cb4193811109b900f60cf863f0c821aa4353827d0e6619a433385a103d2152c20b83ef09ba11bc01e81130ff602043f081410f4607bc0bc402380de008c0afc49302c601e2011c2150cd2199c0618022828321043f085d51a660aa2011c27d0e66168406883950f8e0e041c1802280cb1714085808900de29943a18219040e03a405f82150e6619a433385a101ba030c32f800502be01941a4836d149e01ac13e80d107020e0c0a083950f8e008e41a8859180a053432783250045050624981d300f1034639987631b92223c24c87f906520dcc1934065842a00140258a650e86086407486ef0df2171405f875d0ad22c5c139814100ce01940848ad7023e33fc300840f0c6e104c26980df08aa024406881eb015e06ea0a0c75d162e09cc2b4804b14ca1d0c10c820701d21bbc37d87330b4205040348c450c02088c12c8175074a2dcc1bc806b04fa228c6e4849300f109667488ca705fe01ac03c83a104fa124c7bc42238e860864074809116ba11541d283a101be0c540ba41418eba2c5c1398569009629943a18219040e03a439985a1028201e42498223012208be0928dca84470e34736414184e61bbc37c850f181a13b40a080df0c0e11540488ca7071a32aa0a0c00b0df22d3422686c116ee100c1d3814082bf1714085808900de2994103865f02be1d7458b82731e5a32d411c415f8b8a042c044806f14ca081c11781d3149d04a6111815f0251095e296842e84ab1bac292832e817b193c293820b093202f20f4c7330d4e1aa431f852b022604440f4403d8e66190401e854e849f1ce4417824f084a149a128c3e5078e176a127c82f106235541448570811302fc04486610075091e05f8663011106161fb8b7d088d05764c3806b030a141c0ae424380f2024410c811b09261ada09ac06f00f2124c2c286ef0e5201d406e854517da176c7e3881707c62ac409a86990ec503fe37786fb0df2035451c80ff1949090630e84a7019d078638685bd03c21a4a11dc93d04c213aa0fac01503e904be30f812e819f335406740f78c2e03da036c04d00d900d60b98034807f1ce401f409d8b6a02720edc70b03b508e62918594846f148c2b640118a46004211ac5230ad508ce291843e845f148c2c841298a7e04a2111c5370251087e2b28128843b10b4094421b8ac604a209ec13d025108362528128840f1d0409442058e9204a2039c73900e50606303818083eb0be40fa41e78b662b0a097c30903cd03e673e85ea819f033c07c40f7825e03da0acc61d02b10176250805c82b71cec0ad40d185fe03420a2c70d049d01b60a2806c814b029413541ff892614d2096c17d16d900d63a38034807f1234096401d803a00fa0fdc70d048507e635983ce8073189401c40218042172204ec291013907de3a3843683d70bd437141e38d6a16aa0edc5b90951075639c83ec82cb0c0c0b241738e8e05ca097c30f025d074e2b38d5a83570adc10a41958b7a07520c5c8cb04310616774806a83073b2c10a417d98c208520b4c86501bd05562ec815482cb03540d184a70e1e076c27a82d10dfe02941fe85ff02ca13da0aec09f1301055630f81db0e1a396c59886ff04d5054637f870f0b7a078c2dd80d705b500160028d02826b00140ae4029800a00a2079c00501e5049e0028e82824b00140fd411d800a065208dc0051a39046600281f68217001429840db800a036a080c0051a2103f6002876481df00145bc40eb800a23e2074c0051601037e002897681bb001450140c3800a235205fc0051441024600289a881130014513407f800a28b203cc00513c901d60028a3280df00144e9406b800a264202dc00512b5012e0028a188077001450740358cb2046c32b402f800a1dca011c7350a5d001e0ef875c800b00ec0028223023a0372002c03b00ea008c6ce8075155200d4457802f000e0b3c04480bf00ea18cc0758b09153e102c634805b009601ac1b783711c6201bc1bc82c5002a12bc0c5800504ae1cfc505807f1b910016002855b04fa3a847b2406f860201d416a8155175d01ae180807500d62f943ae823b17ea05d41c7843880d7077c718805110c1016e18086ff0e021bec0528c77149e08e40858759027e08ea025ce7d000e0b3c094830100ea0b4c16b8379016e012c02d882304d22c3202dc007017e20943ef8abb1122103468d82328097001c09480bf000a156c4e28393130209f4138402f95a63c540744023807600d4025802f004600ec123402f8c42074c044803b000a156c03a802f05322c2457782970e3a0b3c63483b50ede2d1c4a8858112d9012e0e98035011201d400382cf023a03ac5848e7d18d2016c0358429141608bc5f285430ede012a035c00718d20b3c04480050ab6074c1bf8283017e20c46e48825073a2e9a02dc007059e02fc002855b138a252c1c98eb4806b047402d8cd1000e04a404481d30a2a01d46f18b1d183602fc246806b0ede261c4b689fb033e00d44fe406b817e03bc4c7405b8a2a2a7a01dc0750076146c02d8b1d19a2022403580230ed201ba035c07500d63344044851b000a156c3a58299180607ac0808c810e422a7c12c812900de0b740e98bdd0af601e41cc876f08aa25d202dc05b0112146c03a806b024e2c740028f670ab6) (ReplayFast.packedGroup 6 0xdb405682b5020a001c6c7845b1e0a17740de82d70c2638c2043cc43043209f452f806a8093012440b40018cbe1714085800118860862042c387067e0d3c12983a1031208c2029c21b00a5020e38b8411010d015e60c8275175a047a02ac7430e6603742bd848d0a8a37243e38379106630641ae84671aa9011e25881190047187406740018b8a042c32f800101ba08542bd810e8003197c05f86670cd2171408580890046015c25885a1017a0004386804700d60154028c36d060e3244087812f0eba050c11b8051037224d449e8f6c80ab12c410a873300f201d424587c9105632ec05b805506f22b6202ac7330f8e20cc06e80c30cbe3724087854503d1011e00084b1042a1ccc33486670b4203740618111008e1a9c354805500f201d424587c7072a1fec564882b1ce632ec20b84dd08de052419740558d521a9c34c86690cce030c32f8055010619cc06f819f19f6105c2378147010a1874595838d02a2002a041c5a115710156246810e808f044400082150e6619a433385a10186048c050814d02be124424780830ec60664448888f0fc21fe442b8cfb065e011c22488150f7a0154213415f842a1ccc2d08dc8829b168406e80c300c90286399866901ba030c32f83810706043c24685450192016c0508d77029a0d6a050c545091a02844198c0482830b741758d0d00b5048e25882150e66168406e80c300f201d424588b90f8e0e546e48859159229cc739846509b9044610a86690b420374061865f0c820194087c2070eae1d5410d8a4e819318740c240a18132206c3f084c50b9e33ea041c4b101ba030c6e48763091613ec448807907de206c3f0855719f6173c0cf858701be059408c40018bce085439986690cce1684061865f01220dfc088806b0002028410486411b921d8c248848b0a0613ec448888f0f621f2c1f787e10fda1fe41a68cb717a6020c16f810f039e032416540a1800201ac048837f0e66168406180a10ec61a6435386a90ce6037c079819f02460d345528cfa8247105c1f7846f09f61f1c37687fb0fe6330419740a19122223c65e87f9050e11d4193834d07dd0006035809106fe1ccc2d080c30002082c0cc8123091a0284339809101be03cc0e187ef18cd028634c85d90ec6051c448888f0fc21fe467d80a1065d048e1bf86ed1b921e8434c81c30ce6037a088c6690b421ccc06e865f024618fc08887c71066297c10385450a4d044624681108247037406180650223081c52f40bd8cbe02fc33386690b8a042c044802300ae08542d080dd0186012c0028065040e02f452f80910e66168418888910fc20dfc6e488950cd2199c061806b1eee037c06884fb07de0d3467d80830b96016c09181c1074d03462d0820b0332072c3d040bd8b8a042c06180bf01ba168433482150046197c333808900ae0014032820700961ccc52f806b02220e543768b890f823724564882b0fce20f44278379028202f406880df0c0e067c6858dc119f607040108e550afe0bac02d414189620374061807900ea13bc73984dc82230af406180dd0b4219a403287330cce197c24780bd003a140c27d87f5101e0fbc2ab811101be03443b1889110361f8467d8cb70b9e0bcc28484c68223155c2458079091e181c0cf8cfb0fc61f743f28a6f109e2ac441c8d0b1b822cd43b184b303820fa41bc84631caa166c0b5805a817b16841058199017a037c30381c51a721e8442940bd84161ccc0688763111e1fe405e40d1840e147c10d8754817b081c5dd832680cb1ccc24685450f8e37244198381070605842934057863a171425880bf042a1ccc2d080c30dd6049413e806b00ae00141b6849505ea0c1c52f875d0dde03a41038543028608dc1278051111e1d8c1bc8167115a24d201ec0b701aa00f202bc5c5042a168418e81250e1a09f403586eb04f212c406e80c306da125417a830714be1d7409780e9040e150c0a1824f046e2094028893503720b5c7b680b7127a00f6674807880471714044810b017e197c0378a650df61d0c10c806500461d7458b8273007a049413e806b1d220bd4003403d8b8a0224037810b0cbe02fc03280230eba2c5c139854314ca1d0c10c820701d21bec10a87330cd2199c2d080dd018600f40358e91000e0bd4048837f00ae1d8c448888f0ff220bc42b80bd0f8e191412a405784e6197c34c861d0dad00f62e280890216197c05f806500461d742a1806f14ca1d0c10c820701d2085439986690cce030c01e834d07de015c353864103d2153c26e88370226200419740578eba159c53287430432081c07486f7017e085439985a100ae147c0af8dc880af030c532874304320d3421782a10eba2c5c1398543040e03a405f82150e66168406880570ffa1fe442d888f0c9e108c23b40d194ca081c399820b063e14b46e44057843202fc3998057084629cc42e885b106a224c29583210ec5015e061842f07de086405f87330b8a137419781150226015c12281bb02ee14b41098a730cfa149a01ec65f0eba2c5c13985670a8629943a18219040e03a410a87330cd2199c2d080dd018600f40a080df033e034415187e30fba216c3fb8807017a108c322811081a30b741d0837901a1050610a80c30a3e034201ec7330d4e19040f484090221008e0378a650e86086410380e90df21bdc10a87330cd2199c06e80c30cbe))) (q (q (ReplayFast.packedGroup 6 0x9d40ca83f7167a129c52780e10bb21b741de828481c32b5c65a8060817301ac10a806f0236024406e805b0e6a09ec218401b812e09ec3e486ed01c22b243db87e70aa6155c26183f90342148400d80b901d906ce3b689fe834f1db44fd41a5840e043c3448a7d00a62c520d1c35d00c60e920cec2fd06ba0e1c133829506be246c2858bdb1f3208820c2c5070291060e39c859f04f621d443c887d107e2c6c3fc882f10ae20c45fc884f01a238540ea849b039a12f4255837b01a60204194834d0425048611d8121127903561c3850a813b03540c1809d178e08420c1c1a30a2e129c51c40a38aea15ec10684ec80bb0bf4387850f082a246c051805c82f3267c4a8850513b505de0ed806281ff0bfc07f8d0e82d30bc40b441758c8e1924289834b064d05c624688b082df07840d2416b89260da20afceb10c99053655d815f19f2069a069c57901a5020e70e8363051e053453e8ed90272020a0b2c9990a0e267a0afc48d1576057a0b0c9cf0a0e27fa0a8c5a10cd205420afc82f098200946aa4151833a174a0a7c2071c3a1b24029414d8e860d8c3ab4149833e1ce424685a10e2a0da443a827f050220fc55d86bf0baa051c0104029891a2aec58d882f1906130c5eb803f069600a2085c71509fa21d42a18b1b1a961d72071c6050d421cd42c281ff07ce0f940858d9505ba074405b882304e21f7c144828b1122038a085c73510ea21cc42b883115620edc3b183810706042a0a3c48d0aa237ea0a2c65f14fa174c2e8812b0a41050e6eb89888283153400e413d891a056a097c87b12bd04a639a858908ca149a091c01d054d045e24683c91a79044603c809104f62f62051c04d0145042e145832314e61094211839081fb15dc2bd89e881ef053c6dd40d38afa11ba018c63b00020474018820b01a6212a018c0c308a600c440883e90bdd03ce037848d0e7218ec00080c30f821f1c6e4885b10660e0c32680730aa20daa072c091045e0862069c8570d79033e300861f04be037a066c27d0431031e2d8861707ee10f201ec05b012200f423f806a808703cc06d8043019600f204ec171018d019e2ab855306aa112440140398072019c04e40cb8156113205ec995015b1db44c3404385ba03cc01e80bd01b609d4021407f84ea01fa021c0430c6e36fc11f8202807b02b4174803d00d5031e06985170b2502f606d868101fa060a057c76d133d02b64cf82cd012102ae1d3863704ea098c06586b50071027631b827500d2120c36c80ca80ff1a1c53e8a4f022d0196176816880ab16c430981fa805316b4014403d85c2016a014c5af0039009e03a8fc680030854000803b0cbe00a4032806b004e06b45fb80da804f036c0008027017e0274037802900ca01ac03f865f0076028402a85b10c2617741e280ab024e00f2055c5b10c261e341fb870b087a1d3c06c81ea807b1ccc32f807909162e347e388170c86201c293803c80ff037432f85430aaa151403f82070ea9028608c808700e9019632f806501420862032c05501be000401d80290b62027403780bf0e66009c06e865f01b600bc01e86131a3e12342bd85450bba064c1e284cb00ca01e403a8bed1f8e205c3218d5080cb1be406e85450af612343998065008e024425f8fc706fe205c31e888a80cb1be437d81451a1e0504006805a80ab036c000803b005218642d8809d004e037405f865f04ea00bc3b481910dbe01542ec8b5101560de40668a4f02de0e9202ac275007618642d8807f0ce638b42ee87b50d6a043c26583c508061be40fe81348053197c000803b004e02740328029007b043c0174029817e012c2d3800500de1ccc06e848d0af615140148dc9104a036c017822b04ea18ac02a806b023e0864070837f00b6024401e8bc680cb019410c80bf0096169c002809d00de009c32f802f00aa043a032c0bf01ba009c04e806f0096001406f80650cbe043c07e40658b4e1ccc061848d0af615143e386ed1b9201944198383070208b41148d550a4e0454212842300621e8408e409d813a03f204fc5b717c501f6125807c813b02b4000803b0cbe027437b86f9013e036c02f875d149e0dc41ef84d50bba02bc315879c813f027c06d40ad800200ec32f8b1706de036c56586f71ced02ae2d886190499027653280da80a7087c02940878b62185c38583cd1a2a0fdc1594027800200ec04380270156027401740a785fe01d4275893d0c5203dc22782c4813b049410c827d00d6027417f828905060a2c03780e504f20374061836d19220c1c053871b011e06b40c683ab07aa12f40fa87b100f2049c03a80ad027a087410d8207025102b637586e50a8a2e0440b8ae9100e32ec2948149018d02ae32f80a1988600ba013c087000200ec32f80a1015602b4013802e815b000401d8087014202ac1ae802e815709e410c812504fa0bfc0358829015638a45de83df0781028604380010076197c0508219024a09f403580ad013a01fc73b82468143000401d8313005d021e000803b010e024413d806b014202f4056802e817b021c04880bd024902860438091024a028405ec27b00d6197c5a2802e8143021c09280a10e8608d410240a1810e024413d806b0cbe028452f807e81431d2c0174087805e09e4000803b0cbe310c10c827d00d60db4043875d01131bbc37b8307036a06cc0d68c9105ea) (ReplayFast.packedGroup 6 0xe1c133829514ca0d5c086806f010a151417f82c100b600ac419400980ce01e424980dd0af6036c05d80bf0e66001c06f819f00020af413e8c8317120e54412883d102e20d441385d3180a012c300800f14ca01bc07980090a8a10c467486a90d4e024c160811306ed003e386807901861bdc37d815901d6016c6148c110135002603c849301ba01bc03a8c96800f003c06d80090d0218ac04f84f104ea31140c8810f00ba2cf40038a4f04661d5c3ae80b90df21bec0d88237016a17642a4813915ae0232007c0db00121a0431588bb04ea311417e838d00b20e8437b8b51149d002600480db0036003c02e89e900360064001800f01b6002403380150926284c50389ad144a265407e827b0e7216843e4882b000e3bf200cc0090429005600d8695080a19d44eb8995140e151407e80cb01f1003e004801b13d2002400d80db04ea08545098039143a18140338a0701fa0404249800f141600541b68b7304020e5c1c68a7d0c6e311200ac0db00a63adc2498039042a09d42038995106209c443a80b70e2a2f1c177863712be01fc08f400f84ea02ec34a840500ae275c4ca8a13140e1ac42a281ab071e2484097400980121db400780db0e862994600801b00ce05c439a80730115003e004801b0032036c00a805d0012006c03381a717ba1cd40078073092600dc0d985a100c629943b6807d1391018e37786f70c3e16142498735000620c45ec882507c617d43b680ab02f1002e1ae81a300c6054c005408b93f627fc2d0807d802a267c06d805d130e09ec4fd80430012006c00185cd14e2001e03f8315000d01761b683090b3208041cb8a7d000d003e033873500e6179c50580090036000c00a80db0086017443a800f0e8629940b88c01106221fc30286370159003e001800f09260062039c00900e6036c30d803680e7036c34a8675080a005400482750036000c0338171001e3ce431b8b3d188a08dc09f81a2801f1cd40218bdd001e069a033c1a501b501766ca81a6800f09d431b8b3d0196293c003401581b600e40048015006d00e617e82750c3e150402c401581b6069431b803901b6014c17e800904ea006c02c85e70df61bbc00a4059847a293c3438f510ea9015e33a844c80a70bf41ae8387115900e606d867505fa09d431b8c4511760e341d08485149d00de3b689fc802b000c00a80198eda276a00aca0b0366069c249876d1182038c4da400981b602ec01d811b006e0054029804b0122006c03c806f0916036c05d80bf01860374093807500321a64339807f0012016c0358b67026d006600d812700a6012c03c806f0916036c05d80bf0e66000407287430106006403f803880a7006c03c806f0916036c05d80bf0e6600042f386a1024e18dc072874300ae020c03f8018802b00dc03780db0176046c13a81ed05fa014c02580ef0c3e07cc2a08367014a055400a838f1c0e0e82029c2fd003601e424580db017602fc39982750d42049c31b8b3d149e22b41d48379070e0e346e48219188a09f453e839700d500de06d80bb017e1ccc08d801b00f2299437b86ef0e86081c10c84930b0a014c048812506fe00dc025861f068e010c072892d048500de2f3803680a7036c532874304321bec37b80bb02360bf4725805300d609f401b405394ca1bec13a836d1d2201643438006806f036c05d8005003601e4103858509261d0c10c80bf0e6609d46e4851f0c6e2cf200cc09100d6010c399807900b6030413d806f1cfa025c24588310dda36a40af88250fce03dc1bf846900320a94113807c8037036c01b801b0d0218ac278805301c202e201bc36d061208042cc815701161bec01b83f08037036c13a80e100362994601849d0e521d0c1038a0b00ce01746458a07042a23744ca8a1312be287420389c30a1a07e4302871510ea20fc58d883106721afc5b0849b00e626b417e809d000e077c1d4865f14fa04ec5b785d0813b0d2452782a30886066412b40738c0a21d441f86bf10fa060c06886670685017606d801b14ca1bbc13a805d013a036c00d8a65040e1d0c60180e100862f7405c865f015229f4698812b078a1db450589fb118227f44ff822512a2267c4da8e0f107a2154525889f00e5027606d806701b6006c60180e1000a012c53286ef04ea027402ec05d0c6e0e3462388a2813b016c0358743043209f407480bf0086024407683111736227a00dc0db0036019e03f8053813a032a00dc0e101b61d2c08c81a1141602e432f8a7d0256006c5128a07042a23744ca8a1313ae257c50e82ef012e18146ca887510e620fc58d85df019a383c35f82a5096e2e24033401b81b603840d080b90d1209d431b8b3d149e006c10380530eb102e613a8637167a293c226811f0eba0424132880a8037036c0d0863702321cd405c8c210e6a038450580db091a006c387819d0eda27ec4c38f6512a229c417785cc8037123439a8a0b03da010c0568143003627ec4a9887f0861006e30289fd1346006c4aa40ad8086123439a8a0b0e2a21d441f883110fe2f7402b80ad019b0a040a240b981c2036c0d08a0b00d601bc06e805b017210c4387819d0199068613a8637167a293c10740858e860d74042419594ca1bdc0b140ed8086081c3a18729018601ac10a8001017e046c048805b01d208641bf87631122223c3f0885716c201ca070c0db0c3e)) (q (ReplayFast.packedGroup 6 0x1e9c4c389c904f600244fe801113fe1cfc33a801d0d5e16e4436835d183205cc01a81e502ee0d02008c48d033e18442d08791029100264e4848d130e00144cf827b13f6001c4b6819f0c22036c50387a71182010c3a58f770b3e27fc3e2825f003a20f43ee831d0baa0f240eb4005800e036c004814f06da10141468c91060e0bd40478015004e1bdc37c86ef0e86004403780e9042a037410c8545091a00cc34081ad036a1d740448105014e0634228845b020e13041e1829303ea180440b83e30096001469d80788067053c2468545080a02fc000800701be030c18381930236013401d838d03c6012c002860701622a02008c0db00120a3417a80270dee0c1c1b680110d0206d43ae88690209004606d8009029e0a3417a80150022009c3a186ef0dee1ca4648808f080a001c0208032809b0bd4183836d000e059c1d082731269010617a828d000e18740ac81e303c2040a019c1710006282c6d0804101fa1db450989e911ba28944bd89c313ae28742a280331b0e094440b881d100e0edc2ce8a6f180a05441f740419416000c4fd88c113b626d44ff89fd01c6281a013c015029e1e3c52f82b508be08da008c0db00120a3417a8015060e0db4003870f00221a0459d875d011204845a78054802b0db47488c6306b1004606d8009051a0bd4387830719220db40038011024201040de80d902da0fc47b681a916e6013c15a80770eba02cc36981dd0831004617a8307051a001c02880b302dd002606d80090036036c00481a5002a004403c8493024e01ac3408c43043209f406e8017017e3adc03780750a8a009c30985b105260f142658215026a3f1c5c685db07060e042d685af102e201c6aa8129022a0472013c01501ba036c00481a500de15140088079092601ac3408c43043209f400b80bf1d6e001c02585a70862009c314805b078a0bfc1b285dc8023036c004801b002a037406d8009034a08542bd806b0d02310c10c827d002e02fc0088039809600142d380f2802b036c00480150072012406d8009002a00e400180170d02310c0d2800700ca0134240876d13d228944bd8407143a124c158404d800e019406d8009002a00e43408c43034a05c40268d1f0c2616c4149819309961bec3b6840713ae1514562815912bd013601c80170d02310c0d28007005500e600180170d02310c0d2800712da276c4c38f6513fe0bb424982b113fa120468f86130b620a4c4e48193078a132c37d815915f6254441087e7173d005600a803900931db44ca4039802a036c004801b0071011624c849b097a12ac10980d3010100e600b86811886069400380110055005600a8986802f001c39f8a9b1b7a005c527402b80ca1db4512897b080e275c50e8095091a0ac200ac0db0012052c06d800913fe005400dca650dee06ba00ac68118863d94003896d00ca06944e4848d002227f415884f902320bfc1b280391bc900463878681000e015468f86130b620a4c1c780d90996201437c86fb036e0ae45a7804d18be0182004c0db000e002400a802b00361d0c1ae838704ce0a5406a85d7034a29945ed8045023205a413683a504e608840c781891556085c008806d1e72197c368878d1b421c5443a883f017a01243b68a1312f6209c50e404993f625b441389fc8037002405e80670056036c00a8009000e019400d8a13140e28944bd817d080e16840c2819f13ae299424e8049006204ca024c4f90a1a00e44af401b8012001c032806700563adc06d80150eda27ec4b689ff136a3d94308819f0b4201244e484b50972006c2468669109604645c480c9107a1f7411289fd0baa32dc2bf8d39004101264fd802b13fe1684004800712da18447b2806500ce005438780db14ca127437b86fb006e04cc27c8ca9109600e40208163044a27f46e085e903820f8c55584f3178a08e4034848308fa23f46ec80d7037e3a9a01cc6fb01fd00de24e85a1033e00c643a850f175100ae06d81f701b61a5400a8009000e019c05e801d80ca00745098a0712f605f44e1840713ae025439e8545091a04cc43a8abb163635942e38913028e33e46578020803b019439a876d13f625b44da8f651392067c246801b01ea27f42cf87c5107a1f742728d0a803709f4032876d0e6e27ec4b689c90c22067c0998875107e2aec58d85731aca20c41538caf196e15fc2d180210896007200ac0db002a006c1ae838704ce0a5406a8357010a0bfc1a98bdb05b609b41d2818704e6088200dc067002a002400380191d6e000c3b68a1313d228944ca83cf12f6101c0b540199d6e000c4fd896d13fe276c4c38f6505da05aa00ac00901b61a5433a806703ee003e0b88003000e003c50989e911ba281c4ca83cf13ae25ec0be89c3080e15dc0cf85450266042c39e881910ea21cc04c8093105e12e42e38ae90bbe0ec2007c76d136a261c13e800700ca000c3b6873713f625b44ed839b139218440cf8133021621d41d783c91636359465781228013036c05d806b0076046c10a80db017602fc06e873300ce15ec004800f04321d0c13385d714ca043402d806f1aee1514024400f89b215ec05d80bf0e66000400380df04fa003c0ca806f0862032402d400f84fa02fc399804b000a209c41e8ab1109221543e28763038e075424d8499070600c2004c06701b602ec05f873301ba01e400482190e86) (ReplayFast.packedGroup 6 0x5e002460180010012017c033800b017e046c01d821501b600041b68009000a024400380df14ca1bdc37d8003024a0864748801505ba016c1bf80dd0af61ce43af8079001e1154006400f8c0e00360b1804a80170024000836d000a001c06d8a6500061ca437b86fb002a3a4416e800b1426281c4d6897b02fa322c4e1895f0a1a056c38a8879109e0034004849313d2299400380050dde1bdc2ba81630a1e096c096400d8a1a1c5443a883f02a221cc5258879109e2bdc0ad849313d2126424d88dd0d8e00340b18a1c801b0a0c0e48dc114d6389c00986a306f601c425e819703e1002e3b689fb133e27fc4da800d12a21684141837f0ebe058c4ed40098012003c0338009042a036c00480050022049410c80dd0af60064048837f017e002c000800716761a0468f86ef052606b41e280c702690046008800b8012003c004811b017e00ec10a80db0e66002403780dd000e037c0028091018600040d280030a8a12342bd8125043203943e387c10d521a9c419803f180a0dac2938529084a0454089811d003e070c0bf4009800e219406d800106da002c340875d0a862cec37786f7000a00240018405034a001c00b8a07135a275c51289c305ce123414182b1143a347c3098293035a0f1421e80c707c603f42ed89e8802f002c0028001015e0b9c3b680db06da1a043ae854316761bbc37d86f70012000c20281a5000e27244da800d091a347c3098293035a06d408383c51c0612fc0638951102e276c5258f1680170014000800901b6000c20281a5000e21940058a13135a275c512813d1385002e057801d0eda27244ff813d136900260788118800710143a1808280030004004801b01b500060048c03000601ac10a800901ba001402180db017e1ccc08d80010076024413d800701be030c0d28a650af61bdc377874304320dfc392804b001618040b180790486124c0e08ad51b91002e1bf857b0e66067c13d85d304be20f44238ab11496201c3f38b230ec624e40cd82a30d52070c1a680448013000c0078003042a036c004800b000601ac002809104f603743408b39034a028410c857b00310026001800f0006085401d80dd00de002c03a811909f201ac00380df000a024405f811b01b61ccc7bb804b008e1c2c30e83f70dfa12240048b2b01461a64072400b8006003c0018215001601bc0358005012209ec06e80c3008602fc399801704320dfc06d8681034a1514246857b0032347c1498193078a3f1c25f80290b5a16bc40b888f0fee201c0ba8762803300e405f40178016004659c80da8017000c005800f8176036a005c003042a00ec037806b000a024406e800701be030c02180bf0236036c0058219034a0dfc399827b0a8a12342bd8fc70f921f1c35b84bb1592070c1a6834b19f20082005c003000a00ec05f811b000203740d2831d012201bc035800701be3ddc0258733033e09ec2a2848d007a15ec7e380cf0f920f1c564882b106a130429385290846002403c81110b060fac01287bf102500263a1800700461c2c12083f70dfa1c04585817b18861e34367800a8007036c001801b001100364b6899f13fe26d40068a068013036c00186811886069400b8005000e002408c807502ca05740b0818b010e0254015896d001b039c4fe400980120124007800901b6000c00b868118863adc0028bdd034a010c003802b1a3e184c2d8829303260f1426586f911ba25ec4eb8a2513861514246800d1f8e12fc4af85ad0b5e205c41088070fce32bc65b857f03b2084c07e8512801f1db4004c0db0006005c3408c431d6e00145ee81a50086001c4b6899f130e27244ff89b5091a0ac44fe86130b620a4c50383c509961bbc00487eb104a24e40e085fb07ee0f8c61589da8013123455d8b1b01f62fe426184bf195e0502001c0050012003c27c80030022012428680190eda284a00cc0db14ca1d0c5ee86f90dee010c003876d135a25ec0be8c8b1386067c2d08163175228743e787eb10960604535824906361a8c1be802c8023003c001800501b6002453287430dee1a54003896d133e281c4ff89b501ce058c4fe400f800a036c0048a650e862f7439481a50d2a010c003801d001e00643b689e912f605ac645400f800a010c06d800914ca1d0c00e8bdd001e0044024401d834e284a008c04301b629943a18bdd001e1be4003876d12f605f4645819f02661684018400f81b61a5400389fb12da261c4ff81330c2200da004c0db034a007400481710006036c0028043000e1d2c07e8027142627a446e89ad132a25ec0be89d7002204cc13d819f0a8a19d443a887309fa079c40c800f107e2aec58d8ae907920eb4098807b063a075c43183da804f1db400ec0090006036c0028043000e27ec460896d13b6267c3d3898713921844099819f029209ec43a8873097227fc58d859715d2168c6b58675018a0d24503800f0eba161418e85430299002600e800901b600140218007004e05f407a8010803b002400e876d01290076002804301b6002400e863b000e3684363874b0e2a21d441f8abb16361f440138a13135a26544bd89d7143a09ec0a38117104e38542d240278eda002200ec0071b421db4008ca13144a26544bd818513ad002606d80050086001c4fd896d133e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  intro h58 h59 h64 h96 h100 h112 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1002,(R Z4143 u112 112),Z1002,Z1002⟩,Z1798,Z2647⟩,⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R u100 Z2038 100),Z2790⟩,⟨⟨Z569,Z3971,Z569,Z569⟩,(R u96 Z1408 96),Z2229,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,Z2388,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3715,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1053 u69 69),Z4159,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1860,(R u100 Z2681 100)⟩,⟨⟨Z453,Z3903,Z453,Z453⟩,Z1269,(R u121 Z2098 121),Z2817⟩,⟨⟨Z618,Z3996,Z618,Z618⟩,Z1431,(R u100 Z2269 100),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z863,Z4070,Z863,Z863⟩,(R (R u96 Z1635 96) u128 128),(R u57 Z2493 57),Z3376⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3778,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u70 Z1103 70),(R Z1903 u69 69),Z2704⟩,⟨⟨Z484,(R Z3923 u112 112),Z484,Z484⟩,Z1339,(R Z2140 u58 58),(R Z2856 u127 127)⟩,⟨⟨(R u70 Z676 70),(R Z4014 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1477,Z2328,(R u121 Z3137 121)⟩,⟨⟨Z898,Z4088,Z898,Z898⟩,(R u65 Z1682 65),(R u121 Z2532 121),Z3463⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3823,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),Z1958,Z2754⟩,⟨⟨Z525,Z3942,Z525,Z525⟩,Z1378,(R Z2193 u59 59),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z729 71),Z4032,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2362,(R u64 Z3221 64)⟩,⟨⟨Z939,Z4127,Z939,Z939⟩,Z1744,(R Z2591 u122 122),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z4147,Z1019,Z1019⟩,(R u100 Z1832 100),Z2654⟩,⟨⟨(R u65 Z411 65),Z3876,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1234 57),Z2064,Z2794⟩,⟨⟨Z578,Z3975,Z578,Z578⟩,(R u96 Z1412 96),Z2236,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z832 65),Z4056,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1562 96),Z2396,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3721,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1067 6),Z4163,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1880,(R u100 Z2685 100)⟩,⟨⟨Z460,Z3907,Z460,Z460⟩,(R Z1294 u58 58),(R u121 Z2106 121),Z2821⟩,⟨⟨(R Z628 u69 69),Z4002,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1451,Z2299,Z3105⟩,⟨⟨Z876,Z4074,Z876,Z876⟩,(R (R u96 Z1639 96) u128 128),(R u57 Z2502 57),Z3385⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3784,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2713⟩,⟨⟨Z496,Z3927,Z496,Z496⟩,(R Z1347 u59 59),Z2150,(R u64 Z2861 64)⟩,⟨⟨(R u7 Z697 7),Z4018,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2332,(R u121 Z3150 121)⟩,⟨⟨Z907,(R Z4115 u112 112),Z907,Z907⟩,Z1710,Z2548,Z3486⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3837,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1194 96),(R u7 Z1976 7),Z2760⟩,⟨⟨Z537,Z3950,Z537,Z537⟩,Z1385,Z2211,(R u57 Z2927 57)⟩,⟨⟨Z746,Z4038,Z746,Z746⟩,(R u96 Z1518 96),Z2374,(R u64 Z3267 64)⟩,⟨⟨Z949,(R Z4131 u127 127),Z949,Z949⟩,(R Z1768 u36 36),(R Z2615 u59 59),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4151,Z1035,Z1035⟩,(R u100 Z1841 100),Z2662⟩,⟨⟨Z424,Z3883,Z424,Z424⟩,(R u121 Z1251 121),(R u57 Z2074 57),Z2801⟩,⟨⟨Z590,Z3979,Z590,Z590⟩,Z1416,Z2252,Z3052⟩,⟨⟨Z840,Z4060,Z840,Z840⟩,Z1571,(R (R Z2429 u112 112) u127 127),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1086 70),(R Z4167 u127 127),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1886,(R u100 Z2689 100)⟩,⟨⟨Z469,Z3911,Z469,Z469⟩,Z1312,Z2117,Z2835⟩,⟨⟨(R u6 Z653 6),Z4006,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,Z2307,(R u57 Z3112 57)⟩,⟨⟨Z884,Z4080,Z884,Z884⟩,(R u1 Z1650 1),(R u121 Z2516 121),Z3424⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3791,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2729⟩,⟨⟨Z506,Z3931,Z506,Z506⟩,Z1369,(R Z2166 u122 122),Z2898⟩,⟨⟨Z709,(R Z4024 u112 112),Z709,Z709⟩,Z1499,Z2336,Z3194⟩,⟨⟨Z925,Z4119,Z925,Z925⟩,(R u100 Z1721 100),(R Z2562 u58 58),Z3512⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3854,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u71 Z1994 71),Z2777⟩,⟨⟨Z554,Z3960,Z554,Z554⟩,Z1395,Z2219,(R u121 Z2936 121)⟩,⟨⟨(R u96 Z771 96),Z4042,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1523 96),(R Z2379 u112 112),(R u64 Z3275 64)⟩,⟨⟨Z973,Z4135,Z973,Z973⟩,(R u100 Z1775 100),Z2627,Z3578⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1043,Z4155,Z1043,Z1043⟩,(R u100 Z1848 100),Z2677⟩,⟨⟨Z440,Z3897,Z440,Z440⟩,(R u121 Z1258 121),(R u57 Z2081 57),Z2806⟩,⟨⟨(R Z602 u5 5),Z3986,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1420 96),Z2259,Z3088⟩,⟨⟨Z854,Z4066,Z854,Z854⟩,(R u96 Z1624 96),(R u64 Z2451 64),Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),Z1895,(R u100 Z2693 100)⟩,⟨⟨Z477,Z3919,Z477,Z477⟩,(R Z1320 u122 122),Z2126,Z2844⟩,⟨⟨(R u70 Z668 70),Z4010,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2324,(R u57 Z3122 57)⟩,⟨⟨Z894,Z4084,Z894,Z894⟩,(R u65 Z1675 65),(R u121 Z2525 121),Z3441⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3805,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2748⟩,⟨⟨Z519,Z3935,Z519,Z519⟩,Z1373,Z2170,Z2908⟩,⟨⟨(R u71 Z721 71),Z4028,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1509 96),Z2346,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z931,Z4123,Z931,Z931⟩,(R u100 Z1730 100),Z2568,Z3545⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3862,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1216,(R u71 Z2002 71),Z2783⟩,⟨⟨Z564,Z3966,Z564,Z564⟩,Z1404,Z2223,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z795 1),Z4046,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2384,Z3317⟩,⟨⟨Z990,(R Z4139 u127 127),Z990,Z990⟩,Z1783,Z2643,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3602,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1003,(R Z4144 u112 112),Z1003,Z1003⟩,(R u100 Z1826 100),Z2648⟩,⟨⟨(R u65 Z402 65),Z3873,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1229 57),(R u100 Z2043 100),Z2791⟩,⟨⟨Z574,Z3972,Z574,Z574⟩,Z1409,Z2230,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,Z2389,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1054 u69 69),Z4160,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1866,Z2682⟩,⟨⟨Z454,Z3904,Z454,Z454⟩,(R Z1291 u58 58),(R u121 Z2100 121),Z2818⟩,⟨⟨Z622,Z3998,Z622,Z622⟩,Z1439,Z2276,(R Z3102 u122 122)⟩,⟨⟨Z872,Z4071,Z872,Z872⟩,(R (R u96 Z1636 96) u128 128),(R u57 Z2496 57),Z3380⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3780,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1105,Z1905,Z2706⟩,⟨⟨Z490,(R Z3924 u112 112),Z490,Z490⟩,(R Z1344 u59 59),(R Z2141 u58 58),(R Z2857 u127 127)⟩,⟨⟨(R u70 Z677 70),Z4015,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1478,Z2329,(R u121 Z3138 121)⟩,⟨⟨Z900,(R Z4089 u127 127),Z900,Z900⟩,Z1687,Z2537,Z3470⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3830,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u7 Z1965 7),Z2755⟩,⟨⟨Z526,Z3944,Z526,Z526⟩,Z1379,(R Z2194 u59 59),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z730 71),Z4033,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2363,(R Z3237 u59 59)⟩,⟨⟨Z942,Z4128,Z942,Z942⟩,Z1746,(R Z2592 u122 122),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z4148,Z1022,Z1022⟩,(R u100 Z1833 100),Z2656⟩,⟨⟨(R u65 Z412 65),Z3880,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1235 57),(R u57 Z2067 57),Z2796⟩,⟨⟨Z579,Z3976,Z579,Z579⟩,(R u96 Z1413 96),Z2239,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z834 65),Z4057,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1563 96),Z2401,Z3335⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R u6 Z1073 6),(R Z4164 u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1881,Z2686⟩,⟨⟨Z463,Z3908,Z463,Z463⟩,(R Z1295 u58 58),(R u121 Z2107 121),Z2823⟩,⟨⟨Z633,Z4003,Z633,Z633⟩,Z1452,Z2300,(R u57 Z3106 57)⟩,⟨⟨Z878,Z4075,Z878,Z878⟩,Z1640,(R u57 Z2503 57),Z3386⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3786,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1124 7),(R u6 Z1925 6),Z2721⟩,⟨⟨Z501,Z3928,Z501,Z501⟩,(R Z1348 u59 59),Z2154,Z2863⟩,⟨⟨(R u7 Z701 7),Z4021,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2333,Z3158⟩,⟨⟨Z913,Z4116,Z913,Z913⟩,(R Z1715 u36 36),Z2554,Z3500⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3839,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,(R u71 Z1988 71),Z2764⟩,⟨⟨Z549,Z3952,Z549,Z549⟩,Z1389,Z2214,(R u57 Z2928 57)⟩,⟨⟨Z752,Z4039,Z752,Z752⟩,(R u96 Z1519 96),(R Z2376 u112 112),(R u64 Z3269 64)⟩,⟨⟨Z950,(R Z4132 u112 112),Z950,Z950⟩,(R Z1769 u36 36),(R Z2616 u59 59),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,(R Z4152 u127 127),Z1037,Z1037⟩,(R u100 Z1842 100),Z2674⟩,⟨⟨Z431,Z3884,Z431,Z431⟩,(R u121 Z1252 121),(R u57 Z2076 57),Z2802⟩,⟨⟨Z596,Z3980,Z596,Z596⟩,Z1417,Z2253,(R u64 Z3069 64)⟩,⟨⟨Z845,Z4061,Z845,Z845⟩,(R Z1586 u127 127),(R (R Z2431 u112 112) u127 127),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),Z1889,(R u100 Z2690 100)⟩,⟨⟨Z472,Z3912,Z472,Z472⟩,(R Z1317 u122 122),Z2119,Z2836⟩,⟨⟨(R u70 Z661 70),Z4007,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,Z2309,(R u57 Z3116 57)⟩,⟨⟨Z886,Z4081,Z886,Z886⟩,(R u1 Z1659 1),(R u121 Z2519 121),Z3427⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3792,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2730⟩,⟨⟨Z507,Z3932,Z507,Z507⟩,Z1370,(R Z2167 u122 122),Z2901⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,Z2340,Z3204⟩,⟨⟨Z926,Z4120,Z926,Z926⟩,(R u100 Z1722 100),(R Z2563 u58 58),Z3515⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3858,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1204 96),(R u71 Z1997 71),Z2780⟩,⟨⟨Z557,Z3962,Z557,Z557⟩,(R Z1400 u32 32),Z2220,(R u121 Z2937 121)⟩,⟨⟨(R u96 Z777 96),Z4043,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1525,(R Z2381 u112 112),(R u64 Z3276 64)⟩,⟨⟨Z975,Z4136,Z975,Z975⟩,(R u100 Z1777 100),Z2639,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3710,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1045,Z4156,Z1045,Z1045⟩,(R u100 Z1849 100),Z2678⟩,⟨⟨Z443,Z3900,Z443,Z443⟩,(R u121 Z1260 121),(R u57 Z2083 57),Z2807⟩,⟨⟨Z609,Z3988,Z609,Z609⟩,Z1421,(R u100 Z2263 100),Z3098⟩,⟨⟨Z856,Z4067,Z856,Z856⟩,(R u96 Z1625 96),Z2457,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),(R Z1900 u69 69),Z2700⟩,⟨⟨Z478,Z3920,Z478,Z478⟩,(R Z1321 u122 122),Z2132,Z2845⟩,⟨⟨(R u70 Z670 70),Z4011,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,Z2325,(R u57 Z3123 57)⟩,⟨⟨Z895,Z4085,Z895,Z895⟩,(R u65 Z1676 65),(R u121 Z2528 121),Z3445⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3806,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2751⟩,⟨⟨Z521,Z3936,Z521,Z521⟩,Z1374,Z2177,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z723 71),Z4029,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1510 96),Z2348,(R Z3209 u122 122)⟩,⟨⟨Z933,(R Z4124 u112 112),Z933,Z933⟩,(R u100 Z1731 100),Z2586,Z3548⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3863,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1220 57),(R u71 Z2003 71),Z2784⟩,⟨⟨Z565,Z3967,Z565,Z565⟩,Z1405,Z2224,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z802 1),(R Z4047 u127 127),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1545,Z2385,Z3318⟩,⟨⟨Z998,(R Z4140 u112 112),Z998,Z998⟩,Z1784,Z2644,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,(R Z4145 u112 112),Z1004,Z1004⟩,(R u100 Z1827 100),Z2649⟩,⟨⟨(R u65 Z405 65),Z3874,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),(R u100 Z2049 100),Z2792⟩,⟨⟨Z576,Z3973,Z576,Z576⟩,Z1410,Z2233,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z828 65),Z4054,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1553,Z2394,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3718,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1056 u69 69),(R Z4161 u127 127),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1869,(R u100 Z2683 100)⟩,⟨⟨Z457,Z3905,Z457,Z457⟩,(R Z1292 u58 58),(R u121 Z2102 121),Z2819⟩,⟨⟨Z625,(R Z3999 u112 112),Z625,Z625⟩,Z1442,Z2294,(R Z3103 u128 128)⟩,⟨⟨Z873,Z4072,Z873,Z873⟩,(R (R u96 Z1637 96) u128 128),(R u57 Z2497 57),Z3382⟩⟩,⟨⟨⟨Z188,Z3782,Z188,Z188⟩,Z1110,(R u6 Z1912 6),Z2710⟩,⟨⟨Z493,Z3925,Z493,Z493⟩,(R Z1345 u59 59),(R Z2142 u58 58),(R Z2858 u127 127)⟩,⟨⟨(R u70 Z679 70),Z4016,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1479,Z2330,(R u121 Z3148 121)⟩,⟨⟨Z902,Z4113,Z902,Z902⟩,Z1693,Z2541,Z3481⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3833,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2758⟩,⟨⟨Z527,Z3946,Z527,Z527⟩,Z1383,(R Z2195 u59 59),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2365,(R u64 Z3265 64)⟩,⟨⟨Z945,Z4129,Z945,Z945⟩,Z1760,(R Z2593 u122 122),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1025 u5 5),Z4149,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1836 100),Z2658⟩,⟨⟨Z417,Z3881,Z417,Z417⟩,(R u121 Z1246 121),(R u57 Z2070 57),Z2797⟩,⟨⟨Z580,(R Z3977 u127 127),Z580,Z580⟩,(R u96 Z1414 96),Z2242,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z835 65),Z4058,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1565 96),Z2419,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1076 6),Z4165,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,(R u100 Z2687 100)⟩,⟨⟨Z466,Z3909,Z466,Z466⟩,Z1300,(R u121 Z2109 121),Z2824⟩,⟨⟨(R u6 Z638 6),Z4004,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1453,Z2301,(R u57 Z3110 57)⟩,⟨⟨Z880,(R Z4076 u127 127),Z880,Z880⟩,(R u1 Z1644 1),(R u57 Z2505 57),Z3412⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2722⟩,⟨⟨Z503,Z3929,Z503,Z503⟩,Z1365,Z2161,(R u64 Z2868 64)⟩,⟨⟨(R u7 Z703 7),Z4022,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2334,(R Z3183 u58 58)⟩,⟨⟨Z916,Z4117,Z916,Z916⟩,(R Z1716 u36 36),Z2557,Z3508⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3840,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u96 Z1198 96),(R u71 Z1991 71),Z2770⟩,⟨⟨Z551,Z3958,Z551,Z551⟩,Z1390,Z2217,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z763 u32 32),(R Z4040 u112 112),(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1520 96),(R Z2377 u112 112),(R u64 Z3270 64)⟩,⟨⟨Z951,Z4133,Z951,Z951⟩,(R u100 Z1773 100),(R Z2618 u59 59),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1039,Z4153,Z1039,Z1039⟩,(R u100 Z1846 100),Z2675⟩,⟨⟨Z433,Z3886,Z433,Z433⟩,(R u121 Z1255 121),(R u57 Z2078 57),Z2803⟩,⟨⟨Z599,Z3982,Z599,Z599⟩,(R u96 Z1418 96),(R u100 Z2257 100),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z847,(R Z4062 u127 127),Z847,Z847⟩,(R u96 Z1618 96),(R (R Z2432 u112 112) u127 127),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),Z1890,Z2691⟩,⟨⟨Z473,Z3917,Z473,Z473⟩,(R Z1318 u122 122),Z2121,Z2838⟩,⟨⟨(R u70 Z664 70),Z4008,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,Z2315,(R u57 Z3117 57)⟩,⟨⟨Z889,(R Z4082 u112 112),Z889,Z889⟩,(R u65 Z1670 65),(R u121 Z2522 121),Z3433⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3801,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2733⟩,⟨⟨Z510,Z3933,Z510,Z510⟩,Z1371,(R Z2168 u122 122),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z717 71),Z4026,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1505 u32 32),Z2341,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z928,Z4121,Z928,Z928⟩,Z1725,(R Z2565 u58 58),Z3517⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3859,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1207 96),(R u71 Z1999 71),Z2781⟩,⟨⟨Z560,(R Z3963 u112 112),Z560,Z560⟩,(R u96 Z1402 96),Z2221,(R u121 Z2938 121)⟩,⟨⟨(R Z787 u112 112),Z4044,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1526,Z2382,(R u64 Z3278 64)⟩,⟨⟨Z977,Z4137,Z977,Z977⟩,(R u100 Z1778 100),Z2641,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3712,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1048,(R Z4157 u127 127),Z1048,Z1048⟩,(R u100 Z1850 100),(R u100 Z2679 100)⟩,⟨⟨Z450,Z3901,Z450,Z450⟩,(R u121 Z1261 121),(R u121 Z2093 121),Z2808⟩,⟨⟨Z612,Z3994,Z612,Z612⟩,Z1428,(R u100 Z2264 100),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z858,Z4068,Z858,Z858⟩,(R u96 Z1627 96),Z2488,Z3373⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,(R u70 Z1100 70),(R Z1901 u69 69),Z2701⟩,⟨⟨Z480,Z3921,Z480,Z480⟩,Z1322,Z2135,(R Z2853 u127 127)⟩,⟨⟨(R u70 Z673 70),Z4012,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1475,Z2326,(R u57 Z3124 57)⟩,⟨⟨Z896,Z4086,Z896,Z896⟩,(R u65 Z1679 65),(R u121 Z2529 121),Z3446⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3808,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2752⟩,⟨⟨Z522,(R Z3937 u127 127),Z522,Z522⟩,Z1375,Z2185,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z726 71),Z4030,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1511 96),Z2360,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z935,Z4125,Z935,Z935⟩,(R u100 Z1733 100),(R Z2588 u122 122),Z3563⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3864,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R u71 Z2004 71),Z2787⟩,⟨⟨Z566,Z3968,Z566,Z566⟩,(R u96 Z1406 96),Z2226,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z806 1),Z4048,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1546,Z2386,Z3319⟩,⟨⟨Z999,(R Z4141 u112 112),Z999,Z999⟩,Z1786,Z2645,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1013,(R (R Z4146 u112 112) u127 127),Z1013,Z1013⟩,(R u100 Z1830 100),Z2651⟩,⟨⟨(R u65 Z408 65),Z3875,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1232 57),(R Z2061 u112 112),Z2793⟩,⟨⟨Z577,Z3974,Z577,Z577⟩,Z1411,Z2235,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z830 65),(R Z4055 u112 112),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1561 96),Z2395,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3719,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1065 6),Z4162,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1874 u5 5),Z2684⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,(R Z1293 u58 58),(R u121 Z2104 121),Z2820⟩,⟨⟨(R Z627 u69 69),(R Z4000 u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1450,Z2297,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z875,Z4073,Z875,Z875⟩,(R (R u96 Z1638 96) u128 128),(R u57 Z2499 57),Z3384⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R u6 Z1915 6),Z2712⟩,⟨⟨Z495,Z3926,Z495,Z495⟩,(R Z1346 u59 59),(R Z2143 u58 58),Z2859⟩,⟨⟨Z686,Z4017,Z686,Z686⟩,Z1480,Z2331,(R u121 Z3149 121)⟩,⟨⟨Z905,Z4114,Z905,Z905⟩,Z1701,Z2547,Z3483⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3835,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1187 u32 32),(R u7 Z1974 7),Z2759⟩,⟨⟨Z529,Z3948,Z529,Z529⟩,Z1384,Z2203,(R u57 Z2926 57)⟩,⟨⟨Z735,Z4037,Z735,Z735⟩,Z1517,Z2372,(R u64 Z3266 64)⟩,⟨⟨Z947,Z4130,Z947,Z947⟩,Z1763,Z2594,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1027 u5 5),Z4150,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1837 100),Z2660⟩,⟨⟨Z421,Z3882,Z421,Z421⟩,(R u121 Z1249 121),(R u57 Z2072 57),Z2800⟩,⟨⟨Z583,(R Z3978 u127 127),Z583,Z583⟩,Z1415,(R u100 Z2251 100),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z837 65),Z4059,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1566 96),Z2421,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1077 6),(R Z4166 u127 127),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1884,Z2688⟩,⟨⟨Z468,Z3910,Z468,Z468⟩,Z1301,Z2112,Z2833⟩,⟨⟨(R u6 Z650 6),Z4005,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1454,Z2302,(R u57 Z3111 57)⟩,⟨⟨Z882,Z4079,Z882,Z882⟩,(R u1 Z1649 1),(R u57 Z2506 57),Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2726⟩,⟨⟨Z504,Z3930,Z504,Z504⟩,Z1367,(R Z2164 u122 122),Z2889⟩,⟨⟨(R u7 Z706 7),Z4023,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2335,Z3192⟩,⟨⟨Z921,Z4118,Z921,Z921⟩,(R u100 Z1720 100),Z2560,Z3509⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3841,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1200 96),(R u71 Z1993 71),Z2771⟩,⟨⟨Z553,Z3959,Z553,Z553⟩,Z1391,Z2218,(R u121 Z2935 121)⟩,⟨⟨(R u96 Z768 96),Z4041,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1522 96),(R Z2378 u112 112),(R u64 Z3272 64)⟩,⟨⟨Z960,Z4134,Z960,Z960⟩,(R u100 Z1774 100),(R Z2620 u59 59),Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1041,Z4154,Z1041,Z1041⟩,(R u100 Z1847 100),(R u100 Z2676 100)⟩,⟨⟨Z437,Z3896,Z437,Z437⟩,(R u121 Z1257 121),(R u57 Z2080 57),Z2805⟩,⟨⟨(R Z601 u5 5),Z3984,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1419 96),(R u100 Z2258 100),Z3087⟩,⟨⟨Z849,Z4063,Z849,Z849⟩,(R u96 Z1619 96),(R (R Z2433 u112 112) u127 127),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),Z1892,(R u100 Z2692 100)⟩,⟨⟨Z474,Z3918,Z474,Z474⟩,(R Z1319 u122 122),Z2122,Z2839⟩,⟨⟨(R u70 Z667 70),Z4009,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,Z2323,(R u57 Z3118 57)⟩,⟨⟨Z892,Z4083,Z892,Z892⟩,(R u65 Z1673 65),(R u121 Z2523 121),Z3437⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3803,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2747⟩,⟨⟨Z516,Z3934,Z516,Z516⟩,Z1372,(R Z2169 u122 122),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z720 71),Z4027,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1508 96),Z2342,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z929,(R Z4122 u127 127),Z929,Z929⟩,Z1727,(R Z2567 u58 58),Z3519⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3861,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,(R u71 Z2000 71),Z2782⟩,⟨⟨Z561,(R Z3964 u112 112),Z561,Z561⟩,Z1403,Z2222,(R u121 Z2939 121)⟩,⟨⟨Z792,Z4045,Z792,Z792⟩,Z1532,Z2383,(R u64 Z3281 64)⟩,⟨⟨Z978,Z4138,Z978,Z978⟩,(R u100 Z1780 100),Z2642,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3713,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1051 u69 69),Z4158,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1851 100),Z2680⟩,⟨⟨Z451,Z3902,Z451,Z451⟩,Z1263,(R u121 Z2096 121),Z2811⟩,⟨⟨Z616,Z3995,Z616,Z616⟩,Z1430,Z2265,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z860,(R Z4069 u112 112),Z860,Z860⟩,(R u96 Z1634 96),(R u57 Z2490 57),Z3375⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3776,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u70 Z1102 70),(R Z1902 u69 69),Z2703⟩,⟨⟨Z481,Z3922,Z481,Z481⟩,Z1328,(R Z2138 u58 58),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z674 70),(R Z4013 u127 127),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1476,Z2327,(R u121 Z3136 121)⟩,⟨⟨Z897,Z4087,Z897,Z897⟩,(R u65 Z1681 65),(R u121 Z2531 121),Z3449⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3817,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z2753⟩,⟨⟨Z524,(R Z3938 u127 127),Z524,Z524⟩,Z1377,(R Z2191 u59 59),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z727 71),(R Z4031 u127 127),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2361,(R u64 Z3220 64)⟩,⟨⟨Z937,Z4126,Z937,Z937⟩,Z1736,(R Z2589 u122 122),Z3564⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),Z2005,Z2788⟩,⟨⟨Z567,Z3970,Z567,Z567⟩,(R u96 Z1407 96),Z2227,(R u121 Z2943 121)⟩,⟨⟨Z814,Z4049,Z814,Z814⟩,Z1547,Z2387,Z3320⟩,⟨⟨Z1001,(R Z4142 u112 112),Z1001,Z1001⟩,Z1789,Z2646,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
