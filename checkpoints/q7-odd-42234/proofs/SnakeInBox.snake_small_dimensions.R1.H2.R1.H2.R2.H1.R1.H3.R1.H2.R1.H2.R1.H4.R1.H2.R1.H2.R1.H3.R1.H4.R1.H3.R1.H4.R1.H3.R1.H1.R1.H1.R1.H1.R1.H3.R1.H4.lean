import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304224751857) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 10200743953) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372719) (lf 105181121531399715726917660)) (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 128654135607336) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 141302345375905)) (node (node (lf 118209782145171) (lf 3162463) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163456660) (lf 13422608456) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241787981) (lf 68726792429645)) (node (node (lf 2214846491) (lf 12483338298) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 6241820741) (lf 132507057856721))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 88858040197222780681601030) (lf 14362001425) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588483047582) (lf 139103053717661)) (node (node (lf 1450129) (lf 3424565) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 131953475846196) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 130307497435301)) (node (node (lf 101715094462601) (lf 3457383) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558581) (lf 119861129461846) (lf 35737953558581) (lf 35737953558581)) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 12819095703) (lf 15704563818) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 122060220711062) (lf 16712007864))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 16912449553) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744825) (lf 123710025195735)) (node (node (lf 29139004497941) (lf 3277119) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 138550679928886) (lf 62126769446959) (lf 62126769446959)) (lf 5436416071) (lf 128108474212521)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953443865) (lf 139652607492186) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 62129856897071)) (node (node (lf 123708011454621) (lf 12080021511) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 8120868889) (lf 1711436585126035516))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 128653061865496) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 9371954918371161129118)) (node (node (lf 7822230220957683957892) (lf 3342663) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320592) (lf 116561118134336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1663051) (lf 131407411765419)) (node (node (lf 6241394717) (lf 3441023) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184565) (lf 16643981414) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353741) (lf 1144046262788145326)) (node (node (lf 55528357404707) (lf 15033171975) (lf 55528357404707) (lf 55528357404707)) (lf 35738356244535) (lf 14967070923) (lf 140203773386943)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224686273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 12080021521) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117023) (lf 123709890977949)) (node (node (lf 1695879) (lf 3424553) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (lf 125907840311491) (lf 9445746397716005126304)) (node (node (lf 7896026202252887867526) (lf 3473761) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1396146674501730326) (lf 138551887888456) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7315628109) (lf 132507057873125)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 104466222637226) (lf 14832803989) (lf 9445818464107210014928))) (node (node (node (lf 1122437) (lf 3293443) (lf 1122437) (lf 1122437)) (node (lf 100617059360931) (lf 15033171985) (lf 100617059360931) (lf 100617059360931)) (lf 35738356162593) (lf 9298167940976811278492)) (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 102266795671606) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 129757741613220)) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953558569) (lf 128657222615126) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 9298240007368016167116)) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 5839167513) (lf 1024107))) (node (node (node (lf 110512261243017) (lf 3326221) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 92369177608216) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728441) (lf 123710025162959)) (node (node (lf 86321931657363) (lf 3440961) (lf 86321931657363) (lf 86321931657363)) (node (lf 91880723694654925561987088) (lf 116560715481146) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 120409073901723) (lf 3473785) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 131956428636256) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 69826438291503)) (node (node (lf 8265006124671624773776) (lf 12482723847) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 8120770585) (lf 139104127525053))) (node (node (node (lf 1679493) (lf 3244315) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 139648178307096) (lf 129204361715875) (lf 129204361715875)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 30238650327059) (lf 3211601) (lf 30238650327059) (lf 30238650327059)) (node (lf 1387141674337476644) (lf 125357211287616) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 129206509478091) (lf 129758144315562)) (node (node (lf 10805813403) (lf 1089543) (lf 10805813403) (lf 10805813403)) (node (lf 106115288604825) (lf 136355146301546) (lf 106115288604825) (lf 106115288604825)) (lf 8855446076609906966672) (lf 62129856716849)) (node (node (lf 55528894308389) (lf 835591) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 999920078253801626) (lf 1153061708313116862)))) (node (node (node (node (lf 1204359) (lf 141303956119745) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 12482723857) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 139103053766861)) (node (node (lf 927837191354318982) (lf 3244331) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 109963242962996) (lf 12684992677) (lf 12684992677)) (lf 125908377215173) (lf 59930162274341)) (node (node (lf 18143619768341) (lf 3391845) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 139104127639781)) (node (node (lf 86441664369572614550798358) (lf 14630821978) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466155389082) (lf 1761367) (lf 9445818464106941382832))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 835601) (lf 819750800901554310) (lf 819750800901554310)) (lf 11806208975238779568160) (lf 53332690034775)) (node (node (lf 1220755) (lf 3506487) (lf 1220755) (lf 1220755)) (node (lf 12819226795) (lf 117659958689846) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 1612349146650951718)) (node (node (lf 828750302635278472) (lf 3342703) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 66524279136297) (lf 139652339056726) (lf 66524279136297) (lf 66524279136297)) (lf 100949364644900102929465414) (lf 9298226494919463764140)) (node (node (lf 53330676293661) (lf 17046741118) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 8120885321) (lf 1040475))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 105563317338136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695665) (lf 140202833862815)) (node (node (lf 117110136283283) (lf 3178821) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 125356808634426) (lf 132503030849705) (lf 132503030849705)) (lf 128106595131529) (lf 1117020815994978472)) (node (node (lf 981886983818403986) (lf 3219847) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288719529) (lf 15301656676) (lf 106115288719529) (lf 106115288719529)) (lf 101553310987325458780586000) (lf 132507192090799)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 6241869851) (lf 1153060608667254972))) (node (node (node (lf 918828892453732484) (lf 3490079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 105564391079976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1663171) (lf 6510223393)) (node (node (lf 84023517438318590189256710) (lf 3391829) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608667668) (lf 136352327729216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509461699) (lf 68727060930667)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (node (lf 7084382990303170461848) (lf 138554572243056) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1745043) (lf 1657386792661942320)) (node (node (lf 88255274414894044026257412) (lf 16107044871) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956063) (lf 53332555816989) (lf 141304359002337)))) (node (node (node (node (lf 1597587) (lf 9482770506746634698944) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 13422362641) (lf 56628540153895) (lf 56628540153895)) (lf 7084410014100092207262) (lf 123709890928797)) (node (node (lf 401425) (lf 3244337) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (lf 8412670170696942895236) (lf 1603340847750348836)) (node (node (lf 88520954929301) (lf 3539301) (lf 88520954929301) (lf 88520954929301)) (node (lf 101167352037526) (lf 131955623329876) (lf 101167352037526) (lf 101167352037526)) (lf 15906513101) (lf 139104127639725)) (node (node (lf 14966595743) (lf 15301910628) (lf 14966595743) (lf 14966595743)) (lf 35738222026781) (lf 14967038151) (lf 141303956185273))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 16107044881) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691421881) (lf 69825364451415)) (node (node (lf 1220629) (lf 3440955) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 12214648886) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 132506789388489)) (node (node (lf 50029859659795) (lf 3457393) (lf 50029859659795) (lf 50029859659795)) (node (lf 66524816023605) (lf 128657491050586) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 69826572574827)) (node (node (lf 123705863954585) (lf 10200743943) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 8120967253) (lf 745531))) (node (node (node (lf 630813) (lf 3522835) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 119856968712216) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 140202699612319)) (node (node (lf 117110136348821) (lf 3162439) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 136351925076026) (lf 132504104607917) (lf 132504104607917)) (lf 8560226109437932765320) (lf 13355938164705535279146)) (node (node (lf 1946378261) (lf 3473789) (lf 1946378261) (lf 1946378261)) (node (lf 136901614297257) (lf 138553766936676) (lf 136901614297257) (lf 136901614297257)) (lf 132505178595529) (lf 140203773485231)) (node (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 122610379350171) (lf 1720444884026638398))) (node (node (node (lf 385055) (lf 3195173) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 119858042454056) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 141302345490641)) (node (node (lf 100615985504407) (lf 3359067) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366442524836) (lf 117661166649416) (lf 103366442524836) (lf 103366442524836)) (lf 1053955576194228418) (lf 62129722662989)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (node (lf 9150449853405433495704) (lf 139654889193596) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1794243) (lf 132507192107185)) (node (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 68725987057693) (lf 141304358969537))))) (node (node (node (node (node (lf 286739) (lf 141304224751841) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 10201735192) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372703) (lf 123709890978005)) (node (node (lf 1695889) (lf 3326247) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 131952670539816) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 1153045214564942032)) (node (node (lf 118209782210711) (lf 3318163) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 128656283091016) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 68726792429613)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 5704818709) (lf 132507057660081))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 9371806279240076607646) (lf 9298167940976811344076)) (node (node (lf 1712273) (lf 3473717) (lf 1712273) (lf 1712273)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 129757943210180)) (node (node (lf 88520954912905) (lf 3506535) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772813353) (lf 123159664394326) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 139104396091565)) (node (node (lf 14966579351) (lf 16107044869) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 6510272597) (lf 140754200363192))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 16912621692) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 123710025195727)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605737) (lf 139650191573046) (lf 35737416605737) (lf 35737416605737)) (lf 5436416069) (lf 136905372803273)) (node (node (lf 102814874558611) (lf 3408249) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023593) (lf 125359358771296) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 69826572574799)) (node (node (lf 123708011454617) (lf 12080701492) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 8120967241) (lf 141304224653533))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 131951596797976) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 9371954918370892693662)) (node (node (lf 1237015) (lf 3440973) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 117660629778496) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50032947060803) (lf 130857723322570)) (node (node (lf 4093878293) (lf 3473791) (lf 4093878293) (lf 4093878293)) (node (lf 101716973658265) (lf 16912449638) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353737) (lf 1144045712696787118)) (node (node (lf 55528894275619) (lf 15033491552) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244527) (lf 14967070875) (lf 140754603065566)))) (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 12080783412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 121510733455565)) (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 100067638165556) (lf 11879686309) (lf 11879686309)) (lf 125908377182403) (lf 1153045214564843680)) (node (node (lf 7896026205551489900678) (lf 3490145) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437260579666835849238) (lf 139651399532616) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 100344827939109294114947140) (lf 139104396091627)) (node (node (lf 6375596059) (lf 14362001413) (lf 6375596059) (lf 6375596059)) (lf 104466222637210) (lf 14295802005) (lf 9445818464107210014896))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 15033573472) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738221944865) (lf 9298154428528259072156)) (node (node (lf 1234000593027235859) (lf 3408183) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12819243183) (lf 105565330604086) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 1062977070777794724)) (node (node (lf 720660063086346376) (lf 3309933) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953558553) (lf 131955757547606) (lf 35737953558553) (lf 35737953558553)) (lf 6375989319) (lf 9298240007368016167084)) (node (node (lf 35736342749209) (lf 16912449541) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311901) (lf 6510272585) (lf 1024091))) (node (node (node (lf 6198790635083801870468) (lf 3162383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 98966247473176) (lf 128105521160357) (lf 128105521160357)) (lf 106115557105825) (lf 140202833862871)) (node (node (lf 99516071190675) (lf 3473729) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 117660227125306) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455614601) (lf 1117024664621449416)) (node (node (lf 120409073868947) (lf 3506553) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107974313) (lf 136354475212896) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192783) (lf 110621361574202983892762670)) (node (node (lf 8265006124671624741008) (lf 12483354682) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472877) (lf 1794139) (lf 140754468831452))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 98967321215016) (lf 129205167055019) (lf 129205167055019)) (lf 1614019) (lf 6510321745)) (node (node (lf 47832446984211) (lf 3244369) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387141674337476628) (lf 12885737536) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 120410282221763) (lf 130857655943338)) (node (node (lf 10537361557) (lf 1106053) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184553) (lf 138554169589866) (lf 136902151184553) (lf 136902151184553)) (lf 1761493) (lf 62129722499121)) (node (node (lf 55528894341157) (lf 1106022) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 1810525) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 141303419248833) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 12483436602) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 139103053766813)) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 116560312827956) (lf 15906218149) (lf 15906218149)) (lf 125908377247941) (lf 195720318328900)) (node (node (lf 13745439023113) (lf 3424613) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 125358553464916) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 130307900350669)) (node (node (lf 10805829787) (lf 15033171973) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 6376054855) (lf 9445818463007429755056))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 1187942) (lf 1384489) (lf 1384489)) (lf 11806208975238779502624) (lf 53332690034767)) (node (node (lf 10403111059) (lf 3522871) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (lf 927851487757353094) (lf 196819494158374)) (node (node (lf 828750302635262088) (lf 3375473) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 66524279136281) (lf 123159932829786) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 53330676293657) (lf 1187847) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 5839069209) (lf 1040443))) (node (node (node (lf 630801) (lf 3326223) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 109961363914776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197630113) (lf 122610245099727)) (node (node (lf 99516339658901) (lf 3195205) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 12483084346) (lf 132504104607919) (lf 132504104607919)) (lf 128107132035209) (lf 1117024664621220008)) (node (node (lf 981886983952621714) (lf 3391869) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115288719513) (lf 128658162139236) (lf 106115288719513) (lf 106115288719513)) (lf 114912858317001) (lf 140203907735759)) (node (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 6376087579) (lf 139104060407996))) (node (node (node (lf 253969) (lf 3178785) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 109962437656616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 12986944728738600452128)) (node (node (lf 87421443301523) (lf 3490133) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447589) (lf 138551351017536) (lf 103916265447589) (lf 103916265447589)) (lf 129207314800843) (lf 68726792478821)) (node (node (lf 12684894365) (lf 10201636888) (lf 12684894365) (lf 12684894365)) (node (lf 9150449853405433594024) (lf 139654083887216) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1794263) (lf 1657386792527724592)) (node (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 68725718605909) (lf 141304359002305)))) (node (node (node (node (lf 1597603) (lf 9482770504547611443392) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 13422960712) (lf 56628003266595) (lf 56628003266595)) (lf 9371810785588751548590) (lf 139103322218701)) (node (node (lf 663569) (lf 3260721) (lf 663569) (lf 663569)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 130307766132933)) (node (node (lf 84122774184073) (lf 3359079) (lf 84122774184073) (lf 84122774184073)) (node (lf 855785096552431766) (lf 136353669906516) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 139104396091621)) (node (node (lf 10671579287) (lf 835589) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 14967038103) (lf 17181909224))) (node (node (node (lf 1122439) (lf 3211529) (lf 1122439) (lf 1122439)) (node (lf 10920724715757726105608) (lf 16107315312) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421873) (lf 69825364418639)) (node (node (lf 29138736029715) (lf 3178813) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 128655075131446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 132506789388457)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638497305) (lf 131956025983066) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 62129856929871)) (node (node (lf 123708011454623) (lf 10201653272) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 6510256153) (lf 2072701))) (node (node (node (lf 630829) (lf 3195157) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 123155503644696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 140202699579599)) (node (node (lf 6641530511650192507012) (lf 3211591) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607913) (lf 138550948364346) (lf 132504104607913) (lf 132504104607913)) (lf 1044945627757707400) (lf 131407546245323)) (node (node (lf 4093878299) (lf 3539325) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297241) (lf 139653278580836) (lf 136901614297241) (lf 136901614297241)) (lf 132506252353743) (lf 1144046262788374734)) (node (node (lf 93469629776035) (lf 14362402902) (lf 93469629776035) (lf 93469629776035)) (lf 9298010295745849426076) (lf 14832853195) (lf 141304358887647))) (node (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 123156577386536) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 141302345490593)) (node (node (lf 118208171548823) (lf 3391835) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524820) (lf 119860189937736) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173398212802) (lf 62129722662957)) (node (node (lf 14832607389) (lf 12214255621) (lf 14832607389) (lf 14832607389)) (lf 9150449853405299277976) (lf 1794195) (lf 141303419363561)) (node (node (lf 125905692565667) (lf 16912539772) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 68725718556749) (lf 141304358904033))))) (node (node (node (node (node (lf 548883) (lf 141304224751809) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 11274616849) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117047) (lf 123709890977997)) (node (node (lf 1302663) (lf 3375401) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (lf 117111478853827) (lf 1013431976714698912)) (node (node (lf 6715326495144419672198) (lf 3342687) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1396149973103861798) (lf 131954818023496) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241755205) (lf 110016824881924623630434348)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 1531274456545656852) (lf 141303419314385))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 14630469649) (lf 100616656707747) (lf 100616656707747)) (lf 1581121) (lf 8265136760400524181660)) (node (node (lf 1204243) (lf 3506485) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 138550545711156) (lf 7449600047) (lf 7449600047)) (lf 56630151012419) (lf 129757943210148)) (node (node (lf 101715631349909) (lf 3539303) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772813337) (lf 125358687682646) (lf 31339772813337) (lf 31339772813337)) (lf 5436465223) (lf 139104127590605)) (node (node (lf 14966841503) (lf 16107217008) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 5839167561) (lf 140754200363192))) (node (node (node (lf 40134926082057) (lf 3260685) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 17046683665) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744801) (lf 140202833862875)) (node (node (lf 46732801187861) (lf 3375425) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 105565599039546) (lf 62126769446957) (lf 62126769446957)) (lf 4899512329) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3424633) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023577) (lf 15033221216) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 69826438324327)) (node (node (lf 7084274890716363292816) (lf 12214255623) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 6510157849) (lf 141304224653501))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 136349643374616) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 9371950412022486253726)) (node (node (lf 30238650343447) (lf 3359055) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827363070096) (lf 119859653066816) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 50033081278531) (lf 130857723322538)) (node (node (lf 6241361941) (lf 3539327) (lf 6241361941) (lf 6241361941)) (node (lf 136901614280873) (lf 17046683750) (lf 136901614280873) (lf 136901614280873)) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 29140078370853) (lf 15301640199) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 122610245001371) (lf 140754603065534)))) (node (node (node (node (lf 1335429) (lf 141303956250849) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 12214255633) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309471) (lf 139103053766869)) (node (node (lf 1695903) (lf 3522857) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 117111747322053) (lf 1153045214430625952)) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396149973036613654) (lf 117661971955796) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14027432139) (lf 132507057873101)) (node (node (lf 4228112407) (lf 14362386518) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 121510330671253) (lf 8892402629997261095088))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 819747502366670982) (lf 15301640209) (lf 819747502366670982) (lf 819747502366670982)) (lf 96716463925156082222497824) (lf 9298167940976408625308)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 109963377180726) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 196819964190790)) (node (node (lf 828750302635278484) (lf 3342701) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524816023607) (lf 136353804124246) (lf 66524816023607) (lf 66524816023607)) (lf 7449731143) (lf 8855504637150434525356)) (node (node (lf 53330676293663) (lf 16912523388) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810925) (lf 8120967255) (lf 1024059))) (node (node (node (lf 7379454313395251101828) (lf 3211535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 100065759117336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 123710025162911)) (node (node (lf 117108257235091) (lf 3522881) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 119859250413626) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147913) (lf 1117024664621449384)) (node (node (lf 837756402579759250) (lf 3539321) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107974297) (lf 138553498501216) (lf 101717107974297) (lf 101717107974297)) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 8265006124671490523280) (lf 12885426183) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472861) (lf 6376104027) (lf 140754468831420))) (node (node (node (lf 1679517) (lf 3440925) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 100066832859176) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 6510321697)) (node (node (lf 47832447049751) (lf 3342673) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387139475112755220) (lf 128655746220096) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 129206375243971) (lf 1941613)) (node (node (lf 12684861595) (lf 1187845) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184537) (lf 139653681234026) (lf 136902151184537) (lf 136902151184537)) (lf 1794261) (lf 1657386792662171728)) (node (node (lf 88253503491431971867082756) (lf 15704342535) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956087) (lf 53332555817045) (lf 141304359002361)))) (node (node (node (node (lf 1597575) (lf 9482770506747171700960) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 12885426193) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 123709890928845)) (node (node (lf 139273) (lf 3178801) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 117659824472116) (lf 15906349229) (lf 15906349229)) (lf 7822338331541218279556) (lf 195720318328868)) (node (node (lf 2214797333) (lf 3457381) (lf 2214797333) (lf 2214797333)) (node (lf 104465954168998) (lf 14227914836) (lf 104465954168998) (lf 104465954168998)) (lf 14027432133) (lf 130307900350637)) (node (node (lf 10805829783) (lf 15033475168) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 52232641372183) (lf 2039929))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238511067168) (lf 53332690034719)) (node (node (lf 1237139) (lf 3359035) (lf 1237139) (lf 1237139)) (node (lf 12819226791) (lf 123157516910646) (lf 12819226791) (lf 12819226791)) (lf 963880284776317062) (lf 1612349146650951718)) (node (node (lf 1269787) (lf 3408241) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 125358956118106) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 1957999)) (node (node (lf 87046200935750735069642768) (lf 1105937) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187757) (lf 8120885273) (lf 876635))) (node (node (node (lf 368645) (lf 3358995) (lf 368645) (lf 368645)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 140202699612375)) (node (node (lf 117108525703317) (lf 3227973) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766697) (lf 128655343566906) (lf 106114751766697) (lf 106114751766697)) (lf 1044949476249747652) (lf 1925227)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 131956697071716) (lf 136902151184567) (lf 136902151184567)) (lf 132505178595533) (lf 140203907735727)) (node (node (lf 11208532131) (lf 14227767303) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697964) (lf 12765570287955624935450) (lf 1153060608667254972))) (node (node (node (lf 385041) (lf 3211553) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 141302345490653)) (node (node (lf 100615582834835) (lf 3473751) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447573) (lf 139650862661696) (lf 103916265447573) (lf 103916265447573)) (lf 129207314768067) (lf 59930565189709)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (node (lf 9150449853405433594008) (lf 138555109113976) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1761475) (lf 132507192107241)) (node (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 96114251527134608856825886) (lf 68725987057749) (lf 141304358969585)))) (node (node (node (node (lf 873787397950718084) (lf 9482761497348356702400) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540137507) (lf 14227767313) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548574) (lf 139103322218653)) (node (node (lf 1187977) (lf 3375413) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 12080431156) (lf 4228259887) (lf 4228259887)) (lf 8412670172896167501956) (lf 130307766132901)) (node (node (lf 88520954929289) (lf 3408231) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465886920854) (lf 138552693194836) (lf 104465886920854) (lf 104465886920854)) (lf 15906480325) (lf 132507057823949)) (node (node (lf 12819095707) (lf 1089638) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 14430036119) (lf 140754200363192))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145800) (lf 16643981329) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744829) (lf 69825364418591)) (node (node (lf 46731190509587) (lf 3309885) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (lf 4899528773) (lf 136904835899593)) (node (node (lf 10404368998033204142098) (lf 3539313) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119913) (lf 136354072559706) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 69826572574823)) (node (node (lf 106113677893785) (lf 11274616839) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 8120868937) (lf 8389501021))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 125354526933016) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 140202699579551)) (node (node (lf 7822122132367603810436) (lf 3227975) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7084346957107568115856) (lf 139650460008506) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476249747592) (lf 131407546245291)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (node (lf 106115288703145) (lf 15704342630) (lf 106115288703145) (lf 106115288703145)) (lf 123709085556937) (lf 1144046262788374702)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 14832853147) (lf 141304358887615))) (node (node (node (lf 9961593105864873607174) (lf 3309861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 125355600674856) (lf 7315267629) (lf 7315267629)) (lf 55531042054213) (lf 123709890896033)) (node (node (lf 118209782161559) (lf 3195229) (lf 118209782161559) (lf 118209782161559)) (node (lf 101167217803412) (lf 123158724870216) (lf 101167217803412) (lf 101167217803412)) (lf 1679437) (lf 68727060930637)) (node (node (lf 8117414157133615939732) (lf 12214902838) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 981902380739608722) (lf 132507192074449)) (node (node (lf 125906229436579) (lf 17046683655) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 68725718556701) (lf 141304358904001))))) (node (node (node (node (node (lf 548899) (lf 141304224686305) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 11275477032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117039) (lf 139103322218715)) (node (node (lf 1433735) (lf 3408169) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 138549740404776) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 1153045214564941984)) (node (node (lf 7895918115861830975622) (lf 3408225) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1396149973103861782) (lf 136352864600136) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315497029) (lf 110016824868412175078228012)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 14832804037) (lf 132506789224625))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 100617059377319) (lf 14630920282) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260913) (lf 9298167940976811344028)) (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 127558718357668)) (node (node (lf 101715631349897) (lf 3359083) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524279136309) (lf 14362132566) (lf 66524279136309) (lf 66524279136309)) (lf 6376005711) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 16643981317) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 8120885333) (lf 1040509))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 17046839422) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171361) (lf 123710025195679)) (node (node (lf 83418980732527781374738436) (lf 3408193) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 109963645616186) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279021593) (lf 128657893703776) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 8264866511433774596240) (lf 12214919222) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 8120967193) (lf 141304224522429))) (node (node (node (lf 1417349) (lf 3195163) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 138548666662936) (lf 102816082649251) (lf 102816082649251)) (lf 13356277955) (lf 1843297)) (node (node (lf 47832447000599) (lf 3178833) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (lf 120410416455883) (lf 1071986469458493610)) (node (node (lf 85837127663781805736280084) (lf 1105925) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614280857) (lf 131957099724906) (lf 136901614280857) (lf 136901614280857)) (lf 8855378520966094717072) (lf 62129856946225)) (node (node (lf 55528357437477) (lf 15301927012) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 14698504347) (lf 140754602934462)))) (node (node (node (node (lf 1597573) (lf 141303956250817) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 12215001142) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 121510733455517)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 105565196386356) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 1876069)) (node (node (lf 1253401) (lf 3375461) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (lf 13758980293) (lf 132507057873069)) (node (node (lf 6375596055) (lf 14630469637) (lf 6375596055) (lf 6375596055)) (lf 103366643761306) (lf 120960574849172) (lf 9445818464107209818288))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 819750800968704134) (lf 15302008932) (lf 819750800968704134) (lf 819750800968704134)) (lf 11806208975238779568176) (lf 1826911)) (node (node (lf 10403094675) (lf 3473719) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 116560447045686) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 196819964190758)) (node (node (lf 828746454143238280) (lf 3285391) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 138552827412566) (lf 31339772715033) (lf 31339772715033)) (lf 7449862223) (lf 9298240007368015970476)) (node (node (lf 35736342732825) (lf 17046683653) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 6510272537) (lf 1040491))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 140202833862863)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783081) (lf 123157785346106) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 1080992018976014504)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614297269) (lf 139653010145376) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192777) (lf 132507192090831)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 6241869899) (lf 140754468700348))) (node (node (node (lf 1679533) (lf 3490077) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 102265856147496) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630403) (lf 53332555735073)) (node (node (lf 84022336846697872777953286) (lf 3375445) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387141674136010772) (lf 131954281152576) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 129207314784459) (lf 62129722712165)) (node (node (lf 14832345243) (lf 1089553) (lf 14832345243) (lf 14832345243)) (node (lf 136901614182553) (lf 136355548954736) (lf 136901614182553) (lf 136901614182553)) (lf 1745091) (lf 1657386792662171696)) (node (node (lf 88255274378863047984037892) (lf 15704580202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956079) (lf 68725987057755) (lf 141304359002353)))) (node (node (node (node (lf 1335443) (lf 9482770506747171700928) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 12886089792) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 139103322218709)) (node (node (lf 270353) (lf 3211569) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412634141899923931268) (lf 195719848296484)) (node (node (lf 2214797321) (lf 3506533) (lf 2214797321) (lf 2214797321)) (node (lf 104465954168982) (lf 128657088397396) (lf 104465954168982) (lf 104465954168982)) (lf 14832771277) (lf 139104127639757)) (node (node (lf 12819112095) (lf 15301640197) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 1540282755446259734) (lf 25233924152))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 10920724719606218145828) (lf 15704662122) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208974138999439392) (lf 69825498701911)) (node (node (lf 1269907) (lf 3391803) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (lf 963883583311200390) (lf 136905372803301)) (node (node (lf 50029725442067) (lf 3441009) (lf 50029725442067) (lf 50029725442067)) (node (lf 35737953542169) (lf 14630568026) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 62129856929895)) (node (node (lf 106113677910169) (lf 1187975) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 6510256201) (lf 876603))) (node (node (node (lf 368669) (lf 3391763) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 117657945423896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 140202699612367)) (node (node (lf 117110136316053) (lf 3342661) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (lf 936859236700815496) (lf 7449976939)) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (node (lf 101717107875993) (lf 136354743648356) (lf 101717107875993) (lf 101717107875993)) (lf 123709085573321) (lf 140203773485263)) (node (node (lf 11476967587) (lf 14228185172) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697948) (lf 122610379350219) (lf 2089087))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 55530505150531) (lf 123710025212065)) (node (node (lf 118207768879251) (lf 3490135) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 116561655005256) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 68727060930661)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (node (lf 9150418326558640242840) (lf 139654620758136) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1761427) (lf 132507192107217)) (node (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 96114251522628260181950494) (lf 68725987057741) (lf 141304358969569)))) (node (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 14228267092) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 139103053717709)) (node (node (lf 1319057) (lf 3391797) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 128654940913716) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 128108474179749)) (node (node (lf 101715631349911) (lf 3424615) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 132507057823917)) (node (node (lf 14966579355) (lf 15704342533) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 122609976533143) (lf 17181909176))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218129416) (lf 16644186232) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691389089) (lf 105784551419033653416149022)) (node (node (lf 46732801122323) (lf 3162431) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622121) (lf 136351656640566) (lf 35737416622121) (lf 35737416622121)) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119897) (lf 138553095848026) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 62129856897103)) (node (node (lf 123705863938201) (lf 11275395112) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 5704851481) (lf 8389369917))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 10201382936) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 8265145767599913156766)) (node (node (lf 7822230218758660702340) (lf 3293511) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855234388183685070992) (lf 109964048269376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1044949476249731208) (lf 130307900137643)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (node (lf 106115288703129) (lf 16107044966) (lf 106115288703129) (lf 106115288703129)) (lf 132505178579145) (lf 1080995317913600174)) (node (node (lf 55528088969251) (lf 14630838362) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 121510733373595) (lf 141304358756543))) (node (node (node (lf 1302673) (lf 3162407) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 11275124776) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 141302345474209)) (node (node (lf 118208171532435) (lf 3342685) (lf 118208171532435) (lf 118208171532435)) (node (lf 103366241058964) (lf 125357748158536) (lf 103366241058964) (lf 103366241058964)) (lf 5436448837) (lf 68727060930605)) (node (node (lf 1302559) (lf 12482723845) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 1744981) (lf 141303419347177)) (node (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 105180088500219139439820828) (lf 141304358772929))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11845a387b51666178c2308b470f5e2d3c4f18a2b0f6a2ccc5f68411132a2f6c605c267072130062308b470f5e2d3c4f18a2b0f6a2ccc6008bed0fc20acc2f1839098130c84163821903d21abc603c237180b246c4af8884980313c42308b470f5e2d3c3d48b4d0f6a2ccc51589e318021f745ff853f0bd20e0c3e74c038a261f2a600c461168e1ebc5a787a9169a1f9c3f687b517762cca493c57316f51b6649386d897ff104c208809089e311845a387a9169a1ed459986111456265430980710782278c2788bfd8bba0e3a5fdc75317e71fbc3f14be5922225544a14bd181da03ac5d14baf860a1abc4c9c8af104b24ec49044f184c22f6a230cbe5169e28ac4f184f104d62ebc048841308c21b845e88825169a2fcc4c94baf904a2d345e88be5169e13c42308bf30dbe0994515899509d201c41e18baf0f992fce13689e3132a2e525f1c4130cba1faa5e8c825169a11842788265145626545e885110c4201c25e8c825169a13c423086df04da278c4ca87d317a215c400e4bdd81720bb24c9cbaf0fc92096278826d13c626545f1446189e209ac13682651456278c4ca8825172a2f6c5918b330f621eac5a78b4d17e61b8c3768ba90e221c2c5a18b4917ba0e2c209840f07fe024455a8ae708c2007405885711622264c5fcc5a515f9264e1ef87ab169a1ec45a786ed175e2c44591899316f52fd64a48693122b20c448a4993968626543cd8bf50d921a5453d820903d20bfc54c446187be055459184610ade11bc58889930f9e05e45bd879b17ea1a4c34a847d03ba2bf417f86c9153207a453d4bf5921e20dc45485a517ea2bf25fbc0e7060d2fd6364879f168a29ec18f8bf184320c124c9c3df145227844c987df0fda151c5a58549065a2e4c4a08943128a20dc416882f1152244449b8307060a1a4c34a877301d6074423f82c5177d2f764ca89e309e209b45ed8b330f562d345f986e314562ea45ca8825016e04fc00e8bdd17e12fce4ca89e309e209b45ed8b330f562d343d88b4f172a209451586dd179e1f3420987ed071602dc00e8bf18ade2dea5f7c6dd0fb61f32412c4f104da278c4ca8825169a2f8e3d58be297db196432b8090904b2f945a784f107020e4c1368265145626541e183b9077e2f64038882515cd2fa6416889f05d52f9e2468b7a904b13f454c8a2b13c626545ca86e316461cd45e7817f168a20943e587e70c3e146c0d18b1117d22dec54c85a515fa2f9c44e883712361abc107831d156a086453d8beb8d921e6a5f4c31f06420c5c55a4be785d20bac0ee80c30d52296c5a181e90f3e0dbc53d4bab906e2eaa412c99513c62e545918a2913c2264c3f68b4b17260ce44a08943106e20b448d889f0d5e1ab417482eb041e12a425381d117ce007405280b500120c744118ab5104a087c5cf4be783ba28a44f089930ade11ac58886a9018a02fc5a18bbd801207ac5de4be589e209b44f189950f622f8e5998bdb8af615e400e4bc78c2201c2278c4f1071e278c5158bc7169e2f6c5e786eb0dca13c44ca8bd9169a1eac59984f301222f7e208839097b72f1c5a784f108260e425ecc3c317512f46515899509ea13b459987ab169a0f0c1e08070978f13c451589950f4e2d345e3838f0f4e2d341e18bd0978f1ba45d483c3071d13c651589e3132a13c40b68bc702922f5c5e78b4f0f4e2f445a68ba90dd12f5e37286eb052a144c0384bc789e205b4515899516662f5c3d58bc689e302dc51589e3132a13c40a4814507122f6437286eb175213cc5a680910f4e2f6a278cbdf169626544f18b330f621eac5a78b4d09e200741c483df17b2103c1ff86e5156a2b9c3768711065a2d0c3cb8941128620dc41688a912220c145ea869489e32f8c1c48bd909e21baa5f1cb330f622d3c5f0c41307112f7e4ca89e314560e240ce8bd90dca1bac28984f1003a2f740a284f300e2024414982b503b52f76599814f0f621eac0b78b4f169a1fb43e744f19456278c27a84f1166602443d88bdb88222d3a5ecc19d1456278c4ca82b901221d5c29f8b4f0dd21e9c3d88b4d166605145d44bd796661eac5a687b1169e1ba451589e3132a0e4c1c1816d07720f041df8ae700e22a642768bd3028e067c00e86e50e6a2d145eb8b4b0fda1f9a5ebc3390f2e25044a18837105a246c44f86af05d22f5610781dd03b52f4e05b814e97a328ac4ca87a70f622d3459983c109de01c25e7c7590eae02425e6c84d179701745e4c82510812f1e5d48b4c978b1cdc5a24bc38e6e1aba40fc81f00112f0627a86e8977f00245dec05d103e253c41f4bbb8ae62ee62b68b7a976f0c144a08bb592be22a25d9c6ed145626540ee829300e21c9434a8b4297631fb43f14baf8fda2dea5d6c7ed0fc92eae48d86ac97531c6438b8070974f0ecc1c54ba58cb62dea5d1c21d043e2e86004807d104625444264b9f909a01f25cec82f12ad2e6e3dc8ace973311a43714b9789ba136c28a8568972b15d42bb801c972716443cb89e3132a0c7c1a18345067229ec52d8a9916f615bc2b880d7003a2e460fa82fc971f035c17e4b8d86722aaa5c5caab17130d0c5364b87970e2c8c2e18af8970f16b42d88afc970b2ab42d88ab097072e04555833915152e06193832d151d2dfe59285ad16852dee5bd8b7d96fa2c342d68b1096fb16e42d38b2296f72c6c59685a31695) (q (ReplayFast.packedGroup 6 0x42c3cf4d6b8f4e291a6b4c7a71485042e0858a23143e028c04f809d010626dc02f89711ad216a4501812b01c200646b684b709ba35aa6b6ca1f1446028c04e8083136e018c4b88d6d093616946b78a1a9adb1af46b54d6986ce35a2458c2c70479042e5118a1f021620ce2d18a2a8217287c5118d67143e18bc33a810b144635a404f809d00be25c441980f506b60384099483381c6287c51180a3013e027403f89b700c625c4507810d003202b4099831f06de281c69988b1106623dc2cb85a5093e286c26e86bd0936135a085c09f013a01fc4db8d6d1ae228fc64a810b06ce04ca6b8c5a7144535be25b84d69adb288c03f89b7015a043464a8d669ad7169450d4d698b52280a6b3c5a7147d359602f8971016203826b1c79f0872020403f83bf192a10626b0c36506c2281c50b8d5f858e1dba6aec39305d1356e3e58a429ab315ec0a64d5786aa283a6aac95f1139354e1b2879c9aa32f9434a4d4f8c0e1f3a6a6c7ef0f9923363f787ca906b20d44664d4b92ae20be41789130d2935261a782f89a8f153c3b94d4587be0fcc22d83b91425350e3a286ae9a831cd43574d3f81ce34f61f083069a77201c3e547d5900e1f5269cc5eb0fa534de10c86b28deb1bd469ac47f0d2534ce1848d31843228ca697c6ef0d25208e4a88822979b2f3403e4d2d81ce0c22695c4a30a9e34a63b68bab1265349e1f580ed060d349639a86b09a4706b41f584349a430d9412b4d1f872a10c268ec20f0d5d346e19c839505d134663d78a369a2f1bbc410483f907e017268ac1e91821344e51b87a9148534461ff845a904311f4349481f9042207a687c40508b9343606182ea9a1711c467f85db0f95342661e869487af11a4287849a87ab0f5c03583d498c320246838c4d0e423182683c7cf0f9a18846534ca98ac232a2626c3cd189934161a883149a033404681c61b0e4a1f2a680cc630f961f3430e8c4c99ff300427b4cfd8fc61f9c2048bb299f7146c24a4cf98a36126a67accf10e4a1c9c67a4cf799e21c8c3908cf5978e01c4679c3cd0f9d33c63e587cd07962f1e3098bc68ab31d4c2ac879099df10143f34ced86d233ae0e1813099d30f2417d4ccd999a227a673c23b1117222c4188ce592921e5a628c1c318a1322e0ba851f1915338e16d84568cfb19f42c74ce1856e095266fc22304a53376112831899b7192466cc4b10b4120b6416889e99af0a44038482d905a250c3cb4cd58f9e1f343098ba899a70d9c3cf4cd186ce1e72667c74d172533364aa88869997257c4874cc9858e08fa663cc15121d3316428892f1181330e10786b4998315243444cbb87a20f3c65d4cbf89461ab265ec35d18e532ee39080709203253c4804cb9859e1152482c3b305f1214e482882b80fa20ac4294cb7869e1e8265ac3bf0fa532ce0a5839099631c740384caf87921f3a446c835111922264a38888995b069415a841e906f22a441b8885047532ae01380250d2d32a638e8792994f1c846454c53880a314a5cecb9d114132962518ca38e7a1ab2650c4a30d65327e39e86ae993b0fe418b4c9b881e0e2a64ccc8d110d313e3f28c4f0fcd325e15a8090992b0d3c3cf4c93991e231a45dc8bb076132461b0879e9897312c3cb4c8f92aa227a646c9551221322e391807099130c145da8884990f1b0c3cd4c8589221a9a641c8a912be2312640c82f128921964a7886492bb257463fc83712821e5a63ec945128e232263dc8c9105e25143cb4c418d92310263cc65b0121219e4a8886698ef0ee41c54c758dee1a52639c2db08b931c61df838a98df20943594c6d8ea6156c3c74c6b929231a641286ae98cf0d3c18b4c659062222a631c72700e1318630f87ca98bf25544a94c5d90221e6a62dc89f105a221c11d4c598fee192c34585a10aea14d43cd84c90965315e5da889c98ab0ffc5d34c5386920c5a619cc331115314616d845e914f20d44534c4f8cba1d540484c4d879601c2625c9431893255444f82ec988f0d2c18c48f3906623ca622c8050f3d310e401879e91e325544784c4186ca1e8261fc697187b24544514c3b928230e64af895c986f30544a04c35928a251c49b44a189421ab2619c93b1291220649f8880985f0d543ce4977985e25da45ac837116930c63f987ca985f009401182ec985b1ae4615c49109bd30a638887cc984f0d84407879c91bb24fc46e4c25893e1ab2611c7ff0c961a2a610c3c908bd307e1a78318983b20343cd4c1b87420ba260cc32304320bb43598c17913a30564af891a9827146c0384c1188fa1a5a607c17b0c52144428f86e8981b1fdc3cf4c038dfa1bfc02e4c018a22300a5f6c6a70d4a147424a4bb38a862eca5edc26d0dd52ece15c809097271fd43f144f189ea09b400e44e18a260a24038446188c22d1c3da8b3309c205143d48b4d0f5e2d3c5f68c0109e230343e787ed16961fcc57389e3132a2f6c2b987d30fd62c8c1ef840f070e2e4c55a894112860cb441b882d115224441828bb30db3083c0ed44e188c22d1c3d48b4d0f5e2d3c5f684f1181a1f3c3f78b490fda2d2c3f98ae70f6a2ccc2f4838f0ae6138412c87d316461bb45c98941168a20dc39b86d8981b2fb460084f108c22d1c3d78b4f0f522d343da8b331456278c4ca83c3078201c460685e909ce2ffc3f54c0d88c22d1c5f68c010f5e2d3c1c187ea97db) (ReplayFast.packedGroup 6 0x12cc2d04e3383ee1a9262cc219106110ee2b9843b18b1325e01f8c96887738bc6b187f50e161d346a687e508760e045ff86e7002a33fa62cce2f0fea358c62c8e331c6b1d5420887e49c67388470f4e2f8cb62fea714cac91c471ee458742d185a21d543c84e2193be1ed44f74c598fea321c62c8d4d0e361c2c3768d630f361b143ba87e30fca1954325865b0cba15ac710809113a638cc4f14e21880e10547118e211c520e545708ae71c5b16dc56f4e299592389656385b7159d388e5688ae9072a389262cc5731c4605ec71687f51ac610ec3a98755072638bc03783cb18b238a44f386b70f353166048865d0fce065c0d08c590ad61892714c9cf1c52274a717ce2302f610ec3aa875305ce358c1e98e2f0c961974048896b13a6278c6308e338b6e275a718c6b70d5538be3fa87e708721e7a711c7f50876388c4664e2d8fea38ae362879a88771fd421d879a9c4f1e2c3c887210ac910ee3fa8d630fca1f8c32d865d0876192c32a83930d6e1b0c3628dc31c4e105404889cf13a6279c714c9bf066a30442b589d69c4f0e4c20c82ab0f1e1bb43858e259c422d4c3da8b349c43378470c833506462aaa6f0ca790f6a2a026e1c7810aca145c3e5443b880e0f2c1e6843b012225ac65380710f96145c3c74d638fea164402f80610142028c6d08de1119a1f3c51786ed0726388471287e50f221b145038d6314160f4c6e18e190646283a6b1c5911b42358c3e74e258fea388a710c7f50b2236843e78393119a1bb41dc83bf142e282c7108e238eea1e6a710cde1145e028c05087f50fca1e4420786c5141e281c1908e189c3f02445ff8e1a9c3b105c70dc65d0fcd38660f48e0d1b39385e4fb80909c2b17a423884f89c27326411d4e118f6a2d1a707c7b51679212e4a7884a9c1b30f41744e0b8946331a704c46909f1331e3568cc70d2532ee46687cf1c1215ac4c68cbb152938265498989197537fe6d08dff1995381e3038b7a9c0b103c18e4dff8c1a37fc50f4e0384320c8c418c8310d69380637d86949bdf332c6f7860d143e36846ffc607106537f63618d609bf71bb46fcc2c70ee537be665856d1486042c6f74df7928e244a6fac70b0ec137ce3fc879e9be315cc5114def8146027c02f80630c5a1a2c3fb8d6a9bdb370c6b54da19b42288a6f4c7451b0d31fe63f88a89bcb1ecc50948b3919e22ca6efc32d060d375e50180fd141d374e37b88209b4315cc6654d8581660e2a698cd31140d360e2dc8a1e9997042c051809f00be018c5138ccb0c4a18ac6f48dd29997375c30b8a2b1996379451f4d61814602744db808309ba137c24284b69aab028c05087350e8a1e3c3858a369a170efc20c4ccb9bae185c5158d85145e042c030805f1bbe360c52387e70f3e1e6c3f1831f19961b143ba8a33140e1f341c984391ac60f4c505840f03d2283c10c82e91aaa3692665c08101061f8c3f3875f0e6a332c3768d0a999728cc51d879b0f3e28bc6d086c9140e37b44a389370ede35841638a0b1996285a6f6c6c9140e244c48f8d9d141632546c48a0e9b43286c367836f1b41355e6f588ca9a8b028404f83df1a8a355c22e4d458142027c6a24ddf9bae289c3f68dd29b9b280c6e28a0a9b0b289c6c28dcc9b971af4615c0a3013a30aa6c2cdcb144e377c6c24deb927624e26f3c8030d15377e04180630e221b8c6eec47109ed372e08580810106377c6f38a3f1bba372c3b08d0b80c2017c04187ed0f9a1e7c3f384391ac60f4c1c08d0b0dd1377604080831bb9379e6ef810b0146027c040805f0106018c3b08de70c4a37a63f8868a9bcf185c5158de58b5a378e2b58a229bbf289c6ef874d1ba5378638d80a30142200435b87929bbf1c6c08580a30142027c04080830ec61fbc345879314561adc35c8a3f0b86286a610c0a1013e0d846104ddd8e221d7a6edc017003615f26ecc30717a20c12427c84f00f9375e6e68a269bab1c6c6a64dd38f62291a6e8c7f319dd242e486890a9b9f1bbc34a4dcd8f56290a6e5c08301021d7a6e4c6f70d2518a62b686289b8f16bc5154dc5813e02741b38db898df077434a48f598de23d26e1c7f90142027c202835508b936c619c87968217042c6d88a431b831eac2b68a269b7f1eb45094dbd946e1d343c74db19b62042c041807f0c1a185c32f4dbb92be24ca6dcc0d7026536de04f809d1b6b03f41ad81309b67028404f87f31a1d36c62b5810a9b5f135c24886cc9b5b1cdc3564ccb863e1fb41aa8439141e1f3410c86ed1b4a332c6ce4dab872636a637687cc9b4f0f7c6d1876e9b4b22a448d83050d5e0f7c6d1c7350fc936862e28a029ae3027c04e831f065a0d146b88a0e9b3f0dcc06b83789b3b07a434a4831924220c445783049b3708640f483050d2a366666588a89b0b1ed451b410b80c6017c0858d850c9619543124d978d8636426c2c10b1b0a018c02f8d958ae618926c9c5b9147d36462db8a1a9b1f1d843714d8d8dda1a4a6c5c0c305d936263648a071b0f08643574d85948e042c3208d838f62289a456c947115936063578d7f92c235f64a3891e982307a41748c3d182135ee1768d798b061a5a6bbc0fd06a604c26bac73d146535ce05c85849ae3280c6b7c0fd026135b610e86ae9acf027c04e831f068a04c4501410b943e288c6b3808300fe018c02f810b0cea198c3f6862c8217))) (q (ReplayFast.packedGroup 6 0x2f7458f873d19d53a063e98bc71cb52e565ca8e4f84da0e22675cb1f0d8e2c6458d8a5504862abc1998797129224ec49c8b1313ae287c4c487a7163a0ee44058b9707120af43b786ef162e09b45ca4bdd8fe63a0458e4b97871639d422a4899962604745868049026206dc44c8e95163a2c343d38e85163d226602481310486275c229844f11321b1c12a825703aa08c4157838891332624024812f026205c422787a31636114c0db8ceb04862abc21289d7143a261c50f8b19172e2c7c40a88990f2e0c9c5498ba701960e240a7890503ae0a145e3801d00e21f4c25784830a32135a44cc73d097208cc4a189491d06255449d86f90df6244449c8921193e328c107821f093e09340ee869708e6118c24084d711aa152449f877111320b225cbc131036e3a1a3d1c6c90f4104761218aaf161a275c50f898901c61e8c3608e991526047458f87a116362e5c19387971282257c4548309041e2f7474b4c03908221e460181ef01820bb25eec6c101f6012407b825504a60b3c0fb8091003a12c47274b978d821e8458d8243155e3a6454980e3172e29541928797128625044aa895f113e22a4184820f1d26275c74d4b979d322a4c36080490f422c6c1938797128625044aa895f113e22a4184820f04aa094c22981dd17ba04ca08ec6c113ae287c5cb87e50fce1974325865b1c3e0b3c15b845708ba09541db811d038d2e5e1218aaf1d322a4c36080e313ae1fe43ff87fd0fe62c6c58e83270f2e250c4a4894112aa24ec4af889f127222a4184820f172e3a4c74dcd85020a066c1c54e93872611347494b979632275c50f80fb00922e5c12a87eb057a1cd45e7876f0de22c5a74cc20312092e5e32d859f172d3a5e72483b908b236140ca81049d2b01244eb8a1f13120ee422b8459059e0b540de809100e212c42a984d7090633e428e87d09d270ba40ee824e9d2339fc58f47a396261e8c747cb1f161a39fe3d88e7e8f472c344eb8a1f0f463a363f287e70cba19545e78e89961e22563da8b168f47090c55787a316362c3425c84250ffa1fcc58c8b1d0dee3a2452a83330f2e250c4a489551276244449c89210d2a077474587350ede1abc15e829b041e22541274e8b8fe62c745f18e849d1303ec743c7f31d0a2c72741c9431292255449d89111272248434a876f0d5e07747414e8593ae287c3d487ab162e2c3c5e786550fd53a0e15e820f04993a063d58e7f8ae62c3a73ec7350fd6195473dc7ab161d1e8e36487a29cf320147214e7788e6395624f8e549ceb064c0b481c69ce706ec0a481a699d701246754e7196362c345bd85b514aa39be0248cec9cdb2c342da8a549cd72c5c3d48b1c9c97392c58c4e698f522c5a733c905152539965bd8e639016392272ac54909ad394e35f879c84870d4472a8b1b1c8a1e7450f89d706a2327418a82271caa2c6c7298b1f0486398622b8e5f8772392272ec76d1b7736ec48d4e5b8f622c3a3d1ce450f45396636487a29ca71fe47294e5586a20c541128227193a275c50f89890f2a39545868b7b0b6216d457b8a5501ea01245f681c3003a04cc04884ad0aae137412184551caf0ecc1db80e09cab275c4c48b949ca71f943f38545034602426a0cd410fd5394640985630f21393e24384da9c9b123c3514e4b901239263d38b1c99630e441c4816d17ad1cae38f8cb08e531ca4037872a9c8f0ce41938ae107f22aba278c9d7143e26243e087ab0f5a1ea42f58b0f15922c5c2788149179d13c62f4857b09e20e4244acae10fe62c743fe8b190e6a2bdc50e89d51c8e29d43608b1516261bdc34a86930d5a1db43b784630a4a09e416484ab112a23664a788d89c8f086458a4e45900a1fe4721cb1d1c831e9c58f4e3f8e7a2c5248fc947123e1aba20ec06d00d61cb220dc41d0116106a5e9c389071e10345e94e3d8c42187c0384e3b8c3618740384e39889210f418a4e3780da01bc1e94cad86b603f471b8131099a32b43cf4e3782e207240cb8316995b168418b83190fbe32b2717c1a5083d389e2a787370de21db2710c7971b8730dc3594da585fa0be40bb80dc97db100c07c8316897b2fb401786a6887710ec2b984bd007a00fc04280871386307c6d28d0b1a9a1c2c7104d0b8792342a6d2c4bd13d600f401f843b1386307c4e387f517fe26fc10c87e50e6a1abc490893b115e313c3ba8d4d07920efc4e789cb1ac70ca46a9c3e10609313e3fa879a97ff1b146a944bd9c5e358c3fa8c4f1c5e1fd46438d631c6e1d5415587e30c96389c3628e3705561d543fa8d630fc6192c7178c871c4e370c3c7843b097a267454e8b451602329c1e88d070b6e2c5225ec7f51ac6321c71785731c6e1d5415584150fc6192c7138dc30f1e1c2c25e8abb0f6a2aca25ec7f51ac6321c717857317fe38dc3aa82ab0fc6192c7138e391b861e3c3858da515aa12f45374da58fea358c6438e2f0ae62ffc71b875505561f8c3258e271c72370c3c7870b1b4a12f46f0c7b9167136963858de0897b1fd425e8cbb863e1e7a25ec2191c6e0aac3aa87f51ac61f8c3258e2f190e389c6e1878f0dda0f7c2b9843b0b220c146d288af12be24ec48789210d6638ec65d856b13121bb4653817b190e1f3c683817915262bdc25e869903ba0bfa71dc7b50d2611f457d4e398d6e2cd43dc8ad09c6f358c71787f5190e024432e81a10aea) (q (ReplayFast.packedGroup 6 0x41601e8104820f00f40834109807a0422117c03f045d043601e810c892b00bc24a42e181420b82106c02d0419072604f81c8845b00fc1164231807e08c2115c03f0455126e017849a892f00bc24b449d805e1272104c02d0411081e01682069c97027c73a4e098a1e38221ebc02f07ad391e35f87a09c8b0a0c1704e3f83660cdc2184da982f618b4601c06f07b92f3e2a984d692270ee46a7411d92262f3c08e83ff163e287c4c48c03163a1ec467b8b0e99ab1c2c3e64c8b89e61b8a637c1bd08bd251e3c585390f2525166378904922704741ff8b1f179e287c4c4891308721ec458787a70f5e2c7466a8b1692272c5458c8da9163604741ff8b1f0e7a2f3c6018b1d0772322c5898e830f9a1f3c71f89471226251434a879703ba391c7334e3f943e262449b876f0f5e0af458b845f02ea2ea2645c11d07fe2c7c4eb8a1f07f60ff464580909b532f3c1b5879e9917287c4c487af0f4e1ec458b8b1d161e1c4427986e90fa609945e34c7989e6151a5e7cbcf023a0ffc58f8e7f1cc9300e08e83ff1c812f3e08e83ff1cf1254e1928bf69277012409948a1928e228249cc16908b1225e0b7838a8e1f158434442c98f9a322c3e742438e1a1c3c038411d85922c6c08e8af7112e090a48dc6ed0edd24265d487cc904709941c4424392a6208c73e890916220b2458d89531046090c5578a1f1312300c54983270f2e252449d8939179e31e415e82d50ede1bb43d3891a98f3254c4118e609807242458882c91636254c41183b308b2070c6d48b149097212c03e4bcf9c7e254a5e4c28904e1254e58f882305922c6c08e8af712122c4448889218b622c3248dce5f1639244632587e692130b2458d811d0b862bda44fc2a505460c121d7c0c1075e0baa44bc3690b922952411c2c91636047457b8897163a202c411484780ba240c42348979c820b2458d811d15ee1ffc411484d95ee208e2e18b1089e317bc58744c3927224ec48442c985923914228c36b0f390b264c48a1f06d639142288b1d05922c3408e8af70d7e1b145898b15163239042518989143e114458e86f70fca1cd466386ad1236257c49984c30ed90b261b58e451312287c2288b1d05923902228c3b90f9a1f3c22b8459051e147c0ba8070859339144eb8a1f1d190a7671f8b18823b04741b58369163629542da811d06d62c6c1b4829d14aa3a3c2da82c8875b208c00442c993ae287c7468b0c853b04741b58b1b06d229542da811d06d62c6c1b48a5504862abc1ae8a9308a20c7c14e8b0d09e208cc58a8e8f084a1ff43f987ff16322c745888797129224ec49089391286255444f895313ae28744c389d5143e35b446a820f043e24443ed83ad0dfe1bc458b8bcf02fe2f244a8884d112e01f4164854b0ee12f2637f8c02875b28744c383ac9223275c50f8c79057609ac73448d598d61e5a278c4f10e6a3a2a278cb1f162a1cf4725429d823a0dac58d836914aa16d414e43ad8ede1db4278854d075e0eb4454c2c900ba2f2444b429d853a2c643fe88091c85210649f88d4853b2c3408e8e91063e0dac58d8243155e0d7454987971282257c4548949127624e44a1895512a610941198a1d130e1fcc3ff8b1d16221bdc74587350fb613c43b7876d075e0eb42a6805d1082254444b82c9053a0a6c182444d84d60e2208ec11d122229542268e5691a72544469444d889a3962488c44d023a164472c804913122dec4888e709d071bb437b8b1d1d030ee43e64e6383862dea72fc3b91c761f4272bc5b51635387e3778b169223070c099891108b133ae3648b7a8417075c1054ce1877220525eec1d907112e5e02481309133039c52a444d823a164444c87a1089924460568e56889b11344884b958e6a1faa44cc6c9023a164444c8911963e1ffc5bd48998d920474226ce630b222dea08ecb15161a090c55789d7143e047444c86c11d321e845498b1b064e11344888b1f0f2e252449d89391cbe115c15e82db16321cf43b786ed0f4e1f3458e49118fca1f9c5ee865b0092387c1678ce0889b1b043d08b1b04862abc74c8a93064e287c4c48797129224ec49c8911057a0b6c16a844d16322e5458f873d0ede1bb47408e42972b0b6c58c844d13ae287c4c487f319d62c743788b95162d24463608e991526090c55787a116360c9c3cb894312aa227c4888b97143e3a0c7214e858f5e2c5a662c55d0d092e5e52a86c10f422c6c1218aaf1d322a4c19387971282257c4548949127624844a18955113e10941be8a1d13aa287c3eb87fd0ffe2c645cb8e93041e0c2418280e50d5e0fd639f874100fa33141fa4911809204bc09880b908a60bb40ee825691332c344eb8a1f1132244472c8b1b17ba2c7c6d48e7d96320b6c7304da994aa090c55783330e7a1e5c4a4893b12721e9c58e83b908ae0af46d4876e97bb1f943f385450cba192c70f82cf08ae11741db81c6922322645868e4516362f7473e8b1f1c96090c5578a5506661e5c4a4893b124224e44a1895512222c4c50f89890e7a327c1078e85057a0b54226876f0dda1bdc7408b1c9d0b2c4c50f824f03ba1a5437b8b1d1d070ee44058b969cfb2c6c1218aaf14aa0ccc3cb89491276248449c894312aa244458989d7143e1ff43f98b19163a1bdc34a81dd19d6093c1078e7d0d5d33ae15e82cf0ede1cd463ccbe318f21faa5eec6c71632) (ReplayFast.packedGroup 6 0x3cb457a8ed91e523b42796cf1f175233c278ec3951e393b467688ed916b62b0c4eb889d176a0c1410c8b649e572bd4794c3e115850a8e04a8099047d0a7e14f82a3046d36de5078a031b6e288a793c47d0d313c96577873d15d53c8e4cc87110e36268439c89a49e431af43cd4f1f8c2633ca78ec0c31c7e3c6e64982ea9e33098c3724f17872a06b4218439f873e3c5606282ea9e273b243d9856d163d3c460cc845a9e1f0054008803e9e1b1c543544f0b8df215343b64f09905a0ba2783c1e90d313b463cd879f0d6e0d6c1b68b651da22dca1cec33d0739315e62b89d69e0b127c6514f03987a0bb2496c70500ba24b2780cec30f2d3bfe51889e917993bf63618b729df7271c4e78a6906b62b0a77cc6a70d460a4c1034ef7858e10ba77ac0fd062d0e761ce8ef383ca0ba2778c2c7138d3bb63888eed1c7a1f2a768cac31da22bd2777c2c70ee13bb639387cd05220a1c35486e50dd2122c29f8cfe9dd71c443e587cd0d46146c774c17b0c492fe67748bf916213ba62d18ee78b562bda772c2c7066a10ba771c36d0f493b861f983069dbf0b1c6a34edd96a61d145a84edb935228fc7698b689db30d6c3cf4ed790ba210a76ac9b1148e2db457a8ed39d8a188430f8ba9189a1f32513ca27002a004400988de9da30e54767c2c7137d3b361b6879e9d970d6c3ce4ec98f663b1e3dc8b409d8b1f2c3e783cd175131a610c8c689d873b0c1a1833914d53b0e538833d151d3b063cb8ebf9d7e0cc419e8a8a9d7f29ac1938a6c93af0e544eb4ebd8f661ec45664ebb84be1b9a75cc5370a82137275bc3e1073610ba75ac26d19613ace2a6854b17993ac63d48b289d5f1ea44864ead81b20f1c17d4eab833e053a754c199038d3a9e39580711d4b124c3544ea385660adc0ed4ea184861b8a74fc08f0a7a1bac4e5826e9d3b1eb43d48ad49d37150425b4e998f561ea459c4e9787ce0fcc5554e9596da1bcc5ad4e938d2623da722ce4516ce1bcc5aa4e9195122d9469b8ac29d1f15143308e8d81161d82745c5450ec2022c3314e87805a00ac17e4e83811202143314e7f8ef61dfc3714e7d8f5a39e63d38adc9ceb068c0834e719ce239d42e185c914b539d657e85c714a539c65a58a650b8a2c1a4f9c48d09ad279e4f989e69cd3068c0864bc5978a2d1a026c09d0099391637886f716a534065a18c838b8e297263bca5901ce2aca4f9c9f3164616d452d49ff810601fc32f49fb8f5627de3d68acc93e716b42e38a5693df253c2d6899093d7237c2f7894e93bf005c4ef49e796962cb42d78a6493c701b40a649c383ae270a4efc0d113b70bf417d82910411275e19a89d383d20ba24e7c3e1065210ba4e5c6e305121baa4e3c1b3068210da4e1c285040d26fe1f0832904320c144ddcc83085d26d61948219047a16bc01044c38ce6130c3b949ad9016340200ec9a5003926464c689b492cf26244b3495f9306257a4aac97d12a925464d68950929f26544a7493f935224fa497c9b1125d24364d0890c9207261448148fd92f223f247dc97311f523e64ce88f891ef266447b48e592ea2392471c98111c5237e4c888de936f0fe463b409192e20242467c971119d230e4b788c2807700a401d403192d200c245fc01f117d082e016820a92d70a9c722404d80520132025c0290095008604a8033004102464b58090802b0054048401380260242008c011012100764f9801c936b276c00e496793ae00724afc9cf003925564e3801c92a327ec00e494f93c6007249fc9f7003924be4ff801c921b27bc00e490393a6007247ec9c3003923ee4dd801c91f327ac00e48f793ce0072472c9bf0039238e4e5801c91bf277c00e48cf936e0072461c9b50039021e043801c810b021400e40418082007201fc03f003900ee01d801c806300c400e48bf92ce0072044c089003900f601e801c80bb230c02e48839186220a004c903001122de48188de80fb24bc03e4829925e20a244dc92f1135209e49f882690f724fc43d4861927e218242ec93f10b920f649f883c911f254447e487992a221e242dc95110b521fe4a788be90e3253c447486f929e21fa055c955015521b64aa88fa90b3255445b453192be14c2422c95f1089215e4af88f89093233c4244191921a06420b3c90d02cd215648688f68a632394298450b91c6142a0c8c8710321059e437816690a321b40b340ab90ae02aa424c8590155211642a80aa80fb214403e405d90920172421c84300b920a6422805c801320a40044827904e00221fac73d07e92f4601a8bd0974700dc5d142c9813e0b2267ec04119f933de4048cf69ccf1cdc65f4e6586de3962228c6bf08a115461a98bec81e300d407842cb81320b2a0dac0970369031e01180c683e300940f841ed804a07b20f7c02503dd03be01a80ee844300dc11044ab807212aa240c0270901011e04d8550804300840234e618d7a1e82105c2850415397e4028e809caf0d844824e4581423912610c805184133ee0178cfa99f300bc67c44b7808212da25ac041096912ce02084b2893300bc24c404d807601322b2c0a30ac915a605185688acf028c2b340db8056036a06fc02b01bd037601580dc81c300ac07042df81420b7a16ec0a105b90b8e05082e285cb028417241c5813e07120e5c09f0395012e01d804a839b027c0e641c7813e071a5d9c0411765)))) (q (q (ReplayFast.packedGroup 6 0x23ea84ec02b00520db409450958b7224fa672c82519c9412e82582b30eb22684007800d00161ea43db89512136238a848c21906622352825c067001a02443a9875704e242444d0806700d23e1c397909b20952ebe10c9095175d426e1ff909987720e2284bc02b005a0f2417f5095863e0c8c849ce8712f14246048875713421d4c03480670e5a4244007800d00161ea43db89511d02238a848c00f001a002c3f987a912a1423e15682de9e2f0f9478b508d8fe633f23a1c7430c761f620afc43502be10ba845c7f10fc542262dc8994a10f04a44b9489f8582227c3b750858c8a1f9a836d06d11c9420e3d58950a04700bc0169022a10309ac372507f8f56237a83ec3ed060941ee3cb893ea0f31ab447c5077830a2f3283ac659012141ce0e1845ca0e31ebc4d0506f860a41b610c899ca0d7158c26f506983d235466a88796a0cf06940cf838ca0cb193c5fd50638b8223ea80cd01520320722830d0411321417e38486a8a0bb171c49f505b9022324280ed01d136141663fb880320af26c482ac7a712a1414e032802b005204cc09780fb039141460338029005a094c12b82a905c1413e6c687d2a09b0b1c10c8fcb0d5d412e3db8980a0930dbc3cf5047858e08da822c219046d410e3f2865d0cb6101c0485041805600a479c503f9bd6351a81ec7f7204940a635b9029133140ee2518d36939f0b1c4e750398f5a254281bc1e9058e20bc464842ea06b04cc0979033832a0722818c70b0dc540be3d888dea05b0ffc3fc87e6a05726542d1898ca053003c006800b0d8a1b0c4728c1113092efe23f8479177d409e16388e4a04b1e9c4d850238dda1bdc810c6a91331407e3d68980a03b1ecc4c0501b8b76262280cc1970fcd405e3f6879ea02b06640e447038e060ea43e0501383d61a52808c7150e2601c2807c0d705f54036036806b0e61402e36184dea01311bc29a84b69743129c2548ba0a00f0f3c1e8807098271f343e583cf07a2304a66bc7cd0f961a940bd8cd6a00b1ed45b6500387820f0c71e80710a3a1f2a7fac2911fe940062d98a689fff16a45344ffd8f522db27fdc56309b93fe623384b69fef158c3464c3f987e0ba27fac16d07b93fce0b7838e9fe30c1c5f4cbe911553fbe1c5828707213fb66ce8e190432243c1d38c15176a1abc1848305031a0fd27f5c39b1d9d3fa63b68fe7986a1e5a7f2c38b071e0ac45e44fe384061a927f0c1e9105d3f7e39c86931fbb357c7edcc8d12693f061838fc107d6212a7cec6170f961f3c14a8f9d00e21464341868d088e3f660cc81c49f3b05cc0bb8f9c9faf0d3c1a689e69fab103c1c44b9b88c22e6a7e9c7ad1fa311845674fcf9456004c008894e977b078c5de4fcd869e0c527e5cdbb0edd3f261af89049f8f1fe47664fc58ffe24427e1c19b02093f0618382a106113efe05d82ea9f7b1b0402484da9f771a7434f85209f731e5c5ba4fb78026005401e4fb5838604ca616c6b9185a1244014858f0d5618643954fb3805600bc2c74fb18b9216cc5964faf8ac21a327d6c0b910593eae16c878e985b158c6164fa9900e1f3a13bc6170c062cfa0e9c1d304ee096a7d3c0bf104d3e964088f3e9f471bdc3b64fa18f2e30cc11e4f9f83861a1a7cec8030c2e163c34686870a6e14543cd84cf0acd3e6e0b98f99852a0f4a7cbc8a3122a373a429c8530c7d3e5630e87ce9b9f07a46e74f9390223c827c2cec50c3a3e127c8c033006e27947c7c1e904753bfe04d8efe98c71c946314f8d854607a45164f8b8e223e1e016802f0d513e0e7c38f829f1300ac01789890c2e163a7c3c09f0146042c3464d77838635da7c2cec512120f2c71d4f83813e028c3454f8190963dfe41c80209efb181c32086869e0f11fc37c8f069ef70cf419a8af09ef30e5477b4f7793ae2cd27b9c4910d4534366868f369edf0d040d984349ebb084c3574efb9eba1b92768c4690a1e125a686c37d1cfa1ecc5a78ed116f23dcc544880515ea20045b982c7066a0e5452289af1a1a2d6c0f489d71146323c6f58c65118e08fc4e789c7086e3bec0218ac314d206a40d88d6f166219c42d5877300421be437d883d10853436544880515ea20045b982c7072a3dbc58f8d0d191e231c77d8e611eeb16dc5854d0d9ede2c7c544880515ea20045b982c7072a343453485b7161639841ad8ac3137e2d927b9c7b3169e2ddc7b785b9163d3dc63db8b6c9edf15b47644f6d814e03c27b5c6a50d521af424a4d0d867634325cecb9d05d53da62b58a209dff02643b84eb381363aca4cdc99b1dfd3c7619b8f1c9ecf04bc09881710391236e46d84aa9ecb153c3b84ee5872a3b927b1c7090d45217642e80c69ec31aa47afc9c30dd13d764e186a49eb70e5471f4f5984520c527abc16b015e036a7aac7110fa53d4e236853b09653d4638886a89e9f252441286b49e9b08647a5cbb70f2d3d2628685649e8f282c0088015002623f27a2c5ad166113c62fa84f0905b20b41754f43802623927a0c013127d3b5e76b80c69e7f0d543cf4f3d939a3b344dc4f3b8f2e28f279cc0fd025d3b46768837d1cf93b467688f378f662a9a79ac47f17993cce3e787cd0e4e2f1a768ced11e631ecc5a74ed19da23cbe3d98b789e2707641374ed19e263b243d98ed11e5316ec5344ed18f661edc5b68a89148e26c42dc8b771e5a2bd419a89b1148e) (q (ReplayFast.packedGroup 6 0x20724c0cf87203625cc5d78c7f01f6260c4be832105ce01940158029001e0034005812b035240540cb81930b42127c6ca89b10fce1fac39a89811a3e238c8138949104a41e24c0cc7f203625cc07d8029005604ac0cb80651f0e2ebc80a8d9513621f9c2b58989132a002c007800d0326260c4be832105ce2324640902713021eb44a887ed2129409e0338065001e0034005838b07ba1fb483d4c7f98fe26c46cac00f001a002c8174c7fa03625cc7c38baf00ca07246ca8c7e9e4709ac1c84d95805600a42cd812a98ff31fc2b58baf00ca01a47918393204e26a43f68d950f9d409e2b58989175e4222791cc7f1f0e2ebc03281c9132a003c006800b204e0f7c8588f230fce24fc3e38fb320c5409e5d7901b12e625f47c38983064200ac0149027060e038c0955027932a260c007800d001622b4464842f204e24fc841c5b920a715ac4b350279306003c006800b0876414c00e836f204d31fe7c38baf00ca07241738067001e0034005895107ba3c8c7c38983175e406c4b9897d064200ac014800f001a002c829812b01c6420c63f893ea1073e1c4c183a7203625cc4be8321001e0034005836f11ca1ea4183890d115a333c4648ef700393c8e7c3898312fa019c007800d00160f7c1f088e3071242743f54baf8016003c0068f2313222ebc8515043855e1b925d7cbaf1362002c007800d1e462644817c573205d407615c8420975f406c4b9800b001e0034791899112fa192c3f887e30fce41bc15c8baf127e4074841811f01f6410c345508392e200ac014812b0b4206e45d9501d92fa406c4b98f8713060c840158029025e038c63fcc7f060d2ebe007800d001630341b78baf11c93c8e80d897312fa003c006800b0b2242d480e836f11ca3c8c4d887f720de2ebc007800b0b223c8c4d890830c8a15f2837cf87130625f4032800f001a002c1ef83e10fce1f94471864f0ca21914855502580ca003c006800b0c9e19443228eab0122237c3da87b9121a238c5efc26b17bd2ebe3fb87e30e6a2ebc4ce4f23801e00340059055001e0034005902f216a3e1c4c1897d07da003c006800b203625cc2c8901d06de2394190906f1006181c3e586ed204a003c006800b115622bc6478deb05d207a44cc8f230e36357c00e50b78256043473481a10fcd42d68418989001e003400590b38b4e24fa693c3211a4d3c561d28f149a3f0c841f08d1ea13b0acc048875704e141ae01780290d8e41aa841c00f001a002c2bf8f8912a23ecc82ec60320fd40760158029001604bc09981950219406e005800d001e406c49f901d0b82262280ec00f001a002c80e856d11bd407680e8995001e003400590830afe3e22821c53901214076007800d0016406c82e49eb932a003c006800b208627aa80dc00b001e003484e8991203a26542b5901aa1633e1c4c1897d00ca003c006800b07be0f841f688e313621fb43f287e70caa196c32e90ab9d5602441598390a13b407484bc5af1329407680e898d212e16a47c45097801600340078951203a26342d489670ada41fa80ec56b203a262281ec79f0f361afc1b85025801e00340058393074e254440187cea03b3e1c4c1800b001a003c80e8951074e043c4be832101860bac4518915207a409281cc00f001a002c2df89032052269436190aaa0531bdc3e050259f0e260c1d3897d06420b9c007800d00161e7c3cd837120521afc364801d1332374c4c2501d821e3e1c17388031f121e7c3cd83710d9216fc4c24f87801e00340059039136240747c389a9204a25441dc8805212e353c8175097a03a002c006800f204a25441dc8f87135220143e790391362265484b856b210e263284bc99500ca003c00680690016262431285a30ae62642843c00f001a002c2d1909ca04b40e4812462980ca01a43148fb2a0e3203c36187a49f0f40e44d8800f001a002c7c38979212e41527c3c97d207226c480e800f001a002c8439055001e003400588e5216226647c389990e2241c2858c37d0f4e07a4193879712863234647906905da0ba40b1842512de007c14083b1117a211c2838696a10f40e44d887a7210d42be1b48fb4a15700bc014906aa10f40e44d8800f001a002c4a8908711f6002c006800f0b8242764b3856d205d421e4be83270f2e0da40158029210e04ba671c80919c5421e4a08bb5203a0ee44be832700ca002c071830707be0e2c0cd810d0ae6053a831c5b91311412e83189889f6b00ac0148fb4a03b40e480e5043801e003400585f50ada259a81cc00f001a002c8218951213a002c006800f2086254483f903900160034007904312a2412c855893f215e1eb4471802b005219542f1898d1cd20e2c2da844f0892421a857d04b0fc942b64598308a1571fe43f25043a09640e4821800b0fe6003c00690ab127e1f9420384090122193c4f750aba08626343f987e5080e1024048864f132a16bc7668972a0871fcc8215039a09640e43f150a986da303281cd0390fd5429e25486aca14b0e2437283930dda1f0281cc00f001a002c81c509d87fe407a81cc3ff0fe640e44c0504b801e0034005904b081242744c8865d0fce1fcc851c9510ae641fa850c7a91341427682590a1001a003c005909d127e16444f750a1a096427e20487ff0ca21f9a84ec409001e003400587f90fce194432e81a3033226544c6909d0b5e) (ReplayFast.packedGroup 6 0xac0149034985b1fbc3f349eb801e003400588050ff2415a4d8c01f1e7e201431449a5803e019401580291db204cc0978fb3032a19fc314880503912686820801e933b13cc3a786e2930b1d5c32b87ea92e30aac170496f8e7a23e2260c7eb0ef61f9a08ac35300d303f464e4067881e1faa017c1c50d1500b6017802d022a26a40338069134a1c6c7184069801e002c0068115135223e40338f8b134200bc01687650e6e130435586ed12de1e74402898320a201a4472496f805a00bc26086ab0dda019c7c589a1001e002c0068115135223e439b801f06b20d54472898300d30b1c034876e898304544d480671f162684007800b001a23e439b801f0d7e1af4472898509820d6c1aa88fb13060b1c03487710a9e26542df8f888983003408a89a90d7e1af44c2800f001623940338f8b134223e439b8c43132a153c3cf880513060b1c3b88069801a002c00781151352130447e833500d20f7c00f893d106a3de4471840f2049230615a822a80d300bc01686a700ce3e2c4d0800f0016003447c88c10eca04544d4801f00d21afc35e88e5130a25bc1158315063a0d6c47d8971011a068c08181950ace379c84b898c92e3003c005800d12e125be4c1800d0016003c4c2801f011625bc18a831d06b625c647d81070ad616fc4c4496f801a002c00784c111fa0cd4163801f041e0adc4b7879f06b623ec022823d110a30546a187e5136125be39b88030fda26544d8854f1a8625a66dd87709183019c00f8115135217961aa8c4480cf409408a89a9005e00b4033902f1349019e2f2811513521d94017802d00ce1aa2260c01f005600b41a782fc80cf25a4460801f00ce01a4005872f09820c5418e835b0f321f9c2cd8e748983003c00680690456023c15b82af0fd613043754969805e00b435348c1803e0d6472986bf0ff241422f2c00b001a003c4a8801f081e407a08ac115133913062f084f6857f083c18e4115805e00b408a86ed0d510456007800d001617944728f870f2e253441a89491bd60afc4c18115003a0b1c00f830312de25a4260876f086e10bc39b873d0e7e1d040c2890d00fa3e2c46089510f5a0fda260c2bf1306003c006800b0bca239408a801d058e3e1c015802d07260bfc47e83a70f2e25444a48f8b1bd6374a08ac00f001a002c017802d02290afe2608971134904563548115057d25c64b8802b001e0034005802d13d626344f785b10b4e240c616896693d7007c2b589890b8225cc1a990408983003c006800b0bca23947c387971292209401780291b2a27ac4d890210d5a152424f84c109ae240a4f5c01f1b2a26c4202800f001a002c2f288e51f0e1e5c4a18c5f0e6a1cdc74387eb0fca24343f989510f5a27ac3d588e3214a237c135865720e94086007800d001617944728f87204223f43cb8949104a37ac4a18c8f1fd21dc4376902312a21fcc35787cd046a3572812cd951361408600f802b005a0d2417e4f87863e0cf48494d95801e003400587af0f4e24347c589508bcb003c006800b0bca36544af4e87803e1cd439e89b10ffe10143f24dd393421cdc3b74d95803e0d44007800d00162ebc820856b20952ebe007800d001626344f785b5215e25ca2f2c00d0016003c00f85e506ae260647d85c10b6a409a2f2c02f005a179435d86a68bcb0034005800f084a414436089850b7a16c481342a1854217924bec1d105d1179614d842e857f1c6c8508950835f2ed45f841ab928632346e94115805e00b482f4091877e0bfa00fc98112f23e1c4c1897d005e00ac007800d001600b408a83df07c20fb447189b1003e0bfc1c983bf12a227ac0d587c101221bb481041ab803e26044bc800b001e00344be8f87130604541f088e3005600b417f83bf0c5226244ca82fd0356255c640879713520d9c2dd88fa81230e4c007800d00161f0481487a90f561bb44d2890d11be1d343f586590cae02445ef826b0bca1b9a00fcf87130625f408a83ed1362002c007800d057e1fc43fd8951003a408c007800d001606bc49f81ab0f2e250c62f8949104a26044bc802b005a0bfc1c98deb12fa3e1c4c183ed13620fac1f483df12de25a400f87c1204a17ac3f58fb30e6a26247f4876f11f217f42fd82c50d5a2f2c2928b9e857f04544be8f8713060fb483789b0835f25f47c3898307da26c43fb906e822b04540d5c98112f20c7c7434115930225e47c389830056003c006800b005a2ebc45588af115a22cc64688f1104a23244a6879713520bf417f836506ce0e4c47288fb086210bc15f82c7058606ac0d981af134a26546ca880d11f2414c4cc86b3022a40ac4b3411592de25a400f86b30d5e14b45cf8bcb08fe1a4c28481150b09414e017802d205f1adc353502b801e002c00688f90ad62634251879b0d86240a5d7c97d001e00340058307060a2ebc49f898112f225f4015800f001a002c01682fd205625cc1b1906ca05725f4007800d0016039c2e09027a0a626425d7c97d060a26045d789789b2b26044bc897d175f00ac007800d001600b417e836520d926064c0898d175e26546ca908713613d961638f649de70e8c779501b87460ba480cc279085d212605f88489b2b002c007800d1b2a259c4c0898d175e265480c85ad127d40664c08baf203625cc7c38065005600a400586290fda406485b4d9593022ebc8154c7f8e9a))) (q (q (ReplayFast.packedGroup 6 0x1e5c5f28d2e9f67034406c814e9f3b02d473a48fb9406004c00a801111f53e2619083049f0b0c5418c81a1020d3cce26f900909b5297e7998305060e08640738a5e9e7329ac54e8a8b15422a3c7678a8c9e672fc45934f2d85fa02c46534c13858a2f32005c00b18253c3e00590029e13002c8034f0380163eda631c00b18c53bb600590109213002c4844ed380163b4a66bc00b19ad3b160058f9c9d6b002c7994ea780163cb2678c00b19e13a860058f0e9d07002c7534e3d80163b1271dc00b1dd936960058eb4810f002c0434d7980163a0a683c00b1d4102160058084807b002c01e40898016022201fc00b007d010600580408593002c1644cf7801638f2395c00b0e5533d60058e3a9963002c65842438016090a653c00b1b4931860058d06989b002c6534c47801631825ecc00b19e926b600589ac97af002c6264bc7801633da5dec00b178d138600584e080e3002c0384baf80162f5a5d4c00b175127ae0058bd8936305ec0b7838c93530c8c7f649a58a3a125a4d0cc8d0d25265628784f693130a34170497382da053246fc28504dd18f64b987f3125e201449f880b129e0f2431e87d30f62237c30685b912cd25ce00589890792021c4b9899506ba0b7c14787cc932b002c4b989890792021c4678caf0f9a18a4147851f05be01c4396817904060c024b9c00b0792233c4b98909121a26543e6863d125e0ffc3db88e292e70f2478f897311bd26661e48998932b0f2422b845b06be26544ccc1750f9d26560058989079202140438089119e24240e3829f125e32bc33b875f0fd126360b8845a9313002c4678cf711be20241e4897392e61f324c1c175038d26060b7814e92e718a43da890c917f0c9c784463d853e18a600588cf0e221c645d483d112e624fc31e86291c7605e44a782fb05fe171c104836311f518f6005871112e624fc4678ba907a21c6437689810f9e18f44af8989117e1e5a4c0c00b12e624fc4678ba90e32260245fc00b12e624fc4678ba90e3222fc4c0c6211c7625be4b385b9129d22fe005894d106a25045da89491bd61c4447b870b003a25cc49f88cf17520f440aa87190dda00c446188bf0f9e18f43f8895f129e25bc4aa89831fd21dbc785854b05820b1441f89811f8125be005803f007a311c18e831911ca0f7c1a682c71ede23ea314c00b119e2ea41e88973127e1bb438887190e1600743e7863d12be2624497879712de18a24c4c31f068a0bec06988fa8c53002c49786ed0e221c644678ba907a21f3c31e895f128230e4314463d8fe618f24c1c00b12e624fc38888f7119e2ea43768983065a1e5c4a18c8d07a21f3c3f8894f0d2a077417f80d30b8e23ea4c1c70b003a25bc497498180160cb43cb89491bd6055401e803b006222fc7f4876f1abe0b144728eb301ca23ec1b180d3025d25ce00588cf17520f44388871912e61fb43e7897982f225d617d82ff06ca08224b9c00b007a00fc60f8955119e2ea41e8870b0e2e1c6438886ed010a021c497863d0842257c1f6897505f605ac638897292eb002c1e8801d008200ec044836706ca23ec4728209058e0bfc06c817909361f3c401894f0ad2135c7b78903207e232a31ec3d1125e18f449f8361100a25163e7817905f518f64678029128a18f44a74945928632344a289738f66238a4a2c3d1128a0d7410482ff02f205ac3e7844118e125164a288f68c7b1e5c2dc831f1d5a259a014c00b005118a600588cf0f66238c1df829f0e221c645d486290fb21ec431788df028a0e3c36f8bc70bd118a600583bf007e00f41ef83ed18e225540b5831b05fe0d2c104429f8f5e243210bc63d07e21f6208bc7f10f9501961d387c0805b11fc23c8bbc8057085c14f86ae8053202c7c2401f83c60bb2007c8c1062d003636287a48017007c007800d001600a44bc802b069e0d344c0893e8057424c014c00f001a002c016831f005226a40158973134a26244d88629120626547da8983066a25d483586c920a100ae015898d005226a400f800f001a002c19b85af12be3e944ca402b805226a418f800f001a002c2b589a1131223ec4d8862906760cdc481899512ea257c4088e5880530c7c00f802b0052003c006800b06720cf419f895f12ea25cc79c8bae805b00b44cc800f001a002c08b893f00ca17044b9801f0b4e2644820835711ca07a43cb8943191a35e47c4411780ca007c007800d001618a44ca811712ea0d644d8890320d61b2482889eb0f4918a600f800f001a002c2dd85a312e626441ad89a0822f045c31449b1803e003c006800b0b7e169483089728c53003c006800b20b21e7a08bc02d133207a4032801f001e0034005835b06aa23ec4c185bf0186240c7c48887118e3c0c6ce86970dda160417688a112ae18a481c89511006321c00e82c7047e045c21b4629801e00340058393074e254440187cc80cb003c006800b12ce3ecc032895120ba18a4032cfb3001e003400586170ad627bc4c689b100ca26a24d8c00f001a002c4f789b11351019600f89950b5e25cc1ad8064a04714a402350218fde1f9280fc19b020d3e2e0cd814e85870e8c0f582f083cf0b0c0f382369f1300b44cc8c4983d231227c3cc3d1b393a1e081831c9c631d343f24de78dda35766ae87cc9ba70adc3f24c43988608aa6cac4051f89310e15b904288eb11d434b406580ca) (ReplayFast.packedGroup 6 0x37d6685852f14560b0c52387f91b11342e2978a2b1a1636262e38a3e9a1732ec52186f70d2631d40ee810f010201fc0418def1b123d1c6ce8d0b140d36261618a47146632ec52186f70d2611cc63a852f14561a3c051809d1b12285c6df8a07058e1e7c1a78a0f043237d450d84df09ae427424f87350d661f9449283df106a3dba6dfc3650f3d36260ee8e571b7d32ee1618a471bfe362451f87ed0f96437c8448cbb142d437e376810f010201fc0418f471b3a1a543498a0703ba342e3cf8d0b0d1e028404e805f00c609443648a1b08fa287c24b90ab8ae2036a685c2470f3532ee2978a2b03660b0c5238dff0fda1f2c3e78cbb07261bb4040807f077e284c64a8a0f1a160f843f284310e6a232c6f58d5f0eda281c2a783651cb2286a65dc7ed197542263f98cae919f15dc2ba88ce9beb14bc2e28a2a9bcb197c3f1493183a21a523a5c9310e95378e1dc87d29b2f280c6c4c52f0b8e28aa161c2c31aff28fc6b8c52f145635a62dc85ad1acf378c50f483786be403a24bc58f0ade125a419c83706110b0e1618a1b1066287c6b0c52f215628aa6a2cf3f1d9a0412161c833143e0b0c50b8a33182e28ec3d3873d148620146a28f3f141e15ac519852f1456288c6b086371b1230866bf87d8982f203c643483394660b0c50b808100fe020c41987a7148630847a38d67063e0d541b5836d141e281c501821903d2305a6b3c2c3142e1e9c52188050142027c22f83b91bc9305e6c58c170d5d20ce1618a170a5e28ac05180a10e6a1cf451d880f1b2e1e42161c833058628cc6aa8d6892bb323c17842c3906625742978a2b147e28cc39e87450b5a171c5118a031ae203f46b38943191e323404f809d0126020403f896d010604ac098908901720d5c7a382c3140e07a4834869705e2141c1d283a7125920ce41983e714260f7c3eb808100fe020c3d38a430f621ebc5138a3721c209b41c885e70dd237d45ed4dfd841a076a6e6c35b020d25962b68a26906714bc5158a3321c628fc86f8a230c6e1f644b089651bee35f441a8cbf0d5a127c50d852f144628ac051809d1066287c6fe8a3b1ac2135c3648473140e1a5c16381e91ede3732419c52f1065438e2978a2b010201fc0418d67128230e48714d678a5e28ac3cb85ad1acd43ae34a839303ba0be2874c1d5041137c61a1879692bb283c4ae8a071be2439451950e78df620fa872c329214708643578f4b924a22cc83e4d558e7a28ec4008d549be328cc5078d6912ba281c19483ed0e7a086451d8d5510023d2c51f4ccb87260e6c7278a1292bb028c0508ccb1476257439a8df1147e1b148518790a1c315ec2bc88ce9be314bc51585ad00fe020404187b11be1257650790e1147e0cb44ae8a0f07da020403f852f1456020c871c7d90f6218dc6f8cdf1144d43866658a3b1bde1ebc51b87a7148620046bac70b0f95332e5078ccb147e0cb41f68a3f0f2e250461c852f1456437c51186371ae9437e040807f01061ec42b98a26a18b14bc8624ccb8eca14bc51584250fae028404f809d010201840418def1996287c86f8a0306de04cc86b8cd31882206450d8a330ec21cf485086ed0dde28dc37287d305ee0efc789824ca1bf332c86eca1f219314bc2dd8a2a999714bc5158ccb143642ae2b585ab1445332e2978a2b0d921e841b78a030b5e378a297c52f2192290c04f8ccb014642ac34250db82c210c286cc0b905d6035c5054f838106018c2b685710ade13dc5ed88ce99973e0c50f860319953e0e8648a431f0635aa86bc09f013a017c0998131015a038286ac35b0f41304e1608c12a1a71bfc162876e9f073e0c3fb8a3f0b4e028c04f8a231b42192c34250cf8656030c1d38be9219d33260228341199114be2978a46a1a315dc06e82fe8a5f43246b445278a4e14bc3b650c99f06200c3f890c9147d433e1f68bf6a19b0b1c6d3cda7085d432e1638436a19343245234d759aea1f62864cdff0146027c040807f01061a1483d8a231baf190483c4d67865a359c1a28dd71445431e17e80ad194d43162dc8a2aa18709f421750c18fe21f3a85fc31d048e0c5a85ec6ef198d42ee2b584b69a771c2c69d50b98cde10da85bc14b071d42d63798694a1631bdc51d50af874e0baa855c08100fe020c32290a58f56289a851c8011ad142862a7847d0eda3f6c3494dbd8146028437686f31b793446050809f1a214276519876506c20d941a78a17140e1b3c5078d5f1b76362284bc3231c31425622e83ff07b5371e7c18dc6a12702d40865089813e02741a68130a10f04cc09880ad021941ee3eb85910146027c03f80830b4e16b450f8a2b0ada19946658684a0f31ec45134ff989ba3fe426f5075896e11b4371506f86920bea836c2db0f1541ae1e68ba89a1307a468489d6a0c70efc1c4400f801e0c62830c26d0dd1415e17e82f902ee415a82fc2f920bb0eec1de8070a0b30bf417c86a50d4e05dc28e9057852a01c2498c82b1261414e20887590fd541461b283670095412e1638797186a1dba821c7a7158541062bd857912a940fe28f817b00e140e60b4814ea05f409c30e8cf5189a40ae1e087cca04f1f3c3e583c3189940965d483d10f9d40462b18682a01310243f35007880e1f92801ca0f0026004400a89549fdb2bcc56d8d5315813f0627686e89f6f158c409868c9f6b009c01286989a5f)) (q (ReplayFast.packedGroup 6 0x282c7c386ff075e1eb437e8a371426210c0858449071209b4115831d1b0a233c083410b8106020403f8d711e8e0cf45198797129220944a18c8f136625b468887e507261cd47df8f5d104e1ab425385c11acd01862028063145e358450d86b90102020c6e887f302161f2c3f28d910ebd017e1198a171ae2028404f808100c2017c65d822b19c2365c5078db31ac9365e50b8ce100c628bc6b08a1b0d7228ec041808100fe35c47a3833d14661e5c4a08bb51366028404f809300c2017c10c8309060a0f7c0c6845508ba1fcc1ed837d07eb0fd48484ce180c628bc6b08a1b0d7228ec6b88a330a5e08cc3ca8a471a1a1cf45098ce107f243aa670c52f0142027c22a8ce108b932ee6cb801b1ae2435c6b08a1b00c628bc051809d0106124465d50eba122283a870c349080a0c5286ec3f306090406080800e9ae3358450d8063145e14bc5158d71147e372c50f85bb140643661b38e60a19b005c0fe8ca6a1630e9c849c32105d141d61f682191f1136de235856b092935866b08db69f0f1bc45054f83900a1f2a72ec7f9192134667aa8d189bff1fb43cd4def8a9e1cdc72e8e669b23018c51786ed0e2236426b2c4051aca37b620783149bcb25244128d369b8f03f41a6831881b7005c06d4dc580c628bc376871b1b21316e0228c5b1b15370665390c7002e003a6dbca1f0a5e16dc5154d919416290a613c7f307723442511c6b7184d282e6e08a1f0a5e28ac6c98a0b1b82018c517808100fe020c51181fd21c24292511ca1f0a5e28ac5118d9105fa0d9c6bf4d91943e018c517852f14560bd42db8d6b9cc2286a511c05f05f20bfc1b380b101b9282e6e0808100fe020c7a38a23063e282c50b833721ae280a505cd910106020403f8f470f7637b45078323140e282c6b54d919b8234ce86e8a1e9447364451f8083010201fc7a38dc1143e14bc51585f50b76168c5018a2321ae34cc1b6895700ca285a699c591115a22846c88a3f0106020403f8f471b82027c04e8a031b6e435c1b7836d140e285c1d382eb017204ac0718d329a63280c2978a2b013e02742d1812b026636dc071836f1a620c226c8c52f145637046c14d7f8b76280a6b2c3db08a9282e50587f906d637fa6adc6bf13fd282e0318a2f0d7e028404e8a0a9a43035c1b182fc9417080c69049ff86de1e824b2c3ed1f110b0e13f827b046d018e040807f010627fc5018d7f141636446e28f4712ca255c6b2896512b237ac4ab8df71afe36441618a471ab61fb452187f514761a3c03080630e66282c4ff8a030a5e28ac050809d01020dbc3d086c9143628cc2a786951c4e1db40ee8a370e6a09347c190ec92cb020c040807f13fe280c6bf8d911b8a3d1c1618a471ab61fe450b87ed1486282c4b24d919afe27fc501852f1456287c6e383670f42379450386c91b2137964ff8a031afe371c1b382c3148e356c3f68a430a5e28ac50f85f50ff2285c347806100c61fd43998a3b1416020403f80831bca24546468959126a40a43d48d5f0f560e4c51b8735144e0be437281d721c137966bf8dc70586291c6ad87ed14861fd451d89ff14060d9c2978a2b143e17d45058de5126a317c87590289bcb35fc1618a471ab61fe450b87f514760b1c3f689ff14060d9c04f809d02621a3c03080630e66282c2978a2b0146020c6a38d5f14361cd451987370d2628dc23984d70b3a41d26e3c2c3148e35fc6ad87ed148614bc5158a1f0bea1fe450b8a0b13fe280c040807f01063d1c86b806506de255c6b2cfe1140d356e041808100fe356c7a38d651486282c6bf89ff1406379476c8ecd0f3e371c50b831f06de0e9c5038f8721b137966b28a431afe020c040807f1ab63d1c50589ff140614bc5158a1f21ae17d41b6836f142e281c6a5c06503d2352a6b2cd7f13fe280c6698d7f0586291c858843b13fe280c04f809d00fe359476c9093025535966bf82c3148e42c421d8def0f9614bc03f80831aca1e6c2b687751bc942c6041808100fe28ec6ad8f471afe0b0c5238def0f9e0e4c50589ff140642c450381e921de0c7c1b6882f142e232449b90cca1df1e7c6bf50b19afe27fc8248a029ab735fc4ff8cd31405282e6bf8def0dda42c45058d5aa16335fc1618a470fda1fd48588a42a1db3c4c37250e383ae082286fc2eb017204aa612cc2509ad43768628a3e9b8f027c04e807f1b8d42ee07e8c52a13b09b4372509581ae0bfa6ffc0a1013e018402f909508bd371e0958dbd8ae215ac0864d89844a0c52685c01701c1332e1b180d7127527fe4ff852f145616ec6e38d6694170b0c52386f71b7a28ea4d4c6f7135127fe1618a470a5e28ac4ff87ed1b1127fe4ff891512b20b0c523868f0a5e28ac03080631486171c51f87f514761ccc37b8a0a92cb25940324a0b8ff2285c3d68a13010201fc04189650f521f0451b87ab144e43841368ccb0fba1b924b2c52f1456020403f80830bea17bc4b28a1e93ff0b0c5238a0b14764374685852f145615ac2b689ff199e36226fac74d0ffa344e1ff87e49a17344c86e8a0b1476342c50d856b0b66288a685cdff0586291c2b787ef0f961bb4051809d01061a4c2398cbba176135a505c52f145632ec52186f718ea1a4c68587651bea207450585af1445282e23981dd021e14bc51580a3013a15ac50f85b71436137c3cc86c9140e07a45058577194d) (ReplayFast.packedGroup 6 0x1e5a88ccb7307da2bba88bc6870d16145c2b351159b5a264c18351138c9624443f182b9083235540cb85a109921a2a888c05f0c9624443f18413176616842bb8104a21f2034643505d80be4172886c0d306be0bea42dc85b10e9442e02f8ba90dc93d0e02f83c307820e0c0388bbd09de17a245dc05f002a3d0a296c41107120acc3f5418d864608640f48697121e246460a8bb5111a229c35786b3060a0c24015823705d20bb4296818d04f6109c0b1884b1175442602f86150c3201c2644c2c71ede299c1b3842f0726086417c81dd191208da6c0cd810fb1308639e8c21193d441e1f687d8a20b43f4881c57b220315e487fc9510f4e24ba87ed0fb16f21eac5a050fb8f4e1ec459f4d0796e2320e3d38b72928b017c87590ed21f61bb438887c917521c640b781790c421874683894507160e3c23082ff063e0ac413681dd041225d41b190fd1906354459e87b116ed43f620990f717422dea641cc8316ad43de02f8011002a18a2683c05f21d643ec5d4861d0c42341c87b50fb80be341c87587cd079e0efc67b8cf521ef2b2487b8ace84df1ba437182b304dd43de2dc85bb15b2334c52750f58b76293a878c05f0026004400a88e29a0f017c87590ed0f7243d41e78cf719ea2c3c5998d0721e137661f0832d1bb1341e02f90eb21da0df476487b921ea0f3c0bd87c907923c242888cf5166633dc5878d0721de43dc3f387e50a8a1d64513865d21f3168c59050f780be2b941c9837d0dd21b8c15990f70eae004c59b841715663b3c6df8a789a0f017c3a68d06a1ef0ac413750f580be1ee487590ed121218745998621161e16e459e879f0f720d9c879c5bb14b143c62dc8b3ca1df2b5c3dc8b3aa1db017c30886131e122422875c05f204a1f2a4a2c05f077e251448450df80be2014753400d86d6203c006453b8a7611b427b50db83ee3a8a86bc019020d43463d78aa6a1931ec455350c5828a0e3a83dc7af153d282e3638a0aa0d30ccc54550378f722a3280fc7b7153d402e20b84151e8d3f7e10c821d03d93f0e3d68aa487530ea4162842e9f0f253441a894318be0eac86d87c09ef320fc44f884a9e93070c3454f138c9e3bee3a987e29de71b1c3c94ea18092135a74fc409080e3d1a6e5c2d908bd03fe07f80849b8b14cc7a44db387e60c32079c0f3010936862b386829b2f364c5524cc788fa331a2a0c5410105364e3d38aa69b231d148724d858f562a5a6c1c05f0d86158c838868306da0dac025900b09ba119c67c4d7f88fa382a6b8c7a9153d35ae1908d3c9ad32b5c5688a6f15a6284455489c91351359e56881e914dd3596190833514d935865478a8d07363ce26aac1a1083134ce035862c9a632b5c37b8ad09a331eac59d4d1180be004478145f389e22c442f98b3299c314cc28685689977089c18a4c9786b230ae1c881d90455309e4eb8c931ef12fa620a8a429743196c523c7570fc5290e3ac87e4947f1ee459f4a3b8f6a2cfa51bc2b90ebd28ce5f48bf6945f1ee456d4a2b80be004c00a801112a1287e25b8a1b89b6137428a849a942f1ea45a94a138fee1f8a507c04904ad282e0248254940f0adc03fc05f00fd280e3778fde8ebb15ac868475b80be05ac03846278eb6023c3ae46238c4601b431349b3866a40da016c025005925b601c8ba091bf0cf483448cf866a3bca418c5451d3d1bfe1578f128dfb075c46f452f81663f0a1fac4db0a6a137a085c05f0026004400a88f881471eb4564409d80be004c008801512bd024e059901e8107017c64b407f80263a82031c5a3165d017e2978a2b00c628bc6b08a1b00be1af46b48a3e80c3081c354405f80c628bc6b08a1b00c228fc6e58a1f0a5e28ac03f805e81030b1c647808080c3358450d806300c228ba040c8c7138d01fe0858d7e80bf017c0318a2f1ac2286c6158d3280bf283c2978a2b00be018c51780931486358450d8dcb143e020c040807f1ae23d1c19080a3013a16ec26e8a03093e39845198f2106de1fb45038a4704320fb46aa88308127017c041808100fe35c47a38063145e14bc5158a0b074e1bb404986a50d46287c0ee84730bea43241fa8a0f0642424c44e88a5176a23cc2dc8a3f0b0a02e469843f594161bb40498a1f2192280c2978a2b1b26042e6b08a1b00c628bc04fc35b1cc1017e0318a2f1ac2286c02f8a3f1b96287c50b852f1456027c1b68d7e81430ee43e7409f80be28fc0318a2f1ac235aa02fcd611436018c517805f140e1b04030d0c51856287a02fc05f00c2290c2978a2b14161bb46c180939ac2286c0318f73145d018602f8a17012628ec0308a13013e36443db8a36813f018c5178d61143614bc51586a30922360a049c0a301423714404879280c3285c6138765148e017c1198d7100c628bc04080830ec21ebc51b8d911df5017e6b88233142e018c517852f00be291c6868a130f4e290c1dc907b1b42346202fc05f0106020403f8d711e8e0cf4519879712822ed44a18c8f04661e5450b80a1013e02740308a0f06ee0864184830501c60f7c0498a430fe6116c1c990de8127018c5178d6114361ae451d8083010201fc6b88f47067a28cc3cb8941176a285c02f8061141e08641848305031a26cc04987ad07e901860318a2f1ac2286c35c8a3b0106020403f8d711e8e0cf43cb8943191e08cc049896d080a0d4c50180611486))))) (q (q (q (ReplayFast.packedGroup 6 0x6942a282b9234f004400a892ea34b15140d282b90025468e201808306921004688831890f721ec42151a189ea09ba8cfc1730389467600a8011002626428cdc3c7038d46666888415140e1faa8cbc25504a60a2c17051958eae1faa8c9c34b1975464665380dd00d608228c7c28b05bd46360fe82fca317105418a5189809a04c28c3c04d025d460e28f88052306116c0ba8071230b0a241c451838a3e0a3c44b8070a30338d43f287531a2145f63e4917ca2ff034c17d517d85f6034c62645519b8e03f477a855119b6020a8bdc3c7078a01c28bcc51d00e1272e1e087cd0512260405b838e8dff1bac4e586fea2ef15e42bd88f8a2eb10bc64982e8a2e70d6c1ac804a90470f0441150c18c2e43028b8c7f1122145be364916d86b21e828b5d16b14a20cb4526516b868a0ccc5554fd98d1a3f6434151698f6e1ed456651679f0a089401f516598c244cc8b051638d86313a8b0c7cd0f96187c784515f83ee1a9a8abc8051da5454e1638f6ea2a30e4c8a2c1f505f144f63e787cb22671c8478450c38ea6004a84dc04b09ad3aae13480129d4b185c08b4d418fc61f940d2864f080e004a642c1f9079e0bfa1dbc56b0ada2c841db87b915952f565ea83cf07a23a925eac2ff1d06162463187d2876f15ac2b68b21076e4532482c38f033a053a428c31908410ede2b585710ade26442b68b2117aa0edc8a28388876f15ac4288b25120a0edc2b685710ade26445ea8c8500e2430c4a18c8f12820f7c20783ff15622b8c6a081dd03fa44cc54a914121260e9c5974d41976a15ac2b8856f132215b459091451a813a0e06c82fe9a830e3c0ed816b041e426a5eac56b10a22c9448283b7218625045da8943191e15c42b789910726417454a8d4107be103c1c083ff15622b8c8498bd51f1135062b58851164a24141db90c3129220942b8856f0ada2c846a083c3227935064c8807103f60a1c0ed8391164e083c7558d40876f15ac2b8856f132215b4036806f1d0607740ea81d703fa0edc54a8393117e2ac4207831d1f160e42482c56b0ada2c84482913d8f562cba84dc2ff1f122a52642c06b04c20ede1c4838f0826053a1dac3b7076a01c2482d1510ad62cac4288b252186253441a89491bd6250c64789050ae215bc4c8856d22a6426c5719157164632140ee81d503ee07ec0fe8a7719ee2a54163913d0fa60e4c1e1842f138e424c1ef8a5715620e4418e80f9029d44f63768711227a1dba642c56b22ae2c8c8a9909b15c632148aec6a90926161c8adc7d322b30f0c1e08070990b15ac3768711190a44f689e8b28a2af1fc430b91558f9e1f2c1e18c62a2a715ac2b8856f132209b40eb8261165233dc75283c30fa61f3c37687f10fe62c8c571913d190b15ac3b6876f0a9e0b1c57c8a770d8232128a8c56b0ada45345904ea580e2318c75248518ad615b45908851229b1ec45984e8d811a3a328a5c5130e6521462b5914b165e21448a3c7ef2282318467fc3c119ed21462b5914b165e451c8618949104a15c42b789910ada2cac42886ed0dde2ca437290610e6a1d643ab8b2719fe004c35787dd041e0e241c8906303b60e4c0cd8a9503ba0c7445f8ab090a315ac595914722962cbc84d8ae3218625246f58c810ada2c844ec898b0ae245341c4839107260f0c1e0813500e23aac0a78cf70fce1fac0bf87f10e6a2c8c3b6876f0a9e0b141608af91d6612340d885f110a2453e05c858ea29b451c8618941176a15ac2b8856f1322103c55883df120a35445ea8304a29715ac2b691498f562c828a3c56b0ae215bc4c8856d1642451613691438f6a2ca28a0c7ef204d367e17c8d9f05fd44fe595913d8e6e2c9a817c807205d430e3cb89058ad62414558832721862a52482c31f0ad615c42b78991120a2a5419e833914ee2b8c112913b87f20c52482c31f0ad615c42b78991120a0c6418a8f8507f2035c571912b068629da482c31f03aa0894482913994ee0d0c57150c3863e0cb41998ae314ae0ecc80742818502430a80cc27f203144de0a78071033a0f0489ac261071143468688a9ea0d7172c4fd405f80be41aa81fc05f207d414602f9050a0af017c82b505f80be417a812c05f204940be02f902ea04f017c813505980be4162846c05f211900a602f80288017017c0054f0f80be3c3a784c05f1e113c0e02f8f0298c7017c6314eed80be3bb2484c05f12113b4e02f8ed299af017c66b4ec580be3b1275ac05f1d693a9e02f8ea699e3017c6784e8380be3a0a71ec05f1c7938ee02f8e3a9b4b017c6d2401380be004a008c05f0021005602f8014995b017c6564cf780be33da395c05f0e5533d602f8cf49963017c658424380be090a630c05f18c1313602f8c4c988f017c6234bd980be2f624d6c05f135933f602f8cfc97af017c5eb4bc780be2f1a5dec05f1779138602f84e08097017c0254bb380be2eca038c05f00e12ebe02f8bae9753017c5d449eb80be27aa4c0c38f13020e22899c01703ae0e3c4c0c19d130144c63f98e80a25f0ba4176869702c6141c421512d83d61a5414082e89adf0d5c6b7460f8e161b9a305c05f0c1e182c038512b8ade15c4894c2fd03ea00f2893c3571de944963fd8910a247017c78487cd22430a4c17f4f4180be00547a04e1780be195c32c8e16a23f1f94503831ca23b017c1018fe30d4e147482b511b865a) (q (ReplayFast.packedGroup 6 0x4c8f981a524d2004c0d085a116f549a615c82b10dc949965448b77154e0cf45448b6516ee3d34561524384e6498400d849b07ae497c036925d00de005c009814d057217a437192650ae6198c93486c9041a416c20d8c951006490a934d2430fa61f2c403880b0d9a07d471b4f959f2a2c7a933d23d16ed499600b814d0bd2498e3ef87cb1d39498600d8499092a1a7c287925da4ba497e0d2819d0bd1497600980830562076a92dc417082a004a92cc1f900e1495e0b5814ca4ab2b1c56592418b562b3a713cb87160e2cb42d58b4a99432cc45b28ca1161509ce2b682729407399c6dd8e2684e7280c047808d0036490434f827309ce13cc299853d1ed6495420f857316f61a0c2228684a4ab15cc5bd81171d3b3a7456d87b716d5494e53f8ad315d63b9454e525195b249263db8b68a44304bc098817101c13e0e5ba8b7116d62a1c5608b630ca71cdc8484273a4821a7c501808f011a006c00b8273083e48847b5806d029a17a432986431f061af473e922aa443280c9109248a49f2f5c3e9524da2f6492e1a482f8a493023400d80170ae617a40a6806d02d2125426792478d0a2dea922ce7d0f662b6a139d2410d3e280c047808d0036005c32b921f029a01b4035816d02d21f4c7b5849509a2131c26786c10d0a151c3ab827303b608bc189830f02623a745ba8b4d0b8e299a920ca03011e023400d801709360f5c036814d243e108c20f92410bd215143718f3f100a490e73e9218a483280c04683d7002e006c24d806d029a48842f452278fa610f43e5521f8cae17a2501c56d140548462d58b4ea40f1e9c54352058ff61a0a501ca030036481436186b7093148169108a03240a487c00d86b9092a143c8308515242215cc903877b0d06489a91fd1d9163d487e35c86570ea615cc90352058ae6487c902523d8f5e2da2902c01b14060f5c24d85150ae648143bd868316f548ee59785ad1699280e2b68a02a4730d948a2522ba4662c22911cb5913f229045b18a871582063455251f9843236028f8cb79165e18dc5a65015a4462c92734ca4513fa2a245ad8b65154e26a45614a03a3f247c400d801714061af434f86bf092a48ac026806d0a1e194c32190611cd2397c65a87cb202a03843cc92378266485277ecefd166148d65b292318f5e2d72734c6bd0d7e013400b8e69246148ce59785ab169948c67fe900196122cbc2d98a669dfb40045854a03a3f247c400d83df08e6126c1eb849900de145483084d1098e1b24313922d0c5e3ff490c8e5f196a1f4c10683930702076c1078efd2462280c610c7af16a5280e6108aeb14fe280c5ae523196be2d9c3a28d809dfb12645b98a8916b63bf455389b315e939a6047808d246210847348e5706da0384097523187f2206476c522f969e2c7c2d18b309ffb1e9c7fe51f98ada48848f885732456131c267922d23f22dea916d0610c4e151a915c57323e2006c24a92070a1e418431351f98d061a1422291f8a4532cb431b8b4aa44f48643d38f4496ff2dfc5ab4f45969e3d145bb52258fa61f2c1dc881aa44718dc5a152218ca6487e3218b7aa43b1e9c5bb521b85f20bfc1b180dca4332de43d78b6aa42f3a1458f52039b9e29d28f8c08f0036103c32b9211240647c435e869f0d7e08bc2b681db092a0e1c28785e8a3e315b400d86572422480c207808f09360f5c24c806f0a2a17a490286c90ae60e1c3ee91f1045e076c1068cd3242b485490b8a550b5e2c4290bc5a30b52296a90acb23161a484e2dd8a56a4234824273915aa41317a41c187d2a40715b4901869f0cae103c047920924221b0411781db070e17a429f87e2a423006c24a85150ae61f8c8f88b7aa4172a5455185b11521482634f865707fe103c04783df0fba20742b99207098e133c360848f0d0a151c11781a909e6076c1c0826100e205c40df82ff2412482c5798b7515822d8c543920f86723d32905d20b241b1ea45b4520b9d861e5c4a6883523622b842e08a50a413292c54a85b51545481e00d84950a1e145425a8546a407195c90186cb099e15b43418926a3ff47fc55152038cae006c3ee9203240b15b424d84990a2a131c2a352038ada0f5a900cb7115e62dac5ac83391a5d47fe5458aa1153e2a6c5c08d2ea3fb2da48fdc7a916e947e6273801b23ef15b424d86bd22b6205a8fac3c300e147ce32381970d0947c615c91a50d0a1a0c0cb87dd0026189c2799060a3df0c7c1938319200547b65d18304a3d71e9c8d351e9a34e479e3d38a2aa3cb1b943868243218b417486251e38342066c1c851e1833602cc08651df8266391c02651dd83d20cd411d51db90263d228ecc5b9169d3e562dc85a7169e190459849ad90163e544d651d78c9a19248d3c013234d3ebe4098faea3ab145428d868ca3a70b3c8e8c40108b9473e1e787230f993bf63768b5b07ae126c371851516da13743778efca39b01c48bd917ea397022c046875ea393158c345430183fe0c0277bc3431ded471e3f79164a38b373c3778fdca38703f42d089110fc6105c5d951c1874a10da8dfcc310f9e0f3463151bd81fa0d4c18d50218eaa40828ddc415082e00528dcc227063546de327908aa36b0b3c12651b38b8216f45294e87882e3a1a8d8c3a7086146a68d291a8a35f0fe41c551ad8ace1a328d5cbd70fa144ce155878e9f531f2c8998fa8a353) (ReplayFast.packedGroup 6 0x1ba2983c5b914f5381e2b68e06a40312447c1c5731c4d31e632b875718f126866fe92010f2e1ea44a189a116a5381e1398e070a3633e467d86b91f06249c3048071260e4c36934826526171b94374930989e61d82983c6071ff94c1659893038f4e2cba980cbbd07823ad27c1c27319f233ec35c86c1099e131c268869f1c0e146c2b98f8316f6182403882652573176c3744f83881e10441ff82e30826146c5bd86450c12181c038857b0bb6043498083732442071434587dd1f06151c9068edd25714c0682e829704c24b32955c5a725554bfe97292b70b4e4aac59852fd8f5a3cba97dc7ad25594b6673e8ada9c0f4b6434f82730a3615e470392f78ada3daa6b0cd611549381e70382730a3615cc2bc92f70c12180c038857b0bb61ba413192cca5f3004447d85a912cd42ce8ce90b312cd4bde2b992d9124e124471352f591f224fc472895525e70cc47a64bd9900a2f62978cf29163d4bbe30480709c0f15e470352ed85fe0be41a680dca5d705e40bd82fea5d30d2c17e52e796d62c245978b631cce2dc2965c2b90fc5381e13992cb25b21a7c7038272887f10fc220868aa5cb2b24971c7b3163d4b862e085a714ad381e28d8f6b0ae6381c74e52df8fe62f6296ec34d05f13d263ff8f48a5b70d3417e52d984e615b441852d7872a4b1a96ac3a107362a3a969c7ad15b14b463d68ad0a2670ae48994fab901e3eaa965c60d1d394b1e56d8ac115e62d8c5b88ecf150d493e095837093c7385c00a8013258d20c62bc8cf8870f2014766437b963a2cbc2d38b7484e70dec41889e3070e15b413943879eaa0f041e1838100e2143c3744273870e09cc88145e18af643fa1c3c37b070e1f842f086e2870f20c420983ff081e0dec4f192690d3e09cc1ef85790af60e1c044895f12aa13bc9588f6b0d82042c7a088e5065a3d328d4d05d05fd278e2b689e2a0ab1e9c734ce6916e5278e418837b04e60f5c92f857b070e278c37187e12352151400a90550dd20e043e94b998d861d824f1c2b91732021a1c3c5e9070e1ba2418c56d06f6278c934827325a2069441880152412123c9698a2b0f96493c96552d3834a1eb487852d186f6278c13985792412131c35e857b007a168496652cf8af60212966c967127e169c4c85209a562482424a52cb8fbe107a964d0f10f5a28aa963c01113dd278e139837b0ada278a962cb7725471e9c5ba527fa48a489e93f8adc93c70f5c92f89e3251a0f5c00a849b241301bc13749e385721b8a1bdc27313c64a8c1bd9281244e1f2c3e983c107860ee4038850f091e12242bd9209007e00f43ef842106321e649624fcba5220b1c39b86f11f95489e139837b244e3ff2962c5730af64b0e49f92c1932216c4481529d8c8a19545bd522788224a8c2bd929c86f70dec9138e9ca57f2b643d68b74a57b2c2c2d88b30a5771eb456952b9a33a169c4b352b795b24ad63d98b7692434a0c4908af6a5674aa458f52b18a1e11a424a52af96922d145a38ab5252229ea1bdc37b1ee14ab67978adaa5571ecc56552a9961616945985263a5060ce4570437b8ada498c1bd52a7961a2bdc2d98a54a54b15ec7578950a5470234704925ea543343456e529f8f5e2bb21bdc27306f615e42bd9281010a106292bc08f08310dee4f1869f04e6105c2bc857b007e00ec01e9293063217a492b814d00da05b40b484951ed60bfc360812b06f54a76946929b802a3abc51552939c1211a404449e38ada278a6b3cd6715194a2e5618327154d4a2605981069d272bfc59285b314b9378e1d389b29af30d8c17d49e384e60f5c4f18e9324121f2c3ef8de3100635e26f1c9e307ae3a4c90487cb0fbe4a2c139929b242e378c90487cb0fbe497c40d85730c864a4c944529b93c60f5c74992090f961f7c13988071af315e42b9857b1af13a4e94589e304e63a4c7fe52998022007294bc5b716454a5601e800ea5270054008829e9d270f5c92f8473081e4a348018015002228ac24c8967121a23dc2b986f3233a3a4c4878c150b4e3d0436186c9003a22ec085929184322f0a947cf1512592e365c68abf06422bc25c6cb8117194a0e2d385bd15f1278e139928b1d3a3dc41eb925f251a278c94185e8a51b15e42bd808893c7005400889e309354a2e1399280a5132cc42d38b769ee33dc4943c7b3250b1ebc56a4f719ee22b72941c7df0f95495e0579256a50315e42bd8086a4ff1eb45bc527d963e49ee58585b7169d49e658e85b9169949de58e92758b4e2cba939cb030b7a2c5a24ec4cf0a2a1272930c5a7162d47ce036806f07b1119e2638467093139161d38e189bfb39149308b5884e715b4139801b23e637f434f8edd24e2004c0a481a50bd23824277826d092a1b9435c8760a4e30ad492ec26703b53b762088413002537f68f98273003611cc24d83d7093201b4037906109a249740d280130106099c2088edd0d923ff465a8dfca4c32dac3778b709dbb0694009840b08220fec13380830c5e418400b83df24d632d407081db03ba083412586c70ae60434097921724c23b749368b2d24df16a4532526da2d61e5a76ec9431282323461c86971dba1f62930d26116ed49ae8308ffca4c32d6c5b68af516e62b0c1968d2ea4bb418490485e90292004c2088ffca4871ebc5b34ffd9ffa48628f9c27324c2133c26392430d3e1af492e8e0924d2))) (q (q (ReplayFast.packedGroup 6 0x1b463c86c30d9249ac9d48573274d4ea683093ad07260ecc6fe93a90d2624546468959126a4eac5438b6316e22dac57993af8e6e357a9d6c38903ae4bfa9d5c7a90f8211842fa8b16a753285c5ac52898292196494453a792ce253c2d18990a4d715ec65a908524d54816009925d1d460aa43c74c7998f2249a4b7c96f127d31e647c814d196a12741398b990af631e4902926aa74b2da45768df115014e8e5938a7715c62ca46c88ab098f305341398b9911f21264268849b00de01b465a8467093a15ec23986cd18f249ae93590fea73b052432385e898f315cc2bd8cb50c8a17a4342868302921ffc3f581c518f24e740fa9281251a1d7a9cecdfd06c61cd49a982e1049a083c9ce8693121e30543578b6127432c549cfc5a7164d4e765ab8b132167169c5924c7998f24d3483090b291f305341398b9911f21adc35e93630af632d48429380a72b4a04138525da4ba004a47cc14d04e62e6465a88f9272a3ff42bd906121fd4e5635c84950a2a15cc5bd92058c8a481247cc14d196a09cc5cc857b11f24e067fe9315a0c20224949c6e3269a1d8247cc14d04e615ec329849500da15cc5bd8273173215ec369869f243632d432285e9070a1ba447c87a916ea49ce58e85bd161123e69398b688ca71a7c360848f20ba46a41c4838b028a1d6c976826504c224fc472890d11f2007432989549733143c1eb905d0d3e0e241c591a902961d6c1328261252505360a69209272a4c943e587d3100a2e6471b9314973315b49ca9209264a05343e983d11e12143c1e7938109322e647b847398e722b529cdd36d020d4e665b18b71150e2bcc560934f8e7a43927f5cfeb16f12e669a686e304de1ba42bd8b99011a4d3a904c56d029a1af435b938119f648247b853978e7a1ad29cad38124fd4e4e5768abb16ba3b3c5404feb95ba2d945b98a8915ea3fac5615381a70205343f6856d0f961f3428d8cf9177a0a447b55391969a2cbc9c7c5af14cd4e363d68d699ad22a329c5cb5114fe2bac4eb8a9ca7130f8419488ad119232229c0c56d27014e1e56593858b66293a9c1c89d176a180a9c0c273029a15cc8429351a6a24dfe5678ac90b462b2a9a8d351267b4cf43d68062a6fb42149bdc6bd26c715cc9aecbf9252f2be494b8b0ca5af4b5c57953518f5a2c7299ec7ad16994bfe17f82f906ce0372842c7f721090b8e3068926829b053417192d58c1a181c49352c98f6e2c5a171c2e324fd4ae625985a0a4031eb46b1d37b1591180e10c8d6285c74d441719201124d131e96a935d15190b8e0a693510d3e09cc3018cfb098e133c36086b90a361824038864525721f9c3ff8e9d267a31e4171829704c615ec04292c8a573146c3048071050e4ae474e4e7f94ee169c53a414d829a3dc49a8814d26c64bfc73f86bb0ada482273fc7cb25fe1b4c73f856d25614bfe248857325fd4dee2d38acaa6f3169c598532d8f0e11727d8d32d1f6216d457c416182c210da960c01125810c6e03f8d1106354dde2bd935aa6eb02cc01e4f2b9e562b729b9cadb159e17d4564536d83464db29b8c3ed158948a69148b76a6df4af45bb536d833617a29b5c7b30f4e2b6a9b4c6470bd2064c344425f84be0b3414b5367954e0ce457a536586960be2904d2b1092a482437186e9269a01b400b934f011a1d829b1d27f029b053408b8bbaa6b70c7403f935b007d4b863db8b46a5131fac70485e8923f247c464427d8ee209f43b6526f94aa29d47788ae0829b053432c856d0ae615ec5bd9289099e1a140dc8e6da4de4b84736536194ee2cac8658ae2a5131254958806d0a2a4a229afcb63165e32fc58446e18dc2098c2f4814100e14d761d38ac4829b15b40a6493982da24e26f2c4a31bc905369a8869f04e6249c322857b0fce1fac26087ff26a605342f492b10a7e1b04503809d1176004c68890f1021628ac18e839b003a3b3c820414d829a01b40b48495099e1a129adc22906393b9e5868ee716214d662d88b08a6a73a8c940498d82ee26329a8d35326a215b41eb857b264a127424d806d2512249a43dc87b03d94d569aa8aaea6a715b424d806f00da0f5c2bd9351264a4d4c37186e9269e09ba9a9d3510ada0f5c992857b093601b40a685e926a62eea937cb2d24de2c6a9abc0ad00794d561f08ae0a6a719147b853519d3a15b42bd8cf9093612741eb806d00de1b8c374826f269e2eec944c64725114d3e0a68eab0a8a17a29a6c6e305661ba29a5c327067e29329a4c7b315a14d1e9a1873d268b1ecc56b53438f662b4a9a0c1f304993aee3ac8eba9b930044515801311ee372400e533f8f5a2b5a99ec75904be1b92944c5e90d0a064c0a64f039e06089c18a831d06ae4a2299dc1ff05f1382629f8e08a6732b141f68aa8a66f1ecc56c53359d561b92999c2630dd14cc68729002a65f0c5c18a803d04523442996ca570b62294a781c0111e0601fc18e532b969629942dd8b1a97032e045c68a8aa653133c341532783d22a92992c60d19f14c8e169878e93c7195c32c89e2a64300440a6531f8c8a1fec341860319f14c7658b931b8b722d1a98cc7ef1d3909ce2bc8272a62f4c5c39e873916b94c5e5af874516cd4bde32185469c0f103420591e884e709cc28d8e07262e1a7c97b531784e6146c98ac56d0935381e2bc8e06a6271ea45b35311956e0c9c54d530f84ca) (ReplayFast.packedGroup 6 0x2a149e489c31546181c3e587d310160f0c1e082e515e23dec03882071bd215740ea8abf0a42139c9e58851881a102c00942419cfe053435493c903ba3d2c9e681f7040209041258bbd0f9648943e9880b072615e447e857b259e021c01e885091fb15ec47e49e38f5e2ca247ec089010a021c47e831b13c54f3673f814d0d524f247a586270da6270c9e681fb03aa2ef43e592250fa6202c1c983c31d860b9403887970aba2534290883509ce4f2c1ef87af253e2d9c77b8a80a79b1aa49e489c3040e0a4485b8579053d3d2e7a58e7f205e2ddc35c8b0b0b862d3a7a5d3cd247937a610c8f4b1bd14f3673f902f0d7215b442653cb87220aec0a48012a79332d41028bbca78f15e49e2c57b127d39fe7fe8e7f0af215ec882931504da13cc2f391350dca49a43b053c3a0c209b40ed84f30dca0adc3b053c1a5061a1a73fc14d0d763ff473f899d2102469c9e086a903fa4efa9e0c99d2102469c0a493c1226a4ed435453c187be103493253b593864ed410351cd86be473273fce7f25454ef60088f409cff3ff40a68e7f0d5207f49de93bf8af24b3a9ded081133a479a9ddc60b2506213273fcffd0d721aec0a685731cfd4b060098015258139fe354856d1cfe270c372873526bf252441287a726bd42063a89080a5df49a422652838c0a4bba916c3fb245939fe73f879725060cf45494d3380de34ca9dcc38b071e0ac41384c5b8646086462d520f96c62a1c5ba8af31582483c55253b785220f729dac29107194b9e6108b5a84e727d451e8b61150a4b9c5ab414d829a146c2b682730af2126a9d8c08d032a445a9d5ce971e55482656a87af15b909ce1398579241109ce34f856d029a146c9da8272a5ab17747f7427384e64b540a6462d9622153c57b42738ada053428d82730ae64eac9db93b10c594ede30493a700e14eae1bd87a927562ca29dac5791ed54ece82e92fea76305140bd838aa75b29d410c8aaea75749845b452f78ab64bda9d4c8a121614e9e98785df1fdd4e06020803d0b414df614386e8a6db264c3015327876a0e32991ca75162e2c4c57091c515254c7e35e935c99e3201467852e7831a2afa0a6c57902994b366af8a86a5872c74952cb4d0b76299a944c6c926b949ae58c8b2b0b52298a931c3b306c248de1c482a708ad482e594920b162d48b6169845aa41716948fbc5a914a521368fb884c9a5b2abc6968a54a40b2a4c0f48a74a3ff2afc1f68af0a3ef16e42de8afc97172e2c196833114e1432e2d58b309c631fd471a4e09965216a45304be78fea38c24f1c8bf12a923e611283150496076a329c7550ffa4c8a268cbe700e1127658f84998b8229a2233cabb07da2bb2170c26103b505360a6837d0ca609cc239856d0af60b8424e849907ae1b0c364846720c24d3447e803f007a23dc01888c3011202148bb801d11ca0c7480189a90319119e24e856d0936194c17084990d92134403683d70af615cc0a6837d04e611cc23388f90f76397c3e58799100638249b689e29c1303840e48133020e278e18b923512de30843d78a9f146a27b4540818d157525be52289fd16b62a24553818d158523e67fe846785c215b424e84990d921b0c268849b00de01b40a6865304e64a24842820d0ada15ec0708573274e119c3cc87f9039248da24ec56d05c215ec2b9814d0d7a4ac424e906123ed1276170856d0ae61af424e87cb10064d7224ec2e104e63ff42b6937c88cf1f9c3f286571d461d7a170c5730ada05341708467205e2dea233c14d05c21f4c3e5856d11f20f5c2bd84670dc61ba498a87db1c11119e47c86cd029a0b842b6846707ae12742bd865304e611cc4b789e3244a189c9ce92f71732004c105824904820aea4f1c57305c215b408b8b7a92df24fc47e803f007a021c47b8089010a007448691ef1a5d0b862b688f907ae053413982e112de278c830910493c709cc0a688f905c225bc7fe49a1a64e2a1a4b7c56d093a15ec2b9931f098225bc2f18c0b13c50b862b688f9093213441eb849d0af6194c0a682730d9a4e042b9856d07ae15ec170906125990b862b6849b00de01b42399289254a15cc2b690cb1732023c32b87e723fa2dec34287ff038a0f741708bdd049a0c7c1ab89a123fd432e2b9856d04162dec1c4864507ba1ffc3414e09870a17a247cc69f0af615cc2b688f91c122eec86591f792ce240c2d28990a19705342b692b1273a125428a806f00da15cc25a865304e6432c8fb83dd10261a0c3219204a3ef4e741c58bdd0bc64974341877b25ed432e2b692b1029a41849ce8653092a14542b984b50da62e6432192f70d0648b439a87ff241647f486592630f2d432e4a4882525ce1ea45818b5d197e2ca2704c56d11f2125428a8573096a4ac434f857b029a2eec8178117273a1b4c98a862725ee2e6496148f98ada0534247915b124e15cc2bd92cd0d72123c36084cf0ca605341398e0911f2190c32385e31816004a47cc4cf029a09cc342868323ee113c0e088f89c1315cc32286850fce1fac0d487ff1c1241842f4814500e209841c4839306f648347618797129a20d43d48b6715da432c5404e099c12179c89ac26d0721194e2b6865298f30ecc41b48f9a26a01c2329c14d04e623e428d8cf919f6417435e86b90716052c3294b998026088c92e48f9829a09cc5cc857b196a11cc47c849b0932)) (q (ReplayFast.packedGroup 6 0x1d1c853531b881a102c9de530ba16e24fa140c56d05014c1e010823ea5eb171c5005261a0ba49d28ffc097013210d2140c24105021b4472491ff16263ea42dc8b42a3ff3ea48ff930714e922ee00888baa3ff3ea4385814d257a1eec36a87650f6647fc50e898715924bd4549920524c2237c1a18df11286323464782e9119e1a5c1d2850712594bd63858f09255625145de877b04ca4bd430753098a4a1ab297ac5df071d4af638584ef0abe184429051f5a4ea208c8fa52ab9e121f4a904d20914394a3e3d38a40a4eb0e2c1c481452391392672487a70ae649d2932c7b314dd49865e38ae0a41316e451451ff8b723f463d98fd0a25f1c340a6912e8a13142434951c984ca01c2897c70d09de44b63028520a1c700e401b86b29f53181c69d492989de1482140c2810f5e24a47fe860d22ca1dfc3d98cb515a936362398d8d029924a658b8ffd12524c6a7d3c28521c53d7607185a08e0311fc38086929253181c4038fa88e0b14740a6439d9026070c8e4428184821d947fe87bb0f5e28d44f6899f16a62d7454f8a8111be07a419e86ed0f2e250c6468c8f0d2e15b42838b1705022bb4404870504ea0e745de8ad507721f42382c33d0e0a24ac42380c505d90a060f4833d0f2e250c646869711be141c4a4882518ca00ac4a68835191e3d743a3892907e20a049474929867a212c494912d0e093d760f4833d0f2e250c646869708f225244128c8f11be3d74467912f1f4e0bb28f8c0c5074a0bc28d9c193230f05a40e250b583d242d2861c4af008141de8d98a550b922bda7ddc343068a2922120c2411e950b961728b309f073e0c83b424184824cdc1208fbaa0ef08145de8f549f7715b4972857325553e0e148871103fa3c24277826e9e832b842d38ae29bcb1ecc90442a5811a191c70a4241854a0904388857324ce15b4652c7af0f0d31b698486e4970303d401e48159656169c58c4787a4c22ca23c2c69d0e26415a2eccc430bb208a498545eb95220c9c55645e795260c9c55742a5854a489c15292448bb307646214529867a0d1c525450194de0cc455443778d360532152c2410dda17647fe87131dda05540a2852906ee17ac2f386c10f0e0e4c9628ec31e02250c4a4894d18be323c6f588350f0a29144d789fd16ca2de45448af5154e2dcc3e08df9058e3bdc280876f086e233c152873f20ed1e164a48deb0f4e2d8c5438af316e20b1c39e876e8bcf05142f58573258a14a42f392bc8bd70ed48d745e78f4e2d8c5528af316e21cf49af8db08a53051482e878686ef09047fe8eed0e2a1c4c2ec869d0bce1b04962814502aa1bb476089431292250462f8c8f1bd630e41bb8b810f0a17ac52289af13fa2de45448af524ca2a9c5618b73058e0e9c8498df907d60fa43b781e50a5214045e645eb828a205c636862f0db215cc0b993c10f4e47c21bbcec11286317c2f5817b250620543c28ca524ca0f7c1bb89b1054e0b7a652c7a716c62a1c5608b7119431cf484847858f0a1e9c560920f07da2bca2f3d2c5028a179c5c0c3b50f0f0e3c13691048db317a436f838e8bcf05143768b810f2e252441285e70f0e1b642b68f948db317a42b991050dbe1b64650478797021e5c4a488250f0d31b668387a716c62b04579873d220d1e1e2b98d070f4e2d8c5848ca5165d179e3cb894318be17ac94185e70f0b2de457a8065154d179e3d38b6316122dc45a6873d0a9e3fa22ecc2410e123ff21bbc45708b606f41bb4555a3fe2dda179c6b90d7609040a686a90aaa07f41798411081e0ffc209857b251a3792179c14d0d5215540fe82050bb231b482e83b305e61e1c3c285210bce3d023c3c2410f0e3d069ca83908f0f052c0a48385251a1e1c71a831a8f0f1ae435d822d1bca1d5404382bb09d61e1c7dd4de5802a400c0858f41117602744818573223637944c84c6da72a0e222aac14d0d52176435c86bb0482270c86182070aaa31b43fd8f8298db081c00b89c318da104420783ff07062ff416e921f0ea614cc3c74c6d83aa0e440a28149276e461c009865718d9461e3aa82d3057515560a68555071e1e140a280710bce1482861c6bb1386090414881fb216e3f549468e7f17fb0f7c20884132006042c7a092f31175194e4568f888c17195c77d45d98d721aec120814d0d52194c3bd860b040a07f45fe82f705e64e542ec8411082615e42b9857b251a240c01e8991230e36a62d988fa8bb30e442ec87ea9a672c242518b2e97fb17749dc460b8ffa1fec35d89c31a66182c6d48bfc9a671fec2b68d328ca7194c8fe4f4d8ea61e3a636c7530fd1194e0a686a90d72194c10293ba8ca71aec12089c318da3d34103860b0aaa05ec6d4807107fe145c1c886530bb2052486187e88aab0e3c1c4814508220ffc76e807105ba1d4c2aa878e9e9b1aec4e18241052207ec69990b71faa39fc1ef856f25e939fe4e1838898db1aec4e1928305160a4485b8fd51d7e0e241ef8411082631b445d810b1e9a400a120c14d1cfe090435493c926024f2c2bc93a7177a3d541e1807109de15ec98a53a785224c349d38f54a7971aec3bd93c793861b92980d3010f9509061208f4b96ee23f62b98627966215b4172c5a7163d09060a686a904820b940fb93c685cb09045b48b611cfe053435493c91e96189c36989c305ca48945de829103f642dc2bc893e85cb) (ReplayFast.packedGroup 6 0x19043218647220e4ffc1ab8ab6a2b7181c0a693f122b53c169f98f05269150165d48613280727ac3e754018d2a00b43494247848e15cc2b68e6ca7430d143cb523da46229542dc8a5aa463171c2e08b10a3a733842b485390dc541ee54c85c714953df613290b685c718448ac87cc848f091c171923c97730abc0ec8230848f090413986cd0d9623f412382e31efa19e45dc4f7d8cf230942dc856b1d0930963d78b4685c7090413986cb11fa091c612824104e61b3436588fd048e19e41b4804905c62ea40de813301aa249a171c2e30fa623f2171c24104e61b3436588fd048e19e41714c2597ae017c30884ef029a14842a9929297a316e458c467986d20124303880b038633b43438f7d0c86191c84391d31a21091e33c923d0cf248c413982410d9a1b2c1238679248601245e886ed20f64e8494f4bd184e6309440d8bd104821b3436582470cf223f402492430f661f2c308940122b21bbc56a4c258cf248c412082730d962f4436682470cf2490c02488fd0ada500c3778aed153e36c44a18949191a209461287b30aba456456a4bd18cf248c412082730d9a1b2c1238679248623f45e8881b0f9a1bb402487cf2803183483d8d8d27434e846d84d8d95c232ae2dc8ae697a319e45e892310dda09cc33c9405248519e647e824104e61b2c33c8cab1b1a206c99b89eb22b24fde30887ca9b1b36344f593369b1b181c0a693f122b24cda655c2730cf223f4655881b1b1a2ea430987ce9b1b1f3447e4cab91fa181c5e88ba9266e051436c86430c8e4ef4135838e97a323f430387d28cf323f433c8d8d195609cc5e8881b27ee1f2c47e53fb8c6e441a5e8cd8d0cf223f45e88cab8dda27aca034bd1848209cc3658d8d0cf24fdc3668049048e23f40a693f122b215b49a18bd107a606fc0bb813302560c7c1ab80e30f2e25045da87b3158a2a349fd8aa897a3500439e828d0522250c4a48941191a37ac4128bb519563bfc64f8ca3041e09342b983570f662b145468acb15521d1c25383ed17a24f8a6c6c67927ee091c47e824104e61b2c5778aa106721e5c4a18c8d1b1a502440d940b0f955026a04940b93d64d12a04d3f122b24d1233cd3f711fa09cc33c881b0f9d4fee1f693e28cf34fdc47e824104e61b2c36693fb27f21f4c3768679280f4d0ca02c56d2807090413986cb0d9a012412393a1280315cca008db11e81500654985a715294e8639e8943129232346f588250eda15246124679837e01b402481450db205f432086430c8e03543e7867927fe0c7c3cb89431292323441293a1184b1cf46c68c24a7ff04c48438d11081649d29fec339072a20b272ac73d0d2a243c6468c15126a1ab472a876ca7f74fe43e99345037e051436c817d0c82035440a53f997521f4a9fbc8fd0c1a2ef430393f907824fda9fcc27311fa181c40d861312114fde3d9924d959e16e4564424791fa090413986cd048e0d741e482f903ea15e42bd863ca1ef15cc8b34247848e48f4123827311fa09043658e4910364fcc7829336a1db392440d93f527e5091e47e824707921c145dd4de586ba0f2499d8bbc84bf0d741e4804904be1f4c5d480d3037a04ca12fce49079218445de87c303fe0b54140825f249a07cc11847059016353a123c8fd048209cc36687051036091c72490ec848f39241b18de5048e1f3a6f2c611177a07fc82f8de48e0b15b447e8573048209cc36586cd0e0a39b2123c3bf1ee1033e2bc806d25560f4417c82ff048e033c0b586290bd21b7c0ed4f058c0e01b495583d100d605148fa85550db20ac413686430c8e43da382c36300924fd47828f090e0a3c242ae80490c0e135c8bc85210f8a4f6c2bc8e9aa2f3139c27584b69e0b181c3e986ed05f207fc8bc81dd03fe1a54038890f0aba305426b88151e0a4e829f9c607175205349f987d2a7eb0d8c06981bf12754fce30390eb1e121f149f8c55d12514fb69f687d2a7df0efc65a93ed9af2034c5d450ed8f5e3f442e38a609c9343b487548fd9c9223f496253eb8ae64fa62b69276a7cf15b458e51b58ae649da47fc2232369180602e88ff0c01459e2bc857b22cd4f96105824ca7c70c9c18353e184da076a724c56d1c914f7e0b8817305f54f763d98a4e9c93392496253db8c0a1574341470d8e1a43129ecc5bd16154f5e10481d71e314f564038d4ea7a732d43bf902684e709cc7a553d1841e23529bccb770ae64de2939c78124e631329e7c697187a424a788c1a51e214f36158838aa797139c9e585209ab335642f453cb8eea151a9e0c95d12853f3e00a8fce9f530ed41fd845a85030d740ff824c84e73ea491e8fa91ee20a04139856d0d8e40bc4264fa985023ea413953bb872a0ce42174fa98d8e15cc7d48e26850315b414052a3876a49d2140c281254544be2b0912ea74f25f411051a1803646829afc47d15c107ce0f98263052d4c2e1b481c308bd4af60a292830db249ce0b98688a18b13bc8304f198aaa13bc3744555a18a01c2140c2730d8e1e9c9394273850209cc9af870b247909ce140923d0ada4d7c5e38281266e0a049af82410da2053495e8f1915460df43dd827323ea102c206899d277909ce5428f7b16ae07a45788b1b16c22afc2aa827304323e244558c8f0b060bb278ccf0925561f345de877b04ca3c645e0930aa6bf0a0495150a7a0c2393c27783b48e8f)))) (q (q (ReplayFast.packedGroup 6 0x42b23a2c0cf1d3a333c3a29226924f29dc5718a95066a304248fc80d0d861b14026836d038604c4345908703424cb247cc1c30262421c0d084589173075401f4745819e3a7466792448de72c0c3a28b0a8dc32b6c5848a8715e61954560467995c22bdc557865514e9142625186f3198d0e7e39293f684e7472c33c414186462a8a067d1ab019e494209ac32f0611033e067837723562b641398b6f16c20904a05871125be322c3548af11f062a8c1ca81350da62a144e18ecf17821b943748abf0eb213bc2b993bd096e105c3f387f10af6474c49f909b03aa03e418e41358e221aa478681f723424f12067d1ab24a2033c12085092815033e8d5925123562bc44938b5704e61b2c3668ad916de2d8412087570eb2502c2bc856d0ae615ec58d8b2d127e176c0a08e4903ea1f7406788f91752486c55f814d25560e4c4c483e109de24a437485e909a609640ec8135049a0dfc18f8363117229944568bf6828324fc0e78b2d0eb21d5c9de817f15e21cd456c8a3d13ea269c551839502822afc5c683e1123e3fc44b686ad123a24946468c8f1166424c1cf8f8903ba500410786ed03b61f4c71b86e08bb72ef42ed87192665247e160821f123e10ba78ec3e11e3950363db8ad8805b031401649278482502c2b6908b124d3fc607580bf1fe1502e8d592bea41b1c9c0fd86a8a35709042b68273235648344b9892689f314fc27c540996be501e5778abd0c062a0a9ffcc630fa61aa414883d2a7e7080c97449738fe2181c84591cb0af6353c3f38973146e14fc2f453f195da0cb455d5257811a495a9e9c4150fd541165698ad714de2b141639044a6933d1c04e8d1b21e148368d5824117761fc4303868721161d5c3ac920d0bd23c0e36d811691f315cc1a5831b22cd05063ab88f917521b6c2f4814102da3c0c3ee87ce91f31d643ab87cb0fa61f7471b90bf1a2200f437088f88a131fcc75345058a0a1422990c7ff19dd4c6643a81b4a6231ffc80452bb9dda1b6c30492ba99171d5c64552bb828217a2900c1bf0d094116537904515513c361008f0ca36b07f40424f058fce0ae47824e179c2e46d28d5ce1727d5414e7a0911b155e169c558431b863603e485f4ea1975e0a1c1ec4e178ada15cc9004d01832e06840984bfd880e1024515477f85aa11523bdcea11cd91b5e95d8b62898301b428f8d5885e72c742d48b2e84e7090413984c11a024c445ba82f30dae385a179c24104e6340498884c10d7646ac3bd877f05e61d3438490528eff09cc26082411a02182c3bdc24126221dfc3bd8bfd2642414e82985790dca4ef413692ce97fb1dfc1209311133a4c825c3c755080e1fa232ac4a30c06264c69b44c184e61ae412084c126222ff432a8645170d4c4638d931097fb09cc260824123561ae435d931926924c84179c2f30eea15ec5fe87e8a693090413986b909824c6430593218efe0bca98cc74d0e12414c2bc86e5133a09b42b992cf25814c463f7930089830904260864504e61ae432a8b86898309cc1bb824109821c6c4668d4d177a0a44354520d832605a499044c18482130413983770482483474e5249832e1062696cb15275a34b21d0cf47074243c2906c74d0e123eb6934860f8dca1bf435442738482183c7d68272a12f2ef4391902a8daf425c906427384e6090430786d71c2e47f484bd081048605145ef46d78482130413982410c1e104420993bd0c160904139860f0822104c9de8b750efe2674906460f84e6090436b8ad90c1e425c8108e16a12f1b64924460f84e6090436b87ef15b2425c70b87e12492175e158860f0bae35d284bc24124a21b663f7874d0fc51b5e13992be86f70e8484b42738ada1b5c2b98273178e0dec3c346d7a632340436c86d7262215b42b9837aa63315b42b982730f0d4c468e78bbd27a54a763d48b2ea2b7103c8c0911e8daf09042b6929d0dad43b6009801511ed1b5e2b682410ae6340413990ed0d8e456c3c386d72357103c260515b9f5a0902876c56d0ae624827d6d141177a1c8c1e08d4c8db309042b686d88daf3c044a488251f5a1ea45b18aa515822a1c6c386d711bd0dee3d4837a9f5b1ea45ac4d01848234047d68bbb0c8a181c80ac7e30eea23327d6c2731d393d2e20a87e49e0b105c5154d0184e64c641204b7f86d2117247ec4111b4a021a36cc7fb124d09ce2b682728cf3102432c87e884e709cc493429b88263b7400a801112cd09ce120874d0c8a1fec3f1425f904a37ac3a086af05361dba10dc21b0d5d00b605f802c848309047a54247830606d2120c241048e3084123824104e61b3436588fd16ae19e46808247048209cc36686cb11fa2d5c33c8b5116aa1cf4024825f0db23c145d481bd1f5a2584640879716fe35bc9884fad8e2e3eb43ec87b307be47d45684fad8ae64052782c24104e61b3436588fd048e2d5c33c8b431e0a1ecc9128ad09e0b18342dc8b128db3206c3d98ad1280a0b8c912425f91fa090413986cb0d9a097c876467998423c1454d867914ba0cfc3cb8949128237ac61c86d915d2202c7d6940526913eb64058607029a4fc48d546d994ba0cfc3038b5116aa1cf43d98ad122b61bb45d489eb280a1dbc0a286d90c5e19ec3ec817d084e3eb233ccb5516a23c1454d86070e7a012433c8ae91b62250461c87b315a2456c38b8ba913d605140df86d90c5e) (q (ReplayFast.packedGroup 6 0x2ec4367857318ae1f9c92b91b507be1cd430886130af215a448484b7264a0e4c26b8f390086324c5378d6714262b12649cf3918ae40549298c932715405680a924f14ea4a2653d92518b4629da927cecf058e2adc8ddc1e922e940565748aab14e208640f4823b180a361a62bca8315ae2d7c5aa8aa115de315ca03500b89821d1406787ed1db215cc90a4fdb95a229bc5468ac5238a2b52753cb25152a2b8c53b91c5165133f654d86ef153d20c63ba86cf09821d1406787ed0fce2ec467e8ea7146e14fc29c8fdb0f3e0db4025883109ad1dd66f28745019e13045d887ed0fce0ae43618bc70eea2fec02690151a9a184c1c9900b083235540cb857b01c2493c3cf500ba016105c8dd925b1a2200444b3800f11ee240c472831f182137962608745019e1fb43f38bb11a62392451b853f1fb618442998f0924a237949b291b4a4a31d1406784c10fda34c47248bb10fce28dc29f8fdb0a66334c79291b522cf0d3c6e04fdb8fda1f9c3e5841d1fb514ce3088bbd1e120a4c3e644c1819e1d1426091671006181c6a7839f0f961c44631816d02e638542f485330d11459e3a280cf098215cc5ec86b70d7e1af48b3941725ae4a8439e8d0d159629bc5638acf158a128c2a782c717572eac4998770a2cf1adc1bb8f710e22503a7cdceb5073e3c22314c6bf06ee0d3c2bd8579252a07f4866918d0d52034c63144c1819e1d1426086291006181c6a787cb052a35641e98e0382e61a1a6accd4f0c0e3c7c5eb8c010a324da46ac46298ae6033c9448f9b09821d1406786290d86494496b8f7121be380a7cdc0cf0e8a3e6c1ac91670ae6033c9448f9aa5a320147538f709f37130406787450ae64b4440186071a9e1a1c79f8f9b0f954b5e6868ad2a5a34b9468690ada15a2b2a8b3c8030ae6459a928c0cf0c521b0ca0b46298e8a033c367880126ba4f5430392730f9513063a280cf098218a4913c6c926c518a6314893ea3f31ecc5b244c19006181c6a787cb1e12144c28c9369098137964028de5195d459e76c9166a3571ecc9bf4fdba4be3562792ccf1100a0d841e48caf177a0a4c17c46298c523dc2782c80319293a5e5b686ef1abe3f6c34a4629819e1d1469885731c92437c3cc8803282e18a4701ce0315ba29bc554934f1589380e7018b4f14f62ad49a78ae69c07380c74b87b315113a5e71282190c0622bc4128c9f245d38963d98ac29c072bd45718aab14e23c9474b863723f118a686f8e491a6215ec2bc92270c521c5c5d487c520ae0bec0ea80d31f0934c640091cf177a44f23a2c7450dad284e16391748e8b15b40678a130d7a49fc2b986bf1a62389484287f707be1f8c39a8f050e8a2c245438b2f154a2b042518e028e8b1d14509927f1c4a3a7406786bd210a1fdc3f182b90eae1eb48788f0d832e445a782c7f71db23a743fb87e3210a105c15c87570af2467492d92f8937726ec7c44e25819e4dec5094e0b9a2200449104a138ada284a4a9c99312a5284e2b98a129bc74b5c56d4a139a62378c93f8745019e284c3648e0b15b62d645438ac1154a0c8c10c8e9d23562bcc62b8fec9c17033c364938c94274c44968927f019e1d1499f86f70f5a2b2c5648ac708fa4d7470587351425378e93f80cf1a621d147868573014642143fb83df0fc638943648de315b62d645438aa515e63c1468487571bf9378e968933f0dee1eb45378ac51bc62a32712d31124a24b426a5c01111ed028e05191d325a21b2499f86f70f5a4dcc5378ac51a962a32051d1d301461eb47125417a68a2dcaa0acb2b1632504e2d28b04a8232dc439e8b78a6232c74854d0a916110bce1798a66a577147c399437b8dee0dea8efcb1f1fff3ffc5984e5596b22de44d08e549a6315b469851b58fce1f8c92b8a369f5b4c5c39b8b6c9a63033c69886bd1f5a2c745848573215316945974ff18d7e0d3ca084fad9f5a3a72501cb1714062bda7d6d41323be033c69886bd06ee3eb42b990850fee1f8c3ac87570af23fc420c92bb0d5215ec8da4ff1a1524c440098011233a23ec2d989029f5b15cc8ef87451a62504c7d68735019e1afc99f86bd1fe21eb45658acf14de2aa45638ac5094608642a782c712d21ad27d6c0cf0fc61e641bb87eb0f0a3eb27f8c7ad1fe14a660099298a827033c69886bf069e504474e4a039622280c586541186ee1e14354857b0af207f494a51df9d3a033c69886bd06ee1d142b98e7d281e2cbc5848eed0b6616ac5338b4d06ce034c0df91dea81f1aa410281fd04de13cc94087610c1d502e6be8cbf16194fde35f8377069e1e142bd85790d5217640fe93c5807a307a698c5731a614db63d98b72a65b11f45854d31819e4d446988adb163a2cbc95687f70fc61cd42d28b090d922a1c82d8c9515e62b0496fd36d1b0d34c69689351019e1d1469886c91cfa1fdc3f192518e6a4cfc37b80a30f5a2b2c6bf8ac6a48b105c5038d11183d34c69a88745019e39f43fb905b192a1f8c39a87ad15ae34c45378ac5209a2aa2913c5d9183e3f340d09269083d474e58e8063169946ae3fc87e70fc61d5c5fe50ed802243b28d0c7ad26fd42b62d18acea1370ca416388c9126e255c6918d5f1bf240a4381874107563aca7f8c7f90fce1f8c20384090eae43c2786c7f919dd331e1a78cd30af615e46e08f8503aa43fa49fd34316c924a6492832f01ce) (ReplayFast.packedGroup 6 0xd9472c45d78bae4bf46988f368baf364432b86590fea2ffc6988f4721421d542eb901e97ff1fd46c886590cae3f0c5ff8d291ba6344403f8c1e9ba710548504d29a2c61eb4370c6e1165d1e766788a9325c62c446c886570cb246843d68b1d1a621fb458c8e491f362c5c58987370dde34a43ce84151ba63f323cecae1155e1e7482686c914e934a65868af70c5a128c694479da6aa2b84668879d14aa4d8c1b288ad14ea23248a94cf1a3de028c56c8cf10c8a4ad2678c0a316f524ce1ab91b8888f0dac72c40a3a3de028c322893f23de028c32286430c8e46b45658add21e224cc408936b0c0e33c43828bd70a32111a499c29915ba2b241738ac526d6181c40187cb0f9e0a541e9815502e624cc79ac5a5158d24ce376880315ba28444bf89c91fee1a3456b85490e7a3dc43888ad10eda24dc4998df71afa30e434990130e8e085c79a51ada3de028c322864325924b448d644478d1a111c3cf51ad9006181c3e587cf052a0b9c71b83d302e64d4c8d688030dda1ecc7b88af50e222d6c6848beb15114d4e40186070f961c2c7b852c9a3de028c942c64525f93c7e2b1800d00963fe2754cad5148643c2051d36523de028c7548f1f15ba4dac86f92849e3f3aa496892fc9d53196432b8ea921e23f1c3fc84070fca1d641738e9d26a63c7c0e34ea98cae19649648fc71d51290e2038a429d531fe432c865705ce4e0c78f8ea926a64e4c8ce535397b21fe420387e5055a117422d836b079608349a953938b5223ea9c1c7f90f5a28ac5fe87e50eb23a72964c7f91592468420387e50eb24b22838c36d20e147b620390a0a343004400a940ea1431fd4307c7550fc9028e051937e8acb4e0c4eb40a38aca183c05187b32141028e8f785650c1e468432b8659242a028c5958b2f15c61fb48f68ed9156147b61ca87ed1d9e503453b49478e6e251a051c0a31d97168c57340a38146494c3f68f2126b9028e1738ecb01461fb476c490380220054009890281470d6c05187a09d970e5492987ed1d9650348f68ecf0b4629ea8f6c39520062adc53691ed1a120f7c37787e50eb24e4aa06ce6526b93b2e1738c571cca504a33cc8fb17d22982307cb1925c6468458e8b0d15c21fb490a940d1e4218b457b84a3282e29d433c82c71d960ddc5d587350e6e1f9458b84150e22183aa0bc36f1ca5503690a87ed281a4d72a07c01312cd34a639b86ef1a5150365708ed91cca4d548f68a749e5f1cdc58b4565a6fe4684173940d1a1a1b1479785651ee150368b1935c924f2be41ca8926a6a3200435b9350a8171adc62753738d8a3ce299bc5190ad14af616a8201141d47be9b991ef0c0e3644a068b69266e2ddc8eb87f10eb21d5c9de8e6d249f06e434351ef9b224afa809c6fb202532261948c88a3db0e54927509b8dee426a835c37d20d5466608191988637464c18d5137802e44da886cd1123dd412e1a1904a9d8b200c76247458ae61d12080c01702011f263e48e5e878f0f1c8864fad8eca3eb271dc56d1c75340e40391cf19ea44f24d6c80b135a340c5eb4fb5860e03b407591ec9ef33ed47bc524f866a493a4dac5ab1369372600a8dc893770c844dd431b86c60c6a91bc06b257944de89b8150a3df01fc8f7491f923e35626f4c3351bd1460e1fd92368f931f248c14d83901e360a891c06f2245491615c9244a4c70fec93153778af24dda2a8c34d0aa13bae71d8eea91fb1d6447e428185aa0a026a0c7ff1a81501e2c883b6a387192c8e14999888a26629d5c37d27554b5e21292d6970f1ff45c351d78c8a422a5c6c2e717190d261a48ce89f631e547d850398c96475a7cec1932071166e2cd8f9c932b11a44ca503f852a40fa10dcbcb107e2e7c10d881e941f0da450746698cd210d29eac097013210da9c6c7110d49086e3a0821aa7171d0415086aea6f71cfc5cf53739b222dea3a4c3ef0e921f629b4c21f0d5d37fe3d68af2933b1c244ce4d91819e36448d585731bfd46ae401879aa0171c44351900b0d4937fe8d58dfea6cb2c545a285a3164d37fe6ff922ea6c72c345708a5519262aba850cb310b462d3a4a3c6ef214115964008d750c0e321c3088613177a31343e6828d0f26251c2b25273a4e643c26ffcd91019e37fa9a8c39f0e36335a44cc899161936462b98d90a67f4164101825704a60b3c11853259582180c5435311956a180c53d505983fa4162956c73d281539f63fc879c9467030c1928a329b2339f49a88d91255939f673e8d9126a1461e34491870bd14be638486a30d4a4ac47af52d794260cac52552738f6e2432929c5a31699489e39a8770a36b1ecc598501583fa12f2805d2b11f0b4d3437e86e89e730dbc3ce4de586de39826c8c0cf1a7d35664088ee29a7f1fdc3cd4c93865634fa509c321064a29423bacb4d0f4e2d3a3a2c57b0af23e1445c8ca68db702bc0b580dc89f32d3c53d8ae7168e364455a44c1984a2d3a067c56d0e8a033c26086db0d6e13e4303877489f31fb41cf8eb50fce2ec43e585790e22318c27c8a3702da487a3bac0cf26f61b6e067874509821fb46f287750c0e353c08b829524e635641e9897302da1b6a3bac0cf244e1dd2418c7b716b91dd63a280cf09821dd441887ed201646d43f38bb1057210640ce8a130db71fb45d887cb0db617a2509c0cf0e8a13043f6879f063e37943ba88312016))) (q (q (ReplayFast.packedGroup 6 0x1e542eb862916464412798c3671e613e0635f836522393cc682e905f05f60814069807099a3410c5604b2383fa09b49e187150e2615524c8c34f0af615e43a289910d6e1c2482c8fe32529264640c93f719a118a67cd83bf1646153431489910f86184c9e48e158af64bfa4c8c3bf196a318c3928727028a15546388fe504ce10840d2808d1c2918a62a683bf069e18a482c82f92792318c0a28fe48a9b1c449e486a9029a1a92015c7950bae00ac2a6899116463ac65978ea71d613b9e71887f50c1617e48ce4ea797be3a9c209901f23393ad67588ea797be2614850919c9323153459893030a9a2cc401587950bae4d444f1871113224c043e38bbd04ca4c3c98685df071926463888f550af226448ac4e599cb24d726b8c07f1a2238148014c8b87463aca5fcc3a71de1285e1f482c1086924ae2d1846091a3129c356454d8f2a175c23085a30a991c1e35b8f628c6f05141c8462d8b761e9c53445f98cb217de20987e68a9b00ac3ca85d7162a2b8454988d11256232449b895712c2153439f873d163e2c8c3838b1d00ca2c442fb85f9074e4d743168a75066a0b1c85c8df88c5b37944ea8a1d130e29546b88337036638fc557843707d6304a2a6cae11622234431b8a75058e357c3b8862d0a9a027c557870727f62c7a383cb23191515365888ae114ea0b1c3b8854d1abe2a4c3478a5524de285c1d183a5074e1c1c58f4637962218dc58f8b2319162c4450b8a550eda37943164a1783662a4c19b89d5130e2c8c58e8c8b00ca1ea486991b10ede1db42fc8b1707be0b047598bdf130a05fc8d0492b8f2a175c01588d115262224456892b162a1cfc3a08ae1142e29d41638bf9242a043c53a833513aa287425c809f155e4eb46938f810479285e50b8bf88c6f18dc84b4e59813e485249eca75066a2abc9d6907c925700ac3ca85d7162a234449e8b1f255a2bdc5708e5924291c1e50e8987108e24ac38386d51d09396658f8d7d115a2c545498a1d130e027c55787470d5a129c7da493d91a224f45494d578ede355c21b4d7186b243da49ecb2319162b8458e83a71afa2c4465f8af71ae229d46af893d106a1abc937809f2759322e58e86ed0de2322a6b8cd7d197e285c57b4c8b962e2f7c645829b21424682591c7ed1d6a0e7e1cf9158942f379490a48d196324d4458e8e410cd338c43fa860b0536468432c87e68057399c0158ff700563b2c01588d1164616dc72c88d116562c9c6b88b310e7a2c8c0158a170f2a175c77388c9126e25847988ea714ee0cd41638fdd0ee21bb42bc913f07be19a43ec513fa3ea264686289909e632be459191ad242526462bd89909dcf2cac510898b1bee222445090131dce29dc19a81e9058e3c1c11f91f1179620ec6c580209dcf3cc457c48d18f2a175c23085a3005739646b88b0d162a261c50e89d516222b845898b1f163218dc39e8ee7097244fc53a9205066a0b1c7ee86fb0056232449b89610ee2085c3a48eb303624702015c73d1fba1bec37c82c7066a37dc4448d7d0d2e00ac651874708c6120446888d7109601741f883a522e93f767ee8d9ca27f2c6439e863715c228744c386c9212e25844568d7d19461d1c2538fb522da2aba7dac3ed06423ed284bd1070fb22abc1ef83590af20c5c6c4857b007935c66b88b131fef2c942d18b429ccf2a5454985a3153135c650b87950bae1fb417194050dda39642308e670fda3fdc5938b2b1652251c89f8af91ae23a9a7fbc5a31ccd3abe160876e9ccf1fb458a8b19162e1cdc7339323126e1db46b8862c85c70b8c3e54e679afa2c3458b8e670e6e2bdc9918d719cca485250bc7950bae285c55287a7154e35c45ef901f1a963d1a50bceaf142e474a6a5c4132141285e3ca85d71fee285c80f8d4b214243b45efd09702962f7a850c149226a4efa6a5c4111dba104c00a8d4a9fef39647fb87950bae428437b91b512ae3f4c3d485f50f8201941c98aed203e47bc72793bf013a09ac85b9096a3df1044209809c9d973b2c57151b588c21bdc6fb8d9d0b76168c94b8a7714ae46b636489fea1432cac2d18b489fef1e542eb87a9162e407c14d857b212e46840a485791fed425e3ac826b11fa13d4375501f89e61d5c5ed928c9fef44d44b34f318d9227fc90a429b88220a6a72cc7950bae39644009097204d3c96279874f0af22f6c0444eaf9d5e474a64bc317192e0c7272cd1d31cb23abe3d3922e9cb31e542eb8e310fea182c72c8659234246742d28ea9a2c6240a72cc7f51c621f9c2098e5914553a7e27a826d010939663fa8e310fce333c76e84130022005475747a58d7a1e92694c45f05561162678c7a7158120c64188a8d1b22191469492d8906320c46c8864519e234a6303880321d63dc2678d2851b2120c66c886451e6d0dde1bb86a88f3b095c12982a90461175e5bd8cf10bae1e744188f2525b220c479292fa90633c946c886570cb21fe49c18ea90daa3a723ceca8d1e6e364454686570cb21fe474f8f470fca1d6480f45d799e2175c56991f915a62a743d68b630fda392441845d7a6fe33c43ce85d7236a33c43ce85d71e62168c3ce45d78bae364499e87ed1a5239641a78cd30e89396632b86590fda34a47a38be9203d34a66948a9516462b8c5958ab11c923e6c5948b250e6e251c3778af9209a2ffc53b4d298b462a6472492e097ff) (ReplayFast.packedGroup 6 0xb3435b8e09983a00aa418c59b26ed0b360158795059a028e0518830859b00ac85486430c8e382440890970cee1814303928323d20b347d450978056382440880a1212d42e61b681c3210d23e6408836d11f138260158e090c0e425a749c2651dda1ba2704d1671ffa42a43179167256642e4882802b100645dc7498e0912c2119a704d2a71bee38249358d1723ee2be28bbd04922db1b3c3cd5167805644fc84b50b9a1723ff485c802b10063b6495987af241542e601590b9227f200c2eb51058056425c1cfc803073e1f3a85cc02b2152191c321857b0af2178c85c5103a0921b3a314c5790af64c5431485e8a1ef08149d94dcd8722099c0ec8c971b9a0c52872d32f26b60d6c04950b78af24a3485b50b9a172214487f50b9a26a42de01e935aa1030524840939ca15300ac17190979c8642a472187a725514206342850d054941d60a4808b081a325c1c88fef0af60e2c07c92830af24e6c0428e9f03b20a947e6806d07b90b8e40186071a9e0b8c8ac85190d0541063cc84de9fe30ffc3f34f2580da01ac3994bcd8f52267e4cf89ed146a2f324cbc99713ca28b45e64ee1864a362a75ac23104a918b6402862c898303f41ad84c11de93ac611382549d4f2b3c9888ae69d2f2b6c9928af29cfb1b144ff4e5da79a0e3a729cb63154a2bcc543907515811bce58086f314e643945564d31963a2d64584847d244534b66968af70b76294a696c5b70b8a295267ec4dd09b614542b44cdda8122b5a663c3071dc24dc265dd3470f664ce43ec4c25959e2b1c2e28a4e97b30d647294bbd96ca2bd45ad8b7315122db47d691c51d2e2a9c0ee91669647102c65d499d933a4a7a501c6ef1abd26769739317133a1ebc5ae90e51501278e190832914d526765458abb15562af48e28a6c932333f4550465986420c1a233c6590f5e119a4c2cdbb2521253e6f48b66805715cc01548e58522083238ec26d0bb24184372831509e60ae43b047078526083232bc29507b917d607e8cdc8baf501417144c181060c62139c03d007e0c62015c7950bae00ac13984c107fe1f2475a8b2e898309cc598802b2606437c4f144899f4e0e22139c02b04e6203c3ca85d70e3a1302139c02b0f2a175c1398e5707660d8426087f907fe39f493184570492463a139c48900561e542eb85f509821fe41ff87e704e61f9432b8a0716461f2447285a30e0d23961be8b15143a275408e8a9316262c6458e8a7513522aba3e4c3ff0ff218b63e480a0898317d426085f50b46485a2fac02b0f2a175c2fa802b21be2392244c02b0912288c01584891cba00ac5ec87950bae122472b81fd1ffa0ecc299927507fa0fec94691e8891300ac3ca85d70912203c316871d8cd247b430585f91e4918b6015848917b21e542eb862d1ff91c1e5a387a9169918b635b8bd9133a1c1c38490810d4a003497c89c320e21c7424383b5216e26444a7862d234226144b3494f9f9e26144a74991945625444c2c3fd214d12260158bd90f2a175c4c284890ff20ffc13984510fce1f9432b8a07164626445578b1515262c6458b8a7514060c8c948854d124a22cc6964b2386aa37b24c2c02b0f2a175c24485f58ff20ffc5ef85f9130a331a244c02b17b2122472145338a6617d2314c1451dd917d638984ef251a4a4a244c4890b463f4a2a6c36d1cc114ce38990c4891300ac5ec925280571e542eb802b0912153477385f51d4e2ca4299929c8beb12243ca85d70a9a00ac3148eb08bc34a74594454d89122cc44f18489166200ac3ca85d7260634c42a685e10a9a34c459144898056122469885f50f2a175c6128e310fea182c2fc801100264a6a244c991005617d424487950bae30947358533877e1fb43e687cf083a2ef42998289216e4bfa653caf3259a2dc2612c5f5242e168c612922e8cb34c5c3ec45f58f2a175c01585f50e1a329c5ef86690fea333c30586591e4b168c7e7470d84da3a2c8f2874f002605241c7870d20b9329e2bd87950bae00ac2fa8d31194d3a2e3a8826b23c9329e2bc8f25125e021c04291e68beb1e542eb85f517be407c65393bf198f3f3c2d191a0994f2f7c0098edd214123963ba85a31c8517d624487950bae00ac472801704da2c8c40c85f503b6329c663822f056a0adc6584ca786ca334c65345f58f2a175c015848911ca2c8c40c877504da07740fa81f9198e4f5c2aa86ed2576144c5ed8e8b0bd2052480e8e4f07263f2c7f887a70f8217d458f4ff192ae37dc3d3869516b53f2e9cc8b78964709b400b83bf20c648e41c7814517524bfc98693d691cb1e542eb802b2206178647283bf1646024417c83670bc12c8e4728b2304120a4c986882296470efc1b281ff05f62ef49f785e18db631c42bc92810bc123962bd8579007e4f12244c489281623922afc55f0f251c7638e8e4c93231e5449585d691cb39643ca85d7005612244c886291f0215ec47281fd263e2c8a4afc06d12bd2c8e35286a70a3a4ecc4afc06b0e5d23962bd8579003a2434820895111ca45dc7e5895e94072c5458c8a03163926465ef8f81132208bc5918f9b83fa4f82591c57b0af2253c2d1896693230d3c7f89059069e3e042bd800f0af200f2244c4890f2a175c01586291ff912263ca85d7005618a44c88b230d6e1c1c38490810d4a07f424492610af217869678420891312242f04b238056)) (q (ReplayFast.packedGroup 6 0x45bc02581490816103435e8e61061e3ff42bc857b1e6617642f18715250647ac32184f30c51178e3529315138631b22ecca2b12a213cc13681db0d4241822ebc00d005645bc0a4840b081a027c76c835b100647a41ee8ffc896b37f498b87a704850f76279928d17b61c7439a86ed04861e9c5b98af516b62a9c7ee8a8884872d645b88af3154a3f745434149829200ac00682cd1c863ffc015800d02920b343d382f282930f74045808f048605241be800d005612d41de84e78d92012479c836f1ff21a0484344b584860524015800d1006181c3e787cb0bae39941c986ed133a2bd45ad8ac3154e2a244f18e1887bb0f74015800d059a122617987a723bd0f76121814906fa0034015829f235a0ef682a8fca853f200c17185d71cca190c3238f47234e004c0088de8848700ac0068243053e0b347fe814b8116023c13585790722052c87242cd9006181c3e783c322b215747ec429f9db20d6c40183171eb203d48804243a2de090c14f907523d2190c2ab857b020e325c18e8145236608ac5ee83dd25aa1a1214fc2e30c86191c4184243a2de3b641ad8803062a0c5c83a822b17ba03d46e681450cae17647fe41498056003435e839f091205242bd871e82931224121802b073e003435e829f059a08bc0a490970af60ef2166c57b073e41d40838c9726ee46cc2ee85e30aae1a1214fc489048600ac1cf853321420a7c2bd90b724ea373416681451dda4f0a244c02b073e12247fe928121b63692244c00d005645bc121839f0d7a0a7c0a49097251a12240fb895f08861a9c5ee848f05c201c2244ce332519110e4af865682931af432381490af604240d3879b0cfe1a04152939d091e45e426a429fa142425c3218442848700ac1cf800d0d7a090c14f8489096a1c7c0a58fef09ce0e4238fc71f04ce0e241c882cd028a195c35244b5811e09ac31b82b7096a32cc38f44b5896a393a38fcef9090e021a31bc26b196112d6166925c89131224790439f8c0e0e7a244c09f045e1af4401829f23d2190c2bd83bd088713cc31486091d264a0a1dec443091212d4243848f0d420ef404444b59cfe1a9a244ce7f0d49110e22186a70d46257c9db4443890e123c04482cd0d4a0ef6170872e859b270c31b93b6853f191c85081b923f24202121c09f0d7a01241b78243011615ec08692208487465c11881f717ba262412b400d80561e54051802b059a203414f82431cae0ecc1b082fb077a0fe451184430db60e3c0068fa68887356447c86c500990ef61d98ba708b2070c36d4243853e0b34015902f101a0ef41fe83f907f60034026876323ca1c7c2ad8ffd0e9e090c25a855b0c861e4416c844325061a221dec2cd005640bc24491b5059a0ef424444e784ce4e52244c2cd005640bc14f880d0912003402684e70ec647048f2874f1ff91cc65928aff16a22adc81d8a7c89130b34015902f053e12243988ffc896b156c4068fab029a4a0c2bc8689096a07049e580708ec7247c32390b88e6344bc95144e786aa3b6464e8315012630aa244c02b091240bc4068d59185e1c7c2bd8763021239cc8f2855b0f221e2416c87310af2139c8fb47638e3e42848f2855b04861e2238fc6430c8e4792244c02b101a1adc00684890ac20ed438f8e7f0ec51c7e2b083b50e3e1cac3c19283038205144c6817c8ec71adc35244898f221e2416c872b25060704346429f80560b34244829f205e3a2c7fe45e9a0ba0e0c81f85130bd11c361c58389028a052c7d392fe89130a7c166802b205e46d414f9167059a00ac8178fa906fa12242058d3089130a7c16683bd805640bc2bd8ffd1b4a433a14fd1671f520b34015902f101a47d47048bc9192a0a7c3be83bd084215ec34186050c12417424493b2877b1df404691c10ec6065c386912f0af21a1482e80851efa4a0a14fc02b059a20347d491671792325481791f51c120ef42b0855b0f0238542108011002a004c8d39261053d385682e8149201a0e3c3048fa71c290ef640683bd084215ec8e286830f1e1814304928309c30a4c9d943bd901a485c0a491c507163fbc1c8878f077a4a0c270939c979300ac166902f23ea3824406910517921df49098421242f065c345521380560b3481791f51c122f243be880d1db241d48f2853f005f461c304802e979300ac166902f1f52459c8fa837d179234c2806c1490af64e741528e9f0dc92f26015902f101a3b6483a91e50ab62f243c782dd051a01ac14192129793156c8179075101a3b64121900d1792195c909c1c5071e1774342510580560b3481791f51c122034882877d0d0647e696a9282a20b00ac166902f1f52459c8fa837d220a34c669887a723f1482e6f48f46a3f32c7c5858af516b62b0c5538a89074e278c6084de99176027400a810b1bd2400a5e4cbc909c2006c00991f7896a4bda121d23704854416015902f0af6203476c9075238a4794083855b063a44143c7822b207e2f728fac6430c8e47a28f8cae115d62b8c56f8d7f15d1479e5978b1d16c62d646bf8b08a3cb23ec48185bf2341382670482cca38b0b74141828d0711470604690a10ec537a66f4890ca36b1d447fe516780560b344068e2aa20b1a248d981c502e60e2a87bc6050c124a0c2bd90f6a19f15e40434da9a33a36a448150a98d6e307284bc09d145646748d091a7200623ec8678f469f53) (ReplayFast.packedGroup 6 0x15cc69593e9054a2e745dd86451a6225cc832878c9a632eec30391d7070645043af4383977619143f3860723ae14fc90f83831a9d0a965dd86450fce181c0ce925f18020a92695cbbb0fe24faa680cbbb0c8a475c15c87e699674b2c4884b9d99663a745dd8645173a25ca659c5e11776191420887e6986f1ab461b911a8bc315cc5dd87f123fa2eec3f885e10ada2eec3f885a71cd52dfe0db8b7e99631d547a54c7fa752255a636d2eb25fd139e2738d8698d30e541bf4c2f9d4e2d12615c7eb18fe1f9a613c74126d1307e10c823c9807359c8224bf5941e07541184bf3850a09c25e4c36305f122de10f83e9060921f645b887c8e8b03e43a24bc18b4e27623c6c011002a1e325ddc56d001a2eea5decae122362aba5c4c32d17112eae43c81ec973b1d545f94397872e2f2a5cbc2c7260d28ce18f91b91d850dde38883772719249e4938a948dbf2adc54586df14d9288e1c99092933b2d1c5a18a991b9e29ea386c7cf0e1a1f2a4c6ceab0dd52626024812a84a30124128495f94123e345024375a07e4482127c375049d24be5c68b83154524a6360915e923f4d2c8348a4a91f3472c0ce87ea90630da45cb47a5954a22fc56047918d5a2d8a3c6c01324e51e0e5fa87968f031f4c74e44d98d9a012c26c44498892113c843477d9a964ef23b1c7f31da51d161a683168e632cbc397c5b514cd0b5e16b81ff04ad1c7e16b825705261e3238ec36322391c3620e8f988e0f2a645508d4715211b861d3882c8dbf3e5c4eb45d98bb22a62340c1b108610eee8d483bb050a0e3a2ecc3a70bb119fe5798a8716b22b6c6138aa48cd30cd452446299f9e16ac48145e994c216bc59445e38022005401d45d9973a01922ebc8bb20063b3c87845559bfe2b122a7c5af165d14ce8ce85af1f9d1426251854f175513ae6958a6316ce37bc55e84951505139e6dd8f6489c31b845b144b5880a0d5418b4495894634dc10c8928891312f477c820700de12521eed19113b50ef69ef81c8873f145c2b4430f850609c2179cfa7071d0b8e0368c0284c309841c742e1900a0282166c2c71375053658f8b0b029716fc53441278e321f4a017c48f22b10036006802b0c8a364484284130fee1f8c5d98735205a0b8c017879b0f3e1af436486c30292155c3ab86830d161ca4304814d038a049c26b41498826104476e91ef1ae200548768011021628ac45d801d0dee4132017c02b001a19146c882e30fee1f8c39a9085082610442b98149005e19a43058ccf1dce240c76e801521da00440858a2b0a122432017c02b001a19146c882e302921fdc3f18735210a104c207902d0ae645dc017814b0eae14fc29c8dfd230e47c48f386050c124a0ca0a857b276607740ff82cd1bee35f434a8730859b24dc6af87a91501052e209841112063b7414d801521da00440858a2b233a007437b8d7e805f19143f18413029614fc29c802e82930034166940b02910b36006802b0c8a36448428413082240b43fb87e30ae60a9c6d4853f0a7243dc8c342a786ce30320a4c02b001a19140a48d908297104c20883df1e8e0a6c8f78d711456467427388fa829319141719085081e104481687f70fc61e6c35f822f029214e43419283251a07ec1704149882610441ef8f471dba47bc6b880150022042c51588bb0bc60072051c80d26e500362b9802b0f2a028c015800d0292052c83886c31e3e190c7c98d82829700ac0a48811001a111c0a58e5707660d84931918f0f4a117c17d8fa703861b6c1c7414b805605244088913001a052c1fe83fb23d2190c2ab843f0f3d0a7e153838882970524015800d1022111c316814b059a37f414f42cd829200ac408800d088e18b40a590a1059a190c8f4826b05e61bb414fcfa506fa1e7c1b6829e85e732cc8538bc121fd0b36015800d029220449ed92a2853f012c82a8b6316e2488c2398e54829700ac0a488111e4200320a4c02b001a443c015814902960a7c1668ffd1006181c1df87ce859b00ac89f82f3059a0c3c82e873300d63df4270430f8c0a13bc9ce901d08420ac437542f38a660b3438a92830aaa09ac36f939d08410b36934930d1e321084941857b1d3e4e7214fc14b053e0524166870d077e41747fe8fcb19a215ec17986ed0f4e2d945b98af51512413439a8da50af224ba179c57b218a4402166c14900560e7c7fe853324c1052e14f81490056003478290750296381c2ab8ffd0056190c1a7857909e615ec3a2928d262a09b42f482f9071e0bec0ea85dd183e0464342414b805600341a78e611e0a0c5418b870d20ba0eec302855d21d2431c17e80f502321a1432191e9265e052c24184eb0e5244b214fc149188200320a4c37d001a00ac0a4830f09120b341ee82f3053e176425a8e68853f200c30387cf053e0f04106927125010bce015800d02920c3c16683dd09120df489f83bc859b0c3c0a483df001a00ac16682f30f4e175a244c30f02920f7c015839f091217643d38b6516e62bd45618aa71512178e1d382c7043226ea2eccb6316f22b047298a87282231a445745d7963e2cc457a8ac3154e29a4273c3a7146512260158149061e0e7c006848907bb01241b78d010842023c273430f829200ac006916f0bae0b342ec830f096a2ef2187c40d081647a42bc84f307ba15ec946830f262a09b438381da8bb300ac00685d7059a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b5c6518ad299d71ebc3d88b3899bf3af45facec715b92f3e99d8070974b20043cd4a1f826604bc2c781752065283e37c90e691ff1f3c38c8cf4917303f49104831840a01c23bac56b1e65044e4878919176a223445383090476044c176466388c612aa13cc6950ede24c413c823510f5197e5cd8b328c7b1ec459d45f38aea22e417c45158be62cfc5a685ed163913466968afd0b7e296a266c4cd0099120e401846d8f9a1f2c1e08cf488a740fc8b044498f562dc2180c48d0b1d0b5e3d88b7281ef068c14040f580e2318c726403f86d201245fa8254807b00f41b48049025e33b4180883101ae032c0db803f01ea11b407b844919d63fe426d8cfd0a2a0b5c0384449807a20c40248369025e032c07a81b708da11bc02040f78b4212bc9c040f5807e00f466c808f007a20c40db8369009203d4364916f1cca112422992391d6903d601e804906d204bc06b8ced16f500fe07a803d00920da409780d719da00fc75c86c9174a4b1472185b90ee900fe01e8831036e01241b4812f019633b4140846d218601241b4803d106206dc2368ced050203dc01f446d83ea23fc009403f81ea01241b4803d025e032c06b803f12a2371c23686c9048241fa236d33f143503de2ba828081eb00f441881b700920da409780cb01ae0c0467683c908da18f407b848301ea01c40ff921a890712bc25682818cbe033c33140f781ee00f40248369025e032c06b830108da11bc31e40f780920da401e812f0196035c180846d0c7a0f2467685a101ea01c40ff82d519d6283a07ac48309b6135c3638553266e145c3e9403d81ea15ac07b8301050211b42ba803c85ef147c312428185020bdc07a80fb01ee0da402484d101f603f407b83690aea00f40fa88ff1f92108a268c4071a222e842ba843d228a00f217bc28105ee1b2412090fd07fe3a72180c36901a606f449d428181ea03ec07b836900920a042ba803d03ea23fc68884b109ae154c8bd82f8850303d407d80fd01ee0da402484d1023206f41408d110602120c01e81f511fd0a0604791290036120c118828100e1134607a82f70d9203ec1208369009224ec0698d7109064d5c0fa88ff1a2243f432d91951f923a7207ac36909a203e466f80d30232352c07a85570aba34442008d7081eb01241b482f709a203d450f8cdf01a604645e78d4b0d921e747a484050c9e0c6a5e7c3c908da4bb49ab81ff049201c422a8483234612b45e74d4b943e33ac17b4cdf943e0bdc36483691cc624ea665ce7b1639287e1b48a1e89a30da42688a1f81ae44aa268c2f70d920da402484d11cc6421a2ced149165d0906067824089a30bdc3648369009206840db81a31276034c6b8806f09a213242ce8b7b19ea3d243cece43258a1e062d393048b3b068c92344d1834235c436484d126ae120c26b855d16f513460d08d7103461b24360801b16f6157426b8cf90d0911b60fa83c924350bde1b4804909a2023407d80f9036e4cfc66582f70036287a17bc36909a206dc49d80d301f603e4024808d1ff2066c0d093571ac61e7426d81ff05ee11b403885170a320e2c7c2878089a30da40248cdf127635640e181bd1882167468884b1095a14d46a784df002e03d43ce81ff09a116766ac836900920b3c507825503ea089c2ce8d4a99bf0da402480d70196034c08c8cdf26ae358c26d84ad095e344408682cf1d61337e00d81f520b2337c0098d4f0962286a6b1d357090645ec03882d51ac535c68bd877f00e1358e6b1825508aa0c4c1184d63811e022c1678255010611526acc369009224ec26e84db037a1454180d17b060201c26a5c231011e022c6a54d4f807a04340fa822504a5352e25b8d4780320432695c1dd0d2d34063e585190d1932ae29c85450d15301e1948219180e361a640c3c9100a1f3261dc8030f9a1f2c5efc61b1e112ef6006836f25e22d3c5ddd1ab21f92e7617d905f01b20a4c03849738fb61f740d349138eae12ca3beceed0d5208140fe826f0a2201c2322c8072021178e7d68b64830706140c1830688cf033c93380cf2432119c2b685e30f5e4c72233c4670ada178c4058913250d119e06792670c5e1914320856d0bc6119c4b08c8120a519162b686450db32ad433cc5b9155d191631785e308ce25846408bbd223632aa2f1c0cf1f290e0e58f932d16b50a9688d8c3b220d033e2b6800d17760a9406783830eae407c8eb92be8707033c1c18bbb0c8a0a943f187e70eb24ef42098b9d257d0e0e0678bbb0fe22dd41c192d28bc30cac5324383819e0a945ef877c819f0a945dd86450bc2291c0674257851e0a5422d40cf854a17842b683831c2e2eec32286d91a021f9c5ce8787019e00a404e40cf884a1b545dd86450ada181c7248d010fce0f7c4b980cf173a43c48d080131e8e10642f18db1072a0ce44a1894d0b82323c41a867926923bdc21781dd11760af41ab8256973b2eec30391d71e06497a4b9d4051e861f422f0c5731a561eb415285e1203e15b46b14787802a4a62305c75927a51786152856d17761fc470b83838ada2f7c6a591a10ae6169c8ce42a58f0e17841c18b6f0c160a921c1c78716d20a942f08765070647ea2fccd7305f90e0e5dd8645070625ca152c787173a4ef42f085f9054a3a72698c40f0fcd1e1e2b98786921b0054008801312191e36538834714a11e1e2b687870f52) (q (ReplayFast.packedGroup 6 0x477201dc2cd11f604943c38011002600541d0807f0ad6467401d9071217218a2018c011002600541d0807f0ad6467480182cd11f604943c380410076028c1b3836f1e8e22ec1dd8fcf0b56240c36184db08e6124447b87b30f4e00540098011118600c40c6810a87770e8405182cd11f60d9c1b780110026005403f81250f0e203490587a712a2072630b8d7481470b3447d81250f0e0e8403f80150026004401d8d11026204bc06b87a702e225440e488070c2e028c6ba920a859b04943c38011002600541d0807f0ad64674020803b0b6616bc48184c11f9d04961d0807f0ad646740928903059a0eec2d58fcf181a19f21ddc2cd0f3e0e82166c2cd024a240c03f80150026004401d8d110ad646742d585b31f9e23ec1dd853312a215b430b8a270f962ea43da890c8a670b3403f83a1024a240c2b5919d0b6623ec1b7836702163d1c03f83a1024a240c0088013002a15ac8ce85b311f63b3404e83a711760b1c2d58fcf1db2400c688803b07761d9410c85d722ee26ec2b683df144e053c3da890d276a3bb43548493132a3a4c03842cd824a240c03f856b233a16ac2d98fcf11f60e843fb91a70f32042c408809d100628ac86a836706de400c7a388bb04320fb41d382cc824b1d941d08013002a0044020803b0a6604943cc8cfd23561fdc8f44125802a004c0088125145643fc06790a4824b14cc3b283a100fe004c00a8011008200ec688812512aa238c8608e5b1d8a45647848bd707760f4a4aac125074201fc0858015002600442998f2111ee2fac45d856b233a3f3c14085af176223ec39a8ecd1db20d9c04e900318123d1a092c07f074215b408587650a662fac45d879b0ad646748d386650e7a04947e785af11f63b3476c93310139049630b86872652163c0928ec48a670e8403f8533013a37cc8d3856d20f114ce00a8013002214cc13989548cfb200c8f445338742042c3d086c911760ca416382190cfa23ec299934f234d14ce03f83a1181a15ac299467d884a0e8400a8013002200ec6888131025e06a40b881c9181a469c83e83ed0cf722b4464843480ff0e840098015002200ec4b3807f233a168c2d48fcf11f619ec705800d054e3954513467b8026004400a803b00820e844b3807f233a168c7e785a51206130400e85a911f60c7c1b6835b06ce0dbc04e90031e8e22ec163867b0d7a23dc08581e9043208dc4438c8d191e35ea33dc3a100260054008896700fe467401d80410b463f3c2d289031436003451387b1234e1fdc79044c18d863fea03fc0150022004c1d0938100fe1e1c33d880d221e40e460e89030d6e1b1408585bf11ee22ec47d847d0982400c3d9879f002a004c00888c300620d9c7a387a7031919ee00a801100260e842b993811f9e19842db8ea880ff01fc00a801100260e842b99381008200ec3b2867b0cfa3f3c33085b70b76240c47d8cfd235a1af41b684c106ce1e6408588bb11ee02748018f4704320b1c0f48237180e221439a8bb50fca27be1ef8f888cfb005400880131bad19ee00a8011002615cc51393811cc600540088013074215cc9c0803b1a223f3c33085bb1be63d9c47d407f802a004400983a10ae64e04688807f063e1e7c18c90030cf63f3c33085b71be6240c04e87a3065222ea33dc31f07420054009801100763444408867b013a04c419588fa874300540098011277a0e849c0856b0ae6259c51385b91cc63f3a1d0c013002200549de803b1a2246744f785a70b6a259c47d856d144e0eec1d08e54877703540df812a87434ef40098011002a0eec4f7919d0b4e259c2da88fb0076010496088e30ada34440a780711b92135c72d8a2b074219f409543a18172035c7a3910d105a1b841c983a1013a39ae1ff838a9cb7430430b8295022d37260098011002a007401d8d1108e612442c3858b11ee04bc18f87971a5e250c4868c8d1b922ea408b48e38aba27ca1ddd3bd0026005400883bb12ce16e42d38fcf1bae46721ddce5b277a0054009801104820eec2b589ee8777289c00980150022010401d83bb11c639ac96048e38ac6135a1ddca270026005400883bb11f616d4735919c877711cc08580150026004401d8d110ad6162c960812b025e1ae4363848d038606fc7ce831f11ee22ec04e80710f2e00540098011128625046468bb50d2e07a47a3834d0776400c30188e29cd74e04731c7b12071396e9de8e5b002a004c00889030b863f3c9608dd7a702375c81c4e5ba77a004c00a8011008200ec26e85631f9e420c4f74e578b620eda466c71b119939563d891a69ca701ac132910a99ab202466a4c8b9a46285c645843692d70fb418387d901c618bc61b849f0b41082e105896b0499331630a8cc49b6b107417b43bd86ce36d477a81970779392610186a10096137a70bc51b05fe4bac2c686249c2b1a0c3458e0982ea0712703c3591c8d37fe2b68b4088d340fc0bd86a90a3611a49be80709bdf28940678a4487bb2b0c0678ab282b706c40ad843687331ec4561439787320e5a056c9db015a0f726f4ce5b163d0bce4009027077e1f3462692eb02de0bca6e6c38f0712067480e4dbb9e564eac99c4da99d2a2de263bcc771641364655983ed15c9360e9d583049ae7192c3414d71954a02e45798b7527fa2b6a6b1c173032607226accb4d14ce17145844d4f872a3c6c68f4d4b8f66) (ReplayFast.packedGroup 6 0x427e5c6a30d4a3e144e18fb3932a14fc3724fb184da1a8c7c6899520c11d46727816d22691d3e3a787510021312619a8c489f5b200c76c4fab90061f2a7d4c197032a0c727ccc73f26121db206ec08d01b93e5e5ad8b6515862a247cac3231b353e4e1d6847717953e36372853f0dd13e2e2ba85731efb1b94375851309ed3dde2bb857501093d9e0d28010993331d464c90469ec3321c2684f2388163c8a7acd1591002187c8134f4786ce035c0974f438b6e2c7a79ccb311e7248445854f398d921e8479c8b1f0d9215ac8d5836f14d22d3c2d78b309e7315fc797c6c9177a1e8a13cd0130df609e2795cfd1169d3c7e8758bdf11853c6e3dc8ac69e271fdc781c80321f90a6e006865f1e2600347818eb5001a188c14d8f131e061fb43d88f289e073c4c006862305361fb48d6800d1e053c663d88efc9e270034311829b0fda37a2782d0c9152d3c0e2db8ee79dce2bea210c38f071206742104efd8b6e2bea773c7b116153b5e006862305361fb46f4800d0cbe3b5c87c46f38de62cda76bc00d0c460a6c3f6914d001a168c32f4e9f87322aca14dce9f05352fbe5f790669d8f10743e64eb5a1e62cca744c4130822004214dcbeb1d124d740068b0f0f622c7c5d0829b0fce1f94758c759148d3a260068e889d532cec753c7b516cd3a7e5f5904909a13a563d78b389d171ec45b24e7f80da0b8c7c5838a9cf7398c739c00d21f9398e2b690fc9cab2d9457a8ac31512180c56e4e51845e4f8270fc26d071d386e20484070021382e3fd8f1293df076c1c4820f13dd24a62b8856f010a12444944e098126041c0ca817c9baf3ec45968a650b662c1a6e6ccf50d0643ac3e585190e59372691e932a9b1f41dc5328b1b0b7e2c1a6c5c2930e650ff61fe83889af70ff400842498492117a2bdc0710c4a0b5498545798af615e40424d15956617b455a4cfd86ba3ab48bd8bce99af07a41918d8b187a3452659c6ed0dee397c5bc4af990162f5c22c4a578f661ee459880cf1641112652b8af90b7e2c32128c4491675093e128824e98e70d3477a403b809200ea00fce090d05000e0f18003003e0ba40b18ed698db1ecc3dc8af5019e2b92523c65d0cb60042515c035006e0c244e24a278c2e1f3a4efc36918e526063608f7292f3427c3fb8a4312eb00444b3c64f148d25564a891710c9632cc4d692572492445a4a8c46d18c618741e187ce921b1eac55949058f961a8c28d8cd691f723ec40180150afe00342df8903958e23fe3dc8afa91f7200c0148beb021e0b9c1b8879e91ef105c00848c38f9e187448448bb95ca3ddc53c47879e5e2c62314d2570fca15143f344ed99ee1624642415382a6072c0be40dd811e1082044c4ed01ba02244018087242903762bb80dc8a670d3c17d44ed8ae20372262c56d0019037604488011006021c1df84ed196a1314299862905f61e1c06e4629811214cc262800d09da32d440087ed100a200c04383bf06ca0d3c31482ff25fe1e1e36d841d071e09b4042857524291bce3ec87b10e7a2cea314c3bf05263e9c1049063071e373433e801b033a01b420e84210dd6023c27b453389da32d438884c5001a02243f684f999d640145a044eb8f622cda262c4ed196a131463180d901221a842c744c58a6613b465a808910020efc45d84c509d601c439680d904da25d2275c089010e147428c856d0c52012c8208786898b02242628cb50dda20043f688051006021c461856b0ada18a43c38799196e3bf491a931727461bcc27584f891872ea438b80d9092d22ee04484ed196a20043f6880510060efc831838f033a22ec17d856d1f6522ee1c7819d069e41443cc8421011e4cdc2b7856b0ada3fe47d989a50b1d14ce2768cb500d60a242b6867c89db022404383bf0f8622ec4c084ed19ee0a142c482fe89db31b40eb8285010a14cc0bc84ed05f61e6423586a28a67037403882fb12ea146c3cc86a281130efc3e78533011222ee306800c8a670efc3e687cf0a3e0eec00b84ed121201c47f280af224513b6035897881130efc3e687cf0a3e0eec4c0828919ee01c4636817903ae25d2043c3bf06ce403c17c82fb001a034c065867d050a01c404387cd0a3e1f3a043c3bf06ce0bec069900f001a032c33e82f903ae0a1440287ed0a66021c045827117520214038808d100213b46c74087829e3974210838a810b02240438085002119f61df867c8a671fb440183bf06ce0bec065900f0a6648bc4018fd106ce0efc807800d05f6032c29987b10be743e4587453386ce17cc6e344c5900a1fb457a853309891e1e1df82f905f6277c7d380d90cfb24148314629877e0d9491c933b05f62e7406880d90e2e3f940a7808b033a09c48314533900a1fb457a856d0a65175e75c8cfc8a670034262c7b115c913067d382f887770efc3e687cf1852318c393816f25d607f49dc42cd94b21ee452742738ff204965218ba10022102470d410b8c9632ca051c14f0721027670f8b1280ff1fc408b8bdf0f9901063888f60802b0054236403b8ac61b1c26e403185b61b1c728401593d623fa009c4a32229004600a801300220e8416688fb00620d6c1394031859a23ec09287870022004c00a83a100fe15ac8ce90030076027401891a722c61fd4627904919a6042c48186b711763d1c10c84a311ee1acc0f4891d124a32344468697098a))) (q (ReplayFast.packedGroup 6 0x2e9436184c5120615ac26282cd092a295c56542dd829a2e9436186c5120a29f457f8b5116262adc52e856b092a2c920a6c2dd070e24145d286c50d862e4c179857f029a11f42628cd697270b74262808920aa37822b2c317062a428473a44eb8c362f5a23ec2dd10023cfa224cbed00210bce16e87c9098a47b417980110ea62fec29e856485e70b743e484c510023d6216ec47d05ba2e4c21d857f174a1b0c2d2844885bb11f45d286c5120a2004179880105ba3b642754d838f9a38dc7744d5d999e378216ec47d087615fc2628801054e0b748674b9388fa13145d286c315f635746c18f1a85bb20048e7913d06ce0a9c21d84c5174a1b14658917d05ba3ba428b878f0ea62e4c92287449b072e94362890510020bce17984eb1a620d6c20783171acb068c8c04d5d974a1b0c5298b01205e16ec57e4b01974a1b0c262890288fb2e9436184c51dce11f46818b010afe20047b04b0188fa2004669447d900211f476c84c5160234de2df8a5896032e94361857f100211f476c8a918f62053247fced914b112fe2d58b3288fb24145d286c5098a2a447458ba50d8a24143dd88ff15d2273450a8a7115562a3c23e8219064612fc6c1818c91ff24145d286c5098a2a4449e839921922e94362847d120a1eec84089e3043223fc301907d12dd2a4659a8a7915662cdc5a08ae5152e086419488ff20f9274e4008cd309d5249e2758c47174a1b0c4938ba509d613143618de100524d722b2d0311bc113ae26289050aca10ec2758b35127b1ec45ad4655850e2eba275c565087619545b284c509d519564008905174a1b143618565087619543dd89d3152224f44e68a1514e22aac10c83231b062b140c68c6126bd24f62b2843b13a62a444008905174a1b14361865516022b0c49e8e25155124f65d286c5205e318455a85b712792c065d286c51aca159421d86c3120a1eec5808a891caa180c630838312dd2c062628ba50d8a0fb45f887b114f12a462628f0493a7159421d84c51e0a20044828ba50d8a1b0c2b2843b0caa274c25fc8af104a31944558c8d14e22aac10c8d3703d20c8c25f823a93a722ac6478c8d100224145d286c50d86159421d86551aca2a4453689d31b563672548c43b098a2e94362908311ff22bc4128c651156323410c8d3703d2477425fc4bf0d2d195657f8a9114e62b7c5568b01161607a4191821907da41f46cd88ab0dda323c6ae4565898a2e9436188ff18c2240c47f8c61174a1b14482856514fa2b445928ab715d219545a8456591fe31845d286c51e6a2b2c54a8ae3156229dc2b28b269e6b23fc63084c51e6a43b45694f3591fe31842628f3521cb2aa43dc8ab29e6b20045d286c5098a23fc6308f35094634dc83fd07f14f13cd649288b30b5630bc30b90e691ff23fc5d286c3124f40bc9ae48ff898a2e9436186c5120a23fc5648f35159523fe71188ff21ca16944938ae2a1db1ee459b50e79aea3782872cb13164a169457f4cd78f62335c55950cf8c522e4c7acd0c50e9a3782630c8011eb2318266bcb3515f629e454b8a5919ae2c3a832d0cf1ee140868329021196223da86dcae507ce2b32867c0cf1bc140868108fe5185943163f281a50fc52e4e00882810eaa2e4a861c40908b542e659b8f9514f137868b48de115a9126e24d84d493a72a2c55b89d314d9241638d86b7100224123c5c2b705521e2a383c2c70eca1c1a689c7f91a2542de1df8091071e02bc0b5867c9b43445c03681751b41429e2048010a14b070c409845ea12f32c483a508585a6101c22e507f8f7229ba524c7af15010a7e14f831f1d7e3b0c535833f1492425c77a8a7b0b5a29da14fca6b067e3b0c75f831f20fe202c3ff9085150d0a0e22a829f05060e2214fc29f05bd41fe52481c320fe425c22e8459212e0a3484790a50fca2a22852c7b314de0ee49035097880a0fe49328a88a0ff29240e1907f212e372e6e58cf4a12f29240e1909708b210141fc936b1511425e5438a4920fe425c2029084a12f2a1c52481c308ba0a3494187ab14f142163d38a88a0ff070c83c907f210a004407c9096a143005c115509783863edc8c450858386156c34486430c9e43f283fc1c320f241fc008855b0d12190c327908394f242063d88a889b970f2c6e5507f8386100c57c861b0e421f2a83cc2d323a141d6677909f20e91f560e1868c8efb185c3ea43778e223d441bb877ca0ef202c3e842f78f9e0bdc3e64ec787a23b1a83ac64f0021403687588c3207e30ea70ecba117d2387400849558fda46ac80686bd12a932b66568feea0e31fb47905069959a1ecc5a0501580364052833c603166d41660d28280a0ab1c2c6404ee98f963ba43e65045a08a0f3c1e88c632075414e02184d6a08b1fc48194e1781a6385a820cc43063940ee67a8116a0730b1c6034e17869a0bea3bece170fa5002e1dd871121d630a4005817b0ef940ce3e687cf0e4e33d27f2c64f1fc940b636d82faa04f1fb480fc7e70fca472c808c545050140363fb89110c96105c3cf908b0622400e5d985a0906320c417c4fff86ce45fa7fdc45908be0aac16f4fef8e2230a43e5817b00e20a442348f6a9b833704006915909ee3d5429f829b278d37063748f851386456414d8f54995b1c5c3e5857d9802146c02040b18d9200341a782fd1b8202c4656857c9fcb19440084fcf8346) (q (ReplayFast.packedGroup 6 0x40aa408cde109f21f243f680891d521ed459b8a9715ca244c4088a789227378404487b5152e2cdc27c87ed01663aa41908913161e41242b5814d00272fac63b8b21204e2bec1ef8012922737843da8b3709f21fb4754857f11722cd42bb86ef164235fc57d86c9235624aa45cc43b12a23b5c8aa40b3881e34c43f2854523961d7c88f82b31faa0e441e180b3029d22663da8a790e6e1ea459f8089152e20466048b3512a21184790852e8e7301140068de119d63aa439c8b1716062db43f6879b0d9e25442db865e8e7300343da87370a5e2a5c53c8c090cbe156c59a459b808a3aa22adc80312a114be3da873715f629e44c28f64844715ac2b987ed1bd215cc08f87ed0ad6088a125c2b5045d088e78c8f75163d047e1118573023e0e1c7e390fc823f088c08f824b1cfa41245a487f71006341a125c59b023e092c2b5852f008a2d245508aef1506200c2ad8383129e2dca297c59b023e088c2b585750e7220445b887a716e6192c3fb8c0d0fc614bc9894811844620342b990fd0aea382c325810b0966004407d85a08e732c4457e8a9915ce2d245a68a7b06421e9c1d38c11169e502c5a1459b823e110c11187390b35110e1118f7706b6110c2fa804c8e7301145a48fad1579166e2b98ab30f562b0208fc2230ae6047c2cd90491006197a2cdc11f0ad61d9411185730cbe200c8bb838312a237821c1c79b195a1b3a08fc5730cbe1d94111857507061e7c5a3864b0fce1f8c2978a371956150c08f452f8c962e844899117023f047c2d043838ae61fdc87e424b844615cc12590491e262d12125c24b168a14bc0228b5f044601342218ab914fe156c1c18aea8ab746ac02289550d9d0e0e54e88030f3e0c7c2b5857310060e0c4a8893e8707156c1c18b5b03d24f3c1c983950f9e2b744e58cf48ab70fb43d9855b0726230c3e78cf513961ce47ed455b858e45d40f48d67002a3082297c573166e1eac5b1447d8c961f8a221c56b0aee0d6c45c425d87da45d2125c2231d9a20445a242238446092c2b58d2c849711f4795422388fa15cc2ad822310221e7c1b58c5d16a226b43674223974a110c324864d00223ddc29786bf0d8a088c5a888030f3e092c0ed8b991d56097467a870c8a5f11f42b9852f0ab7011487e452f88fa1b3c44c8b50888711f42b585730aee15d47bb855b174a166c1b8879f101a200c367927f0a5e16847a984b30a6a0234047854301ba08bc5ed844303b62e4c21044439386110c1c58f9d029e225c342444385c6110a297c1050a5e06848f1838b226a39fc4e1844388863daa2cdcba50ab615dc2ba86c516a2200c2cd85a1276204125d2c47d0ae62eea00fccab0a72007a57fcf0d15fd156e2ad880316a119a65388a510cd2292a538cba506760cdc5384ba5951e0d045354b939fea0e422adc5750f3e0d642cd85a10206156c57f804516a311f45a3c57321f92bfe88b8da10389156e23e85730ab61a1c8cf87cf21f92a463d38b408ab71e6c23e856b0ae62a440e2868b0ab6145c36788990c552a4630e90fc8b3712cc29a808d1c2911f62b585730aea3ddc23e859b15fe2a44325810b0fc62d445a3925a96a3192c8888d5524ae4ae2548cf770ae615ac2cd8aff1522496c32d87e3168f150c2d083110f3d2a462b98f770aee15ac2cd8aff168e3b7420981050cb62a443f14b478ad615cc2688e289603196c77d4aff8fee1fb496187ab1fa62bde52c8a138b762c3a2cdc5770b36284c046865b020a1fac548c5430b41284e2cd847d0ad615cc2bb85751eee12cc50987e70fd61fb43fa87f70b42041429791cb226a27ec5798a6715822a945a68b1d1e3a2b6a509c59b08fa3ddc32e801114261f943cd879f1d46092c1b84a138c9615ac2b9865d0fda1f6c50989279eee3aac7c5459b8aee15d4493865d0cb6166c9ad49278ad615cc3f387eb0fda1fdc4938e8725863a6452ac7570eb20042493c7e70ad615cc3fb87ed0fd6249c3ab8a139d324b0a4e9cb4d0b762c72493c5750966281c08185a0920b1c346da8d8288fb249c48187f90ad615cc7bb890513a6197432d8df300220dac52184070fca3a8c0ee8a130f6a11f458b4a1394b22cdc5878afb152e2acc62d8a7893a71fe43f38409080e00445d08ff10ae63782493c7f90aee3ddc84f8fc50c9635046a29002920b15cc32f49038ff23cfa44cc57309f2002e21d80450e2215ac006800b195a1fb44028f770aea15dc44c92b11ea2270c7c686e509ee1d84036851101160ae40a7913527fd22662ba8f770e2201048308db719f638dc7aa400b8ad622640058799219a3dda44cc43b0ad61c44351938d20164ac40448f5e887715d421d4833a5ae284c5474801968e11f62dd8a60887715ac00686bf0aee02140fb938d097a2fac3d187ed19d62ef216ed0f5159105360228ec50f3d011616e8045029a13142b58e2885bb011421d814d098a31846f44045974a1b0c022902f18c24d72022c04510022c0416e8acb1db24e1216ecb01008a13144008ed90f722c84166c5b314b10116166838700890b364e98045808a20048b28045011205342628e28808b05342628ba50d861b1416e82cd18c22bdc5878a75162a2abc52a8a93240a4eb419d80451066226421d8a90859b05341668b150ad6249a166c14d098a0b3471442f38f722b22166c4c521ca2e9426286c520fe) (ReplayFast.packedGroup 6 0x2c2234ecf21009a092c1348171207909a677680d51f8e1e6c34e869b0ae2163c2b78085207e05bc0ba81db1c3e04ac1348d548c7b1fdc36b867d0c7920060df85668cfb2fa420b89748c7b189c36b89790fee0ef477687130e1218a431e81bf1e4201346d085670c963f9432887e102f20ac4375812b1a8e13da31ec17112f21fdc81e459b94de2a1c8358a7882e311843898f810b3618f40b8905d0c4e19f440b878583fa3e6c6d29271045d19f63ac87570dba2f8400846278fee1b5c209841112e905c631e859b1f02118477687130e12189c35e869d0f0a1e6497583610cfa159c0b9817105fd19f638983bd0c52377440088170fca1f8c37581a51d55189e31e859b1f020ef477687110e121e841b0867d0f92205c0fe90150c4e3a0a400c7590dba08bc40088178c823ddc90a480183fa076a3e4cd3f08c11b5e3fb87e70fca1d647f2467d88c234fc3d083611f0218f42cd8461077a1c4c38887090ad219f492b804b1ff2392426f856b08e6145436b87c90b0a02e431382fe8f932c74587906b15911b5e4778bb50dae27ec74b467d8e121c4c230859b0f420d842b48f810c7a012c33e879b1d721f6c7fc865d124d19f67c0863d0096166c23091950fd61d6436e8ff91c9208bc0ed8f768ad315a429b9257232919062b8856f010918f62cd8f81077a1c5477687130e221c2479891cd1ffe189e1c989fb258d166e1a78785196d118638883bd21f90b5e22f82d708b10ef638880cf24fe13141de80cf08c219042cd862716ed166e1de84610c821c443d393e916e911860678461243a15b423080cf0b361e9c8ec459b819e3902230c711169a2dd42dc93e6877b15b4006857316f63bb40a285791c3e05ec06787110e1215b40068713076a205c701438383861a12142c17919ee183406882850cf90b5e155918e84a3004c043c9451959007600e800d16760b5c2f4801d001a021c3f6904919a60e0c2cd410181fa0d6c0268101077a488200ec7c9003a1ec45b982510f3500763d88b73003a0944824401d8f622dcc2308087160a1b3c34d801d169216ac2b58b2a803b1fdc230848b0926172c043801d22123a9c4b389951d763f9400881b9222d00762e58461010e159c0df80710ae200743da8b6704c63e344ca93328acf1a1c346864f0acd11864958b71070e24ac5b8863d08c22a84400808712aa22ac647894692ab2bbc55e8a8316be086466e8f8922321fb4489916c928f24ac5b8856d08c22a844008abd0c7a2a0c19185710ade166c00e893f0b1e02e406a82eb07264fe249fc56f0c3e33dc38c933304c63e3427b463d8c7a4122495c7bb0bd11186400808701ae233c2b8856f08c20072467c04d1e8e0d9c6dc81951b79094606787ed04a122e606b92da90033b6431ec8010bd32dc42f48d06810f021c2628b3a810f021c1b6863c913308641918f8e8c7b37cc16b4087810e17a4641808796e2021c5b888990fda2dcc262863c91332dc48d68a8315de0b9c5af810f1db23c8455e8b5518ae13142cd821903ce28e44f8837d031a11cc5b881e9066a12e436a8833163211fc44c81551e2a03144848ba9114630648ac87cb18ca127c28b905323b9226651c89a3108624b441e86950042384a0f3c335119e33340f340879542021c56b8cd30fda4db2419c811078227ac67b87ca90231f3c310890890031fb45b987b10f9315b459d473987a20bea355c3ff08b117a60678d188a5f20cc5268a8b066e2aaa241c45f08ae065c4c1446186ca2e42009c4c50026028a0a1c4130021028e74c8a3b16d5004e27c8de1008a02243f687c90166004c5ae8abb15da118405188b920e21ce2051c01309f22d740228de10fda02cc55d87c915da022454f8ea916a6156c540852f0906253c20e8143014514be00984f916ba01146f087ed01662aec2308b1720922002230cde101122a7c27c87c915da0c840228ea90fda14bc230891316a6156c54090490ad617a22adc2c704320c84355452f9bc2022454f84f90fda289c0a6855b09060e4c8248b530dda3864540401389f201146f087ed01663aa43e480890f6a2cdc54b8ab315ca1cdc4088013029a156c8248b35181229e2009c8111bc202243da8a9709f201143f680b315661f2457283211d522cdc39b8461002629e42978c091e422cd2009cab3166e1fb402290490ad6004a408cde109f21f243da8ae5008a1fb40598ab3166e3aa4587889911722cd44088461128e2fac57d4811808a1fb43e48483129e107452c881122e216a459048118fda050e2098411038a004465591b68147378402284f90fda050c3f387e50a8a472c00882b31022455420e80a2902340fc4d8814f0719050e27c8de10f9220443da814315d920460228de109f21fb40598ea916722cdc55987371021050e6f084f90fda15c402280b30f6a2d7455d8b17028622e45a98577165224fc39a892b09061bb46bf8b030d9246aa4a7d1ad22ed24ae4958de0927f378427c87ed17621f942088fe51255050e6f08089153e0c840228ea909f21fb45408219058e050c5a986ab83d2302411b8735110a1f945da83df17e1050e6f084f9002e1fb48aa86ab0e4e318c81f814327711aae6f084f90fda25442309155008a3aa454082c70432022454f87cd1dd20e4c1e0851b1376081c1ef86ab0fca1af439a84e71605244e8aa8cf70e4e)))) (q (q (ReplayFast.packedGroup 6 0x33c3d58acc8d3727ec56d46718f562b6a0cac2db0ffa10146298671197a06548cd4671880a0d4422b4201840233d2334cbd50c8b07f4320463d819e27ea311c0bf05d918663f8867d17d217de7f287e6865f1a5434981e31f25086e871821a84f3016c13c40b3819e02ca089c32f02250976190825c8bb7011481345d98642353a2c5c19f11f115de5198b82828f051c49f41518c2e19120a3c5db0af1034686f8012810b034404240e1828e0212064c0c90109033606680848197032c04240b7816e0212057c0af010902d605a8084814b02940424019803203820a7c019029d005e00b81508ae3005c0a74105802e0412083c017020d043600b810c8a5f0d04823401f8fe2007c84544d18f722b621dec5a10cba196c49343a184d20ef438a8eed0e261c4438486ed16e22dd45b184610a5e2bcc2b88b1d0b161e5c2dc85c10b7a25244a0894d169a299c5848deb176a20d41d08a87194e0b1c6fc8735282215242fb83df1dee17642bb920e874306fc57993f500922a946b78ac109a243f41d0864b0c310e863ac8757074118663f583df0cb2038c66d892689a306fc02493f50c9a03ec2d0812b095e03240bb875b09a235c22fbd4110e6a2e543f2864b103915de39a84610e2214bc1de8b3f145e3ddc6d285770f091766384871116ea3bb4579858b086a06a470e881d0c961a140338adb27762a94975859d83fa3dda2c5c343068a0cb419c8a8714ce2b0455280d327e5161e7cd8f768aef0e4c4a08bb50e222bcc1de8b3f0e2a1c4c517840f0aee2b042ba808503ee387c136875b13de0bfc55245718ad61182297c4610ad61c441348b7524f21c4423083bd0a5e14ee3ff90fc8a5f43f47e28ba117f911863888b2f04d22dd4397871104d22dd4230923a89a3387c0424281811e022c140860a88c31c441348b7508c23bb225ec7ff17d241d2244c0d50c3212442c74461965e49dc06a86190b1e12449ac4269877a1c4487e80638e220ef401283d502e2018c35f8d3e80c7332c03190f91665018e5cd87ab00c505c61ea80250d7e1c444ff84612586381c38883bd07aa118428a80250d7e27fc0b886ed21fa09cc25e852f091209a225ec711077a0f5466544898f5643ca230c0250d7e1f221eac02512521afc1de87111ab6118469f8d590f563f4c103cafb0397171452c41698f662b32084c17302d2387a06fc01d14c5009638883bd21fa05c41de87110e12037c01281090f361fe40e54109804a037c38883bd0c7a05c438486bd039609cc4fd922a804b037c38883bd0c7a04240b88eed02aa1c243768025040e09cc35e8515091200741ea865f09a212f47168ae0897b14ec4ab895912b622844568deb106a15c44f189770e0e28ac25e44d194e616dc53a44bd858e37e43388c8a87ab0f5458e44899a5a134458842699532296c57380c30bb1081e01281090c7a4c7a012c0df021218f40b883bd1dda055438887090dda1e843cd831f0ff20dc400e8269040e1a9c2438489004a161c5724025897a14548e9865f004a14ee0328d84804b00940f2ca930b462a52012c9591bd6255c4568025074e28ac29d85a314ea2abc0f28df91a4e227c759453b92b620d44ac8deb14ee4d843388df8897b14542c587ab23a512262bb8f7711fa3942103c3bd0e2a3bb438486a1040e376c244875709622f6c67084d48913005c00d88fd00223b7429d426982e2037c3cd87f90e220ef431e81090a2a1bb4244801b1bb612f408f81dd199609a42c5ca97167e2acc5728c7f00c9161e3d58af284d31eac134457194da3b7c5564489891211ac77c42bb84d60aea2b4ca47091717dc00843d5969a09a62db8b0882a71fe452187e30fce1d5c85340df8c7a042472c8903021218f40b883bd1dda1c4c388870908863ddc04f80df081e1d4206fc57701be188c37683d502a602347438ddd0dfe1cd413489fb071b2d3457981b314cd09a633489fb16e22a945438af315b60b1c1ca8d56821315ac31e87110212240c0b883bd1dda15c42b7808504d21a6c2c3858b0f420d6c2ce848b0ad20e342b2c40f1b490e361ea8e09071a105c0a9438d8fd60c7437f853d132909a6084890304d2013431e8eed071a03541ad8a1e871b15bc2b881090c7a09a41de8eed0e220e342b78571010a167424585690aca041c34e840f13f51a763f28799062d159604584170fca1fac3cc85648ad31d643ab925b002227ec29dc13f22690e36042863d077a1c4c388879b0d4e16740ea81d709160e343ac87570fba004418e91e313f50e3637584f70a7a019c1c6448ba71e2d321c6cd590f5a3092134c09f0d7a12440258f32821318f40b883bd1dda1c4c38482690ff2042435e8e6109220dc477c86a70ad615bc06a81d70b1e40fc0b78e1f0ad2135429d84b70a861baa084c56b0e121c4477683bd02e218f413487f9021201341c6869d039647842b8856f010a04340d09134871b1c243888eed077a05c431e82690ff2042406a817502e605a42c7848b0ae2021470f81cb9ac227ec6f141098b3a40040848817039605cc0b4819703321fac36e838d13f5042605a8108902f013440b8afd0b5e294a134c63d077a1c44790856b04d21f9c3f286dd2022067c915839113f5205e2d585b314b61a7606a812a84d315ac790804d077a1c4412582690d3a0ffc4fd8b6315822a1c5978a67092a) (q (ReplayFast.packedGroup 6 0x133c362894f09a6192c166802a89c324ac55942cd819e0b344958afa859b295c06787b90599134e3f4925715fd133e08687f71a7e25c44b580cf0d9e0dc43258d5c86e31b3c02289fb09c1043600987f70f3e21d44b8859b175a43148db8011080e0dc43f1864b07be0c7c69f896b005624fc06788c311de0e4c3768ba9207e05540df81770d1a133c269858f0256388c0718d47021a02944ba80cf1c3224ac54b497594d629b450289bd060e3664a00459b90ea34fc36187f70f3e25c44b5802b127e033c009897906e200747e1859b12f21fdc4b5802b019e25d44fd8d0915e525d606786f712562cfa4b8c7f712cd25ae3f287e308223f924b3c7e31e963f924aad1b7218a3d2c0084947880e10240088fe50fee3bea49fc0cf166a24ae00987b90c4e0532482c0890fee416c64a8629187601147f287e31b9a1c643af48fd8c4e004a47dc6d7002521d63648d3e90431d4c245469d8f761e9c34e8da8902f0d3480740cd819a04ba3e4c81305b6158c779472fa2123e7a389c7fb1c6a3f943f147078ffa3d32350cffd0d3b033c05144018802100c008467d8cfa066c2b8467da6ea066c0a746718ffe343a2edc1bb2185072640381c88a6b070c40989de888f14f482c40d18342041a015c0d1001a3af456e802b088e1af434e879a888f05345678ac701a216dc56440d1829a0342127c0e30b2d044e33e86d681a315ac92a80d1022600ac04f84910d7a012c26f84db0a6a205c22340d1822600ac40b80d1029a093c73084910d7a4144263c4df09b614d4223d3371ee50346569811314de2aa440b8ad7151a111c56e80d108a71cf438944478d3a044c5378aa9151a0c8c569881715ae08640158f21158e111c7e3856b1596128c2298ad50e6e316474e83df029a176a229cad7158a0b1c7908ac7151a38ec56d84c713760f7c36b9240888f00ac7908ac7022629bc5548ad3149e125422341138226111e2b58aca8227044c1b78a4f0b5e21d2089ce47005503460688ac480571c1c0678acd0d4200ac2b5811317d62b1c3e49386822721d440b8112849f233c612411395ae044c5628ad30056111c52784530f3e3b64669831f11f62aa45468d671806093c4438811191e288a229c69d0e0d111e38380cf159a1a84089802b15ae2b4c383879f11f6114c70e844688a72b5c3cf88fb021e033c56683710ce20b76408845321d5044e5698ad114de1c1c01587f91f8e293c3978ad710422b1c16e8c9115b62a346b3876315aa240c6e78aa90432044a410c7070e5e1fe425c916c8e5f3f1c333916318491c1e01587070ada2b32223c5af159500ae006802b0e5d0b763fc8c911206111c60b8d688057093c410800d15a601143f68ad7029a00ac16e879f11f62ffc48248fb958a2b5439b8ad10dde29bc7ed904d069e2aa216ecacf070e0b72015cac91042053447d802b04e642b2015ca8d029a2b3c0228ac500560b7247dcac9029a2b3c3f68cd321e920865648817104121d60a68ace90432b1c2db85bf159e293c69f87f72205034656e8e7915b61ec40688acc902f011412747c986de093c80b88fc8e270cd4851402b95ae199c569802b0e261cbe75e8adc8e271fb476c8aa920e22b44732855b14dd149e0e1835308b90cbe36382d0829b093c0a69064849f2b6c31e927e829b05340148ac5049e2b743f886550c32251456b8aa9151a149c56c87cb065e186c30b8ad30e6a3fbc5648ad111f63024527904914dd149e1278add0fe2033c014814d0a4e33d430d871315a230a4197828705221d5c374846909ed1c4e29386171592093c56e87f10052195456b8ac5128a2a3430c8aa9064225fc50889c90f2e250c4a4894d191a323c41288351e2a230c19783930e6a1d643ab88bf105a2b4c87881e3017e1ab4a00938b02fe283c42584a5103d149e1278add029a045a127cebd0c0e05347d5824f15b10536014814d0c322b7475e8527098a2b62293c14d0c322b7475e824f8ea21f220a6cac5175205543888ad10e161bb43338aa910ea2b6438985270fe2205c1ef824f159215ac0a6424f955221d456c87130e222b44385879712822ed433386ed1752055429387f1102e0f7c182820f0e3225c46a889451ace250c64681dd1042169c5638acb2226093a293cad7158a1e5c4a18c8d0d26253441a8941176a30e44a48deb1aa22aa450889c915ba36ec3a8872f198e4064564818f0a4e11fc7bc48178dda1c44568887515b22aa4389870b15ae2b143cb8943191a1a4c4a08bb5129220946f58d511752055450889c9128a2a340f5881715ba24445698acb1f32349c7bc84ff1fd21cd419748178ea2205a43acba90e3233d440188c302e621d436b88fd95ba23e62628ebc90eb106c19787e10d0d0cbe06789fb15b6195456288ef0dda1c445d481550fc61f9432583df029b2b2c06789fb15b618645548ad111860e4c56b8945151a26cc537832f15b2253c527814d11f62b22197c32112fe28444e486670f2e35444a18941129a07ac6468bb5106a349c5fb93e3086203ac0da832f10e923be461903b050e1b9232ac74d1aea187467a865511851e0e19c8782902f3af43d987c99592169c2b98aca8f0b1cf44b547518ada3af2397cacf26d63af430387d71ee234ec212830319751c4e196802915891c1e3d88adc8dff171c52746a18fda19c234ec7ed15b6) (ReplayFast.packedGroup 6 0x23e247ec56b11f3044c5a78f431e5e2c2a467c64d002122f63ff8a430ffe12d484f8757002112d63f287e3080e3f9212dc7e5096a1d5c07b425984b2096a45ac80b1da50b4e16988130386429422e903f226518ae037806b0c5522666e388c11de921d62b78084901b30d43b942df96ee2d3c2dc82df1e891dd6a0187ca8dbf07a419e8e010763211c42188bd107a2e5c1d846d780361fda2f2c29102ee01c22c1c7a7167d153676382f689b709a42164211842239ca216c6a50d46270c24784870fed084635e8211001a004c178d38d0e22270c351825b9f661ba2108c113011223e2089c25b04221af4009842d0d4a136c08980891f0623ba089c2f104b6084435e801309b610b435286a3090e123c089837b1b8200347e544db8226096c10882f100260dec739442d8cca08421bdc6bd0a9a1c447b942f1808a084412d8e730d7a12447b180128423096c5448b5b06f62a9c108842d15ea0bc402286c316f2136c86a804b0d862a9c57a804516f20e9c19a81e90eea11cc61f44db874e2d6c5b28a8903d22b0c85893cf114611cc632882511323a44021849f09b50bc6216821116b62d94544837b154e004c43a856d05e224644928d9d0dda160c01584751586361c2d9c735213a190223ac4750fa623941e1864104da2ebc7c686d688eb188467b83c108e9160e1bd81131a190bc65448b5b06f62a9c5b2821104b610b457a801310ea2dcc2b6833503d22234453904713ae083c10c802b158620cc178862119ee1f1c23ac26517a50bc623a839322b20bc4246914e88eb1f4c38c820d27c21902216c211002610b48ab8b78885b08443d58dfe842300340898b4f163e2d94544837b154e096c1088b79008a2dcc009842d1d924a84794847515ea160c1ad84d3245d160e54482c716b62a9c0f48ac312de086411b88870947160c6244475808a2dcc1bd8aa716b617943168cb307be3e5a216c33506762bd41c38a6886f7131487e808911dd096e0898b4f1616432c12d82df8ad62c7a13ac57f1ce5096e089927a8423003416f41578f5a00aa089c37b161600245b98045101a055c1088c95119e29a4089825a84230dec5858a8900122dcc5b2804516f220345538c1d0d6e2d6c0f482751662128c12d8a691db22b0c1088e9115ea247464790b084eb00245b980450225055e0048b73008a39ca05bc56f0c8209b43fb8f8d0dbd00260048b5b02ae004c05b8e6284232b0c1088b0a84b716cc59842119d9a12545344157802600245ad8e73016f200c71d80868013004c36a837b16162a240268667135e27f440c8b791006133c01488c3201a00ac57a8393154e0b1c0f4833513ae228c44e8c8f122a31945da88b5118e11d4664823714d23eb405b8ac31b762cc46b58211042a10b407180eb035204ac40f800902ee21cc44983d3048e09d40ab825b18d120663dd8e7a86f70dec4018e7a86f70dec5538c910f361b0c40c837b154e004c8068b7915122d9464a8ac304322d6c5b98af5065232640ee86f7209a1cd47f580131ce619041368da50496076a0cec19d0ae123ee320826d175e387a477cec900550dee40c879b0d860dec43a8013099e13145fa487595122bd419a8b7316b62de437b8e4486f71e6c361801300523e945618b7310322d6c5448b7906f621d240cc6bd0f36200c40c801290eb2de417380131cd2206601286bd1ee639ca3fbc6e50dd214fc27b47e98026007c76490fd029a200c41946df85c618f236bcea30ec1199601280128c7b0e24206840b0021189e047808b0cc9153679086270a9a2062313cf211cc220641b585f5809610fa0e3c80506c20f2422b845f032e26640e3459b95761b7c55540df81be2d242d78b2a890733dc81f828f090514be4a488251a963a42270c0d50b1d134e07e8ef5001e09b44288cd9234a14f437544cf9006005216fc7bb21f90a3620283530386149c22c828d05be423c7a5448b87920b5c17c443f89221af4263406180de1c9403043718fc61f942088a46859b3f9424540b78ad6003405b8f1319a5047e2fa8f768227007c5a3410d803e39ca05bc667023d007e00f801280c715bc1c88571016d007e00f87f702263b643cf836d1a7e1af485486270dae018c31492690219044e08989790025044e00f8d3f0d7a1fdc85480130c4e1b5c089806324ae49a47f28afe85631d049bd410d9fca0dc4008401f821a0ac400f810d0fee1f9c15c82cd06e200443ab801286e3023478642cd999e004a00fc10d003e0ac67f2875900250a9e59b8b3b209a2b9200fc10d0fee007c0a9879f190e1f9c21f8557146d007e08682a7057224fc3fb80cf190e21d4158890511fa00ac00f811318ae1ee46368b37156629e42ad8a96803f1fdc51b91cb24ae3b6400f42b191fa1fdc43a810d0e6a033c0158013022627ec5798ac116c64b7c54342a78fee1f9a086c7f708fa0a9c08687f70f3e0d9469f8c9520b625ac0678370854f23ec3fb810d192a033c27087f712d6043431e80cf054e2d8c8068de0854f1fdc4b58c87019e43bc3fb896b20b6325469f879f06ca0a9c166831f0c7a1f8c7f282b104960f7c00984cf0432297c4578c65201a2bcc5978a670a5e16a40ee8b1d03b61902267c7f70f3e0d94067892b14f10b363fb896b2225043608687f70f3e34fc166836b0d9e251c47d42cd821a1fdc69f897112d6))) (q (q (ReplayFast.packedGroup 6 0xb2604a8a050132026c3d98a450fe61f343768971129237ac164877314710b263f986c705b60b242ac8e1b08b526ce4ff8dee933301241b481c31cde421c0d181a10e5e0b545bf497f83e2283430a897e93070da4505423d8c2a08f24bfd11b18fa47fa4bcd159218125de3d58a4087ef2f3452041f183e2285430a8095140a0fdc51085b50b4e280450e83570c8236241ef8c7b23fd25c630a879687ef0fdc04a8a0512df0d5c08f49058f6e267a0f8c095140a0d444bc8a29120a25bc51085b50b4e16c45008a1d1432070c0248e6f127603540f8496f812a281489383f7940217041fb490587f21014482495f8f5a29024a3d0c7127f07d47bb492b928e280230ac61510fd1c1e2b08813210a10247f280110d12147c383490593be291230ac31f012a281430a8a15068a0cb419c8a01141a282408f8a210b4e287444ccd21111707d432046158c2a1bc64828a188c2b02545028615141a0c9c1998a09007a280230ac6151442025450286f1140201246bb46f18de2185618f8095140a16442da85a70b62280450e8a19007a01240e18e6f141204cc19380d5141a07c649f9357044a07c40388cc506f73a6c47141f185aa4d0204ac37b147a025419e833106860d1c5048a0d142a28040f88a210b4e16c42d6892b143a28645148615102d0a8e6e58fb683e30dec51e8095068e28041a18a150662283419e8a09063e07c43eb82331b8e226403481d5142225fc97e409583e20a8c04a928e854707c4039807500a201dc027805313360dec51e8a39047b1cf411ccfe71dfd025611c8a09012a340c514409586f628f4445837b147a08e4504809518f6260a04ac07300ea014403b804f00a6266c04c809506f628f411e8219141a0a8c0ee89b292270f24925423986f628f411982e704722524632895f1226201c43f491383e20dec51e896f0f662844489920892df07c481789de84730dec79d41f186f628f44b78a1506861e5c4b8837b147a25bc50a8343148a07c451c8239148208cc4a4894d18ca20d44af871b1a9a0e4c9ea497186f628f452281f1147208e452087ef1a064594904496f8472288c52049478b6a1bc62e0897687ef15ac50e423986f628f40f88a39148a08e43cb831f06620d0c1a38a0d142a28043fe897919de28a47f281c320f108e6522837b147a026404a894918ca0fdc50486f106620d0c1a38a0d142a280462990e101fa083c51082390b4e077445c8a1c8de30fdc504894d106a252463281f114722914039807500a201dc027805313360dec51e8099012a025c11e820f043228348708a1527aa10d41c9839b07be284418a831d19360d340498a01224a171c51443f7929a20d44a48c6503e228e4522837b147a026404a833d0f5a266411e8a11141a083c207831d134628543fe8d651fe107c6522807300ea014403b804f00a6266c1bd8a3d0132026c4a38a4103e2282419e89710f5a1bc43cb820f0432284451a8949141a103c6f587710ee60c7439a86ed0dca1b8c033826b0a7a3f3a0f8c37b147a251c5208a4505ce07c450a83f710ff25e451443f78eca0dec51e82330ffe0fdc1988347141a0a3450043f786f628f4039807500a201dc02780531336026404a86f10f2e28d44a484bd18ca26ea0f8c37b147a251c520807300ea014403b804f00a6266c04c8095012e026c1a1879712de25244a68deb18ca20d46fc823d27aa10d437b821304320e6c0f883f710fe21da4a3ca4506f628f404d89cb0fe2288c50a83431be2251c4a483931bd637ec3e64a2380a2014c039807500ee013c4e58def0052287e3da899e939728a41bd8979147926ce17c834d25e90dee1bd8a19139628744d98a45003e16dc51449ff8f7228424f1c0891d7926ce4e5800d1365272e4f189cb145127be512801f1309278e1bd8a190b563da2261c5bb14390dee4ba8a4106f629143f680cf1bde272c51480451472026404b809b13c61cd40098bb10c5e27bc50e85ed09861bb47748c010dc527be4ba8a4106f629144f18735175a0f7c00987ed013201dc03a807300a6013c0288f210ec60b74408879f132e28545048393063e46ea4f1c97514820dec52287ed00e601d40288077009e014c4cd8045147208cc77f8937111235f47908d87141a3b645008c95120629c44af437b939625d4520804504661f5c4f18a2d04220dec00949e380e601d40288077009e014c4cd89751482011451c873d1dfe24dc4448df704661a3c4f18a0912be1ecc6ce833514221bb472f8a1493c702244efc7b31421272e00f8a45098a26ca4bac9750f4e29124ddc23d043228324bac7d712e926ce3d88a2493470e9c9ea499980e601d40288077009e014c4cd8099012a0c8c60f49858f622912378c09901361bc4406498387260f249ea8a1492ff0c7c1a182f90792285230ad17b0c2a0c024bcc5b90b5a25de7b48a1c92df25bc3cb49758f5637ba406c80d0f2d25c604c8095067a3e8249cc9390cf925be61982a2929f200c80649478f2e31f49ea493f80363ddc2b78a210b4e2872495c5b50b4e287406b8a00920b16f42d883b7143923e62398d2a8fd31eec87e87e9163e044c9bc47e98f76398a0a5c2d500e1044e0a581130fd23cba0a5c8f90f3e1fa458f8b0b02260dbc0a548f98fd2003478188f88fd323e426287e891fb07dc32048f991fa044c79c90fd0ada) (ReplayFast.packedGroup 6 0x163c0918f3287ef1bb41fb8ea513f10fde37689e50dee1a744f8874d0ac61fec3c4423180121a3c248823086cb13144fa856d0b4e27521a7c33913810b463d389fc8593011411ec7a713f108e601b8039272d002600482d1138208e44fa823d13c2007c4fe87a713f2253c009423d807200dc359892310aa08e44fa80350b2e18c426289dc801308e44fa86bd001208f44f04009847227d435e89d10d6e27c435f8037006a00e400f80090e7a1ad449188550b4a27542b682c885a308e44fa8037006a00e4359891d124624946468855111a08ec364823d13c2007c4fe84c50593277431c8596847b16ac4e8423b847627c44f28037006626f48ee8f911b3a0cec4e686f713720e1c4fc423b93ca00dc01986c5137a47747c8833b139a203c79e42398b2200dc01a80390f2a09044ee823b138216c42d385ad0b6a27444ea89e1137208e43598923104a21544a485970c5e18e44fe823d0ac61b1c8ed8f00847b1e543668db1139a070c3ff836913321cbc16a86708473169c4ea85b113a208ec4e086b90d8208e411e423b8f2a00dc01a80390b62169c2d685b513a227544f089b904761acc491882510aa25242cb862f11321b344de856323b637c44e6423b8b4e27542da89b90b5a27842d889d10d82124411c823a847b08f436085b113a108f64f88795137a1b4c19e84910b5a16d44f089b909121aa401c8eed13da33946d6423b81ae163c3548375221108e60ee82390c8a270211cc9bd006e00cc19e8ce6846316444f28f330d461a9c118864113aa168c2d389e113ea007c8d58e72846307744f281fd03ee27044de804b046219944fa4231806e00cc01c85a70b5a0cf44ea89e104761224442872b1dda30544f88dad13d907c620387fd0c1d02b61a780ad001d026675a8b0e812f053404ac9fb147d01de3d586ad166d01d6209838b0712393c09f8ba90f9a1fc43f682650fa633dc7bb8b7a80e7022c046863d0841014e38588090f9a01141dc8ad90eca2f1c3dc804e80a31b1c836404f9676011459e4031809e25dc018804f944a15b40284031809e28840188a3d00e628043d88a45003e014a039c985006228f404a8a050fda4122029c5af145101460278a1d144201442d18a2880a300c451e800d13dd013e039807500a201dc0278053006228f404a8a05012e026450a81f106ca0dbc1ac8a09140228344ba8a410ad6287400680c3144a17642618a111452133c50f41f18ad607c45148a1d046216dc50c4231806228f404a87a3140907c60f88031147a007c40185f683e300c43cf8a3c813300c451e8095140a0dac04c8df3148902669478095140a00c451e836b188900c611e820f0c2a0144029807300ea01dc02787971292209404c899f0062350c51840318c2a1e5c0188a39013241944a68835046228544bf83df047a18549ea839303e22ee41c44231948a0144029807300ea01dc027823d041e18543fe83ff1336368c46a40998c2a1e5c4a08bb5047a083c0f88a0d0132284486e89b28133026450a8031147237d4522928f01370ee466a40998c2a08f410781f117721e5c4a6883512822ed45068d5327aa25fc508839307be0e22018c61500a2014c039807500ee013c01889970f2e25246f5809901361dcc37686ef146a08e439a823d03e20b42018c23d03e218540188a3904620b2451a8797129237ac77f873505a32ee437242c9806228e4039807500a201dc0278053133608f4107809901361cdc4b48bc284631bb40188a390c2a026404d880c806301dc03a807300a6013c02880310e121c6c1fb403190fe025450286bb047a07c40188231148900c60188a15012a281435d85db1fc62822118c7fb0f1617bc1184031812a281443f88130062291416886f0806321fc0188a1d012a281435d881305b632a4947871b17ae1df2018c87f012a281435d823d03e201dc03a807300a6013c02885bd0b822864500899b00620b222edc23d041e07c450685db07da194c464403185b600c401fc2b7007d17de9478a448bdf0754352423d847a1bc22edc1f1141a185404c809707da10d211ec23d146108e630a82388abf1bbc7f442d18d8e158c1688fe500621f2416d8753002206ec2ed903f0d1108f611e887f059328540f88a0d059229141f6897e85932854164855f1482201c03b807500e6014c0278051059a284432a89048abf185463d855e859b1fec3898e350ea60b322afc1f1141a185404c8097086a3adc1ef83ed142229143fd8e350bed0b2650a8615012a281404c809b1472157c2f78a410f2e25244a68deb106a1dcc4d186ed0dee0b2450445ef83e2283430a8099013625fc3cb83e107da25245088a451bd61fc43b8873512d5157e2af8a41147228540f88a0d0c2a026404d897f0f2e0f7c1f08949129a28446f588350ee21dcc9ea87370dda0e4c51a838904ca482467b87d28abf28e450a81f1141a18543ca809901361eec40e897f0f2e0f7c1f68949148a37ac91387e4847b185404c8097013608f4508855f14721e5c4a4894b1bd6242c3b887350e7a29146f783ff0fca1fac3f987ff0c5e290451485ef0ce5157e04a8a051256156616d8982847b08f44af42c9945a1b047f1423d847a0b245eb83cd0ab108f640487f3147208f45224559812a28142ac8a390d8e0b6c626855e8ab318543cb89491bd63bfc39e87b91bdd)) (q (ReplayFast.packedGroup 6 0xb2201bc2c90ae60f24164856b061a0b341e482c9007a0d7c3ca8ce905f2048c08c80370962336475c853709ae1a7c3664037859a0d7c674811907920be40db81bd007a0b242b5823b006e19842d082f7093e12bc22280cb03ae418c2978796859b0b3401e835f09161f0c1a782c90ad608ec27c42cd807a0b242b5823b07920d7c3ca87d319d20be406986250a2e146c28882cd252613e2166c4b109aa1674366423b87920d7c11d42c9807a0d7c16480cf059a0f141e4803904771fcc18682f70f9a06f411d43c585920b341e28b7c812b025434d43c5819e0d7c0e187ff012e0ecc35542cd819e0d7c06b8c7905fa20dc674917b091a163c81f85111f0a028a164c2cd0ada0b221a7c3c9078e4fe2164c2c916f90c3640483c705ed0c2e4a28cea859b0b2416683c5106e2df2166c2c916fa1e5406b8c79059a473416f848d0b1e147c288934d250d0b4e3dc8adc859b0d7c3ca80d718f220dc17e8ce9239a1bf416f848d0b1e303c94342c9807243f40e182cd0ada0b248bd87050f02390a166c35f0f2a190c3238011059a0c2c233802916f21ecc56d83b307f61132166c1c30ac60b4c7db42a385a22b0201bc03706620a8c1668ab5106e19e2185c7a70fd10b463d58ab3019e410a166c03706620f24560803d07661eb428042c98aba181434242a3806e0cc401c8ac1208600dc19880391582033c486423b88be0a3c7fd42398c563fea01bc03d006e29d42d38a770b7229ec0e1823b054608e454442a983860d7c343860f0faa19242ae801122f634a2151c7ff0c961a1a11dc03d006e29d42dc8a7b0072070c2d38a7706be08c411d8a89019e308c3ff862b0aba45ec7fd423b807a00dc53a85b914f608e601c92068463158c8ed82d3026b19244674039838600f41af880b0546122a01bc03d06be035c63c8ce914de1eb45434035970e0042004c00913d100ce3f287e324d2291a004c009046200dc01990e3123a2494646888d0072279401a8135137a08ec7c891dd0676273477189b8826b438c49288b3001204d418f8359145504d600482310f3d00d60048231138236fc00489c121c6249411889bd006a32544e240358462002466989b9116600dc01a813480732494459888d001208c401b80330f361e7c35b86bf063e27c44de8a2b11620d544e6400993ea08e44fe82a9001200e20caccb1148d002600489d904620b244f680cf0f6a277201cc039137227d411c89fd019e277400489d9139a130c1968339138a2704639840f0f72272201cc9f50b8e278400489d913ea08e44fe82a9224a27d411c89fd0552033c4ee800913b20f7c01c89c5082e1054523801117f6176201cc9f50072171c4f04039806a27d4118823913fa0aa40ca8037061622bc412800913b200e432582cd13921eb44fc8d2521150b263a682d0832b043c199833f068a0d1c4e289c1139a26f484b8194855308e44fe800913b20b2415489b9274227343cb83330b8e27146ca89e0855308e44fe82c90012276415489bd0f2e0cf41a183311382273485d89c485530aa44e880370072370c00489d9061a25bc4e2430d8f2e446c19389cd007a2702154c23913fa08c400489d90b8627848e189c507ee27c400489d9047227f4118803700720cb44e682a91b5a1ad44f6873505a32e8470d87e4855308e44fe82310012276401b8035124a22cc18683df0b8624444f0423d87663fc48c18a46847300dc01a82a9138a08f44f882390bee2494193832d06620ccc45989c1139a26f44dc8db3007a27244e88c790b7a275211ec2a9138a08f44dc833307ed08f615489c5047a27841fb8327065a0cc44e089cd137a00f42ed423d855227141188037006a08f445789491b6627243cb831f064e0cb419889c1139a26f41d98c508553002415489d10b7a0edc4ea42a985a200244ec83f70c2a0c7c00489d901fa08c466d82a903721934098868b09961682154c00913b203f41188011069e31cc2bb91bd0552149a1a7c401010627346e3834e8c1f193492742d1937200244ec85c10c1d08c611889f50012276416886148bb7170c4e842d18bb6202c3ff82d113f1176e4e6823113ea18e44e2832d0bb518e600489d9139a08c44fa80370072388418f8345068626e408f89bc8c2b27842dc860f8ad627522fbc03700721cf47a787968bdf22cc4a6911a8bb708c4261c9f507ef1e5c164c949047b209487142318012276401b80330462279411e89fd07ee0b244f887a7193e27e449288051006223445989cd13c247744b289bd138a15ac1ac89d50f4616dc4e842c9847a0b221fbc3f713810b2616489fc87ef08f44fe87a713f202241fb4365975e09b47504231846227f411ec0cf0fda17644ee4231847a0d944e08231137a00dc0198039008a20144f889cd0e7a0cd435a8c0511610d961b289f90fda02244fe83f78f6627221b2c231137a00dc01987a713fa1fd43fc89f1139a0d944dc83411162221460a90e286cb007c4f0800913b243644e8856b0b6e2752118c00913b210ec4fc82d10012276421d89f9019e1eac4ee400986ca277401b8035007200244fa823111ea165a118c6390c62044c00f89e080130d944ee80090b2200d401c8bc113aa16c42d685b513a227844dc90e3123a248c64688550b2e18bc31c89fd046227941fb869308e6130c2ecc7ab13f1130e3f886170d0e) (ReplayFast.packedGroup 6 0x2ccc0128a9707361a740e5439b84220e6c08942238b6e2c3a012c2110226007c5998025161e43cc1118de51df9088e00982e704460f5426d8afa87ab0844089802507372c3c00f825d8b6e2cca111c2110226007c5998025161e1af477e402580260974012822284bb1afc1ea88fd0d49088e52c80330422044c3fa801f1666012c21f86ba804b004c019821102261fb404a82e70fea2cec00f8b33084a356c53c82230d7a2cdc1ea802515f62acc2d984e6844719041ea8fb0813f027c703856b0201009601280b6842343ec4f180330fae0974111843b0ad6084212ecb370fae00cc4018b21152e2ccc0228795009e1cf412e8a79058e114c2848ab315f6084404f85f484bb00cc4018b21166616bc6ad8a58806711443ca803304ba2cfa019c8190066004a195c02b1c6220843f141af8656454c0d788c484d3103c3f285451ba6456c0d1819f192d00ce00f8b3308a22b9459b826900662f6470e8be914f22c841cd844720221f8439a874d0346067c59d8c67192e0b1c7e585090d7a2bea1cdcd31199e107a019c269166e007c599845115ca021c59f8ab30de200cc7908ba10eb21d3457d8569167600ac1cd85c51d9e2964a0b8a788de32c8400f8b331e4216ac57d44478fca111c371445188a2007c5998f2115f6004c13985ab1641096e139801f080a096a228c6f11e423b342288a7914b22cdc7d28ab30f2a2bec38284950e1315ac59046f18f2a044c3788a91167d1c1659e8ecd15f634dc58746f182d218b659e801305c2397c31683f915660f7c3768089152e021c8ab8b35053642e212ecb3d00261b7c599825d15661bc44198b0f0b7623fa378cb3d0dbe09745598b3300263af40898e1d16423b642d78a5881032b941ca8a79010222ea20fcbe90fc6107c3f346df8026007c00a88ee84bb2cf40098945152e2b94190804f131e2ccc04386df166a1dd4419829b14f207a4163825d07260e8c1d287cd0dda1a544878919191a2ed441a89351a46227c22f8df884bb0b1c0f4825d0226156c59b46df967a004c0438b3516662b944a28a97009e3af40898b370ab629e4103d04917d6081a35dc5c515f50ea63e587cd02f638dc1e98ee9050e15bc3fb40879c76021a0f7d0fd012a028c59f8ae50eca004435d8ab30f2a0cb440e879715660cb42918b3f128625044a68c8f176a20d418383a901c62cdc0f7856b19b6332c362c5bd15f519964a688351f0e1d9c0af41ef95660cb4182821f043a0c1c59f8a790d1e2c8463b80ed07ee169c43c8ccb03de19948588a968d771d5c1b887e312d62c8429e8fd30dc609a42d68b3c8d731ae45b480cf1c1d1ae63f987cf121205bc73584d1819e134459e46b7a1d62f7c48446b587e6220411046ab97ae41da353d1991f9915060d28540883f107c3ab86608d3f08645f8907d07be2f9c089469d86ce19e234dc7350e7a2eb4089441f9d1a107a276c6ef15d1071e4028ecd038d0a3e2768640838f071c657828f19ed1a060fa92e88cf3035c8c686408ce3163c67b920d0c8104be06b8363009244ac097466581ae0d8c10182fc8cc3105447b465d98621f3430f8bd682fb03540be4653952e418c56644018696169c2e08b29023e29821b9c08f06a2100465c424596d22a7c1938aba825b04b4095824506e519365bb88d516c9191e3a08eae8c8b422c8b881438eb21d5c0a14643841e08e49f080a48c632d2c59692290c62033c59e41419d7e2a140a08abe8c7335b426186ac8c5716bc5a14615874a1a02043ceeb0d7e021a307c61f19ee2f5c39387cc8c0b1ec4089423b87fa08ea300c3c504750ec67ef8696806300c436f42b180620ec2004c00900620ac213cc03104f10e5e01883968bef00c450745db806200247c940038062000a2ecc03100121d2a2cec00900622efa2ccc03110f5086e018821a8aef00c4454454d806224b229dc0311f6914be00480311825149e004909a805b00c4004802c8a3f00c4300451b80620024a004517806200246ec450180620024429418d806200240c644cb806200247bc44c3806225b2233c009006226a222fc0091d650eb600483ac888b002441343fd8012207a1fbc00900622e7a1f9c0090062213a1e2c0310012212a1a7c009006220aa03ec009006201f2186c03110510b36018884680bb00c402e42c98062210a154c031179508ee018883e847300c45d14231a0c2144436b40d18632034418a41f18fca0e440dbc19f2021069e5da8c2e82370efc7f982f6812f1bac29e8f7c807b2dbc5b08a8516ee2afc39e821907e6360201cc0cf07921fcc2a64037859215cc1af82c9006e046c01c8097076600f208dc1c304623eda01ec53b0072070c2b5803d06be08e41544097806e00e404b4037806e08ec08d83b30129046e1a7806d047600dc164856b007a0d7c7bb857505f20bec0fe81d703e2046c0db82cd0ae212c41c7801124fe101c3f587591bc1046e0eb806f00da0f1408d840901f60ff400b81a682371e5401a86cd0236386c1868454823712c466c811b143500d63fe8b0100690f160eb806d07ed07c67bb81d7078a07c41fbc3f707fa49fa1fbc571071e49fa0f8c65b148e19740f882d70fb6249c05143c58b323ddc2ba8795036e048c2b88a1b071e49fc52381f10d990d3e164835f1eee0be40fc91cc861b423c3f542cd8b42046417d423b8ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce41c988c281332ccc53c8025167a0d0c59d8797129237ac59a8b3f0dee1eb46af8acd0e6a02164b590fc8103009459e804f8b722c3a01cc42505ce0f7c6c890db07ce194c1a683bf098100ce37793af166d00960098157167600cc53c803915ca0b1c027801f1666021459f87ed004a2cd404c82dd1066204454b802b072607a419a808122ea29641f08ed9156502660ab8b3b006629e401c8ae5058e013c00f8b33010a2cfc3f680990f9e0bdc0bc810d152e022429982fb00562acc1b383e114b23dbc46488ad20cd04360428b3f009e1fb404c87cf003e0bdc0b781550f9a1bb45878157167600cc53c803915ca0b1c0128b35131e07a419a80ad072a0e8c0158c9b156604346fb888911423c1c7938ee1056104360428b3f009e1fb404c87cf003e0bdc0b7803915ca009459a815716762ccc0198a79058e1f3437681e9066a02b41ca802b19362acc1d18155131e232449b8d231abe37e422f8741166d02b641788c9126e369a04cc39302ae2cec0198a7900722b94163804f010a2cfc3f68025166e026454b808919a600ac4df8ab31c3a376c0564099804a2cd40278085167e1fb400f8b370726055c59d803915ca00cc53c81e9021a2acc76c8098821b0cd41638c0722ea0f7c34d4039809e021459f801f166600e43b182730be500e60198a79004a2cd40278157010a2cfc01c8a9703d2007c3f68b3b1672373c4878919182a229c086838714b20cec17483930f9a1f3c241835515664a4459b410d809e021459f87ed02ae007c012810d07261f3420e82f6821b009459a8157167600cc0278085167e00e454b8a791672373c48c88a703d21fb417483231e7e2aca01cc01f1902071c0868038810b013c3dd808502922a5c0db809482931eec04a8013009e02140a987f902ae2cec0198a79004a2cd41be8b3704b6119c5594085809e004c0ab801f0f762cec599803314f2009457282c7012a052452c808517f2271c7b78a9707260f7c1c583891c9e3e9c17f88750db502160a48a59009e007c5998a1302ae2cec0198a7915ca013c00f8b33004a2cd437b88cb1bd637e46af8735119237dc7f08a97118e317c3dd80950026021433587c082930674464803314f22b940ab8b3b004a2cd437b804f003e067449b8df916660b1c103866f0f7e357c39a81490f760254009843307be3694320419d8292055c59d8025166a1bdc0198a791bee3f8434a8a9703ba0d9c5c741498f7602540ab8b3b006629e40098025166a1bdc027801f0a2a081c0ce8fe10e6a1d643ab8a97054e0524008874515650676027801f0f7614540ce82078f76025457281571676009459a86f7009e007c599803314f2263c4ab80650f822a5c1c9836705f22cdc7d385271faa2aca0cec04f003e1eec04a801302ae2cec0128b350dee2ccc0198a791bee3f8434a8a9703ba0d9c82f82f900da17cc1b28f76810b15bc1c9869503ba0bfc06c808511f6067472741b786c21fe400f8c551fe208f40db8d1282af004c0198a79040e2a5c0ab8ae5066a009459a81e9008a2cfc02787f50e9a1f943d6802b081e2acc858889d166e2ed434f4157808a2cfc0278211167237d40ab4211840e2a5c0198a790422296419d8025166a07a40228b3f009e1fd485a890f123230544538c1b00560cac6898269166e1cd46c38ab284233f1c0274207808a025410386c315f62cdc02787f5006629e41be8e350656291c1348b21156612546698a58840f313c027410186aa32741fc8939235d013e02780c1166501ce17d82f91f4e0e3c03986db02d615c40a780ca8183044c00990fd099e3af2027c113006629e40128b350f2a0304587801321fa3af48ab804f008a02245728a97166e4d3c39e8ab31fba1bb423a40c182261e5413a804f00660304559866714f23af40808ae5269e2cda086c045100a0d841e4848b21d605d417b41018f2a201431640c18afe39cc87c80c115f643cc089803306b605a43d784d3167103062bf8667006612e42dd8a59070e0402019c033021a46ac5998207166603045878afb235a43ca103c0c1044504360608b0f0d920842019c0c10066043428a40c181822964824820707362cca103c0c114b20dbc20f83d4839720f41f940c1818215ac2d78b2081832ccc00f81130182200c2c140c1803e044c3d386df167d00ce0e58b0f04ba2a5c0198beb20922bec52c80c116762cdc1038b33003e15ac089879f16421cf41b58359197e2acc6c88952840f00cc10340c19c5600ce06080450fea00ca060c1cb161e030459f88030ad62ccc59085af14b20dbc2d583d481832cdc59d8025166a1bdc12e8a9703962c3c4c787a70226007c3fc8b3315ca0e9c032895712b2256c6fb88a11afa37ac41a901318ea1a4c32381e308762bec1ea91ad22de0c7c52c8ab3215e3efc71f80c10bb60fac7cc83f688771e9c089801f1666107e2d5870887ab1e8c57d425d83962c3c2b58dbf04ba0e6e00f8803006509765908c41097e2bea0e5c1cb14b246b4108cafb04ba072c52c821110064122108c01f0065072e2df85bb15f62ccc364801f235600ce2c18112804b00cc0128ae5100a1fe487e402580660844089801f0fea009454b81cb15f61af486c839b00960f5424884c687ab0844089801f1666009454b81cb15f6436457b439b804a2a5c0e58c4115f5072e1088113003e) (q (ReplayFast.packedGroup 6 0x1da145c94d106a25045da83eb030610c20c2c42f030a10da142ccc10ed90a0e3dd90fd1d321fec3a680848503009459e82758b822c3a0b0c3ab02c109ce154931884d3070c1a683b307f21164409828284bb0cb44a18c8f05d6253441a8941176a406c9f18e3f0592029c42e425b9c76004a100d1591eaa08049c6424b86d231ba117c26d1c9e0b8c36b42118422044a116c0a7060d088e00886491c29086e0dc80f9026108463d8802482b308b4117824b056e369209dc0a902b204ea0f8c57f03cf00341084101898a0ee408041df803e131406041cb89461a5a0d7c0e1071505c611293e081ef057c02ec04700ba23b206ec0dd1ef902c673d801f169a097407b8171165e02c46f2938e8163033c00f825d01ee05c4058939121b2004c230842c82e315ac12e8171235a06ba0b8c0f704ba02c406781af21b2004c0b8842c835f2c7400f92a481ef09748b180b104ba007c07b81af14ce46b43cd87a10ff20d9c0f341af835e15ac12d41af803e153c5a640f78162007c5a680f7165e43549c740f78162007c3d0835b035d02de48e89350d5a35b47cc83ad11b502c6009801f03e24e44067802503e22cbc00f80f704ba1b2454380b1158202dc57983290d862dc41638b6304321af45ac8b4d1356079c111873f0e82072c35984a7043623244628889208e26d40ee81df107220ec17e83ad078a02e407481391089086e12e8b630d862dc400f8b4d0d7a1b2454380b1158202dc57981f103ce09a410d80f719120f7c6d289db01ae474a0e5c329124a223441a89b51a46072a111c329058e361c4928d7d111a20d449b89b51912348c111426983e22cbc00f825d0d922a1c3618b71016e2bcc16380b115822d8c5a687350eb21d5c6c38011124a35f40bf888d106a24dc4da8c8904471dc441c83e90a960f120f8c0f704ba1b2454386c316e202dc57982c701622b045b186bd16b2007c5a680cf03ce086c2b581f10a2a2c7439a8d87209a301c48e869103ba23c42fc421b95822bcc194821900564e247f641f1819e3ddc00d826d1b4a2f6c7be86e5049613a4792925903b5079e5438ac115e60ca45b882c716c608645ac8b4d13562a944d08de3180e411c1be81e70e7e221c4428c65244632346478c15176a232c6ce909305da1acc1848d230df20e9423180a7043506be5a68a670b7615ac58e40f784ba1b2454380b1158202dc57983290d862dc41638b6304321af45ac801f169a1e6407b81f119a6299c1c682690eb206bc523822284d32bcc3f2837107be19ec7f641f1950e2dc457982c715822d8c55289a11bc6301c39a837081ef1e6412e86c9150e02c456080b715e61b0c5b186bd16b22dc400f939106ce156c55240b7803e2d341398b2f1be60db49c740b19206004c12e80b1019e03dc3cc86c90d7a1b0c00f828103e2025400f8281019e103c6f6822b1bb62f7489a80b702da195a0f8c0cf04d2352417e81f102ee103c6f68c67045619f489a42699f4e090c7e687dd0dd61b942898d8a8487075411541f1819e352417e817723e63a841ec90570eae0a1c6ee86e88163004c07b879904ba07c47bb85750ad602c43ed87dd0eae1a9c18b40b18d921af4361801f0aca02c47d381f90dd6452c37241f184ba1b0c5b88b630d921af425c801f169a07c439a873f0e82090c56d840f1b4a3dda121caf3150e2a9419a8b5913420b1c1be839513ae19fc4518c8f07ca319446383c5047e3bc47bf41f195e609743648a87154a0cd435e8b59134203dc3cc86c316e20b1c5b1801f169a26ac12186fb03e200ac33f839513ae0f941f188a3191e37ac4638771086e06c422f41f1858e134c6f6804b041e411c44388851112323460a89370d2e1ac473b877081ef03dc70e801281ef097436186c9003e09a456d840f1a621f9480f81f10a8a1b7413680f7208109a606787b900490976584801f169a09742db8b1c84bb15ac584801f2465096e00f89d284a705b433e423d8d5e434c7ef423b817e031411d422387be1f9a108c7ab0049081e2048b7e807b00f456c41c78ec622d47699157188e15b40e3922519ee099441190b708820a1467441c79da61c445d487171d5a036467e844101223e9c8314199916a455c2b58e2682471f1430b8177052a01c468085190d0606642b786410246467c84480da82471a0c0bb807102460dea0b5c16b0292185c3e941b796b62db46978b7282d70524860856d076e190427c85b5029243045d480d502d629a470f93dc835719c405c85890d521f4c0ee839327821e5a0cec61f19ee18348ac913704c1033619e80cc82af12dc4f941498f2a2dec2b681490b5a197a0a9c79717ca1a620a4c795076e2dea066c1e9189502660248357013201c41fa8485029208945c080cc8293094c1458254813312342a984de81030d5c49d407398e60d346e382f9118207f40394039966a2c3c01c8ae501022cfc04c90fd1676009459e8a79051a2acc01b833115f606ac3cb4099804a2cf458785b9166502061af83c909160f1c0e182f680732cec53c8025167a2cd458782c706861e5c4a18949129a32346f5883501022ccc04c8039168204341c983cf20761bb46d3410d9666263c3e787cd118633d43768b3905260a246af8df91a2e1bd439d90b70e6a011c566896711d20e5c4e78ab2807329e40128b3d06860b1c01c87af085e) (ReplayFast.packedGroup 6 0x29641a2833302c22b9208fc069004a2cf408f8ab3065a0bf457241658b622bea08fc025167a0c7c03480bb02ca047c1284165804a2cf453c834706860cc452c8ae504d22aca09ec56b029101a618f8025167a2a5c19c833d064e2b9453c8ab300d227ec1fc8d890c8101a60128b3d067e29641938ab306722b9418f813d00d227da0b0c32b156504f61688b0e81d71b0488e407781d6130a032c025167a0cb44c786f701ca2cdc0328797122a37ac4128007043a250c4a086930d2a35b43598c5f176a078418283eb0012234c09e9029051a141403b857f0976120209ec3ab084e0aa427f877280ef1bdc0128b3d01ca37ac3b687351bf229e43b989150d2a24c403b8a9703ba1a4c3d38b41084a1eec3b2813d12822ed43d68acd02c22acc1968309060a109c1468d210ad631da0b0c34b00ce103c59181810fc904f60128b3d2742160452c8d21161d03960128b3d129237c412d8a7880ef1bdc19c81e31aa101960128b3d0dee446c4a18c8d166e1a544a48deb104a3e6412f8941176a317c1968303131e05846fc8773058a01dc282902900ca109c54b81ed027a0c1c43b8a5901ca0f1203bc6f72236250c64686951292097c4128deb18be0cb40d987bf051601dc0b28baa83671bdc8148065075616620b0c025167a1bdc88d8943191a2cdc34a89491bd620947cc869304be25045da8c5f065a263c27f816120521c0c03283ab0b320aa45f883eb07ed058637b8025167a446c4a18c8d166e1a4c27f86951292097c4a68835104a37ac19687bf051601dc43c888f02ca08f414687690afe10dc0b0866f0bfd059688d89491bd61bdc4128f9912822ed44a18c8d065a404c3708165099506067f2881c827b07740128425072609fc58788991b3d03c62a8803681770094054cb3d166616b42dc83b7161d029e1c48391078619f2040c2b3056e3c8c1c48253063901f63f886190165013e1be842500fa436c5a083e115660cec3d68b3f004a2cf419c8395129a20d407890650c32013c21b82c714f22ccc0128b3d0292171c4b78a58809f01f40128b3d0676250c64787ad167e0df421290db16820f8455990650c322ccc68d81dd014e2bec04088bb1ea2124402740818676250c3d68b3f06fa109403e90db16820f8455990650c322ccc0d98a590352009459e8339072a323c17580b90101029e01285c3167901f60128b3d0676250c6478d1b03ba1eb459f8339072a0bac4a6883512822ed44a4882510b23234078837d203610c42178ee514f20b043db9065014e2cd49c687111ea21b0459b8afb00fa09641bf407d82ba0604054813d10d6219c03e80090941029e0d4815d072a263c0f180a703a60dfc0c080a9027a21a44358865088a0c342fb84770d25029e0128b3d01720ce44c78893112221c416685f70d2611dc23d844515f6029c05d8d3d14b2020455940f196760df4078433b804a36c459e42cb8f5a2cfa11ac61920c903c656687ad167e03c43d98b331682201c32a906481e30d640128b3d067216443cb8025167a2b341ca83390eca250c4a0894d191e1eb45da88351a360bac59f87b31e2e2d0419d8ab307c2354c69e901b085e3d6c11a82a1014e03c4165889b10c50d660128b3d0cce05221aac5a7161d0cee19a8025167a1fbc8108b331962291c2d68b20866b30b45fd866085070a0c4fd432b8f763a6425e90fc864700943cb8b3c85fb009459e85bd0b822bec01b8a5884ff0e4c0ee8025167a170452c827f25ba2aca13fc025167a170452c85bd15f60c0c01b8ae5223625246f58943191a263c1d585b904fe1bdc38082a911d20bf46af90231bf10bf61c981dd179229e2168c02504a22cf2151c0250b4e2cf212dc025167a1e5c88d831f06720d145598a9714b2226408f8b0f04a3169c590423f860605647cd86408427033c0f8c8bd1d3104a64d68b3e81930da4064812882b71ba43728e8d0a7e281a056c7f10c2e4092010c02103be2ad2010c021149a02b42b585af156102b65578021149a077c2dd8ab480430a8c05687ed00420e642b68024815b008400982d1158220cc010856d015a2ab47908ab719a62a2c8248a6d1d9a2aac3cd86c3157a077c554859b1a121bb41d440ad804241243cd82d11582011425c825b0d9d0086010879f155e07c456087ed05f9008655781f115820dbc17e87ed0042094455b4021955e07c456082fd0fda00341b68aab008a2af41b78a6d058e077c1b38a8b063e07a40108aa9072a02b43768d8280431a3c55781f115820bf43f6836f008a45b455781f11582011455e836f14da0d9c54581e905fa1fb400681df1a2a0db455582c7063e2ad4087897b09722ae4109815b0d2e168c48b8919191a2ac4479888d126a0dc42c2823f0e6a0314010876f1e1620ec37d82a882b707a4163847908fe0c8c44388c7047e008441c883d07fa188c05f88a3114a245480982c902b606c41d28166864711fc23c8c8d1892404c11d421383d2084c8238887191a323c6f3869485fb003474f42e389a233fc8a042b18826104400887530e162fec29e86e707021f32153cb011c6a15a208dd13d019e0eec1df8d4d05ee45f408d92eb06c63e9a149cfbb0f190a363de8025167a1e5c4a48deb0c8e253441a8825161e17f42fd898f09e20a2c03b82a921a60b1439f8437078a21cc2e081b480ef00241fb876d0a4a))) (q (q (ReplayFast.packedGroup 6 0x21459d80f10dda124459b806915ca4424494858f14f219040908a970cd2036477680a28243009459e804f1b622b344a48deb275e357c59c87350e7a15945a040f18922009459e806915ca048488489290b1e29e432080b906861aa40ee81fd152e36c40d5894301e22cfa090c4910d5207ec32040f1874e2572042c039161e018e0a881f0807300e41418b3f00c62d0401c902f1d79018e0948b21004a2cf40b280631566009459e806915ca0cb401c87fb1fca03c42b1832f14f22cdc10c812112822ed46a98acd205e0212090c025167a01a4572806302c1041e68181f080c700e43fd8fe501e23d2a01cc063020e2d047f2803901e204843f88b3f0f5a2b3431b80a282433d2c5a04063804a2cf40948b2102ca009459e806915ca2acc0838b410ca23f9459d8129164200e40908b3f0f5a2b340328b350b6a29641aa86410912099c0314121820e2d0401c80f10fe21f92083c025167a2cdc0948b210c5e2cec39e85b115f61f5c313806915ca00e407882a3161e19042b78e9b054a2acc08381d90f5e025c59c4107863a0c540d181071a2204841ab85371b5e1372048c34d18e21b6c04841298c962d0409490fa82d318f41298390825304a40348ae502d22a5c027902f159905a609488070c960c2c5a041298c962d04094816882c3446c5594129967601a43258b41026a00e40948ab302c20c74053826b1d2905861be8ae5004a2cf410782af166e194c39e8c6b1b6104a63258b4100d22b941f6862f0252069201cc62f00d22b940128b3d07be06cc10980391682081c559832d02c100e60128b3d04262cec0d983df0c961f7c20a841116422acc566803914f2078459a823d02c907860f082ca847b009459e806915ca2b340278a97065a2c840328797167e25045da8c9314b24fd435b90648073009459e806915ca2cec0278a97065a08cc3d68b3f03c21e5c4a0894d176a20d46498ef714b20e4c8608038842706cc1ef8025167a084c3ef8415156608f457d8563065e29e49798b36847b009459e82130c9616c45904213836601a45a08207083640bc87d4207881605a20d9c3df00d23f9409a8e2f164206cc59d902f21f906ce317820700d22b940128b3d06722a5c0d98354840f1d940128b3d168205863cb8129928230e437940f18a8a058439a80f102522d043258fe50eaa0acc3ac8b371672028c59d8025167a01a45728b2103c22cd437785b120962bec53c8207159a194c03e8339156634bc2af8c3708e6152424f877b2182185c75281230b1d081e0128b3d0dde412c53c898f009e2a5c8c98ab3065a446c61b855f128214942538bb50a2d07860348ae5208a25440e0ca97009e2b32094c1291d7906960128b3d00d2446c5724129a1f603c400a8e9481e301a45728025167a1f6c33a8b4119be43f467580f106860ce41a28a79152e4fbc52c40f18fb643f44038b4119d6337c2a287350c5e01a45728323128230e48838ab301021d82034c1e100d203c45a081a50252202c87d416185723d9a094c12901e20784034854502c2189c3b0416182c203c403481e1026a0ab422d8cdf077243f20b0c0f100d219dc66f80a121f903c603481e10ffe1f847f282ad0eb22ce4078845b0cee1f3c05140f18f522cfc1dc916880d303c454b8025167a05845a081c100d20c9c59f8dd1156507060b08b4103c2070459a8025167a03c454b812916762cdc3cb8949104a1ffc39a93211566309c8488207167e084c52a8ff120c9084e01491ca840f29e40128b3d0f2e250c6469013129237ac6478735084a263c37b8fa31d321dbc34984ff0eae1d6415e85770022081c1d78a58838305845a089ad04262cfa0b0c16121f506ee8e487f682c3202c0b0846d02d105860128b3d01e22a5c3d38b3f101606ec191833d067e29e452c81c302c21a1a0ddc7a7167e06ec0e08ba919d506ee37687a7167e202c0948b3b03c21cd44a48deb050a18745d48e948253078409481f10eee1de44098721189a2f5c30e81c108b61a240d2c2b9034a1514008412983e2009459e812915f6158c40981bb0faa296462382748377009459e812915f6204c0f0861719ea2c3c1e582d90b82169c52c8b2103860e7411e845a8253009459e8283167e09a409481bb004a12e43688283167e204c3e886ab0ac21e4c2258fae8377009459e81bb0a6a172452c41bb85062cfc409827f0fa20ee435582db03c20ae412c81bb04a210e438381a5084509fe0128b3d04d3185c2de8b0e8377078415c81bb0e9e00443a984f884b30a0c59f881320420fe4834425190261c3c3554129850604a211ec2b9026907c61418b3e83c3078459f880b03e212d427c41f183c200a459f41e18f7607c487e414b90162f5c57c84570382052a0b0c80b0c2e187467a861b079615ea08fc3fb1af503c607887bb21fa03c43d488bd167103c659f83c9023e2d0486080f0823f2cfc0148cea81e32c3c0128b3d0b7203c459940bb804a2cf418f80690176047c58781b315ca058453c83470662296455981c301ae19e445c8db920de0a44874804d22f6442471c81d38aba1f520b0c069023e2c3c0128b3d03a62acc199816083a701a408f8b0f03662b94320822521c22a420d9c025167a0d0c1a2818194f2058644c8a5881e3009459e85a70b7a17045908afb01e2296208fc7bb012a02ec0128b3d023e) (ReplayFast.packedGroup 6 0x77c04480450382003404b804500ca3ddc136909d10a208c404081a50ec1025e38c89eb041a3ddc2ba826d27c2393c4288fd5062612c42d08e8f012d07060ce81df053606940d141b58f6200920d9c089088506963f687750301068e0068210833b079c0584101900a04020c0c0450fda02ca0b4c52f064210dc50b83a30c0105960158ad88227044c5bb4161a5de1ba437284210a7e18f20a8c1e911be033417481630bed04b6266812a82533c2470b8bce82430d347848e171061046e639866101fa196c66c41118fde046a076c74d0fde0ac43f240bb90120ee41ff8c2d0fca404478887791d0102a61dc87f307fe3fc43f28bef202102861dc87f307fe02843e6918519ed028e3f98124810b1fcc30787f3237d00ce11c8308804b009401980a880e70ecc17f82fb06ba082201ac7fd006a291c3aa9006806b1ff4804803480d30f2466a40659eee018e1368f8c809f18840ce403997521f147414033804a2cf40348ae5010a00cc54b804f159a028c07683390f2e25045da8943191e1d9401c80731566018c52c80bb167e1ea485790b1167202e40ee80650fd6295407d81b9025a04369f08f7680cb00cc54b8073156601a45728025167a0ce4042879700721d94076804f159a25045da80a301762cfc0328b35074e253441a83df0822104c77b81ee817719148b8908b23960f7c5d98f5d0cb1018e0128b3d0b82018a039c0a300d22b94042806300662a5c0278acd01da1d942bf807d167e01cc4b7828114b1028e59b80ed01762d040518ab3004a2cf40348ae5010a018c0198a9706721e5c4a48825009e2b3401c873d022203f47bb8cdb0b42214424f8cc3063902ee03180250d8a2cf2051cb4100d2021418180a3166d00ce0128b3d00d22b9405d8a7906861e5c4a08bb500662acc59b810d168236445f8410d821a02ec0198025167a01a45728a79068602143cb8949104a2acc59b9291167205640768121167e01942c38b34821b00cc5598025167a018c0348ae5017629e41a180850f2e253441a89491bd6250c6468667159a337c3d689cf167e0e4c0864121804a2cf4031806915ca02ec53c8343010a1e5c4a68835129237ac4a18c8d0cce0efc086c7f1208a043459a4033817600cc59f8073804a2cf40348ae514f20d0c3cb87a916721eb45668949104a03b401c8b370f4e2d04033873514aa34747434033804a2cf4031806915ca02ec53c8343010a1e5c4a48deb01da15fc0198b4119be0efc0398121166a2cdc39e8d5f0dda32d430e8cf5040a1d72090cb37017629e40198cdf077e2d040128b3d00d22b941a180850f2e25246f5873d1abe1bb4377812116723e3431e4033804a2cf40348ae5017629e41a180850f2e25246f58619208a2ce40198b34817703b4031857f0252080c05d834b12de3cb205dc085166e02ec0949045168201a40514129966a04a456680bb0f662d043f889451bc104a605d8025167a01a45728063077e096c4a18c8d020e0be41b181108243021437686ef196a2ce408cc26519e9041e0ee81ff0d2a33d43768cb481772cdc0128b3d00d22b940428039167e02ec0838b3500ca1eb43d38ab3159a2d041a580671bda1cd49e84107804a2cf4031810715f61b0438e81118b822962083c025167a16f403140f18df234d2076c2d100c5021659d8085020e2a5a042c06915ca2cec0278acd010a40bc59f4063961e15ac5908025167a018c0b240ad9d4a430405680e7877e4192072c06d01aa125a06dc941176a19644a688351286323c1c9915908620bac14584fd02220574139408585062cea031cb0f00722cdc04280db00c62cea06dc025167a01a45728ab3065a1e5c4a08bb501462d0406d856b16420394566804f1926180c0c08a9681cb009459e806915ca0cb43cb87350e6e2ce42b58b210e821cfc4a688350072199c3f583df01ca03b407383c510e6422c59f80650cca2cd40da8929047e46c454b40e592822ed40128b3d00d2377c57240db804a2cf40348ae5065a1e5c4a48825186e361c24f8a790e122344254898f004a2cf40348ae5065a1e5c4a08bb516821c2428b8acd0b6a296402488e312f22cfc03289291669028e0128b3d15ca2acc196879712822ed461c8d910e7a0a9461b83070f0a16545904085966e2c3c04280f10232036c0518ea509f1036e0128b3d166a2cdc59d806915ca0c0c01c80db167e02ec37b80e50f4e24546f5882504be2d047cc87ad159a019c39a8a55209623540bf89310d69036e59b811902424424752864116821f4c3d98acd196a45641e1826d20c212345d7815b0a7e163c0ed88510ec2036c1068169126504860348ae500de01ac0908b3f04ee4fe495583c1038104860128b3d007202ec3d38b410f5a2b34033840f04ca1cd43ab8169057e235208cc11902421c6414a8289167e1e9c094412182322cd459d803902422cfc39987a7198a2d043d68acd00ce103c52a86dd03260e42090d1090dda009459e806915ca1c5c5d4861916821cf43208121209629e2090c025167a04842c7868108e61e0c54b41218eb605dc06c8e1f038104663768025167a2cec01c806915ca2ce4394841d0e6e185c090872d198a12342c7904b0c8229e41128fa9038a0d5c08c83188243396c27c40f1961e03c409087270e2a0a541448b3f16721ebc094cb410f5a3f545664121961e)) (q (ReplayFast.packedGroup 6 0x29e00586cc812f002c4b78dc8812b12c4330831c8113213425885750935020652387df089901de002874d0fde1c2c6ba8d4d010201dc5eb40818fde35d404080ed0e9a05ec1e982872215020638587ef0e9a1f348758f0900ef14443714043801645ac55f85e115e10016350800b008600943d5800500362dd42b78f7724ed001602190fd0102025452a8413000a44d47bb800b008600943d5809521fa020452a8413000a44d404440058086025487e808114aa066c070800b008643f40408757012a00943d58a55082600145ac83a120c22654727839316ea1aa40ee81d503fa0c743d240058182010c01287ab21fa02045b1809514aa104c0bf8735135601dc37686dd0712478c1c8819f01ba2b0409f80df0b422cbc07f80d3000a12a404b89431292323441286950d5e077432140778086025487e808114aa104c03b8e4f01be06ba03bc07701be03ca03bc00b018204ac05880f90726010c01287ab21fa02045b18b75012a2954209873500ee0ed41d98aa5117e23540ee820f27c204043f3844f00420e147e080e080ef002c05880f9008643f4040874d0d1e1b2c25c80c1004a1eac5b18b750bd2025452a841302fe1cd44d58af30f2e235461b8943129237ac41281011856029c33382e720ba13f403b85a1165d01de646821f043a049c03b84a9094e0d3c1e288d711da21dc023876d04fa17dc1d88137090202f40554101808643f40408eb10201029e0058393008600943d590fd01022d8c5ba874d01622a94416809514aa104c0538797129220944a18c8f01f21cd446a821f0d1e1b34365817f135630ac0a186391eee2cba0a1c0b91f7e299c0dc89888163002c02190fd01021d3434786cd012a295420980250f5604fc56090bf033602c209fc00b027e2dd2060c00b008600943d590fd01022d8c5ba809514aa104c0b680c10162066c0a140c18016010c01287ab01022dd439a849f018105b602190fd012a020452a8413004a1eac5b1849f0716066c0c980dd1582034c0058b75063e0cb4193833315e62a9453384590ffe20dc93c412b808643f404a808114aa104c06f812b1c9e06ba095c00b01be03cc0218095004a1eac87e808116c629542098b750256050e06e8ac1027f0cb41938af307662a92095c0df01e6010c04a80250f5643f40408b630eae295407c812b033e038409f90610376265428685a101a61354699412b8086025487e808114aa104c89a80a51eee03fe0058043004a1eac87e808116c62dd43a685e914aa05fc39a89ab165e339409340f38016010c04a80250f5643f40408b7514aa478c13680f301fe1cc2093cc270c7104060058043004a1eac87e808116ea2954328814881f3010c01287ab21fa02045b1809514aa104c56080dd0016010c87e80250f562b040408b7501f22952058c00b008600943d590fd01022dd404a8a5508260c7c0588ac1062e03e607c81030e6102c600580b116e9037e2ba800b008600943d58b750ade49da06ec00b0e6a2dd418b831d063e4f42069c043004a1eac04087350f2220944a48096818333943c840b1865a0c9c5798c551549025e00580250f563ee2040c0811eee002c02180250f560204044cb750c8249da043c32d176e446a040c043004a1eac04a90fd0aca2b046d2909d0742002c02190fd012a0ffc01287ab16ea2bcc19683df0dda2d6488d8943128232345da8695060a077410793e0808b002c96240438ada002c06785730f39010617281128057033c012402192e6295200ec0d30e71002e005802b0f2a1ecc00e8112803f08a409a401d819e009400587b90055004e0eb8bf2801b092416b400b8026002c093801f001a0302005c127001a00940588127001a009400586050fda0dc40a18eb10fcd002e093800d004a002c14d80810ee9002e0939365024e00340208e5f0112002c7338045003a008410887ed010e010c5708b130ab629d2021c045010e084400e8ff700423b2c2ad9288803b00749354041824e025c3ba829b0e22011404480dd13d62ea40ba800b02de00340208f77071e1b740d18d1300ea0f7c06f81790dda009401093650202351c02141018016008409380450112025c3ba80dd13d62ea47bb8711053605d40b7800d00820e3c36e81a31a264d941ef80df02f21bb401280b500872e6c0808ae9164a2a6c53e862b0642086452e8bf1115e04ac6328043116104060f28f9524a229d204bc127012d0376093800d0016006c136816d13d62ea47278e1f02de04fc3ba82e10fda040406e416d824e00341368025046202043e540a7a26a393c0b680a6824f15b4012812701621fb441941278ada0842080ca552039002e005856d004a0404058c7ab01610406108800b0fda20cc0c040a78cae08ba04fd3e111ca049c106400fa0ba2e72005c19d0026003c86a800b03be4852020c89705ed003e0e0800d001600946ed8041001e1e643ba809f081e181204fc31d188608ac5d4826b13610106006800b1bb6011402081c10d9e077c05a846f08d6029c04f835b22e61e6486b84d70eea02341cf40a7801a002c6ed80b5081a025c76c90d6813f070400680a7062a09ac1154097801a0094040c7ed0c09010600581df011207040068ddb010e0bc4388879918860c6405a847108d60102005c1df020202240e0800d0102027c00982f10d7a002a040c0130366) (ReplayFast.packedGroup 6 0x5040bc880b26160b541678cf5029505e60bc8cd0844f049c006822704a105e6093800d04a2089c109823f15821fcc09381a1123e0c7c0e1845907fe05e2113c5c3156906860028213077205e655487b90f660f720a5c227026a1a1a099c3cd01e900ee3da82a2801b04cc2b58127123e003401d8ab48267049c48f800d0291020e3d7821e807f156436382db007d00ee2dc824880331ed410f400d828201240938213063e070c01d8019026600342ae814b01062b0c3ff82d108b20b540bb83b507b5020e3eb81410426049c00c831f007600342ae814b19a1006648f803b001a0504109831f010600641224083923e084c16b8fe51e9100660e1801905aa33c44058cf50d19006622e880b19e1003618f81410092084c0e1813319da068484382df02f2308c26b8019048a192409a8cf101060b3c40591d5001905e60a08213063e15742ab80111c360b3c1228083001b095412685e519e2202c006401980920e0c26e84d702f21634360801919f10b7e0a08049063e084c0e18ced0342421c258859f0022020c70d82cf048a09542648cf110161a2a01dc91f0282084c16f839d007615042ac4303827e1f3a060c0c10d45007e18e85a1003e3dda17fc66122e1053e26e85431ff102be0a780ae85fb0a5465a42f7864a034a178c491020202f44c086a90302077481c42b38f6e0592131c7b50255002e0058dd48457033c08940c9890e03d40de80c8834700940d142298ad6067a0e6c12b00ce023a0dac3f9071244ec8c1845717ba0c3a0d1c29f00e1004e1c78e5d0025040e1df906318e21b6c17d82ff06963e9a07cc7cd0f960a7c5eb40918472044a047c7af022501b61df881680cf033c095404b80961bb41708dfd05e201fc0a4404b85ee0b84033841500da022c02582b320c64192025c6ed00da01fc0da84152326012c05387eb01220c742cf808e812308a47bb408f8bae068a045c08b011e1d64493406d882a464c045808f0dda37f43ac8e1d0c164cd432580f918864382033c2f705c2001452386ed002e019c3af806d00fe15ac0f8406d8a8603f42d04067948e1bb400b806720c9008657784ed15d9005e2b586191c3a291c6e8802b04c61d5c52a87dd1d0e1d1408183170696090c11580910036076437482b100da073400b802084c7291c3f580670cc23e347bb86e30dfa098c274807125d64aaa17bc19500090bc609581010dde02c204ec09d163102d606880b506310b861708a9901ba16b42dc83b715250b860159037000a1fc400a82e0832b1fbc0ca833485d33ddc0328e891c9d0b8e35186a90d82270a170c0cf153d0b7e48f853502810b5e0a087ff080e0b3c168c31f20e6247a165cb89024e0ca40c042b58ede140c3b841b59b8e0ad46394099951e084c761833f14a20b5c11e82131d862a3c19f8a51036a0c7c2c885b115be1b1c024803b0ac63fe42a184ad1d361c7c165809922124802165c59104cd0a6e0df829b0d0906d60da8adf151e0cfc761821314a225bc2d88ae2836b2a3c19f8a511d86084c11e831f059606d416882d792de2b8a168c049043600442c882df08e60b44248826685a30b5c1688af485af2bac5778ae91fca0b5c39a8757217a2bb216fc5910aae135c2a184ad1d360b5e1688af500ce09cc2aa42d18b221ec402a826685970b2c547833f14a23b0c024823d093e238c6368ac5000a25e457a82cd8f620152165c213151e0cfc5288ec312de099a02bc04909ae3ef42ae85570416456431e400380ae000a162cd031b99048e0918ea4857f1fcc32e40bb806a02ea035c06b1d250ae62e58624802f172c00b42b78b9615c20a7c5cb029d0ac62e584f6855f172c27d40258c260092156c5df004905160a280248557177401242a38c1a009214fc61100490a6e3048024852b181c012428d89e60092142c4f500490a0e2778024850315e401242798ae6009202ac56d0049000e02a82788003000400141238246430213fc353089108ee30d8d00812f025c0704023804608ea13ec80b1b95009e013859c84ef16e40b24129869a04a205dd02f017501f6817807c84eb1b0495e40eb86c603aa139c7f112a9051e0a3864084d31fbc81042679e82050a12dd24d02c9096683d80dc84a74fc409542518bd603ca124c5e701bd0916945811284834d9c0894227970a049a0f2c29f030106d61098ec3151e0cfc528822700920c7c8c59367062a0aac12a81e50369033e06787b5004908fe3dd8004847b08fc19c833f14a23b0c11e8212847f0524547834514963b0c4b78212847b25bc0a442398f5e04aa118c7b302c908be3d981128017002c171421f80160912109c00b125d050600581408423002c326420d801618c2103c00b0d7100f6005803c8407002c16f41fd8016375a0fdc00b1b1d07c60058dc883df002c26c41e780164c6a0f2c00b048107860058b8c83bf002c73641db80164e920ebc00b256d0706005936e8377002c7a241b38016389a0d7c00b244906960058f7a8347002c738419f8016279a0cec00b1db5064e00583788303002c542417580162d2a0b6c00b134d050e0058af0827f002c40d412b80162da2093c00b157d04060058b6e81ff002c5ba40f980162072079c00b160d03b60058b2c81c3002c5bd40df80162c6a06ec00b1545034e0058a648183002c36940bd80162d82058c00b16ad)))) (q (q (ReplayFast.packedGroup 6 0x1cb415881730d0e194452a898c811b185c00b8117218200ac04689eb01471ee40a6408d802e1fc430b8117011a028c63187251001028e32087f10c2e045c72d802b001e1cb4386841d0a3208ec34181b90c9e3f9415b8e891815023600b86170fe202348aa9064811b005c3f88617022e396c396841d027d005e00b808d001e003430b82cd154e020e05a86d5018e03fc9fc847309c1005e01d8199001e005c36a80830172028c55340b98c2e005c04187510e223d548ac864122ba124c0fb80c08107005c046810f001e0034333857f0f2e25044a68bb5106a0b345538af5158602e46dd8add0cb20e5468f882d02ba091c42d80828173185c07293f917520e4c41680b90b1e1904768906081af0b340e040b582822db2046c1990ad6005c36a81ab001e003430b926d12822ed41668aa7011a01b6036858f08e603fa036cf5700da05dc855406d9c3e190201dc1c9003b40bc832401780860152007c00f003a3c2430f8669007601b4a0380b50366005c03f40b5803a0efc056c08b00a900ee2b5801d0076067c784861f07a21fc409f807e807708a4056801d1e12187c0d5856b091a00ec320858f0ade340c38b82f5016a07640ad40ad845202b400e83bf001e01542b587b115ea2b0c2f7808d95ea29a45618add19262cc201dcf090c3e0f44246855d0c8201547ec801b0f8a1484157853d011a0714662401d803a43040a3401d851e007201cc07514aa394a00ec03b27f203643e986ed1eaa0b74007801d0b1e015401c847303ba054c49e403b81ce00ec06b812f028f04f400740e7801e501c01d80e7033e04be30b86690c82163c642848d1a061cb43e940e78ad605ac007408b8f620b4a01dc56b0076185c0d940438f62401201dc56b0fa619a40fe801781ae04ba007c00f00760b7402183bf1e121f1c3e280170ad601b40458619033d022e1df81d680db035c180401783ae186400b81b2808700ec0078043001e00ec0a3806c802f022c00b406da7f2036417d856b1fad010e30c8198807704ac01d800f0086039c06b806d102e0594784858f0a3a01fc11741938f62044a073c04301ce0efc0b283d11e1208bc3f88ea5027f14647ec40e7a1820242021c0e700ce010c181412f8b1e11ac4d24043a38e0242007c1cd05ba003c3f88198801f010c0e682dd0cd2050c00e813f001e051c06b81750ad603b40978f09060216ac079412f81ae1f5c0ba81010daa02c409387d30dda064c09790950b1e06040ee8473058e1a6448c8c8d111a20d449a90471a4637e46af82150432152c2ec41938ad606ca007c1cd028e010c0e682dd027e003c128802a801f0efc65a93f90e2e003c06c8193111646a2021d1c70226073438582d1196a08c200ec01d008604f2068caf506862a22021c1bd003a185c02180d7280e163c02a851d091a01fc3d881c080870c7c021801d01a20a4a0dec01d00860c7c784881705f60be406c807103fe0a4a00ec143008600740de81810682034c45c80d7102e0a447848cf7060106f618f80d1008500760cc801d030222640d5c56b03f903462b586411132013611280d0803b050c021831f04660d0402680d31172035c40b801d05223c2467b858f0a3a3a9481a4199859a044a021c04311320b2c5c5814282f3089468241418f6a015207fc6170226028c5ad87971286323482780c780aa0e4c06380b90b1e12348ac82d2818f20b408940a385ce2db4014824102261c440518b0b092206aa051ce570225020e11680c6808b18d41fb40198672253441a861504b90036006802b010500360068213008a1eac07f80530031020e1098045001a05e40298004808b00140228213043e2f5c3e98213008a020c15f82d10489020e10f82130282028c0228199001a0c7c0de8083048906f65eb82ad00561fcc0de82b881071ec41098141043e009403882d50fae0acc051804503320124006831f0106075c16b82cf9f1a0922159c213043e2f5c0068141014601140cc8275040e01c412282cf0fa5087e00682b30426087c0518141033201143f982ad035e075a16bcbb927c9087e10f82b3853e00341288213008a44c43d88244843f084c022800d1c7a087c3e883b905650ab640582d709d61f542ae8bd684930994987811f055a4c9a0ccc305048a001400680f304260c2c4058175033216dc124419984260664041430b801a0c14122800504260c2c1dc8230861701143e68004860b00140228213226200ac006825085ef09ac3ac86e485bf41841404227844e040216bc80b26161f4416a8cf4859f1ec4012424b8f620a7a006c2cf001a0c9c1708aa7008a084c3d98a8d04962a941dc87d305a31ec4151403f807e0142167c00d064e092c5528249001a0c9c1708aa7008a084c3d987b1151a0ee412a85b91531095640582950fa1092e006832705c2364a022c0450145052e16d8c4d1012052a051c00d123e0bdc06e405f8f6a028c0954045808a00ac00c824b063e084c022802b000a1fcc5d4805f037b06f422c83ff04a31ee40b24045848a092c10980450f5e1ecc3d8812b02ca2ea402f823e8497003419382e11b2e003419382e121a2003419382131752017c1258251047e2a32128c2e11e6d092e17090c8847f051470f8280844f1cf405e41a180921b0426f4179810609120a5c3cd04950036093891f0426089c0e181a1001a) (q (ReplayFast.packedGroup 6 0x77414b8cf50fa5018e3cb8949104a1ab46b68deb1286323c4788f99094a1bb437c802305da0bac34883931a72161202dc00b163e32341df810705f20d8c24c405980822d6c007801f00161e5c4a48825008e2d945618c27163e26bc4a6883512822ed46f58943191e323425c86670e7e016401083eb03060a2c0438307086a09ec10e80e90ece009c349405980162c7c0aa8f151752031c5534057802e1034205801119b6155c25880fd0622151c4a383d703dd011e5b9804180da001a01dc1e90395001e0058007008100861e2807900b60302003c0b5003e003c003816d0286040405880ed0076008406e804712c2258c6fb88ad1afa37ac05e86ad193e23443a3849f041e14ec093805901ba02c40a1800b063e0cdc0d280d30302012402b820b08e60f5c34986ed0dd101660b680ed1afa02f4468814301ba22b43a3853b024e040464f820f0d5a127c6fb90131142002c06f84b90cce3c5402e82bd058e06040ef83570092015c47c824c808f037400580df016204040a1816d003e003c05e8047063e0cdc0f081a501a60604024821b00b2148c31d87470952079c0088923126621541274059801e007c3d8831f03c2012410d8063034a0c8410b8059123a327c35a81cf0501016610b87b1191a323c02c406385321d24008862f0aae0a6c1408ba900c501668098079074a031417781dd02e20a02023c7b1017a085c0b686670f76011c31d87430e8e12a4883891d124635f464688f1191e215449b85a92026165c0788f150552147c42f80ef0c4602fc1758585084e1a443b7404782da02f425c866700f622ac463891d126a1ab464f88d10a76011c1f782c10542057c1d1805c808f085c3d883c50b261f641ef8823008e24644538f150bee357c3b780d90d69011e1e288e7052a12e4333901300f201640aa8047175201c43b8855d0506148416384730d6a074434b407b842e323464790131e2a01e4160874900ba24dc6be85930d59017615a805c80f30fdc1e282a90bee34d201dc227000f002c13380e521660084072809f013a003c25c866701ae250c4a48941129a32346478deb104a30e45da85a713162a5401d87b11e2a2c9c35688d5000e01ec7cc852b0a4a17dc15287d91dde1dc44378427274d001e46a88250d5a20d4046807907e21f640c5818f030e4f8c42484350a360b1c2fb886f11b2088400384aa811b2354046874904be18fc48085f6811b023428082a481cb027c04e800f0972199c005898716262c340108a9300761e5c4a18949128225346468deb104a30e45da88352026085c58a88d50e8e234429d808d07de0b043b882b501ed02363cb8943191e32341e281510d6a24c4046897c813f027439e809f0e7a4e7a06bc5a70f2e0ce454a409f80162c5204ec00b1029008600f87b1077e0a5417e802127f21b740a2838e80430bf438c809e803f419400784b90cce002c06b8591003e044c5b68b1f16e62d6c377802104821e5c0db894908fe37ac41285e316ca1db43568f9901cd008600f8af50226035c2c8800f09720b9c01080d1068a0cb4534896f158500865b28b730bc62db45ad86ef02261e5c6a881b70422250c4a481d1191a37ac412800314061ab47cc81ed10fa198a00fc00f01ae002c07280ff039a008404e899100761e5c4a48941104a30e45da92430f5e2d746518785093e2aec2e08a6101fa3ddc66d8851003d03fe005800f01ae039425c9243047203fc11993170b223a143d78aed16a62d7454f803b1b62354446a8943129225040f18c8d1bd6209412f8c39176a1a4c6518f990f0a11e425582211106238207fc2390f5e2d4c54f88df1501039607286ed0f620bf2072c00f01ae4c5c92182390b2212e4333800b0f5e2c5c5a98b5d01ca250c4a48c8d1bd62094349876d19463e6423f80e78cc6011c46e88ea81cb2c5c3cb81db0802094a06cc42712f9035e048800b05ca03560058ca48183239c06040c7877e32d408c8160801f031c007806d0225031e005800f01be03cc2d280ec801f002c00793d9163d017602e8770801f01b400740c18bee011c2978772816b1ecc0a6409f813e0a0c8ac823f00e1027e5ed828081071ec4026c711009a0b7c141915880db1ec413c404d852a1f4a00bcc730205003e490800b810600ac03680170286003c005804d00ce1c4424882e30dca295471d89811ea21d6412187dd0e6a0bc4093825123c60c72027c6ff159d005e041802b002e01b41284017801e020c00b91470ad6190400d804f009a02d413680c1013e067c02480c717524fe48308f8d22b233840ab40c7809e0f0c08480d502fa47844c440c184da006c8a3840f0aca3f5489a8a550eae45644f5819b096e1234830831d19c2089405cc0a709a9027e0278159013d02d6041806700db15ac03640ad8056103c18e81d917ba0e441e1858b056d01362b5804c8133309c4c988b6811b0e942fb4083802e15ac16681ba80db005c0a4404d8366005e0078617002e013413490c100fa396c08b87f10c3238dc038872d02ee05cc03684910ce101b671b8566809b15ac02a8193015a035c30b800f009a0b3455382410105013632080550c2e005c06b800f009a1ec455380b5028201b2026c31f009a3b0a01dc3390131005e2b5803b002e1fc430b81171cb64304015808d0c82048c2c7801b09221234787862900e2) (ReplayFast.packedGroup 6 0x734214849f060e038c019c3bd1d621682017c91d120e231c45585ed0c6a06b41f58d230ce60c1c3b4876b031203a435680b70a36119448788570ba900b62f6807908be0fdc1e283f3122e37dc15485f710c223cc23f850b0b0a138c05f8f6d0065008e0ba80df01c207c40a182e1191a008c4b7803b0301008e05e80df005605b4093800d0f6a04ac3dc816500560b843dc8c8f1e2a0264646901310da17b401680790a4618cc744802f05d602fc28d86f90bee2194011402f872600ba011d09305d6078c09d802309ca1752016cc8f1e2a00ac0bf8a55005a1bb484e8f76805b323434a86930a3600b407481390155006603b82628013404c61e804c80030054001801305c2002c11e800103e203846c68097032a03f43cb89431292323c63280410b722c4c9028a751632346c823825b041e3812000c013002a000c015800b00b21b6400085b9173500066c68077223625045da823d05c203844268b15116e250c6478b191626252c4858b11130e48c401582f30002011400481b1074a22fc17581dd003218cc2a58672803316441f988611eda00641844045a236253441a894b121625045da802b02fe18d40d683eb1a46295433986590ed2038c61b849f0779002688d8941176a22dc4a18b19191a404c4a488251bd62c444c384b90b22002437c8d511f321a4c0ee83f308ee237425586b30033083c086400988be252c48589491bd60aa402280090ce600643b84001a236250c6478c8d2026253441a8949104a252c4a084b9005614142e885cf0b9a19b433585f105520b24000806102fe0fac691819114aa021c15e80e3041e0ef42588e8905760042030c84102d2002429886af094a083c24084450d2e07749f0857501490066214842b00310166001800b002a012e02d802a802b000c01580150006012c033404d83d60e8c849404b8006012c03e82348097000c015801500061fc4025804d0c9645c423e810b0c5228dc20c8d551eee065c2d0801b0d16158c259404d800600ac005801e8097000c3f8802b001640bc00f917108fa01348888e891eee14e4655846d1ae606fc67a903f056e098200fc8950b4e450a00ac0a30fe20052009c0030056002c00f8059208a038402587110026094202cc01f000600ac128801f0016037c001804b00b205d42db80f301c207c403b802b077e01d452a8371010214b47bb80111c3e2f6c25882b702de33841eb93ed017101763f782a6809b472c5f140458c660112025c01f0073019c001401f8006002c00f8039009607c408d884c8097000c00587f122e2470c17f810b082e07ec2ab82228073007c173800300160384133892103be340c822805904e6012c39a8039009a169c5948b2b164e44e453b8797186a4eba026ca7520962c6201cc0591a0609cc8e5904500fe1fc4024812900de146428e82c5009a053a00fc0030016007c02c81f1109a03846c686d9007203ac388801304b60f8402e911b0b72069c4a040398016000c00f80591b1a1b6419680e1109a07c488d8941129a2ed441a803904b60f8469e80e300c230bc2dc805c80c30d8c024813103523ddc8a884308073000c005801f00b203840f88077077e01d452a8371010214b47bb80111c3e2f6c27480390eb633846bc80a7011101663f88f1e803f000c015800b003e41140f8884d1b1a1b64075805904b60f8402e85b91c21017658a92f314e901660058003208a21340f880eb00b2011c2dc8b4514f62d245e29090808f2c5453a87872121007e02380030056002c00f805b8f6a4c7202cc0030016044200fc0030fe2340c8b8847d1d8e007c02bc629146d011e001800b01c21fc46819045008d004e1df82e8800f44f41df8007189a4bac0b78012809b135c3278bb30635011e7639065003f01fc3f8802b077e1f3c67a828906ea418c1c78413056e02ba001c003003e064a020cc8d16222a645a1803b14f500c63d9825a8007000c005827901c1009e14f87d280431c443e58c2902f61b943718287180201c200fc00304061ec413c8148801f43ac012829f1e122422003c3bf0f99000e0018007022640bc05a40078006001c13c800f205e0b4a00bc6e905620a44234400f80da001e0058007016a0b92003d02f0007005c0018279016a0b4a001c0170006003c0108711018e001c746801f24d201943b0401f803e0134013802f9c9e3dda013d1590786123c03082b72269008600b804304f1005e00b8113016a005c08980030106024400bc00b002e0b9200fc7110d8239341004017816a000c04180d4800f1c4472986e519ea0b8c0178f548007000c02081128007001c001806d15e9000e0018007068a005c03680d112de29a200bc003065a001c0368ac28007000c0208af48007001c001801715ba1ee413c4017816a000e00780070016011c0208b1f0006005c108820f093203f466d831d10a23dda00bcb6516b62c7c4d7837d0f2e253441a894918ca37ac4a18c8f191a12e433387bb0e6a1cfc3a08017154e3c54010801f15120b1c6248f07030a030c018401f92de126200bc01700ae102c09a400380822d6c5b2801f000e002c58f89af001e1e5c4a08bb5129220946f58943191e323402384b90cce2b0c61380590422361c6b680031512016c5538f1500c6017401082bd02fe0fac18380db01c603a466d80270a36004434b86ed04d6))) (q (q (ReplayFast.packedGroup 6 0x82017c0090e16000416d88090f1e01446e29030803f00041a883b907f2338a00bc003002e04ac00f822a805b000c00083c9040d007e0018239002f000c0098001002e044c01580090152094200bc7d70006005a009c0130002311c00f8013004e0004404802d029600d4017927c806b25bc01f402f802600b43d880010296202407c402d83e2007e0008013005a311c00f402d8002070c0a5836904fa3ebc355401f8026009c036849d003d009e01a8000803f007c089402380020ee40da402181f21c8c62681a319e5005e3d8801703ad007e015800904c5004e00180010026006e02f802a802b000c11c40138006044c00582388023000c089801503ad002e00181130f62005c1184003800600043f9800b002202cc83240118002000c00587f3097a38740a4400b8006002c004802b0026004400f40138006002c00480010fe6006a005c0210006000400580128043000c00087630025006e7e2864b08fa102484685a1146e32ac7bb81c30209004e001802b00b600043f981250291004600180010ec6002e05090648007000c0088013247d000e00080030036002c1e4802102421c943d880268043000c00d800b0cd2004400080371099002e008800300361ec4166800b005a170c01d87110042008c02092e51a1a09da011c021158e3434000871101f2008c0d187c705aa07cc140402380021c4407c80211eaa2f5c1e5843d050605e4137400b80460b34008802f00161b642dc8046804700bc0058022805f002c017928680171ec40018021268a000c3d88021059a006c008800b1a1a29bc5548ca12685008638880010032068c14f80208017000442682750d82002a020c00104ea1b040248e330d4603242438b80804700440118ec08077419400089b7028a318c15581ae8017068c0054033834608141bb402392922094957402184920a34035400b82663d52001c0030042490a001c0230006002c000891300663e9c0189064806700440a480030016000449f89128047002c01180030002244c1a483c90022385c40b8ba927f200cc7d3803903f21ba428891cc80733e9c065820900de1ba415c8284806700041e480031c2e4fe4125812880471ecc00180010016244c00880231f4e013c018c00107f24262011c001122607d4027800107f2071c011400b8042419400580030022000408a814880431ecc01080110006005412d402180061d4400ac7b100020ee41fc8e4f0501002e00881f1001630843d880210ea1002e3a88003002200041dc83f9136e392c84c800b00620c7c00a83730efe05e413840318022000c00089b700163f447258797128625246468deb0062292412c85c71b9e2982018c00107f20ee41a8877f08aa4c5c67b82bd123606ba005c00107f20ee472786408007004400180310ea2000e0019243000600445a487b100422f42001c0031842000c00d8011000200bc01980011d82250c646899d007216e4005403980020ee452487b105461f4c3d786ed11be2a7a019c03718f22132017c0111fa200043d880550b720472001c0111fa200043d880210b72000a016c0111fa100a600083b9001e0064012829f00e20994411838f088240b2011c001174e208c36d807280430a8c00c401b8022004c0f84017802e006600083b9047e4fe200bc001004a0a7c5d4807104ca0b3a009c13d002300044d680010052004c00b8b1f0b8229a42de8b0b16da1ed40089064802f004c000880b084a01543da8ed4802700044d68012802b14a40f2401380da000401480128017002c5894013859a24840ef87b1250e004600083b90386202c14a825503a61f543968557023e095a005cb1715260474901400980520002001caaf162a0a743d990911592047453a4001800600ac0048001205e028a000c001000600246ea88cd02f6004c015800b01c20ae402e8e3680130004001802b0016002400b80df003205d40f880e10b6e03f4079896f00221c4400a4019800600ac004807d0145005e0048001000600ac00580110c321c440f880e1109a025c07e8015806612bc04a84b1188607640ea86e91ea2143c1584011a0ca000c004800b00fa07c407080fd015a3dda004c0010006004c170800b002e050c06f8101024e00240ba80e10b6e03cc0088165072a019c38880bd1d9e06043608e331eed004600580df02ea16dc079800301c207c400980010056098c38882f7148e3ddc03282e91d1200441e083c3226a03ec07a8d0b1ac61684360812c80130004009800300561fc481980151c6e002401c8017800600ac005801700321ee412d4019802e0004009800300561fc48198e370012005c00187f10056002c00f917100ae11f200bc0130002000c015800b002a07c4070884d00961c4417b8a471eee006c84e906100ca0ba452a8ce11d120ac41e083c301f644d428780f51a1616846b181a10259005600080030fe22542004c7110042045c81d8757050e005a000c003002600ac0058015000200640ba80df0b6e03cc2d185bb01c207c4058814305c204040118887001225bc07e8181034a07a41638237039a083c04a80328013241c46380bd005617b40b682e1024e003400481b1018a0e9478a8437114a23cc0b385850ba604dc23c86730ed61da405b40098012026449a891d120e22ac01585ed02da00bc22f802d0c661cfc33986ad0ee2) (ReplayFast.packedGroup 4 0x7e401c8ce8802f002c00380010792081c0c9400d800e04ac0678091000f0004005800300d2419400080691012001a005c0110026000400680170302037400d800b0fe60214623819d0162040410381e91b9e0e4c706401b81c2005c000801b0017005c000801f00a6002a010c0010772081a00fc091002f000c00b80030002311c001802102922e6c00180270eca004400680130f76010c36a85b90db2261c5498b1314ea2c54686879711be481410c818d019a252445f850718ca0b0c0b1854c802f0004404871b002e41940008809002630a46ba857d17ad005e7408000802300040088017003e045462381f0802f00040088809002e007c1dc83f9136e00c401183530126392c18e922d08b6076416c8270803f419400bc001002201dc00b809b0115005e0108011800600440e680011ba21fcc20287e50a8a05d45f4876304fe037c2dd80d28023000c08980110471004e00b8001002600dc01a800900764012009c0370002005c009801f166202ec03b9064803f005c01b801f005e0004015803b81764192015c01f002e00dc0159005005f00044048013188e01dc3858b1f03be169401f8b0a805700dc009802b0375007e01b8017003e419400082db1012014c6238077005e2c7c3a7840316fe126201bc7b1006b005c010c0011012)) (q (ReplayFast.packedGroup 2 0x40068c470006071c00880130079003e0008c470059001e000800b0792003c00b8f550066002c0078019000e064a00bc0070016003c00c8113002e08c200cc001079237540164017800e04ac010808e801f001c000800b0792081c0898231001a002c0098001002e003c00c80290f86068c012835f1f92) (ReplayFast.packedGroup 1 0x5000200240038003025600541154007800e00240004007803a00060008007188e000c005856b0419002e0058007001e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h105 h115 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3301,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z3979,Z884,Z884⟩,Z1565,Z2353⟩,⟨⟨(R u71 Z302 71),Z3501,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4043,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2481⟩,⟨⟨Z516,Z3750,Z516,Z516⟩,⟨(R Z1321 u122 122),(R Z4107 u115 115),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1920 6),Z2770⟩,⟨⟨(R u7 Z688 7),Z3912,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R u44 Z2128 44),Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z919,Z3995,Z919,Z919⟩,Z1585,Z2374⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3566,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1127 7),Z4059,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,Z2586⟩,⟨⟨Z561,Z3789,Z561,Z561⟩,⟨Z1376,Z4123,Z1376,Z1376⟩,Z1952,Z2793⟩,⟨⟨(R u71 Z729 71),Z3930,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,(R (R Z2221 u108 108) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z4011,Z981,Z981⟩,Z1620,Z2409⟩,⟨⟨Z433,Z3610,Z433,Z433⟩,⟨Z1172,Z4075,Z1172,Z1172⟩,(R u44 Z1804 44),Z2689⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,⟨Z1392,Z4139,Z1392,Z1392⟩,(R u71 Z2002 71),Z2813⟩,⟨⟨Z781,Z3947,Z781,Z781⟩,Z1516,(R u44 Z2239 44),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4027,Z1035,Z1035⟩,Z1640,Z2432⟩,⟨⟨Z472,Z3651,Z472,Z472⟩,⟨Z1213,Z4091,Z1213,Z1213⟩,Z1852,Z2742⟩,⟨⟨(R u6 Z648 6),Z3883,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1414,(R Z4155 u115 115),Z1414,Z1414⟩,Z2051,(R Z2857 u115 115)⟩,⟨⟨Z852,Z3963,Z852,Z852⟩,Z1535,(R u105 Z2313 105),Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3305,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3983,Z894,Z894⟩,Z1570,Z2359⟩,⟨⟨(R u71 Z310 71),Z3510,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4047,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1725,Z2485⟩,⟨⟨Z524,Z3761,Z524,Z524⟩,⟨(R (R Z1346 u25 25) u59 59),Z4111,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2780⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1476 u89 89) u125 125),(R u105 Z2150 105),Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z935,Z3999,Z935,Z935⟩,Z1595,Z2379⟩,⟨⟨(R u1 Z373 1),Z3572,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1142 71),Z4063,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,⟨Z1380,Z4127,Z1380,Z1380⟩,(R u7 Z1968 7),Z2800⟩,⟨⟨Z739,Z3934,Z739,Z739⟩,Z1496,(R u44 Z2227 44),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨Z187,Z3380,Z187,Z187⟩,⟨Z990,Z4015,Z990,Z990⟩,Z1626,Z2413⟩,⟨⟨Z448,Z3616,Z448,Z448⟩,⟨Z1184,Z4079,Z1184,Z1184⟩,Z1831,Z2693⟩,⟨⟨Z622,Z3862,Z622,Z622⟩,⟨Z1402,Z4143,Z1402,Z1402⟩,Z2011,Z2824⟩,⟨⟨Z789,Z3951,Z789,Z789⟩,Z1520,(R u44 Z2243 44),Z3204⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3445,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z4031,Z1043,Z1043⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨Z486,Z3690,Z486,Z486⟩,⟨(R (R Z1291 u25 25) u58 58),Z4095,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1881,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3897,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1418,Z4159,Z1418,Z1418⟩,Z2061,Z2869⟩,⟨⟨Z860,(R Z3967 u115 115),Z860,Z860⟩,Z1539,(R Z2326 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3309,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z3987,Z900,Z900⟩,Z1575,Z2363⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3521,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4051,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1733,Z2560⟩,⟨⟨Z528,Z3776,Z528,Z528⟩,⟨Z1354,Z4115,Z1354,Z1354⟩,(R u70 Z1940 70),Z2784⟩,⟨⟨Z709,Z3922,Z709,Z709⟩,(R (R Z1480 u89 89) u125 125),Z2170,Z2910⟩⟩,⟨⟨⟨Z88,Z3335,Z88,Z88⟩,⟨(R Z950 u115 115),(R Z4003 u115 115),(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1610 u64 64),Z2383⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3578,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u71 Z1150 71),Z4067,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R Z578 u108 108),Z3825,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1384,Z4131,Z1384,Z1384⟩,Z1979,Z2804⟩,⟨⟨Z755,Z3938,Z755,Z755⟩,Z1505,(R u44 Z2231 44),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4019,Z1000,Z1000⟩,Z1631,Z2418⟩,⟨⟨Z457,Z3632,Z457,Z457⟩,⟨Z1196,Z4083,Z1196,Z1196⟩,Z1841,(R Z2697 u115 115)⟩,⟨⟨(R Z631 u69 69),Z3868,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1406,(R Z4147 u115 115),Z1406,Z1406⟩,Z2033,Z2836⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R u61 Z2286 61),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3465,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4035,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u105 (R u65 Z1684 65) 105),(R u44 Z2453 44)⟩,⟨⟨Z496,Z3708,Z496,Z496⟩,⟨(R Z1295 u58 58),Z4099,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1890,Z2755⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1422,Z4163,Z1422,Z1422⟩,(R u121 (R u105 Z2100 105) 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z870,Z3971,Z870,Z870⟩,Z1544,Z2333,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3314,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z3991,Z907,Z907⟩,Z1581,Z2368⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3547,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4055,Z1110,Z1110⟩,Z1743,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z554,Z3783,Z554,Z554⟩,⟨(R (R Z1372 u89 89) u123 123),Z4119,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2788⟩,⟨⟨(R u71 Z721 71),Z3926,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1484,(R u105 Z2207 105),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u52 52),Z4007,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1614,Z2394⟩,⟨⟨Z421,Z3593,Z421,Z421⟩,⟨(R u71 Z1156 71),(R Z4071 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2685⟩,⟨⟨Z593,Z3829,Z593,Z593⟩,⟨Z1388,Z4135,Z1388,Z1388⟩,(R u71 Z1994 71),Z2808⟩,⟨⟨Z772,Z3943,Z772,Z772⟩,Z1511,(R u44 Z2235 44),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3410,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4023,Z1004,Z1004⟩,Z1636,Z2424⟩,⟨⟨Z466,Z3642,Z466,Z466⟩,⟨Z1204,Z4087,Z1204,Z1204⟩,Z1848,(R Z2723 u49 49)⟩,⟨⟨(R u6 Z638 6),Z3877,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1410,Z4151,Z1410,Z1410⟩,Z2043,Z2847⟩,⟨⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2306,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3489,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z4039,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2469⟩,⟨⟨Z506,Z3733,Z506,Z506⟩,⟨(R (R Z1317 u89 89) u122 122),Z4103,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1901 u69 69),Z2765⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1426,Z4167,Z1426,Z1426⟩,(R u121 (R u105 Z2107 105) 121),Z2889⟩,⟨⟨Z876,Z3975,Z876,Z876⟩,Z1561,Z2345,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3302,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3980,Z886,Z886⟩,Z1566,Z2356⟩,⟨⟨(R u71 Z303 71),Z3506,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4044,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,(R Z2482 u108 108)⟩,⟨⟨Z519,Z3756,Z519,Z519⟩,⟨Z1322,Z4108,Z1322,Z1322⟩,(R u6 Z1921 6),Z2771⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R u44 Z2132 44),Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,Z3996,Z925,Z925⟩,Z1586,Z2376⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3568,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1129 7),Z4060,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1754,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z564,Z3791,Z564,Z564⟩,⟨Z1377,Z4124,Z1377,Z1377⟩,Z1958,Z2794⟩,⟨⟨(R u71 Z730 71),Z3931,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R u44 Z2224 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨Z984,Z4012,Z984,Z984⟩,Z1621,Z2410⟩,⟨⟨Z437,Z3613,Z437,Z437⟩,⟨Z1174,Z4076,Z1174,Z1174⟩,(R u44 Z1810 44),Z2690⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,⟨Z1393,Z4140,Z1393,Z1393⟩,(R u71 Z2003 71),Z2814⟩,⟨⟨Z784,Z3948,Z784,Z784⟩,Z1517,(R u44 Z2240 44),Z3198⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4028,Z1037,Z1037⟩,(R u1 Z1644 1),Z2433⟩,⟨⟨Z474,Z3674,Z474,Z474⟩,⟨Z1214,Z4092,Z1214,Z1214⟩,Z1857,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3884,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1415,(R Z4156 u115 115),Z1415,Z1415⟩,Z2054,(R Z2858 u115 115)⟩,⟨⟨Z854,Z3964,Z854,Z854⟩,Z1536,(R u105 Z2315 105),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z3984,Z896,Z896⟩,Z1571,Z2360⟩,⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4048,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1727,(R Z2486 u108 108)⟩,⟨⟨Z525,Z3762,Z525,Z525⟩,⟨(R Z1347 u59 59),Z4112,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1926,Z2781⟩,⟨⟨(R u7 Z701 7),Z3919,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2152 105),Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z947 u115 115),Z4000,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1601,Z2380⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3574,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1144 71),Z4064,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,(R Z2593 u122 122)⟩,⟨⟨(R Z575 u108 108),Z3816,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1381,Z4128,Z1381,Z1381⟩,(R u7 Z1976 7),Z2801⟩,⟨⟨Z745,Z3935,Z745,Z745⟩,Z1497,(R u44 Z2228 44),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨Z188,Z3382,Z188,Z188⟩,⟨Z992,Z4016,Z992,Z992⟩,Z1627,Z2414⟩,⟨⟨Z450,Z3617,Z450,Z450⟩,⟨Z1186,Z4080,Z1186,Z1186⟩,Z1832,(R Z2694 u115 115)⟩,⟨⟨Z625,Z3863,Z625,Z625⟩,⟨Z1403,Z4144,Z1403,Z1403⟩,Z2019,Z2832⟩,⟨⟨Z790,Z3952,Z790,Z790⟩,Z1522,Z2276,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4032,Z1045,Z1045⟩,(R u105 (R u65 Z1675 65) 105),(R u44 Z2446 44)⟩,⟨⟨Z490,Z3691,Z490,Z490⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4096 u115 115),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1883,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3898,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1419,Z4160,Z1419,Z1419⟩,(R u121 (R u105 Z2093 105) 121),Z2875⟩,⟨⟨Z863,(R Z3968 u115 115),Z863,Z863⟩,Z1540,Z2329,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3310,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3988,Z902,Z902⟩,Z1576,Z2365⟩,⟨⟨Z315,Z3524,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4052,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1736,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z529,Z3778,Z529,Z529⟩,⟨Z1365,Z4116,Z1365,Z1365⟩,(R u70 Z1941 70),Z2785⟩,⟨⟨(R u71 Z714 71),Z3923,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u44 Z2175 44),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,(R Z4004 u115 115),Z951,Z951⟩,(R Z1611 u64 64),Z2384⟩,⟨⟨(R u65 Z405 65),Z3579,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4068,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1795 u115 115),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z579 u108 108),Z3826,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1385,Z4132,Z1385,Z1385⟩,(R u71 Z1988 71),Z2805⟩,⟨⟨Z758,Z3940,Z758,Z758⟩,Z1508,(R u44 Z2232 44),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3390,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4020,Z1001,Z1001⟩,Z1633,Z2419⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,⟨Z1198,(R Z4084 u115 115),Z1198,Z1198⟩,Z1844,(R Z2698 u115 115)⟩,⟨⟨(R Z632 u69 69),Z3874,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1407,Z4148,Z1407,Z1407⟩,Z2038,Z2840⟩,⟨⟨(R u1 Z798 1),Z3956,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,(R u61 Z2292 61),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3469,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z4036,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,(R Z2459 u64 64)⟩,⟨⟨Z501,Z3713,Z501,Z501⟩,⟨Z1306,Z4100,Z1306,Z1306⟩,Z1892,Z2758⟩,⟨⟨(R u70 Z673 70),Z3904,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1423,Z4164,Z1423,Z1423⟩,(R u121 (R u105 Z2102 105) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z872,Z3972,Z872,Z872⟩,Z1547,Z2335,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3315,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z3992,Z911,Z911⟩,Z1582,Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3548,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1116 7),Z4056,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,Z2579⟩,⟨⟨Z555,Z3784,Z555,Z555⟩,⟨(R Z1373 u123 123),Z4120,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),Z2790⟩,⟨⟨(R u71 Z723 71),(R Z3927 u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1485,(R u105 Z2209 105),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3352,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u52 52),Z4008,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1615,Z2399⟩,⟨⟨Z424,Z3598,Z424,Z424⟩,⟨Z1158,Z4072,Z1158,Z1158⟩,Z1800,Z2686⟩,⟨⟨(R Z601 u5 5),Z3830,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1389,Z4136,Z1389,Z1389⟩,(R u71 Z1997 71),Z2809⟩,⟨⟨Z775,Z3944,Z775,Z775⟩,Z1512,(R u44 Z2236 44),Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3413,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z4024,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2425⟩,⟨⟨Z468,Z3644,Z468,Z468⟩,⟨Z1207,Z4088,Z1207,Z1207⟩,(R Z1849 u108 108),Z2729⟩,⟨⟨(R u6 Z641 6),Z3879,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1411,Z4152,Z1411,Z1411⟩,Z2045,(R Z2853 u115 115)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3960,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1532,(R u105 Z2307 105),Z3245⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),Z4040,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2471⟩,⟨⟨Z507,Z3735,Z507,Z507⟩,⟨(R (R Z1318 u89 89) u122 122),Z4104,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1904 u69 69),Z2766⟩,⟨⟨(R u70 Z679 70),Z3909,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1427,(R u121 (R u105 Z2109 105) 121),Z2890⟩,⟨⟨Z878,Z3976,Z878,Z878⟩,Z1562,Z2346,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3303,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3981,Z889,Z889⟩,Z1567,Z2357⟩,⟨⟨(R u71 Z308 71),Z3508,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4045,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1721,(R Z2483 u108 108)⟩,⟨⟨Z521,Z3757,Z521,Z521⟩,⟨(R (R Z1344 u25 25) u59 59),Z4109,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1923 6),Z2777⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R (R Z2142 u41 41) u58 58),Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3997,Z926,Z926⟩,Z1587,Z2377⟩,⟨⟨Z368,Z3569,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4061,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1758,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z565,Z3792,Z565,Z565⟩,⟨Z1378,Z4125,Z1378,Z1378⟩,(R u7 Z1965 7),Z2796⟩,⟨⟨(R u71 Z732 71),Z3932,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,(R u44 Z2225 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨Z161,Z3376,Z161,Z161⟩,⟨Z985,Z4013,Z985,Z985⟩,Z1623,Z2411⟩,⟨⟨Z440,Z3614,Z440,Z440⟩,⟨Z1178,Z4077,Z1178,Z1178⟩,(R u44 Z1814 44),Z2691⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,⟨Z1394,(R Z4141 u115 115),Z1394,Z1394⟩,(R u71 Z2004 71),Z2817⟩,⟨⟨Z786,Z3949,Z786,Z786⟩,Z1518,(R u44 Z2241 44),Z3199⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z4029,Z1039,Z1039⟩,(R u1 Z1653 1),Z2434⟩,⟨⟨Z480,Z3680,Z480,Z480⟩,⟨Z1215,Z4093,Z1215,Z1215⟩,Z1863,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3886,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1416,(R Z4157 u115 115),Z1416,Z1416⟩,Z2059,Z2859⟩,⟨⟨Z856,Z3965,Z856,Z856⟩,Z1537,Z2317,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3307,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z3985,Z897,Z897⟩,Z1572,Z2361⟩,⟨⟨(R u71 Z312 71),Z3515,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1730,(R Z2487 u108 108)⟩,⟨⟨Z526,Z3763,Z526,Z526⟩,⟨(R (R Z1348 u25 25) u59 59),Z4113,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1935 70),Z2782⟩,⟨⟨(R u7 Z703 7),Z3920,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2161,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z948 u115 115),Z4001,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1608,Z2381⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z4065,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z576 u108 108),Z3817,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1382,Z4129,Z1382,Z1382⟩,(R u7 Z1977 7),Z2802⟩,⟨⟨Z749,Z3936,Z749,Z749⟩,Z1499,(R u44 Z2229 44),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨Z190,Z3384,Z190,Z190⟩,⟨Z998,Z4017,Z998,Z998⟩,Z1628,Z2415⟩,⟨⟨Z451,Z3619,Z451,Z451⟩,⟨Z1191,Z4081,Z1191,Z1191⟩,Z1835,(R Z2695 u115 115)⟩,⟨⟨(R Z627 u69 69),Z3864,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1404,Z4145,Z1404,Z1404⟩,Z2025,Z2834⟩,⟨⟨Z791,Z3953,Z791,Z791⟩,Z1523,(R u61 Z2279 61),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3454,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4033,Z1048,Z1048⟩,(R u65 Z1679 65),(R u44 Z2448 44)⟩,⟨⟨Z493,Z3696,Z493,Z493⟩,⟨(R (R Z1293 u25 25) u58 58),Z4097,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1884,Z2753⟩,⟨⟨(R u70 Z667 70),Z3900,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1420,Z4161,Z1420,Z1420⟩,(R u121 (R u105 Z2096 105) 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z866,Z3969,Z866,Z866⟩,Z1541,Z2330,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3311,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z3989,Z903,Z903⟩,Z1578,Z2366⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3545,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4053,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1741,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u44 Z540 44),Z3780,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4117 u115 115),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2786⟩,⟨⟨(R u71 Z717 71),Z3924,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,Z2188,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4005,Z952,Z952⟩,(R Z1612 u64 64),Z2386⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3589,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u71 Z1153 71),Z4069,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1796 u115 115),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z580,Z3827,Z580,Z580⟩,⟨Z1386,Z4133,Z1386,Z1386⟩,(R u71 Z1991 71),Z2806⟩,⟨⟨Z761,Z3941,Z761,Z761⟩,Z1509,(R u44 Z2233 44),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3401,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1002,Z4021,Z1002,Z1002⟩,Z1634,Z2420⟩,⟨⟨Z460,Z3635,Z460,Z460⟩,⟨Z1200,Z4085,Z1200,Z1200⟩,(R Z1846 u108 108),Z2700⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,⟨Z1408,Z4149,Z1408,Z1408⟩,Z2040,Z2841⟩,⟨⟨(R u65 Z821 65),Z3957,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1529,(R Z2298 u41 41),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3470,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,Z1696,Z2464⟩,⟨⟨Z503,Z3721,Z503,Z503⟩,⟨Z1307,Z4101,Z1307,Z1307⟩,Z1895,Z2759⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1424,Z4165,Z1424,Z1424⟩,(R u121 (R u105 Z2104 105) 121),Z2886⟩,⟨⟨Z873,Z3973,Z873,Z873⟩,Z1558,Z2341,Z3295⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3316,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z913,Z3993,Z913,Z913⟩,Z1583,Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3563,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1118 7),(R Z4057 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1745,Z2580⟩,⟨⟨Z558,Z3786,Z558,Z558⟩,⟨(R (R Z1374 u89 89) u123 123),Z4121,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2791⟩,⟨⟨(R u71 Z726 71),(R Z3928 u115 115),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,(R u105 Z2211 105),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3353,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u52 52),Z4009,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1617,Z2401⟩,⟨⟨Z428,Z3603,Z428,Z428⟩,⟨Z1163,Z4073,Z1163,Z1163⟩,(R u44 Z1801 44),Z2687⟩,⟨⟨(R Z602 u5 5),Z3832,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1390,Z4137,Z1390,Z1390⟩,(R u71 Z1999 71),Z2811⟩,⟨⟨Z777,Z3945,Z777,Z777⟩,Z1513,(R u44 Z2237 44),(R u61 Z3166 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z4025,Z1031,Z1031⟩,Z1638,Z2427⟩,⟨⟨Z469,Z3645,Z469,Z469⟩,⟨Z1210,Z4089,Z1210,Z1210⟩,(R Z1850 u108 108),Z2730⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1412,(R Z4153 u115 115),Z1412,Z1412⟩,Z2048,(R Z2854 u115 115)⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,Z1533,(R u105 Z2309 105),Z3246⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3495,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4041,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1707,Z2476⟩,⟨⟨Z510,Z3743,Z510,Z510⟩,⟨(R (R Z1319 u89 89) u122 122),Z4105,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1905,Z2767⟩,⟨⟨Z682,Z3910,Z682,Z682⟩,Z1428,(R u105 Z2112 105),Z2891⟩,⟨⟨Z880,Z3977,Z880,Z880⟩,Z1563,Z2348,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3304,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3982,Z892,Z892⟩,Z1569,Z2358⟩,⟨⟨(R u71 Z309 71),Z3509,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4046,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,(R Z2484 u108 108)⟩,⟨⟨Z522,Z3759,Z522,Z522⟩,⟨(R (R Z1345 u25 25) u59 59),Z4110,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1924 6),Z2778⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R u105 Z2148 105),Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z929,Z3998,Z929,Z929⟩,Z1589,Z2378⟩,⟨⟨(R u1 Z370 1),Z3570,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1139 71),Z4062,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z570,Z3801,Z570,Z570⟩,⟨Z1379,(R Z4126 u115 115),Z1379,Z1379⟩,(R u7 Z1967 7),Z2797⟩,⟨⟨Z735,Z3933,Z735,Z735⟩,Z1494,(R u44 Z2226 44),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨Z986,Z4014,Z986,Z986⟩,Z1625,Z2412⟩,⟨⟨Z443,Z3615,Z443,Z443⟩,⟨Z1181,Z4078,Z1181,Z1181⟩,Z1828,Z2692⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,⟨Z1395,Z4142,Z1395,Z1395⟩,Z2005,Z2823⟩,⟨⟨Z787,Z3950,Z787,Z787⟩,Z1519,(R u44 Z2242 44),Z3200⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3443,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4030,Z1041,Z1041⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z484,Z3689,Z484,Z484⟩,⟨Z1269,Z4094,Z1269,Z1269⟩,Z1880,(R Z2750 u125 125)⟩,⟨⟨Z656,Z3896,Z656,Z656⟩,⟨Z1417,Z4158,Z1417,Z1417⟩,Z2060,Z2863⟩,⟨⟨Z858,Z3966,Z858,Z858⟩,Z1538,(R u105 Z2320 105),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3308,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z3986,Z898,Z898⟩,Z1573,Z2362⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4050,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,Z2541⟩,⟨⟨Z527,Z3775,Z527,Z527⟩,⟨Z1353,Z4114,Z1353,Z1353⟩,(R u70 Z1938 70),Z2783⟩,⟨⟨(R u7 Z704 7),Z3921,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2169 u108 108) u122 122),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z949 u115 115),Z4002,(R Z949 u115 115),(R Z949 u115 115)⟩,(R Z1609 u64 64),Z2382⟩,⟨⟨(R u65 Z399 65),Z3577,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1148 71),Z4066,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z577 u108 108),Z3823,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1383,Z4130,Z1383,Z1383⟩,(R u7 Z1978 7),Z2803⟩,⟨⟨Z751,Z3937,Z751,Z751⟩,Z1500,(R u44 Z2230 44),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4018,Z999,Z999⟩,Z1629,Z2416⟩,⟨⟨Z453,Z3620,Z453,Z453⟩,⟨Z1194,Z4082,Z1194,Z1194⟩,Z1837,(R Z2696 u115 115)⟩,⟨⟨(R Z628 u69 69),Z3866,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1405,Z4146,Z1405,Z1405⟩,Z2028,Z2835⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,Z1525,(R u61 Z2284 61),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3456,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4034,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u105 (R u65 Z1681 65) 105),Z2450⟩,⟨⟨Z495,Z3707,Z495,Z495⟩,⟨(R (R Z1294 u25 25) u58 58),Z4098,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1886,Z2754⟩,⟨⟨(R u70 Z668 70),Z3901,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1421,Z4162,Z1421,Z1421⟩,(R u121 (R u105 Z2098 105) 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z868,Z3970,Z868,Z868⟩,Z1543,Z2332,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3312,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3990,Z905,Z905⟩,Z1579,Z2367⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3546,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4054,Z1105,Z1105⟩,Z1742,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u44 Z545 44),Z3782,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4118,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2787⟩,⟨⟨(R u71 Z720 71),Z3925,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1483,(R (R Z2196 u41 41) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u52 52),Z4006,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1613 u64 64),Z2388⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3591,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u71 Z1155 71),Z4070,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1798 u115 115),Z2684⟩,⟨⟨Z587,Z3828,Z587,Z587⟩,⟨Z1387,(R Z4134 u115 115),Z1387,Z1387⟩,(R u71 Z1993 71),Z2807⟩,⟨⟨Z771,Z3942,Z771,Z771⟩,Z1510,(R u44 Z2234 44),(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3403,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z4022,Z1003,Z1003⟩,Z1635,Z2422⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨Z1202,Z4086,Z1202,Z1202⟩,(R Z1847 u108 108),(R u61 Z2702 61)⟩,⟨⟨(R u6 Z635 6),Z3876,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1409,Z4150,Z1409,Z1409⟩,Z2042,Z2846⟩,⟨⟨(R u65 Z824 65),Z3958,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1530,Z2304,Z3211⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1699,Z2465⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨Z1312,Z4102,Z1312,Z1312⟩,(R Z1900 u69 69),Z2764⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1425,Z4166,Z1425,Z1425⟩,(R u121 (R u105 Z2106 105) 121),Z2888⟩,⟨⟨Z875,Z3974,Z875,Z875⟩,Z1560,Z2343,Z3296⟩⟩⟩,⟨⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z916,Z3994,Z916,Z916⟩,Z1584,Z2372⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3564,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1120 7),Z4058,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,Z2583⟩,⟨⟨Z559,Z3787,Z559,Z559⟩,⟨Z1375,Z4122,Z1375,Z1375⟩,(R u70 Z1951 70),Z2792⟩,⟨⟨(R u71 Z727 71),Z3929,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,Z2214,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u52 52),Z4010,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1619,Z2404⟩,⟨⟨Z431,Z3606,Z431,Z431⟩,⟨Z1168,Z4074,Z1168,Z1168⟩,Z1803,Z2688⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,⟨Z1391,Z4138,Z1391,Z1391⟩,(R u71 Z2000 71),Z2812⟩,⟨⟨Z778,Z3946,Z778,Z778⟩,Z1514,(R u44 Z2238 44),(R u61 Z3168 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,(R Z4026 u115 115),Z1034,Z1034⟩,Z1639,Z2430⟩,⟨⟨Z471,Z3649,Z471,Z471⟩,⟨Z1212,Z4090,Z1212,Z1212⟩,(R Z1851 u108 108),Z2736⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1413,(R Z4154 u115 115),Z1413,Z1413⟩,Z2049,(R Z2855 u115 115)⟩,⟨⟨Z849,Z3962,Z849,Z849⟩,Z1534,Z2311,Z3247⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3498,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),(R Z4042 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2477⟩,⟨⟨Z513,Z3749,Z513,Z513⟩,⟨(R (R Z1320 u89 89) u122 122),Z4106,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2768⟩,⟨⟨Z686,Z3911,Z686,Z686⟩,(R Z1449 u25 25),Z2117,Z2896⟩,⟨⟨Z882,Z3978,Z882,Z882⟩,Z1564,Z2351,Z3300⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
