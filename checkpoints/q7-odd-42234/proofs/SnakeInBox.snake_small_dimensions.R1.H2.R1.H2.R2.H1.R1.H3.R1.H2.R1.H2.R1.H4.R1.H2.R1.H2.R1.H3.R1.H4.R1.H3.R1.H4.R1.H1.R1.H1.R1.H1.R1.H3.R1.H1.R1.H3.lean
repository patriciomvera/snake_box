import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1835598 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 14832771277) (lf 13355938164155175485482)) (node (node (lf 88520954929301) (lf 109962437656616) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974297) (lf 52232641470487) (lf 141303419314385)) (node (node (lf 123705863938201) (lf 138551887888456) (lf 123705863938201) (lf 123705863938201)) (lf 4362592287) (lf 1826911) (lf 141303419248833)) (node (lf 128105521160357) (lf 125908377247941) (lf 128108474179749) (lf 3522875))) (node (node (node (lf 1695919) (lf 3391869) (lf 1695919) (lf 1695919)) (lf 11363716799950966136882) (lf 14027448519) (lf 132507057823917)) (node (node (lf 102815008792731) (lf 119858847760436) (lf 102815008792731) (lf 102815008792731)) (lf 12416524441) (lf 53332287348809) (lf 8389566549)) (node (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (lf 864796144030826654) (lf 123710025195679) (lf 3260687)) (node (lf 102816082649251) (lf 127007486189767) (lf 131407277777063) (lf 3457353))) (node (node (node (lf 954848893111279762) (lf 1490998) (lf 954848893111279762) (lf 954848893111279762)) (lf 34638307680279) (lf 1513271052884099144) (lf 7449960551)) (node (node (lf 14832345237) (lf 128655075131446) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 12765570287955625001034) (lf 1925307)) (node (node (lf 1324114369164197927) (lf 131956831289446) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 106115691421857) (lf 53332555735073) (lf 3277089)) (node (lf 15906218149) (lf 1477237857751474246) (lf 62129454227497) (lf 3178841))) (node (node (node (lf 118208171532435) (lf 102264782405656) (lf 118208171532435) (lf 118208171532435)) (lf 104465886920854) (lf 12544308438262711230546) (lf 1974385)) (node (node (lf 10671579287) (lf 117660629778496) (lf 10671579287) (lf 10671579287)) (lf 139101174472885) (lf 123709890977949) (lf 141304224653501)) (node (lf 1384489) (lf 9445602264933595545760) (lf 1153045214564941984) (lf 3375413)) (node (lf 16040468655) (lf 113813212455107) (lf 15638241481) (lf 3424613)))) (node (node (node (node (lf 110512261243017) (lf 3506545) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607913) (lf 15906611405) (lf 62129722712165)) (node (node (lf 101715631349909) (lf 123156577386536) (lf 101715631349909) (lf 101715631349909)) (lf 12953526455) (lf 12617969311018801217558) (lf 8892402629997261095088)) (node (node (lf 1008894837821505688) (lf 125358553464916) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4228309039) (lf 6510338135) (lf 3252619)) (node (lf 8560118005452542083208) (lf 1026937276964839618) (lf 127558718357668) (lf 3408193))) (node (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (lf 103916265447589) (lf 14966972619) (lf 139104127590573)) (node (node (lf 102815008776339) (lf 128654940913716) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399019) (lf 53332287332377) (lf 7852433461)) (node (node (lf 125906229469349) (lf 131956025983066) (lf 125906229469349) (lf 125906229469349)) (lf 35738356260897) (lf 122610245099679) (lf 3227927)) (node (lf 1053944579064430763) (lf 127008023044291) (lf 130857454854310) (lf 3178833))) (node (node (node (lf 47832447000599) (lf 1736788) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835947542) (lf 123709085556937) (lf 7449927759)) (node (node (lf 2214846487) (lf 109963645616186) (lf 2214846487) (lf 2214846487)) (lf 68723839311925) (lf 14832853147) (lf 68727329366077)) (node (node (lf 100617059377319) (lf 138554572243056) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744825) (lf 12986944728738600452128) (lf 3375401)) (node (lf 3288719403) (lf 114912455614661) (lf 15638257893) (lf 3490139))) (node (node (node (lf 963857191877664914) (lf 117657945423896) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772813337) (lf 1531287651155091538) (lf 62129454063665)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 123709890928845) (lf 25636487262)) (node (lf 1333122667527872550) (lf 13356277955) (lf 6913040483) (lf 3506485)) (node (lf 12819226791) (lf 129207314784459) (lf 16175145129) (lf 3359079)))) (node (node (node (node (lf 1417373) (lf 3473779) (lf 1417373) (lf 1417373)) (lf 1080969475564880040) (lf 6376005711) (lf 132507057873125)) (node (node (lf 828746454143238280) (lf 131952670539816) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288703145) (lf 14899929286) (lf 958563)) (node (node (lf 11208532131) (lf 138552693194836) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 6376087639) (lf 3449251)) (node (lf 163831125229611) (lf 56630151028807) (lf 61029942616103) (lf 3522881))) (node (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (lf 103366442524836) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 10805813403) (lf 105565330604086) (lf 10805813403) (lf 10805813403)) (lf 34638576050203) (lf 12691760790363645214744) (lf 2097336)) (node (node (lf 1026919682362613922) (lf 128657893703776) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738221944865) (lf 1008928926440472734) (lf 3424537)) (node (lf 11879686315) (lf 1035945575462789314) (lf 1908841) (lf 3473749))) (node (node (node (lf 1252047979033116695) (lf 1867876) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 105015777091751) (lf 1080978823360118984) (lf 132507192058063)) (node (node (lf 4228112411) (lf 123157785346106) (lf 4228112411) (lf 4228112411)) (lf 106115557187757) (lf 1810525) (lf 1711436585662906428)) (node (lf 127005338427555) (lf 141300197728441) (lf 123710025212065) (lf 3506473)) (node (lf 3154468903) (lf 128106595131529) (lf 132506789404873) (lf 3408225))) (node (node (node (lf 31338296188951) (lf 126454038577176) (lf 31338296188951) (lf 31338296188951)) (lf 35737953542185) (lf 14765695124) (lf 13577312605488242360368)) (node (node (lf 53330676293657) (lf 116561655005256) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401632412) (lf 139103322218653) (lf 210014103650366)) (node (lf 97318121824421) (lf 117111478853827) (lf 13134604257418583777378) (lf 3424567)) (node (lf 1450033) (lf 981897982156300482) (lf 61030211084363) (lf 3506535)))) (node (node (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (lf 3959873587) (lf 6375989319) (lf 130307900350669)) (node (node (lf 50031738740763) (lf 105565196386356) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 122060220711062) (lf 811059)) (node (node (lf 95119098552483) (lf 126458199326806) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 6376054815) (lf 3383707)) (node (lf 102816082665643) (lf 1468229559387799623) (lf 13208337187768711561254) (lf 3342663))) (node (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 62127843434569) (lf 62129856929871)) (node (node (lf 10805813397) (lf 119858981978166) (lf 10805813397) (lf 10805813397)) (lf 12819341499) (lf 52233044189211) (lf 2072811)) (node (node (lf 30239724216359) (lf 128658162139236) (lf 30239724216359) (lf 30239724216359)) (lf 11806208975238511067168) (lf 53332690051153) (lf 3162395)) (node (lf 11879686309) (lf 48933703852103) (lf 62129454243913) (lf 3424599))) (node (node (node (lf 100615985504407) (lf 2064508) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168998) (lf 6107603027) (lf 1080995317913796814)) (node (node (lf 10805829787) (lf 131953878499386) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 68725987057749) (lf 17249050845)) (node (lf 1035923583082487970) (lf 141300197695649) (lf 141302345474257) (lf 3260715)) (node (lf 91277957943850287122169894) (lf 1044949476249731208) (lf 128108608430249) (lf 3514795))) (node (node (node (lf 10330573028833030774806) (lf 98967321215016) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 11511056563710617616408) (lf 1761367) (lf 141303419363505)) (node (node (lf 123705863954589) (lf 125357748158536) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 9298167940976811344028) (lf 17249050817)) (node (lf 101716168335497) (lf 125908377182403) (lf 1603345246266892386) (lf 3178809)) (node (lf 62126769446953) (lf 13758980293) (lf 61030076801099) (lf 3441003))))) (node (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 15906513101) (lf 16040960235)) (node (node (lf 101715094462613) (lf 116559507521576) (lf 101715094462613) (lf 101715094462613)) (lf 12416639157) (lf 52232641372183) (lf 132506789224625)) (node (node (lf 123708011454621) (lf 117661971955796) (lf 123708011454621) (lf 123708011454621)) (lf 4228341815) (lf 53332690034775) (lf 1157563658807279808)) (node (lf 128104447385737) (lf 954875284611965122) (lf 130307497435301) (lf 3178813))) (node (node (node (lf 13825851550) (lf 3416479) (lf 13825851550) (lf 13825851550)) (lf 1387172460663054386) (lf 14966989007) (lf 139104396091597)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 7084382990303170461848) (lf 53332287348761) (lf 8389566517)) (node (node (lf 125906229436579) (lf 125358956118106) (lf 125906229436579) (lf 125906229436579)) (lf 860289795624386718) (lf 123710025162959) (lf 3326223)) (node (lf 129204361715875) (lf 127008023060679) (lf 128108608413863) (lf 3490121))) (node (node (node (lf 954862087519248530) (lf 1523770) (lf 954862087519248530) (lf 954862087519248530)) (lf 30239992635415) (lf 1513271053890756686) (lf 61030076833871)) (node (node (lf 14832607389) (lf 131953610063926) (lf 14832607389) (lf 14832607389)) (lf 35738222026805) (lf 12765570287955625000986) (lf 1794235)) (node (node (lf 96218610196643) (lf 138553901154406) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744829) (lf 53332287299617) (lf 3211559)) (node (lf 15906349229) (lf 1477237858288345158) (lf 57731139051561) (lf 3277145))) (node (node (node (lf 118209782145171) (lf 105563317338136) (lf 118209782145171) (lf 118209782145171)) (lf 1515577) (lf 1531274456747122770) (lf 62129856946257)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 139101174472877) (lf 121510733455565) (lf 141304224522429)) (node (lf 57727649128487) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 3391797)) (node (lf 11745452199) (lf 120410416455883) (lf 15638241449) (lf 3457381)))) (node (node (node (node (lf 11275534473) (lf 3359091) (lf 11275534473) (lf 11275534473)) (lf 864788446912544936) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 101715094446217) (lf 125355600674856) (lf 101715094446217) (lf 101715094446217)) (lf 101717107875993) (lf 12617996333166656798742) (lf 9445818464107209818288)) (node (node (lf 1008911880453079196) (lf 126458065109076) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4228309023) (lf 6510338127) (lf 3285391)) (node (lf 8560118009301034123400) (lf 1026937276964864197) (lf 129757741613220) (lf 3440961))) (node (node (node (lf 84672462880915) (lf 3539325) (lf 84672462880915) (lf 84672462880915)) (lf 103916265447573) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 120407194820755) (lf 131953475846196) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399003) (lf 48933972287513) (lf 17248886969)) (node (node (lf 125906229502117) (lf 138553095848026) (lf 125906229502117) (lf 125906229502117)) (lf 35738356228145) (lf 1008928926708973774) (lf 3277079)) (node (lf 1053944578930204834) (lf 127008023109831) (lf 127558852591782) (lf 3375445))) (node (node (node (lf 1252030385236410391) (lf 1753174) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 11437233557518980268054) (lf 132506252353741) (lf 7449927727)) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (lf 1423205656265465914) (lf 14967070923) (lf 68726792364093)) (node (lf 127005338443943) (lf 141300197744817) (lf 12986944728738332016672) (lf 3408169)) (node (lf 3288719399) (lf 128106595147973) (lf 128108608659657) (lf 3178845))) (node (node (node (lf 963870386419859607) (lf 119856968712216) (lf 963870386419859607) (lf 963870386419859607)) (lf 35737953558569) (lf 1531287651155116117) (lf 13577312605488510992464)) (node (node (lf 14966841503) (lf 128655746220096) (lf 14966841503) (lf 14966841503)) (lf 7084401006900703232156) (lf 139103322218709) (lf 25636487230)) (node (lf 1333122668064743462) (lf 13624713411) (lf 7181475939) (lf 3522869)) (node (lf 16040452263) (lf 120410416439491) (lf 15638012073) (lf 3408231)))) (node (node (node (node (lf 1679517) (lf 3506547) (lf 1679517) (lf 1679517)) (lf 1080969475564863656) (lf 7449747535) (lf 132507057873101)) (node (node (lf 828750302635278472) (lf 138549740404776) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288703129) (lf 14899929238) (lf 958547)) (node (node (lf 11476967587) (lf 119861129461846) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 6376087631) (lf 3482023)) (node (lf 163834346455083) (lf 56630687899719) (lf 56631493189671) (lf 3547567))) (node (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (lf 103366442524820) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 10537361557) (lf 109963377180726) (lf 10537361557) (lf 10537361557)) (lf 32439015923739) (lf 1794139) (lf 1900728)) (node (node (lf 1026919682631049378) (lf 131956428636256) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11806208975238779568176) (lf 1004422578034032798) (lf 3473689)) (node (lf 11611234469) (lf 1035945575865450695) (lf 62129454243941) (lf 3490133))) (node (node (node (lf 87421443301523) (lf 1884262) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091735) (lf 1080987069898670284) (lf 132507192058031)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 53332555817045) (lf 1711436585126035516)) (node (lf 127005875298467) (lf 141300197728433) (lf 141302345490641) (lf 3522857)) (node (lf 4228243495) (lf 936859236700815496) (lf 132506789404841) (lf 3440993))) (node (node (node (lf 48930482233367) (lf 128653061865496) (lf 48930482233367) (lf 48930482233367)) (lf 35737953542169) (lf 14295793812) (lf 13577312604388730732592)) (node (node (lf 1297071879269629976) (lf 117661166649416) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 9298010295745849426076) (lf 139103053717709) (lf 210014103650366)) (node (lf 101716168335525) (lf 125907571876035) (lf 13134604257418583777378) (lf 3473719)) (node (lf 35737416622121) (lf 1053955576194228418) (lf 61030211084331) (lf 3539303)))) (node (node (node (node (lf 148439304618014) (lf 3187075) (lf 148439304618014) (lf 148439304618014)) (lf 1482805) (lf 7449731143) (lf 130307900350637)) (node (node (lf 155035032076315) (lf 109963242962996) (lf 155035032076315) (lf 155035032076315)) (lf 12416622745) (lf 53332287348821) (lf 679987)) (node (node (lf 99517145063587) (lf 128657222615126) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299327662) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 129204361732267) (lf 118210990497987) (lf 13208364209916567142438) (lf 3375433))) (node (node (node (lf 117110136316053) (lf 1245208) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 62128917192783) (lf 7584211047)) (node (node (lf 12684894365) (lf 123157516910646) (lf 12684894365) (lf 12684894365)) (lf 12685107371) (lf 51133398212635) (lf 2072795)) (node (node (lf 56628003282983) (lf 131956697071716) (lf 56628003282983) (lf 56628003282983)) (lf 11806208974138999439392) (lf 53332690051105) (lf 3195163)) (node (lf 12685025453) (lf 57729796874311) (lf 62129454243881) (lf 3473751))) (node (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (lf 104465954168982) (lf 6107619411) (lf 1080995317913796782)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 139100906021021) (lf 1567305453124927572) (lf 17249050813)) (node (lf 1035927981128999074) (lf 141300197630113) (lf 141302345474209) (lf 3457327)) (node (lf 11879702699) (lf 1663051) (lf 16175145189) (lf 3539297))) (node (node (node (lf 1261056277933662230) (lf 100066832859176) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 11511025036863824265240) (lf 52232775720983) (lf 141303419347177)) (node (node (lf 106113677910169) (lf 126457259802696) (lf 106113677910169) (lf 106113677910169)) (lf 4362592315) (lf 9298167940976811278492) (lf 17248952545)) (node (lf 128105521160359) (lf 117111747322053) (lf 1603345246266916965) (lf 3359035)) (node (lf 1369155863667154990) (lf 14832738507) (lf 13355938164705535475786) (lf 3457387))))) (node (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (lf 106114751766697) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 101715631349911) (lf 117659019165736) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719529) (lf 12617996333166656897094) (lf 9445818464107210014928)) (node (node (lf 123708011454617) (lf 119860995244116) (lf 123708011454617) (lf 123708011454617)) (lf 4228341807) (lf 53332690034767) (lf 3187075)) (node (lf 6789194545579406164104) (lf 1026932878649893058) (lf 129757943210180) (lf 3277119))) (node (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (lf 1387172460931489842) (lf 16040730831) (lf 139104396091565)) (node (node (lf 102814874558611) (lf 125356405981236) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 48934106505241) (lf 7852564565)) (node (node (lf 99517413531813) (lf 126458467762266) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 123710025162911) (lf 3162391)) (node (lf 837765199746654370) (lf 118211393151171) (lf 131407143297191) (lf 3539273))) (node (node (node (lf 1237015) (lf 1572928) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 123709085573321) (lf 61030076833839)) (node (node (lf 8117414157133615939732) (lf 138550679928886) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 14967087323) (lf 138554170359994)) (node (node (lf 100616656707747) (lf 131957099724906) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389105) (lf 12986944728738600517712) (lf 3227943)) (node (lf 8707709976289488486564) (lf 12101532535098593321030) (lf 62129453998121) (lf 3359067))) (node (node (node (lf 118209782210711) (lf 109961363914776) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 12544308438262711230546) (lf 62129856946225)) (node (node (lf 14966579355) (lf 123158187999296) (lf 14966579355) (lf 14966579355)) (lf 139101174472861) (lf 139103053766869) (lf 1153060608667254972)) (node (lf 1333096279248805926) (lf 9445602264933327044768) (lf 1153045214564843680) (lf 3424565)) (node (lf 12819226795) (lf 120410282221763) (lf 128108474212521) (lf 3506533)))) (node (node (node (node (lf 13423018121) (lf 3391859) (lf 13423018121) (lf 13423018121)) (lf 1080961229026328744) (lf 1695823) (lf 68726792478821)) (node (node (lf 720660063086346376) (lf 126455112319016) (lf 720660063086346376) (lf 720660063086346376)) (lf 12416639145) (lf 12617996332616565440534) (lf 9445818464106941382832)) (node (node (lf 1008911880453079192) (lf 128657088397396) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 96111964126363120197550110) (lf 6510338079) (lf 3350935)) (node (lf 8560118009301034107016) (lf 1630279) (lf 1062977070777794724) (lf 3473729))) (node (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 837756402579759250) (lf 138550545711156) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 53332287234073) (lf 2097384)) (node (node (lf 810742502202319010) (lf 125359358771296) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356162593) (lf 1008928926708973726) (lf 3375385)) (node (lf 1053944579064422562) (lf 963883583378350274) (lf 1071984270166769830) (lf 3391829))) (node (node (node (lf 1252047977422454807) (lf 1785946) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 11437260579666835849238) (lf 132506252353737) (lf 132507192090855)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 1423205656064114740) (lf 14967070875) (lf 1711436585663037532)) (node (lf 127005875314855) (lf 141300197744801) (lf 12986944727638820388896) (lf 3424553)) (node (lf 4228259887) (lf 128106595147913) (lf 128108608659625) (lf 3342687))) (node (node (node (lf 963870386419851410) (lf 123155503644696) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737953558553) (lf 121510330671253) (lf 13577312605488510992432)) (node (node (lf 8191210140627843104918) (lf 131954281152576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697964) (lf 123709890928797) (lf 25636356158)) (node (lf 10920940896786848227366) (lf 13624729795) (lf 7181492323) (lf 3359031)) (node (lf 16040583343) (lf 129206509461699) (lf 8855486620552901755048) (lf 3424615)))) (node (node (node (node (lf 1679533) (lf 3539315) (lf 1679533) (lf 1679533)) (lf 3691421747) (lf 5302214727) (lf 132507057873069)) (node (node (lf 828750302635262088) (lf 100067638165556) (lf 828750302635262088) (lf 828750302635262088)) (lf 12953526453) (lf 14430027926) (lf 958515)) (node (node (lf 11476983971) (lf 123159664394326) (lf 11476983971) (lf 11476983971)) (lf 106115691372703) (lf 6376087583) (lf 3514795)) (node (lf 163834346553387) (lf 56630687948871) (lf 13208364209916567371846) (lf 3227975))) (node (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (lf 101167217803412) (lf 1712209) (lf 62129856929895)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 52233044189267) (lf 17181769912)) (node (node (lf 1026919682631073957) (lf 138553498501216) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11806208975238779568160) (lf 1843297) (lf 3490073)) (node (lf 12684992683) (lf 1035945575865442498) (lf 57731273498697) (lf 3359063))) (node (node (node (lf 100615582834835) (lf 1917034) (lf 100615582834835) (lf 100615582834835)) (lf 101717107859607) (lf 1080987069898653896) (lf 131407411994831)) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 68725987057755) (lf 14020088509751603462204)) (node (lf 127005875364007) (lf 141300197728417) (lf 123710025113761) (lf 3162411)) (node (lf 7449468967) (lf 1044945627757707400) (lf 15638257865) (lf 3473761))) (node (node (node (lf 48932092846103) (lf 131951596797976) (lf 48932092846103) (lf 48932092846103)) (lf 31339638497305) (lf 120960574849172) (lf 141303419363565)) (node (node (lf 1297089471455674392) (lf 119860189937736) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 9298023808193998979228) (lf 139103053717661) (lf 17249050865)) (node (lf 128104447402149) (lf 117111747289283) (lf 1603340847951945826) (lf 3506487)) (node (lf 62125695688745) (lf 1053962173398221003) (lf 59930565173323) (lf 3359083)))) (node (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 1387141674337476658) (lf 7449862223) (lf 139104396091621)) (node (node (lf 155037179559963) (lf 116560312827956) (lf 155037179559963) (lf 155037179559963)) (lf 12953526441) (lf 48934106603593) (lf 1666395640378834994)) (node (node (lf 125905424130211) (lf 131955757547606) (lf 125905424130211) (lf 125905424130211)) (lf 864796144299327646) (lf 123710025195735) (lf 3211535)) (node (lf 102815948431523) (lf 127007083520195) (lf 13208364209366475784230) (lf 3408201))) (node (node (node (lf 117110136348821) (lf 1376296) (lf 117110136348821) (lf 117110136348821)) (lf 34638441930775) (lf 62128917192777) (lf 7584211023)) (node (node (lf 14832378013) (lf 125356540198966) (lf 14832378013) (lf 14832378013)) (lf 12550758555) (lf 52232909905995) (lf 2072763)) (node (node (lf 56628540153895) (lf 138553766936676) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421881) (lf 53332690018337) (lf 3277083)) (node (lf 15906250925) (lf 12101532535098593321030) (lf 57731273269289) (lf 3490135))) (node (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (lf 101167352037526) (lf 1744981) (lf 1080995317913600174)) (node (node (lf 12819112095) (lf 109964048269376) (lf 12819112095) (lf 12819112095)) (lf 106115557138605) (lf 123709890978005) (lf 16980353213)) (node (lf 1035927981531660455) (lf 7121298999747529801888) (lf 1153045214564942032) (lf 3178801)) (node (lf 11879702695) (lf 58829979639883) (lf 132506789388489) (lf 3375461))) (node (node (node (lf 10330573028833030774806) (lf 102265856147496) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 106115288719541) (lf 48934106488855) (lf 132507057856721)) (node (node (lf 123708011454623) (lf 128656283091016) (lf 123708011454623) (lf 123708011454623)) (lf 4362592311) (lf 9298154428528259072156) (lf 17248952513)) (node (lf 128104447402121) (lf 125907840344261) (lf 130307766132933) (lf 3391803)) (node (lf 106114751783085) (lf 15906480331) (lf 13355938164705535475754) (lf 3285391))))) (node (node (node (node (node (lf 13020446866) (lf 3482023) (lf 13020446866) (lf 13020446866)) (lf 132504104607917) (lf 15906480325) (lf 1941613)) (node (node (lf 101715094462601) (lf 119858042454056) (lf 101715094462601) (lf 101715094462601)) (lf 106115288719513) (lf 12617996333166656897046) (lf 9445818464107210014896)) (node (node (lf 864779649745649816) (lf 123159530176596) (lf 864779649745649816) (lf 864779649745649816)) (lf 4228341791) (lf 6510338139) (lf 3219847)) (node (lf 8560081976655523119240) (lf 1026937276696404162) (lf 129757943210148) (lf 3375425))) (node (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (lf 1387172460931514421) (lf 13893198023) (lf 139104127590605)) (node (node (lf 120407060603027) (lf 126455917625396) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399027) (lf 53332287332425) (lf 7852564533)) (node (node (lf 125905692598437) (lf 128657491050586) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260913) (lf 122610245099727) (lf 3211543)) (node (lf 1053937981860438178) (lf 127007486173379) (lf 130857454854342) (lf 3195211))) (node (node (node (lf 47830836387863) (lf 1638472) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835947558) (lf 132505178595529) (lf 7449960527)) (node (node (lf 2214846491) (lf 105565599039546) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 14832853195) (lf 2072701)) (node (node (lf 127004935774371) (lf 138554169589866) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389089) (lf 12986944728738600517664) (lf 3260711)) (node (lf 1433647) (lf 1477237858288402505) (lf 132506789404901) (lf 3391835))) (node (node (node (lf 819742003801809042) (lf 116558433779736) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339772813353) (lf 1531287650886656082) (lf 62129856913457)) (node (node (lf 12819095703) (lf 125357211287616) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 121510733455517) (lf 7449862207)) (node (lf 10920940896786848227366) (lf 9445602263833815416992) (lf 1153045214430625952) (lf 3473717)) (node (lf 16040452267) (lf 129206375243971) (lf 16175145161) (lf 3539301)))) (node (node (node (node (lf 13423149193) (lf 3424627) (lf 13423149193) (lf 13423149193)) (lf 1080969475564880044) (lf 5436465223) (lf 68727060930661)) (node (node (lf 828750302635278484) (lf 128654135607336) (lf 828750302635278484) (lf 828750302635278484)) (lf 12416639129) (lf 122609976533143) (lf 9445818463007429755056)) (node (node (lf 1008911880453062808) (lf 131955623329876) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115691405495) (lf 52232909938767) (lf 3416479)) (node (lf 1400875) (lf 47834058006599) (lf 1892455) (lf 3506497))) (node (node (node (lf 117108257235091) (lf 3383707) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064422427) (lf 12691792317210438565912) (lf 17181769912)) (node (node (lf 1026915284316102818) (lf 126458870415456) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738222010417) (lf 1008928926708908190) (lf 3408153)) (node (lf 97318390292645) (lf 1035941177416278210) (lf 130857387475110) (lf 3424597))) (node (node (node (lf 1252047979033067543) (lf 1835104) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 11437260579116744491030) (lf 1008921229322191048) (lf 132507192090799)) (node (node (lf 2080595991) (lf 119859250413626) (lf 2080595991) (lf 2080595991)) (lf 106115557187765) (lf 999920078253801626) (lf 1711436585663037500)) (node (lf 100617059360931) (lf 106115557171361) (lf 141302345490653) (lf 3457321)) (node (lf 7449485359) (lf 128107132035269) (lf 16175145191) (lf 3375457))) (node (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 31339772715033) (lf 14765695172) (lf 13577312605488510795824)) (node (node (lf 1318945) (lf 138551351017536) (lf 1318945) (lf 1318945)) (lf 9298023808194401697948) (lf 139103322218701) (lf 210014103650366)) (node (lf 1333122668064800809) (lf 111063963566275) (lf 1876069) (lf 3408183)) (node (lf 8781505959783715651750) (lf 129207314768067) (lf 1925227) (lf 3457383)))) (node (node (node (node (lf 13691617436) (lf 3252619) (lf 13691617436) (lf 13691617436)) (lf 3959857203) (lf 7449731147) (lf 139104127639781)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 122060220711062) (lf 811091)) (node (node (lf 93469629776035) (lf 125358687682646) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309487) (lf 6376054863) (lf 3547567)) (node (lf 96218878664867) (lf 1468220762757857351) (lf 13208364209916567371814) (lf 3260743))) (node (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 53331750412361) (lf 7584211051)) (node (node (lf 14832345243) (lf 117659958689846) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 52233044189259) (lf 17181769912)) (node (node (lf 1368103) (lf 126459138850916) (lf 1368103) (lf 1368103)) (lf 11806208975238779502624) (lf 53332690051161) (lf 3522841)) (node (lf 15906218155) (lf 1646665) (lf 57731273498665) (lf 3408215))) (node (node (node (lf 118207768879251) (lf 1966192) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 5839167571) (lf 131407411994799)) (node (node (lf 6375858207) (lf 128655343566906) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 68725718605909) (lf 17249050861)) (node (lf 819750800968704162) (lf 106115288670369) (lf 141302345490593) (lf 3195179)) (node (lf 7449600047) (lf 1044949476249747592) (lf 15638257833) (lf 3490145))) (node (node (node (lf 1261038684137005078) (lf 138548666662936) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 35737953443865) (lf 120960574849172) (lf 141303419363537)) (node (node (lf 1297089473536073758) (lf 123158724870216) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 1564735) (lf 9298167940976811344076) (lf 17249050849)) (node (lf 101716705222823) (lf 125907840311491) (lf 1603345245998456930) (lf 3522871)) (node (lf 62126769446959) (lf 14027432139) (lf 59930564976683) (lf 3391851)))) (node (node (node (node (lf 1695903) (lf 3375485) (lf 1695903) (lf 1695903)) (lf 11363716799950966136882) (lf 14027448523) (lf 132507057823949)) (node (node (lf 87421711769747) (lf 117659824472116) (lf 87421711769747) (lf 87421711769747)) (lf 12953526425) (lf 48934106603545) (lf 8389566565)) (node (node (lf 99517413499043) (lf 138552827412566) (lf 99517413499043) (lf 99517413499043)) (lf 864796144299262110) (lf 123710025195727) (lf 3244303)) (node (lf 129204227498147) (lf 118211393167559) (lf 131407277777095) (lf 3424585))) (node (node (node (lf 810733705035423890) (lf 1474612) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772698647) (lf 1513262256791076936) (lf 7584210991)) (node (node (lf 12684861589) (lf 126456051843126) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 50033349713947) (lf 1925339)) (node (node (lf 1324087980348211239) (lf 128658296356966) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 106115691421873) (lf 53332555800609) (lf 3178785)) (node (lf 12684992677) (lf 1477229061658452038) (lf 62129454227529) (lf 3539287))) (node (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552431766) (lf 51133264076883) (lf 1080995317645164718)) (node (node (lf 14966595743) (lf 116561118134336) (lf 14966595743) (lf 14966595743)) (lf 106115557138589) (lf 123709890977997) (lf 141304224653533)) (node (lf 1035927981531652258) (lf 9445602264933595545776) (lf 1013431976714698912) (lf 3260721)) (node (lf 12819243183) (lf 181426532761675) (lf 132506789388457) (lf 3391845))) (node (node (node (lf 1261056277933719577) (lf 105564391079976) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 101717107974313) (lf 52232641470535) (lf 141303419347153)) (node (node (lf 106113677893785) (lf 131954818023496) (lf 106113677893785) (lf 106113677893785)) (lf 4362592303) (lf 9298167940976408625308) (lf 17248821441)) (node (lf 128104984289445) (lf 125908377215173) (lf 130307766132901) (lf 3440955)) (node (lf 106114751783081) (lf 14027432133) (lf 13355938164705535279146) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p1835598 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc10b828904be0bdc35782b50df20b1c42c4745937220fc4f189e5108a210c16189bd0ec61c3c3c482fb066504e600d81410e3e205c3a24019872a16c4157813700e2033c022884b0272210402889b90e4e1ca4395883f0e0e1c24385873b0e3e1d1c04d821713ba1d8438c877b0032006c0e982b5058e0b0c42c884513971be4221c2890d5d006642081370b620064206814113c616ec422885701e210de4d9884e827304dc2d8807301de091409e813910a626b442385c510ae16ac2d4838d075618cc32980230dd620b438c879b077e10dc00d871b0e0a1ea422180f1108a270637e86ac87331aa41114395855e04dc03880cf008a0e640248841072a05bc3a4874b0e321c3c4168763137a210c04d89e50e760984206870705ee1c7400d81d50dd5087610e8695044d26f64dc883f042e08741618845051209721cac137108227040e589b9107e0e5400d871d0e0e1cec04d8217137a272c15a89e78e321dea1cac40d13ca0e5442149e593aa09821cac40d13c62114198832d137220fc10b89cb105e0e524f1c28904be278618a89df8626008a4eac319062e008a1ccc2af026e01c406780450732210402887270e521c1c384873b0e3e026c4dc883f13ba1d8c387874b13aa05ba4eec2170446087435182c313b7216442289d98df2275e14486b093ab04dc4dc883f042e072c00d89bd13961c641ca89c185ee0cb412f8289108926f60f880ef05820cc4163884510b20a2437c8366872b07c4077877b105a0ad41608331108a0a241ca8366935f211c3a1c3a3092916461e182b10ea10e6642582af026e01cc03880cf008a090c122813d0272214c1cc89ad108e212c42989bd03e203bc207879b0f3a1c64387877b105a1d8c2c882b5043a210c41f89b7108a0e54167829506cd16460f880ef05820cc4422839506ce0a5441f82230d4e2144287c5c90d590e5637e88570c7a1baa159c3c305631c543d142af826e01c4067804503a2269c15882b3055e0e54287813d10821d0c2c889b9107e08743b08719105a1baa3a1c841019e269c15782b300e201144e0450f872a033c0e889a7055e0acc158813700e601c40228853135e21040a087430e8a1d1c38387090e161cec38f872b013a006c028850f08b627042d889b9107e08743b087190f6a271a4e9c84501e2213a4e6c6f313931ee440c8832938305bc3a5870f0ec627224d7c853026e01cc03880ef0092212c1cc85b1135a211c2e288570b5216ac3198653071a1bac3288023105a1c643b0879b043a0efc41f843700361c6c38287a9088603c442289a9852a1e5637e86ae886f10d421b884f0df614942b24439874616aa1ccc84b10a605bc3a887150f4626b4423840f0786006c1cc871f102e1e521cac0cf03a2269c15782b300de0584005813700e601c402281631352027421c88411382212c22d89af13961c643da880b072a006c38e87070eae064c2b6869d137220fc10e86a90d4e1a8c3b1884910a22164387879d139a274642389cf87260f0a4e6c45b06fe17841ea86ad071a1bdc2428503109d0e5622d850f072a12124e5c761139308744dc883e935f116c42081d1026e214c0a087450e121c7c00d850f137220fc10e87610ec61c6438787b50f3a26bc2ea89c7890a27161c685aa93871a9c42849c19082074409b804508f2014439387290e561c1c384870b0eae1c7c3a38193003605042b68643137220fc10e87610e321fa424a838d0b2910e606781d1134e0acc15789a9013a058c09b8073008a012409e8438937f116423344399096214c4d382b1135a211c21c89bd80361c7c384879507320f0c3cd875f8e3220b43aac6ed0a0b14042494439881e1e6c38c882d087226dc0c987550e0a1cfc07b85050dd910e64db84390ebe1c2c3a080f7086e14141e389bb8f3626c638c882d0dd918e622c8848887307ec21c86389353058c0e88137008a1ce439d873d0e0a1c1c385871d0e4e1d0c3ac801b032626a441f89b1108226e6141825c93631d7439f8163026e01cc024813d1096214c4d68847136226de07881f9109e215c4dac5cf13671bec35649b181ee07ec21d8639878e1e6c38c882d03f618e44af49a9826e01cc038821d0ec21d8c38c870f0fd21e744d48049027a212c42989ad135f211c207c3c3081e0f1a4d6c3a30baa16aa4d5c3a30baa254a4d4c05102820e542b686430b29269e04d8191134b1cf43fe87589347085c163821e93430854133813d044616643b0899f905e1fa24cec405002d266e3528576933315a42b9499780760a6c3718232932b024404a80db0215264e01a847093230b7400b498f842a0b6e416871905b526360e48190931716242c384070c42005a4c4c5890b0e101c1c14981885e26024c3c56b0c1217f24c2c1470bae16aa4c1c65100451fd641787f4930307b4011495b8d46256a4bfc635125d25f63f4897b905e1d224bcc77312ef201c3f749758e1e1f7c2b849738e261f8a4b8c049049125be09e824692db1ed44b5c7190f5525a62c585850bc604b24b3c5b10d590b6e3b0822085b30b6c16c801687fb0ff400b49658c6a165a4b1c82f0ed925863f4859492bf0c0c375495d8c1e256e16486ce92b30e8c24843eb87d60dba4abc71d00352556388882492a70f5c1ea83ff08a5254602e8494929f05342d5494d807611ca4a5c0b3002d) (ReplayFast.packedGroup 6 0x20fc35189ea949b18a400b40f78cce0bdc42580450fde211407b8a1b908226ae144825a81ef211417b801900e203bc067809700de090450d885306060c24421809b035e1ce439d883f0e0a1c1c111873f0eba1c743b0876301ee006c38c870f0a6a1034285882d0e96292c523883d001605940b581fb0cc217144d5884694971bf4374863d10ad291e2eb8a43853a1aba50dc84505ee03bc04b83030612210c04d87390e761c14383873f0e3a03dc00d86490a1606bc41f82230ec21c6441686e8835f0a54167835d057e08c436081af03b6285e08981a68fdf033c17d82fd0136014439d881d0e4d1e5e41188208ccf212c00c8071019e011450b86950f2e214c3f7883d0cce091c42080510e4e1c1c39d809b136e21141448a69107e1a9c5254a0b8b92169a4dbc2a5064a03c44db884f02ca291c3a5883f0e1e1d8c4ee46678fde20f43b687710e321c443a4883302ca05ac0f889b70b6221143758a430c66199c41f88570d4e1a8c37e868710a2187442c49d38dfe1ab23f7c5d70fde213c0788a0a9387216435088488fdf27ec356883f0dee1a8c42c4797942e1a54348884b003201cc03880cf008a163c3f7884100a21c9439387290e561c1438387090e161cfc39d871f0f2e026c04e89c3107a286c42780f10a0e21141448a6513a620fc32489dd0de628a64f787609437297441f89dd0d461d8c42c89f18e1e1bdc3a58a5e93870a944258691051a270c42280f70a0e274c206864913c61bcc0a4882d00461c6418a8761145a277441f49d38036192c37988330e221fb42cb859d0b620e5c35785b91481270e146832501e2213c52686b3107e178c4e147ef848e1db438c87490fde20f44e9816a8fdf091c3b987130fde1db438c87dd0f3628a42cb89f1108a0a7435985eb0bc617a4423885110ae0f1c331857493e328a407889f1109e17ac2f188471436214250bc84b003201cc03880cf008a285c42080510e4a1c9c39487050e0e1c2439f875d0e761c7c04d8a55013929861468a5894ab295441e8a6110a6299c42280f70a0e29a441f821704461d843b187190e1e20b43a586f302ca05ac33381cf03f529a64dc8a2d02aa0c5401183ab0929299e152832501e2213c523883f042e088c3b1870f0e9626dc0b24a4793720a0c12d8155148d298641e858f14c2213c0788507108a299441f821704461d843b187190e1e20b43a586f302ca18ec32581fa94cb0a244dc8a2d03d205640888a6384620d0c3584a6194ba20fc10b82230ec21d8c38c870f105a1d2c5298a5f92ce05aa52ec2830d661ac42d88a5302d6296e4bd882c94ab0a3452a885314b3053412e4a5594aa211407b850714b220fc10b82230ec21c6441686f313d319244f44a59937228b40a483150046124c216849494ab0a34152832501e2213c526883f14aa295e10b822294ab1d8438c882d0d62294e37d86eb14a318ec42b4a4d851a26e412d8149148f0c7c51ec5250925285e51c883f142e20f451e88531486091c34c8a47108a0a545268a4f8b621aca526c16b0e961c3c3ef857714972144524c5c90d65291e4db8165148b1d7c3a44a438eda1dc438c87110e9220cc0b2816b136e16c442286eb052a199c3578a418dfa215a51fc2950d5d28f651e89d38b6216ec42b86ad0df61bf44e94a3d82d61d2438c876d0fd2091c34c8a150b31285e51c883f142e214c51dc5d713f528e610a8223048e28de4b18760942f285c34c8215107e27ec51485e30bd2214442b8a358aee28ce31d87df0b2e28c638787ea942f091c3b687190ec2088c41f89fb145217ac2f1884710a215a450b4a2f8a0e1bb2516c27d04b528ae294849893fb18cc2d4413f85f6211200cc045003204fc02489fc94430b0c15a49fd908220f409b828d04b927a6325801a8ed71c5c3b5413f803220f409b8071019e01144fe85b11456210402887270e562884383870b107e1cec3a3809b027e085c0e981d113ba1d8438c877b13d20ad41618844945727f400c883d00e209142d881371452214c4fc8a0a945316c44f88a0a85c70b8c00b49fd9096006441e813700e2033c02289fd10820144393872b0e0e1c2c39d8747013604fc0e98a21107e27743af8760944f208c3b18222944309fc12e49fd9096006441e813700e601c4022824513fa17ac2f185e90bae211c428885710a615a45108a1b109d28962338a238e2a1eca510c0f1087a21141e3829d0f3a1c3c3ef85770d3e287e42c8a1d8df21ac250dca170d4e1a7c41f88590532286637b86b0942f15dc3ef870f0f3a0f0c50ac38d0929284e2bb8a1188ce1ec63f188070f61283e11187b3141b1f643b449fd93fa282e4228a09853a1aca503c79d140b208c3d64a038c760f1c500c6eb13ff27bc3cd49fd93e227e442949fb85321aca4fcc0f1109e1acc35685a905321bdc319883f10b21bac35182c9131d27de11189f58aee27ce4b9876693e303c442786b30d5a0a6437b86fb107e216442b86a3059218ec4c786ea93df20bc41649bd825208c23a2c4d50da10e5642882af8ad215da00cc13700e2033c02282af072a16c40b18019009221043a2840d026e26e441f89bd1086026c39d825d04c21c1c14482f70e3a211400d81d50dd620b438c8761043a27b616489eb8d7a21624dec9b9107e26f410b87610e321dec4f4884505860bec15a49e99372)) (q (ReplayFast.packedGroup 6 0xb2e42282cb00fe1ccc389874f14f61ab256cc29d0d610b2e4228ad3107e2b5c3a5870f0ec6088c10e86a30556026c39c87050f060b2a56bcad7108e12b442789d314f71ac42d8829d14f52b5e3568ad58b6217ac53d4ad3852a1ac2568c2230d620a5441f49a1892a1ab4358838d074616c42f585e1052a214c41e8851107e1a9c2b489a0957f208c3b143098dfe1be437e884f10b2215c18483031086026c39d87070e3a006c285843b149620b438c87cf0a9213545514a1b808a286c55f823f04862b0a567c5b10bfe0f1c566c43d10ad2b2e4df8ac9909a2b1e28e8492958b088c41f4ac38926140435886ad052a0a7441f883d027a214c2e488510d4e2b065448222957f286c55b8abd84c61ac255dc8230fbd2ae63128016956f1ac43568295053a16c441f883d042a05ac1238ab592c61d2250dc019019e011450d823f156a01fc3968719105a1bfc42786ed0dd6142c28381d515152ad64f48847156712541d18853027a20f43008a08943700640228a1b15651cd63ec873495672a341378269156320f441f849313f6125428085b10bd60e34556c6ed108e0acc41b4a8d80fe1d7c3964a1b819e011403a89e9108e124c24a8501071a0e8c376885310661c443b887ed048e1a6410c898d1436026a4f4c4ad0dfe213a4c6c9e90b39072e4258019019e011454681cb0fde2104425898d15592abe35886ad0b62179c2ea8aa710ae214c31d86ea955b09b45544aab8bce1ab2554c4930d621ab428085b10dda2a9e41688330e321c443a4877102d6091c41e8215053220fa4c6c841131a212a54dc4ad135d26361368a9f10b22a6c04d873d0e161d644c64aa594a61bb442985010746125a551c6c3109926361368a9f10b22a6c42184930a021254376838d105a20c441987190e1e1c443c387f70ee21fb419c8247131a1a6436088551542214c1d18847095a213c37d88570c1618dc2fe4aa18c82167254fc6f70dea213c42b84ad108e1254249838d0746140442986ed0c7620cc38887710fda2a7612386990b392a6e10c82c5048e0cd454cc76d105e1e1a0e5c84b151a210400c80cf008a090c12281ca8c8f1ab4300c137135a18020e5c1cb0c8d29be3508468934f20643c5464784da0bae35686b10ebe0baa2ffc5cf0bd217fc42942eb8e921d84175460190a617ac2ffc13d1079072e1368a6f10b2072c3af878683970cd419c82c50396210c04d89a70e761c1c36186c10e3a124c42688550036140432383dd0dda20c438787c70fee18042ff86970d961302537c13704da1bdc42784ad108e26b424988530a0204f4376883d105a17ac38c89fb0f0e20fc5378334952f04f44294a95907a2a4e2f589fa951b21041368019151a01fa548c0eb06412a3e376841d0dd511ae35d884c88c7118c349846a951b1cb438c882d008a1d5617e87549517006c04e8a1b8e3a207439d42eb81ee20f414c85e3107e2144353822281ef16c409e816f10a607e42e78856803301140388073003203dc02482eb108a2104542884f14360bdc284828913b22164376882d10661c6438887490ec21f743dc86b105121424187884306260c5401186fd0686215c54586930d461a7c3508485107e2144424838d046608c4091812b006a00f400b800706ea0f841b74a8b934620fc4dc8231151620f4527816a95170534094885310a2183c2d98998951326c43b04a878bd2215a50dca1b10892a16422884115070a24540c6ff0d61106e242841b0dd10eee170827d06c10bae07b804910820064038804505d60cb419483ba93e30a3426dc16510790eee17b8a67107e08743b1870f0e96059441e828d04b50bae078884f064a03dc0248841003201c4077804509b60eec4f882eb10b21a8c53eca73107d0bae539883f0d4e1aa4428884909d61ab42b085670bc2176c211845113aa004c00a862705d61b924f8c6f710b21a7c3518851107e26e414186b314ee172441e8a5d10a50eee26d80f1109e03dc0248841003201cc03880cf008a27c442c83bb14e620fc53e8a7f8592087253ec7630e1e1d2c35886ad051a16c453dc16b10790eee42786fb10ae199441f89b9050629ec16283311086026c4ea86c30d821ce4206884d10aa1c1422d85110c6e182c3d486ed105a20cc38c87110ffe1ee4336866f090a0eec21f4665859208743b087630cca1d9253dc6fb10ae1acc2d88a77107a05ac0fc8a798e9e0ccc389878c94ef16c40a685e30bd6214c428884714a60e4c2b4883514eb25dc2cc46658e321c3c388882d0f12209437583330cca1b3a4f8c9f114ea20fc111821714d929d637b8a7385061ac226dc0f1109e03dc024884101de011426d8a67107e1a9c35186a910a2216442486f709d61ab42b085670bc2176c211845114e30e0423747cb8702005a26dc0f7008a01c4039801900922104078884f019e299c41f8a7110b20b2410e87610ec61d943b487190e1e1c4438a882d0f1220943d986eb0dda0ccc36884810a2e14440e784670036136c38d881b0f9529c60228a67107e27c410e8a6f858629b635e884293e31bdc4f8883d14d70a343584a6988ae119a4f8c9f10ec5299e141825a94bf0b143684a558d4620fa50fc76702d6199e389874e835f1a743b0882f101503de0778097008a199c17b80f70fde21140d78843060621041448a2d107e1a8c50f41af835e) (ReplayFast.packedGroup 6 0x1d243a587190e1e1fa43b186ad15a21a4435388510b92176c24a885310ae0e3431d859c9357011403a875b15a620fc4d3c21515862ada3adc6ff0dfa27a44278857108e2a6c24a839f0926214c1c685010e7b18ec374882d10661c6438887490fda1cec4208ab30b362b542dd86b3053a20f239dc28913c61acc09b8ad4856712541c68ab31539090e425807500e60114121884105661cf4427873b05ee034c17f80510e521c24130871f003610343ad875982aa1d6239dc6b1051a20f43ad86ad0b62173c42b81f906721cec0b7498d90321d323c1c9ef0fb91d6e39e884f14e601bc57388470956212424984950a460ebc001836908e611bc276803e8e7b12b457388468567090c420884b00ea01cc00c80450566034c02887290e121c7c17b8a67107e0bfc17d801b108610344f2825b026e0a3441e85750e3220b4282873d0dd11d6651e80228e7b192431e885310ae2a6c39cc6fb109d15d63a4876102ca0c9c10e42b3856620fc39e883d0aea214c54d87388e3b03ac0f4831e8aeb0acc41f8575109e12b438e8847042e12541cf84931086279428086ed105a1c643a48761043a0b2442c86f5026e05ac2dd88568e7b0a3435985eb0bd2178c423885710a212b4353884f0cca19fe37b8858856726e414182b285d7214c2d1849485671acc2d88137056620f4522816a8487212c33f82fd00ea0114554824305d519fe425807500e6006402282fd0cfd089e113832f0da11cee4d3874c8cff19fc41f82150e3a1ce642786f70df6216442b86a30cc91c7625684a9108e212424985010dda20b441887190e1e1d843e382230d261a8c353885910a20dfc23784d109ca130c426467f856620f433f88531536213c37d885703f20ce43c3878b0e321c44416874d154a05bc2e288468cff01bc159800b107a0c9409e8a9f0aea213c38184ad0952211c42485e709261acc28086ed154e16dc428837f08e60f64116867f0b1915d652986fb105a215c38c81f90f0e0ce2159c9fb152616c42f485e30bae211c42b885110a612b431d8569109e1bac37b882d10b21c6434f87dd0aed072e1bf85848137188c55c40198032072c55880491082011404d82f714ce20fc15989ab10890cbe4aa8764856709cc18482ab059227ac42141f78aea0e4c15987f0819f25543d7409b808a033c00c81cb009221045588a8b04c6026c0fb8845065e1c643f48a73107e09d441e86af148e16c42f585e90bc6214c423885710a20e4c383c63b0af715a42ca45758b6204dc0a685eb0bc6214c4238851072615a42cc432f84c61e6c539883f04ea20f419786ae888315d4348857a865f16c452385eb13a2214a0fbc26304e609dc41f883d1372053435788530b6217ac2f4884710ae0e4c31d8a010785026e54582630136211437f86f90dfa213c42c88570a121bb441687190f9e1f742a5843d108e1acc2d885e103b3214434f860f0af5026e545827304ee20fc41e89b914ce0534429809b0dda294c284884e813705344298137107e0c94131882d106220cc38c870f0e221e1c3e7877d0fda026c0ec8337065e216437b86f5109e215c28481f70c76152c21d86690036165c38e86990ada1c1c15a875703250cbe09b832f14ee27ea197c6c70e060b362f489fa83b30b04162823110b204a437a885110ae06562b4863b0b66165a04dc8330e221fb43dc882d0e321f3c3c388430136275439c873b0e7a103438287070e161e0c3d4871d0eb2006c3258195066e07dc42b86fb109e14242a584410726121434b898c832b20d4389875b105a1c643ee883f04c60b0419782cd04620764094819510a215b4306869f0af12a2e03f87330e261d3c3968719105a2a2a576c30f04b52a2e3768a8b0dd6145c2888633013a1cec383871d00360754325863f02ca214c42b883d0b9e2bae0a685a895d314243764a8b8dda1bac28b8511039e2a2a558c0491082011425184a508f601d4427884715ce1bfc37b86fb1562211442c885705ee299c41f82c90d46096c113828d0ec620f438781f90f120cea573c6b114e61ab41468289107e16c42f385d50bc220f4422885710a621440fc86a70ad205bc2bb8add95761d2a558c6ff0dee1bec422885910ae1bb441687190f0e0cd419c82c903f22a5441f4a1b8746169a3f7c6e90e4f27bc3e7430980fe087455f872e8397072c18487270d620a243f74727819e072c11d80510e4e1c1c39d8309008a0274259884b15ba1fbe3f788448613033c0e5823b00a21c9c383873b013a026c39487090e3e212c00c804514360c241318ab10d612b96075842d15c707a40114ae188c610f43d7854d15bf1c443e94ab186122ac437f86f90dfa213c42c88570a0e13542a387cf0e3220b4377863d0c7e006a558c84504e609dc558496b92d620b2184c07f0e5e1cc438787110ec61f4c4ee883f1372299c0f48a7306121bfc37c884f10b2141c26a854686130a941844a1b819e072c11d80510e4e1c1c39d809d0966026c39487090e3e212c00c804500ea286c14486b115bb0a2437f8495092610b4297831504b5286e50d884a95b7173c3564a7b957e1e2250dc84514361d843b187190e1e20b43c486eb0dda0ce428981cf0035286e15289dd107e26e453381e906130c7c165c0eb0925072e4258019019e21040e58845143608f4122824106120b2a209c4130dd1))) (q (q (ReplayFast.packedGroup 6 0xec4cb8470935f006441d829b0d660114350869f1092214401d85e30bc21f3600780908a7b0bf42d885ff0dea1bdc42b884f0f0a20f40fc816f0e921d3438c8711105a1e2c376853d06711e162d885e30bae214442982af0eb718ec3f186eb0e2620d22ffc2fd064a16c400c883b008a1d1c41e85ff10ae1c0c0fc816f0e921d3438c8711105a1e2c5528339001e03bc04945ff8b6217fc2e785db02d61d3e429875b10a11d1e2d885e30bae17a442888530e060abc3c18a52861b006c18687210ffa1e12391c1370b351c361c98594882710442094647935e214a26dc2cf046107ce3e6807380361c3439140518e1e15a435387df0aed006602280510092210400c826300e607cc358443b887a152a0f9c2630d6616c40f9883f04e609d4422883d0dfe1be437e85d70bc6213c42c885710a621443518509066318ec15781f78f061ba20f9c2630d6616c453389b905ee07a409c883d04ee211437f86fd0686213c42b823115d2044441681590e3217543cd8746827316c454985d7108e07dc42940478fd220bc3cd401980e6011402880490032011c21d8841027207cc078884f01de29cc41f86b10d5a2b9c14685b1108e20f4198816f0e961d4438787150ec61eb43d1821d078e0b2421a88590ace1344275846310910cc62d8833103f2087442b87670b9e176c389885310a21f8c241c6a7055d103e3a487510e321c5441687a30dda120c1e14139908204e40f9c9d7108904e603f87330e261e843a788410d621ab4573828d0b62211c41e840f078605ac0b781f3072604e221dc8410876213c37f86f70df6211442c88570c8e136c0ec883e89b70b24351821d0cca1d8c17b832d0e1e1d2c12d8261051a04dc26d41d98df6215c37b885914ce26e414186b305ee04dc2d88a77107a05ac52e874b10a61c3c2e487df03b1191e37b88590dfe211403f87310e661c44389878b0e9e2794323883e93cb0b24184477b85ee2ba221dc841087603c442286f905122164576850910861dec41f89d10d651dee3518217058e268c3b087190ef60adc4f1c2f704b527462d88289145a26e417b8343026e1bb4118882d02ea1c6441e874902d510ee03f87330e261d3c39887110fa61cb438c882d108210ec42286fd0512215c3598aed0a12210c376854b0dd2292c182843d0c7604e456a8846887701fc39987130e9e1cc438887d30f161cb438c882d1082191c41f83090592216437a88570a121bb42a586e905ee0bfc193843b0c76096c09c89f08c8f299c4dc828305ee04dc35983350b620b040b5823102ea20f2028c84b00e6011402880710c8e2af24dbc6f90dfa216442b84d915c1269e3d688230fa1268621e85b91405191e32388450dfe1bf442788570c8e21141318493092a1404359838d0b622684423843d0786152c56f879e934317542f5883d04de09d44208a65107d191e136827304ee210441f883d14ce26e40a48495092610b407580228b231e743a585b1159e05ac1e3883d087a2a1a028c051109601cc0228647108a275c42089a7048a275c42089a1092a1ac43568847071a0a742d8883d0b2205aa4d3cad3107e275c4d388408c8f0114039884b00a2191a3acc46b10b1191e24984950a021ac432387130e661d9c03f875906520bf410e89b68c8f1ab42d88495071a1d3c3d083c3108e2b9c56a864710811d661c6875893770da41d747598d5a16c43ac8aac936f27a442047598d5a17542f58ae710a620f4420813d155d050617b82fd04b62102028c14105ee212c039804500a2211437f86f90dfa213c42c8857077e212435084d908c61eb43d787b30e1e1c4438a872f0e9620943b4807f0da21b3407782c10c1e21443ac86b306ba16c42f181f102de20f23acc289052a210441f824104450efe37e88570df2216437f884f09261254280838d085a15d4423843d077e1e7c38887d30a8a134426a846f109a0da429483af00461cf4420815513c51cf618187098d86210a2bac493092a10b41c6850107461cf4429450589b2118a206c4d5109901460a080d305ee212c039804505f60bf417f884310820144533825b0e52098441f828d0e1204dc41e871f0aea006c38c840d0a0a20b43af88530eb2213c07889ed06111d7e32486e88283212c03980450282211437f86fd109e215c159c2b3108e10f424984950a020e344dd83be8e77085411142b389261254280842d0746214c31d86ed105a20cc38c87110e921dc43f6873b056621023a3c847038f10f41e34141909601cc02281411092071c4238747109e1bdc42c86a115961d7c3d5474781e201fc39787310e1e1c443d687d308c6136442c86f510ae124c21e85010a95071e0e3884f0dee21643508acb0f561c644168aa48e170a0c35941c781e22a320a0c84b00e6011424984950a020e3421689d1108e280403f80c901e2213c37d854f0a4a215c237802306d2071c1d7858f13f221040288a610eb21cac41e89e50e16210c3a38141136d27e6376882d0e321e6c1e185b10b8a20f40a589f8940326c439649e9850620fa4e8c5010746214c376882d0e321cb43ee807f01e2213c37b86fb0a9e216442b846f06fe214403ac5690d3e183c2bc407380e62ac403a49ab82d61d6e56e82ae8ea7187c00b42438e2e1d4a03ac84b00ea011412188450eb62b4c41f89d7108208544d5824515ae) (ReplayFast.packedGroup 6 0x215a047c08f107e05040b286910d4e2144358801910760114147829f05422104422883d0b22212c35685b10bc2172407b884710a61d241c984ae8b231ab424a85b10b9203dc1c688530e9212be09e87190fd216620b2c1650d61089e307885682cb006441d808f107e0a3c14f82a11082211441e821504461d8c387874b0d5a03de2d880f68283023c41f80191076050434986a90d4e1a8c424885110b21bd437b86f910ae213c4228227109614240b284af0d65150e2c286df08dd12be2f085e30b92211c41e885309420e4c2ba84850f9a1d220b2c509051e0a843558841107a091417e81f9105a20cc38c87110e921e1c3ff87b902de15d40b283390b8a214c09b8847138e16a41bf85430c661614303866e844f211400c883b008a124c11386b30bc2178c0078093012202e4207c0df0215089e02284930a02006441d828f0542210441e899703f220b438c874902de15d42e286468283023c41f8045044e1644207884f0dfe1bdc37d884510b2215c0a08664881f1644047883f008a103c42286f90dfa216442b85090bfe1acc2d88331108e12bc21e8841078e2bb43ce88430e1e1d8c4d145ff8a12128442386b3066316c42f085d510a20cc4429440f8eaa21042ff8591011e20fc35987c10dea215c2d8804504b6097417b81370f0a1d3441e8847081e05aa3e0c53514011d56047883f042a088c3b086018e3220b412245ff8b22128442386b30b6217ac2f385e10baa20f442b885110a60abc56e85748b23023c41f801910760a3c14f82a10d562104422883d042a088c3b08719105a0bf451c86eb026e04f431985a910a509162848996844f023c41f804510961d541138244895f08545138590848b124c24a86b3071a10b42d884af108e0f0c3ce870f0ec6088c4ee82151081089e4258755011e20fc02286b3048a12bc42384a7109e1bfc37b884510b20b2411384d7159112be3a681370c02097442042458032212c3aa86b3048a213c25786ff0dee1f0442287050bfe1c9402742459096011424985010eaa023c41f86b30b62280c10a89d1044621143b087630dfa1c64387885713e220b43a5883d0dda09140b54a03909601142498019092a10b41c685b11082013c39287050f8212c44ee87630ece1c3c389879d0fc60f044f68acc93bb277442189d504b5280619288590e060b244f689f30439274610a82230ec21c6441689d093f31e0c2bc4755803220ec047883f008a0a3c14f8841108a085411187610e3220b43aa49d18a02265e17e86ec811f006441d808f08f525f62848ae9077f272424241d990321ee2064c97d02d5023e0ec801910760a6c047884f0dee216435088490e8e1aca047c0c903b2023c00c883b008a1cfc3a388490d421a9442c88510dea1be42f085c910ae0efc4224747803220ec14d8045007602444e8800f0bc621444cb8470811f006441d829b008a1d1c424803b0122023c4e888470942213c2ad847093a30a6c359803b0bc20f444288477132f1a7c4cb88588e8f126c350867f109d07660ec88450e8e2b4a4d7c96d09091f3641787b48e8f076442280c9003220ec14d80450dfe213c28489af0d6627444208747107a1f34423800f01260244077803b136e21224f4c96b0dd126be06481d9108a1bfc4278509003220ec14d80450942211c54986b3107a27442ea874d152e21020ecc1d9003211ec41d47cd8baa2a5c3a647478b62178c2eb8a9310a2214c42382af157616420ecc0c903b21f342d88325008a0acc4d786f70df61d1c42b883d03f205bc3a4840f0e32211c41685d514a6214a4d7c01910760a6c022884f15d220b438c87ab0fba29a44f6884910ae1c0c01d89970f0a024423b83d1001d076600c883b03b211ee14d86b083b3032400c883b0536011423d8841137207643598137109e1d34250884688f7032423d82fd0dda20b438c87490fba1f342d889ed10ae27c441e80f781ee05aa3e6c01910761cfe14d86b28aeb16ec175453d837e08d2064c01910760a6c02286b10d6614f406489af10b21bd437b86f913ca215c427884510921a9442885e10b920efe423885313420ace17b82fd14ce2102064c53d1096006441d829b0d621acc02280c9108a1bfc37c86fd109e216442b82b305ee0efc53388491082141412287ad0e9a1c3c2c8884685d707e40b740c98a7a212c00c883b05361ac435980450aea21040278a6713721c9417b81370e0a1d3439f884701921bd437b8857109e268417545758b6201142ff82fd0dea215c4f8883d03f229140b7453d9096006441d829b0d661ac402289e90a7a21142ba884114ce26e41a6813701261d340be800e8aeb006441d829b0d621bf442b86ff109e27a435989f10aea212425388470c021d322bac01910760a6c35886fd10ae011401d85750f9927c62d885e30bae1e144288853048a15a451a474f933e1f7229ec84b13d2006441d829b0d661ac4022853d1082013c53389b90e4a0bdc09b87050e7e1d3442380c905361ac437b89e5109e129c424474d8b6217842ea874f15a9032619285b100321d1c41e816b0e961d3438787110fbe1e2c4f688570e0607e429a8339019203d24f6c5b10b9e176c1cac39510a514f64f4801910760a6c359853d0d6127a600c883b05361acc35889af10b21bdc42789e51092129c35288470bc221424f2c29b0d62)) (q (ReplayFast.packedGroup 6 0x10f431a85b90c1619aa5cbc49b13a12e5611a8231017e01025c9c31500b2096a5c8c8d7058a23aa5c7c26b171b08645c5c2f9048d2e262f48aa4901b203434e4b87827a2ddc2ca4b85894e2e0e22c846097031ecc2304b7f842e08544574b7d8d521a9c4844ac996fa2bea51ac5690ad624fa40dca3515921ed238dc81b0e352df64f9821e96f70dac1f94b798b2a1d3c2b8472b8d3a2b24242404b8036012c39087fd0e551ec623087b10aed2dde4bc824696eb08544b84b738c1a1b32339c1f90ce51f8640c87e10ae12dc6350860f16df260c36647af90321eba5b6c4a315e52dae351882096d31b345b3c9550ae52d9640c87e096c720cc398c8190e612d665ac883496bb0bf45ae4b618dfa2b6a5afc6fd15a52d7610a8b4504ca2d6a3cfc8190f3d2d6e412877104911dde3c9877696b325dc2ca4b5780060ea403384989043208c4104b55890a16545a9c9770f752d465a1878c969f12b42a34b4d8b661c1c56a86ec95c312845704b4b95aa1ba25a4c2f704b12d1e2e485a8904320843664b4585921a8c3684b43900e20125a0c43d0779283609485cd0b111ece3d98a0d04412cfe17d86ea967b18245994b3b8c760e4c1df86e89673012413687b505fa2cde5658248966b085c1104b338ad615ca38fc71f00352cc62e38584965f18cc3454b2d8e4e151a595cad704911f5e3ec87d69653182c36647118e221d941104b2786f216142cf836e964b03c43da8b210a8d2c8e16386d096431f343e7497b8d3a05ac4bd880a963f18ec3744b1d933e207a58dc6d1163320ac3b5821e962f19ac416c82d162b20bc3ff4b1380760252588c0f70da12c3e07b86e8961b151c3688b0b8f2e1f42584c28f01252c1e31a8b058ada1652581c04514292c0610a821e95ff0e3403d8afd808a125257dc6a713312be631986e895ef0e8c2ea83d695eb12a4579c0f10a8d2bc609e859695df129c570c43d0a8928c609e869d0b2e28c44064adf85fa265c56ec24715af20cc3b8c8190ee12b564198acf90321fb2566c6a5043e27cc4cd47e38fc620da565c7bd0fb21dd2564c7b7104620324d7c457072626bc4e84ac383f205b255cc6a913a11ed602484868e331eac02487190f6a121a558cab104412ade0fc866c956728dc1244ab18f9a1d82557c6370dd12ab62b586090c6e2aa60fb8572954f1e0c2b94aa585321aba54fc1530b5d2a760a985aa887703c421d479190720cd438bc7170f212a6e1c98a8d8c821652545c5090dd12a1e078827700fd29de10c824892ab25543f04a65850608c2530c43d0cd52976320859694a70be41244a4b8c1a1b3a522c5cf0dea1aba51cc07d0edb1db4417872c946b086434e4a03871a1222500c0490495011e02383bc92c31ffc417896093e3085412449e585860cd24eec1370b2d274622b8464938f28442b849b7872612124c1c8290fc7288c23247df85f61bba177c36b07f20e22176c2ef00220bb23e0c6d1103e1c64416895e85cb088c112826305820d9a171c2e505c51ee620183ff0b091eb632981510b511e8e14282588bff0eac2ff47a18146133a3c2c40507051de600283a90ec7169c3adc5ab0ca6055a3aac40507111d363a687551102170447c47558b8a16fc445474d8e9a24ea3a8c27500fd1d3647f85c311211d263a388fb0b8622323a3c5b50b6e2202392c2e104651c561d085a68e2700e427684768e1f194c4c1470585f20cd2332c68f03c21a12323c8070f4117fe32885a68b23155c04943c1871a16ba198c30315d10cae42a860d10a10ace0df801684f70bf43754279826e16a2047c29b0d5d013e047804f157908fe3ee863b0e3220b4379423d826e09720b4c2630d5d013e047804f027205a441f86a70d46214442c85e30df220f4138884482d301143a388490d421a9442c88510dea1bdc37c85e10b92215c4278845108e214c1598165894e2682027c08f009e098c02281390b62059442286ff0df21bf4427885910ae05a44208aed1086085c16382250ec61d9c38787130f3a1f8c1ca8847087a0f041e3838d08fa1254425416984ce27c441e41658b6209c441e85e30bae17ac2f4885110a6211c42b82af0fbe1f843878711100220944ae88590dee213c31d843d0ce20cac3c2414181ee1b3209cc2630d6503de4f7881e809f20fc0478263003220ec02286b3009e03dc42286ff0dfa05944278857108214242ff8a6713720cc409c834d001e024a07bc2630d6616c400c883b008a0c9407b884114ce26e417b81370282215c11e883d03f205a43a5870f0f5a1f7c1ca8847001e024401d8849093a29a211ec137152629dc09c88470942213a0a0c5e9028103de2d8823f04d620f42f185d71526214442988470ad20e4c157874f0b31013e0478263107e1acc00c80f7108a059402782790e4a206c3bc41658dfa215c37f884f04c6006441d8045047a27c40b28847001e024c04880ef0076212425389b682cb17541ca875b10a503de425808f04c620fc35985b1003220ec022832501ee21040278a6713721c9409b87050ef209ec0b0814110ae07e40b4874b0ea21c3c38a87df0f460e54423800f0126059442785570925059642b8019107605944f28849095f10f425383c6872b16c42f085d50729059629a87028283006441d80450df6179c0078093012202e406e810a81ef09ac41e85e913e2) (ReplayFast.packedGroup 6 0x1eec3de8647106e0ef437484350c661a1264ec45b193a32ea660ccc111ba23ac1bf85e10c2e1612660ccbd06fe178465fc6b707aa0a7c0054cbd8d7223f265dc6e90c76143c65a4c9988b6085c64c4cb9996a18ec65bc6b9128932d635c893e99631ba431986b912362abc320891d19622462659c37906dd32c630e85c70b0a1a142d3837f070232be210844e990b32144284cad85862cd2655c6ed18921ba417d88bd11ce0a2435c86af12722abc320893b0b9e24da642cc7d109632144264c9198921ba455788b90c8224a414489251917173c3574c8588b632146488935115a224c25084a3042e2a244808ca71926231464589429923116c64888a30942128c44d885d1926229c2b48ca5112a32a4651c219190d324622d8c910942128c41e82171512329c6548833101615a465188e919262372654c2a5189a323462e4ca78d620a2414788629923085c35c89310ad61f6441886e9155e19044998adb125d321622d8c851921329614786b0994715ac6468c9a990b321441f4ca1808a096a642cc851079327e1318220990b321422d8ae9193b20cc0ec8c8299371ae44394c85842e116c6428c9990221ef46414c8590b2321455f881d0ad6326435c88ea9933275c64bc303192b1ae44604c8588b63212649c5d50d59324649a888911462a2410b88e50d7224c42b587d91062275c62488ba902707e44094c8f842e1f624dfc8330e531ebc4df471f8e521c7a646c29f0d61322e2b48c899892321e3ec8830990b1edc641c04f090d03ce21e80f30a95320648389050a06240a209c5450a8e104c63fc01b0e8203ca544c2fb15122076161881c98fb31ec4908511122931ee2838509122531e610c824698ef11cc1b4849498eb108c21683d698e70be4162833298e321fc2e088ec98df00f416f823298db01242454c6b9182183445e4c6981be0422633c3810b1531960f381eb022d318e0a885ae98c310b4214836e98bf21d44388b9910c931764308c4910bd316e25287b494bb15b452e4c59926213544934c4d9756313262bc2fb060622c25d5c6ed18922eaa62acc4918a7230c55788c098a318d42fd4c4f946a18342b84c4d918e265c4574c3f987e2514306893a989700742974c4986061bb2296c01d0a6114ae296801f0a55311e0748068988b0dec1e9497f92fe24c2621cc4110f609b442d4c4184ee09ac42f4c3f8c16183c49c4c3d8946151a61dc92d09aa248a61cc9a3112930de4358049117130be48984d51229203e4078c2f0d9930d661984fb08dd30ce23980c108dd30c6031825a985f1b3c16388a309aa22824d7c001135d30b659186cd0c1e2292197c2c70c1e268c19786ce9857004c056481582262052382c26305360a0c43a88c301e21c12614c85d184f0a3c44a4c258b662232564c8bd051e21ba4d7c035105f08d411981bf025d203e40786cc90471754359481d842e09c410f481985f209ac19943ef87de0dba40bc0f104ee0cea40ac1b30259204e10c82f904d604f41238a990665203e46884d5119d20362db8ac88ffb12744d747078b661c1a0d8c1db0361006e3fe801a8e53205c39447a7903a1e9a3abc81d0ead202e40c880e8fb3208c40647c790461f1a3bec8230ef91f16417880a8f2720bc3e247818f261e0239bc7930e6d1f263ec87c88f7b1f643de469d902a1a72408c8130d39203e407869c9017202c34e472190221a7200dc7210035308e2048016931f09a44c74acd8b862b32564c6a715911ec635287b096f315a45bc49af8d4a26ba4aec69f12b9292e34f8a4a954315b45504c2185422f2260fc5e314852f561508bd497270a1c5c94b238d462c8a57dc5b715f5268e35189a2983b17843594c1b852a136a5bdc3f916f530662f186b29407093412481370d36280c2d641b18362083a60bc0f104e60cd260ac01505e9304e1d585ae982320b43754c0f8862108c3464c0d86d216aa403c7270a951fee40387fa938b04dc4e2476590321d921dfc45b077d302e28889048fef208c3fb46158c26185400b471b8e36006a604c1b7034d2c161c98b04980f075c0ea8246980b14343764c038a22116c2424c018d2e15c2054c0a9000d2ffe30586ce97fb13544824bfb8d0e100c3464b17887a2c5c5454bf983e20632402c805100e1f525fbc0df06c92fd610a804904d2092c565848a97e7191c1e24bf18f2e1eda5f7c66b0fc2200a5f6caaf17d703dc5944be98d9e2f9e4128be590321d941124be38ad224225f0c69b0f692f7e304890c97bb009c059804297b710d41c683d697b318cc1c685a697af20b43364bd58012024a5e9c4d50d992f4658c86ce979f27243da4bcd81b601b25e5c13704952f262f586b4978f19043744bc5873612525e1c72d00f92f061c68bc097732ee42ca4bc1886a0f4a5dfc5e30d5d2c56202838a8fd32c543f44bbd87da0dba5ddc45b12092ee634b8488976f19b43678bb58f2e20023a9c37d0b0918b631087528c5718ac00a862c9767053412c4bb18b822ada5d7c21906060ada5d6c95f0dd62eae17d88b0966f054c130431d8d2a1a4c0248b37174d0b2e07382ca86370c7400e831a97532c5c4af4ba7809212942444ba58d322d665ac86ea9747166c3f6c7ed10322e8641986ea973f0eb4210842f0d112e7627a84f3002d13c627784f1002d0d461a8834304b12e6e075831e9733)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec29b85090a020b1c184884b19e620ea00cc019107914fe41487d70a8d006635b8019060609d442082fb194d01de2ed84428033356410b8cd7104a295c59187690a7e1cd46aa801900ed356652b87690e6a35546abc01900f5355617d883b191a21126a9c8b510ce33cc4814d5186fe16326a7c7691a9b1cd403d4d4b86fe11ba6a4c37908dd351e4bb87208837145c20d4d458eca085c6a1c2c7044935064128d3f8f5e141269ec56b115134ee455863b114d34e64548637115534de1c683bc8ba3174450d4d358a12345a699c92f1a6319044984541926618dc49841d58ed21cd451187670c8e25cc25481d50ea215041e34d2f94160ea44c44d2d822a0692695c76f106209243ae86ec93bf149c4ef4d1985863462694c7c5180f1f742b949a58a4e008a38fc3ab004507562e184610d2e266a0e7c1cf03aa059a026c249180e1c7c02641938c7623a204ec09d134a064a693c8e7196a176c31d88ec9a4b24ec31b89389a4723ac31b88ec9a4315ac48d4d1f853e0a2442f4d1d991a21ba68dc5db0d5d34663888c169a2f115c2434d158092216a689c61b0b1534462e385868d6f1adc35d88588e231c443c54d0f89ca11c2686c13d15bd342e32685a69a1328943b44d078c6e257a682c7811071340e35c89309a0317242ed8cfd925e18ec4994cfb8c76257a673c6470e6532f64f98222941f283c6414cb795de21d265ac8e70b9223a2656c43d095a1512641c4a908c91ade35b884e8ebb140402284928d6f20fc64186b719f61d7449e8c978d7224e23cec76519591d763ce89670eb91e76283892b0d72249a3aec21715121d743ce88ef0d620a2413188c519ce31223ceca89196a085c6498adb0d6232f465b843d19fa1e7441886ed192e329c67fc4ad078d33f61318a268ebb15a454486b104c633d43a588310dda1ba43af8307060a18ec38d816f03f71d740fd4cfb8d6e224c4fac6b9111d1ade64186b710b227d42808507124615ac35684910b620e3467a87eb10022a34492895915b623d44948609195710f431b866a93eb259c655856b13ea33ea655ccab10661d9467dc6b104c6295a67cc4ad19ef03c403e4cf5957615da679c05d092533c6161822099df16242c281c1025933b63dc844e99d707e41994ca980ba096a641c6b70d5a1ac42ed85c9190624ac49a88ad112625244a18507195218ec46286e905120a3c41c88ef10ee1c5c1618ce383f2205a641c6ad0b92176c2d886b119061404248838d19c6141c499892f0d7218ec498856d0b2a25dc41a86eb12be0bec45d828911c9338e49489250c761ae4493856d0b2a25dc41a86eb12be0bec45c828911c5320e35685e10b92176c2d886b119c621e445188ab114e226c641863b087a20cc41a8acf168619c40fc88990d720a24454889519d304f452e4ce799ae20ca672c85f053e22c2671c6ad0b92176c3588c831066098c10b8cd78eca088a65dccd7087a32ec4614cd791ba0a244594cb9928a10f447e4c858b92176c667843d1281320e3748cb9155e19044a046b7990a1adc641885899931f5c2a24c839906212a648c63b0fde2bba641cc7d1992320c44e88a31142115c24d84d30fc61bb462482fb112a110c44c4c838d7231f410b8c8319ba324c6488457093624c4663892e99232414485890d08b6331a641c6b918fa3244641884e992324144938457192220cc3d7846699231bb464882fb11c5320e22d8c7d19061edc3de8a05106e1bb462482fb19c6110c66b88b499c7335c46f4c8388b6320a670c157000a04444c44cc98bc233746644cdf96422b8266eccdd120e127447b4cdd893612844784cc98bc217242ed8cc9120a23d4494892508ae2cea66dc9c90dd133262f085c90bb6116c6648933125e336659d88f69993116c2ed8cc919061edc3de8a05106e1ba431d890f19af134c2324cc988b617242ed890b199e25042698aef0fa61ebc23246b7990a31f435b892b126a247c22d8cc90942326c4804cc999921ab266ac717107132a6624830304ce04f46544cc98bb617242f08949128632c659d89008d6f1adc41f4ca995ae31e264cc39316a91ade63e82170d6e248448a845b1931327e2ed858699331ae44988cc70a1e24ba35bcc7d19321adc4428cb110661d945678cc9064a1ae448d86ad0b6217242f0891911e62974256813d194e22da35bc4a109461adc47a8c9b8bc21ab235bc21708b6326c65482fb05862ba441988390eca1c5c66a8c9f0d6d33562ed85e111fe2204669c1f904e20cca654c217194e32a4419877110fe237462b88b11926099c1238cd1827a23a264dcc9b198e1ab4667c5c90bc223ea64dccbd19361784666c29f0d6d326663e8c991095332640e88e0997f099c4b74c99842e32644438cbf11c60bec13882c305b62ba265fc6b9124e3244419877103b22b3c6648697197e24942e486af191a098c14488b9186e332e1818248997f221c3208ccb197e2a8409e8443117132fe1c68393197e23d2665c5b10bc216541c988f49993331c24389250b921abc6468289186d326664c883c998f15b432087d9198b20c43744c9999320bec13882c315d2330e4198c9d8eca2cd264ccc9d0a1e3262660c42f075932ee14488ec993332ec64c4cbf86fe32fa65dc56d10a5327622d8c9d196e2b6c2ed861d0b0a0dfc1bc8cb5076233041c985bd090a) (ReplayFast.packedGroup 6 0x38260c4818d03ba083a684c6a91336088c34b8d089c0f0a843584e058c762eda701c1f9103138061c98b0695631aa422b849f15621ed26ffc457136e2c845774dfd893603c44e88dfb934e151a410cae110421f426fcc5eb0d6537de3e2881e92db126c22b87b512da320a6fac56d16a937ce3a083349be314246264c238382308a6f7c61b0c32005a6f6c29b1bd700ec1194631802600443184de989121eee5a985988e6f04f402483930b7a2e9c3dd87bf0cce1cdc3bb816d00fa0cb41264de785ce0ba400b4de58eee1a726f1c407002d378622b849f08cd1ece22b849f0f66119a1dac369076926ae09e85b71355377e31986869bbb1fac2cb4ddb957e0872519c5b30ad22bec09e8a329bb30b14409419183a206426ebc1290b0d375634f82c904e22d225adc2fd042a2d6c4ad4dd38b8215ac31b85711ba32ec455d8800949b15ac5268b3c96932d943b285730d32087a554c7df105a2ec24ccc0df020d1ea630d8619046208d429cc0bf002d10fe375813716910736307869f0b6618ec5bc85b30c1e1a7c4cc81cc83a70a0c12c41cd8c76074c374841915521bac0e680d70b6615a4307869f0cd61c6c3d4857112e6209c3668539087d074e2d9860f0d3e074c4194aa98c7616cc2b4860f0d3e2aa4280863b0b66183c34f8dd10cd619b421a843d055e213c3ee897313de209c37586cd0d9e0c9c2688db5108937462d9860f0d3e266640181d396ca26620e6c63b0b66183c0e981cd032a373e3f4866c9b9b1aa416384d71701372e070806680ef1bf403b4dc988e211cc06187ca9b8f31bc4c849658ada25926e2c1050129370e289875e9b8319342d44dbf892a10b44dd4dbd8cfa159a598c381166136ee28889169b67009401f4ab3840e1a2a542c83d17d2215c6d98ab304e2099c5424ab3842e2acc111823b157e2a143c48d6c9b7320946dbcb65088136d637f855c9b670c0c17d8a848eff1bfc64645f38efe20cc2f94db1842e353e02782231a9e20ea2f9c2b50be61baa6d7c81f0f2613023c0c781105536b600f80689b57288c4084da984e608826d3c457110535b617d8d6c9b4b11c423984e91b470f2c6d0c3690709367e26e847099cf339c1e34d9d8fba0aa43fa89868a37170459e41f383e6146a6cdc95f108136662b08567084611426bbc2711aed356656781d9094a35626cbc6e9155e18ec49f4d958a4a148c0114d938f062aba6c8c2a90dd529364b98720860b0c1431f86ea8c4f189c5264d8f89d611c26c3c56d0fb135fe30485709aef0bec6b68cd50dd9327664e878a9adb0b0c6754d6991d225644704d6389ba352a6aec4a11ab30e4c2ca8697090935562e786b29a8b09dc6b34d1f906630be3d789d097d3006441f4be78f3e0f1a5f2c27701e20ce2560c13d18f12af62378a5786d60fe41c24a418b96072a3e1c39307791d0638b87da8033006442740f59aee03d209fc7970edd006641e8d87003204fa35bc5870b1617841c1430984ea088209fc2c7042e2f9c59184d9109100666c382c7042e006409f85010a0e142418486b70e822c64560474184e2099c6b646b784ea3562258c2c717cd0c2617d8c5711c62384679849110c603cc13a84d119ad04fe1638217027e1f0c376401b86fe11ca00ccd870032006c37e82c7042e0c2435b88570e82099c25847419a3e0b1c10b87410dd61f0e5f288328e830b1c10b863b0d662fa43078d908d6f0c0c68f830305ee14246c944b196323552184c275042e1adc13a82c70a6e14ec18440f3892611c40128d7e8037361c55e801b10621e5c6b1401b94821ba431d863d0dda0c141838aaf1892361c55e801914ae3514192845d1ac6207c41487930fae03cc3a0801b1ad21f0c3d38c7f0a92151c21e84b108b60f7c26047419ac620a43eb82f710d622e46c78ca911ea2b8448940f39ac620a43eb8305060e0bdc26a886b1172363c00d8ca911ea1d0461784a101e5351668f829f060635844354a419482006252bc6fd058e085c13a88571a8a0b6c13a832f0dd218ec52b4d5b96462c2c2a24d45858e085c14482db1892357445c4abd8032361c55e8d5b1a89364e420884b195220ea6a2cc491a3e1bf442b8d450dd218ec16388250d9e183c3598d9190a217244294d8f9046214a55ecd8704ea363c55e88329b1f361c00c86fd1b1e1afc62a4d8f8dd2215c31d8275065e0a2452bcd8f14ae12b43598ccf11f1295e13a8a570ed21cd46ab4d8f9046307442b832f0c7624da68cc2731a31361e41e80191b0e21626c6c4570909362e21e863b0cd536262ea8a1a9b0f085c37c86f51b0e215a584c05d1611361e42282fb058609c40fc87118e220cca6c2c2fb19a70b0c6694d8385f61bb26c0c267044535fe238846f1ae200fc1b484cf00261afc21383f29afb18442c24d7b85f6305e1618c16878304dc1e04d7981ca00aa6bbc01b0e8135d60aa85ae9ae7053c12c4d718166009c01f4d6f8efa1e226b6c8b110c633cc4704d6b8b96286a68cc2171a31006600c883e9ad30c1c1828956999708646654d6785f6359616280f106692ff626c8bfc9ac710345914d6189aa141c5918d5f81ee1bb26aec4d519af2c8c4128abd8eca268a35bccd71645006642786b700322af46ac4d5b9a8a20ca6acc2171582335e66b88249583085c5608d55842e3554559c04f04462acc4204d559646)) (q (ReplayFast.packedGroup 6 0x3aa63078ea896d31a7c5b44f2f8b7e3cba0eac5c303a91cde13587369bfb1aa46fe4c2f893e30ba542c21b1509283e3548a0e9ddb18d47764c018d4a30026e6c2171b992d263538b4896b709945ad496d8d5225b2558c269156134663548d189a5f35ac6974c4f8d3e313a760c56b1d8138c61398e308dab1a8c36a4b318c3e2cc27bdc6a919050c263548308951b15b45464b738d3e2dca700c5b91c013b7e2b58ede9ef3190437545d38ca6174a721c6a11c852076353881c9c270a147094d2d83c634b2784c4271e113a060898e809b9700a46e54f778f5e2e5a38ac715004539a60148e689eeb244469a891e9ee70a3c60e4f71860631e27b7c00102462e527b6c731131a01f411e816a9ed7136422b8ef09ed31a8c1648b0184ca2c027b3c6db0e050b6e35182da93ff27fc1e34f658a0e13542a24f6384ee05ba7b0c509155d3d7e2458f5d93922ba27adc05d050209727acc001007d287e3548a1f04453bae5ca8eeb00023ae27abcef115153d562ed89a8995717146554f53858e2f427a8c26904413d3e1628e029e9b263c4cb4f4b80760a5c11a4f498d460b1c3674f4788e2009424949fd826e27f27a2c73500fd3d0e2cd8f41842a3cfe70c87f29e7b1bf46664ed58ad23b5279dc267088227cc59a4f39822604ba600ca051576300279bc14504b13cd6000804294ef0be453b4f33800204445ca4c0198021182798c21504953cbe34f84d916d13cb61258f2b956a05aa794cc8d15a600fa793c003007d3c9656a86f09e472c443754f2189b21b3277bc5c304ee03c40fc843d0a963bdc3e94f1f80d23ae278ec50908ae13642428bf10d993c6e2b485969cc309cc7304d35893634d278cc69f1e2f18345994f15822204ba789c6a717d13c4617e85690b6e04f43f685969e1f20cc0ec8d16982318dc6088bb09e1b13540a08f0b8a0e265a784c36d075d3c1e41982449e0b14242518971159631b2781c6a305922c02780c45b0a2226da5dcc3931771034e37680d3090d3bfe14786b29dfb17243574efb808a299a77cc26d0d420b2410a8e1f1ddd3bde4c6816e88371f344f7841a9deb048c11b4ef38b8a0bae13b82ea9de31a843f1441d858a1b3a208c411083a19aa777c2fd12e1253e2e6894e867707e419d4eed8b7215b47534eeb846a00945ca417b84c205ec12d4ee9859208825b4c60f16d12dbe30586a116dd3b9e4bb883515153b9622b8c989dc703c45964ee189b22ca276fc6a50b7e35fa76ec5b914c13b6e3508b9909b23b664008ed78f2e2ca25f7c43d17dd3b5626c869f16d13b4e10c8d469da31dbc4b84c8788b6321c72f4ecf845a161a766c1370b553b2e04a8093004a01b2764c2f70dd93b1e01d8470876b0f5c1da83d8942f0c3c13e80111d8e02cc05c82bf06ba1b040ed8a1704613b1e13e82329d8b0b144574ec38bd20a343574ec18c1217ea75fc8af19d2235a75ec8391d771c5c1994eb984ba395412d4eb781821e1400180409adf0be410c88191ade0ad2757c235046202fc7574eb584623ace16a82d7002d3ac611a82310b0e162405f84071d5f070c00b4ead85320a6c0054ab9893e2ae2755c1ed0646007c32e4ea98d3e2eda753c4a519313a9620480c3002d0cbe34f832e9d47133c36180d9016202b2750c6e508ea160c11b45d38ba63a7e0a585a89d3b1bf4103835e9d3725643a180e900cd2e2e47788db1716231274cc44d0e02159a74bc035007a02ba74ac9a713a13a4e10a8265048d3a4605f803e9d1f18d44544e8d9582091c124813d009221c2560c91915822332745c40707093a2628886e89d0f0fe41f84e858376083a741c0b501593a060d981a49cff02e41ae4e7d85c20d1c05c82329cf702e41b14e79817a042273bc233046e0a640974e75887a2ea2739c457167139c628485448dab0b2436a41cf8276073c2cb4e6f850a0c3c5d94079809201e2736c423089d39ae2f486b49cd303840344d098a222aba508c6a70b8628446844e678dee1ab2732c06504c1398e22d8e629a13342434c899a847b011411e4e638a22121a730c4d91c621a6c64149e3808a278a72fc5110dd9397622d8503090d396e26c89d0819b1be435740cb819603343764e5983be083a72bc28700ba2bb272ac1e902b1394e0f581589ca31a8c0fc82c9176d393e19986cf1c9b1e5c3c44a038ee207645014e4b80920932724c49f0f69391e35084d70da1391637a8ada9c87116426b84649c8307e471fc43d0ce138f626c8b229c771e243cb8b449c7313442b042db8592085413282da9c6f135c2888d5f1689145e1648332871f145c1c7848493cb099417c89e49c6b18dc3754e338bae1aca718c2c90d4613641108765104a2d123d9c6a90f6538be2f482a29c5b1ac435685e3054538ae25584628e331164354849f13a2144438c41d58d5207523b6c07b0eda092a6eec13d1bb938a609e8bf587262fd2713c6fd0bce1ad2684c5c31a112f463518bd09c4b18dc4c34e2382ae16ba710c30b049203543764e1f946e088270ecabf1345386e11a833d046d38663bb824a9b9b11646e64e178c6a15b45184c05860e301270ac50315c1384e0a4831304bd384617e82469c1f19342e84e0d940a1182597c6ff15a505b62b4813d18f21dbc3b98abb0cce191c4bb857102da0f1c2cb860703e210d45974e0b80b6042a0eac1d50445) (ReplayFast.packedGroup 6 0x435461f90f51b2e20cc5b28acf207a15c449c8917126e380447c50f5987e25044a2893b123a436c320869f16f1401610a9004a1e725044a288911276230c320813d1ff943c648f8509126943be87681cd21a3434448b50ed925e142448c50eb923a142449950e98726246a873c8e9125e2464446893f10e23d84872ccd52095438e48f8947126a250c7fb8e00a1c324746fac941128a436c3208df4a1bf25048268944a1bb317c43950db92820e4c47f50d99272413449b50d79292247c4a3893d122224d430486a50ae21e0c7b050d5946a24e42b68936a1a718dc58b50d18a1224b2867c4d91259433634f86a11211432e86590cd10ce128c48350cd8936127c43650cb922a240c254886896df2454481891d123613645b750c99166230c46088bf173222ea863c3ff070543167f4855ea18707a419050c189ce11c285fc94309ae249285ec39308ae0ef41588810a177004c00a82f2a173025460c800ea16f09c40b545dd8bba072a322c13b0c8a165a85ac3ff080a159a7c4c56d1f11271e35289c6a16727442308459122542c60308498a15f04744c450ad929a00ec2388405173a379c0928238a15717342d4506d874641b2854c60b1ca1429e2e58c229ba3146c3048dd0968325245a08934a14b0b1c7a487818f020ada851c6750b0d42862698f7a850f0174143825ea13f11cc619803ea13b1344237509b8a9e11ba84cd00108e241dc01f509780b2097a6e6c8c71b9a23ba84ac3a9000d424e1648334a1230c54189871ea11f11442b3508d80c6124a845c205035142263298022a10f18b43444ebb9d7620aa842c27f1765420e0fc8bb694b309fc52c4fc78c163f1a840c1550e3e12621f0c3e108660ffc1b7507f858a35943c487970e8941f60c581890372083a83dc27f1f0d41e683c80c12002010283cd077008229c65388016a0ef004c05c9072a0eb0bc400980bb018641ce228855ea0e32e540208011025d41be0dc820ca0db17642d6506b88420eb2834d00108e1419e0918234a0cb04ac757858aa0c70e7c24b50618fde152282fc4570e5526460ee820c85bf0b7c4c8505d826e04f47ad88bc9bc711c423780bf1bc5416e01c80169c730b243c58825066a2d140778e38a0b31bf45555057851e0a3400550558bd6414e14686b29333159c4cc855ca0a30514003504f92320a5448b81cd143a247a066c5d5019941363208b4b14b9412e0fc8be4a093046c11841af903a1a9c2b481ae998316a466085aaa08f048c2c542ad906620c43fb880b055a17f20d1c1a300451a063408560a08b190448c42d385a60b4400b50438b961c52820c3930a2223d281fc5111d4d40f634f86a3114940ee72f892aa073153c27b503789ce138c00b503588b6140c4db5033817637aa80cc03b203140c60df8132a05f070411b502d885a10c454f502b973a18ba814c1291bae16242038eaea04f0bf44765025917604f449750238d2a0bf41244b598d2218ec2dc8b58a0431a8c542501f8ac215942008450a03b2c1c4bc8248a0371bec55550199bd608d46e39017837e030c17850158386070411c50139ace4046726841ca01f13645b94f218d423c827c1c25d0b563e0c2d4500d825208d2805cbb50cd540262499007804a019a802c26713ef16dc2b486a713ed400e0f58156a00313a427680169fff12844db4ffd8de22b5478d4ffb8c763c940ca4ff985fa1bc20d2c1e503493dae24d8f6a98470dfc6a585850b1230cc6114fd9853a38cc4538e6b11561ac460c86f91fb13fde4bb88350c762a2a7fac50916753fce09e85bd0b3139ae14e86fd1cd52d4e1c984a51c02122e5a9848a9fe3109c1b683f09fdf175c2d444398bb210e27f6c06304c13fae00180689f2f03847cb4fe98172041a7f3c60b11513f962e385a89fc7135c3664fe18b9616a27efc39f09213f7632088a89fb700247654fd9914a07344564fd781d63ea27eac061000d3f4e01187ad000d3f4630384350d093f3e003815100453f361818219049d3f2e22b849d16e13f26228855c9f8f2d0c3364fc5961e1b327e1cbe9112d3f0636680f7132d3efe0e688aa9f7b155408186150d153eee17d88989f7305243d14fb7967e03dc20e4579904a2d942bc4fb582aa16a27d9c7d910621bca7d8cb0f16e53ebe37f88a29f5b0e4c7d5c64116f13ea628f80229f4f10747d2c0f71b051e9e3208f1087bf255c3d383de9f47055414482589f43225c10c889494a709945294f9f88ae3e766fb86cc94672364469887d11aa28cc4574f9b84ca09c443d4f9991b2183c4694f97805202b27cac899112a217444b8f9384da0be46b24f918b6a16cc47f4f8f9216229c49788e9189e21c2747c8ab1d1e229a7c6cbfd120e135c49043f7883e0fdc2294f8b80b6124a7c4cd47160d37ee25480f11bf63dea7c3c14904b133de1398cf6808f011c2ca4e1f9c3e25c27c2cb45104a1d945804f8381ce26027c0c1eb00453dfe03284929efb38c44344eef80b2008a519c60f14653b563528f7c9c2f16ec70b4a898d4e2a22730c5b51da9075613a81d48e6f129439b4dd38c12374a6f8c3251be1006610d80189a5f09b47774c4f8d523982558c21515612dd62e48d2e8cb717bc627465984d22dd228dc6a70a3513e632c80210cb513de27b801309f133d63538cf49efb16fc5f74e0d8d4a383279dc6a71e75))) (q (q (ReplayFast.packedGroup 6 0x16c42678c2b0bd612448a791491b6a453686a90d721d6073487650f38636458c0f481ed0b5e1aec866916905de16c48a685eb22de1404879516da2da24f28b8cc3f0d9d45be2d884cf092245bc2ae855f0d563a8c014825ca2df435438190d714e60a128a6c5b10d76433418d916303d207b42d790d5003a0bbc17b85ed18560a34267825d0a022a6c28e913b0dda20cc567914d220145b64a38d7f129145ae35d90cd03d207b40ef801d004245a4177811905ee179c2f4868b071630ac37e86fb0d5600548b284cf0636097409785010a6208c402e86ed17d220cc46588c711b6234444b88610f5e313a615c3870716000c6155169879e0ffc1c551679d46157a8b2c013002a0bc28b1c3cb06d20e1a08cc6c30231458661f903d0dda20cc4188b650f2e15c4367915f91ce0b244524135823e071208cc1190302008c0f28ae3026a160408b51579202251c4a1891f129221dc5a988c4a29722c445788c110f60b140fc905d8c6a182c5db4e299282224447f88c310ea38a448e4b5380922d4a0c0c0eb01c6133c35f8b7a826b1afc00e905d023200042d88b7b22ae04d40c085eb0bce1aec28090d505ee1bb4419883516ca2d0c54f893d21f624ec4459149187e19b4189910b83f2239a54fc57708821a7c8a54a9b8626094c1a0c7030d61060654f84ce826b455c08c8b7b003a41740028001070a0ebc009801507fe02b426783410a021aec86a81df03da007417b85b1026a1bb44198acf22162a6a09ac5010d76435400085b10a3a11c424a81350bd2046c0c086b10e063f64376883310622d943cb8f6d11a624ec49c893d0c163d227b6c6a70aed04d635d85b10bda04d4345803b045a1bf40338f6d22b34564469893711ce24e4496888b10de45767bc915b99aa35127b6c901128e250c44988ef126a21dc7bc84ad04ee03c47b68832a2b3435434f913b0aed455e0f691570796318a8abc11916f607a40f6801d000a000417b85b1070a004c00a8341015a133c35d850118c60eb428e848f0b9e175c09a89b922a6455661f914b1279454e89d844111a624ec45e8939125a23e473ac6371ce94176361905ca2a31404866914fa1aa4524376883316ca45362b88c3f2297251c3048948a293222c49b8939117a3de48a3cad519d145064a0893f1ba623a2845c90d116a237c484890f1216220c31b8f10a0bb046484585e120b944fe37686eb21d618ec876505d8232422c1e5800507120bbc1a280130682005400080ad099e1afc82e50f3a1aa0bdc189913ea0bb140401181ed00020bdc2d886bb18c6433486a9141063617ac2f38135052a2b4c37f83430a6243cc119804120ba15dc3ee914593de365a8a1c7010d15417649c888b126e4174826514183da318c17b831321aa1aec86685010b62179c89fd13b0aee234c49c893d11ce24ec89ec60b1f4d44ee4d887dca19b433449e86a5122144ce38b904aa11700141c383830b020fe41a0c341068b03ac07184ce8683008c57181e5022d04663618341068a0f441e5837f06f61afc00f80210646046418f4a9fa26211c208cc021003e000435d847122622a7c816908b0a4e147c08c85e720b5422e238902d0d76124408c85e71506416e14288db127a3c4c4564285a07a2fa446988d5039a236208cc001028a0a1412e908b0232416c034502da23e00f408f8016953f2a7c816842b099d44c605980ac868b007c361802106460c7c1a083450b020e0488f86bb226244cc293851f22731afc89bc5b10bb6178c89b51338d7e007c010832322620c7c2d891330bb6178c5419137a1c644d43518be91192233446a88d711a223641c98ff7151944d6453889f114622ac7fb83e2a267007c010832319e603ce0798490a117045c8458184a263008400f80010d7e054c08b902d0352004405684cf084e10ac54f4345803e1b0c0108323063e001400085b1070a004c00a83f907fe02b426786bf0d761404293851f086240b40d4834521c617b487b81450236045a1a2c3450dfa1ac2897c947209a250a889cc3f1e9211044694f3b858e3cea1f1c8a7113e22a4700889a86830014889858106820f8c35b512d911a23544748cd3114d44ae04880930172010a894c56d0b2d449e49788d511d2229c60b8870a24b236447688ab1266346443a5123921e115c48e5119921a15b44855115a04a22221a0d1130b021b0c010801f000a0c8c18f91150bb61adc144801522321404293851f0d7e06a408b813704ae1aec00985e10bc6003c2ed80010b62438c86f83410462010c04891210d422fa446488cd11aa235c88d8eed10c14486486904d1215447e16f911d84fa08c288dc8cd08ae232a88cc01f000a000435f84cf09f202b4009838307960f3c21951178796124288ac5810042001435f85cb02a60e0c08b801503510d0685d834101263dba889c6c30042007c002800105ee16c41c482ef070e004c0568323063e179c2ea91118d7e1aec4eb84cf21aa1bfc280852721ae30fc86686ed106620c45b28797221f15c436690cfa19e2422886d107221743545b28acf22021a7c2bb5109a20a441e41986eca20b2d94567910322012a6e480891f128e2a6c4a15103a1aa40f42bb51019272245c49b88f921ff0e4c546434586920d1434550fd852637aa87dc9390c8224da87cc13d2099412614c9048a1c724048718948a1ef) (ReplayFast.packedGroup 6 0x47162e4831314c62a0c89b89a52301298e13e8dc70461273e47e893f139e246a2f9cf7911aa085c16385f31e91277e05a81810b02277c2ed85c90bc617848e28a6323821c0428e90f294c70a5453151aba246115c8d551cb8dda20cc4188835159e1e5c5a191b3239243248e386a1121a242c6748882a393251c462894319d2224a8e3c6d109b224345ff890ea38b36d4191802113762dec26791311c3612448e1d0f32383470448886a91159470635186a1113943ce8e090f3113d47065bf8a8511ae446c45788d510fa385c46c50f39156225c44a88a9113a21e487988a6a14b085c8524fd791aa3afc43e49df816a0c4c6da81810b0204642e485e30bc246f48e089df23863f5c89b51c3851208c47758343194947062e482890bc216042679131046a4604541913688ab115421951bf91b62a1445651bd87f20dac1c151618926458424851bb91aa18ec46c51b99f2e133a8dbd11f04fa0fe411a9131099d2b0645b8ac1110946ce499892f126222ec266888895370b7c11b40b58d7636d418f811903be07940c08581016a0de41c0800708e200d401982ed038a005a05ac0b50a0236d418f81e9063606042c082f70b62176c2e485e30bc22a6c8d9912d11b62444456913d8d522a12896d13d236e44b437691b51066127423e8acf11f62a3447e512d8d421bb48da88331072115c6fa81d9159e1c5c24283e3225a0e4c54288c8a36f46dc37688331072076438b91b508ae12748d788dd1192226c6698880a36f1bb441981d91a2e46d64669021113d46ce4dc8283008a08c416091ad1222247c4a489011286115c8d8c49d167546b689e86a1235a1bb4419883103b21e5c36886cf08be46bc30588fd093a246a8d7c91d21b6123289ec90d1196237c478890f1206242c1c98b59227946b635086ed106620c43d781d90f2e119c68b86cf224646ae305891a953707a418d851d153626e438051a99a3221da8d3c031005502d66da831f00422dec26786bb226211c405a519b95aa2a328bccd571075454e46b860b11b141ce47088dd11d238044764db5803e2dec1a240b5863606042c08119063e00840f681e916f6133c05a80030052097424991870b5e178435b89b9226e1aac1ff855c9513085c16182b6816b0c7c0108b7b099e44c40f481ed0b02001c75180ad06d20dcc1bb80b50b5e08dc24885db20e644da129c08d04a60252380c70111b6244445686a917d11c0638090211196235c46488d511b23b6c46847019156229c44d88a311523b6c44e433f91d63de447441818d860602172c6410de5060635d833f0302046454482e50e020c8c755802103d245e48a9851d230e1bfc2d786b1053a36d41e785eca2a706043808323004214c4238919b05ee14048aa85b122a546567638471200e00d484a84948e032a0c380818113be1404144847113ae0d0c8d391a906e246528d4c5b10bda438c87b918b02ea08c28d3d15505ee16c42ea85d70dda4676419883516ca2d0c8ce51a197d2463e81e918ea33b110447c8939111624b4655893a8e030604380828922ee11c41b58a57232b001c2f580251d711c060c085d514ae45da172ca8903020bdc2d8919d0e024654191802103da07a40ef91790d16140428e83cf0aaa46846468b2f234a441481e88330de643ec88187e70ed63f745bf82e49fbb3f744534fad8c1a3eb28d2c947118a22b448f894310ee19048d1c65915ae1bca8d0d1870b5d467e13e882ea33b2a240c09195064600840f681df089e1bf4345519b87960dc48ccc495232f00940035195a31a2a228c9cd591065464613a89a2a31f24f435388aca31b1bf44eb518189261244011916180c60e940034a89867e060408c82f70b620c7c18d802103da07a48bc85011512460428e91870b5e43548c5913ba2c224f445686a7227645b28c5c47113723b1c01a8068a31300d40035187879645d28c0c0210e0614c48c0918714d617b28c3c3cb06e212548c2c063000d460638185010b6229cc65285d7230224f44a388ef115a224c4a491838d4e374a8c0d03d22fa45845f4856b11ad2a260c0831f22f21404010831b05ee16c48bf851d0bce17a42e786fb14e6442446d893d11de22b45448892a2ff14042d885310bce17a42e789bb092a011402e9159128e23bc4a18893126a21dc4808f7904ee12b45b1807aa2fb234c473888b125a21bc8bdd15b1b05060600f8180a2f30cfc010801d16f645de267913108e145d61b483aca227251c3208942a22323e445e8939126e245c5a9886e889f0f3c1ff844e826304c40e24e238bae388a540c4a71229133609e8964867f1b0c35d8a8122d2458c177833f01c6133461580230866179c2ea84f8867f2a0417782f70b62133c0758323063e0cfc2f385d52222008a19fca8105de133c075831f064604641448501219a45a417b85b10716008c00a85270a3e10c419f910d22de1bb42eb8833106204bc5b28797222645c416082311f85443649e89470ad6435a19fc289219a0bdc2d886fd0bd2173c345812f067e08c4886516b8726417a886cbe9221a236a6dac3491b6944c60139130a1e7086422b8e16950307a40f6801d22c60bdc35d85af22d643cc1898a80a2e71ac46dac3470acd2a0686685b11b6a14048a7829d150245be86a90cd0dda20cc4188b650f2e45b461f910e9b6b43348b4916305de)) (q (ReplayFast.packedGroup 6 0x232a934c93112ca24ba73dc0bf1cf5499e48a84d912054996163889ca4c723b417c88c2a4bf497c45a5261888219b4885d10b1115497e17c88dea4bb1364497525b91a6257c45e5259a4ae18ec4618c4911b1495e46a8c49117d050e0a18116a4ab247c5348910a4a7007432f525191b22c8c455524f8156001a926c1250461492e28e8490a49322f40e688c2a0a305ec3d1802520a1491e474920f11de49160e688eca4871e0c90c52419e92228a91fc4571a5147560bd827f04b205d40a28007004a475291ec42b16f5318e0038c6322ce3ea62908fa8a477231c17e88ae826b00f401a82df002e04d400352399a0a0ad291bcad5167d48d64708a8b11c948ce00b92318066001a917d131046d3e865bf8fa0a45b1424826522b923624c49048ae8a4530c0c45a52279202250c48f921f1e4a1c32912c5270a52488e6189221804635cc003521f91b60c0c4625219a42e0c0c90c4bcd812a26bc5e68090a43b0f3c2ae521b91b6250c4a388c50c82257a90cd21911a5485e90b88bca4333c5c46b5217918231ac599521587120bbc00a84cf1d4610cc06c80010046056c0d581eea427234c46b856b0aed4846267855f01b245da907c8d305f6239a906c8db05f623ba905c641167d482646b82fb11d5481e26e8754a40b0be44735203847e1b445b98b90a403236c49a88ef115a305c43b51ff9f2a228a05ac6c3016947f68fe863b0c6e24fa8fec9410c8225128fdcaef11b947e614a8232a3ef147c21949a5934a12428fac5db0bce0e128f9c1e503be07128f8c57112e62aec41388010cda25245b98944a3df246c28489309a43348448b51ed923e22b4462865910ed47ae0738022a3d3230430588c2a3cf18d472840b58d7e02d28f0c8ab114e226c8ec889e97eb2344457887d112e232446a88cd10c204f428484a117e904c654588cc816b02d42628130a33f1c9c577515389c2005a70dc8f3122a246c48c8edb123917ce8f091530d99094e4888457123d04c60988581016a101426882f70b62094c001836906e60de435d919f0b92178c70d8491238246fc8f285f3236a12744648a85113547964658a85113917ce8da89d10f561ebc4f7899f104a473c8f085f311ad386e26882f71caa386c18d828323b63bac1608cf3208b41148f186a11202247c4a191d91291478e478890f1206242c8ecc39316b1411682286d1128e2444480891f12862524320839308ae2e947c45045904a207c3d789ef23b211a422b86eb208a246a8ecd1d91219478659191df91562ca445451dd8c6616ba8edc23704620a040204e1b9c360b7c0208293046147667bc890a9cab0304061823684a704c42c080b5080a134472a84dd06fe11b4272919f0b92094c18d83231c360ebc248913684a717241bf858105ee094c89b8491071a474c8eb890112862d644a451d78d4622ac4538b591135474e2f185c917d2235c46d88d111aa236446491d31651094e53182528647007c19151d584fe08d28e9cbb517314746466804910c1473e1f188aaa34b251c480891f128638044a4519f8bb604c272ac1310b0202d420286b6868f0d1c1a485649b9f0a0411a41318d7e04c25b4cbe9050a236a559c5091f892a7e16382c511310d2e0158006847f234c52f88e6826302d426280b5047e40dc272846d09ba101426882f70b6204c41b885e70bd617542278253052a0b7c4d7833d8472047c00342538636081e3818a728263094c05a84051b4608fc24884e5206e11b426e84d105ee16c41c28005040e0cf409890d521c644fc87a8b6910662b3c8804131835a175c0988eab1c4504c64eb919f06960d0c098433d863e0c6c381801f0d621974128828d0b5e17b2103c1ad0b6217a42e78e55153e081c37e86b115a60cf40984a9f85ee0c7c18d80e71372113e8c78be911ae234c46d860d1b9d094e05a84051b4608fc273849109ca40dc23684dd09a20bdc2d88021003a07b40f481df089e2a7c001800506e216bc1298ab322aa17b48718dcf207a049470d4ab38dfa2aca129c31b0216094c2f68f1f8e0629aa129c5e90d16003c35582531e3d2a7e05a823f09ba10146d18491206e139417b85b1070a0f442f385eb0baa2a7c18d91cf191a2b4c8d251cf8636077c0f2801d05ee0d0c1a68349038a3b2c8d2811f135e001a8d2c285126a247c28491a4953f435417b83130e0629cc89f8285106624f45b28a9e8647008419151c591b6231447789431292204c4495173a2aa1b346da88250f122d942b888d3117a239c49d8f4f111536d68aa8db4847f1aec11f50d78df2323211fc0b5080a0e2c86b8501219a134417b85b10bce175486a9173129245b411f8942a2e745548669172a28322348a08936a1af02d420282ef22c645a41c590cd09a216c424891cf0bce17ac2ea90d509f24714219893d128e435c4a488930046374c06e88ef0dfe15928e7c0b5080a0e2c8b190cd09a216c40f681e90b5e43542f385eb238a24f44a3894922da224c3ee8dd3133e23bc18991c8a38b45548b9c2f71b9f43543668825103e2d944f7857121f61baa6dacabb0f2e1b348b640b58d7e02d24efceb3046d02d636180b483032b547bc411983f218d43058dce816b1aec05a8db50302160408c89df06f20dfc1c085db0b9247141918021000e2dec22883af22ee473429886ff22e5473623880250929) (ReplayFast.packedGroup 6 0x2d0c66590c88853438c8fe8131106620c441a88390ee22b3c3cb8b430e2e49bc8d98fd7257a43249598c570d2a317a1d8c6b7070217842f185c90bb6160405a85b108520ec435f847125c6356496c91672546448401c802f002e386c00385010a4e14a401181fd032e071416091fd25be4ada890cd712242133a951c51d2421356623885e10bc617242ed85b1226e1bfc3bf8d7125ca14045a991fd256e46d437492a310660b1c6ac52e5899e157420f8b7aa5c717842e48a83051244dc12d8c3119524b640328d71099e149c91052e197d21a4c8da9021113622ac4538ff5114538a647f891d115621d42528e28a5bf3e8437488330eca2b3c96f887d112e22bc351826704414b7e5f490210d22229c96ec87915e22252969c4a116754a8e7d091b50dd220cc3b28d590d464084110887d04ce22ba6acc89b114e356442e43b18852178c2e485db0b621afc1d8915ba56e4b6c8108a9f115635b645388791132204c44a43b18bb617242f186b7085216042f083810d7e0bb405a85b108e24b4c6b883b125461c0c358826325b2133c280915b11b6252444988ef115a365c66a8d6ca2b7456c96dc87d11aa236444b88c711ae18ec854515b97d21a8c43c889911462174747915b0dd14b6678484cb09214a8e563806525450ec62ed85c909f2178489b83b125b14b4e01c802f051e4abc00b80071ae6045496952d988e20e042f085db1ae231a48b384cf23ee14847f485670d56096c012922098d32dec265801f083e4312214c6b7070216042148b6f852a0b7c11844298d6e17842e485db0b0202d45b784290d7e17842e484711d8e00f463491b99c3644862948527200e0ebc24a4c698bb617841c091671d8e17242f185b1224231a28b3c451003e108c8bb5121870211c401e8017006a3b1c2e485db0bc2178c2c085b122ce266428086ab22ae2d4c1188bab058206d48fe8007106a045c5a1813721be36b4826860b111a2adc4744dad91d6230449f8813111d10a605a85810bb617242f086b716de178c2d88f090d7e2dec00f8429083e12442388ec7007a041c2af8c698e06438c358826323fa04c4419883510721dc45678b430e2e49bc8d98fd721924acc62b821918bf25c462f4b6f94ce0a0c11a803b006a1afc539870316de4a2c951806896df1afc2658f0916f612446d646b78bc2178c2e485db0b0202d435b8785237a004c00a83ff0d7e2dbc85d912118d21c048dc912d8b92178c2ed91c298d317842f185c90bb60a2412c825b13223e5c1ae835f099e1bfc89b8ca918d144868e085e10bc617242ed9121225a43ca8dcc51d1c3544862ed85e10bc61724890912d9c36147438051218bb647042e485e10bc616c489b8b9304b2096c09b8f97099e14048df912d25323c3e826929097271aac147899896df0ffc00985e1237a1e142f185c90bb616042b785b125b20a54118823516de0b0459792b71726386c2808c55239620cc41a8acf16863f5c18190c89c3746e42494b93965e4adc160800f1e1e010401384cf0a0231548e58b53106a0c0c5a190c896df0a549588eeb03a62e4c8db8b6f165e04dc28090e32242115c70d52d9802616c48b292c9046e08c4016802704c61aac1418999099e140495b8c4d106620d441c8acf16861c5c8d98fd721924acc62f8d67196a33a443f4f0f852a11ec1aa8ecb2516024a5b7ca6703a62e4c0228137236e2cbc28090e3150243848908b6f1e1e365a519ca33112d4b5e49b888d11d220744534b53919223545a988d8a5ab23f42668880a5a708440e24b53919a21844578b5311ad4b4647482f9117d337622b849b0f6125fe86a915524ba4b2c4bf84d9112623bc4a3916d03f218d455d88010cd925fe49a892d111223944bf82c503f23aa2503ca811192236c46888d51196236450388cc950333744798a8112054b3e92e890aa59b499c48f52cb92921364499525da4ba250a964c23704620a6c0204fa59f4a297a963c38d15194b1652f80f7167d4b0e31d8b3e971f04f45c752c18da22a7c44b8b45118d4afe54f9275112d4af636886cd1722182c46c8a5f11d94aee66a8b3ea573360c0c986e8a56f472456a921aa56b2b544af520b925e234490588e4a567235c4a3893111d6223c6a28872a56332a477552af84b2020c13052ad91920bec46e52ab928e246c4988e5b12194aa637692a7a412190494852a5885a0eba951c51d22ee2dec2138490a543182c336523585be0a441184c5598aa48d446b529f9fd2158294ec8d714ba235294dc8d9150a22aa94cc8d7150a22a294bc501099d00a601480069fcf3f9c455529585622022916c8d711a2235491688cca527236c46884d911954a4646a82fb11d14a2e074928aa51f0bf4463528d95162342945c0e1099d036629080d9099d4a2692c86e8a46b2abc46c4131a46a2cfc09888d08ac7408494440d981b2158a944c95f11294a1e01c8470a50b07f40e24193832623b2941c27f046143a60fc8d6e877b24fc47e8cb921d20ef2940c92f0e1a23da93fc9190f6a21c293ec91b0f6a21ca93dce1710b549e6433888319c6237a503c43d0726396c50383bca4ef23349338b22a4eb0b2446347c3916622ec45b843d0f8549ce4bb8ff2a4e30e4c7f9526f919a22dc47082f9158149b645989b7117d1f0e45987c3117d49ae4858903120e3ffc4785265a4ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d2827d04f0d3e24b449d88f9122e434c49c504f975e41268ce8c54975f140487584cf22ee3a8c04b801d041a0d7416086cf104a207c5b289ef13ce485c90c86eb175e18dc46b4c63a51601a21c3d1550e0629cc1c3893d1292224c477921f1822251a1c3c3870d3e24b448b850922f90e1e63190eb070e24b444488e51ba624c2631d15518aa45f4419883916ca1c5c59992b2870f43ac2848917110a23846e9891a826b00cc1778197016a16c409a85e70bd247d452b8013080a0e1c8c7847118c61bf44eb8c8d22422fd65f48bf498c711c435f918f18c6386c2938501075e12548e6803f00ba31345f48f1590662b3c7eb4c638d7e463c6318f07a31e4adc5f4910511a2231c4578f071199318e35f8c63255e04dc5f4922c98c700fc6b88001004a133c13081590a5b008429643878bce47d42f48b5f080a00540098a5722ca37b42388035070e386c2948527075e1254033828324490e1e35f8ded0b620e1c539833c870f1afc6f685b10d5608c478a81d3067b0e1c098922b189a1904876413580660bbc0cb80b5026a295c1c28013080a0cf485d8c630bda0a742d884710d7e41447dd91211c3614a42938023075e07fc24a808181020d727ddd0e321ea43bc87b4c638e0617b42d884710d620a3415091211ae24a5c1e5433d94ae0e1400984050bda0a641a085ed0b6211c476386bf23aa46e486a915521c643d4827833d18aa44443f0c8330d3e1f8219ed0ed0a12073449641358066065c2f5905b18c60bbc1bd85eb032e0a5416f89af026a11b419e9036826b318c177837b05be0a54238803d002e08c40d981b90269318e2f58033032e416c01987030bd6065c2d88a7318c6134423d8f970d7e43548fe838722e61a7c92d4f97928624f44a4889311de2314787c63b1e2131a60e688d298c700cc2f5870314e60bbc0cb85b11d8e1afc8fe8387026231342809116870f4adc419883916ca2b3c38b8fd72566196c845403385de065c05a85b1240e00cc2ea85cf0bae295c1c2801307fe1afc90892a322aa140428f8521230e008c1c3918f14662a0c4bfc97f18a928ce8c785cf0d7e45542eb85b10eaa31344bfd29910662d949098b330f872a14452475597261ade0aa8258870f367c35f92110a02455435b8035165e318c3198c4d106620d45b28b430882498449d403385de367c0cb92070b6200cc2f385e923ea1bec52b801307fe15742b392a30a021afc35890d504c602244cc829515060d5c8c791430c66489c88288330de648643ee87e7133e1dac7eb8303187100ce1778d9f032e481c2d8803314ae0e142f683ff24224a8c280838707961bfc56c43cb8d7e435489d920f241a4a440e690f4870f00d4597800722ca4122019c197240e0f3c2f58387146600ca1c4ccf5106100ce1c385eb079e0bbc6cf8197240e02d41e58039006602e42b3855f0d56147c2908023000e35cc1c443cb832e17ac1c3918f079e0bbc6cf9207016a16c435f897f099631a490e855f0d56020412d915a870f2cbc1778d9f006a00f40cb92071d8e17ac1e783cb016a16c44cc86ab0d7e455427c90d523fa31a48fb92110a021484374922110664adc5b28acf1fae422c34f857085df065c86683870bce17ac2ea87c316d21f0c0cb83870baa17ac2f391690eaa0bbc519c6ff0ace041454183899f424b8496c8a3285df1f0c0cb83870baa17ac2f3838900260bbc8b48755219a02d435f897f8b62456c2d88b930d7e096412d90d5026e3e5c267850125323c3c89d47c3832e0e1c2ea85eb0bce0e243aa80b50b621f0c00a90cd12fe356435f915521aa4adc8fe8fbb0d9a4a4c86785710fba27bc6cd508b917a0c0c8a44fbb904a207c5b28acf13de485c4af8fd69ab30a5417790cd14ce074c94581371e2a46dc95882310a020b0435f910d21be45c48a2881e92ff43343818a730d7e435495b908b22e625fc94947c3832e0e1c2ea85eb0bce458c8b480b50b622cbc1c486b7002a433410986bf09f24adc3e1850122a2490c62a47c38eaa48542af46b7802a0a0c0e98b2f1e2a459411841978d76065a1dec87b19a622c21d8d1fd175a20cc41c871706b6250444688e91c0622fa1adc79f159e46cc1de8a8d14ba0d6c86d891c86b72b3c3cf87c325aa04f41c98884832f17842f1800f0b92176c2c085b10d6e0e041d884d108da40dc26e8d591f76474c8eb92e125be0a7c646809501220d541ad80fb00ae07140038197033e26948fe838d12c22fa4973d29925363f5c971cb1d16514b867d088db1286252444988ad118a487c09e863b12be099c56e52df9f42210c96cd0211156229c43c885d112a04f431d91d984de0c0c56e895ea3af475c46d89431202252448f921f23b22fa28ebd1b523ae232443e88d111aa236445783931fee04f431d859aa3af46d481092e11136128445151d38bb6137426885e10b9216c435f84c5226e33cc248838d23a61a448fe8961126a250c480894910ee165421e84ad0fe20ac41e349618d221a8c44d88ab114e228c454896117313eee26e85db09a217842f185c90b621afc262913709220e348e98fbb128624044a4920d16b13eee96d91d70d463eea6acc5b115361374268870314e611ec35882630d7e10a411b84c50582124424991c5071a01148fe8c5f10fa235446388af027a0bf45d14c5fa3fa2eb441988350ee2) (ReplayFast.packedGroup 6 0x3f5c62b82c50eaa1aac2ab8b948eab159c23d80ef18860cd2341d1a52382473c54292da8553147437f8b6f0551155614a82308553275c8964081854e0074010850106d2001400185b106f20dc41ba82a90a6211c424a85550bae1a0c381808105820b7c90a46838d62381c14680668103007414e8fb903fe02040334555803a16c42f6855502aa1adc2d781d3051218cc8c791050dd115568ca83cba31e45544bf42a9854e00841b8837508a20de400e8501000616c428e847105521aac37f86830bae475c2aa83cb106620c4763907b16ca1e5c888869f140d1a0e8aa85010bda163c341803d22121d54419883110722d943cb87171e52251c449920d11de24f460889489e5316c4503869f11a6222c49d8cb51e9e22f2503d17117223c6442846838b621474280918f1466441401c8c4704b63152154cf290acd0a9e28085b11f52489c341921321de4434866835b0bd6175c54090d523fa475c87a916d140e3fdc8b78831054e0aa43fb898722d50d6e2d890ef221a0014001835b233a17540ac81d305094676866910d22aa0e2c54090d30026005409791db233a0b04367882516ca1ebc9558aaf166624ea909c5270a52008a877c0050bc617240ac837306b6074c89b46839f5214041b4836b000a000c2d8837906e20dd4341921321de175c86a90e323ae3fdc4198b65159e196c88050ef8e06489c2f68e23194a311c53390eea4271a0c2d89213002e4a1c2eb8fbb024a48d2943c683244e16c42f68e230512096c6318ec7250b463c78b90d3a31e45545f491b525324a6c46490d311a1484e91385b12426388c7dd85ed052231ba913c4310cb9484e144825b250e318a839d07311d545fe1468f86a2b322ec26c88b4a21f251c4808911127a4abc49a435b86d2001471185b123ae20cc418883716ca2b3c3cb87d723920d6c8aa90cd21aa443a1adc5b1159e46cc1b98a8106b62504667890b24ba2bba8a8d0d523ae20cc5b28acf0ae24402884d1d70eaa4a5a882d155106620c45b28797088224f449d8939114a456c4734e9da19a45048a891451f2e073481349a585a64a1400b42b18d760ac23c1c2df052a3a7409782308d0714a44d242b1a42e1afc36182b10bce17a42e785db0a02001400185b10d061e0c866838b002600548b2812f25923eb69548be910662d949094783816a485c002836b0d7e0ac436186830b9e17a42f385db0a020da42d88fad220a3b1c0e98a6702b24a2c010917f241e483434f8782a20b463c88284951e2e01743c14f1797d2236a3c1d159255248243c18f16a20b1554882883325513eb686a8135189a4adc419869f16ca15da341c5cf0bd2176c37e86829e4b43344eb8ad3256e2fa446b88c911aa2344469922711951a0e28085b10d052fd68c78bf48d071ac44eb82950d7e463c5f488d711aa21f487c88ae85631aec90b86bf016a1b0c1584555928e24044a1891f241a19047928b048563173c28e86fb0a4217a42f385db0a02000c2d886830aaa3ca4866838b00261ac415892df020e2e4c3ee829b256e486488442b1820a2cbc4eb82b09e53000c23886b101723ca404481068d07147437d85db0a021a0c8b4856685633e8415846838df611c42b386831f5a173c2f485e70bb616c49548833159e4404977869f231e29cc95b52ef96ca27b27d6ce7b1e511f9622f88f3095621a222fc49d093e2192158d0cd21aa0ac44e785770fba1f943e28a231f5a115c22f88f31c5621a27d6cfad1219273e47c8909095621ba158d0cd21aa45ac2bb87dd0fca267c3e282b1139e3eb422b8885123233a445b516b91f2242448b916b126d4bb6374864124494bae16f922f046e08c40518293008148be741922ea5d315ac5b38a4a9e2f483c78b920c8d031a042af52df93de4aa2500c8b51402219a902d20511a54aa695486e8a5971824957c56b0c6e3b52951c1dd03894a5e3769225155e409a942c19925094986473899711793eb6488890311e23eb4485522d88ae26da913c60d1cc1489647589971181487610a8d28a42f1b0c0194ff7927e23f448d8931128a47f47fb870ca42b463c8b6d0d523fa1ba4419883116ca1e5c8b8916ca40f230448d8ab110e51a2e105868aa3ef2234320888ea3af47f437451d591820bf44754bd7955e18dc5eb51d3885a10c42d751b9833a045a8dbc2151186146c43d5183a3fa2c3a873c94122e6439a8bec2151c2d3fd647e89451fea24c2813d027118545ce47482fd117d458e965890ea2b70b245ff5149a4da22da8a2c8bd11ce0bf48a45111a22224ea8a1c2cf21f944ee42784d91219255632d89551495448648c888511c2246c3d388b6972b3b2c5ca4e75a3fa478c37586a110662b3c8d24baf916a1a8446240338d7600ca177c8d310fa235480288ae826b483c8a44033832e02d42d882ef006604d42ea85cf0bae295c1c28013002a101473a918f08e21afc8aa90f72242450c14f802f175e44ec70d4bafa2aa463c5f4897f175e236a8a1d155231e35c4267913b8a0225fa890c28904b609640a99196a1ef1afc877d18f20a32fa494c929b11a621f444b9183118d39d62ea8a57070a004c20280150b9e175c2d88471006a1afc8aa8e751c3614a429380070a02008c0a881d32091413e65589389ceb11c435f9155006a3b1c1c3829518c6299c82788db1202252446289471cea)) (q (ReplayFast.packedGroup 6 0x73448f4a27842a099c6748a270fd5443610b87c49f7b080c3278fbca2131ddc12650f788ae22d21b1c05d14290c46169831106c543d60008040a1e723ec5e388fca1df233410b889ea1bf234410b88a2a1a723cc28488f69e83225c6c1889887d3112c1f44f1b85aa4932325c8d514be23a2309c8c914be237226fc13d1e810fa6309808107d1102e13e839f07362784911413b8276192c78d43e98c260fa426f840a9e7306cc79c508395763c62832c88b15e222f221fc04500f90f3e3208825103e2b3c4f7843f22510ab641882ad079d417e031839b000d3f1e59f81f91f8e20d2828c9e104b5413e00a9064a093235432088d6a08b25144988cb90cd53eee46c895f11853ee63fd88349f5b14244704fa3858a420a794c055000d1ea62bf87a89e4b00dc11c4f078c7622fa208c4110832200c5678a8c806715f40194ea3858e1f0274ec6ed0dd2409c31d91729d072d0c5cc4e238f2e256a6daca2b120135661c989b70b32115c2274a2b91e2136447b4a07842a226c938887893bb24041c9891e8e3704f4674821512f2384227fc9ef136243b47bc91ee89c3050437543cf8f2e2ffa1e5c4df22a50e2e09589de83f71c6c0fd43878c822d52193c889126233a445d419790aa3de442940b5837e0bd2040c5b1010210144ee80330b9217542e785d71456368c1c2846d09ca137424880050d7e1b0c05a9285052a20ba05ac6c30d7e02d48c790d3220a24d448f920d15d102d6381847b070d00ce35d8032815b09cc3d9403393ba00cc0408405015a0e2c88b85eb140e16c436186bf09a2433405a90d51b6a20c48eb83cf15062cbc87940b5a2aa43548fe8db510621bac906920f248e48248f8832712a902b635d85e3010210140198a070d86065c1b98369000a000c2c089dd016a124435f83cb09fe02b454184e105be4b22270c5e323850f2e2708e55079502b62d884d11ab2005c27f80ad25920b040e98137208a388c90686a111be0bec4654e23a3fa48349489209257a2c7489440ad85da470487980ad04c20964355828f00d2007c06d901e815b02b40ac4d59a56e356495e8e750d42315c4654d59a3fa209440f8acf13de41cc59f8fd697eb221448c891b116e04f48944b6f920e10f4478444f910604f445a433d91522d14475403381021374272903708da277420285b1067a113c6d184910d7e1b0c01983710bda3eec14c81250469113e1bc9216867b020426e84e508da277420284d10b62176c2f385e923ea368c00284910d7e1b0c5fa844f105e0a6c141833c889f463c5b78fad0dce113a5fac6fd13ae32345af8bf498c722348b98e8c972b15a43864b6fa31e3c5c96080f7026128ce30688e6945717242ea838a940f176c2f3838a93bb1314040497f921e22ac354929a8f0722444a088c3027a437a341c9490d3e24ea245c88b11f2413c49643b19122252446c88ab10ea09d466b435b960a0e4c24542a996fa227435288a482f70d8c355835c825f232444088fb11662e3c46e40d983ce078c2d740ad83c64a8a051cdd51049020605a85b1242e000c002836b06d21afc35d8081099e1b0c06c812f0552028c866817b0bd6175488b84f916d20f3c056801d06b505ee2d88c2b003e007494587550cba28ac1d885d702f6281c1e7d14d21a10ec62d885ed21a6299c71140a386d20dac00185b10b020dcc2e485e306ee0f2c27c922f25d60074051928b259228ac53382c121c60d6c54083b121d643b446b88c90563234476d88ca85531b0c2678ea30abe12441e783ff08a245a400f80210b0217242f1922f02b24704879826104b20a3c631412f81b20dac00286c3099e000c75183690b620de41b8849106ea04bc15485d71f760a6405680a3002e049491a8340815b02b48988e83002239da154c5ed22ee007c00e928b0cba388c12d8a67051243da097d1670abd03661b580050d86133c00183690b62176c2f385e90b9e0aa4615838b22d20074051928b002a0564515812f04c20364158916525923c1a158c5db0bce17a42e786fd05611a0654088db1202250c48f8935118a24441c985090432417a158c5b11e49036637d80d88553173c2f485e70bb60dac00286c3099e000c75183690b6212441ba8681055245dc00e928b02b2098419e8ec71e0d0aa62f485db0dfa32343c18d7108e10a9e728883c81031b0c1588501242e1afc1b48005000602d42d882a70042007404082a90a621a0c866897f0bd6175424a89dd00ba2da45398703051235640088041105d27768a789dd256d25fe2d8838b12fe175c8bf8a078eaa43348b789dda486475a4bfc015002643342d885ed025e25fc8b292c920a125fe8aa8fa320911d568aa910f12911a0e2d8858106e617242f1837707962dbc341828325611a0e95b8c55106620d45678b4323663f5c62b91cb17220b1447688e9173223721e5c5c90bc61c02154c081054e140400280030a3a0aa434185eb0baa435486685010b620f2c74e914123fa475c4199105159e27740e943cb8dfe275c1e54683a19a45a48aa85b107161a0c2eb91508d0700542f6812f00261a0c8b292c914651a0e2d88fa307972cbc1e542a981020a9c001858106e60ddc01084510bc6003c28e85010b62172400e91d7106620e45678717234a0aa483986830eaa0a0c0e98a67046204dc02282c1253a0bec8d647558b62) (ReplayFast.packedGroup 6 0x402c3665223a63621626eec8911186488c6ee439596ca0e526ecc90f110622d46ec88dea637065c98c4c6998d223625f5c93b127224b4867891717d63d8298cc851262f073442b531593a2033c32553138f5e118a0cbc6bf032d4c466a28a99171d4c3e284917a979b00ec14d8bcca5f72b5c1264cf599ea1faa884cba7009209bc88487bea54f1ef4408522188ae4882566c275159948866d58a689ab31274252886699bb0444003497d872625f24f6c8cd1196232446892930cf925562f3884712aa17a42ed90cd0ad2369c2f38a810b6227b43db8d59259a33724aac5db219a25543f54da79112245448388bb0726115c97d4d598a12356266ec5691096337442449ed8bb643344aacabb13d91d3e6d388848cf72784910465b97d2210a0cbc5db0b62065c37e865b032e1bf42ed90d50bce16c433d88db128e240488988ef167e20cc5678a8d0e1a0e34248891e8cf7065c33d80810df61bf42ed90d50bd2179c2d8895508de13443a74f3b81e201fa3a7cf3b0e9e1a7c901919b903e27bc7d5d22b0c8204c23a7c8f90e9e0e4c48b4f3b89220e343a7869f240620944158acf0e2e2a3495988fd19e63eaa3a7c93923361d3a0cbc85310b221542f388470c8216c42f385db0bd2065c95390d51e764a3432091a121064c3c3f58b9517e94a36466870d12ee20d4946530fa1061fac4188a5d1ef24c2e09b82f703a53cee248838d1e76235c8d08a7316be3eac47e4f3b8d3e3cea953c8d3211629cc8d05103906638e65b2899a944f33cc77549558bb643348f787fda5de20923a7c939241e3de20b6c30304de05b233ec5090ff9065e0cb84dd0aba11bc33e8080832f289c2ed85b1032e196e46a8937127e250c47482c512a9065e2ed8a2721aa17a42f385b10e9e196c2488a73071a1ac4131923f032e236c480893d112623bc456821705862b320cbd0d5032e440c49c88e7114a483c5468acf1c71065e3ee89ef133e065c95385948cb72164866865b11fa2374464930b11f1196e91f90cd21aa196c48b90fb2202483c22b83930fd64b965d287d88cb7433442a860d0cb62384466930d1f6d196e32d87dd133e43fa91fd0cd1222237c465890d12124c0c972474f8bb6433486a85e90bce16c43a78491071a48fc46d8901112623bc92188c4a47f04d491f88fd11ba2324985d30525cb18347db523f826a435479d8fab91ae223c460924311d53cee3068faa8e9f48643a74a278bd2176c2d88a2711aa223449b893f1286183459789d7114e3cec45f4a2793ae48fc2ed92e5219a17a42d8874f165e124456386b1071a0114131930b128e224c4628a2711594c2e7d0930f2616440a987d0d5117a234c44590fb06062e1a985c7dd0fce267c4b1876b1fae332c61c474f923e246c48b930d17ea1d3c32d53098006019a91fd23f25cb13743bf8471165e11bc6b892e4a47f11e42f485db0bce16c491f90d526164354866921905124c2446d8947122224048898b0508ae12741c987eb260e323c0228a6711594c2686a930911fa23c446488f908ae4c4410b8b2f11354c2614490d507264c2438687eb0fe22aec3de930f08ae12746508488a61f243478c8908a6130e4c86a930308ae127465093079bd204dc12c5219a19a4354984930f1da6487c38687eb15764862914d229119548fe98390cd21aa48fc48c891f1236245c986860d0ae21f744cf89e117e948fe17b847913c24c2491f53118c1a34a2984d0d5219a4c3c9848ed3910223f447888c91166115c7698ce8a61f4c0c98290490c82115c1c9888f25f62302986c64112354c2e49b893f121623ec4a1860d08ae12744e353098fda1c32983ca8306454c1632088fca607190448652ff8ee22b3c97f530191b6240444988ef248e231291fd0cd21aa235449f923f12854bfe386812ea5fb237c47888b5248e220a6e3cdc7249948fe49b890b123222fc3068219247d4bee10c8d471fe54be6137824aa5ef2b3c2cd52f585f23462979c7f50ffd3e7e26c8f9e8f030864162841d05f21e02978c8d511b2235c31a92eb91b221f455b88c6a5bf237c1cc8898a59310ac1f952c392824ac647688c3171e2242957c93f11d623045c7888ea557246c4b88872a54724c40788872866b246431a891c83930be44b8409d86660cd40e480c701394a7645d88b5112a3dec42f529b914a15a44534dad824a4a0a5c8cb911b5931462b68c50a50f03740738092a50b08fc7ccc6cd0da23e6430782c511d949764a08937259e183c3665223a246488c4614205840a0d72923c39324872e3c4bc8ff2a46b242c92e864aa45f232c2278c7911692806485844f1401488e10c87d8a42b485447c5217a276251a8edd1db1235485649b8909245a245a8f8c8d5119a232488d89b6a3df480c94990cf2276183420e88df201e23928edc8eb126221cc46080f100f1472e54f86cea38724f44cd89109b6b268c8ff4613920236d430951ad8a8e45b28cec91f259a238452f88cca32b184c480517f922a247c4668d6511c145be02b8006a2db239452f88d08f231e447bc516b88ae45a66478cc4a2a72b5438341bb837e06ec0c251518072367a8a7c7f71d8145366798f5b1952149c2948ae2a02b405481b51419e3640da898c1cd126544b64a488ef2586236a894c0b9017608ca88bc86110c6297c43b5111921e0734488510f923a))) (q (q (ReplayFast.packedGroup 6 0x313a8d4c8ef241a46a2991cd4125814c8646e8e2b10c54c4e48f90f111de37f443b4f7da582209440584571efa2382987c8d5128624bc474929110e2192c7268d649b6b315c6da887711de34644564db5a582209441587650e2e36d297fc91110ce237c44e92c11c9a35ea978c82516ca0aba975c91124be220c43388df245e2a646a252e7a5ce231448f90f110ee23bc739c2191ce54b9e62b8841108a3e9452f8509105621a438b92e584da3592946c9111206237c929c5091f491e9e496888911ca24c43d388baa44723544a190ed1f4a23a28d2c9111106240c433930f11bd27b64f688d28cfb22cc45b867d1179459e4658909120615a497e47b18e8e1ec28b0d1a11195451e35680758d7601d289cc917113e23844428dd11235449645286091151434e45288791762226283cd125121d41d60318eb8a05b2a045f4902d20ea227c3548902a0eb1a4c59d83930a122d6417d88e4a05b23c4354889a9e1f0b0c4c74ed3921e409c8924b7d96fa3b4c5f4887d115e231c77d8f0f12fd3fde47388d3114a2424496886f05f634627faccd51af53bee5f488d48f633b4c2b48be91f86232c43e88c911a221840ea869b0f612df646988a516fa0062769c6a70d4a227275fc6a5055d3a0e6db88329ceb1a945094da7a3fa369a608c6091821398610c813d04d62b7a6fad167242101d603a88529bb30bdc77d456397ea25e4560419784ce09d442f4075a446178c2f0803300ea065c2d88df51bb228ac249849108de11cc1c684d10d7e009484f8cf3256e47f42b1896120424b9a2b1c89710f2225445491470ac537d691185e1006601d46ec8a2b2271376691185e300ea065c8e08dd9237d37767d092d9112d37660cb8075244620fc42185e32041371e6a3870c98ff020423749af935e458c3aa81cd219d317e2538ba5a6262092583c1cd10a1289e8c7897f237e31a40e69021114926be8aa87550d9a3984413893b11f224b47418938898f18ec4a444298c7624ea205c01f24a50e4637f835e83e7236c488893510ee23bc456920d1a3104d656792ff17e901d60f98075006611bc2d8840b00ea178c0cb81f3006628ac35f92b70bc2134481b812b209e162c13182950536181c21491fd092612446d38045071a0e4462f8b070fd24bc203ac075053207cc0cb86bf0c560204515846f0d62138c81b8dc70e0501d60f981970bda102c2d886bf0c560204515846f08e600d409a8295256e138c09a82df206e43542638231023e001c1b7838d073626bc8fe85950fd625dc55d883500ea496a09ac13523fa3e5c0e68da6935f43ac3c1440b83e60a0c2058033209e40dc237440b83e6065c14186bf0c5602045158a2720aa2534237847314e626bc2718703205a3ae45c88069081612425c8c01d062a298e0ac81d2944f1afc31580811456289c2f64a2b89ba11ba513c46f14e6138c81b8703024a298a183c39308ae04f488442b19bb2232a0f9d2230bc616c435f82b1256e1afc15889470ada065c4a4863b2446178c2f08901122207cc2d8828319e6289c43b8f6f025612ac75c8063145624d421e8ba4856307cc35f92230bc617840cb85b1060e47f41588b2f09220e346d383910c162c1c4bb8acf106a200c5d692f087232e4446b42b1908e47f46d383910562182c8fe8c7f1db622ec95a91b298ff22d45b78ba88723369c46b888f121a485c49888c10d424b142538cb9060608644af813d106620d441b8771159e2d0c3eb824f18f2166c3388aef0a9a0354137839103ea31fa6d3c9451122230c8a38fba860f07cc91185e30bc2065c1418cf3144e3dbc0958eb900c60c1c515ccf305062cbc8b0907520f208ca183c1970d7e488c14185e10b62215c18388f111fa28ac3508d91879e2ca2183c5b1032e488c2f086bf03e647f442b823b08f20c1c34886a1120e354c5b784ad174b011c208c38d09210c1e2d88197244617842f186bf050607cc42b8cf31ede3ae403188550c160f3c36786cd0582134411980410166133c784849083e71afc91185e30bc2065c2d881f31292244448f8901128e46948718457093a0e4c2b687f10f7a12240228ff7165e4c020f9c6bf2446178c2f081970b6212cc183841123c607cc47988fd0ada3b4a0f9d1fd174a07cc46b887d1d7e182c5678b2f10064baa0f9d1fd174a14d46ee8d9112362fd456a81f29b2336446d34ddd8c16369e5978b90974b23644a2890f0ada1a846ee4411950237d48fe91e31fea15b430590d3251a369c6c88edb12050c1e4238bb925ca47f499083070d4239d446582fb165e237a183cba5109507ce37486eb060a104418381f2974b0a0c1c9932311ae232c88d856d093a3e2498382f717494c8e42a8d918ada38043f589770f2e1fdc41a8bff1b2217f2990c60b10a94b968fe8283123a2514487912311fe436c24e8b050ada1a8498387eb05ee4b925dcca8123fa37d47fa860b1fee01145dc88f711e223cc545931f81ee3c825dcc60b23fa2ee43508907162e240a7fbc9b914ce04dc17b818112c92ee630591fd15023fdc594900b104a10f40ec8acf177224527fbc60b23fa4b3458b884e9feb3fdc48d86971fe937d6540891d224643ac6fa531d853600dc08090b8a3c71a8491491e2a1a7434c5158fc4944f0a0c513531ba32e20ba730c1cd222223fc7308932a60f299c0229306a017) (ReplayFast.packedGroup 6 0x1afc0b488cd116e227c4348303058e09a4110876112c6307c560416980ea33347d0816911aa232c88d8897115e235c4308d87093e09a4024872f00f505a603a8ccd1f4205a445388bf10e20b1c1818e1e82d301d466686ff1092115c7d08ea3112a22a442e83031b0e01243b7816904913a8e22b82c71d4623042b691478d3a1dac1124ea3858e115c03a8ccd0dfe0c0c70f88731b0e1dbc35a8e6b04c63a3442d4e1f84d2387a507c859141e3a8c891c8cb11a23cf44664ea3941e47048918919259a247445b889f0c763a8a891ca0f1092213c79ec49b08ae13642848ef124b22a2a6feca8b1bbf257c45d45639232247444285bb0ac5283e05680751f423cf47358ddf10c2232c46892932236225c4578269141d377e8e08be898c7241c44e88b52452219c1988ad70cb102b603a8dfd015a236c4a188ef18c626cc2638b3f10661dc4661870b1189330e5c789fb1125318e056894311de236c03a91c1115a085c161934f18c63bfc43b8da90ec227bc8964c6391de236c45682c32382250c4628265198644b2056c075015a1c2c421884500ea087c6fe80ad228e377c35f8c629bbf1a848f1890b15260ac2631d35926b60c1c89191ab0c763eda183d35b23fa2cfc7db88330c0e47a410c8dd726ad04d699d924718ae0c1c09a86a112164bf4481430791d2237c47088b110c62374183887e826b4cec9238c431bbe1dc4937935308ae04d445f821918c5491e09482991d6104d662192471bbe1dc49ab81c9255e04bc34c887b0c8216f409a4ddf85f60b143c5882510660ccc20e86eb03e2181c6ef524790e6217c432885b0ada491a9a9c90b17124bf2056c0ad108529a624f8a68815b01d4056934f107e414c81040ada69e210c422884b107e212454f8fa100ea02b4810931310753a3e4558e8f26a622a29adc93f128247f49a953599216243c486930326a7182c7db534fa28e37f26e3c6411b8d4bf688c92fca62b4bac136885ca33722bc77c8860947303c4024826d147207227d5ca0513a137f642c8dfd12164b3c49789190d42126c98a4dfd9bfa2a0435f919b11a223342848fab139247c28cdcdfd0d7e212442786a109b2466c470930d2589466e22b84d915024d4a72dc6a109b24d3c72d8a5f116e20948cd87710c222e3c6eb88849cb71364350934f1cb6297a991c84f09b24c8a72dc8250f5e396a534c7af14d14d5e3b8880b0ada4aba9aac1231311469615086ae9bfb210c03a8dfd0e7e46929a8c49b269d469603a821f1bfa469442784d921961afc9a888e108ae4d4e7788faaa6a31364350919b14bd4d3e26c88e11162115c7788330a69b1afc49851a58e7e241c465933f234a3df614190289bfb087c7be91c11196234494988cd118e225c9608509103e37f44f788611ee631327bed1c100ea2fa498991c121964d2442784d91efa1a5c9a1534b90da218c434925389b2494a9a4c9071206237c44e934790ce0bec6bd8cd515d14d1614d8c1ca6871a844c192c0a6830a8460e533fa4be22d446f886704da241c48188df116a219c6b2933d9532072291bc8ef1292131c91b87069a8f127422b85691a8d087e10f8858999b1bfc666421f90a6087c98c533b85061aba0e4c21904da072299cc1cd22454cde2b2855d017a4cd606d8106843f087c8a3c6fb228d4c5e13a8a10a4432b344424fd1842e48826a3cd471fa14bae132826910c5471637d86ae86772524477893511b60b0c19d887705420a3c8e2433b8586085c13180f11a320be411088c5157e0a343c4833b11254b9646f925f25ca22d2718ce3110c1458646a890b125e23a4453916110e1488e2b4885098d308644588d6510bd087e866821f25fe2da46349331244531a68668b69226231a446d891111de48349758a27266622b2975c28305323e5a634d0cd16d244c4634916b144e0a341508ed3039a3fda8b5c263219a0a0c14c829b265e4baa898c935125a44c44974b69852a0a745b44f2f9e5e1a5c5b85111923e43c48b550bda62e136421489171a3e2a2a4e0d1111211087e86689c125fe42f4998821f109d4cc61318943259e4a44325930f0f2e33cc14d8fa11a5622fa10fd0bd25fe2704866821f11b6244449e88ef241a4cc44568f17266734641508876a66315a446d82830532231444985b7171e04f43b989770822166210fd0bd25fe27049988849219a1364960882b0e2e20943b882630926011410f8899112e359c6658c28a663098c866828305320a6c946932f11a6231c457887d1e221afc824532f89b2211452f882510561dc438b8d6710be2e3c42d528da5d6232a85ed2ff13824334911884f219a42f446d8911127a247c87888ef0ad2115c6c188331062202c6478219115a0a0c46250bda65e42f426c9327051a0a84946532f84c60a0c14c829b251a4a4c26c92ea94a71dc4529532d84321f643b78d2ea4474b3c911532b88ae360c994cc8f106142f635f923e938301d44e04fd188ae15a439089730b6a2e5485e85710c663f42989c2a10d654b9e665887aa51b210c86590cd25ce4a3297fc0750d65458610b8e309efb36d410b8f7d262536d644f88ad24a6226210fc263219a45846da88db118e4b0416488250f5e1d94627886119e63e8410f4db5a2c2098c86691a105420a346da5161a19a232c8b082a125fd4c9e8d08842a51b4a344655325819e)) (q (ReplayFast.packedGroup 6 0x1aec8e0850101f6233488d88cb11a24a4c24d868d10c22be48f889ed0f6e01dc5bf87d88d1b126c7bd896d0f5622bc4f787cd05122ba44f18d1681f7086c07d868c95f30a7c71340fb853e1aec8e086fd17d208242f48c0f0a6203ac07d468d84361aec8e086fd0a02432c6319147122a247c96692771ab62fa440f8435041217a44f78af90d19451e10b821b2382115c9bf8935058e451a9bfc4572196085c10d91c11bee1f143d592549bef115c6fb537d81ee3122631d1c10dfa240c6318ec317d12f565ea8842a353207451b8b8e97ab02b48d488490a02212c35484572651002600485eb18ea14c407480df17a94ca699492b8a6f709cc42f537385422efa9b8ca7b103946a642180ad10921aa49b8850104362fa48d4937326571aa4477932b123d46a6354821b23522fa49bcc5e9067d46a68d48934a6ef1bd49bac5db0d594dce37a91a58bd24692229c40308a54dc642186a30a02085c424936f08ae202c6fb88331b0623929b7c6c7259a3e94470468f8bd21a1a1abc3570d1d3d463548f5081f703ec1b251698c7645a259ac6a916690ab630582aca26f172489b4fc78c6e3f1a78ec6a11e393bde2568ef6a0eb000483a4b958b6a2e529b6c5bb099937863548de0a15b0a5c8564de39d4a378a50bc2d7142d44463549110a20b463c8824a698d5229a289bc5e1226d351e3528d469f3f1a847cf435384fa0d4a4bec4a112f9281e34c8a0697270a245c95255a38249526ffc4a71bfd19ee13e867a8e3709c438d521189ba484283bc0c120ed42e660e90b8985b40f46164da98d5236a27dec5571f7904ee2db813aa35711748d5531789564c5a322c56d0c8933de2548cf69fc71a847f14f53842e3d4a6f8c2a51be14536140914ca45b12749164de38386378a9b5c459214140ae204902aa06b128481a531582aa1c7a75bc32526291396272846e9d0f11b475b436b86d63a1a752c1c31d4937de10b86a909b237dc59140ad8d7602b29b4c6a50b660aba9b3d2ad11ee237444d8d1910c94d9647b88dd113635ec432533183b24cc296dd2db11b14d8e4978941127e294c47d4d0585f62cfc6828a88991f1aa464753538cb2230293fd27f117d4cce48188df10ce072445a5331809e34d282fc49320be124297dc8e511d6294c46e52db91da0bec83c527391be22747cd922ea2970bec3c84ed590663a3e39891789b4f369c4a041d5927622ac43a88ff03aa2242529c6091da90cfe37a86ac843f305c54c8658815b01d4056821f0922274c1c686ad0d66124c37d8263008a0cfc14182990d7e47f45298bad10661dc466592e7118a230c45f8baf0b76452a529c8d5118e2364457887d05fa04f42dd8ba2867f01d410f86b30d5a1bec4e991c1067e0a3435f91bf12fe294c46a887d0b764b6a529d0211d1e226219fc0ad043e124c02280750d5a1bec35989d30d7e3e848e0826314a60a848df897f25320cfc30588c7112e2d6c4574a53a382294c787c8db128623bc4568877118a3c3c8964a539f420cfc463889711b222bc46b860b16b50cfe8fe833f175a3a3c7db883314a647a210fc0ad00ea4bfc131821f05120a5414e91c11df61ab424984910dfa01141c68fc312fe2fa431d88af10fa04f42dd8f42a43725e42cd520b92f233a250fd1c11df63e847e18be911962324457887d027a16f450f421fa5fe4ccc141821f00ea1afc90588db11de486c56b9352a41701d410f80ad25fe1afc249804526660a6414d828304c63de497f933101593de6946920b118e235c457887d05fa04f497d8f78a4170cfc939893126462b5c90552738d4213649af9272867f315c458833f26c32b5c665535f94be39346b3528da51a241a95bc901256e16f4449533192161a849984f15918e3c54464433ba382244419d88aca6b345848f188cb120e237c433890d153e0bec0788790a667470497f86bf26b2236c488893511de22b478b920d26654d6697f80ad23824cc4249804526b233cc146935d9f86006446588d12506478a9acd1c126b20a847e18be92526231c5ae88aea6b3470442491e3109e4a0e26c84a924e621821a9c12925060d4c0c65357a6ae16f42dc8890a6af23fc2dd8880a6a7250c923934f918a2e3c4495323925e491c981c8bb171e222278ac8d711aa491c457887d05fa16f478a8f78a5fb491c97e92af15324aca97ecc570ada19047bc92c510662374458887f159e16f4578527390c621cc32092c497f3232c485890711be219c4869303058a0bec59f80f10f2220e413b871711060cdc0948bf8a3c7470499141699196242c4818867116a48a44788883089e01241c98fcd22121dcc34b9272815b01d405681691d630a543594dfd8b7622225e7c34302524a0a2c9c1231d61141624d8504849f115c865824f11aa234446c88af10c2142431d8bcf0dd1093e8658457049e24bc45f90ed24fe2724198424fa1963a8c31d8dfd1066093c10c885f22b230ba127c83303b21dc422b880b1de23cf48ac886d060601242448593049d3a8e79e893282d302b403a81691c3f0a243594ddd88ae3bc4545884e941f2c8c0678ab882d34704056821f141e216403a8ccd1f4205a46ee8919119a247445b889f10d20b1c13482210ec227bc67d4ddd82d2210c03a8ccd1c3e3f646ee4e1f80ea33347d08841058e0c0c70f883a82d301d466686ff1f42) (ReplayFast.packedGroup 6 0x1aec2808f550cfa245448f88b7122e31244aa88310d0a1e5c3038f208cfb1aec0568f55219a212428084570d023d5442486a108ae26a42f3884f09b219f410c881114461412104c6fd0d760a54056850101d603a406f8a6706c20d941608f55219a082448f92cd116e4df43684681926a2314340849b10362be443b420984121e542d885e70d7e48625fbc7eb1fe50d5e0568501112e227c4518309115618ec37488330d761ebc44e850511590c2635d91c117d217a45fb400990a6210c004805506ae0c2435d80ad0ad21a442808703109236d46508df71a86239479e88ee9bef4cec2d885e117731afc5dc90e29a8715b49a68d4310b10c2644e86bb0611350e348925286af15a434880ad0a0214b45cd83570d76212465085db1b6a350c14181d30b2640a40ac4db5a6de247a6a1cd4311ca4d444774d438d2215a465085db0ada350c6eb8db5117639844444db58bb6126c72d88589a871a4430386111f4e251a650c93d11ce24b426c8fa486af22741849377253500264298843015a140402a884906ae14b45cd80091942227c470891d03a6360c31d813710662b3c2cb85b11bba4cea650c0ad0a5a2e6c1ab85011a8632846da8a731bbb1aec3814db5914622645f4887905f63d0481682a910723dcc6a3c71720962172650c357015a14b45cd8d430a020a3465081d314ce04dc6a388e505f63fec60c892c9a8f011422b85010936121c0ec8833257132862968b9b051a14044518f41106607646508d349a8722ac476893314ce0bec5748045106633660ec8d3495634cc441949e390fe4db4458400980aa212435d8357015a140438183091562278c14d80090d6a178498c8f96996321bc45e8c0f8f6a2b2c0e44357815a1aec2968b9b0a020c241ab8a67008a303c48f8935241a3d747ba4c0f94ce011414186a126de115c5bf8a81090e1edc3cb86130726293c9834b7f8bce1aca1abc5011562278c004835711de23144498bab15ae2e3a1abcc570d420d5c350936f08ae202c88349e398ae278c48f89351202115c4be49e38d424dbc4f1835784320d5a558d0cb1562247c47788c51ce621da558d0cb0d424d2c9b7845710360d5e45891591f490c2645188ad238213646da4227a602247a07dc5b317621fa45784055815a03ec11388430d22147c290850116fe1aec184890b1232008c4a182c706ae23ec24e805512822a145588bff17e31afc49f4ab1904a207c0ec89ef1a2e495c0228e1280ab008c48c890b0dfe140410d8055040621c455888bf051201dc18990d51f7a0d92184c6bb0d321a442b4856d10920d5c1848c0f17e1308637f8c1e981f1bfc60f8a8497e315a434b8917127646c447c43098436015418480770d7e303a184c93d122e23e443782c7245a1edc55f83091cd6222a1abc6ff04360d5c5428bc9853a2f225bfc6bb10a61404424856d16fe1afc904891b11fa1bb44e4922c96ff140442486990d22147c2908b7f25722a14419876517e2155c9118d4311de0b0c6d488771ee60a847ed4bf19842212c534883a96ff15b4348922316fe181c30889471f4e23aa5bfc6650045089e42982271085283e31d8a0e844f1aec1134acd8bd61ab2507c5b90e19278e22b88110fb21ef4418922d13c5089e05680fb044e21621abc0550bce2b32113c21b0a42147c2808a0f10921bfc8e08357044e2fc46588cd916fe245c2f191b496ff115c5bf849d22d223fa66ccc21150932c61138a850bc617ac48b845f16fd2fc637f8a4315092dfe10b84570e5645a486d4227842e4ce43e2881f044e3d221abc2c70436283c42491c1042e01541ab8bf108ae20443de922d16fe176c2f388f896ff2b345bf4bf1842e21a448b8077116e31245148f5096ff115c22f87d90e5620c41c986bf21e52b362268e6b00160ed202ac6ff199a041414f8af90bd2003c765809501260154011804304060c4c73d4357858e085c1ab85e90bce2dfc4348885159a23ca5bfc45f1fa10d5e163821706ae008c4348b7f11e639ac9104b7f8cca39ac713860716fe22121abc6ff042e115c6a387c5103e2c8c7a484d10c0e211c37f844d1d320d5c7134a0f843647044248a0f10952dfe131880c941f115c10b821b265620443e287d90f7a207c418922d2396008c30389e32652199637d85e7089a19924f1cd8311b91a3e4738da910dd0806100868e81f702b407d88530d76210c348856916fe2fc428089e3123a247c31d8b0f24ed278e34b8b7f0d2215a42b68bf104362fa44f18501141e00245408cb11bba33644994cb18d2e32c44a44ddd950213645288ddc941f4d3442c90cb09b2283c6ee863b10e9278e2808907121e18ec37488310f2e278a5f8c21b17e2179c6fb4bf18d76140410d8bf10bb637de5fb8be897e32a0449e90cf242a0b1c5f886d0981f251c163920697ef1bf414e8209181e14c40758bf696ff15b45bf8bd58d7e246a5bfc6bb04361a4434b8b7f1196237c481890717d24d2417d800912fa23c25bfc859109e1a5c10d849b09b24d0a07dc0fb10a527b64188d8281f702b45ea884b01f627b45bf86bb1ab72364468863b0936115c46d92931ead318e57d889096ff27b407d85010d76115c3548b7f1bee45a44994b7f898e44424f6c0fb0a02232c48789070c761ba441887970d76278e10d91c112220b1c35f91c68d1b14fc36640fb8436)))) (q (q (q (ReplayFast.packedGroup 6 0x174147914d092a0f3435a4fab9e3e003c35d87030d8602b4280800914e6453435f8faa9e3f1aec78f514b81e20b0c8a5516980ba0a3c359914d079a12528b3d16713713eae8918fab228f241c45186a9228d448e46f88990d52448a7d5d2db22d2242c486886716de23c407884ad1f5545a68fe910f23ae20d441c8b430e2e45a45f493650d52390443c51699192390443e514da29a017414790752255459e5718a66a28f2fa4468512397d2231a68cd29110e2229c68c88d4a21f4d5c4a0888d0b8a23ea7aec783239213647ae49afa19a26ba883c28d177d37664a388ad11de25246e88892935f270486a8dd9135e47f49b150bda17a24fa87cc8e9209a23aa879c931128a23f44398ef7111d3e1e18b8f868303060454650bd928222343048bb0a05b099413588789fb723b497d88e69fa3449445549f184ca27c27dec8bd11821824461458d824e16327d5c54b0e4e2f1a7bac21510b933de44a88b1117633dc42f4cd999b245cc66c8bc723a93d7657792d511f53d5e474887f21f223aa79ec1270b0d3b6e0f0818a9d47070c17a4e9995c6097256ecadd0dd536ae6d58f7a9cf71bf42f384429ceb1bf422149d18c1e27440678f209ce72164730d31910a5396e227904c9c7f1ebc55c4e13853e3072644c49b11ce22f449e90d1191221ba6fbc93711ce222c49e89390b7607e431a8bb69bb324ec49b892d127a23e476d89389b6b237c484890f121a30444414d5b91ca24b44998931182222226a1c9371276222c2dd914499b347f43784cc38bd21aca651c31900be299a029c02d00a600aa4e0c9c11215328600980110c5d322622b84d916492fee008812b13152f562ed86b2979f176c3854bb98b7238fa509ca811ee6432a3a0c7410a99283e4628f7312011e5634c8e108d0b08544054665910609c445a844f042a3842327c83310061f4c2a586f1065a19c2298c1f910790fa62f5931280131b0c00443b599b21f4a158c5e10d69089e05685210a3e2a0c35d82950dfe1404866822700460ac44858919126e250c45f894108ae183c92b8833106207643cb8e490d9e21c4160810506ce077c1b042b18d760ac41abd10f122d0ac618389c1219a115c1584307a4922312158d2230559089e35d90cd015a148428f8a83052a1bfc2808227121624640118457040643541ab422795062124113884a8407080c3278fbd06ce0b7c1f48bfa844f02b428f82010d76433428082270ad223e445e922d13923122113c457055a22f445985b5093a39d209ac135108508062f383b4826b20fc10086bb044e242c47489430d4204d435f935a826b1aec11388e9015a14044a1890b0d423e9c30385210a3e008c37d85db0d0a199404785ef0269089e0568501044e15b434292b9106620c40ec879705620a0c60e8531141e48b45ea42b1844e15b434280ad0562212c28092b9106607642b686970d2248b435f88fd11d6251c2f083068d0b02b428f86fb0bb6023c1da86bf026a251a113c0ad0a02089c95c88331062076456787970d0a0a0c60e8795141e48b4470891f123a1a841628bff17a9283e47f890111ba1a841628bff0d7e23f23cac903121e283c4784685844e02b428092b910661dc4158868511c2247c45b86a11f4e2e3c30388850bc6375a342d2b9106607643b8922d0f2a1a845d788ef0d0a24023cac457055a2102342c5e119850ac648882b1089b178c4fd4227815a147c37d85db011e4cec1da86bf026a491c11343b58df6113435a8ead07690806429883f0d7602b428f85210a02433434288e1123e245c0118fa71b06443c303860d10661bec48d87710c9e08045398885171e22da342d223219a02b4280868510b24ae441887970f2a255692288e68f2b0b1435f91708d0b1a14056851f0a42140437d8a73219a315c22b86ed055a20cc4588023118a07647d3922d0c0e199445946858d7602b4290851f0046237c28090cd122248fc4e08fa70df6193c30382010cca29cc8b342ad84323222127c1290b2608260c6818903ba057a004c055015a140400486bb055a0824497890b1232250c1278505940a1412127c7b7106234d492b8dd90dd90826004805504121aec2b6824f0cfb1afc4a3424f80aa002410482ad0d0a19f4891856d0d224c645ea8849015a140479e88bb189220cc0ec922d11ee4d14127468580aa002410482ad0ad21bf43ca89d70d091e567aa88d28d0b01540048209055a14c42b48697015a14047aa8917117a24b4181849b15d225f441988f903b22be43da886e8a631afc88c43099f561eda156c2090d761a5c0568897113e22744518309115a126c26c8ef11a762a2a104c0ad0a020824485891911aa115c35d89430d420d5c29889410d7e24fc8eb91fd055914c635d8943125e242c350891908ae126c37e8077088624dc2d88a1286af235445f8ca324ad08261ab86bb041214c44668d5b119514c635d8209015a1404298867d126a252426386e9106607645678f75008a299c4dc82f7026e3fec2cb893d0b7637dc5e788928cfb02b435d850110921a8433e891d259a18ec37488310f2e2ca45ea467d8d7619f43408eb10b622ee2340c5e11d6119f642486bb2262126c35090bc8a631aec42c884b015a0824280884908ae1a84751863b0dd220cc79e880b043222ea104c8430dfa275c05682090a6210c421188490dfa) (ReplayFast.packedGroup 6 0x182c0ec8df683fb07f41884105999a0a7c0828ecb0bc6003a72dce070bda1ab26fbc90d127e48b447e43fd8cf60ff42c24c2da1ee22da1abc35712312da610a8f50963b21c443a81cd10dd25564aa88e8943f47f437549af8c160cf23d8cb1d16511c06042855e8cf716240e085848a4f47f413d4307860e22fa265c2a118310fde8aa8df712750f4e61692508013002436180ad0a52149c28081390d7e132c82c867b0d762704011913122aa18ac8668b691bf21acc2d880811ef245a483a8313001635cc003839b07a60fdc1b7467b8272002426590590d8602b429385010d76433a265c6c30272132c37e86bb1cd6323433d87b08d5f422c469467b8272132c37e8e6b0d761b0c03b85db1eaa1abc1318a1e89971afc26586bb135d132e36186bf015a140409c86bb09962a8472d44cb82721aec35f80090d8602b4294852705123e3c83a87010cf6459c24786b3099600cc1b750cf983a384c2f08289052a0a748e0897f1df62fa4005863b251221f44578953106604f42dd838d25ed1ec65af90cd1df62fa48a3929311a605943d84d3f9a7e20ca7dfc8a7115a3efc45250c984d22b727c7c28918313de676984d91e2d3d765678af09e2f460c3664ed39286224c462813d225d396e88791d7106620d441b8acf16861f5c8d991c921923d744858e5b12192c7658e8a8c97f310243174aa1853a30624d1c05d051e3a6465441398d8602b428081390012268c35d8ed31f1e3c5c2ed86bf0e7e2a8449788e9111a21c446a917b12852a862ed8bf904c64a348918f79008a12541c686a1189a20cc418883710721dc456787970fae1c5c8b592b325062a8486788b1229b04f443f5123a01e3c5656b8c4c97f3002c2ed8c1d1e2a4adc5fc86a10bb6313497e883309b21dc499188e49e2f433478b85e7189a20cc41887710f2e04bc89192351285448e62688330ee21ebc807916b224648a446f8883116a09ac917512389b2129c2314f178e7e1acc8668f1704c64a348a68c4d224620cc3b8916122d7234498188e4a2c345ac2548860a29b24d443b84a9224731344198771201e20dc3eb88310f2e433c46388e51162218c43f826f265d433e807912309b2433c88b5123a6062342867c0f12359403e46d934f11dd3e3e09c82cd13453b4e09c89a30d761b0c056850105061afc5e790d50d6616c476992a89e2f23a44468871259e09dc9874ed3a19a20cc4188b650f2e47bc8e149a38d8602b4280813913461aec8e08ed31e3e3c5c5f48fc3224622bc16d8c4c9e3f17a49894ed3a38207cc4278c4d106220e43cb87172582136478f49a38d8602b428081390012403c15486bf0d76268c78b8f8f23de45a47698fc2a01f1b0c09c937723821afc7fd8f171f1e3dcc9ae91609f1f1b0c8e08f170012003c8a68f8f02ca451a7fdc28d18313e3e8f1935911be219c139889c9da7209440f87af13de3e3c5e3890d126221cc62788ea934313644d04cf799ee23e275fc92f111216f41934cf791f64c144408f111165289e26c8a26978b001c0338bc49987136444a8a2710bd2df686686d10d9e485c30690ce95fb1e5c69549a1867a403c4d088e6944f4c945a249a3851a330a4d0c6cd168a0cf430688a4895f4bb48b986ec82cb059447884a910c9059625384ad10cd04e609c8a27095e059436180ad0a020cec419883916ca1dc438b8e8f15fa18ec67b89a326d22efa257c139144e1b0c0568501067620cc3b88e8f134212ba334c4a901e2152c3348338895f289c36180ad0a020cec09c816510721c5c2578afd925e23a4948888d209621c2257c16500121b0c5138139015a140419d88330ee220d45a18acf0c7604bc88786bf23663f5c9578bb9151a278c0fc838d18862bf497341658272289c3618165095e2df2747d2c311b133de9148909089e3fea5dfc8e7117a2e3c44549a3918e21f44698f11115d05960b289a19bba326a0b2c165095f377423d4165944e1b0c09c80ad0a020cec4198771025e20dc3eb897f228e059457786bb09b24b820b2c90b245249ca09cca270d8602b4280800902ca17ac5498fa107d23b4c19d883310721cc43b28771159e1c5c30984af1fee04e44d044af8d86289c0b28a9307d202b42808c1d04c612ba4d0cfa11e3e2684383838d092a011467b88078492332c94744af9f420cec4198765095e184e468890711ca21b445182c31b5112be19d88390e2e20cc78f87651f423a3c254886110c621743548cf0867749645d5923b0de1059635d86c3015a14045138165001a0cec4e090cd22621c0c74e883310622d943cb8613094e201c25782990d5e268c92e8942934716c475f44af894e201c76989a10b7e12ba19dc7031f562efc8e0826306763a74419883110721d943cb8717258247fc4d1929282cb1c0c150937308f61ad489885b102c9201e49b84291276201c43751b191be219c13688b49f57178c14c824e9e3f237c43388b5113a232c07889e49a334d9c464480791ce23e492d80f1087a201a4d0cd1911d112be25788c711ba315c4d044af895e4d9c17d89a0960324b449988f71dbe24c2257c63b1192129c21e8be70c9d059625788c711be23a447688dd18ae0592257c2a91092215c4218bab10661d943cf8b01095e226a580c2c316022102513c6c300121aec3818f1f1f5629cc8e08f172362458464d8a26a363)) (q (ReplayFast.packedGroup 6 0x4f7e4578f4911294f76467850711a14f3e45888e710c608649e753dba5d6091a7d1c41d1f462094447888b11022d9476f53d98256161a2e6c5cd1bad031e06380f484f309e412353d7953e225a9eac56b11cd38c64688e31112d4f4e48888cb116a243c44182c51e9e393436953d18bae2a929d9c8df11ca23ac46388e70ad64eca54ec153153a1aac12c53cf91c223ac4b8856b1bc94f363de8488a6cf4d9c57853cb8c421a229e4c5c70b4d4f1e47488fb1c8222329e2d25f27794f0e9689126a78345ac49753b191764ec412453bf822a055a9dec90711be227460b8866a7772404529893c836706cc0d348d791ae0be44605205a40a22f29dcc0f110c94ede0a38226a76b01e443353b391de22c410c8f9f11c14ec646888bb05f223929d7c98b024e005a9d6c5c90a3d4eae7e588dca6af175c9ab53a9918a456452f42f386be0d9416982df038602ec17953a7918e443444c53a591964cfe99f8910a747216c607887aa7430864395539f851e208a638cc7111cd4e76352885087831dc40ec8247078236329cdc51b11cd4e66498892d1146146c444539796de243a916c92f120e23dc916891496032c04483539584e63d4a97bc8930c1e224240bc93b125a21bc445910b102e239a817d2f711493a96752902ea72724f42bd8942947328e447345cb8b9619ea03cc0f104da01e2266c87110be133442d5391928e15ac49e52f7917a481497b538f915222ac5ff88aca71b04ac689538b922a2e54496538999da1a229c3c3790cf54e160908586847300ec11c5271927e246c47e9271111d0ff61588b7b0b0a32841fe53839292224c55b88eea70315f4040537f91762e344725241a482234210fc21f11dd4df604086bb0c551b5645d86d511450db61b685a6a6d325249b488ec8dab085416486d4a6f7463c477889311b622b40fc82c3042e1c428afc27110b53e161648f848dab2c6436a43f7a31e457c1fb5373821602e405e847099eb15a467a8ff29db7008c7c08edaa02b3b1c01d829b202a0a6c4a680810d654dbe34f8916843f236c46282f9043d4da643a88c31266247446c933da67a3e4a10fc8db11de24d44628877115a087c48f4ee99f42209441587650e2e3ba48ff4f1b85323c6a9b3c7e91c814d8e79f869b0e6d28e6496886f117a234c51c8916a6bb23a443188e111ba21fc79f88b0a6b74b5c46a4b1b8d462c6a9accf3f07261a5c5d34f3f872604f413780491e7e3fca9abc6571d3d4d461d6851e87072624677812d002a0e0a5d9c14d051a3e0c5d95333975e4ccc35088ef269f247c0e48876a59f089c1d08445259d466e44b88cb2336231a9a6c2b106da147a9a5c5d720a541c6838882ea6871a847d35339919a232c88d88af1c922182845d08b11bd4cc687988eaa65f237c44188f112123bdc433532b8536208a994d1290215294e2b58a52a64b442c1995279920e49e4487513391ba22048998864a6471dc44f8530f8f5a008a588cb110dd14c1e47782fd11894c1645b8c2d09094c0e21684310b4d4c0636686d10c1e457a97ec1e103ba16a297dc5530d59079e0f181e70b514bde48b88bd0cb221ba6eccdd9127944e689c891ca5db24ec43a8891262e23fa967c3d702f21aca961c8c511de0bf48b452b78c1e1b3a947c6750d5930560098c1485b70b6c375528d853e208a941c56b138d49de28f8ae3130216a2939c1ed0cb93ee62fd8fb90dd54976481890711be091445a43eb874e0faa90bc6f9148d2ace498891b128e485c559525991e623dc47f8f6111f94946486893112363c744a3524987561242923c7030d5932264848c89125949164528215117948fe2d585a703d6197291ac5d7029616aa910c657004507560ea8932a433243c31b890ca42b0bf456e4fdb91be159647388eb0ad63f6a28fc5ab1f02169a213c3ad130a001a158c42b084e169a113c5a9085e16aa100ceb726f505a62108564826b4c1447d40ad8df6469202ac00900aa147436180ac820b2da49034055801204143618055015a04d441f851f0dfe0a5435d82010562089c0b45207963a21da293c527219d478e2b685fca38f16ec55b51c3928625244778893118a251c2938ad526d946b65d89083100145a649e894911de224c6088946a2c307e443d5147928623bc46288ad1126131c8169123842a43de09e8adca1c316ec72850cfa48a23a2845c8e11162218c82ec4571c913a8e6508ea29dcb04f4101c63b15b9041600481050df61b0c02a80ad026a20fc280851f0a420a547aa8227119a235446588c90046234c24e85b50ad2080c8248ee49f1f1d244284f798dda03dc3674a3398d6475417e8a329ea333dc46e4ecb8092218a6fbc6fb0bd21ab25dbc00519dd0e463fb87b68623176c4d9410580121b0c02a8135107e2a0c08282270d7605a646988d511b2073446d41058012015409a883f052a02b429085010d7604140068f6f1f56443c0b486bf23fa3ea48ab8311176e07c41c882f70de620cc0ec8acf17ea115c22f8df724da392493f8ce910b52ede5db891d1236182c5eb4bb7a3fa115c22f90e11b2e20cc41a81d916864a846fb431182d21a848fe84f9221e056c16082dd03560c440f881ef05ee1bcc419883103b22b3c3cb8bf508ae117c6fb8bff21c10c4635083111232247482e891a86231a848fe845708be43846cb8bb71066) (ReplayFast.packedGroup 6 0xae34385cf089a2fec4d480a7133a00ac31680170b0a0df48ba8b9f0042082a4cec5a9044e4222053d3c90ca24eb2015c5cf000e00c400986f50d0e11342d28a4905060a6c0ab806b0042079c01580a5014e0fc436286110c091a1e2e780070bfe375c4ce851f004649dc7c083a325fa079c34386070c3a18b4308861f27de173c4d9803107464c5409b873f135235541319087008a372c24782d70d8a43047e784d1175e48cc47788e5118e237c665813f1e4148ce17e824d0ede1dd43cb8735246623444658f2111b548ce8d3893502ca45e28d3c2c50da52ebe45d88b1118a2ebc42f935f115d0b5e16b82bea10f00ac24980a70a5d1a1e34486870df633b24cec5cf0bfe11345fd89a9003a0184105899d147a42c46b58ced210d375e2e780070b5216ac329871f00c228f4858862d1bad42c604f91a69baf173c9198d54933b01842d28157216203ac533434580be02ac533802b068a00c44ce4b89971219d46eb52339a2217fc091822d000e35e428f80230746194c97e93889af301846bc8492a413226c7a988c8a40336fc4dd801f200d3a661478cf3195201744a8842d05963a62830c4c70dd13f467a9927517a13d1e759837b12992d364cb82fd264620ca51bcfa11e8e14042498045169a4b0426880f3146e1634687c8bb0a0e22e251bc4e5146e343a5a6c825169a20aa01fc03f18ef11c42398405070a000c1b48c7700ce03a4248403f9fa214042488493004a427c01f836900260e127e8cfd10ec227bc359829d108a265c4204fd18d660a74422825f0d66098c8c7883f043a0b2439d88c49e8f3e847a3878b0b1a1d9444a88b119e222ba7a3cc4d10661d94687920d2401343e7d08c0da3fe088416482c7118d097ea0b86d904bd1bbe3538cf08b1b1e1c4f7878b0ee231343ae880684bf163412f9313282e1acc14686f70dde343c006826313f61be49bc846f08e21aec6068f3d06d20eac1c28013002a00fc7a385010a5e00741078187026e1af435c8fa1252e20cc41c87710e2e0cb470882470606231a79ec495092203a4a064c0d82e63cdc60683849e6f004c00a803f000204ca2c6c25f282e16341c083791e6e11c479e8127023a48ca79ec6d70b0d3cde5ce86df1e791bbe12f86b3051a4c4ca0b86ef0b1a0dfc6df86d908e234dea089006969b1dc438b84e48b1b097ca0b846f173a1b7c2c646ef84be4c4c4fd86b3051a505c37b86f926f234dc24a8493071a140435e833b106620e456787171e6e315c9e186ef114a2d344554f3791b2234c38388d48ddf1bbc19d88390e2e20cc3b28fa118ae4f0c90488e7169a23b2196c32d117513967d084e49a6f011412f931313f61acc1468263282e1bdc37c93790d721af4371cfa123fa1b8c5ebcbad24761baa371c83310721dc438b84e5a836201c196c89510be22c46bd88ae84bf505c37b86f926f2178c2f586ab0bae1b8c856832d00ba33cc4a88dbf085a30cc272840f0a5e2c24165817d04bd0cb62d886f70df22f5c5ce846f08e236fc01c8045002e101c04086b921aa34dc19694129a6f47f43b9877112ee20cc66c850109220e342ca91730dd50cb68fe906128363cdc21e88030ffe1e7c4f78cd9065a140429b8d3709212f5e2d886f70df22f5c24a8491008a140435c91fd19b220cc41a877116864184a09941b1e6f3cdc47388a51fa222f2a0dc8a311ca3f4445d5413a04e23b445589f111853cde79b8a60a0c3226c46e88b31fa30bf44f84f379fa218247de91d513e223aa5ebc0151b463cda196c6e90dd60cb4472850711c50cb617e902723aa22e44598fbd1176141c21e8bd7065a4182371d4170dc63cde36c846e8ddf21c4437887510c2315c5a646e38bae505c35585eb0bc636fca0986ef1e6e2e74371924c9e6f505c37c85eb0d56175c6df806300ca506c24886f708e200f479b8de7283b493400b4f37880e0dd404086bd000e14bc79b80211735506e1b489bb000e008479b86bd063d1bbe2f585d71b7e178ca0980630dde12446d1801309e600fc23846ef8bc617ac35d85d71b7e504c03294170d5616c437b86f926f2140429780210dde1b64238520984e635ec161892d1ffb1a9c11046ef80c6003401f801300220e1410780050d7a04cc0c281370d7243648fe90f91ffa1bbc4384ffda09a48247fe46efa52224bc45388d50dde506666a8c16a82f2b3435686b11c0e178c2eb8299051a5056a0594131b7f36fc2495413a81a504600f80e9281f26ec248540da00e019c238800309e60e12a05c473213e009400192a589264a9424a54098092128c72e4d0f9d361d0c4ac802500c2343c2978c75086205e4836434d96120d3465454078256005aa02c11119812d262e0860f1691500e7c6892b126a134c488540182ca23dc255886c879b0f3400753ff8a46418a9fec7b727f328147214175851e37b4652803b1e961acc0ba818304b20d449fc8094a7f737b401d86e31bce0dec23b53f9a50e4ca29fbc5b10e154fd634f841ca7e72adc4168baca7e322dc466878111c1496e692925a9f9f133c3d080a71f9d4fbe15883f29a2f012c68b4753802e189c3a953e9a7da4fa423253ed88b2115c48953eb8f5e42ca9f4cf8d09a624aa9f3c29518dd40ce01e829b206602529f2c4ab08cd48e691c8baaa7c7313407b92c09c770b240fc8e3b06654f864678f491141))) (q (q (ReplayFast.packedGroup 6 0x22e4489886b11c6128c3b14a4589a2035439c84d51aaa0a6c2e789a9136a3914015877908e211bc01a803d000e3a6c3d68e8b14ae0e142ff801507fe4c3c10586890c6619344d68923110e23d40868c590d3e170c5998b6500a62e824d6c6c30a52386a3d0d2b30d86249a3b1ced504891d3e5f08d2e8d0f1a7c3768f791072183438b92b28c4b0bf47bc450b86d21d8a04dc6f50dca189404d8623007a11d473b800507090356722809d8b9e027439f89b513521ce406a9403086e173c4d48845136a500c01590cd0b9e1cfc285885f10de21ac2838f0d1f4a1834430850d8d8221ca285c5cf0e7e310c4da9403005643349af80f10a1622d468788af0952151c3e887970d9a1b04231450b81e2173c2858909120a141c7858f0d106e18343eb890d0a8e342c1d181648a1712a469f8f0b109910de43b88ef118a244449580f109520f062838279965a3c2a06ac7390b9e26a44da802b219a027439f86c304f21afc06a88252406216206ac859108643341e087710f5e11e406a8863116221fc1378345026e26b471588dc81ab187462182c514be2ebc9af87c1103e086466589ef1f4a0354026ca8f00990f0646f886723624d7c46542798b9e26a43618739136a00ac39f929307821cc421b84d904f2237c3c482c50f2e1afc5be44378e72173c4d4873f10ee224c47789110952310479d43c18f16216413cc4d925ca219a04ec5cf086e09e404e86c300561af44da94030b9e26a48668a0d18fa21141e0890310d222dc995899715021f8a1e0c5cf1352027436189b518fa1af413c88451082091441d88310f2e20cc0ec87af136a500c01590cd141a173c9958a81090a0e346858467122224245b9890c84f3027436186bd136a500c2e789a9141a31f439c884500de432c07885470f9e27bc13c8997116d09e603790cb164a210204ec9b50056173c4d4809d0d0e4cac865850b0d76291463e8263078209e448a88e51176303c4684279878231f4865861d0e9e09e43d0850d11ce1a9446f47a1922e1a94481474f919a232c45788c7119e134c5924279a19609e445888e1279e0864685838d1e0909e663e82790a1b303c28688b484f322dc10c82ad132e3484419864d0ee209e2286c0f1181e22e46f884d316590f0663e90cb0c3a217c430886d10c6219c437886910d6086412286a5190e20cc2b583c10c9a21ca285c5cf135200ac4da809d0d0e4cac86693a50e72142c430886310d2494c43b450ba19a187428593a50a122ba4419883103b21e5c99c908b1c924ea2285c91f24ce23844668c4326bd027630e8693185a1d3c506911b0d76094c285809d00de09bc99f845709b24d7c470450b922a115c483409d84a62834259911b185a1a6c349850b11be240c92e8909058a09ac284883110723e9c91c877d0e2e183404e82b68a17094c88d869b0d26115c26c88e1233a4b147d2826b104a142c286877100991a1e4da802b0b9e26a43d0829b148a315c540884f219a18742848ae9106620c40ec8797090a0e34685868723de4e4415688da98af4334540891f24ce240c4c1919c8f4326d401585cf1352391421b8d55219a098c3d0891f24ce21a4470935f11991e868668a810c3a322462b838d1a161a1c2848ae91066076499c927d0ad61e8262bd3a5150218742848ae9139236325fdc5111b191a1e5c486869777475417e93d4971322c476288c4941b2eec9f689028f43187410c869d10161ddc41982d7026e16b43198bd68d0f433445e88c110f622cc46284630b864ba230ecc57247513de3b8883317ad118e63588c485af31e48e8824c821b248c495860d124d028661b891280bf135c270404180820304372405391720bf4471402b8b9e00ac0918d1100a64a3c9e44053871a2b6c37d802b0246344430e86070b9e164c14d828304c6262c72a87ad000a26a433a8fe5026e0454029805f16e9014e72a805300bf00f423840539312410c42790cb00a61b0c050940318fa0b5c17b86ed106620dc3d7873103b21f5c231930521164ed45794053a1964e940298c5700be31e499988b1118a404c42f405f8ede1dc43cb88331e4243c4626402b8b9e1c2c015805f075200ac02f8369141a2b6c2e785850cea3f940ab801d026e18b430385890dea0e346eb8bfb0df626a46aa8263053608a4116810d09ee1b0c39c86870f411ce639c8ada8f4323143d0891e8d0f4e9426c8f21175e1a1c41244f7950213dc06280971946247c481891511c222dc48986a11e19017e2e793c91712017a7c0c9ef18992eee9f68bba9baf0dcc1ce8a0d00bd2fee01585cf17f62cc41bc8c33002d2bce434891515e62382651cca31172241444388e311ea21ac9f682fd2211328e288845b090a1edc0ec87c71066130c4ce8997116a135c462499d91de135c46f47a1920221dc4498911241a115c884475b923e240c35093f08d0f1dc40ec834510c22324466911b174d0d1662b8c788057173c01586ac80bf1d6c9e44053919a232c78e88da80571bec37a86870b9e001c2268bfb135200ac00f801d068a004c04f90b100a6011407380e900be055c2d485ab0c66193433a92c9075a069c0e582d7274a1b1421b8d550f42098c2688baf026220cc3b881d9199634d446643458056007400f86f50d0e173c003844d17f618b400b858506fa0fe41d68d0b0b56055c65183450d89) (ReplayFast.packedGroup 6 0x1ad637f86b4a33b14446848a028ab3178460e837f19363ab41ec85591a95465646188bd0b6622fa8bfc88f051a2302678cda916d222c2154c21b055233c28b6c8e3110e20744914cb1922e239c65888d2a2130a5450e50b1880e11ba844c0210641421e48d8c11110941c61418232a087412c43750138946116c592501190e22504497843b11f5400e7198a491e713f4e4d38aee9e0b3c145774fcf874617544ac8f5d98ea254a79dc6a509a632b4782c9a717093b9e34f860f17a5153607884ad0a993b1639f8c571eb601740be83cd092d3a6e2838d8297bf23e430488fc8ebf2f7c48446498ebe192420c859a8c6b18d48e3420f837a083a748c13d0dd62b7441986991eb906be10b81ae9cef398c2888cda9c93116c2888b3a8aa730742f085530d591cde9b186970e6d082e284820a9c8b04f4133821500924d645658f309c57144456f45538d56154c1eb4dd79bae1ac2028c5b700a1382e14c8d549be324d4a0184369baf1acc2f487029b1b11cc20284708a1714d448f88770946142a4c9c0e9132601a227ec0c309f935961d185a70b5625640f58d9497172e2c46d82191189343602d80571fa5332624780e90a3d328e44d88dd0a6a219468c86c311ea322622c84d30a0e37ea516c29503a628b40a9868698d7141c57740d59aaa0a0c06a4c69853640cc01d87390122025437c8e0a98af0a6c5848ca901ba4ca2373c43d0b823bdc1e387a50f3e1c5c401904b0dce3902620c3a315ee3624212923e987b40446394c2d94162f8680185aa97b7233416b877110662ba2321c21917b6190c5f0849f110634344854be190e2343442d4bdb910a343448c464384322ce49d18d0d10e117ee2758d8f1d221b921eec3dd0c8617ea5e1c6ff17912eee2388473070213ea5d0ccc9106d2df626a84d3118a097c45a4b678c7616e42508a330a121a5c59d4b4fa70228aa519cee70e191ce68199015129a3b1c346c40509f504366dc86cc813b355414d828300f200ac2e789a9021a1ce4519809d0d1a245c473886f117a082e251820a94670a6c131858f0a02141c28489591ad2244c434935f0d862332346c7391aaa0a0c14d80790b9e26a404e868d1162217c45b80f10946151c3e887cf0f2e27bc5b98a028d1b3554141809d0e720434756829b04c601e44da85cf13521a345b98a03106620dc39887710fae2d3c32685a9026e28cc30e82d69467355414d828304c626d42e789a914652d3e4d8891b187a21ca522c01109f528ce3608b7c9407313436092248d1b209440f882903b227bc3eb899710c623842518e7117b631b204ecd5505320a0c363809d021a3ab414d89b515ee25641d187431d36111c07491cd07831314297410d936a213c2e789a9005601e46aa82830532280c361829b04c626d436083c1021a218c435885f148a21ca086c10d1162343c4598c6b01e212b4346410d87821b1c51988f511c6043425680f10d9a3f04412850118fa1cc421f84929467141c5a78f0b0dda489446e887f14662eec5b985c316cd2d3e41888370f2e1f5c5b989b1169e23f21e0c8e710de23e449188bd01e212b41e04b7d923621cc25191da948b18347864a039aaa0a0c14d8263136a173c4d48a03109e2df4522884296fb01e401585cf13521afc9014a458c3a207c415879713de1c5c5748c69148a21a4695885e948b18743638d6522fe34ac4584a039aaa0a0c2e789a90c3a0a6c1318079136a00ac5018a4522da234445d8b338f2e08646954a45948a218c4358861165b141c7d24a45965a12b4522850711c64d7c4674b2d91ba4d7c4644a45948a292e7c0881e948b1b1c3689203171219342d48c4d026e20cc41b87710fae0d142a380f1118d280e30e86c718fa3134419883110721e5c38b86d12406445c8ca917f171219342528049140528e6283892a93634a8c475450b8a1621da4d6c6930d3e121c437804911791eb63938f0a8a1723bc28588c480f3173c38580788f433514469476391ca22243b1886c8ef321ac47188870ec709dc03d46cb922a247c26a89128d0f20bc012907080f3173c4fd80788417082c122450ba1e2082c4cb407989a2035472289b50056173c4d48d5504c60a6c39c807910ee23bc46280f10a161de4238846f006a00f40038e9b0f5a240452b85ff004612b44d6807f12561cb429bc9ef1e15142e07882fd21e2247c4d884a300922f0a03cc7391aaa0a6c2e789a9136a1354522807918fa22e4489886b11c6014c37684a3041720cc3b881d90e9d01e626880d50e721354522820b1aaa3ab414d8adb0b9e26a44da8e45005611bc1b8837b0d7e4fbc361861d0a160e343b18079012e133c28086cb0a6e128c626868710662e240ec8c6c8a6f218c29b88608d9723844668537858a1a1a03cc7630c3a1b2c574850910661a1c0ec80791712218c2518c6c80f31b2c28486870a6e01e416288608d971a7c48d860d27e101e6574850910661a1c3988079171114de34f85370d0e1b2c16293f1094621823b1c86f122e128c51c450b8b4e19dc1eb420b8e72355414d82630b9e26a43b1847108de082c01a850b000d082e6aa829b04c639144da802b0b9e26a400287ad198204dc361820b10de23e448b84a51471082e2378e8b070a00541ff820b0d1218cc32686c30c3a2f5c419883110721dc43cb871705ae1e845c48a4a8ec7)) (q (ReplayFast.packedGroup 6 0x150443688bb11a20c0c4e687b4956331f421b866110922ac462a46e18252173431386e11e49190e4e2877289df1bdc28784370d72190c48d86370d7a23342268885123216ec27788b717ea0c0c4bb88351c6913be321844d110a10dc48c85bb0dee1ae448d86370d7a2334a1d933b10d213bc470913d167d190e37b86b11cce13bc8e085110bc2172422686b90d7a10dc33086950d261a441318283053621045a9864326b913be2f086f7052a0b84118857f09de1b928e0c6b9086e198473385c923fa178435d86bd119e23d449389251c0225dc41a8b3f165e238a552c5e31549433614a80cc9dc723b47718d82886f215c21b8a9ba73a212221bd37710921a848e0802b00aa176c54d86fb0dfa24d4a01870b10921a848e0873f086d37c64be891e9537212435091c1005601542ed90cd011e26cc7aa8df089e325e44b744ef85c213bc278812b1536162c11882931d0d00c601880068c5318a49ec50c78792431aa25c137176d39062e28e40929f0e344a75449853629227b0cf61105a32aa866d1c1219a176c99d5447a7e203c425b854aa88b20b455754438df2307a53cc5c504ee07e416282fb14f20baa64fc611193d51061b0836703be0832a1fce41105a2cfa6f9cdf327e11d4e2f087529d033a04302543d8d221c3456a8e88a79b2f9c3e950978d223ee25bdc46f16f6133a762d3cd10210a2e145909696172c2c70a4cdd8d661ac42f38702976f089c2d58cc122ea2eda654c005000233742d085868e3b0a3c6548f5b0e3a3b12a1dc6f7194950e637c8c92a86f1764829543590ea230c48e94338092127c70e52b78dd63c8c41884d70f2e24a495b8922a113007c8444fc19142226444a889f113a144426b8fc0986f30dc4718b5b117150c610c8de518f150be37580f72395304e32a8c12a85b00e40618470a8570eac9818490a853007c010831e99bf337c81a4f05926e1a9478254278a222132a12caef10ad1ca639487d2a84723fc48088f9039a23eaa10cdf9001936263d58a0513de1f445778ca320aa1ba474e86331b113c164a08f0511f5507e5c288fea83b0a8471954178c763a227bbcf77106525b64708899116225b443151fb9ef628143e88dfb23f52c864788905120e240c5068a811c2a2c844db5413900a1512a06c8ab10ba228c44c889b27e310f42a64e9385fa27bc4b186eb1d2618cc31d81371fde24ba9f6c7d719594f562838fc4a76b139c02a5397816e005a894ca7108e235249185061a0c2250a7b1c1d90f5e2834540922d27d249aa633c907120a4e5c7b24b919fc6033c7214a6385063ae400e80e714c51e56894810887df17241db8161001e17145678d010f2a0a545698f6311760d341f7813704ba09641a889e1046208cc0918581232e0e94630849087df172414a9075125e3404934859b0f520e3463381230b022e44003836f07de12441f6852e98cf3bac633911e9ec724bc2e28acf076e0584007898d027a2bc434886971ec621b4137816a9ec70a5450e8ad30f5e31a402a940308d2241a3cacd010b9224bc2e28161159e1dc44c688e503f23d8c45d911504d61e545784f6391ca0edc0b0800f18ae3d8c4364daf89aa36bc5e953a98d7e3fc43024edba0fa007476d53a3804605440d1865703dd4e260a88c650b514de61d493638922148c9ac4eb3802a067475982bea6b31254664849094e34004538533f80464cce292849301b6157a752c4711d4a40aa3e5c5870b0a04ac3e55329807a13b423853238c6e21ca987cf7910ed4c16981851ea5d3141c48352e5925a141c4914291852238ca951c44110a149d626b89129d574a1c57141ff9d5649d41af81ff02e24a3e2d482270cb949d606e832324ed3aae1b3836102e23aac2d44a3f8df228fa244c7cd13de397c61b8488a4cf0a4463782df283949761a2813f0839494e288892a8903225444b8fa109021f1291dc8d511d222fc0e48870a47321bc2e0885aa46724b42e088888a7f24a448e88ab10ea24cc4a484a30a0603c426a853f168948364668219116d480e1408ca8a3b711bc238837b007a005a8e8c13715b9015e2ff84910926015c02d930f212912064f789631892120466551cd875e26ec84fc003213d440e5658e62820f44a408350198222055a70ece5f1392398a672cec7129a101480c45f589aa1a5c34887970f8e1b342fa84c0877f14441df4c959c3a34aa0ebc6e903ae1bb2647c5cf0bae2a121dec43d09aa402a04dc22b013500d673386f70d7a22bc45f88c30c762f5c41c871710662b3c30e85b10bc2178c45983bd192a22542ca870d071a22dc647847b116a363c2488495006a14940334c8f8dee1af41db88bf0d5a16c42ed8c8f192b15b464a4c8f918622bc22e80551172116445f8ce50c7616543f58977106a2f5c5978c8f1129339637b86b10d5a16c445f8ce5117a176c2f188c310f618ec35e88af2206225414a847b1162217c5d6913d9066263417551038dee1af445786ad0bc6176c89e4ce5917e22cc1c6845d00aa22e437b86b10d5a11642b791cd0d7a17a435c88af10f623043208ce50dee1ac435686bd0b620a5430e84910a02440c3794ce5912a4c5c0d78ce4870f14441c351cd916622f445f85b50ad2117402a88b908b21bdc72d885f09561ae47de89c6938b17143338647158627141e14ebd91622e2430e8ebd17ad) (ReplayFast.packedGroup 6 0x233444f88e1116e22148d48918a2db1af47d0833f0b9e1aec2f4937722da229c492935b0d4e116c96ac7610f8a4b4635c90d4a2db1af419f86bb0bd245b4458889510f622bc45c845b035d45b69bb833f0bd2173c35d86bd22da0e4c2b48ff3107945b63f58abf25a2116c450916d119d4b464bb88350ad23e8435c87210c3a1a9c7ee86f2a5231ae47ee522d922e233444f88e1110a06bc48c51f191f2226c464888111ba06bc47d51d99212232c441890b113a06bc46f51c1912a21ec45a885f262e22ca8cfc61d119a2454434889f11c222dca0c89969963245c658845b124545e6353883e82db3e3c012892311ea221c43588cf117205b44924a7b903a29ec6bd51499142116444e513d860625c2508c8971196234c43e8a111191371e430886910e6219443882191b8d44ce43e821710f143fe4318899262e237a817c8e305f6233a7e4c88f110243fc4424ac5804a3e845624f5da05e1a9c44f889903922172792d3cf118d34f669e88a49d9f1cd48bc4e09918223ac4988f0b124d0b9618182e49bff246428889249b7736ec49142d78ee21c5c16b832c9be7217444c88a1112e227c44a8511181d35e62ea83a312b210c49ac4be58b82182455b8be19b6e200a5d0d0b51b452d4e80f8013017a3f221ddc25b0776036c3ca4b258f2e1f1c36884c30582025c15f4af7912221f44478637167d2ac65cd831f1537157c00f845093872f842d3497985f63a6c66a8be492a703c41368df28ef3140c592476384de43da36dcba11b0500960128a9a8c870bf444c45cd8a12227a012c8490d52009441f44ef809209bc3da8acb1995126656a8af0886f012473b43fd8a0637fa1bbcdcb07fa0f2c2674041853204a42e6818d037a1262012c025138500b644982eb11dd009635e802d09de0ddc2e485e3004a0154007847b0df21bdc62b86b900810dde3858a3f09de1cfc00686bd086e1984321862909321aec1bb4499825238221bbc6b91cce10dc3308377093113be01686bd086e19842f09345183a399c13182951d5a0a0c14c84ef0d761c943a0838d073e1ae43b18045092614bc07280df0bc218a43a986db0db21b5c76780c48ec7187421b866110921a5434891fd143e20cc41b88390ee22b3c3eb87172782201c42f8d0f117e22c433485948e833d7424847258bc22bdc1d18d6b084a254a321c6bb005a009401a88491cce500435e86b90532098c21b8695008230b41d49095075626241168d790a5e124c022837711ca23dc444864327610dde30e84370cc221241bb84d30a0e4a5c3bc9133107113be01286ac8933239443688d111ee222445d85410b8a0bac52d895e86ef233c47188f5124e221c31b808f8b8a50fa020c4370cc2212488784cd23fa01042698376806b00149aa4025805a1af421b86610d2a17242f08025000a3dbc131829505061ae4277861d006a287c41987710492011424984950a460eba012c6bd004a098c14a82830d72126404744cda78225e48d9408f90921784a0085c900aa178c21b84cd0c3a20f42d884370e4a023c45847258d2a07e4420813d12de1dcc3b889770f1625944d88338899b178c2e4892f11aa21c464288e9124a223496880f12096134c3a044998b92178c01282830d720a54131802d0b621af421b86610d2a1a4401a861d23fa023c50f8833131a1dc456782491fae01149578495099a0e342ca82eb1119023e21b88490d4a1a544758cb510fe13c44f1402594320092020c61d008100960478024808310dc33088490d2247f450f8833106a20dc3b88acf16861f5c9e0812f278e2bbc3b18af11a1d00962f185e10b9216c401686bd0d7213bc17086f90e4a08c42bf86e50082134401284370cc247f434a849910da22ec4688889204a476224cc055086e19844248841093231543bc883311f62b3c96a44998a02141c24c88cf124a249c1c6830303011de6330919f18a91d8e21b8849111a221c44086e18a0e3242277c6b90b9201542f185e10b621af421b86611092187450f91fd106620d441b8771159e2d0c3eb93c1025e3f5c9e392af177213344f181f927e2134c443408f8b92178c75c8045011e29ca1bbc8cf11c623d4a1f8886808308bc020408f8d72172402a85e30bc216c401686bd0df22124a0084370cc21a448fe808f0a0212441c683770e661cb44bb89ef0b2a4a4450f43778ec6141c3bc408f886e19848fe884928024aa44198835106e1cc45a187d70ec61de49e384d31922151c01bd3b911b900b60478283005a3dbc01b85c90bc6298c75c806914e6009437040378e16023a016c08f050613bc2c98ab1006e00b431380070c5216141bb801695630a0c99d86e18db608ca277c6bd09de023c1418a1313b217242f180550dc2273636d8a728dc331f411881231d72011434986b9255220cc0ec84871095023e4e6829b143a023c4e6934509de238447288dd1092142435e861d15d220dc3eb843715de134c35d88e2811f1af430e84ef086e19844248693011e015489f8c7d106620dc3b881d90fae1b842f085e31502452491691f1025e2bbc2698887171e2492370c73f1399023e4e6829b09de1af421b85c92656023c2c98a810d721b84616838d15621aec63e4ab18d263134419883503b22d0c242891511e6246c44286371c81273642584ef21961af421b86610d261aec35c8c7d1562)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x221c442885b10fa0e4c25285112741026e19f85cf26ee1bd4395897b0d72435435e86bb0bce17a42d892910d623cf430e826301360e349aa916b26b604f47f98c7912ee231c46788351e1525ee35e82a901920cfc2f49377004a242444188b510ce232c227856904de48a4a18472b8d7a0aa406486bb067e179c2e793770e56229c45f890b282a37fc4f8472b9f42266c15480c9067e17a42d885690e5600944418867113a113c13a897a8e57266c2b48fa101921aec19f85e70b9e4ddca0a89f5116622e445b889510be0e4c25286a70a221caa4fac33f0b9e179c9bb9415133615a47d080c90bd227d4440888510f2216c1c984a500921a9c76249f5867e173c2f39377282a266c2b48fa1019204f44fa88f31136219402486a704ce379412549f5867e179c2e79377282a266c2b48fa113ea2174508cf3f113d27d619f899b0ad23e8406485b10d4e099c09e897a93370aa419f85e70b9e17a49bb88a5111623e449b8909117a21bca0a8e45122d0aa6064833f0bce173c2f485b126ee117401282a9133627d435e86b91f42435464b88110ede1fac5118fd7142222bc50e8263188e43ec8324c4788ba00948e0830312de22049f2885a9423435c15449f5855226ae37a8ad293374ba415448af926e22bc47d439984b60964623800102b10bbe17c943085530cfc2f3884705521bd4539845d05520bbc19f85cf0bd21bd442086b104c6214c41e845d004a26aa177c6bd004a032419f85cf0bd24ddc17786f514e50bbe49b88d3117a2efc10c876f0d72325a154c45d004a032419f85e70b9e17a49bb86f505de32941cc88a51116239c4e7886f04e21af4508821725aa0aa21ccc6f505de3294064833f0b9e17a41cc88af914e223498b887087330cfc06485e908ba1bd41778ca5004a15a41cc885b0956119c3d587c50d7a44ca1ccc0c908ba1bd41778ca521fe20fc98b81af0d7a2182154c21704e60aa2177c33f0b9e214c19f85e926ee0bbc473887f1162401444c42efa6ee0cfc2d885e905de229444588af11790bbe19f85cf019217a49bb839910f6225435e81af05dd0e662b4833f08ba009406485e9205a0e6443c82fd027a50c44fa4399867e17a42d8883d042a40b409e899a82db221c45c892511c6228410a813d1b79032635d833f0b9e17a42d886f50d360324345916d07324e7422c88b9027a05b486b847b11c645246dec26b133742dc708416da73a11641cc833f0bce1aec0648dbd0b9e17a49bb86f507121af4255816c87331aec06486f5073229cc8a443998d76032437a8ca507120cfc9bb8b870bd21a2c34d86970b6209d49ce899b13e60e629cec0c910914ba637a89d6a39b4ba4482516d924a11644854dbd91ea11644784b8792461164484468b910e1164441438990ce116443540c98dea03244eb86f50192329419f85e70b9e2e1c539940b1b7e018c03283890bf713ac6c785fb1fd236f21c4c0c9170e1bd49bb833f0bd2173c2f38ca514e6502c35e86230922140435c85b10d2e1a4c5f492a9112e0e244694623a39a368c010842f08420054311868a99eb2464826891a970f1aec425845b1099032635e86970d760cfc2f385e9001e173c2d8937701922e1c27992c7179a116c172892311ea221c45088b9124a11fc67a44f3867e4ddc37a847b0d620b9428084930922020c238847309e6368a5c3c6f5067e179c2e793770b6217a434b86bd01921aec8b692c7282a1ae430e86b104c63cf41c6809b170e22fc0c088c0970f214c30e869b0d2e4e744408135170d026e19f85e726ee13ac04d8d8ea73b187434d869726aa25bc9adc181111d4d563b9877112ee20cc7f98327110e3c2c43f4f3d8922125479e80e9200e11ca963c8e1116e221448c88cd171e1dcc4bb8af10d724c32064c6bb067e179c2e785e90dea3234064916d25222b4c44f52918dea323419f85e70b9e4ddc5af9414a2db1a6c34b845b11ea221c43588b91e7e2492064c6f5191a1ae435d833f0bce173c9bb821b282a032445b845b1171032635d833f0bce173c2f485b122da221448c891b04ce04f40648ce8a2db116c47a888710d6391449249f1867e173c10a89f10d4e0b942f385e90b624ddc37a86b90d7a435464b876f0fd632347eb82151b8e0c0c134913d1581325e86a87d893ef220444289b7111927c69bb88a5248a22f49bb833f0b9e24dc2f4888b04ce04f44f8824706061af446949f1a6ee0cfc2d885cf126e17a4445877312ee33a464b42e5867e173c2f485b126ee0b94452888b117a239c49b88af8e36325a172c33f0b9e214c19f85e9115e4a44172887f200a22c2172c8af25220cfc2f48f9b05ca21ec35e8fa113ed0b9619f85e91f3645b410a833f0bd216c417e89f112de011435e887d0d72223c1728833159e4b1c24a5291867e17a443c889511322e3c4fac6bd112d22be2b4833f0b9e17a42d8877312ee22bc94892dc915f0cfc2d885e9115e27d28d4c6bd1f4127d63b9866710fe22c409e826702d522be3b78abf067e17a44fa887b103a1af445749f58ee220cc19f85e90b6242dc17e86f30c8227d285bc7730cce04f485b516d8d760cfc2f385cf0bd24ddc35e8fa122da23e444d88f311ea23ec09786a708b615a46f2516d8d7a0cfc2e785e926ee45b444588d3122e22f4473893707264b44921516d8d7a0cfc2e785e922da) (ReplayFast.packedGroup 6 0x44ea213c055000e051c2eb842708722b1c0068067051a062a213c0550bae001c0a385a90c664edc3618025084e01a45e18b370c3a1bac41988310ee21e5c8f691cb14a7466c46643e5947601521b6c3e506d91f061d6923e8a8345543e0854121d51f060128c55106620c40ec8797267245c49c88877118a094c40d891e8a83009487886cf103e27bc3e085090a82377c46847c1804a22dc48d88cd259a18dc3e049f38c6e34645298edf13e6184a748c8f3122e2454748891a9d2710f436d4e91a5962472207c493081e0232717ce35245510ae37c86ac86db10ac1b693ee9c2f0ea42d3442b88561974964801d269932f630485c1197a11026fdc38d16f136a644c82151b51379609e8d889b9b238c47484d30dc1371e0f4815c9b7b009429a8be912fe25ec46486e1119d36a643f8e1711d5362631d92149ac3163c44c88791a760bf47484ca7842a08ec2c780251f360bf48a38add0592113c09e8f2309ae221a64ec5c519392d26138895d05922d244124c9d8c1e043264bc29d1c6532262f190ae98f30c0c6b04c47804a3e8458d8fc281fb007c07e8525203d305e85d834f09fa423a4aac95511dd2f16896894296fb4dec4a44b57915222644558c1111492b1626b8e3a94471e246c249f5904a27c63d7846893570b246d48465042e12ac46449a7934e218c8af885c934f269c13a827310fd269e44c827710f1266e42e902110c125ee01291e48dc7237c43188dd09561b8a463cc1719a6216a408c6ad1c5e1ac23dec8df11ca3dec4314769929223bc43b893527e2240219fc33f12611bd64778877118a22b449a891125ea236a371c8df11323734471466991762224498917d12651596012816d0aca19a44a48947277624d2334cee925790cfe19f890c873721cc93d8870871300944878883121a242c70b88b4835f328c478409b8bc64c4c0d7809b000a000c6fc839b051a124424a80e91789026e12f884904be026c02a838908b221321c4c38904be178c7339313280217ee01284668713178c733884f04be026c02a884d140a1f442f1931300c6134c1c4887518d621921c4d44300c6178c989844d140a1f4473384d30bf650320d7c1af1ff61bd435e8388835f178c12f90af0bc6026c7fd81af04be0154733815f004200741d7852f092106be12f80630136510c2f193131cce1af433487bb035e3e8449988e50c26228c45d8e930ec119a69898063051a37e4006818b20fa077c6b98fed000d06be35e825f00c6026c02a94430bc64c4c3dd8769071206bc46188b11172217c44a88b316fa4dac4d393f0835f178c989944301361eec27986bd0ed2097c7338389035d13ce75b92eb113106bea0081af15890e2604d87bb0ed2510c2f193131cce1ae4031825f0c3a41e402a8df904c63e8401286e309e6287c0228833106e20e42498495159e1f5c38b8501071a449c6638a8d0712116433488e28f77178c9898fab053250823b4c5e32626097ca2191b11cce05b237ac5e31cce213a311c507178d17ee031845909a6141c6fd8d8911d913ce475893110e6249c64488a8867f21cc493936b11510aa64388925125e4284453409b8d7a026a0fbd2270cba007c5ab409ba886018c04d8a0b246a1ae491384908137178c733884f00c6097c2f1931307460ea44c4812901360eac5a3800d1db6098c1468ac5074605940d7cecf0ed105b601288df113a232c1618c9d2789026e1d1825f0bc60ea44c481731831018e37a809b13ae018a064c85d113e3f74753406381361bd453980c9067e179c2e785e926ee018c35e91f080c71bd404d816d194a0aa419f85e70b9e17a49bb86bd035e242c43888e911aa4b5c4538abf28161e246df8d7b00c601942fd892e835f1af437a809b02da329415480c9067e179c2e785e90b624ddc8ec86b12816098c6df804500c6019435c8623092217ec0fb850121aa06ba0fbc939114a234c43788e7229624b20d7c4f303ee06bc332c861095a23420d7c665095a06ba279c8791e2621f20fbc4f3112e41240fb8f6c89e71ac4131866509e606be45181af11c913ce5f486a711323d0407888330e6201f20b6c6bd1086032435d833f0b9e17a49bb84f302da248c443892511c606bc450416d867e173c0b688528e571a9c10b881082db4ddc19f85e90b9e03240b684f3245a0e4c37a809b194a08ec2d885110d721ac486a8665094a3a9c1c390fb1fba45fc0d788ea8ccb21bc42d8ca7035e2172279c6f514e6026a172c3930f7626da0b6c09b01920cfc2f385cf0bd24ddc37a8a7323e1026e3de8665067e17a49bb85e7001e026c2798bcd05ca1aec6dd87bd0cca0cfc2f493770bce003c04d84f3179a0b942e786bd0e561aec2d88569258e14440b647f18a22221a332c7bd0e56026c154833f0bd216c437a8883116a237c23d889d216e19923dec09b0dea3232395c09b0dea3234154833f0b9e242c39584f389e6026a395c2a9067e173c485809b0d76179c2f4800f26ee2f346ff82e48137026c19f85cf10a5026e420872b13560cfc2e786b90d7a179c2f485b1013604bc440920b11f9026e39586bd1356187419f85cf26ee1ae486a80c90d76179c2f485b101361ef434a935d258e310c1c9831d10b6490c43047bda1aa231c09e90d51b8e09bc3de8393119a0c0ca1847bda1aa3fcc3f587f1192e1ef45d3920c918f)) (q (ReplayFast.packedGroup 6 0x4dbc48f418b8156062c35d91550c5607842d885eb010228ac89881ad0d06463c14c91fd284629843ff89ef1b2e1404237914100e906b635d8a2b226245540d681ff06ae11bc26886cd104a209c40f8acf168627bc8aa91fd28464114530894104032f1c0bc8a8c83ff455486a91fd284628cc58b894083c31aec0c5915501561acc1318299053a0a348c78fbf060e08540ff80f306ae07843618fd083ff1aec0d741ad8d7645540d6893c83e72d9c2df893683c3455486a8947127a252488989430b662ab45bc847f1a5103ce26e851d262627ec07941af8d5a1acc14e8702835b1aec0d781ad21e106be4a489430b662ab44a341ad8d7625244a185b3222614046fd849082f3140420841778e1e16b2087c50b126903b6279885f112a09cc45840ab815618cc0c585d70d5a38cc146829d04c628eca0e86bb01da2164381865102ee06bc08785ab03e63302087d18f026e043c2808b0f0d8618747d08add08c64f7a087c13702f21344361810f258105e62388d7116f505de05586bb1c660a740768d79051a507442c863304c628ec8c786c302623e8441988390eca1c5c60640ed8156062c2eb86ad1c660a3414e82630d7628ec8c7941d1b3e28ac26e86fb1ae248f426791550d86140428e861d1f424a5c41987650ee2088c0f091ec8157062c719828d053a098c35d8a3b0bae1ab4a0e81ad03fe05e4011816d0b52169c09b814702ee0e7400380ab01da13742908b7a81db1ab435d918f10b21c0c07683c90d12181c361861d021e49048e58bdb27bd043e30e882505ae20aa076c007015611bc2398c33232e043c36184c5063603b20bcc3a10b5a05e41eb8445088e1c0a0ffc14b1fdd06b62eb818b035e3a7c0d641af9c660a3451d941d0bae00fa0d6c18b0bae1ab4719828d053a1aec51d941d035a216438182630b52169c0bb81af003e0eb40f9d175213d06be8c7802326060ac41d38b9f0d86181c7d0917709a24b047e8881f1a7a120444f41ad9b3e28ac26e8d7114ae3ea4267418b80c2507402a416d9af2286a030c0611cd6018402a816d035e062c4ac906d0a521c3a0c5c6c300aa0f949a5861d1f4201842eb80250d7600340c581f1035a098c4d981f323de209441587af0eca1c5c30991ff0a2e237c26c932083ef27bc5eb418b801a06bc36183e500aa4d2c7d080610bae009435d818b04c626cc0f991ef104a3ba43b292de835f1b0c02a83e5269618747d080610bae009435d81ae835b1b0c02a83e5269618747d080610bae009435d81ad031206be09b89b303e647bc412882b0ee21c5c19693db23fd06b6030805502e23fbc33c8c8a82db1aec1f2806100aa1b0c4da80251fee07cc8f78825103e27bc915856b0c1a05b40d69349119506b60d6891511c2289c44f41ad93de1ebc22b880b274e437c62785091e8105b6433886110da217443482171f3d01861f280550d861aec0d6806102da50dc0129155035e07dc012939111b6094c48f88ef265a23120fbcfa1004a07840ff8d2304e63f420d7c87503ee21da0b6c061035a1aec8aa83e500aa1b0c012816d03c208041b681af03ee21d20d7c1af11da4e5446c436d804a237c465921905f650ba100c8e71a4a3edc46941f7a64621847db8862835f07dc25585bf035d07de46e82732411078644c8d391f6e225a0d7c1af11c24e5446641af88ae37844e387ab0ad6258c9a588eb11ae4d4a0b6d155127a4e4448888771292094c48f8901093e16fc4e34061835a05b400180010d7645541f280550bae1b0c0d7851d12b22b1c924908d001a01847d0861d0636008c0a581e725fa07bc71981870c66098c099801500220fcc70d84d103c224f44888877129223144808d2b0b7e12ac60041e18c3a009427041af8d76455402a86c3004a1c0c96d8ff703e6324c8f78825104e2d945a18b01035e10f42df866b243234e49918a271a4506b614e8e3300a905b63618055084e0fac7f7813707ca3e8435d816d128e21dc4a488c5243e22b431b90c882db1b0c0b6805503ee078421385d70d7645541f281ad0aca07fe012861d285e294a0d6c3e50d76455431580550bae05b41b681f703c2001421383eb1fde1b0c2d3839d02963ea40d68439001a009469c81ff031a07c42b2861d1a46256c1008e4d0a2d159637f8a4283ff34e47d085d72062150469186ff03fd15064ad82c904022c6221cc6c3004a1aec14e817302ee0bb430e81c50796133c04b875b233650bc8528d3887d701540b681f703c2109c36183e51f421aec8aa85d7004a18cc1f5923502964bf41ce800d0316098c14e861d17ae20cc41887650ee21e5c96f91ed22e2256c9eb43eb80aa175c1b686c31f52197400f83eb259e2c5461584ce884f4d2c02a41f7800a175c84a8e17246a16ac0a681f683c31aec0b6805522aa0f942eb86c32196109c1c6839d0eaa49449a590cb1f4207842a04427a196455401285ab0b4e05343198fa10a822acc0f093911222236c88888ac83c345540128beb0ad649940f082c711463e7c44f41e1804a218446888972526446c6d5416d80aa1aec8aa83e50bae1b0c00393b7028e26142d4865d03c249cc00e842702da0e8c8658069166e15045048fa127664e940f98a9f1c6105b635d80550bae4edc0a385a90cba078431983e50d8600343aa818b1766098c14e8fa102da159496d8ff713e6) (ReplayFast.packedGroup 6 0x24a207fc02528061b3441487d7104e2d0c1ae885701fe0836492820d12410d76432886d11b632da07fc8250f5e329438180ff1612284c7214141828234e410181f70282384c4c241db910e3b944924141828207dc30b86bf0406186c6f786190c22181c0ed835d1d6e040c37f805f20420d84492890b11f623547f182d3104a51043d7829f10e212ac721405f804a228469d805f11390d861ae8a511d6e009437f84e109a23a7a0edc1410c2e080c30881db06bb22b44a188c51126131c65341db8c22443c0a0820303b61a4435188a71a761fb496e41db8c22443c0a086bf0406181c5f481db0dda20cc41888350ee21e5c5a1835d114624bc45d8889042a32fa1aecbd312522494106cd8b11e9076e35f86c127b9050630b86bf0406184444b8ecf02821b041ae41418282274c0fb414183b63b3c44b81f704061afc30d8def0c32185c30886070d820bdc468836106ba040c0bd820d004211445a985670a021344012876302824a221aec02506b90d8646882c109fa02ec1b0836504c61584a018c470ec5158660b8567084615821b0d10f03e2083401084510ace009477d897f1c0a1d8a0edc6111d9e443c0078897004a0bdc0fb82030d7e186c6f786190c2e181c42b80ff053e076c46882f306c207c416080bf1b8a3bec70291be91a3009437f835da8062fa477d8dbd11a1076e14f82d306ba08340ed82bf129642e276dc29f0d653b3e0fb8e13112e07dc10189858bc2009430b86110c0e1ab437f8be90d82261446848979a7207dc30b86bf040637bc30c86110c0e3adc36092e1112e207c4f792891a1e3b161818842912f49049ef93e117a60c0c35188969d6f1bfc2768e9f820636620fbc6170c0e184435f820303ee443c58a86c10c392c568a38b15032623a444c887f1162329e10a826721ed2c5642b8b15112a21ec45f8b5b8c76394258ad02d160235844534b018d46256c5ad82c9103e01147bc89ef0a021bac2498b00958b443c42b8b15228e386c65388b9112a21ec45a8f9b1589329e6538e318c76214a653ce1b205a00942708b19194e358270dc0250326238c4ce84e0962b4c1c6fd8b1522e537ee3218894962b2114389c63b05fa438443d41f78c22185c1018def0c0e1afc38986c103ee25fa389c37f183a326c15187130e0507de52992bf0c3a00948f286cf162a42fc40f863b03ed378645f888d11d2380c46a47bd82ca500448346d58daa2392067c0cf0f79377e48c85bb1109373e49a88ef01e221da6cbc98d158535e65308ab711b914fe29f88ec9a7b22847a988ce9a7317846114d258072023268cd27f24da121c4db804910c9313e276912898634f4c46f4c2b85f241fa606cc4310c621fc13788b091b3252449988d910ea23b4931907f1251300646888bb11ca21b4607891497ef048c08b4bdb804a244448288cb10ce237c83f8906978b144445b82fd11c12e9644988831fc6221a101c6c11bde080c9f382031bde185c308932916f71c0c356857d18652de64a088d5124a223443888e9125e2dae0fc897896672224283888691b721b4283886a8407185c35f86110c0e113410187a90d651d8e46d8943112621dc90f88c50432131c3b14203804a098c14a82830c3a294c58a8b190406135c49488870b762cca101c44f04052cce4948887119e238c31d93f2963342fc4854b158d9a1384412882b03261dc438b8e8f0c76235445f8f4f11192c0631d8dfe955b236c462891f112613bc43b475586ce1d541b04a539286403c56b8bc49487243ca1a8928948316ec4434a1b852a29224f9cf491e4222724e3d1911105261601291bf004a2fa48f2899b25263c842548ba48963009446888a3126a437c2588f489193324c9468702844f089c76d46658cca2322101c8cb121e48a445a890b0432080a0a1c11d02851c5601186550e29235e23c853521d51d560ef906e8cf30174147800f20ea315c89546498ada361c5fb4517a066005a159c03b0536003c819894d0a2e2f341c08deb056608d228bc51708f507ee01d8dce82cf13549ea413b8fb216dc09e874b0ede1fac41881671c4204ec32481fa82b704440ad465d9e8e37aa2b2c28f00ba480c4ea93ff19b90f3602e828f12a215941e686b28be729041bf86df0c4e00e423b456584b6024c04892870072042a290c5d502d9145e14d8ec718d2142e2ad8b1289e724ec46c8b331f31120600283a9185911fe2ea84478746286c2d5863323a103ae1478cf312a203ac618844681d725441d58cf301d6268a231d277044e4c0c12b9080888f42542478b36888b03ac93b43eb89960f9635f818a864f097c0d7428780aa1acc9c0846f09a21aec3588b4f0bb61c0c60e8c1907ca16c48fe83270d8601d489b85012426502c1898951050e0e3409b83eb225e25842f943eb8bb6460a193c055270211bc26885db0b621aec1f58933125e24d449883271146182c5b587ea87d701549c0846f10aa176c8fe84d10d760fac2ed85b11286250464288a70c161a8c80543eb8bb616c41f58977106a475c28084398d8601d21f5c56d23fa1aec8e492dd151a1a8c1c683eb0f06182c78b43eb8a0214242488bf487cb0154359938108de40dc35d86b106da176c38182dd025608c21e4c18b0bd90db602a8b4f05ae1bec2f6432d8076265216bcdf70315094e320885483c3444c34f90fa835b))) (q (q (ReplayFast.packedGroup 6 0x3bee14182591372039c7f54ee58506054c7724ee994564004362811f033e045a772c25913723b8607380689dbf4c541304edd994e1b12767c9b51a793ade9948999086a339e673807a9d3f2cbc23793291332390e1ff8b849c77182c7b04e3984ee271270dc3a3249538162dd8dcd92de1a645784dc5871a166a1fec49d1c91084626983fc838b067c0e2811703ba08426e1d1851b7d114e22981ca9acb18ec6b24dbd9b7e11ca5cdc52d17360e626d5c28d1bad28de0318f1f059a39ac2f480ed136628da3f1c4d308b21f8ca0b4d8b9c722092354c2150d512e4e80a805488471b9405f8b9308a2007c211929e9acb09c410a82fd21ed028e051895a9abb3d6c67981491b2934f6549800b1a3317541d18d650e8132fe280848f23ba1ba265bcdef0f95329e563851d09ba4a2c8bb4c478072189c2c2838106f2311c00b4ca38b0e1f2c095803d08e213d481b86c49913209440f877113de257c4fe8fcc988f4e140174c3780860d2a60bc60b0c6e141ca228a60970b11442108523092107f627490010a9e15440fe43b9877211825bdc935087a25225adc5c9190a24ba064c0c9114d163611d858c8cf303ac33c49ab8d4626aa559c02515652d4e353921c94a300947b14a13804a3f024cec2a51eb9261622e93e889cb03b4272497fa7862352354c6a91b55254e36391ee85d7443c17548d188f23462467c5091ebd0e1e2b6838687ef1b1c1fb40fb8ad203ea466c2711c750d1611d83448c27437c30948cb8d463e1244bc5bb23cd21f60028c8890c3086489e482184e629fa1eec56d07b91a963528b84901f1a8477040d589363c72052ce0b01a9027e351915a800f02940034043813e001a017c02f000d009e01380068007000c02140af800602ba000c001015d019e000806680d30004034406d800201b22fdc45708ba17ea175c88d10e2250417588e88fdb22043bcc277158500b601689488ec7219c4358e4710ed1c3644384d711051b5601292bd0cca0b1446784d7119519964ce88e28ac321d4431885b19a621822a0c82d14c114fe5c88912843f144445c405f8172185c42c8ffb00bd080e51c906080bf185c35f81f500be02e410186110c0e500c2f19313004a1b34412882710521ebc5a187d7043e0a7460e87bd18ce1ef47218929124a248447a863b1db9087e01294030d9a20a43eb870301da215c56687bd18ce1b546518dcd27e20d7202fc0b90bc63fec0fa86170c22274c989802504061b0478786070c221afc10181f50172178c4e986171ff6017c98980250d823e8430e85411c35017e6fd805e83eb02e42f182031bde184407f81f52626502c7fd8dbf064e13b42389201200e149424841f58172132c05c80ff04061afc6f786190c2e1844303821f1d6e3fec36080ed03463e847e88d3d03ea116c44f421f81723fec10f42f39252249447a8b671225087e05c80ff04061afc30b86110c0e087c7ec8c7d03461b04351928910621e5c407421f909e184430b86bf040614fc05c80ff0c0e1b0410f92bf05e622dc36588f310d2238446682f912a50bce332856105e621022b0c89911ba158447142f3a67a0bca332c85d10ca21ac2b0c6a309aa140c41042f3919e199443084d508b61de2153c5b91ab907d60fa889f116e247447082fd160107d60fa8511186e22820face9d106620c40ec87971a3207d4252889b12b623720fac85d12b6218a0d1c949128624ac4808877123e05062528e4881ff178c61140b981fe34e415386110c2e181c88786c10172250c263912d105a4e0a05cc6111bde1afc0a080ff05e61b0415382030c36181c0fa8c4f034602e20fad1b50ac214444509021119d02e600084ed08e23a642489099017210842af41a3828218446f780ff05e61b0427682a70406181c280856103ea11bc29285230b0636fc0d18255022d158695f910f236a0d944198831159e1e5c36786910d46229c69d870d11350d9637492b923750bce15386110c2e37bc5bd80fe854f37bc0a080ff051207d2106d43d123d07d6619857d0d6503fe01286170406184407f81038d8246fa07fc0250282185c35f82030c32184430380ff115622844538d3b10f2227426b8fe309c216ec413881f05ee2d0c4f791c70cda1ba444c81f10a0e0a247d782f281ff00940a086bf0c2e184430380ff020607d4153902112520d9410641f5804a45b44928b1903e90a9e35f86170c22181c8108365183a098c14482a70b762e9443f882505920d863b2821c854f18ec153836086cb116436088ce86c3009460e828911c6083626b81f593ea3f8a081c14101fe1844303890f1216220c31d85bb1ca2237c1448c1c81ff00940a086bf0406186c6f786190c22181c88780ff121e242c4bd8905110623c431d8e51077a237c48382890dfe040c169944081ff1844887800f004a050430b86bf1bde181c07f820d06c2135c7f18825104e207c0ec8b4313de0d94810885703ea1b0443e41f58c7607d21b2c8fb10e20a3c0808b0901262464022849d1cc507d611d8e510cda07d406b8a8311d1035e6e1902109c21ba406b830c86c324a444389250c76394454188e2841b181c30886171bde1afc0a0800f221e03fc1018361172208321b0d10f09562a0c47f88fb11022d6c46e420d910e09d43608d3c81ff0094a0186cd104a209c3d78b4301fe01bc3de8e43041a) (ReplayFast.packedGroup 6 0x15c419b8699018e0ada051c26b1079013607585d710861bdc42b8851009a07e4449887b1fda20943b880a2809b187403784790a6a01345c480a30ee21e2c4198339151e0c1406580f48147332c0228100809b0ccc3c587890f0e1dc43cb89ef1fda231410c8e21009a257a02dc77f10ae000c02d80a30dee50ec3588e5b1c0e12d401286bd0c3a158c452889910f2304435c92988ac7210c2abc025191d12d637b8d8f09d602242b38e4308dd028e42c800300b61dfc05185d71f7e12d41838f7b19e6148c4d144b590ae255413281f70707183c42840a380063ea402d80030bda03ac2d888570aae028c422902d05fa1b048aa81f707062292051c8bd116221ec44a860f01450e0e25a887880b7000c4e98e670d664c4c77f805b0706155e98384038d8245a21c1c06f0006274c73386b31dfe215c989805b010a0e0c3a6826308063e6c45844038806226443c8dfb0d8212d660888a8880702141e5c84503ef08540fb438384c62b2445288e7127a49140fbc2fd15fa256a042c6c122a9016e131918f10ae210c7d0861d237e016c8e5860f0f85016e41287970eca34ac61c400390ae132c00186ad1dfe07dc9b1937907561ee404283cb0a9e4004249805b070645ba1e5c6b326f24d8c1d58471080600e4017852514e20e0e01181212711021600186b310ae132c77f81f726f24d8c1d587b9010a1ab473389d3001e0e0c4c48815024204441098b4707964ccc93b93a30d8a100c2ab848f011a3cd45ee80bf057d100e38084928797262409090390f0a124c7c585851fe64e8c5fc40858a3a2b1c04280830abe367c1e587850cf507de35982631cce274c88785630d86443c2a88ac50d461b040fb8b1522e6014c8ea871313c622c47ab8da90fd612d476b40038996003c42b80030dee1bfc3558101008a01742014591836e0afa201c9af0b6217245a78ac50ade16440c98cb510fe22c409e8267042a100a2c8c5510d4605a42c8887b117e225c36088c08b231544351816905fa16445804ac59132229c44a902d1ac126be2e4802500aa2b140b485918d8207da2a8d307228d114644c88a710f222548168de48807092c83087730a0225dc6e2849083ef470c7f391e90c16223c49f8d6511d505a642191bf150a2a7c6b641018b22124a001c5c90b62132c00788570d623234652826302d22b1c2498a3d092a140429189bb075e008c0028403000604040448551015e11cc0fb858b12d220540df86e5158a158c36082bf238633647f391e905ee182c4198215111e24fc3b8896e83ef181c3138ac4800732942e485b110ae02342b384d1018202bc00184eb2002158c0cc84510c0e07dc7518b1505ee0afa228c5c90b62162c05a84508ac7412442144518d820afc8e18cd905ee20c458a8797135d100e2288403002a25a20b4c6b1010a158c28081688ac71ac41318ca5191a17242d884cb0ac6323426585c9194a0114358826310820854830ce9d10661dc4125824905fa45348b950498c3a451c8108563914e358444a433592360cd42b14169892205a480f4e01a2523d6423b41198232380244bc60b112d1cde39b8872a063005c800855d07fe11ba805c8b909ae22d2802cb65101646dc10a88c09fe707b48f54c3d910a24740fc8c3c9fdb1a7c307841c9fbf24944858fc111d1284644a889b10ba284443c47b98f721142512c5690e5728943954fd78c1618d22fdc7af0bf53f0626b8a5e832f065c42e826f112933865db8ce1004200740a89351275a0da46774ce199c22eda177c13d05dd3ebe361889d1fc622827d4d18f10862a1441f4f9f950a22627cecab7105a3a226d7c8a5136627ec3858d428bf3135422d8daf0bf23e724bad18d108115e61878258879b1a7c4ba427d865601bc13e88bd11821a7c2b583cd15f222c47cf8fa9053630a42bc895a9f53355445f83e90b6e21ea7cfcaf911622dfc7cdc06f05420a6c43d80a318510f3613e88bd00de0cac45983cd053e0a8414d88b110f630a42e180a2879b09f445988bd0656355445f85b5079a22c478f82b310f6028c44a43cd8dfa32321b1c641146509f6195828f194a46346aa86b316fe1bec86a85b10bd2003c13e8f991f360d8c47488eb11ca190451983cd11c13e6e14786b30b623f7445188a714660f3444f4363851e1acc2d8832b12b620945678f9b127224dc880836315193e6e4ad8825159e0a3c35985b1014622341e68fc89f3323e444088dd0146226a7c2d16f081d3dfe2918fde9ef714947bf4281850237aa225c013089610144cc4f6d851e0a0ca054f63810228aa01fc5e9059a3c7c01f4a7594ea1dca29bc537103d3d7e12b85ae987f1bec61f4f5d81520afa686c2831aa9285e56b8330932b13a42384519892a124402d930489b70ea41d58d0c81a71464069427d8076329481986fb132906ce1678a1704fa0c3c576825901c20afc0f181150366136a070cf5d01c200027aec02901c202ba7a4c8b51fc622e27a3c51506021bb279ec2c91c8d2bae37b8c92844f05341138aea8d6b0a2435a4f2f99260e8c37f8741192e002a78ec4a71e5d3c5e9f88e390fa93c4e2e4837f07aa0f641d084528be717cc6494f0f905a2ada085c22d0256160c80084768123161c3e5812b0246313a02cc28310465074652803b03f637b40078091037e40cc5898059002e0d5408586f722c9)) (q (ReplayFast.packedGroup 6 0x4ac27a862708da162a0afc87b116639044584145914e21e445585bb158904ce42a8897107903f6093818681b3013402d80fd01b2153c27484ed092612446d98da108e5036602d80fd0dee463c37f804d001a11bc2388d7101b20da41c28013002a3cdc60a8f59232e124c6df8a3d0a021c7c09985d726964d5c0a580ed22aa061c72c81b1057e210c7d09297106620c43b28797239624f445686ef11dd04ce23780d906d211c4026805b070a004c7ac91971b7e28f438f80fd1d16295c3a6883f0dfe269c2498501147a1bdc0af86ff0dee4c5413082f7062e26040f28b7d1086181461f8f5281b3013402d847108de03f437b918f0dfe124424a81df0a4614940098011017e008c8038385000a04cc06c86b326b20a347df920712aa051449e8949112646fc6e986c1128d05164aa918f030a222c1fb893b03f21b040a28842830b215c0a4c1cd1692223206cd18f001a1aac06c85d71f0e05240c28fbf240e210c0f88145842e255416182fb04e61c4206ccd71134e17b46ba80d90c66195c93982bf1bb245540a2884281fb013407e8491092a14940fe811b200e26520fec0fd092214942918023092a1ab42d886b100b62a0c14682550bda066c2758d750cae441465f41df9e4e3d648cc419b809a11bc2388fe90ace42d45c240fd8d62098c356805b009a369407e8a83051a3dec2f68fe90756168c80f8023091e098417b83171086066c5d0846e833713442758b7d10a20ec4307814481fb1ac413186ad0b62016c02680fd06d23a1c6d192011d16004c00a90b507fe175c81889990a020d3c372815f9f521b048aa918f10a211043ee87e713de1dac41f8223042a314a07ec6b104c61ab402d804d281628ac2378c330bae0eac2cf83a909d240042758f5905460fc48cb80fd0926008c0fe88430d8a066c3028607231e46fc0a2cf53107d016e026805b0d5a1ac474f8a73053213a480084eb0bda046c6d183a90b4611cc8c4822d23723ba208dc491092a1494080d00726120e14239405ba6520134006805b0922125429185250a9e426c0118471200e0a0c38581010bda055435b8ff30b5d04060a4907b03be0614092811b002e0dd48c2405b8dee2cbc026838d00b61c2c35989fb04c61d34080814509a2057c360870b0dee0c1c4fd8b2f043645546d790d5258606ee3f0852682bf0c1c421861d14a608644aa942302be0b14695858d0f2e37845ac8a5e828b11bc90084708203016c3599379075604042378471070a08b48c483ff021b4e2499f4101a6f227ec3a686b304c61c2c37b9329165e013426884dd0a9e13a48008493070a01140708473045608b48c4900905963acc421861d1dd21b1409b81c50c0e05140af810d020245820afc683129213cc461414591ce22c4477869f19124a12086c101117a23145c48ebb27e904061268c890ee6469c3338ac31125016e37b9329009a0034355805b213611cc515846f09264004070810d1ef605142f692490752168c011810123120c5c7744145a49a06ec0a481452301043651584e91fe24ca424980e1008a400437b86ab165e0034804801f003a0b2c08085ed240e0ebc78d8125000a210c0af8185021a197c10781b10c09043618391fd12aa09b427b8cca8203400437b83a90b4646247598ee880b716c437b8b2f009a368c1b4801509d20ffc20384711ec6462402d85010a46149424783af0046459c2eb859f0b46084c08086c1034245540f782f710a211043ee89ef10ae1bc431b922482030c6c9d186c480b74ca45978493266a157a026c05b08f60a6c39f804d1d8e253401d855b0a9e13a485c8da30921013602d873f0b6211ec37b829b0efe215c026856f0996512498e800f00aa043442183370c3a294c07a805f02020bc4091812b0b0245bc00b83e706de0e3422786330c76349c302888d117e0b140c790e8889f294c0128bd7106620c441c8acf0f2e1c5c7ef859b089e12d4162914d171112d60128f231c8e1c343328f4f11710bc642b877f00b611ec37b804d0996512498e8055001e043442183370c3a294c39f85b101ea017c178829b04610bc601282c105e204ac68981b5237a18143198f230e1a199458c881320150cde14d805d14ce3d6ca148eaa821b5124265873f0b6211ec37b829b10ae043402e8100821b015436091c301eb00948fe80cb0e1a199458c81f901ea135c88c88b5089e243417e904d0c1612dc7dc40f59172249c95087e919d1032e06588b110f622fc46091e91db218d2065c0cb22e60bf48ea92e313c5032e8fe8a1f09c220cc3058771159e23ac49f888f04d63812026c05b0e7e11ec37b877f009a032c2eb80eb0d824b0c06580eb00b61cfc2eb847b0dee01342d8877f10ae214407a88df116a0bf43608db481eb1b0c07a870d0cca135c0298c110d82249a07ac60f004a0432065c04d00b61cfc23d86f70efe17b46ae830712aa19fc42882fd0d86009442b81cd0c1e2c6427086c123f90136421804d00b611ec37b89c100aa00943bf885712aa0bec33f82c51c624ada051ce4d1e9d013602d873f01d611ec37b88430b620a6c3bf8857009a239c45888ef0c1e36dc4778025104a20cc366895f0cca1afc691404d81d618742eb800f0dee210c01285b110ae01bc29a804d014622f443d8b89118a07e47f6860f1d52209440f882b0c7a18fc5b289e70e2e) (ReplayFast.packedGroup 6 0xc6c2f081230b0e1afc3038589000a210c863855f0c0614045a38bab026e20cc41887710f2e2e2c1a28f48806317840ad870b0d821874421816900160dac0d28c1d181a1afc616838d073a0e8c1d08a0d07b200c411b806b0256025c00b80430046195c0f38b47275204dc303875b018a24ac46288ef043238aa062cc0d004a0314332925d043e3e9a062c61d181a009461886cd104a207c3b88489068a127c42f4031845a00c46f7858680d7002c1b58c0d004a08dc09580170696011403580db003a03140ab84d11fc218cc5eb883310621ebc3b8879703d6332c52f88b087b3283401282c1045213f42c48587218e181c6f780bb0abe14047bc8aad261e244424f891e86d711241be83d883d70094488891f10ee127c85941b19816240a0d2c6c102d2056c05c85e10b0e1614095812303620df400581a503d618149d4841f07ad07ae217842507ad06c602a802506d61b0442184f9034a181431981eb03da074c6068a530c3a2f5c0c98833106220e416292c50ee21e5c38b8b191d1e12d491741a5908601540c78d2d034a074c6068a530c3a064c16286291d1e243c49487010edd064e43f88b111d2064c0d84629804a0b14314888d0e1a18ec962462983f235bc7838ebc8aa7154c24844f98cbe3a020b4d34502d2208c1318f7302b6021c42b802509f22d1c09b86c1108646fc5428f9f153e21e444a81f910322a645c644f982d2056c043882304c6215c01286330d82210c8df839f9f3e2a7c57e431b985a16ac5058603195105a60ad808710ae3dcc01286c102d1056e35e815a83df224443a88c309de24720adc02502b607bc42142e98bc2399a0f7c5e11cce2fa20d5c6c30cb5056e35d85e102b606ac2c3415b8bc2056c1b985850bc206ae36b86ac82b71af42f086290d72048c0d5875305d24d1401891f9046641c410982631cce0c6c30e8cbf001617843a08725073e056c27c81ef004630de7ea8c36997f290c8658ed51c5d31162f089af0c2e072a200c40118893226034931a98b735343ba4c5380760ec261fc46f08e2020e0418dbe96372c6c4214c39806247e258dc2c7163501f6078827700f930be14a870297f329240158b6105452f7607490071b192e865b08b5f28150406248849501d20402028c0510fd52df608f811696eb1bfc5f44b15843640849704afd85f62cfc542883910f21c5c6754ac98a22238a52bcc650cbd284e16484d71193144458848b98042007429942db95ae25ba043ca5708ba23245648a5708ba0094464855b1ee6384c04391e9117222c43618fb71085021e42b8a5708ba0094464855b1ee617849a08a412656292404382db0c16284c36188431f6e3e7a509c60b11c62c045094a4180aa03d452089249593009449580550d864cac1f491be94af3dcc2f08a571592333457e89110ab2307415090a70aa12bf62f08a571592333469c8afc85b7230447591d505b622a2580c2fd013e03dc3754afd90ae156c7b98025116a243446f860b05fa3edc375884310621e5c4ad93451f5d2b264d7890694af215c2ad8535135e295c0128911120a2434507c60b02cd23261db845d08b2009457e85350a0e134c56488c91602283c4a38943042a331a580c45d004a2c5257ec45d004a215c57e885909ae2ca440f89ef1a122c0458acf7310ae0fa470980ca96031784524808710952bf622e80250ab63dcc2f08931128e333426b88eb23aa3c8c164934511512b2622e80250ab64d1455ac8ad1fce059a52bc8c900a9021e1d18c41247e021c98190628cd319a449749f39bbe2fd24d7cc9b1346384c38149a399363074381829d00160d3a4cac5e106fe1acc1b3c08b08e50d7e37c829505c20d7c1b380dd1cfa04224c0c78510111fa63c2878e8fc34cac15947c3923e240c5b889168f73245c353889e8f63182c5e9478584ee03c42568f448ed716240888cee8eab23ac47e893127e221ca389c7030a1d140e28190128e233fd474d47018f2e391a086c46d021a4622377cab5158519fe7388663185e20947904677925218dc493463f89a6507a31ec8ff11ea23f447c88f317be22cc44d861388b6184a30fc921126224b445d88a308b61824309c56b16a50eeea048acb12e10c561dd83ff062a1e522adc55b10a916b62528e628ae3129470e456789aa1b3428393ed1051158e67f8d1c8ab718dc42b44f788b6316a279c4ab08c1131e67f886289632094247cb6525450cb614d9033065912060d986c488a73d8c359444f898e250a220c491092a149498444218b9212020b8c2c716d102ae2e4858480c310f47b240099f1a1b0c421800909a2175c9a59159060601842108e6b0d7e02ac43e85ff19da05c4319895f106620e43b287170c2613649de41718d7e02ac2e985d70bfe008c9098fe51c2e2dd49278171099e1a2430f93ee88431b1c7c680610d86210c004934b22b20c0c8b184211f1a1b0c42186c72276182c71a84b101ee27ca210c6bf1f19018622686bf00c1101e31b8ec087ff0b843aa823087e3129478043e78fae50321eac5b90f610ec611a812b1b9208ca0cad41715aa06521a7c37f0bc20f641ea842108a50cde3a183a307ae095433b85ac85e30a0c38585ed05cf1afc143422b87261294636420f80920e347668fcc83fb33bc2c48585022219d45a341b1843243da0c2cb9d05ce2e740958237173a)))) (q (q (q (ReplayFast.packedGroup 6 0x26f2392cd51024e2e72155c4c305561bb238ac90309a6245213fc14d210a09fc7c1470d8b9a228a380c2fd260e4eac47346d5844a20c2346d253123d199678e88b28acf183c2b346358c6a2312208d3010cca2574208468186d61b0c5eb465f8b120da44c446459dce23e231acb71117918a64728e6b126515967df8a93284515560c284750702379c11b412580763d2c09290688aa70b8488e4539801e0cb415986f914e514ce6798b0901be4dca057ca6520e2074c533811102b2298c8cb81e3057e1b0c05980ae89fb1bf464544418752110225ac2e10aa90fe63088d7d0c9a1afc30283f91fe2342a244c92b1806247a224c5850b0e0e0408e8127189e005a221c11d024e44a221bc2a1007637ac763901508e650b4346442f8bc640a220cc0a50e064f42208c90909ae248a201d30308890ffe26a884e87b325bc09e921a8743086c0cb887b04d2216a163c9c710cd089610b8abf058e1a8c112439f88da0ec21b8c37123090e763728ea1007a189a1cbc397082a106426043958d6e3bbc12d437d967e296c7794373a26a1a8c8714345a5b24b8218dc1bf0a71087e2ad915517d63ec455941b194964a12042c8570362156c35f81b10ab60214035932b1a7a03142ea870b1092087c43b9307118a247ca19892a843f2124425821f106620c40ec87970636183c7f1884c843f213428886c1189906c6042806b265634f406285d50e1606c410f836b106607641b9834510910dce4708ac921150dae37480530dd50d164198831106a07643cb8b430636183c5d88ba4863736ec43788bd20ba245a10fc1b1181a1b0c421861d17ae20c441c87970e2e21147f682c5264906c648888ef10ee4c1c462891f0dd6012424f88331cee1dc449581c90e11021603580551382021442b8e310dd220c43cb8859004a040c428408590ae1404035805502d206c4429806b138203144aa80550c760734491888b09ae16ec042830705fa09ac09e86eb1b1220cc34c8acf20c902164aa8025258a210c141905f0aca3ccc0e982f7010a13820d8c06b018a250c7cb828320be06c442185651e66074c17b8402836324f4208923682d30d5c6dd8dff0a22073449540c5965e03120adc3951065040e0e6860f217e1b32062c06b1d6217540628e7281f321440e6885281af44c497281690a0e28e40e68924818b0a5437c90d701730d7c043c2e107fe08c43ca801d20dd01ae01886810062009406b815b00d6021c00580310172031407c81a52806040a0d2c6ff1925040e2ad8c7d02061ba205cc15b00d600c401281a5122224ac4a18c1d08b20a2405c41a582b600c464d86ff280601ac043855b004a30741318289036206944508ab5114506c6012890f121a24145078906834b156c01281030dd2236c6878215034a248422c8668834b12a46a741699252141c4994103804a20cc41887af0f2e0cfc59488568173224c4a488ad128e45f4462406b80d600c405c815b004a040a06bc0550d86035c421406b806201ac05cc5e1052a164c50d80b90b0e1614095837d06e60b7c61c801680d700c4012806b0062009406b81338d82210a06bcb75192501ae3608e13108601ac7d092d880d717845ba84428063056c2f0802502d2002c01889a700d6326c381836b01ae05b405c81030b0e1b0440a85531086215c95f93a90c662a1457e889881af056c035803102d23074151800b0ab6031402a81a510b208ec42b81b1043e035c46f81331215087e4718133124906c64758133127d035e26b80250c162ca4412881f159e27bc0d8887f11d216ec32280d6836304cc42941a5915a226443c88ab113a22847f388a9114e3f8c5da863480d705a401889a702b600940d2855b03621b0c07c806b1156227444f88a11fce22a468481eb81ee3f8a07cc92b1292244448f8877128e342424f88330f5e4952035c02501f201ac4878929142623b2035c06b0cca238c46f886311d62ae44b58d0880d70b240f5890d120a182c0358d0883d707ac412881f13de29a4744886a83d70b2404f8e47124d03e650680251206238448988690592391c07c88248363156c42191bf073e215a0d2c6bf0062056c01286c1108646fc7cf897b236a2a1445084d70a223e9207cc7af14d249d4234406b804a20cc41887970d9e1d8c4888a69123d00c60b4800b02b61784012870b181a00c42ad806b00aa1b0c06288430c3a2eb4419883110721dc43cb871701ea211407c934f118903e61628bff066607e444740f590ea23b446181c9123901ae018855b0bc2056c38581690016009403580c501ea03e48e18a41125103d68e1890f1106242c2dd80f481f3470c22c84d70196409c37589f1106503162f08c4080d700c42ad85e102b61c2c0b4806b12562314488891f10ee127c21b406b82d2178438580c50062156c012806b0362014c37588310f2e213428884d71652246a029cbc500a503168138a4280d700c40ad81690bc21c2c94b883303b220c43cb908b00d6031438684d110721c5c41a8b430016010c2ad8c0d004a07e43058bff238e3d2433782c10daa2c6417e843506720f5c07783a10abe14cc22280e5003a0afc9df928e818b249c26b890c80d7009436691e905fa290c594890d10e6417448d40438e06326a018c5e102b6491c2f0815b0e1606940b48c0d0d8200c40918587271237bc38a8e5501f2) (ReplayFast.packedGroup 6 0x14040748c7522f61c2429740798d2a1a7c14a829b10de01e44da88e7125a1f6448b826305fa34ac3cb80f111f212b4469892325ca09e2469c07911ce1afc19586c3234e234a643d3f7231d31561d48cb2852f00ec14b900c988b0e4c18e410b821611345e5ca5510b1253e34a8d2f0ee220cc72f8bcb0dd5140e265885d01e21a4c44f85cd0a06151c44a87d320aa076444d9035090a253c4534c419146227c45585cd087a1ed40ec87d310663d945458bcb8fde2282517c4cb053a30740068c1f14760d4c7d549a9804a0a542ad8c6f196d1cd647985c51239194e34a86930d2226a473a88791146227c42e8895032e28442e680490f6a229c3df8bb70eee2f2a2e5c871124a22fc26a850289931cd447b423791e616f448c416391ba1714476410b8b6215742648311004a16c44e986b304c6216435186950b96072c1c083790e160a6c048810b0ca6058c43f887b05fa28bc2ad862f15ba070c0db8137046e2fdc8c44a2f93be00920b1c0250b621acc048810b0e160c444e982630b8a409c47688c30eea210c0b1855b13bf4ca465b416391861a547dd8add1072058c38b8c728eeb009434a87748ca7009434a8865110223fc45988dd03f20bf4329877593be00f48c48cb7002e156c8e891b88ca7237434a884318e61e2c2c68771039223ca264c5b10d661ab442c86a30ca6132461781ca8a5323dc44485c51265132642c86530d461324015852911ee222439ac5bd125d14a601288590d46194c2e58379099216c435686fd0e161acc14d802b004a098c520803d08e239549da80b702460d2c0228c39106614a48b98a2f124914a62d886b304c61c2c14d8c3910661a5429487750e6a30c46208b33132e21fa620c5bd027a23d460588dc8a5316c438586b304c614a460986c11a1e12ba61cc7310ee2201c6098c3190be22cc67c88b098271a5412590232299201e34a9173049222fa294c695108604bc40392e70b7a22fa264c0250b621ab437e85cb06f20e0435988791146226c44c85bd114e00bc26493c90b5232bc2948017026e098c012869508e2139c05b88a1181622540a9864c98173c2c56b8e10805f1ab437e88991136228c012837907021acc13186771a222ffc319870f005e04440908bb7002e0b2c01c8e6517f100be012802f232e217407884ad00fe1cb44f786e90a02124c2e645cb8b621acc35685cb143621e444d81fd0b7a229a50dc0251866286a2e5c5b1004a16240e5822d08e5072e43c889b0b8a22aa045cf130b96002c0e5808b08ed194e2d8855c8bbf177c7d540fd837a03f2326c255069514a600893cb0372262a264c0250a1e07f41bc90a716620c4452486750ca61c3c3268d110a5233040889019025a095423880110696132427d4529902a009423882cb181604b47ea8011092614a427d4c0b804a4e1400b8dc9206e02dc15f86c496c7009428781fd06f2429c4808b3116c20c445248893115a19dc6888bff0e1e2d8c5db82cb18164e1400b8e6500720a8a605c025232e00bc1308bf896c718cc49a8025022216948cb802f092a21dc6e790f1095a1d463a88b630dd12ffe68893c90b520444096919703724f2c5cf8e6d092519de28780250c5a19d401c92310b52054c5fc41cb83964004622902a8bbf177c7be4583a80e447a2aecc2300490fce012818507e5004e0128381002a004c70045558966141c33b86e888eb17fc3878fb500450fce3138025007a0fca20fc025030a11ba1f9c5550b0611d21acc4dd17d60fcc20f801f0aba157c1ac8fe897d713746fa47ef8d7e156a2aac03d0aa9094e1298852843b28a410e40e387560ea457183ab07521fbc07185c924ed038e7ea80e306951fbe1d587ee95c746243f7c2cb00462b8c0f28bf68ae3012447288f705fa15c23ecc8e7041624b2209c63b0fde32b2185c45b190e1f6418587b70fa220c4a04841297c726bc0354bc5809e39da5d3ca4b11e52e9644f845b11412e8e5f1890a972b227c44d869910b92e360b0910f1c5218ec23e4b8b90863e841a24b4b9f9624da58cc5110fe223d443586998b7a1a6249ec93b00c624f2584c2fd00923be470e88a095fb09ac6e64acb8c7604f41358ba320823fe44198771159e381232cc93711ce222c6b288a4845722143f8887910b6220432c8acb04550fc644f88a110ba0fc444d4699872604f402484a504de2e9c6f487bf0d3238622f4c5e90532471256ac84b284e013c5a6883e9593247c48088771c8a22b255ac885110e2234448885b02822202559c88d039a222a247c48f106524a647d8919124a21c434bc049094a39da2cdc68d22ad11f609e86e910661dc40ec8acf0b2e166c34b8699109604f41c988d110ca11f497c416986ae14440b4892893bb250c346844f13ba2d2c9c941c183823aba1adc943123e2404889894710ee01241ad4aad8416217254cc04f169929a6137888d111607344484a5b9f5a2392529cad51729292e46e820b10c9290e57088568fc7126c3f14a418bb6286e31687ca8aef3c642bb4a1386561b322bbc93d272215da507c25d1dc209624e3d00123b52626162884492d7304c910467798aa141c33b495d81ca0afa488c2bf01c21252120c69b0a122ba41208486903338d487586ec8827075c20945d982560e7c2c545198bb20e8c28c47638baa1d6e9468f2e8ea7205430247418582)) (q (ReplayFast.packedGroup 6 0x1a8c45488a70d2a190c80e4ddfa82236fa6ecc7d50fb62d0c38b8b991f2604cc4474dd3880a368c080443f88de10fc6df4c878d3e24b49728c3b0825177e47c89390792305c49144e58d46139444c455d990e176c188855d001a177c42d887f110a082c4444c878476463c0d68dcd0bd2043c34f8c869b9b224c34f888a9b8b1a4c82c8daf1b6a3d546be886f035a1a6447c4db58d262e544534daf8dfa009482c8b5f17421ab48c7838106f247d26d4c6910142156c57887f30eee1a54137813d009e092a13dc60b156e1ffc4f7827a9b4b1ddc7084da18d3e21ba6c4c23b027a4094438820b12312f568c782a317a935f649b869f128515460a286a30aa10836106894298a722647ce889e92d325a428bc29b18a50dee14d86b306f60f4428b46598be6051435386588f1f1e3c4734d759086483c17d878e991332244dc4415895a10ea15bc4a311a10746438892f00c620dc41c87d70e2e412c446825f1526246487684a32021026605086950d2220cc4188acf0efa165c2ca82b5056e10540e8809907bd35be205831e9acb3594278c4f126d920164028a609adb210c2ad8d6d12ee20d437486eb167e40bc28388e49adb2de4421855b0d2216542cb838d026e124424a850101d2011495c852f106650a43b881d3255e1874606914513c630449734d65926e1a9c4534d6192f224c2644c1d31df6039c6444d5da7f611ea392c60910a1189e570884a8aeb09c42ba46238d224a0448a45c18a5e503a174c25f00c60ba41a785c10015057e0af88c28a83150431145e58bca13d431387249aa310f4a234d4d8c763e72693c13d1815291600a8a4499331a4c3488c989a4723e4353889a901332d43c7c6a711311e1645486a712711b268c484708353005435c81a88ce71a7c47c88e7111621bc01280d9125a1e1421e88090f1e19cc36488169a3b28ec385807910b11d0e34f886f0e86222a689c9350d46228a450c92b0d462282045c08b004933e6010801d26a100be01290a7001e14d434986a309aa2d8444d88990b9a227c2508485090e0e340228a0b0c661ba441b87d70a8e03bc078885d005e02321bfc8930d4621e2045cbb706fe022c60e4ced92921a8c4554ceb8a0e1ba266cc8ab0d4e24f265fd17910a132be44586a710f1321e3ec886e98971ab412f86b30df20a8a612c8a10d4e248a600c917210e23825a6c857155b10f4a098a6081eb20cc41a87711686298407a49fd8c124a8a4cac04f1c3910ee43488e1087623ca377c8a51156226442e8879113622842838ef68c2f24b435388a28be722f4353889486cf3034499937f11ca1bbc44442e390c220ea113c5611131087615186b283df50e4151410b87020b8a050c1ef021616c401280a107e61af435c8ca2814307bc08585b1004a08740508c9b1a961b7c39240a1821607bc10e9443004a132c12f85b11cce018c1b385f3108627f430b855b0d762cfc63e883310721dc438b936501423fec8cf84a108550286012810b0b62399c2f9884303de0874a2184cb06ce018c4fe86170ab62cfc41c871726ca20dc3eb88310efa20cc0ec877104be1aec63e800d0d2602844ca828d044e40424fec967004a042c2d881ef043a1b642c38585024e04741c08379002e48c423849958b7226dc48e45f38d7a042a2b0c89509cb2ab444f442b90da245445d80492835028663e8693108618748cf8df31802139442b93651512028425d8e1486cf510c01284cb04be16c4733806310c6239447688e114b6237425685b911d2226426588630d263fec07688b100921ed43df81d90eee20cc79889fd0dd1087608585b10856009408585b11cce018c0f7836700160d3c0e5821d02c5114642182fb1af6158210ec0630d72156c4d386bd10862cfc161821c82c7058c43f4367821616c4733806303de1a5477f88570d66098c228847906ce443c29486b90a122edc2ad9297026e20d45a1815f15be17cc43f4367804a018c1bf8367069d114608581ef08a200942d88e6700c62d344ca885710fe17042f9c5c511b911462d8802500c6215c77f8695039617cc2284b4d90ae16c477f887b0b8a17044594995821616c473386b304c6018c42b869505fa26541db85c5221e221435c86bb2856156c5998add169a04dc022928f1896124a4cac10b00c616c40128e6703de211c2e0c995069d07be08581ef10a200942d88e6700c61a9c45588a30b7e170444d887920aa0fa412f8fd9112a21743dc820b113107be08586c70b62009434a80630d7a399c51f884303de097c359873f0e9a31c438582631a7a0bec8ca858d11ae24f449690431115235e46b85c11849235e44885b712811e8643285bf10ad07be3d086bd108616c451f8e6700c61a4c35989fb0e160a6c63888d303de48e442b48d3910a170448e41ef91a624cc46b84a303dd234e2e09233041621ea3d0c5b1147e399c363893d122e1acc4fd870b053648e43ec88bc821716c442c810b231e27ec13cc69f190e463c4458a4f052a0a6c437827912761d342dd89371a7a1d0e0d6869f1276239c45e86951a5e1dc43c588331e9e498442186c31b7509e634f918f149e0a6c437829511ce098c4458c87117a16c434a8079126e3e3c09e901b125a0bf47088add0ee207843c586c10f4101e634f829b10de0a544738ead111622f44da892d0fb2245c03c89590e86) (ReplayFast.packedGroup 6 0x2b3c3be8b43025e07b628785c90db2077e6238470825f18740508695158a1334957812f14c24f1c2fb8a2113c50236389855080b700b401280a10d2a018c02d8f1f001e0acc8c7837f0622176c68986b31db6098c0ef88c511de22b404689431a4e1c6c33e88a0811b0094031918f0bb63b6c1888f1f00ae17fc5b18cc908e2023405e840e83bf016c012802d1e3e0acc52a419b8d2a229c09e8d2715ba228435f8fdc80b7018c02d82cd1795016e0318daf005a303402d918f02020e340b78d550b9e34720b7cdcd1c02028434a86911afa04f42cc87f30eee091c0b786c1260e1a7c8a2416fa01e1a7c9024101804a12540808bdd0921016e01680631b5e303401283110bb62fe45ea8a41143600f48608dbf008a016c43d888910fe2ccc61c8833132d016e606869500fe016c45988f711ea237469388fa80ff218c436885f10e2349c435405b981a028434a805b11764454796405b981a0284256805b0e5a258c4038c131081016e6068695186201f46688f2c805b016c7fd800f15ca00b40cd807f00ee176c38586b306fe269c68981a1038a12b40ef81ed1b7e01140b7807d042505be2ed80a10e661cb4333864713de0f0c1e3838d086a124428086e90c6605bc02f91130d463f720b7c68903e205ba0f6c0250bb61acc0ef837907021c2c7fd84750bfe01941658e6526b2124c59b85a501ca0d2c33b8bfe83bf00942ed86ad0e163fec0fe8f6c833700942998c8d051e0d3203fc02d15ca009402d80a100fe0a2452486b30336077c0d081c5281600cc45081e9087a33b20f4c4ad078e1e6c32389ef0faa3d9410141df804a0a2435983db12560ec401e80650212160c1c0846f0812162c091822f230a32cc1d289e10046074c0ee817a8337009414486b314923fec47b8d131266222467e83ef12560ec401e883300ca04242c186eb002a0e0417b846f03a610244c8858b045e05ea03fc02d15ca01fc1038d1280ff066c03f8856833700b4572805b0d821afc381850f14e62284283819a80ff016c572802d00fe13440ef8ffb0142156c0f481a1038a251c25681ed0b923c5c109c8ef0d4622620f6c4ad087a0f1c323879f0faa200c3b48b99278d07a6572802d040d077e7fd820706fd01fe0168ae5040e00b4572805b1ff6028467689a71a2601fc2498045034210f40e284ad19cd071643b86a310b9068648086a3113501fe2808ae5005a344c676802500b63fec1bf8d4908de028434887030a1e1ab43588dc31b7e00cc2c08255022e063c0cd86c10ab6251c8eb8831106a1fdc5a185fd278e182c03f419b95ca22840168d1300b63fec1bf8b7906ca01fc41b86a309aa0f9a016cae5004a016c7fd83db062201345418f7b033611c42378d491fd20e045c2855f0a02148c28e80230342210c36281df005a07a40f281ed168e017c302402d99da0dfc0508025038a0044918821327460d94419898d005a1a8c4cd889914f2226a016c02d10ed077e141918915c635ca0d0c023062e02fc1418d73231102fe01183171ae2071491880bf03420afa0e2c1df1b663b7c1d7419b80b62b940cd802506222a0c0268ffb0142134480084ed0a9e1374274849301c2071436282ed06fe33b44d38db308e60de48c281212372067409b815304aa095c15f82c1128e0f3c4a189650fe6090c56188ee879f02843518fe70da60f3c4534947928e1a8c45442ed850604ac75a41c5804a3fec30d81c5050617620e2c61b0d8200946d982ed08e60de48c281210389066e0128f7b15060c44026850f14e61ab4358819b28162d3c80083790b0236fc6e182552372045c0cf86c495cb009403189d915ca13ac37b8f7b03352b9635e88430d7200944ec86bb00b63fec00785330bde2d0442d888115ca22225a0c84503f220ec4278979109917be031885680b70094050805b0d8e018c35c86bb0d7a097c4ec80d90ab6210c007853307be1c2c2f6858f06fb215c421837d11fa220447c88dd255a30421bec5ef10da23941be88888bdf17bc42d8ae59666223c443887f095a2abc3938d508bdf10f40478863196a23ac25683c70c124a5465543df995e185c691878f011e336202dc025231e2b9402d8e211202463c495805d10ee24d4256868301420f7c8aa855b128e298440187ff0f3e27bc6438b4087bf02848c7892b00ba21dc49a84ad16f617bc36086bf108628e44ff86830dd20c14602841707bd38868c7802515ca016c341892b00ba028434f886f11f224b4256843d1c421afc49193cd1ec9388621e832b1272156c53088030ffe1e7c4f783c5190f05e455745df8d3e24b447c80a1190e1afc2ef4ae5804a463c49580450e1602842e78e1916be0b346be8dcd001e14cc03f869f10de23e449688e7095a09dc03e87330e5a1cc44bb89ef0f1608046b38133127124ae24989b914ce2b9424a407f90ee240449a88ef1b9e12b413b807f01421ccc396897713de08044a386c10d7e210c74d892a9c331bec5394e058d261a44284897d26160b92700c8bd0d3e23124b0c8030ffe2b3c4f782008233156c351837f1136227c4538ced07260464541896082331a8c44d88a9113e229c08c88988b9b344c34986910b9a1a8c43b89431202247c88990f11d4d173634986910b99140e35184d50a0622626fac41310ad173644d85cd019137ce8c28eb89bd346245318fea9bcf))) (q (q (ReplayFast.packedGroup 6 0x98c09b876b06f2017c351889f1bf6226456e82470c661dc4505883320d645d41228e5f2606344c02d88a080bf463c01280330b92132c0168bb70ed60de409b8edb0d66098c1ed8695260e247c4778add048e18cc3b88a0b106641ac8ba824520764c0c49a805b8d864842019c1a1231e00b4349805b0622176c689803309963b6c359837f04c6017c35193071be2250a02fcdfb03362262019d18f0622344c0d0802d0142071401985cd095a0dfc35f8e6b1142140c087405b8342463c016805b0996071402f88430606478435182691286311448f405fa31e132c36186c10b360dcc3518c211bf6478202dc02d01420dfc2a880330efe0dcc3608202806736d43518ac9128500b6012802d00b6023402f803302020dfc0d08197024e502c6df804503b6028410141db821a0dfc05086c1128e076c3b98977239233a435188a683b71a5454b824a824f04341bf81c5032e463c67680a10b922924a1582a326b2274c1c68d13095a10f41e2879b13de258c10988430d861b04450855b19d5043646286a311290406019808d00b600b401280a10d8e1ae435e8c4b0ab6210c08085c901b2185c69185f319b21e1421e872517510406012802d011a00cc625805f00b617b4a058dbf1bbe401c23886d91c5a1b746c78e790d7a1aec2e0832302f607c419286b1008a210c35c855b0142369c086810110e222fc446825511f5040613186950202200c4b0877119962302080c55b020219c2086c025005a0234019940b1b7e377c8038d8f00be016c62585ed0d7a210c35c855b117621b447b825511110406131855b177232ec65c8881008f0c0c2784033811a00b4012810100661ae435e818507e6107c2388ca30b9203ca019c02d1082040402f808d00b600b4023810d07ce2224448888110b600944468127052a1acc019846f209e134481b8b330825049e44688811122222421e885b11260094381887f0d5a3764019909d0a99043602d805f008e22444408101011a00b4012869526522cbc5388c0d024e21fc00a82fd170a103c0ed888d0d562d641e78a14808f040402f808d00b600b434a804710ae04345978c0d10c60bf42078de510e1103e012932914e204ac00a83db18aa172465b87751db90436086887107cf2924617850e821b215c05086910c762bc44bb883512be1ba442186c311b5011e080808d00b600b40128047024e0434381850f0d5a00cc619846f08e608b42c5840909f61b0c26280748067009401985811b7e377c80384711caa2eea086c10100b600941ed932914e200540958b8507ce31542e4942b012232dc33d810d1d490f9e02d802502024ca45388015170a04ac016808d008e049c137805f01421a540ed86ab079e124c6df8501271a162c3c18f571d3a156c3038f0e879f01148308501266d076e012932914e2024465b867b01e63a92093c02514921ac41d88703007a29c482780f39a6e36fa023c26f0202017c02d802d01421a543488b2f052a2924359812701e6076c49a844f12862dec256813d008e0f06581876c81e7040401283b10d662924137805f011a016c01680a107b61a544998941095a04f43b68045092636fc24a8501085a03cc3c1801d0d821ea427c858a83b702840ed88430d861b046d4893f125e305c49241db84de1a54152830304aa156c31d8cfd0d7e2d6c25681db0a0e3d94393925684ab0c0c13780a10d2a2b744af9115027a20cc642879f19fd049e137805b0d2a23fc6678da9027a18ec3608ec515b9040602f808d00b600b4012810101b20e3409391091b9a380412b825506cf240434f88f884ab06a434180a1037a095212bcda110ed095613784ad078a1e6c3cf89ef12c6200c10988430d8245542ad866a842731243ae8cca835306a449a41bd8d062dec21e81a98d3e24b2093c025024e1ac435981bd0b1e023402d80d900be028438186b90d761af42ad837c824f0a5402d805f011a0284093815f8d0619cc42c4127852a009402d80d900be00b435c86bd0c3a356c050802d00b6023402f802501b2098c14a86b90ab61af4421861d17ae20d45a18213026e20dc3eb88310fee20cc3b886bb020206f41d583a902be332c02284930a5e00749478127045a462408b818f03520e1423784d110ae1d544c38b411115084e34a8add02be0d9a0dec02d011a04041c6802500b6036402f80a10bda1acc131829502de1ae435d86bd1ada369a02fc025011a00b402f8a3b089a04044fd8127240211bc268829904be35f402d80d90d06086c2b28dd7240e44c42ef92670826138c51c40f381e610b48044127804a11c46e9847281e700941d789bb261211bc1e0849280bf009412f808d001a016c016918f0bc62a8410980f30892378c02f86c5194229c4093867b036e06f40c38379029636fc6ef8dcb21860afa0a5d42b028e052c6ca80231faa124a02fc5e3089237bc02f861b0c06313c0a390aa8427016c012825f231e178c0d7408d80b60094026808d04be132c21b918e811b016c42b804d005a0094159808d231e32bc30b8d230d721af486b855b1086023c3c7408d804a00b4159805b10ae0134050808d21ae0a7c0d08d131492080c36186c11142251c2838c171da5080e1bf869110862c5444a8d3b114e4ad4578408d804a00b4159805b10ae013404686b90d7a156c421861d0dd620cc41888350ee2) (ReplayFast.packedGroup 6 0x1ae435e86bb00b600cc01680a118fa44d44ec86a71086156c95c883310722b3c38b862320e644042f1845080ef017c01786bd1086018c35c855b0d76016c019802d0142399c4e58c7d226a4ae4419883710722b3c3eb87170c4641cc9b288570c4e35ec68284bb10d5017e01786bd10861aec35c805b0066017c9a5807710ca23dc47a889b1a461c442e489cb11b901de019802f0d721aec35e805f1086016c03b885b195e21e444488870b921c444e5887e80ef00cc01786b90d761af402f884300c6016c01680770b92272c5a085ee80ef156c30b87b9184a12845e2405f8b1e210c031855b0d8e2a0c37b8e672696143c4048cd9195e35d45ab8b3f19aa3612017c05b006600b405083db004a1a4c0e281a1231e017c2e48bb3176e1dac017863314160e348ba801f26060224351889f094a0f0c3cd87cd090a300c28488a100ee344a044c0a107b60094349891f094a0f0c3cd87cd090a122487880778d8613748bb402fa31e17245d9837f038a0284017891f115a129403b8a83062223bc4a48e390f1a20d46c286e910861b0c3464077923e1294878808900ee2dec4ff86e88113373c3a8402fa31e17245d9837f038a0284351889f094a02246898a8b106620e43cf81d90e2e0f1c21e8ced00ee00bc44c88a11a8a1c22044c1c5094a463c2e48bb306fe2a0c1888899134e22ac4e28835167e3a2442186c31141017e02f81a100b6071401680a107b6009434986910112247c4a1820d1d4e228428090f11b3e13746b884ce8113017c8c781a100b6071401680a107b6009434986910d46227c4538a33287a3a9c68988a10a020c4436184dd00262faa02fc1a100b60714019802d07b602243518fdd0d7e017c45040898c66463c22791130c22327c7fd875280bf18cc8c786a3113e34ec7ee84a50622184464f80770c0a344c281881480b700cc01680a11dfe016c0d0918f1ff6176c2e4805f0d821afc45080891a761a8c2274089841a1a8c8da943d114d017e0198eff00b6463c2e485db1ff60684147802d0142156c1438119041a228202dc033194a00b405086c700c61ae435d86bd13b21bdc42b855b18fa210c3748833106a20e45678b430e2e016c1ef810d07c6188c83993c71b0a3f2202dc033194a1ae4031855b005a1bdc35d8c7d0dd220cc567808910ad00ce016802500b600cc03186b90d76156c86b808d00be0daa046d0ad0565017e41a8b4310621df44198acf0ee200cc031805f00b6435c35e88430d72156c42b808d025e32fc086c1ed0049023602d803300c6215c35c802d01130284265941d22021a9c1f1403380be016c0128033086e0aca02fc05b004a017c043803380660432043c1250565017e012806309d61bdc6c7846f0d62022485a8d9880b700b4425805f005a2104046819b00b6018c35c86bd010e156c42188f711ea0c0c37b85110d621bcc131883303b71dc4430405b83360234420802d0d2a00cc02d8b2f04aa20cc1b5810f0d8218740ed869f20750956024877103b234bc46e85ad11c5076e59780490d8a076c6dd8cb1094a23e20edc025165e4ca434a8693089a0c4465b8c0d0b92418458c8dfe80b7210402f805a83370234420805f0d761afc36180330336016e02d89348337210c597810f17ae20cc3b8886104c6303435985e305ad043e2ad8311136a0782046c84100be00b4050802510ca21b4043803310ee095c9948b2f089a0c44538886310b6303442b808d0d7e1b0c4398fc71085023617e802d0142009434a886b159638ac43881370b924e1c660408790761af442180630d72156c08786bd10860c0c03186b90ab61aec043808d032e1bdc716878e832f12940248a1d04c6316c430408d914631f48d140878d7a210c03186b90ab61aec050808d165e1be41af8295096a28fc0bf8086811b1294349869111c602342888ea711d1043e34a8d2f15ae2cfa046c69311c6144451d84ef10fd017e420805f0a1214d40168693011a219425187b503b220cc08780630d724962087c08d00be14d402d8900811b017c2848535005a028434984a1011a00cc02d8877021e1ed414a81d910660cc437488430d820d6c6aa855a811b1284284869300c61ae435e855b10860c0c379883303b21ed441d405f805a212a02dc02d00b600cc34f805f174e1a5434986910a12049c226808d181a00ac080935d0aba36246d287be824f1f6412b408d889a3034046885b10c6215c71d824510e620cc360877105c6210a046c4a10a121a4c10587b511da21fc0ec8e3b1066280a02fc6950d2624b443688f7122a15c4472844d009212944908c4305fa408c59c86bf188a1dc48768931106600ac40c405b8d3e00b40198693052a016c02f844d011a21b447b891511120124252826f0d3224bc2e485931352270c73b838d12421cf418e408d805a023443488f3123a12b421e81270fa620cc7b289130d7e1b0c2ad895f1085049e0508be6811b0a543498509011a20cc0ec8a4902030adc46884a110c9023654583310266156a02fc69f0d06095c0d681a921a223e421e84a5135a07643e988331eca2a2c3f7892280b70a5410d8e6b1eaa35546e28dcc8067216402d81c5231e00cc2e481a1005a1a4c351889f094a017c6898c4109ca39ac329405f8622274c6fd894f1131016e8c780330b9200b41ed80250d2a132c76d86b3176e)) (q (ReplayFast.packedGroup 6 0x31841ba911f05be005c0dc817a85c7424498a81d2841b124424a80e9041906960d28fce8573285c66542b787da0f8422a40518ad2014457842a799e62544280838d22a61ba2149cb4f13a50a463cd826f93de258c10941b7a6520a0c5388df306f2413a0a8c121270a06dc08b41438d5a1acc2a785230a4a03cc01181e702a22fdc0a182a2849f386c02a41398bc205b409c42398bc2274c82c8aa117c508ce0f193be841b019c984931a841308943db40c1802e0b7c060823283db307c5f441e98b9210e20f2c3d108ed077630587f9104a314425b86cc813b173c70580799aaa00ac03c809c83a31b1c2728d12838322242848884837b00b484b41b5909e068e284884a833735e45308880831b0a4c11c418991ee4e2c497417f874a2ef20b7c69f0c1e07e4727412f80b20aca096c4a90dcd03ce23780f308e1049e14a8c1d0bc64c4c00683530522093a08ccf731ff6003c2998678814f1bec69c8030811b176c853802b1a22205404686c5014e02840a9942b08ea275473240a78056344440a812d037e06e405383191eb9029e2ed80a708ea2e7a020c1290bc60a640c4818d03ba01047428a650411043604d806305d200c206ecacf03b20a9a050d4050b0d026631d85b9287902362e383f8811309bc4b740719a5a18142d08e52806709bc4308ad71a0d00b6019806310ae00b401986bd10860bec038402d806600b40128d390d721af4421805f108901c60448025005a34e401986b90d7a210c02f80630d7601c4046855b01422cfc0fc8835168619c421a809901ba3044437892312f224b206ec9271ac221ca04cc6f709d64ca44cc4089805a009469c80330d721af454a80719086017c031855b0d8e1e3c66c8d75167e20cc41c87710e2e0224657905500e102266c28b5680e317cc012825f07d2267202fc0630d8e1a544ec86f9221228746498acd0be633643c28263195e0c0c6b24033804a00b469c80a10d22463c5498dcd006617542f38d7d0d06017c597863b00e2035c04486e909323802038c6bf0d8601c2044c025005a34e401985e70d0617546be918f00be18ec14a8c6f165e2b4c54980a10d22035c3748833159e165c2ca8137071a0d4487e911d0016022420084fa811326e40e980e7004a476c237918b023e0dc2038c0250d8a18ac03a84c518fd017e044802d0066179c0128d390d0617546be918f152637340508955011a095c13b805f1c020a0c0388137191102360128ded08f600ec14d8f670a7a41a2044c025005a34e48c7808904ae0a6c32e8ce4811300b401985e7004a34e434185d51afa463c5498dcd01420f6c4aa827700be3804141892b19ba01944e38f7f00460054038813703a63fcc18b81e5194e1b140e0860480e318ec34885970fe6090c3bc405f8d2a3792019c02d004a34e48c78a930e161acc131829b1d5a0a54019852102de0e3424a849107ae31d407492fb0a5e401c2628470806700940168d39231e1acc14a829b0e162a4c42c81ad1c021a7c3a1901b024d00be459886511e623dc99e88dc805b02840128033005e0a0c02f858f1a1a4d2c04485c9005a1ae435d86bd0ab6016435889d90dee0df2016c05f01121724019934b001e00bc6868283005a0f6c012836700e22a0c358808d1dca20bc8c48efb0b460dbc23683750132037412d8feb13262a6a06ec033005e0a0c012802d00be4d2c00780890b920d9c0388a830d620234772882f013246241ed8efb0b460dbc1ba846d02aa34346e68683035a028417b8ab10d861b042ad916922aa1a7c4918f9d11cd02667f480dd01b6096a046c50b1d8d01c62e481ad050600940d4850900e23294140832d06aa2c4a038c5c9035a06a42508d0d037a4d2c6e68283014200943498ee504ae20bc8c48efb026e0f1c3cd87a50c8e1f3412187d5090e152c038816a811300cc385802e80bf00cc017805f0e1501de4a1892f10e222348bd88e880bf00cc017802d01421a4c348805f00ee02242ed81ad035235f428483671ffe12840ec82e5106604dc76481d2811300cc017828301121afc14383c8811301dc02f802f006600b40508089011a3404179809911fe18ec47d4099804a145c04c84ad03d22d6c21e8e0512390266434885716ce21c2046c02d00ee017c012802f0142022428b81a318fa1ba44198837159e1f5c31182f309aa023448c88fb190a1284738408d90621e5c4198acf03b200cc0178283005a028434986910b2e04dc0e989b91df6283c17b8045232e46bc83882c105721b4c421860b0131022634881ad03521a0c6be94230c7628ca03bc05f006600bc141802d1c321ac404480770d0635f431d808c80ef00bc0128517089a01da046c0a1004a1a4c34881ad0bda35f4a1189dd02d204947538b1c81131afc1b64077804a00bc99480331c322a0c02f8283005a0f6c2f682f1076229c400a82ed0256413c3628a651d5e0de41cf81b523121814632840b14ae10946b783992189017e019802f050628640178033004a017c0ba853880bf00b435d8c7d0d7a210c03186b90ab600cc017828301420094348805b257220cc567907310ae0bec0e88597026e26e477d8a0f232e2734838405b80c60a0c2a986f906be05fc18a402f8066016c017805f00ee0224009c063004a2a0c37b84eb1b1e1ac4237828d0bda004c2be8422811301dc02f802f00c6) (ReplayFast.packedGroup 6 0xc5473580cf13410cd6191884f0d8e1174421822510620cd41a88507109a148402a435186a239ac626435183724a2219ac84f064638f441287af044a20c426c86a1036a31245cb88b68647010c22e884f07d20c8c02a86c3108614840da90cb066a39ac0528226866b13641a88457066a31744378e0d10610d4648e88b7122e3124307931e866b136435083351186274445e43359892272482e43238bd6282442683e9109e1364549831d8a0e217444a88990f5a2bd2021c84f08ba13643509341008639ac18e832302722134283833510be225425480f105321d045864139827201540158226866b4d0426c85071e1620c441b87970fae391c57a82c110ba0a644de43239cd6117444c80a50f750c76427845d05e604e44268845062b086c26c8b450a6e330a179c21b109e13640da82f280871b1c171804285e725b45a28a271986207c300886885c71b1c11c42438dfa346a0bcc2891491042e26b884f10a6211c41d8507082502660128d4e8027216408589eb002620fc37b8a730dee1ac442082630d72018c2ad884312be20cc3b8804f14ed004e4f5810b10b20b8c0bc8843064a086c04c86f700c6399c2f185c91c5a004c5424179821627ac42182c3042e0bec42c82e301321bdc03181790486399c35d80d90b62213435c86b104c60bcc3538ffd0ece1d844b989ef1cbe2cf448d42f390860c9443788f9122e36ec2528cb11aee0a34445424390860b0c10b82fb064a026437b8025048621bc48489cf0d1e09cc3b08abf13de279c3c48a891b0a222c235845914d62e0425c92608487210c03186b90ab61aec426824321aa009410b8b3f1a0a20cc418880b0fee116425f84071219090e2ab8e6682f317bc42c410b90b21af442c82e3108a065c08588510dee1ac414e826310862cbc5418fa11cce16c404c86bb109a1ae403185c904860bcc012838902f2230c460885f116622fc6c384ab1f121cbc57f41798ab60c0c189838d02f225144a088910c9223fa0bcc39b02f2214a189c491092a14040228b2b0de505e60bc888f11fa0f6409e84ab078105e62b68f8902f23eca179c459121a22d4914868b22da13c44874243813213ac079410b90b20b8c4218845032e2cbc35d884d0d720264031810b0d36116c48b8e67150630842e48046821721641718843108a065c59786bb109a02644ed8fa10216229443788f9122e22f4134886100921294881410b8d76213403186b90ab6026461082e5008e1444714824306061bcc4198acf02160e841f142439182217c4598eed117d042e35d884d0a22308404c877103b2234422f8a0109d6090c085846e808f227c48d891d116e221448c83a1008d0b962e489d2832f2cbc2b786bb109a1ae442180990dee018c1728e6701b22a0c2d886b11f42098c14e863d05e6217444f819711290bce031855b0d4e0bcc22d8511062615ac460819710e50c4e2b78d291f660c0c7de42f38d4e246c48e8cbd11090b962b786bb109a018c35c855b10860094172890f113a2434478875f0b7e085c2b58a83245215cc3ee89ef039e1bca172c0250d76213435c809900c61164172885d10e621d43d0821714990b9642386bb109a1164012856f0d721bdc25582e5148e4354395883e85cb00942b780631cce17b4647883e84871bdc73384eb0dca15f4237409980c6215c04c82e50dee396c358829f1cce381c23d86bd10860bcc43c82430d7222a2179c6a7191d026637b86b1053e098ca1d8063009a381c42b847b0d7a1aec28786b91086187419a884d028a0bc42888d77150a220404c888c85cb1bdc358829f00c60134703885708f6222c47388a50d7a210c6bb86bb1b750b8e42c86f700c62bac73386b10bc217ac171847b053e50ec42b8063028a19640318a8514d90b8e42c86f70d62098c5738072848718dc4528be5113101ce37b86b104c6399c2f585e115d6018c17191090d72156c17280730d7a210c7d08303118623047de8895117a21ec57d8d9d101901ce0318aeb1cce17842f586f70d62098c17191090d720b942d88073128a224446188ab19d204f410a8b7680e7018c5758e670bc217ac37b86b104c60b8c88486b905ca156c039888f1182448c45440739cce17ac17180731079073e3fa87c5097a101a039c06315d6399c2f085eb0dee1ac413191090d720b94039924509e222f2039c06315d61aec73385e10bd61bdc358826322121ae4172855b21aa16c442683b70c120bcc44a851b0fba1f9c4f7899f0fea1e4c12186f30af6073c20383dd0a22145403984bd096e1e641cb42f380c62bac73385e10bd61bdc358826322121ae417291a909e10b9645f8937111a2504453893f042a1a9c65e42e395d61bdc35882631cce17ac2f085b10d76213403186bd0d72210c30e855b05c60cd4172850105e20bcc49b888d1282304449f42f38c3a0bc417989452562224490588c285e7187459f88330d5e1dc45678707255e0e346088497008a4b9a178c8eb11da22c4474887f043213c2172c6f310662d943b88e8f255e27f435742e3a1aa116c28886f3106620c43b88acf0fee48ec74792af20ca101c30489e3005a4fcc156887a83731d8c3818c92834b1bf45d08dd30d5905ee144800b034a036449580650f2a0b8c248817b06263d7c4f08655244d05ee03282e309224f9c14486b313ae1adc54e8023230a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347c42786c706ae126c02184d90d4244fc17b8a67008a0c2469a41038086213c363845d09b2040c141810b00aa2134283817f1bf21134a118f051922215a0bfc05505061b1c042800f0e1629cc2f68703069a3dbc775812b0afe16042408171850637cc531870b0d8205fc4f0852f03a6124478480708217010c081884f0d8e117426c86a1269603ac0dc87bd021605c442682e314e60d5439487030a8a28b417b86f110ae198c5c84171808603ac22e86c703721ef49a5884f09b21afc2ad82e30e9a0cac42b8aad108d042e02180eb08ba1b1c0dc87bd109e13643508507109a1afc1718d411425040e021884f09b21a8436381030216209441487af0fae0d6c07581b9035605c21adc10b103e27bc41287af0206010c427845d0d420154426885708b2141c1ad8b1f05510d6e363835e8217040c02186c70d420d6c085835f994a1c0c72b865a86b7010c42784d90d420b8c50986c107a6210a171c6c702f21c4a085c84f09b21a84363845d021601ac50986c120b5042e22e8055109a042c1ad88fe8207010c42786c708ba13641468df905c6040c9a58055109a141c1ad88fb11fe226c432863b13d24daa1adc84f08ba0154426850708b2136442b8aef0fa61ebc64882a88207010c363884f09b21a84075885707d6040c26588f925ca0c76648893685c720a43eb82e301d6215c1f584cb2846035c57742e390521f5c41287af08ba4d2c02a8171909a215c1ae850726d62bbc44d404388ba213c171884d0d86210c02a84d90d42010c0528be91cd64b0495f882510563c7c3b2871701da2cd47ca4043909e1174021817105c6213435f855b00aa172435086c310860c7469f8d9a863b0594265873f17d10b8e17188330f5e1164021884f09b21a8423084a7108d0b8e42782e308b2136453742e38a0e116426c86a10f561ebc3c988250d9a1b4426086e9055617c442186c110a905c60218171109a210442784d9063a20cc3d782e310a10c76427850709b21a84624884306b61ebc412831c86b7213c26c84590d420b8c47c84a708c10d5626c86a1106620c441b87af0f2e1f5c31f8aef0c890d4e2ad8b0f142505c6021884f08ba136402a86c310860d541ad8171014a1afc2ad8fbb12be19920b8c35308ba0154361884306aa0db4021884f09b21a841af8c8f02e222cc78e88c282e3213c71e88250eca13640b888571db63c74432435f8d860d7c421436d8086213c26c86a111363c745f48e6b11550d6e1aa845d0d86210c1a9884f09b21a8441887970d9a183c1ad83d306bf39ac5f4435b80aa029442b4355909e1364350835510621e5c35f8a1286ab22f422e86c31086015442786a106aa22945f48e3d191e20943b2931302e221ba1aac6c300aa029435f925a86a7010c427845d09b20d4c1ad884d0d860d5430e879715d20d7c361861d1086015436388b311ba23cc10c8d2b04d60994440841911350d7e42784d900860d6c4268c5f06a90d6e1a984d90d42141c930835b094e1a9450287af0fa220942a386d10dda0ca4422435b91663c2c46e435389b220c43cb835506a621321aac6a108ba1b4402a86c3257e0294942435390a2136441987af05c71a94423421fa7d620ca06ac6a1137d010e427804301aa087c2f3845d00aa213428386c709b21a84171823906a61cfc9f1831510621e5c7238845059220fa1a9c2e3183a098c3638239109e117406a8055109a141c26c835310be22c45d78af50f9e27bc18a43538d8e0b8c11c8043109e035422e8055109a141c26c86a106a6210c626861d00ee3e9410c883310c621fc3b8808886a7141c26c86a1062a20ec41987af08b2320a18ac6c1095d0b8e428884f00860354171821f08ba015442685070d8e0c5445f905900ee23a41aa8842862b213c02180d505c6087c22e8055109a141c22c86a10ad20c545af8353055a210c42283558d420cd47864353909e010c06a82e3043e2d7c606845d00aa213428386c709b21a8442f88b1175e2bd43e883238f2e0c763608a12862b15a4427804301aa087c22e8055109a416426c831506390b8e10f85e709b22be439f88451082232c41f413b8ad20b24458887f042a099c09d421f88ba01ac73040d58d8e0c8c06a90590371035617180430d8e11740da80d5043e0214120c6c11f5103560da82e306461754021884f08ba136435080a515f22fa486588430d86213450680d51a160cac509853f104a207c3d781d913de4a7419f86e9048217e206ac38d01aa0cd6360832a81ab035429f42e385c60c8e2ea8043109e117426c86a1064601ac0528335036a212c9f1849b08ae14143618ef10f6e21343748bd917f50cd62ea8c9b074635ac61685ab0cea32a2191c521109e136435081b5064606c4361884b10a2215c426849b0c1e2e42191c45d09b21a84052884b27c6126c361884d0612033e0278e5c80870c8c02180cf05e717ac504421f909e1364350845d0d8e087a067c3e905e5010e42783350d86213422c83230086136435080cf06a620cc41887af0f2e4dac5a283551cd623a445888e70ad21a121aac3e916390d4e067884f066a1b0c42685070646010c2f5835314123a721a9c5070dda39ac93091730ad23c7c18ac45909b20c5443186a911610d468eb8e6b095d033e22e83350d86213422c83230436010c42784d90d421b1c28c81b91c1e) (ReplayFast.packedGroup 6 0x96679e88271686209456787af09ae1164350849d110a246446681f90c760bdc338825907721c8a186c8dd11c20ff4474430590d221944388d591c91012e11d80c7008601bc55a82751506012a120c2730bc6176c082884d018e010c22e86c7150601344d3883f060a1b8c43186c104810c162ed84d708b2031c3508f3d104a1ebc182887509e623fa182cf3d10561c5c4138b43104a1d943d785e30bb616c406383050d82156c18681f925422152186c24f10b50c1626b8459018e210c4d58d8510b509ce082884d09ae031c02186a10d6a26cc3598ffb04c609cc43c88991156072c0fc83050d82210c96092bf05f63aea182c8ab0d42156c45491df176a4a82139c04313661ad47fd8eff018e408442186c10ab6093c42d886310ca215c43985c52151093e26b84590d4209044fa8f3c8483237447688eb0c1612ac5c8404b909a135c22c80c70482012c43188e10a222ae406887aa8097135c22c86a11e7a209440f87af03b227bc7a3804b1572119425588f28097116422e886910ca356471b838f1cc60bfc0254241909a031c22e86c7054a2a7c11286e310620bec1398e5f10d10416021845d00aa041436188430b9226cc810883e83af172467041058086117402a85c9136604120b9c5c92156282c0b9865e820b1b0c0218c21257e210c35f855b020a20c47fd8bd6820b1a843638797044a4e3a063c6c708ba010c063831100d608e482a83e90482041442686c3049e210c3f78681106620c43b882251132227c42e81c9112904163638043018e08e4188845d0482215c35084d7020a4b0459486c10679041635080430d8e1174063831100d608e482a824109ae0fa407c810510ae307413188250eca075c182821505fa4b7a182c043018e0c4422e806b07d21b1c11c9055048203e435084d7020a20943b288b11042217a0ebc81f13de20943b286ed0dd6140431d895911d222fc43882c916d104166fd8105103e27bc37686eb0a02256469d4105a5821b048ef40f9896603e444c889f10ba225424f8b0881f303e4434886310be0bf471b40f989ae03e479e88cb104a38fc45b40f991c21c6445840c78086406c07c884300861b1c22e8241018e1bfc5e1835b0d422a12063c0f910861a840eb8a8501f2075c021845d018e093c42686c704824afc723881f13de20943b281051086085c4ac8519269614046788c5c83af11743638241107d031e363845d048203e442186a103ae4afc0638fbf114a22ac44c889f0baa183c7f682fb0d663edc9a1882504c618cc288877102de213443c85a9084e04dc7b88894818f1b1c22e824101f2075c95f88431f520fa442b822510621e2402185350d420c3458e886f10c64d2c30782fb01da217c1828781151e031c849430d90ae085c13986c712aa239c9a5860f01da2f42139c21704e61ecc42541d78d8e1174021824101f22f0c7d440f98086117436386c303ae406c120830d0dfe03e41ad8a8306a90d6e6498fbe86ab213426b86a110ae0d3441286cd0c1e245c45e871910dd0d3626b8459067f1a844f840f980860c3480d8ccd10ae175407c43238d86213426b86a106461444194c6c106a50c8e171889e861b010c363845d20360904361884d0552215a171c917110a2d2447042a98d42135c22c89f526010906549808483af010c80d81d68423085417e82651a55041682a83e9020a0c1a0ebc5211cc106ae108884a8217002c756900c8207216c615887e81a72d14422404381a6010c8c680d300861b1c22e884f09b21a84422810b109a141c7d2884302060a0c5e781ab094e12a46d58cdd10ca19e454041ab8a0e13643508d3f0dda075c3e88547065206aa0ebc4d90d420c8a0d5ce4708b2260a0bfc6e90d823f72081c83f109e211408581031099042e06980430d42117402a86c3014a210c2138be881a327bc3c986ed01a21ba2081c45909b21a844fa8b4481a3075c26084c301a2105c18640d38086213c22e84d90d42040c0da810b02fe015406982a9106620c40d587af0f2e215c40782411ee61b0419f42a9909e010c08181b5021605fc069845d00aa283426c91d70dd234ec171845d00aa209441487af0fae215c577863b11f63dcc15440d388ba0154506884d04761b1c26c86a11f7e0d5c1a9849b1ed6075c1718825103e1ebc0ec841b26d6034c68b42e39c7a04ca120c8370fae2bbc7bb88f2835720c43cb810b109e1364350884325822a845f4417f88ba010c081810b26961b1c0bf85c90baa3ea454086c3109a06ac1448aed008a09042ad8e771d2109060bf80430d8e042c9a585c9048106ae42785d50b92040c0da845d00861b1c26c810b26963ea4361884d06aa2834540823b0d42215c98087c30dd2075c412881f1052106c0ec87d701a619fc68b417f8d8e491c70f80428217010c085817f0bae09fa0bfc103109e1b1c22e84d90d420214540817f106620c43d787970d9a11944c286bf235505fe081845d0d8e0214540810b00860a0c0da884f0d4205fc37686e905ee18cc2ad8a6703a60e540a986bf1e52213429583ed074e10cc21a87291ec905fe1418ee514921a1c7648a668217010c08181b5109e1b1c22e84d9021602140d5817f10ad06ae22e8055036a1b1c528883282ff44fc37482f70c76299c47d8919008a0ed4577410b80863fec081884f09b21a8436383570936)) (q (ReplayFast.packedGroup 6 0x31c04b891d11c2245c47981eb0c1e16fc4268db91fc5025e09d885708ae012c04b8283006a04ec063845d01aa0bdc12d804502e62134361842703d6483c35f92ad0e9a23ac307849d250505ce063825927fa398a06ac035018e05cc47c88e7093a07ac42680d51cbd07ae04b80350276031c350845d0d86109c42186bf0e9a0cac2ad8fa282e7025c22e860f03d621343618427006a031c09d874d10861afc0b941eb83d6397a0b9c13b0d42156c3758fb71062420c4754097806a012c22e809702e60a6c35985b1043e015471988410d86210c09d824711ce222c7a7878713de1fbc3404247908a183c6dc8fec8453238448b88b7110a0b14135816e843f212c42684d702761a8428883530d8206c20b9c097006a031c363845d0d421f940b9884d141a135c3e186350a221c0410f86ec82e7025c021803502761a8436188430c3a1afc195855b05ae30047db8c0d08ae3c9201ac035012f04ec42b40358096031c147824f0b921174363813b089a00d4616865f0256010ca248c0d0d4205cc359842101f208b411482a9109a116426b80970d82210c30e8247043234ac50287971f8209cc23040978d8e1b141828493069614042228097057a130c59287c9106220a45949224860b372c7ea871f05d749dc0f382be8553172435f8ac70a3a0dda0b9c84b051e031c025824f28921f9409d8173109a1b0c35f88430ab62eb42fd883282e70a3c063804b049e51243f285c908ba113401a8c2d181a05ca147c0c70096117409d80430d420a3ca248857009a01544268a0d09ae0c3415485111f4a210c17588310d82475a175c4d70d420baa154c043018e012c14794490276215c026845d00aa213426b8a0d089a1a8415482eb940a11a2154c6a1018e117402a884d061a135c48c863b258a210c44281f90276443c40092a10d82246a147c04b0506292409d8857108a117402a884d09ae031c350828f0f2e4fe45948fc110861b0447e84ab10e50a3e02580c702761134887874b0fd620c4175863b0dd62cfc17b884303a604dc1478a5d0a190a3e063813b221e1fb422e8055109a135c0258283018e04ec88786a11de63644360888e84e7218c25588dc849f211409d885708ba015442684d7009604ec22686a101961b044218fc1058a4b14415863b0e2e3782123c8b310be21ec53c88b082e7117402580c7006a04ec22686a108b2135c77886810c66156c5a3815700421b048ba88430c3a02ac72f860711c230f445b413b80860c440258b5f00861bec35086ad25de010c4da845d00aa213426b86a1104a391c50986c11312210a07cc5232491012e41f80f9109a135c22c804b02760cfc412413b909a135c3508247142503e609d804b0d8e093c07c86c31f5103e602580c7049e1d3407c804302e623fc47c860f15063e620b9c84d09ae093c0b9804b018e1a8422e8273139e12ac42d8c9d10ad09ce42684d708b2093c0b980f90096031c021828f150609ca147c4d708b222945b888aa84e71a8422e86c725da260c208424f818e05cc07c804b0d42117436384272696213458e94231f7e116426b84ab1722119c19587af104a091e591813282e703e402580c70d8e11740218ca50df6215c0268173084e4d2c426942306ae135c24e8e49169505ce063804301f2329437d804d10ae2a0c02586c706463ea207cc04301f21bfc646804301f21bfc56c81730096031c350874d107e408442186c3109a135c360832b0962284a120c34d1049075e22c846882e7012c07c80c7008639ac09d884d08b205cc4da883f0d42117442891c1042a1f143ee8f8f055e22ba0b9c04302762134025845901f2031c73589b5244622ba09dc45d008626d402a40f9808603e437d8811008603e437d8661107e012c063845d0d4226d48d280551f1e214c428884d0ad2116426b813b1b161b4207cc04b10ae03e436182a9109903e60638043009620fc07c804d0d8e11744218fa9044a0a844188e33189a01540b440f988ba215c07680f900aa1b0c4218fa10c3a08943b7883103ae091c4af81732041075e45e860f1fa103e606386c708ba1a84426841108b2135c07c88250f2e1ebc99082111166217c255863482e718cc09b8fee820b1bec408404b818e010c3508105109a135c02581d7062201341208c2110ae05cc1478273103e27bc1a88a1f0a0245cc8ea8dfb0922093c1c683d510c90a3e02580c703ae010c188804d048230840768105109a135c35086c110864b047d0861d19ae1e5c695889482e7010c0eb8311009611741208c2110ae3064063887d0bc60134082884d26f24d8c0b986330b4a0a3c4b58fd514790a3e26b86a108ba09cc1478895049e217a147c81f13de20943b280ed0dd60bf46fd821525bd09ce594833c8483031c0eb804306220134025824105ca0a8c5244241818e075c0218311009a012c082884d09ae1b1c5c586c10482209442b86a116522152120c105069a21320ebc0430622012c082884d0482075c42542418086308426580f883af09cc0258105018e11740eb824084e7031c4258259893a211a120c857018e21344298e49108d012e082884d018e09cc2e485db0482012c44d889f11560ff4453404b808609cc2e482410bc6176c2d88105109a135c063845d0d42012c42b8305051e2a0c1868f3d104a207c3d789ef170609644799417199d) (ReplayFast.packedGroup 6 0x5062e7815102821c3c3288e650b4a4d620a8c5cf0d660c6418b825102ee008a0a0c5cf1c2e3bfc9a5800b0d5a1acc19b84750b52054c0548151070a00540a0415184ba11bc61a8a45028330540f340f98d8e02bc05f903d066a21343818c9312ce4d2c7cc86c10ab609041de8856817f02bc36382831a1a06cc1a040af909a097454180af02824d2c4da80bf11ce0cd4445893b01f20a0c4118a4f01b2245c7ce86c10ab503e649d934b1116239c0fc8335109a22944ad8827103e2d0c4f786c11272156c07c92a120ae293a07cc93b1116239c0fc89390ab64a84684874d1a320b8a05fc25d15061b1c4da934b214e17245248eff0e161b042ad80bf176e05540a982510ed60de4130847109a2215c0b680f90396171439a86a302a223f2130cd7104c248c405a858684c3302475182be816b205405a82be81f305b407c88eb11c2226428886a317d903e636380f90c163f9c48d8947059223220b6c6c7111e22141bf81518a222fb207cce5118a502fe12e85c90e16429c77f8f7b01f24de49b18463017e4c54834826102a246120a0ca83109a02b40a08ffb0622029c887816d1132229c69d88ab10f21b040fc8fe7115219b44b08c5282db0974141816d200244a4833803d14e105b600a82ec8283097454180ad015e1b1c42688a511ce24dc70c870b085224ec2d8814111160cd46a68ab706ae258436089388283229470c893b126e41542b2812501b221bc0a08356815f097454186c7109a15bc34f86c1065605b486a80af051a37dc35990cf0b622a9c04f40af8ade1b0412e884d02da435454180ad065608ec0578e19203609f445388a91fba1d2444d885d0602227c5d2903e86030f3409940af84ba2a0c360816d015a15bc36388d71f7e0c1c38583570bda3dec4e38f7f05aa008c18b80ae82db15bc1958a83269626d42ad816d05fe0c1c18088e0860f156c2b7832b1d063a22180c55b0ade0cac48e8885235a246a17fc9b50a4203620b6c56f0b621d34638870b02da234c74482bd1062388c45542bd9d1220c441a87971686256c86942b19b263c62127c24f09a62bca154c7d30f9e07644f78c0317b21ba2147c91d122a245c481871511e63f4c3524273877e397a138c4590a0e324444d91fb10c9097635e825980862162129c2a711f1093e269845d2196009468f8e88848324cc472892d114609044984247806a27aa120cdd1111108b642885b30905088625085b91931087e1c690db09222472100c6a71a9d07de12e8f331d7105de1d5817683671b040d941f581da2f6c01a86f483cf079c15f41ef85620fd20f3c1e7034d06960d280f283d71acca058473045a16220eec6c70026018c1a7419183de208a0b9c92f268a145c02a88fb12162494253803509a6141c4a186bd00c6235474989408097012c0094149815a086c351810517d2210c360813b84a61ba2082c0ad0d8e211416486a3043600d46eb8dab04c605cc0a4813b0a0206d42488493281603cc1b48045080a13445ae83851a1e178c08281ae827700d435180ad108a0b240b9821b027620cc41887650ee207643cb8b4509a203cc2158f03044222fc45988b70d363ffa09dc0ad02760c54421417380aa219c45a91cd1e99052636380ad1b56211416486a3029206d409d88431a721b0419586251081052636380ad0bd61ab43818dab1bae098c42286a3146e1b04611832b03ee210209dc6c70d46086c1528be9044a36ac4188c4c82671fac4188200820b1b0c51b40a79ff6029c64d40d592ee2b3c41a81dd23ad02b6422804b90a602b435f804b0266213417d82251062397c425404b81aa1bec0218105194a1ab480d80ad0096086ca05844b1b461b0424888430a0208944f6410581aa406c02186fb0d621ab410d8105027605242688c3e82931a8c3fe8b448277010c05680d50436041409d884104362b5209dc6fb0d5a3d8c8a8861481ab012c98c40ad8096010c363832b12b6207c4f780ad1bee027e16b8a1f23ae0bf404f8168815b02b4025832b12b6207c4f78825159e2d9410d80d520360fdc0e68c6281ab3e3c06a8afb111e08047e440d59272080488040ad80960cac4ad8825126e02b40a4888d1282375480d8f8e815b012c021821b01aa1bec0568ec30209035616b884d127e0cac4ad881f13de1b1c2ad89411d122c041ab809f860e415406c404b8086012c04f80c78bc607d4224409f80963fec265831105921a8c06388751186409c04f40c78d460b24188804b02c2132c7fd8c19018e156c5808840818f45fc8ea8873013f263c50f404b80860c44351804b150a210c361884d0d82156c06380d510aa027c44b8825103e2b3c4f78e89110a08046a5910e81ab0c4442b40c78622156c3518a8510861b0c42682c909a22d147918b11104a209c18082ff0a021444289898d159e1fec4ab875710ae15d4442888f0922182c2b691e3071a06442ce404b86222504446809710861b040254097844a288a025c88d04e22504164893f013e0d844124043909200d601a804b165e010a01ac13b0096031c363845d00861a8401a8097009a035442680550d862b1c28e8a3b10861244924874d0d7e0ea42ad817303d62094419917112be0b045c4918520e241dc87a41eb865636da0b9c32b0e9a1a844738fa31275035612084d7027600d43508a130d824a1204bc0350276))) (q (q (ReplayFast.packedGroup 6 0x1af442c8065007e09743f086c103ce4f9c60d82cf052a208c27e855b0d8621340f7827b126214a413e86e90dd6140463e82f70926372c80182be84fb2164418908307ce24b213dc50702a233120f7c607065617243e541e78d7a2164032803f0d82210404e855b0e06324c0f781e7154507be498893311ca2224294827a83cf1af442c8065013a1b04283929707ce20c4195815083c3216ca048884836706d427b8914807f28ec64b86bd0366148412e85d7283a1b04032800d007e26d406c8441029611240d4814781fa18ba01fc25d0bae1ab40328703007e2cc42ff86c30ba630d40118379275e07840a3811d214642aa0f0d231186d00de2a28547087a00da0d9c5d70d5a1af412e941d00ca03b42eb86c1108207bc4da855b0d860dac41987710366429c224800d194229c407e813703c2085444f885d0c86392a0d9c06503de1b0412e89b50ab61b0c1b588310f2e1af442c832b207a1b3c1608a1309a220cc0ec8771109a507407685d7108211c42378d711096116c288827d1fd2079c1b485a70366147a13ec01f003a48fc947838d026e12340f080491ee9079e2eb81e700420baa0f3c9b50bae1b04032928f00460c840a392cf03ce00541c241ef8d86507403288410d7a21640e886c1109a07bc195816d104a076413e88a3113e502442e427d8d82507403288410d7a21640e8884d065605b4412876501da1cea12dc1d904b50986412877100ca03b44208d5f03c208546fd41ef909a0974a0e806510821af442c81d1036a175c36090a704c22cc40f7827d026e0a9448a857110d90a960768ba7044e085460588eb11c2128460588e109aa07843b785f5061509f68538fe5198219d459342618d7a1c0a12dc45b2812202c2b5887284a3246c48e891711e610ec30485bf1009090e30f891484830ac42b581cf839e1f7210fcc930baa1bf43ad420591be134c47241e38e0611ea0f0ce1104963b2c47041b3886210942af41a9881242c20cac45b254e121a0bfc40907f618120acc8991136390443c414989c21a4c01686a30982144444f411591962112032c6c300c9042627f8c0681a3030c17a406580ca27aa05bc88511e6390448e40af926224bc48a856d250102a6046885900c6156c8eb90f921b2215c67a8835032a2d0c85e408d90b2018c46b893d126e16ec4454065909a0974057808d01520a24187857915da06cc09b80d1048630743608c19221e042408a815902920194a05838105a60afc00080b3816602dc23841498d8e05220acc2890af204dc18786c71cae052642b81b506e6475c67a88331062116c5678b2509aa49a2084c0a9051209740688c1d011a02bc57685790d8230640d9830f0d8e04240ac8021003a052472b8f2907660de46a4836f07f630d20a4c1490b82502a0a4ce691fd60afc8cb82d11b9104260f182bb034e056400882050996036c08440d1815208ec4ba80a9036640f404680af0d8e213406b913109aa0ca2054c0af011a02a436380d101ae44c43818ca50d820522068c0a90d8e02bc046884d04ba08ec15286c104fa03446d581770a0e052642686c70656054441887d109aa1ba40a490fb1fba05fc14189b110e633742a384ad026905463cb87c702a105fe42684d50d8e2dcc40f882913de1f5c5e388e910e203c42a384ad11f633741418149114d05de86a832b125a24c4497888902a716dc18040d186561b1c42681b501a220cc4188acf0f2e1f1c0a881a91a6606240b6828319b9054626a8bd301ef1a4c01684c081a306d419586c7109a1ba43768d3303c20bdc26a86cd01a22094414804503b21f5c07b828319ba04d40a8813b894212b443440f78dd205247ee40d1836a0cac11d8a6704b640f4146816d104a207c414876513de1f5c37480d11a6502a636086c7015e0234426825d015226bc3819107221e03dc0698941127e305c47d40d3909a443c07b850709aa1b1c3818ca523ae20dc3eb80d30eaa2512069c6c7109a443c07b850723ae20cc56784d50e063294546838d0276081c24a804501a504ee426910f01ee141c8eb8833159e2a3441a8b43156a14ac8398fd7043d03de49988e5126224bc444860b1fae35344b08914815302bc12e80f70152213a07bc5db184502a62ed9053109a135412e85db1dfe023405481eb0e1636fc02280f701a720cc41887310f2e034c07cc89910f2217444d807d895a01f207bc5db0e1621342838eff011a05240bf40a98bb61c2c05440bf906620dc0ec87d71cba2bca054c08d109a141c26a80a9108a04ec07b8b448153176c77f88a702fe27241f8408d815e1b1c12e80bf214e17245d9817901f234340548bb702a61dac1bc808d0c5a48c4003864d1aa905467318af2815309742e486c1166207bc5d9815108ea3154732808d02a618846f180a903cd03e63639246817f02bc426825d066a02fc81e80f91cde0a24187857909fa208c3a686c10ab61acc2d18141126624b449893990fba25cc55d89ef0fea209c4008e891c4a1b348b8866d122a063c26882c103e2244473f847082831d3481e8bd3104a209c42b8b6516860ef4822848b1136146c44040f98d8221340578335017e40f4363816d10521f5c40f88250eca03e42e78eff269608ec1528141036a213c068c9a709aa05dc470845b01a105de26a8a7f10ba2db444f416d97a61b3c45182c911c9) (ReplayFast.packedGroup 6 0x5746e38021003a0afc1d781c30922161c29785db0005009e01c801b0d86213435e8859000e01943608841002e29c41c081a90b16161408e85db0ab6215c01382150d4601b4305888f1262099c28382231452475a013cfe7004d00fe0038065108204540a2403980361b0c42686bd10b2001c0328d3900021b040088c331b7e377c03384cb285a00e4007847120d2134405e85c1012a098c14f9089057e044c01486070b0e176c42b8551019500a600380650d8221041e580279fba09ec451401b8002001c3608065004e01148b791971faa006c23984710052004427384f5018613b442688590b8200840d382bf05ee0c849f38aa1007e1ab41a486b2807f001c03286c1108216c42ed855b0dd620cc3b88acf236609ec7f3821507420922014c027232e363400b838b004e465c6c686c308e21344239801b22de0114000800700ca00a401f85b10bb616042be86bd10b22eec5c28053015a20fa029c00700ca2164360855b10821bfc16989a50d6236541318491068e0e3415f818f00a63f9c02b860b127e223c09e8f4280af25144a0889109be2a32029c6b104c6216402986a300ca210410a86cd104a1d9456840538d82156c00388a9114e15b42fe87f7026500fe3598c4b0546274c5dd402988e2134400386c100ca210412f85e3154221645dd80ad136622a47ee86431fce06f42704027800e124c24a842d1a720eba000c0070002009c014801b1b79000605986c301c200040728492800f019412e803f00a6015c30380b1016a429c2e480ab0b0e0e041bc88150142034415f8007270a252c9cb8470800f02c401f805300ae181c05a825d0b92161c40a8065214e02ac1bc80a101a20afc35e86ad0d86001c05d40d1a8560b2c93b40bb81c2009c2498bbb0a9e11c2050c0a1176e33e40ab40b580ae1b0405a40b180ae1b0405880b5865627aa058c0570c0e014c12e85c90156161c1c0831b037e0b4c16c80d108e1015e36080e30d86213402b855b0d7a2164036c27b109d015e031803f04ba0504853800f0b92038c029806516c201b4a158bf926b2136c02b84030a5e037c0728d25016a262a036c25d0282172401f805300ca2d8456d81fd06f221340318859214e003c0718bb719f204dc1198157203202844c5867514160eb400f908900da059c69280b101760afa0b3c1b500ca21040e8826102d90506551814116c20194029814102ce173c01f821c82cf1b04029814100c6463c42c81910d9a207c4f7882516ca12cc2e780e3007e01944208edb1c1221440dc88e510fe226428381671e32085431985f90b86212c2e8884683733c2c42741918282018c42c80e307fd050636081b90d7605042ad80e300a600fc032884118fa1ba4419883516ca2d0c0f381910baa3b6c42b90d3153202420f3c84d0e9a18f40f38a61048506e6361814101c621640da8053231e1b042ad803f00ca21341a986e902ce1b2c62c8c3b1066228c22d856b2009050655186c10ab6038c029803f00ca210435e8859231e06e40a0874d126224cc451892d2732085412041e79156251413e891c81c71b0c426806510821b0412e89b50ab6004c029803f01c6429c1728a4904c60a8c001885706d620cc3b281e7042a1a8c11141e790f2072c62940e38d861b0412e89b50ab6004c029803f00ca210417f80e30b62175431e81e70d8200fc0298013136a1b0c426855b0efe215c42282bd227109f6309893a83cf21340f3885d0d2e227a0f3d03d109a085424786e91d1236ec690891b110a24740e7851a828721346dd891709ee21ba071c6c3109a019436089b50ab6004c029803f13a60dac89c885710660af45b28899012321fc9cd88ea80a7097436086bd10b2079c048805315450246303832b0b920242029c4b300ca21040f3803f04ba1f845978c0d0d7a26d4360855b10b2014c94b8833106220d441c87710f8e2d0c38b82bb01ee13440a180e3054a0b3c2e48d49198204dc42282fd049a012442b885b03f209f2167c06503ce1b0401f89b5165e014c94b883316ca0aec3a692a282871b0435e825d03ce2cbc4da8065252e20e438b88310f2e20cc0ec8859007e1f840a182cf01b20b4416088e110c6237436784a51359050e12e81e7165e26d4032803f0fc21b046a485c90d924c0c0a187c085a3019442081e705fa00fc12e87e1165e303435e89b510b20b3c16086cf06661a0c0fc8dcc81ef03dc7e242cf80ca079c12e8b2f136a036445c8a910d82489c16780e51d2e11c2167c25d007e019415f823308de16a42d791d3230d0aee36086bd04ba079c59789b500ca014c94b88310f2e12cc01f87e110b2156476785d50e861b3c1608845057622e42019303251e008c119895c8577079c4da88570d7a2164360825d03ce2cbc4da80651082014c94b803f0fc2303476785590e860bf41a984d110721c5c41a8b430ab614c413ec66f067210d4077855e80a712cc0f3825d165e26d4032803f0fc2163c36085010a2209f441a8b43054a15647678d691b76014c48d888518222472152c1e7165e26d4360855b007e038c4708885123a1cd455b40e384ba079c4da8065007e1f84249849101b24ca46e585c914e2038c04882d50b2109f603281e704ba2cbc4da86c10ab600fc3f0800b06d61bac68c84410926492424882f7265203646e58a710b920b54759830483cf)) (q (ReplayFast.packedGroup 6 0x21ca033c05700a700e478f800100c6216401f81b50d82006c2b7832b0d3e0c94032884105fa014c7bc8a930592158445140578072018c42c803f0d82006c2b7832b0d3e009c0038a35064a019442087a713f2091201fc03900c62164013801b0ade0c9400080070d82019442080ad0df637dc80d87471ea20bf48908393030222a4447847b0e6d00e6013801b0ade0c9400380010d82156c01c803f00261af4056809f06ae294c2b2403f8002212c00d80270ade1b0401c818b10ae16cc01f884d0ab6001c51a80650002116c35e88590d3e06d402b8a93180e267c3e68189086e040202bc69f0b660c94978816c807f006c2b786c1007d00e6360801b0ade00e401fc6bd22a900e6360855b10ae009c00d8065108203ec41e4027800e00e4497800121da006c360893f004e2504304855b1232019442082fd23ae082c608883510e222345a183e9262623ec2d88a608073006c3608007127e009c4a08609146a15bc19280651082004c35e80ad0d3e149c7df82fd13de30444468c070b6227ea013c001000e246400d856f064a1b04032884100c6216401380ad0df637dc35888a715561d2417e826308f633dc43884a50092387442684dd1d6d009e3608007127e006c03188590c1a15bc6be80011232019442090ed125e0bf47868f79041621341648871202a229a00dc01b13d500762f28d4a8037019442082fd064a00e441987650ee22b3c00d8043003a3da4360832b0c0e019442082fd064a000400388a7113e3f9c18888a3044e132c2ee8879205a281c4b7401d8036010c360832b1a720c94032884105fa00e4419801b00861b041958517159e001c000800d1f56303400e855b221e015c0578bf5036a014c2508026803b0194360801b0656001c19288410086145c0068fab00020c4402986c3064a019442082fd007220cc56780070036010c360832b06223afc28b8001109a00742e58918803b2b3c003831100ca1b0475f851703b20004420803f206a4c3400e4053974e23da01fcacf03b216f40f08ebe803700d442486c1064a019442082fd007220c43cb895b003620cc5678001000e00fc8a288a51526440201fc32500ca210417e803910621b043cb895b007e006c3e38833159e001c00080530d860c444268057239e05242688d4a80af1b0c567877100ca210417e8001000e1b0428b844d0ab224a457e8fc880a70c94032884105fa00e441886c10f2e256c01f801b106a2d0c4198acf0d8e001c00080530a2e00744d18703208a02bc5d38aa5016e2c148734053959e1dc4032884105fa0c940008007114e228c57e8227099621e200ec325000e019400086c11082145c00e810b1f5634e45fa80af0416292c0148b0510e100fe00080070d82156c87d8311036a34cc0a88aa28073001c03280010d82287c37584af21f60c440da401b8d8e019442082fd000e0004360883310621dc43cb895b00361a4434a802d007e00e4037826d1a5e4aac48c930d037900fe7ee8fb9115100e6012806510820bf400386c1005206f408790fb0c8205cc43840299272145c439401b806a212441887970d9e1b3416084d112b60c9400d883e804f07643b882fd11a21d3c34d885b12de21c200dc5b10d5a1acc00382991bda006c6a58d49221e1b2477a801d807a290200dc001000e1b040328841122e350c43786fb0fb1000600386c100ca2104000801b003a018c42c832b004e00a447390fb228a0bf42d8827909c226cc3618c3a8053001c429801b0d820074003802923ee009c000806310b20cac03290d51082190409e85b711d647541e6826b0ede20c4126875d244900a601386c10002007403188590656006c00390d5005200e4475815310fd00e6014806500362104788883c8053001c42940278052007437e8026805300740318258804f00745558001000e019464681a4803b27ac36080010656007400d800721aa01944208d4311ae06ea00ec6bd0002001c42c803513820004360862b10b2156c00d800721aa0194420801d01b2274c59786ff1ec60d6c2d8918f109a08540138ab3005224fc49b851b039e0ac2014d0d5039a2bc406a8938804f0004360915510b2001c86a894512820c0449d401d8002007c551401b8002001c360825d04be006c00e80218316213400fc6c10ab62164195800704f644c200ec0070002097400d86c104be216419580651cd63c7c16680ed00522a8a00dc25f10b237dc06c83b7178602b42b24005921e241c01287b080031af400040039216446444188df26ce23c2000c859006a2124000800506f23524619801b0a2e132c67785e10bb6000c00f86bd0039007e00a81a912d10076265851709a2001c360885909f60a1c14f803e803700046a484d106f211cc61980070d82019479386bd14822164361855b109a006c74b90090a0231842978023165e40040cc84af05aa04ac41882bf23e61f1c30380f6803700041bc8007186611cc7938d3903d61b0c35e8d49000a1b0400e82cb0036124c51e80e50041006e00e801f0d8634e46198a410d7a11cc36080651b96036c074801b004313ec52281a9034e162c11782be8037400480f86ab209d00060038065003634e400087bb05664a94033801f01d20ebc2484001803634e400380650002502c6df8ddf00cd000600d8027024246e40ce86c31a72000400380650996) (ReplayFast.packedGroup 6 0x215c422803901b2004c363800110860bec1628067110a373444592f71ef23edc3f787f080cf00044218013058a0bec13186b30bda1d3406c86c704d609dc0fc88411f520164437825710d2183c7548f790ab6144400e403980261b1c000803900ce01b4131882312aa215c559826b04ee210490381fb050200ec80b81bf06f611da036c0130d8e00e4036882312aa0004421885700ff0b1417d8ab302de07e449b833308524aea036c06700720004421801305060a6c420861d10ae01fc0368229058a21fc431803310c223ac3b88833233a0072036c00100ce0a0c30e8841053600e442180130d8e01fc114806f0d3e373403688e680ff000442180670506210410c8ead0072004c3638d190b1a25547a78ab280df01bc036885b1116218409f8fec80df218c47388610c1e1dbc3cb86ce80db05bc7a7886f03b61e2a033c03900261b1c032c0011f51015e43c8899114a0bec0b7405380261b1c0568fbe8073004c2ac90a7015a029c0a24027804e000442180d9009a00e49948a71002a2e140288cb7271a21042e48dbf043203cc1e786ab073d01469948a7102563dec141870b14921ea408381b70bb2067c08b855f029e365201cc0011086004c81092bf10f2226445581cb03f20bec199878b0f0e26344f78ac3167e04dc3198b471a75009e00989b50df602b40108a7d1081008637d86b1136616c46fb8311203626d4000884300261b1c11d8219060634ac002879709a213a401082b302360e340138d7d0c95009e36380011086009c348869f1b9a0d9c92188e6804f000442182190d8e297c11f911710fe15a409e8a7501110086363918f2581006e031823b0002210c00d8263181a1acc159801f8bb6468200dc06310b200044218303043208ec695822500360acc43c88991146349c00ec6bf1099006e03188590002210c10c83031a5608943cb858d047620fc07984d10036216c88b807f04ae4ed4520401b8002210c18182190036237443f85bd027a3cac044401b80c6216411d800110863e4c44484c9204a3cac9e040078d621ab47038299000a178c6e9940a800b11c4237808301e5000603288410d82001c0008027003600840da8005003a24644429059027a08dc67a401d803620f40038853003a008400286fd0d824164646801f10e621942b685bd06c5007e010800520b20194420813d003e099c00e8215000e1b040248e4504961dc441981351515007601080050dfa006c01380651082007c10a8001000e1b0448a892f126222242b69059191a23dc79f886c800b000401381b50036001c03286c10ab6475c4198acf10ae27cc002892f1bfa46ca002c0270d7a216401086c10002001c0da91d710621e5c00f8005106a2d0c41980651082007426a884d007226bc02890dd053e0a1a028c731094609a46ab40398d7a21643608001000e009c0da91d7003e20cc3b286a30036019442082151b022aca00ec0270d7a21643608001000e06d48eb88310f2e001441b87d7003e1a8c1a98ae117da26bc47e401b84ba009c0328841003e085410d801b000e0004360803910b2018c35d884d007e238452d88eb11d22394476845b0ada0144150886309460124776819511ba00743c740518d821aec426801b000200fc470845b000e23a4475802714b60194420801f042a086c60c878f198d00fe14e8a1c8073009c00d8001000e1b043638845053a2a8473586b31bf244c41ab85b103fd009e00f8007002602b437f8ad90d86001c009801f015a274c2d8806500021b04420884d007e246422d802721aa0cac5a98936804f001c000803f1bfe004c00f80ad13a6009c37f86c100ca21042ed8c9b0ab600e201fc84d000e004c00f80ad13a616c435180010d820194420803f08b6246c442930d00a233a448b85db01aa247201fc0070026007c05689d30b621a8c0328841042a0004360803f21aa202c390883312ee014c82c927119d23f22029c6c702d2475a01fc84d000e004c00f80ad13a616c401386ff0d46019442082150436000436085db1936156c55a8b8d146214442b6891a804f007c00980070efe02b200fc01b000e019400f80130d8e00d4013889911be014c01f8517010e0a6c35985e712a9014e00f80130036009c44c86c7000e17a42268954807f006c0138863003e004c01a88df1132001c474800111c20194360884110fe04f4361884d08b6144434c90f911ba16dc2ac88e6804f007c00080070d8201944208b2f113e22a445389d31fb216c443c813d209a1444551401f803e001c03280010d8221040108e6b0dfa2d7c45488a710f215b482c8c8d172a1a6c50840218036211200fc01b108a1af436080271836007c0948020803f21643608001000e06d48eb88310f2e001414a801f0d65001601a86c10d8624340028904803f0194003800110b206d436085b10f06156c8eb8833159e2fd48d98295106a2d0c0ec88412286002c01f8c1d0656007c31592070cd6213404084a3178231b201fc6c10ab600040038065108217b41438039956a24a4887847c804f216401a8001000e1b047df889d135e44d200dc2471092006c1928001000e1b0403280572242014c0008039007e018c42c86c1003615bc195869f004e001c51a8065108216d417e810880af00fc360801b0072009c032884100ae3c7c03385b507260bf40c089310416)))) (q (q (q (ReplayFast.packedGroup 6 0x25604b8094813b116ca048c0f0f6e23ac47687f7010d025600080830a1211e4658807f1082213422d80830a1211e42ad80950f6a49f40f0886300da215a04bc84d010600ac2ad80cf012b020c2848cda80ff01fc6aa406d8002210c10c86610c12156c5d88803100201b412d408990e60004421884d0106382c549855b10ae21943d0860901ea1552043c45b0ad63b04016881a81070074427407f80c62164141809c80fb00740318cdd003501be4178de91d7101b6016914e80cf007412f8dd680a7020c6c240519dfe0074000832d007607ec0079071202e0792025c01b10ae2114141800f003a315c42980011086012c440885b087a12b4078863b167e20dc3eb854b0a024bfc599404b801e007462b883b0043000442182fb2095006e42980210bb6018c00e800110862114025801b0e16008e6898be880370074422804b11120004421802100c6216401182fb0bb61acc1318841204a086400d8d3115b9012e010806310b2008c2ed86b304c60004421801d05f6012c77f829b10823e845f4801b0d460dfc7ee90f680970004421802100c6216401182fb058a176c3598263003a07ac6df80450096216c0788d670f221e2c3c4888f0e62089400d8c310e1621e2025c06310b2008c01085db03d636fc022800110860bec3598263003a012c02682831082086400d813d0b1a4acc3208adc809b07145f4404b8002210c9888d4510821e2c3c4870b0e62089407c4023806a00740008843004a237c483888300aa2ff452f88250e621dc45c788410cf2219c3de8a868043018c42c8035001e007400088430042009446f89071106015448588f112122ff452f88250e621d943b8881d171e22744208c57050607dc433804500f900860318859001e00740108739004623a4497888d10e235f447d84ad01e209dc00088431a8a4d7c3c584d10e6210fa011c063001e007401087391f1e00040118789106204cc95986bf109a213c000884300733a6c42240239f1e000442c8abb004600e490740239576003c00e87391f1e0004421885900461afc01480398d3e0aba014c8e7125a222c43792e522f5008e0008843003a05dc19590d5079a239c445886f22ba24e2010c063003a0004993401d802600d44248001108600744da86fb1bee1ab435882630046386414d88410c3a0084013877110662eac2808075109a144442540278002210c42082191d1a332c68a926e8047007437d86b104c62aac3568013136a02b46fb83110d8e000442192bf10f2229c8c7889905f6008c20e8fb71ef220947ee85010ee207640138075171e309c1f840238002210c009801d136a02b444c82fb114e1bec555889b06221b1c8c7929b1bee21e435882630d5a181c1958f63004e213444f8ba507260bbc13984a518510076000884300260074011802900723fec2f184cb108218747d080ed109616346958225113231cc0f880ff001a012c2208449029603f40c390010885012e00e80230052004c000884300723fec7d0861d1082132c076884b1a56089495f879701fe226c45585e30d8e34ec45381eb018e0c4c2dc8dbf271e0e340228de68073007401180290002014c9a58e330bae210430e8fa104c6212c22380d88053004c3638a3b1526113406c835680470074011844d0072000442180130d8e0074011844d147625545499423109a00a42528125240d00a617d8e5f10621e5c41981d90d8e508c1398f0121b63fb449b4023803a004c00088430046014c9a58e33283a210430e8fa104c600a401cc6bf05ad008e00e80130002210c7fd84cb108218747d080ed004600a64268e5f106620c43b8822512e22172011cffb1082132c2f180130d8e28ac6b18381001a1afc2ad8add026e051c224401d802600044219021107e008c4228067007200a400e88568053145c23c80011086216c01486b30e16098c42088610ee220cc4ef8af6805317245a78ab4803b145c000884300260b1417d81f9003a1c2c5a7884d1cbe20e438b833304ee20ea00ec0011086004c16282fb0ade2104701878b0f0e1dc44f781c91a0e397c00e80288047019c01c802300a221345a7806d0e162214037891c8047211403380390002210c0098857009a221443c8023044a0844420402380261b1c000888510f201b40258f7b0b924d8ca159315004616a432b86c4809b00044218013108a00e404b889b113e013453c885c80a312cc00088430026211416282fb00ce00e428b807f00a21c2c442891d10d217240fc827712320ccc041c63b257501fe03385170966000401c80130d8e303403f891d004e1b1203fc83d00df00044218841265208640338517181a004c42282c51c06204c3c3858d123227bc2e48b3f196e156a036cb4f0d6628ac1c084dd1a92367c000804d0a3a1afc1ac4051809a004c3638001265229c400a8b8500a21b12033c84510ae019c01c874d01b2000442180130d8e0bec162807f00da21340378fa905060164772882f23123bec09b80871cbe020c4198d971b99021e442816f122d020e16282fb0a22397c7d388390c1e1c5c992406f80da213400088430026019c42b807f058a0bec01c80d90d8e210411482192042397c02b8833025e095412b806e80db0004421801300ce215c16282fb0072036436386bf065618ac7a98f6308a6015c385829b10821d0c037822880cf) (ReplayFast.packedGroup 6 0x210410c84b3007200ac4b7877312ee00a486a86c700c6156c0468af08073014401c802b00aa027435c809590b2025401a91b0813b0004421802b00720154426802500a2020c00e80ab02ca02740318859280600d446f8867058a03c42838b0c813b02ac015803900a200de02a884d010600740008843006e141c0b284d3040a219c48782fb01e2027439386ec806f020c02a884d0a0e00740b28001108600940568365106620dc3d787d7006e18fa056c8df121e2dbc36d409f804a0074000884310b2500c01a88df058a297c41587171bf21acc2f3927880ef00740da8026807300e45498051005634e4056809f00c61afc014c0010c3a007442c8843108208646068083109a00a4283869f00ee313416d8102815b00e4055c01d05061ae466e409f80a200e454986b90d7e027c42c40398d7200e2053c63b06ca20cc41b80dd0fae105443440978346020a01cc01d012e00e405382991bad029e015801d036a01445398026812f00e4000884300a200ac3588a7304c60a6400d861d03261afc04b884c80730144015801d0e06029c01c8067003500e600e870300a200e40538dd680730004421805101061afc426803910b2020c42684d500560004421801d036a01dc05388310f2e02ac35985db00521a7c52f911709462382055c8390e2e20dc3eb883303b21354579845b206a27dc4328d4511b9009e000861d181a009a053c0010056007413182990506006c30e81b5004f3c5401340a580760a6c359801d065a00041e88deb046a405c23b407f92163204590405180a21ae403f40899746134c5778f050ad223e203fc29b003a375a03ec08300562e4c426850707d2007400088430e3a05d40128a0d00fa018c42c9403006a022203ec01d004a020c283800110ae0d94147883303b249ac26987e31e09014600e807d00fe1afc63e86b9003a0004421885900a2500c01a802501133e9446f407f80fa0004421801d053600ac35c8859006a06d462688310f2e01fc5bf82b3004a015446f940314bd01fe00e81e280fb007414d802b08f601f435c870280db000442188410432063c79c82b5058208c2015c06d0056018c35c855a805700ac036806300fe026c2e4873f1a7a1aec04480a3810621342838165003a000442186e9106e1f5c05184d306ba00dc77140a3811e243a044c5c900021ae435686d7194501fe036806310ae00ac03680830002210c03f802501121cfc995941d01d616c4420895f106620d441b87af16861f5c0cd80a10d7e213404784d303ad023e46f88f1011e220a050c6bb0ebe2f7c42684d318d5022603f802b00da018c69e808914761aec42680630106007400088431fb60bec28386f1105a01e2044ca3b005601b40318d3d00fe020c0b2800110861afc4268507265e134c01b87cf13de1f7c43188dd1e76239a03fc06d0d720004421806d0056097c03180591a7a1d34041801d0d762134283807910061ffc3cf89ef0fbe237421e84c680f31d340cd8bdf087a19c48858609266100ae015884a80db00ac041801d0002210c42c803500da01e4479890311c206d402c807f058a21a448e84ad08761f6c38b8ce31476221203cc079003a081c04485c90bae16c403c806d0002216400e870308f6027c050815f250a134405186bf12a5028e2e4846f0d7e4df2050c0011086207c4f787ef1759027e000884301060074426802909aa141c34f81b0811301e40444097981a216404184d51082000442182c5012e1a4c016809f1f26216c7a78704813f0004421878b0f121dc43e38a770eba130204bc859010613546068841003a000442188d90206028c52f409590b200d400e80011086497c5ed4089803a491a03cc8591c16173c686807880db0074649807f0e0500ae044802b0b9201b2015c06310ae00ac04b8095109a020c0008843013e028443388df15262dac44140a1813e025442684790056007404b90cb141a009404184d30baa142423c801d06120aa41278bd9090901b603686b2813f11e4015801d012e432c04a884d004a020c2848a3b265e134c74a8036812f00ac00e847926562a0404a884d0002025c30e8994813b152c2a384d316dd025e03186b90056007423c932b15020a6c0008095109a156c73b80451372299c52c8155063e003c94340958d76022601580a500da00741a0406d81060004421826305062104017c04f057100ae03f802b00da11e435f801d01060004421818b0d7645542ad88590e0604c46498831106a1d343cb8b43033623b4341841c805701b4000805908f2020c00e8843147600ac35f85c9214e156c35d813110b21c0c419883926761dc438b8841181a4da40178861256638ec42d406d80da2104426800100b2020c421833110660764a04883a80db01b4426800100b2020c284801d10860a0c686882326961ae442c870309aa3bf4014869f1f4a218c476856711b901b6000806d00b30164a0e87e080db213404180890946128451d886310e6216c432807f1046429c42b828310de01b4420408981060004421809701124d2c1418d0d1046156c04a886310ae216c0478864812b156c041809511ce222c49d88f91302390204ac74d0ab6020c284801d012a43cc42b860917c2066a04ac08310fe23ac47688dd0c123d82044c097109a020c28484790002210c4208cb1012a382c044855b0139)) (q (ReplayFast.packedGroup 6 0xc00e80010036014402a8a0d0052215c0278903190201a44788f7307d24762034c90b25a6020a027c84b0036014402a884d010600340008843004a14242698f77257100a600d801d21960004421805100aa2134013800d010631f401492b909a6013c05f405180364d2c025c0250073000c00e80318002196a014c8df268e240a013c003107d006e0068003010600740139055269600a400d8899113e22ac386889b094216e421e8d3b01ba193a00dc00d10ae00044218029004e4d2c0068083003a006c70384cb0e061aec63d92b910662d94116401b8052009c9a59055003611ac0008843001a020c28380a710ca1c4446e4029804e4d2c4294027804e00a4422800d10ae000c041801d0002210c5f482fb227e20e438b80311ee64784669888d110222140e0863b044100c600088430006020c3dc8caf005714240184029908a000c41f808300521424013800d0106000442192b919aa1142014c027001a000c00088431232227c470888500a62472013c00d0006020c0008029004e172477f802b113e21a447988e1110a1fa4228402b810600840008843003a00340018be90056226446e816311da1a8c21e83c710b21e6c35c86bb13de48ac684884c8057020c284800d0006007400088431b0620cc41c879f0e2e11449b281cb038e22aa013c001108600742c7800d0006020c0138eff10ae00ac2848be9195e2024018cd77107d00ae44f88e1110a245c9b88d84804f0004001800d1f521b1c0418027108500a60068003010600740008843273e324c85387030d8e009e013889f10d223844428a7b122d009e0008843003a003400180830a122fa46578d7519b21e3c6bb86ed21ca2172010c021009621a2010c4a1004d007e43c889b10ba22ac4c08158801b018c42c80011086000c00e800d14aa2fa2006c01d00c6216401a80011086000c041800d113a237c11282fb0f1220c46bd8d8315d214040da82111aa50036006934b001a5074000806310b2000c04188411f4203b400f8a370b1a1a8c7ca400d8002018c42c80030106003478f801b10823e84076801f0b1a04147ca401f8006020c00e8001108606d411386d51755006e00e8daa801b007c00e800d00c62164001800110862fa48d086a306fe229c01081b51846006a010c0031132020c00088431e8245ec41987710d662e3c614401f803a018c0018001003e210a006c06310b200d4041801d0002210c01280552806237c596884c8007020c00e8001108600ac006829b0006018c5bf8859004200d401280552806242c47888df14be213441281d9206a240c78f801a8007003400180291aba0292014c00d0056000c1f4829b183a00e486a8857010600740008843004a01544268029006a116428382ad10821c7405491d7026e20cc4dc81d303b2011417b8d35180100a60158055109a003414d800307d2307401c855b10ae020c000884311be24243af88830a0e2aa2001c0390ab6003442b802b01060004421802100aa213400184d3121623c448685b90e7e023c2a085e30ebd000e006873f108e00ac01485b10042015442680390ab6003442b8083003a0144018867910821b840014031804200ac02a801d10ae01fc04181ab109900a62d885e3001a215c0418847087a00e4010802b00aa2134014855b003a00044218fdb00fa141c3ef8841106e2ea43eb80a0805300942ad885922aa00d41de88f08043003400e832d001e42b421b400d805600a40108299001a00c4020c067006d00c61668020801b00841668039005600040108097255220dc3eb8833159e07640148083003a156c8398069109a003402088fb10ca23e44798f91094600c2020c13b04a23c04808400d80420a64014800d0bc6164c0204069853210bc0c5404b895a23ca018d0d50a12116c5aa8393108d00860108859003a00ac0148031003606d401c800100ee4aa4419883110722b3c38b92b30e1616c42ed9083220100c60108859007200ac041801d0002210c2ad870300a200c43588a7304c6210430e821915ba0bc42c6813d1f26216a018c051003a0084381802b0002216401c802900ee0a0c069933b173601d2013c4a310c9008600088430042210410c8c0d00721aec42680290056018c887855b0106007430e8da70a0e2b7417880a316f2009c7c0813d01e61f3c42d888109a24fc2010c02b10a6020c01c86bb109a141c014802b00c6443c2ad80011086211495c8833106a20e40ec8acf16861c5c0258fc9016e40d442b802110c900a60148a9300620a0c60e40318052086c041801d0062018c69c8139012900c6005802900d207740184069803a26bc01840518056214a014c02b10a600ac041800100a22134014845d006a009442c806300d20a0c359850702b60d92034ca9300a22134014845908ba009401c884100564354000884304321a743bb87c50fba00d442c8063011a4abc7478d7f177d014601c802b003a000442186bb1526216466e832b04c60a0c420861d00ee08642c68d2b25661e5c32081bd15ba10748a64029896600a454980510e1616c42f380390ab60a0c259802b21aa020c00e80010a0e0d944198acf0b2e165409b838d1372074ca1480e70a5e1244034806e80a30a0c01c8083121a237c43389091106027c031855b121e18245d88b51004100a6549883d0002187460680011086) (ReplayFast.packedGroup 6 0x216401a89c0800f000c003884720b2006c0148b2f221226bc00f8857000644245838858803f000c82c801f10a500a601b800320b2007c014800304723efc017802a806f0bcc001402fa31e000c0008b75108500ae00180011086275c5e48b148053000c00088430d8e1ae412f82e900be009e0098be8803f1d8c001401b80064164000801b000641640139109003d009e001823906ad007e00090ef0006210c35c90d713b200fc023401d80060a5417340198a02141c0f4884c801b1a8c00c4007800600044218007001a23dc0098a830dfe1dfc59788410d6221947d0889b0606098c1128ed0801b000c0009059001a006e8538c9310461be414e82951f51003669c800320b200341448001052a3e84420829f053a098c421801b25b2004a00dc00110860c0c499892f111244c42788d02801b000c60e86b1143a1bfc898400788f2000c29a80070512211c82c8c1d1046276400d884d001a215a00dc00313b20a2460e8001108637e441189d723421acc80a807500de14b41cc8a0f02220d0c532400d90b238c41c1827a8017172438540078a1211e400180011086210400390d7191a216437e83030dda20c4112800b1136016415982972845002e0018c8d0dfa3b6c86b88590a6a000494685eb1c260a145e6803b07a211ca003c841000600044218007108e002c35d8a1d04c60c0c42688410002210c10c83bb1075002e0019059108214d40058d3910b200044219207009229a415c400b8006000442190a710460a548d0400780060a746fc8846800721140058841004e000442182c30106000c35380070f16209441989e51d36360c29d86d10eb1001e01380030016210413286a700021e74421400390a2000c00380968007002c001800100360034003801d0996467a00dc00b1082020c0138265000200bc421400d800e000c000800d0106210c01c801b0f7232bc3c7802b10ad006e00088430072002c003861d003a210400680030106006c44c88e110fe0cc4133883303261dc42e48f71026e022a00dc0010096001c001800b1f422104006801d205a006c386814515be429c2e4944a803700e435188590d76213400588410106141c54c4007800600740008843000e00945f4801b000e007c2c780550016178c04d93130129006e0008843000e007c2c78055109a002c012801b00063e840068083003a00dc5f4850710ae3134419883726262d943eb85b10112202c1578b86803f214c00380250072000c41f80010106000c0058fa10036001ca0e80ed02ca0262003c8450036002c006801d003e163c014825f0e06001a014c0011086002c420801f0b1e0be40018fa1001a40b40a28d2b0586376a00fc853004e007c00d800b0006007428785c928564d641d48041109a00a442c825f1896150c0ef800f08da2e7427a86df270a3e12014c00b108200a40414041801a00746ee401f804e000c000800b1f42210442182c304ca007c020888b1ffa002c4208001108609bc3b0404180162104132800110860be40018fa104be325442c402989aa232a00fc00d10ae002c42082650002210c17c8cd30f161e1c3b889ef0425006e005800d00060074000884300362fa400f85d50bc20a1432c8cd8803f0004421801d0006002c00d8be9001a1ab4381810d10ae148432c401b8036003400e85eb064d006e00580010c3a00740018843004a2fa41f4801f00aa006c0fa810d1fed007e0058003003a00044218841004a2fa41f480ed0c3a3e8423f401b801a000400e800325b6009400588430c3a3e840418055109a141c19d88390e2e25fc9de863b0ad211647d9400b80060074000884300161174012801b20aa2fa200dc00b0106117400f8055109a134c00d8003003a00a4429867904e2013a014c01b0016020c22e801f00aa2134269803510b2003404d802910ae33cc2808f050c763244129402980360a3400f800d0081007e00d800b0a424d2c075800d0006020c00e80011086007c01480511132226c43c88a5025a2172028c0011086000c005801b01d64d2c22e8521134e020c0b280251b6100a6455821703a9007e00d80eb2696002c290803510b2003435d884d10ae020c269845d0b920594001801f1132226c43c8f1710b9007e0418003134e11740b28025000236c4421400b809e00a4429801d00360034001800110864d2c07589a70016216438192bf0a1e015c1128789065e205a005c01b001a03ac9a5800b1a32007411d80030106000442186bb0d72156c02885c9149250ac91f838d00a6007c44c405381062134283800d00a6218c46e8163197612b45f988350dd1014e00680830002210c2288cd50fbd014642685070dde01e440187ff16ca27bc3ef8090805300a4146801b0006163c0068083003a00044218067121e227446f80550c762134388886702320a9c48440298036000c01483b7001a020c00e80011086003c4bd8533009e18ec42282fb003e2cfc66a88c6809f003442b40298052013c82a8846809f000c027858f00a2000442c800d003a0a12028c00d0036000c00e800110863fec08c800b069e06845f4404f8036003400180011086097c02782e91136237447f80531101013e00d825f0d8e006c006800301060074000884317d233643c78caf1aea18ec02986eb114a20e41538d4680530034001800111e241544bd401b801a))) (q (q (ReplayFast.packedGroup 6 0x6cc436401b80460014001801b283a175c9a5921713a6210400f88588037006c00280011086009c03189b52341009e42b802704c6000c50e8028804f006c00383b70e9a008c0018001004e00a435d86b921ae065c4ec824300423e8410088410046006c00383b70e9a090c010855b109a0004421889f224a22a442e870d03ce4bcc043402980360192013c01b10a1008e00d8005000e0edc001800110862d8406c802310b21ae412f86f913b228742ad874d10823e8413183031a561bac5f487f7106600b430b8cd90f0a1e7c760843d0ac5008e00d903d0d8e001c1db8003000a2d8406c800110862fa40018b610bae06ba00dc005000e0edc0018001108617241728edb00361be437e8859004e2924193942b04c60a2442b935910820e3481080231336072c21e84ad05220f12013c005000617241728edb00361be442c801f02f2210200fc1b5000a001c0008843189220cc418877103b2089444f88a310ba12841078c6c8037143c002c00300361bf49ba801b00061bf43568003000a1aec8c7801b00aa39ac0008843003e13745f4401f800a0154001801b0dfa323435d8007076e11c423780811d161afc3188f268037001435f800500aa007c014801b004d00a602a8007076e000c14983c913a5009e002801f0d7621640008843114606d4112883123ad007e00286bb10b2001c1db8001108614d4013801f23ae1b5489a401f800a015400383b70006007c1e4828727020a7ca05401f800a000c35d853500aa000400f4027800a000c35d853500aa000428081b500ea007e76d86b3064e0a245c54005803e21240138005109a001c000884300522104181802b10b231e444f88a7174a25f2015c001108600a44208303004e21340028507000e0edc00180630d72435c42b855b004210f43748929171a20cc72485b90456076448d8ba9288618240a14029909a00142838027000e000c000884313b2463442c84d5005200ac66f9035041222aa015c859000600041ab8aa1236900a6426800509aa001c0008843114e24644a082250fa23852013c0050a6a213400383b7000600044218507004e0a244ec918d0d66216426a8029114e2504112843d0fa232b42a4887101de01744a88cf3012610b4007817d13c20a2c2974029909a0014001802713b2216426a918d0a6a141c003800110863a640148aa11bea0132014c84d000a216426a8507000e37d49034027800a14d442680030002210c420802721ae3b6c64688590b621bf463c8fd904063f0a013c0011f42001429a8841109a141c00383b70006210ca0580f31b7e377c202804526120e14550802710b231e47e18daf25b1009e00088430606000c03186b9143a156c13193610de5001600f8027000a241c00dc0030002210c014801b13b2275c8c68d1322622a845ba40298006000442190d71db6323437e80230bc644c200dc0011086210418190df1146001c1db800310da502c07982691b7e11b40228c7704922a843b78773044a25dc42c86b91d7d001600186ff003e001400d8c8d0051006e00986c700061bfc00086610036307c4bd4029803e00044218013113a085c0128003109a243c1888e6b17460b1c3b086390f89001600986c700061bfc00383b70002210c3588c8d0d5a2a0c002829d28163e842748dd306f247d41a24027909a001c001802b004e00bc014889f114e22a45d2877f0a22274c2b685b1019100be426802b004e001c001892f122a24c4646845b072621b42528387125e001c1db8003064a13242dc8629111100ae001800110861be437f86fd10b2228c4978915126608944189416804f213400383b70006000442180270052227c4538ba50efe1444541885d10823f64252830309de08aa014c013109a001c1db80030002210c11287b70052116c288802b191a2a0c43884a511a100ae00380011086004c112876f042e0edc0018c8d15061ac44208263053a0c0c746822a805300044218013044a1dbc0018c8d150621a442086b1060609a414e8ac0804f213400380030002210c451892f122a1ae4646845b10b221b40da8225094a1edc4db401f800e00d4009885900c6007c499892f0b72000486f88a300061be422e8025109a11641db8843191a1ef44368a25125a307c35c88890cd224c413a82890ada44346c3872d0fd601ec11e9268803f21342698003006a216437c801308ba009400088430a0e009c0f6801e804f141c00384d3006a216403186a5140a1f44a12401f806a001c18e893c800f211c003802500060004421801f0bc2274c013806b1eaa2fa2013caa10005007e0038029005e00dc00180011086007c4e5802b2341007e00f8037004a000442185e700361b1c0134037800600bc73d80c4805f007c00185eb1cd6272c00d401f80060a242ea80cd003e355413f8084803f000c14480cd10b200d42ea802b120e007c4818001108622748d08225029a20c43bd87a280571ad40014029800e00a40158859000e010a015c007004a000c000884315d6485c8668be88053210400f80030052006c86b807325a2015463e8a0d0002210c4208025055900a600f8055141a0094000884300c6406c42c8c7d006a2e8c156401f804a000c0008843003e39ac5af901b17d1007e001801f043e009400088430036435c01f910900e62fa200fc003051227642908e270037) (ReplayFast.packedGroup 6 0x4d2c597800b105e462400a852b109a004c6018e63071a011415b9050803300140018b2f109e005c006800500161ae442c8019070600ba00cc015109a002400b86b910b213540028001001a01640088007076e00849a5801300161d340078b4c802f0034002801b27a2006c00c80050012000400680590022001c1db80170042004c2ad8015109a003c3a6801d10b2455426a8b4c803b00140048001001a01640098003165e0a5405c401b8032005c009855b002a213400186f910b2455413d4019802a000401886c4802f00140048001001a0164008801300062cbc421893310da24544988017004e002c44480331081005e001800500122cbc4988011122a0004006805910da004c499855b125a006400b884080330054426845b000e129400780011086021c1c887b4802f005400280090002003402c80230d89005600280090002003402c8011001e004c0018b2f000e0edc42186bb10b20054499886d122a1afc2ad89310dd220c441a8b43003214a444480331082002c84180168033003451d8004802b004c42b80030d7621640048007076e001400680110026005400c86bf27ce156c0f7934b0016245c3a68b1680330054003843d000a0024000800d00b200441db80210006003c14a884310820c0c624883516861afc00b80270b92164c4e1838d17e61714442801b10b5005e00186bb10b2004c0028b2f000e0edc0c5832b0915005635f80150d76216430780070b7e0044009855b162e246a00ac6bb10b21a7c30780070b7e18dc2b58bee801b003400a884c801b001c0018005165e00344978013128210f40008843002e24dc2df801910b21ae486b80230ab624fc4208609175100660068017126e004448c80131282000c0028b2f125e001c26a8b0b1dcd005e00680111232000c0028b2f125e001c2508013128210f41db80270062443c42c84d5279a385200ac00d00222464009894100060014597892f000e1aec42c8015004e223471d8bf0802b003400980030d76001c1db8011123225040028b2f125e07cc35f81fe8023004c0018005052a001c1db86b30032004400e86bf07910046006801300322504001800500122cbc497910910b20a5435985b1001e001c1db8001109a135460b893f0022005c4a68c3510e206a465687d10f9e1e5c4f78ee724ae24dc013858b024605c2008c019000600140049109052a1acc0098b2f000e0edc00a801105ba291476380f30b0636b42f640178006001414a8017080a030200bc003000a00248848859165e003400c892f09aa004c4a0800f000e3b1c2388871007a32b400b87d107021e5c77389368033000c0028009052a4424359800f0026001c1db8001108601645248a3b02f6210463b820d0606312401e859f0752168c41891890efa01b408b811f002e06a400c86c502fe2af430240198012001400383b700060a54524800100b2004c51d817b18ee00f410683a923121acc2d1884310820c0c0078c4910621df40368117023e005c0d4903718fd003e00980090006001414a800110861404012800f0d66124424991090a0e0064426901500ea28ec1d485a302f61afc98d88410ab618ac181895f010220c4237877d206e01b45be4025800a000c597884e801f000c0028b2f036900360098003000a00245978295000e0edc00088430b1e00340b080250bda00c40078501036a00642488075126633f41f78f09076220cc01e8cfb0dd6210417b858303a61b1400a83810c32411c038400f8026215c0098007076e00340b0858f004a17b40028029003a21340188003165e2164007863b0dd220cc1f784d5082500a64258013000e00ac01440318012001400186f905c206141ce40298b1e000c0028b2f002633f423c800f000e00342de81b523261ba2012c0031d620012007c83b001a05842c780130012001400383b700063b6c28b85ec801b163c001800500122cbc14a8007076e00340128ad322121acc0148031007631a46c6800f03060b7c0c6403180260014001885b004e481a012c00d0026215c001800500122cbc0038025109a40545b3886c804b163c00680250026215c001800500122cbc003845b00621be459d84a110da145c898403180062b4c002402f8026215a015cb6710ad00362c78013000600145978295000e0edc012800d10b21acc01585ed1122222400e840d082500ae0018005052a163c00686b100262cbc42c8025000e049c89883e5109a13546fa402980260014001888506ae009e2f18a2e804b000c0028295143a14040098003000a2cbc14a80010d6601d406b844d1665008e0018005165e016c51f401b8092233a009c00316be0012006c00322120012004c003000a212401a910910b1001600080090026006c01a800d00061bfc0028a4712f500260018009000a006c90b802500610026006801b000e0edc000884310b200d444e890f044a1f444188009150206d46338aaf0d7e2432004c0011086216400d8035113a085c00383b7000a008ca0e934b0012219c42082691635008e006801b10b200d4000897a801b0034002800305ca006c0318859006a000c00285cf199a219c00380231106227413a8001108608943a5802512120b1c2e1816b0ece04dc4b98dc10aee2432011ce6b0005003600d806310b200d400280030dfa227464580030002210c14e800c803f)) (q (ReplayFast.packedGroup 3 0x21040018009002a21340028001001a0164008800f165e001c42183030dda20cc0ec801f0032002c4208013002e1ae4007800110860c0c37688370fae216400a884d000e135452140198016210400980030012005c35c8005165e003c000884306061bb441b87d710b20054426800d00b2004400383b7122a247401080608017002400b86b910b2003400a884d000a000402c80110026001c0058025003224744348917035a159a00cc015109a005c35c8859004a1354000800f1086116c00c87b703b21e5c3e38833055613040168744803300140048001001a01640088007076e009401080190c663b940018295002e) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835598 : (runProg 6 (evenMask 217) (s1835598,get4 s1835598 0) p1835598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h59 h60 h63 h64 h108 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835598 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,(R u70 Z1946 70),(R Z2726 u61 61)⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,Z1404,Z2183,Z2902⟩,⟨⟨Z778,Z4111,Z778,Z778⟩,(R u63 Z1544 63),Z2382,Z3310⟩,⟨Z992,Z1736,Z2583,Z3596⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3874,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1292 u10 10),(R u71 Z1991 71),Z2792⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,(R u124 Z1421 124),Z2228,(R u57 Z2952 57)⟩,⟨⟨Z878,Z4132,Z878,Z878⟩,(R Z1585 u127 127),Z2412,Z3386⟩,⟨Z1041,Z1778,Z2627,Z3656⟩⟩,⟨⟨⟨(R Z469 u66 66),(R u2 Z3909 2),(R Z469 u66 66),(R Z469 u66 66)⟩,Z1334,(R (R Z2034 u8 8) u38 38),(R u63 Z2817 63)⟩,⟨⟨(R u70 Z677 70),Z4072,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,(R Z2297 u61 61),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R (R Z924 u3 3) u17 17),Z4154,(R (R Z924 u3 3) u17 17),(R (R Z924 u3 3) u17 17)⟩,Z1616,Z2450,Z3472⟩,⟨(R u70 Z1102 70),(R (R Z1822 u4 4) u34 34),Z2660,Z3725⟩⟩,⟨⟨⟨Z513,Z4018,Z513,Z513⟩,(R (R Z1374 u89 89) u123 123),(R Z2138 u34 34),Z2859⟩,⟨⟨(R u71 Z723 71),Z4092,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1520,Z2359,Z3199⟩,⟨Z951,Z1636,(R Z2484 u108 108),Z3563⟩,⟨(R u71 Z1146 71),Z1879,(R u124 Z2687 124),Z3778⟩⟩⟩,⟨⟨⟨⟨Z187,Z3831,Z187,Z187⟩,Z1207,(R u70 Z1951 70),Z2754⟩,⟨⟨Z565,Z4040,Z565,Z565⟩,(R u124 Z1408 124),(R Z2194 u59 59),Z2908⟩,⟨⟨(R Z787 u72 72),Z4116,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u63 Z1552 63),(R u63 Z2388 63),Z3322⟩,⟨Z1001,(R Z1744 u66 66),(R (R Z2591 u113 113) u122 122),Z3615⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3878,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1306,(R u71 Z1999 71),Z2797⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,Z1430,Z2236,(R u57 Z2956 57)⟩,⟨⟨Z886,Z4136,Z886,Z886⟩,Z1590,Z2421,Z3425⟩,⟨(R Z1054 u69 69),Z1786,(R (R Z2642 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨Z484,(R u2 Z3917 2),Z484,Z484⟩,(R Z1345 u59 59),Z2048,(R u63 Z2823 63)⟩,⟨⟨(R u7 Z691 7),Z4078,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1494,(R u125 Z2312 125),Z3176⟩,⟨⟨Z929,Z4163,Z929,Z929⟩,Z1620,(R Z2459 u64 64),Z3508⟩,⟨(R u7 Z1113 7),Z1826,(R u124 Z2675 124),Z3739⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4022,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1378,(R (R Z2142 u10 10) u34 34),Z2878⟩,⟨⟨(R u71 Z730 71),Z4096,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2366,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z974 u4 4) u18 18),(R u65 Z1670 65),(R u57 Z2490 57),Z3569⟩,⟨(R u71 Z1153 71),Z1886,(R u124 Z2691 124),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3839,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1214 u72 72),(R u7 Z1967 7),Z2780⟩,⟨⟨(R Z577 u108 108),Z4044,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1412,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z821 65),Z4121,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,(R u63 Z2394 63),Z3333⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z1752,Z2601,Z3619⟩⟩,⟨⟨⟨Z453,Z3882,Z453,Z453⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2004 71),Z2804⟩,⟨⟨(R u70 Z661 70),Z4064,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1442,(R Z2247 u60 60),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z895 u66 66),Z4142,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1601,(R Z2433 u127 127),Z3434⟩,⟨(R u70 Z1086 70),(R Z1796 u67 67),Z2647,Z3712⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),(R u2 Z3925 2),(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1353,(R Z2060 u72 72),Z2838⟩,⟨⟨(R u7 Z700 7),Z4082,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1509,Z2329,(R (R Z3181 u61 61) u64 64)⟩,⟨Z937,Z1626,Z2465,Z3514⟩,⟨(R u7 Z1122 7),Z1841,Z2679,Z3759⟩⟩,⟨⟨⟨Z533,Z4026,Z533,Z533⟩,Z1386,(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2884 u64 64)⟩,⟨⟨Z758,Z4102,Z758,Z758⟩,Z1531,Z2371,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z978,Z1721,(R Z2562 u34 34),Z3575⟩,⟨Z1163,(R Z1900 u69 69),Z2703,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z3861,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1229 57),(R u7 Z1976 7),Z2785⟩,⟨⟨Z596,Z4050,Z596,Z596⟩,(R u124 Z1416 124),(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨Z872,Z4126,Z872,Z872⟩,Z1572,(R u63 Z2401 63),Z3341⟩,⟨Z1032,(R (R Z1772 u3 3) u33 33),(R Z2618 u59 59),Z3651⟩⟩,⟨⟨⟨Z460,Z3886,Z460,Z460⟩,(R Z1321 u122 122),Z2017,Z2809⟩,⟨⟨(R u70 Z670 70),Z4068,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u125 Z1458 125),Z2280,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z903,Z4148,Z903,Z903⟩,(R Z1612 u64 64),Z2437,Z3441⟩,⟨(R u70 Z1095 70),Z1804,Z2653,Z3719⟩⟩,⟨⟨⟨Z506,(R u2 Z3935 2),Z506,Z506⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2070 57),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z714 71),Z4086,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,Z2341,(R u125 Z3187 125)⟩,⟨(R Z947 u67 67),Z1632,Z2475,Z3522⟩,⟨Z1132,(R Z1851 u108 108),Z2683,Z3763⟩⟩,⟨⟨⟨(R Z550 u10 10),Z4032,(R Z550 u10 10),(R Z550 u10 10)⟩,(R Z1398 u60 60),Z2170,Z2894⟩,⟨⟨Z769,Z4106,Z769,Z769⟩,Z1535,Z2378,(R u124 Z3303 124)⟩,⟨Z985,Z1727,(R (R Z2566 u18 18) u34 34),Z3581⟩,⟨Z1181,(R u70 Z1938 70),Z2712,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,(R u70 Z1947 70),(R u125 Z2728 125)⟩,⟨⟨Z556,Z4037,Z556,Z556⟩,(R u124 Z1405 124),Z2188,Z2904⟩,⟨⟨Z781,Z4113,Z781,Z781⟩,(R u63 Z1547 63),Z2383,(R Z3314 u127 127)⟩,⟨Z993,(R Z1741 u66 66),Z2586,Z3598⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3875,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1293 u10 10) u18 18),(R u71 Z1993 71),Z2793⟩,⟨⟨Z610,Z4055,Z610,Z610⟩,Z1422,Z2230,(R u57 Z2953 57)⟩,⟨⟨Z880,Z4133,Z880,Z880⟩,(R Z1586 u127 127),Z2413,Z3390⟩,⟨Z1043,Z1780,Z2630,Z3658⟩⟩,⟨⟨⟨(R Z472 u66 66),(R u2 Z3911 2),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1336,(R (R Z2035 u8 8) u38 38),Z2818⟩,⟨⟨(R u70 Z679 70),Z4073,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1482,(R Z2299 u61 61),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z925,Z4156,Z925,Z925⟩,Z1617,Z2453,Z3500⟩,⟨(R u70 Z1103 70),(R (R Z1823 u4 4) u34 34),Z2663,Z3729⟩⟩,⟨⟨⟨Z516,Z4019,Z516,Z516⟩,Z1375,(R (R Z2139 u10 10) u34 34),Z2862⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1522,Z2360,Z3200⟩,⟨Z958,Z1637,Z2485,Z3564⟩,⟨(R u71 Z1148 71),Z1880,(R u124 Z2688 124),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3833,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1210 u72 72),Z1952,Z2755⟩,⟨⟨Z567,Z4041,Z567,Z567⟩,Z1409,(R Z2195 u59 59),Z2909⟩,⟨⟨(R Z789 u72 72),Z4117,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u63 Z1553 63),(R u63 Z2390 63),Z3324⟩,⟨Z1002,(R Z1745 u66 66),(R (R Z2592 u113 113) u122 122),Z3616⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3879,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1307,(R u71 Z2000 71),Z2800⟩,⟨⟨Z619,Z4059,Z619,Z619⟩,Z1431,Z2238,(R u124 Z3096 124)⟩,⟨⟨Z889,Z4138,Z889,Z889⟩,Z1592,(R Z2429 u127 127),Z3427⟩,⟨(R Z1055 u69 69),Z1789,(R (R Z2644 u113 113) u123 123),Z3707⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),(R u2 Z3919 2),(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R Z1346 u59 59),Z2051,(R u63 Z2824 63)⟩,⟨⟨(R u7 Z694 7),Z4079,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1505 u14 14) u22 22),(R u125 Z2316 125),Z3178⟩,⟨Z931,Z1622,(R Z2460 u64 64),Z3509⟩,⟨(R u7 Z1116 7),Z1828,Z2676,Z3742⟩⟩,⟨⟨⟨(R Z525 u67 67),Z4023,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1380,(R (R Z2143 u10 10) u34 34),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z732 71),Z4097,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1528,Z2367,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z975 u4 4) u18 18),(R u65 Z1673 65),(R u57 Z2493 57),Z3570⟩,⟨(R u71 Z1155 71),Z1889,(R u124 Z2693 124),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3840,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1215 u72 72),(R u7 Z1968 7),Z2782⟩,⟨⟨(R Z578 u108 108),Z4046,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1413,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z824 65),Z4123,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,(R u63 Z2396 63),Z3335⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z1754,Z2610,Z3620⟩⟩,⟨⟨⟨Z454,Z3883,Z454,Z454⟩,(R (R Z1318 u89 89) u122 122),Z2005,Z2806⟩,⟨⟨(R u70 Z664 70),Z4065,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1445,Z2276,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z896 u66 66),Z4143,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1609 u64 64),(R Z2434 u127 127),Z3436⟩,⟨(R u70 Z1089 70),(R Z1797 u67 67),Z2648,Z3713⟩⟩,⟨⟨⟨Z501,(R u2 Z3927 2),Z501,Z501⟩,Z1354,(R Z2061 u72 72),Z2839⟩,⟨⟨(R u7 Z703 7),Z4083,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1510,Z2330,(R (R Z3182 u61 61) u64 64)⟩,⟨Z939,Z1628,Z2469,Z3515⟩,⟨(R u7 Z1127 7),(R Z1847 u108 108),Z2680,Z3760⟩⟩,⟨⟨⟨Z534,Z4027,Z534,Z534⟩,Z1387,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2885 u64 64)⟩,⟨⟨(R (R Z760 u8 8) u14 14),Z4103,(R (R Z760 u8 8) u14 14),(R (R Z760 u8 8) u14 14)⟩,Z1532,Z2372,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z979,Z1722,(R Z2563 u18 18),Z3577⟩,⟨Z1168,(R Z1901 u69 69),Z2704,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3866,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1269,(R u7 Z1977 7),Z2786⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z4051,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,(R u124 Z1417 124),Z2224,(R u57 Z2928 57)⟩,⟨⟨Z873,Z4127,Z873,Z873⟩,(R Z1582 u127 127),Z2404,Z3382⟩,⟨Z1034,Z1774,(R Z2619 u59 59),Z3652⟩⟩,⟨⟨⟨Z463,(R u2 Z3903 2),Z463,Z463⟩,Z1322,Z2019,(R u63 Z2811 63)⟩,⟨⟨(R u70 Z673 70),Z4069,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u125 Z1463 125),Z2285,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z905,Z4149,Z905,Z905⟩,(R Z1613 u64 64),Z2439,Z3443⟩,⟨(R u70 Z1097 70),Z1805,Z2654,Z3721⟩⟩,⟨⟨⟨Z507,Z4015,Z507,Z507⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2076 57),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1517,(R (R Z2351 u14 14) u38 38),(R u125 Z3188 125)⟩,⟨(R Z948 u67 67),Z1633,Z2477,Z3540⟩,⟨(R u71 Z1139 71),Z1852,(R u124 Z2684 124),Z3764⟩⟩,⟨⟨⟨(R (R Z551 u4 4) u10 10),Z4033,(R (R Z551 u4 4) u10 10),(R (R Z551 u4 4) u10 10)⟩,(R Z1399 u60 60),Z2177,Z2896⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,(R u63 Z1538 63),Z2379,(R u124 Z3307 124)⟩,⟨Z986,Z1730,(R (R Z2567 u18 18) u34 34),Z3589⟩,⟨(R (R Z1187 u8 8) u22 22),(R u70 Z1940 70),(R Z2721 u61 61),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1200,(R u70 Z1949 70),(R Z2749 u113 113)⟩,⟨⟨Z559,Z4038,Z559,Z559⟩,Z1406,(R Z2191 u59 59),Z2906⟩,⟨⟨Z784,Z4114,Z784,Z784⟩,(R u63 Z1549 63),Z2384,Z3318⟩,⟨Z998,(R Z1742 u66 66),(R (R Z2588 u113 113) u122 122),Z3610⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3876,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1294 u10 10) u18 18),(R u71 Z1994 71),Z2794⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,Z1428,Z2232,(R u57 Z2954 57)⟩,⟨⟨Z882,Z4134,Z882,Z882⟩,Z1587,Z2415,Z3422⟩,⟨(R Z1051 u69 69),Z1783,Z2639,Z3660⟩⟩,⟨⟨⟨Z474,(R u2 Z3913 2),Z474,Z474⟩,Z1339,Z2042,Z2819⟩,⟨⟨Z682,Z4075,Z682,Z682⟩,Z1485,(R u125 Z2305 125),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z926,Z4158,Z926,Z926⟩,Z1618,(R Z2456 u64 64),Z3501⟩,⟨Z1105,(R Z1824 u4 4),Z2666,Z3733⟩⟩,⟨⟨⟨Z519,Z4020,Z519,Z519⟩,Z1376,(R Z2140 u10 10),Z2863⟩,⟨⟨(R u71 Z727 71),Z4094,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1523,Z2361,(R Z3210 u122 122)⟩,⟨(R (R Z972 u4 4) u18 18),Z1638,(R Z2486 u108 108),Z3566⟩,⟨(R u71 Z1150 71),Z1883,Z2689,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3835,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1212 u72 72),Z1958,Z2758⟩,⟨⟨(R Z575 u108 108),Z4042,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u124 Z1410 124),(R Z2196 u59 59),Z2910⟩,⟨⟨(R Z790 u72 72),Z4118,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1555,(R u63 Z2392 63),Z3328⟩,⟨Z1003,Z1746,(R Z2593 u122 122),Z3617⟩⟩,⟨⟨⟨Z450,Z3880,Z450,Z450⟩,Z1309,(R u71 Z2002 71),Z2801⟩,⟨⟨(R Z627 u69 69),Z4061,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,Z2241,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z892 u66 66),Z4140,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1595,(R Z2431 u127 127),Z3432⟩,⟨(R Z1056 u69 69),(R Z1794 u67 67),(R Z2645 u123 123),Z3708⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u9 9),(R u2 Z3921 2),(R (R Z496 u3 3) u9 9),(R (R Z496 u3 3) u9 9)⟩,(R Z1347 u59 59),Z2054,Z2833⟩,⟨⟨(R u7 Z695 7),Z4080,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1506 u14 14) u22 22),(R u125 Z2318 125),(R (R Z3179 u61 61) u64 64)⟩,⟨Z933,Z1623,(R Z2461 u64 64),Z3510⟩,⟨(R u7 Z1118 7),Z1835,Z2677,Z3757⟩⟩,⟨⟨⟨(R Z526 u67 67),Z4024,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1381,Z2161,(R Z2881 u64 64)⟩,⟨⟨Z735,Z4098,Z735,Z735⟩,Z1529,Z2368,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z976 u4 4),(R u65 Z1679 65),(R u57 Z2499 57),Z3572⟩,⟨(R u71 Z1156 71),Z1890,Z2696,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3841,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1220 57),(R u7 Z1971 7),Z2783⟩,⟨⟨(R Z579 u108 108),Z4048,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u124 Z1414 124),(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z830 65),Z4124,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1566,(R u63 Z2398 63),Z3337⟩,⟨(R (R (R Z1029 u5 5) u17 17) u22 22),Z1763,(R Z2615 u59 59),Z3645⟩⟩,⟨⟨⟨Z457,Z3884,Z457,Z457⟩,(R (R Z1319 u89 89) u122 122),Z2011,Z2807⟩,⟨⟨(R u70 Z667 70),Z4066,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),Z2277,(R u124 (R (R Z3103 u108 108) u123 123) 124)⟩,⟨⟨(R Z897 u66 66),Z4145,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1610 u64 64),Z2435,Z3437⟩,⟨(R u70 Z1091 70),(R Z1798 u67 67),Z2650,Z3716⟩⟩,⟨⟨⟨Z503,(R u2 Z3929 2),Z503,Z503⟩,Z1356,(R Z2063 u72 72),Z2844⟩,⟨⟨(R u7 Z704 7),Z4084,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,Z2332,(R Z3184 u64 64)⟩,⟨Z942,Z1629,Z2470,Z3517⟩,⟨(R u7 Z1129 7),(R Z1849 u108 108),(R u124 Z2681 124),Z3761⟩⟩,⟨⟨⟨Z537,Z4028,Z537,Z537⟩,Z1389,(R (R Z2168 u105 105) u122 122),Z2887⟩,⟨⟨(R (R Z761 u8 8) u14 14),Z4104,(R (R Z761 u8 8) u14 14),(R (R Z761 u8 8) u14 14)⟩,Z1533,Z2374,(R u124 Z3301 124)⟩,⟨Z981,Z1724,(R (R Z2564 u18 18) u34 34),Z3578⟩,⟨Z1170,(R Z1902 u69 69),Z2706,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1290 u10 10) u18 18),(R u7 Z1978 7),Z2790⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z4052,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,(R u124 Z1419 124),Z2225,(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨Z875,Z4128,Z875,Z875⟩,(R Z1583 u127 127),Z2409,Z3384⟩,⟨Z1035,Z1775,(R Z2620 u59 59),Z3653⟩⟩,⟨⟨⟨Z466,(R u2 Z3905 2),Z466,Z466⟩,Z1328,Z2028,(R u63 Z2814 63)⟩,⟨⟨(R u70 Z674 70),Z4070,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u125 Z1474 125),Z2287,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z907,Z4151,Z907,Z907⟩,Z1614,Z2442,Z3446⟩,⟨(R u70 Z1099 70),(R Z1820 u34 34),Z2657,Z3722⟩⟩,⟨⟨⟨Z510,Z4016,Z510,Z510⟩,(R (R Z1372 u89 89) u123 123),Z2117,(R Z2856 u127 127)⟩,⟨⟨(R u71 Z720 71),Z4090,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1518,Z2356,(R u125 Z3194 125)⟩,⟨(R Z949 u67 67),Z1634,(R Z2482 u108 108),Z3545⟩,⟨(R u71 Z1142 71),Z1866,Z2685,Z3775⟩⟩,⟨⟨⟨(R Z552 u4 4),Z4034,(R Z552 u4 4),(R Z552 u4 4)⟩,Z1402,Z2179,Z2897⟩,⟨⟨Z775,Z4108,Z775,Z775⟩,(R u63 Z1541 63),Z2380,(R u124 Z3308 124)⟩,⟨Z987,Z1731,Z2579,Z3591⟩,⟨Z1191,(R u70 Z1941 70),(R Z2722 u61 61),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3830,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1204,(R u70 Z1950 70),Z2753⟩,⟨⟨Z561,Z4039,Z561,Z561⟩,Z1407,(R Z2193 u59 59),Z2907⟩,⟨⟨(R Z786 u72 72),Z4115,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u63 Z1550 63),(R u63 Z2385 63),Z3320⟩,⟨Z1000,(R Z1743 u66 66),(R (R Z2589 u113 113) u122 122),Z3614⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3877,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1295 u10 10) u18 18),(R u71 Z1997 71),Z2796⟩,⟨⟨Z613,Z4057,Z613,Z613⟩,Z1429,Z2234,(R u57 Z2955 57)⟩,⟨⟨Z884,Z4135,Z884,Z884⟩,Z1589,Z2419,Z3424⟩,⟨(R Z1053 u69 69),Z1784,(R (R Z2641 u113 113) u123 123),Z3663⟩⟩,⟨⟨⟨Z481,(R u2 Z3915 2),Z481,Z481⟩,(R Z1344 u59 59),Z2043,(R u63 Z2820 63)⟩,⟨⟨(R u7 Z688 7),Z4077,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,(R u125 Z2310 125),Z3158⟩,⟨⟨Z928,Z4160,Z928,Z928⟩,Z1619,(R Z2458 u64 64),Z3503⟩,⟨Z1110,(R (R Z1825 u4 4) u34 34),Z2674,Z3735⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4021,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1377,(R (R Z2141 u10 10) u34 34),Z2866⟩,⟨⟨(R u71 Z729 71),Z4095,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2362,(R u63 Z3231 63)⟩,⟨(R Z973 u18 18),Z1639,(R Z2487 u108 108),Z3568⟩,⟨(R u71 Z1152 71),Z1884,(R u124 Z2690 124),Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3837,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1213 u72 72),(R u7 Z1965 7),Z2764⟩,⟨⟨(R Z576 u108 108),Z4043,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u124 Z1411 124),Z2214,Z2911⟩,⟨⟨(R Z791 u72 72),Z4119,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1561,Z2393,Z3331⟩,⟨Z1004,Z1751,Z2594,Z3618⟩⟩,⟨⟨⟨Z451,Z3881,Z451,Z451⟩,Z1312,(R u71 Z2003 71),Z2803⟩,⟨⟨(R Z628 u69 69),Z4063,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1436,(R Z2246 u60 60),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R Z894 u66 66),Z4141,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1598,(R Z2432 u127 127),Z3433⟩,⟨Z1084,(R Z1795 u67 67),(R (R Z2646 u113 113) u123 123),Z3710⟩⟩,⟨⟨⟨(R (R Z498 u3 3) u9 9),(R u2 Z3923 2),(R (R Z498 u3 3) u9 9),(R (R Z498 u3 3) u9 9)⟩,(R Z1348 u59 59),(R Z2059 u72 72),Z2836⟩,⟨⟨(R u7 Z697 7),Z4081,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1508,(R Z2324 u105 105),(R (R Z3180 u61 61) u64 64)⟩,⟨Z935,Z1625,Z2464,Z3512⟩,⟨(R u7 Z1120 7),Z1837,(R u124 Z2678 124),Z3758⟩⟩,⟨⟨⟨Z527,Z4025,Z527,Z527⟩,Z1383,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z739,Z4100,Z739,Z739⟩,Z1530,Z2369,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R (R Z977 u4 4) u18 18),(R (R Z1687 u105 105) u113 113),Z2541,Z3574⟩,⟨Z1158,Z1895,Z2700,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3854,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1223 57),(R u7 Z1974 7),Z2784⟩,⟨⟨Z580,Z4049,Z580,Z580⟩,Z1415,(R (R Z2221 u108 108) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4125,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1571,(R u63 Z2399 63),Z3339⟩,⟨Z1031,(R (R Z1768 u3 3) u33 33),(R Z2616 u59 59),Z3647⟩⟩,⟨⟨⟨Z459,Z3885,Z459,Z459⟩,(R (R Z1320 u89 89) u122 122),Z2016,(R u63 Z2808 63)⟩,⟨⟨(R u70 Z668 70),Z4067,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),Z2278,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨⟨Z898,Z4147,Z898,Z898⟩,(R Z1611 u64 64),Z2436,Z3439⟩,⟨(R u70 Z1093 70),Z1799,Z2651,Z3718⟩⟩,⟨⟨⟨Z504,(R u2 Z3931 2),Z504,Z504⟩,Z1365,(R u57 Z2067 57),Z2845⟩,⟨⟨(R u7 Z706 7),Z4085,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,Z2335,(R u125 Z3186 125)⟩,⟨(R Z945 u67 67),Z1630,Z2471,Z3519⟩,⟨(R u7 Z1130 7),(R Z1850 u108 108),(R u124 Z2682 124),Z3762⟩⟩,⟨⟨⟨(R (R Z548 u4 4) u10 10),Z4030,(R (R Z548 u4 4) u10 10),(R (R Z548 u4 4) u10 10)⟩,Z1392,(R (R Z2169 u108 108) u122 122),Z2893⟩,⟨⟨(R (R Z763 u8 8) u14 14),Z4105,(R (R Z763 u8 8) u14 14),(R (R Z763 u8 8) u14 14)⟩,Z1534,Z2376,(R u124 Z3302 124)⟩,⟨Z982,Z1725,(R (R Z2565 u18 18) u34 34),Z3579⟩,⟨Z1172,(R u70 Z1935 70),Z2710,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z3873,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1291 u18 18),(R u71 Z1988 71),Z2791⟩,⟨⟨Z607,Z4053,Z607,Z607⟩,(R u124 Z1420 124),Z2227,(R u57 Z2951 57)⟩,⟨⟨Z876,Z4130,Z876,Z876⟩,(R Z1584 u127 127),Z2410,Z3385⟩,⟨Z1037,Z1777,Z2626,Z3654⟩⟩,⟨⟨⟨(R Z468 u66 66),(R u2 Z3907 2),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1330,(R (R Z2033 u8 8) u38 38),(R u63 Z2815 63)⟩,⟨⟨(R u70 Z676 70),Z4071,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1475 u89 89),Z2294,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R (R Z919 u3 3) u17 17),Z4153,(R (R Z919 u3 3) u17 17),(R (R Z919 u3 3) u17 17)⟩,Z1615,Z2448,Z3469⟩,⟨(R u70 Z1100 70),(R (R Z1821 u4 4) u34 34),Z2659,Z3724⟩⟩,⟨⟨⟨Z512,Z4017,Z512,Z512⟩,(R Z1373 u123 123),Z2118,(R Z2857 u127 127)⟩,⟨⟨(R u71 Z721 71),Z4091,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1519,Z2357,Z3198⟩,⟨(R Z950 u67 67),Z1635,(R Z2483 u108 108),Z3548⟩,⟨(R u71 Z1144 71),(R (R (R Z1875 u5 5) u33 33) u38 38),Z2686,Z3776⟩⟩,⟨⟨⟨(R (R Z553 u4 4) u10 10),Z4035,(R (R Z553 u4 4) u10 10),(R (R Z553 u4 4) u10 10)⟩,Z1403,Z2181,Z2899⟩,⟨⟨Z777,Z4109,Z777,Z777⟩,(R u63 Z1543 63),Z2381,(R u124 Z3309 124)⟩,⟨Z990,Z1733,Z2580,Z3593⟩,⟨Z1194,(R u70 Z1944 70),(R Z2724 u61 61),Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835598 ok1835598)
