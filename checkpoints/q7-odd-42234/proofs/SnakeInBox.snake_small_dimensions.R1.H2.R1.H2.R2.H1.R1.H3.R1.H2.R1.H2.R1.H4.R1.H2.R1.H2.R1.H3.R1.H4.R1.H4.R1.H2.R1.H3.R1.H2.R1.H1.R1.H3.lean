import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224653533) (lf 155653) (lf 155653)) (node (lf 100617059360931) (lf 15435874309) (lf 100617059360931) (lf 100617059360931)) (lf 96718788228421268288241712) (lf 123710025195727)) (node (node (lf 401425) (lf 9482770506747171700960) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 13422960712) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 131407277777063)) (node (node (lf 48929945346057) (lf 3359031) (lf 48929945346057) (lf 48929945346057)) (node (lf 1396149973036613654) (lf 125356405981236) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5436465223) (lf 62129722712165)) (node (node (lf 14966841503) (lf 3309933) (lf 14966841503) (lf 14966841503)) (node (lf 35738222026781) (lf 136353669906516) (lf 35738222026781) (lf 35738222026781)) (lf 53332287348809) (lf 62129454063665))) (node (node (node (lf 303109) (lf 17249067199) (lf 303109) (lf 303109)) (node (lf 89464347790445215167578120) (lf 10201653272) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557105825) (lf 9371954918371161129118)) (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 16107315312) (lf 11745452199) (lf 11745452199)) (lf 99135164195684672269221896) (lf 66527500755017)) (node (node (lf 828746454143238280) (lf 3506497) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558553) (lf 128655075131446) (lf 35737953558553) (lf 35737953558553)) (lf 16040714439) (lf 139104127639781)) (node (node (lf 123708011454617) (lf 3473785) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 16107913328) (lf 106115557138605) (lf 106115557138605)) (lf 122610379350219) (lf 141303419314353))) (node (node (node (lf 6198790635083801870468) (lf 70927023743041) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 14362402902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 123710025113761)) (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 123155503644696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1486230763086635074) (lf 128108608659625)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (node (lf 101717107974297) (lf 138550948364346) (lf 101717107974297) (lf 101717107974297)) (lf 132506252353741) (lf 62129856929871)) (node (node (lf 95119098552483) (lf 3506559) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823350956087) (lf 139653278580836) (lf 69823350956087) (lf 69823350956087)) (lf 123709890978005) (lf 827445))) (node (node (node (lf 385041) (lf 141304358969585) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 16912539772) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 130307766132901)) (node (node (lf 118208171548823) (lf 3162407) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 123156577386536) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 4228128799) (lf 3473761) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184537) (lf 14631370824) (lf 136902151184537) (lf 136902151184537)) (lf 52232775720983) (lf 132507192058063)) (node (node (lf 25841275035683) (lf 12482723845) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309487) (lf 9298167940976811344076) (lf 2089179)))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 16107044869) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96718788228420168508112928) (lf 140202833862871)) (node (node (lf 1450129) (lf 3162371) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 14362484822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 130857454854310)) (node (node (lf 84628054252200188107210772) (lf 3506487) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015642742935) (lf 136351522422836) (lf 105015642742935) (lf 105015642742935)) (lf 7449731147) (lf 68726792478821)) (node (node (lf 53330676293663) (lf 3408241) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 123159664394326) (lf 35738221977645) (lf 35738221977645)) (lf 48934106505241) (lf 111225898279995991730552880))) (node (node (node (lf 1351813) (lf 17114718399) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 12080701492) (lf 101716168335525) (lf 101716168335525)) (lf 141300197695649) (lf 53332690051105)) (node (node (lf 99516071190675) (lf 3244301) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 16912621692) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485861384) (lf 62129454227529)) (node (node (lf 1270031589472165906) (lf 3195205) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 66524279136281) (lf 139650191573046) (lf 66524279136281) (lf 66524279136281)) (lf 53331750412361) (lf 132507057823949)) (node (node (lf 2617548835) (lf 3219847) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472861) (lf 125359358771296) (lf 139101174472861) (lf 139101174472861)) (lf 14967070923) (lf 8892402629997261095088))) (node (node (node (lf 368657) (lf 70926889590849) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 15033491552) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 141302345474209)) (node (node (lf 30238650343447) (lf 3424537) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833321) (lf 131951596797976) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 136904835915977)) (node (node (lf 10537361557) (lf 3391829) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (lf 8855446076609906966672) (lf 62129856897071)) (node (node (lf 125905692565667) (lf 139269) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705583) (lf 138553901154406) (lf 69823216705583) (lf 69823216705583)) (lf 121510733455565) (lf 13872528070709319761976))) (node (node (node (lf 1433745) (lf 141304358904001) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 10201735192) (lf 1417261) (lf 1417261)) (lf 8412670172895966150788) (lf 129757943210148)) (node (node (lf 118209782145171) (lf 3424553) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366442524836) (lf 131952670539816) (lf 103366442524836) (lf 103366442524836)) (lf 13758980293) (lf 9150666052578913616040)) (node (node (lf 6375596055) (lf 3375461) (lf 6375596055) (lf 6375596055)) (node (lf 9150418326558640242840) (lf 128656283091016) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 12617996333166656798742) (lf 131407411994831)) (node (node (lf 56628003282983) (lf 13422362629) (lf 56628003282983) (lf 56628003282983)) (lf 7084410014100092207262) (lf 9298154428528259072156) (lf 1794235)))) (node (node (node (node (lf 1597575) (lf 1720445434923434078) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 16912449541) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691389105) (lf 122610245099727)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 15033573472) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 1908841)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (node (lf 855785096552431766) (lf 105565330604086) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448523) (lf 62129722662989)) (node (node (lf 53330676293657) (lf 3506545) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311901) (lf 131955757547606) (lf 68723839311901) (lf 68723839311901)) (lf 53332287332377) (lf 141303419363561))) (node (node (node (lf 319495) (lf 70927023841401) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 12483354682) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545760) (lf 106390194929471084095537232)) (node (node (lf 117110136283283) (lf 3162383) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622121) (lf 98966247473176) (lf 35737416622121) (lf 35737416622121)) (lf 128106595147913) (lf 57731139051561)) (node (node (lf 102814874558611) (lf 3342663) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638497305) (lf 117660227125306) (lf 31339638497305) (lf 31339638497305)) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 136354475212896) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1810525) (lf 1024121))) (node (node (node (lf 1286289) (lf 70926621089889) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 15436144742) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115943859833552900) (lf 9445746397716005126304)) (node (node (lf 47832446984211) (lf 3277083) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855234388183685070992) (lf 98967321215016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053955576194228418) (lf 132506789388489)) (node (node (lf 12684894365) (lf 3473751) (lf 12684894365) (lf 12684894365)) (node (lf 106115288703145) (lf 126456722931776) (lf 106115288703145) (lf 106115288703145)) (lf 12544200349672429617172) (lf 61030076833839)) (node (node (lf 125906229469349) (lf 10200743941) (lf 125906229469349) (lf 125906229469349)) (node (lf 96114251527134608856825886) (lf 138554169589866) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 139103053766813) (lf 17181909176))) (node (node (node (lf 1695879) (lf 141304224751809) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 12080783412) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 1892455)) (node (node (lf 7896026205551489900678) (lf 3162411) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 100067638165556) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 61030076604459)) (node (node (lf 10805829783) (lf 3408231) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399019) (lf 139651399532616) (lf 34638710399019) (lf 34638710399019)) (lf 14899929238) (lf 9372026984762366017742)) (node (node (lf 88859811084653856798556166) (lf 14362001413) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588483047582) (lf 69825498701911) (lf 8389500989)))) (node (node (node (node (lf 873787397950718084) (lf 14093889002892771967038) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128487) (lf 1187847) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 15436226662) (lf 11879702699) (lf 11879702699)) (lf 8486466157489704943750) (lf 57731273498665)) (node (node (lf 101715631349909) (lf 3375425) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772813353) (lf 14631223350) (lf 31339772813353) (lf 31339772813353)) (lf 13893198023) (lf 110016824868412175078228012)) (node (node (lf 123705863954585) (lf 3375481) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187757) (lf 15034171488) (lf 106115557187757) (lf 106115557187757)) (lf 66526963769417) (lf 132507057856721))) (node (node (node (lf 1368199) (lf 70927023808625) (lf 1368199) (lf 1368199)) (node (lf 128104447385737) (lf 13422878792) (lf 128104447385737) (lf 128104447385737)) (lf 1597507) (lf 106390194929469984315408416)) (node (node (lf 117110136348821) (lf 3293455) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 109961363914776) (lf 62125695672361) (lf 62125695672361)) (lf 1044945627757707400) (lf 66527500509225)) (node (node (lf 837756402579759250) (lf 3490121) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023577) (lf 126456320278586) (lf 66524816023577) (lf 66524816023577)) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 1351717) (lf 3383707) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 128658162139236) (lf 1564735) (lf 1564735)) (lf 68725987057741) (lf 1024101))) (node (node (node (lf 1679517) (lf 141304359002361) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 16107233392) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 7315693605)) (node (node (lf 87421443301523) (lf 3391779) (lf 87421443301523) (lf 87421443301523)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 128108474212521)) (node (node (lf 14832607389) (lf 3277151) (lf 14832607389) (lf 14832607389)) (node (lf 136901614280873) (lf 138551351017536) (lf 136901614280873) (lf 136901614280873)) (lf 14295793812) (lf 69826438291503)) (node (node (lf 8412526037914533249156) (lf 12080021509) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691372703) (lf 139654083887216) (lf 106115691372703) (lf 106115691372703)) (lf 139103322218701) (lf 2072811))) (node (node (node (lf 927837191354318982) (lf 141303956250849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 12483436602) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 1612345848116068390)) (node (node (lf 18143619768329) (lf 3309873) (lf 18143619768329) (lf 18143619768329)) (node (lf 1396149973103861798) (lf 116560312827956) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 15906611405) (lf 16040960235)) (node (node (lf 12819095707) (lf 3539303) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 125358553464916) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332287348821) (lf 9372026984762097385646)) (node (node (lf 127004935774371) (lf 15033171973) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 69825364418639) (lf 17249050861))))) (node (node (node (node (node (lf 286725) (lf 141304224653501) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 15436128358) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268288241696) (lf 140202833862875)) (node (node (lf 663569) (lf 9482770506747171700928) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 14227767313) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 48932092846103) (lf 3408183) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015777091751) (lf 126455917625396) (lf 105015777091751) (lf 105015777091751)) (lf 6376005711) (lf 68727060930667)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 138552693194836) (lf 68723839311931) (lf 68723839311931)) (lf 66526963769431) (lf 111225898279995991999184976))) (node (node (node (lf 565253) (lf 141304358887647) (lf 565253) (lf 565253)) (node (lf 89464347826474012186542088) (lf 11274616839) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728433) (lf 9371954918370892693662)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 16643981329) (lf 12819226795) (lf 12819226795)) (lf 99135754491495030974873608) (lf 66527500754985)) (node (node (lf 828750302635278472) (lf 3522881) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 66524816023607) (lf 131953610063926) (lf 66524816023607) (lf 66524816023607)) (lf 16040845519) (lf 130307900350669)) (node (node (lf 7084274890716363292816) (lf 3506553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557138589) (lf 16644784248) (lf 106115557138589) (lf 106115557138589)) (lf 14967087323) (lf 132506789224625))) (node (node (node (lf 7379382255801213173892) (lf 70927023611969) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 1785863) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 141302345490593)) (node (node (lf 17044108140563) (lf 3227927) (lf 17044108140563) (lf 17044108140563)) (node (lf 106114751783081) (lf 125354526933016) (lf 106114751783081) (lf 106114751783081)) (lf 12175328513094859710530) (lf 136905372803303)) (node (node (lf 4093911069) (lf 3178833) (lf 4093911069) (lf 4093911069)) (node (lf 136901614297269) (lf 139650460008506) (lf 136901614297269) (lf 136901614297269)) (lf 132506252353737) (lf 62129856929839)) (node (node (lf 99517145063587) (lf 3539327) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823350956079) (lf 128658296356966) (lf 69823350956079) (lf 69823350956079)) (lf 123709890977997) (lf 696373))) (node (node (node (lf 647185) (lf 141304358969569) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 17046683655) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 118209782161559) (lf 3227943) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 125355600674856) (lf 103916265447573) (lf 103916265447573)) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 6375612447) (lf 3490145) (lf 6375612447) (lf 6375612447)) (node (lf 136901614182553) (lf 123158724870216) (lf 136901614182553) (lf 136901614182553)) (lf 1540282755513507910) (lf 132507192058031)) (node (node (lf 30239321546787) (lf 12483338298) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 8265136760400524181660) (lf 2089147)))) (node (node (node (node (lf 1597573) (lf 70927023726687) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 16107217008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421881) (lf 123710025162911)) (node (node (lf 1712273) (lf 3195139) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 1785873) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 127558852591782)) (node (node (lf 84628054252196339615170568) (lf 3522871) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 104465954168998) (lf 138550545711156) (lf 104465954168998) (lf 104465954168998)) (lf 6375989319) (lf 68726792478797)) (node (node (lf 35736342732825) (lf 3441009) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 125358687682646) (lf 35738221977629) (lf 35738221977629)) (lf 66526426882073) (lf 111225898279994892218925104))) (node (node (node (lf 1613957) (lf 17114587327) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 12214255623) (lf 128104447402149) (lf 128104447402149)) (lf 141300197630113) (lf 53332689952801)) (node (node (lf 117108257235091) (lf 3260685) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 17046683665) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 62129454227497)) (node (node (lf 87421711769747) (lf 3342661) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953542185) (lf 105565599039546) (lf 35737953542185) (lf 35737953542185)) (lf 62127843434569) (lf 132507057823917)) (node (node (lf 2885984291) (lf 3375485) (lf 2885984291) (lf 2885984291)) (node (lf 139100905971885) (lf 126458870415456) (lf 139100905971885) (lf 139100905971885)) (lf 14967070875) (lf 9445818464107209818288))) (node (node (node (lf 630801) (lf 70926889525345) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 15301640199) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 1153045214564942032)) (node (node (lf 47830836387863) (lf 3473689) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 136349643374616) (lf 132504104607917) (lf 132504104607917)) (lf 129206509461699) (lf 136904835915945)) (node (node (lf 12684861595) (lf 3424597) (lf 12684861595) (lf 12684861595)) (node (lf 101717107875993) (lf 14631305280) (lf 101717107875993) (lf 101717107875993)) (lf 8855446076609772716176) (lf 69826572574799)) (node (node (lf 125906229436579) (lf 1187845) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705567) (lf 139653412798566) (lf 69823216705567) (lf 69823216705567)) (lf 139103053766869) (lf 141303956185273))) (node (node (node (lf 1695889) (lf 141304358772929) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 11274616849) (lf 4094009387) (lf 4094009387)) (lf 8412670172896167501956) (lf 127558718357668)) (node (node (lf 118209782210711) (lf 3457321) (lf 118209782210711) (lf 118209782210711)) (node (lf 103366442524820) (lf 136350717116456) (lf 103366442524820) (lf 103366442524820)) (lf 14832738507) (lf 1925227)) (node (node (lf 6375858207) (lf 3424613) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433495704) (lf 131954818023496) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 56628540153895) (lf 13422862408) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548590) (lf 9298167940976408625308) (lf 1144052859522465978)))) (node (node (node (node (lf 1335443) (lf 1720445434923434046) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 16912523388) (lf 1384489) (lf 1384489)) (lf 106115691389089) (lf 140202699612375)) (node (node (lf 1234000593027235859) (lf 3285391) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4228243495) (lf 15301640209) (lf 4228243495) (lf 4228243495)) (lf 7896134315035445444742) (lf 62129454243941)) (node (node (lf 84122774184073) (lf 3309885) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465886920854) (lf 109963377180726) (lf 104465886920854) (lf 104465886920854)) (lf 14027448519) (lf 62129722662957)) (node (node (lf 87045020344130017658339344) (lf 3539313) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 95509714816837451367415836) (lf 136353804124246) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 66526426865737) (lf 132507192074449))) (node (node (node (lf 581639) (lf 70927023841393) (lf 581639) (lf 581639)) (node (lf 128104984289445) (lf 12885426183) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595480224) (lf 106390194929471084095537184)) (node (node (lf 99516339658901) (lf 3211535) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688745) (lf 100065759117336) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035269) (lf 66528037642313)) (node (node (lf 120407060603027) (lf 3375433) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279119913) (lf 14631256122) (lf 66524279119913) (lf 66524279119913)) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 11476967587) (lf 3506557) (lf 11476967587) (lf 11476967587)) (node (lf 9298023808194401632412) (lf 138553498501216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332555767885) (lf 991333))) (node (node (node (lf 1417361) (lf 70926621089857) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 15704342535) (lf 96218878664867) (lf 96218878664867)) (lf 117111478853827) (lf 1153045214564843680)) (node (node (lf 47832447049751) (lf 3440927) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497320592) (lf 100066832859176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1053962173398221003) (lf 132506789388457)) (node (node (lf 14832378013) (lf 3490135) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703129) (lf 128655746220096) (lf 106115288703129) (lf 106115288703129)) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 125906229502117) (lf 10201636888) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691405495) (lf 139653681234026) (lf 106115691405495) (lf 106115691405495)) (lf 123709890928845) (lf 16712007864))) (node (node (node (lf 1433759) (lf 141304224686305) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 12214255633) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 7896026205551422750854) (lf 3309867) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 102266661453876) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 1630363545496281162)) (node (node (lf 12819112095) (lf 3424615) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371881812010) (lf 117661971955796) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14430027926) (lf 9372026984762366017710)) (node (node (lf 88859811120685952352403462) (lf 14362386518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371806279240076607646) (lf 53332690001951) (lf 8389369917)))) (node (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 1105937) (lf 57728185999399) (lf 57728185999399)) (lf 141300197744801) (lf 9371954918371161194702)) (node (node (lf 84672462880915) (lf 3449251) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702695) (lf 15704342545) (lf 11879702695) (lf 11879702695)) (lf 1646665) (lf 66528037642343)) (node (node (lf 101715094446217) (lf 3408193) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813337) (lf 123157516910646) (lf 31339772813337) (lf 31339772813337)) (lf 14966972619) (lf 132507057873125)) (node (node (lf 123708011454623) (lf 3408249) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187741) (lf 15302606948) (lf 106115557187741) (lf 106115557187741)) (lf 53332287234073) (lf 141303419347153))) (node (node (node (lf 1630343) (lf 70927023808609) (lf 1630343) (lf 1630343)) (node (lf 128105521225897) (lf 14227767303) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 141302345490653)) (node (node (lf 6641530511650192507012) (lf 3326223) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 116558433779736) (lf 62126769446957) (lf 62126769446957)) (lf 1044949476249747592) (lf 132506789404901)) (node (node (lf 981871590655615122) (lf 3539273) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279021593) (lf 128655343566906) (lf 66524279021593) (lf 66524279021593)) (lf 101553901350691461298487312) (lf 1957999)) (node (node (lf 29139809902627) (lf 3408255) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738356244535) (lf 131956697071716) (lf 35738356244535) (lf 35738356244535)) (lf 68725987057693) (lf 1024085))) (node (node (node (lf 1679533) (lf 141304359002353) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 16643981319) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 59930162274341)) (node (node (lf 100615582834835) (lf 3178789) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538661720085) (lf 116559507521576) (lf 33538661720085) (lf 33538661720085)) (lf 5167996997) (lf 136905372803273)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280857) (lf 139650862661696) (lf 136901614280857) (lf 136901614280857)) (lf 120960574849172) (lf 110620845065368920025317422)) (node (node (lf 8412526040113556504708) (lf 12080685108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117047) (lf 138555109113976) (lf 140200686117047) (lf 140200686117047)) (lf 139103322218653) (lf 2072795))) (node (node (node (lf 1187857) (lf 141303956250817) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 12885426193) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 31338296188951) (lf 3375413) (lf 31338296188951) (lf 31338296188951)) (node (lf 1396149973103861782) (lf 117659824472116) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8707854109071898132676) (lf 15906726059)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (node (lf 1548349) (lf 126458065109076) (lf 1548349) (lf 1548349)) (lf 48934106603593) (lf 9372022478413690945710)) (node (node (lf 100617059377319) (lf 15033475168) (lf 100617059377319) (lf 100617059377319)) (lf 70922862583869) (lf 69825364418591) (lf 17249050845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141304224522429) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875298467) (lf 15704342533) (lf 127005875298467) (lf 127005875298467)) (lf 96718788228421268288176160) (lf 123710025195679)) (node (node (lf 1187977) (lf 9482770506747171569856) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 14228267092) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 131407143297191)) (node (node (lf 84626873552489231146975240) (lf 3424567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105015777091735) (lf 128654940913716) (lf 105015777091735) (lf 105015777091735)) (lf 7449747535) (lf 62129722712141)) (node (node (lf 35736342749209) (lf 3309935) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860085) (lf 139652204838996) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348761) (lf 111225898279995991999184944))) (node (node (node (lf 1122437) (lf 141304358756543) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 11275395112) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728417) (lf 9371950412022486253726)) (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 16644186232) (lf 16040452267) (lf 16040452267)) (lf 99135754527523827993837576) (lf 57731273269289)) (node (node (lf 828750302635262088) (lf 3547567) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 31339772715033) (lf 136351656640566) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 130307900350637)) (node (node (lf 8264866511433774596240) (lf 3539321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472885) (lf 16913219708) (lf 139101174472885) (lf 139101174472885)) (lf 14832853195) (lf 9445818464107210014928))) (node (node (node (lf 7379454313395251101828) (lf 70926889590897) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 1785991) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 141302345474257)) (node (node (lf 30238247673875) (lf 3375385) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607919) (lf 126454038577176) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 132506789404873)) (node (node (lf 6241394717) (lf 3211601) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719529) (lf 109964048269376) (lf 106115288719529) (lf 106115288719529)) (lf 8265082710607389065360) (lf 69826572574823)) (node (node (lf 125905424130211) (lf 57349) (lf 125905424130211) (lf 125905424130211)) (node (lf 69823350956063) (lf 131956831289446) (lf 69823350956063) (lf 69823350956063)) (lf 139103322218715) (lf 13724936103171109584948))) (node (node (node (lf 9961593105864873607174) (lf 141304358969537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 17046757502) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 130307497435301)) (node (node (lf 100615985488019) (lf 3375401) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 126455112319016) (lf 101716973625493) (lf 101716973625493)) (lf 6241755205) (lf 9150634525732254580904)) (node (node (lf 2080595991) (lf 3514795) (lf 2080595991) (lf 2080595991)) (node (lf 7084382990303170461848) (lf 125357748158536) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1540282755513507862) (lf 140203907735759)) (node (node (lf 56627600613411) (lf 12885426181) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833775) (lf 9298167940976811344028) (lf 1925339)))) (node (node (node (node (lf 1204359) (lf 70927023595583) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 16643981317) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691421857) (lf 140202833862863)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 1786001) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 84628054252200188107210760) (lf 3391803) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 104465954168982) (lf 139650057355316) (lf 104465954168982) (lf 104465954168982)) (lf 7449731143) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 3457393) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 126458199326806) (lf 68723839311925) (lf 68723839311925)) (lf 53332287332425) (lf 132507192107241))) (node (node (node (lf 73735) (lf 1153061708313116862) (lf 73735) (lf 73735)) (node (lf 101716168335497) (lf 12214919222) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 53332555800609)) (node (node (lf 99516339626131) (lf 3293453) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 17046839422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 66527500738633)) (node (node (lf 102815008792731) (lf 3162439) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953542169) (lf 109963645616186) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 2886000675) (lf 3391869) (lf 2886000675) (lf 2886000675)) (node (lf 139100905971869) (lf 128657893703776) (lf 139100905971869) (lf 139100905971869)) (lf 14698504347) (lf 9445818464106941382832))) (node (node (node (lf 368669) (lf 70926889525313) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 15301927012) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 1013431976714698912)) (node (node (lf 47832447000599) (lf 3490073) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607913) (lf 138548666662936) (lf 132504104607913) (lf 132504104607913)) (lf 129207314768067) (lf 128108608430249)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297257) (lf 123158187999296) (lf 136901614297257) (lf 136901614297257)) (lf 1744981) (lf 69826572574767)) (node (node (lf 99517413531813) (lf 1089553) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672815) (lf 131957099724906) (lf 69823216672815) (lf 69823216672815)) (lf 121510733455517) (lf 17181909224))) (node (node (node (lf 1302663) (lf 141304224751857) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 129757741613220)) (node (node (lf 6715326495144419672198) (lf 3506473) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167217803412) (lf 138549740404776) (lf 101167217803412) (lf 101167217803412)) (lf 15906480331) (lf 61030211084363)) (node (node (lf 86441664369572614550798358) (lf 3539301) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9150449853405299277976) (lf 136352864600136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 122609976533143) (lf 140203773452495)) (node (node (lf 56628540137507) (lf 14227767301) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548574) (lf 1826911) (lf 2072701)))) (node (node (node (node (lf 1597587) (lf 1720445434923302974) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 17046683653) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744825) (lf 122610245099679)) (node (node (lf 10134659219) (lf 3326211) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 15302008932) (lf 7449468967) (lf 7449468967)) (lf 8486430125394151096454) (lf 66527500755045)) (node (node (lf 101715094462613) (lf 3277119) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (lf 14966989007) (lf 68727060930637)) (node (node (lf 87046200935750735069642768) (lf 3342709) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 95509714830349899516968988) (lf 138552827412566) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 48933972287513) (lf 132507192074417))) (node (node (node (lf 1122439) (lf 70927023841377) (lf 1122439) (lf 1122439)) (node (lf 101716168319113) (lf 12886007872) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933327044768) (lf 106390194929471084095471648)) (node (node (lf 117108525703317) (lf 3244303) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 102264782405656) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 66528037642281)) (node (node (lf 102815008776339) (lf 3424585) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953443865) (lf 123157785346106) (lf 35737953443865) (lf 35737953443865)) (lf 62128917192777) (lf 9298240007368016167116)) (node (node (lf 11476983971) (lf 3539325) (lf 11476983971) (lf 11476983971)) (node (lf 9298010295745849426076) (lf 139653010145376) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68725987057749) (lf 991317))) (node (node (node (lf 1679505) (lf 70926620958785) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 15704580202) (lf 102816082665643) (lf 102816082665643)) (lf 125907571876035) (lf 1153045214430625952)) (node (node (lf 84022336846697872777953286) (lf 3178785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497287824) (lf 102265856147496) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1053962173263995074) (lf 136904835899593)) (node (node (lf 12684861589) (lf 3539287) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184565) (lf 131954281152576) (lf 136902151184565) (lf 136902151184565)) (lf 14765695172) (lf 69826438324271)) (node (node (lf 6641602578041397330052) (lf 11274616837) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691405471) (lf 136355548954736) (lf 106115691405471) (lf 106115691405471)) (lf 139103322218709) (lf 140754200363192))) (node (node (node (lf 1695903) (lf 141304224686273) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 12215001142) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 1612349146718330950)) (node (node (lf 1253401) (lf 3178801) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 105565196386356) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 1630363545496281130)) (node (node (lf 14966595743) (lf 3457383) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371881811994) (lf 14631469140) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 122060220711062) (lf 8855513644349823500462)) (node (node (lf 96218610196643) (lf 1785861) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 69825498701903) (lf 68726792364093)))) (node (node (node (node (lf 73733) (lf 17249067247) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 1187975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557171361) (lf 8265145767599913156766)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 15704662122) (lf 12819243183) (lf 12819243183)) (lf 48933703852103) (lf 62129454243913)) (node (node (lf 720660063086346376) (lf 3440961) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524279136309) (lf 125356540198966) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 132507057873101)) (node (node (lf 123705863938201) (lf 3424633) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665325) (lf 15436824678) (lf 103916399665325) (lf 103916399665325)) (lf 66526963769369) (lf 132507057660081))) (node (node (node (lf 40134926082057) (lf 70927023808577) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 14228185172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 123710025212065)) (node (node (lf 7822122132367603810436) (lf 3424531) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 117657945423896) (lf 62126769446953) (lf 62126769446953)) (lf 1044949476249731208) (lf 136904835916005)) (node (node (lf 981886983952629915) (lf 3162443) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288719541) (lf 131953878499386) (lf 106115288719541) (lf 106115288719541)) (lf 132506252353743) (lf 62129856929895)) (node (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956091) (lf 136354743648356) (lf 69823350956091) (lf 69823350956091)) (lf 12839366271999003951132) (lf 1024053))) (node (node (node (lf 918828892453732484) (lf 141304359002337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 16644104312) (lf 102816082649251) (lf 102816082649251)) (lf 117111747322053) (lf 13134568226422339960868)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557072917) (lf 117659019165736) (lf 3557072917) (lf 3557072917)) (lf 6241755211) (lf 136905372803241)) (node (node (lf 1302559) (lf 3375457) (lf 1302559) (lf 1302559)) (node (lf 106115288604825) (lf 116561655005256) (lf 106115288604825) (lf 106115288604825)) (lf 120960574849172) (lf 132507192090855)) (node (node (lf 8412526040113757855876) (lf 12214255621) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200686117039) (lf 139654620758136) (lf 140200686117039) (lf 140200686117039)) (lf 139103053717709) (lf 2072763))) (node (node (node (lf 139273) (lf 141303956119745) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 12886089792) (lf 11879686309) (lf 11879686309)) (lf 98531217785703672605851654) (lf 1612349146650951718)) (node (node (lf 48930482233367) (lf 3391797) (lf 48930482233367) (lf 48930482233367)) (node (lf 1396146674501730326) (lf 14631206964) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (node (lf 35738222026805) (lf 128657088397396) (lf 35738222026805) (lf 35738222026805)) (lf 66526426882133) (lf 1974385)) (node (node (lf 127005338443943) (lf 15301640197) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 12913153249393488019486) (lf 17249050813))))) (node (node (node (node (node (lf 1204357) (lf 1153060608667254972) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 15704563818) (lf 127005875364007) (lf 127005875364007)) (lf 96718788228421268019740704) (lf 123710025162959)) (node (node (lf 1319057) (lf 9482770506746634698944) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 14362001425) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 130857454854342)) (node (node (lf 84628054144109948558278664) (lf 3473719) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (lf 5302214727) (lf 62129722712109)) (node (node (lf 53328528793625) (lf 3375473) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 14631485526) (lf 68723570860061) (lf 68723570860061)) (lf 66526426882121) (lf 111225898279995991998988336))) (node (node (node (lf 1220741) (lf 17114718431) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678565896) (lf 12080021511) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115288670369) (lf 1843297)) (node (node (lf 83418980840616371454885892) (lf 3195149) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226791) (lf 16912449553) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485877768) (lf 66528037642341)) (node (node (lf 32437673631771) (lf 3178821) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524279136297) (lf 138550679928886) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 139104396091621)) (node (node (lf 8265006124671624773776) (lf 3187075) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472877) (lf 17047437438) (lf 139101174472877) (lf 139101174472877)) (lf 14832853147) (lf 9445818464107210014896))) (node (node (node (lf 237585) (lf 70926889590881) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 15033171975) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 123709890896033)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751766697) (lf 128653061865496) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719513) (lf 116561118134336) (lf 106115288719513) (lf 106115288719513)) (lf 8855378520966094717072) (lf 62129856897103)) (node (node (lf 99517413499043) (lf 1105925) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705591) (lf 136354877866086) (lf 69823216705591) (lf 69823216705591)) (lf 123709890977949) (lf 2039929))) (node (node (node (lf 1302673) (lf 141304358904033) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 10200743953) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412634141899923931268) (lf 129757943210180)) (node (node (lf 118208171532435) (lf 3408169) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 128654135607336) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 9150666052579047833768)) (node (node (lf 4228112407) (lf 3539297) (lf 4228112407) (lf 4228112407)) (node (lf 9150449853405433594024) (lf 126457259802696) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1540279456911376406) (lf 140203907735727)) (node (node (lf 30239724216359) (lf 12885991488) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833759) (lf 9298167940976811278492) (lf 1925307)))) (node (node (node (node (lf 1335431) (lf 69826438225983) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447494) (lf 16644087928) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197744829) (lf 140202833862815)) (node (node (lf 1543675923) (lf 3227907) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 15033171985) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 130857387475110)) (node (node (lf 84628054252200188107194376) (lf 3440955) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101167352037526) (lf 102266795671606) (lf 101167352037526) (lf 101167352037526)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 53330676293661) (lf 3482023) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311917) (lf 128657222615126) (lf 68723839311917) (lf 68723839311917)) (lf 66526963769429) (lf 141303419363565))) (node (node (node (lf 188423) (lf 2105473) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 12482723847) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 53332287299617)) (node (node (lf 117108525670547) (lf 3326221) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 92369177608216) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 66527500738601)) (node (node (lf 120407194837147) (lf 3227975) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023605) (lf 116560715481146) (lf 66524816023605) (lf 66524816023605)) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 1306066984232058915) (lf 3416479) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 9298023808194401697964) (lf 131956428636256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 999920078253801626) (lf 9445818463007429755056))) (node (node (node (lf 9887797121271134814212) (lf 70926889394241) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 15435874311) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 1153045214564941984)) (node (node (lf 47830836371475) (lf 3522841) (lf 47830836371475) (lf 47830836371475)) (node (lf 7084346957107568115856) (lf 139648178307096) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 10805813397) (lf 3424599) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297241) (lf 125357211287616) (lf 136901614297241) (lf 136901614297241)) (lf 5704818709) (lf 69826438324327)) (node (node (lf 125905692598437) (lf 1187973) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672799) (lf 136355146301546) (lf 69823216672799) (lf 69823216672799)) (lf 139103053766861) (lf 140754200363192))) (node (node (node (lf 1433735) (lf 141304224751841) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 12080021521) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 1062977070777794724)) (node (node (lf 7895918115861830975622) (lf 3522857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366241058964) (lf 139649252048936) (lf 103366241058964) (lf 103366241058964)) (lf 14027432133) (lf 59930564976683)) (node (node (lf 10805829787) (lf 3359079) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (lf 14899929286) (lf 140203773452463)) (node (node (lf 56628540203047) (lf 14228168788) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 53332690001999) (lf 8389501021)))) (node (node (node (node (lf 1597603) (lf 14093889002892771967038) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 17046741118) (lf 26940786663433) (lf 26940786663433)) (lf 106115691323553) (lf 140202699579599)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 15435874321) (lf 7449600047) (lf 7449600047)) (lf 8486466154191170060422) (lf 57731273498697)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953558581) (lf 117659958689846) (lf 35737953558581) (lf 35737953558581)) (lf 16040730831) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 3252619) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 139652339056726) (lf 106115557187765) (lf 106115557187765)) (lf 66526426865689) (lf 132507191877809))) (node (node (node (lf 1237127) (lf 70927023841345) (lf 1237127) (lf 1237127)) (node (lf 128105521160357) (lf 13422362631) (lf 128105521160357) (lf 128105521160357)) (lf 9445602263833815416992) (lf 106390194929471083827036192)) (node (node (lf 117110136316053) (lf 3260687) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 105563317338136) (lf 35737416605737) (lf 35737416605737)) (lf 936859236700815496) (lf 62129453998121)) (node (node (lf 120407194820755) (lf 3457353) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023593) (lf 125356808634426) (lf 66524816023593) (lf 66524816023593)) (lf 101553310987325458780586000) (lf 9298240007368016167084)) (node (node (lf 93469629776035) (lf 3359103) (lf 93469629776035) (lf 93469629776035)) (node (lf 9298023808193998979228) (lf 126459138850916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 53332555767837) (lf 991285))) (node (node (node (lf 1417373) (lf 70926084087873) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 16107044871) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 1876069)) (node (node (lf 84023517546408279781031942) (lf 3211553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827363070096) (lf 105564391079976) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1679437) (lf 136904835899561)) (node (node (lf 14832345237) (lf 3277149) (lf 14832345237) (lf 14832345237)) (node (lf 101716973658265) (lf 136352327729216) (lf 101716973658265) (lf 101716973658265)) (lf 14765695124) (lf 69826438291535)) (node (node (lf 8412490009117514285188) (lf 11275378728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691372719) (lf 138554572243056) (lf 106115691372719) (lf 106115691372719)) (lf 123709890928797) (lf 2089213))) (node (node (node (lf 1695919) (lf 141304224555201) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 12482723857) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 1612349146718330918)) (node (node (lf 13745439023113) (lf 3211569) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579666835849238) (lf 109963242962996) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480325) (lf 1630363545428901930)) (node (node (lf 10671579287) (lf 3506535) (lf 10671579287) (lf 10671579287)) (node (lf 1414164371814563866) (lf 123159530176596) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 122060220711062) (lf 9372026984762365821102)) (node (node (lf 100616656707747) (lf 1785989) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260913) (lf 69825498701855) (lf 14020102025498287898684)))) (node (node (node (node (lf 172037) (lf 17249067231) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582308) (lf 10200743943) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728441) (lf 9371954918371161194654)) (node (node (lf 15944596496403) (lf 3514795) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040468655) (lf 16107044881) (lf 16040468655) (lf 16040468655)) (lf 99135754527527676485877828) (lf 62129454243881)) (node (node (lf 828750302635278484) (lf 3473729) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35737953558569) (lf 126456051843126) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 132507057873069)) (node (node (lf 123708011454621) (lf 3449251) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665309) (lf 15705260138) (lf 103916399665309) (lf 103916399665309)) (lf 66526426767385) (lf 141303419314385))) (node (node (node (lf 110512261243017) (lf 70927023743073) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 14362001415) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 141302345490641)) (node (node (lf 7822230220957683957892) (lf 3178773) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 14630977560) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1663051) (lf 128108608659657)) (node (node (lf 1286173) (lf 3195211) (lf 1286173) (lf 1286173)) (node (lf 101717107974313) (lf 136351925076026) (lf 101717107974313) (lf 101717107974313)) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 88255274414894044026257412) (lf 3473791) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356211743) (lf 138553766936676) (lf 35738356211743) (lf 35738356211743)) (lf 12839492372788570325020) (lf 827477))) (node (node (node (lf 253969) (lf 141304359002305) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 16912449543) (lf 129204361715875) (lf 129204361715875)) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 100615985504407) (lf 3309861) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608667668) (lf 14631108648) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 136904835670185)) (node (node (lf 2214846487) (lf 3440993) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184553) (lf 117661166649416) (lf 136902151184553) (lf 136902151184553)) (lf 1761367) (lf 140203907735783)) (node (node (lf 1368103) (lf 12214902838) (lf 1368103) (lf 1368103)) (node (lf 140200686117023) (lf 139654889193596) (lf 140200686117023) (lf 140200686117023)) (lf 139103053717661) (lf 2089195))) (node (node (node (lf 270353) (lf 141303419248833) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 13422362641) (lf 12685025453) (lf 12685025453)) (lf 98531217821735768159698950) (lf 131407277777095)) (node (node (lf 31337759301641) (lf 3473717) (lf 31337759301641) (lf 31337759301641)) (node (lf 11437260579666835849238) (lf 123157382692916) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465227) (lf 1941613)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (node (lf 35738222026797) (lf 131955623329876) (lf 35738222026797) (lf 35738222026797)) (lf 48934106603545) (lf 62129856946257)) (node (node (lf 127005875314855) (lf 15301910628) (lf 127005875314855) (lf 127005875314855)) (lf 70922862583841) (lf 123710025195735) (lf 16980353213))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c00e810f05be34d44634d41854e01e269fc89b12bd34f636187cc9a7711b433a45058a0a204266cc021003a34ec4f4859b13f232d43e8869106be336269dc7cd1a73008400e86910dbe336269bc3550fa133b63e687d10daa0d546764d35935e23f2699c5ff0ae134c623684a49a5f34b4633cc67141934b63e887cd06aa0d7c4ec89d503d6280435e8c389a1332742b989f909123422695c72f00b9326e010801d0fa21f341af869119362752681cbff11c932362b98489140207ac4ea8d03191934a64d188cd92ca2332693c81513d2312c4e04c99803e00740878c99118934962cd859f13f221f45064cf399e62852691c7cd0db61b246888a0914021d144094cfb99f62834010801d193a1f344fc86910b3627a436d86df1412275442b8cd584460af44758cd5080d348636d87cc9a3f271c2b887cd0bda15cc28f8d11102a347641b88411086284450489f90db61b0c2ea84950882155268dc59b18ad34664178caf102a28042f68d17891215d268ac74f0cf933a667485709a2715c42f688151a2326f444d890505f1343e22e85549a1b24044dc891899df15c43e887cd0bda33846774d0b9a061f32684c59b13d133e63e68d0313d2166c67c4d0383be30ac681499d91362672412c8250ae1341e4ce8d05933e2472680c6c30dba34045004cef91ca33ba681ca010dbe34060f589d499cb228c4db8ca11029319e2cb859d0b3e27b44fc89e919ca17542aa846118cd33fe4ea8cfd8dbe31fa67dc59d19f332744fc485d90ba21644fc859d141933de40a850f102533d63ed89f499e71f8c4f04cf187820be2677cceb13aa0d6436b8ced98722762675c691004200740f5822714020af43618a0899d3184c4fa44c588ae1312673cc4f09511316262844699cb1ec45084ce398e62052670c8a3136e205266fc3a5067a10c266ec34d043a2752669c3430fa132c6431886f142a28443dc87bd13fa276461a83430fa6334c35e89d51962280266dc2e70cd9336611189d499af23ac2008cd5913a247a669c69110c628540ff86df140227a46578477137e33466068678999f303433b4ccd88c61552665c46300b933261a1830c998f0c345088343198b1ef44ec4cc3913a23aa660c4570aa932fe399805c997b1b2c1af87ce997720bc43d88110e96282265cc1b304c526b64d789ac996f1af43434cb590fa1f32647c7bb13d932264378c7a988f31c447d477f8042007417c8901114623943bf89d5188e088a3bfc2f9120e22744ba8901114625a44998023004200746478677191227941af87d30dbe1b5c36e89e913fa2824254877f0cb932260c88c7d13f21b5c64489fc99670d244e38c35193e0a9c10581b105d2103c3e84cb1804200741a187d30fa21a446578223182b30544db4caf905e21e44098745141132b6305857099571af43e94ca990ca329e1aa87ce988f1a4434f8a090f9a21e443d8c46994b1a4434f8a09194721843e64ca18bda15c264fc33d0619327630485709937088c4728c999146240417c4c978c2a15da64ac73b0d11324e1a882e899230df41b94c8f8d2231f44f28c8d86be1f4a1d3c3a700b9322e43887d099131f043dc89d914220d64643c86f0fa132162368572990726bc4a44c8198e224ca63fc3590fa531f60c889f90fa61f341ac886f13b231ee3de8a1098f3116c2aa4c7788c217542aa4c7590721d143e4881318e72664638c9b9136d31be0e882e898db19d4614899898d70744634c4610cd5319e3d989fc98cb0e343ee8a108007272400189c500ca07cc45a88e3932e238a631c87118c30d243e74c5d98ba0c4a62fc9cb138e0d2418883d907ae01e262ec9cb138e0f8c1f0807898b721c462cc3490fa1315e4f48c55891215ca629c461097931462528c4f989223b2626c6bd0f99312e2528c49913e24e2623c9e5032227e2622c81b1887253c4cf89bc98830d5443d87ce987f1224345492f932e24ba61ec563187711b43454c398f8227f2616c023003a30b261bc3a5086d30d61a1830e98671b0c618c8790f9930be3eb8a10985b129428084a898571224364868a985326e44b74c27816e0d6c40282ea984b218c3e84c238162155a610c3a100b9307e335866909ee1cac02e4c1d8cd619a427b84649833148460c4c1b8e021bd260cc2ab00f1305e4b78c1593722392609c0d301a2302a608c2f90cee303e4838c0d931e25d2605c1ed03de2fde5fb8004981306e43364c07819a0bea602c1eb05f122ce33686670dae07522e7c5cf00b9229e459888d809e22344534c038e7a19da444c005009e22244d388a4980326645ffc9b912012ff64b7867497f70f1c4094bf9891215ba5fbc065111626a44594bf5916601925f8c0e30ae52fae0ff868a97cb02dc2ac4be397c62d545888bf117ca0c9c194831515ae2adc3d987b5169e2fd45a34be397ee2c8c5e283230f921a445f186a10f6a199c5b5846117d52fde5f8831506460cdc19c832f15e22b4c55987b30f6a2c7458a8bf583a22fce05b82ec97e31f243488be30d361acc3da866716f611845b34bef96222fb619b8ad297d72dec34d8b7e97d302e405b805d14d229d41908a7c97cf2f9c5c4859916bd2f9e2c1858716c52f9618e832315e92f8e5f18bb70d362eea5f1c6950d4e2f125f0cbe117c62dcc2c18b7697c7163c2be8b8897c32e045c985791761) (q (ReplayFast.packedGroup 6 0x21ec4fc8a0907f2279418a8023003a15c42b985ed0fa611b434883fb13d214d4252863707ff34fc49a43fb8d921b7c4ea83250662277465989d887f3272c4e38321065a0cd44ee89d913aa332461a81fb0ae615c428f818100f100062b089f10206030400089e518b227741fc82f50046008400e8ced0ae61f443e689e908da0d7c34889d518a2088a1fccc5913ba34b464d40018ac227c408180c10046007c00e83f913da000450a8c9d13f2064408788c7113225242a885b5185d0006060810313e215843bf81670772272400089c507860f044ee80d7061a334c1a68313118627644ea81df1122217445a88a300ca26dc6508c5d140223ec1ff83fb1a85317618985730d061f323bfc3f913da1f443e687c30f7e27644fe834306b21af44ee89d5140207ac3bf8c9891ff33d450843f98042007c00e85710ae617b43e8851f1912227446588ff021e06444fc8c9d142a31741fc83c105be317a644c7cd0d2215cc2368023003a23ac49b84a513d2352c69c8d0b13b9317623687cd138e347462e4c658882125262ec7cd0d22008c00e8c5d1a4d317e65289dc98bb1f3436486df1a9628044ea89dd03d6348a2b0c56113e2040c0608c5d13ca21c45088c8f10f628244328a1510fa27e441789cb138e008c00e85710ae617b4236851f18ca27a429a84a1126a226c4af86310b6215544fa84410c2a125403c8c8913ba081c62f4c89878e1fa44f04c658ae215cc28f846d0bda12246468a0098bb27c40608cd50ac2059c1dc882f13e2040c06089c9000227141de83c1078627844ee80d719920c34461831313b20d3444881df13aa22d442e8065114613f465089b711f6280464489f9032231946a148fb8eae20422b0c82f13e2040c060856113ca21f4432887b13f2285450488fb13d214d4011801d0ae215cc2f6846d0942338449948fb8ae215cc2f6851f102a26dc4de88a3113623944828c5d11f627722b0c82f0206008c00f801d0ac22854431885910c227e45088a090322043c46488cb1136227448e8937080e100c15e838d13aa276463f8cfd0d2231f64f48535095115864f88103018215844f6882f18fa27e443787bb1421331e1a187d298fb007c00e8191021e33944624561905e27c408180c1003e00742b885730bda11b42b089e9198e043c0c889f910f22824011801d102a26dc4518933094a1a4435b8c7d13a9331e67088c4994b0d0c4ec45618bda20bc00f801d102a26dc45188c5021e06444fc886f0c7628442aa84611aa1040e07e85610205319e394805c91df20944d241038206319a412c2230cfb2284477410393e2040c060882513ca329469b89d918b2277466382f519b22394451896f0f9a1ef43e08a1113fa1af436787d70ae628045048a1508da1d1433e4cc78182040c6528d2f19353296417887d10ca21ec69289f9142a28244f48d1b0ae612142b88a0108da17b4646c745102226dc4de88a3113623944b98c5d13ba323433d8d390d3e1f4c1af89d498bb0d2462f87d303be34e247dcc8d05f120964f8810301fa03044e48001138a32944ee882511f627e46748a15198e0ee40b383c301ae230c4488313116a019427e8c5d1913272c4e38207191133a66848c5c998f331c4208a090f9a1b0c62e4cc78fa20d344ea8c5d0f9a008400e86910d86282415e84071a0a089a474c99f11d132be40a8c7112d1317647d89f919a603d44e3801b1a9627a42ca89ed0ae215cc3038495002a11042ac85550bae02ea47dc59b1a9627a2412cca513ba27c408180fd018200044e2882502ce035c4618891116a33541dc8cc913b220bc4e489c507860ef403289e109fa317418681df069a275442e88a3136e328447d8810991332b403c48fb8eae1d2c5008a091a3621e44fc485d8042007c00e88e511f608741fb82de904b322450a882510ba331a644cce913b233bc4ea8caf1402346c6444caf99d227646578d1913f133be1a687d30dae30e2674cc3506861f4c34881df105e008400e8d6113aa088c67288e4994b27c46528ce907760f046794ce9820603f40608ce9142a33e467d4ce9820603043e68cef1082282468086db19d133be08180c119de348c674cd1f13d216544f64ca593e2040c07e80c1194a0f0466acce91429331660b8678994b20bc6898a151a12218c42e8861140227e45088a090b3627a465289d519fa3312652c021003a32940f58cd49a0b34144744d139a26276468c8c89991227e268cc59b0b2227a44f687bd0f8228444fe84610aaa172c4fa4d13905e008400e8d6113aa344c5008d1b13f221e450482bd080e246448e88a3113626dc4748d19044e1adc4f44d139ac2275441781eb1a2532be4178caf10f226dc50488a3057a24642034d6198fe33f436b89e913fa166c4fc886f0f7228426afc4610ccd34ae3968d2a9ab70f6c64f4c7b90e231ea625cd5b08ee312c4bb4d5d8e8a19d26adc69103be07fc36f8a0113d2356623b86789aaf32044094d558e8a1a4c33b4d5388ee158a6a8c7b913f9353e1e9830c9a9b07fc3444cff8be220522b0c0cd13ba03042c585850b1215840818a0d13f227a46a5886f19fe28441dc8cc91989352e66987cd13b21b5461c4cff905e21f4437887910c627945088a09142a20544db88a31232100c203838d057a33fc4ec4d4989121a1a6a3c8111a8b31c44ae4d438042) (ReplayFast.packedGroup 6 0x12ec54048a3819a228c4a685649acf0af43c24d658e7e204262bc84318ad358e6898d2c9ac30d643e74ce98112021418a832919d1355e102868e9aa308143454d4b83220fe2491c9c30806228645089229a8711dc69fc74f0ce934e62f888109a5f064401e8335021d34b63dc8aa89a4f14d4425878a9a4b0d0c1744d238a6a1e0a68fc8570a6a1e2a68ec74f0ced224e39d86768b7f013c455889312ae16fa68dc0cd1a330eec17d4d138fb62a32685c5b11a1311242ad4d0583d619e2600cc0105f534063df8a8492030434444c90113722312051c09d05d9028650c89cb00f60284051888899f70dec174488b9352222a67cc1910811229e453806499eb11dc29a878319e7261c5fec9b917f933be3a78914877f06241df840699db0d6412246138c262a32452c8a5009d33ae2f6881a99d3090c0ff8a74930b17fc546475b80ca1d6c45c895b130924f642083bd102d0ec64d3893c875f0ec402b83ae99cb0d141d4c1ff04850e9e1d483a699bb13cc277866699b31d8c101868899ab0d1418549ed892227b265dc12f0b5d32ce27a84649963005c24786870d161d8c104446989ea11a2646cc8d19622b643558b6499631adc3548ae2994b021c04586531521326e5b886b1178132366468bba99330cc4647c03d021d32365b586b115d132266448b670d622b92644c6970d322b6263ec7db174531ee0b8817d0865173e2e885ce98bf212c41f8bdb0fae2f7262ec3a505d530f62438686942b181c325411f816e047a49bc98f126d27b63b0868693d31bfc33349e58c86048a4eac4610ab925661e38cfe922b0f04409462f86b61f3a1fdca0d0c5e0fec2b048fd83be0c3a45dc8a3129a158a1fdc62f141a1dfc1fd89d90f821ef44fe8a110dae21c44ea832b13c90fee41780c112b227b43dd87bf142227f4436885910de21c436a86bd141228544fc89e513d2280447e858d07f51dfe18a87d28c5f283445d89d90c5e1f044fe87d100022744060834f06c20d8c4ee89e513aa30f44f887cd0d221b5435e877f13d228044728477122930f63e685730d221af43bf846d1402239448ac1eb118f228c4b786788eff008400e8691122918be50688bb13b200044e8882f0f861f043de89ed13fa2844436885910de21c45048a1513f227943bf89f10be218bc3e986d50dae1af44f489d51402160423b88c70ac62524472462f8be220bc010801d069e0d8c3e589dd13aa315c1e082bd136e26f4451889b11ca24644c3894f044e231c10e84070d6e28040ef89e9187a1a24230862f0e76199c37f87868eff279400089d10182272c4e3801b0ae21dfc3e986d50dae01140918121029e05d40d3477f818215c42f6800113a2008400e834f06c627744ea8c4b057a26dc45188e5044e231c35b877e98af17c4625c3c1102930e62f88cff185f310c2b14c2d933e253a613cc17044527161ad87d092b300044e8835b0182272c4e3801b016e04844e280450dae27f44ac855693930d6c3e949c586b61f4c05b86d5096a27f42ae89598f72309c50849499372253248acceb0445231e010801d0d3e23aa461c28305d922ee00089d106b603043e887d3105e231c45d8a1110da216443788711186282450a89f913ca27b43df89fd0daa1af44f48a0107f623f61dc83c119922772475c2bd044d231e00089d106b61f4c3e888bb142221bc4fc88c313da16343df89e90daa27f2461c35b0fa202dc6138556917700044e8835b0fa603044e589c700361eec3dc89ed13fa02dc36b86d5008a048244cc8b71306245244bc1d10da619a2000c001141a1ec447f489188ee19d242ec1d10da61c6c33445058a0614123bfcc57140117f61cb82e887ef0bd4203410380ca225c45d4003916e224c4ac85fc8003030400080cd13ba000c18a810307ee1f421fcc5350c6d0fde1fb89d9065a31ec4f243f7862a1f4c348882f138e008c00e8cc9186a0ee415383f713aa0cd44f2887d10ca21ec20789f9142a28241748cff036226dc10588a30d9224cc63e43f78d22008c00e8cfd0d9627a46258a00856325bc4dc89328007040c0608001019a032c1fb89dd00060ac40c889f90306334c4ec80230042007c00e87d10f9a352c1a6869113d227541fc822711ce23b444c889f11fa252449c82df09520e342938a110caa16c42ea855113d90fe615e8a090d9e30e2001c9dd00060ac662c89e48007007400f810f1196227449b88eb13ba008c01087d10f9a352c1a6869113d2275461684a50446089c158847700050fde4ee83f713f221bc50887bd13b2332461a83b903be32c21fbc9dd07ee06444f2887110ca0d245088a150be21ef44ec87d30d22219450a8349105e008400e8c9f186a0ee420781df102a0ba44db822b11462754472822287ef007400f810f1196227447588c91136257c46288a3136e20bc4ee83f713ca219443d8349142a28243e98d4f0be2278440a8637102232ec1e485350e8a000c69c89e887ef007400f810f1196227447588c91136257c48e88c5114626dc41789dd00420fe44ec8d43071a28444368859141228542f888150c6e20441dc83c307ee14b43a2830d000633721fcc021003a332461a83430772077c3e984030d220dec11182e904562752000c9f10206030400080fb07f2158618a87d087f7008c00e85350d3a1d146ab84a887f320bc1fc89e510fa))) (q (q (ReplayFast.packedGroup 6 0x387e59d838316a5307660e802b0cd5387627985449c370c7c70cc3bb05f1385e36e8d609c2b07143344e1383d63042708c7bf1629383e3528e0583d6227433a4e038e4e2e6a6a0c0391a813806013802b0ab137fe52280789bf71b3c3374deb8f861f045bc4db982fa15da458c9a7116126e622184d0936f2c043e18b7892eb1ecc54a40519a262a345548dfd0b822a444ba8aa100a220bc4278a7d0f721ef454a8a710d9e329a028c975154236e4367805119462ab2028c975154216c45468ca500a237f42e08a911b721b3c54c855f1bf62a0423b85810116022404380850be237fc3d787a910f61cec53e8d39137a26dc333899f1372154c4a7895d0ad218cc06081911bd537fe2f8871b153a1d3c6178d389bf71b6c6f84da9857a1e2a4baca8d00a22a646d48ca500a237f45548a8d0b822a4454c85b112e936c6045808508da11dc6d8497590961ee43de8a9514e2377c6b58a8114d2160429a84770d3a19d44b789751372263c4ae893312a2129c2b380f90c7136a639e8e0280a30144680c7e51519253654685c51c01252e4cf894a80a32a3402886bd152a34046964051953a3294546805100aa16c44a68aa90f9a20bc6fd887910c221ec54885eb155a29f42f88da9136e26e44ae87bd14e235ac53485851b1936a643c8a9110c22ab443d8a7d105e36a467f4dfb953a25345468dfb150a17043e987e11552184c4434dfb953a35cc4a6cca5151a022c04285b10b8a172c5488a850f9a15e4417885910da2ab4550873f0be220444de89b7133e26e44a7895d0ac62614236894c9a03172c6804db99a5a2a526d4c3bd1c1125ae4cf896a994b344c6524d79937a23264cf88c8998b37ec4df49399af224e2652ca8d0bc62aa4662882f194a20d46ff4cc5955233146d44dab90f634f2662ca8d1bfa17045488dab154a178c5448571198a35ac6dc8a690ab237fc53a8e05078e38263f48a789c0b15c40608aa91c0a3824706c87b1a6d382653a8a7d03220c843f48a790706100c68682fa9c0b2aa45508e05102626dc4dc89191c120c541aa835914fa29b40c88e0b857a101a704c7d305da1ee43318a949c0f1eec5424e0595421cfc701c7e5153933165468cc51c0317046fecd73150933165548a891b562a9454685e300a201542f585710ade33146fe8dff8fc22ab26fecaa910121ee43de8a9514e2334c1a188871bcf1b3c3e94cc586921f4443d8aa1198a2ab43e98da30f721ef454a8a710d7a377c6f34935933e24d2485c925121537ee60686749bf3172c6db4df783a208f26fac5630cea37ce60689509be3022c0428a1d00d612ec25e8453093137be4c6891e9bdb1a4c6ae8d81102926162c089849bd704745344de9933a1f226f3ca8108da01a40338a1d00d62a6424a87450d3a005400b867501da25cc1a1899f0fa626f436b8813041637961dc830a9bc71af43444de18b3e1f226efc6d518a7022c0428c52931b263c4c64ddd88c22a026edc1d10d8219aa6ecc3bd1025375e3a284771bab30bc4084dd3819a0c846b483c11ba335ec17d4c378112021c1aa8c369b9f0bec60982f8916b22d40324dcd8d76199a6e5c7b10f6a2aa42ea8a849b9329c41a98a7c9b8f1ae43e44dc59a8a18ca6e1cd8505f533a619d8ce914d9258e4b289629b73019c50e80b7016203b26d8c4b7150136ae54687b11552172c6cfc7b51509366e333867f088d35de6d48d6b810e02141ad8db4998b2194044808707b60d2421a40db86460ce46bb8a7514d2036c05b8d6a913725244ae461386aa36a22f1c89b0c2601ac03385e30fc218722f1c5e30b822a3244dc6130bc601ac03386230b821892309c5e30c262ab46cf8aa91b5629d444d882f106220cc41b8aa5154229f43e686dd0d861b6c69b87d10d221b3c5368a99150229c418a8361152a07ac0de8a691b3600f42b9822308da331244dcdb1113636e43e88aa4913736c46d586131b3e2aa455685ed1b6629d43e68691113615cc23687b9152a1b3c35e86d715422a64536874503d62044482cd810cf5226e3e6831514ea03046d686cf0d7a1b5c5508a9914da1d140f58811137a226c48282fc9b83019c50e8115012a03b26d8c61300d6019c6d84dbf8f0636f64db8dbb9372261a6dcc6131b3e36de3d88aa89b6b02dc0924dab8c26367c5548dab1b671ec45524dab8c2601ac0338dab0fa236c631d8daf8b4618826d6c7b9152936ae3098d9f15520d0c6d4c7bd14e1369e3e68da58fa60d244434da3810e02146d0c0e3069e048a6cfc5e300d6019c2e585d50c41367639e86749b37019c50e8055139e03b400a809508ce15626ccc0c11909227e44f89629b2f02c41774d95810e021418a8323067229d453480e302450d9e1b380b706d522764ba889d120e0be22f4c6c30f59178e02a80510bd2168c2f14d938e7620426c8c973113626f44084d8f89121b2425d4d8d832218ca6c5c1eb0ced36262c689858a6a18c22f4c9850bd1361e42083c11a22312a6c2c9bd1b07267c4824d81937a35fe4cf89729afb01444e780e301d202f244fcd1f113e26426bdc9531af3259448445e980d6019c02a80510b4617a43eb86249aef021c0428315067235d60918a689ae71eec5544d718d221af43678a99154207ac6b7c2bd044935b63e18a709ad7021c0428067143a03bc0798341024935a60668564929b) (ReplayFast.packedGroup 6 0x14cc29688a69d0702e41d182ea9cff03342b44e619cc22b4c19d8ab29cc30ca41938aae9c7f2c843848b1c9c5f1cdc02e8d5d88c619b2682c2a5055206da659c2030d1d31d628f851b088d299601d80370ae529865648ac51c522ae252ec1910c69292652a8a4894b30ef41e38b1094ab20545228e3e94a32f4c3848bc0949b29145918d65164129265958c4b161d28965128bcd0e122eea522c3c71029290629a803d094d28f65778bcb1a0a2ca230dc61b0a461884039817f0ef219fc2b9461f80e6188a30dc61f00ea186a51cc07100da188a51ac17f01dd28b65168a31946216642cf8ac094632d8c2ce8ab8945b2ec4565859b16d912de22e84b6942f114c25b4a0f942e283a022c085008928a65148ad306422aba514c335063e2aca512c7030e1e2ee2510cabf019a2c6250bca171712162c5604a1d8ab2055c2aa4a1b81d20c3250bc5830b3a2af2509c9970b06271a4fdc01313f5283e5d88b930b0a2b2a505caff15f6160c5844a07807600e434749df8366277a501cab1069e2bc24ffc69315c927ee05889f385da0bac14181d693d71b243e949e787760c7c20044cd899a111a4f1c191066a10224efc27703a9276e1dd831f03d60be44ebcd0d0801274e34d8c74939f20d469c49cd8d26357200cca0b0031271e4f98a1c935f27bc50d49a993ce271a4d3c9df135d267e50989a8932f27ec4d34995941e267a4c1ca17132d2596503899492b727ac4c1495393b6259249fc9d312b524965018952922f27fc49f490d93ae2492478c9e3122d23864fb890c91bb273c4784035939a2382012c0250069006e00d88dc80f30a646594045804a0112020c0250081010e01280428023004403c400f801e01e2006c00d00f1006652c8018943b290400c4a1b947a00624e3ca35003126be51680189353298400c49a7949200624cfca5d0031265e5328018932b295400c4983947200624b2ca290031256e510801892a7294400c493f949a0062492ca250031245e5188018921b291400c48f1943a0062470ca1b003101be037801880db01b400c403b8076006201cc039003100d601a801891bb271c00c407180e2006201bc0370031013e48b804e800b245c002406592b60192455c983115522564c18894911f265c44748d9932e2372469c9a9127d233e4d388f0917b269c4704093933e024a0d7c9af035d22e64d7890c916f249446748af92ca254a3e2c9950f8906be46c81ae82db234c0b64093917a024a032c8b900c922ae45b8064809f22bc02748a99152013a44ac8ab009d001644a8004911f223c00243d18e8a0f426b8c31f1ae132c60088cb0982700bc6094c0b8062302a5f4c03b1c5d009e0138be89c53212c71440db9b2a036a72ec83d19dd38961b18e5c88ff0d1c71242c181020b0215fc081057d064e03f8192832b01fc0ca40a7803e029a0dfc021037d035e01780d681ab00bc06a41f1806207c20f9c03103e511f6019847e88a300cc23e40238046114229bc0830a6d14ee041853a8a73020c29c4e1d8daa1f4a659c0891cfd30de4388c3698cb022c70e4c5f80763192015c02b196511a601584689833214462f449980761262249c03b0925125e01d8496892b00ec24a4045806a01122a5c08b0a95151604585448a93022c2a445478116151a05dc027017502f601380bc817f009c05f42d181120b42167c089059d0b5604482d485af022416b41a3810e068a020c0350081010e01a8042834b021c0d2446580763062076c03701d903be01b80ee81e300dc078420f8072083a104c039041103ce01b80f285a700ac23241dd81120b4a014c02903b9069e04381a6841b00e4106421180720842105c0390415119e015846688d700ac23541db8052076a0ebc02903ad076601481d883ab00a40ea4e23804e39824dcc4e9137138867118e209d031b5c3e94e7f84ea0b4a73ec191065a100a1dbc05b076d39ee5bc87b3170139e66de88129cef1e9c28b87ae9ceb0c6c6034e7388821a2a4c7cd450c6d25fe4c7897e9877077c61d4e7186be3942737c1cf0cd125ee4d7897a9cdb117c337471f8a82194238ec71d0e3e0172458c8b100c939ae3d88b82852f129c254843b08a10a5614b829505f139a62fb88148007000c03248ad809e256c4564dbf906614d46df8d389ccf0abc1224e65819a0c6c17e8d7b0ad1398e0cf84329117222c002428f851e0a3417c4929935224a2730c097029202fa72fcdbd0f09397601f81229cb716c43194e5983be0bf244cc1ed0ced0f463a3874900ca22641e84e578e9e204272ac4810add394e36e87ce9ca31b5c3e7494f933e253c2b24dbb8f0625be6dd896e9c9f1b7c3e94e4d935a2622725c45f0ccd319e1cb842c8e6f1cac63347358e6a016c39b492d934e24b2724c7b91705391e0ff830a92e7267c4b986769c8b1aac6b34e43878e0dd2720cbfb102638fe1de8b109c7b08141894dd1819a374471b43ed82fa06042b843eb87da01cc1f54e3b8bf6205271ccdbf17f538de06685890acd331666288129c6b19ec719c973133e26f44094e31821604240c88ae1007a2d8a717c4930a2614843d44e2d8bbe177402e45db8bb2176c02e4235846e08d425e441f883e103c1854e2b83020fba714c5350e7a1a7438187829c4f0bb41748155017938961ec80df0619388e3f087e9168538865d387e31665)) (q (ReplayFast.packedGroup 6 0x40ce0b880f2a0631b2c3e9500da01a20522f7c5ef003940be4668920a05b1b741b2502b8fa21f3436b8364a053042c44482fca04f07ac23b8e64a04b21ec36d87d4a047082434749118ea622c21e7c3cf01920bea44ac895122140864cf901f8fb6238280ec2ed08160bba80dc43d0981406648582fca02f2ffc17e501588ee38da809c7b9133d40461e58e688287101c0a184009bab17e46ea500f879a0a54409500d99ee000a805c87d1a6d40266248920a00f1a1c802c68b0ec60822801c0e1034d40061208245053607727ffc3630fa13ff615e821e9ff701d424a49e7857a279a4f7c7bb13dd3fe623b8d9c9fef04940908171034d226e6a9889b1b113fd638780189fe705d40d3498590ae26127f8c7250e4601727f7c35b1fdb02dc1754feb8ace37cc33c4fe988ee1a9401e86791fcf0ac425343fd83d6033423b86a5007a38dc4a88955198622dc4858225021a0ff417f4fe587560eb402e4fe38f821f0c5e0846117093f862a184ba8933110424c4fdf8f7a2f7a7eec3831d2d3f6e0e886689fb30af435a87889faf0e440c584089fab05d40d149979522003c00689969bcb204c0ef8de49fa70d0c185450b806622342854fd192de1e127e7c8651d253f360bb80ec8a17142c0b5c16b17e93f2e0ff834d0481235e43d88d69997155c2ac8159199530867418c209f93198433184fa9f8f003c0088036942b14f450a4fc58ae6147c62f4fc38b3e16245c949f788c637322e2c5c5151a27da7e0c5d50bb2171454689ef074e2d1a4fbc9f70bb53efe16584329f7b025405d4fbb85961eaa7dcc5d50b822e926eac74b08e637527dbc87d1d253ed643e8c589f6701d40774fb18342193a7d7c5110a8d3e3e1de8f8e9f5b155c2ac85d31f5712ac7d4c44108cd3e9e2e085569de73bcc7824fa58c9e195428a85469f270cac7c94fa39afe22427d0cd3317353e7e4088d650e8a2f0a7cec60b0c0e3c227cdc5270ca532fe04180810f110f261e4874d10251cc63988cbe9f2f1f643ed8b9e8bc73e5c043808b0bc619527ccc5d50aad3e5e043808b0ca53e563ed8b869f270ef47c78f919d8220527c7c37d1da93e362e08f349f171b0c3e94f69866a3d0a774c59b1dd13b7629a859b1dde3b7431b85bb1ed10b062bc856284db0894111826d05813e2619a8191080d3e1e0f286769f0b15547c1c44309d2119a79fc3bd1e7d3e0635f8d5e9eff1b546344f7d88ee127a78cc1b91e313dee3ed8ba688df11bc2b14f798b96155a7bbc6690cda1b541694f758d9e2d3a7b9c2b90e2e1e127b1c5710aae02547b14e8581063a127b8c569129224ca7b7c6c91a913db61de8eb986fa3ae27b5c3bd10293da60c388a69ecf144c2a44f658a6a3c127b1c5570aaa3d3405d84410b5e01643f28f618a3213427afc71b0ccd3d7635d87270cd13d6e1de8e7d86fa39f27acc581028b14d44c281450c6d3d5e29887050f053d5601e84a49ea705ec04d4f51840e1a3a7a7c20106153d360a4809701753ba601e84a71dd212a274ec033005a3a7451b4f4b8d7e35227a4cef717e93d1e464895e9e8b0f2c1e48bf49e870ef47a0c3831e7f0644201495394e20034008800f12a5255e2da8b748253059404881288b7b16f444a89569e7b003c4864f3b801e265276ec5b91db9235e3678c608a531d3c5e3419391ae2fd40c9801d8a5218da000c01f003a00040854f39962a2aec7708b729e6f11843374f3588c21552617c5f9185e23ea282c5f50a093cce583874516053cc6582873f160d3cbe2f885649e5b1d3c5d64f2b975e1cfc5d64f29996e123c60e4f279a22204a792c1b504c13c8e48189bb05f63bb440a4f2196b60eec5944f1f9e3a08142bb86111e113c7610284911e113c6e03e8081044d3c66224866c8a0b14143184f1794ea29a46d18a889e2b1d145a84f1397761cfc5dc4f1196a61cfc5aa4f0f8daa1f32786c0cd155d3c2e0ba84329e13004400680388def1bd426f86f69e0f1c943364f05807a12a2781c6bb0cd13c0638885330f053bfe3ae86869dfb1cfc5fd4efb8d7a1b3c77ccbab0e8a2eba77bc5b70b66223277ac74517f53bce49b88ca9de32d3c35e8b509ddf14d42cd86309ddb17b4775c0c10ae13ba621d847c9dcf14d439f8782952f2a5c52788a69dcb166c771c03d03220432770c0e30ae13b7e0f481e517ed3b7629786309db719ac333828503a93b6639f8ba09daf33742a24ed5857a1002769c0e3061906a61138225035207ca768c2bd13c53b3e0f58d1c9d5b3b3c29a8ead16453b3e5a2834916253b365e6853516d13b2e35e86cf1d6a14d45e24ec992c618c2763c449037219aa762c209002e06c460e4ec39d862ddc2bd8b629d8715e42c08b5c9d8322844e14ebf88ee37d275ec6cf0cd13aee1e38c049d730af419584009d6f07ac5a84eb58d7a1b545b34eb386c21f52758c3c705f53abe29084929d5b0d245aa4eab8fb22da2754c45b088d3a9e28985449d4b0acc3c44ea387960f244534ea18d861f3a74fc34f0fa13a7629a84a69d371b243e64e99810601fc31b4dff951a37fa74bc2bd13b53a5648582f89d270d843e844518066141c2288931800a24c2667c1eb199d0c7618e832706662bc218ecad1063a2b4a748cba717323a3e2f88b869d1b185c30c80109d17145428f84ba9d130eec1c184009d0f2b5c3558b549d0b) (ReplayFast.packedGroup 6 0x9bc200422f862608bc1864a8d8b0e3afa4bacc0d137e273a447c1911b89222e4378d2c88df1a7485240db8f82254a06ac2e50cd1033e06d8a99019e15f42c38a85150203544ba415f8f7a254a06ac6bf18a5033e06d8a99197237745408ce901822a3434889750d8229b40af87c9134622bc0678dcb08dd033e5468691197233a406080db153225d43608a6d02be1f244cc8dcb151a1a4465c8ce90182036c54c89750d8229b40af87c91342330c6e486bb15423774540806900ce01ac63880cf01aa07863db895281ab238c53a80c11432272c4458a69018e00f444781e103520af453e90cf193d033e65c8ddd1502036c54c8a8d12ea1aec5508db118e21a4467480c10d8229b40af87c91342330c6e48a75143201ec06780d50f6e29c44458a69019600f445a81e185660784112488b810e02141a08122819f030450c8087010a01ec06380cf14d222d4091874d068e20641e18a7c81ab33a406080db15322a344ba86c114da057c50c89cb1116230406a415f810e02146ba40d59972377454080db15322a344ba86bb154236c46388dc90d8229b43488ce9143201ec3e489a1134a330c45080d5019600f445a874d05662064149822481ab29d40608087010a29a406a812302ce057c1a38e0b14f9372606d8a99151a25d435d8aa10d8229b43488ce9018237745408cb91432021c042807b1396033406980d1064e29a43e48123133231c45ff89491b92372c2378db1079a2fda6e4c32703c633c43db8dc8879b0f343a688189b6325242394a8d9bba2a0465c80db153233a40608db121a226646388a8c9bf3077c3454a8d8f621ed43d987b715522a1454a8a711bf2199c334845b039623740588f79151937e63d98a950f6a2a143d88aa919721c843938a9d154237e48668d64a1a31ec43e487b30f6e2aa435986b9152a29c45508a6d0e4e3f6a6d8c087010a36c2674cce91b3d03ce0928123012a03ca674cdf921a243342b28ddd150232e40458089185a22bc4de89a319d21ab43598a951542204439d87a90e4e36da674c0db153232e404380850f921edc18a8ce914e236d453450d1a1a21ed45428df90aa943466cf89750cc6036c54c86c114da1a4465c8df9219a159445789a30f921edc18a833b14e22fcc5344df99bf22a326eecddd12e935d618a833b1ae9433e1dc8814a19b022c04385ed0be219345484ddd81b62a6435f8c531b3d36c618a812319d229a206dc55f219a372c06d89991bba25d46f88a811b62367a6f8c9491aa536c6338855f1be21b442308aa11b621d145fe40db81b637762be85830b0e2a145488a810f662a547c68a8c81b7372c2af90cd1972022404387b30f921ed454a87b10f6e0c545428aa914e2036c53e83a5086e21d455087451bea11dc6ee8db0a19b19c4045808500d61a4435084991501372e2f88a91010e17b40458dcb0c99432e3ed8dfea19302dc2ab44998976126425e4cb9905e20ec2f18a9098cf02240438c6685330f4c19e8057218e05240a78379085a1f9c14c8cb905d1431e19e82eaa18b0e0c58750c3859a1e9a860c34d0f9d42fe5878b431d9e2cea85ec9c31142100285dc30f20920c3285cc157005642de00a80bca16b213474450ad85da0ba40aa90aca1670ba4858c39d073e0172857c2ed05d219a4335815509ee42b6143805ca1571b2c63f50a986b20d6c02050a785560fcc03a8776a14b162475f50a38f722c72850c4f902b201720a3c5af0fd205bc0a38138a13f201c84ec55b0cca0bba84dc5430c954266363909783fa1a2284ac87b059610ba849c8651979424653a800f001a00444d3508f97f231540bf80eca11b422c5ac883d17bd422e418884916b542265ac8b411c322c9a843c6890d0e120c102803aa10b02c405c813a927f29a40078011001a24fa841c31705f116ce29985b320c9063e0c785b70c65420639e8b04a0ff308417c82fb03d60334562507d95a22c0c5788b0715ea2bcc57f89db857a215c4ed4c21980a2e3215dc2bb114d001e0038c209fcb001c7f24f9d800e3e727e3c0071f8d1cc600387309fe3001c7f84ccb800e332a78ec0071e393c260038f089e3f001c78f4e2f800e38ba037c00700dd28e60038a3880db001c0364037800e00da038c00700e100e6003803894cb001c532403b800e00ea503c007140d38b60038e2c8e6f001c39b45db800e176a38ec0070e39389e0038e269a57001c69543a7800e0e9a2e7c0070b9d307e0038c1e9167001c459405d800e017283dc4f708cd41e639e8ebea0ef13a4267507584fe0772839c14b0271098613b8260a0db001c8365071874a104c0a782eaa0df053c2194df782a60692281c3511bed05ae281816aa0db1cec3a28a07124941ae17582ef06b2075a834c5351c71419e3d98916a0cb17c43185063819a0422830c5150a89417e0bb80eea0bb1b1c6a6505b81d6416630a8570a0af03ac18948fb8bf223ea47ec0c111f9415629e87a4a0a70644084505190e21f3a7e5c6cb1f95413e0b08163102941360718d32a09720bc3e85049854e082a823cfe71b39411623b8feaa0870aa41054e01935a246a4f7c20b0625002e0cd864c80130cfc17640078016001c00490211c0227ba820c57f1ad140fe4368d3ca07b11dc0f587451c6940ee15e90398a6a1e2281bc38d106e1002239c5f908e6158a81ac73f1025)))) (q (q (ReplayFast.packedGroup 6 0x272c0f581e514d20c9401e844d14fa30dc55481bb10961c5438b85b50dfe362431c866d02c606340dc888d044623b462484a708ea2fd43a48ea4889b0c940138a91143201ec4e58857057a06446d48789077e18e486787470e923d220f2c9c5105e079453e82bd0f121cf427241e5938a20bc1ad8fcf155a1d144098bfb0772319c53c40878abe32948768aa50aaa2a146b18a950dae29b46e2808708960c7c0f2444b950a29b42af8f17066a079653e80a1986e35ca043c69121da2a946b18a950dae1af42af8ca50aaa371449a8d8311d223240138a91150a163454c8a6d0a6a021c53a8f170686368c01e8f05089a112c6b881b90396089c11190bb0572079406080a1021535c67138ce9002642ea043cd63152a1af454c86d714da1a440f5808714d200f46b8822314fa06e461b866d15521bfc0dd40879ac62a5436b8a6d0d7a2a640f58087010a0d6c09180c105f943b62af8ca50f6a155454250eb83762aa26cacd950f9106ee0dd8e069dcf1b3c6204e098d6e3b9a2f4c38313cd06ee3d88aa5037601ac034806702be358c54a86d7011202142f44dc1902a2ab26bbc0b719db0d5c17646138f6e2a922f4c1d119d9086e2ab80950ae106ee6d98a6d0376184c54c86911ac62a546ef8a810d6e2a8410d8a7519560d3c704421b94da06ec3098a991ac62a546ef8a810d6e2a842f48aad004e2a4441a869105e637046bb81df0d121cec40889c31142086410d806900ce01ac6268cab1c1221ec1ad8a7d12a60f0481b4d7783761a4453686131532358c54a8ddf15021adc55085e9155a0bcc6e08027152220d4045808921d61cec3d6887b14fa35dc6254dc180a2009c54885ed0be22a242ab87d31b8215c2875ca6d0376184c54c8d63152a377c54086b7154217a45568027152220d44088d77937a360c53681bb0c262a646b18a951bbe2a0435b8aa10bd22ab4348806900ce01ac6268cab1c1221ec1ad8a7d12a632561e090828c27358c54a86a30d4a2a946ef8a80837706ec6d9450b83be3252149c09d119a043a138d01912f106ee6b18a9514da06ec6558a9904e2379c5504271804e2a446b18a951bbe2a046bb8a690b36014429a8271126a3c14224855484e3009c54885351096262c3c180270a162a420ddca6d1aee29a46b18a951bbe2a040138a9100d2019c035831505261b3c35e8aa11532212c29a827114fa0d541a4895314ea06ec4c587830a1738a4272c74521d62a720ddc1eb004e2a4429a859b007a23a46c18935044a088c17e8f05094e0acc0dd843b08ea43b2138c027152214d4425859b007a01ec4e5827085270c540138a911ac62a546ef8a8114da35dc534859b007a01ec4e58e091542212c29a861314fa09c60c882bd1b52262c4c8899311d224d44b188a1044a089c78284a70c7218dc20484071fae0a4c13884e50a1538266b18a9501160224034806b1946382453e887b189a1ebc3d6871b0ef538265568027152220d418a8a6d1ac62a546ef8a8114d200f4034806700d6064487d88c9123a3d0c7048dfea1f7009c5488d63152a377c540859b00a2043c04e8556a1f321ec75948958366075a1c9c895072543de0fb830aa1eb004c05f50f3955a01a4033806b21e31f846ff50ef8fae2ab22f4c8610bd143b650c807b139603240628bf6a1d71f7c55650e98fae2aa2873c74b0f11439617e8d030445438e7498d370175437e00a80baa1bb360440c46b18d6200f419a8191057a14d431b895f12c223a449a898d044e3c1432d8d1ea1b703bc85d50d59a6a0b7a867c26f04e610227c8c0e9013500762fa801c9e5f15e47974e798362075a389c7131149377618f869903d619dc6d6c9791ad7242c678494f929e26f24b9c73f1cf239124a6c1eb12e5222e22284948f03257431b45e38be216146038d7b1cfd009e6ee8a85004e2a046db8aa51a262aa46ef8dac804f344c5548db31a262aa486d90dd14f20e0c2f190d5129a3774542808b010e218c43c864d155a2a842f683bd1ad62a242aa85570892222c53a8a45137a270c6c189351142009c74490df05f6100c06080fd01f215cc23684a50f021282013ca7507ea01a4033805300d60154013831712a5222e6b590dd14f2436c2f18863155a0ef4043894d011619342f688791542344c554838321aa0bcc4458f1714da433c15e8f91080135ae86e8a7921b6178c4318aad077a021c4a6808b1bba2a1432685ed10f22a846898aa90706435440a89c31142438c4458a6d057a3ae42008a71219e35ac534488b8bc60d34740888aa1c7437453c90db0bc6218c55683bd010e25340458ddd150a19342f68d131552435440a89bd1b0601ac033855f0c4a3e9c034815f14ea0fd402980551ad6009c6968a68a1c33e8c4de50df9a262aa4035806900ce37745428a691ad6057a86ec06900ce01ac3f48dfe9b6f344c6db50db8bc629f46898aa910fa36ca86cc0130271435e01e8d6ea1ab20bc2f142bb869e1f4a15ac2b50575434e304864c8bd3022c044875f0bd1434635e87cea19f02240428315066a0cb45368a710f722a540e886d70489032e06585fb0ac943360e582ee9117222c54a4e0b8d6e23ae01e833511d527a622489e89bbb344c6b94dcb871e10025f5c6c117d5372615e84089b8b35b45424d758f86254a696c3c1180d33a617680951c4d32e60c3863298a7) (q (ReplayFast.packedGroup 6 0x30a479f5105963607ac5d55103857a0894474891d0bd144061e082fa998b1d1434e8cc4a1ff193c32984f10a8d43f643c8d20a163009c85850fb804e3fb4176800721e70a0c877c159076543b6143828505e13cf601380111e792a46013830f0d162a4434450eba1d621144238baea1d72ec44258bd4a1d321144248b54a1bb15c484cc09501d942361548208a103009c2e985d700b941f63df8b82a0bf16046a9505390323fa66c086769fb31d1486e8d549f9b21041e088189f8f42345ed4f698f762be27adc02708c23cd4333866b143a13e4142805c9e930d7c3e88e8110e236da7a1c977115e16042f88d529e8317c46eb4f3f83d61a9433c4e5386be21ec7294f2988ee16244e58df39be615a210ac519088a133a0f8c215051a07c261fc6cd187d3c9607483129e2f07146824f0980e601dc2498edf802a03ba61bc177186d3a960a781a29c0f1c0c5824dfd8d761a226f8c6bf0d11377e0a7864c9b8b12142b74dc18e9e2c126dbcb010f722c2a668c18119a136ce6a28cfe9b47181c30589528bb7009c3d387a5059615042ed83a7100d367e073806c9b2b0f1c1804d7d81b201b26b9c5470c9535b60cd864e9ac726343c24d41877a2bd266ac1fb19a934b60c48e849a27081c3444d018a3e064a668c60112a5329618b8d1899031f0459b4c67862e0cac5694c3d95ea2bcc1c1907c986f026409c4bf395ea2bc45588af3155b0c841dd8a709553009c0068fc6954b1f0c5814aa1960e4204581495792ae2e6254ec0e10ae12a660fd830a952f02941969052952b009c0078011001a267a548c17d08c92a36154816094db03ac2b84161804e05821fec58907f91dce1908d2c8ee31af45364613907e184a2f2c77100ee1dca2f0c5e100b217921fec31f07f92a260188ede950b1a84546446f8e7a11ba540c5891fd129f64218f6894f3210c79f4a75909e3d0a538c84f1e8129b67a58f289403280454b45e9909a17a22f7c5810bdd27de39489f694d3214c7ec4a1990863d6a228c43f08a1272e34e8ff893531d3c40948dd8ec642620b5c08302d5224e1508f2491171464445426183660982415c0991f991d26013800f001a00444924747804e003c006801113511c5e61e84e489cf026482f44e5804e0034008800f140d06ee57581ff178d064e0138d4082c3003c784414597062f7c7978b9481ff0d3c70e406b867a0f6c1854069878e0be2033c46d0cf1009e0138d131551009e6d9806900ce01ac8658d63152a009c5408ddf1bf9033e1ad8e1c81430d0c70e40538026072c7134051919223a408688fd0445009e6898aa90f7a29c47038db7154a358c54a805301421b3c33481cb00a2009c22d8c2311b902261e081eb2105021e3fe8886810b21c43e6405380d2019c0358aa11a022a7402990cb155101566408f0480a71c0c0dd40279ac62a5401386670142014c02a80891a261ce203dc03d066a089a013c085154a021c5448d63152a1af454c86910d9e2a8436b8a6d21e611dc0138a910a6a160450c807b139620fc2f8874517fa25744c38933028a18dc3c48783094e127c15982bd0572139c01e8217111a19ec0c98c0d02c226fc40c4085810e2a243488d63152a021436086bb154203fc54e87df019e2ab207fca6d00d2019c03581e1004e2a444288a890b0203fc3818aa909ca266463890ef0c2717c46b240ff804e2a4442881bb155203fc4c5899d09cb1f243da8315066e0cec5428a7d14d20e947f640ff804e2a4470490ee810b021c54487c70d22126c6b18a951532139455086e70c2602146148ff9153a19b4044cd63152a1bfc39090ea810b009c54888510a6a2a2423b8581011202144cc89330f921ed42538315150a1edc11e8a7103be2fcc7f580ff14d1184e27287c709361b9c6b18a9500d2019c03581d103c113960438a89153211dc0138a910b021a446b18a950da629b42728a75064e184c55687170f92211c874471783d633444d044e58d22021c5448a99004e2a442c084771ac62a5436980a109ca43cc309c0271522160441d85f10f9237c44cc44e594da2a246b18a9500d20c54199833714e229f433681cb0416009c548830b061e0ee41ed80c1155a20ec225c5f10ad2022e6218cfe810f358c54a808715421b3c36986bb154a29b4050808b062a0ccc19d832714e229a453a80e3089a19b40d890ba8117021c55080a11ac62a543678aa50d762a643698a6d0d2201a42258a710cda072c105808b0abe3294272855b1b3d139605b8d9e889b038c1a0830e8117358c54a80a10cda06e40138a91154a1664534803d011607ac2268a74811702840458089044623946618c2913421f2441788930f551136534803d154a009c5488599089a29f442a81911b2a26644d18c71119a04340608313077215c42f6882b1b81113601e80271522166419e830f061603041dc83db155a20ec3e489a11332268c661893718e223341118813102a0434339862b094d112e0438aa11ac62a54367861283cb004c05d40a19ac62a5437f872721d5021e2af8ca50d22358c54a90ed154a1b5c35e8555150a021c48e895f131626f46b6855f194a15545428a9914da358c54a8027152201a40f28a7508960d0c6d18d710396082c85d830b1afa0ee4175837b014229f442b8ed483cb009c548855f194a1554542858d1ac62a5429a8a1900f6) (ReplayFast.packedGroup 6 0x1fa403b8075002e1f841f983ef246e490c3678f770692016c91e85ed0c2218043f28265036e077c18487db00b21b5436b80450d9e004c34891f523c647bc91882e9017e04848e4889b0f7649165be8d9116f5226e44d8b96a4871f6c8ee5241a28248fe19e82e8a47b01d400b80130fca16bc2f2813900b20b4c25584b30a4948ee00b80130b5e04e402c82d3247312ac2b752378cc601dc00b87e50d7e081416981b700b6099291ac847176948ce3d88bdca4630ed4206812300a5472e3f4807700ea1f841f983ef2396316443891cea45f1f6c8e751cb8fb6472a916cd7f24571ee49125229a41a2f7a913cb6f172a2f446a18bc8a44b2ee45c58bb71a862d92911d1b723731ec48dc4411882a10443d55215a44248545ed5221906220ec5d94ce399c646da845c3531fd9338e7308ce30f913f1e8458fc6a43f428490445298a522f3a90ecbb90e9e2eda90dc7b5170948665ee92178f622f7a8bdd17b17b9485641a8bb0a4270b3c44287aaa42307ac6c8512786b2449a8facb6f23ea2f5a907c35905d148363dc8bc0a4171ee45dd5209977e481e3e08b0aa40b2f7c901cb950be22eca900c7b923a7474c5c551ff975617c45c651fd97b22e442f88baea3f711dc5c751f997962d445d58b8d15ca2f0c562861323ef3b0489451f597be2e545e88bb317923d0c4e551f3972247c65ec8bc5179a47ac3a78df491372ed45b88b85179616d444d51ef97b22f146c88bcca3db2dbc5eb8b9517a22f242378acca3d72f1423b8b6aa3d32ee46c88bb6a3cf2f048f2c7c11619478e8f08bd9106a2eba8f0c83310962ed28efcbd9106e2d528eed1c323b71ec43dd8b80a3b32f6c3db8b0aa3af2e4c2f88bb0a377070c8dd51d58e7e36fa8e9c5f11751472e8e591bca3a31ecc5c551cfa39641f683e8bbea39b21344258b4ca3971ee43dd8b78a39347248e58abb0b0a2dda8e5c5790afe2b028e4cb8916e6164455e51c78f762dca8e2cb1316462c8458f8e291635470e5ed91c18f6a2e0a8dfc7b1161143ae8758bd717b621445d951bda3722f6a8ddd1b7223b1edc88e51b98f662efa8dbcbbd0f722f6a8dacea50c9946ce3e189aea3631ee448b43f1854e0fc28d7c5470c9a13440a351ad8b9a155a1dac05900b60ed28d5c7bd161946a60928e810089469e3688d5ea34b07441a882f0a3471bd44bd89708ea307a43a88676a343182c3039171801e45c28cfc4ef09ea19528cec3d70869422e8458b57106e2f728a1c05d2282450a8cdc4f5228146660738576a32f11246ed49e9931a24dc3c189e9093d46565f280b70aae13d47168fe52327073417851918ade15c424880e1155134b66968406a31f1b04344518d90a60cdc76a46cd89121b328c5c6bf1eb546265668bd714822eca8c3c7c1122d461635c8de0a307038c1a38310a303156450e80baa2ff16c42aa514b8c761552414d17f22960f94414915f0d1d45e6247803aa29745fc1898f25229645e401b45938b2e164c55c517f87ce415a8bec0eb07b20c4a8b5c49107b20f5c8b5517b8f662f028bcc48f0d1d45de1d38806a2eb21145ec5173853a1eaa8b8c00d0022260a8b7c2c704c945b61ec8193067a0f5c554830ea2d7003c8af51698ed61da455451678ec21d8c554516596b6214c5ec51638e6e1ea28b0c33f1c8d457e2478491001a00ea4e3c011001a003c4e34d638e06358a8aec2071e3a15da06bc08f01ad341e2ce86b51a0e44a272acaa901d2080472a80368487090c120827d03b92a6619f8a98a2b7456c0ab90810179456e8ab80bd199b333402e515780b2053c8ab5159876601640a8815922af151c3264d29867600f43e48d29021523be19d803d11de1f228aac27d05a11b36366868ca2a7144c2495151859e2fa28a7d0810aad45360e582eca2971db43b78aa8a293074c856866c9a0f341c3e4514797962bbc5868ddb1781451614d82d092231d544884a858e9e2a128a1c0b305d545061d183a100b944fe2ab855502aa13dc02e513d90f6348289dc6df22730d343e95137867e42b289ad135156e0c8c559513586720ca45884fd58caa3f5432551338db6328a898c27904c944be103830aa25b0d545c587b919162e52895c7db1d2144a642b91289b231d3c6c88d1ca2530af47c4512783860ba2757c6891d5e1a2a892c87d0fa1448e12f800ea2430cf4741511f80ee341434786890d7e124a3cfc20503ee1b9a1cdc79f0c9d0e661cd839900b9314e35f871686cf0ba41b382ee8eb7204c67b875a84e709cc62941e3863e078c678511d8f662c02850c7b90f7a2c02013c027214142a601390a8a15b009c85650b3804e42ca857c027215d001e01380069fcb009c7f24f9d804e3e72398c0270e613fc60138ff09997009c6654f1d804e3c7278fc0271e3d38be0138e2e801f009c007400d804e0032008c027002138b60138e2c8e6f009c39b471d804e1c72695c0271a550e9e01383a68b9f009c2e74c1f804e307a020c0270081010e013804288cb009c232405d804e01722f0c63b0bc1446e01385cd0b92017288cc1511fd9445e19c858b0f9144561a090fb816e43ea889c7d71ef5444614282ee9e77009c0088f3aa21f147c2918d569d1b009c74686190c2e0032746c0270c32185c0078e8d132944360138e2d0e71442e01381d11fb619ac27b90aca2132f641e08b54a20f))) (q (q (ReplayFast.packedGroup 6 0x45e42b94a3980a20f5c95e8a391f6a419a51cd2bd00a24b1c2f6844924460d242ab8c59081e4b2c8de84530dbe4b1451c51bd8dc647d485091bd04560ba2965d1e322f60ee434886c90d9648a440a89bd137e25ac4c692cb03720ba490f52cb8cba4b265b28bb915c62ea47048bbaa58f0f5c95c52bd80a24af49118349253a155c4dc84431f0601c436f92c5812a42ea95ec05124461b247c1929ca56f08dc5ed46c58dc21f8402883b9257a21fc95b83f300ee0aac153929f0bda17fc36292231d26402c91490a1258537066e08b02a5872f445938b0b172a2f24566874f258339d46c2881aa57f0cf44f952bd8dc21f8402892b707e601dc155829d251e1eac43d9222a57712ac2298573012a01ba95bd2b70dc143863a790e1103549463de9250a5731844008800d14c94ade91192b590f63162956c5710ade2aa4955c0e9091600ea370c7e1245e014401483ef07d60aac153929f25564ab42ff86e1243e46f62ab8c35219202c407746e180ee4ac48de868f0dc242842298557016201ba958c4ab252d4ab603b88870c464ab495886e10dc64ace1a687d0a56312ac229857301d201ba956c88725364ab2957c7bd160d4ab63478557088200ec05891d8a55748bc02887e107de4a7c14e82ab00ee0fac1dc92a724464aa643c929b99a6487a362c6c525354a9e2f6928f0c461eac41788850aae1b6c36e86c3013a317c2b980c101c64a945e88b5917be2f245768bb3159a2dbc4d483350b3635e471852a58f724a8e59b8b4f17822b8c5d48ac3254346ec7b5405180ea014294fd22f00ee01cc4dc929d8b5e46dc2ab529ba52e1a3a94cd1f5241a499c916d22d13794a5e2208492a52b2f443a78bc8a39b47345aa884f175d4a4e90592918f722d9458e8bb9176e2e2c3748ac2a51f12cc2778544a0cf180483341d983b20a22946ca651471408e3659022a517003400c52898b1a2e22833c011001a419c79d528783d6300a942c8750f5539ee73d87bf0f6a2ef2794cf2917ba20cc5ea5281882a4a028dbc097236d4a0e5eb8b5910ae2eca940c4130ca9478e8f18bdf17ae20fc5d9527f896613bc235527d853a0aac8a0840f09de1eaa93dc1470c9949ae02c805b076500a63f48028a4d32f7c5eb884116b1226e0e382888053226c028800f0546064c0148663036d45d65b78bd117922e545eb8acd0dd22c9a813cbc515d22dac5918ac9204e2e42794c83122e91ba60668f28846f1ef45844051830205e493485ae80531f943f082a3054e01cc935889b0026112434889b90dd2014411b81b703721b9436f86db0aae1f6c93d882f0fa20b94014805721c602ec1a783eaa4f748a42f683b9102a26f44df896b131a498c5df921d17762b8c9378a250f0a0f5c938c2bd169d498e32e87b924e1489e1eb830522df221c3e846e58fb6488a11bd2630b5d0146374889b13721f8414e82ab00e649ac00b801308ce125402c805b09de04e42d7916f0dca014441787ab0dc608dc3e840518dca17b43ed829d055601cc1dc8691195e014440a89bd1afe48b491340518fb6004c2ff85570ae6014436e81c3046e1f444438f490f8249e63de8bbe80a306e43ed86910dc600a43d580b705ca21ec07680510f722cdc5db8b4f17722ea45718ac324ef26a48ddcec114f901465b78bd117922bb45ac8bb3159a26a42cd8335032200f402889bc995f1f6c91446e58fb646ec37246e985561ba42558cb28dd3226c4dc87e1054e0aac039926b002e004c1dc84490d22119c02c805b09de45bc09c81b90b5e1f6c2f68cb3092617fc2b685570dd21b0c3658029186a0b943e8882f245232bc8bdca2524e22efa657ccaf0cba2cdc5dd8b1d17722ea45b290698e7e41a2671c7b917bd1ba63ed8ce323761ba2671c29d05560ee434886c70f5600a44178885081e422c1eb8a2d19c645ea93ac25d036d49ce41991dea4e32f443808bd6a4df2b8c5db8bb9163a26a4936cd811d9d49ae44d922f0cc645bc934c7e51371499e40a881323fa1d148ff4c3d8f7a30f2932c87f0f5545be8b79261830205e42d7516f801e064c15181b691371fa444d87e122de118422e807500ee0fcc93083eea4c746dc2ab52618aae49543ed921ea4bf1f6c8ec5255a48202e40e3805ca36f052409c516f80ea1fa403b87e107e60fbc44d91b70cc6118c92087db221e45bc30886010fca4764929c6cf24b945be3f2807500ee0fcc88783ef24aa494c8b78fb524bb47d492dc7bd24b32c0c57d8aff161a2c1c57b8f43239545be373879f22de0d1418780430226155a92bcbe716da2e4c2c08bb0a4ab01d403b83f31dc23d8e7b1856ea2df1b9c3cf8345036e45bc11e52538d9e47668ec91bf8f7a46fa91ad21517ba48d45ef510f80ee01d400987e5040a06dc887826500ae04e42d785190a3a355a8dbc0750fd201dc3f083f307de005c00983b908ce016402d84e909de04e42d787e50fb617b430886010a46443c13291b724a647d437190a103ee070c0db5253882221ec3e84d59972e2f2c6ac8b70a4a32bfc41a8b0ca49f2f7c5e88d91179146de3489219242a20548db89bd1afe1ecc912524d8f822eea925c96f1c51472e5818afb160a272c57b489b802e472c331889b098e49267bb9242a48f1ec45eb523d8242048c0a780bea46f2eac59c8b51160639f45625231a20a2b8244dd1cb0cc6) (ReplayFast.packedGroup 6 0x13d47d5922f0fc215bc2e5911b0aa617041dc869108ce005c20591e3253e4a6413386cb03b2429c81141d998b24afc20c840f03b14a7e1f783eb110e01d43e8877706060d3434786e28817099c36e86c320924a7c165887b0fa234dc20581d8a53f0fbc1f5817d186a487a931d2631766210c5ac5263906e20d45a650db805248bc2e59222882b00a427a8fab245e17343f0856f0b96446c2a985c100ee01cc15582a7053a4a3c20a8015002e114c347922321b6498c37191f52142073480e526390f63eea86dc3eb034e436c37188872565436e36e87ab008a1f2c94f90da882b00a491785c109ea3eac3f0856f2236172c1dc84490d22119c25a92230db61b7c364926307d610547498d3725f110561f5829d054601cc1dc840f0836105414480f325f2071c4fd806ea5f342845d98b9517be17c49615263a3c60a7415183b907ae221c9148cd324ce0ebc85089bd05122efc4b581b924c50fce03b83f2a5eb0044974c00d152a4b3600791b093b72d045d98b2716b22f245eb89db15d94b164388e92a50b0b2c94240298fca00a293ed0b105dd404e8098916a0132ef43e08b0880531fa40144925934e267c4c189650032243449288331fa34a1c208cd811351014615e884d0e7a1c0c7e840298fb6402496280510cc600a43f0841108b61184231927d0d9e1af496683f300ee01bc4dc8547092a4a74974862310fa4a043e852e98aae02542b952cd8d7a0f5c5428fb524a64ae4956527d80a21044231845b0fc240249628663005249f41f9806f23b2365e8a08d96a4fb014420884632012198c668d1d9150b0cf400382e888231f8480480510cc600a43488cd108221b3c35e86d70daa2a1493c85ed258a0fcc1dc835505d2450422c806f203a02a490d85ff2599486e8f18a39102a26f44df8d7f131a470c8e287bb16fa2dec7678adaa3872f445938bc91d9e2bb251cca3917bd2a1696283f300ee26e42d791b7203a49e2362d1ab17bd104620891d88a0720c45428bd0882300a402890090fc2334497492c507e601dc15382ab0cc6470c20885030966117c36291410c464a041744503853a0a9c33186e706a2140c17480432282116403780a920391b1633184ab08aa29942b98095203910462f687e1258a33441f9807705564024028866307721a4436886d324fa0ba41a984110a4e4a3c2ff91c10d8a486c5e88bdf150b2e545e48a8516dd1b165b68bc715d62c945c986c51595486e418921aa38717b41dc86bb0d7e1b043478f290882124c2b68d33238648cc40a89bf131a1ec45e78b6d15d62f545d887031c114ba696283f300ee26e433185af236e42fe80e91d89ed32ce485f8ad499a340241eb87e1258a0144331802923ba1af436b86d525de4ba47b492f524a6180466892f78f7a2a5297ac34905d235c42078e9e9ed30f5c3088a9522da3da2974c6bd06921b5433185af236e0bb49748fb524a54ba695592e8a5e71ddc27252f196ba161c5b952dba5b62e12794cf2917be2f6c41c8bd69e633cc458652ef89d2110c16952ab8ae24aac2b752ed96721d1459e52eb986e16ba974caa918be15da973d241067a13a417691b70b5d308658b8c2115b94b965d78bab175a2c6c9438ae0a5c7450417750098fb64b143f083ef00520a7415180510cc6402422d846300de4b7e2ab92bd816202bc1d7828900b9489e17691d8a0134af42f692c50fc20fbc1f580510772402436786bd0daa489c96f91bd25ba477e8ef9273109a2d6a970c7bd15f54b7e669882f25ba2e0c5ef8b9517ae2dbc5e4857b1bad4b763dd92d8a5b72dc42bd8b96a5b32e145ae8b7f16e62dec96ac477198941e65e98b7117b22e5c83c8bcaa44f0a9c1f585ff244e30d493c5009a3b21f847e392bd00524b141f7829d054e0aac03b83eb00a2198c1dc869120124ac434792d506820bb4054806f08aa4702735c7b51cd54b5696283ef05560a9c03b92b10d1e188c1f585ab1f8e198c1dc869119d20c1496c91c1a5a64b548e052d989661b4422a888300de3f5496bc0ad01354b563d892d2a0133f1c1f583b90bfe113494788850f5633a418a833f20122d645d98bdb15da2b346838bd699d333a4187500987d60ee42248691060a0cfc80484ab0ae54026516857308da1ec480452bda58a1f841f78077137216bc3ed91b70aae4af2969cbdd179e2db45c98bc7135211dc968cd811a7d000600089d0a0132d5c5b68bb115d62f54565803d2252402425252cf97a61c0c5ec52cda2ea1eec965cb7d16e62c545ae8b7b15761ba45bf52c796922d145a889cb16a94b1603a89b924c14af63f083eb00a2198c1f7807705560a9c4dc85af257a005404c830f0ae24ac434791dd0daa3ddc61a92530f9613bc325437586fa0dd295ec3ef00ee26e42d792bba36e198c09c814b05de49e294fc11d060a049293ccf69237b2e0c3e18b0a9ed31ef47b44a818f762cba51cc7bb17091b8603b83e880a31fa402846c583d62a02089c9b9088601c2028c7db245e014401487e10dc21b1451c83f3214e01dc153929f022617fc958922310fa1a3c3e8835f250212cc371411380a228e41f980770c46488c2ab92bb07e601dc311855723c617b414e82a722f60ee4224869120ce1b8c62f835f0ae61f4484c8113081e3fbc11e8f49037248a440a89bd12d6197493c5067a43e43242ab90990162)) (q (ReplayFast.packedGroup 6 0x118c3318cd100e61aec36980751372480c01483130416004c186831503be1b443488fc72612495c90c924925a72cfc5f192d2a4931f244d08999181a31c49249336a61318140a3839b0c0a49ea924cd1d24912f8e1de8b5682df2ce41de8b5080171f9403a89b924061f8437280290d223ca48ee846308c2151c0b786c1092a08bc64b921917c64e1c00587b123e92f8e441937f1e5247d45f19219262634e25f1d257137a26fc4ce898d17c6471459f933b25a5480e0bf938482df1f9403a89b900521b943f091dd08c2118c33186e72406334498486150b5e32ec09b817700ba01b42bb8d330d0622040b78279036d4c262308f290d224d1492b921926124e363d8938917662e5499489990be23382983cbb117aa4c1c5c9534580ea118423185470015480e37280290fc21f948ee84610dce01d44dc84630a8e01cc3bb86630d22220c16a937f268a480c30a85af02ee15c29c5c3c11655480e9c591d724321ec490151d7a3ae2f729c5d2571e52486452489bd138626744509389167e2bac5ed8bd516ae17a459253898f621f245768327164d4d1603a934509261a0c82b534580e6355c9a28267026e039495e809aa70f2cfc99592d2a70b05dc2d7537f8c0a4dfc2d75383a6b620420b7c5af197604dc0b7805d00da10cc13a81b6a703359459e52498f622f2269ccd391bb22d049248b34a6ff05bc328537d816a155a78acf1516a91e7e2ab86551d4a0464055811106221e7c01c537b867e0ba29bcd3770dc9002e302800aa6ef11848ee51fb97862da476691fb093d4dd65d5889116c54dce5c68d69158909be3c4826f0f054dc655d8adb1da22d1a2cbc59717262e042bf8aca8b2f165c5b9858b157537265a88dc915c94dbe1c68b2a9efb2c4c58d8b170a6a3df2636c47718d94db66068f3ea6d72cc458b8b49077630829b4cb131aa62c7a7becb131efa2c7a9b3cbad18062eaa837c15520dd3a6674c8a8ea6c34d8458a53658cba1e14938d27115c532ce2728cb3140d4d8e04a8036a6c30eec5a3535f8b6a2eaa9aecb3717f62c729add35b0e8a2c8c5228b3ca6b72ce45228b1ea6b31ee4580535783ea06da9aac1c1036d4d4e0398778a6a304dc036534f839a0ba29a6c7bd15fd4d2e117833f061608ac0fb8039012a00229a4c51d13714d1e0e381b704f20bba9a2cd57140d4d0e5038cb324f61814300800ea6832cac1e08b0e913702e4058914100ba226c036533f8ae60254532533d9bba424269ccb5b169234e45a6533b87762d5a99cd1b705dd4cde5c78bad263233fa99ac30d061600dc1008aa8a6670f1c58a5331957a161c55c532f840e0c4a996c6110c2a15cc50d8aa91e9e2992995c3c716494ca65a083c7164d40ce09289fb20660482993cb4116de2f245ed8b27172a2b341e388910652303c60353258966192a991cb4117922f44593874f17f54c862d7864d02de4a7298fcb37077a2d3a98ecb41077a2d6298dc74f1bb14c6659d83bd16a506f60de8b0aa62f0b143d544698b8211a298ac3bb169d00a63f48028a6274c4c3a2873f17854c4e5e2874f17994c461aa82eaa61f180429253058ade4c142b9530d8d9e1b6c233530b88b64772984cbcf16da2f545c98bb117b64c1e39f87031b7d4c163088aa8a60721245d98bdb10aa2d62980cb9516162c9c73a8acc909321245ab884f17612126423884916994bfe0be8aa89fa32f745e78aeb178e2f547e88b24a5fb2c843818b2280531f940145269961a2c1c5818af725aa2bea924c9cf1661477e686912883b3219469b40298052168c0ec501da03a47045d788411699470641f884316a940765da8bd910ae2d6a2f5cb850f862c322e3c83d10722d52182cd451b110c0e2e3805c83b30764331802909ea0c0c00a845508b61f843ed830524861af436b85eb24f133a68ef92688bd70ee420585eb07d60d0c6b88ee11d3e20bc20ad2d90f762dbc5ca8bc917ae4b545ef4305860600a400a87db0fc2076422d84550882198c27a86910da61aec36784150b8e0c141f592790bd740748a080bd06a60ba2182c415002e412493c83b90bd641342bb830519d117ae9208fc7238110562f591d90817055c0ac82ee86070764331802909ea49242e084610aa6172c3f0841506061af420583eb07e6407424a856f24a5102e35e91e308c2198c1dc840b24a615bc23692fb16de2f245eb8cc517bd4bee8d587bd217f2c1c5818cc515ed102e542840a87e701d41f943038b96154c3318303217e0faa181c5cb0aa6198c8ec911b05da169c1778303060a026c13c81b725f6265220ac7e1005249242e5855303b2198c34886bb0d9e476420a901d07d510562e591d909ea2a142e085cb246a11842a983b9082a15bc96991d925f7446c2e582ed05de0c0c1828279036e169c3d8809b133d105624a80750a26105297cd1a523b14afe59880cd15694ace5e88b6f172a2f244e58bd6a34b45048d2524983b2198c01484f52491165e2cb857d15794a7e5bf8b7710ae2d1a683c3391a0d214e42990e9a1d22f544268b5690a72d645ed885317ad4a661a082ec83b31f940ec517386fa276a1c2c38507062bd20ecc0290b46076286dd0a123e9429e8a082f0882b0fbc44282ab22e507663f08029245e172c2a985c109ea436c0ec86db243e102c1aa914105d5102e1f5888719a5076686d84150052) (ReplayFast.packedGroup 6 0x2cda374cb2d16721ba459e50eb96d24a1c56c506585aa0a22374cb31156a2c3c3748b3a9fd32d441dd8b1e9d872d046d9c7bd15e533b68e6928299673b0c5af928916e5281e8b98b58930b4d7c5e446e585de0ba41ad80bc80171f6c005423783d63fa45fd400b801613d4372866319da1aec35f86c10056154c88d85c10fc2261496a8b6d17aa2ec429a8bdd167e2f6c87585b116ae0ef4503823705de0bb413c87e525f232ca503cbb124ae2e4c6d99064930b1f843728ced00161afc015855309ea198c014898525c647624c2d1d90b82446c35f86bb0b622614177827f04f2168c2b8856f0d0619fc24882ad268e281c07384e4930b43ac90c87b1172a2f5c5d98b6f16b24c742f88db313094b5697192b699db002c37287e119da48d479485c10da200aa676c7e1001613d437286630d2233b436886d30056154c88d85c125aa2cfc5e38bdd15d647649718b57077a4b7c17782ed04f24be459281eb1c36241c60687e51a3a2f3a97cc5a30ae203a418381b713294b7e5d88b6d17ba495c5c991d719fe310c6a952d58b82476490c87b125c62f245768bb316de2d6498e8599066e1f244cc8c71135246963f28bd099db1f8400584f50dca198c96a8b3f17b62f1c5ee8bd50e8a4ddc01586e70aa617045d891d9234a00245ab8e4105da33b41c189c3062a2b2c4508a78a5ab1f8400584f50dca198c9bb802b0dce154c2e092f923b248643d8800917922f5c5ac8bb316de4c7459385990646274a95ec7451bb14a3e70d936d120d386e0f58e1aa4930e149b78af280171f6c00552139d8237620cac1a9007a0652636cf6b1e2a2042133cb0d15e63dac57a400b8fc21b9434887e50016099c36886bb0da631b48ee9213192648d490c91af2426324c91a921924771ec4913d1c31b024c8a909d21924262cfc5e78b6d15d62f1c5928b9308ee1d3c1e38e0506320c945849217a1922b2a909d21923b21ec48648bc917a21d3c99351af967e2f3c5758bc7164a1d3c887cecf1b022fea636d1d90fc21b943f2800b18da198c13386bb0da64774649923508c61a449209219221e2cfc5e78aeb17b62f1c5d88b570e9e37644de89c31afe228468e8a7d03be1134565510f8d221f843f286e504ce1b443698c6d0cc6002c8ee8c9308c6490490c9235219228b488787c90f622d6419b8aeca21f118c33192410da61aec4d08999134a303463888a11fa2443c8d78b3917922b945a88a7d158946be348911f8e9e34fc408911788da17b42b7510f97562cd498d8b4c9fa32cec5e88bad16a62b9c53e8ac69f5f3b4c6b84c6d8fc21b9413387e523ba1a4433186d10d76118c63691d89cc30c2c08a831298db49047e3921925a643243d88b5917922e545b78bd1159a445c3a78c6c8f3f4cc47e1858b16bd152e40a93190e9e05ba133c00b0fca1f84372826726ee152c8ee879f23b1328628f84948f3f1e7c231866318e6324c3cf8f290cc61a4490c8ca1167e2f3c5b68bdb17aa2c945d885350e7e443a650c4631b2e324c8648a2d1cc203b43e4899918e232845264c938bfe4a744dc85190add1e7e79486630d22220c7d786c124324764989879f19263f4459f8bcf16da2f6c5ea8b25176214d4887c7031c713f468649135145a1f22649d31319251e7e7d380b70f3d3ebe4418f290d2232cc90b91d921920dac89a879f145a1f244cc8c71149217b486e82ec9e3f1ef45814cd18e061e12649c9a11332263463893231c82204c9c591c48a974ddc794869123ba3c7c2a54c73a282324a2a5d3770d22152c6398bcf16da2f6c9838bdc98e7486492b8f292719152e9bb86e708c6152c79486630d2231cc59f8bcf17b62f745ea8b250f7a1cfc3818b091c72365c6688527132a180400789b9256234149a14c739e5248648ec87b119a22e545b785ed0b0e2934639938899a3118c6cb9141253a33448d785110c9a10a41744a4d949a4e0459d454ba6ee3ca4348854b1e3f1b0490c93870f6237a65eb8bc9172a2dbc99492d499a3192c7d7929c8a97152c659cf29167e2f3c5758bdb17ba2f545ab8b250e7e376476085e88a973ca490b87b116822f5c5ac8b9515da2dbc5e8873f1bb20cdc2c38de913790d9e59f932b1fa1099e00587e50fc21b94014826726ee152c1b386e68f3f3e9c2ff85ad9d4a193a2a5c6630052152c0748037221e26e49798d05196615b494e923a8a974cbc78f831284cf00a41b382668a4b2cec68e8b3886cf4d2c8ec42678dca198c8ee846319a21b9401486630fc21f94005937923ba118c37383670a96099c292910f0b574d8c2ab45259372188c97985af040e447c04cc099006d099e71e932f05aa4bcc133807106264af43418681013616b42d5852486cf1f8437280290cc61f94005937923ba118c37383670f3e1804887807126c602642d793490a321a3c18392269c0f381c583479f910647742a3879e86cf1b9401486630fc21f94005937923ba118c3738e3d265e0b54979826725be01c2107cc491321002e3f287e10dca1a4403a89b92406002c36886bb0da6125464b91dd2492083c1b3923524ae48649c6938686cf181443f8d6c841f01cc372800b0da61aec3f087e500ea26e490186d1092a325c33191dd24921dec10785af0c0a4a3c90988850f5609fc1b3420f80e6083c09b806d036e44c41b3c36723b13c867908b42a493))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1aa84690052155c86480b900ba0ba413b827d085a226c0d2488b812e487c3f084690016025c8f186df110e334c25591bb20ca222c64951bb97922efc5eb8aed16b22c9c853c7451bb9324e8f184ab192641968f18887138a4a92649d1ff24ae45ca445c5ed247112ae7d98bde88d3002c6f480970fc200a4224869108d212ac36486c30d963e0c23384ef2642324c30092b11116487a4b5c47f225d222e7d387e52642180430292f30bda45ec44580b120164d0c0378ce90e7634140dc9229149226f44df896b131a19749b28bba8957002c6f48fa7012e11a4255930d10f2016427786550fa2046496a8fd48957002c6f48fa7012e11a42558f8308ce1b8c27793210c021814974921f0162402c037926b224d12ae04b921f0016402c0058de91f4e02c405c809708d2432436f84b309561f84014869119d23f543e592290fca179498992e7261e4c842f6860510224cd47bec9bd244e35fc7b487b913b537a604b91ce9a834ca496149db963a0f1c937488b80b60d0c7e9900b1cf249ac17440978fb6025a215cad31d722c421c2d3131c8226f44e188a1032e2f145728b5113ce2c7a0cbc9351afe4b948fd8d3f1a3a065c8f58b90832f35fc49a8f7d21d607ac23b8adc812f002c36a86d7008a1af436786630fc21124348809708c60e142a9911b0b82478c44589db1a821b146f48d1120ca0d84749812502421094215819701ba0a24532825304b64c14989846d19e534465a08bc917ae2bb45858b27265207ac3a28bfb06323442832cdb31f1f1ef45838b0315a22ac457881eb0e8a3d0619283c71a222fea6f4d1e30d8a37a497087bd1e822bdc2c08afe9a831b3c2e086d50dae1af434887e50b46494c770856f08da1b149898cf317662f245b78bd715da2b3433a85350b3625dc6248f0499e71ef457b8b0716062bfc5828cf31c5129863de8b4093b7170436791e30daa1af43f285a324a615bc23686c513b62f245b78bd7263a33124edcdb325f61ef46a0488b8d22222c1aa90a6911717048f1888719a627143e883150fca125c17785a306f615bc2b889db08da03047d993130dd22b5459c8b2b161e07ac1e08e348dd34c4c72089bd137e360c4c68eb12389125e8f18a6123e90e1604b846300161b5436b86bd0d9e1f8401486910dd20e143f2855720ca125c44589251926478c8dd80b525be17b436293131f1e489a8ddcf4d24f616ba649c5ff2641125e2ab809d0daa1b5c35e86cf0d22494c43e8fb71e9a125c8dd85ed204e324c41991749927125c9898c93244d46ee2d7864b0a2226e2832c6d50d7a3ed41a49253061a286c769888b01d63d342d7861126693d0697087bd15ee2c1c5818f4115fd409e5b58b91160e2b242c49026892f125c5cb4f8fa35620444de8d7f0f7a2c0c730cad11b162bc2649d2e1092e20444de87bd15ee3e8c581449797962bbc5b88b0d16522b3c0f5803d063203342c49028870b1ba400586d70d7a1b3c3f0869119d21f9424b83851543489c5ef43859b661ef41c28b0716062b4457a8e9715e1125e00587e10d9e1af436b80970dd233a433186d508c61f941d780290aae39847a684971926221c3e88315111616bc2f68aa116822f5c5768bdf16b22c2c7cf8ec11f1d2a866d987bd161a2b4457a8aff15622a848dd88109117222c2d4856e992734cc0758c92892f1b3c35e85e50daa494c24b92ee9cc302d4055834f1cc2017401c8f4f036a4192977c55708c61b543678f4d25ce24942d7930f0c0a3a9432a87cb061a025499a52e7937216a403a851123691ba604b84630016198c3748f7786aa450417446e9812e002c36a86bd0d9e198c3f080291eee4b9c3f286d50d7a155c86480b90dd24b2e96f927b8c2a184484c84950ae51ba636786d508c6249486486bd19d21b5c34886e9259524962a380750a2a4a72374c4630aae02e402e80b121921af43678ce90daa1b5c331869124f63f542f687cb22ea1ba41748fb314b229541bd8279262624944df81b7131a077c8f792eb1b221c0c5728d6716a14bae5a98b2117863a5c57352e78052002c3f086630d9e1af436a80971eee1b5c348888b0fca26e403a851b0a2215bc6748557219202e40d1864d2597221c8fa87d1062a29867d993131a7226f44df89c31b0635fc4c688a126d64b947b491c51fa229646038a609f672d0c5e58bd915de2d6c7ee8b289eef33241a182ed016e02c43f28cd3110e3ddc9018c9301dd3dde3f285a9111626e42b78fb2812f002c33187e100523ddc3f2809724f147b643e87d10c960d842f691ec88ff1f2c1a78fd4812f13bc02c86d525de00ac36b86bd0d9e198c32b869125960d5417482ed08fe402c8f18a39244e025c96f85ed149a486c4de89bf1afe26347b483c723894b7e9758570812f402c8f18a39244e011496f80bd012e16bc2f68a4d24361ba44df83c7131a471223fc3551f5e11fc6b852cb80b21a44674926b0dca0bbc17480a9012e0c543e583431faa16bc51c85ed244e29244de89bf138635fc4c688a125ca3da48e28fd114c229d47788ecf15ad47b68f692cb10662dac5c8857b23e54b7e1aa89c5084a03cc901812288ff332423f80c125ce402c2f691e3147247d465991f3238e253c7cf52d586aa487a640cc8115e54a265db87c116054a0e3dc8bb6a4af482c3dc8ae3169e3f7458e51738f72) (q (ReplayFast.packedGroup 6 0x15bc22b839b0a4a1b2c86d8359027204bc02e81cd18e645ba09cc139236e41cc02b906a8a4b1b8c94e807500e6480c3bb930520450e6e492864c832f1b3c8e786c30dba1b3c22187e1002e1fa42d78015028e1104348856f08ae0e6c0cb92290a4a01cc901820b0626324a292c6cf0b5e04e48db907300ae41ac90f41978dba1b3c43d8e931efa3d342ab41118fc21fa43c885ed24ea1f949858029032e01dc03981110a4a188c8e786910cc6115435e86d708b249e47bb87a106863eba3d0ca3923c629344de8d7f1ed2296490d45258222473c2ff8111032e01dc2f680150d22198c22a86bd08b241e42a38525105e33a462c91ec8a4b01dc2a386d7008a17fc2f686910d7a41e403992f9137a270c6bf88a125661e84837927912d63f4c0ef8525077a4b724b5c6911ed229641c1896b0f96190c713496b8caa27140c18a2908051e867bb927885870d541744111832e01cc03b8441002e005422d845308ae1e8431185570ae625ac16188870222450490f42c38fa23ffc1a680ec822301cc1af8cd505860444076496b80e61b8c83382071fa6487a3d0c19700ee114c22b854708b601cc2f686910bfe155c3d0882f10fa48a44b586cb21c2487c8648a99252525ae914917b0bda1b8c338921f017235044b589c3114242545e88aed263a2d645df897317ad42563dc8b3715c62eec77885e916391e868718654832f17b484a92c70f4248b40cb91cea45b184430a8010832f005c36b86bd041611548f181971fa6494a3d0d09523c617b42208443002e0054348845b08a6115c3d092a724524d1436591f5245a4be29a2c887258e1b8c8118e9f146a4c16664921ea54f1e84953805d260a1b2c86d81cd18e54c163d092c70dc6408c1a4830d23d6432490f52a7a58e4a9c81190db0dc60d4474152c78a461dda953c349061a4df48f550958c021814008506fa58e2d4a4c2c7b916c9065e2208017204628e497c89bd1382258c8e786911afe4b9422484551966065c5e28eb516f626146c44d41a5f225ac99647918fb61fa49a2930b0d9e49d43f280290f22473c3f093490882005c00a84570dba1b3c7be87e1105e31643678d4123cd3df68a08355212a075c1744d41905e1b0c36785ed0aae1f441b0906f058a35043d0c61526091e4698586cf239e4c2c0149275002e110c3f293450fd24d9436186dd0d9e17b434887e124523df490f8cd31fa633243c887a10416480c03b92a7263e1ee498e4f7da4523df452453658d9e4d2e43d934aa6bf2f7c1aa91aaa6974b543e85349a4c62f7c5da884f16b54d163ed92750c0a1f94014930b0bfe1b3c2f687e9268a473c3f086c30d9e21e436d80150d22155c87186550f4641bc91490e1106e4d1e3dc8b4ea1c32f445b78bc9172a4c74870534590f218143678015268a473c871c0150aae1f440a790e30232068a9a2c5ff0d9e17b48e787e110f21b3c2ab86550f4641bc91486c30dba1b6c36786910a9626f46bf92250f72487c6699226a0df41bc871534390221d3c98d5339a2824c5417782e9025e0d4c05e5331867e0baa98ad07326710e6e1cd864ca6171f6c98545038a062f3c5e38b6d17022e4c3a79330a2cb4c5459b454b8a9620422e3c5c717ba2f544208b568b8f171c8b2533ba6762f745ab884317614cee99d883d10762d3299dcbb510aa2d6a998c4770af637d2996c81526363594884532b964a0f045ab530ba4ea4c2c9114bef97de0c8c1938ad6a64f145429187aaa6372d4c6258b20a62f2bfc987c7c117514b6e58387c316fd41e696d9078a6132f0c5e98b69171e2eb498993079e86224297dc6cf243d231e4638932a5f34c4c40852f38ece21a498b52ef96420f045a952e98a3e148c34752e791164b2e101800ea59309640db52c38f822c12958cbc510662f2a0dec1bd15d94a965eb873f17bd44268848b22a54721fc325529196a20f0458f527ba6d22c5a93ac7e9001549be58e8b4f078249ba92bcb4f0e122d4a91cc00f0402222a713c0f31c4d47ee3dd8b7aa0d328e498992d910261eec4de8d7f256537a658a87bb164d222e93a800e80171f6c0054469a63e49ba005c0970fc2002c0148de908d2222c90f86c91f06119c02c84f50d861b2c224869123c6155c86480b10fca45ec83492df0c2a184453285ed25e6080c7e980ed0ae611b49148a4d137a47ec49a8b6f17ae2bb45668bb30a6a00f425151fb937e26343dc92c8a3ab38245dc50698aae1f948bd80b12192478c91491eb199247545a08b6f17ae2c9c5e89069176547563dc8ba917762d945c591d5177147ae90180eea25b45ec8f1888719a644b45df8bd715da2d64994897317a144b68f187b917522e2c2f892a2911711a40058de9012e1f84014888b225a487a6a0d0a11a81187e03b861ea25b1b6c98686dd1c1a13d402d80591f0649ac7f78557016244b496f86150c2212542b980ed06864cb2896c7e50d2244b466992291927498c649512d8fca1a4441787cb24520ba473c8fd319273df469c933714921d3c8ff488b88d2002c6f480970fc200a44458c93243d0446088842ca0cb1ee45c54c939f06119c02c84f50dc60d648b786e30aae43243f2934b259648a48fa920b225a4a442f8889b8f722ea2445c097243e222c6f4845d00161b7c04b8355228227ec44d855322360bc40e390129137222c6f4845d2282) (ReplayFast.packedGroup 6 0x2cb21f4c07500ee1d941f4882ca68b2b8c5a78e1b16394ce601e82bea62b067c3284e9580ae3a52982c0dd006d4b4e4de8d830ee5248e49189a8a57b36044e6427f850609fc11e52a39dc2113476986110c2a064a876d0ed2235497e5d9859d159947ae6f2911aa3372f94864919b211547768a0842ca35f2f5c5ac92bd168144de0a7815105d544b63dc8b949e170604785504d92160bfa4cbc011132d3cf65af85f116c53976041807d150e11dc25349459c4e25126f2c39d269d25165f28a2c86bb0d740d0843682231f6c0884539928a14e26e5c75708f619d231ac3e307c2170a29ccbf50a72062431a4d3b981a34ea4cac07f0102101a44ac00d1e79140e060810888d70cf4242848122da286c99a437583d21d6433b4367806600c433c42b7856e372a180c2771129051e43988068223488c3ed81112431047e060810c82231f6c3f487e500161a4408892351e523f1c36986d123b20c0408f9315067a450c18181471d060dd439b805d1c5e13ec0e5846a828f0c0c41781470a0617b495143018da6002c348883106020cf498a91430606477474183750e6e017471784fb039613244cf41118fb61fa43f2800b0d2239745e38bdb179e2cfc3a7899517aa044436c8aeb06ce1ef4584889916ae0cf48a1930523b9358e3a789b1135635fc6388de50ced22666ec82bd045f358c4df41118fb639745ed87e5179e26545ea87030fd2002c34886e7256e44b40e8866d02220cfc9bd8009261644dc8a183a3004e13b42d78c37236e0f64117411196da2f1c5e7874f167e296c5069387164a2fec71c89bd137614ac2988d7f12f6044433b88990dea1bcc236847103be091c25f84c10aee06dc2238941006e023400249958fd239743ed87e500161a4436986d115d646bc8ec925f067a450c9218e8322360dd42ad805d1c5e02dc0e590bb132a30dc2648ea90b5e15b48f5414786060cf482685ff00a6194485d819f01d201744ca84c9028d497e5e387e5179e1d3c3f48b3f0fb62f6c5ab92d31bb226f44e18d7f1142044433b846d03be11345658a7d176248ee2ff856ea35f46bc5ed4e5d8fb6002c72e923b24be0d440e891430cda0ba4013855523b9164e2c98abb0b3e2d7291dce5d0fb61fa43f2800b0d224764735923b067a4cae8a19304a62b21fc19e85410f4614f48a0916d085d491e8b6830ca287016c8a44e5d8fb61fa43f2800b0d22497c8a19313248e1b640e8866d0dfe4c2c72e89bd137e35fc4ce898d0f622f245e88b5917ae2dbc5938d9d0f060c8c24e87c8a61744dc935937aa48f1f6c3f4800b0dce491c73587b11f1a2f9498e8b5915da2ecc6838acca287497c3ed800b261619b439591430e6d4c2e3ed81d31cd64c1688d855486eb02c42ad4165979a2eb4766878281230dd465281650122302a96ecb3d17f62c8a72ece411cb94aee4bf89bea55f198439190ac85e302cc1785143a3ba3a5605c914288d3040c4a3846882d305a40b1810c88d3129425384e10a750c065768bc908d22c9c9948979064e07ac74a411f967e2bac5e78bc7164a3b3c0f583c712f2242c17c8301062a0c940608acb0342047c8ee52a78b8243228d7c7b1235d002e32f800a913b0f1c44e5293902a20448848745252149fe9898812a25b17b47948bd517ba2f3c6b289bd137e35fc4c6912ca4eb30346015245a6562f7290dcb6f08ee2e528f6c7650f5547561f183e1001d36b60f58dad1d9d450e88d855aa25b2f1c5b68bd517b62f3c4e58e29172617fc5d8507997a236745eb4f3b86a6450a2e1c00d1e750c0e2e183029c4f17042aa46e58f921ec4576833b159911ae264899488d320c48e144159f760172088cbc71a7e2f3a014c02909ea0444005930b0d7a1b2436186cb08d63eac23385530b9617042b78017082a487c1aa89f2882b1f843f487e52452487c44389c52259002e3ed800a812f11a45e0400b8016473c3ed87e120f200a427a800b1c4e1fa404b84550882005433181110ade475420a927922821b928eac40b24f11056674841514724c743dd8b47077a2cba871c17121fd41e63ed9078a1c329647904e5d96762d0c59c8b2b1cba2c3a7dfcfbf00b9436e56e8b8d1b162c5a84acb770a6a2d72323c647086541e600591dc9f5f2b6c0f58b149efb1ef4582400b8fc2002a649d18712a5002e7d780290b82172c88d8553022213d46498f7d1f5615bc3f287e90016114c37190db06b207341764c939f5e00a42e085cb0aa6044427a86910d9e1b749868fab002e15bc3f287e9269648a490f89f30686324a839c709169d419e01d80370ae93ebe01485cb24463df622d927488d71af4364846a9eef1f0c57f4e278d9e1b6c2354df397962bbc5e98b5b16522d0c9438c0f1c35350656d8b7b162a07ac9224c9795d22f1459181eb23dd31ce9058bd692d72b8c5b291d517511e869578bd68f232e2c3e08afa8a4b224423b8df2896737ac57c87bf16010e1621987cb0859065e44d8bb282732cb456c8b671626386c5a241118b4600a60149275002a110c98587e50fb604442d787e90fc2065c09c84b3239e478c2208443002a1124348866308aa1af436b845924f228e498a9339025e480c3728c9719920dec8fa8cb3070a2a02259c7e90b5e051c32684b309de151c93f8075257504e60cb84430fc2005c3f485af002a051c220845b08a6))) (q (q (ReplayFast.packedGroup 6 0x1c8e787e124f21eec4e4934916ee2cbc9b092d127870d0c88553c1956e0eec5595361a6c22c545a38abb06422ddc5b98b47162a2aec53893bf9a1a346a759c87d1d654ef61a187ce9a370c8468d53bb99d212aa9dcc6530c96054c9dbc17103453fae0f58feaa76b0c5c18d8ab6a75b39245bc5353a6a62cba9c7c28300b94d761b187d294b32bbc7588ad28a0b064452c891d12be26f453c84070a0a18e48088e4106fe0e04148852f114d4d4e5c18b8526c22b6c55d8b4726da343453e52d197062e1456d8b7315764b445a3532b8d4a2b8a984cbab10ae2d42959c7c1169d4ac657a885715fd452658087011609429e5808ad11c8a2bd27d9c7bf122d001e3ed80069c3f03a485d4bfd97fa261c3c44c21970a2ddc4218b4692e71c044b9479997522ed45708b1b214e2d32003c7e1000e2f2478f8e1f2736001c610800b1c4e2eac765879917924ac45e58b39178a1a443f28bc326261c0c71c8b1f0aaa0d0c2e491492235249649293209c3f001c9d04c21800e2a168fd8bc8800f1f840034a81a1b6303c6104a0786320cc455949d793ae420a2d2caa9001a48f2003d39b0b4a1b5c36a800b000e1e643488a81140e389c2b8856f23c6156423687e5012a46047708aa123564c4c6794a81a736169436a800b000e281c71387e524a5281e003927893f700a42aa409187760242374ca0716811696003921e892f2f5c3a28bde89032eec3a28bc0812f01d49a940078fc22a04003800b0aaa1a444fd939b000e1b5c3cc8a810016389c8f187e515421b5488d81d3228619b418a835506b61bfc7d98497262615c42b7926d018211b470f86e91b3a25bc9c740078fc24e6c04b835915021e643f287350052389c2aa87d10b92446c0038886812f1f84540939b0f321b8c4fd86910fca1cd40148e270aaa15648f180b1012e0d548f18aa10b92025c8a0911b0b4a0ba40e39013088e11b42408a85255619d460689bf0f724d745e04097a452025c3dc91baa5574c4c39e8bd2950b47f464b49fb95024e6c1a189fb00164caa4fdd39b15021e643f083430fca1cd40148e27150a44ec5f285550ab2334c4fd85c9110e495485d928b01de11ac2b7528b80e60f648acc20b1fa52a163f287350052389c371855519a6172488d8887039a2a12540c7e1150141a63dd8fdd9fba2cba79cc00f25152a069cd91cf0dae1e6434887e515022f7c79c922723c6402c6744f3995022f7c3cc8bd70e8a4e6c8e786d715da1b545b78b8320d21a441a18ee1275a2b3402981d3007a165485d80e922b22ecc29a92b2950341a43f2939b239e1b5c36a87990d223ce451c93131502402c2b78ce908da49b470f87031b3a30346bf89bf131639049c74e1f9c3e2cea540d1e3262649b49558a810e064c4c3dd8b15212a38e2955c7bb16f949b65e68ae9164649b496e4f39a73641a48e786d70daa1e641a18ee1275a014c0e990bb01d2456479c8a38a2b33b841a1900b255645648ad82ea9e734e6c8e786d5276e1a443cc939b239e1b5436b87e520d24c4c9cf82f30abe1eec5bb8adb1e72425401e859b25673f9c236856e9fcf3f9c33a50698fca4e6c8e786d70daa1e64348906917ae2e0c5ca8b6f17be2f4495991f50af611dc4bb88af0ace0304984900b26dd4c261a193b3217620bc74f8052a0d31f949cd91cf0daa1e643488a3923e24e7c41987bb20d22cbc1de900b168d47c651c91f126124ed49dbc7bb16b94ed638193130f762ddc6df8b72a76730d466481df0772104460151f199662e448fe91f0a5b31eec99992d8a76335fc4488b72a75b0d0c9d653afa6c627ca9cfc7bb16fd4d9600693649fbb2dfc56d8b151fba2d1a051c1b9014540664bc8325019a40623ccc7e50f314cd66868e1aa5a317c49505033816e0d6c819529b8f822bca826ce37019a0c948268954987311dc61c49dba2da4cd23ccd39b0d9e4e849cd879910f620bc3f086db0d22276c5a08bdf17a22dbc94a8b591bb226f46bf8d3f112211b42b78b9493b71e649cd887b105e1f8436786db0d22276c9064df58322043a4edcdf50f722d944ed8477171537d62b7846d0f72276e5dc92d1273d1e669cd86cf27421e643f0939b0d9e1b6c34889db16822f7c5e88b6f17664a5494d9205172a11dc2c08df4a5372f7c2b8856f0fa2030423683151a7e25e44858eb125362c9a4edc69127361b3c36e87e10f321ee45e08b37175220d494d89daa75b3b846b8539f97724c7c4d4453b89b214ea3ccd39f0b82192c2aa879900514eae24a817d275300540765333a6662cba9d3cb970e9e2e3a9d2cdc11619487690e8bc0a7472df43a78b84a7432edc3dc8bc8a6df2d045b78aed16b24dbc593539fa7361b3c8e7539d968e2d7458a936f15b54e6e3f08110a73321545a84007800e4d3a9cbc319161139361c18d671c9a1fda9cac0cd27270c9417e43dd87ba0f7c2e1539183a619b29c7cb39167a2cec39e8b3d15aa359c595538d978a4e265aa8b231c362ba29c3cbc316a62c8470d8ae6a70b2eb40c88ac69ff32ce459e8b2d16763fe4598400983a200229c0cb8d0e7a2e42370c0750dc1387e70f92eaa6ff148428e844700e11dd603a80730ee94df619e830aa6f305cc0be81229feb00340078ff5122d4dde33c8977115e354a9b7c477251d4db67d782f916294d960078011122d4d2e59c8b311aa6) (ReplayFast.packedGroup 6 0x37a45ac8b6f0daa4f3a7eecb831fba471e36b8c7e8933373c30088790d9e4ef424c939d279a4f1a24cc8790a861f5485484989c4b373c3018a3898171b6488540d183a24f4c0a2408b811603443ed8bda828b0914120829b0421034e0c883211a36222483140d1a3b6022e045941128261f6ca0287db0fc250548f18dcf0bda03440698bb317be2f5c24b8811137a30b46bf81450182332461a83b903be3f6433b8bbf0d3e47d49eb8aec81a71eec3ed93ad23e24f6a068c7db0fc250548f18dcf0bda471c5ca8b83176628445538bdf17ae125c59393290af2204461c847b137a2dbc6168d7f028a35a42b180d301a22b3423c8c0b1c4a19dc34f8aeca38f471c3f094150fb6473c3dd87db23c62ddc5c28b7f162a4f6c4ac86d5137a4ec45ae5405a80a2cbaa0ac7db282950663dd8b94a82f35fc86d54159dce473aa09c7db24f1390e0948e42a3eb4ef48f8c6910daa1f948f891f48117022ca08cb7b0fb61eec5e4408b8116503e59787db280950363ed8886a81722848948ab0a8031f6c5ef4c2195ae4f8c588408b811630829eccd691af6346a045cdcf0fc21f6c30f8e2b269249e49ec8cc901821eec5ca8bb317be4c740458144a7b34d242f693d9280238943dd8bdf16b22c9c5768a551b0a386aa00d0e126921eec5ca8bb317be30e45b753d9a3921eec5ca8bdf16b22c9c6e98acca78f4dbc5ca4c21a8022be43f087db184139260ef8fd298432d1c5c28dcf0bda30847b589bd170639244438b7f275a4ec45ae86d5277a4f649b04e499b9e39245bc86cf198e2e0c5a38b850bda30847b589bd1b064d8458a8e1b15b638949e354098d2639144b78d8aa7931b749e454078e8a319634e88908f5b1eb463287a6a80b1eec5a0502586c24092712c03f0dbe3a2c311817f02ea38924adc00d0022003c4ad540386c63942a00c7c3280147ee8fd8b96a8031ef43ed8b82a7ff13cc2a452679d0a18da282c3f50a09494e35e925291331cfc44c52639012499a69cd2631a7139560758e548d63166c3584e1f8026387a95cc6152571341e4288d069a53167c69448ef8d7223ba2d9c83f0b653db64208f6ca7fb1a5c44853e38d3e4a1a8cac35723294aae3be92aaa27f009c89f4299873e0a6276ec84b1db90e6e2e0839aa4a71b549294e4d909a393244cc84d11314cb6404932c9a73202469c52a1867a4f8a4ebc31713ad30e62c08c38a20720d4950447f869211fa617c31f22051ac642b86b088f711ec61749db867a276a6d6c32b1b594c862e093209a531ae469448ef8b3e23ba8abc15722ad46a670e91a89c1320fc70445b38af216ca7fac0111fe90dd634c8374952f164454b45db90fe176a951c34125454fee2bd8d52a55719c495552858e5e4a1289fc287227d443627c910c9e3b081c78e50e186de4382968c3f525a14fe62e5855499ab0f5c66a479f8f8e1e7a939c80924e5468630491a0a037136c80d50b98aa642e283bc44320ed009e1438026a7ef01fc0408408a7eb07bc33b53f38be2395a6e7c7db1b9d4fc65b18b4515ee286455c53d986b64f629f7cbcb1be61a7c57753ed8f862ac29b9d373163d4f9e5b98b471576346c58a536d968e2be4633936ca7cb1efc5e0526d97b22f14989926ca5631ebc73b8544a3f72d244218b889c6b4ac45834dcf800e373c8fd856f0fc232d423687cd0fa615c44178879062a030493c834306b21f9425593131c6a39044de8d831d6237a271acb3916562cf45878ad5078207ac34f8e34a3f74f9c8fd93df86aa49e2991cc0f1d9d47ee9f291fb0fc2221a8fdd3e727ca20bc93c8343239e001c43087e523f62d045ac8bdf264636149ef51fba7ce4f94430927906b20d6c1a191faa7d7361475853e5800e1f32550cb6f15421a9457651fb862a47ec9a9d3e50f764d4a9f4cb5b176a2b3c7908b2915de4cd453853e7800e1f4a9f2c7bb16ed4f8e0e8937b084609129f0d3e10d4a1a7457453e196d61a7c56c53df97924f349e8cb271c362bb2202c7bb08094e8e58d8e1b15c110165978b7b16ee2d1c55d8b8516fa4e8c1c183bd1bb2064449189c3066a228456d840503a2399a6e7c0071b9e49e49e8887d194d4f765bd8b73170a2aec58a933316ba2b6c7d7847720994f4600391cf24f2373c1aa92d927a2478c9ee8bc917062ecc5ca8bd717be48142bc8dd71c3a2dba9eec007239e373c93c93d10f764f6e1aa92d923c62dec5bb8b73170a2dfc2f88745102226f49ecd3b11c3a2d729ebc40f27ab07449bd53d3839642ba9d8c7450d3a4ec29e8c0071b9e310493c52d990ca1f3a540cb8d17222b7434f8a809b9f001c6e792d916822f245ac92790fc22f7c618849719d237644de8d83279e331c59353cf9c3631fc57652d9800e49e46638dcf24f21f849e78ce90f7628e496c8b7b19fa3f729e7c00718614e769de93cd0f762dec9ce8b72a79b07441ac90aea7971ef455853c986c61f52968d3b506422ac26e7d1cf25a22d045e48b8317662e545ac85790fc24d245ef9205263a3dac61c89bd16de360c616856308f211ec9e48dcf164d4f269688bb30fc22f245ca8bdf16b24d245a092051ed626f4616814501822e0c2bc931d18722dbc93c91cf000e0d0c07f8cc9186a014c88590489b9f2a9c52f8a111b9e0c5470e53c7a69232cc5bb8b73168e2e145ae83bd18714f160e58c1ca5a3)) (q (ReplayFast.packedGroup 6 0x3c9a079c08b01e61fa424c941528253226644932b16c9509612382aca5874b0c5dc532ba6562edaa10cb4f106e49ba839ce3f25de0f04839496592a622543a380110e92259484853ed81b64d924b2cdad12c94fa600b8eda81e7022c3f484991f6a03cc91753dd8f722d02079c08b0932504c6e786050bda1f6c079804328861f948ba87bb27b903ce7598361034203cc36b8044a7cb0d840d080f2a7bf3ffc37187cca7af2e444208b48a7a3499c33384ed00b94e8e3dc8ac2a6a71a74a1952678cd60a143334915a62624521fecb9517922dbc5668aed07fa2c9a6a0c1d305dd276e1b18e8081171f84045461196061ef45e4408ba45e063c04587db24cd022e3ed91cf031e022c3ed8ee724f1022e91787e90fca373c2f6818f0fb6022c6a085a986be3a02045c18f0fb6022c3f48dcf0c2a18441a493531c3e49e44ed943f0ada1f4c2d4800b088d4d4e1a48e80a4cf4f7c70e5211858a0f5ca104d41a3c64f8451c92f9137a26fc4e08d7f131a258c97291c3238a48446a04a05940a294c54d88a693fb27f45258a93114d477e27c8738880b038c1a794251da5063e3f48dcf0bda063ca0987db23be499c8e786cf0fca27242028bab16a22f2c5728ac51672440c5e44405a692101418a935326d94e360f58ad6a6db2f7c96d8aa19b0a2922202c0410d9e4d2470e840515414d169f48b42a6672cd49d18b4ca5b72d049e88b58a4cf063c8349412a3bf063ca0987db239e0d0c6f350698dba31fa7ecc6dd26b902265e48b0b16b22bb40448b269f5f1ebc3d2829f059d10465e48b5915da2dbc94a8bd1164e1a946c583c108213dde3848b049bbb03ac5544d8997922ecc5668b59164e2f440c883210782248a052c0a5021d2a965528b5d0b222ae2552c58d0b362aea54bd3d716ed26de0ef8f268f332ac43de8acc89671cdc33344ab964e0a2e3de8af0831f1fa4a1b818f051612ac3cc84b316863c845e58b5b17b22ca45778acf23be386a259c18f286e12ac14587e91b9e17b480e935b137a270c6c188a11bba2a9454b44ab831e50dc3f4901d0956063ca1b87e91b9e17b480e935b137a360c6ee89b70965152625d84b909de1522259c7e9031e0a2c80e8dcf0bda50dc9ad89c3114212cc54bcbab16a205bc5729129158912ce3f49437031e40749f087db0fca41a4913428b851612cc2f58b85019e4f92259c28b0116063ca1b87e91b9e17b480e935b137a360c54b84b306b61f4c6c48ddda71a2cf26c4d35b138622844de8d831b122a963a28aa51bba1efc9a24ddda6662de47d78fd89b132d440b78ae5163e2ce418f82bd1d62101c06081830ae612c40914aa596562b5459b8ddd161d2a5e14589b7a81a3c3a145c18f286e1fa480e828b09571f6c255428b851650344e2428ba86e1fa40c7901d1b9e17b49ad89bd1b0604e44e0896325b63ddc1458d890fb616d4688428b96f64ccc9b6418fa86e1fa46e785ed203a022ca2386df19fa47c496d85eb26b626f44e188c91b0635fc4508f77031e26dc3bf828a831f1fa4a1b808b288e33f48f885eb1b9e185430885ed1c3a0c540c7428b85162a944e6846d0ae6030454b8a7985f63ac49c5418f9eee40749ad89c3114227044b189bd25b6063c145d333168e2aec57c8e7d165d063e0c7859127d9063e6c188c900021f0c5138af315ea2ac44a98af114f2063c0c8828b079e0dfc933535ba6b6512253ccaf314f22ac2a24ca5526822062a23d4370fb6511c02191cf288649e2a23c8872806473aa22cb4715760c8458a54438dae0d6406854378fb650daa1fd43f18693dde7bb8b76a8832cb481d8ad4a87f064c664543d82c2090a9f0d3e1178a2b9435b8b66a423325c8e185b5242150ee1e08f26a8730d347285437910e334c93c543596a236445a952b98c22185400792b8a867104469f4e45978a2b943808e44a8630c5c18f8ad0a85f1f045785149a2922c1aa16c31705f550ae58e8b210e022c8aa14c1cf0cdd509e31b8d451cad2a5e5788b1116362a5c5595419a8324a44a0c8e5725dd48466c490eb16cd17465a88ad724222d4a2e7c5d10b9e1cc4737542583260c3aa11c03700720c3aa10c435085e05440d2541f86c23872907c1d1241d503e5ef9295281d50764308e16a8132d645e88b2715da1cf4a04539fa73e2f5a967d2cf17951e665d58799175d506e5db8bbb17822b8c34f926ea8334c4c40c541187c60394664540f97922d645df8bdf15da377459340d98152036404d54078e52392a9fdc05900ae1ce29edc05703a6307a9ebc7bb17654b3e5ad8bdf17b22f4c5948aef259e4aac34f93e312de359a9e7c7bb16b14ec61ad90b121660bac0e980b300b91bde33680290cd1093e12786f6a0731a7481c53ad996603fc8e4408b8f8e1fa4045539d90222f7a966c535056a1e2223cc4790ce9290623b8a40a3eb1b3c7af45f38be618da204c7851bde102208fc191023d16de2db818d0c6506260c486369b771cf429a89cb0d3a36ea8f8c6df26b9476e36d87d2a25b003400892cc9fbb1b543ea4e25a25a2e2a542d0a3164d126624c940e8c0745cc5a04499a82648bc3ed8a851c4a373c30185ed093233a463689bd185a35fc7ee83431c3a476c8f893fb283147c63dd8b6ea3b72dcc5bf940716b93f7624c8dcf0bda38943018ce91fba50646748c6d137a30b46c193fb0f76) (ReplayFast.packedGroup 6 0x304021809d0176016402b846703ba005c3ee81db047a077c3ec8109262650d46c88817158936466c8931920a5205e0b78bab16062ce440b95299d8239f2084cbd916b62ed45b88acf161a166c29a832d03220422a93d4830f9a1f447ff86d70d960d641a695258d9a548c7e2cfc50ae1548ea8e952180ea05fca8fcc5f0add547684c80ed0aae00542ee84669ef31b74650c86d0f991b362ac9181012a00542b88ca10ae508b68478c5517f202540738f790c423a2c291822d0d991c4e38887128bd717ac5d3551b9b9e2e9a80acc2d2029106e6d0841b1da554665948bcb03d60bf2a8bc1d300b9545600b951383623aba9bcc727234d3b565ad837d1cfa3b548f88ace97ef11c423a8bf684732a945b18595158108ae1a78fef1d3e02dc6bb87d3045608e4185841f26f20492a88cfef016e20147f2950f88ba15729bcd37928d532ee6b38dbd1c8113962d78cbb0266139410180388a3314642684e4b80ba1cc47254623a2ce2e9230ec61d0fc2188aa86c1d11cf5483e5ea8bc718062f3a8b3c7b917354466154821092af255c5d24e479c8e07fc548509f8a2e148c32949839306118450e49838172015c5b89119159e54245ad950b16520c84a8682ef241e072c577803d0aae16c47169081223605345da909f0b36064450e845b0cc619944c187cd0136221c060810d118a23244af86330c7217b474885270ade039c23691071796459c8af945d0f51543605c80571995542e05c8343198e0bb4175866302b2157284fc0b900ae016441793491fca38b484f550986aa3a0a88cc9db008a3d1e05c835b223204922f5c5eb2062373a2f5c3590bd504260848f470c6d541e5c285550fa632ac00555058fd22e9aa81cdcf166554063f08b32a9ff1ef457e41118fc20444a5285551b9d53f63d98b1ca9f71f6c5eb54f996822cf44268b2aa9ef0c8456554f583a619a2978c7b525e13ce60088f38a9e71b047ed54f1839e307aa77d48d16b153b63dd93609c030e0c2f48e010fed53ae3658d60a79f4f3c5a354e9840a35443e5830a92df25bc6c554e78e561ea2a72c6bb0d0d538e5a88b6720762b92a70c4490aa15346a688bf4a46f3fa491b54dfa6662eaaa6ecb1b29aa0beaa6dc00d284534b60a18d2c84ef09dc13154d182865342a6cc1ff231d535e019802f0ace28faa5fc70705721e128b2d165163952b6a5f8abaa95752ac5ea8bbb0d5a2daaa55d4ad29562db2a6acb3516360eec5a654ad8d4e52b2a69cc1f039e01725f6c32317d953464ca82b5111a0dfc20054cf86fe2232a66c6bd2825532e3659096a6c32cbc9b08b829d0f3a1c5a7542fa85e2c72959d2b315e950963c286f5055e509284ad09516fd53263878b0aa98f2eec5d48ac315c649c44f18b4e99f32cd455a8cf9165539d673a8b00a223009c88854c58cea2f22069c0d3169d530e35f9266a983072c33654bf83220c8483148a391462312943cac515664a1c5574187830e3a1273acb1d22ca39d26facb1b156637d458854bd83a63c1aa5dcb8927fa2ea2a5cced70f5152de3508890a96b072433454b386ae442aa58cbb316822d6473e8b0aa95f457c34353d18a3226e433393fb27a152b63598b64a9571aa45de54a9967e39345ab54a797ae2bb46b38b58a94b197c01454a3968a2c4c4f38ad89c332c6c70c8b4ca9432f3c5de870917b5527e0fe918ea93b331c90f548f97ae523c5aa549ba8de2efa121c1ff048552661958aae9ff335fc7fc54979c522b9aa4ac1a7029e054c2ab549395ee1f045b250eda19202dc1ad90ed06b62f9401487d2a92311dc6e85347a68e2d62a47cac916462ebc5c88b3d277f4efc5565409a2f650245e4548d8f7a2bd25fec4770a6a2ff2a45c3591bc950265eb9409177d25be4b7903aa913406444a40d397522b0c58e8b3701a62e2aa43cb51156e2d245a28ad720322c42a42cbab109e2d429e3d3c71791520e36f87cca9031cd40144a418b0a1a7c520547f88b63b6a80cc4771e7e07ac80c50978ed6425aa3ec493282551ee60e8edb03aa016c169547983fe0d345488e46a8ef21bc3e653e79bd24f9c3dd8b59172a346c5665475965a2cf435b8ad4a8e714642229412a08341045a354718dfe199c8bd546f96b22bb45b78bb30d622b32a36c35b13d551ae89b81a698c321ec63054699b0650b2a33ccd9001d51965ac83c1164d518e2b18b16a8c32c2c64a8b58a8bf147c2918686a8bb0a7c14d8688a8b718fc3e642a585420a9434454598c761f3273acb8b163a39d45615457892215baa28cbdf28a22c9aa2acb6b0e7e2da2a29cf13178151465ac83c1199d0ede02c83b6a89f0d844f54ed596b63b54577544da826064c2328688a8970aac3bb52bb8de64aec4094039807200ec345544996be2d8c5b5861316d1511e15e89d6a86f1a2c34382a90eed3cae7958bb4a8271a2c54686868a33147428c8686a45f1a24290868a9b9f1f840454c2586b6309224cc5130ca503ce43c93c8807f00fc1b1923c8117022c07985ff0fd2373a079c08b01e61fa424c941310fa0d547ee922ea7474e8c56652cf99d24b3a6c0c69f1acd24566748bc917be2f5c5ac8aed164e2f4448a8d8127c5333e6748bdf177e2f5c5ac8aed12e62f42044cbc917be2f5c593808915da125c483869f199d50565888841164541065a48b1120822ada995c1eb0e8a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c9a241ca5117bd113e5cd8ba50e122e7a1cfca21170d098e5b7844f177d04c65cd80d98f7e2dd205ec0bd02ae201a000c6c30002072c78180d929ca1e3c3e640d988da34f443c800103963c0c39487270d864f4c1ad8343183e102c66c8017188220bc430878f1bfa06d406c812d0ee1036620580d9025b02e42ab40d98cd6112460e8c5301b22a5c8e481310fd249f409689571d2202741cf83b9102a26f44e0894b119230b44b1855128c64104a5687ac82634d84a0293e71b0626f43dd9205149103665ef950529d900063618cc700020364247800101b211046ed8d3d0d86199c3c78dfd03be21b4430846d09062a3443c865718820b643388f8b06b6124c3f4826329da2c9c0988b9481b31b0ca7291e701b1120e22a84831bb60362546c0010d864f6c4fb845b143a0172013c55b004e0baa3d6cabd171236345a44519974a13963dd8b7489272e9c5c38b1915be2d2c5b08abf07824132131cb71228e2ca45cb8acf1e42413209bcb95106e2d22098cb6f159a2bb498e904c81cf438417c40018d8600043e640d9a00a5392000c87910c221b400086c30072471c9ed8c4101ce01d40398131025648dc06c80c102fa039410486890d161cec3ae878f0926098c6af839f26c245247c583151bd228e469c89bd1b0630b47588f2f166104c6073807300ea218443680010d8600e48e393db0e6e0174333845f09d2124c77f868b0412504409b87ea81cf00043618039238e4f6c62080f10262039c39b805d0cce117c94b8be9099f01dc16741318d1248bc3b1800c81e353943b094cc81cf1b0c01c80ad00b221844368001238e1a14655834306b608240788077054a026c0988133099e1fac38d86fc80031b0c01c89ed1ef2039ca09800d289a2a34244945d054a458c37f87270e6e1c6c394851918621eb441788610d8630c40568489151a3c740ef89c918823e2c18a9199018220ac2b6839f0fd646b427285b11bd228e49e783c105fe240c4848d83135a233448e8995280a4b5c52f8b6f159a2ecc55280010a094b5e1c187f6a4c339044de8d8305fe36549c5439f873e0de28ccc09b0ae204cc31051638f521e9c43c8ed681cf1b0c4f691c727b6310403980e7059e466465692371e963b5c8b14f798d8600e4344868b0ec6457c0738cad246e1cdc7bc523782564b5a7bcc6c31ef23e2a8ccc0e70d0a08248cc8181199104de07281371992026c93080ad09ea01728f3ce170f1e3f6a8a4c7cd10f2331c58d87d306b62b045c48ca3176a0d545a683c1062a20bc39d8813137a360c60350538f9a21e481f81969ef33c0c4f681cb05ca00e47a99413001a12243b1945d29713d4e0738f530ae124ae7e28c5f00ea4262286c927125622c4027850d04dd37b6858845d17c9329662583c10bbb51a44de423197be2ecc5668b2716162d645a08109143108b6076817f0add086e90f80bbaa4e1fec05d4109923231c448e8d8314923bb453c40bb8bba04249ae952710b21f4c1a6886f046208b4021831518fe21c44178f790aaa155c3ed8ded1ce61104248846700b2016c05d821b0bda188403981dd047e077c3ee87d923ce4cb44de89c31b0622846528cf105f20f1c5954e738ae615bc0bf951c9bdb08a46f68e7308cd37b602c805b0176004c0ed45dd8212549c2ee846308b637b42ab8fe3039e071402e80af14c93f8e3fc86689bdb38b44008e6e846304243e9834d26ba549c11885dd08c23f143fd8557102f548484c45dd8212549c2aa8e2d100250a2118d52720a604249ae8c7f0fa60d34a92952710b221bc438882f1ef208c42b9857108da17b43ee85dd1fc62c322eed35b137a270c6bf88a1102e438491b85dd160237b45834817967a2cdc4e68b388bbb17749ad89c31142438491b8817169e37b45aa4ca5994a2c6a118c0c102124d7463f87d3069a549418a952710de21c442c882f1ef21f643ee823126264524720ce412682204a8a4c9bd1386360c4508ed5aa6629e4652caf115662c4450c8b0e84632f645ad8bb5161a2ca45a18f21194a343476a4109aa4e21bc43888591ef21b5c36f87cb0d9604248ca914901c63b845f88fc50a3e28749fc8ff30c4236841f6823106214526348886f10e2216441795231c5a15542ab8fc5016a030402e84f700521f648f39419229254c2a0cd313120e360c60689bd283217b42b7846d0cea4a444095149a62654bca999149130e31c4a1a552390b21a444378871105e548c2b9856f018217b43ec91e7262650644de89bf1b062634a9795312a6645268a48b4f160254b458e553395fe2d34a968b1aaa6344245aa8b07285a2c8a8a4d1491a4554be57b8b45162654b61e0942ca2934524380942b25de50b45a9552b80524fe2a91c05b1f56414aa1ac81326332d2c1e08b188213549c08490538ff615522eecacf158a2b0c5648ab521c237b2084c6cb2a4e1f2c36f86d71f8a548c08485dd1c5a20149a745ddaa4e216443886df0f961b2c7e280e901d617742b7886f0aae02e48298fe5261f4d3c02e505389ee115c01487dd2846188487b80771c5517762208c5f007601dc87b87dd07dd042636f86cb1f8a1b5ca9180e9021215bc7d580590bba02ec2ab41098dae1b7c3ed86cb1f8a548c07595270f961a44437887110b220bc7bc85ed0c4201dc08487fb0aad36463e08af4902f2864987410981d2) (ReplayFast.packedGroup 6 0x3453289c70b0216244cb893f03c2218c8b887cb001e004400680390e9221f43a3886f152a20bc15d835b06c642444a9889503d60f041c694468aeb1df420881e1001e0044006803b004a15d42bc87cb09721524a3b846125e915e60f08011001e003478790130fae10440f087db1d361d24a4188950022003c0068f0f122e1f34554803b0ae6271c8b886250e8a15e44cb8585127e3a4c74f933d0e8d15e62ea93250aa915d60f08e1d21964bd2208c1e1001e00440068025135e098c4e3857b0afe256c49f84110b4a51b41c54411801e003400881e1135e098c4e3857f127e0d6c6ba438b9b9e37fa1c4c6db1fc1098e008800d001e29920f0c00f001a004453285c3001e003400889c7142615f42c589af127e07849538dfe807f003c008800d0076009434883890e9200fc2e186950d421a6c131403f87121d24348800f0022003401d802515520e2c00c86930d3a1a7c9b2895b121a152425c84bb22761184a2189af007e24fc2bf89c728b6419a1c5c00f0022003401d8aa90ae60e2c4ad800f0022003401d80250d2210441c48749122e1a6448684bb0a86265c4e391f10b0a24fa208c38b12b6003c008800d00761a4401284bb0a86265c25c8389155211846518dcf135e18842bc8575138d0e2e1c487490d220044007800d0d4a1a5c4869365279a4d6c72989db205624fc43c859b132d0e260068161001e004401d86910d15098e79c936512b612e425d84610a8626bc2c78996849f432c4cf42318aaa168422341ef88221f420f6c46d1e7d034e1ac8f8a80cf019c5d28dcf237a42ac9a48067174a46f46e78bb3159a2e0c2c88b5917be2bb43b88bd7110e3a6c6268b6f177e098c40740679766518c59381ed00ce07bc3618f8b1962034c2ab41ef8ce22bb42af8b59159a0c845ef83c11766297c5088bd7110e44a43e68e9b189a24743488b6f2936166c29a85f503c507b60f6835920d245ba0f6d21f1766518c5ac8acd03222c9c1908bdf07824d245538a11161608c4815836f110e1df436787d306ca084c8478bc92a0a360ca30942d03da07bc06085710bda54745e892951b124d0c79183890716270c4bd88a1080e0afc47a88f7119e093c446551d8d9e47d47ad8fc4aa0b2f2459383c1137a26a4a67c7e717a152b623b8f43139910463e986dd110d019e5d994632692019ca078bdf122a1b3c7ad8410a81f1f945d2406797924d245df940f0fce019a9b6c5591a8b13d42ab406795da1a6459381eb26da4b6c2f689070ade30340334cb19766518c3e98acd0b624d245ef8b59164e423ca67804106ca32c42ac800109ea119c5fc8d8f0bda149c6a28a5ca11f1b0c18a8e5306b252b4729908ea9db2ecc2829462a11f1b0c84754cf8d86034c1ac8e53062a52b66188ca3297208c69a48230a11f328c69e946310f22eca069c0d3016252b2069c0d30a0b1f845d240d397be2bb418a8acd013a2a9c52f8a11295a034c6198c4117664d245ac94630322423c5b7859b007a043c4648505168252e63f48ba4a95b0d94a35c87b0f9951a62368e7ea8c7189c21dcb95269210ea611c17f184603ba2dacb850b6a2f7aa14c0e101ba519c01b54198ada05fca095003a8be504c0bf8572824b0d6c7a380b722c604840928871200550461ad8da11da605cca35480f8a6a1aac3588f05127624d4450898b2252203c81d54058d9651e29f3c7b91749423665b8f25a11a1a2a6eecbeb091e07fc360922f29b23c9401c8e3d1e2e37729e7c84316620be46c189bd19fd4e2e3258653270b054c0d153619c3a42a425e535b869a3a029a0ca8b0fc22aaa98dc5f116524b7e3f08b18a51b155c2ac84630bcd48de2cc87c89d933b244e04673857a1a7429a803d032218e44af896111d224d44c68d6f094e19cc81c51e78e8a1a744ba5199a94a389a4bac9751121458e7a390ed17ca43248a4c4f50bcd451e3f48b18a1c32d6c862c7e1169541ae24190538fc2113a826c0570bcd410652487e7263540fe1c094cea00f4e145a9443b88762b32802c7b90aca2b0c0668b1c9a8b35146254f798146043a790cb4d16362b0468d8b3488772d6421d8b269c631b0c66380d299c329f459b4cd9957e2d2c56f83351c61034e3618c7f01a52a363f48abe88772f7c902843a92634b4c62b443ba5a6312a069c001207e034c3f08ba5042f1f848b340d38b622a3481f8c3300021b0c62093491f160c541ad843b01a62b345768b59164e085c65885570aaa02c405c8a65211e33647c189ed152a24c45d2421797be06441e09205172a33842c280cd19fe246446289bd080e04346c1821705fd034e7c5835b0d863104619903f26923c840698e91174e2c645c38abf16964c64969881481a716c4546843b1e423e2c1ad86c3188230cc0008557013a1fa43dc8ac317161614069411382264a3403687e925393c862d88a8d1f160d6c36180011962155c2aa80b1017229948478f8313da519c8b389318fd2185496f443b8d86000482941e3807a06444648d83126a04340f184a71e0a3ba4062843b126138fe00b8eae9c6f005c22090068e5f21b4403872f1a561cb405c855b20d6005c2334dfd926a3c126c6c7e117312a363b8800115192a5e3df8b9a8bc711b42f14a8d8fb604c2528ca210acd252e71b8abe8f5b2c448628b268ee300048e745519e4243849a044939c7e)) (q (ReplayFast.packedGroup 6 0x2996a2f94129427165c24485938b262b2c5c0859516d9265e3f2899712b614624e3c1f9036d26be8bc868726fe50da4d3c689245e1dda4cbc3a512b60d4417489972a191a9e5cd86a71741267e0c08db8932f1b2c4b2c871194d01be39f8bd480db01b4037495b80e2254e27b84f90aa90f563d98b9a80e30d447419141261d01be038806f0019039e5ad8b290fb21f9c5ef8b431d123434073439987320f54219493f8ec61d84006491795861aac557490d97521aac57048f7977e1aac57648f18fc22e82470c7e11745233e1a08ed2912b4c0c3eb933a901f15542ab845d0172017206ec9ed0ade15c406e80e128ce45e23a4c7b10b851d1e24a8c5f002a4602397d3850c95191639388968c4b06c410445c396b216fe3ed8b4a8b4b02dc7cc45a1a1922f9427a90fa804b3b3c607802488cb53646ee81ff17d611940be830e8af30d3436b8e468aeb3614720447b805e00c417e8a2a88f30b8c397446990de1f3443787dd161e2ca458f8b230e8a11e44e188a1137a35fc2a894150d221b5436b8b1308562bc433a889108da2c5c23489c5162a3e642b785730162182c0764479a82a3902234c54d0823373c58c43e78d6e330c49b8d6f187612921c6c6d51c3a118478790a9097a191479a438b96462c743498b1e87130f9c00642758f822e6a137c3551915098e9f78bd8849f0d0c17541e1a2522b0a0eecac5178a2eac6a58b6682c312243648bf902bf3a2c2a441239796044e3f08b9c81b701ec78c8f04807706442cd8638806b00f42344025864e3aea00cc73d1b01004614081dc801f09d411f400d8032170c008800f001a1ec4810401b8b8a201a00cc15f001e0044006801b01b60064419824e8037003c008800d049e43c48b880350e8e2aa400d8953287e42441e0800f001a004406d801900761fb40128895063e44b4091908d0225048e8968aa90036254ca1f9091006a1d1c3f68025112a43c48b883c104c6271c007800d0022036c00c86910d7a1b543a4903d12b5009600d8953006a036c008800f001a00941ac943d0dae404a00dc01b132e048c43792f6824737fc006800f0022006c4cb87cd236646648c34113a6561d22079c1eb1e4d00fe0c18f9a80732334457810d0aca060c2f690fe806b43c400d899710fa1f3413189c722e2006c4cb887d001e003400880db003200ec805906d224a0c541af834906c22254848893f019a00d44ad90190e9253349f640358d223a6c3a481eb04e219da00dd0f101e6256c007800d0022036c00c9171006a1d243a2800d001e004406d80f312b600d43a4801900361a4c0899364806b1b2401c401b84c6271c8b885f1102226f46bf8263138e11e42f880f312b6003c0068011007e00d400d8aa902c2204423d89bd185a159433b8c13134e30d44a991870227189c06d800f0022003401d80250daa1522079c263138e003c006801101b6006407987490d3a43c48b88745260d03ce878917104c6271c2f8800f00220034079803b299a036c00c906d1022003c006801101b6006448b86a90a6a098c4e3803f006a006c4df89c1131a258c1378f010f063d643188ff50b7d03ce007800d002200eca668fb281b70044007800d14ca003c008800d0076009406d895b0712265c36d80f30e8e048c84889c703c244cc25c917111c252541c587e502250e2e008800f001a00945548553023a24c449f415fa1e245c206dc011001e003406d936502be24fc1c589db12190e2e0f0815f127e0034007801114ca271c01d80db26ca03c43a4847702464244079874721e245c41e081eb251e3cfc47889791216420c4a98be508c64ec20afc00f0022003401d80db26ca03c43a48a65138e048c848815f2911036e0919091001a003c0088a65138e036c49f815f112a40643a486c300760584345415f8022003c006824f0dba43c48b880f30e8e048c8488931132e21e43ea835902bd036e32b80db10da2a547ec800d001e00440f08a6502460094819815e81b70034007801103c2299432b8123004a4f2481980da83c3003c008800d135e3ecc0078011001a00ec078838a81e70044007800d203e2a5407986cf236103ce0798c4112a503ce0078011001a03ca091c00d001e00445548161186a254c079c7bd049d00fe008800f001a07842ba893f007e0d3ca11403f8aea24fc1c68f39001a003c00881e101e600fc8b88861194627143678c9281e715d449f838d1e720034007801103c229944e38025204a4f944ad8581132d00fe006800f002207842088a65138e15d449f838d1e7200ec01280f306b6254c01f89970b02256c36d84b908c2461a01fc1e101e615d449f835b12a60d8c006800f00220e3479c803f10f234f44b287bd0fb2267a079c575127e0e3479c81e1082200fc008800f001a00945548f8b0246048405b85a1029e267c0d380f30fb225922bac38d1e720034007801103c229944e3803b004a16242c2895b0712265a1c6c00d001e00440f08a65138e15d44ad838d0af216042c48997127e21bc54a85a188220044007800d004a2aa409080b702bd15f6008800f29b515e61c687d103c10e361c681e10aea256c006800f002229944e38589127e0d6c4a9803b0af21d24a6691868af310440f0857512b60034007801114ca271c2c4893f0b02265c3e6877d0ce24f7c8cc8dfe871b15d44ad8011001e) (ReplayFast.packedGroup 6 0x1f7484886bd28da18bc9e98cb30fb20bc4846846d225620243be901d149226f44df8c2d131a158c5c48b5f171e2b7439f901e94431cec65b48039f2a006c8e4911310121f74848877d0fb61f6474888031e562b0458d8b35078e31146b4480390123a44848877d0ee220fc52689bd185a288479742f183a253cc398880305e1006e3eb801b1ef5153e2a7810a803721bc626909110de1f6468c8b8f0e7e1f7459891c715ba1df45c6869f239e2c5c86d83c7181a2a044df9035062a4f5c3e783a50035473e4378cd29a331f64848877d1a321af498986d50fb61f745998b61173e2e744e58c0d137e46f48058b4aa37b21046ec4d1990de1f643eb87db0fba424431793bd194e1f3c2a8831516962ccc5cf839f1632210481a8d851a31358636b8d60a367373c5d0488fa3822d544478f6aa1231dc484887bb23632f5c8c3c7db1741424684891818ee21efc8e7916f8fb62e6a848d09122dd45c661c8b94a2df1dc43dd92790f6a2f6c000915b9b9e2e92896c7db15f943ee13e82cea1231dc43da87db1cd62e8a81ecc0f180939ae4368d978d9e1f32489d39b17451c1e38382490de90e5645288ad1d4622c4489824b072a0dca00dc2e90cc2074c00d4b7f90e617147d788070a823f92056c0ad00d91cce39994f48ee3183c8478e6a8c1f2e0481e8d9716fe423c3b892788c1b18343074d979b2e43ec5c2503b83be3eca6cbd08f1b2d407e35b903a9b2f365c4df898d137a360c8968b4710822e0480f8b7d0e7e40f493c8b83239e1c0c35e909116e6456455d8773162a0d0c8858e1d15b62d7435b8d66a2b30d6c6555091a4f22e0481e91cf0d7a272480f8b7d17061c0c6cb89bf131a26f46c1912d168e210439f8c7f198e2b6c58a94451ace33c435b81df2121365e8968b471082407c5be873f1bb2365a896d12d211e49e2896cb81207a44b41aa8caaa25b423c8e751258c2636f4704503da07a2e02886c8711ce143ee3f08b749b2f365c59750f1a5a6204a865c8630f99335e41986b7066a0af41c183bd19ae23aa75ec71b1d7942466158b5c85a310c421b829d05a1423e3ed8b74a0db40ec6de8dd8a0cf1b2c9ae4e4b8daa392a307c60f001940f66e78b7484c3098437e502191d201ea80fc7e516e9404e3de8ff58fb22f7a7f0c87910fa2f647058b5a814f1f4c3e886db110d023e086810f011e029a7d9d22f0d163abc94b93e89f3721bc74f4f9182e605c41894f39981e362a0acc0b502b2155a78cc49128be15ba783c5b12a0e2e9a780c77d0c4e2d6c80e903a9da701d403b83ee9d770af435b8da90dfe036a098cdcf026139ee4c28b6e9bff215c5a54d978fd22dd230cc6190019343642b8d0c9ae32c1c5588aff1c6a2bd46868af69abb2ed45ad901d17b2343629a803a996317346e74c93999a155c63c80af815e01b263dcdcf173925365e58b5b16522bbc70d8b42899b0d0c85d807302fa4562265d1370349107e35e849b0426011435b8d7f18f62ed477d8c9306aa34dc4a68b1b0836132c0ef830f0616107c8b682e905d6072c3319363091631d42b744cb8d7a0d5470f8bab176a3bec9b3867b255e11b465881cb0cc64a2c0368447099a15bc2658620996335c46ae9240929b2eac35b894c992731ec5da8efb0d7a2eac35b8d7f11d21df45a682bd1926362c58d4c93969a126c10980452822334c1a18ac100f606e404382e898f71af424d8213008a1adc474877d03b22d3463d8b1b2822334c1a18ac1007a0cd46b781df10420c2a63dc2131afe360c17994df0fce4b92509c87f262925163f282150df907065ad87df16a5003e0e0800f26a91dae006820322461dac156482984063414344479f891e164e2b7860706d5134e02d825921620de21b5c573283215ba116c79f17262b2c2c48b6c827b164c09e89f70d764f6c02e918b17d628b209ec22d1596164c8c58a2d16da2fac7e18ccd00b6074c09e836b0ab219ac33689450162134a1b5c22d1596164c8c58b6d1f8604f45168beb199a074c02d845b1052304c61d827b05020a1c85680b1142601b464e81b7040a07e41b580ed10d631ea414c59308b608b4565918b16da3f0c09e8a2d17d633340e9805b0d825294414413d8b26462c5168beb199a074c02d87e50fce3fc478394f3027a19a2116c59319261afc3608a2d0f3e2fac666805b03a632c43f287e71e0e04f622d822d0162365c7a982ed06d604f47c8422d80da096c1164ccda1023332658ccb10b26324c35f879f145a1b0402d81d30cda00a422d88299a1a3e64971927d05da0bbc3f5836b04f2327418381b71051343602d8593145a02c42a9806d045a06d41298d0d0922151c6dcc00d1b13182c2b88d7582e21932686c56f0d1e18249634cb18b26324c35f879f0cbe198461d8555128a02c488684f909a709ec116806d22f2111c2b7851b09a508b60db82050d0608b42b94c938b26462c516879f17d6304c7f88c3b0162284c3048c9d0ade45e424881cb22b619ac02d85530a8e1934325817110d6068a61dc55722224432609c6690cce074c231805c97d702e42eb85569427164c8c58a2d142601b40e593d30cd6118c54a86870d12124410281f9040600342a3836b0c164b8c0cd8aa98aa6193254acd05258e1ddc290856e9427005c22d89ae8b2f2b3c39f8ac68b27164c2cb8a130ae615bc0bf8e7b0d7e))) (q (q (ReplayFast.packedGroup 6 0x6445e48dcf08da1a7c0f589570cf225c44bb89791906258c33e890b0c7235bc17e852701ee53849b0408b80361dc43dd8acd012a1b54848877d172a0354045823901524ef211cc7710f7653b2045c7710f76006c5ac857f012a1b54848877d198e432c6f48a3919d203341e087731212360c45789bd174a159c409808b08da288206ac01b0ee21eec566809506aa014c06a887d1fb9035600d80950daa0d5496c87710f762e54848877d1766478c902801b012a1b541aa92d914720fd43b8857f0f7602f45768a5f154e284484887c301aa37a411c89bd1376270461688b912f6258c2b18565019616dc2d9846d018242ec6648d4f196e45b45a0873b09fa1da45e88707072908e604a86d5003642443b887bb19fe20441dc873b0e8a3f4c6648bc9040e421c072871681ab1dc42bf87bb14be2a9c84880cd1ad20c944aa8c2d121626f475883cf180e0bf440883d103be1cec6f88bc8817b025436a93cc815314144434095a38e02a43b887bb003603545ca8095017a2dbc1828acd198e08e2182d159015108e63b887bb15da00f484886b70af637a484680cd064a11b42b3895112aa24dc45b854f094902a600d80a881ab006c05480d50ee2006c3dd8b6f012a27245668595008602f4848877d08d22bb435b83050fc21fa451c8ce90fa60d0c8468239091e17fc60e8d330fca074c41593d1060616ba234c35903a253cc12282810aed0c163b887bb00362e9206ac77100361eec5d2801b0ee21eec5b79091238e2bb435b809506aa4b643f4801b0ee21eec5b7900b01aa2f248488bb30a6a28e43be91e313922b342ca80bd042608e485787e503a62f4439f830510260ee46648a1b061603ac4d7806d228a132c22c91dc860b1df44de89bf126a26347828783089251c211cc21313921df4846932908da462449987e518e240d45e840d58ce202a66e78518812b1dc43dd801b0d7a456a00dc7dd0036035411c86bd0dae02546e78045138a21c4437885928221f640544239998e006c4b280d5017a272402187dd21221df411c87cf105e216423487330aee1f6c182457783a24002182c7d928ee42443be8305211a2d345608bb5166a2d8c5708b1b1e56123c15e86b717f630744de81b9204111a64e480d512ca08e43e7885900861f743ec94771b9e510c05440d580361f74848877d0daa033c70e9477062a0d54854834306b211a441788590fb615240af84850fb215dc06085710c4205ec0ba86d50e66392c3fe87fb0ff203540ad45778aa242443be826324fe26f46c18a791631057e0af856e8a931b546c784891e96145c2a442398fb6006c04a80bd0ee251dc11c87dd0fb211a442c882f06b20c5484880a9211a123c8bc8491183a1fe417286671ea61124310857101820c145a68ac116c62b84a6e803d07ce241a234c0950f990c168488b33174e2d2c5b08b9f15be1cfc106c6b720d902a6848877d27c202a46f940bd802e4f1204ac01b0fba42443be86910d7a1b5436b8095002e014c18a835506861f643eb80bd0aa237cc2348305108249fc4de8d8305f603042b885730c0e125204ac6bd1b9e1b5c34887dd21221df404a831506aa0d0c3ec820d0aee37fc2f2d4df181e4b922bbc6bd1b9e1b5c2bb86610bca2b7a330cb4b16320eec59945e58d2242442f283051621179615e8b1903d630144838d83181a24746019007080d15de35e8b9c841b1af436b8095068608343ec8355062a006c36a86910fba42443be87d708d215441f58df30bca4c4c182884124fe3c8c4de89bf12f623a46c18d7f131a04e417d8f6901824e1c65685710ae64a1c303846d18be003433a942515ca1bfc60488ea860b42443b887bf16a63bc456b903d18410256643809485e32cd45958ab515aa2cb4514867281674bac59d40a9a1221df4404901d0aa202ca04ac0a9012902ce848877d262649fc4de89bf1b0635fc4c694df29c62b7c6c58b18812b1b5c36a86bd0d22006c3ee90910fae1f6405e83a510e2317417481b90cc2201c05985b1012a0bc45678bcb16e22bbc594803d064a4aac6c581eb184d0bc6848877d05e220fc5608b1b166a2b8488292e5064a2272178d0910efa4c4c1788ac116362cd457091051e810bc66e790910efa1dc42088305149a0bc44de8b671afe43aa182c5ed0aee2ccc5ce8b9f08da0f1ca1942f18efa0c1452640bd8fb21f5c35e8dcf0dae1b5434887dd21221df480e8551174e49fc98989bd137e360c6bf898d29be04e47b494e3270e40e461082bd15bd02a635e86d7217603040548cd281670b9c05e40a98fb21f5c35e8dcf0dae1b54348801b0fba20bc43887fd05d602745d38771047242443be9313015217b42b7846d19b2232c4628c0d18e219d40b7927e81531dc411c854b137a232466c401b85e20d0c00d805301521af436b84cd217603bc6698095100502a666382f080370bc41a1801b27a632cc05980a90e6201b439986671a33116402e4cb386864ef4401c7fd05d5006e3ee801b22260bc41a193ad18b61af436b8dcf100631163fe8cd2950319dca71480390123a44848877d203a0ba40e590bb01821f642a589bd185a15947ca42f190060d6c64585bf222620243ee8551003642443be901d05e2373c9318e91137a360c6168a810daa1b5c659927b26962b7c70d8b9c9503272440142f190060d6c88988090036) (ReplayFast.packedGroup 6 0x21b45964c658e8a2ecc5ca8b6f1e863192968cb43165a2cd48f38b309cbf0f241598e5e826704cc03640ada7a602b41755299838a4d5a945d01316194a1e2a98d41223549fe2af862711e247f291ec29d22a9484622b8446a367256ca795187a30e48448d94e1f81c60d3c0228e1f282248f2908d211233949ee05a91aca4f33d1c02e5033816e0d6c0228f4717ca47ec81984631fda4e3c17651fba3f62712929c0b72531493e0718fc4a487452c7704ded9bda3fb2917c8f117b148764dd88149f033e0423088010e6202d42ae5211a1da2e828eec6c9113d461e8c391dca3f70d6c864812523d719246da51dda33a272435e8c72a33b2c1c5d087bd29f545e6247836aa2bb005c247908c94371b242448e9b1a921a2c417873b136d10161a78ee117e2101450d9178880b2fc42488ee103021012532d16b07b21a2c532830922b945e68bc856d1c79460e0c0944c9cc302ec82c4cf38fb61f8470e919d0d8a373c3e994a50fb61f843e891990d9e221c70e8e81233a20bc34893131cc21fa400392530bda4ae436683d717e2460c23681df19e6493a8e7d34d176547267be8bd09cc31f6c30886cf0d22398460689bf25f217b48e1c7e9000d398698987db23861ef4730519d9b9e1f4ca52855522361f6c3f087d1225a1b3c44383a103a60ba28c0cf9f0dc544b66e7919921b621e437150eb816e3fda7eec6710fc248743ed8fdd19c532be3f08caea1b73e7c84fc6dd18613cb67968bb4a1231ef46e04fdd8fc23f743ed9086a11f3f6483486cca10f4a543dc921c9f3f3f7411c87db0fc245ec39a9087211e1a4436f80291c4e065c639921f06b248a49898e7b1a46261c6388f9f0bda15548f58006a11f1f6c63f921e9b772f4c6dd8bd8a10f1f8441791e319d2389c1af80290fa936de3de8db6a0db17042ff935d18fe3d8a82cc7cd205b1f4c1af8886a0430ea420c9160a00f24fc34641db8d960d340ed4ca199422acc578832d1621400657a83c116193fce58d931b162d3f763ed8fcba156487a7a9c0e120b1227e44f8d4883b73f2c1d4827d03b53d062b88ff302393cbe59d8b35167a2cac56a8b2d0e7e40d46de901e9e4b40d499b4eeba8ba08fa764c48f0d0d36ee5b88dbb179525be42b896e9cfb1b3c6514e758e8a50ea739c67115ea2b445868f331cd70f040794c6785e6319c1e08f2703d62b7a725d4ff174937fe8d78bc89be71ef47984df19a2e1cbe84f85170e5d37a668b817321fd350e6a18ab729322ac26a1cd4306620cb456b4d4395ea0cd45684d17a1fe22740d14cdf9cfa3ae45574cd98f9a40b43e84cb397ae2d645668bb31a1a2dba06dc535057a407c4c588e9126a036a650d2d1276a2bd2607c0bb04712f363ec8bcd107e2eb25bccab115f64e94852486d956a166c59a44798fb639ac510886d19a611e24a6c47726ed11e6607847919421b0c3ed8b9c88f31f6c58c8b79129a328436187d70fb21f7436d86dd0d2211e409c8ad916e24c8c5b4447996f21f5c3ee894d0aa2328436186db0dba1a4423c948719b228a423b8dd1155e4a3c55a494d90da34da23ccca10d8639ac4368b791bd21f643eb87dd0fb61b6c36e869119661f4466f8551062a11e42368d17129a4ccc6028d429bd335cc8474b798fb632843618b9d1ae61f6c5ba87db163232843ed86dd15be328436d87db16c2328436d86c31cd654945bc8ab11af7406457d4b798f8235cc65086db0d861b747358ae316ca2edc5bc8b1d1586549480c8b8a946b0c341858a350026082a6b9c54d0471303e43689c5181d11e665086db1cd6175423c8f989a872b5c57388432865345e4838c0d18b9337e2b785731ce605fc84c855899b32d2458b8add171a2cc470d8907181a362c3eb87d9274d32ce4368e9319421b6c3618e6b1c1a5492641c7db1441317679f8ade984f15445988b89157a47ec57d8b49162e54a46254c0f8fb639ac5104c09878e301a53ccb4b077a2cca526cae715b2350c56e409b813601b251cc7e1144309d457e43df9cea1f0457d8af51a362ac2072c3df086500de0728036935f2b444c4c7c115c5255e3e08b1c913f1b242448bf90a460daa44ed0ff00b2054c6b9480380e648423e1c6d1280d1efe1868cdf02e2132a3b8c7e115bd1cce573870915c51c16162919c8cc32ba456a8ae70e7e46f231cce2b07de16de32680750a8d16ce2a585ed19b23bac74841478baa051a1b8c2bd03221cf400c84091312264c4bd88a10dea0dc489445919e4a1a1a2bbc89f1a19159e1dd89071b06263448e8d1f077e1c14a68454f979e15263f28ba28a330c9407941878c66061c31843d1967e0e563f48ba2860b21dc40342398ee21ed4098c239174608e4921401b803604c211cc01b230103de7648f6a81ab1f845cd40bd95f62bf42f887e1161902a606683251ad235ec758409581162c3200dc7710f86006c896927881171f8457e401b8ee21eec00d8095011651b48ad408b8ee21eec00d80bd15da025436a90910116387418a835506861f345ac8de9105e02a48658a390782035406091011b0626f4409873b0e8a3d2c5e440d5878242443b887bb01aa360c4de8815102617b43a28d17179103561e08cf1180a077c6158bc88153025436a808b0f9a20bc00d8e1d068637a43b887bb06aa2d6418a80bd00822b3457690910efa2ecc2a4815f0b22)) (q (ReplayFast.packedGroup 6 0xcac59c8293165a1a9459a8e2b01ce2d0c3a28e6b260e2d04443899324923a7c4508cf8920311e4761479b817e3f12149c0e714c250ec07f8f0f08c21b5402084bd0972144c178879b1abd039e530943b1672240459e8a4923ea039c1498e1d08c21b5485492d1897a12e428982f1a7fe357a149cb2b166a38ac56a8b0f063e1a7c0f58b2d20660bc44368ab50b6200f40c88d6f11da0a4c2ab40e792022cf45308ad523ea2cac15e8b0f063e292459c869f03d650ec1c68b2d20662ad401e8d6f11ca31c461493e316761f64a7c87df01ce1d1472051f5a87629241aa9422949350ec9ab91f5166a2ce45308ad5161e240459e8af32a022d0c21a8b2b14922ad418c869f03d62cb4968886d0a6a1b342248fc5279f3c140609017126547d659c8a6115aa2c3c4808b3d15e654045a18435165650ec43e90f18f9a3da68cc8b3294935094a1d44358e8a210421a4901a8761b3c65190f1105e298456a8b0f288e2bcc878887b16560c7c43c8b350aa22d0ca1d86cf167207ac4808e1d08c242a48fa84b9279e2cec2368a491a2924065308ad5161e511c57990f110f62cac18f8879166a15445a18b3903d650ec596903310da1a9455a93cf007a06445248f692a3a030448082fea1e3365ca1d4a61a8960d6457990f1166202ec53050f1a88a512c1ac8af306c62ad41af8b2b16722c3ca1d86d7288e2cf48018b3521962d0c2a888410e8a43c2801c9312005512e740943aa88f11e45305445a6b650eaa20c7e5166523f672b89bd185a35fc2b488fd1a293c5e086810f018202747e285589c57213c42b8f168c3f187c7158a34a87b0d340f74a4992f2303448589bf05fe3bb4524543ba2e6501aa1bc86327bd3c5e78b8b40a84b0d84a11cb3328271f9467952d18c4e4b44a03ce6b16814f5e8768dce9cd71f6c599447f900e055423f85ad8a8e01d428a85ac886b0cac735434783420d1c21a450f8a1e0a444584d8f99fa010431fce9b1b1e1b24244815f0c7e15ba71dc3c51c7545e63a683c31025425e2f685f11dc22cc2827c5f7209e18ca65cc5f71971400ea808b429e2f11e459e4f098d560af41df81431a5a22c43898da89cdf3fc46094e479a6617fc2e092032539377605a87310cce118c22d8ddd00b9366e3348c1303a602e42ab85df22361faa37dc6c1212e1bec8bc49ab936226ac6c18c7117f6142c6ca49c7838a271a3bbc4f70e7106ee0dd868b91c22f722a4c06d0ab50d2e4ad8fda837708e4404869117aa4f5c5b694ab0d3a1adc5e38aeb0eee15246a681bb0d16391c2908eaf06964a5c2228d9b0df2269ca258f09062515265c983d117aa2c941e38549179e1cfc40989bd1b062e8c3ed92b7221652cc18a8c0915953776a5a80aa8eef2f549eb8b6d0d6e2bac34e8bc72956202434885491bba2c943bb90030add1dde5ea8bcf0e7e0f445fd89bd1b060f1c4048491091e1ddc8c7949f03be07e400682f91b3e0c542b8910b02f62c2404d831b01562b2a3bbc7771e2e39bc7ed806d187539be3bb8f1700e62c2495b87db280e15c43108f99015e1cc47378ccca80f030498282fb06362b2a6eecbd516da1adc575869d178e52ac3488d4d0d163774290944aa2f345e48b494aea2f301d48bc8d9e8df707140fc86690df606da9f6c17f22d14fa601b812b8256026a9f2cc7d256d4f5e5d187db24461a447ad468b978e1a4435b81bb0d154f362a385130c0e15ba9e4c98b130e35fc6388d9d278b445c6b253b59b124b9a9d8cbb30a6a2f5a9d6ce0b1a1a2b822d9c8090b654b3642b92cc96f32de458142f190da0bc2084c2f3021134b642b8d2c9c3f101470f4c279012309a65dc84119754dfe674937e98cb31945ef43df86de0f7a930c2f324c13b566508ed4a60f215ca2048eba7c223aa8c0c55f260d39d64208e7499bf215c66f40f7908603da339c8570ce533d634e8cf4a03f24c45d34973908225ca0c7d181273500963518024826b215c80f40b18fc2063a036c0b100d904ae095806c81d304d403640bf81d201b2055c0ab00d90236046806c802b005405f413b802a04ea009c013027503b600980ec81df004c07748eb95ca2b145b38bc511d62d429c7cbd7271e2bb2477caed11de2dba7fec3351ff919ce19a8672a73f2f5c5768b59271f23ac5b74d29959a2bb46948b6ea70b2b2455b8aaf1d722ad29bfcbdf092e4d5440949d5816a175c4ea537797422e944198ba6a6e72f7c6328bc8a6d32e845d38b9d16c2479c5c353678f7a2e92976c81118da4bb29b2d18715914d863f28ba6a6572b7c9958b9ca6af1b547ad4c67a73e2e9c58c923d19d22d2ca188b9d18ce39ca9aad46517bd40068008af0a6972c7c5728b5113ce2ce29a1cbb316b20644566533d90ca316299bcd231ace2d12969d2d30fca1c847255333a4921fda992c3fd16b14c8e3de8af6a6372f2498acb2715da4c3e5ca8acd20322dba983d37326d215946a980cd15714c0e2eb8c92a5ef28a455b8ad7064a2c42969c7df25a54bd6a518b2ca5d7072c0db52e58bd22aba969c7e725a529466168a50a5a73fc411c950904721f947f887210e36542c96988870f9a197c50e52d399d2260c37f838d238e4f8496952d98b124f627f0cfe1159d4b4e5ce8ba115be2ccc5a58745197548f63a28b9c9e8710dc91e84309bff2f2496d8d851bfd16d62da8bb490db) (ReplayFast.packedGroup 6 0x4c0a0ebc01d06aa2cac1ac90a9062a048458780e703ae2cf423c80010c05075e55a8b35032238ac56a829701ce1df415e900316620584596947510da00f4686895f12ce232447488a1021a0fdc6b7401d8fa2039c00e90ab15a9007607389eb03ae21b455a95010242039c4f58b2d1f162cf400e88711956180a00ecb43161e0c9435b8b350a6a039c33889e1145e2cac2a88931225200740f1c1e31239075e0738cab0fa22cdc43793dc8243039c1a18cd319562cdc0908d250ffa4f72090c5f5198e048414281d6824317d40908cc70172017427b81d780522cca0d3c3ff1ddd048607385f506860bb4175828313d642ac65581d7002e351423340df868627ac8338e9f016e494c7f7804502420a0c7a38db501be017421281a710de49aa316c343061630d40be8ede85730d0c10282b88beb039c1a18cd319562cdc2aa87fb27b914c671390810fd6071c12d81b685730c2c61a82b782fa03ba14bc297056e0ae4669886f1682039c66386bd22e50ae615c8ec285b73c7418942b981ce0a5c43782b8856f0a5c16d886f168236cc14b82db10c621bc0738d73165e30cc15b8beb0a621af473793d10b7b391c3f5453181ce35cc5978297056e16c4864850d0aaa3e0c7238b328a1b30cc6c742b79ae62cbc14b82db10de2d0415b838d22e50ade5988b0f052e0b6c43e8b2b01ce35cc59790ab15aa0c7c6198b3d057a218c2a8886f168220bc31389e114ee2cb48199475156a4afc01e858916663e9c713809d0892042c46588c9126e24747828143056e14c42de42db961e039c6b98b2f052e30cc2d88e9b0f9a1f4459686910d960c5456a82db2066402c55a83cd16624afc2c48555089200f45f585571faa02742938ef302150f36805855517d63f5417ac4ef27990b6e07382b9989a320214bc297167a11e45a080e71c6236ca14bcb352a022d0c15c82970b72501a15cc5bb280d0a5ea03829716561df46b98b2f0b62039c3f68b3305b60ae41b0850c85b71fb46b98b2f0b62039c4f58f3525a90ae655a8d73165e2cd416d8ad5052e2cac3be89e114ee28bc596947510da17d45878325007a14d441f85b10aae155404e84491e0a24cc49d893718e222dc33e8961021e042c31483cd102220543a582f51dba0ae411245f59ae62cbc59987ed0efa16c407383490a1b155465587d3005210663f2873487271c0c89242db852e2cac6b98b2f01ce0d7c3658cbd20ce27ac0218b3305b633940ff841906150b6e07386cb06be27ac8339051168220243be8e61166221b459a8b0f257e0b6c39f87e516750b6e2f8894f139d0a5e14b8b2d07ea20243be80e70d921f347358886852f0fd459a883f1ae62cbc073849b0a6a0074358829720ce011416d8393031216042fa8b31080a47ec587943102110e4e073849b0efa51d4983883f0a6a2b546d486ff0e9a1cec4f08a77145e15f45fa8b37111a1af46558de30cd209a41ad81b103a90b6e24d8b350efa039c14b906728ea1ac4983873f167620fc56a82bd07ea20244b388a10c5a3a7c3ec8886852f1ac46b98b2f003a2cd429a849b07ea20fc404877d01ce2ad4021886d03220a5c3658e61166217c44988637161e25741a68c710486184ca658b3a852f14d424d883f0efa278453b8a2f15aa51d49838da9007a1d3416d896712760624253857d0a1a0a5a16dc335007a0af40c888b70cfa22840878e0b13c6433c16d87f507251ac66b98b2f003a2cd429a849b107e1df42d880e713c229dc517898b1322264c49a8963114217d40c482b50d622ad40c886370bda17c45998b310aaa3d8c2b78449215611b4a3a849e8d63126c59a8d73165e039c83380450c5a0d3c84b8cab0c6e2cdc0c18db5253518b60738d73165e419c56a83f510122c3c2a89033063e2bcc79790370fb22d022fac49b07ea2cd441f88091ae62cbc073886d0c5a16048338b3115aa011420291fb057a2c3c2a89431080d007624d877d166a039c2fa874b0f021ac4a3a9307166e261c4c88c7112c63f34587801d10da0d3c655401d8e9617d46388fcd161e20fc0738db1003a2cc40c8840515691ac656a874b0bea126c07386a9260e1ac44c38ab518e23f345878405166216046d84781966a17d429a849b107e20243be80e70d96419c7308ab510da2cc40c88db10f0106262fb81888afb1aa429a82b5259a1e2c3a688b10e250a4e19a803d19860f9c7638e0a829f122491d40e7aa0650ec073814f0692508a0a7d43b1ff24b4c0a786d51abd053ea1d80e7052633e459e8b2b1672298456a869f1ff24b4c596814f166211dc2be8c510dee2cca628c4490372198c15d8ab5007a16246288e0a8afb0a4c7138b32829f43c414980e7029e493c921414f965a298456a8b2b1ed22bcc195829321e221bc5a09249075e50ec7fc92d301ce33e459e8ab50d9a118c22d8fc5279a1e6c075814f0cd252d40dc90811c16155c473809d21a9053e3f28cf90f96198c16a9081199a155c0a7864d0c0e15f483b91231a0a1bf216ac25b051206dc14d82d49ed350ec14980e71ed2331a7fccb3928760a4c67c8b3d21e2218c5a1874510de2d044178b2b14c22b5415e869f16763b0c668838d13164f247fc50f1852643c4a1d4cf98d9e30c2149c29301ce0d0ca11943a852754041494a4988b61e6a480c1831b410a4e5958a6115aa240459e82bd15e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c61986e10bda1f5c5b792d9159939a633886e308f2353e3dc93c69a4328e443187d106b20c548658cd3184a402c3f1801d01aa34843648d4f0f721f7c3eb8b5917922bb45eb8b27077639a26bdca3901aa218c3f1900b19a6432c34887d106b2348436487b91af539a63f0907f1bd3241c60693e3173d35ee3eb8bc915da2f5c59387df25b607ac5e89275120d353e4318609105a15bc2b884af02fa4e2a6a6caf115ee2ac46bd8ad08dc320b43708de896571ee45e84a9195c62d3c938884d0bd237bc3c24a6d99ba151a512c7030031281e5038ab1064a2bc24f0cec51f65227643187d121961b8c9ef889d21fe0d7c0d147d58d963532249cb01186231fc663941a89074ad4851444f90f21f521e9c34f256a1f4c8ed86dd008a298485043338fda1ec4a508b3b1cee0ccc5958a250fda1ec4a5086db15221fb43d894a1144a0ccc5959133090629b443c89e11672495c1e9844f0db61f4c18a883709261fa400e810915590f4e3f687b1294228941998b2b226629b443c89e11672495c24183d31262124c36d8a9094db1fb43d894a1144a0ccc6908b2a90db0f1473447338c0e3712218c60b14d90cce3f6833324450e5e1a08fec86671fb4227821b88620f4c24d8b3924ae2cec51286ff0fda1f846e7848310da278410d908f0ab21ccc199809d1a9e428495183970322166c01e810f1192247453a8ec78fd20072761c34f06861b326d9c7d3198e0d3c3664d4f9676373c21883d30436126c512908f19122ce43f687e10906323e3dc942084371bfc5128b3b1b9e21b43f687e109062ce492b88370436323c83990871025323e37f802915231fb4a4e486d98621c260148e26843726f410d88c908620f4c59d87e109362ce492b87ed13c250f439983330e12493c7e283970b3636ca384c7ed167210c41e987e11676373c4de821b287a0ccc39989e11192495c2ac809d0f7a21b495183970322166c647421b9676373c21883d3144a086c59c87ed0fc2120c83984931afe360c384843107a61ccc19981eb1e7e366417f421ba0d2086a218cb3924ae1c2459d87ed08ee353c249844f0fc2120c8398a91137a35fc79f873321b627844988fdd072e4ff42184a919672495c3f687e1090620dc59d8dcf0dfe315c40a89e11522389c01487cc9a9f1fb422787ed1d8627847638b3924ae213c3de886d0686353c38484770fc2120c47e87b917713b1e2f8906a9d871ef44368a251d4321e46694e77872e1ee42184a91944a1fb443088791522120a6a7ca250b0216244f0839710f23a7a59ccd4f167139ae43d8e9f21f21b748194d4f944a1fb46a78e0d294138ae70686cc9b4b1f845cf46198c2e1862384cb3b0e11353e3f691b899ab14f466a4b3b8fda113c51287ed0f625284715887913c221ec92b8d4f090636942498b3b072e24c41e98321032241cc41787f108061fa40844b3b8fda1ec4a508a250d862cec3e94e2b8fda28943d88d3d294136f6184868e9b6703040718ee3072d03a607483789b4b1fb451287b12942339459c4cd590d247b2262c07119aa0d1464f90f701d602fc006848b0989356e3d38e770ef51c265db87091785353e3f690529a8b487c672c3431f15320623c921e98a330245becd8512b12d0e34893bc967b174c2ab44318f8e1fb4a50843116770d6c59cc7bd10d910c63f694a1086228947c587ed0fa21f4c8ed882f10c221ec34886dd090649bc0228a61243d2cc643f893f20aa2cc259ac87f0c0e182c598c93f001a0b143d34b2f891e12440759467017d2cb62478491285127864f08ba89523157c2f889e123a50cce199922293c31c245d643d3971e1c245c54333866627841e9831522f640947c592b5206610c22b0c0991ab61faa199ca9113c245ec399886d0666528443d856096572da43848b6495e721ec7504a91a43e2bb44f083d322f62a442498327294240948198238952345ec1e989e11522488a56ac3d707b2003255ad16d119d2a4643d8e9e93c30f4c18a917b13c22bb45ac8337063e0caca50849316163e2c8ed804514c2456a4f0c3d3062a45ec39989e1169e0cdc18f832b2942124c4368f8b23b60114530843093c31ccc1e9831522f61c245a98337063e0caca50849310da3e2c8ed804513c22df4530c0b71d3e3d1c43c8ff693c31534218cdcf089d0f4e2188733072e0cd492b84310e660e5c19d94a122f60f4c95a849290db3ddc580443187a6124c8bd8aed159a0cc419a833b16162d64a50887b19a50f4e1e98aed064a2b321e9c733064a0e5e563870915850a6643f9141086210bc0cf82cb00b902661cb8299067a0f4c6a7830b00260de415081b504ee17f2009c09902ee004a04cc09902ee04ea072c19b01c91fd6548830a8f031b049cd46b190de3a6a2fac34f13d5121e3648da51d3511961a6846482bf3a6c244887d02be01041af9030803b007411c42f19a1a0a4c4b0401d9cd60072090c6bd08c212e425e848705e1007600e8ec281cf3e0474d401d81ce048400e81d7a0ce51b4819401d81ce00741aa81d7186639aca7c80e703ae30cc59e801d06aa2cac1ac8ad502422d048b986bd071a432ca3a8b430aa20a5c37f85f50e4a2cec39f90350c0736f46b345f5803a075c0738c33168245cc35e829707fe19ac23194410e710ffe17281d30cca0fde840855c852f19a460981d30396) (q (ReplayFast.packedGroup 6 0x389c2aa85712102004c008843100f21b8ca2b848f0d06003408b806d07c214c203cd34f04fe07ec0fb92ac8023389c2e9821517d615c400980c1210221bc01c87cb105e402c02190dd00ea01cc1f681170dc64e8c24a948b039a005c00e8211047a085c3bc801100f21bf210bca8524524c4c9a383210aea3ac208bd08110de00e4247868300da134c298403f8d2221bc417900b005600e42248fab0882016c2e984ef09ee155c384806d007e17b4303860b0ada1254006943f0d9619fc34182d7022e1f9c12e888b22f60ab40dc83b91f4219744b4896d18e219f440a81b580722dc47f08aee822f0fac3b587ea807f2fac8058571276e1932015c02b138a0d6c4e4823921922f9405b86490c76174c8d48fab0add00ae015886f0fa208e44378f990baa046432a82f50aa900ae90f8015a30e00e44ed8015196a51dc3e987cd057633a418a803f0b261e7c2488a6d0056045c2d8863b210215c40709305001a52d40e482030dfe4b9c6f1801d0e7606d457b8af515a22c2c35b8e4c822f51dc01c87d30f3e164c2488315057632d44ed8557022e02d4055860b199a0034a5a81c904061bfc9738de3003a1cec0da8af715ea2b4458686b7197506d62a8801d0f7a2f7c5ac8aed164e042475c402b802a1f4c4ed82bb007e1e7c2c9849114da06d43e69477196a011401c947b183a277c0e481b105ae378c0158d89289a1dac3f581170c8615b408e90f51c4605541bc41178ae2045c326402b983a07242f0802b0ae22a7433384af0ed6477a0dac5ff1a66045c08a864d1f4e0c0c0159266807f1f4c18a9477196a00e40da401593b6011400a882f10de21f43e5803f01c61af401c80890f7a067657a8b0315e250c4739415783d639d201fc9e50ae1005635e89db008a00e43e88e931d3e0c5401f8d330ae215cc3038c5f092a005c10b8015033a046431e855902ae19b44598283100e319a0abc73118cd005674f86bd0072047432a8157002a17540da42178a8e13cc02d88b2807f1f4408b803f0bda0fa201fc7d101820c5474f8e930d7a276c8c38039042e1f74674803f00723a4c8c389db0d7a3a7c06087d1042e1f7418a84131fbe109e6749293137a360c17e82fb07824e3494844138f7a2c9a10bc0390fa20c5400e8551036a1f649f79313103626f44e18d8311423ac45789415085506d667480890f7a00fe5818e7315e100e6431803919f2432c3e886d5007e06d464e8117082506d601c8863007e3a7c67c9187138a1f441b090cb0daa1b5c62687e1036a085c213846f173a1a443eb936f0f7a2bdc0288ad088df218c01f87d106c24312213c863007e1f441b087e11696218c01c87dd007e2714626861100721f7410b81b519f200fc8c38863138a432c36b86d50d22109c57b8ad100a22c2a213c7dd0fc24d9a10bc7df1b4906d63ef8b8f0072218c01f8e9f162e271457d90cb0dae2b746268b8d0fa20d8467c9187062a1ef49f18b9512f21f74485936a807f218c01c8cf921961b540da8413007e4cf480587d70dae31343f08216882718241f4c56f093243fa0dac03f00724cf43eb900b21961b5c36a88630fa231343f08413033606d441682170ade15c42908e68842f4c6c10b8b9c836b218c01c87d1007e1074213819f03064cf480587df0fae0c5486586d70daa313467c85ed0c1218f48ba9027047233342aa85570cbe198c04e8289048e06d410b8b67158a2c7c2c488a320c5085e3de8d4c836b2e3c5c68add162e4e0438191a327c500fe3ef803921961b544318c4d19f200fc30487e3036a1b843ba8df0836b182401c90cb0daa218c67c84310ade345c289938a807f218c01c8c4d0fc22e743f08b4b0072432c36b87e115be00e486586d70d22218c6268cf9007e2e3c5c89381057a39dc3de884d15f633446699417131500fe01c90cb0daa1f845b0803f01b31f8c00e403f88ee369401c90cb0dae1b543488863189a33e494780d9007e06d466987d7264906d63eb8b0a807f369423b928f10c600e467c90cb0d221b5436b80d9036a272c4bc867d12ee233439e87d7159a4e3c237803d0b120b742f68fe7007e32620dac03919f223c206cc7bd00a22c1c6698b2280a301444e5403981aa1ee44318217036a03646128d7b20161db461987d70fc600743e88359062a334c1f48b6f15da2d645ca8b27159a00f42c480cd1a3600e448441b581b2218c3e883592196334c8058d7b07d2035437184790fc6353a06cc21701aa218c3f087e30fae209c865875f0e5e1d9c3b286dd0f1a1e4c3ca800d0c96194c0cc819b19b20ebc7c8820b036a06c4144908101b11cbe3af88630fa2432c10b88270fbe35eca1b86e30eea0d7c397889c8ebf218c3e890cb042e209c6bd875f0ede1db434086cb21fe00347c8819903360d92257c2ab25fd0fa630485711a42432c3648863042e0fa43e8860914721f5c2b784af0ca6045c9c58ec5a016487a690c863042e432c1f486091a421dbc3b68c9d21c60032690c863042e432c1f486090ade148444e8a398fbe1dd21f4c6090ece1d943c9800d0ca605c42b8421790c61f8c51c900b184a334c69082170c1220b42b786e107d215c461993aa9cd34ea424a42178fc2218c51c8cd3163228e480587e11696085c7348e778fae2e52734ca39184a085c43187e3003a334c690900b01aa432c3e883591cd2) (ReplayFast.packedGroup 6 0x2f5a0c1c18304710e6e4178ca724e5060e404863d03063c443e983551be5060e3f68597230e4c4c404863d0e760fd43de8f310fa61f34443818317223b242868beb038632dc14b8ccd09220ffc61d926714da01e62a9807900d9060e2cb88090f7a3cc431e8cc716464d94066872f0fd220243f683f5262618f43e688871c4e165c3de8f31198e442459187d3062a20dc00e83831d62360c3dc891d137a3c4c2018a5527a20e3423181830bda0e6a2cbc73f0ea62f443dc8f130b2e1cfc3a98bd1262620248ac8df28eb738ec62180ca8b2f08e431e93130e7e1d6c5d687d3062a32d478888090b2e1d4c5e8873b0f721ef47898f31071a0d0c1ac8de328aa2c8457381df0d6e00f4678875f9a0635ba3adc8090e7e1d4c5e88df30c7a1d6c78883550fa51d6e3138753101218f41fa8755910e1f323a9c7db0e5f1d4c5d0463d8c7a1f6c5cf872f0c7a1f6c76c47538e7e2e7a397c72f0fae18f23a4d4950156047239ec7bf09aa0f64265472f9ef618f631e86bd0dc21f84a29872f0f724a92397c63d0d7a1b843f08b2b28a51b8631e86bd0c4519261ad8f4721d518f6989863d0cba1f84324465da5562f2a324cb9d0c871cf45cf463da62648ba029c05303964534692809d19a644fc087881f0cda232c2b78449126e34c2304cda517a517866578ba68bbf02643f545ab8e121f4a24bc4971791164e2b785730c164ea22c5c6bd22b915d658d8bb51e562fea2b6c6bd0ccd14c66ae8b7089e7181c00644d5874a3d0c174425789e6214a0a7c7ed04ae053c63c85aa84af15c42b9851f09aa118422d84631f8a010c35e8c4d230614c42ab80af00ba207c4438cad001a4cbc12b45318d7a51642f3888700ae4fec30c88230cd2527c0ea44d58ae2155450e821728b2179c02d84f91165085e35e86d50d99053e0a78559143a437c9b1414f88b602fc10b86d70f7a053a10bc45b017e40ac23184d508c216c43f68217110e2e847be87030fc64ccc4d987bd12c635c210bc45b08c200e484085d728b2085c2b742eb85da074c66582ea8a4317c487044f38fda33a401c91cc89a7118436a92d089330d0c66394130dc5124e066846d085737e46ca43cd879a431444243cd96b20f34215446f9db619ac33381b10f1e378a215d0c5110d0f36000948c875738b41d583cc88271cc41d6c0b9075a42721f5c74916ad0f3671681d3079a0bba1f4c45b0cd90f3671681d30bbe1cc42a9866c86072b4c589813516210bd662681e3903e15c200acc330029053e0a78afc82d31184373414f823e078c5848af115ea50c456887e1161a0bd43f28dc0823f078c5848ab115e22bd4a188ad115fa1f84586883d023e162c4988aff029e242c4d287b30f6a371c5808af91f1a2bda0a7caf115621f84586877315e9047e57e8afb03c62c245688af115ea50c43f08b0d05ea1cec8008ab1023e2bdc7a5911c823f2bd457e8afb029e1df43f08b0d107a29bc513803d0d7237842cf8999134631c44668303160a1d543a988150bda05a42b8811f00050c0e5ff8c7115ea1f84586883d0ce229bc51386eb052a0f3c3ad414f8fc22c3441e8b071a0e1ad457f814f1a662bdc0608c011bc1078e04581e316190ab66b7901711c9078e1b281e305c611e46f3921e83c70d945588af115ea50c4404900115a22764513867113d62bdc0fd8aff1262166c1568cab1f163234583874b225214d40f141fb995607ec3e842f5956220248008af515e220f40798b03102626f46c1899d2202301c0608afb18aa461457b42ad86ca2ac4404900115ea2b4417a82ad160e210440989bf13862634450912915fe32ac3e88b01214e21bca6442f595e22bd4a18880920022b4458182f5161611e417142f595e207ac41b8f2685c72bd44048b0710820672156c3651f15003e02180ed00ea317c35e8cab06ca07e400742178086367c05f8ca104ae1b14060821708da0ab43f387bd0aa242fa156c46d0f7a2bdc5839001160a4d4c58142578d7a32ac8af945d06ca07f411ec1cf047d085e5eb9355164e0bec6c189bd26fe204c81a8bc90e762f448af8ff104ae1bf20e1c011038607ee437921e838700ac0fd856f0ae6182c0e1811721322cf20e1c1fb0ade182c0088fb5038608420f2d0df03ca4cfa108c02b0aaa155c7528655233e4f320fdc7cd1f5a1f443e68011005607ec22090b91f5641ec02c919f09de3f5420e8807243d07ee00885550387175490f4011805600e400887cd0fa20f3466983590ba642042ea86e3022e3eac24786830ab201b417292c90a61045e2b785730c1600fe84c93a908ce1562008cbeb0056010c008856f0ae6181c305863b229600342ab90990686331c01f86e3040e44bc257868e807f07ec54c829d047a07340e1805d08ae02fa008c86f105e402c01c846d0022331c3e98c7f062a00fc08b87e70072331c4378c7f105e402c16c84930f72514208bca85003a15449dd8dff268e39ec6398383021233149a5403f80221f4c3cf8491007e15542ab846705ca01b42778079905236e201fc79f18fe32343e98315198e21bc4178beb201600ac01c85b10b8218ec2e990810ae2119c06080130ab20b8c172806d21ba0fb4269801d0aa214c43f581df05aa1bfc914934718e64e8c54282ff1356241c96b8cc316de435c576401190de2fac015804300721f2c01f914b0ab2))) (q (q (ReplayFast.packedGroup 6 0x2ed45b88acf0b3616c42aa8557089224ac04e84a5127622dc087819116b636ac3e7496d807e25b42d88fa90aa900fe2b7857302fe00fa4b6caef19362b3c594832516e200f449c8bb50b3611b44ad8bd9036a14d42538933127624dc61488b712c228f424784670ab2027408580c10ae217b44b4ceef0fb2478a4adc479245124e64138bd908f233e491448b388f21b12451c4791fbd227639d8de2904f1df43e7d36103691e365cb8589172e2ca406684771fd518f60da87b91fe90e660cd83988bbf071c0db45ad85b21ef4688456d9a0a1de22a4c5d30471151e131823889df4c64995439d90fa39c2131cf0f1116507c44341b584c606d49144263836a2f048f2854910de27141148b850a9221bc66981b520161f742ea8bd928ee1f441ac93ef17d615543588fd509de151c7d5846700ee145c00b9022836b08a45c28549036a21bc3ee8f0f189a0e742d28cd30086510c8058262873b08a45c28549036a21bc78785d50f9a0e747cd8c5b1f32155432f8463100e05542d68fd4873b08a42a481b510de1f3436b8aef0fba31345e58f0f16e22f4c5ec8b2904c63edc56790190f1906d65ef91ab17a62f645ef870304522e142a4818313060e345b8900b16b6095c8e38aef036a1adc6b386bd195645644c589931826331c18a8acf11d222841ff8b29007a17a43358d6f003a116c23181df0e7249f4964806c836b15241148b85071a2dc45ec8bcb0d3a2f7c805825716b6260c5e9870303062bbc9678d8100a2331c669898b172e4664474802b036a33340dc87eb073a34922a4c229170a2ed47bd91e3104e2b3c2f0888b113a1f3c5b88bd915de1adc29a803d0b36060c5e98bdf0e06348c4c58935094e11b425484491afe2e142a486bd1796362c59484990bbe18f22a4c18316e22f4c5ec8bdf0e061adc691898b1afe15245e58dbb1b162e5c6d98b288a934f44335856d24ce3aa40e591df0a911f3e36b83590f9e0d2c443489d9ef61b12445cf0f1c3a221c1af88638082134a413cf7b17be48347bd8bdf104e0d6c8d54827995633cc5d3411b8daa11843e9811b0ab11e365678b0d066221c45e58b85172e1f3462d8b2927c625e43e0890b17825464787821701823f123bac87106aa0e943b7c42f086e05cc83881a4853f1f541d4829f048518f65ad86b71e02165e3a989908a1b1d4c4904229974e1eec3c641838306159c01c873b0c7a14342cb80150ede209c4318b5b0f7a2c3463f8aef05e608a448e85e91c4108a601c87d306b62b3c63f8aef1b061dd411448638ace18f465a484d80ee4a5a413c5670072060c594876f0c7a208e3de8cc71619159e3b788230ace165c0c188270fc22d6c11c89eb23160d54850482390461f84413c76f0ace165c11c918b22cd208e3b783f50fda18f43aa476f83061e343b747bf8fae2e923cacba70f1b1f84a00476f974a060c3b6c7d7174d159e2b387d70fc22e942cb85670fc21dbc3b6878d04711db60f185670fc22d2c2b387e10fae2e9402181e30c7a165c2b387e116c21ef457e8b99157e1db456f846922cd1e36833903329fd1dbe2b387e116c2159c3f0876f17311dd60ef86888edf18f42b382bb0fc21dd43b78abe8eeb078c86285668edf1cec2cb87d50fc22b7c3b6c50d0b3614d42cb863d0e7600f419a865c8ea70cd401e86b70322166c29a88cd1892258c0878f051a1a1d0604e8d0a8cbb1adc343868908da077c3a946099ef6221a2b3c18303c6165c5d387db0cba48a20f1c2390b2e060c31e81e321260d7c8288567161a256c7ed8f9f174d159e0c18fde83c718f42cb83cd002a14340c1873b03c632dc344846d03be159c18a83490e8218223a1c66b03623b6a3a0c865189918265b88f2b159e2bbc5cb8b290a6a166c35b803d019a0bf449c84a68acf165c65581e2879b0d843e941e3830618f40f14229972e4e5459441e38f9a21944388ce328a5005631e8015010a060c3e687d310ca4d7a0a7cb5316d22eb46868ac6802b18f43e982390c7a1f340a781e3029e165c31e873b1d921f8c00e868903be3dbc3e6876d007233b43f080150a1a18243a08743062a0304183822926c607e42b382f716b20f348b342f795be2c6415e83bb05ee360c48e90b522522eca2b3cac114ce2adc4e88a1f15722acc55793c1057a1adc2b382f68453053c2cb863d0e763b243f1801d1ede1a243e6876d007233b43f080150c1214342ab85590b6213d42f3846727f619a40dc82290ede2b3455b8ab3155e1c0c700476f879a1dbc5d98b6f15da166c178476f8e060e0c96b89b1136626d4474896311424eb497a414f8eda00542cb863d0e763b240c18bdf19d21d5411c87cd1a92070c65b86891e3229b43b78571060e1dd47d3855721021e340a78c3b052d1e362ac94b51876003a3bac30726c642640d88171155219aa3b7c63b0c1646842ab8f1d03fa080c03683648edb1f5c0c18f7a8ea7129c6278d6e802b165c31e873b1d92060c202836306b600543ed94770c861f3458687c1178232dc34484910ea601cc3128fe28ea71884006857101c3080c982401586b61cec2cb8f6f0306038491480150cbb221c62640e18e76165c1ad863d1d921f845108cb70d12124417a80e125964c12304c1830c11190e42c87cc8b2f14340c1865d0fc22e7428681830cba1f84321450da45e060e2cb81830ea6) (ReplayFast.packedGroup 6 0x2f665678aa315de2f643c38a9f08f22ed455347878092018c0258061008e017c502877d03061e1a5eccb2b14ce02745678aa30092018c0258061008e017c03e807f131623240878107062a0c9419a80c105d229cc53d8c9f074a103c55390d1172d1e1e04080830f0e32fc37f87010d2219a45494acf967a2b3a5e9c37b074a4fdc53d4bcb8fae2aaa5dac06300c2017c0258047009200045cbc7b913f92e16404934096e31f9c53b4b5b8f7a2a9a274c7bd14dd085638d8f5f0eba1f9437e84e9042a3bfa59ec7db15152cbe547858d0b362a0c8b18a66965702dc11c468f891e1a3c2b793ed0ae52c363479169061d2bbe3f28a8a959f1ec45534ac997be4a54a62463d80ba420468745eb8cce19a423181c5039e4c0c02e4229838a073c64941b58fca436a0d3c1a7159206d411490ab251508a62f58ac9036a069c31e8bc10dae4b4c3348667038a073c22d846300ba02bc2ab8229174d18f6564863c8bd717ac0d3415986c602dc7f690c921da15640ac91489593069c23c8bdf20d246aa554c6d722152a7644394ea8d8b1a943624a418dfe19a251ec5af17450d1e43f83468ecb00dc00646538ece18343b2800d0cd2219c0cd87930ca528e636990c293cb2e8c4238b9893a3517c8c149b59742212c5cc498385b2281c569831b155d25a618d93eb1489229e425883311472aac01c8a8e8d8b11dc3a78fe68b9f1f8452142298fc208a436285cf11462f7a362c7e1273625a40d345cf8b9e1f8436287e503691b163f092328b9f1fb43f0822924321f840d386c51b9d08a611485cf1146229a362d11b0b9a53c22e7c7e11306069c36b85cf0d89260e3f081a70dae173c4c194eb0002221a114c7e1136a228c45381a70dae0d2c11449b58fc22c343ed8fde9307170411c49698dae4e6a49cc55305d5229e3f092189147172c11c48238d764e6a363c6c727351f3e33392670e711e3635f939a8ef311841d586318ab602e43988cdb100d18268de8c151c1517867c78d108a7f0a0c0aa805c86eb0dd43ac83c31c6513561d284d505d2132c03991548a3721f474d43f995ae2c445a88f1501e509863bc826087b31a7c4de89bf1afe26343a894bf114d02a65748ac9164602a45c843d38daa51da095cd9f0255069e1e981a70bc206d449c82390daa098c3908d5e87a7069c2f086d511462c341e984611c3a260c8548737097a37ec29f951687a717844518b0d0002546a0d3caef16e2069c1e98acf0c622c341fc83550a36326c3e78bcb0f1a18244998c291ab2077c61a8fd30c5a0f64077c0ef275d18263188b0d15de2dc449c81a707a60fe428d8c9b159e1f3c5e58bb5172e29043048bd88f9f0d547c581b50fb248a228dc355159e2dc46558bcb0d4a1e3446b87ce87f318c458683d3159e24e45b88aef16b6146c41183f9174e373c4c187e5036a256e36788b38e6e304a1fcc0010d7a2f640da83f9130639ba411c51b245118c680988a30369186e3a988ec8c1336ac95a878d17950f4e11c860907a640cc4594609836a0f4c11c9033251508a61148b848a6314c49a443d384720aec30484790d9e0f4c5ef46099272186c3048e9e8c37316c5ef8ba721da46aa2dac0b705d515de41784b31d2614c623c901c834f069c5ef851b88f21f640da41a7808a069c6b98b8523f646aa08ac1151f8912ce4178e932691069e0d3823887f30af435b8bb50b362f7c2da86730aee2f2c3878bc10d7a0bc20d3caef16e22b3c01e8939176a166c0d384b30ae615bc06085ed0a362d6c0c888251192257c1fc847917be48a4367882287f32ed45ec901d07f1146e2b7857301d6153462c8349256a21c441787d3036a2f7c28d91691aae3d4405f922d174d146e49c8bb516e22f6429a8691036a17b42cd8aef0dc64b4c78387e70c62257c3de8935161a3c1424c84490c42186c33680770a360982259c1a715de2dc4567803d12722ed42cd846d096611242988bcb1f8a1a9406084a5127622dc4128b5b18b20d2495a88710fa62f7c37184630cc649048d5482583220cd40864531834e12443e786c3165e15c48c18313040e4ae45d344b389661f3c0d3847919ca1b12259c1a71b661b34259895b0dc512ce6d986cf09322e9a0d3cacf16e22bbc594832512d2069c23689b5179607ac2988a1d104a1b3c259482595de2f2c352803d12722ed42cd8bd9036a14d496984a70cda24ec0dc88248a6326d40d385311256155a4dac96912723134655896d036a1f6494589b386aa221a4b6ccab000236ac1b2453192d2118c22d81a708da2bbc5678b29064a24e485c853108f24c345ef87cd0fa621ec1b2800113062f2c94687e9268914c685c85b108922dc4567803d176a166c5ec81b50d6e1f642528bdf126e25843de8531161a0d5417541a792d224e45da8b71159e166c577856f0ae617b40bf90990aae15642d8844912da2f640da86b70a6a1f6478291e3034d25b62b9856f02fe42642ac84630aae4ea45778acf16520c9449c8479261a03c45ef87cd0fa62f2c43d8365268a260c8589287251925a64b689690ade15cc4d5c17f21324db24b4c96d15de326c5678b29064a2dc401e8939135625a42aa85c9174d26c66d58e2a92d311b45da8b71159e166c22484f5094a155c49d8937013a24ac45b89610216043c06081910ae22d6c2f68dab17b225a40da49ab88da)) (q (ReplayFast.packedGroup 6 0x295c3a2857b143e211433d897718921f6c52f87b914963cd451b858909492116349869d14963cd451b457b80fe00c486482bb1d66289c5158a33062e39d22b5c7bd144d13a63f08a63006200cc2748951181a34543f28a5289d31f845318a47094717c401780330ad50b0652b847902771ee452f407f80fe041652587b914be02963ed8a42810720fc408407f80fe296c348803100661b3c36a8a570106291c46380a4810701fc52d86d5146e1b3c52b8691006200cc01c88270e8a19ec4bb88af010628ec8cc8a42814b28dc2c08e9c8107157c2bd94d681031f04525407f8ce21f1c9cd8a4280fb2e1c1608b7480c72d345d78ae1246235ba030c0bd15fd017e5d084791745012e2c28e64809318648c840478092011c025805f00c2018c5678aa301022cf45538a8b1b9e029403e8a7f1f1a2e5a03eca8b159e2a8c0408dcf014a389c2248fa7013a13a459e8aa702762a1c02f80610092018c023804b14020414535807d00fe020c23b8589094224ec45b8107019a29cc9ad8b96814b2b3c5518081167a2a9c9a084e902762a1c422805f00c201240318047009628040828a6b00fe020c54784a30b0a3a64a1380a512ba2a6c63889cf0e8a2a7c7298a7b077a2dc2274ca6701022b3c5518a8b27ae29bc59e8b5a827702045678aa3020a29ac2748aa7017604ea274c10514d62b3c55188a306b213a2451c8a3159e2a8c0828a6b114e263c05d8b8503dd263e0408acf02762a8a453c8a7159e2a8c02f80610092018c023804b020a29ac4378aa71d022e5a453cacf0fa22a8a451cb3d154e04145358acf15460d7c5678aa3020a29ac3dc8e81152521165da8b2b159e2a8c0828a6b114629ec4538a9f0dba0d7c2274081959e2a8c0828a6b0102211455388a3114e29ec7298a9e908b02044179341159e2a8c0828a6b08f232f454f884114f502060408aa7020a29ac5678aa30d9631fc2744081820a29ac5678aa3010240c2052c07f0106128c4c78cfe81034d040828a6b159e2a8c365808100fa01fc18a835906c60d7c1a68a6f14ce29ec53983c1080e24744648d830ee6420c54381df28ee02ec6158a8f15062a9405248398e4e0e9c0a348318756156c2318fe505dd1dfe36c8c6a894717c49a042a1867e302a0e6c0b71aee07348a74105820a2f2a10ec3a5247d05d60228649206621c466941499dc236840ba9494820b2ed43bf81050f7a29bc0a4821d04721ee41c68a92843b1fb454587e11b9e1ee41318a92829305245438105153e229c02f80610092018c023804b0efe280434f8a7f043a2a3c8f39340843b017c030804900c6011c0258a0108ee01f4041803915561d1465f898b151624d46e78e270892128a0a4c7bd14de041454f88a700be01840248063008e012c3bf8a010d3e020403e814911d20a8410e803920162aac53d87450f7232fc54989871c3a31c4015881314ce0ee41e0833514e63924112421d829223a415089350f7a29bc0828a9f114e017c030804900c6011c025877f14021a7c3f6821300fa020c5c28aab0e8a1ee465f8a93130e38746388a7f043a204488b84a685431ef4537805f00c20124031804700961dfc5008105153e1a7c040807d062a0d0c11281eb14e5087653f8045165d05260828a9f114e017c030804900c6011c025877f14021a7c040808313161e243a29340820b13a40828e0d14f504163bf821307ea1ef45378105062a0cd418f8a6714e6476c0228a610277373c54541058f7a29bc451877f042604149fb899506f60e0c1dc8a77180e34941278fd3199206c410584cd26c60a841bc87e9029204ea082c7bd14de228c02f80610092018c023804b0efe2804040807d123a24644748c71020a1a4434c8a9319462aac4188cc7037229cc0f5821c9063017c030804900c6011c025877f14023af4502878719de29ca3c3c343215d041649a88e9119229bc02f80610092018c023804b0efe2804040807d00fe3c6c11281b903be07ac5398343186a0bb4060809d020a299c8ed80b7089a29fc5418a870af639722c9c48f0b251dfe024804b00be018403180470efe27f43dc8bb48eff1e1c0dc8aef108a29fc4188aa30d7a20e454f81830d6e2f643bf8f1a97b3020404188e913161e245e9c82f189920e64188aa3000229bc23c8b5a90632f4c41c8a9f0f6a2a0c4fb8bd910722a7c417883d107620c453d8a8f154e1754393917697a72f4c5eccaab0f621f5c5534bd3908a29fc35c878703720124031804b00c2011c02f8aef140a020403e880917a62a7c39f8cbf1316261c4748c711e36088481a8315064e077c1dc830b14e52f4e57786bb04721ec43db8aa714de1c9c3ee8d9a97972b3c5514845a31608e241cc84510722f2c55347878f0e2ed659e8aa68f0f1e1c2744b2b951e20d49a048a3909e20dc451478795de2b3c5518c0116560bb4177831506aa0d6c1bd8a7b14ce4fdc5e9891f154e26345da8787153d2cae5678aa31802084c5958a6700822f645e98c1506aa402c3e98b2f0d9229fa60acaef154e2ed454f87871326228453d833527ee26541bd83831a4a29dc603ca7307821f8c5554bd3959e2a8c6008aef08f21f741618a9f14ee29ec3c38335132622844ca8bd3077634945394c0198022a7c4538aa7058629ec420885711450b0e1d282c2980311e43618c3318822a9c547884f14f5) (ReplayFast.packedGroup 6 0x49658d8b1110ae213c5918479164d04365d59399178d04163d88ba4814b40d48fe881481031ecc5d4407f86e60ddc0a08128802b005452d80a50af500ce0e989390cd900c69588807059638b2017c6b31a4500b64c58d66802b19ec0178a47005a252400a84a3147d00be03f8a4f010228dc364947714be04940408a37005e3e34521402f802a28fc03f8a4f010228dc364947714be00b44a48a3b29ae15fc50f946d0ad500b603f8a4f010228dc364802d146632d42e7802d146601fc5278081146e00bc513835513d500be0168a33002a28fc5238a630be201fc5278081146e1b2401880331d3644f41e68871090e287c0258a2a805b23140408a37002a28fc03f8a4f006200bc0828a2b0276291c0168a1f28da289c18b82fd1b0626f42e78c5714c500b6016802f03220c842c2810c82770414472807f149e020451b86c9006200b4a3b8a5f0f7a289ca368c3319fa28a452b8a23047235bc1c686ab14950416462807f149e020451b86c9002a28fc016802f22760aec5118cc7143e289c0828a470b0a2092082c081146e01fc52786b11145020600a8a3f00fe293c018802d04720d9c04085810b12291c50f8fb70582419c5198a23057a04144728d6f04420cac18f81b9144e494c5154105802a28fc0408589143e08e403f8a4f0b02291c7db8a330b9e298c0188bff148643b45138c9514560d3c7cd8cab0275020600a8a3f0b9e298c1b3849b00fe293c01780330102287c8338a230d6e041452385f11ee23a72082c36700fe293c0408a1f20ce288c35b8031005a00bc7db8a33020a1af465582bb062a0ab451540818b9e298c1b3877d0472005451f807f149e00b40178033010217c45218a471c4e3e9c224809d0582129449d88b702160c542d58cab0fb61062160c3670d221adca3b8a230582297a040c015147e0d9c24d802f006615a44a88cc3126e0cb4513839b148e3a74354808114950e6e1b3807f149e00c4016900b146642ac511833508c90cb60198015147e00bc2b4895119860d9c03f8a4f006200b47328a2b0736291c7da8a33280a0cb451184658d6e35ba1cdc033002a28fc2e78a63005e15a461689bd12a224dc1b3849b00fe293c41f8e9d0d521adc5258a231b2653621b3ca5708f2297c092847914be01fc52780010ad500560528014827704ec525415f8d92513c0af4015802a297a160c07f149e42ac2b54015802a04963dc8a4a802b049400a8343144e0d9c1608a4710de228a160c125002a0d245198343144e01fc5278405143e119451186bd113e28dc016802f0b36209446582930582295a1b3c07f189a293a00aca431456049418a807f149e1af4018802f0fc2298c3ed8a5f06ce00041aa801507361fa493043678fb615ac52f401580021f9400a412580fe32ac527408180fe293c01680330002295c35b85351446465c250407f824a01fc04086910f9909c64ef86fc81030d9c1388081024a01fc513847b09d30d643e8447b824a289c1b3897900fe288c23d8cd3145511ee03f8125138a287c4858031005e4e4a138c979121619f4092807f006200b43e687d10d9e1b5c18a8a57144611ec6b783491465049603f802d0066296c11c87b10f6e1ecc52f8a2714960eac3bc90c9146e287c350859f06ce25dc62484a5089218c203fc07f14b609c409288770af504965238125120a292c4538a2700fe296c3da8a3b1e6a0eac2bd412590b613a403f8a5b146e166474e81251265216e03f8a5b04e2295c43a857a8b1b0d4463786d303a20e8c60f44e984e2229c513807f14b61a4434d86a10d461a5452b8a371446292c0e8835118de45043948e6c84e3229c513807f14b613a452f87b3149609c4348869b0d421a8c52b8a3714461c9c0e88f37047109c6519807f14b616345158323006200bc01982710cf116362748a5f1466229c513807f14b600c4016898f132a288c35189fd10b6163452b49fd89d2297c4fe87dd145d27f603f8a6314b6265451186a309d2297c519882f00660ef4a1987d914a526564538a27120a292c2748a5f03a21ff49bd498f9466296c19c8337143e288c8ca8238920b01fc3d98a5a89d301fc27448a780fe1edc52d42c188f2228a03fc07f14960b042e78a6300fe292c01887b90e8a355452f8c0d10e21f744df8a33237a28ba03fc07f0cf7173c531407f80fe289c451807f144e229c5118031005a00cc23c887114ae28cc3a2869f065619ec088cc171add01fe4538a23006200cc03f8a5f08f2216443887dd14ae298c5198a2f0e8a1a7c48291bc80ff229c5118031005a0444531886110ca295c519869f00fe287c19a858d9ade2394092cc2906cd01fe4538a2310c2295c34f88650072291c03f8a3f0066033c51b8045024a504451d8a2b0b1a441c4998e9c8223229c511882f00fe28fc018802d00660444523887910fa295c51987450d3e19ec4bc8c0d0cfa26fc6b78813066a0c7c1dc8a1f119e28aa088c6711486373c8768a1f131e04443e594a5223652f4679498f806200bc01987d3198e0c541aa8a2b14660f0417f89071b06303448e8d1514ea294c463c7e70039229e45391c7144d229e03f8a3f181e228e3de8a5e80ff01fc52148459e6e073c716457b8f62297a03fc07f0fb6297a03fc07f09d31ec452d407f8fc2298c03f8671006200b40198dcf09d2389c2e084491862)))) (q (q (ReplayFast.packedGroup 6 0x13ce7ad823889c302e49c8805c8873074436c8f36850b0a1411c44298472104e02d8059199908ee3e382390756432463c85550aae28c4116813d08c602e40368fe50e62017460981cb028e1b9c17493cd26f608ec6c4828921ba094c279428d84720eac14643db93da24fc689800c851b0a3440343ad8da23cda146c731075a08e2096c46309f500be01787db051a00bc3db87b304722bf45cd83ab070e118c0968fe5105e201a1c3c23907561552096c02f0f6e2bf414682390f662e6c1d587dd166611842318b611fca1f644039113173e04b402e8c1303a61a4441882e9016e0c5455f8de10b3e26644d18c71119a0e1c5d08efd206a2c6419e8a78870f08e441880b7013a1f74781887510e619142d9412d8f662e6c01782390f6e2bf41d5812c851b00bc3db87b304721f6c57e8b9b050b0eac20941f38fb6380a017c7b30f621f1c11c91d9177e2e943f08285005e07cc1ed8f2883e71ec411c87c723b200bc9538acd0f662efc0f98285051a3cd45b7859f00861bfc3f09219070e204c4de89bf133a26342148bd70d661b946f0878503a21e0418a8e6688531ec411c87c723b21ecc5df83db97d61cda1c3c7e517a21f8425f8387047100be25f81f3050a0a343d887b3177e1f945e887c70fc248648ec8239244200bc1c3d2a50de21cdc39480b91d2a199493e82ef16820dec0a583730b5e22e42f6921c805f1f1c3f0921924421ec414687b3177e1bfc11c91d9102626fc4c6802f025a1cda017c7c70fc2486491087b1176608e43d98bbf17ae00bc79a8b6e851b1ec43d98bbf0fca2f4437f87c70fc2486411c85c109f217345d992210e6e2f5c9529035137e26340178b6f08c21e343e742858f621ecc5df87c723b208e4146838701720a121c3c55704710a363e387b10f662efc8ec82392236074c37b41f38f8e1f8490c87b10f662efc8ec823903e61fa498e9329067a3a0c14285c92236074c92042858472304ca52855483e71fa43e387e124321ec43d98bbf0fca47640f9873704724c7499481f5050a17242aa42858e720a1492041f589ee199492041f38472016405c8e950fd21994971931c83e31f74599402389b6008a0c6c28504f60a1c02d8f8d0fc21f949538e2708b60bbc174806d030e06dc2f686050c02077c00681f527c206348f78827243106367c6827b050a389c22d828705de01b43f281b700b64a9c17481870c0a180400681f527c208040ef85ed062a4c4c0c692f9137a360c6bf82f90cee2c7a0c6d2a7050a09ec143805b1f1a1f943f0845b05de0ba403692eb03be061c2f686050c024be400689bd040207d46bf855127c21ec41aa920e830f17040b684d10a2201d4325864d08523a920b6c5c1124901be0c1806e824f1ca4337406f80de2f3a041cc0d137e2f543a281271762027c04141278cae2c2460689bf12ee31245ea8745172620243388ba327361f6c5ed8f29102623ec5fd867b164a24a43dd833d17024f4c95385c11f1a442c565822d27c22db45758477007a3d54253844909c2156c011843900d9040e43483db1059030e386870b0941027e47091d681271e345d1400598321cfc3be81bb03be1fa4049898d0f0a25fc00286f481272cfc4df92b7127a291440c8b57164a0ee49be4005851a1fa459f853516da14cc2968bdb0e7e1df460c81bb141a06b41248093137a26ec4e08d831afe26b44bd89630f764adc3798b81000a10fc69f8bc7013e432456580c30b76173c25088bd03e607c41e740c3959628343dc87f7177a0e1c09e8186813f446c3dc8bbd08c2530a002c73f12f61bcc4d687e9167e14cc2968bdb1832283400285b109821fdc4a08387009d024e52288191cae0f2c0f988e30af500163f48b3f0a6614b45ed873f141a25ec3dd92b70de62e0426090c91282234c565804f0206001433d80c3013e0634093809302d926563db8afc863b0c7457593971649263e62382de832701b41f6800d03260a8c9754951a60a15c24a5cb4f12622ea2488cb99203e2d2a482c7451a8e3bba45bcb9d17322d84735858108ee2afc73f8951181a394c62e432d865a2d7a45acafb15ee406455845e18bc20072458c6a516c122a64548ade915f2eec23c8bbe915b2edc5a78ae3086a2c02110d2950441113e36e8359089d22ae80c8b6491532d8423b8f3f12ee22bc4a548a785c61ef404443d995da20d45704047819a0c9417f4015802a011c1ec48a5802a011c806457d802a011c2be450f808e005428748a3808e00547844891808e40fa389c0470e25061e00a8186911b00540238bf6806b0054023803490b7005469642b5802a011c15a4091808e024229cc015008e14e2001c047002a000a3bcc015008e24420b5c01502d51ac60238ef68cf700540238f448c63011c00a8ea28b9f00547424005802a00122bfc015008e2fd22bdc015008e22d22b5c047002a22c2081c015008e040a2b4c015008e22aa032c015008e0192290c0471159013e023804e894b011c45444a3808e2232250c0471149121e0238a8888f70a14856446597922e545b79295159a0334292441992622ac21cdc32506ef1ee45714367969a14845a4432d968a24c455c42c18fb62c6215bc6a511210ab63de8ad0826f1a940f58e051e4e11dc09b422195da2c9c5e48b6f2436383a0a0caf70f7a2dba09dc30f056e0c2a094d081101d) (q (ReplayFast.packedGroup 6 0x1a440938aeb09e22db435b86a517aa2f1c0ddd1bf047227dc9ed805d017200bc2ab823927b6446c5d14127846a05348df8691047207446348235029a46fc0e8802f15962c9434884bf0472010c0938ddb027a0d2c2318b5704ae2e4c0dd822927b6307c93e82ef21de052c59f93d90bda28f20ddc14d046a00bc0dd4257a37e08e4348834b04fe06ee12b81ba84ff08e46ed845b08c653cc0e8822911ba4f6c60f871b13da49f4132800d138e04aa093c02f029a2db411a91bf03a21a4411c8bc701a21a741a88bd50452049c424827f229d049e01791bf047207445ea8229024e0afe2d88556824f00bc8df80d106a22d5c11c81d117aa049c114927d167e2c941dd8315071e3a24157823f03be0be415f8902871f2cfc8df835116ae246c4d692d70dfe225a15fc9ad14824b5a114c2390172307a093c463024d05360a691c7046a05342d48691051e08a204ac93101290a3e4ed87bd15622bd467c8aff0322213c3be89d904261f4c9ad8ca3062a2bc480081a712622bec15f8d83220203042b885ed189627044e189631142101c201828f071e0e443f9819114ba18cc26c84ff0b36128c29c42bf909e24744de8407080621b44098cf705220e3c03288f9057d08a611c814d13b608d43de8ab10b522bd4348802f04ae2c1c4588039034e1f4c9ad831515e2400445e8afb04524204a2c81cf0ae2030417d8f7f1b062bdc4de869d10262c0c37d806e84532c1c4ed86911e6a08a42ab804315ee1a745818f1911b2368c0fe8eea91b315c48ab8fbc917b00bc3b98d83137a204c57e87e500dd22c63de8691012a202482c489d95fe2bec05e8d69185a26f44e78afd0fca159a426c9db06be38740218e7121564a84a214827988231845688aff15f62ac45788a071a9a02f40668d69160625547d9890b1cb11e3e3c78b628c2b2d1435b8b54843308e4333866908b6072c7578591109a18920a6c69109e6053401c81a719f208e43488cb50fa60c543e6882f046a1ef401786150b66118c22d8cc706b60a5c1ff882704322b5c56983c1113a01bc39c8f27050e09ec0ef82ef25d601b244ec7e515bd086611c86910fa60a5c1ff8cc70072069c67c8cb5062a1f34417802f0d6e44245aa8b231062007410c806f10e72fac737421996464b7479389c3043222847444831906208e2413c23915722b645b58b13168a0af41e08827106349f405c806d1cde017403789b72591209e5a2801d1d1224740848d831a362d7a0a6c6910fa61f3411a87bd09e205342d98355110e1f844788b6110331f8435b8ade8f9f2d8c57086b7175d1e3e3528baa829b08d43de84f1029a000411c895b0172155c6588b9d11622b7a3c6c8c91b06169c3b1878195662c4c5888ee515a51d8e17e91012719169e94882fb163d053611c86910c2a118c5688af70d4a2c0c055814d29ca3a9c2d3805d0ebb08e42ab85cd15f902ae3e6887b15ea2bdc57f8ad10472328c0d3845b08c61f4c18a882f0cf63c0c36c873b127e02ac0d881c91f6601741f680b520ae25b2055c09d047202ac9b18ab10322166c01e810f118a31c440885ed0ae202f230ac6910fa61f3430a864515a22bdc23786a51605191611c8a1d1165185634882390cd616cc17285588b672b4457b86b7160d13c634884f2846b1a44017823917b618545e48645046a2bb435285b2846b1a443e98bc90c8a08e44ed935b0b521c2c5eb869d16de11842aa8a1d046a13c47c68ba489e3222c3f085e6846b118427c84f1046a3cda385c7cd10f21c2a386c52d2885191690f8bbf0d261a64639906915d918560178bdb0c2a487c34890ab198e1f4c47b835b06aa31cc619870a8c2b00bc5ed86910c8a18544ed94050b52141467c870b9946019a282c239097e00bc5ed8b0b23162dbc2d48b5919560c54a028b27189a20bc4ed8acd0a0a2f7c44393550e162e540668dd1194a11b45d285ed1d523e9c3f287e90852061a385c239005e2f6c2d48c4d0a0a221c8368ba4847b0a0411e46f7972a033418d8bdf240a35a44aa8c2d121626f417e881103be2272337c1f91c7d18563228691047219bc67c89f723161b940a694e51d4e169c11c855722362e922d3c05729ce09f460f414d84723134237845b231627dc6518cf919561e3c3b1893f0eba3c0c0a68eaf036218940ea83070aae015c04d85a70bcd05364ef82390aae0fb40a681d51b3e015c2b886150bcd053611c94b500ba332c88d814d06f21faa372c239189a11bc22d918b16de27dc6518dab19f220bc6558aed161619ec78186d9127e1b947d983ed0dee52d402e9057016a0d9237bc23926c602ac189896c8dcb1cec04e8bdf176608e40d8868526c602ac2b98acd268648142cd8c991af2204236ccf0329ca1a240d881d526c609f4a738be920c215c233dcc4d04721cdc3c780b5015e1a24102896c8cdf2bb411c8bd70d6e462c5b746458d2208e40008bd721562bb435b85b39eb62dba14ac29527e9141e28384ff094d14ce05b834105d514b63698511867e442a27dd51724810f9611c84632282350402e4389847213ec2ad42c987ca0e22158cb6f172a486c15b82b11ea909fe02b805b23b20744417823900e2073442980430da61cdc1648f03296a08fc88c87a683ef07dc13f44f78e52174c27b44fb847202e439b866d03a6420402e84f78a8213ea252c8d90949) (ReplayFast.packedGroup 6 0x461c0c1896e914f229c0d349258fc2392a48bc35b0b6912d61ad87d308ba12d493c48ada85e0b8c3e088ac920717b42b791fc91f7007498f83bd1b2103be0778c3491cf16148c041dd958a2eac23c89c11386258c450912915ca02ec67e8b8d23fe16140ee43ef812e0fba38cc52113021c6246ed289116340f49f148af978a2c8c5748f39271121265ce8b9f15be0dc455f417da03a069c0c1817d181a26fc53c881282fb069c80e8b9d003a060c33a867708da077c2b785730bda05fc0608c6d0c4226f47698d831fa64e1c2a892f724de30844b98a5881df3f4c316817d01dd2116a8889c4900b4d945b5859b23e5185e9ba8b8887a71884a8f411b817611e41e984d3023601021abc30316450a5605b8e2d100a0d5a0d7c6171b89032602d904c818b00f40f58325010a439411180c9018a239c4728c2917fe3cfc6c582950de206bc4464801877a484c75c47f99b223bc23f9cb65169e215c4f38def02691146641921e818f15942b180c708a10fde11c81d30cc60fda1abc35723251d7e036855684cb016c3ec82648e432d2c68d8907131a348c6b38ae08ccb1ee45b28b4f15c62b0c11c81c30cc91bee674803919d9196611c8bb327621d4c4c888ed1b52196470546a998e620bc11c87b915862b8c5a780d51b1e070c5b2866597521d4c29a8991124236a43f894c681ab1ee458e8ac31c4a03540a6461586b60d548558cc704361c2a0a6c7b91586053457145798f7a0782285c50b0471151603b807328f90a3e147870a8a730ab4576450ba3163eca278c1a723c62042267cb070f8222ba211c94b158510663e680bb0fa621c41b2438b957a2d246a58b5e85df20fc71c429fa5ee2ebc5b18e1915822d34570803d0ebd08d66048abe83c3106457a41c5847202dc8a781278bae444460940a985ce156a042c02f03c202a409386910472021414287dd0fb21f5c6cd40858152049c3488239010a07147878f35100221120e2c12701520214886823913b602ec348947708f208d417781a70a6213c400e81c50e42060c3ed8dd91d2226f44e18d8311424fc414f935b184e1604267429f8472049c348947705de069c278801d0152021488689db0a6208d423c81c50e42060c6ec89c311424fc44e08963137a30b46c180bb0fb63a44021838b0a160d3414f81dc838b108c11c81270d2202a404287fb0cd2199c0e781c508c6116c02e80af0aad142e34e8d53172113c63ee812688332bc420c8afa899f2b045c48b1b019a54ca211c239024e1a44a3b80a9010a44341778531034e276c05d84790fb61f64a1c8e91265a26f44e18d8311421f741c5c1a7073e3b52177c7d7024d08d6886823913b602ec348947708f22adc5a68b5516920d9c5a2859b0d3a2d4411a87d7034d08d64ed8ab7238215e46508b11019a35a44aa8c2d121626f417e850b102102160938691010a08e4093869128ee11e405482350082134c2d9838b05dd0e4600e83bd14324e121c5c4790fb2060c6a1823928ee190c3e681a70a621f743fc87fb003a19a42ab81b9013a37641be898e85df185456b4235824e11e48c382350d6e1f6c56f4235824e11e4348823928ee02a408d87db16c1046e08d84d28153049c01780a9201245bc11c869128ee11e43e08b0715fe1aa43558af715a244ec8f880bb0c863d245788ab10f22069c4988af483c331f409340a9824e02a4093802f18f902a63f68691047211e43ee947712ca007405487cd01761f4c4e4882f10b232347438cc7062a069c6c783bd0716042411a88af175207845714235846a1aac4ff423595d21a645e240a9846a1f7400e869112ca51dc23c86430fa631fc66381a706b63a1c17780a9122e4d92177cadd0d562e42054c2ef175e49fc2c280a885df1aac486893115a508d6348896528ee1fb44578b8b0c861f4c63f8cc717820d6c48b894b1639049e3488235024e488c90f8c7f0f720bbc58e9223243e2b8c1c8835506b62b0c2118bbb191a1a7c5db8d8f1c4a053406ac03901a9053671287b917762d3c58e922317821dcc6c1891d0bd2053400e44238f72487c911839106b62b0c1aa8b4f062a2b8c1778b1d0d22086c5db8c8903d643f48998ba9178214c41e08cf11e4e360c843891d0fce338210dc7b906b62b0c1aa8b4f21522b8c58e8c33175203545c587cd10c22f0410d8bf918aa17b40bf8e8b22063b1c310421b8f720d541ad8ac318662d3c5d4884f01aa2e2c3e6886117820c541e08f23135a2d945cd8e31169e1f9410d87e925ae2cda06ac94b01aa069a1c8c6910fa50bbe911921f0d22331a0a6c7e91735049e11a8691029a46fc0938511046a05348df81270d2200bc57584f116da1adc3528bd5178e08e44fb93db00ba02e4322845b05de3c0c0e593e907b651f449f807729ca454c5f487a5059e108c86342ef847227dc9ed805d01721994205855684af123c7544127846a05348df86910472049c17684f304ad0bb605b835703a20bb212bc02f029a2db411a91bf0472049c05b869115d61adc3528bd5178e27dc9ed82570396453c177866708b63cec1c788850432207c4a8438f9f5e4ac4267854485df08e40938691005e05345b68aeb0d6e2f5411a91bf0d4a2f1c9ed825713ee0174332827f9d2a2e8a12bcb6d15d61a945e382390d6e2f544fb8691237e4f6c02e840b2191049e017814d046a))) (q (q (ReplayFast.packedGroup 6 0x16c40c9810717662d8c8e78b4d175e0d0c6638cd31956107c4438bab12be262c3ef8a25029d041e07187c5002600b42d881930472021412d818304021e849b28b5516d60d0c669818105d6064401e859b1956221c060809d020e2f1440f88cb1a7615ba12dc0130f8a1f7c3f2888719a6392a100c0e30f8a004c01685b1032608e49ad8085030608040a087992392166c12d86bd05e253ba12dc59b0a6a1bec36684491e0a24dc49a8961131632cc71494e28403060c07187c5002600b42d881930df608e49ad8343198e334c6558939110e12648a1881f0fc6477c2b7801d08da08020c9d35b0a722bb45578ad915c22ba456b834319a63434655888712c22b943ef898d292d00b600987c501c64d6c04281930686334c65588870fbe207c2b7846d005a2bb456c8ae115d22b9c572924b1b3900b600987c50326334c44387df0306331c37d80e3010a096c5d98b63175a2d345d78703083e00b212dc2390326334c00987c5110e207c2b7846d0fbe060c1a180e30aaa118c66386632166007432f8cab0016155c63c806d0df60214100936516aa2dac0c88335007a166c0294201957e02141008b6f168a3ad45b48703066a0dc2100c0850a6a00f42cd80db1fce2d420c9c7c5124a064a06dc59b01b5064e3e280130472038c2aa8887189a1f3400587c51c95004e3e2823901c64d6c25f803919f200ac7da8431034e1bec00985570aaa31e47528463279a19342f686070bfe003412d801d0fd6064c10082a705460aac6f192d30df908063d08539001a021411c81e500ae02bc16b820104be1dac0db92ed037226f4474825d0f7a4f2c57a8cd715ed09769cf8acc83270d0c03681931e9d096e00683e102aa0d0c7a7806c82ab00341f08f4d03ca02bc0aa825d06f107960f28fbd05b61252009c0e30f8a084411c8cf91f6a1bec01c81a700564d6c04285b12102175c31d85c10ba615c4009825b0fd61e6c29c87a11a863ef42ac845b017e0724964825903be0814183830906f20dec8e487f716de2b345e4803d180625e433e8d6f16b11fde04287bd1c0e1fdc6b18b028f370d0c0e990b284b708e49ad872504b60d0c019425b8e4a1f9c11c8fbd075e156422d80bf03920b52108c23908623ed467c802b0072313466987cd0fa2084436691992102116c3318fc50f360c1c96481b704b61faa3e2c23908f2316c3e285d510de10c410847c58fae069c3ee801d08f21f640c18c5b0fb61fb4071935b0cae40743fe8adf0e0f2d2c042802f047215348de82bd137e270c4c688a11ace1e247b687c50e0e3b345d6470789be46f44dd897b11720ef438386ef06e60e044fa804e8ffb1f6c017805e81c708e4042802f01c61fb423c87d90fb61f743eb80bb18b6070c0c1801d034e011480e8149098a0d0c6638cd30dc61fec3fe86710aaa0ba422481b900be083e00e8b61041e2b045a6860915c1083e56f8535041a2adc7788b530b363c14380820f1c1113164d7931729264acc10684ce81c708e490f8343198e334c0c080eb12fe31cc008898116de038c9d086e3098a207c41090f715324ab2262c23919a620bc25f81a7110e01c426283b9081e3314998912708da484403640e3a43e06040718acd1766166c5df8c7319a620bc0429405056619645ac933d034e503c8bd818317a2348c4c58987126a31c49e291889303487c11c897f002231cc0c080e319a620bc66380850f722b0c5b28ba90b36108ca0282b30cca00f499e81a713021f945cd49818a6a2cec5dc81831a46262c4c3893518e24f1425344238f72459c3f2842292ff08e490f81810182334c4178cc7010a1b0c7508e0d20d221849d082b3008a069c0a4897f0f722b0c5b28ba9169e00f42cd8335104a232c46288c9181a31c448e911f14ea231c5dc41818ae230d46648573030234024bfc239159a2dbc5d98b59268600f42cd83351e2e021446588c5181a31c488f8951a81e2f4246dcc39228e154245ac98b130e35fc638911e817b473c0d380bd0f7a2b345e48b6f172a4a5490290a4817b2bdc05e8b78915702fc85d47ef80da133476f4771aa423f12281c6d509e513fe4b08967131a22847148aad118e2b9a26cc4f51f5600fa227c5570aaa02742818fc48847063c5cd40958f7a2bd4558809515f50fee1fd86cf19f213cc021870d155e2b5c56e8ae112621dc40d343fb85e6487c71282b3089e50740d3843b0f72108a159c37715d906ae89e810102ce3b9c9d08ac3115638920b3c8b51605040643d8239227a04020b2c239159a2d645e4913d10f62dbc80c8b95020338344d887cd243e118c22d930c81f302140c18d8b1afe262c7b98979121607ac0178325180a0bf41fd816702022d4c3818cd10f060acc26c84ff0ad6236c4a180f9094104060f580850306362c4bc890b064a0bf406680c10f7a25dc4b181010fde1c0c7038b8f201615c44a88bad0bda3bbc5b44101810a060c6c5897912160c9460281eb05fa059c01783fb1afe262c7b987bd0f061e1426c84ff056615ac46d8943094203e4582900b12a2059207cc4ff09b207ac0428d8b12f2242c19282fd019a00bc1fd80c10f7a195c33e897712c625c44bd86f503560314111810101f214dc313897f12a217b42b88b5e92ff16ec31941ab835606fa4a8c4d30471250617981eb220a2b144988b8c927b487c1b28de69253) (ReplayFast.packedGroup 6 0x97e11c800b0cc63f143b890990aae102c9464079813600b411c84bf17d6333402d81d3279a097c12b86bd1e320a5c737926700f230ea12fc02d0472026c5f58ccd00b64f340e980130092202407c819d064a05ec042825b0f9609742b88fc50bda52f43368c970ba24a4c0c186ff0c05097640480c1084e17b49dc425b84722fac66682971cde499c0be8c3a833b08e465587d105d6221c05c8ccd228605f640b8fc481f30c94404809b02f60124021802d002608e42af808507ea402c1aa8d3719561f4c175809d02fa00f40ce80f91766125c5e493b10b3607ac7f38d992051067601e809b04720bac04e87d319560c940bd8049005a004c04284bf175e2f142cd81eb205203042b88fc50ae617b428f819d192e01cc3f392af04c219b207cc25b003a1fa43f380f91739096e19283c703fa159c3f2932a83fb0f1c01e8325010a3c9c5fd923103d6079c4de8ecb0b36360c49a83cf0a0e3ba4497857a82fb0c940248043005a2dbc5b58eb501f207ac3a287e71e4e053e1e3801c813705ec024802d002608e404d81c308da053c3e8882f03fa069c0be826f05662a149d18e7b032e31cc0428201046f0c9401e859b094e24cc49a8c7117fe262c113801d0fce45ec0c18782844f29147768eb0840331cc9d88535113505f60fe81a70472053c3e8882f0fa605f433880130092026c236802d038605ec0428887010e1f643ed87dd0ff60ba40c18e410aaa06e44de8449126a083c9b28ae9175e2dac2cd8f5483fb08e40a787d1105e05f401681c302f6012400980850fae07641598c730d5207f20a7c239005a070c0bd8049010a0d540a787d7056631cc37d866503fb2dbc5df8acd0cb22d620a7c355047200b40e1817b0092004c042901d029e31cc3328066829f08e401681c30fb62e640428013005a01240bd823903860c541aa81a7203a1f640c187dd003a154472089bf131a08040ef89c112c626ec4bd89bd1b061f6c3f6809b02fa124424783571d6203042b885ed0c4201cc4d381fd05ca01b40db824704ca119c2aa85b1029e4d945b5859b111d053e0a78c1b0e0e2b8a100cf2706ae0a7a0bec0130092026c2368239005a070c0bd80850dc61f4c3e6831506aa20bc07187d90fb61f743eb817d24d905ee024802d002608e404280bb02f6471c855835918fe026c0e193a10fa211b441781fd125615542d882010fbe1f8c0ec917b0306007433a897112ee26b44b18cb30f724b5c5a7420184720124009817b2156471c04d8c7f03fa24ac2aa8359017600b40e181ef084601c42e48ba4833b067428f90dc83fb08e42ab84d90ab1067611c849518be4ea42aa8571103e36ba0bdc23901760124021802d0026487c36b85a902f600e483685eb227e06743f593fb199a073c933827b050208fc22d81f91f8a1dc441583f106f107e678c81f903fa3e740068d9f0ae1067636b85eb1fe24b4c39286f9260607e48c7417b805a08e405d921f0dae249482c4049805a08e401580490176276c0ac921e809300b48c3802b002608e48198049243e26bc98b94930fb21f743eb92c5030600740d38577041a4aca024c239002640cc016802b010a01249628fcf06c2069c8f18cab01c2054e3f48e4a81c314e400e85ad15e23ccc11b8b02809308e40099033005a461c01580490fb21f743eb8183003a15440d38577102626f44dd89bf1b0635fc45c898d0112037662686bd0ff637742ab40898aa202140ce85e5270e04e469194e30dde324461040498092229c04487e31879012611c84bf04ae3134443881d00920bd40708de281132c2c04487e30dd100b60098239010a11e40168fd9008a40cc90f85390d9e39f41e681a702f62c9c5ac8b0b01ba2f246d691a51c95037611c8479243e1b3c1e68cf91fb203744f686e52832155c08e81531e8105ee01684790472004c7ec9033243e1b3c3e983151cfa069c3e683cd19f212cc29c80450f7a2bc4800810708de03744f680ab28322bf493d8f40820f2c0c0f58f270203392c3f293a4805b11e40098101005a41a436e828f243d00b623c810100264bdc016921f013611b40718f8b0d861852071c2b3150a02149d081eb0cf225e448582f901c61f8c3f381a7191e4d52071d2db0f72459204dc2390ae600fc4d5856e805b004c23c8101047233e43678e7d12da14c40d3893d12b6191405c91ad0892116c7e287710aae0f4c06080ed0b62102c27e808d03722b7c55f8b6125ee021401e802d163648c4872402d807a4bdc042878d0b36257c65c802d11962314661893717fe088c7aa85a7087e121c3b189dc805b4bdc3c088251d6e4392009c0e326b601143e28013020e00b446b86cf1cfa14c466387d30a72350c8e781410f3200f42cd82010892026c7e280c102f62094a77417b807a39f40d386cf010a232c4628cc3126e31c47aa84a908da149c2b785ed10221cec0bd92d321224a520bdc7a90cd20abc0dc8226813708e436787d30402116c2318cc726b60f6c4f680eb07da415c1b585711c7a1a140bd809b0cf61b62100c2390d9e1f34663935b08de3b0a083c23902923a4c1a7841a805b004c3e2823901c600b41a48cab0fa6041c36681938016392a083c23906921f4c25f818105d602e407581a509f6118c2aa84f90cda072c17380bf1d52122c8b6800d1fa60a6c1c2402d80261f1407186fb005a)) (q (ReplayFast.packedGroup 6 0xf0456e80a5171a00045c8850d225102965a483c1101204dc9d387e5170d026e0098095003201243dc809b065a17c405e91c7014a4bdc00080e1290e0fec4a08d6b12a902f64a593a2814b471c97b80a5155e2adc9b2839318ae2b1c4de87e70fca360c11a801c814b16042f889311ad22d5456b8c2d072626f4820409b90122ea45608b6317122d348e380cd0b122e6451483c12202374c3f294911b0647fc5d689bd0002029204ac7b9002600640248355012a026c8e380bd15822d8c5c48ae1064a40645d586bd27a616442368b991ba21fa40a740bda38e1ee400980bd157a2d7c5c88add0b3614d401189bd170e1f943f4818317f60072011c03d064a021411c854d1b0624d46bf83cf1e0a129c283843d09b6008c493892d076215ac23e8751098502f61aa85f1017a26f46168cab01c3239c8c08581157102f64e78959118e078a04dc7b9274638940cb91d316ca16248028c2d137a273c5cd87e503c502561aa82d91ca63b9c7c581ab0565012640480490f7220d441b809523c614c47738ba8812b20bc80587cd1eea1bea024c82f0092402c3e68b590df61b0c36e83fc809320bc40491e3176614c470b884318822bb436181648033487c00c8bd300921e6490f80190d7a05044048013012a2c2c5ca85890dee33e40fd8cb50a0a0d9204ac0490f32487c00c86bd0282004c3de8afb0b12026c8e7889d012a394c413409b901233e465a9001117a2bd2024d21f00321af44048013097e08e44ed83cd0fa631347d98315105e077c3a1845b01361ef457d900115ea3c9c17c873b1b0632dc4de9153252e315ca2f91cf0092392a04dd21f0472006435e89db00263ecc3a1845b03be0f34626882f0fa60c5440484bf26aa2e545ac8f2705f21cec6c18cb7137a454c94b8c57174a517c5d980498fd24c8200cc141243e2024009801919f21b3c8e7804913b60f343e985390a620c5404d87bd26aa45c45e4409b901240040834049a43e33e40098085017a00b63f28e4a8033050490f880900261e8400c89db0f3200b400e83c700922c2c419926880931ef418d8bc929222e52016d21f0f4220243f487e7174a49743de8833073a400493440199012004c0428539114e00647db91e324ba1f9c070401982ce1ef49878bc8802708e4009802d009205ec00c809b0f32487c0a081fd0d9a11240a9825d105e064c3e6425d895614e401e87a1010a03840d380390fbe473c0c1859b0a6a12a44998c291b1618420fec4ab0a721e6401e8a07243e1e8404286bd1956313478c8365105e0dac65a886508da473c0d3859b0a6a129c4998c7117fe089c09cc1530039026e00c8049002608e43ed841901361af4510409b8fae069c3ee801d003205ec024802d002608e43668fc50ee2030484c85571f321fec3e8831501362f3409c8a0926ca2ba45918baf16d62f14583859b018a00f40f582dd205104e641f8b1b15c201e45d5409b8472004c0248019083205ec01686e30d9a3f143b890990aae1fec81587ff1f3237dc3ee87d70fb60f4c1f98385055e0fd43e880c1034e00743ec81830abe0214936813901362b1458f8ae503fa2d9a04dc3150136262c45a8d831d622c8204dc18301361e2209cc2390026012400c86cd1f8a1dc484c8f9902f600b420c86e30fae069c3ee801d0fb2060c2af8b1b15822d8c0fe8ae081370c540c190391d5a3b3456c8079878e22c200cc049002608e404d80190fb21f743eb83ab050a0e1c2ab8d9b0d7a05f200cc02d003220bc69b86fa803305ec024802d0026021400c81a70fc200e43ef87e303b2060c00e80790bca22bc09c81c104b60d5c0f58aed292e2b6212dd2f71316360c6bf938725b61c0c4248c208383021411c8ac515ca2d9c5a8859729c504e697b8085047203e4483813921124e1c3818d23131626446bf8677158a2b943a98b5081f326346068a8080f3004c024817b0032069c0ec92f70fc6007401687df030600e43f0809b010a313440e881f1bc615c40ef80c1053e01e417e89071b06263448e88f100f24bdc07c82f725ca2b3207ccad716b20704381933680f34bdc5598b2305ee2c4200cc09b0cae0b640bd8049005a004c11c8085097e01e45598b2716262b4c591803d01f22fac8058ccd25ee2c44134805b03a64f3400c8b1f04ae1af478c82971cde499c37f8c3b030632ec2a9806d276a007200ccb11164627740428745033a390440987e725de4bf445a8018833b0af44de89bf138623a46bf898d1142382c7c38d671fae06fc26f84a481f32c8c55988090472021458d85350b36099458f87451fce11b42b9856f0bda05fc4829099057d01e6404809b02f60124016801300f203e41328809047206741aa87d304be15548a1911b15bd06765728ad915d22b8429a8aaf15da08e44438ad70f9a13fc12f917f007503e6016817b00f22ba456c880901360124009823917d6402c66692f7033a2b5c02d83c1279a0a0412d8ae50f96331412e8c8480f3026c0bd8049005a004c03c936501f2402c97b8ab707820a040ab8ac4850308e45f58ccd03a6016c404802f097e095c35e8e6f106216f207cc80901f22b14132ccab1366313207cd365010a1d146c58c0d137e2fec546801c80f3202404d8049005a004c11c80f9033a01e44438c4d0f9a097c50e85550ab20b9433684f90bce1fa4130c5a3000d) (ReplayFast.packedGroup 6 0x8c663801900460d0c0098085005a012402a86cf1c4a065c9d085f11cf6417c2c08c2d129a26f40ef8fd30772412c40a40558032008c1a180550fca33cc0c74055809220240168013010a01545d2808926d23bea044c809002601240168085174a3a4427889bd1afe4da430b40559c4a065c63993a11cf62e943a28974809300b400c802306861f4402a8623004608e448b91c7009101563f2912c809308e40118beb00323a847da802d0686202400984bf0dc612641758ccd00b61e6c0e991430fd63494856845b127209e403686fd1a0a025c2b6851707de28d48da402d8032008c1a18c870046006411c802d045605d2016c01310121f6c74887dd003a11e43ec81830032008c1a18085047200b42988c6d137a35fc30b906f100a0ef40ee867703be30d4316813b26c63114127402d88f20d0c10e88710eea08cc39e40238032008c016804900aa022423c82391f6a21bc2ea8f990fa215541a686e30852197c23f408980aa012401684790fb21f743ed80230032202400980851d22496462d87c1003a060c404853118da26f44e18d7f1142185c83792250dae0e4202ac049005a1f7400e84790fb2060c3ed802300322024009808528ee318c74892590a6231b44de89c31afe228430b906f14322afa024c019280a00b43ed8adf003200b43ec87db0fba012400e847903061fb44048a210cae1af463187fd0a621c1a024c671003a11e40c187ed1f6a21bca3b9405189a1fe426789af15fa46f47608f6c805b008c00c8013010a12fc11c87990282487c01686bd28f214e47d981df0e861124024873b196e11b494b807528be02243de8afb0b123d5449989490ac617c47258055239d02264048085097e08e45ca85891eaa24cc4a48563174a481402ac7e90b824a72024c449243e1af4a3c85390f3202140248b951616162402a8fb519f22d645eb8293123e3db4a5c801c80ab2e542c48809240a022446b93b100aa13c2044c331007a20249a18531102226f446488e919320b7411140498892487c35e94790a721e6404287bd15f6162402491cf139e26f44e1893511423c1429a87a111ae2bd47258a7d1d8d01263cc8589243e1af4a3c8539007a3ed467c8af51a862c1c1f389bf237a04e2016c02d0282008c3cc88090026021425f823900922e545e490a51c9617b49028fa70b823d342d74049805a487c0a080230f32004c04284bf04721ef457d8b0312ea42948e78e4b0bda33e43f4842902d900b600c8809097e00b43de8100805b1cec90f8809092e4a5438d8ebd26b609c2011c023005a006415d8023243e1af41a78cf31c95008e00c8e9f105e202400980850fda11e43ec87db0fba316c437918703063a4400e8811137a26fc4e18d7f131a228401184c501ba472c30b906f29c63db4526402380323a7c41787d908f2060c009880910de1f6c7488811137a35fc08391868033202411c80230092006423c87d90fb6060c962901d02320224a1a4119a066432414a89c4811326fc4c689bb117226f46bf8d83003211e4404804900464b1480e87dd003a1f640c191870232022422880dd81ba08e208cc023003211e48c387d90026041e04289db20ce48943e091ca803301240118239003202560ac90328093008c11c8049012a006600c84aa812b07348194049847211e42ea886f1f3215543e88119233e3e92011c013010a08e40118049162e2e2404a87db0fca1fa47138e250032053c00e94a5238e33e4805829715ba2e445a486ff197502560098b870093008c009809502a601240838b608137360c604404982a604dc04a80130032012404d900b02ce26f4a1a814f0fce4f9c0b241679b061dcc5a5416590121fac5cd823917d6471c73786bd11522e7204dc0950046026a0a9c137012a008c00987db0fca1fa400c804902a6026e04d8bb282a70074805814f1c8226f46c18c09062a4bdc3e986d721b5053e404818319f230cc8434137812a008c009808515722b040838019159a4e8c80591c719f22adc5579365157e1f943f48ac711320072083c7db157e1f7400e84790fb2060c3ed802f020e038402f41078fba00741e384790fb2060c3ed8239020e04dc7cc809d029e21bc81592b2829f16240668c8b062a0d7c6048909119a042c01e8ade826f202457f8e912581041e23c87db1696402c438877506aa0b0c4b2823309a903863b98d85237902560118b1316360b0411c8ab30b122c9c54284ab238e33e45f5900b15a62c8c66686fb16224bdc1348095163e1af41498e6f137e060ca1a87e91c81025658887bd0f7227740428745033a0144a1a87e51641008e4048023012a2acc58982c1164e2a14255883501c22c8c773800111b62c7a070d1c715a617c411c91e707262c7c59086bd0fce39bc00e950922062c4204ac0230be2189c0098095157216146b48c2d137a038423c87d92891038604a80230c4e026c5b74095804617c43138809002602142c080950032012404d8acd087635a41aa8c2d137a2564408801d0fce11947c58182812b16042f884790fb21f6c3ee8183003a0f1c40d89bd185a35a455f40238c4e20240098abd162e2d7c2cd809500321e4423c87d90fb61f7432b8b91171e3a4429a883f1aca309c4de910d00462b7204ac013012a02967ca8b94812b004c5af8b17157a189c11c87ed012a38945a491c71452))))) (q (q (q (ReplayFast.packedGroup 6 0x8e42c680dd2282422c05e80e3867a3a0c27d40dd805e004c8ec8671047201643948913182500c6393887513ee1aec1d388390061036e1d2828c81af004c01780d681ab004c01780d501af488c3ed805e81ab00bc0098bd504724de436884611abe476413f87368193004c0178394817b00bc0098aeb164a2b2c9118bdb16da40645e380b38d7606ea00cc02f00260f44017801300320ef434540958da23d6a044c191066a209406b810e803300bc00980190d15021e36884f280330dbc1fa802f00262f5450684bf0472202400c862700aa1f6c72385c117b647649118fc717260e0c864838910463e349ed8463159611245b6822d00ba1d6c09f80871bb226f44dd8c2d135a22e4239837304961bbc124857f25ae13742514087805e004c5ea80850e7614243a786f10ef22f1c1b9894329ca243c23689350a76127a02ac02f00262e8a00cc02f00262f545d1802f0026015457583f5112a2ec43ed808717b60e0c00c4087802600bc3ed86c717b6476491194b322162b2c18a8a7080ab004c1fa8895005e2ec411c8ba30fb62f6c8ec92230706208c9ed911b003229f490b40199236246445c8c7106e61bc44094013805e00643ed805f002600643eb81a70fba00741de8086802700643eb801304724d5c3ec87dd003a069c02a85be810f021c11c801326ae00643ec87d7034e1f6c5cf89731735021e009823926ae00643ec87db0fba1f5c0d3808719fa2b7a043c01d00aa11e40c187ed2566133c8de89bd1386360c4508089135e44ec04340899eda2bf2043d42f047202ec8f883de80ab11e43f68c5b10e209bc6458e9b290650bc26792c3062a26bc1e388dc803308e40099357243e015436486db0032076404487e50fd2021a044c23900264d5c311408784721fac39a80070b4627ea00cc01300aa1b6c364823926ae487c67e80850df6021c3f080390fbe1f8c0c1801d01120d0c00c90c91fde03248774089a2f602f46394019810e1f8c3ef80950026015436d86fb0d9208e49ab921f19fa1f444108089101e43bc1748e791fa60064a0440898472004c9ab80550db6021c3ef917b030600e43f086fb0d924e8490f8cfd010a03242aa855708a601b40e382e906f609e40db81df0cee25e46bf88a11316531c3dc94a6810f025400980550db61bec11c935718e61b249d0921f19fa0acc04281a7268e021c9d1833502ae2a141a180a70252016c04481df01dd021e11c8fef138a02dc1ad80871186453a04ac23900264d5c90f80b3012a4e8c1ad8ded0b4102ce00980550db61bec11c935718e61b2490f8cfd010a1f7c3f181af030645ec00e80b3017b2a14a0487b9152102ce66981810592207c72a8fd2812b004c02a86db0df608e49ab8c730d924e8490f8cfd0566021425f81a7268e0cd40ab8a850686060405380eb02521ccc006805b0112077c7e984af07c20a8c72387eb08f61bf2044c7450cee25e4606867d137e3ff46ec81b92166007202ac01304724d5c90f8cfd0f9a331c3e9831506b642a41aa805523ba038c23685730ade12ec745881f02fe516c31090990b46155a02ac23900264d5c90f87d306aa0d6c6638cfd00321c2c5d287e10fca514200cce25150a1ee406a90fd226602f40d340138032069c3f087d70026392a016cb1315722d7c5b193bf1689004e00c81a70fc2004c5c38b610032069c3eb80130fc608e401c802d012a07643f087df00aa188c73e948f0df6060c00e8085174a02245608b1b175a1c0c39040898032069c0ec823900721f5c01680950fc2004c3f187df00aa188c73e86fb291e2e940c1801d010a0224a4381c10706096c71480b28113160400c81a70fae004c3f18239007200b404a81d90fc21f7c02a86231cfa523c37d8183010a1af46268219103a1bfc3438d2308da29444c540558472025483491c72156060c37d948f2742065c7128e7b22f633d2016c019034e1f5c3f08343198e334c430881d005a1f545548423174900b61a18019034e334c410830d01823f4c0ef87df10c2060c4178cc703b21f8c3eb80390fc2004c11c80450c9200b435e82eb01721fbc0e58d2507660a1c5b0808500aa2af45c48b4915ba036c5c84055810a01542c08ba1208a070202acac11756162482240499dbe01b2016c085097e1b8c0cb8e2518e639ec159917b2746081434185350b024cdc9d784471316008e2248dfc8033004c04284bf0472202400c8023068600b43388ce5280a012435e80550fb21f6c3ee818301be0ae44f9809d00da18b434184470892115c3e88c5b1fca20bc4378d251d2206e4408820f137a2ebc9b28b6b17222ba45aa88c90b0234ba02ac02d00921af400c9405008a008c6728343002612fc11c8e7b00aa3ed43e88089057227cc036862d0d06111c2a98457012e03741868edf184616da06ec01900460d0c11c8013005a501402280490d7a39ec02a8fb50fa2022415c89f3012e01b425f862d0d06111c22b8553040e339440483b90c721fa43f39167199d025e752817302e20c32044d1eb2191015635e8e250686202411c81970be2015474f83970c9210946da40558d7a38940cb858119ca08048f1940505660d0c04284bf04720ae49d189f3007a01b431681df0d06111c22484571e0a1f44499893b126e221c4a4867d12c249042b28637037203ec11140498032331c011402d8032) (q (ReplayFast.packedGroup 6 0x210456f80e110020072070c0cb01bb1f745d240cb9632334ca7f40c99cfa032462680dc81932e843ef8b9f0fae2e9438188091c4202545a580391732215c0c18abf01962c64556891f1e1e03244c68b61173a53fc69190d106b22062065c039173202545a58191101238843eb8ba507062e843ef8b9f0e06215c0c1943915be0af419a80cb08122d0c57e40dd8fbe2e7401c8b99012a2d2ca018f0f15be4f845b089291d3e2c62065c7d726cd03263ef8183174200e45cc809516963c3c5b0869d12de2b7c36b87cc818f1ef47e98afc812b02543ef80c7173e3c3c5b08e7115be03245ce86a5012a00e45cc80cb03d62bf46548ee70fae1b845d08ba5249619da064c0950d7a32a406440d7973e2e645d089b503061adc3818d2281970b64064ce4b0fae025604a80b59b2e2e8204acd371d26025457e8e710efa3c3c7498c4d173a069c56f8fb516320c64064801d078e02d405e40c995fa39c456f8abf066231345ce8fb5163207ac5b0823920322e1c3668fc501821f9c6f482fc812b0254063cc59163102563e38e71034e1df45cc8095174a2bf456f8abf066231345ce869f03d63c3c9b48b6104721f3410b8fc50a6a166c22493ce812b2e6404a8afc817b0f1c99540b591623e5c9bb409580be20fc5d187dd003a11e43ec8183173e443456f8239258a3c3c55f8b610b361adc29a80b5173a1af46318094816b3c3c5b08abf007a0b6433886c51fce2e1c23687cd042e1f447e2856f069203042f689691631025602f8b610a6a2b7c35b911317461f7400e8b1908f2060c5cf805f05de1c046268b9a812701dc039861c810b043498484791789020e0cc8d7d023901663db8ba280634de4018402faa2619a2009c6bb042900160178013000a153a02ac3251809006644986fd0d02410a002c013005e08e400c877d000a016404185a5219202dc0e68bdb244616c40e285d307ee2bac381927d222a4b8c02a8b3e8107004c01793e480b3004c0178c7d005e004c470802f0026032459f809516da2f6c3de922300b22e4c00c877d17ba3ca40428bc7139611dc0418be31989021611c80050dd600bc0098acb01921fac2e080190efa3ca404a8b6d012601645c98bdd1baa1cfc59f8bdb0e06488c8ec8085097e02d45ab91b315d6397c0628b25017a450426b80c7137a40d46b283b90bda327c27385ae818f24d461680cb0afe234c80d84c1087e3d52062c3251812361477e40bd8026488c8ec84bf047248fc19e90c7039601b4754848d248e480c76f40b580321cfc017801301922cfc91191d917b601645c98085113203845758b2501331b042884095805e004c04a80048127004c01783d1005e004c0498bc7000a01645c980190efa08e404c80bd0fae17547cc85a517ba155405a900908c2118c3988b6d016611dc5ab85c7077a331205ec093000a00643be80130472476491190c9016e0bb40e281690ab102660178013000a016411680959746004c11c87db1f1a488a049c013005e31f404980050032004c042802f04722f6c8ec92230e062fac09e8ccd05da02dc864805b03a62bac2ac83e50b6249f4a544093800a00643be86eb002600bc11c806f0dda2f743eb87e317b647649118b3f17d604f417680b7219216d4575855907ca16c41a0805596ae43a47008b24800b00bc00986eb00321df4002806f0d150016017801311c200640178013012a2f6c381922323b22ec460c8059013e2e4c506808504722f743098dbf137a26ec4df8b6d185a35fc4bd898d08c21bd43c180550fd22f940028b3f1596283c601824d018d0166009802f18fa00bc009809316da006405e8bb10a6a026402c877d0dd6021425f823923b2035c5ab80c50cd6199c9338be5039607448ef8acb145a2bac2ad803d00da095c7548bc708da411a06bc019005e004c5ed80bd1762024c5b680850d161c0c60c873f1a462e8c4c387e918e246f459f40c5813208e42318449003200bc0098bdb0e0647640498b6d017a2ec429a8085228201c48458aeb159628b478289351316382434540bd8132016404980190efa1bac0098239012a47645f58ccd1826016c0e9926704f630ec14393cd05d2154c05b8d89017a07d494090991a6632743f5908506f102f67ea81a321a6220a04ac02f002631f202cc02f00260164017801311c20064009802f17ba1cfc04a8bc70d822bac0498b6d0efa021425f823917461f6c3f48e47294a2f6c8ec8f29167e2ec450e85550e06083429a85c916ae0bbc27d8b2481670e9c1824095805e004c33889128127004c01780950126026204ac2391eb6026200cc013005e08e45ea8019012a0266017801300b331f491140198ffa00bc0098b6d017a00645ab8bd50dd6283425f823923b2488c0598bc70b1a2bac06b805900b61ca42318e2f18262f9427b81b903964e6c56580c5164a0cf42b08099115603ac3f58ea90916069443487050019035e009922323b200bc00c8b570472038c017801300322d5c8ec82392282422c5658bd5244602cc2c68aeb178e2db405e86eb141a2c9406281b925c602e4114873700ba4e6c33682cb08b60a24036825904a61fac74680d58ade3fec86e40b38026488c01780b317b502f6017801300322d5c5ea82391726035406b87fd23b203745e389f70d7601c48a093db2116017489080bc81bb004c8ec802f1726) (ReplayFast.packedGroup 6 0x2e6206bc0b5157e4d7436e8ba120ce2e741b180d700322e6c06c81a7295a1ee45c380bb1749036605a8abf00322e6c7ff885927cd02d605a80d881a3006451040b581ea039c57e835919fa010c05a80d101a61b2c8b0902107520a7412140d180322e6c5ce80d1170e03a49f340d1803203445cd40b581ce2bf467e80f5016a16c407780e3170e03c62aa817d0aad038e00c8b9b01ce2bf41ac80d701de2e7434b8b1901c6166c67e882f016a27d40748ba50b7216ec0788865283a2d2c5d08191202a14d4387895f131617bc69385f3056903c62af86271d22244445b936881d31f1c02f885901d2069a077c0e721562bf2074c0e300322e6ca568b6101ae44ec1af8b1912622d2a073c01904e9038e00c8b9b173202f406cc0190fa20d6451040b5803202d451040d79c9e2d8205ac09516ea00645cd80b501a302ec9f340b580322e6c05a847927cd02d62748019173602f45d08b8709d233f45b08b990b0214d405a8ba50fba2164438801d034e3a4407b8b4a818f02d43df40bd90de4f9a05ac01922cd025654b8019803208e2028c3551c3a21ec43886d703a24d7402192a1048a03441638ddb1fb6265c3bb4019812a01445a58871174a02d43f3801929fd02d604a8051169621f45cc887b10e221941318ba5016a1af49b48b9d0dae2b7c3488b61034e20bc5cf88b501ad006604a8051169621f45cc887b10e221941318ba5016a1af49b487cb05d602e448b8abf034e2e7436b8b61174220bc00e80bd163213ec0c087eb00b61c8c23180eb0cda15540e585b109d6241400c85ed1fa60f5c95640bd95be0c9405e40b5812a01445a588710fa60d547254053a4ce199c25e805319ba1ce2029c667097a12e43918f6680a301442818b6080a3031c57e91c7012a02d40d388611742038c5ce869d00722e640638afd0472245c55f859b032221645d28adf007a0cd433985b101b21f2c63c80e71632014c5c380510fbe2e7a029c91700a622aa073c335007a0af434e81eb0c36089206cc0c715fa08e448b8abf15be00f404a80b5034e21845d080e3173a1a7401c8b9910b22e940738b1903d630bc06c40e78f0e06e430d8e0a81c702d40d380391732031c57e8239122e2afc2cd849b008602544308ba10a6a0fd435e846915be00f419a881d0cb9032607f935b008a052470f40c7812a02d40d3885926cd02d60648ba10d9e031c05a8ba5139253fa064c0c701922b7c07380ef173a1a7c071832b15fa245c11c40e7816a031c5d2874501ce2e72071c0b501922b7c1fa809510121df444380ef173a038c6bf80c7105e03a407f8b6100560adc5c340ef818e02d45d280e7a2b253fa071c095016a032456f82bd174a20bc4c589bd19a22e7c04a882f1bb2231a063c0c915be02d45d28095105e27d455f833501c621e45d082bd01ce2e7434f874501de45e44098811018e330c474891f13163f5c6c087891ee61c54251816a818f2afc0648adf012a0fd407180e70a062d8401e887917422e743a280b5105e03bc40983b9066a03a434f8ba51ade077c06340ef812a20bc1fa80b501922b7c55f833501c621e45d080e701d22e743a2869f057a2e944fa89bd137e270c4748d7f131a22847c38d811ee63f5c38a852111be1ef404a88791742195c57e81bf0686382c70e8b6081d313bc58c40e78472038c65586bd01922b7c04a887917420af405a8ba507ea20bc073931906ca0e345b086b710e62e845cf8183045e40d2073ccab016a2e941a194fe81c702d45d2880907ea025444380e3000253fa009c6cf2316000478189df00261fac073802f040a3c641ed91d520ad039e0008f0313be0754141827d01ce0f8c07440e78d9e03c41ed8be881c702d455f8e4b173a0fd404a80b51012221c3678b99198e2c6498c8911170e032456f81eb066a038c6c18d7f1c360bfc00e80c10fce15cc5cf846d1a29038e0648adf066a02d45d28095105e24744de8a751352041c00e40cf83a21b5c1ac8241048a0a6c23490751a4a0512064d35b0a06276c02180b5174a1ef457e90ab288502d605a91c7012a20bc1fa80b50fba29e44378b9901c62e1c67f89c3114200743e3805f15be44a455f80cf16c2032410640e3816a1f7400e809510de1f1c02f882f181e2b7c0718b61019208345cc40e384720eac79a40b5812a21bc5cc87c700be2bf405a8c0f15be03240658b61026a264c4508f6d01c5032e08d8238819311e406440b588f202d4064c7d9030502d605a8b9d170e03244ed86bd012a21bc5cc8abf126251e458c40c9816a2e74404809510de3a445cc84790f8e017c4178adf102226fc4c6813516c208e426980e7008102d604a886f170e2bf45cc84790f8e017c4178745016a2b7c15e84350d3e2ff458c8b61047203fc43140b5816a4d6c58c40b5812a21bc5c38b991262276c55f40958f8e02545a580c9034e032c17983c101f631345ce80b500be03bc4208745181e3584409839f0bba2bf205ac1010169041e3f38b9e820303240d3809516962e9441b8c4d173a032c07d8abf06420f043a28813137a360c6028adf1ac2392a07dc0fb189a2e7207dd403012a03240d380cb01de2e943de89c515f903be3388b4b15be0c7c3e3805f108202f4071c7dd003903863ec8b9e81972c646698afd01962e9423c8b19287203243ec8183034e02545a587c700be))) (q (q (ReplayFast.packedGroup 6 0x640078b950a062dbc0738bdf0472025c5d980ed079a2b340a78bc900964ec40a9947915da1f945eb86b70b022f443099125137a008ca3841538472025c073804b23c603b41e68acd001e48145ca8bdf164e03340a9884d161625a40aac7e91681054e593804b029e2f2411c809701da0f345668bb3001e2e540738bdf15da0c940a983550fd24f4c99485e32119054e07391e3001e2e542818b6f1766160437b8b0a8097053c5e48239012e03b41e68acd001e2e542818bb301ce48145ef88d71ca631045798b2716163ecc18a80cd03be012c17e846d1b0632dc4de873b0fd24ca440d414f8472025c07683cd001e140c073812711ae394c98a412798ca2f5a076c00f0a06039c36786bd26e62f5a04bd1991969003e00780ed1b56003c07680970d9e02f4385905b07b5025e00780ed0a06025c088c0e7003210142c58dab0d9e27b4000804518623d4c1b59467165a1d24a3d40ed812e2bb400786cf0a062dbc0738bdf17921a9407689c90fa643e4585834f16b22c9c6d6895081db003c367946b159a2f2404b8aed001e1b3c61880e717be2d649a493430e160cd405e8cc716161f943f48bd1003a4c741be8922812f003c3678fd91ca644e4385400f8472039c0078097196a466400c409797ae140c5b7800f0b5201140738bdf1766478c0768bc9012e52e40888acd024e15542d88905174a17b402941278cbe00a400c411181ce478c5ef8e9322c60d8420d8d10812f140c5b7800f0b521f4c1e6834906aa025a076c50316de039c00785a90d7a099465583cd0692025ea5c8bb3159a166c59387d3062a039c8f18bd715da1adc5ef801d0bc23c641b5846d2312005e4998c7117fe089a007cbd70a062dbc0738bdf16b21bec0078bb3110e1f3462686910dae2f2424b8aed041a04d45a088b5299d003e37d80e717be003c35e86d7002e37fc3f38914802f003c36b86bd0a0600ac00b80971492085a04bcbeb06863334455845b2285005e5ac850300562b3400786d715da0cd45eb82bd0d7a2f2437d80e717be005c5f581cb199a349402d879b06f64c7485e91ae802f005c218800f0dae2bb4073850300561bec5ac8bd717be2c2c10b84630cc64f340768557012e19342f686071f2648e45a040ed801e140c01582170cc6197c00b87d116b22b3436b8aed066a2dbc01e91990d7a1a44073863b210215bc23680ed075e0b543f540ed95da2f245ac8bd70fce4b2483c81df0221005e00785030f960842007c50300561bec5ac8bd701ce2f7c3e987cd024e005c0078431069a0d0c5768b0b01da17b431d86070aae05547c9801c81db1f4c1a18431005615c42b7830701da3b0c3a384630a26053c840805d1bbe453a0a7c1c9296a09ec0db40eda8ae1a2446c9169152a07248a7400f824e140c015814f0ae215bc076807502e229b4326908124ce52d400785532221053e3e687d30c76181c30580f1001a0a9410192eb25320d92093c50300561f343e98043024e18ec303860b0aae31e4649800d00da4cfc057849528ba27440f28365039e07e411f41278fa615c4093834d068651fc05f41278ade15c40608bd70df61f4c18a8b5901ce2f7c5939355029e1e7c6cf936322be155c8a782a50ba6175c0a989bd1b0650b40938b0a82a740d44098bd10e763fc44a2414f81ce2f7c24b8dc3102502c636a889f0161051639b91a6827b1b5465a913d0a8d04e60d8820a826f00f4412412981da4ea49d7410795da2c2c0de8331044503a62218666806b041c01a85ed01ce3a440d39201011b0d543e980538d7a470a023c46100a500d605e80470fda1f84443808d0252041c01a80470fda1f8444386dd26ba084c04683fb1fe500d63f4801d011a3fcc3f08367034e0ef402387ed110e00d4080831f020e04646e791ff21da07ac70d8f271b0624743f2874f1fa1023604687e501d1023609b810106ce1f840d387e9003a0ef401a85ed0272001c8ff82bb0e9e26a44de8d7f0f7a1ee403091d3068638749e98f3d2176133435282b71dbe50cc7c3875113e22e2404685f7111904e63f080470fda221c6728106826f011c3f687e1110e1b743f081a70f7a1ee403093c323a504a608381198d86034c086c10d1f15011e02387cc821b000410d41078f7a0182080cae1013e2b7207dc3bd01ef001495d40ef8fd202f2074cbad171e027e2f880e7034d011e02380e7034e17c474887ed0bda027c00386bd1c49011e02380e7013f1fa474840478bda039c74880070d7a226a01ac7ed006a0d9c9a4884f1b1900d604f80e9105e00d46539250806b027c07481a7106a2e242fd85f9101620348f087ed23c620bc34886c30db61b743678bab16c60f64a5d8e9308ee25dc4bc8ac11892242c2c4803503d2011c24140e9813e039e3f080bc813f1fb404f9235108e3632071d3371a462b6206cd23d1741035e1d583d481a3027468440818f8e03443e38a0f17c22f9406b85830f8e2f9c5f084610101035e3e38be1141e2f9c8e884610ab202dc068c7b71415031e05e87b3174502f60638018812b4cd4556405fa4ca14f42a083990019006600c8b9b0f8e025402f93e6812b00645cd93e7012a21c469b80d0812b1f7404a407b857a186c03d4095834e29e45a5809515be00645cd897301c102d64368ec1077d025605a809516e902d600c8b9b016a2afc7ff80d7017a) (ReplayFast.packedGroup 6 0x117c8a040ed969a4d247b540e78d7a0a4a00cc039001e1f6c00c40d185f62224085407995f62e3c5c88b1715ba2e344c1807880f71af465a406796a62d545888b5111622b5a025c15f110e3a6a011c74d03ce3c9a007c00f20fa008c068807b009644f436d870a80470344011807b0096003c5b780ed01e2039c38586dd001e2dbc076804b01a201ec01180f101ce019c57640e790f626c426c87cc80cf03445938023179207ac0258acd064a2dbc07680f1001e039c5ef8b5900ce33c42e98907022e30340f640ed81a22c9c0118bc900962b345ca80ed20322bb2076c0d100f6012c72986dd0e150346007807b01a24aa45d940d180f6012c566800f01a2166c0768b6e81a3189c073807b01a24ad49a440d1820e03445ca862701ce01ec95a943d15da2d640258acd16de00f408785ed174a15bc2b880c1104a232c606846d00462f240078bbf15da1a6407387e51591043e0258acd00f603445ca92b516b2189c073943d15da0cd49a1802317922f7c0938e57102a043c5e84127937a270446489631cb6113a087c07b256a039c0878bde81a3039c5ef8023179201ec95a80d112ba31c49f98cff17a2043e3f3931c81a3012c566807b256a2d6431380e7287a2bb419a80231792003c5df869926862f7c2f8855f0c6616c40838b6f243600f445d88c51266043c0688f54820f01ec00780ed8db65272011c07b001e008c6a28b26804701ec36182f301da310401140ed80f61b0c025870a80f7003c073807b23c63b14674407b801e039c09380ed00f61b2c82c91dd038501ee07681270096003c0738041020e18fc0e1806716b22f5c00788f715da012c5668bbf01ce2dbc0e18bb3110e01ec66981bc820f03b4093816106921f4c083916b0d060c2a083c0e7001e012c09380ed02c205941a487d318b22b34020815516de070c5d9859b27622f5c47b8bbf0ade15cc0bf816729d202fc083800d0c42081c118868f2901041e576803d25d231d40ef844919ce041a0b3c3d71b7a05a456a4165869201040aa81c3030203ac26581650ade059c1eb8dbd22da05a63b492c682cf03ac0b2856f2a120d243e98c59225e53a400680bf18ea115c920914100ba09f41c24165a2d63c747e94161801e03b4093804b008205540e18bb316de4ec45eb88f715da2b340738bdf164e008c1aa812908da08da094c56f0ae605fc09441558a360582076c00f01da3b145eb800f02aa23dc57680e717be2e54093804b159a2efc50887c716b20cd40b2802305720d0c4f989eb013a01b45b7862d007a16240ef8d6f11ca23b44748c711b6223344c58e3b22f2043c2b5818b0e26529ca07806e82cb0554073800f281e51420aac127001e3f2a076c0e7172a049c0258acd001e2ecc2c2815515da1b2c0b28cbd06be393c021866f02ce2c9c06680ed164e1b2c0738bdf003a4ca44ac844b137a11b46c1842a82cf0d7c365902103b5059602580e7110e430421d415581ce48140938bd70096003c5df821302aa221c74d946e82ab039c9028b9517be1f1c0aa806f02b31f9405e415796fa3ac20aac04b159a055459380cd176616144a780e72739055600780e717be049c1a489eb16de00644088bd7177e1aac5d989bf131a348c3f2917a824f039c0938018809f14dc0278946824f003c07381271cf605540ab94830dbe40b20abc00f243e1f940738bdf001e2efc5eb8bc90d26055ca5c922682af1cd466380290fd209842aa415581ce2f7c0078e2702aa1f9439a80290b5632d48dd8343241105560078152824f003c5df8bd717921a4c073849700962b3424d8127032e070c7138b95089216241588154824f126c00780e70c4e049c0a986e31b4d049e073849b1792189c093804b159a166c5eb8535001e2efc349849701e2172401f846d1fce00f40aacaed02a71f947cf414f9dc22fc42f6846d257a2042025c00f177e2e9487692068047487c007c0e70a06003c0118b590096053c35e8cf917ae1bec0a991590576276c5858fb3164e4d5457681df057a275c5d2837d02a9054e0a7804b004633e45eb86bd16b2003c5ca850316de039c5ef8acd0b12055c5768293123e054c6638b0b1eda03b45a04153829e012c67c8bd7001e2e542818b6f159a16240118b590d7a055c5768293137e1bec0738bdf26aa054a0abc00f029e012c655802319f21bec5eb80e717be0d3485593552602360c4de8153974a40d48d2414f8a06003c5e4921b0096008c0738bdf16de03bc98e8cf917ae1bec66240ed8fd20062025c023001e2e542818b6f01ce2f7c5d9920526921604025843b029e2f2490d80ed0fce2f4494a88fd27e60d344de8aed0d4a3e8a076c503001e053c5e4921b01ce008c025843b159a2e545b78bb30b024d24076920516b22f7c00e931d1ed6112c4e180c1114252c4288834327a642ea0a7c0bd0046012c9a180e7001e2b345ca850316de2ecc2c09349240a2d645ef87e9003a4c747b589c11386258c45086330c6e52c471893b0809703b402582bb164d012e073802301da2d645ef83c1029e012c9ae8aec829f039c011934901da2ecc0078b950a062dbc5ef862f110e000461c8bc88097008c10982f301da003c28180e700962f246268fb3110e11bc71b8545174a2784312927b183d012e0118b59063e084c0738bdf07820bcc00785030ce2503c110402381ce)) (q (ReplayFast.packedGroup 6 0x5f458c81af15be016457e85110a66002419f86c1157e02e45ce859f13a629e46f28ccc83032e840638b9b02fa2c640c08adf0a5a07120c0cba1018e2e6c0be8b19035e2d2c05e8ba3107a073c5b08b7504261ae402c8afd0a662afc6f0899918e204140d78b4b017a2e8c41e87dd03021f6453c8b9d13522e7a0bec0bd1746265405e8ba30f62073c5b080bd1746077435981af16960c8c41e8b750c4e2e942d28abf1bc226643ee817c83bb02f45d181af16960c8c41e81cf16c22dd43138ba102fe2e943ee805915fa169455f817d0b3e26643e487b30d2207745cd81f30cd1077605e8ba30d5a06f40edcb9b03a22b7a0eac2ed15bd073e05e8ba30f6202f45d182390f663ee479a8b9a833b067457e41c983a20f520e2c05915f906be05e8ba3035e26520e0cba1017a2e8c35a86b30d362b7c5b08c3f173906fe43f871f0165057e43f815f074e17642a0872d0ca210843d5415f90fe057c0df8d2b0f3a398a0dfc54110fe176c05987a30c8d057e43f815f100e284c69541bd817a2e8c35c86a30d5e2d845ce918b173506ee1668351085d041e3be80bd17461a9c05e8ba30d6a1acc56f8b6106a2041a0d7c0bd17461ec405e8ba3174a0f5443b80da8357163456f417d97fe31c405e8ba3201e05f20b8c33d15aa10b42658171248d068e660875e833b02f45d1833706722b7c0e68abe833302f45d1858f0b3a064e5ba908b157d016605e8058831b2e940bfc0bd0f622e8a0b6c93f18a504969e9806d004d022635f848901d602fc22a9473088d011e1a8910a806705fc6ba401186960bb489a400b9632002c3ed8b268017428c0ce92df16520224593800b024a20d48058b1a8017002c0cc8011008e4d5c5898ab300662c5c2c48b1f08ee2b4c352803d02da2c8c3678cf918822c6c7f98b1125ee064445d895d118a24cc3198df50e823d520b6c011008e022496f9357162600cc58b8b29164e2c7c3be91e7017a2c6c8cc87e917d60a5c0c68ccc8067004496f8b2901122c9c58f819915a6002c0c986cf164606ac3a281a30fce00cc58892f71c821eb42a882bd217900ce023801103464b4c0ce800b26ae03c41aa803302d9068e0ce92df1652004458f81930d9e2c8c3a28089164e06ac0cc8ad3008e4d5c58986a516424bf445a8d81238a402c588419d811212aa0c9c0890956011c008800b26ae049c07890b903264444a7a4193808e05b688d8b18824f1f4c366855905ca19aa044c04700160664020812125be0222090c7ed003211e426940898fda006458d800b15662c4c2cd847916462ca441f804700222c7c04480f1162e3fcc6eb4089808e172c58c40478822004600886bd163a384400886bd03762c4c0cc8ad303462c8c35b816d024a2c440ce800b1566070c58d8047032606bc5934011834606ec0ce812700ea06f40448b1502422c6c3058011195a2fac14b8a6d02e239bc6668c3b0c9a154c933412181122c540dd8b1303322b4c0d18b230d6e05b40928b1100162acc31387530326011c090892128562c9c89487e70c861542044c1a316460664569800b156606ec589803d02da0494588819d0abe049c0ae89dd0f76165459380190fba2c6c58781bf1196247c4b080891da23434460837f0d6106fe0dd8b1303462c8c3dd8019163614d40058ab30b2a05b4588819915a60af435b803d131a330c49b82931a3e382c254865b163906f60cc800b02da0d943e941bb82da066400586c90fa60d940dd8479021a2c9a0ddc00b02da0664364819d0fa6363c1b2416d837621c4593816d051506ee0dd816d0f7206f20cec1bf00321fb46198b230356067480584aa837f4b7c0d287ed150a1eec58a81bf0efa011c3f68b2916362c5c0cc8ad300161af44458b1307262c8414595091cdd06fe0d18b22824f068c5918127034a06ae419884b165200e458d41278356049c14581bd95e22c9c43887c10377313458e41ab824e05b61aa8cab02d9049e0d18199001606ac00c87bb162a06ec0ce85930386049c35e8cab001a0d945f582971cde0ffc61d882900d906760dd8b1300322c8c0ce800b15662c5c2c48b190016066400c87bb162a2b4c559803d0fda00e458882bd25ee389c22487e907ce1eb42a8891f080106ee00c87bb162a1fb4005819913d60d941c68a84835f1f64a1541ab8346011c0d241218332011c59387d903062c8c005804102422c440058ab31636066456981ab1625011e58d819900164bdc5888b2300822b4c55987ed0f762c5485186bd008e2c4c01e859b0a6a197439d81ab8b2e0c0a0d1c479164e046423c84aa833306943f68a85238e0a2a0b6cc8b1509002e0d1816d15e2002c58881990f96322c255416d847243b458c400b834606643e5823912ae1b3c655816d035602f400593f883570fd496f8886833306643e941a3834606961608b2683472714145419d8d7a428a092cb11024a006401c8837165106661ad82c10955064e29a8753132236a20c5c8e1267506063938f5d0d76074c5bf417d957e2ccc1948c09078e0f3c452417b8a5e18ac448840282e7245c63d416d8f7a00620b5c6d108c2150c0b484bd039e01020b4d0811e69059e4d18963133231c48274161867a150429e8ad50531057e94285c482ab0b341ae41278c0e515a087c0ff1689042e0d3804b270502c60588dcf00020782083cc6f1bb6) (ReplayFast.packedGroup 6 0x26c4f5934701de00746398383077a0ddc3dc82bd176e100424092128137026c281920b0031026e01c80ef03320d0c005835b0a06007400c87ed034e067483287b90566026c5a7419d81de00740cc83430016140c00c87ed0072069c08493470bd20dda04dc7b90bd22b0c04d891c8333140c0cad0a10031045643c87d1213e33e487e8c3300321fb417981150ba64284819811708da4e843f680ef003a1ee41598e7b251e2d3a0c9c7e5000506363e887cd1ffe0d6408a86d709b21b3208ac5570aaa04540784181807a09b20bfc35f191505f60d9827682f702f4298416d8072006441b81a682cf035c09a4163817a00c209bcbb9122e2b1a09ac7b9001d04ae05d87bd001d041e7cf8002820b173400141039e320fb4a26402f805e3ecc2a2820881c3035c00740dd8dfe2ce435e8c1281b708f439c40af815e04aa01fd36d0ab2119c220803e81af1f6c00140c7910e02f63f08002811f13e427586fc81132bd457b813515a102066db800e80fb1fa4001406b95ea2b445588af700b3166c09b40218b021a7475f401f803e008416f403b803a2cfa018c1a717b9000e00180dd1665000e05e8ba300622d2c02c8afd00060cdc19c8adf157e00ec6bb8238807702f45d1805903922bf2001c17f174a02f45d180031732016457e803b0b1e16745ba8abf01ae432201dc23900d605fc5d28031169602f45d180031732215402c8afd02fa0ef44fa87b301022e6c3e483ab1332268c4d2816718e2258c4508dd91ed633dc79a90c916c22afc0c8803b080e05ec148857e80d705fc5d28031169602f45d180031732215402c8afd02fa0ef42d882390f6a1ecc5cd806b01021f244cc89a3134a31c446688a110da37647b586292192100c2038abf06fe0e04148850f117e23d403e808e810302f45d187b317360a1411c8691037a3f6c56f407d817a2e8c0018b9900622d2c42a87d91e6a2e7c5b09035267100c605e8ba300622652035c003173202f45d185991e6a2d82018c0bd1746041407080310112041c06d8ba0806302f45d183d5000602f401889e502062e92018c17d017a2e8c082806b00062e64747808116322e1c05e8ba3074a058c4cc8c711292184c063881117422e7439d86bb00621a1c236807c82c702f45d187b50302064a040c0bd1746000c0358081170e2e640bf8ba501ba2ccc081876d1d1e25644de8c2d133a35a43da87c9157e2dd419381d48207000c5cc80bd174620ec88940dd82fe0372035c06b01b7058c0c6406b974201ac083808880d7000c5cc80bd17462e84428806b031a0e940cc80db020626646388efd03e1036e0c68ba710be036a0b1c87501b702f45d187b301b62e6a081c0bd17461ed43e487b316ea0ca45cd83ab21922afa06cc1cb25d60ba42fe913081132e7405e80d9174501ae0018b99017a2e8c58c806b03be0224236810302da2e740ca8679185226640ce816282db0cf4248848f040a081c8af8037248d058e0c08abf1dc2147c55a4103811211b40358b1900062e6405e8ba31742214408181ff173a1a6c6ce8c0d13421ed40c08b75157e43245f284f500e1040e05e8ba3011201ac58c8105000602f45d1821d074a06c41ea81d3228a058c8b59048811301ac58c8003017a2e8c08181ff040e063410e83a5011245541ea816314ca198c1c34163867a233c64f842d01d6132a044c0bd1746000c5cc8b1902c62e9c41d806b03fe2b7c04481df10ea05b410e81b9074a0cf400180bd174603d40c0833b1342330c10f82af0edd040e0018b99017a2e8c5ce8103033b20ec4f287bf174d040e58c806b03be02240ce8ba1067a000c5f88abf030226846068d1d0cee2e9c39d88690206200c30c419d80062e6405e8ba310a2300c60689a1030205b65f88abe811302f45d18089173a03660ca869b17410226348806b163202f45d18d5103fe041c1038adf17421ae43578b61173605b4044899f193d01ae58c80d900d64df48be8ba10d222b540ca8491200d065605e8ba3173a1a5435181ab173501ae58c833d00d62e9c05e8ba300062e6441d937d15aa0ee4187844d157e06044cc8c7110261cec0ca8b9f13522e742488dbc832b1f640c640d9867a01ac5d380bd1746000c5cc883b26fa2b541dc917d089a2afc3be81c103022664638903510262e7c06c8491161906060018b99017a2e8c2ce817f0f921edc5d287b306762bf40ed821c818f20ec9f94003817a2e8c3da8b75018e000c0becba702c702f45d187b10f7d031e0d78b4b017a2e8c197819c8007031c5cd81af169602f45d1883d039e06040b180031341058e5b080bd17461acc0f14003998605f40018671035e2d2c0c081dd057a073c5b080bd17461acc3be883d0c4e26644d28c71114245e40b18a79032a1f9c3974195835e02f45d186271696073c5b0883d02fa060435981dd057a000c3388cc3133231c44d288a122f2058c1e2898d018e2e6c58c8b7514d214ac2bd88e3035200f455f85330389058e0a1881519ee101c0b1856b0af623544718194800706040638b9b035e2d2c05e8ba3107a073c5ce874503ca26844cc8c7110223034001881283cb2d8405e8ba30d6620f40f1c7b10f921edc5d2823b15f9000e0c08b9d0e8a077405e8ba3039e2d840d78b4b078a0f0c313898d14d214ac15b800283bb073c5b080bd174606045ba80c71736)))) (q (q (q (ReplayFast.packedGroup 6 0x3d44de89c311d2360c45087c11e42100457f837b049e34940dc821f03be30d4316813b26c5005605e81a70056018c5c480ef003a2d341de853101b603c4570833513f2195c6558bab1bce2ebc77c9263057a1a7c4de89bf138635fc4c688a11b021e242008407028609cc2718383030a1c646e5801480c705b4655802b01e22b8406d816d1c3a2d8c01e80bd034e2d3419a80ef003a2eac0b9878f175e3be407991bd0c122bfc4de81b911d2107c3c3806282db03bc00e802b169a02f40d383bd0a62036c0788ae1066a27e45d4816d17561a641ba8173175e3be415e91bd137a26fc4e18d7f131a22844e68d810f12101c0a187130a0206142b54173805611e4053803882db00ac5a680bd034e03c47c58baf022b2b845d480ef003a0ef408a41598d7a3abc3168fb2822f27cc3f790ba81e300ac0788117017a04dc5bb814d8f76038209bc02b017607ba08bc11700560d6498b411781e200ac60786d718fe473a078c0db01ea00ac078811708f2003c0a68e4f026e010c386934c829b045c23c800f00560d649a641378056045c093c479032d045e05e8117069a00ac06b8197110e394208bc0f100562e2406d80f501de53547908d83137a02f40d3853124c503c605e802b1712036c07a80ef003a069c06b800f006a03b44de8d830f7a3c8457f8ce51539036e0158ac101e2419c01581171712036c56080f123e22d8c23c9365169a03bc00e8bab017a1a7423b81a70a620ef4a1981238fb22eb208bc0f101b600ac56090670176006a08ac97303262eb2078c23901b600ac56080f1108a05d2078c02b15c2036c23c9365169a03bc00e87c715fe03c45d5811382c603ce7b687451d8246f2078c0ef003a00ac5a68aff06fa2b0457080db08f24d94078800b262e1af462687d90c8620bc2ba8ec113cd03c61a78cab262d036e007802b15821eec5bb87bd15fe245c44d409b857a03bc00e87c72252278c1de838300621f5c00740958072011401580ef003a2d445d58ae5178a025404d80db160650445629129077a048a06dc02b26122b945d58b5101de00741be832b1da237244808ac4813700ac01c8bc526122eac9f0891d123e2634a71818301362c0c3de87d9001d026e47488c9012a2d9c572802b17562d4401c804528220d0c56288eb066a06442cd803d1ef102563e38095022600c204acae516a2002c18f80ef003a3fa401c8bc5057a00ac9848bab00d63db47c48b03158a05cc37189c880d703bc0844039808a00ac077801d08f2003c3dd80390d9e01ac5a8948517562dec3e98e7d062a069c04a800b02121ef45568b0322c62b1204accc71e3d01ae01c86cf08f200ac04a806b0136331c8e7409b805602540358ae101de007401c8e7d034e0ef436787cd105e1f4c18a800b220a064c7968f26812b00e423c800f1cfa069c36787cd105e1f4c18a80ef15ae1ef457a8343001615440c981eb012a2d4a035c03908f2003c73e81a70d9e1f3441787d3062a03bc00e83bd00d60aec1ad800b03261ef429c93a501e501ae077801d007211e40078e7d034e0ef41c186cf0f9a20bc3e9831500d62abc0c8892303262b9a035c479001e08e401c86cf024e3f1406080ef003a39f40d383bd0f9a20bc3e98315005601ac3cc83430016064c0f581091fa202563a78f2680d703bc00e809514fa002c48e8cc711921ef40354039847211e49d08479190200e404d87d110c2069c077800f01b61ee498f40db834e01140159163001e064c077801d0056226c3dc8b4f15c62b0c93b8bb8813732046448479001e0d0c05e81a70326323a01cc17b005703bc01c80190fda1eec015882f02da1bec5a38c3319f2427c87e87bd16a22b5c5a287d115ea0c541ad8343001615446029487120e03c460685d31e7e11b408b402b847203bc00e8039034e00ac6198879213e1f343e8831501363a841ad800b0aa204540688d83137a29542f6800700050346077801d001641fc7588f0d26d5026e015801919f24282015c02b0136471c0da800281370654015803901de4d6c4ed85511942000c9ad800b13b61b5c00c87ed0072069c7138f8d08c6010c3f281831e4e077c06d85ea805700643f68039034e03bc00e809b030e1ef401587a1055a16cc44c809d83262c12015c02b01de007401c81a7030e0ef40a6809b033204dc9b28b6b033a00f404e8159001502769b28589174203347d3809d01a1066648b8039034e03bc00e8aaf03321f4c6638315001630246c189bd10e619820ccd19915bd04de09b8159998e4664001413781de007400c83830072069c32b800b13ce247448c8d8318e2346c77e8193026d00ae0a6809b02b2000c8cc802b198e2b740cc8b9082b300643f687a1055a00640c3809b0f7a16cc01c81a7003203bc00e889902b22c120ccc0ef003a00e40d3800b17d6053448b92f70032061c1c187c713ce3a5c48c8109171a31c435e91bd1cde01ba0c3c00315ae2d540a6809b0072069c00c80ef003a46640158b490f7a2bd448b8beb198e2adc737800b018a2d4a015d1990fa6389c23185c118f23e9c077802b0bfe1f940c3414d800600e400c809b03861fb43f287350f7a1c242d59359198e0d6c0a6409b80321fb407785030332026c9a38377063e0cd400593a324a60e5c05b90f3050612d42ae419da6ca0cd4574409b80321fb401c81a70a06) (ReplayFast.packedGroup 6 0x11405e81a70a6208e40a486cd1f8a030402c8745014e0ef40178dd91d82337a02cc01300020054077801d16aa4d945838ae9143240bc02c40638472000403180890101026e010802b057605242588bf08113004c010800100564d6c064804109a60502031c02100260004077801d0176018c08d80bd15ee2d145b58ad901e6069a031c02101761fb405e80210026000400a802b01de00740d38531099e4acc4d788fb0e8a03cc4098b011386053ca054021847202f401080d700c5008605e808901363a7c050882f0026461c15d8001002a00ac077801d034e221c1de92631386228405580ff24d23ae45728ad915ba04043a28020815703bc00e801300560ef493189bf131a1a4400089af25120af43a287850dfe54ac00140a18026461c000801500562d4457a8b4906ce1ef40078859034e1d14010810f2565026e044809b014202f40098b5516a2005404f81a7010a1d149ab8021168902860448013000200ac077801d014238d405e81a7010a0ef49ab92688143005404d809f011202f40098015005603bc00e81a70a6231b4760839081370224009800101de00743e38b8d15f62d2456e8113172102260098001002a00ac07780bd034e14c4044809b0d7a0aec7d987430892028457d8abd16be2d2456e8b910a1a0e42050c01500ce069c015853100020284053c0fd15e9028600a809f0026000401580ef003a3dac4de89c3126a22841c893f115a216cc5588f65160d026e04480ef003a02f40d3802b0a6219c40098001002a487c64687ed010a0aec8c38791013e26bc47d84c50ff2524c7c982bd102a1d2c29a858113b22c044df89c1131a258c3c58f5903121c442be40858002021490f4089817a004c000802b0bea3a6c8c58887010b1fb43c880ef003a069c01585310026000400a809f135e23ec26792b31f2620548fb8ab080cf00e40338abc8073160404d402f95a22bdc5588b070b2e0222009c0bd00721b0c23c800f000200ac042921f04721ef48c58013023e34f4237845b015604448c5802f0eba1cda009c00108f2003c01580ef003a02143de8af50a7208e490f81a700721b0c00a8013057600d4881879880271b0c3e6847901de11bc1ed810308b601cc07585711c7a4ae405780130e3a1faa042c039280a00e4833802b0a62069c0778479001e00040428014807303bc23c800f0002005401580bd034e14c401c8fd900c602160058ca1010a04243de8bf2810b00042bc801480c700aca1e403980c600ac05e801b08f2003c000921f0f7a14e45818085006a3d6c01c408580022bd40158531034e0054077801d04ce440c4de8d830fa6386c501406388f24bec000c063032600040508085020d02868348000810b00041ac808500861b5c9e980ce80cf166c5af4001817a035c007802b000202140338039006a064c07781a70a62031c2a589bd1afe331c34886cf2455019e06b800f0326000400a802b01de00740c186fb017a069c44380a1014e1f446698315001615447938067021207ac5568aae814f00ac06b80bd110e0004077800f018e0d0c00193bd0c3e001a050c0bd034e02140c98001005603bc04a8bc502de47e204dc585157102160428cfd0142021416c80150056026c23c9133034e4d5c05880de81370104042809b024208e204dc0bd0056151a042c001014e2b1467e8001176e4e840008ae503262f0c5a88015005611e40428183178a026c72240a78006064c000802b01de1f843ed81a70a6233f400780a706660c541a1800b0aa203440848fd10e9e03da04dcdef0135034600780bd018f00ac01a8531034e03bc2a892f715420342031c00127ae000a016c0ef003a091c1808cfb06e5000606b8001002a00ac077801d001e1eec01680c716be2dcc5a4803501b6018c4278383157a2e442cd838b12ce228476890ab15b9031e06986bd0d961a44063802d005602f444389c50df6003c3328c7281a7031c05e80d281bf139400740d380561d52063c00f01a61b0c672810c805b00ac74d8063018d000611c80630002000c2af87e500561f8429881a7002a03bc7cf87db22f6060c4438d391d3626fc646898d01c631ca000c0030fc2069c07780db0abe0054015801d215600043f286bd2316060c3ed8d39001e221c4de89c3277a360c450800b25ee523c0168c091fa20e4c55740db81be075a031c0ed1f15005605e8015022a0d0c005802b00c62ebc077801d169a03c457080db01ea039c5c48f211b0624742f4800f137a53540d385310fb23c92073c0e7022b00ac57f80fd8f7a0382073c02b02f61f1c0b180ef003a00541a1800b005653540788ae1169a018c5d782bd01b60cd408c812703be05b48de89bd137e270c6c188a105f6101c07e8c2b16c6039c08a416d975e1cec6f18114824f00ac5a680f101b62b8419a8063175e002c077801d0232535407a8a1b0f9e0a7a08ccbab246239d2031c02b01e211e400787bb16ee018c08c803926ae065a08cc02b08f200548e780ed88f2003c1a1811880c700ac23c800f006a018c4de80bd005603bc00e80ed034d018e0158b8908f203bc00a80db01ea360c7908343239d0056015801500c6049c5d7406380c600ac05e8531034e03bc00e8b4d077a05b440a80352256003a0b6c0f1002a00ac4868b4d15c203bc00e80bd034e0af45d4806317120ef429880db066a)) (q (ReplayFast.packedGroup 6 0x4e00080172016004a017c01b0002005c1aa801509361f4c013c02b004e1b8a015c001002e0d543e8801b00a2054c001401f8dae2132009c003006a004a00dc0171c1a000200cc0cd0895005e11c80e12142006400a849b000203bc00e86bd00f60f3400d882f10e221ec432800f034e007c6558e611e320c541a487a106d6002c23687bd239e4f2c56885b30a6a166c01e8017094d007e000801b10e2006403d91cf0002006c438800f25c2006400086bd002a01ec1e6801b105e21c40078865034e007c005887b280a0ab43de87a10726027200fc03500320054077801d148a26f46c18c2d0f7a2bec57f8ab10b02124c73f401b989a0066000801910f6365c228401980061f9400180191b9e005424d8001012e063c65a4019800600643ed934d001d006600187db001e1f8400a849b0c4e496c0018dcf002a126c0008019031e33cca5283610d99006600187e1034e00043ed800f106a189c6e780ef079a1f4c73083490bc1005611c8001002a006489e80bd034e006c00f802f201609bc13191e30072012c01580012336010469b8ad5081e37142428515262215cc25b8a1724aa4d8a025c00104de003c3dc83550fa61a447e98cc903be03ac235856f0bda064c8f44039800200bc89e801f04de402c131800f2506069c077801d00160f1c000913d005e09bc805826323364e8c00791e3005600e41bb87450a3100e60d380ef003a002c1e38001227a00bc1aa87d30d2209bc805826323364e8c8f1802b15d207ac02a89071b0630344de8679021611b4481402f81ae000409e921e805700041af8e4e803f000428d8e9b10e2012a00dc001003e02f40d38001227a00ac137801a8057000409e8e24803703bc000801d0fb24b1462d817f00f1006605e8001034e006c13780191cf6009e001800106aa504a011c5ed00a6000a00cc001034e006c706801904de003c13289848037000400d88710281006e077801d15ee000462c87cd0fa2002c18a835f078e2b643de800f08f23aac5b588b11d6a524a00cc01900010056000801500362d8c00cc01920164c8a00dc0010036007e8c58e9b13d621c496a401ba6ae02f4000913d00360d24077835500160d841af8315003a069c00f80191f1e20cc905401f81de00740d383c7175e2eac57081971162048a00dc0011c3a1f44645887d032d00562af8627002a006c001800118b60d2470e80ef1c9e27ac62c921f0fa643b40038117012628d409d81b1081e349200dc0d7002a006ca02801b003e003c00a86270abe1ef457b8985004300041a48e8315e61af40ac84fb0f0e304c103846322aa009c276812505ce3aa42468170803f03bc06d81408037003c00d87bd1cf6245c57b401b9cf602f40078001002a235c5b5884b00364f842af8b670692189c0d387450f7a273c57b89bd1afe3a0c27d805b08c6000c88d87e50ab602345b4867701264ecc0ef80d90fdd006e0078001002a0d2473d8aa9264500560008015258a003c3de801b15ee40cc1768e7a80370004962800f283e42848768002802b002c00a801b01ae000489e800b26ae02f4007862701de00740d391e3274603341cd81568037002c00a8ad915720334192800301de00743f087db034e003c41a8156802b03bc00e809f0c4e0004729835f1c9e00e455c80cd00061f843ed81a723c60f1c4a7881480271f6c007400181fa006c000801f004200540098b010046069c4ed81e08047000404540138f8e058c00d8001003e2bec0098b07004200540f091f115ee52b48338b028043007c00080ef0036002c00980150056007405e81a70a62154401080850f2226bc9599187013e256418f82bd00463e4c4df89c3016a2764580898d11421aac4f3814306fe173c87388a2804303bc00e80bd034e006c00f8551005614c40058013000200540108af516922b5c4ac8319137a0fe46c186bd00d2077c2854021817a069c11c801f0002006c0058013005650c407e8b0700c20b8c6c3918b0d7a40ea00fc2390002007c0108b5100b24aca010c021003e2d140098b5500022bd400d800b002a00ac077801d0ce21a7405e87bd034e14c40078f151dea02ec4df8ad703d603e200fc0210036004c015802f0ce202f400f80bb110e063200fc0ef003a006c005802f004219c405e81a7005614c41dd800100260054a1882e300d63c8c1be83911a6a22e48c3801f1dea39d4a5189bd198a360c23a8471012100be010802f010202544ed8062810300bc02ccc4d0006004c01587e1281900be017800102ce2c02017c02f02562622017c013249a006c005831701de00741be83bb0042004c00a87c710ae3ae448e89191b0631c43e082270fe600c43ef8182804302f400d80130002069c010802f0d921b5485088ad099d00be01580010036069c01080130f9a1f4c44383650196461c8ee88ac804308e4009802b0dbe398200dc14d0042004c0008015005603bc00e801b005e016457c929f168e2dec1be8405280a477455d8aa526e22b6c5ae9095123a247c4748935131a3aec6f54059817a006c01080130056016403182bb01920d3c04d81370dc5018e0008b03002600ac3de800f0176010404a84d32511016601580130002035c0078887189a4282017c0130002467200dc0bd005e0d340108671026e006a017c0210002018c24d86710026005401580ef003a) (ReplayFast.packedGroup 6 0x23c9ed81cb00da453a009c0710dfe039c014805f0026005401a801f0056225c02080dd0d4a07ac05e8015005600c403d8001182101c606b802c805300a402fc0e100c100a6073802308261bfc0738029004620e42ac84e100b100b604880208053039c231802310fe004c37f8029005a00c40388cd5013e017c00686630ece1e9a038c87f05960b14840805d0c1a067c327405f90fe335404f8081001a194c219882d0c824bca016c46300e2005443f801f005600bc40480010106024c02086a503d63b3c4bc8c0d121626fc33480a1015e0174144805f0aa64b8c0468c05077210cc21781a10059017e43f80ad0336068400c832500d200ec12a805f001a1e4c993864a815f067c2eb80ad8866193c1dc8cea814321fc16587a3210238bc0cf8654812721fc0aa86d3059a28e40218d5b055208fa041c80908c621fc3318083059a28e40508d5b0556398a041c6630372202400a846308b621fc015802f00821a940f58ecf12f219f404187a71ab60aac219842f033e0684609802c81070abc165821f00ba0c54056808c80e3118c22d887f0d763c0c598819b00e2175c84085530142304c16594b5008a10dc041802c80e32cc40cd807310fe193c32a8f0b166a1e5c16691530c4a1a32014c02301ce118c41c802122820242009c0230dfe01c40448013005217540a3855508ba3f9407240718046037c0708c770041008e0b1823901d6004c01f802f0dfe008c06b802100aa038403e803b00e2005400091a7015e007c34886d30126010402c801d221e00ac299833d1d0613ec23180d12982156c07788aa815f005401091a7003e02bc02080590d4a304c7418315017e0cf401540bf878e384a057c58d0121024e00a89750d4a1ef4020858d003501c601089f7012601c404840939e06024c0e5805881271aec04789f700760154404803f0126007402c8c1327b601b48a08e831e76431c18a801918a200aa049c6bb011e02fc8c586bb13da3b5c047859100b2024c0578c12817f1aec1ed80bf00e6025c2b84093927e024c8af408f88b6199a011c02300c3035c010402381c203ac00986ff011e006403091a7003e20243f68023006a0bb40788041002a00043528533005601ec06e8e12811f00bc07080eb00261bfc03080f50fe2023a07ac0f5006a003c19a852d0081023e40487ed004603c400a8035007e064404780f9124503c68c594f301e103e601a83bd01e701f401d40f19e0627dc35d81d3071d03b634886bb01d902a623180a91c5d03be63c90b681db3b3c00a40eb8cae039e06b808881cb1f0400d40e3811614cc9784029805e00a43808012816302c456640e1805e1c0c01440df81be27540a240df82d605a439583ac81bb2fb4015831f0081036e10287f481b31e14271878880231b040084003a6a2000a069c133000503462e48002819f04bc00140cd8992000a065c605000503263008002818f17fc00140c58b82000a05dc4c7000502d641f820c80f301e4a5340118a220042058c8ef004102ae6948020814f01e48d740a18da6534a04fc86b01c9027692f8020813716bc0014097a572000a04ac69b0ced024e3d487a5058a008a048c7bd003500060008528811f00040c5408d80020c72045c0010459022600094a0810b000431a408180020f7203dc001248901e6000885280d70004911406780023ca2031c0012469018600091be80b300048ec405580024852029c0011f8d01460008fc2809700041b6404180022baa01fc001176100e60008a0c806b00045ab402f80022f3a016c00106d100ae0008b24805300045ea402780022202011c001110900860008bda803f00045b6401d80022e4a00dc001161100660008aca802f0004373401580022f1a009c0011779003e0009135164a53dc5ab400b8002476429691b8800f0fac000c003002e08e4077802f01b6004c003801b0002402c00a849b003a1f843ed81a723c6003c00c8baf15822e243f28183175a20444df898d00562b84062800b00421ee401340198fca006c009801917221f849b28017047203bc01780db002a126c03380010fb6402c8f181a7000e0d540c18811137a30b4011801f0d7a00849e9859128d2002a011c01b0fb631ca00cc0010fb6003c3f08239002a126c0d3801701de00bc06d80130036402c01180190fca54240c180dd280a00845c58c8d1b7d006601180150a6a005c11c80ef005e036c009849b00ce006c00087db20161f848f181a7000e0d5400e800b078e29144df898d0fca060c013801f0d7a4f4c2c8846d13d21adc56e8019155d009e00087db001e006c00b900b0fc2478c00a849b034e00bc7cf8b3b12d5008e3ed81348027006c000801706aa005424d87d3004e000400b823903b2069c1aa87d1105e09bc3e980070036005424d80ef003a036c65590ab02ca002c01f8129078e291405c867f091e1a0c4dd806d117200b40db81c700ba254c00987eb011e3e1437e40138472005c00a849b00020d5465580ef01b6076400d90ab02ca00fc05c8129091e01b43e98683034e007400583c7000e1f444178a45137622e401681b7038e01744a9911b13f5001e00d82390002005c1aa80ef003a17b400987d10fa615bc2b881d904de20bc0d38023000643b400390ab091e1a0c0b287e5275e002c0c18735078e2fec01489bb0aaa22e488d802d0bbd))) (q (q (ReplayFast.packedGroup 6 0x14c3d88073280e1e540408025012246c4046869b13a626f44df89c3047235fc4ce898d1142025433a802905da004c0284029a3621a6c2e188ff009e01e4534918d057a07a41398501093a0e0442d8032804b1ec4039806b0472009434886a11eb6017a012c0210f6200a40d282390f2a006c040940700e6014c0358193011201ec720802501ee26f402786ff133a0bb421c80508053008411c87b10f2a006c04085c3280e01cc029806b0a5a013c3518193011201ec6ec9433137a2674043805f013e00a4025405180be00e66f08076803708e401087b100e602bc8d8869b00ce1e54035809d0036031402f90c900ee02c46f080511342274c60680850072029a04ec7b1015e46c43ca807300d602cc04289d3015a0272059c021004e015c05940af8f62501c0358239004201cc2c6804f0f2a02fc0d2802500b7064c03d404b80c648dc038403980420cf474184fb08c6016c391863d002f0084609866d03a2005a006c02110fe03140c9804b0e6e02bca6081cb08c638bc8a082cb0512094c01c853d001a032c6b6403990fe3eec01c864a815f012c061873701920084231845b0cc602ba064c021018a19b42ad84e100da15040668fc880970084062819f074602e40ad855b219a012a061c8b3004102fe010833d1d0602ce27d846301a2155202bc021067a015c1d1913727aa0b42058c0c70052031463c80d50aad02be03692e2815b00841a985b4805303142ab8555018e10c401b91b70136064c4dc80bb005102ae0638ee0815317ec1e58814814f01cc02f80a5011252da050c0d70161027606b809c8017035c005409f81ae486a049c0d72549024606b8496811f035c055407981ae01e2046c0d7014d022e06b930a8113035c94a406b81ae01aa033c0d700cd018e06b8062810b035c994408381ae46e2040c0d72639015606b805480a7035c029407b81ae2f42013c0d7004d01de06b8acc80eb035c5c1407381ae2f22038c0d71765017e06b8b6e80b3035c1d9404f81ae2bb2025c45b01a501261768238807b0f1c07b403981921dea01bc0c70add00ce06c804f0f1100b6017800301ed008e00080f6800f001c19194fc8043035c02c401b818a3cd2009c0d70efe0162001c05f0026008c01c80710006039c00d80c702623b8406f8557086231e42b78ea5092a14f4326401b8006008c01c80e701ae00d4016882f10ce00c4000801b008203cc00e80151bb226f46bf82b700ee007a00dc6ff00421b4c3de8fdb003500b600186ff0046004c01c80e701ae0084019807d0076058c00e8015006a000441b8dd9137a35fc3de801b27aa010415b802d003d00ce079801d01ae00bc00a836f075e00cc30780df0a5a007c02084770d4a02f401a803100a60ef4a19403381ae1eec010402d912e150c36893db1f5d000e06b80890d76000c9ed802c80071bfc01180130072035c04486bb0092012c03a803300e605f401e8dcd137201c401b8d510196026c0678d19000500de03a89b90d0a01ec1f1803706f101ee065809b019e30dc0bc8312807b1aec025807300ea417416787a90a8610c401e404b927e4174689800d0a7a43ec3d4404981ae022437f8f02806f05dc189403381ae022437f8f0301ae022400980710072008c37f803308620122019cdcd0506020403a89b90066116402e814b0196026a019c2831b9a020403d86bb006e150c3e1853f00ba05449f481cb1aa2385406d84ad009600cc08e403780ea5454169803724d60edc04282e10619020635d893f20ba53946898717252e12348a8407b93ee3c0c141853f229d01de06f823880e308e4062802280931aec1ed403d9b9a4a5ca7240399ae6183c01180c51ae6183c01c802300261bfc03e807b007a0f5c56a840d082e14f40a39265011214740968080807b035c011807b033621fc6b9860f0072426c37f808900e200f42b7864b18f214f424a403d8106008c03d819b10fe004c024800d058a10bc01e833d0035012604186ff0046022403d819b00e235cc307803910fe3ec40098077007a006c19e923f0376431c09c81cb00920c42041c023011201ec010819f1ae6183c3de801b22820e84054407b8072008c43f807d00261bfc32881bf0a7a022403d887f0ca214f456a854108660b14040407b9ae6008c307807b074a45041d183a10112174c054407b8c1e008c00d807b0baa00f203dc01b00fa1bfc0118013007202f403d80b3007901ee56a887f0a820ed4328815f00f6066c49f407b95aa21fc1fa815f074e3f043bd8541037e01ec20e830a807b1ef4010403981ce035c05e80230042020c34886d10d760054369808d0082031c0188039003e008c00983d7058a0d1c00c803d005e17b443f86ff003a022c36285250a4e030403d8311067a0242046c02301960324006408380261bfc011887f01060084065800d058a1ebc0b08090810714f429187a4810321fc403802101022b5429e8a1309f60242040c87f0102026c041800d09a2066c21986510f4603a2041c87f0a7a14745098414810321fc040819b019e3efa040c87f001a14f4509805d186e43641658fbb085e1d841a289ee80f70b1415487aa80e31aec598403981c2008c43f8333005e00e437f873b00021aec59887a70f4a057416585410ef2017409f80c2805311147b040138472008c37f80e700be01c400986bb1e06) (ReplayFast.packedGroup 5 0xc40c98000800b08e40038031032600040358009008200ec00a80bf00560f1c0f580051e4e003402a4005800e0c5419280390031000e03e8007000a014c01a803100760ef40c9802f0006008a002c239000e01ac00480410062005405f8037015a00ac01f8063003207ac002801100761f9c017800300021bcc4be8d7f0cee03b43528f5b003d0046003806b00120104192801503d60fd4018877d078e0be479389071b0600043ab8759198626f438d9011234e019400f88f90d4a0602007c061000f01f4003400b90ba0082004c58d0041001e05e801b000e012c11c80210036001c024800f062a01ac0e8800905424f5404583e90172010c03681f700b1001e11c80110036001c3d8800a800f0084008800700360c5405b8013008a005c041914d0f6200a40264017804206846da4013804202dc845914101a2543a008c2390042004c00d801100d5004e11c8013004e006c02381cd0041004e11c802100d64f548a083a3000e004c00b4027804e00cc03540278036012401380478f62011a013c021000e009c027806b27aa015c8a08239002f118c4a98016809f0084150806a80930084024806a809b013c19381a4808f069419480768017013c19d8076800f011c00582390042006c0078bef05da001a005c0470036002c025c7b10b860cdc027404780421ec400d8047034a0c9c027858d00d5011e11c80bf00d500de063887f018a00dc84d8a1518be155201cc5b50041006e05e801b0072019c3d8805100d500e605e87b1280e1e5403991b100ba017c01c8085034a1acc3ca8047014a161c3e4899b133222e46388bff1b620f24054903500d201347584047834a1acc3ca8047137a360c4ce8eb1009603040638570808f016c3ca403980421ec4035801b0132013c03991b100ba017c3598795280e011c2e180810072038c3e4899918e2016a01cd1b10d661e540c9807b012640d405a89bd00e226740558038808f008403587b100e646c402e805f0d661e5400d8075014a038c3e489a1133226346388db1008e0ee402dd03500b5011e01094070f2a02a419e8099009e46c447f8c9f26fa44bc102819300f6024c30994bf1eae359403880470bda04fc27d8c370a92026c06680bb0ec901d6010809900ea0f5c8b580970add01d6010833d193e4df446780c103be023c05180a0809b15a403288d111e601fc0d6825104d60134721407380d6006c012823880a30094028405d8f6201ac00d918b00a31ed403a4047894218c43bc88128067008436080468053008405e802700ae13ec06881a2804b00844fb86bb004a017405c81050aad00969ed8020803702f4010806b0036)) (q (ReplayFast.packedGroup 2 0x19c01e803a801301f4003803b00d608e40008193000e0014001803100de019c05f80fb006900160c98007005d000e0c9800f0002001c070400184720004012806a800302f403e8239000e00c401d8005006a0ef40298003003a01ac00a80011bb226f46bf802d000e1c6c00591a700820adc00f4001800e) (ReplayFast.packedGroup 0 0x5e807d0002064c0038003000a0024015803100de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  intro h45 h58 h108 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3198,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,Z3927,Z935,Z935⟩,Z1609,Z2410⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3311,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z3992,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,Z2627⟩,⟨⟨Z536,Z3572,Z536,Z536⟩,⟨(R (R Z1348 u25 25) u59 59),Z4056,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1965 7),Z2754⟩,⟨⟨(R u71 Z732 71),Z3816,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1484,Z4120,Z1484,Z1484⟩,Z2228,Z2878⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z3241 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z974,Z3944,Z974,Z974⟩,Z1627,Z2432⟩,⟨⟨Z425,Z3339,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4008,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1821,Z2655⟩,⟨⟨(R Z577 u108 108),Z3618,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1381,Z4072,Z1381,Z1381⟩,(R u71 Z2003 71),Z2784⟩,⟨⟨Z784,Z3862,Z784,Z784⟩,⟨Z1518,(R Z4136 u45 45),Z1518,Z1518⟩,Z2304,Z2903⟩⟩,⟨⟨⟨Z188,Z3273,Z188,Z188⟩,⟨Z1001,Z3960,Z1001,Z1001⟩,(R u65 Z1670 65),Z2470⟩,⟨⟨Z474,Z3424,Z474,Z474⟩,⟨Z1187,Z4024,Z1187,Z1187⟩,(R (R Z1874 u5 5) u45 45),Z2677⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1404,Z4088,Z1404,Z1404⟩,Z2051,Z2809⟩,⟨⟨Z872,Z3885,Z872,Z872⟩,⟨Z1541,Z4152,Z1541,Z1541⟩,Z2356,(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3295,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z3976,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2580⟩,⟨⟨Z507,Z3498,Z507,Z507⟩,⟨Z1306,Z4040,Z1306,Z1306⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨(R u7 Z694 7),Z3761,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1420,(R Z4104 u45 45),Z1420,Z1420⟩,Z2177,Z2838⟩,⟨⟨Z899,Z3911,Z899,Z899⟩,Z1571,Z2376,(R u125 (R u121 Z3143 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,Z3931,Z945,Z945⟩,Z1613,Z2414⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3317,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z3996,Z1105,Z1105⟩,Z1780,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z550,Z3578,Z550,Z550⟩,⟨Z1365,Z4060,Z1365,Z1365⟩,(R u7 Z1974 7),Z2758⟩,⟨⟨Z749,Z3827,Z749,Z749⟩,⟨Z1492,Z4124,Z1492,Z1492⟩,Z2232,Z2884⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3252 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3948,Z979,Z979⟩,Z1632,Z2439⟩,⟨⟨Z450,Z3375,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4012,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1825,Z2659⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3633,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1385,Z4076,Z1385,Z1385⟩,Z2016,Z2791⟩,⟨⟨(R u1 Z795 1),Z3868,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1523,Z4140,Z1523,Z1523⟩,(R u125 Z2316 125),Z2908⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3277,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z3964,Z1013,Z1013⟩,Z1693,Z2477⟩,⟨⟨Z480,Z3434,Z480,Z480⟩,⟨Z1202,Z4028,Z1202,Z1202⟩,Z1883,Z2681⟩,⟨⟨(R u70 Z664 70),Z3708,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1408,Z4092,Z1408,Z1408⟩,Z2061,Z2813⟩,⟨⟨Z878,Z3899,Z878,Z878⟩,⟨Z1549,Z4156,Z1549,Z1549⟩,Z2360,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3299,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z3980,Z1057,Z1057⟩,Z1744,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z516,Z3510,Z516,Z516⟩,⟨(R (R Z1317 u89 89) u122 122),Z4044,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2699⟩,⟨⟨(R u7 Z704 7),Z3775,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1425,Z4108,Z1425,Z1425⟩,(R Z2195 u59 59),Z2844⟩,⟨⟨Z905,Z3915,Z905,Z905⟩,Z1581,Z2380,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3232 u59 59) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z3935,Z950,Z950⟩,Z1618,Z2419⟩,⟨⟨(R u1 Z379 1),Z3322,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4000,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2647⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,⟨(R Z1373 u123 123),Z4064,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1988 71),Z2765⟩,⟨⟨Z758,Z3831,Z758,Z758⟩,⟨Z1497,Z4128,Z1497,Z1497⟩,Z2236,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3265,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z987,Z3952,Z987,Z987⟩,Z1636,Z2456⟩,⟨⟨Z457,Z3382,Z457,Z457⟩,⟨Z1168,Z4016,Z1168,Z1168⟩,Z1835,Z2663⟩,⟨⟨Z612,Z3651,Z612,Z612⟩,⟨Z1389,Z4080,Z1389,Z1389⟩,Z2023,Z2796⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1530,Z4144,Z1530,Z1530⟩,Z2329,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3281,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z3968,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1718,Z2485⟩,⟨⟨Z490,Z3446,Z490,Z490⟩,⟨Z1212,Z4032,Z1212,Z1212⟩,(R Z1901 u69 69),Z2685⟩,⟨⟨(R u70 Z673 70),Z3721,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1412,Z4096,Z1412,Z1412⟩,(R Z2139 u41 41),Z2819⟩,⟨⟨Z886,Z3903,Z886,Z886⟩,⟨Z1558,Z4160,Z1558,Z1558⟩,Z2365,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3303,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z3984,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,Z2594⟩,⟨⟨Z525,Z3517,Z525,Z525⟩,⟨(R Z1321 u122 122),Z4048,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),Z2716⟩,⟨⟨(R u71 Z717 71),Z3786,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1430,Z4112,Z1430,Z1430⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2853⟩,⟨⟨Z921,Z3919,Z921,Z921⟩,Z1585,Z2388,(R u58 Z3176 58)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3236 u59 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z958,Z3940,Z958,Z958⟩,Z1622,Z2427⟩,⟨⟨(R u65 Z405 65),Z3331,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4004,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1798,Z2651⟩,⟨⟨Z565,Z3614,Z565,Z565⟩,⟨Z1377,(R Z4068 u45 45),Z1377,Z1377⟩,(R u71 Z1997 71),Z2778⟩,⟨⟨Z772,Z3858,Z772,Z772⟩,⟨Z1509,(R Z4132 u45 45),Z1509,Z1509⟩,Z2240,Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3269,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z993,Z3956,Z993,Z993⟩,Z1640,Z2461⟩,⟨⟨Z466,Z3388,Z466,Z466⟩,⟨Z1176,Z4020,Z1176,Z1176⟩,(R Z1849 u108 108),Z2667⟩,⟨⟨(R Z627 u69 69),Z3658,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1394,Z4084,Z1394,Z1394⟩,Z2034,Z2803⟩,⟨⟨Z845,Z3881,Z845,Z845⟩,⟨Z1534,Z4148,Z1534,Z1534⟩,Z2343,(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3291,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z3972,Z1035,Z1035⟩,Z1725,(R u58 Z2559 58)⟩,⟨⟨Z501,Z3479,Z501,Z501⟩,⟨Z1269,Z4036,Z1269,Z1269⟩,(R u6 Z1909 6),Z2689⟩,⟨⟨(R u70 Z679 70),Z3754,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1416,Z4100,Z1416,Z1416⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2824⟩,⟨⟨Z895,Z3907,Z895,Z895⟩,⟨Z1566,Z4164,Z1566,Z1566⟩,Z2369,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3307,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z3988,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z532,Z3550,Z532,Z532⟩,⟨(R (R Z1344 u25 25) u59 59),Z4052,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1951 70),(R u125 Z2728 125)⟩,⟨⟨(R u71 Z726 71),Z3792,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1475 u89 89),Z4116,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2224,Z2857⟩,⟨⟨Z928,Z3923,Z928,Z928⟩,Z1590,Z2399,(R u125 Z3186 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3199,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z3928,Z937,Z937⟩,Z1610,Z2411⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3312,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z3993,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2630⟩,⟨⟨Z537,Z3574,Z537,Z537⟩,⟨Z1353,Z4057,Z1353,Z1353⟩,(R u7 Z1967 7),Z2755⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,⟨Z1485,Z4121,Z1485,Z1485⟩,Z2229,Z2880⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3245,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z975,Z3945,Z975,Z975⟩,Z1628,Z2433⟩,⟨⟨Z434,Z3341,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4009,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1822,Z2656⟩,⟨⟨(R Z578 u108 108),Z3619,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1382,Z4073,Z1382,Z1382⟩,(R u71 Z2004 71),Z2785⟩,⟨⟨Z786,Z3863,Z786,Z786⟩,⟨Z1519,(R Z4137 u45 45),Z1519,Z1519⟩,(R u125 Z2305 125),Z2904⟩⟩,⟨⟨⟨Z189,Z3274,Z189,Z189⟩,⟨Z1002,(R Z3961 u45 45),Z1002,Z1002⟩,(R u65 Z1673 65),Z2471⟩,⟨⟨Z475,Z3425,Z475,Z475⟩,⟨Z1194,Z4025,Z1194,Z1194⟩,(R Z1875 u5 5),Z2678⟩,⟨⟨(R u6 Z647 6),Z3689,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1405,Z4089,Z1405,Z1405⟩,Z2054,Z2810⟩,⟨⟨Z873,Z3886,Z873,Z873⟩,⟨Z1543,Z4153,Z1543,Z1543⟩,Z2357,(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3296,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z3977,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2583⟩,⟨⟨Z510,Z3501,Z510,Z510⟩,⟨Z1307,Z4041,Z1307,Z1307⟩,(R u6 Z1921 6),Z2696⟩,⟨⟨(R u7 Z695 7),Z3762,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1421,Z4105,Z1421,Z1421⟩,(R (R Z2191 u41 41) u59 59),Z2839⟩,⟨⟨Z900,Z3912,Z900,Z900⟩,Z1572,Z2377,(R u125 (R u121 Z3144 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3219,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,Z3932,Z947,Z947⟩,Z1614,Z2415⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3319,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,(R Z3997 u45 45),Z1110,Z1110⟩,Z1783,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z551,Z3579,Z551,Z551⟩,⟨(R (R Z1370 u89 89) u123 123),Z4061,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1976 7),Z2761⟩,⟨⟨Z751,Z3828,Z751,Z751⟩,⟨Z1493,Z4125,Z1493,Z1493⟩,Z2233,Z2885⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 Z3253 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z3949,Z981,Z981⟩,Z1633,Z2444⟩,⟨⟨Z451,Z3376,Z451,Z451⟩,⟨(R u71 Z1156 71),Z4013,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2660⟩,⟨⟨Z607,Z3641,Z607,Z607⟩,⟨Z1386,Z4077,Z1386,Z1386⟩,Z2017,Z2792⟩,⟨⟨(R u1 Z798 1),Z3873,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1525,Z4141,Z1525,Z1525⟩,(R u125 Z2318 125),Z2909⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3278,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z3965,Z1019,Z1019⟩,Z1695,(R Z2482 u108 108)⟩,⟨⟨Z481,Z3436,Z481,Z481⟩,⟨Z1204,Z4029,Z1204,Z1204⟩,Z1890,Z2682⟩,⟨⟨(R u70 Z667 70),Z3710,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1409,(R Z4093 u45 45),Z1409,Z1409⟩,Z2063,Z2814⟩,⟨⟨Z880,Z3900,Z880,Z880⟩,⟨Z1550,Z4157,Z1550,Z1550⟩,Z2361,Z3096⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3300,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z3981,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1745,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z519,Z3512,Z519,Z519⟩,⟨(R (R Z1318 u89 89) u122 122),Z4045,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2700⟩,⟨⟨(R u7 Z706 7),Z3778,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1426,Z4109,Z1426,Z1426⟩,(R (R Z2196 u41 41) u59 59),Z2845⟩,⟨⟨Z907,Z3916,Z907,Z907⟩,Z1582,Z2381,(R u125 Z3155 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3233 u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3936,Z951,Z951⟩,Z1619,Z2420⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3324,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1127 7),Z4001,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1794,Z2648⟩,⟨⟨Z555,Z3603,Z555,Z555⟩,⟨(R (R Z1374 u89 89) u123 123),Z4065,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2766⟩,⟨⟨Z760,Z3832,Z760,Z760⟩,⟨Z1506,Z4129,Z1506,Z1506⟩,Z2237,Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3266,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z3953,Z990,Z990⟩,Z1637,Z2458⟩,⟨⟨Z459,Z3384,Z459,Z459⟩,⟨Z1170,Z4017,Z1170,Z1170⟩,Z1837,Z2664⟩,⟨⟨Z613,Z3652,Z613,Z613⟩,⟨Z1390,(R Z4081 u45 45),Z1390,Z1390⟩,Z2025,Z2797⟩,⟨⟨(R u65 Z824 65),Z3878,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1531,Z4145,Z1531,Z1531⟩,Z2340,(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3282,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,Z3969,Z1031,Z1031⟩,Z1721,(R Z2486 u108 108)⟩,⟨⟨Z493,Z3463,Z493,Z493⟩,⟨Z1213,Z4033,Z1213,Z1213⟩,(R Z1902 u69 69),Z2686⟩,⟨⟨(R u70 Z674 70),Z3722,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1413,Z4097,Z1413,Z1413⟩,Z2161,Z2820⟩,⟨⟨Z889,Z3904,Z889,Z889⟩,⟨Z1561,Z4161,Z1561,Z1561⟩,Z2366,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3304,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z3985,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2613⟩,⟨⟨Z526,Z3524,Z526,Z526⟩,⟨Z1322,Z4049,Z1322,Z1322⟩,(R u70 Z1947 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z720 71),Z3787,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4113,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2854⟩,⟨⟨Z924,Z3920,Z924,Z924⟩,Z1586,Z2389,(R u58 Z3177 58)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3237 u59 59) u61 61),Z35,Z35⟩,⟨Z960,Z3941,Z960,Z960⟩,Z1623,Z2429⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3333,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1142 71),Z4005,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1799,Z2652⟩,⟨⟨Z567,Z3615,Z567,Z567⟩,⟨Z1378,Z4069,Z1378,Z1378⟩,(R u71 Z1999 71),Z2780⟩,⟨⟨Z775,Z3859,Z775,Z775⟩,⟨Z1510,(R Z4133 u45 45),Z1510,Z1510⟩,Z2241,Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3270,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z995,Z3957,Z995,Z995⟩,(R u1 Z1644 1),Z2464⟩,⟨⟨Z468,Z3390,Z468,Z468⟩,⟨Z1178,Z4021,Z1178,Z1178⟩,(R Z1850 u108 108),Z2674⟩,⟨⟨(R Z628 u69 69),Z3660,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1395,Z4085,Z1395,Z1395⟩,Z2035,Z2806⟩,⟨⟨Z847,Z3882,Z847,Z847⟩,⟨Z1535,Z4149,Z1535,Z1535⟩,Z2345,(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3292,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z3973,Z1037,Z1037⟩,Z1727,Z2560⟩,⟨⟨Z503,Z3488,Z503,Z503⟩,⟨Z1286,Z4037,Z1286,Z1286⟩,(R u6 Z1912 6),Z2690⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,⟨Z1417,Z4101,Z1417,Z1417⟩,(R (R Z2168 u105 105) u122 122),Z2829⟩,⟨⟨Z896,Z3908,Z896,Z896⟩,⟨Z1567,Z4165,Z1567,Z1567⟩,Z2371,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z315,Z3308,Z315,Z315⟩,⟨(R u70 Z1093 70),Z3989,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,(R Z2619 u59 59)⟩,⟨⟨Z533,Z3563,Z533,Z533⟩,⟨(R (R Z1345 u25 25) u59 59),Z4053,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1952,(R u125 Z2735 125)⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1481,Z4117,Z1481,Z1481⟩,Z2225,Z2858⟩,⟨⟨Z929,Z3924,Z929,Z929⟩,Z1591,Z2401,(R u125 Z3187 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3200,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z939,Z3929,Z939,Z939⟩,Z1611,Z2412⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3313,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z3994,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,Z2639⟩,⟨⟨Z548,Z3575,Z548,Z548⟩,⟨Z1354,Z4058,Z1354,Z1354⟩,(R u7 Z1968 7),Z2756⟩,⟨⟨Z745,Z3824,Z745,Z745⟩,⟨Z1488,Z4122,Z1488,Z1488⟩,Z2230,Z2881⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3247,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z976,Z3946,Z976,Z976⟩,Z1629,Z2434⟩,⟨⟨Z437,Z3372,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4010,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1823,Z2657⟩,⟨⟨(R Z579 u108 108),Z3620,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1383,Z4074,Z1383,Z1383⟩,Z2005,Z2786⟩,⟨⟨Z787,Z3864,Z787,Z787⟩,⟨Z1520,(R Z4138 u45 45),Z1520,Z1520⟩,(R u125 Z2310 125),Z2906⟩⟩,⟨⟨⟨Z190,Z3275,Z190,Z190⟩,⟨Z1003,(R Z3962 u45 45),Z1003,Z1003⟩,(R u65 Z1679 65),Z2475⟩,⟨⟨Z477,Z3432,Z477,Z477⟩,⟨Z1198,Z4026,Z1198,Z1198⟩,Z1879,Z2679⟩,⟨⟨(R u6 Z648 6),Z3690,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1406,Z4090,Z1406,Z1406⟩,Z2059,Z2811⟩,⟨⟨Z875,Z3895,Z875,Z875⟩,⟨Z1544,Z4154,Z1544,Z1544⟩,Z2358,(R u58 Z2972 58)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3297,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z3978,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,Z2586⟩,⟨⟨Z512,Z3508,Z512,Z512⟩,⟨Z1309,Z4042,Z1309,Z1309⟩,(R u6 Z1923 6),Z2697⟩,⟨⟨(R u7 Z697 7),Z3763,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1422,Z4106,Z1422,Z1422⟩,(R (R Z2193 u41 41) u59 59),Z2840⟩,⟨⟨Z902,Z3913,Z902,Z902⟩,Z1578,Z2378,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3221,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z3933,Z948,Z948⟩,Z1616,Z2416⟩,⟨⟨Z368,Z3320,Z368,Z368⟩,⟨(R u7 Z1116 7),(R Z3998 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,(R Z2645 u123 123)⟩,⟨⟨Z552,Z3591,Z552,Z552⟩,⟨(R (R Z1371 u89 89) u123 123),Z4062,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1977 7),Z2762⟩,⟨⟨Z752,Z3829,Z752,Z752⟩,⟨Z1494,Z4126,Z1494,Z1494⟩,Z2234,Z2886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3262 u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z985,Z3950,Z985,Z985⟩,Z1634,Z2448⟩,⟨⟨Z453,Z3378,Z453,Z453⟩,⟨Z1158,Z4014,Z1158,Z1158⟩,Z1829,Z2661⟩,⟨⟨Z609,Z3642,Z609,Z609⟩,⟨Z1387,Z4078,Z1387,Z1387⟩,Z2019,Z2793⟩,⟨⟨(R u1 Z804 1),Z3874,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1526,Z4142,Z1526,Z1526⟩,(R u125 Z2322 125),Z2910⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3279,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z3966,Z1022,Z1022⟩,Z1704,(R Z2483 u108 108)⟩,⟨⟨Z484,Z3437,Z484,Z484⟩,⟨Z1207,Z4030,Z1207,Z1207⟩,Z1895,Z2683⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1410,Z4094,Z1410,Z1410⟩,Z2117,Z2815⟩,⟨⟨Z882,Z3901,Z882,Z882⟩,⟨Z1552,Z4158,Z1552,Z1552⟩,Z2362,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3301,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z521,Z3514,Z521,Z521⟩,⟨(R (R Z1319 u89 89) u122 122),Z4046,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2703⟩,⟨⟨Z709,Z3783,Z709,Z709⟩,⟨Z1427,Z4110,Z1427,Z1427⟩,Z2214,Z2849⟩,⟨⟨Z913,Z3917,Z913,Z913⟩,Z1583,Z2382,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3234 u59 59) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z3937,Z956,Z956⟩,Z1620,Z2421⟩,⟨⟨(R u65 Z396 65),Z3327,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4002,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1795,Z2649⟩,⟨⟨Z556,Z3610,Z556,Z556⟩,⟨Z1375,Z4066,Z1375,Z1375⟩,(R u71 Z1993 71),Z2767⟩,⟨⟨Z761,Z3849,Z761,Z761⟩,⟨Z1507,Z4130,Z1507,Z1507⟩,Z2238,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3267,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z991,Z3954,Z991,Z991⟩,Z1638,Z2459⟩,⟨⟨Z460,Z3385,Z460,Z460⟩,⟨Z1172,Z4018,Z1172,Z1172⟩,Z1841,Z2665⟩,⟨⟨Z618,Z3654,Z618,Z618⟩,⟨Z1392,Z4082,Z1392,Z1392⟩,Z2028,Z2800⟩,⟨⟨(R u65 Z830 65),Z3879,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1532,Z4146,Z1532,Z1532⟩,Z2341,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3283,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z3970,Z1032,Z1032⟩,Z1722,(R Z2487 u108 108)⟩,⟨⟨Z495,Z3469,Z495,Z495⟩,⟨Z1214,Z4034,Z1214,Z1214⟩,(R Z1903 u69 69),Z2687⟩,⟨⟨(R u70 Z676 70),Z3724,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1414,Z4098,Z1414,Z1414⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2821⟩,⟨⟨Z892,Z3905,Z892,Z892⟩,⟨Z1563,Z4162,Z1563,Z1563⟩,Z2367,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3305,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z3986,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z527,Z3545,Z527,Z527⟩,⟨Z1339,Z4050,Z1339,Z1339⟩,(R u70 Z1949 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z721 71),Z3789,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4114 u45 45),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R Z2221 u108 108) u123 123),Z2855⟩,⟨⟨Z925,(R Z3921 u45 45),Z925,Z925⟩,Z1587,Z2390,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3239 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z3942,Z972,Z972⟩,Z1625,Z2430⟩,⟨⟨Z421,Z3335,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4006,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1804,Z2653⟩,⟨⟨(R Z575 u108 108),Z3616,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1379,Z4070,Z1379,Z1379⟩,(R u71 Z2000 71),Z2782⟩,⟨⟨Z778,Z3860,Z778,Z778⟩,⟨Z1512,(R Z4134 u45 45),Z1512,Z1512⟩,Z2242,Z2901⟩⟩,⟨⟨⟨Z161,Z3271,Z161,Z161⟩,⟨Z998,Z3958,Z998,Z998⟩,(R u1 Z1647 1),Z2465⟩,⟨⟨Z469,Z3405,Z469,Z469⟩,⟨Z1181,Z4022,Z1181,Z1181⟩,(R Z1851 u108 108),Z2675⟩,⟨⟨(R Z630 u69 69),Z3661,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1402,Z4086,Z1402,Z1402⟩,Z2045,Z2807⟩,⟨⟨Z860,Z3883,Z860,Z860⟩,⟨Z1538,Z4150,Z1538,Z1538⟩,(R Z2351 u45 45),(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3293,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z3974,Z1041,Z1041⟩,Z1730,(R Z2564 u49 49)⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨(R u58 Z1289 58),Z4038,(R u58 Z1289 58),(R u58 Z1289 58)⟩,(R u6 Z1914 6),Z2691⟩,⟨⟨Z686,Z3758,Z686,Z686⟩,⟨Z1418,Z4102,Z1418,Z1418⟩,(R (R Z2169 u108 108) u122 122),Z2833⟩,⟨⟨Z897,Z3909,Z897,Z897⟩,⟨Z1569,Z4166,Z1569,Z1569⟩,Z2372,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3309,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z3990,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1769,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z534,Z3564,Z534,Z534⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4054 u45 45),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1958,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1482,Z4118,Z1482,Z1482⟩,Z2226,Z2859⟩,⟨⟨Z931,Z3925,Z931,Z931⟩,Z1595,(R Z2404 u45 45),(R u125 Z3188 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3210 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z3930,Z942,Z942⟩,Z1612,Z2413⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3314,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z3995,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z549,Z3577,Z549,Z549⟩,⟨Z1356,Z4059,Z1356,Z1356⟩,(R u7 Z1971 7),Z2757⟩,⟨⟨Z746,Z3826,Z746,Z746⟩,⟨Z1491,(R Z4123 u45 45),Z1491,Z1491⟩,Z2231,Z2883⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 Z3251 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z977,Z3947,Z977,Z977⟩,Z1630,Z2435⟩,⟨⟨Z446,Z3373,Z446,Z446⟩,⟨(R u71 Z1153 71),Z4011,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1824,Z2658⟩,⟨⟨Z583,Z3632,Z583,Z583⟩,⟨Z1384,Z4075,Z1384,Z1384⟩,Z2011,Z2790⟩,⟨⟨Z789,Z3866,Z789,Z789⟩,⟨Z1522,(R Z4139 u45 45),Z1522,Z1522⟩,(R u125 Z2312 125),Z2907⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3276,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z3963,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2476⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨Z1200,Z4027,Z1200,Z1200⟩,Z1880,Z2680⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1407,Z4091,Z1407,Z1407⟩,Z2060,Z2812⟩,⟨⟨Z876,Z3896,Z876,Z876⟩,⟨Z1547,Z4155,Z1547,Z1547⟩,Z2359,Z3052⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3298,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z3979,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1742,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z513,Z3509,Z513,Z513⟩,⟨Z1312,Z4043,Z1312,Z1312⟩,(R u6 Z1924 6),Z2698⟩,⟨⟨(R u7 Z703 7),Z3764,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1423,Z4107,Z1423,Z1423⟩,(R (R Z2194 u41 41) u59 59),Z2841⟩,⟨⟨Z903,Z3914,Z903,Z903⟩,Z1579,Z2379,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z3934,Z949,Z949⟩,Z1617,Z2418⟩,⟨⟨(R u1 Z370 1),Z3321,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z3999,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z553,Z3593,Z553,Z553⟩,⟨(R (R Z1372 u89 89) u123 123),Z4063,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨Z755,Z3830,Z755,Z755⟩,⟨Z1496,Z4127,Z1496,Z1496⟩,Z2235,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3264,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z3951,Z986,Z986⟩,Z1635,Z2453⟩,⟨⟨Z454,Z3380,Z454,Z454⟩,⟨Z1163,Z4015,Z1163,Z1163⟩,Z1831,Z2662⟩,⟨⟨Z610,Z3645,Z610,Z610⟩,⟨Z1388,Z4079,Z1388,Z1388⟩,Z2022,Z2794⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3875,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1529,Z4143,Z1529,Z1529⟩,(R Z2324 u105 105),Z2911⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3280,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z3967,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,(R Z2484 u108 108)⟩,⟨⟨Z487,Z3439,Z487,Z487⟩,⟨Z1210,Z4031,Z1210,Z1210⟩,(R Z1900 u69 69),Z2684⟩,⟨⟨(R u70 Z670 70),Z3719,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1411,Z4095,Z1411,Z1411⟩,(R u58 Z2137 58),Z2817⟩,⟨⟨Z884,Z3902,Z884,Z884⟩,⟨Z1553,Z4159,Z1553,Z1553⟩,Z2363,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3302,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z3983,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,(R Z2593 u122 122)⟩,⟨⟨Z522,Z3515,Z522,Z522⟩,⟨(R (R Z1320 u89 89) u122 122),Z4047,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1944 70),Z2710⟩,⟨⟨(R u71 Z714 71),Z3784,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,Z4111,Z1428,Z1428⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2850⟩,⟨⟨Z916,Z3918,Z916,Z916⟩,Z1584,Z2387,(R u58 Z3175 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3235 u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z957,Z3938,Z957,Z957⟩,Z1621,Z2425⟩,⟨⟨(R u65 Z399 65),Z3328,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4003,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1796,Z2650⟩,⟨⟨Z559,Z3613,Z559,Z559⟩,⟨Z1376,Z4067,Z1376,Z1376⟩,(R u71 Z1994 71),Z2768⟩,⟨⟨Z771,Z3854,Z771,Z771⟩,⟨Z1508,Z4131,Z1508,Z1508⟩,Z2239,Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3268,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z992,Z3955,Z992,Z992⟩,Z1639,Z2460⟩,⟨⟨Z463,Z3386,Z463,Z463⟩,⟨Z1174,Z4019,Z1174,Z1174⟩,(R Z1847 u108 108),Z2666⟩,⟨⟨Z619,Z3656,Z619,Z619⟩,⟨Z1393,Z4083,Z1393,Z1393⟩,Z2033,Z2801⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3880,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1533,Z4147,Z1533,Z1533⟩,Z2342,(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3284,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z3971,Z1034,Z1034⟩,Z1724,Z2541⟩,⟨⟨Z500,Z3470,Z500,Z500⟩,⟨Z1215,Z4035,Z1215,Z1215⟩,Z1905,Z2688⟩,⟨⟨(R u70 Z677 70),Z3746,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1415,Z4099,Z1415,Z1415⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2823⟩,⟨⟨Z894,Z3906,Z894,Z894⟩,⟨Z1565,Z4163,Z1565,Z1565⟩,Z2368,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3306,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z3987,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z529,Z3546,Z529,Z529⟩,⟨(R Z1343 u25 25),Z4051,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1950 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3791,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4115,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2222 u105 105) u123 123),Z2856⟩,⟨⟨Z926,(R Z3922 u45 45),Z926,Z926⟩,Z1589,Z2392,(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z3240 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z973,Z3943,Z973,Z973⟩,Z1626,Z2431⟩,⟨⟨Z422,Z3337,Z422,Z422⟩,⟨(R u71 Z1146 71),Z4007,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1820,Z2654⟩,⟨⟨(R Z576 u108 108),Z3617,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1380,Z4071,Z1380,Z1380⟩,(R u71 Z2002 71),Z2783⟩,⟨⟨Z781,Z3861,Z781,Z781⟩,⟨Z1513,(R Z4135 u45 45),Z1513,Z1513⟩,Z2243,Z2902⟩⟩,⟨⟨⟨Z187,Z3272,Z187,Z187⟩,⟨Z1000,Z3959,Z1000,Z1000⟩,(R u1 Z1653 1),Z2469⟩,⟨⟨Z472,Z3412,Z472,Z472⟩,⟨Z1186,(R Z4023 u45 45),Z1186,Z1186⟩,Z1852,Z2676⟩,⟨⟨Z633,Z3663,Z633,Z633⟩,⟨Z1403,Z4087,Z1403,Z1403⟩,Z2049,Z2808⟩,⟨⟨Z870,Z3884,Z870,Z870⟩,⟨Z1540,Z4151,Z1540,Z1540⟩,(R Z2354 u45 45),(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3294,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z3975,Z1043,Z1043⟩,Z1731,Z2579⟩,⟨⟨Z506,Z3495,Z506,Z506⟩,⟨(R Z1290 u25 25),(R Z4039 u45 45),(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u6 Z1915 6),Z2693⟩,⟨⟨(R u7 Z691 7),Z3760,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1419,Z4103,Z1419,Z1419⟩,Z2170,Z2837⟩,⟨⟨Z898,Z3910,Z898,Z898⟩,⟨Z1570,Z4167,Z1570,Z1570⟩,Z2374,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3310,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z3991,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1772,Z2626⟩,⟨⟨Z535,Z3568,Z535,Z535⟩,⟨(R Z1347 u59 59),Z4055,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1962 7),Z2753⟩,⟨⟨(R u71 Z730 71),Z3806,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1483,Z4119,Z1483,Z1483⟩,Z2227,Z2862⟩,⟨⟨Z933,Z3926,Z933,Z933⟩,Z1597,Z2409,(R u125 Z3194 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
