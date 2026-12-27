import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2471854 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129856897071) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 3244363) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311917) (lf 139653412798566) (lf 68723839311917) (lf 68723839311917)) (lf 122609976533143)) (node (node (lf 1302663) (lf 8121032793) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 3391869) (lf 128105521225897) (lf 128105521225897)) (lf 35738222010417) (lf 15101305037)) (node (node (lf 7895918115861830975622) (lf 141304358904001) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 14630469639) (lf 16040583343) (lf 16040583343)) (lf 127008023109831) (lf 141302345474257)) (node (node (lf 10805813397) (lf 3490077) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530086) (lf 126455112319016) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449862223) (lf 66528037642281))) (node (node (node (lf 73733) (lf 140203773452463) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 3391835) (lf 56628003282983) (lf 56628003282983)) (lf 16980123837) (lf 136904298930391)) (node (node (lf 1204243) (lf 16846119099) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 1106053) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728433) (lf 69825498701903)) (node (node (lf 88520954929301) (lf 3162371) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 10200743953) (lf 132504104607919) (lf 132504104607919)) (lf 1044953874766020804) (lf 7315693605)) (node (node (lf 10805829783) (lf 3424553) (lf 10805829783) (lf 10805829783)) (node (lf 12953526455) (lf 105565599039546) (lf 12953526455) (lf 12953526455)) (lf 12396644407632502292496) (lf 15638241449))) (node (node (node (lf 1630343) (lf 13577312605488510795824) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3359079) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148527) (lf 52233044189259)) (node (node (lf 1243008891927830532) (lf 1153060609606910172) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 97318390292645) (lf 14362386518) (lf 97318390292645) (lf 97318390292645)) (lf 13624729795) (lf 140202833862815)) (node (node (lf 50031738724379) (lf 3227913) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 15301640209) (lf 12550824099) (lf 12550824099)) (lf 119860593524939) (lf 1062977070777794724)) (node (node (lf 53330676293661) (lf 3408183) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288604825) (lf 136352327729216) (lf 106115288604825) (lf 106115288604825)) (lf 14698602707) (lf 8389533805))) (node (node (node (lf 1286277) (lf 8892402629997261095088) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 3457393) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117023) (lf 9224362949183415074970)) (node (node (lf 47832447000599) (lf 141304358756543) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 17046741118) (lf 7449485359) (lf 7449485359)) (lf 15369609413) (lf 53332287299617)) (node (node (lf 837756402579759250) (lf 3195157) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442385556) (lf 117657945423896) (lf 103366442385556) (lf 103366442385556)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 1306066984232058915) (lf 3375425) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 103916399648923) (lf 138553095848026) (lf 103916399648923) (lf 103916399648923)) (lf 120960776290452) (lf 139104396091597)))) (node (node (node (node (lf 9518817198302440767492) (lf 7449927759) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 3457359) (lf 125905692565667) (lf 125905692565667)) (node (lf 11658900736126696652828) (lf 138555109113976) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 999917878962077846)) (node (node (lf 1695903) (lf 141303956054201) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 3506557) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568160) (lf 139103322218653)) (node (node (lf 18143619768329) (lf 141304224751809) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 15301640199) (lf 62125695688745) (lf 62125695688745)) (lf 15637995717) (lf 9445746397716005191840)) (node (node (lf 14832345237) (lf 3490079) (lf 14832345237) (lf 14832345237)) (node (lf 855784546461073558) (lf 139649252048936) (lf 855784546461073558) (lf 855784546461073558)) (lf 14966989007) (lf 128108608659625))) (node (node (node (lf 1122437) (lf 1144046262788145326) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 3342685) (lf 56628540137507) (lf 56628540137507)) (lf 16980091037) (lf 136903762043033)) (node (node (lf 10134659219) (lf 8389500989) (lf 10134659219) (lf 10134659219)) (node (lf 102266259734699) (lf 1187973) (lf 102266259734699) (lf 102266259734699)) (lf 9445602264933595545776) (lf 69825364451407)) (node (node (lf 101715094462601) (lf 3227907) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607913) (lf 12214255633) (lf 132504104607913) (lf 132504104607913)) (lf 1044953874766020744) (lf 128108474425509)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719529) (lf 125356808634426) (lf 106115288719529) (lf 106115288719529)) (lf 15101206735) (lf 16712016041))) (node (node (node (lf 11342651529) (lf 141303419363565) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 3506535) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705567) (lf 1558297154291458074)) (node (node (lf 10537312403) (lf 1153060608667254972) (lf 10537312403) (lf 10537312403)) (node (lf 15906218155) (lf 15033475168) (lf 15906218155) (lf 15906218155)) (lf 8338874188302428700867) (lf 140202699612367)) (node (node (lf 10404224882845128286226) (lf 3244301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416606357) (lf 16107044881) (lf 12416606357) (lf 12416606357)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 106113677910169) (lf 3522871) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405433495704) (lf 123159664394326) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14698569875) (lf 7315693645))) (node (node (node (lf 1679517) (lf 2056419) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 3342709) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866543) (lf 68725987057755)) (node (node (lf 84022336846697872777953286) (lf 1153061709118554302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468967) (lf 10200743943) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 12986944728738600452128)) (node (node (lf 981886983952621714) (lf 3227927) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307581975) (lf 126454038577176) (lf 34638307581975) (lf 34638307581975)) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 15235063971) (lf 3506497) (lf 15235063971) (lf 15235063971)) (node (lf 7010609527555859234970) (lf 131956428636256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1761367) (lf 1135039063399366860)))) (node (node (node (node (lf 1204359) (lf 69826438291535) (lf 1204359) (lf 1204359)) (node (lf 15369314469) (lf 3342673) (lf 15369314469) (lf 15369314469)) (lf 139101174472891) (lf 53332287348761)) (node (node (lf 139273) (lf 136904768684216) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 3408255) (lf 1400875) (lf 1400875)) (lf 106115691421881) (lf 1826911)) (node (node (lf 48932092846103) (lf 141303956250849) (lf 48932092846103) (lf 48932092846103)) (node (lf 62126769446957) (lf 16107044871) (lf 62126769446957) (lf 62126769446957)) (lf 15638143175) (lf 15504023779)) (node (node (lf 2214846487) (lf 3522851) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023607) (lf 119858981978166) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 16712016103))) (node (node (node (lf 1105927) (lf 62129856913489) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 3440993) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244527) (lf 2040025)) (node (node (lf 12013723795) (lf 141304224768189) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 11275378728) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 123710025195735)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497287824) (lf 12885426193) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50033081278531) (lf 130307766132933)) (node (node (lf 14966841503) (lf 3457325) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 138550948364346) (lf 136901614297257) (lf 136901614297257)) (lf 16174948557) (lf 7315480619))) (node (node (node (lf 630801) (lf 132507191877809) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 3441003) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405495) (lf 138003676373211)) (node (node (lf 1253525) (lf 210015244501054) (lf 1253525) (lf 1253525)) (node (lf 12684992677) (lf 15436128358) (lf 12684992677) (lf 12684992677)) (lf 1614019) (lf 9371954918371161194702)) (node (node (lf 120407194837147) (lf 3162383) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685090981) (lf 16912449553) (lf 12685090981) (lf 12685090981)) (lf 6241787981) (lf 13208364209916567142438)) (node (node (lf 123708011454617) (lf 3473723) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064422427) (lf 136353804124246) (lf 33539064422427) (lf 33539064422427)) (lf 14832787653) (lf 68727060930661))) (node (node (node (lf 385041) (lf 1859763) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 3424633) (lf 101716705222823) (lf 101716705222823)) (lf 7084410014100092207262) (lf 12839492374438441746460)) (node (node (lf 100615985504407) (lf 141304359002361) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 12214255623) (lf 11879702695) (lf 11879702695)) (lf 14430036163) (lf 123710025212113)) (node (node (lf 4093911069) (lf 3424537) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835849238) (lf 139648178307096) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436465223) (lf 66527500755045)) (node (node (lf 15235113123) (lf 3342661) (lf 15235113123) (lf 15235113123)) (node (lf 9224218816401005428890) (lf 126459138850916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1540282755513507910) (lf 1135037413527748780)))) (node (node (node (node (lf 1597587) (lf 132507192058031) (lf 1597587) (lf 1597587)) (node (lf 25841275035683) (lf 3473751) (lf 25841275035683) (lf 25841275035683)) (lf 139100906021037) (lf 1777879)) (node (node (lf 1187977) (lf 16980599003) (lf 1187977) (lf 1187977)) (node (lf 3959808043) (lf 3539327) (lf 3959808043) (lf 3959808043)) (lf 141300197744825) (lf 53332690034719)) (node (node (lf 84628054252200188107210772) (lf 9482770506747171700960) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91882494649641645491191824) (lf 16912449543) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14027366537) (lf 15504007331)) (node (node (lf 4228112407) (lf 3211559) (lf 4228112407) (lf 4228112407)) (node (lf 35737953443865) (lf 131953610063926) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 16175145189))) (node (node (node (lf 581639) (lf 62129454063665) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3539297) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 15101272217)) (node (node (lf 7748434236364146507923) (lf 141304224653533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 12483338298) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 7969822190145161560200) (lf 3514795) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466515) (lf 14630469649) (lf 1466515) (lf 1466515)) (lf 113813212455107) (lf 1062977070778040516)) (node (node (lf 53328528793625) (lf 3211569) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711688377) (lf 123158187999296) (lf 16711688377) (lf 16711688377)) (lf 1761491) (lf 199018852991018))) (node (node (node (lf 9887797121271134814212) (lf 141303419314385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57728185999399) (lf 3285391) (lf 57728185999399) (lf 57728185999399)) (lf 106115691372719) (lf 9224371956933029675210)) (node (node (lf 30238247673875) (lf 141304358985951) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 16644087928) (lf 1433647) (lf 1433647)) (lf 15369543875) (lf 9371954918370892693662)) (node (node (lf 102815008776339) (lf 3326223) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442500260) (lf 92369177608216) (lf 103366442500260) (lf 103366442500260)) (lf 13758980293) (lf 131407277777095)) (node (node (lf 8265006124671490523280) (lf 3277117) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 11584834534455803985946) (lf 125358956118106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14832836757) (lf 110016824881924623227781164))) (node (node (node (lf 9961593105864873607174) (lf 991333) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 3539321) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588483047582) (lf 16980353243)) (node (node (lf 118208171532435) (lf 141304358969585) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 12885426183) (lf 12819226795) (lf 12819226795)) (lf 15503909063) (lf 141302345490649)) (node (node (lf 10805813403) (lf 3162395) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 117659019165736) (lf 105015777091735) (lf 105015777091735)) (lf 6375989323) (lf 66527500754985)) (node (node (lf 55528088969251) (lf 3260743) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026781) (lf 139653278580836) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755446259734) (lf 7584211023))))) (node (node (node (node (node (lf 286725) (lf 69826572574799) (lf 286725) (lf 286725)) (node (lf 11342749859) (lf 3293515) (lf 11342749859) (lf 11342749859)) (node (lf 68723839311901) (lf 136355548954736) (lf 68723839311901) (lf 68723839311901)) (lf 999917878962176198)) (node (node (lf 1433735) (lf 1693419987324829752) (lf 1433735) (lf 1433735)) (node (lf 128105521160329) (lf 3416479) (lf 128105521160329) (lf 128105521160329)) (lf 35738221944865) (lf 16980386013)) (node (node (lf 7896026205551489900678) (lf 141304358772929) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8781505959783715651750) (lf 14630838362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466157489704943750) (lf 141302345441489)) (node (node (lf 12684894365) (lf 3522845) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530070) (lf 131952670539816) (lf 855785096552530070) (lf 855785096552530070)) (lf 100949364644900102929465414) (lf 132506789404901))) (node (node (node (lf 172037) (lf 1144046262788341966) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 3440987) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472877) (lf 123709622509721)) (node (node (lf 1812111379) (lf 1144052860663316666) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 139269) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728417) (lf 52232909938767)) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 10201735192) (lf 106114751766697) (lf 106114751766697)) (lf 972891882010476680) (lf 13134568226422339960868)) (node (node (lf 12819112095) (lf 3457321) (lf 12819112095) (lf 12819112095)) (node (lf 12416639145) (lf 117660227125306) (lf 12416639145) (lf 12416639145)) (lf 12396716465226540220432) (lf 16712081641))) (node (node (node (lf 1122313) (lf 13577312605488242360368) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3408231) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148511) (lf 51133398212635)) (node (node (lf 86321931657363) (lf 1153060609606910140) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 14630469637) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 122610245099727)) (node (node (lf 50029859659795) (lf 3326217) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550824083) (lf 15302008932) (lf 12550824083) (lf 12550824083)) (lf 119860459299010) (lf 1892455)) (node (node (lf 53330676293657) (lf 3424567) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184553) (lf 138551351017536) (lf 136902151184553) (lf 136902151184553)) (lf 14430134467) (lf 7584194637))) (node (node (node (lf 1417349) (lf 9445818464107209818288) (lf 1417349) (lf 1417349)) (node (lf 89464347790445215167578120) (lf 3482023) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 105015911309487) (lf 9224371956382669815962)) (node (node (lf 47830836371475) (lf 140204578824415) (lf 47830836371475) (lf 47830836371475)) (node (lf 3154468903) (lf 1187847) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 12986944728738600517712)) (node (node (lf 981871590655615122) (lf 3227925) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 119856968712216) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 1071984270166999238)) (node (node (lf 11208532131) (lf 3408193) (lf 11208532131) (lf 11208532131)) (node (lf 103916399583387) (lf 139652607492186) (lf 103916399583387) (lf 103916399583387)) (lf 118761350267028) (lf 139104396091565)))) (node (node (node (node (lf 1204357) (lf 7449927727) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 3490127) (lf 15369281699) (lf 15369281699)) (node (lf 12953559227) (lf 139654620758136) (lf 12953559227) (lf 12953559227)) (lf 999917328870719638)) (node (node (lf 1695919) (lf 140754200363224) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 3539325) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779502624) (lf 16980353229)) (node (node (lf 31338296188951) (lf 141304224686305) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446959) (lf 15301927012) (lf 62126769446959) (lf 62126769446959)) (lf 13356277897) (lf 9445746397716005126304)) (node (node (lf 14832607389) (lf 3522847) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 102266795671606) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 136905372803303))) (node (node (node (lf 1220741) (lf 9372026984762097385646) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 3318163) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401632412) (lf 1843417)) (node (node (lf 10403094675) (lf 1711436585126035516) (lf 10403094675) (lf 10403094675)) (node (lf 102266259726498) (lf 10200743941) (lf 102266259726498) (lf 102266259726498)) (lf 9445602264933595545760) (lf 69825364451359)) (node (node (lf 119309428007063) (lf 3252619) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084346957107568115856) (lf 12215001142) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044953874766004360) (lf 130307497681093)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719513) (lf 126456320278586) (lf 106115288719513) (lf 106115288719513)) (lf 16174948559) (lf 9150666052579048063144))) (node (node (node (lf 6198790635083801870468) (lf 141303419363561) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 3539303) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672815) (lf 12765570287955624935450)) (node (node (lf 1220755) (lf 2089087) (lf 1220755) (lf 1220755)) (node (lf 11879686309) (lf 15301640197) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 140202699612319)) (node (node (lf 10404368998033204142098) (lf 3260685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12685041829) (lf 16107315312) (lf 12685041829) (lf 12685041829)) (lf 5167996997) (lf 1612349146718330950)) (node (node (lf 123705863954585) (lf 3359035) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 125358687682646) (lf 1531963) (lf 1531963)) (lf 14832836819) (lf 7315693613))) (node (node (node (lf 1679533) (lf 2056403) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 3252619) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866527) (lf 53332555816989)) (node (node (lf 84023517546408279781031942) (lf 1153061709118423230) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 10201653272) (lf 7449600047) (lf 7449600047)) (lf 12027664488512300269574) (lf 12986944728738332016672)) (node (node (lf 1286173) (lf 3277079) (lf 1286173) (lf 1286173)) (node (lf 1396149973103861798) (lf 131951596797976) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8707854109071898132676) (lf 1071983720075411622)) (node (node (lf 11476983971) (lf 3522881) (lf 11476983971) (lf 11476983971)) (node (lf 9224227824150620029098) (lf 136354475212896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 52232775721031) (lf 1135039063399366828)))) (node (node (node (node (lf 1335431) (lf 69826438291503) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 3359063) (lf 15369347237) (lf 15369347237)) (lf 12685107373) (lf 66526426882073)) (node (node (lf 270353) (lf 1153058409375531192) (lf 270353) (lf 270353)) (node (lf 3154485291) (lf 3441023) (lf 3154485291) (lf 3154485291)) (lf 141300197744829) (lf 53332690034775)) (node (node (lf 48930482233353) (lf 141303956250817) (lf 48930482233353) (lf 48930482233353)) (node (lf 62126769446953) (lf 16107233392) (lf 62126769446953) (lf 62126769446953)) (lf 15637995657) (lf 15369789635)) (node (node (lf 4228128799) (lf 3178789) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 123157516910646) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 136904835915945))) (node (node (node (lf 73735) (lf 62129856913457) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3473761) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244511) (lf 1777817)) (node (node (lf 14161207443) (lf 139105067180253) (lf 14161207443) (lf 14161207443)) (node (lf 4094009387) (lf 12214255621) (lf 4094009387) (lf 4094009387)) (lf 1597507) (lf 123710025195727)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499315) (lf 12886089792) (lf 1499315) (lf 1499315)) (lf 6107553867) (lf 130307766132901)) (node (node (lf 8191210140627843104918) (lf 3440943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297241) (lf 139650460008506) (lf 136901614297241) (lf 136901614297241)) (lf 132506252353741) (lf 7449698347))) (node (node (node (lf 237573) (lf 141303419347177) (lf 237573) (lf 237573)) (node (lf 31339370061863) (lf 3457387) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405487) (lf 122610379350171)) (node (node (lf 1286293) (lf 1720444884026638398) (lf 1286293) (lf 1286293)) (node (lf 15906218149) (lf 16107044869) (lf 15906218149) (lf 15906218149)) (lf 15369543875) (lf 8265145767599913156766)) (node (node (lf 102814874558611) (lf 3211535) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685090965) (lf 16912621692) (lf 12685090965) (lf 12685090965)) (lf 7315529805) (lf 1612349146650951718)) (node (node (lf 7084274890716363292816) (lf 3506491) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638576050203) (lf 138552827412566) (lf 34638576050203) (lf 34638576050203)) (lf 14832787605) (lf 62129722662989))) (node (node (node (lf 647185) (lf 1728691) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 3449251) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548590) (lf 15101305051)) (node (node (lf 118208171548823) (lf 141304359002353) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 12214919222) (lf 12819243183) (lf 12819243183)) (lf 15503777987) (lf 141302345490653)) (node (node (lf 4093878293) (lf 3473689) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973036613654) (lf 100066832859176) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6376005711) (lf 57731273498665)) (node (node (lf 8338730055520019054755) (lf 3162439) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224227823600260169882) (lf 131956697071716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1540282755513507862) (lf 1957999)))) (node (node (node (node (lf 1597603) (lf 140203907735759) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 3490135) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 16711885015)) (node (node (lf 1319057) (lf 16980598971) (lf 1319057) (lf 1319057)) (node (lf 3959775267) (lf 57349) (lf 3959775267) (lf 3959775267)) (lf 141300197744801) (lf 53332690001999)) (node (node (lf 84628054252196339615170568) (lf 9482770506746634698944) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97318524526761) (lf 16912539772) (lf 97318524526761) (lf 97318524526761)) (lf 15638143173) (lf 1035953273856082082)) (node (node (lf 6375858207) (lf 3227943) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 136351656640566) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 132506789388457))) (node (node (node (lf 1122439) (lf 13577312605488510992464) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3391845) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956087) (lf 136904298930329)) (node (node (lf 1220629) (lf 141304224653501) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 12885426181) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 14630920282) (lf 12550856883) (lf 12550856883)) (lf 120410282221763) (lf 1062977070778040484)) (node (node (lf 53330676293663) (lf 3244337) (lf 53330676293663) (lf 53330676293663)) (node (lf 12416524441) (lf 125357211287616) (lf 12416524441) (lf 12416524441)) (lf 1794259) (lf 199018987208746))) (node (node (node (lf 1286289) (lf 141303419314353) (lf 1286289) (lf 1286289)) (node (lf 57727112241161) (lf 3375473) (lf 57727112241161) (lf 57727112241161)) (lf 106115691372703) (lf 8191345281055680184474)) (node (node (lf 47830433718291) (lf 141304358985919) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 16912449541) (lf 3288719403) (lf 3288719403)) (lf 1679557) (lf 9371950412022486253726)) (node (node (lf 120407194820755) (lf 3424531) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442500244) (lf 100065759117336) (lf 103366442500244) (lf 103366442500244)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 1335331) (lf 3309885) (lf 1335331) (lf 1335331)) (node (lf 1414163272302936090) (lf 126458467762266) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14564237461) (lf 139104396091621))) (node (node (node (lf 1302673) (lf 1024101) (lf 1302673) (lf 1302673)) (node (lf 101716168319113) (lf 3187075) (lf 101716168319113) (lf 101716168319113)) (lf 9371806279240076607646) (lf 14832853149)) (node (node (lf 118209782145171) (lf 141304358969569) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 12886007872) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 123710025179297)) (node (node (lf 10537361557) (lf 3195163) (lf 10537361557) (lf 10537361557)) (node (lf 101717107859607) (lf 119858042454056) (lf 101717107859607) (lf 101717107859607)) (lf 7449731147) (lf 66528037642341)) (node (node (lf 55528357437477) (lf 3342663) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311931) (lf 131956831289446) (lf 68723839311931) (lf 68723839311931)) (lf 122610110881991) (lf 7584210991))))) (node (node (node (node (node (lf 548869) (lf 69826572574767) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 3342667) (lf 125905424130211) (lf 125905424130211)) (node (lf 11658630518499585654812) (lf 138554572243056) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 999917878962176150)) (node (node (lf 1695879) (lf 141303956185305) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 3441021) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96716463925156082222497824) (lf 15101304989)) (node (node (lf 7896026205551422750854) (lf 141304224751857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 15033171975) (lf 1450033) (lf 1450033)) (lf 14027382981) (lf 9445746397716005191888)) (node (node (lf 14832378013) (lf 3359007) (lf 14832378013) (lf 14832378013)) (node (lf 828762948696850582) (lf 136350717116456) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027448523) (lf 136904835916005))) (node (node (node (lf 303109) (lf 1144046262788341934) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 3490139) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472861) (lf 16711885015)) (node (node (lf 1812127763) (lf 2072701) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 1187845) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 69825364451415)) (node (node (lf 101715094462613) (lf 3195139) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 11274616849) (lf 132503030833321) (lf 132503030833321)) (lf 1044949476048404616) (lf 130307766132963)) (node (node (lf 14966595743) (lf 3506473) (lf 14966595743) (lf 14966595743)) (node (lf 12416639129) (lf 119859250413626) (lf 12416639129) (lf 12416639129)) (lf 14027448525) (lf 136905372803241))) (node (node (node (lf 9739988966106397196292) (lf 13577312604388730732592) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 3424615) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705591) (lf 52232909840411)) (node (node (lf 10268876947) (lf 1153060609606779068) (lf 10268876947) (lf 10268876947)) (node (lf 11611234469) (lf 14630821978) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 140202699612375)) (node (node (lf 50031738740763) (lf 3178765) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685090995) (lf 15435874321) (lf 12685090995) (lf 12685090995)) (lf 119860593516738) (lf 61029942616135)) (node (node (lf 87046200935750735069642768) (lf 3473719) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184537) (lf 139650862661696) (lf 136902151184537) (lf 136902151184537)) (lf 14430134419) (lf 7584194605))) (node (node (node (lf 1679493) (lf 9445818464106941382832) (lf 1679493) (lf 1679493)) (node (lf 89464347826474012186542088) (lf 3506545) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309471) (lf 1810525)) (node (node (lf 47832446984211) (lf 140203773386943) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 1105937) (lf 4228243499) (lf 4228243499)) (lf 56630151012419) (lf 106389051217826615441096736)) (node (node (lf 981886983952629915) (lf 3162391) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638441930775) (lf 123155503644696) (lf 34638441930775) (lf 34638441930775)) (lf 14832738501) (lf 1071984270166999206)) (node (node (lf 11476967587) (lf 3440961) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276699) (lf 125359358771296) (lf 105015911276699) (lf 105015911276699)) (lf 120960373522580) (lf 139104127590605)))) (node (node (node (node (lf 1335429) (lf 8523735119) (lf 1335429) (lf 1335429)) (node (lf 11611218085) (lf 3178833) (lf 11611218085) (lf 11611218085)) (node (lf 106115557187757) (lf 139654889193596) (lf 106115557187757) (lf 106115557187757)) (lf 1777753)) (node (node (lf 927837191354318982) (lf 140754200363192) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 3359103) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238511067168) (lf 16980353181)) (node (node (lf 48930482233367) (lf 141304224686273) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737416605737) (lf 15435874311) (lf 35737416605737) (lf 35737416605737)) (lf 14564335815) (lf 9445746397715736690848)) (node (node (lf 8117414157133615939732) (lf 3178785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558569) (lf 105565330604086) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 16175145191))) (node (node (node (lf 1351813) (lf 1144045712428351662) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 3375457) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1564735) (lf 16711950553)) (node (node (lf 12013707411) (lf 141304224768237) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 10201636888) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 69825364418639)) (node (node (lf 101715631349909) (lf 3285391) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 12482723857) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 130307497681061)) (node (node (lf 12819095703) (lf 3260715) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184567) (lf 131953878499386) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353743) (lf 7449976907))) (node (node (node (lf 237585) (lf 132507192074417) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 3359083) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 1558296054712582170)) (node (node (lf 10537345173) (lf 210015244632158) (lf 10537345173) (lf 10537345173)) (node (lf 12685025453) (lf 15301910628) (lf 12685025453) (lf 12685025453)) (lf 1459208065340948484) (lf 140202699579599)) (node (node (lf 87421711769747) (lf 3293453) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685041813) (lf 16643981329) (lf 12685041813) (lf 12685041813)) (lf 6241755211) (lf 1612349146718330918)) (node (node (lf 123708011454623) (lf 3391803) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638710399019) (lf 126458199326806) (lf 34638710399019) (lf 34638710399019)) (lf 14564352197) (lf 8389501005))) (node (node (node (lf 918828892453732484) (lf 2056371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 3375481) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833775) (lf 68725987057741)) (node (node (lf 100615582834835) (lf 1153061708313116862) (lf 100615582834835) (lf 100615582834835)) (node (lf 91277957943850287122169894) (lf 11274616839) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12027736546106338197510) (lf 12986944727638820388896)) (node (node (lf 4093878299) (lf 3375385) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973103861782) (lf 136349643374616) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1695823) (lf 1908841)) (node (node (lf 12013854883) (lf 3547567) (lf 12013854883) (lf 12013854883)) (node (lf 9224227824150620029082) (lf 138553498501216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 52232775720983) (lf 1080994217999302828)))) (node (node (node (node (lf 1597575) (lf 140203907735783) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3408215) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685107357) (lf 66526963769369)) (node (node (lf 401425) (lf 1153058409375531192) (lf 401425) (lf 401425)) (node (lf 32438613270563) (lf 3473791) (lf 32438613270563) (lf 32438613270563)) (lf 106115691389105) (lf 53332690034767)) (node (node (lf 84626873552489231146975240) (lf 141303956119745) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91880723694654925561987088) (lf 16643981319) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14564335813) (lf 15369789603)) (node (node (lf 2080595991) (lf 3227941) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136297) (lf 125356540198966) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 15638257833))) (node (node (node (lf 188423) (lf 62129856716849) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3490145) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956091) (lf 16711884953)) (node (node (lf 12013756563) (lf 139105067180221) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 12214902838) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 140202833862875)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1532083) (lf 14362001425) (lf 1532083) (lf 1532083)) (lf 6107521091) (lf 128108474179749)) (node (node (lf 1318945) (lf 3522863) (lf 1318945) (lf 1318945)) (node (lf 12953526441) (lf 117660629778496) (lf 12953526441) (lf 12953526441)) (lf 16175079633) (lf 199018987487306))) (node (node (node (lf 368645) (lf 141303419347153) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 3539307) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 138003542139083)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 16107217008) (lf 15906349229) (lf 15906349229)) (lf 13758931139) (lf 9371954918371161194654)) (node (node (lf 120407060603027) (lf 3244303) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416491669) (lf 17046683665) (lf 12416491669) (lf 12416491669)) (lf 7315628109) (lf 128108608643271)) (node (node (lf 8264866511433774596240) (lf 3522875) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414164371881812010) (lf 139652339056726) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14161584277) (lf 62129722662957))) (node (node (node (lf 385055) (lf 137454121795762) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 3473785) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588751548574) (lf 139103322218715)) (node (node (lf 118209782161559) (lf 141304359002337) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 12482723847) (lf 16040468655) (lf 16040468655)) (lf 14430101703) (lf 123710025212065)) (node (node (lf 6241624093) (lf 3490073) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091763) (lf 102265856147496) (lf 105015777091763) (lf 105015777091763)) (lf 7449747535) (lf 66528037642343)) (node (node (lf 1351717) (lf 3211591) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 136354743648356) (lf 1548349) (lf 1548349)) (lf 1540279456911376406) (lf 7584211047)))) (node (node (node (node (lf 873787397950718084) (lf 140203907735727) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 3539287) (lf 56627600613411) (lf 56627600613411)) (lf 12953559213) (lf 14564384921)) (node (node (lf 1450129) (lf 17114816731) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 1105925) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557171361) (lf 69825498701911)) (node (node (lf 84628054252200188107210760) (lf 9482770504547611443392) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030849709) (lf 17046683655) (lf 132503030849709) (lf 132503030849709)) (lf 15637979273) (lf 1876069)) (node (node (lf 86441664369572614550798358) (lf 3260711) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 138550679928886) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192783) (lf 16712016101))) (node (node (node (lf 1237127) (lf 13577312605488510992432) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 3424613) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956079) (lf 16711884953)) (node (node (lf 15944596496403) (lf 141304224522429) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315365933) (lf 12885991488) (lf 7315365933) (lf 7315365933)) (lf 14161584323) (lf 123710025162911)) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388643) (lf 15033171985) (lf 12282388643) (lf 12282388643)) (lf 120410416439491) (lf 1044961022799544484)) (node (node (lf 35736342732825) (lf 3309873) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711622825) (lf 126456722931776) (lf 16711622825) (lf 16711622825)) (lf 1728707) (lf 1941613))) (node (node (node (lf 1417361) (lf 9445818464107210014928) (lf 1417361) (lf 1417361)) (node (lf 57727649128457) (lf 3408241) (lf 57727649128457) (lf 57727649128457)) (lf 140200686117047) (lf 9224371956933029675162)) (node (node (lf 30238650343447) (lf 141304358887647) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 16912523388) (lf 3288719399) (lf 3288719399)) (lf 15369609413) (lf 1843297)) (node (node (lf 120409073901723) (lf 3490067) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167016476820) (lf 102264782405656) (lf 101167016476820) (lf 101167016476820)) (lf 15906480331) (lf 131407143526567)) (node (node (lf 2885984291) (lf 3309887) (lf 2885984291) (lf 2885984291)) (node (lf 1414164371814563866) (lf 131956025983066) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14832672917) (lf 132507057823949))) (node (node (node (lf 1433745) (lf 204517485248612) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 3219847) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 141304358969537) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 14362001415) (lf 12819226791) (lf 12819226791)) (lf 127007486173379) (lf 141302345490641)) (node (node (lf 12684861595) (lf 3244315) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 123156577386536) (lf 105015642742935) (lf 105015642742935)) (lf 6375989319) (lf 62129454227497)) (node (node (lf 10773096719422698307588) (lf 3162443) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 68723570860077) (lf 136354877866086) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881943) (lf 69826572574823))))) (node (node (node (node (node (lf 286739) (lf 8523735143) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 3359055) (lf 11611185315) (lf 11611185315)) (node (lf 11658900734477227884572) (lf 139654083887216) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 972895731106496662)) (node (node (lf 1433759) (lf 141303956185273) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 3473789) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779568176) (lf 139103322218701)) (node (node (lf 1253401) (lf 141304224751841) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 15033491552) (lf 35737416622121) (lf 35737416622121)) (lf 14564253893) (lf 8302034753247350751392)) (node (node (lf 12684861589) (lf 3440927) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 138549740404776) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 15638257893))) (node (node (node (lf 565253) (lf 1080995317645164718) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 3539291) (lf 56628003266595) (lf 56628003266595)) (lf 16980091053) (lf 14564384921)) (node (node (lf 1234000593027235859) (lf 8389501021) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 95669055742114) (lf 1089553) (lf 95669055742114) (lf 95669055742114)) (lf 7121298999747529801888) (lf 52232909938719)) (node (node (lf 119307280507029) (lf 3219847) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607917) (lf 11275477032) (lf 132504104607917) (lf 132504104607917)) (lf 1044953874094915720) (lf 128108474425541)) (node (node (lf 10671579287) (lf 3522857) (lf 10671579287) (lf 10671579287)) (node (lf 16711622839) (lf 123157785346106) (lf 16711622839) (lf 16711622839)) (lf 123709085573325) (lf 16175145129))) (node (node (node (lf 9740061023700435124228) (lf 132507192107241) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 3457383) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705583) (lf 1558297154291458122)) (node (node (lf 10537312403) (lf 1139548160517701820) (lf 10537312403) (lf 10537312403)) (node (lf 12684992683) (lf 15033171973) (lf 12684992683) (lf 12684992683)) (lf 15235375299) (lf 122610245099679)) (node (node (lf 50031738707987) (lf 3195149) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416606373) (lf 15436226662) (lf 12416606373) (lf 12416606373)) (lf 1679437) (lf 61029942616103)) (node (node (lf 87046201075363972919820304) (lf 3506487) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136901614182553) (lf 119861129461846) (lf 136901614182553) (lf 136901614182553)) (lf 14698569923) (lf 8389501029))) (node (node (node (lf 1417373) (lf 9445818463007429755056) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 3539313) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866551) (lf 53332555817037)) (node (node (lf 47832447049751) (lf 1153061709118554334) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 12986944728738600517664)) (node (node (lf 981886983818403986) (lf 3211543) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772698647) (lf 125354526933016) (lf 31339772698647) (lf 31339772698647)) (lf 15906480325) (lf 1044962122311188646)) (node (node (lf 12013838499) (lf 3473729) (lf 12013838499) (lf 12013838499)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (lf 120960776175764) (lf 139104127590573)))) (node (node (node (node (lf 1597573) (lf 8523735087) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 3211601) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 66526963769431)) (node (node (lf 1187857) (lf 140754200232120) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 3383707) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208974138999439392) (lf 9298167940976811278492)) (node (node (lf 48929945346057) (lf 141304224555201) (lf 48929945346057) (lf 48929945346057)) (node (lf 62125695672361) (lf 15436144742) (lf 62125695672361) (lf 62125695672361)) (lf 15638077639) (lf 9445746396616225063072)) (node (node (lf 1302559) (lf 3457315) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 117659958689846) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 132506789404841))) (node (node (node (lf 1613957) (lf 1974385) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 3408225) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244535) (lf 15101272217)) (node (node (lf 10403111059) (lf 141304224768221) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 11274616837) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 69825364418591)) (node (node (lf 101715094446217) (lf 3326211) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497320592) (lf 12483436602) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6107537483) (lf 125909316706469)) (node (node (lf 14966579351) (lf 3326251) (lf 14966579351) (lf 14966579351)) (node (lf 101717107875993) (lf 136351925076026) (lf 101717107875993) (lf 101717107875993)) (lf 15101206733) (lf 7449976875))) (node (node (node (lf 368657) (lf 141303419363537) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 3391851) (lf 26940786663461) (lf 26940786663461)) (lf 96114251527134608588390430) (lf 1558297154224209946)) (node (node (lf 10537345173) (lf 210015244632126) (lf 10537345173) (lf 10537345173)) (node (lf 15906250925) (lf 15435874309) (lf 15906250925) (lf 15906250925)) (lf 13758931139) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3326221) (lf 102815008792731) (lf 102815008792731)) (node (lf 12013838485) (lf 16644186232) (lf 12013838485) (lf 12013838485)) (lf 7315497035) (lf 1612345848116068390)) (node (node (lf 123708011454621) (lf 3440955) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399003) (lf 131955757547606) (lf 34638710399003) (lf 34638710399003)) (lf 14564352149) (lf 8389500973))) (node (node (node (lf 253969) (lf 1859795) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 3408249) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833759) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 1148555359906676926) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 11275395112) (lf 11879702699) (lf 11879702699)) (lf 13893165251) (lf 123710025212121)) (node (node (lf 6241361947) (lf 3408153) (lf 6241361947) (lf 6241361947)) (node (lf 1396146674501730326) (lf 138548666662936) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436465227) (lf 62129454243941)) (node (node (lf 15235080355) (lf 3178821) (lf 15235080355) (lf 15235080355)) (node (lf 9224227824150619963546) (lf 139653010145376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 48934106488855) (lf 1135039063399170220)))) (node (node (node (node (lf 1335443) (lf 132507192058063) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 3424599) (lf 1368103) (lf 1368103)) (lf 16980091067) (lf 15101272279)) (node (node (lf 663569) (lf 17114833147) (lf 663569) (lf 663569)) (node (lf 3959791659) (lf 3506559) (lf 3959791659) (lf 3959791659)) (lf 106115691389089) (lf 69825498701915)) (node (node (lf 84628054144109948558278664) (lf 141303419248833) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 91882494582086001678942224) (lf 16644104312) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15638077637) (lf 15504007363)) (node (node (lf 4228112411) (lf 3162407) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136281) (lf 126456051843126) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 136905372803301))) (node (node (node (lf 319495) (lf 62129722499121) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3514795) (lf 127004935774371) (lf 127004935774371)) (lf 35738356211759) (lf 16711950553)) (node (node (lf 14161240211) (lf 139105067049149) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 12482723845) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 123710025195679)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466531) (lf 14362484822) (lf 1466531) (lf 1466531)) (lf 12175256455500821782594) (lf 130307497435301)) (node (node (lf 35736342749209) (lf 3178801) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526425) (lf 119859653066816) (lf 12953526425) (lf 12953526425)) (lf 8855446076609906966672) (lf 199018987487274))) (node (node (node (lf 630789) (lf 141303419347121) (lf 630789) (lf 630789)) (node (lf 57727649128487) (lf 3342701) (lf 57727649128487) (lf 57727649128487)) (lf 140200686117051) (lf 138003676356811)) (node (node (lf 17044108140563) (lf 1720444884026638398) (lf 17044108140563) (lf 17044108140563)) (node (lf 8707709976289488486564) (lf 16643981317) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 9371954918371161129118)) (node (node (lf 120409073885339) (lf 3293455) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684927125) (lf 17046839422) (lf 12684927125) (lf 12684927125)) (lf 14027432139) (lf 128108608643239)) (node (node (lf 8265006124671624773776) (lf 3178813) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1414164371881811994) (lf 123159932829786) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14832836805) (lf 68727060930605))) (node (node (node (lf 647215) (lf 1024121) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 3506553) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751483038) (lf 14832853197)) (node (node (lf 100615985488019) (lf 141304359002305) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 12483354682) (lf 11745452199) (lf 11745452199)) (lf 15503843527) (lf 123710025179345)) (node (node (lf 85837127663781805736280084) (lf 3522841) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091751) (lf 105564391079976) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 62129454243881)) (node (node (lf 24741763391523) (lf 3227975) (lf 24741763391523) (lf 24741763391523)) (node (lf 35738222026797) (lf 138553766936676) (lf 35738222026797) (lf 35738222026797)) (lf 12617996333166656798742) (lf 8523751535)))) (node (node (node (node (lf 1089541) (lf 140203773452495) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 3359067) (lf 30239724216359) (lf 30239724216359)) (lf 12953559197) (lf 15101272279)) (node (node (lf 1712273) (lf 17114816699) (lf 1712273) (lf 1712273)) (node (lf 96218878664867) (lf 1089543) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728441) (lf 53332690001951)) (node (node (lf 84628054252200188107194376) (lf 9482761497348356702400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783081) (lf 17046757502) (lf 106114751783081) (lf 106114751783081)) (lf 15638143185) (lf 7315726437)) (node (node (lf 10805829787) (lf 3375401) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 139650191573046) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192781) (lf 136904835899561))) (node (node (node (lf 1368199) (lf 111225344864161882050265136) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3539301) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956063) (lf 1794139)) (node (node (lf 1243008891726479364) (lf 139104127525053) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 90673421238059478307651620) (lf 14362001413) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15235326147) (lf 140202833862863)) (node (node (lf 50029859676187) (lf 3178761) (lf 50029859676187) (lf 50029859676187)) (node (lf 12282388627) (lf 15033573472) (lf 12282388627) (lf 12282388627)) (lf 113263389532354) (lf 1062975421309026468)) (node (node (lf 53328528777241) (lf 3359031) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622809) (lf 131954281152576) (lf 16711622809) (lf 16711622809)) (lf 1728659) (lf 7584194661))) (node (node (node (lf 1679505) (lf 9445818464107210014896) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 3441009) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117039) (lf 9224371956933029609626)) (node (node (lf 47830836387863) (lf 141304358887615) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 17046683653) (lf 4228259887) (lf 4228259887)) (lf 1876165) (lf 53332555800657)) (node (node (lf 120409073868947) (lf 3178773) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366039732372) (lf 105563317338136) (lf 103366039732372) (lf 103366039732372)) (lf 14027432133) (lf 127008828350631)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 136354072559706) (lf 105016045559963) (lf 105016045559963)) (lf 120960776290500) (lf 132507057823917))) (node (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 3375485) (lf 101716705222793) (lf 101716705222793)) (lf 35738356162593) (lf 139103053766813)) (node (node (lf 6715326495144419672198) (lf 141304358904033) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 14362402902) (lf 16040452263) (lf 16040452263)) (lf 127008023044291) (lf 123710025113761)) (node (node (lf 14832345243) (lf 3277083) (lf 14832345243) (lf 14832345243)) (node (lf 7010591510958326464662) (lf 125355600674856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449731143) (lf 66527500738601)) (node (node (lf 10773348923200854310916) (lf 3195211) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 68723570860061) (lf 138553901154406) (lf 68723570860061) (lf 68723570860061)) (lf 122609976631447) (lf 62129856897103))))))
set_option maxRecDepth 524288 in
private def p2471854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33ce484888e99df33bc55d83c319e318944484cef83862b1c3108ced877a2242675c93d151a3302614cc29157e33a643c8acb19c7070c6718ac699cf1fd44214ce585f60232671c61f10ee2b6c670c5b919bf137c34185de99bb1ff444188cf19a329b465cca8f1519267643c887715962b6c10883b5133932d643c8acb04220ed41454ca994e229cc52f4c2995762abc1da887910ee2b2c56d82110f42267626f84210e7a21c41ac499b8d8a182a18cca9d003e21e443b8acb15b608442dc861909be30a439e425790f22b2a03bc217021a042c0ca80d5063232a40708ab319722acc12b876d042e06d45528a9d0f021de43bf8ad3159e2b2c38887670eca13cc27b87f3102a20644ce808d15be2adc03b800305ce26641c4845b1576070c56388cf0b6a2a3449e89e1090e0fec56d890b0d0618ac3874999953a007c19f833d0039000e5518003153601e41188955036729ac4cd40778ef22b3c3c08ad315661db410b877f15961c443b2881515be1d9c27b899d156e2a9454e8819011a17a40da813b00a62a8c0018001153601dc3568231132e26644918927131a25ec0a5863f19a210b421a81b3038e1b743684ca98632085c06a8abf135a2b5c6548cb499b7242466bc3ad111932a610b89ad15ae03541118ca8998f0ee444649ad8ef2331c5674319842e03544d680e115660c6465c4cb599462aca64ac93d1395267619d874907111a8e5528a9d075a0e1c22d845901190c66086810b004a008466b89ad01c20434085819500a62a8c001800115360b7418c814912f6249c4a98999110601e41188a6d127a1a8a3a4caa5153a1194231808c86330b744d680e115662674086810b032a03540298aa30006000454d831900f225444a989551246249c495898d12f6266c441814b046229b449e89cb14262a3465a821700a62a8c55d81c70d2617c43a488cd15be11741d083868633065406a83190d4624f45368882936f0e841c246a385ba065402980011426290465d814b12f6249c4b3899919290c6616e8ab3042e014c001800115362b3c11889971332248c493898d136e25ec441814b14da29c4351893d126a284c50f8a8d14be17c427185710afe15dc466864715be0c641898ad3140f1e3440a87688633199402a805315462aec0e3831908ba19a441d838915b61ef443688f7118126b64ce8217021a042c0ca80d500a6000454d89ad156603ac4b2896712d2248c493892b12f625540a4814b140e32e266cc90919630eb44474a07957e2a8c0128021153632c41108079140e335e1348cd5934624dc53a8882940f26dc4c6888314da29c449e89351396281c5188cd5196b11fc65a4cd580aa014c55181c706321a543ff859d0dc6190c2c18ccb89c632aa65ac48307a932ce3c2888a935b0354659499d842e035465a899d04462acc4d6877919713296318888a935b2acc086810b01aa32924ceccb5032a0b8c4d683d3042e043408580d500a62a8c001800115362b3c6658ab3046226644cd899d124e24ac496897b12aa25ac0a5807901d61a8c6528cd11971334e55d81c3158d33463b687810efe2b4c56587110eca1d9c3f9881509c62b7c2f888d7199f285c666ca7315253296012802104d2268c49b8a751949332e06a80e1196133261dc89131119331e3b6877f159633163888cc389f21d9a65fca6b13ed32d610b80d5196a2acc65c833310f221dc5658adb197e0e12660c807119d32fe1d08abb03860c4c5638ad30d061f6c48588c911820d444348cbd89be1cfa65dc6a309d217c265ccca315ad32de271874a996b03540708cb3844632c655f8caf959e32b627c8cab8b7218643034ca9992e2b3a653c42109613296651888315ad328e19983a7070932860e18313158e2b4c3108c9f8f163276488888a9937225c47b8c998842230a64bc4f90f2218943b3886f0c0d32560018001153603ac11884e910121d2a4d6c05500a6000c0008149053a25fc52c89ac99272a3c5204c918aca01b2647c8fb0c76223a646c0cb0bc1322e27085db06be107c644c41d00d931ae2ad8c6a990f16e430d8604990b0b6c14e49fd93fa29ec4f74c838e7a1cec2b387df00d931ee2ca8c7a99031efc3db4c7f8602205c0464c7d951e293263dc301011931e647c88e698ef1c6400e4c758aba0b240364c738fea2f9a638c26118df2904636ca8f133d31ae2ae88c087c321cc1f0865c98d311ac234808c98cf1efc5f24c658e2a21d2631c81b11e6239a630c0e701ca316a62fc36b0e9a31764e28a4794c6291a62dc229045630d661a800898b311ac36788ee98af057c32e4c5589c61662629c0e106d93146111836a989f19f40364c4d86820d0c00e4c4b92a6251e02c8927128d31263fa874c924324840044c47801201644908a7b128931161b58c4394da310654789be987f01e42d0895114f6283261ec33508160fb261dc445119d30e627c8602986f13bc29e84c8986b01e44928a7d12a530ce4a980789863170c2e2801c985f08dc3b34c2d847a1d9a615c73f11721792614c8710e261c5400e80cb06be22f42f04c278196178a612c20b06720d3c00e84d90bc5308e26f8c2181a2178a60fc2110e7930765c68c1b87362dca60cc60d182f137c2ef4c1587160d62609cc1117ea2ff43b78c02982330445f8877517e530463b8877b17f5303e5e5860f17c9) (q (ReplayFast.packedGroup 6 0x32c069824900da007438b84d50a7216f42644d738c6222426b8c3ad12122234552801f08420ccc65183590962078c13782cb065a1e5c10a4d6f8d3a2a9454e801f11a22a4c49a8a1710f221dc2f88acb15b6138c210833307420d6c1ac80cb01a6084c105801d00da35b638985bd1a97136429c84c886ff2acc6a58abb15660dfc6b54d65900e23321bfcaa508420ccc1d08d65094e0d641bf890d05e20b2c135832c9acf2aec55981b51ace35b456b8d4f875a24546a74d6d9ad606d44878aa5153a116422d808d003e108419983a109620d641c282cb03c609ac10a832d04921f6c2d6878318fe21726b3cab31a96359c6b5c87715b535a649e8a8d11a1359e55d8ab3121e359621083a10955354655b846715bd350e0e18ac7038e03845598077021a042c06a8d51085a352c2168d429ac7105c1f64d5b86760e0a6a8c1c3158e071c0708ab300ee043408580d51ab62b5c6368d509ac30e9c4474c6d91f6241c56f8adb10f62b2c31683a711221ea43c28aaf18da2b3a6adc1c3158e2a9400f887910ee2b2c56d86831ab62b4c48587db11822324434886b084e10a403684e11abf17946aec3570e7d356e66a8d599a1e2aba6abc265155d355649b89e69aa7241c6a8c3a71a9f18dc4474d4d948e1d326a5cd2f15ad35262ef886b1181350e199887715b61a0c43c8acb154a007c6878383155e3354569890b0fb62304464886b06a6109c21485e51a8313840364cd5804a0084189878119aa097a697c333074e0e0a669c937134530a6552801f10f221dc5658adb0d06225c47a82c1918a230421384291851071e55f81b5027603540e3842d1a5e2b5c6698abb1a862b7c1608d409a8723f46a14d478f3a222a6a2c4d50bbd350e1dc8d3a9a5f071c216813b01aa21e443b8acb15b634bc55d84211a722b7c61e8d41956e11146898ab2987b226c61e4d39954a007c44b88f7118a230c69bc68b0d1a34c63f3806c9a5f2afc06a81c319422b1c6818ade9a5713c43034d198786223267ac913119a200c5694cef927a2a3446642c187720cd420584a707d20d6416082ef19c707941534cd3957e06d406a81c3158e328469b8ade994306540298001153610d421d814901d625ec53e89669503205447449f98d162302496c5c10d8a227432e86630c1613042ad858d0a7d09ce5418a80838f2afc03b810b032a035402980011536338c56b81c7159e09cc1b58ab301d6259c493897b029224b455d8aa5153a007c6518d13048a090c22d8c31011a140430d860692d71c443c28762925b0f2c23e81c3158e34bc68c427384e62abc4df893d133e24b46508ade925b09cc6958aae84e71e4c67741c799c62b5c55f80770216065406a805300022a6c3a18cd3156603ac139896512ce25a44b58adf1246249c495892d131a25ec4aa89f90292052c0e38aaf19ea2b1c0e18d3d157533d63108c6c838f0f2c55f874304e62b7c5528a9d00a62a8c67a8abb038e1a5c698856d0d4608e4046845b1a2534c65518005153601e440988d7152624d452284eb0ea533d623e81c31a622b1a669c02500420dac4df893d133e33d45578cd304c909ce1398d389a7f0b8412f4d198c422a7400f833319460e9c1c182450486346269ec3ad153a0ccc6518d1305fa09240f18359092634ee30d888e98db009401083a71122223c3b68d3504ca31b45464d39836a2a7469b8ac703862aec1d688fd08ba0e0c1c384af067a0bc41244d378c4223ec35d870d0c12143c4454d359222233c699c7fd15a534c631083b1153a007c1998ca3070608e411a8d1988ee30c435e860484e70ec40da8d19158e070c55d88fd08ba0e1c2578273111934be31086bb09f21822696c785112132860128021137e270c49e8935133e2a4c12f826519421db455d88cf077220cc446891315a534ae012802104be0994650876d157634a647e8cc699a71db43bb8ad30c4a222c488891319a5349e2dc86069a4b1db43bb8ad311f2348e312888a9a431ea46784d1f913e115c61e4d1d9132197268dc7a919d934663108d1191f634163d4888a99c72afc03b810d0216065406a80531546000454d8ce3156603ac4b289671246249c4c6897b02963444567887910ee343c5658adb155e1c442dc83331a0a21d449e8897151a2b7c67f81c71a2f1a5c4684cff8b72070c67f8ac69a2b1a443024d1386660e841c14d11957e343c5578d050ef224f45208ccb0e9d343e5528a9d003e21e443b8acb15b60ccc1d18cf7042208d41ac835d084e10a4065806d003a13843f287130e7d34361328d0b133d338e6718aaf1a0a342e49e89bf06d534160128021133e099467dc779195d338e5528a9d003e0dac4df89c3127a24d45368a9311061db46718cfb159e08dc6188d05157621e443b8acb15b61c4410883b508421cec1b087e50fce034c0364d09865212c2683c6cd0d9e0232682c1c3158e340c56f8cff91a21a4467f4cfb91061db43ba877115a62b2c43b8adb09be08443ed874099c7220c3b68ce3159e33ec0e18ac71a062b7c43c8acb0e22233c3f987649a071aec2dc8cff8c2e1812671cce3110530a63f2806c80ef035403b8c2901c233fa680c7a9111933fe5598aaf042e33da67ec7db10cd338e3b687711596338c67dc99d157533e6211806c99ef0ccc1d1838498532afc03b8aaf18522b5c67ac7a919dd) (ReplayFast.packedGroup 6 0x2aec3068c4c996b0094010876d0f52355a626c3b9111d2826216813b14122b5c43b8adb11ee30f456f8445156d282609d80531546000454d8915121223f44898ac715b62b7c569844b088a2adc0a4897b124e254c03c86a11006167467a8a8d152a24f449b8a2d14121ba43328669158616e465588a109c619842968582912701dc08380d5004600846668c4d042e0d9c449811f12ea24e453b8d37133a2b5a4d6cacb084234e24cecaa5153a007c44189ad0eda267402549ad91061db44d68cb5155d35c635886049a6f18946ce48939126360c56b48938c1a085c6c58c9711262b3c1e18d889a1b183469b4c4d999a01dc6268d0b07160e4c1cb8aaf1a022b5a51dca831475313666680d50c1a04446868ad7189a35c456f4db98fc601b2699cda9198134360128021111e222c1e1876d1a1a2aba666c077032a035401180211a660d9c666811f12da24f45468db9158e36ec0298aa300022a6c46888cf0d421a5c1748d789b73243c48a8db8999b18346668d7d995613e45678223155e362c1e188909a6701dc6998d7c9b772b7c47b88fd1b732b6c6dbc87715ad36d608f8db394ee36ae51b89749afb342c1c98397155e2b5c6bdc61b1a35342e0118021023e342c4b64d3381aa04446268adf11fa35c456b4c4d8b7218346264ccd95ae1854563890f1ad531a666688ce989b36ac302483795662afc03b8195027603545528a9d00a62a8c00f8001153620dc6bd8d33085a328421b842f15be2adc0a4889f12f6249c4a980790ada1d4c47488eb0d9e023417d83f3195613c462647539ae22b5c63488f911f62b6c5698ac70b3a32ac64384e309f21a443628acf15861ffc33486e90ea6324c5164d3395662afc6be8d329b63222c3d187911b522b4c56787fd119d34ce1c78d3315be36366b88ad70c1a0094010888b0eda1e8c3d48ad3155e35561328313134635542464d3388fa34cc6c68ad69a6718341c78d329b4b1e8c4454d339b52234446786910c1213e44458acf0f4634ca6becab3157e04ec6d28d7d15b621dc559838f157e365455f8ad715be36b45594da58276369456f838f1b0636b456b4daf900e1d4a6d2c38f1b062b5c6d78adb1b0a36926d7cc6915be36b66438dab8d2223446d4ca93126a270c1b54da789b6177a6d2c36b0912368e4df8da1951e27826bdcabf106e2acc06a8d7a9b3f18346cec88b1b17085c64b8d8a9b1b36346b54d9b926a29c26ccc3131aed365e53d89789b2b18344708d938b7218126becab3071e11f454e801f18d22b7c6be8ad71956321c27886910362234423a8479151a226c62682f9127a0fc44f083f5091135f63068615158e16e46be4d9194e229cc4f24d8f93c21a446b44d8d8c1a041c5528615158e16e434185df0bc216e465586050a0a1af4387818103a5362e56787a91b13088c5574d7b9b0635ec56b4d879266293c3dd4d7b842e18346bd4d838c1a185456385b91ad635f634185df09be095a6bdcc97159e088c6bbcd1b155d35c630a8d03158d31a647a88f1158e185456b483795660e3c03b80230042047c4b6893d137e20dc2168c6906d534de2dc8d0789f2181a634c42d12e224d44f2896d127a2a340ca8d0715b610b45528a9d00a62a8c0008a9b091212341fd82dd156e05244bd892712a601e42b68c691afa2b7a683c975127229dc4b8893513ca25b449e8a8d1ae234dc56f88331a0d34de4b8893513ca2934683cad70c3635da526c897125b2a9400f848907ea21e446188c51a6e2b2a41bc975127229dc4b88935146227944b6893d151a29344df8195027635ec41b8adb125a360c4b8893513ca2a9454e8d85091210bc55b889f066a23a447583f305f6341a496cd83032a04ec06a80531546000454d8d85091210dc217814912f6249c4a9807910ee2b5c47c88fb15a62b1c2ce892d0dd61a545614d8587ea0fec55b83351aff227c1f648379afe20dc6c1cadf1b0310ec1b5483782762a9454e8897106e23a4475842f0d9e1b3455b808d05f6105c1f74d7f838e2b7c21d88cf091a0dfe170837e838f23c44798ad715a6220c66a81c69af706541b48d7b15b625c449a89e512da24f4546813b00a62a8c0008a9b091212341fa83fb05ba2adc0a4833512f60fb4493889f12a62b7c03c8d7d901a233a6bdc975127229dc4b88935146227944b6893d151a29340298aa300022a6c6b8883715be20cc56b8d770c422b1c24688d1119e0b742c086971af301e40a5895314fa25ea6bbc973126e268c447888b1aee0ef45574d778eda0094010822304d22b3c189878b15a520ce24688cf11060c143f9876d106621e45698acb0fb6217a41bcaa5153a225c47488eb0fe61a4435d86cf0d9a1b14563808d15862074569848d0dd61b9c41b86430f6935c624682dd06fe350e18c8ade86ff014c551800115362344467858100f2254c493897b02961a5c563890712162b5c569883311050c6647888f315ae2b4c4418313038f1db418c8aae80ef0354085810d00ee071c0708d4306fd359e19d841107d90dfe55d8ab3036a2a9454e80250042359c563837f085a117422c845b15be023434e8d6f15ae0eb46b88adb11a22a34549893d126a267c50b8d7510f62234565876d0f3e355a6bac3ad08ba2b7c34e8aa5153a116422d808d003e124c43d85f11596138c1998ca306b60d6410582110426))) (q (q (ReplayFast.packedGroup 6 0x32d202acd7d06d500160028ab300aa24aa4bdc811119925e653989a0925718346b04055800a2acc55f8111021a03546ca8055187a2b7a3a9c1b105fa11da075c3b100ef1ea444840558666328c1d3860d11221db410b8a9d004a008400f8055155e09944cf89a1127a24d454689e511a2122434883f50c0a0d640f18c30800b2afc30680d5154a2a740028077085a0da4217843b156e2b7c44f8d0d11d623a456786cf0d9a023440e8ad31956138c44580eb12f501de088810d01aa01dc56f8d9f1b1901de08880d51a6e18346d8400581ba2afc088810d0c1a03545518005153601dc1b4843b086e2b7c3a98d0d11f201e45678ad312aa24ac4fb84eb1aee03ae01280211a4a0c4c1318c6f0e9d01de306807715be343447c8acf15a635dc01280211a4a088c6aa4077995e015455782231b5901563068d1a800301dc0ca80d501d60384559837f00022b5c02a897904af0e7c1ce8aaf15760ccc1c5825692f30084011811f12e624dc4d1842d0666343c5578803042e0e22401c025004209943b687790f021dfc5678ad3159621dc3888adb0fb617b626f873880ab17b455d89790bda2aec02a80230042047c4b989371346200c55783a106662a9454e80250042344c1c2845908ba116c10b8adf011a099412f8d6f0eda1de43c08305158e2b3c56985ad18fe2192401c3a9100526b63f08db880ab01544bcc38b073e200c557483388ba344a401c33304af095c2108d6a84af0d64108825680ab008c010811f12da24f454689ad10ee2b7c56d88d1121e01522f6c02300420e7408f896d12e225cc4ba893d126a24dc49c8a8d13ca28c44d18a770bda20cc56f88831ab21d263b68aa5153a009401087790f021dfc5678ad31596205438887650ec6085c12284f704be0234182846f10ca23b42cd85b50d221bac56345ed910621dc2f68adb15be23cc5698d0f0f022aba000c0eb01c22acc06a8d9501d60384559807706fe065406a880300022b7c4bc87491b162aea4bdc7a9155d25e640188fd15760e6455780578f52015a000c0d5032a01dc07580e115660dfc000892692a71ff43a549278c6235823a4c38b07323404557400190060e2c0008abb12122b6c31888910f3a2672000c80307322abc6518d2f047a2b3c00088d11a6a015634e8ac6800308f45678217066611f41c58a8d152624f449a89e1145a2914000805509161d2456d8907120a2b1c569869d0ffa1bac41c874c8e931d243d4862d19d91d2645288cb123605263d280578c6233b202ac3f507f60d6456d8211120a2b2c56980538ffa1dbc3a64001951a24f451689e10666015c0298aa300022a6c55b81490e9225e44bd856d1246249c4eb8a0d12a601e402a848b06162b4c4888ac70d3a168c37540558716015402983f5080e0d64108899d90f62b2a401c0230042047c4b6897112e624f449a8937151a27944d18803133929362288d5a933b328c1d38217196a22324b4c33b08ce35fa2f6c5ed0919200e4018abb122a23f45638adf12cf1a7446848038276122424685ed15be23c456d8d8507f6119c55b45ed80a62a8c0008a9b11a2233c35686a505c235e21bfc0e11566035430686130c2217b40888ad7158e35846ca8915122223ec55d8ad315be2344546893d13c20d966cc848c81d701dc0ca80d500a6000454d8abf06ca0d8c075896712d2249c495897b12aa05240a588031b3a0dfc6508d43020e008c010811f12da25c44b98975127a24d449b8939151a27944d18a77149a2aec689845d133a2b7a526c83315be293456d83fb091134fe3668cd5903e239a4cecaa3004a008454d88cf11a2267468786a9042e2abc69f8078906720cc6b5437f9b3a200c029819500022a6c1b2836301d6259c493897b0296052455f807701aa0dfc650c42d19420e2c1998382994310b455f807701aa008c010811f12ea24e41998d1314ee0e0c1c48abb11060e8c10b8ca10eda2abc56f87790efe33545678acb15a620543888d5789f21d8a1bfc37f1a870e7c6ac437f8046008408f896d12e225d449e893512722a344f28a7706fe2aec6ab88d110ee1a5c56d890f158d0dfe244848d07f62b6c6a1837f119d36764018d839b062afa401c36501aa2b5c4018d95885a34ba504c8cd133332e4516480395ae014c0ca800115360d941b180eb12ce249c4bd814b029225a44958955157e01dc06a8999100628226c5c45d1a5d362617e808c912724d4518480391262a8c54d8d89122a242447e8913158e2b6c56f8ad30d2e19a43738a2d127a2a344698803100a01e26c4cabb073235ec55748938046008408f8971126a27945188ca31a5e0bf44498a098c363582449c89308ba24544848adf158e2b6c34b86690dcd224e1e58abb09120fec56d88f11125266656b8053032a000454d836506c603ac4b3892712f6052c31f8149157e03543068a09075a223c1d6891511fa32ac2788c870b26266436b845b070528263068ad7157e28246b04ccd8f16222a504cc3d14122b7a61ecd951a5d282646583cb194634bc17e889388ee20de0d88c8686cb2afc03b81950276035455988371576224c1b283691412333456b8c3d1aaf26b456f4c3d885a111455b8877187a2b6a4d6c87710f226b456d46a18d421bac69cc575119933d600e80cb0171333655d80230042333408f8973126e268c65a8cc6999b) (ReplayFast.packedGroup 6 0xa6c32486470282051c29a852f188d35de21a88d29aeb078c1bd835c9ae316ec32e49f9921a35bc67c87e113f135be46288c30d1a26b26b5c0b101fd356e11e828c99f3109467c4d598ac6157c39c4d5584821d9a6a8c3a90701352e41784f9182534f669e8d438d0e1f944604d3d9a622304461868919f134e647388eb08c231ea54dc501153534de2b4806d0d121fc20a8c1510cb5343e00d84ff0ec61d9c40c82469a17342c3f287e71a1d34d65688acd1a4f1c4439e4d259a161f8c3f08d0f989e01b4686c4251189342e46088c30846313a684c61b17a933fe44b889918161a5c5ef4cfb834206b42564c4f8cfe313a674c45d112e23aa672c42106b532d627b8762995f21bc2f14ca18c3a349a63fc6b90e0931be3c6876498db06142b48db8987b0ca42544c3189a61cf2614c5dd0a552a8e0f183589537205c3b149f7842e0daa4e5c44512cd268e168806c92eb10ec4674939877e223249bc217070924ce65c8a7e90071e7444847498d3a1d1621d88d08d4318f416044d7999e17c2241ca73142d0b061df888e84af0efc44841c7951e284a02ac63d111d0016168835c8003015456b81c701c22acc12b8000800708443cd873a8003071c0708ab300aa2b5c00280d500022aec001883315bd000e55d8aa5153a007c43c887715962b6c1998d1307421084216845908b60e141ad8359011a034c06581e3042635bc00e806d158e135c3f2868b0a72169c2b54001838e038455980df00aa2b5c002800101aa008c010887910ee343c5658adb155e000c56f8c29158e070c08f897112e625d449a8937127228c44d18a7711061e043a488f315a5000e552801f0d422b1c34187450582009401180211132226c5618ab70d4a10d44688a8d152224f4499896d133e29b44e68a21023e220c1ee83d70c9e1de414c84830a66000c12f4745921627dc3c08ad28d43008c01081c30d3a047c4b6897112e625d449e8935126e24e45098a8d1462268c53b85f112ce23343508883087a200c3a280028e8f10a4213874688ff18ac2f041c7957e015456b80d5154a2a7400f81c715660ccc23f8abb1a260e8422c845b070a023443c88771a1e2b2c56d85b908420d6c1ac80d30196084c105801d00da092438b84fb1a9511fe0e38ab306662afc02a8ad7000a000406a8025004600841ce8d0f155e33ec4418a6d14ea29dc49e89371272272c54689a312ea09a4132811f08fe120c10b8cff07ae35441c449f7873a00940118021110629d453b89371272268c4ba8269023e0c4c0e18ad312162b1a18cc5731a71071e55f805515ae0014552801f038e0c6455d887910ee2b2c56d85b9084227dc3f387e500da1a3406988c50bc217944368737191527de552801f1192230c345868d10d221b403682130e7e275e2ee835e925b0ed468447478fc201b218cc397157e2a9454e8023004221dc56d831915be225c6148ac70386047c4b8893513ca24b4216842f11d223ac55b85970d9e0cd420b8ce507d50c6643c8acb19d20e5c0118021023e1d1c4bb8883127629e20e3c05515ae2afc00280d5038e2aec4eb8adb11ee243c4868adf158e2b4c1cb831911061dd4657431994da24f4546831906c9275e02a8db6933b0c7c2534959866a102c1ac43198d221a5c56185c10c3218120e3c05515ae2afc6db8adb10f22b2c674805515ae0e5c00280230042047c4b88975126a24e44f28a7711061d1c56f81c706320da424647478eda0084011811f12da24f4546843b1a16233c10b87470fe62b3c38887648d4701e4498895880ab035402a80e115661a8c49386310716224454e8d2f19460ccc17e8d1b155e0e6455d849306b2078c3c882488d4701540708ab301aa001435189268ea31a4c32446a395661a8c5638d2f194610b410b8c6c8d472acc35181c31576242447e8adb15be344c2168967152624d450b8d748d47008c010811f12da24f454686a3157623f456f8d9512cd1a8e0108023023e25c449a89e512da24f45468d2f085a12244b38adf11e2119c56d83fb156d0d963fb88cc821b17046b84055957e035402a8625021a2aec1c588910f221ea455783931a7a2aca086caa5153a007c1c7839915662abc6978ca3047208d461886070c0a164c0d8808c80ab2afc3128055021a313455d410d80aa2afc00280d50046008444786a3126e25cc08f81c3158e340c56f810d08760d92351c88b1346358465a8d3715650d961d38ab2821b222c3c887a91ac22b3c5578ab3044636c202acabf0c4a2afc06a80550ea22aea02acabf000a0354011802100aa2b7c47d88f1158e2b6c0e1811f12e224d45188c870d221b1437386691585015602a842d01aa10ec6978ab280ab2afc06a810d157623f456f8625190e32ac348859311a22a34549893d126a267c4e186a300aa2aca086cabf0c4a00140118021021a2b7c47d88f9158e2b4c0e1811f12e224d44f2836486ff0e9c448410d957e001406a8c870d2216e4011802111a22a3449e896d023e070c56389070de62b6c2ef84df13390016086837f0009269e3ee806c934310844624005800a360c56b492b9276269a002cabf0222183406a800515763134306875191fa244c56f8ad3195a32ac27a8c87159e138c34887fd119a2a34549893d126a267c52286a3156635f43a88cb50eee22441e18aae8d470eb43518891042e)) (q (ReplayFast.packedGroup 6 0x238459f8d2f0c2239ec702c0d51c0a28b2728c93d16560ccc70f8b4f074e39d44df8e51126601fc03e807b00ba016c6b0862d0bb2172c369835b06ba2274329842b10ea119c0f48e089cef0a9c1f5493d9cea387c5a78933166e1a443328e770de62cfc49e86111cca2c8a49ecb331cf628b449e8a131cca382c5914e65813602647324e7b8136026437381c31646399631883bf1cc939de4998b371cea2ccc70f8b4f1ca22d4c34886651ced39e63e0883c9cef21ec5a18e770c1a351a73bcd470c6a18b45918e19167d39d64df8e1f169e39ce47e8631189939c6318888e9c3f39447334e1587220e7470f8b2b164603b40688e149cd3071c5164e51926601fc03d86790d061b4a4dfc93300fe01ec36c86730db524d63fe88cc824b01ec5738125015203fa499c933165626fc5ab8e5116a61a447348b4f0c3621ec5a1879d11220e2c49a4e6f907639b654689c3951e296a49ac3b9077a2ccc593843b0e8a2a4c49a89c306d60db411180d5195a2d1a735c33507d939a64df8e511ccf21dc5a94e6581a204e2499c9bf1ca22d4c4998e6390ee2d3a499c9bf16ae39445a985b90d22199403f807b0c360e9c448888f0de61b5c32887a316960ccc43a8e6307ea1f041b289331155398e1ac872910f62d0a730c891075a246a72ec3b3026d394603f807b0cf21a0c36b4e0f813a026c47b8d7c9b831fd43a54c258fda230a4dfce511696016c02f86bb0d8a1a3c44b8b3f184a2d3c478861b111e222c1c5876d0f3a2d0c1de82c1074e31345938b2316562ccc0e18e3f0626088c4df893d133e278452d8261091a1c842168dc1107926fe4df8a4106d61d342168dc18fe623a2612c05b00be1aec362868f112e2cfc2dc809d013601fc5738aa910fe21e45a18e5d1656309447b842109620ed41db8e0f1c4e230c730834706922c8c19c83370c2a150400e888309b23702612c6c500b6017c35d868f1cba394444b85b900fe01f403d8ae71552309445c88bf0a823984438833506720cdc238801d11d2136441384ff099139865738aa910ea3194389872d003a33d6065835e984b1b1402d805f0d761a3c72e88970b72027404c807d15ce2aa467a85fd184a21d463287110e26092c00e80cb01de178c393872f0512397e1e4835c984b16e45738aa910e20ce419b8e61184a007425d873e99eb016c02f86bb0d8a1a3c44b86c50b7201fc03d805f00b615047308cf502ca105c72f88e1118539862dc8ae7155221c419c8337003a136439f84c90bf6309267acae7155221d4632871319e9397e03e805d066a0fac63282a69cbb225c2dc807d00f62b9c02e805b15520ccc43a8c650e260a9c00e80cb01f602e40b28467082e0faa72dc09b01320e2c1c8839d16562c8c07a861d026d394602d805f0d761b14347809f013a23cc72888670f462d3c43c87991685396607a8ca09ca3016c02f86bb0d8a1a3c3ed8b431ca2372a72bc4e30a51395606883c89ca7070c5914e5180b6017c35d86c50d1e23cc7214e4f9c4621d2726c8791685392e31482c09c932cbc595833b07d9391e04f809d10ca22e44304e45813e0274482878b10c9390e3d18d229c8329b449e8a8d06c938fe5a38e3d813e026471dc4f90f2218942944e398eda1ea45938e3784461d3271ac7a9164d36a621d8da90e8938ce5498e3194e6270a469c8d30e9a38be5498e2d94e62912715c791111538a604d809901ea0eac09b4e27813a026c1c58391194e2cca712ca1b146e271a711c01700321c6a710c4c5097e149263bcae715521c5c63b4e1f813602641c5839d026e2c8a70ec86510ce20543ed8b470ee22d0a707c76d013e027404d8421096212b41da88e5164e21947074d7f813a026c1c583971afd224e4498a709c370c4c1334e1981c2070c2f98a13127a28b43734e1783861b9a70ac09b013201ec5738101020a0e9409c4e13838e29b2708c4e30a45383e3c08b4a9c1b01ec02d80b702c5382e07085f29c130a9c1f94e0780f62b9c05981009c0b24f450985f28923223c248807d00f6105c6b084709c070c4c41e4e018f462d2a6ffc1e910e937f604e80990762356a6fdc6790cb137e641688629bef0eb45954df5877a22326f9c1b90dd537c6121876a9bdf090c3b34ded913219d44624deb8fda231a6f4c53f0cc5379e21a8d169bcb225c47988c29bc7225c47988c09bc3225c4604ddf8e3621d24f5ca99091224ee49d89ea9bbb201c3a54ddb8d3a23326ecc89f11d1375e43d8b529bab0e9c19983589ba710b422284ad08222cba6e8c8070e99373e1d084b09b9b0e7c4414dcb90f22d3a6e4c0e11b8f10bc1b64dc58136026403d8ae701a20d740988339066604126e1c619166d37063328b2307162c9c5368a71127a24d452089e5146237041af83f50842105c45b88bd16662cbc0e184890dce10b421a869111d62d5a6e0cae7155221c419b83390666007459584c909c613fc5a382230e9d310e621836c9b7f26fc547896c9b7b10ec6ddc36b18d2270a6dcca93119d36de44d83ea924b29f44924c4b989601e26d8c0e10be924c64d78537126228126d6c8791b3f18c45a74d9d900e25d26ccc1bb087212326cac7a710cd36363ca8288928b251402c4d8b8fee2d2a6c1c6910d2e360a6c2c39f164d360e32c8b3a924718dc5a74921924624826bfcb2b1afb11742574d79852e) (ReplayFast.packedGroup 6 0x29143a64efb8efa380a77cc44507ad3bde61d88cf1deb10d45c64ef384860e22778c06900ce1fb2777c5bb0cf223146d0cd710cb20b540be8c6b00d920de27b876688eb06b441b447388ea021c2394a13871e070c70584891b42284a776c6af11a137be38c8dee98d331a45224eeb85f60a9a774c68d0d1601b213ec6870d1201b213dc27d04f614aa34dc69b0dd615c42f84ee7893e124c1c04ee5836211da771c8f911153b8622d80f107053b7e017873c9dbb23e4721408f8842023a76dc38d1db310bc1b54ed78f4a37d26c4c03f1b113b5640e846911d13b4e015802f0bc53b463cb87409d9f16e430d85e09d9b2c5c0464ecb835a182a4a8ca7b12a13b2625d853e9d8f18c45ef4ec58056061c4d64747959a1d1a761c02b005e1792760c8ef11ce115c48f4ebf9d76389e7268b4e9c1f23dc1c58e271c1e2caa75ec46707113aee02d86791d4d329e4848ca69d7323c47494eb78f46124275ac31310893a9e5a986311d4d384604f80991c213ace1aa873c9cff18c473f4eb1867621d2757c3b9123528f65398a3c9d5b286c51b8a97119938fe02d86791c7d25c653989709d5323f44474e3f96a62cdc71f8ea9169d3aae44788910f46246a754c61b1d4f21ec73f8b429d1b18647464ea58ce62cfa751ce3106d93a86065835a939327b44e44e9f948e1d2a74dc21105093a5e05a81609ca71c44723c33310e938fe7338df78cf2016a65bcc7712a62d1a571c019015e37a202dccb71686016c6e54aa591e6205474949238be21d2c423ca471431124604f809915ce01fc294852b09a2140a047c41708e1016e74b89231266016c0478b57112e23ac4458e93154a211c24888c2954b01f403f8e9311161e444134a8d9d1e279a047c05b1d2e1a0c59f8cb71686248c59d866511961a5c546889b11662cbc6fb8b4b0fee1efc571808f154a0d945488a831442293c6fccd790f6d37de04f809d00fa01fc6668df8951b3a5c3418b3f00b632dc4918a8d1b4a2d2a612c09d013610b46128df7095d374e4038b46951b2a346538b32984b027404d8dd2951b2cec34b8c2507ea3584595843b0e8a2a3454789e1111e0e2c244848703860c4c59183c7164d3096417805d00be3092614cb270f5214a202dce970d062cfc65b8b4312462cec49988bd115e23c4482890916ae2d2c599869718522cdc2dc805b0c06138c71f876f12a638bc4684c299d363a5c3418b3f167623c45ab869712122ccc4828b4b115e22f4491809f013602643328e9f15262a445468a7315062a3c50b8a2113c2192409d8e471ca6138c2fc85f101aa184459181370266221c6144e53813e026c04c85230a5217743d48b270626123444381391ca53a7e59d869706c93a6e74b8683167e2cec4788b570d2e24245998905169632dc4918e9b0716027c04d80990a4614a42ee87a902722c9c1cc8b229d372d0c2718e9b168e1dbc3fe89531d3b38bc4664e9b87163a663c888909d2f32dc6eb8b429d2b366c4414e8d8b7230e2743c7f7119d32de4918cb716a621dc5a78e7f8f3a3a2a73dc7fd1695392639488749c8f10b421d84351c9132de73f8cb716961e647234cb79d1a2d3c6cf8e7b16ae248c59d8b3f1d161db43c38cb7168d39ee73d88b9115e3a345a78923167624cc04f809b01322aa45738e8711ee2cfc59984df1d16148c3b687a109c62c9c1cd8e95166e1a4c30785f11c27384c4414e9589be16e427886050bc602a400e871518ca079c39f405b885a01ec02d843b086a2cac597833b07da058c70680af0c0939ee73f8923167624cc73d8b4b1d2a3a2a73dc09f013a39ea74ac76d1d2a1e1c5a34e95813e026c3868b3f1d262d5c65bc7fd013e026434b88cd152629cc52284df196e148a746c79d1d193a4e44b88e69d232a544218e8f94c62982746c9231d17137c04f80990a5539fe73f8923013e026403e807f104e137c3c3852a9d131e1c39c4e8791ea1c3273fc7db1cfe1c443c185ec9cff1f6c04f809d00fa01fc41688f31cfd3a162dc86029d031c4410887890e7933f621a88ce924733f474089229d0703841c78e0b087638941b64e079c0e34ba653c09d01360ee46534e819b3e33f273fc79910cd39d61b68c6106d525564aa80789c3b1e0c39c4d9f90ee1a0c5a94cfd9676016c02f868f0c6633f46cf4dc38fb637926bfc09f013a1db470e4cfd9cfe2d5c59185d7167e1834499809d0136199467e8b4b1b86186459b86931d0229cc51886e703862ccc47b8d7f0842220c2588781076a2c9a6e1c60d1b8533f673f8cfd16ad370e6e18a6d151e284c5388a7314621a4c70586e71656070c73a4cfd91e6027c04e887916861e6467e4e7f8bae199430c8b3f0d2e2c8c3068b371d0229cc5188a931cfd3a0604f8099142e29c42f884e30a4a1db44418879073e2d0c3d08b269cff259c34b88cd05d62b8c04786e70dc606e418c807912a229ec5068e7f14de2a0c51086470a920d942d14e7f8dce070c59986e312ce10b4466809d013639fc5958421072e12b4441890d10622d2a73fc09d0136259c373842d03862ccc21083a1094d39f64cc86e69cf71f6c431489383861b9c44988829ceb2ccc674c8f719d128d651b8a349ca30cd443a4e1f89a2178a4dfc4f3099124f600c815f1bd124ce332869112662cdc4df8e1f169e39d4599893d165639945918e510de6)))) (q (q (q (ReplayFast.packedGroup 6 0x3dd62c985029ed33bd47b44f73886a11145c64ef591a220ac77a4f718f8e2fe27b7c82b06ca2e627b6c7f50f693dae0d581609b5b36b45a14f6997421d145c54f678f821f1c5f94edf805a3b7a415c44511a11d6636885970dae021c0d7882b0eb2181a7b2c0870db13d8e016802b06b91b5619b88748da31b5404486d09ec3021404086d89ebf06bc0804f5d9c4a0dba7adc4db0a452c5e2688522960f2c5c5834f598e2e1d8a7abc77d0f022fd27aac33710ea07a41ac4f5386b60d8419b821483c3086c0fc829b06de07844e24f439ace2dcc1c78b589acf0e641c68b5a9ac72f9430a8b669a7b2f943348bd89a4b2d8c0708b90962f2c5c5e4861316c9343e66e868f0bbd33762f181890bbd2c7e19c85bf10e92c6e07d8382962f183c30a8b60962728943078a62961f277c3348a2495ef005c19c8af696171d94288876a960f2fac5e8861116d92c0e016802b06c12bfe020803f0ed52bee3b78b8095ef032c579c35d06b60b4410a4aef8c623a62575c42f071a121a573c63110052b960e18399091d2b76217838d04460dac562cda3090d2ae63088e0a95431ba454eca6110892a3e4868f429507243c69e4a7d8e2e343a53dc77519b924f6450893c94e7226469249538ede254a00ecad50039298e5608a6294b32af452c4a37956a28da515cadd145528965648a2494432b645104a1f95c2287a50dcaad1435282e5688a0a94072b3450149ff956227fa4f6cab913d9277e56289de94d7226c6b14a6988a2359a046caa90119275655489d4939b2a9c4e6403b805200ea018ca9f006126d600f89b4809700a4025404581220112023c091008d01160198044808f00cc023408d9542023200ac0150119004e009808c80230044046401d96260072531caff0039296657d801c946f2bcc00e4a2b96360072512cb070039288658b801c943f2c7c00e4a1b95d60072505cb0f0039280e585801c93ff2bbc00e49ed95ee00724efcb0300392756573801c939b2b9400e408381060072040c08100390106020801c807f00fc00e403b80760072018c031003926d654e801c810b021400e403d807a007202cc9df00b100264ef8008935f277c4d7494393be250a03cca2b00f126ce5158a02925f2964497492994d624a24caca6b1329258e5358962928329ac4a049b194fa27fa4d5ca7d1355258653e8960935329ec4d4499794f6265a4b2ca7b12c9029e53980a693232a0c510498f950627324adca8f12b5262e5478a1e85db27b4176498193da26020cec9ed033905de4f68176931327b44ea497793da25da2c1ca370b05257651b895c929f28dc4a7494b946e252a4c3ca371449261651b8a1a857f298c15f41e194c6078243eca6910f9160e505858285db26d4176498393660bb215fc9b1057d07864c781e0930326440f0419d931606724aec9890339256e4c2819c92af261c0ce4177930605da4a7c98102ed029e4ad80a692972574053407992ae01e202cc94f00b125264a48058925f252c02c4009925e0022494c9290011396e3ba8b4b15aa1db43bc8b830422137c39e886f0e262c4c38a801d01961794438835f03161d0416a856900d9322e0178c8a9a1f00546874c61806a318262dc03718b5393e44b887498db026c63640b5816a393a571c5c915c524f62e4893c9a73010469c4d25921a349270ace5b1c291d1e3ed87469d6f18c475b4d75867a35d27a8c89b11893bce19e8ef29dc30eac7704d63866a358a6bfc8f31afd355638c8d549acf226c6b34317812a0c5a0e2c093038902fe01180be862b025418a41ff804a07fa0fec02503f903a601a80e8845f00dc117422d806e08b2118c037046113ae01c84ea89db00e427644cd804e13322d0c0970b41318e44b8c62808b008402240c1804603022d1c0970b45011e010804687c321b41f04f4f8f3a33c27a6c3b912b13c0e1da8f029bfb1e4c6fe4d6b807a35aa281c0410a05316644f8c588b6f027c2db432d813a0cb2195c09d06550cc604e833083a7026c0e9404b8076012a0ecc09b03b132161578c8483ab026c0ea4c7b808231ea07fc03d01fd040601e8100820700f40814247807e091a082c03d02090cbe04e832e83af026c0eb424b807e092a124c03f0491085601682149e17026c7854ec98ab23b227a5c203041a0a9a7a4c6131c1529c65388a731b731fdc6dc4f47885a233a7a2ce6d119d3d0e44d841118da12c27a0c85f0b16219a79fc8151bb1294e5318a529e7b012409c4f3b89c61d9a79cca6f149f2a0c5274f3789a6132279ac4dd0e813cce0d583ec98db230c63688c492a3254403c4f3185920a9a797c6bb11d53cb617582e906d5253602c8a2b12993cae35285f094c329845318a329e5309cc50a4925924a0022793c2df05ba0daa792c2c5054d395e2cd8e569e4707b40f583ea9cef21a443887151ced3c866ed8f1f9cda20f278ec6650dcd3c6e34e83649e33333c7054f17858a0faa114c2290e993c562d787069e2721ac3024f1189a61ce2787c4f10c053c3636288ee9e13138c7844f0b833e05e40ea4f098b36148a783c79f1119285e5398a170be5290641d89c393862902522ca930ffa1dbc5224f05922e16d44324f0384222562780c27314b9269e26e87388fd71f7c4d347e98fd201ac3f54e4f816e393a4f9ca7b13e53bfe3fe874c9dfb08f41c04a4594e6) (ReplayFast.packedGroup 6 0x4e409a81a103ad420629390810a5544b61998a36a257088c4ff51298112209a893c8730c623b4a892c7d10039448e2c78660a2430cd44f6511f81c20db44e389851c1544763128a6283b307640e986fb034623aa88dc69d1ed1446621388c5119221b41698358a22f185c85e5115877e444e068835aa22317d4887c8470e9d443626185870a05442e27384e918694426213842900d9324646188c1084e10a464849a39186230439d818b1345441e20c841b1dd201b42b388c0a20b3bbc33c88c51182106420d856700d9440e0ab8660a20316d429450ff8972140a87ec4e30a4d43ee1f682c707e543e61fd8adc853b0b8c0ef829ca1ef39ac1f882f91e6143d6108873a88070c4c3c08842837b100c0de848ea1e70db4173843912a1431e6bb8e6d1df5127634188c1118a0b54863806d0ac61c14387849d21e306940e950c78306061c86350ef874e0e9458350ed913e119c1f544cd8a961332875cb3f0026004451250e988de0402873c3a7070143964e1883ca1c71b3440f88eea1c3069c07f50df833630ca173c36d05ce0dba6a0c5e10bc6062c6a04c899f2e322286ec4db2141436e0098015007925ee354897a8247137c60b85e710e604bc0918382a1b300ac01785e698ff16b463f50d78f062ff270ec4e11c3943563528bcaa1a716d442e50d18b2e20b2867c90b118943363bd8b7ea19724547d750c9922a32c2863c9070d06179c3878517111543162dd86730bc1430e34488c49a8f18dc6a350bb941a1682402c097012a210a223c447100a233a698c7e51a6124ce49990baa18300ac01786830bcd24ce04d809f12661c3a85fc683217b16e42f050bb8136027c38650b9807200d42fa4ce18c3e338285bc5b9182d42d631590b38ce616ec60b4c398c3e30e2858c78b1121417e1cc905ea0df0cf483750af8732070c24650ad843a1d32855c30f21531f1441e496192c202fa853c43520b13f063c38fc0995f18c43ce84df195e1cf2852c9411291428e26f90a18b7218642ef509f90de1cfa84ec5bb2005426e2dd86790bc142662dd8679182d425e30c85e0a12b18f440150938b7216ec7d150918f462242847c0971f314236330865d1ffa177a845c7911aad3f2e548898f13223f2a844c63d1d31397607a86291cb9421e3128c38a10b262c5165083886a2342840c5870b6d41fe7fe8660a0fb18c460b5013920a404a83bd0770cb141ee33581410c91418e3889062a0f3201c5ff50778356198283acec90cc1154637585510dcd41ce122876aa0e3035408d506f847e0e02836c3d720d7263c4f1506982f602ac0b0906789761564044853ea0cb1fdc5ee50638f0e355a830c449088e30ca82fc43520b541763198c16a0b70fec82cc1c30911415e3078bd4a0ab137c69350538b72178a828c1850271413e0cc81930239413600989fea097004c5105041973641045b650498b461baa823ca89208b28d437350438f32349a820c6910d3a3f8c5e8503f901a254281ec61b0c6a2d82011c0230042000408d503b89be1d0281cc4df0bc540de05285f2a06b13642ef503383261b9a356c6ad09ae25ea212c8990cf2230446285bb084a3682818c899118a230c3f38c4ea05f1c4439d502d8f1a355a815c7f717d134564e08a9106da234406a8d14a05318f46a35027978a10bc5cf502581ea341e3138d06a047201c5fe502184861404802501f8fee300a80ec091012a09a2174c2e105d2098280dc6270c0940663128e2aa02f2af44d6900ea02b1ff45de501386ca2efa808c7f717e5403e3fb8bbea01b226433f8d0ca01718942955009907a20ec1848f98a00f06942565005802a004401f500389be1792800c7110f061cea7ffc7d30b3e20ea7fccec90bc910962128cf918d6159c3308ff90bc9368644c88c51b4223027fec58f1d913fee7f783d69ddf226433c88c511820b542dd8ec31dde3fdc0c3806d18d619847fcc0ab1ed53fde2dd86791feb18c42f04ff38f0e349a7f8c7f718753fbe4c48a989fdb2f9c3fe8be89fd718946a34fe98d2203546434fe799a220aa7f2cb45161a312a7f1c5b90c3a3f8607a86049fbf088410e8c349fbb06bc36b4fdb8626121a7ecc0f507053f5e1898ae49fab088c6e84fd3919a0d947e8c80717f53f3e51a86e29f9b273c5118fcb9af20f527e4c93b15313f1e222836c9f8b2a444664fc38b7a3cda7e0c7110bd93efe224844718953ef643883829f771e2c4464fad83f60fdc18682971f593ee61d9888e9f6f051c6234faf8c6a3eba7dac09701261baa7d9ccf9118501561d980549f632f945e5869317b12cee59d80150022004c4ef4add86262b727d7c3c5111d37e64c58c7d1bf13eb63e582be9f570cf41244fa998d613242b3856511813e9e01c857709da00244fd4a01925228026a6ca75044635327d1cfa31f4a2f5c3528bc89f4b1a5c34e8bc69f472fbc5ea869317c533fe67f8bea9f432fac3348bde9f3f1b3436780149f3b16242c985289f372ddc3be8bbe9f33167c2ce8c4a8a2b145428d88609f2f034c20f835a9f2b03842fb4f939f262dcc1cf8b5a9f270e5c1ca8b589f231f1c5ca4f8f8356058a7c6c1a503a93e2e3f5806d1f13138439f4f8785f60bfc0f94f8584821daa7c1c87b17e93e063c687629eff1dfc4494f7d810202143694f7b808200f43034f79835e040a7bbc1c30dd1)) (q (ReplayFast.packedGroup 6 0x427e4f2835f07ea15d482c8abc9e7f15d455e8ab5001e0034005842d085e3cfc4f64f8f8c4a0192769c029005600b4556c41706bd01962ba8abd156a00a4015800f001a002c0168aad085e27b4769835f082e0192769c00f001a002c5569177192f002c007800d156a15d455e842f13da10ec570889f11f63e3a556cb030aea2af4014802b001e0034005802d155a38c44f28c9715b20d741af83bd077e0fd44ff8a1b0912121c18981c315aa2b244888da4992f00a4017802b001e0034005802d06be21dc43c8a2b159a436476988bf213d2ab655a800f001a002c1b6836b192e288455a8029005e00ac007800d001600b41ae9155155a0eec4ff822315a221e4566912b1a4d455655a800f001a002c070915514c5325e55a836b042e0db406a80290056003c006800b005a0d741de83bf13fe286c11180e115a2325c5315179920a3332860c00f001a002c86051779442430643b90c09c1306ac70451758c3a414a7c7c575157a2ad40148061001e0034005842d085e23ac47489ed0d7e1b0435a8f8ea2e7226c463517183420412761c79311212c3e007800d00163b0c5874f8f9f1e023417d83f280cb0184017802b00ca178c86c85bb0d1d45be48987a3112944b6017802d0eda1de4896444d889a03741b6516d805e00b43cd8740a2cb19e48afc5bb0bc9456e34b88d10c9210b409d83eca2b324bc4ec4c3d921a30f28aac5b91da53b0e2dd8ec2a2a712d429b515193920dba8a5c86b11cd40ce34f9032a263039c2f94575801e003400585751b1a2882202c92f13b2101269ac76d005e00b43bd87751a6944b66938ad0a25318cc0994575805200ac0168574a24f021c8944d8d801e003400588771b1a28aa860d0c114553c7643c8a209dbf115c20883ea9b1b00a4015802d185710841af4b0380520e2c7b1457587720d721bac40b07d5007e5538a9f003e07040dd8f98838b1a444774029801e0034005912d001e0034005837522a629b4620857506da2aa4436916d038a00a452c80d510e62c0c531860b1a7230ac5704d3991ee34e2615c1c5001e0034005837522a629b4620857506da03544398b0314c6182c8a5801d18561ff48a84c2b86ea454c53685751972233a581c00d001e002c0148a5922da10841ba915314da31042ba836d01c2457c5564029805245920b8c48d02e2121a4c6c8f51d2500a6581847d001e0034005837522a629b4620857506da03541b581c5229600744398a9f003e26340148c2b211e039c06e8a6320362ab2615c575001e0034005837522a629e449d81c109120fe48904029842e018c014802d05b2087c115832f15623634568498d86ea454c53b8a3513192c0e2ba800f001a002c1ba915314f224ec8a5801d062245c4243498da2b245b4439802f0056003c006800b1da6179433c866513be1bb437181c30d2645522bac57515c20714436842d185623aa2bac00f001a002c2229120838b003c006800b06ea454c5368cb92296007434881c506ca2b820e2c375001e0034005914b003a21c4017802d038a1ef439f87bf15990dd68b6800f001a002c1c5915b14b2108458141c5801e0034005916d1dbe452c00e886d154e2a7c00f915314ea29b453c8e8f188224ec6158f1d085a23941b68375157a44c4796883d108a1234243857503220fd40b8917112a22314847898d0cca449c0e2513191ca0dd455e800f001a002c8a98a6d188210b41b5821722da452c00e886d005200b4182831315620a148b78665226145be014802d001e0034005915314da3104216836b042e0c148a5801d06262ac4142836d224e458e1dd8aaca24f1a4476f800f001a002c8938a2122b203844498a630d762b221bad16d08420dd45814f1d9856003c006800b22a629dc51a8a751d1e1a448b68edf2296007443688e90fe620f441d830522c62b248ac917322de29642109175118a06d478e516f801e0034005915314da3104793914b003a0c448b75175a2ea45b28b9d16d001e00340059173036a070452c9175884212b28b9c87322b23b0c3735171801e003400583f7224145be8ac800f001a002c8a98a77146a1a448a5801d153e007c84781bb22de1b9a796c30b1e5a20f28b7c8731d8545b6007800d0016449c8b08a20a2d71ad44755169921e23128b3c23908b20e1a8b2cac922c7003c006800b224e2884439802f005617943419160a257003c006800b0f0e1e848958a0a9dbf003c006800b229600748938a2110e21db43bd8edea2ab2ab430e8a629857003c006800b224e28844398871005e00ac016887710f228ac6158acca2a721cc017802b22aa454a8b0c8771455457e1db8b02a2bb28dc21a833b13d9456e007800d0016449c5108391225945664399157805e00ac8aac60d0bc53b0e3328ec2a297003c006800b224e2884438802f005a21dc43c8a2b159a1f6c39f437590da003c006800b11ce23a434881b1085a0dd422f8ab5076e023450d86cd22962b028a9c00f001a002c8938a2110e2220c43c876d1dbf3b7c566515189f22b428a7c6bf18c5453640e881b0119452e007800d0016449c51080e1072e0db44e389851e91452648a8c4ca28f035464b514590e21d8c8a1c7671032091a8a0c3c7111d44fe1898260a27b244489dc7a3226d44e648a91378c6e222a89ac31315d544ce48a8637189944c61a288c4a25f) (ReplayFast.packedGroup 6 0x2c24a801d0842020c04289b704f20e2c1dc83b5076e0e84510832d143628dc16788c9118621a444b889b143e20a44f6844515fe1a0c5058a250c2a29ea13cc00b136e1254210808313aa09e468c886d11860b3c2b4832d00da1fb40c4821106c1346600589d506b20b2c7744279801626dc24a84210106231488c886d065a0d6413c8d1904222a3e7048a20936f002c2108081007e00f40418a8f1f1e231443689b71d453e3e005803f007a3f9c7c78ff386660e127c7c00b08423f9c25889d51f1e2a3c24a808101063a8c4618d310ad21fb4169836101a23fca7f3c00b084227547c78a8f0102020c1dc83a114423a8c72f88c29f1f002c54784210102020c4ea8067092e12c41d08ea31dd22682751c8971d45125e2108497030a06044628f6390da0d6a547c495003a108425484ad07160ee41da83b7074228844ff8a1b146e1e045478185201a073c0bc88c513be289453588970c2a27b450f88830d2e3f9a547c00b084202044ea81d51cbe1a0c4644495801610840408083121a2a3c24a83b707423e3c03387e311923d8c2568ff38d0607527c7c00b151e0e841da8495121a1084040808313aa3e3c46488c5135a1f6c43688971136085423d835f030212b27c7c00b13aa3ba27b1cde511863a8e44d847a894b06140ea449580162a3c1dc8a2113aa29cc48684210102125419384a51d46226c53589a11ea705fc0b14ea3801602044ea81691ea626b475180d303193d4e00589d51ec52a3e00589d5121a1084040803f007a020c5478329064e3d4c7b1cee911913d4e00589ad0fb608547a98359031221b44624a8f801624342108a8f095212c47b18c6d135a21b40c0835a9ec73794461886d070a11ea74dc3b51d353cfe2b990de9da73b4c005833513da0ccc51b844510e621c475188cb01060214214887914061f6c069801d105217842f28aff0c1a1cdc5058a7b07160d82769c00b13aa397a751c00b13aa1a3472fcd311c1321e45014de18fe61ff457f8a0a9b1b0d6c1af83bd042934d63068b1310e63dea623c69d0dc530fe47a8de0961f16bc2b542e984420ba43a641f983f607e46234b0381c20462570c6371c552b663bf888295ab069c0804ad18d4a0d92566c63122f11a9e34985f08053037c0144065828a10cc0ce40298d4e17ca00fc30d03f60982007ce8f1df500364038cfc8017002c007800d0052007c5668065074e3c72564c0fd07112b165238c4895830684257493781aa24da55ec6a50be52ad62338dd8954f18b447d888e953f1a944684575912e23cc47541938d2617ca014c0291ec502362c8853e80c70df4305406191de212c475402d83a61c32015c2fd0491007e00f8ad900ca00a4015802d074e0d72017c27313c5007e00f8ad1005a00bc7f9401f801e0034005857513fe2c0c8968029005600b46c68abd00c20074189806314ea29e47478a47127602343fa87c30f8a210c3a5874d0ae2088400f83f506bd007e5538a9f091e121c00f8193187d0236007800d001615d44ff912d1606018c53a8e8f1b1a2af4030801d06262aa2031c02f0056003c006800b11061834860905316250186007800d001600bc01680610e7e1f6c8b0406190de455c6c68abd0e86003c006800b0aea27fc581912d00ca00a4015802d110629b453c8cb912760d741af83a514360184570880719fa2b12030c00f001a002c5818061156a23cc8b0406187ea2af4032806300c210b4233846d08de1224215808d0386453c5644ab590d20194014800d11d223ac8a6881d035e09241c44ab1920211744744aa98fea20f22bac065005200ac01683a306b901960148aa90056003c006800b005a2b04510857515aa34d4566835f00ca2ac48b6874722c10196007800b001a38245058d35159a2c3c55a8ac1144201943068b03225a220c5368c4118a1382669a8acd0aea2b54017802d208534d6007800d00162b0478e4c978c66397a4ddc1b3137515d664b8ac9001e00340058ac1144215d455e8b0f156a01943068b03005200ac0168d3506ba0d7c44183f514da29e4620893b06da121c1898ab10776286c070861f14c5325e007800d00162b045108575157a2c3c032860d160600a4015802d1a6a0d741af888307ea29e449d848709120c4c0e1916315612c3e007800d00162b045108575157a2ad42178ac593da3b4c8b04ac180ca18345818575157a2ad4014802b001e0034005802d06ba0d7c1de83bf11120fd44ff8a1b158200741898ac5085a10bc21d8c9713da2b845648ed3113e070c51588eb091e2c3c348904513d12b16007800d0016019488e8575157a003c006800b005200ac016835d077a27fc560801d06260efc50d835f07ea2c0c55a80e1158a0db2560ce0915c2003c005800d00ca447456080650d3a3cfa560c575157a2ad421d800f00160034014802b005a0d741df8a1b06be0fd4032860d16061d145498a99090624ec24481c3159218847058ac09c130194014802b005a0d744448575157a2ad4031800f001a002c751842d085e27b444f8dd91daa23ac704914c9d47003c005800d00ca44740328f3f001e002c0068ea314162ad4014802b005a0d741de89ff04462c0c1df8a1b01c20dc4718909e9d4701947518f3f8c6e2b22751cab516060194014802b005a0d747c78ac1001e002c00683bf143603844448f3f1d46))) (q (q (ReplayFast.packedGroup 6 0xe2c5a98e1516661084258890d16961ff449184df1c2146063a1809f013201fc3b6917c9b3f1a7459f809b0d22027c6cf8706a2ff03442f0517d8a5243fc2954ce388a20e84033917b02f606041f484a705de338c1ac517b87420d6a8bbc3b1111945b620b9163866a0faa8aec7bf0f69455e5c58fd51765455654c893b090d453e1c2802b07052bae2178aeb20d741ac1ea512b86ba0d640c3912aa29b0cd41ac914588261054018512d866e1c541ae83590e761cf40c3856722570b54018512386820d0c51b51218f2633b288ecc930e9544661de83bf009544360258524a213261c54b51058b724412883c7150e7d441630d85dea1bf15a40c58030a1b70cd488950d989f232b481687691eb203bc38c803e8d13427c44d868904fa26b4860c4191185427e44d88c51182106c4d650538f8614bc3da50458b6a18ac382504389e61d9a818c46111d5408647b8897201b2084802c45f11d13fce59580130022005451b4fb38e261c5451b4f999d1a32b40d780fe804f009c01287229f1f1d943b184f3048601027c5c0cb01a6058a7bec5bb224635c27bdc0b31ebd286e5918013002a004450d4f6190e60e041c281ad02013c76295910d0a4d3ba64758f5f07113b4e72f836b06da088c0708b689cbf31445e64c918622312a005c00b1921378600591049b43002c8834c89801632226c7c00b221135be00590da9a63002c69849a38016268a6a0c00b1a811276005849c9a6f002c6d04d35801640c268cc00b2041342e0059004884b002c2124cf980163e2a041c00b0105320e0058f608103002c040403d801600f2042c00b010900fe005803e98eb002c7bd40418016010257fc00b15fd31b60058c6c989f002c77447eb80161faa13ec00b04f92a0e0058d6e94e7002c69b49ad801626b24fcc00b13f128960058d0a917f002c541485b801633e224ac00b14e50f860058c4e8323002c63a406d8016320a018c00b00d9003e007863114420f84704400f80160f84501800f00621ef44368873008200ec4ea85df0ace216c4d6801d0322231424a85291e3a002c4398f7b14c621c448488f1120e1ea452c8a1f144a27fc6f0869d218e448242dc873001e034c2f0449580160f845018031010a21542db89071e390f86005800f00622754698887309be0d9e06985e4868b1a94466419185aa21cc3f684db069a1792007c00b0062275477487e714063c740058683144a00c445c886d13aa22fc6b7801d0cf200f40208cab1efa277c53186931dd21f9c50187bd01060214318888b1c561ea4505882713fe1fd475c8a1f06ca09e454a800f14b100c6005803d008200c46558a628063002c1f08a21068a007442d8d190d0628941b3849514ee28d453681c71972021434585b70cf2277c4ea8ee9055a199401e8041007600c44e689b50bd21a4c7be81930dce1b8c0da81911fce44a450d81c3037e382c52c8f99146e0cec67489ed088e287a1f0c3e11a6a298a1f0c00b10e60f8269ac00b1a321a34040868313aa1a2c69a81d714b2289404283450b6e19e44ef8665003a21b401e804100761a4c7f386310a521ea44ff83130266286c0e1861107321b9c51c893b091e42bc1fa8e5f118623c450f4d35801621b44848fb29a3321b44638d1910e618c41a685e09a3321b4463887314420d342f2887909be280a650c2cd065d216e0058871007e01043b687751da50f8630d8f7a868b002c4368081007a010404289d513f2346452c8a251a6a23044638de3120a0fd450f8a211cbe0d141f086d91942286c1ce81c31b1e12221f0c86d10e619741f0834b82fa05821a2c00b13aa21b44fc8a59143e397c1b38a25007e0104041803b13be1a5c4688a931b3612543b6833310b60d2c1a2828b228a280c3b88a0a9cbf10ec8ae4d35801627540418d3510b6280a69ac00b13aa3ba443684271ade241478e485b80160cd443688710fb634d4774868d084e084c6418d6f10b60aac16b4d35801621b443988c722120d3427085e49a3321b44dbc6831216230224ac88310ee28ac13c833314b20e4451b4367801634d213cc00b007e00f44db8ff3001626dc13c88f7143e2424510890f144a125400e8421010200f40208083010a28dc68c89ed08f611147c78e5f118e20a43fb8c3b1526120c716867913be1b5c34b836710de21c4305835b14c63d240688a1a86cf28dc50f8a2106ce0d6c2e9887486cf002c512803f007a0104439860b0ed6298c5898a0b032629ec3ba83669fcf17742ec85229bc3002c6f04ed38ece282a72fc9b704f223dc50f8909144210847698e5f06b13e3e0058a1f144a0074040803f007a0104041808510d221ac44c89df0dae20a434b860b0ed60d945318b1314161dd453d8a93090638b40c9836786ce374272fc00b136e09e447b8a1f1212288424a84210106275476982d306b621e450182111a620cb40c084a69a33002c4db82791212288421089d5066a226c4ac835b1a32231c87b817b1cbd3466005889b066a02044ea81890cf2058c1f882c51dd126de0058279121e289447b8a1f1212288424a801d0842020c1c583b5076e0e8424c89ff143628dc3c08615110629b465c8ff113da0cd44db889b07d63cc446349b780160cd4535808113aa22bc4db817f02c60fac62782c506bd26de0058081031219e44ef81630d2e29ac41589ec84f3) (ReplayFast.packedGroup 6 0x29e418981c31276123c1fa88c71192225c48e51a180f62d0c26f8df721422cdc4998b3f00fe46345a58f1b16ae225c43a8b1f0b7a2754105873d0eda1e843c38883164e2d1c53a83131d1e467e3de8aa8a33b25c44bc811d126e0992458c8b11235466e1a08874a33316e443a51979e362cda654cca91105465603d8b43041603442f285bf0b7a27528c9c88307160e6c1cf839516662c8c59584210666444a8c8c33b08ce0e028c7c33301ea0e941c2518d80f62d0c3ed918b9cc62d4a8c4c1e30e79461e1fd9134a2b30ecc84a515189b2179285ec0d107760d7279ec2111dbb0ed41ac4ebf913e21d2731ceb71cc53aee3c387649d6f01ec73f8b429cf745445254e65878e01da71ec60f032538e60f282149c6b105c4634407a2b2101a02dc933167e1834307805b166e034485e4e2981a20d7a4cdc5c1133530a611a8380824b0eec31980d11e7901ee03d8e65164501ee0928b570e3a30a443d887916a62d3c75f8dd3166601ec5a58edd1d6d2cbe22b88e8811f1e8c771407b92662cfc0e1812516ae225c38e8ebf11e223044628e2907ea1ef403e807b082e2cbc4938b2b011e10bc47484890fe6279c7478efb164e34061de8d009c5323c41c5888d08422ccc1cc8e349ba7225c47b89a09b970fd44b44d5b88ba3542614c12516ae21e45a786310f2230a44454c6f902a31ba092c1251b9530964038c3a8923189c71441259d76356c59986311ba62d1c71e8b4b10f61ff45a98909184a32c459584911a463b3c882888f024a14246554491968e18c44998b3f166e124434e8e391c5e235271ec9131c863ada6e9cd5b1666362e1dc8aee9ab7372c6c58b371ba6356a6c5c5e91b96356c6c58dad1c7939967328dca9c7b2d1c75b8e7a9ba738f46e94ea78aaa154c3764d5b9b96362c6ad8dad874e2bba6adcd8b1b5a356c5a3876f1d6e2d2a6adc76d013a02647538b4f0efe1dc45938b470746356a753c76d1baf0e9c6784dad9b9636b421a8b2f085a362c6eb85b9230d383634b88cc9baf362c19d807f1c1a21d444d8dd69c1b0cec03d886b0b7616fc2de8e0d13aa0fcc0f5838107120ecc0804dad9b1624cc59f871d00f636b45a38879169e3a9c59b869d11aa2a4c716874d042e399431883a71946346c57b81009d4f21e45a78dad168e362c4678a931c5a1d3410b85b91d4e461e03f8dfd1bad3a9e23e88cb00fa01ec23b8e458666439a6fec89b1d6136b66c58dad164e37f46e54dad9b5a375a703c1e3042936b638e8d8b049a21e45a788cb066611f403e807b00ba381c44d8477074e0e04121821506b236b4458888e9c0f1c746c588cf10f22d3c1998a951d1e3afc03f88751c0e2cbc20b88c5118e24143de8efb1695381e6c5807b00fa232c23e83cb08ee21e45a78e650b72381a6c5cb2b1d4e2c9c6c59183168e39146e551858faa25128c1c38d0ee6088c3a68a4b13923602722cdd71b162cac7538b27071a10ec4998b3f1cca233c5918a931532070c718893b18a6123459b83130c3645e45a54a17942e2a4a6c5c807168e375c3f98dcb1c8a362a8b1c8a122c53d163fb8f451df5460634b87449d4f015c6e54e67945a1baa499ce67169e24cc7534e679266399a88ec1990be53eae3c08b269d4b0e441b84c918616324274dc3831f560e1a713c45d11d538563c2888c8d5f037c35785f29c0317240af88a10cb93616105835e8b0310fc0ce45738ae6160441d4d7f8fee33f2499c933120e2d3c47a8d7e985b10ec62947898f1230b26c1c313091d24ce31589329aff2d5c43c8b431afe338459b4d7f8c56367a65bc4c50a0504c6062813085730ae4243472b91ea231213bc3f5090d027e1c48277070501fe03f872b1c4d01fe6c18b5310de1c4c38a89d5019601fc3938df70bc901fe6c28cb70e562d3c3888b471b062d4c6bf807f16961fd44418a75148e1d2c271809e9b0b1cac5a787151b062d4c437860d00b638542ef4cb78e562d3c38a871313aa032c3888871071632dc1ae8b230422361204fc09f0132137c292407f813e027403e807f0fb6218443388f3105935fe3888b471b062d4c3958b4f013e027403e807f0eea2d2c6bf87db2165360e3958e6280b7016c71f860f1d4932de04e809b013201f41c5813101da2cac125839507222c9c74d8b3298ef08443d0828e8fe3283c2d1472b8c623aec43785e118ee1fc45a18b471c02388c3958b57185323c46eb472b8e562d2c3fa87f116861efc3b78ebb1c02027c04c8d8310f60d945a98a93152a24247168e8f166632dc77d84e318511fc64378ebb20f91cae4378ebb0bbe380404f809d00fa01fc47c87f116861c44393872b21651fc64378ebb0bc21fc463bc0cb18ed1fc602f871d0f46380447c8905013e027403e805d00fe1fc4859c82d10c1384636b86049b0721bc04f809b00fe017c3488e110e0e2cdc59f86031b06131429f4d8390de21a46c14e8b82be1982700c88b1c02222c3ce8b431bae20bc4458ebb10d2017402f88c10e4a1fb2726ca151c15385626c89d50b7e032c2f0909b00b5367e6cf8e4c9c23027c04d86910d3a1c1c59f4d9f9b3e2d1c3c38e8a9b3f17a48c08d9f14da39343a185e909221e6426f8b4b1c221ff488e4d9f919617a404f809b00f601fc6cf860f167e21e45a190b30db6016c3834d9f9b3e17a48c0809d013621e44418b4310ee)) (q (ReplayFast.packedGroup 6 0x437a88cc05b223144ae02d912aa29b016c8a6510d80b64432344c05b0d11427e02d909ea25b016c8964d3980b634e2005c05b0015378602d8de09b43016c6d04c8980b632226c7c05b1b1d34c602d8d309347016c4d14d4180b6350224ec05b093934de02d8d369a6b016c69a501780b6405a777c05b1ddd346602d8d18884b016c2124cf980b633e2009c05b0025004602d8010802b016c00a4f9f80b63e7a627c05b189d1fae02d87ea84fb016c13e474780b61d1a762c05b1d892a0e02d8a8294e7016c53949ad80b626b24fcc05b13f1289602d8a24917f016c45f485b80b6216a24ac05b09290f8602d83e09917016c645419180b60642036c05b00d9012e02d804a98f7016c63d403180b600c27a9c3f107d606a47a951df89ee1da28eec05b00be004400a801300821da28edc05b0cf619dc01851d990e616f42df835d040600f28ebc0d10306061488988730bc147561ce86131105474e1d291b381a246ca8e8c89711322f8a8cbc5b90676227c68186bb0c2e03ec07e88ef0c0616546b7919705f60fcc0be8162a39f1c6438b8a20a39b1c4c38a8a20a397016c6c788c323930b4c1af504b80b600548254ecd80b61b243658ecca38f016c8e386cf0d9a00428e3c05b0d9e1b340098f9f144147164748c2d0711470e02d8c4f0fdd470643785670ad217928dfc05b042243d439e8567225546f6603843b177d46ee5c9822317cd46e621d836ca36f370462e836c9cc71aec79788e7060211c473181a30c12143c38651b58b8a03fa8a2c05b228946ce02d911306ba32248d8c2d1235f062c21551ad85aa0b4c1b051ab8e2e1c644ff504d80b600548264c7780b60e143b38c770ec946a62c8899b8b82198c4cd8659234305fc7204d939b26467e05480fea32f227c23483eb05f623ba799c1b11e65465643887671eb2464e17f8246a31b016c34086850061462e18990af16de0efc3be848707ea2d4458c8adb0446462c86d8bb0a3173664243817106d60fdc4e28e8f148e1d3c3a6857f1002423c61988450fa6251a8b6c6770cc1459e21d88d4a2372f2c3498892a217016c0098011002a27b2876c05b09be305c39c873d19ba15a41698030845f094c16e822e99871e5466150e181f60e2285fc01902013f9641088ee9c83069c7204fdf8302074a7e1c7830ec93eae27a86029f4f206c473427f80b609fc0254373888a0dca7c2ce8f1079354611c8d509eff06ec8474f5185221eda79fc6210c053b7e12287649dab164c03d4eb7900e460a731c1ad08e1390605781609c7f016c4758c7711cd38761c7842f20b535be02d80111add383e41388ee9bef1d2c3b9876f170537162ad853e9b3f16142ab85b69b1308e41c04d0b87620fcc0f58248996b0c044134ca780b6004c00a8011145531de0d68c7a985b0bfc02f4b5781fa181202fc05b00bd2d4e23e911a96970e6c5a54b1b871e30b2449c6151125284e19f8b1a904b016c0bd80309047208c045882483f318445094025804a07e25a7c03922152d2e30a8f7e968f00dc7ef41238c66048a5a1cacf1fc9224e1ce8892967f1f7470e4b37896e3e9a599c89f1dbd2cae04b8f3e964f1c647c24b23913e3b5257fc89b22d92b561d49166899b185c85f44b5896a13324eac33b21d924ce3898fc2892302bc87041318a4e161c295409d80b6004c00880151415026e02d80130022005452c4099996a01f203fc0af15a901f602d8011002a004c57f407b80b6362202fc0131a1501762088f5080b72d1c75b8b4f013a2c9c02d839b1665016e75b8b4f168e0274593839f16460e2c03d8b430922016c1058dc480b7017475b8b4f168e0274593839516560ccc1c5807b168601f44ea84d300b61e1c124805f1c822d5a02fceb7169e02745938491166e2d1c1cf8b230c66367a02dc07b168601fc02d873880bb3adc5a78b47013a2c9c1cf8b23072a2cac1c5809b013203b4098405b96a63adc5a7809d164e124459b8b4700b601ec5a18933167e017402f918d0e6e2d2c3f78e631c1e464c5ab8a6d19723c6a5a9ceb7169e2d1c04e8b27072a2cac199838b00f62d0c03f805d00be0d6439d8421231a1fba04ecb47071601ec5a1809d013231da248ceb7169e2d1c1ca839f165612445914b4796a62d1c5998ca723152d4e5a38b3316a62d3c3b6805b110629b465c8e3f1bee462a73fc3a11c8311741c04e3f80f62d0c4998b3f0f322d2c5ab8e3f232d2d4e5a7807b16862d4c5ab84df12662cfc71f8b370d3a016c03d8b4300fe1ce4731918d110639045a54b53968e2ccc03d8b4300fe017402f8b530e7246343f78df79bee374a71fc5e91c7e01ec8518b42997b11141b54b4780f62d0c73f805b168e2a4c6cd8cbd00f62d0c44184df1cc701ec5a1807f0e721cf48c682111f562d2a65ec07b16861db43ce8883169d2d4e03d84df16852d1e75b805b00f62d0c03f8e6316a62d1c26f91951bee1cf4439834f0bc92d1e75b8b4f23422cac02d807b168601fc3b687a10f321e1c4418b2716962d1c53a831304463a3c6698261233e07d465e51a7900e235202dc07b1686016c73fce7f169d46961df8f4ea34301ec5a191a10c1a016c5a791a3874e200a02dc933167e185402d8b22a3430ccc75b918b232b01ec5a184df12662cfc5a7847d00fe37dc8d087390e7e1db43d08799232a220c5938b4b1646) (ReplayFast.packedGroup 6 0x4a9e8fb8c16a54b3f7c38352a390f6280a950c1ad034e0fca94fc7990bd9315e2e48c56888311042218c32a18708441da8360917f243c86188bea53b0884405874ca4af004c92b529b863e4a6622c84aea52f12a425683ab03a94a5621387e311852ab619a8aaca0eb16ec7be90749ff319e42dd8d35118234c40be81871efa3fe433044cf899e14942ab84c8a52700c490c921ca5231db4876528f8aca4862946c6930c1e17c2945c62b24dd4a2643a833706720102943c87106b94a162e280f90c15497619c833724b94a0e8fb92818c3a45fa93fc61d24f603442f08565189e363c93ec20d06c1277647688ef112e247a227c07913ba113a93dc0d122e93dfe7bf848ca4f32e543df8b989f6f05047db4fdb87363f6a93bc2fd048d49d67468cad0d9e1b346b750d98f1a4362939c89711e63bfa8f7c71123dd49c63df8bcaa4df1c443c390eca45b06ac19d83f31e660b1c15350e18d9e1b348708245245a21c419e925d0ed548b61228389245a180459350e1867e004412290e09e5f03d43118f130c123cbc473846f18f549b617b8388a4d713442ef4fab8c323eaa934c46d08de0052933c239070d049e2f281270bbd499637c86f30bbd498e35f898ca3bf207c8ef525d89fe0102916cac907124384916923b24ba00f2564c46f15911e263888788a4c303f422d8388a4a3140422d845924a1497e51a86eaa4bb13fc3b5525b88a20fb292cccad240b03ec91d50cf9182481486752578022005450f525581f61714305525388b601ec19983a108b235bc1c2525180264922927c86510ba0b3c1954995932a25227cfc6cf01fa11bc0438ef30ec23e7c30585c50101493640a890111d93d467a883eaa4970ccc1d18efca49313fc28080110081491e0c181d294c70054008801314c5491619983a324353e163e08f849a33091468c860aa487206c616524187f2423a91fc93f008d3c3644e8f0ca44b18543c0922524150cbe6b7846d01f630b411f88ef007a21ac787428d851a0a2c165832e9b130ccc1d18d88a47b00c427085dea4771c6438b803ca4730b2c1965237848a11b47f288690ec948d644b8e52a46718bc8c685e0a463082c1ae522f88da0e02916c81f104235ba915c91f11cd48a6109912b0e7d3e7e7cf85c30c15489e27a8608a44b3644441522388ce227c4774a0994121ba2910c2f1065940fe407903ea43f2c8c474881b1add4876066835aa43708f41c25219883e107401852179d9e44140c392158ace00c2909c9131c8548461d983b10095483e30d8e848e571a0c44b872aa41b1ea431883b1112143c61d18333225540f681e8b5f07222d6a81ec39d072e2e327e5cbd116da2f7c5e08baf17362fac217869303f13d8638790f10e093bfe54192051d39023e318808e9d3b230c460868b1b1d39c644d8874999b0b1c1544205840a1cf2644c5b90b7647dc5e885bf0b7a298c439886f119632242168435088a2ed45c78d4f075a0e047d1821703c608d41218b79179a33347388e7d900e3a746e84e718eda1dcc39d8bca999b16e42df85bd14c632242228b8f085a21cc21a8bb523ee2f441d6838104862f3410b85bb1196353c7d18bc9178e2cd457e8abf0f7a201c4668a93152238b44c88a4f1b5e41ec3da87b70aee14bc14b8fbe991316e42dd8eff1ce22f4c6448bb507f63d8473e91f717a2233c3fb8bcf122233346608bcc9dff21bc2dc8e7117a632245da8e7d23ee2f442df85bd14c621cc548898f152638b471883fb10f60f545e58291041607cc10b8fcb112234b43b687971dfe2f327e5c38b074e36045c74f6191962f1c59a8afd157e2f247d186691f96234273ec8cb0b7247dc5e885bb178e1834316903d17923e8c0e186691cfa2342738c5b923ee2f443188e710b7232245da88cb0b7647dc5e8888f120e3e8c4688a93153228f449d85b923ee2f444478905179e22443b685bf0b7a298c2dd8bc710e63d845b0911501a222f41ae85e703ea082c2658bcb24071efc3914f61911e241c5e48905179e21cc0839203171e3d8411a8b7924170c4c8575203871e480c8538b7907ea482610183589ce316e46448bb523ee2f442dd8bc707160efc1d383bd16c22e3c5bc8e7124062f2448383bf10d61272903c8c5118248163f08d8ea40746045498a991c6224ec72f90af22f20c4c5e74e71871616e48fb8bd10b762f1c43585cb0c5a22244628bc907ea429c7e49180991316e48fb8bd1191244cc5e44c898b7216ec5e391f717a216fc2de8a6310e61a5c4688a9104e639c45e983b919120d64105920190f62f2a644c5b923ee2f441dc8873191139c62dc91f717a20ee42dc91f717a224247384c8987ea32242dc85bb178e16fc2de8a6310de19a4455887b0f7a2f2c27091ff84161cfa77fceff179d47de2dc91f710ee2f4a8fec683187d47ee4398207084e0d7a8fcc82111d147de2dc85bf0b7a298c43c8bcb041647a68fb8427085247a28fbc87310d60d7c8f985d31a62231a42cc8590e1147d61f881a902c547ce43980d306bd47c6207840d006147be3c380988837106c20c8030a3db2314460841b1a6147ae2978c4aa3d321bc0188f899a623e228f3c3591caa0d7a344c90b0d114796228838085730af415c51e3871a086c6c051e182c600c40d4841905460faa86fd0df16fe1de45f850df8ee21dfc5c0405b80b6))))) (q (q (q (ReplayFast.packedGroup 6 0x6c49ae531389be4c4a973c6c525cd4d5e19a9356a6a7302c5c28bfd18064d4c5cd5371914239429b7c50925cd12ee26f84baa6db0cdc19c8c74a6d706240c5835e88f7022423d536987464d329b3c30111cd289644e88f7144948961ce9224a6c30e949a6535f835a06a4040833f01714d5690c835a897712ec59391db0cf2175c2ee86730aca10b43b6931309a21e8c3d4879126be0ee490c8af706c20d6c103833326a94d7e239891b1ac14c4e59392f18cf24b6a23dc08b08f512ee593867923b6175c2ee867b0ce616ec332889d097606c447088e50d8a1b2428b92db25e24a8e00a8011194e004c95152f1911e10b417c82f308da117c43181d709a24c441c5851d0f521e44978871b1c4607a408282d702660fd49ad88ab150a21ec7189312a6b72ec45ce8bc317fe301456e8b86a5e321d458f8337010512ee44e85bb164e4bc400c84bb26bd4bc62dd889d26ba2c9c33c85d70bba19ec339851d0a124b9c9ad936125b61e4497888fd11ce164433180b502c14bc623881d725e24d9443a871b1c4607bc0808ca2a6cb0cf419f8084a6c72fb43078bd2a6c34d74764801126bf4d64331535d811206a47648662a6b72c9c44e86790cf619cc2dd808b010e0c0422f8ec90cc6058447380b50f221e3448f535982fe06a40b05357a28a0d7a99fc5c1267d36466c88fdaa66716ec999865c964f137c5935355946e287c00e89ff14164d4e99293519c5e33029a7c8a118ae4cbc32c4e8b91421724745534ba43233d619c8cf4a5c70ccc97153458f5e0f5299dcb9d17fe3f545c351579756455c5ba407d905201f299ccbab0ffa2eb272fcb8f1cbe2de299bcbe917ce2e4c9928b7ca66b48641af532787ae2eba990c0c70171008e0118aaaa5e304cc1bc8138a5bb022c2384c83a5ea4b740b04b27964e16ec9789327114241d40af83df118e4cbc32c8c8308a6115c990933926754c863619334990716ec99388a1164e41d40af932f0cb20f7c46383e525e2320c990933708f14c86450846926424cd2641c8a108c6119c64193398d664cd600a9334990716ec99c8875097e320c30d8c74a6734ce499dc4d119054ce636192ad20954cbe76484bb01094c9e9789327113241d497a851b21354c9e97885bb164e4cbc99d9327267211ea993d2f108b24d2c9a28d4f264d4d1628d9344a69b0ccc1ae5345a6964bc49a285bb25b60eb42f092f520ea21b43c884d10f524d34641534588b216ec9a2933ea6974bc49a592db075a146c2dd93470bc23b2425d80850f520cfc9a6c0a9229d4d2e978934b0a364d1a9a5cec9097602143ca83a115ed4d1e2dd93470cb54d2671988d6a68f4bd42f0534588b21b0c30d93438022329c43b904aa683244c658533f8d8600540088c74a6774cbc9788b27267611da99ec5e1194645fc0658100a67716ec99cc51b09a217840658082a66f13440415315a62a420a978c08925e14cd69518ca6a6674bd4977533187760d6a997c89d20ea06a497a85bb25dd4c9e3599326a65b31d4641532b80220072994d2a314554c9e00a80111c12412a992c22318914c8e1998ce4a6431b2432c931d8b8e1724042531790f2302a97ac0ab25e94c4e5ca8bcb18a62d9a987c08701164c742fe86d89bff01a4035842a964f2c9c6ff92f10026228483a83df02ae0bcc17c84db00624c2610382d6a5f7221c7aa4b279bfe4bc400984df164d4bc60d881a9261d2c9e97882f905fa021c2dd8dff002e132c3b68ec9164e146c97d931703ea4c4c3d487a30bc24bd483a889925fe1a4421688d115262a5451e8e8f26122fdc96a8bf316fe4c1c7b3883d08b24c7e1898bbaa6131c8c43d9308a63b11641bc931b9236223a989c0870a36005c2dd93132633226496d53178b76005c98992f990d24be297dc5bb25f6196a98acfc920bd2c9e1808509164d4c4e2f092f520e94c467b3930917ed4bc644e80870b76005c9789074a61f3b2432d530d854a07ca985c46908d6004a984c7bf18094c1e5bf8bf1172a3304982ce2f1fa94c0e3fb9182a603234446792c90ffa4b2a97fcc0d25fb21ec5fc465f96e6482c5ad465b8cb621ac32f52f990da07ca979c46f08da004a6ffcdff25e6146c26d8089011611ec97c8476a5f74bd42f052f98b76178497bc33d25c6034c1038030a5eb05ec0b052f38b7637fc0448017113a3df4978c16102f64bbe28d85e0a5db1dac0f68874a5d721dc60252e99b1e231a8ddd1bb16f948ae22e922aa5cf170430152e59132216c46352e3a4324b861d08358a5bf146c2848602a5bb05f41af4dff91420d042dd8c651bfe1e8c4508f7d07be231c96dd2ab255b21dc95652d9876e444a96bcc0b10ee303296ac80717e14b4e60592bd90f22fe26ffc8a106824af42dd8f7d07be055c1f387a909b637fc01852d1844639f27a6c3bd241137fe6ff8f4ca59f30345e9869d17d94b3643d92b3a5662f2a965cbe70d3a2f32964cc07179e1a745f44f4d81160b5c7a68330a58f3f2490552c5980e39f45fd52c39cfa2fc2960cc0d1cfa2ffa95ec4df25794afe5e8869d17d54af64508f7d07be055c1f385bb09b600c41a092b70f56080416b828122994aee6078bf4a0af2fbc82b8c0aa5732a5474787f710794ade38c8874a56b231c460841112394ace34e8be4a5632f44957c87917954ab643c8bf6a5572fd4954c87b1811) (q (ReplayFast.packedGroup 6 0xcd43cc855718ae1724a1a4c5798ae28848ed944e8aaf084410582131fa21db4a29842d119e2a4c6cd85bb18ae155ca2180d12873476c2f24c57866a057ca1c8c568aaf18348ed865d0cb2055c018853b0aae010401d8522a8a716ec1058213066a512c43b91db0bca28ac32e86590a762092a28c5c7289f197432c81570a7600c2a26cdc11809512e0af944118ad30de61b808489471c142518706a8931c2c28f8708a88f0edc949504b8022412a891c33b2245505e2299416a88b19cc2ef5443910621dc5c3839f16dd50ee19a85bb002e057c62b80cb287219dc1099356a4ab4954a1d5441a1f6476aa1fc807124550f629e8014a87750cc30554398cc6156c8a294379cd60fc417c82a6a86b473443a873f0b8e082c51054338e261c5401e54319bba2ff2a17c78725b54f667b990269dc33b849ec542d96f22f3471b8b8ea8234d5c19a82c5282150ae5e18bff1b3a2e72a14c32723e20b5aa13cc0117122f145cf8bb3264a317476d542597062fec5cc82232589508e9fb8c04a84312b444384a6a83f0d0415183f28977134425d541d8c6a45faa0dc3b906b150662cb882885df0fac17784a8a82f0c84256541590da0e8c1ad485990b21c1aa09c86d1aa14dc69b88ba8a79f4f3c4665411a28a0faaa07c8d106ca46f2a06cb9b08762f02a05cbbb0e8a2e5260ecc1d28130e441ca8b76a80f16242cb8862a80b23e4591423384660c0a9bfc81d12024dfaa01c8a10cb219742ac815700614ae695c8364a803164c2cb876aa6130d0438c93090482004a9ffc2a303e501f61a08083010a020403e53af980a1fdc60651bda37a2e6278bcbbd08762e5a284ca4f0f6d12ee28488a109760cd49d785650bba476c8a28f1726ad4ebe28d85bb0bc214244508e3509764eba983cb95177610ec98353af8196034c9ff8335275d4ffe19a872710e94ff619a840b25b14fee3e38bbaa7d713849ab53af89b6451401883eb05464ca2986c013047e4c2275bcbcd16f22ed475b8b8ea6134c340094509a75e142444c8679118222144638d8f0ab216ec9cf909a8a134ebc3c88508a2d74f4c0804509a75e1e8c2844f6581163d92284d16b09b64ebc3d493eb0772486457b85090bba476c1b08207265114268b584db24324ebc1dc851b0a1216ec25d85e122fe034c834803110da0d6416282cb094e4c240ea516ba2d6142448d93af0f52146c9f5876d1ac243e687c93871fa24fec43d93b4a70f2ffc5fb8c05170e2f0c9818b9ca1f343e46064509a75e1e442845313848a0e02284d3af0f4614222c2d3bb229d14269d7862d22924ebc31690c50196034c2dd93eb0ce645fc3d485170a1245ac25d876d1ec2221c97f882320d23f442c2931310da4e1c34886b7119a4e649fdca93184a38b48ab887b27eb2e542229306a7532ecc6008c0717122f1456e8b9ea54b309460650698b764e7c83490748caf022497a45859d92195c0448585254943e65d98c01180e2e245e290f9173d45ae9d793a90f2245aa9d4d3af11e23bba8b5d3af0a3645ac8c5c3b91d5145ae9f584bb275e1e8c8b585bb113a146c3d493a917622fdc5f68bff180a2e1c5e193f50bba4fc45ce8edb085e0e3471889e523154fd62dd937aa7531ea42dd889d27de4ea42ee93f127ea4fe643d8bf0a7eb4fd49fbc87b17e54fd643d93f396fe2eec87c8b94a7e30ccc1d3934d10ea07a457953ef90f62ea29d4c51b0b764ea29f6cbbd085e2e5a9f5c79d275d45ae44e88fb22d54fa63fe8cfc9db7088c76d53e7867228829f2cfc919f94f8e84190151199309699d8e2f18494f865f38ba7001a2ee29efc62f22fd4f3e9e788d0a7b3017c6b78386a79f201c9ec4edda4323b727b7cf6f279d4e3674a8a92a6a72ebc9c69352a7bb02bc01e53db847e017a813d02717654f665d5843517794f4e0d793d2a7af10ec5d053d5a57e302a9e9c1a70cb54f469d988cca79f0d945d646ff8dfe12b29e6c43527972e9c34e8ba2a02b40545df53c98136442c8419256a78f0ccc1d18358a78b13746c74d8396f22f3c6c18bb4a75f137c9d753c397462e3c5da842f1cbd4f066248be6a77f3ed459e4995975e2e145fe8c03178243e45cd41fd932a07f29decbbf085e2e6298fd31f16fd4ebe2dd93aea77702a401e53b987922bca9d7d2db0cf222649d753b7972a21e45cd53b5975230ec5ca53b3a7661ff45cc882b17594ece5d5882b172d4ec610081f2a75f146c9bd53ad841a0d629d5c87b17294dee9bd9075272617829d4c89d26f641d42f086cb25e94e9e5d0843b17154e9625684a9076e1292984c0d301964864018930901014e8e30380a918e94e868c18ff2a73f19649c98660a73b10bc5ce539b90e60e241c083a51ef54e661c18381007a08fc6b753979f92429a9cac89920ea426c9c9c1ab25e94e4644c937aa71f3904330538d888a2e6a9c5cbb1088a2e728b8c13915ee45c409a53898a36145c3824c2597622ffc6128b9ca70f196c383819f268d4e165d4843517754e0e5d8843517854e061e4835aa6ff0c84431537d802205829bdc65920ce4cca9b8c42f17753f463fb8fd0964f0ee41ad44bb89762c9c25f85c726e14c4e3598598964f4c4c3ce8b270aca4c4c25d88a10b7617748ed8791066a4d5c1038ddea6f30be417982d6a6ef3a3465686c31add4dd60418478a6e7137c96d535d88f2) (ReplayFast.packedGroup 6 0x4e460e18b02a6df073c385535380ce50e276ec0ef007926ee5238e8f10021d3416e883c8aaf155c4dd92d2951f017421249bba90222642ab93530f5609343b685bb0cf23b745f98bf117ea1ff4a5094af16ce2a3c6b1891d08fa108446387bd1de24dbc5498a91152a38b46cd8a4f1d1e312444187b7107a0e5c16d81df055e0c544dd822ca6df19e42dd88991aca3304348939125652a3e76e85570b764d4ca40867917ea52845b394af17e22fcc44c862b218a5114487937b019612ec2b384d117762a3c3f6936f073a0a8c5e58aff0c2610b453d4edda902155c33c889926a61eac126876d0c7e21e45fe8c030ffa3b745f587bf295e247423e8421118e3bc4a5f8a9315222a547168a4f1d1e50c48ae8c811ffe20f441d856f096e0b6c1578315136726cc29b54bf8cf216ec44c8d6519821a449ea9391885a1964850819115fe4e42a57c6790b76226446288c1082e363c2b3855d21e34e7c8af4edd90f2155c2dd9353290219e4a508b6d17fa22643d5862b288a12ec2b38d8f0fda4deca57820d1dba4dbc5e090f119822f445cd94bd952638c458d49b3936626f24f5c9eb198152ee2e0865d28b602bc1a554b985ee07ac12554b785223202a5aca4f1901459e34e9166a967293c8ae54b189961c8aa57c90f1bd952b62db8522a6df187c358936f288952ae8d691daa93f16eca5080d128c6527c8ed54a997da18545b7536da912476a947c62724f64a3c268936ca51f49eca50928f25b1529e72084f11bd14fa66028bc327d22ec2a52c18103060d6a787cf0f26d9528e43d8bd2a94318cc8bf549fa35a12eaa4ec8c510a6231a9ffc34127fd4d4e2ab935325a5401e0d89006a9370be41f6549985420faaa4bc899292b19e454188c1135a3b140be907522bd524e3f18423119143ae00a90eaa6a71e9c9a954918b76177aa46c42d086a11145e0948d1735523e04b80930dd9523642d83a9187930a619e8c28a9170eec5b64edd866a01ac209820d1dba4f1ca0654898826083419a8358a90b021429f5353a6a6214ca4088990fc61f841f094839b1e23129a9d353170a2ff425d94811132201ca418baf290a233454c893b0b7619e44fc88c70bbe2f04a2283f50c662fac5b694878732429aa42c679288a42849ea5483a902226433c8e34a8fb283ca3e54818aae4b6aa25c343289537ce02c8947142237ca408c81109d21d2a6f9cc330b4637caa3fc46508c6412aa3ecc330b4606ec37452efa3b616eca1c80d325dd51ee049809509194136008904ca8f315c43a554778b6215aaa3aca0d0b4551ce06a8118a7330e8419984f509e2494c5099398a8e30884409874ca8df00e401b874ea88b16ec31594449c730b1471c53538aae4ab443c84951132433c33c8eff25aa2dfc5dd8be510a60e6c25d88c71c6a518c1fa8ba916ce4e5c67e50cf913219d448590cea5d7242c46452bf833e05e40e94f8596fe38dc5ca45578aae3e1444c92d69f0b155c44c88a110da21a4398876d25d62ff46048baf100e1e6460187c10f422e149a98f8517820e8491490b528c6476c5b690a122be4afca2f80bb1fa64ae473e8a9304a6095410b8971023603541c2546981f613c40204f8599fa0c4c7c28a94a5d71e843cc92eb0aae2264450886d10d21cc43b69469074248a443b90b528c6476c5f690a128c24b3c5368cb91fa551b69298382a45301ac91452eb8aae1e643d0889911421cc49758877216a518c9c18bc3170e2fb49128b6ea8d70e6c1ce8b58a8d321dc61254658196457a2abc7990aae1cc4a328d310fce50e2a33ce2f1c6d519633c88c1118e108485a891ca8bb2eb461d8b98a4ab294c54a4557a5ae1e843cc9255180630243e08bfd0aae1ff45a68ad70e621db45c290b528c62fac5b6945d17a24f54a2f8ddb1e4239f44918a930612087424186af0be6036c5a7545d8b76516430c8c272399155e3d092550f321db42ab9352a4ab1e8443b879928ba1cc43b690b517da518c92a9460a8c718cc2be546196de1854a21525597fe30143fe8a7514da291c65c874b1fa6138c3489255259d03b6076803ca8bf18342be8b068b0b0ccc39f835d0e261c542c2545d8f32155c3b6887717fe2ec46028b9d0ffa30ec5498e2d0e9a088c3d08b868afb16ec61045738ae615f452f8e2d1bb9516e30585110c0951662e08e46a87316ec0699438a8af16ec33993dea4ab170492a8e468e631cc425d545591a223348de87fd1e2d155e2ab8725066a16ec43a54539fa2233aa27c40d05920faa92dc33b24b55036a068c0a9a6b088c1b84c578d923e9a498c81b11d9155e49887290e2a1c4c43887990aae315c95a83e1083234d448e827912b2057c24c90fa98af19d471a4a0188ca118c00949318aae12ec39f8e3504260f822abd2d70f3212ec3b6863f1fa2155c49886911fa62a4c5488a951c5a293c7478c5715ae2c545fe8c0318124734a188e7d0f8202843da87b7107615bc2a484b70a6e077c5004c578e521c54389886f10ee28ac06593570cee1792498c93128764732498c7150e2621dca1d8a2a8aaf1e647e883cb09761db431f873f0422155c3488fd315262a4454a8e2d1b36293c7478c5717fa2e146018c09286242b43e092b90f6a1edc41d8c850ade152425b893098af16ec25d873f0422084c3b691db0bca034460c94428aaf12ec39f820b0426))) (q (q (ReplayFast.packedGroup 6 0x16ec8d086310fd212ec2f180cb0bbe19dca31804b29a24d4c988842b0eda223c48d92191eaa4ca429e85b70a46138c27884c10cc63c2c9ac9421060a1ca43fa90e50e951ca69649424885716ec1f083a70666439c398879f26a6161491491db00624414a3285df110a18d4394842b06b2082c8a7803d0a7645aa394c5bb06660e9c91491db0bbe18d4a32910526a600c4394820b0e7e157469b472986660e9c8a794d90201161639487250b09439e19983e1074e16ec8d094e1113a37fc43a87e91c4612ec9a992690e3607bc0f48ca321ce4d3423780d1020149a6199889d10ea14f426392691cea34baa70c333074e16ec3f484bb29a218c490694630bbe178c6b08af70cee246c97b914f29b204049cc920ea9b30ccc043845b0492439aa68c5bb0ce618b42ef532b80264caaa2ecb8317324c14a2e54c1994634bc10b842d26a23122a2dc103017137fe1f087a9113a17041f0862528b6180c7878e7509ea13c471f88fd110e51646ff92faa8b34eec579543985960b341af543580225302999c8fd1c4d46863d183e0a2e3368c76d4f0d81a20efc31a91709e0338cc1b84e498c763ee26a6c1c3023d34de02a92e30cee196c8b58161035234ba52ac01901fd266e4038bd4932b4b545fc455b8b7619e469b43e194aa1e84a18899b18060f8460487c114aa1cc45fe8557113a1db45c28995224e39246a685c128b6156c8e68e750a5a3db45288e2d28b24c945cd4e758cb246843314e49970a300c60487c117fa1fd45d7889d17a2531c332867723b637b45e0946304264b8c5b68b9b01c20e4c1118e7b264937b61fd8e031e0222aa4cac99b170a50c41f08a550e62155c3b685bb132a37b47d594d09bdb2ff4601889d17a242d49158b9b04464c9452589c928c62db44eec0e107260dba4cacc09113a265485a922a87c329543d08a550aae50c439883e1113a53ca1f0c99b170a0f84a188a550aae28945e08ded175e1cc4601889d0eda39d4a738e49298d0f86a18899b180629542ab8a25178237b45d78731113a1db443788730b92171c510820907c2277473a94390552082ca1a81f30fca0ddc8954e7597fa2e6ca618c5d26490f8652a873110de171c4cd85c9144208241f088732862449ca6c882704163e1a52ac55728622954893889d25e24cca52ac55714aa109496d4a558b76155ca18899b175e1db46018bc125b65384a7c8beb17ea1efc5fe87f5169a2c5456b889d25e2347432c813b0a5a3db45288a55149e38c4716898914ba20ec41e859d1e1a53ac5e88b9b1b82139c1eb84811ce953e621689dc98fb31f452d54f788be118482542098fce082439f499b8b76266aa7ac3e111724d96109873e98872eac5d687f529dd266e4cd8557286237b46218731113a4d94a79d127297553be5d68b751c062e829b2c99b0aae50c46f68c4326ca53baa78d15f26a634c46ae88c6a9df227439894c9a99223baa6ecbfb29af2efc5cc8edb170553161089368a6cb50c44cd85571bda310c5128731113a0f843f387a11c92109c109873f10e21c4c38a94d711de0d7c1e494dd018a0202724c3e10fce19fc33e8a25113a539ca1c8e931bd20cc445e853d298a4d9472454bb8cf2531a6f6c89d11ea19d4a70912729de17246f688eb069652ec65a54ef8cea23d469b4c438b76310aa5dc5910cb5109647b8424988750c462191270aae227499986791335310ea18899b0aae22743b688790cf24ccca508ba916ce52ec78694e71ac640f45dd8bcb172a220c070842f188553b65e687f5179d52ee47b88e69e1b347444e945b1e1a3904a5d94e8a9d7539c05a834b02c253a677888c6a5bb022496e543988da2772786d4391e19539e23789dc8a7b022400c853d02c2198aa72c7f522b9538e0be8030a9c319d447a914b1a6d537e3a68bf0a9bb4de423854db841a4f1a4cdd2db216a266aa6cc5c910e6164498e865b0416320a6ffcdff0a7d4b9e2ca8591099202128d4c9031c4d40ce48190309a9b22742ca91a895c70e841c0455b815e2b8c331855b0cb9266ea6c94311336209c04394db0fe64b6c3988557113a1db42dd94c70cee4b9c819853f0e2621dc5ff8bed170e2f4c30794631c8e510c6a68b9c933750c4a6d94d90fe64b6c2ab889d011216542c8899b20671cc43b685bb298e198c332867b02764bd40b085e301421834319944314ea29dc6cd8a47146a21dc6028adb16a22ffc5f68b8717a62dbc6e0929d215a2d3c34f903301be06e44ab54db8f424b6aa6cd2db0e6250c42ab889d0eda48ac43b8b9d180a2ffc5f687a1170e4c945238a7528c65182a6bc8710e520d62a68cf0d29a2516a915d22b11dd531639f94c505ad520647583012901529e5d483fb177544960088013224a280a9aac3b526a94b9e33b867b0b76186444e945b294e4b9aa6ac45f08c2329aa69c323094d4cce99994c6a9a3117ca1c8d6ea8631e64a1854c3a9862ff2a67c81d08be23b2a66c89d08d6512c04054cb8ab6198a8e9c33323a553266b8915f03524bd2a63cd7125ea457aa62c7150555530e76d8b9aa43f0cec233921f238953060098015140551063299440a7232eec5f28bcb172a4e445b3549597862fb45ce8bd327222dbaa18c557113a50c4a4a92da9bd34df400a8de8a87b50f429f54bf88da23a2a40c46f194d50e636281ad28b550c62ab88f325b5) (ReplayFast.packedGroup 6 0x31d2ac4c7a306fd3c5e6b28f1711a155ee2e086030c0a55ec27a95888abf14a4293855f0b6d564ea138c06a9bb53745d6559197762e5476d8b7eab1f2e845ba8ba923062e2aa80c3bf2a014f5e1b68fc727ad4ece9d98ef5274e2352ac6c43f211d562e651807b1a5d0a3602f828c9e0f0ec47835589892237163318dc50cb9561e7e8956115262a547168e8f1bee560c5de55859cfa2ef27a8c7bd11763d429a8d3511bb9560e5fd8b812b031efc77d43c7878e1ea4a80557f88f20faaabec6eb13323592ab0d5611aca3c5a968cbbd25a22ddaaa3cb8d1732551c5b9557b8b82180c30284c10922198aabcc07b070955de01e803f070955d625784a90307060c0ea55739c720faa7a5cf4b1c7155c61e29094aadf21eca1a555f981a41e4aaf556d90f63012ab5cbc3173a2e1cab4c7f52a31559e5f28be92acb1b545be556397e22fcc5fc8b7f0eee4c1aab0cfd111a9557e5ff8bc317ee30345c391831739554e5e281c316e153361de87a905193ece36594cc94171c543898fb3003a28ac4ff8a592aa6282aaaec06900ce1fbaaa9c7f50f82554aaadc067042601b2aacc7dd134d555e2d88524aaab1fd4aa9c777138749fc4e18e02aaa31e7c1de91bea2471cfc25d873a9d7b017c00a8d6f1fe6448c75e554fa1f60a9a185c43706161232aa6d159173d552e273874aa47f48fc08e554988d623aaaa3c3132571551641e8a8d091d550e0718928aa8306fc373553f95263c6aa9ec7f5107554ee185883caa7300e401a8037222154de234846b013554d631e8e649a170cec1c18d0b0711424631e9090a947528c5e55533a7562e72a98c38d1b0154be9f78bb0aa5b241c7fc552b8f3e33b29f3c87b1775351e4838d46851f08443d0873d225a46fc26993e685170844896828f05160bc41254dbf83860e3c6e48dbf160554a648987a319ad549e47886a0aa4b2ddc93f8b8caa47312406f80db168d54865b38b952a3f382c7128dc8aa3b0cfc080551b9ade017c651551588da5452a8cc76f1df6270c71b5267875e499a44ac3c30f522252a8bc3c50c7a45baa8ac8f9103a23a2a7ac8f100a945de3d49176a99f1e8c31e8ee2a8a3158c2db5441913222fa987c46d261d4dee2dd937aa603232c980432f81fa0cba0b3c01702cd1276483849c8b0b1c9c2c2540fa882533a03ec34300f94e5633c9394a67f1b1c99f50e188da4382916c1b124594a564509450a4ff1ddc9925237904248da90bc3bb24fd3ed602d92168937105424d4d4392164a5413e9206917f243c45f8d4310b537ce7da8df2a0132014804537ba6f6177a731c61f1cc54786465940e8e5300ec3944167a3c2059a95ac89b256953c619b92b69d83227c760449d8c5a1272356c4e90d591616388858493771dbc4dd54cf913253c203ec87100f90bbe22982eea9270cd4a1b5395a72a4c8a870c82121c14bb638c92eca45b021c91651cb80d6472a87bc33521ed449600a9124a43f227c90f5441a9ea3fe298ec651288130de98e8c36a8e31dcca38542980d650a2a08c06b282141a62ee9068a61b0cf4986527f8b7249fa8cac01b2329465e23391969bc322646f04b5387962d4a787c8731e1d4a3e2dc928ea0671b0481952ef80ce4bba62bc89d18ad3d3619b8f4ca42f0b5490b4df18e3237c294dc5b91f553aee3888ebaa5070ea494d51c38bd24a0a797c6bb1e5d45b62b491c299c716ec8b6449b8666338a24bc49b092d34e644b8d389b43226c6d053d987964f62a48c90d2925504e48094ce84131c5410453238cf25242918c4592825454e1d093229ef70cdc9184e35913638d22a5c54b22a52cfe3888b3e8bff17fc7bd405b85aa016a400c947128a30cc4008920aa27024c04a848eaa2330a411a846d0519543e34f81bb0dcd20064008227844e1d32a86c22b0e99542e34e8d64aa130c5c24554279802509c3bb8b88aa0f22ec79a8d8eaa0b3c6478d55038aba1fb2a34c6250c0a51a430155018c522242952cc07254a2fea6cbcd97029553fe62e8fd4a2e32f145f78b71204e2e7c5c4917120b553f65ce8edb170d53ee5c98edb16f953e610893c6a9e71ddc71b512d841644b272fcbcd179e2de43bb8e5ea9d7244489b54e79256299a12bc63d04ad53867e48966a9b30efc84a54b5a5ba23baa2ed05b27e7368c6e453b5874e22326e4c38f1b914d6e545893b1c394d665f692fb90f62f92215cb891f8e2dca1f0c3e1085622642dd8eef0cf222142f090690bbd023600c85c9011a198a7fcc8991ff14a967e8945ca3430c4c3df92b88dab1efc7a2442b8daa10ac8b5d3f917fd397ea168c5d1cbd43e63f484baa1cf12ec2ef4dffa96a290a6f4cc050ffa3032621cbf30ffa2fe236ac79d07c110ae1f0879d0855195638a86d488570f843d4842a8a7b020404280831bd110ae21585bb07c246843b686310caa22746ff87e909764d4ca6894630bbe178c02586650cee032c8c58c4307ea14f439492fb11d6239c96e8cb48a7b227429e85b70a4632dc26088750cc64d6474b912711dd310e988935b11562a145438e311d1e310ca6b8d3790f64fcc5d4472980820214a56465587c24684318842b0b761db43f484bb29a2177c2f180cb21f20ee469b92a50cee43e490c91db0b7621a4436865506b2081c99484c909c613c439487f50e96291c54a887b21cb4ed45fc4d3787c2)) (q (ReplayFast.packedGroup 6 0x32549f783fb07ad423631885bb0f2253c498e41ed811a16ec31887911116023c13a88fb15de227436486cb11ba477449e84d1211a020c38c92b703da1d92846c6310b761e44577893d20d21784329837f21194fce9f38bc2a11b2c7c43880b92bde3de249ec6310b76177c33b85b72bc909d6318808d0f22222c47d808f15de16ec44e95c9211a579c49e8089103e13dc8ef809924463d6412388712b8a0214732827502be040c29385dd017124f62dd893d263b4c74268803b0082157a98ec5bb0bbe19dc39485b709e61482846c89d0b760234ae486310f22222c36486cb11c223748ee95eb0686057c98e908ca6f739d429f8dc500d239029b6c23b0ed1442e7f98a63013643ac50d8dbf221549a619a935708260b141f8517d83862d9a87fd3f324153eee40f94b49c4723e47dd4a0b980a282c5df4c79902a31e21efc46d23f104c619e92b6811b16ec04681310d8a186c6438fab28d24bcc197c32f1c8904c604683df11f223ec0988e2298f743fc2af41318c62200c3ce84df242204c463d4ee980fe0e22711c57d1c45393623688ee98cb0cf46324e23811a16ec44e8333074e21d47118e4d03de00fc2638ee9047212fc9a990e924d24db432c50e98d921b2c00a4ee984920bfc015914f1ebe23ba726c3a70666328c8748380811b0f7c47c88f11ce616ec44e808d1c9a3ba4362861b2af63994aca83e69dd30f7c478808d1c9a23e447d8e730b7622743188ee900ae0f9a726c89d1c9a1b1430d857d2af5393604683df11f223ec2dd889d1c9a18c4774c79d09be43b463d86c92b62057c3318d9f2b7d393673993e707be23e4478931100ae508c72693f8880310048474e4da75621ecaaa8b7e98af004400a803a87cb075c0c081850bc102362be8c57113a023430d957a811b0f943188c5707c20f7c47c88fb1ce616ec44e907d09be31ec87686770bc6022496e95b125ea023447743e580ae0f7c47c88f111f639cc1f24c578afa315a6d1c5bb1b4515f631a85bb22fe03441df94ab0c6a0efc2be84bb1121368e9cf85e09a6f09cc7264c7b8b7618c483e84df21da19dc65b85b70a41315e73983df11f623c447c86c50d92315c02b804b0b7618c43ce907d22fa19dc2db4c5780ae0f92505cb6b17322fa45e78bad08e34fcc70e43e587ce0f945de8bbf16be2ed45bb8b8d01c20e4ca9282231cf50f9e9888ee917fd0f961f28d3716d22e045e68bab172e4fcc8c343e596d62e645f48bad29ba368c70e43df9ce616ec44e84710112022c3648c5711d6239c63d858b0b22196433191db141657041f283df07ce21d4a53937aa28318d48a054a7877a52229bdc55b0fd20cc416b81e90e361a840258631162d3ba6602956b17ed282e23886c92bf111c644e8a0b011e209c47388e90d9611c404e80150022004c00e87f51ce652bc31895f511161ea43e844719ce635bc03d8ca308e1282e774808f141543e65f28b67172a2ea46df8bca9ddf22ac43d94a69dd316ec44e867329a21ad476486589417227450588e90b76227477788750c62223c1a48ee89ddf11a487c8eef113a56cc3f486311116223c774937b06a60d549bc91daa1f316ec44e95f710ea02b43188ee894171a845054de19bc24c8a774c88b0b76426c2f195fb21f1282e2dd889d295e282c43a86312bea222c44787e909760d242f14a0b913a021c1808c2d2bfa52bc47586c51ce621c47748d01196e16ec0258a0b0fd218c42af84bb0a4646ac2ef55fd913a57dc58f55fb8b76222c39885e2abf30f8465255f79c4657d63ce8ca49d3711741d68e9aabe7241c44555f19d7a1304ae155ef877e4222af6c46923f157ae410808309e63d62af4d4a503ad579e2348fe4a35715842db44fd903e13f43b151a18e221c6438b91ab003a287c50191a114b1579688c852aabc7021c04083432a9d57865e1843b1739577e2c985970ec5553eaa783f28def1bdc37e888aabbb0bdc17d8764abb7020c04088290f224772a75c78b29d5576648a8ae0abab3034aea8b9cabaf40445fc55d5978610ecadb55d38a0a1c1a49ec8a102be24f470051679776459c5f255d1878a4222ae7c7f724a9532e15183f0927b532c49e55cd8fee1efc92ac7b524aa233aae5c03f00821d9aae4c341256d551e5c78b930d3a551aae3c7670ec60bfc414519589e64652815d02b17dd57164508e010cb24d3c020803b1b3e14928b3cbcb17f22e5426bc69d09ae459aae1c767185a1d8aa9bc5c700364d3a75ec5910b1a1d8a3e8c46b08d24c2ca9b8ebd002a50d4008809d194e413400e87d12a31323e1df8c8eab83198c0af83e52b6221d2973c5912b2e198c0af95b125cd56fe2c68520ab7b56945b755bb882e2312adcc7771c0525d65ff8c0d180a2f0c5c38b9d12ea38bc93f55b7981a2fdc6028bc30daa2e1aadac5af1ec156ce3898715010556c63898715010956be21d95ad84461ff46dd55ab9f2210ec9fd55a990f62ec2ad3d5a30e72157401855a590f62d9aad1c73d05a61ce24bacfd112e95686109835eaaf31894abc80eb2322012c443900aab3f115c47553f5a7ea2ea2abac32108b255d2acecbff170e2e7411192c0ab372b2c5848b41189556662b487eeaaf303d41d995791fb145c68b88bb2a9f72e9ca7d8bb8a9fb2ec4a7e8bc2ab2f1c548cd549ba9360fc2acac6050c0603bc27894332336) (ReplayFast.packedGroup 6 0x568a260c58d0982371227ed127035223ba0b0c0690a7602040b0415b80f602342dd889d144a137ca1d815b26a630544fe84fd0cb238242968c03239a2ff46048b9b0f8236ccad344fd89be0cd444e91db0cee084c20984fd186e1b149ab930b002a17643944e0980f6289426f9353182a2274a1d83350b76196432e915f02ba38240358413186e1b14a1e4e09904a15747048e978416441a704d29522c1305633c8d311c69289603d808d144a382496d84db228a02345f5889d0b760cd433c94e91c6a1964a50940317820b24169912b1d922db4adf95f707d60e2c7d58b9b017610b45e88b07194e30544b64e09811a289403d92db011a518c5b68beb066a16ec44e867929d2105c71a90a122ca56fc32c8bc12a060b245e8945f01762e6c1c78ca707d625b42168c159882314a512c89d00f6289426884db182a3a5c8ed85dd24d24d5c0af82071c113a5e26d84d1011a16ec44e86590a7e16447604c15944a136c8a284d1066a01ec04685bb113a19e4a748e350cb252849a7940305a614fc2c8858d2b7e57dc60a8fab25da02ec5838c132b8930de2349498944b4ab4046807b144a304ca31867929d242848b295bf207a517caf24a25866a02342dd889d2bce3afc38c8717144a3b047d9881f254528962dd86791c6a1964a32855d290927f60ad84df011a16ec44e922b0676119c43a92e7104e512cad946c589be16ec44e95b1233630da0adc4df113a1e1c0ad44fd913a11ac0ae90fa80f702342dd889d0d221b1403d84df144a300c5f584fd28be518c5b689fd0cca476c33b8679042630243e08e97239a4d2c67a904797820fd40e1904711553a5e5e88e472b462e6c3d0878701c22e145fe927f04460e4c73d49fd89be4d4c362808d28be300c2dd889d22be51944fe939f239a3024284852d1c8e569c3e08bfd173636ce3d08f6d170a2944716927e89fb02345128ecd00f6137c2dd889d09fa0cd4a328db2994f070c1c78b02944b01ec26f86cb0d921b14348808d0b76227451291db0cf2194ca2f94630426329c4388e970196004467a80b900b603547bc874108da36243b6944314da071c43b8d9f8be62f4a653ce47292a568a27ec6530cee476c44e833524d213f4209949b0bb21b2c36490e900261ca260cc5111265289603d84df0d961b2436286910b76227460b915f183218cc05d935328ca3d7c4fe8ca7273e367c2849603144a20cca4a85252b4e1c54ad98c56a92b1db43d0944314da071c992c87717a62dbc7a48b9c944b289474bc7150e264582512c5091c8e2892653c07b0b7630644fe86cb09be5194364889d066a329c6d9d5b310e9329e43b8ca6944b21dc81e8bd317fe2dbc5e194951cb636cc8ea4a218e223afa4fec6c50b76305c31984df28ca3d7c9a9915f01761b2c3648a251ff2503c69888e110e21c5438995b31c6a00fc1c4910a8a131e1ca4b40b596d22d6c9928b5880f7023405a8bf50a1201ec7fe84db09a2023405a86cb113a41d44fe906925b625be9748ef10fda3a5cafb407b811a02d45fa807b0a1319e495444258372423a03dc6cb26a6518c0ea80b5011a2db4362945f1d9a2f445f586c90b762274a3285df22be02ec03d8509273e367cb01960125b602345d786c517a23b34a57842511c22f046c48dbf173514260468c0317fa1fd48af80bb0d8a518ca328f5f16da2fd43df92a9066a023476684690d8a2f4457f8dd305220bdc5e0838903862e6c1c78b030a1225ba03dc0bb1042473c585887500f60bc4122833506920d345cd8baf094e36fc5e049fd97ea1b2c364889d1d162884985841b2551152e25a89fd0a9502d605a86792bf102d636586c92bfe023444e80b50672519406584db20ea055401892db2bef4ba46c791c8816b02d4afc55eb83e221d205ad5f70d9622749ca95eb09a241d428d85070106355405a55eb8b760234a5795eb11c25284afb84250d8a3d7c44e915f273e5814199838910ea08fc263803eabd71db460995eb2bf60cdc7275605a94240f405d8b072b89580e2608f74ac031eac88655f78d961b24afb95ff90f250d2afecbf30fea2fc2afdc7170e32020aafcc08d25b557de04692db1c6a11a4362808d0b761fa477894a1066a374c57f8a6b160e01fc15082a505ee057c01883890106393c81e87172382304caf2c0bb2b8b220c53b8dab10f24e426a6cb9316b635345c655c184261f7c3a0548b9736530c6e4948b170956fe44e85bb0cf2196468e81570322119c57f453d99ea14f2acacd310062231c168873a83230f8c0c888c6a9d323dc2ad54ab81a20d82985c34100260a9498583ea9ed70eec8df434b90ee2ffa05ac0b5069653a47b54da19b422312a4bc7111d7a3b2439c955d2b4d48de38b8719010142366028b871c062f0a7ddc8211fca239c22f891e9ddf23d42ad4a0b91e6525a49ecb931db22ee227ec0cb24d109d61a0800e83db1c5c27e415b8b761c44acb87392b4621d48b692950686572a099cbf50f8e3022046c08d02661b14746413384ea023457787911ce622740f68133103e3eec8ef837711dd04ce0f6808d0b7618c49378791111623c4047931104ea23ec5778e73113a24f426890691b8a4dec2f0813b0cca42340ad801107ca208491b8fe5085a01ec3b4850b0266282c02b93f321fe52ac77750ff97da2e745e98b87176243fc5b754ab94fe)))) (q (q (q (ReplayFast.packedGroup 6 0x19e444c807b2646426c9ca9075256a05ec6984731936601f426b87311809320eaee8f309367135c85a84d70d2201ec4d98c0d173a2fb41b28a931b36320c3ba878117fe2e1c8e6c4df1d01320e26f946316de185491549b389ae01f4398c679113216ec2108731118e1c4c396865519ea09e2398c679113216ec210940f118e138426c8ffd20ea1cdc698934b04f241dc0ab83371905152e306926e89af01f426b8c09151e01ec6058691173611f431f8beb0a96300c3fb8bf506ca2a445278c8122ba2a547478a931c5a1efc6098bfd25723ffc41d89bb12a649fc15783150b3a12dc4d9454b8b762fd403d8c0b18061fdc34883651522293c8ae852d113219e483b8a9309062e6c31f854b0e622f444d794a11aab382c5b6473198061db43618d4b0c3232b49bb8d55213602a498e454b97d61fdc1b28a91149e457454a8e8f1526120c51e87bf173620ec2ce854b0e4607d421094a119ea2db47cc8bd1135e382a26bd2db239a1cc435b86790b76304c34884d710f22e541b28a930906366c8e791c31ac62d9c915c3971105473e8cd8b94a39b2a3c03e51c9921e2682547c90f0cea2a3a398c6b70cf216ec348807b0e621db43bd8bf9172a0d94549848323361b1c27c861926ee42846aa909b09a24e8a8cdcc0f1796382c7b250cd972a0e5c7b24731a76e1a4426b87310cf243341cb887923862d9a866c7310cf201ec43c91c32bae358c2f747318e623fe643c8b948e6319e42dd8731072e21e47b2d4a116cd26be306917f160d1cc603d88792bae303c2f7d38d1199135e03d92d2853b470c5b8407d853a01f426b8c0880fb0a7403e84d7180901f614e807b00fa135c6068b9d17862ffca15843b07221dd4549935114f638c4271860d237216ec06a85ef0c0e2f4a26bd0b51ff10a7603e869100f618fc60984d715ae2c545a68c0b1736300ca068bc117ea2ff43fa87bf2ac24d4446992b92b9e2a4454a822b062215dc25b898f149e3a3c640883b0a9214dc50289af0d46016414e813d07f23be226bc07d25b601ec8cd86b10cea226460986910b76472426b8da125a61be4ab0887922fe2a4c5dd8bcb16ce366c8ea44d78b764994a57407d80fa1c4426b87311809135e348807b239a30346048b9d178647845498e310906366c26b86b128ae4c9226bc39100f6303421d87f7237236ec06a8217195a2fb41c88c0d1eca2f4c9b1941909ae433444151cd80fa1c443984ff980f624747fc4731913201ec2dd8ff90cf2247437c9265272a138483a873102ae565203ec07d25b6472603d9395295e1be448e46b790f22fca03ed1c925b652bc35b86b30ce622842dd807b24ca1be47fe9075218a3a2c26884db00fa106c41288c705920b4c1f5930926e9472696d919b80f62474a575161871e2db28afc015265544c61598404a20f119c47550ff96ee0e7c5af50f99042239a874c81d297d4336271876d0ed142a61218e44805f0fec8c3802f1155419e3c98df4a0372ec49ce90fe9f3f2a349054ac99f3e2b226e2c15d1b893f0e38887830ec53eee079901a9f6753ec5f34fab980a3e6e3ba874c9eff1c645794eef82e23dfa766c21107760d62760c311215136ce3fa950c98fb1efc3fd82991c0631f46404c57a6e22e5229ecc1b180614f45f94c1b9eae43345c24a258e223f0a510cba7172610bc5dc469f8d3e44c2505c391183527f662e927e92df0fdc4a3493d8f0a1c44ae1489da43212a2365cf9b17751b2649e8ba682c31e549b6407b8d9601ea046cbaf29162f0203dc16123b619ec046807b144a27f43f58db282c302340b0896f00f505862dd889d0d92197432c808d00f62894505946526a6288440e881b18ae4b6cad387150e260584a424c5780f6282c046815d2685288644e86c9299242849a994650b762274364865d0cb2023403d8a25066a05744fe95a72b62288438a87132b6632dc62b95572909382611e91de898313043314d1d854e27524b7c4df12dd1b2603d86c9141602349b94a258f1a50c2364c6c900f627f43cc833928ca032c8ed82051b65281e1228c6e8d931b24365c4df13f91b2636586c900f602349a98a2521d2017c009804118ae281ca1885250b6200c4ae08d1c9b67084c3a04d1d8d921b2c04695ff1d9928969a9807b13fa56cc3f5929e93fb023403d896f94164b6a3aec2f707d51ad6236823f067a0e2229ec77f170514265f98be516ce2dfc98f8ae51775081602d91c882b71e84102407b80f61ad404690b51dde4b6a03dc08d113a01ec0ad89fd0a12137c26d8bf512de4aa2284c08d02b601ec284853d25e236ca284d35313fa056c03d808d0b762274284833310ea473c3ae867928c91426046807b1d1a517c4fe8bd128c62db40ad8baf17d62e6c512850925b5289604694e922ca2f0405d8dbe93fb02344fe84df00f6056c44e84db25b625be83485bb0cf2347432c906712dd27f60ad807b13fa1424512475d811a227491585bb1f76207c38b875d1b8a4dec1c481a926f914262dd889d0a1214f61f093530b76227432a8db323b619dc10995a30e821c4c02d853c9b6716ec44e865d09fa531a284c5090f0e1c4432a89bf163e572a512c08d25b627f60ad807b0b76227433c8d1d297613f444e85bb0cf2459405d808d2142517ca3294bb29d2518c91b940f1c9e0ccc43c86c5a1f22eea2c6c7870e22) (ReplayFast.packedGroup 6 0xefc3c58cc929d6031c2dd85e10bbe02ec065834909a23e3c95b88a110f62d9c5e586110d893e3e2dd932f265a02049a793469ee3199431890b1077e2962780c78b018e45e252ccecf01963e624d3c335114221d495b871714b11b2621683eb0cdb409c9ec93a685273e445ce418f9ee230320a8cbd90f8e2f8207ccb9108762eda063c78b018e082c80086c91f86212444586370d923f0c40a878b018e44b41d387110036082c80088491c86222c30687db01f2063c3f987dd26e601b40b587bd077e0e2c19b936b0e7a55446648f011f1e00e42e685db143e19541af935711460fd477b863f02a22a4c5488a9715321a444b88273149e28d449d8023277e269c455866d0f6a1edc25b85770a6e281402c82930d453e3e3c58cc90d923f0c40a80c7041640043ed884911161c443f980f90fba006c9b9873d225a0efc1d3838b00da3c04306833704164dac2e685db143e19541af93571dee228c1fa8a9315320544241893b0d2217c45b08bb5214e2e8a364cf8f12221b227c7c7110f16031c105873d0a0e222a364c0c7041640043ee87db0f7a1e2c89683bf074e0e2c388806d066e332447c88891092289410b906326d61c44aa880d3143e17841af93570b76424c1fa8f6915262a4454c8e3104e624ec36489a7115619a45c88bc71a4a4f5a063c7110f16031c00c91431f1e4334063884928bd450e063878b1537134c2798e8115354336063878b276a37d42798a9a998b2d845e48e1717692c7e9ec836a818f1e2c0638ca495371c448a18fc2818f1e2c38895cb018e2c7a4d3cb6f170e2f0ca438bb0818f1c443c595cb0672554443580c7010e269c94280f7048e1d9442491d6934f1c443c5893daab6269a063c7110f16572caad80f9127a031c4d3c7eb134e00c249ec765106e206400840f99f86205c49e40c78f161c44ae580c710d623e448280f906722a6c1d383bf020602e40a9815511452a6e3b080c710d61c4419c878b06b605f405c94d90132040c17e931281f31e2c38895cb1536331407c90cca8af0fec4555321882a0fa207cc7110672554404380f920c533163c58cc4a50b0ce40a6932081f303e43b0824728ae4a12a2fc7110f163c42a2bc1b11a5d3c067e188170e221e2c3b38c2d1792515c7808b93276a090c424873909a60ccc1d3957701ee34bc2e685db26bd3c067e1881517de1e2c388945f16fa33245dc8767042e20643f9836308760e34123912d077e2d940708f01119d517e76b884921e9515e445891106fe2e4c44883bf16ca2f247718bef07722ee421d838b0fe6233c5498e3118a545e6445891122f24d623d2c7a519d9512e35d8704a88b30346f488cc9ab708e46ad4da191361a0c6d05441a28a136c93d4d71914235c2a1ecb930d2e2e42a1dc9e1197227947188f691fd24f5aa18cbad1752254c5d54ef79dee4e9c467542b8682532aa07c4c510e9500e9d68030a78303843088192a30b1f4c8c253b78c5a57ca9cec21300614e56a8f8b9e910b1ce444288c8a6fb1f6c94f537b8ac221bc83e53779226369282bc66b2a810a765f78615053a415a913c6b9244d4dd688a80d1117a363c962c4db0bcd07ee0fd9535170507ee9bd863d05820ccc1d98a3b11221db443d8c0526ee07ec39184cb222a034445e85e683f74dec31e82c106660ecc448876d10f6301447889090e3a26449ba81f503f60d6496285471b1d4dee9bd8c0729ea55b29bac66b0d264dd29bdc693152257bc7e95377874e0ccc38e93110f921f2c34989910c7a0b0448488f1258a19ac9bad07b0c922eb409d889b082e526c1f88f4b06b14b165df83a706662b4c5a48945129257bc603869315a62c445a48fd31fa24b145fd8a931532085c10e82211c5a0e041c288112a9610b406a8951125206ec0a1819ca1cb575c87253739d7a14fa9a5c1af0da54d0e0188d31134d4cae3198104a63b21c443984c8820b04141e080490db3034409a46d38da601ec36c4105a51e0412973d3c117d107266018c4917f9041608283330c660f0406891d90bc64d542b294a0820b18cc1e0812501a247640e485e3294204142b292e68aaf01ec2ab52f190f23022973c33926a94b9600c8104a55321ac434929589e6133a77ec86d10d23bf411e8c76a46f0c1c21890ae9d131c44744470f9182158c387522b8b16165c3864a1f81a618c426f8caf19ba082c2de85bf143d475e2f6863109be21bc66e51cf81a60efc31a91d7027131c61c6822318e238da8cdc4211212230a343c6871b1d433627c95c2a0d30cd41ad914d01a6411616980309aab159c31885de951f1b742f48be31f4619a470c4a839506212446349b380f62e92398c72b187e061c698455b9216411226bc89920d109d6388887483234b6c35b807d0322135c7fc4191913216ec33c86590ab635c40c8852d00f61834991909b0ab21344834940301564b9413a87bd289e10b4ae792d289af135c03e855b113219e46b885bb0cb2064454788790e62304c74692b306ca2a4c241919a8e6322642dd86790cb221e454787312566428494d8ec88e6316ec1b28a931b3621e4866888289af01ec95e419180f6247433c889900f618aca22909b1d921564268906902f602ac044808b083609d40c8957e80fb01f426b8731173601ec6058c030d220d945498483181251044d9860d0c3218cc6aa8bd09367)) (q (ReplayFast.packedGroup 6 0x43ac47d8e2a83af1ab409b90eb122a075c44546db957a1a9475641d78026004400a879d03ad1ab609b863721d504de1f28013002a0044020803b0dba04dc04e87910d5904de36e83e5002600540088041007604dc356c6310abd04de00a801300221e743a181370db21b7436983e52ade28ac4138eb8826f004c008801507ca007492b95db013a1ff436c86dd24ae0044009801507ca576c04e8a630d3a04dc020803b0d5a23343b68a930abe120c31e951b1436382c7f946ad8db2298c92b869d119a2a4c71686d914c6552c34e80130022005409b89cd136a35bc02f88cd0d5a2a4c24185f30e9a31840c0438788ba0e1a36cc0130022005436d43e5802a004c00886db00260054008804100761b6487587a30e62026ca8d8ff314c618c4047852724ae27b44ef85bb07ca3e3c00a8013002200ec6b785dd22522b3450d49ed802a004c00887a300760104318852709be1b6487587310136023c92b8a6313da546c7f991811526120c9e08f0d143527b600980150022010401d86d921d61e8c398809b2a363fcc09b8631011e1b6c294925714c6166c21d869d2a6a286c0e18d691ccd26663498e188e6318c49bb46db8c361b6a36cc637133104de007813714360efc09b8a1b0c1a00540098011007635bc36c4137826e457c0088013002a183400786db14c6010401d8611133243aa36dc5b918e904de417800f0c1a004c00a8011008200ec09b86db110e149c2af95f309be4a8a36dc00f002a004c00895f52652183400980150022010401d86db0e62108c6c7872a8e63003c00a8013002204dc6b780411956298c87586110e611b6e306800f1bc238ac04e81371a02413400a8013002257d4501888b1ade01046558a6324ae1b6c3fe89ed21d6184450d8faf00aa4e8404d49ed8d0651249c485df0bce21ac096849c826f003c00a801300222b9c09b809b03af09e49514137802a004c008800f1ade017c09b8181994628da09bc015002600440078ae714062bbc04e860d11221ea4826838d0626088c09b8a1b03024c0c92b4181801e004c00a8011008235bc5538cab21d61844531413788fa003c30680150026004401d8d6f026e04d40da818103ae2a9c92b8d81087638c44f2848c93331e8c8804731877e286a394c72b0d060b5461f44238b5e3d6a007d04b0026004400a887710f228ac0079434850b1a0c2f0400f89be01040408085010600ec00790b50c561a0c6708cdf1676149c29185e714c621ac3b687870f321e842cd8731117e027400e904d24ae026c189803f8d4a1ff474888cc801f137c0208081010a020c01d90eb001e1e649be87db0a4e14943a088690e2218c430c86330b6227e404e904b14c6286c04d92e90cca19e46278b3b041e1a4c82687791125003e0428083010243ac26f804100763e64531899910d21c4400786650cf2313c3458b3b0fce16dc39486930a4a183431886330eda1e848258a1b209a224c1cf809b1106108c53688c3197223dc7e99256801f2664388886f10d2137c7cc800f0082021401d8c170bca1834319803f0b6e149439292e8807f02ec01e8081010a020c01d803f0fca231c13c8e3519420d5c1a9910b050a453a4ccc0850102020c26f8f9914c643ac007803d26365254034806b0fca4d0c7e0873f0eda1e843ce809d0aae41348258b3b04f238d45898693013627b41cd899911062a4c53693c91882225c76d88c7146e0d448a75495810a020404184df1f32298c00e90eb0082273401d89b50b6e1ca4292860d0c6218cc3b687870f42412c50d809d0aae41341cf8b3b110629d45368a47038e4a340c98cbb09ce548a98dc4df189e1f9c9b24f99a1421864345872899bf18ac66f49999b36020404280830c1e220c43b877514564df48af4975877a2bba3d2cbed292a16e43d28975290a1e2c4cc8f990bc11e961de87a52635309e30186070d8e1b0c2488d6f1ad6526a4bacbed292a557c30d85b912ea1e5c87687130e2a137c6138a2a93332fb4a4a861b11222dbc3328c0d17862e741de804b1d1a38ec348859b13323dda7ccc0cb011e53ac6648bed1f32525636e8a5994b22f4a1f7c1af020217fc64643e987de21b41f44f158d023c52a45c9ad01a61332a43c9e119722344969548592364062a2fc333237d517630081af2b854f5eaef95c3035e181a72ec3bf066639747ec81a32bd125ae388896b2327464c3b353bf88421f6c48688c2a74f2e8c1b58e311526259a386c7050e1a4dce0c281d2a65f47dc2f048098a6620243da532d8b7a13642f2805b0e7d4c4e1da9488a50b2ce403d8b54a3af1a743498b9f00f62e428bcc89f2b3d450e0e0816d091d3f3e7e78a969c1b1ff470650c58c5a4312866c0670d1d42c69e08b66a04f0a641ea496f87f225ba800cc0d0d2e2f8252cca5916dd26664cc87449f232ee45c98b651b922e9a52ccbc314b22e727b8c66d17de2f145cf8c0d17aa2dc45d98f4328b903e66d680f89e0306b47224acda97a1d2252ccc0d259e1b1207cc05701f11b16a5e874481f3023c3328acd29d61e2c664863121620e2c1df8f0101f22dbc5c38bc3173a296460681c308764b3c5e98d690c2203844b389e112da2a4c246811d1c6209541b840f98c623c0485883bf0f163324a7586691ee21b147d18be317222f1c5b18bb701f252f446846c58cca18c47808f712162) (ReplayFast.packedGroup 6 0x4454057847501d6424c02b847b077202d24b5cc4f0ba647ea23dd093222a02bc67980b488eb02bc44c80571f4602d4198c3b919e502d63a195932ac64ecc7e88eb71526563c7188e2d29ae54943b787bf016a3724aa340eba22a1d0c05780eb01a611d404481d525ea0cc223ac74301d6034c356806b019644542db847b12d611d49d6804b281e2c5a23ac74301d6032c06986ad00d616dc23d896b281e11d223dd11500363d34103850300960d6429185290bba221c46243318e8603ac06986ad01964454057808b08f625ac7a6804b040e0d641dc833113be19e42ee8fa3136a57ac16b49b58e861ef4ab195932b0e3c244da49df8e8623144638f7d110e1ef47d195632b26561c72b89b58e864ecc7e88a93152a563c7188e8f29ae1dbc41d46ad989e00c446386298ace177a23dc0af08f6022c3a1911509a213bc2ef8c4f08ea0d649d692390096129c2938b170eda166c95295630fea509c77b8a951d1e1efca9e447589a21d0c05783b9077a44642938b170eda221c2cd88c30f7a4a943fa94271cde3bda075d115015e0d6c1af909b0bc2178c88c8c4f0d1a13448e58207110e25ac63d808902ca516a057c6ad01d6277c31485c5140626d44788909120e0cd420b889b019633d430d8d7b08ea4fc471c847907e2022c0578e1081d718a44da890511e2242419a841701d62f3c5da8bd50d5a277c5e5842d01960d6c1de8a2b8daa2de250dc3a706b503ae07586ad8c5226d419a84170b7e032c67a835b0426222462785e081d726d448388f114063e8c3148905051a0cd420b889b01d6277c21686ad17de2dc430885bf01960d6c1d38889173e17843328e18940718a433c8e011d163ff4a3249df8c52005c19a8417113629ac05594111b191ab67d18017066a16fc065835b1b1a0ef41d3888900d649a42f0813b0cca559c4ef8b6b0d5a2e624efcf1b15222a644c8893b13be19245bd49df8daa269e9058b668d5b184470c4629934e38d44da84170c5234c43f280d320d22ab444487370bcd18a64ef89a71c6a26d448286310fda26d414685670ac64c8c314804b0d5a221c29549ff8c624c8a4f6c5df0bc2159c41249df934e38d43de89b5120a23c44848907051a0cd420b889b00d6019c16487e7294e41a457f83f10d0e03ac02583a7110e22240ae84910b764c8c23c8e71011657ec63d855f2ac6321c27186912b0e2e7c6038b892ad230024d3c9b5120a23c44848907051a0cd420b889b0cf23d4c627868d294e1a2c16282a300960d641af89d712d60e9c44485d3134e39c404484c5295926d620b889b118a277c33c89b493bf105c44d88c3118a15a413c8335002e277c01890f70156472a4efc067031236324dac4171136230c46283351ea60b24627428d882e0a324d3c33502c6526c23c8e6a92d70214041808100391a1e19a841711361a1a36cc3f1293607960f28f2481d7105c075828d877e436a075c909120a2d7c1468bb701d6199471a86290d961ab41d38889171a3bc436c85bf19191b6648488f1178a241c5dc8697120a0cd444d9017119a4b4454991a1090621d49e085b917691ab619a841711360d641ad8af71c72034c343d1f515fd18a619a841711360ef47a693ad06b6032c06990f702c6021c0d482a715fd0a3620b86790b7638d414683bd1aaa41a2146c909120e2ee44788bc5120a1b2c3148bb50d3a18c433c8e350b7624244788bc5082e426c99180cb0ace269c83492d1051918a602586791c6a24244788bc5120a241c20b889b0c3644142b3851320d20e9c5c6957b0d224b42075c89b082e24244838bb911e22f145af83350d2e1a1c54889910c9203ac09d8bb507e2526c7358d7b1c7211d41ac83a708f103ae54984830c6218a407593c117191a1e48488f120262f12314c6110d2e0cd45498a91090626449e08abd0c922e3406a813b074e328c69783f115de07ac01545138c3613e43c88e8d07cb3e742af428d874e2e3213cc335082e226c46188c51a621f9c0bf936b0416524a0ebc8f1112e0ee48cd84212316374ca93863703ae12ac47581851f19075e230845f094a12c4167832c830354043148e5d01ea144c3044137884e230a04ec395044632f204dc71b1c9d017e3fa95b8808323d461f8687118500ee1118a75148e1de43a6400f803a003a00ac89713f1004e19487a71e09004600a8013002200ec13c8a2a8077007443b904a803b004c008801507ca00746b7813721d6075c04d818124ae562c7f9843b008228ac483828d140600ec83386d5209900ee00a801300220a345018d6f2b163fcc0c0925703ae026c1f2801d0076017c04e87fd230653344ff428d826e43ac00980150022010451589070302495c0eb809b1ade562c7f9843b0db2298ca968b3b153e2a4c7188b1b2052286a020c18124ae075c04d8d6f2b163fcc21d8013002200541f2801d00822294146904d071a1ab44da896b2b5a02724e6c2231b7526d63ce86ad914a0a34826818124ae075c04d8d6f2b163fcc21d8013002200541f2801d140644947a2428d83ae0f9400a8013002200ec1de828d0f3e4ca20c0c13721d618dc09b90eb11f600540098011030234144ff41818026004400a8d6f00be060436c8a63026e43ac47d86ad01c20b0450d46ad8d5a027411181d701360e340098011002a0f9400e877706de2b144e246ad826e))) (q (q (ReplayFast.packedGroup 6 0x5ec34348518f220dfa230c8eb08c2003a37dc0872ae91bd63cc955887df0ccc22e838107de50cc476924d103630b412481cd03c612bc97188510d021c2a1f7c83328264a6435d86fb0dea0fba14ad0e9052954fe44b8d4289432184250885caa7b1f1c5bf552da89623a2a93c2f72a9d4a661909298852b389c8198294a9d3117444b8ce9206623a435f82f5001d09760e190af1bce0974a7452eb8d064baa920c43108660fdc920552390d6174c46355218626070c3fa805f2a8a29745338a4f12761edc1e6920aaa370ccc9705193a3261d8a857c4351bce3f267e490aeaa1b0e4c4e644258dce109437153738fea31c2936d26d054d25fe210890f119125f62149372852b1afc007414b87ae0f5481b814b12fa25fc4948295125d3f3e7e790829c4b03841c98e0b1c4a3f1a8dac4832a7d414606690508abf0f942af86030c1202248da54fb8c4a1e7471d84f920c6162c2af5109a21219227d9cfb318ba4cdaa7ad1090c8d51963c29464a9d32a4c4b8811ea99b03849e0839304463d72a65c0e11eba4f02a64ce3717090ce619b8339010152f64a39061129a276c20483d7028a52f2a63c7c5052e1edaa5ec945129a3efc4a889db053210241ea5495885a29aa6c8cd91110530fea4a8427085234c461f5495912e23d4a4a54ad819a52b261fc27d187d52ee1898c70a95b0e941ad54a793ae231aa4ac8c3118a1f9c13e54798a0e1d9aa19c6bf28655196312906309f2207c2af545b912e23c49c4c8eb271223a2a25c5970da5512634b957ca88b23ec445543fa73a0d62196ce2527810bce25584b105e60cb2a1ac6932a3d50ce360800e86870d0c0404a8f8e5e17923a9c611151d060619983b31fb2463c3a98180a833068c0d083888fff1dbc3ff94791075503e19a83f0a813317471b45c58b8a170c040540391ce23a459181b1001d34962f885f50d263492a00c3a914994f66437914506a617842b285e2a7930c4c3be8260a7670f1467944778112022c23b447987e20fac0d48478a7431ff41a253898b2e449c36953739de2230a9a6cd3f269a4dbe2358469001d4d3669f88eb23f21b3c00753299076298437140c9819202026dbc4111b6d4c6e3398d70a5a351145ff52a398022f145cf8b891db62eca92bc333074e453c04381ad04923912054d12d06664d3492b914f01524eeca198c30a4af1c44693873b0ace44aa91ed4a503a947d648b936e82b716fc2de808110de137c0ad51b389e646ae268852084831c641208f870ec9468638b84ff2307180c35c915f8c0e517430151258f0e4492894d18d2479449630690f124dd442e2f0820522d9440639d87390426138401850f781a61a142f048299f0e506441485950c0543c62df85bd010241561059054a1d706b4477504d84fa1c1446085630fd9412e0078247280140a638887872025405e1698214a027577cae1432386462f627f9ca6110813e665fc8be50d2e2f62013c02715953e3e22a83ea9efb11540074ecb810e3d2a44ecc0b17a21b6c5ef45c98eca20dc41445c78b92171c04043238ef62f72042c1b11d95020e1da80850476159c2ae8569113a020c210832306b13dce4848cc69d7b21e45ec4083810a08ec2b38569113a3a041da8083046e080c3f4878f06520a1a44ec0cb0b7e1792041c0850476159c2ae80828647080c041c0810e2e16f44df40818102020a11dc3b51f2e4864a01408590e20cdc19c87952b9613443ca8339066e21c4ae58873047602143ca8e810fd20ca419c833710e2572c43983b5243213cc4df87632be2212444e40858f2a0ce419b88712b9621b443983b513f2134474083230fda0b4c042432390e621c411dc55d137d02163f68323050e08ec27989bf0ec63af4414807b0a81020e0428083001d227625881a311393d4e6058b6d17be2e6c5d78bd10d4a3c644154f458ace179240cc819102e003a782c6a517c13ade3d591ab0a553ace27b8f809d5b2eac5de8b971b922da266bc8fd19ad3a465b3877d16b13a2e5f2877d16f939c65ec877d16f539be5fb877d170d058636686cf09f205840074e67874a3f62016d44b1a061aec34280fd0059397643585df0bc2136c6b4c0d300610a2e1458ba1113635a270cc62b182d0a2e70c8bbf051621dc43c8bc31776225c26f8bc527b23974733888314f61e045de8e8116ed399e43b8bc311322edc44b8bc510d621e45dd8cdf17721a5c5c688690c1a2204876926f0f424b4272ecf731c3229c45df4e578f7a4a7a70cc86910ee21e45e1937d177538469b987049c131f6c0014e0181a218bc142428b971a502481e8869051621e45dd4abd953e333c55e4d6fa3b652826b4c87717853556436886b22fe49ec2b291b29a0b3f5462e809c99eb077c6404ca1978a01ec5db4c8d88da11bc704800e85170eec02487a104223dac896828b1a4e0ce426995ca98f71b3c366800e98eb476c8784b3b806a00dc1b78af096271a0c46242eb919a0bac4684af78c1e1b9a562c7a10bd92a9e352943e94c72e7c1a28b8e946f1e7457384df2bea4464295870120fa179c4378eb29347230439c85651345277e5cc8b950ede2e5a4dac6212be511ee237800e88eb2f2c5dd9521175102d688a8743015e02d444b88f12316015c46188c5009615a462791cb0ba6177472780eb0b6e32dc29140eba5ba23a42cb88ea816b) (ReplayFast.packedGroup 6 0x300c3b6886b10d201e45cd825921da137c2f686332b461cf48b685e50422082c069835500960204018956325522ff212cc76d1806304c60d83a31df901e66018365152638c43b68079062a2f7c44c92db0eda21ac43490ed09be18cc39e8b6d04220384aa88b8504b20dca18ac36306ca2a445278991131e2a642f488cb079621ac434863f062a2fd4876860d0c663d4a18ac8cb079618fc45188a5088a1fdc56b8b15169a21ac640915d052e0a646bc852f0a66190c33283d702ea52848f594bd16da037c0db806480f32ebc60188a117be227c605807917a22b4454a8e8f1522293c4c882730d4a226c60487c10fee2b5c5a6886b10d20c5496d926f182e43b45fe86650f423db43db864911562e1429782b302da56e42024315975e22845ef889f18162f445688a97146a2a44352889b1812183452782730f821fdc5ef8ad7169a18cc3158b6d17d63e8437390571156414c0e191310f6d01e65d783150c3201e46018baf11364b6c44d8c090f82227c60587f710d621a493790ed17fa1e84af18b85107a0c4c5e084510c821a44302860301fa4e62320c86d1cfa085c5714079975e227c605889b180621ac4348b9b0c3201e41b28a931c5a4b6c93790ed17fa1e8493f8b84862b186444d886b10d21db487692da80f318645d788a117be227c605889b180621ac43486910d523a345fe92ab25222ebc44f8c0b0fee226c60487c12bc620ec41e8b9b11422f7c58a8b4d10da21ac34886ab0c0a180c06a84e31bba4d445218a4b281a10ec2258b2b04e6293c4e4807913563db43db89bd0c8232141578315115608741fa836f25b20e4c5b655e394be296c7168cb91b820d94af0c4e31fc31a4474246238c463f82ad6c8f1112e23a23abc757048655e60b18874900351bc400543b867655e2613c363287517062e08c26a3db18448f6545b920a516a54dc01b1535558e3ba956298eb16ec63a4753959a1d4a14ec29d1815075e48281d6963f0d8c58f44fd835613f263ec77d18f95236482948ca8b30ce4a2c4d058ef23412653c611194d52b60ac95e29b7f18446df53a38b8a4e8a9a7c5c7269d51a619b95aca6430ccca5651a18b8646826b7c5bb1add156e341855aa32f0cd49904db38ede36ca81ac5c528d1399e03d91968b7f0ccc733433f8b7a40d20b1c5bd067d032e19e81628103032c040415382a602020a6c14d010105660ac808081f703ec04040c381860202062c0c50101057e0af8080815b02b404040b7816e0202058c0b101010cfe2df8080815702ac0404163867e0202059c0b3010102860508080803300640b14169803205a200bc01702c544fe00b816881ff005c07f4101802e04024c6c399227d162e47a858b1319576e35d891e819f033c34284df0bcd573e5f08bed0d262f4a968d00125a14ce646693e32671572e0828b6aab87578460655c198f6552400e55bf97da2f0c0e18b6eab6723f465849998c222662ad8cf4316be2ddc1c98b8cab5b082c0f94d258906349278fcbfb17562f6c5c08b69177a2f9c18990ae9427284c6148080888f111c1848f1eaac71ddc1478b8482ab0554040549b8bba56848ed535d914201eca4d935c86870d041a152278c3e489aa20c56726c318ac2ef46878312313c33c80cb058a1a1a8dec4211342230c169916c830b15a425584a9030a0b3c018428d8bd21b74349828d25914126210808311853ee62a890489d5321c41c281ef229d2a8e44b80d11ba60edc74e91ad189d0a3603d8bdc83f7473c018418181a24d82082c1050afa2f72082c181078a18f47548c07020a07ec31f95ef112245243b6956317d107ee0c083c50c7a57bc8ac8bf31f7254d4864833317d207ec5e780f5231e3f648a78493154506060c088a505190f1e19a944122250a36a6c942283032efcaf78c052b5a2f3c1e38b831c96540414688f1120e06046038be917320e348de86910d2e0f845ee5455952223428decc0717f62e648de94551c663142ad6cc052b3f17a45df863d051a1a845d688f1120e301c9649083152638c49ba95ef17f60ccca9a94d6a69b0ecc844523b913e4d327acc7911a0e457c077c0ef247534667ac875501de181a22dd25108b61d9c809837d1a3126a64f789f11352254402c8c850d3241eaacac5bb23b6177c2f0907509b62092897c0d1225d564e3188eaaab172f9c4038beeaaff41e4abbc87b132955b66b2956d1bb955d630d8d232adf22441e1891aaadb1a44271920e9d4321c47508f58a45720643b451d79726475c5c74dc5914237128afd15f1aad129625884a9034612921d8c3b11d853fde4838ae09eb31c5c38c8080940701a477892e893ff13fc7ac44d7940627fc26b8ff6a1f323ac66a90f908d6003a8f6c6eb1cd2382a860c8f11a011f9e8f68c4f0fce4302708c7971dc536f63fe8dbc939b10ec4e6458ba456162c7084fa78d9a3e9aab4d2f30a0237c2ab3cbe50f7e2fa2ab1cbdd0d2e5092aacc6971ac947b644d91eca3d714cc8f5449d8c5a127444749058f4624127afc383070255647af555f82020bfcaacc01704914e565d98b71272a2f12aa8c44518a53a4e5db8435174902e605c8080920b241465240f791d206c4749403d81ee00f28d3c445234d435686a8bd8aa8f1a94a8f515f8c4a1e4427c90870b2e457a597c89f11fa2cbaaa0c335082e226c55683f10156)) (q (ReplayFast.packedGroup 6 0x11c466493fa88e311c43f988a51ece20540c788770266571c149843b119e2a6449d8aef29d60e2c1df954311524164a5e4471914a21dc09995c705263d9c238818f10ba244c48893fb2b56550c49c94bd03860e3c4ff815123022a6449d88a9091127fe7b388a510ee04cc3c5885d1222550c48993fb08e2063cae38293127252f4566952f0b7227fc1c781c32b560ce4454848913ca309c71888a12372572406a808121a7057c05c4939914a21dc0998f670f16095a42ec47110ba434c7b388a510ee04cc3c58938a1a722940c795431ece21dc099878b2b8e0a4ca5e8cc91a464fec56694a290bb229443b81331ece1e2c3de90d288e33d9c452887702661e2c3de88f910ba579c180893908e252f2af3c8f9113e43e42c4940288e33d9c452887702661e2cae38cc908e2348ca9755e591fe227c591943311cd0df66f880fb06fa1c5c3b555e38f1e08f43b455c7914a21dc6d68132ab531e9c430558f8d8e1b0c007558d90be3d0441647c78f8e2fc2238c905052653acaa1847127f5558e71989ca985f1fcc36d40f390fe229409983bf114a04cc8488f6681df30bc303860301e603bc8094c2f90de30bc2e255438f8e2f92a97c7c7179551b6199946ca9df494c2df54bd8f8e2d9a0e7c917243212ac25481cf064e00c2a4bd43311d93c963c685ab10b92936205833509360e842288a4d0702517c1f482f703d63c944ac545fa8be069c00b545fa7ba069c00c4d7d920635f29f7c20706bd4e9e1928d949d871f7c94f4e6198ee0e02659c62f0bcd32be355843f11a12ece3c88e611c552dd6312901909f224542af804b07863b0a5aec7110f0a18c40ad90ec93670eb4577485183ea32ba180c3012bde26cc180885129d62eb4316949707722e841de8b7528be29cc4838bb30cda32cc9d349b390a218b45d88a3727dd2146a4b83b917424464a2f8b8b060221445d68905018e54ba428cb5d174e2144180882f1366144c5d149b3959a26644d9549795de0c02a2fcdad060150c61d383330702328c0d690bea6f70e9c199824326f504c6199813127a721d49d9c71701014dee1c08ca3112b06b40804851912a18b49bd88510601043608688a2993f18b464f86fca6f70c0444a862d22422dd49bd88fb176624545d0866d193e2eb451b93a78daa2ea29bdc30115c2225644a8bad01f20c0244ad37b112a2eca9bdcba7060201ec5d2866917624d1e4788c9ca523242464ec6311c55225644a8ba11b160c0244acba7193a2d749488b75241a35ec44a8b8aa5232e9c5ae882f06022bbc126804b0a262e8c5669290993b57bc180463b8c760b0255bc79719390c0655b8301263318c48d14ab786022adc98c863115ce137c3ce91190a56149c2c394510b6e4dec2f653198602460e3168a36956f023c8c18b7517164c644898ba1071a24445d3866d17660c043cb8bab044618c457384df2232149c9d384e3156e36ba98cd5f50601460e1de9182a55323c4afa518395ce0c0249bcd651526120c71685f7126e36ba896d45f298a44b48abc71301010c0602b83009fd338fc9074a7391f6225c24e43018602023c5d4830114e63fa43188bad17564aa44474fe99ce60c065d48301120a56a255bca4b148e272454a83711fd23da2180d3ef17620c0426b8ba4912b2b345d1430197564fbc5d88bb3175a1ff45d4876f0602183455b8ba70d2e455c466890919622a4c7168894a2af2ecc5d593ef17620c0455b8ba7175a1ff45d4876f23062a5474793192a6a455a98ccbb3174e2eb43fe8ba90ede2d743088ba31af6455e3df94ee86034fbc5d88301174e2ade89989070c5a222c4478bad17561ea4954430197662eac9f78bb1175a1ff45d4876f0d2e23345498e2d060224243188cb1112b22548ab430197661a5c5d58bad0ffa23345498e3117522e8455b8b5d060235ec5d18b1b241a2e2a55bcba9175a2eac5d986970ffa23345498e2d152a3a3c54b8a35263219ac5d0943109c61dbc7ff8483156e2cb457a953516ea563ca77831328e242b472c87d510862e8c84789490326552caa1531997422eac5d987fd0ede3ffc55b8b2d15ea1b9c37181c3038206ec2ce8b5d192254d441e8b750faa51c484752a997421fd45d487bf16ea5464948c3a7171547d631e93b2a3d318d444851838d2e4ce2257c1d1075612ba4d9c9b3176544c619c835e94e723c4ad446fd8c4a346c02590191c761e4427c837f0abe1bf42dc8f3e86032eb43fe8b750efa0c4c23e8ab715ea23345498a95152e2a647168e8f146a24eca3894ef1086415c90587d52b19004e22e83a90951004619485b50f4e004c43387db0fc626b453991f5039e165c80384ad06020042829ce01204f47a410581629ddb10fc7764efda86623aa642c77d062636640b88eef12a2461475a477b972a1dec5cc4b2b8e2e1c649dd410d8c2e0434358867327a64d1a4d5c86b10d2249630c90ec862b020c87a4079862a01e45fe4441925224944aa8441204d190631990ec862b0c54601876d10d21ddc5c284df183d01e618a80791816225c3b6886b10d2525c26f85ed2b461cf44df95990bca082c040431580f2302c44b92da84b321ac43484f90c3e460a0a6c03d029a02e203cc8cb0eda21ac434825917a201e49ea86a50c562f7c876931884b31db4601886b10d218648768c131a963a34aef95c680f3) (ReplayFast.packedGroup 6 0x25f474e85b90f7a51447da88c50d5a19941698aeb0fea2e0c5cc94dd04462714523874f09c6148c6558b1713ae03fc0584aeb97f62b3c5a28b0d17b62f9c5b48b9717021fe40e1831324162a844f189e10b3e2644575896f1866051406e895a95d735e45754f59989e016c16784a49e7f3cfc6d04f4d81be01924f4d25f13d13cfe6f488f1124d3bf606a88329d370efc31a91cf225d398e3fa8c009cbf227c7284e4991f61c9e39385e29bd31e746f494229c5704b4ad983ad08ba23f431288e911da21b47af838301164d2a6f4c79d0f2236943fa93f89b4b2ffc3fa8c049b43301c3fa8791180134d63168d7d112104c609893f094ab37a45ff46218c42170c79f86070d7a2952650cb9317de40ac61d4c8f8fee457262ec8730bbd2e86481900d1df92ae644f9436956327f41098d410bc60d6c522c4d9067127f61ae89fd06c1221643b8879178622145dd484f8d261a7465045c1948a4e82166ccad09f214a41bd884f0ed10a1e3188287171a0dfc3ce84d727e50a1e3188bbd00f62f142dd8363059a2a4c7188e2d050e2ed42be80572b622ddc1118b1f06020cd4450887515621e8c44893d90b82138c6d74ab1977a2efc80a94f2859b01ec78b8bc4850f01ec5e28483050e53445dc869d28c62ae45af4287850e19e45e184df27cd0a1e5de85bb283a323c71883630b7601ec5e28b5f01c2136c31884d10062178419c808118ba081c5d08ab12aa20dcc1ac912b2b62085c16684bb050d323e2dd80d30cf63fd262ec8a1066a0d8c2dd807b09b6451462e815726ba0fb262ec33506c6451401891151e9a0a8c5af8b772b621b240708d3495630e2c1df955116bd2a3e19a88a1218a16ec33994d126364adca9b80aa94e71e446ab886f1eb1286e1998a1a93ff02ec83849fd90e24cb419c4885910a0826627842704112216813888511cb34c406984290bca1cdc26c9130910b409c47284df0bbe23ec39f873906ae0d3c44288c91c9e337c3cc891c91f71c548ab48e5a04e400a104c68d189e34c4109820906be21c419c88e389b21cfa104cc4f04261a3469885dd04111f9e44d87e7066a238c62788b90426529c1af82098e7e08248ab48e3866a226c3f390271c6a1f6c69887e5123a034c9ab8a8f1c9d1f7e44f83f28fa322841f9446991ce23a42348c7a8e1b50ccaa4800e8de33174628440f8e7a1d0443487150e261fac3ef840f02a650da2c5c17b28bd04b631b812d0f3a511220ad4ed1cbd04b620a830111f618dca22876d13fe44cc4fe812d286620843f98ab1191e358443d8a731b41105689989fd025a50cc17d82ff11c6239447d8637111e5114647833507d6104c1a88415231a1bc47b0412d8c6e45244fe8da50c6e23ec89d8e2b0e1a04b431b88fb196a449c96e8e490b1504b6096870d8c6e27fc47d8e2b227636944fe87f31cc61f4423585a90c761c32731c8fb0c6e38ac89d89fd1b4a32d46b092dc9b4b27f43f98ab10c6e23ec475889f112e511471589ff06021db46b0887b1b432f0c5ce8bff170e502476d49fd91f618dc44783bd071651146b08c8f229236841808ab122761e446d2887b1cc656b45e18bff170e30145ce842f13f9398e47d86371ac2323c558887b1cc629cc5ce4e638c6e51143c88c8f156221ec7318a7317fd398e47d8c8f227621ec7318a731809398e47d863722923584a22888f077a1e446478da5071621ec2168e628de31bc428b85e70bbe0d2443781f302c5398e4fe8a73170d27f64fe8ed29b4b23ec6d086370d76398c476914b1e7e3c4c28781ad0e19368644f8dd911ce11a4a194ccb912e498c07b94bf001d2b860e6800e825b1a0c44b88fb162629cc31b888f1b42106c2f3812d0e1d2ac631b88fb229235844478bbb172a0ef45bf8ccb17ee36945f98ae115622fc4079955495c3332c5fb863722922eec6d28bf311f6223c1de8b7f1ac22e5418083fb15ba2b845f84da591f644ea688cb7f17764c7c8c38a8d1079332e6478a72958347e477e4ab191f6227c87c95ed286527fe31b8d10909b188486447c79c0611c6736834485272eec180938507f6495467e8a9104e6263ca2b818f8c860f5a0a8c78b12260eb437d845d1d36054443683811ebe09244768101109a2b020a8d3331562165c9a540f3914a21dc099815101e652f20a8cf67114a21dc0998151011e063a0a8c151114a21dc09989ff27f61f1c7b38471052656ac1c78da51222550c308952f00ae54f41118cc1152638c471683711b5e035466544719ece229443b81330f460544306837e82a33d9c452887702661e8c318837f114a21dc0998f67011e063c6d289112a86041c4ff93fb03865704238869702a21a4431887a311220e2c149957b11420c046138e1c88e3229443b81330c623d9caa1808f031e11c445386e6ab8f228483a447193fe3d9c452887702661e8c2388a2d19720dfc78b55c1914a21dc0998f67011e3694488954313fe4fec0c7952f159a0a4c3d194978c620dfa6d2c8a510ee04cc7b386311b493eee63d929b1f76003a921c3bb225d46ae27891aaa4631ae494d4b578d7a2d5a82cc3a52225365647c9405113e3e9cae04d7d897653424ffc8a510ee04cc3988f669273138c301485d922e0ca42da8d948f8f11c43e34295876a0ca422e829524620ccc6be9497070207349214471914a3d9c43b81330f16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee4318916f078537d608094589bd303445584dcb83860e6408e4d579aae44dc3d183c29b4306a400b4d5792220f0a684c9050785336e43d8b7e88e311c4421485187d61194231800e8787214497f83c30c5a241c6b09149015e301c44783bd1fee509a428d18307870f0c4288c73abea3abc5734851a5fe0f0e1e18c7310a2015c5c4485198020aec8fa8c070eee2f1474d831319b62fe4573954d025e21446384cdb8c6a1efca8c8b9f06664dd46b04c73878630045b8805719b634246008c0717121ddc5f780af06620c045e28c73284d336e26b805717122f8c5f786930c6202bc198830116e22fbc6038777178a2eac639c39906fe1e745fc87bf2a410f0e3c883c2968b037c06d8c34936b24241dc8421096312a425881a3092e07521e1c4d72522525c1e18cf12232144a1e1cbef17aa3e8c63942bb968a026409681bd0c5a21ec51b8bf8837b2d1404c812d037a3fdc6064099878606f45a280b10fe602645ea82bb17a63ae444b88f1136a03dc369808b2bbe477c38c8df5048d11a61fa8fd685770f0c04c81bd01621fcc4528a732945026604c83bd15de06f204cc2bb013206f45a280b10fe6327453992fd11fa4f9a04cc4690132336c03d82bb037a02c43f98a731aae368443d8bd916ce26645ca4da18cd2363643d8bd89aaf0aec3f980b1037a29cc97d4cdb857611f445281bd1113246c64e4099857611f445280b10132246c9da4099837a02c404c846d08de003c8ef837715dd02660de87f30162222443487630eca3b7c04c84f3048600f46974889837a1fcc058934d009623a44778cdb10de1c444448b2b27e1222643883891f7a1d7c44483e499b71fcc3b1876509e6090c0659578857706f45a28cdb1b5a0aea646cc8d2495336e03d84d718190aee05882bb19b618c41964cdb878606f45a280b120563e8c7b98c73abde02bc5d5cb710c224e5215dc7f3016206f415d8a739d761fe6318926f09be058c0f18d26857736843fc83c32b9e2f845a28c0d016206f49888c9d11fa2e745e18aef071618c45fb8b5116322b6c5f695ef00ae44645b795bf170e39bc9e0899923da0c4c50a8a1d0cd6199c2cd8a3b139224ec539852b091e0aeca584a7381c20e3c8798944936b3ae4ad688f108da06c4446800f06ee164c3b446ad876647a21e2c3c523d1100643887190e2e02047bf43c3837a02c41e18401075a0f145ba43c3837a1fcc1e1886f21150f0e35681bd0fe60f0c0b0908687870f0c356812d037a02c402584f90c4a0f9484346ad8d5a06f405887f3290a348c6ab8cad1d1a2cac37991168d5b0f0c0de80b1136a37a21e1c1bd0fe629ca196c8f1111506f66d087f5168a368473181bd1b4a02c4478888b0c7a2d146d08e63037a02c46d288f111161fcc75c888d112e03dc0968c73065a02bc1d380eb0c4a1b4a196cb6900f62f6c1c595ad085a3ae466d845f07862e5c63d8b81179a0cb476941bd9b422d1473180b10d5a34a40de46ad8fea36820dec6ad1b422d14731812d18e601ec6e58bdb0f8211a45b481bd03862f34308869313321b9c5cb8a2f04e62644a2b88ab0c922eac1fa813b12d111a60588256837b06f43568b451b42398c03d87f50f8204b46e58d7b1702012c20083a708d2515c2dc8e5f175511a65cb8da1168a398c0968c7316d20e6418981c301621fcc545893b230e123c2468bab07ea10b4312855f113e316419a8e6b09e213d443a930b016d06f66bd80b12a0236843fa8b8108021ab46d087c10fea2d14731812d00f6372c1d381bd172e00bc1804401816233c20decb451b42398c3f9886908d2316435687f516d20e64189886f016222241d38b97037a180c30284c501fe403438d41bd8d5a36845a28e63025a31cc0e187f5161a2b3c3fd807b1b961a446c68a89151628d449d8f77091e36640de84009b1b36843e08b451cc604b403d8dcb1b1a22aa6e5cc730cd21fd45ed4d8d8d9a31ec3f9889f08d22384438886f18b201ec1fa83ed186e4c2c7c58ff51b1936865a28c0700f62f740968be90fe602c46d08c050cd2572c6948bbf03863bb41bf860d201e2f3c34986e7145e09cc4c886470c921eb409d94571156372c5d6500f8162375c776c0b1168a301c6948bbf0fe63684602807b17ba04b45f486692b962e647768bad13322f3c43d8bf3201b0cd444f8cf10c3616e48cc93d91fe9261e4c389c69feb186c47d85e30e5e0d7a7b3c12d28c93cfe06a813b01713bb65cc8bbf277a0fec70e89e304e6263c9a288aa9b4304b444b88f11d7203dc7b980af276a03ac69186d2968b02c446587f72b962d146028da117323bb45e793b720562b347b9900e9ddb1fdc5a28c0501623f444da81051bd335ec02585129b4302c4a4b4b459fa22d146c5900e968b232c452847d01622d14445891b10f628dc8084b45919611f445287f72b9602c430d862d179e40ac48d8acd276a2e62357ceed199e1aba575c7170e320202058c0b10f223f42058c7911bd2368405886ad03af23c444b812d03ae0ef46e9919b22823d62058cda1025a1fcc6f488f1112e03dc75c80b10da63cfcad6847d015e4b72058c79d0f2236846f487f32b5a3ae463d845f0d5a23c472580b08d5b2efc3fa8bbc81631e446d08de90fe656b475c8c7b08be0b64478889708d20c043668f3f085a1a4407b812d09ae1db43d486250096) (q (ReplayFast.packedGroup 6 0x2c82066c36922ae0da4066833910f221dc5a08b510c4313646d94369819a0ccc5948335165a0da43108b5113461bbc59888f7121a2d545a487f7088a3a1c73688048ddf033419a8b2d06662ca459083690c422d443778b4d13461fe404a8093085e12344f28d9b2276220a377c09509ae2424478890716722cc45aa90af167918861b480cd06662ca419a8b2d012a025c37290f916920aec3e0884114b6188465c8b31187623f45aa46e590ee2d321b4c83f169a450441f8b4d1642033419c887306d2268c066833316520ce43fc886d10e621c43728a7711050da65a68b210c1a0da493546e5946a36ac0488093012e047406a80e1166a13fc3038fa90c16520c34886650dde1b9459e49a3819a093470a483fa2de03344368871049a025404b882f0576331c59889a30c4220fc70ac76d016918860668335165a0ccc594842f16420ce452f8a671c6224ec6e4920b166a2cf427f862093471ef43df87c116822d443c289a2998f1e4466347f9819a0ccc59487f907262c823fcc0cd04c62d341c5908884c70e541998b28819b013c028806f00e201cc02682632b36033443c8b4c86d318543418b3c819b013c028806f00e201cc02682632b3603340fa83690ff21df45a4890510f62d423fcc095012e40744bc8a5f10f62d444828b4905761efc41f436987162bba131c0cd1c2a0da43c3871103ea098c5a687f90ecd098e5a487870e221e0404a80910ece1d8c10b87f304c6539c4024e1586d21e1c066871109be3f04ad1916d1c2a2d34577863106aa179a70acfc10f7a0da45a484f7019a07d404a80970f0238544bc8a5f1089385604a8091203a098c1c583950736085c5948b3124a60e021b4c369018e2d321b4c71126fa4502066c0cd169a0da41ae835f07160ee41df83f516622c84a89917113ce2d4474790f9205e2d221b4c0cd169a093405d915f1642012c70a860d22e20da41dc8e9886d32d4487c8b49205e299c49d8a5f12f225c404a809101262cc41cc81152a2651ec1fa83fb1baa2cb4594843b06d203845aa8267166a04b4862923aa2e303345a68905015e45c45a48b2d166240bc1cc8a67127651ec8a5842f1baa2ca28b8c421283538560668b4d1c2a40bc8b7cb49120a43e45a8502f905e0aec8174e15a2be2c8405d80cd169a013c039805100e2013403780910126297c4b8811f022e0e2c1c9839901aa0d645948b311a2610842498b511c2a4322817c095012e210440287bd0f7e1db48178b40a2bf03348abd5ef16990336066914190ee2d42066d149228244ec027807300a201c4026806f019a44da8a5c3f50842544c598514987160e6c1ac84211661033638880bb0122024c8a48a771b56047c59080cd1a621e1c39d514991061e049be8b48a28344ec8a08b21073e21dc5a88c2b06be2cc41fa84270852544c4f28d9b10f2220c5a0876d0e224d0a8a0d13b22822cc41cd887716a20d7c1fa951313ca366c43c888316821db4a838cc8a2830edc1ae513b809e01cc0288071009a01bc892913790f2566a897d2190d024b12845c6150c1e422c59050f980e601c40378051009a013c06390c990f6566a862cb3d16622d44417877d12362d0446594fb250a2cd4855c6691331422e9478b34a10f184c0688b20a0ff2c041a28afc9b4f0ccc8bd4ba1867208ea4acc3b512b12ade018918d1b4d0f0e3168ab6803f0f0c0a4801e91cf240c5d088e7103e53da61acb1515ae30d2473c8e911ce117ca194ee187561174a098e2711da21b440d8ee08e4f21bc393507180f62c02815c333231e00ac7ec501582be0fc22ebc5dd0bae2ac2807c5c7114241fc9a7500d8f06155a7fac78f0aad3dc619c88749003415c06d88009ddb134407d4191914a1084a8d819081ff3a3465681af01fd3ae60b1861924f642842f18cdd0096020401884f11d713b4e76e80b89da31ce4ad187ee9a13342496b4e638f0e155a6d9d027041203442f24d5781a634c2684c91d262e2fe4664d02709be08242f288fb01a634c46ae88c8990b03142f14c69913219e44634813a8e2204c21e8c689897528c86a86a5175721ec5f04adfa6b23e6443d9000943f021c91c4847908e49fa4fdcbdd0d2e2fa24a1d15f09f237bc2e2475396d62efc5cc8dc9179d15fe3bb8a93152a38b4747929d2156312a273cb8316d62e647128bce803f0f0c00f879d0c62137c5738a1f22321fac2958ed10b624e72174c7910b72457a00fc01f0f22139c1748cc90785139eaf786fd120a4bfa174c01f1b5a007caf78d5709ce135c97f40b58666465419c401f97f2355c5f78b8916aa2b7c58e8c010ee6398c5e280b506660cd45cf92a30cda088c1c689c51c623a3c6698a4713ca007c3a78e370afe0ba45ea875316e234247b84753871a18f41df8eab2122567c6d98c8485d3138c1998b9f071a0ce425988730bd21894787860709d606bc4fd8d6b1286041c1df80452122386c60340b59cc62f146008d5717de2e241748b9f071a02d43a98b7117564a8c8b8866d1c6230344f28d09920a482c6034bab815e4bfa3a9c625077e392c9ba8eaa816b4bfc31882e91cc630046ab8905015e02d41fa93a889cf2dc45ea8b9f178a2fbc7d18753175602bc60642e99cc6355c1d38d092b250096308877312f2120c71686a70326139c06d8b45004a0ba275cc5610a453abe2b08f5a9cc7) (ReplayFast.packedGroup 6 0x49404980490776072c19c833325ca04d204bc61315d2183c582860d09be025c31149a38eda54e242ec7150e263212311c0d10bc61c9c2f388730e7e08148c64097841603440b185e2812b21bc584873d02c6082c5844073866608f492583a3248a31dc595835a80e32f2c5b38db1172901be3b6873918250146043808910a211e2027cbdd120a2f7a026cf0517a500fe5f68be117862e745b7899917a500860068021214a011a006c623169a003459283bd007e2d443118b4d10f62b9c5a0403f8c462d3401f84d7167100fe3118b4d001a2c9401f90c116a900fe3118b4d120a2d240378071009e01cc026805110ba2d0c0068b25007e1dbc318952b168100fe4d18b3500de01c40278073009a014442e8b43012a025c01f49a3801a2c943118b4d077a003459286231a422d3242ec85d0c462d3400683bd164921763118aef169920fe0ab8d70900b186426f815b19b91fe643785c503c61cea386c2090bca138426c8d8f22611b9644f88ff2bca2c8c40d870c8c470034592887716a221e45a087a10422137c0ad82090e7a17ae47d85e484cf1e84108835910e230c419c401190ba00443f0885a84c7141c305425f87461e8489640938152024a066c2110ddd02a685e820302c5024e06890bd041a48ca006c0a9169a0034131839507360e7c5948b311642099c59a80930c1a183c8438b3d225e4162049c267166a097c0378071009e01cc0268051019a2d0c04980970bd62cf434e957c8bd702a45a6800d073e2c8443c88771682414c5a8426781522d34006839f16420e54594826307160334126918f2056078c8a4914081230cec8f2400d81522d34048800d2281024612f806f00e2013c039804d00a203345a180a9169a1de45a487fd100a297c52d8e2d1b3632e4441860d119a1d2c34885eb09c63a1459a400d84be01bc038804f00e6013402880cd1686003459e8689165a201c0488b3119fa3344133409184be013c039805100e20134037800d167a350c0548b4d019a2d0c3448b2d1a0a2ca440390cf167221b443587790122024c8a983a10dde02ec0fa901d133e269465c8c931b56374410b8381070a10b406a88d7022a1a443528b210c462cd2133c00d167a01bc038804f00e6013402880cd168602a45a6877910f2220c5a086e520a62c82006c06f00e2013c039804d00a203345a180a9169a1de40068cd314ea21e44418b410c1a183c8fb8209182d003612f80a9169a01bc038804f00e6013402880cd16861de404a809104ce407411181f516521bbc59887f92296105c4f08b2d197200323fcc06f00e2013c039804d00a203345a18095012202a45a6877904ce088c5948333203a07d4049835906be0e9405d8b210c2a36d444146ef8666108497046e58c26338459a43ef81aa045212fcb5504be2d24372927316a107461d083ef03a23b82372c0a90dc90746a1981d125310da61998e7e84bf02a45a6914101522d34027805100de01c4039804d16aa097c61f913684bf2d5459e825f166223dc0548b4d112e01bc038804f00e6013402880cd16861de404a80971ba6108484586651186523c3de8a9c84bf02a45a68b55112e01bc038804f00e6013402880cd16861de404a809107361bbc133825f06d11bbe0548b4d073601bc038804f00e6013402880cd16861de404b8cd312f2279c52f914b10f23ad45a087bd0412231a12fc0a9169a0e6c0378071009e01cc0268051019a2d0c3bc8095012e40740fa86ef2296097c4f346ef967a0ccc0548b4d073601bc038804f00e6013402880cd16861de404b8359074a1fd459084030c2a32a212fce8f19cd02a60548b51120a0aec0548b5104be2d54478806f00e2013c039804d00a203345a1890516921ddc4028a5f1c5a38dc4938b2884bf097c59e806f00e2013c039804d00a203345a180a916a224145a487770ffa201452d8cb90dde2d04318909916721a5c7e946ef80de01c40278073009a01440668b4301522d444828b490ffa1ddc4028a5b1972297c71680531c6e085c5948f471c89097e0548b51120a2d24039807100de0144026804f025a351c31b8b552b3602bc1988d53166219b436a40a980de01c40278073009a01440668b4301522d243bb825f166a1bbc31b887b146e2d02377cb49114a2cf43778b3900f621ec6398b408ddf025404980970cd21a4c3e08aa084bf097c4bc86ef00de01c40278073009a01447a790c88ddf01bc038804f00e6013402880cd168602a45a48777012a02441c583a704ce0da61118b2884bf02a45a4806f00e2013c039804d00a203345a18777012a025c52f82bb108502a60548b3104be2ca404980970f4644e4a8b92131a522cf45908b3516aa1a748f6425f815254a459840a981520e2c1cc83688153033412680a92a2651ec1fa83fb085a2cb419a825f165210ec5aa8d95025a23e444f88eb11d23ccca25425f866a375450d8e451a5e078c12492572776022c17b885107d222840bd8018815301bc038804f00e6013402880cd1686025404889e513c225e465c86ef0eda1dcc5a086311dc62d54054837f03ea2ca4111825e815301bc038804f00e6013402880cd168609340548d9d165102a61d380a88ddf25e44b8806f00e2013c039804d00a203345a180950122024c80e826703ea085c1118b2906660e9c651835d01aa02ec08a8369a122))) (q (q (ReplayFast.packedGroup 6 0x2e6c3fe8223088a234a35cce8d18f613e4367902920424ab2313cf6f0d2e419201ac9011f4e00d22fcd21d006117de2fb841d01dd17de1db887f0c6603440678ce5288e136c2f181631ef64b6a1d7c0cf25b103be96c8097867221cc3198096819f0ce4439809781a2387a04ace631da100e635c86bd001d00ce04b8b1500662cb201bc2130bae1cfa01ad413001d00ce04a8b0d0bf23f0401a8b050bf200cc57c8095161a1f6c588803711ee2c7401c8b010b7649bc067860d236a17da01cc5f90fb62c440198af9006e23dc58e8097162a00d458280390d2e0d945498483251a033e04b8b35162900de66485f8806b17e40198af9012a2c3445f886b251500ce04b8b15165a025c58a80cf15e20e4459d8097162a025458689c519a621e4584871100664df45884033806a025c58a80cf15e20e4401b80330f02386a01ac3af16322bb40778ae9012e2c540678af1072202545868037006600d443c836f1612271c8929027042236ac08d80bb0e190ebe04b8b2281df025c58a8b2d01de2c7403d8b01075e025c58a80cf15e20e4401b80350072380490b8b0515fa3d7494640ef8c4e2c1404b8b15019e2bc401b803508763a947188a93012a2c343a480ee8c4f025c06883bb075e18bc7008ab125b503be0778afc875f025c58a815b1349033e04b8b15133e21cc067839b073a2bb40548ae8819f0254586899f02c6090c04b8b1523ee21bc0678b1d08fa00dc01986270c262ba46378b11075e2bb42fc87811f823aec70d87bd0fe625e452f8e02875f1e5402483af2a21189e4cf89a30c4e2bb24d1c097162a47dc85c898514ee2b645848877204e2c624cfc0cf163a025c58a8095161a21dc43c8b19246a2c22067c097162a033c57e91f7133e2c1430b8095161a025c58a926f1349267e04b8b15019e47dc57e8095161a267c30a902515d1267e04b8b15019e47dc57e862715da0e6c04a8b0d006600d44cf8ae91b9621e46d58b0914ee1c44441876d1249267e04b8b15019e47dc57e8095204a2c32067c097162a189c5768033006a033c582860f0bee1a7450e848312ee2a4c6e5908310ee2ba457a8b19110f0cec20b9058819f025c58a80cf134a025458680350e2218ac3c384df216a1cf45808c2f012a2c349378ebb03c6058a067c62715da0254586860d019e1fcc2fc87110f0e49bc26f8ebb2312058a067c097162a269404b8b150c262ba43068095161a3f0485a80cf0f7a1fac5808b110f021f1a313c25f0bf32c2404b888686e323dc44b904881df1e5427c862701dd025e4cf81c7012e2bf401a803906e22c7403d8b01166217e21b8c371160a267c0e3809713462bf21b8c095161a1e4431b95f316320dc404a8b0d025a2c744cf8cb90f22025c85a8a730fe641fa4cfc99f15f202546c58b0c933f25b404b8afd012a2c3459e8af1133e2c145a095ef15d117de01a80390bee064c34e8b38968300cc01a81c3071e184408e499f967a267c04a8b0d006e00cc31b95ef29d6346c7a18b1115da386c51b877d16112cf604a8dad16192ce68388b1c812f025c4828095161a1bf404a95ef1619250e3c895d117662dd204bcb19012e0dc643d8b08812f025458687110f0a250c5788f4f012a2c340639119012e3d9c58e40979e9e025458683b915f20e2c01b803508760dc47188a93119e1fcc83140959672025c04a8afd006e00d46918d3b0eda0e2ca378a4b13920dbc1d38af09673025c58a887710f22c646648b0892630eac770845d18f63f6443690e8911b1b3449842ef913e102c19a917905de31ea04bc88d1612025c58a8095166b2bf48fb8619182e08245964b21876a099c3cd821124322a863ee8f34953b1c4c723488d812e221e43c8b14812f025c584888d16222414443488d911a2c7404b8b09006e21ec3fe80531632291c48480af152a2be467e8af4911b025c58488f1110f21ec58c4097812e2bb401b8033110e2c7447c88fd16222be43bb888d15d20e6470d899f192651ba446c095234a2bf2443c88d110e2b9a446c09515fa186c01b8035007233c41bf838b07722bc457c843b06e22a844e24097812a35ec57e4095812a2c8458e8b35012e23e4588877700ae2bb204bcb35012a025c584876f0ee62c4476b8aec812f2a74580803500722cd459885f9143a27244bb8b21163a04b45828095012e00cc445860d111a2bb43bb8b11299e2ba46e58d2915f12236446838b1e0e2cea59acb15165a02543b88b090ef22bb43ba8b1116422c7404b88f3112e1f6c460820fa076083c6274b21953a2c0401b803500721a9459085f8812b2a745808037006a00e404a8b151662443c2fc4b318d4a1a4c00f812d16090256a9c861315d2269430680970e3a137c04a8b2990ba43b254eca9d162a2ca4582860f00f62c7401c80350d3a17dc01b8b20965b21dc58c4b29953a2c5485a89a4964721dc58a4a9d8b762a743168673164a2c6443d8b22964b18b44838de09647305c5844a9d80f62c7401b8039153a2c8650c8aa1948e36ba54ec07b163a2c144d1c69d006a00e42fc4097807200dc3b68a9d16121d3c5248985012e2c5401a8aa1160a04b458e887b1632135c4d14aa1807200dc3b6874f1492261404b8b15006a54e42fc86110d262ba458083bf293d2a7604b879d1629268e58086a50bf1025e4d18097134b21e458441cb81a2) (ReplayFast.packedGroup 6 0x1fac26f9352899f21fc03d88770b7621e45fb8c1709be52848508e630c1a17945e992cf264a23ec2f8825f15c63b44271804b099e020204ac87710f22fdc43f85690cf6476c3f58c6f09be0252637c87111f6081241fc87710f22fdc43f883f18de034c47d8ca898df21dc43c909d17ed20fe43f887710f22fdc8ed821318de155c81d403790fe01ec96b887710f22fdc2168cc7107e00dc3e8938327160e847cb8ce10cee476c10992e299c316ec6548869271e3ef2654ce63220100de21685bb006e228432c91db0426504447d9122806f331c216938327160e847cb803710d2448c68982131c82476c32d40378b76196473a91db1f7a00da41fc87710fe01ec96b8cc7107e32a2663c33506664e2a654c07b10ee21e45fb887f25ae331c3f593af0f7a10b42dd88cd1522293c3db82911952458c3e888a100b61962654c87f00f64b5c43b887917ee331c3f593af119a2a4c241842d0b764e0c9c58ce119ce01ac33b8c750bbe32a43068d1301aa17f46cf4ce78fde0b4c9714ce18ace1cdc9714cc780d2034c9a984d90e6e0ce49ab8ce0907f21fc03d92d710ee21e45fb8691198e01a433d80d326a620fc39b8ce1a66a4e0a663c691085a21fc03d92d70b7621dc43c8bf70fd632a432c86630ce6016ca4d91db12324b3c93d82cf05923c2c8b184ad270532a6216807b11424e0c9c583a11a26390432d867300b624640c24c9195fe2e92642cf990c2e2f2a2b9c7fd0ae623345498a911c5a293c3a585771ed931de0af900e98df1c448914c618576407a62dc7130e2a031261fd1f301a61c324cec08b0752494c4ce4c3b82b6400a4d8c33b1362003a58ec20312b11f463e88b1d1142194c83a815f0b76565c96d4c2196ce184c5e54b1d984216ec3e886530bca23ec96d46539142476c33b865308262c72610c3350b76228443a4b1da4d250ac0404ae38416398c39e4a05866a114420583a12a36458c1c082f71e951f46450833525b616ec389887482bb16ec450808702ba1f4400d83352a9e06c433184c710e913062dd958f0982483a4d8c4652a9d1f461a1815d011216ec4508dc503621f44af594ac92af18cc2f348d3870a0e0c10b88d28f9f240422e88ec8f9b1f3c3e689448fff2fac5e893d50d2601ec5ef428f8f8220bc03c8ad710d225144a882990ffe297473c8b2316862e145e083b5051e3e0a3ffca4f0f821eda320ca4f19022fd436e889719fe302c09e8bfd1f821ef43db453796762c6446a8a91131e0f7209ec82f17d601e46b28a931c5a37042718a951d1e2a4452789910fee232c5ef886b027a2fd495587bf191e32047ff87ff257214d41578c3b0a6e18643014537919620bc09e92ab11362ebc03c8e7d1aca2a4452787f717ea32040ef8bdf191e14d43df8a931c5a2a5474787ff1376264456b886b045e2c1433294a0827b20bc5f580791aca2a4c7168dc1090639f410b87f711962f7c09e8bd10a6e2e143208b6d160e4f0444e8b9b01aa33da320c7a110d621a432045379aca2a4c71687f7105e01e45e8954b1022232c856929d045e21ac26f8633184108be5e88ad716da2c1c5a2889c827b138c465886b10d2137c492861919561e8474281af170a1b5c11185891736148c72c804a80131fdc4178079042e228409e8e8f107a294c00487b6827b2ebc4368a951aee20ac46a8bc1173610b4571400985ba22845d7859f0b3a30243fb882f00f22b5c43581df052e04f45498a91152e38c47168273149e28d43da8009096e37745fe853729422db44ab866f162a25144cb8231045e11324abcb6d15ae21ec4558bf507fe44942124537a3b621ec5fa84df0b1900263fb8a4f0f6a09cc4508baf0c7e167c2ce8c0915ae00243328537115628141ff8058827b20ac46a8d65089208c40d98954801322845d7863f0b3e16743fb8ad710d6293c3da8537294228144d88b6d00b21a8c0048b1d01ae02f40df813d014e255a61dc69117d62b5c44c889b17be1b445d785e909d627d483d8946986b07040dd8d97128930ce5dd8acd17c930c64948954985f3e445e44bb39d5a2f32469c42d11a52dd6490894496ab2fcc4828bf696a325444a2480196fe21ec5c3400d801a30d22bfc00d100100ce019800d0afd2d16019800d16890096019800d004926a6019800d13511106019800d08812d3e006803323d525be006896e969b00cc9204b49801a4612212c0330849052e019800d029507f600681fc968f00cc7774b43806600346484405801a10125a0c033001a51f259ec0331be5113e0068033089d2cee019800d1f6d2ce6019800d207d101e0068406966b00cc0068df89663003401990f2965b00345a74b238066402258ec033001a418258cc00d00663efa58ac033211d00260198008962300340198fcc925300cc494492180662482586c033001a30ca4aac033001a25524a8c00d00662542351c033001a1a8a497c00d125d2536006894c80b3003402c4949801a25224a3c00d128d25160068944961300345a34b05806600346bc4b01801a318257ec00d18b50a1e427828695f30e4c66d484f9772213c5da4af589a20202578c4db0ad52bb631c910c95d306a489f49a5870a26941c04895870a22541c0447fa31a35a423f4ad9a31a18ac72e4a738356512a4d2c46f0201268e9798380933f1e9c29046cf9826300c5fe8b851816)) (q (ReplayFast.packedGroup 6 0x70c83d8489091e10cc5a1411f90f221fc06092d31ba62eec5d48bcb08121ef45658037117623d44798be5181e2fcc0ba874713ca288c5188a5114be120483d869f017603442a48b67073a070c41a8a1d130a25dc53b811f099e4754a63878100411d1e43c8bf317762f2c6cd874716ce11d41ce88568e8f21fca5080970cb602a460d8882890321e45e58bf302ea2eec5d48acb006e21fc4f28a231462297c83d869f0a921d1c2408a6d038e20d45b394a1012e02a441ccb7f1836380a41ac029073a070c5a188388e8f21e45dd8acb0fe6133c41a8a6d1882071c94684e30e8e2d9c1ce81c3107312345a6848e8e8f528404b886f02c602a41af905903c656443b58bf08d3f2fcc56586e30dd6199c0da81c303762d9c5a18845024a306a267c8311106475432d8f64890321e45d48037144641ec52f8a31139e2f2c5f9817517762b2c43f84cf0a92120441e876d1826306c03984750ce3025c998448190722d0c4418433028a12041eb44cf8dc61bac420866703762d0a0bac879177615ec2bb856f0be228642418e8f14622104375931f036a070c0928b668183133c465887917522f2c2048acb006e14d4299852f01821d1c4d689f91a8605ac5dd9385125e2f946078de707ee209455e8a93152225145b38e31131e4c840718b95028a2cec1c88b1f044a2542060c0370a5e14cc29a84cf119621e45d48bcb08121ef45658bf32bae0d945498a91131e264452794c70f6e2c1414c829b0c8619c40838175128a2524071892112c6030405341758cd605d45f291c90d3d19c65e58acb16ce30845a286da899f232c43c8ba9179610243de8acb006e21ac29a853329422d9c61084cf01a626b45f995d706ca1b6c5488a4f0f6e156e14c829b1689133e43c840910d621b445a94a116ce2ea42f2835f0ace0b4c56c8be5104a454c9aa8b951c4a2dfa204c4cf10d6156ca50840881c7251458c83dd05320a6c4a880e31241156e01b863f10f2133c44b8bf90ab643545e5852f0a6614d44358e3517522b2c4bf8e01177624bc5b38c2121060fd44b78a9325d627d42418d9b17e63cac8ea877509d9156e43c84cf112e2fe471a91c3081225fc30b93850ce21a4474284e30ab621ac43f89a526a230e45f8467190f22eec44b8bf90dba00dc297853317522b2c43b887f21062a4454a89911d1e24bc1fa83f707f225bc9758059141e2fccaeb8a29134a19c432485a1028a2d0c42149a58eda0964609492f90f22ea45dd9083152226444c79385159600dc4d2869e881321e45b38037099e14bc299889717f238d45d48acb0c7e21dc5f28f991ac6209423e8421119224345f995d706ca2a444c78991149e41eca63892f1632276420489db87ae26961ea86431609209601b852f0a6621e45d48acb17764e141ce81c31bce2a4c54b8a991b3628d449d88830dd61224246896f10721fc2267c0370c7e21e443f92e9099e437486a8fb123fa4b4a267c879118e10845dd88c125d238d401b887f0a5a133c62b938525a623d46f18be517e643745e58825181e196c42b8a3109b615ac2cd86eb03862d9c472c0d112ad215e43f84831b36064c44180d5107f304c9228c1a904b21e45e58be5085a21fc2968e47135e528426d8b670bca15ac0e183530b361bac7028fbc899f00dc43c88c708422eec1fa8e3517522b2c2678bf921061a7c5488643131e264458283d4899f21e4463842117760fd446092e91c6a23d46f18be517e6133c43981630b72303c32d87dd015211d41d1823513491f7643f8b7f1836364232dc873073a0e6c5b380a916fd133e29684db10f2177c2f2856b0c1a03442cd8b6703860e744f484888323136c2f2403790f214b401b8191099e01ec2dd88990cf231a432c866107ea1a4409d865b17f238d4210869f97522eec9c283d71fde420a32dc679113215322cfc4351ff5153697484e10a1d133e0c8803710f214b45ec84cf0a1f409c10485e501a623ec880873f0426082c01880810ad6143c49944cf90f2137c5ec4191806e21e40c88bd908e7082481388e4856730fc39b85e4832314b42dd88990cf219840c88d3102f642720c8c5bb0a5a19e444c866102761964348907700f621e45658bf9295e22ec0c887e30fc212544d6890b1506215c4f6882517764d4c0ab8be50c1a2ea49c2908315262a4471884831b36263c1ee82910f660a6414d82b3172a11cc1c88d812372085c181958f001e2f2c8b3856d0d3e039425b8c3085671834199835f06b60e2c1d18883202e437c2838df0832352bc43c807b17f214b433c85bb11321964348887710fe2fcc0c8806b0ace01f4aeb8c7524ca0ccc1b2891d152211445278f50832321e45f994af00f62fe456585bb0a5a19e444c866102761964348887710fe133c5f2891d08fa0644169803113da20940b581570c1a454c5d48b95088a20ac5488a97131e28d41ee83d7056610244ed894d0b3e1534371419190fe0642267d4af117616ec33c889920ee198432c887710fe1acc37c800f1b4627b4150833510a201f201bc877006e2f8204ac339191500de43b803710f22fdc41f80950b76386201bc52d006e20fc04a887710f22fdc43f807b25ae133c9d787b30fd61f74069935309b21cdc19c935706be2ec41fa817d07aa196c4c7869128a9133e43f807b25ae21dc04a887917ee233c5498483099e) (ReplayFast.packedGroup 6 0x29dc65c8a3505d6415c212457990f218fc2a7868317e61a2c6c78c4f0cca2b2c43f889711ee20fc64c8aa30f7a0b3c16482d31ac61294aa0838b1752220c53686b92bfa2cd22a7c5b90d06313c3488f99112e33a447b8d3919322a8c475860b0c0602141698d6b0bb230aa0b9c87908122fcc2dc80a70d062f9462782ad0d16363c3468665006e18fc43f8bbb106a1a442bc8f990d32225c41f884102e603448ba861d0c06181425c8edd06724fba0b9c87917762dfc1cd8bf3263e21fc41f8be50b722b2c43b8b671ac6070c9128883085a29d453b8a7911de3a3c6d58a3512761fcc41e86ed0a12153c30c8b4d080e05cca398604908321e45f285b9049a485c1068b671ac64f1c1ce81c311062e5453b8a791b5624ec18589510c323c3c49f860506be011c4ff483590f22eec5f98be50c7e21fc41a883925a621045b38893107f20fc60d4841912e16e406891751f76025c2688087186e46641af816503d23b4a41cc87906ca2fca41ac8790b722a4454b8991146a1924412813b01a245d404b84d106be081c769440990f2029c341868b1b1e313c33280370c7e20bc9398bf91f3203043a38408904b20945f2440990f22eec5f282ad006e14cc2978409066a20d4a0582eb22b632bc82c89912b362d9c6b18a2f20ad20d643c8be515222a5c4c88a350c9204ec93480d1104b2d9c6b18e16881300dc297887917762b2c43b840917511d1e43c80c11776029c341927317f200dc31f8f99105e313c1568665159621dc44d8ba90a5e1026497908307f22a444a280591322293c52b8649160a1f6408fc14516721eda060c879014e1a0c5f2927317f200dc31f8f99105e313c156868b1b1e2b2c19389f9121a21b444d823b25b22ea4299852f16fe2d9c6b184a5073e0e845ca882b15262a4454b8e31132228d465e907b043e2cf2053c0370c7e102406085e9014e20d443c8dd317f210848e185b90e8e047c30688811ac617842ef890f22d2159c02e886d15b2134411d82d301021bbc07f93f48e8f16e42f486911f32321448785df0e0a1414301411f90f2108408f8b9522a6546c06982d321ba00c208fc8791ba62fe45f991c316ce21fc1cb811f11a229ec5498bf11b361d1a08fc8791ba62fe42dc842d088a2ea444d833514d6513c30c89ec814f21e406091c316ce10243de80371776029c08f8b95104a43746c788390e562f946b18841085a4dc457f82c90fd921060e1887917e60e74565887f244a2dfc41f8893110619ac53a8a6d14ee29e47478c41146a24ec1b68f2d0dd6122424680dd056e2c5241fc76d182649d427c882126d920e643c8bbb104a047c5ca80a70182470c5b3839d08121ef4565803717f210ec3a28da915262a447188a4f06da113406c95d70a6a14cc3db82e303be30c2412c879023e2e5405380c123862d9c5dd839d08122b2c01b887710fe26b4a45927302d62f946b18bf90a5e070c412843b0796521c244848d056e101a08fc0a7018217a4204811f106b26b406981758c324cba08fc8791776047c43f90dd1b1e2fcc5fc87bd0fda575c46682d3152a4f1c7478838823f0ccc2dc91c310fe225c8cc927321ba047ca4186bb18f61b344708d8921c2514402587ab0c3246ac2f083e50102180435a411f90f2470c5b3839d21ba363c3958be51ac620d2053c879177603048e180370c7e1a44053833302ea225c8cc811f112e21e48e18b67073a1cac4628be51ac623cc41ac1c30c3221e48e18b670b72178430186050176138c06a8b2b02322fc460895fd1d3e25ca0bac6910b7217a47cc8c85222e177c5ab86031fbe574a053c0370d2221e45dd80c1238617a4204863f023e029c44b88ad1f32321488b8f130e1206846c940a7806e18fc43c88c5014e23cc6a18f98814f21e45ca80370c8a15e434880c123862d9c1ce85b9159618fc5f990dd2142186474684d10bc23c3c5f88c11010202ec0698167006250ac29a81751106358c3958bf921ca1aac6de8a9315fa0364053417594ea291c49c8dc0823f43746c740c1806e18fc43c887f01821a4486a8fb125a61ca4a9f889711ea18ac82640c190f22f2c20480370c7e21fc060889b066a105c462811f121e27e46e992d917ca303c5f98bf916ce05d45ca839701c24f0436d8985188629dc5f88747910612060418c1a82eb105c44d915324b61144a8d8f8b1d962bfa08fc0c11136105c19a8879179610243de80370c7e21fc2968bbb023e2fcc24092d30e562f9460781750e8e2d9c41a8b9513aa25a4233807f071220de79182f71e6120d60e1839101c24f0450e898512ee272453b811d16620dbc8ea893f04b6011a3a3c89b082e0cd4068933129422ab40b18e3915fe503c7788da08903047c43c8bbb1136105c462887f1196247424080d10c5e2ab42f382d30d3f159c3f6448190f22fcc5e5887f16ce30847418b952022233436d8a9301aa366c41f91d4823f226c20b88c5066a21e45e5863f0fc61f844d688f31506350c429885520d2034c5fc8c0f0da24d5c08f8b6718662e541d190171c72381c0f488510b3220dc2718bf121be2a9a08fc8792662528482c8e0710de1d9486f9306818321fc06092d31ba6225c2048037023e231477f948312fa0fd42a385670ac614cc472887917e62eec5d48acb16ce30841ce84cf17ca1d1c24044cf8c563d82240ca2313ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c3d08623180a2ffc6d28b8716de012c299852f05b6184ca218a7500763a3c5238b9d211a370497184e308450b6e43b887917ee18ac41c87a1170e1ccc26f862316de0e7c3cc87872aba36945ff8c050e4a1db436e87bd23ee2f4c2f191290af201ac1648339010244aca3482171f56290c5258e2d149e272452f87b7211a20f441d82db074216845ce8a0d18a20dbc0cc89508147048c3de887710f2029c5fb84df006e18fc5f680a310721db439987990f0e1e846d2885728c20344067835f00b6179a42bcb8717fe301453a8a6d1d1e291c65c908d24fe31249688b9d042e0da241cc4df0e8e20c62f188fb21d9028e053887717da048c43c8bf709be00dc31f860d0c3218cc5e995cf014620c412f8b87107256fc42b876d0f021d1c60285e501a61faa42bc04b0f7a137ca218a7514da29dc74781c7146a4a3437584e30b3614943cc87871b4a423241cc877170e21fc199887917ee0e847cb87eb180a1e04a218a6d1972071c78d81931dfa4b5a418c87716de2f4c43c8bf7173a4c941cb80e1143a26144bb89c914ee0dbc441876d0e8e179405d88fb02361cf412d8211170d1d1e437816304161cf2051c0370c7e029c43b86192b9e2f4c319860d17da048c43c8bf70a5a19942b485d90b96016c347816b02fe1d1c8618da71f26028a3a3c87716de2fb443c8bf7178656fc4cc8af7173a28c4199848306be4a340c9820b0e4f138c06a81b4814721dc0538b6f17a621e45fb803721862e1c6d38b9d264a038450a8a1d090626144c88977139228c453b864906da0b9c1b786e31106065c12d856f02362c3405189608d730dbc0a28147079e086c220451181a623ec9b28030886321bc8ff8162824721dc053887917ee3f045ff8139170e1de426f80370c7e14b4091806900d61ae410581631d722f4c21880d111f602045b785ed1266184c2718511288644a45368bed038e4a32218c87700d621e45fb813909be18fc35c820b1d722f4c0b18fc117fe2e1c3bc85e50bc61994340860d0c662fb4ae7944314de29b44c881c70c924a340c99325027610c235cc87710f22fdc7e08bff02722e1c3bc84df0e7e40ec437871511f64a1c39387991b4a3ae42f2838b0c1a18ac319866511062fb4ae78b6f0076224c5ce83a11109048e43b8879014e2fdc26f80370a5a048c35c873f0dc321c447d835e8d7321dc43c8bf71f822ffc09c8b870ef2137c31f8213041600c40b18eb901a633745e985e50c1a18ac319817f17da573ca218a6d038e4a340c993250863138c06a8333036b24cc05c412390ee029c43c8bf702722e1c26f91452432048c3cc929f207621bc47d91b10bc904e610887a12075048e053887710f22fdc7e08bff1cb6301490c8bc3228a2ec41fa8adb006e2b745ce8da50a6a14bc35c84310dba1b8409189e513c6279c7168a4f1d1e42b4a63805f16761ec41ed4123a4322f0c189839b228a0fd47ed848f085a06d4adf91d301a218cc1d2812302711b86189839b139e27444c78d9b1d1e278c44184030dc2123a35cc433028a41b47ed4431806e029c43b852f0a6614d46d2887917ee2ffc72d8c0515b614b42188a5f14ba38b44c78a4f289a312485694c709c6085c5848b3b126602841ed87150c4f0a44a3444319b4a30141898bff00be189c3d88431253a088471689828c4f30146d285330a5e100c4a890ba8af313c4499454f8d164372287c2090a1d03be31f86970c4e2332053c0a7018314b466480ef041222ec060450f81822322204c869253d0ace548898f1322276a0b9cde51bc6313c16887992075049629794c7160a190c07140ef89be143a074c57b0aee248a060cd31204e034c15940a7806e18fc43c887f1596029c332868b189e1a0c6c782ad17ca05cc5e58fb1181e03045dd80ef01a210245f980e9144628c4549864915ee543c3718839027606d40e08b1525a6025c092889720b22dfc60d8a0b24d22e5410f888318ae3112074c87908122fcc07780a70d062f940608bbb02e6303c01b863f1f622f2c3458d8f0cca21fc6cd80e9132228bc57b81b5012e049482c8c1b1416220a074c54f112e21e40b98bcb014e1a0c60780370c7e3ec424185f30be212dc2bb8e3101de03440838be501822eec62782ad0d161994324813b206e49a45d4907b0a5e06545658b3b2b3625144b280e90722089476c454f90f205cc5e580370c7e029c3418fb1181e120c2f884b71c6210240778be501822eec62782ad0d16363c3328acb17f220e45488a97132228d4297864915ee40dc0da81c1012e04944a2905916fe24848f18b9481df21e4053868317ca03045dd8173181e00dc31f8fb117961a2c6c7866516ce20941ce8999146228bc5168b95132232e419980ef24e61d1c5fc915b1bce2ea2077c85717e50306053868310f205cc60780370c7e3ec45e58be5189e0ab43458d8f0cca2b2c43f80c117e603bc5b3854f17f21ae42bc88e5172915e607093c1072e1b6c2418883106228c4623454f96ce2f9443f889711ee326416782d3094a1bbc1c583b5172a306c70993c081df029c3458d8f01dd05ce43c80a70d06313c156868b0cca00dc31f840902e6153c2bc8bf9251e21e45f28bf3159621fc5b38d630d722204472c33304762dfc60d8dcc91032d9c5f9887f172a0e5c4418c1318363a34656823b108306bc6b546b994da) (ReplayFast.packedGroup 6 0x2ec1cc825c82df1a2c3f084db28ed052e01b807909ce0044005852d092a0fd420b8d8f08522ebc2a3868b134a052c26d862b0b5e3d8445d856a829700dc5b68bc1086a2f4456b8beb0ffe2c1c0e189670d5e2a4c5488a970906263c51a85f107ae1b9c25b864302de052a4d2c9a5134f21cc05449a581a22f0421a868b17a238044d785e517d61ffc26a896706722a4c54890bd0906263c10185f31e7e0f5a24ac03700f2139c0088bc100162f4424a8481006e2f4403c8b6d0ce300dc29686710c562fac5668b9b06660e8c9d6835b189e034c2ed89ad28ee00c2338c67125d62fac5668b9b06660e8c9d68c4f1cba231a338c7e3135a313c06985e102c6080c8f9449589ce2f04465876d1806304c0398b9b281a12045b68b1b1c6236e2240c0d10ce1004603c84e7006e002c240801117bd120621084e718d21254601848118250046273842117a22fd43b6863f0d4a00445c28c1b0ee6300c5fe89f9016a4b644c1868329222b624c1cb6d13f2226c5d7890d08422f445838e251736454c1d080d30d9726b44648c4f064e1292008c4e70842232c5e8876d26562db4008890d121e304c6308b0700e622740708b9a80230ed4995842109ce1b2c60989f9125a30f4008886d034648f2365c42101064124464886d0d1608ea166c96f1619002e03c84e7006e002c601927325a62fd438f876d0c321b2c5c2877317fa3a3427c8cad035e206480990d910d210040258eff13f20b341e446cb80f200dc601876d0d962ff44c186190d0616d4a458d4312164e9c72e4983806e485c5b68619180616e42968beb126e20fc77f88071306437472e8d8f0fc623224c1ceff11362ebc43694af17be2fac56b86650d16313c4598b3504764e9c5168bc10b363dda49bcbeb0d221a5c67f8dfb17bd20fe01b8c030b7218643be80d3135a485c5b6890d1782070c56b883f2142437471a92e909a2363c0188baf10da226404082ad064a083416b948d275a2f7c0ed8291071627ac40385350a6614bc1fc8536907f00dc90b8b6d180624345e081c324e616e456b86650cf2313c45e8bdf055a08349e38b9b281a0e3c68a87451272264454b8a990456192451a893b12fa05b4244477d8bc2178c62788bd09a2083489846cb8c3216e474684f9195a06bc8098b2b10d221c42f085e31dfe313c45e820d13ad002e2dc84e70eda20bc60d8d4b107e304c30c8e8d195a06bc8098b2b10d221c414285e10bc6442c005868b04762472273c8a50eda241405793b71ee60c042738d231af6186c678950111e21b2c1bf838b003e1bf421a89df184e194c5aa8be5134e2dfa329c6530efa2bea329cb830ee62fea273c6310ca602bc180876d1ee64edc482832d112233b41bf801f077e1b2c49b84e71d22572a49bcb790efa2f3a273c93717d20a3430884e6926f1df47458acd16e5194e3b68f73276e22945aa8bcb0c620cb44488ced06fe2fe41df8e91029330cc5ca4079829201e496d8057037d11ee392891b00f634f20dfc87b037e2e5496d876d16fe11ec1dc83bf16ce194c5f987770c622fc444586fd2946224c03d812d1a7a1c92449d4a310f62fcc5dd8b9525b62fe448d8b1b1c622794549918728160c043488a8f21a9194e43d92db08f60ee45dd838b16fe06fc5ca876d01f22fc4111808f17f210ecabf8dba81f321ec1df8b6707722eec88c8b7f172a03e4a758be50e4a2f2c691861b14fa23e45fc8e8d09f232b407f8691035e3e749d193150dae3b3c32983008e4b2f945dd8c331332007c03d8bd888f71db46b941bfa5b61db4a4b40798eda06fc392803711262e140df876d09be20e43a38633009611ec06988fb0bda1fac60180790eee394c5fe447b806e224c3b688390c662db43158beb0c321ffc5e8860d09be1d1c0df83330bca199429882130416476c5ef87271f821ce45fe87130eee300c4af86e70dc6070c2cd8bc10a4a0e8423d84e3126e4b5a4afca31145e120c4c885f31e7e1922393c665006e2fac199852d00b615a46d3868f178205fc0e186e71462120c2f887270be514c626f87470bca40ec02d835e837f1db40df825b8c6620e2073c0d1077608444fe40e586d60db410d821f01ca039c00641bf806e224c5cd8b6d13062e141c9803715ae1db429684df1072186431587470c1a2f445f587ff01c2382c50e89771392314c1b782e70446086c12d8bfd209e047408d87110b1a349c4df81bf0176082c2f280a123b602fc5ef895f12a214c449049838eda084426f88390c5604e439e887111f630ec10291c123b64dac347497d9eee15242b78947168125965b48bdb21562e5a4b0c12f009524e68c08e331b0105263b68037181224e45ff814912c220e213dc4df0ad2158413d903a925f222c488892e92c300dc3188c0882932fdc3b78773284605245c34939806e302449c86310eda44841bf88911cde0efc1dc942329d624ba49cc03711263022497cee30f492396065837b0171224e3b688818c6220e242bc5b901a20e9430e8ab08e671e6c392c3a32259188e9ce92e288f70ccc1d08f970fd60da4a628da71ef611ec90c81630bca2cfc2b0937f049111ee27084d9243200c419c95a085b721cc2e982050861048e236847a805b185c01640a780b61792051c933010100de43b8879014e2fdc01b852d09be048c3de80a30c5620e43b687330f32)) (q (ReplayFast.packedGroup 6 0xdc4378e010ffe2f4438c8717010221c4296854d15ae02e406a81e107ea363c3458ce3135e2f7c2f98a150906263c0c78b1083c3035401b87190e2e0204438886f17ea2b5c750835f26620e2c0958b85042a371c2f0909b03c20ab44e0866517be264429a852f167619220a9c03717362f045e887190e2e0204438886f15ae14b45b681530172040c7bc81ad0cc652b45ef8baf085e372416289c71c62191432189851622382c1fa850d160d054e01b8bc10e321c5c040886f02760b145d7841702a62ab475083c9041a313c01891c1118d0b1601b8b6d17362f442178dc91382271c4c7898507ae0fd428687ff160e382a120c1130e321c5c040887110de0c5426680ef212e1c6438b8081099a21c4437868b0cf21a346278d8f23963a841af82c5041a09041e480fb01720d1c0b28aff10a227541bb8501245624721a3c7190e2e03ec438886f035206ac1c4875f0c15090638b871910de3b7468340ef806e2fac296854d17ea2b5c21089f91856454c6728c03076a085471c901700d657dc8e58c691936199424c8bdf18162bfc0778c61126e2ebc5488991149e2c146404113862a044c439836104820d3c1a383390a5a12e4627820d016912e66c7854d0bca4ba425c91ad13da1d8a286c0370ba50d8619c88730a5a13544df424182260ce482183151b1e00dc08983390a5a09041b085c90a1a2f422e4c113066621cc18a80370b92174e34193df0e5647244ec45c9842e17245e083b5016917265f5838b06662e6c19a8baf1db2271c718898515262d4c605807b17be4f0404b8b6c848300dc089833317360cd45d783390a5a0c5405d80d101a62db4018850d17a217245f582411b7e2f022e4c33310e61a0c39491c913a1143627f848589a24c72120c113067221cc18a852d016a020c97485dd137d044e18a803710ea058c2dd85b90a1a044c6c7835f23e6174ca918031059207cc11b824323ce374c8e489d6822714344f4803710ea16e45e885bb17be058c18a800b0d16090410b823703d6090c5c2954117362ebc2e485e701a22db4070839306de27044e289c71c62263c669898513ca4f045f58d432392300c5e091e70626386c21783f5090a044c1eb86451c1517262e78c2b192d0906035887502c6143412089e90b7216ec01b852d062a15345fa81f302de29ac2e482a90b9e2ab2535c68b118e38d466645c98d16179c0688c030ece138c3b287f3052201ac5e88563055217242958c81082e1cac0258a51278e2fac5838d248a1b27a443a8163062a080c0f182070eca1d9c627850d0bce03440698357009600c4a9185630a5514362718163040e313c01b85b917a214b4306850d0c562fac3ff85f11432120c7478a93145215ac9744a298fe6058c1038c4f006e080c5c285b917a214b42a68bf50f7a27fc3f08c031e36302c6e98efb178127fe62789fe93d321d40b1852d062a15342ea85d123f627a40f1876509b627fe6c789eda5d22a0c3f649e98baa0c541af89df89b6363a18ac03718124b6c38889df0f7a0c544f4887509be1d1a4f4c03717821c442968873066a0ce45d7893309b213fc27195a30e7a2f441a3834f156217943068665231a1ffc2f88f2928ad0c5696d8711062a02d443a81630e8e175410584e12669277e39d8739041613640b18f708d0b03449198685040a44024ecc9d116d9275e5cd8bd1181627e496c8b6d160e038444ecc611139274601b8b9b181614b45e0940d163638c45498745153e1a4432c8bde934b313c45e93ee90cf0814627454d841211cc2a6471f82c605ec8a8815289cf035c5b640c192be385a03cc76d0bd9002e00580c100f109769bc9498823f1b4c007936711d500467f986ea801701e43b6803709ce002c5e88011181601ec9398bdf1806304c7ab8c1b06e2047c6468b9b026a052c395862b11ea363c21495b4829700dc5e88b6d01c22f041c78beb0ffe2c1c0e193c123da28742b7897713922cc491f413581a20eec31980492942476409a411f9782199434586831b1e2fac0398481173626645b6401180f2139c01b800b17a22fd456b876d0a5a00445e0814b170a306c3b98c0317fa02d40b78d8f04ba199433c868d189e1a0c5ef82ad17d61ffc08f871f175e420c5488a971532264451a893b20f6219c5b680d10c660d7c2f1820702c5219e91b897c8e3f00dc5ef8d8f0a5a226c38f813b02ce19240b1899115221d244b38b9b085a3ac49d994108e3f50ac93481630102125638b89be823f002c01b807909ce097434187ff00222fac62782ad0296306c601868d135a19e45ef86650a5a2fd45c2816f1b1e1db43b98bfd016a2f045e8871f15ae17744eb835b287238e4103852f092a047c5d78aff24d210b409d910912cd047e8418a911322293c83d8649160a047c4a244958ffe2fac3328869113622bc5d788670b3614147e790ef2325097603c852d006e139c0a58c1b18062fd45c2816f1b1e1dcc5fe80111782002c5e88ad70eda097424a8c6925d6231c71a8bdf17d61ffc4358baf1bce52844d78a91152a2a645b686af13223eb449d907b246e2d3a24ac0b50fc626b4069835f042a381c38c8765150651e472e425d8eda139c5fa8b850ee62ff405a8c1b180609743f189ad01a60d7c2f28e0710de21ac541876484bb31a497588c71c6a2f7c5f5886b175e52842f289af16da) (ReplayFast.packedGroup 6 0xccc82c40c18182033c0774153877649f2077c5c9018206a48bf868b1b1e044c18a80ef25b221d468c81528353044c2e4852d0a9a0304068816323f6313c2f3878d09b6280c01840ef81a20ccc82c8d8f0d164b12060c315022600dc0608bd10b7206a430380ef0666481443a41a98eaa0b9a077c5c9022614b42a68315006e03045e881a90d0616e407f8e8d195a1e540d7919f1ad62bcc07783c8835316e42f085df29e22bd208ec54f1b1d030601b831516da1724089852d0bd2047458386831a8647243ca8c0317822e141cc831301822e6c1e481a9175e19142178dc917be38c44f28a9304ee00dc18a85c91a86300c3958ad1181506a6341852d0a9a0cd420b8e3506b214341ad8e39202e16ec0698aff1b42503a060c037062a044c2f4811d0f2a2e142e48b070d0647245e08d431806002c060865f082e38d45ef872b0f7a302c0c6cc610f8d04760d485e90b920c540898037031a0cd420b811d0eae197c5ef8251293a0be444e8c0a85f3119c774896884a3105c19a85e90cca1a2c627868317d61ffc0c98a151322192409d83f10c8649a208ec5c9031a105c19a85e9006e0c545b68b9b023a19943458679189e1a0c5ef8beb0ffe4f0450a89910c9204eca15926902c64f4a08ec037062a2e6c2e4818d082e06a42f48b6d0a5a15345fa81131c6a52743de8c03023a374c8e48c0b17d61ffca82411d806e2e6c5b6811d181650344e88abd0b762f7a08ec03716da2f041c785e9001601ec3958bdf17d61ffc9e081c3142a28748f68a3b12ee27242b7811d16620dbc0a5825113de12d4391418d835217a401b831516da14b42e4854d175e19145ef818d173604c417c8bc12a3e1a443ff86a51a86302c39488f520990be66e98f52826300dc5cd8bdf175e17a45b686830ffe547c5e08131170a0dc47a941318cca17a401b86830ffe2fac9e08a15132219240a2907b143a272462782ad15ae0e4c098418d806e0c5429685c90c8a2f7c0d485e916da044c1998757018219943458c4f0d06363c5f587ff0326120c51894db05f20e041d08e1717810306060924b248a06b436240c1806e0c542e4852d0a9a191419981130eae030417c838907021b1404394190ba61d7c437816303e60d541a882070bce231c0c692148ebf21d459585e08d8b040485f866382c602042f042f9806e0c542e4852d0a9a191419981130eae030417c8379035a1004080957885f30ccc08987570b9214b41c282f90cc50306199807f248a0e241c280c10d3f0e845e046458cf2368a0d4c5e9006e0c545b6852d0b92153408980d501c22e6c1998757248a0e241c283a117820be432286630352030497a909a8cc71534331886f02c607cc1aa8351040e313ca4e88c70d3e179a331c8750e321c5c0b4c081017103060d48ae902ca05a40b18069018119162168037062a2e14199852d0b9215345fa8113082e503c23384651816197c3228f8b1dfe5274345868d134a00640b180c08cbf16ec33c93231d621c6438b8c7685f300dc18a83a1178210b45c2852d0b9215345fa81131c720be42e98417155a119c6058643189e5274322c6d51805190e20b82c90546548c04087171d61174e2a68e39066633341af80d30ba600c4164952310ea1c6415545d380d60aa22e4c31506c350bc089434781a237a47bd8162862b1e4408942e7a4ba21d2098c2e7169d044e0898131062a0d1c445889106fe44841c583b922320efc1b0942309721bf4026c04d00f6575225cc6fd069f21ec5ca8b6729460d3c096847a809b528c5fb8b6f173a2f0c5c384b9025a007c02686c489732dbc5ce80e117862f8456d800b17da00fcae795bf0c224f0433591ed142a28742cd856f147625dc4e4852b1b960dbc59884cb04a22d243914361877e0ee4890837f01f224ba1a7c87b16ce224c5bf43478c62044a18ac88102250906466801e843f231c16b8c4e8263044c12b8113015e0c047b98131043e07849db890500160c5431886fd193a02d419684d710ea4adc00f866d1f461c5c8f080811526178c2f08a3d1c62120c26588bd0ea60d7c0fa83471f22480c1204347979628ac5da428d851a2f3a18ac057022504c610f81e10226015c098421f8226058c2dc821f0d5a4dea10fc1130c6216e42dd886f02264edc482800b065a222c448801f212624241c58ced015e0efc180866d1ed232245498a991c6224ec7c88753043e197c5c6421faaa20dac5558b5f16c62d6410b821f226a0c4c3b283f70fe62d1c238424197b242c45ca41e18a5a15320c7c5b91249044e01b8315022621bc43887190e2e02041208bd1031e10848a9850d01dd063e120803702261c6438b808110e221bc29683150a9a2f040a9818f03c206460c880c196da2f440408d8f06be085480b95f718d219943418bdf17d61ffc58380c0858b257c373419190de1a2c0c841e1862a044c38c8717010221bc9b48073041a363c6278190831f1c5c38c8871074a03b490d840082a700dc5e08bd10e321c5c040887110de14b42a68b9b02a638043ff818f175e105c86d8aad26620e2c5c282151c72405ca0883f1202a231c216813b0589063e01b886f1c021ffc5cd8bd10e321c5c04088710a5a1534217818f02760784750835f26620e2c5c29017118e31a4162c66517be14d42998649130e03920f0c86f1b1e1a2ca50418f885e))) (q (q (ReplayFast.packedGroup 6 0x1f45ef80c117fa06d45f582db05ce2f044fc8c0305ca290c5258a47149e272454a83151c1a302a18ac223006e374c47b8c9b10ce2a8c3de91ad066a14d429987f516da1edc1c58baf053231441b7829b0332036400642e7806e03045fe810925b62fd45cd81b517d6088c03e8bdf071a24e4605927318060b94525892b13924f24a6181f5155a2eba172c03701822ff4111800b03910b6e01b80c117fa042496d8bf5170a2e6c0da8beb00d6088c00580d116da0e4c16d8c0b24e6300c1728bc107920b9c52581c885cf2ff45cd8223125627244c694c303ea45345d742e582124b6c939803701a22db45f5807d17be03040058dd311ee326c7ac81c9069229248cc898527822f4216dc03701822ff4111807d17be002c34b8fd51272291c5e08a9513f224d460141b58d06350c8e4872918062f049818c0a821300dc0608109036a2e6c16d803717fa002c26f90a10c5638640ad8bd11072179c5c2879901a2088c5b6839301c239ec0e442db806e06d45cd810901822ff416d821104162e140b1822309be428417285e485b7137c03e80370a5a15346048fa117d606d45cd810917be03045fe82db0bca034406988fb16da1cfc39e87eb180642843d08bd1170a211c9e042db806e2fac5cd8bfd001616e43a3843117a20b6c06880d316da1fac9e08c0314321e843fa8a4729910b6e01b85b90ffe10c443985e706be0fd430687bd0b722f446048633115634dc5b641b5806e14b42a68c0900fa03045fe833305b62fac7d082e703022db426f81b50b7210c43ff8b070f7a0c544fe835f0742411a18ac4310f7a16e458380370ffe2f445f5800b01a6173c3f58c030fea248c271825f0096148c2cd9328836b042426f81b50bc90b9e26f82e70416058c084852d0bca177c47d808118321ce2173c20b02c61cb472342db82120b6c10581631c310b6e1998109006e03045fe800b0302137c850825f0c5638645c2804b067e20e42f3886f02c610c43cc87bd18061fd416d951b1782017c52f8a5d1c5a293c3a687b7042e189a16dc62b06a644ac21185631eea140c78a84a30112491a084c03705ce042403e852d0a9a137c162918d05b618ac41c8e491c8d0b160c08b6d06664dac3328bdf17d6044c347856908621cfc3a087130e2a23ec9438e49298a0e843068bc103863ae45e887ff05890426105816305ce04240dac8fb1c8d0426109918d006e084410584df1d721ffc5e88beb02c62e1417383330cca14b42a68c0900fa2f7c0608bfd15ae002c2f1860d0c6603a45b6804b0212087411081b50326285424182731462415c37186e70a92070c0dc8bc112a2369c506894507ea168c3eb88aa836b00dc0608bfd001603a403e8bdf15ae14d45a24109806e058c2f1863316da18340fa807d17be03045fe800b0a5a0c5406a81b50d4e138c499895f01721b9c09d810b02121924132892b144d06d60b1800b0a5a285450c8991148e19243a7813b09c606d218ac03700fa2f7c0608bfd0016064c8888a190906138c5238a310dc6166c292879903910b9e26f852d0a9a00dc03e8bdf01822ff45cd8131170a088c0c882130416463475c816317d62f4417285e30c662db41c994ca85cb00dc5e8800b0a5a03440408b6d160e24cc07084e32221064601b8bfd02622e141118bdf001614b40c880d101a623ec5b6873f07261ef43f581c9180614d429987f51486292c52789c90f6e0dbc62882e501ba038406c800d17a2076c2bc8080832300dc29681910e7e1cf402d835f10e60ce460c85e283231994604886f10e2178c1af85310c1a1864319862b07ea1e645e88b6d0ffe300c69b87c1115504c63d0813904221cf402d86e0822701ac866407d8182155c03e92db022619ec8ed867702621fac02d8c6f1da22914a4d4131842640ea089c07d25b616ec2968113273e400a089c5bb0fa2196203ec03700f6302c2dd80c10a5a229433c86590d2252bc08983351c6a440c4d68fd100fa3f4c5488a4f1ea21144a3f86b31239044e01b852d0b7619e432c86910cc204ec03d8c0b175e044c46383f508422f042cf9082822700dc08994af11761ef42dd86790a5a4e7c2f284cb0cb22fd4348807b181603045fe800b1aca2a4c51e872303ea0d7c2688338822714b42dd8679200616ec33c8661273e05ec60a40c182261e4406040ef936a26841678c4e8183030430c803701de2db456b80c10c1a044c3a1800b0a5a2f441b088a50a9a2fd4098886f10e6058c2dd85cf03b62f7c0c8875722a62f041288b850f1a18ac6018b0b17d61ffc18987f304ee286450e84831d1e24ec51888431ffe380c9058ae520ae1f545a6840684ef17cc2f880db166d0946101936883230304315803717a203bc5b68b9b01c204c42dd8bdf06c203042e7816323f6172c2e6887310de14b42a6811317d64f0428f8795143228742418b851d1e2724549839306de085c58589ff0ad628a41ae8c2b079104c6060852d0262176c5758875137e0ce2098c0370a5a0d842a680ef02620ccc8a9887517821c6438b81910f2a044a098c251006e2f440778b6d173603841b080c10c1a044c28d862b0bca45945f58665189e04c445e8bdf13320cd4a08835b09322f02128c03717a203bc5b68b9b01c20d84060860d022652bc74e851b0bca219c19a81308353084c39a918d0bc903be31980c0819f) (ReplayFast.packedGroup 6 0x293c4dd8117039232040ef8b44815306d4012810925b61a0c39588f523fa0b9c6c784290ace158c0549360836b00dc08492db036a0b9c5e086830dba03045fe8c0b0ffa00945fa807d17be2b5c005852d0c5604d45b682e50f7a0c446c7831509a20d245e885b9099a11fc04082ad041a536c16481db17365034aa088cf26a214d4299852f175e2a442758b3b131e27d44b78ef886931ff4352834515262a5454b8e2d045e254a18ad0a10bce31742ef8bd101a621bc0b185c10062085c16493b086231a0c09a8b6d0c562f0403485670ac643747b085df17a222ec0b18ad104062a4c9e38e3116362e6a172c68325d2136c587422f896e15dc74787fd107a26ec41d83110a9216845068a0f13e625444a384eb027e06dc21f80df12b906d601b80c117fa302c3fe882f004a09340848bf525b601f45ef8ad700162fac34b88cd15262a4454a8a3d1c5a26445278e8f00a6254c7ff8577036a2f0448e8e9d0f7a4ae46408ec113760a440ef89a9096a1c8c0fa81fd2a8241ec5d741b5804a042496d84210902042496d8421006e03045fe8c0b17ea1ff403e8bdf17d61a5c4668a931c5a254c25b857709c6014c54a8a91149e009429682e5118e1ef44dd81b521ba33d411742e58a5a1a2c0dacba1090a08ea06dcaa31eb102a643980a9099d00961a4803701b62f045c2810925b60c549398c03062606d415985b917a2058c0ed887317ea01f45ef80c117fa2b5c0058d8f25d21cac3de8beb0ffe1fd4172883d20b2297c5328b6d160e28d41cc81c301d2415c2a88024869300dc08492db062a49cc60180c117fa1fd426d803701b62f045c2810925b60c549398c03062603043d58bfd00160d243de8563107a297c716874b09c614843199600869300dc5c2810925b60c549398c03036a0acc06d8bc105ca136c189816310e603045fe800b0a5a231c8fe856b07ea2fac2cd85a51086297c5338e2d12761d347eb821716da0e944d14315806e036c5e0810925b606d415985b917a22e1403e8bdf01822ff4005852d18160c546c7834918060c4c3fe82db08e21ef42cd8af08693042496d83151b1e14b40b74315806e302c06d8bc102124b6c0da82b30b722f440b181db10e62e145fa807d17be03045fe800b118e1ef440982db1806350c5f583f10a6a14cc1a442db8ffa1f1a06dc10925b606d415980370b722f440b181db10e62e145fa807d17be03045fe8ad7001627e421092d905ce300c5b68b070ffe374c60587fd0b821b6c491822101be036c59642b392d6058a0dac037170a04245fa92db00fa2f7c0608bfd15ae06d443882b313f2108496c8c0316da0b9c16d8665189e0ab418a8c0b11ee326c7ac82c90a6a14cc3fa838b07422ccc5cd8baf044649fc5218a4b131e293c4e48c8118a20dbc14d8443079a03642204315806e2fac96d89f918062fd403e8bdf01822ff456b800b0a5a1ff449b88cd15262a4454a8e2d13223a3c71b8953215a19247ff8b9b096e04ec59d925b175d0b6e01b810925b60acc4fc8c03084206d45c28dd3118e302c16d8b9b0dde07a480b42e78d064722159c037170a04245fa92db00fa2f7c0608bfd00162f041b082e718160acc46288c70f7a0c54601891d0ffa56e43e38a5f14b62f447168cb90c2e254caf088cc862b042496d82b3118e0c541e7c9ad01a6425a159c03718162f0408492db00fa2f7c0608bfd15ae14b41fa8417175e10d41e78beb126e0acc6f343cf9782302c20b8baf086a0fd46a18e0118062db43fe831319fa0e648aa42e786c2042496d82e70e5647f4a208d8e85cf00dc08492db24e6300c1b08bc1036a21c45c28bf501822ff40058beb05ce1efc3fa805f14be29745338a3d149e24ec6408291079e03445b683991fae54841fa89d5175d0f3e00580370bca132c39181f503020d7c2348b6c85cf00dc5e08b8501820b9c5fe4361806e2f040da8871170a042496d80c117fa002c3458d8f06c249cc6018313079e2e6c8f381f526e50f3e01b810925b649cc601868317d61a2c6c78665036a21c45c2807d17be030482c8b6d038614c424c87ff0dce28bc51c8991127619247eb920b02760f3c4b48bae89334b6c3458d8f10e2416402592730d06186424c4531a5b61a2c6c7887120b2012c93986830c1a2c1c24cc4990bba3adc286c6cd253512663458d8f189e21c41af85e3040e134438d4361806e042496d868317d6313c156868b1b1e19945e081b510e22e1403e8bdf01822ff456b800b0a5a302c49b836107e22db40258f770b36152429a88072ab239f45498a91043a38b44c8874b0c92138c09d8b3b1fce49a45d743f1a0b2444c5cd838b044624e20dace4703690d865178a2d132232e48ad9083175d0c5601b8bc1181601f45ef8bd10d4a04245fa92db01822ff40058d43135e03a44098315043a528429a8349900e08ba18ac03700fa2f7c35280c117fa002c73e41b5806e2e1408492db00fa2f7c0608bfd1736088c0da8c4f062a300c9398d4313f2302c5f594a1178256c449c431582124b6c0da8c4f006e03045fe8b8517360b6c6058dd317820b9e3fa82e5862600dc5cd810917ea03045fe800b1c6e31c4716872114be56e216dc03701822ff4111810917ea1ff40298a4b148e272454a82db2a622f0216dc10925b600dc29691c9126e23320dac03717362e140848bf525b6)) (q (ReplayFast.packedGroup 6 0xdfc3d193110fd221ec05880570b724fc46b083a7220a09fc096884d1afa1bcc918801f17b240d4007829308c641ba13fd10501fa034c19985b910ea015c02586311ac20e9c91e827f0d1e044c2b08eb90a463d540f7939909ea46bca1d8eaa84ff18c41bf87a31ac201ecaca86771236107497b92e3206a4cfc165930f284107fe26f85270a56161c65b8f1d21d9066601282e3004a001c0cc8057100106660038025050206640ff887b0e6209fc5dd41ff8e622f0a0ccc025000e066417194228333002c01282bb05ca38dc7168a5f148e2a5452589c9148609cc51d82230502093c00381ff2622009c41e8305061e0b9c43d8b6717760e4c89983b918a20dbc5f2842d01aa06640708b230cde528c0b588ab190e33c47c683f528410b9e5b78bc307260dbc06a80e117a618c4643918b0d2209020ffc2e3004907760ee81fe85cb009400380c105c645aa140c00b0182001c140802505760b64171c79d11010b66a11916b2622270a140c24f06c6359c00380250182002c140808f22d6088c00f957f28123602140c02504ff1e5c440424f800e0094060800b29b208a2116c12311be23842cc4229aa6a0efc1149091284508a61df8635058203442be882f012e444c1ae8af303ea0b440f481e310ea16e40fd85e7231a08a415d88fd235e46441f3887b17e22eec5ca931f18e22dfa114c82f003e312c48d8ee70816567443d93f483f70efc8f484db0a3a07ea0f0c691241e4b2208ac229194503be378927e800f03bc0608025045a001c07b824f28b623c4057892725b903be012822d049e03bc64d40d98f7e2eea05fc99120f5001e116802511e2042463d82d903c203046bd89050d2234ec1c5861b0bd2093c26b82bb001602bc1988e9d1c96358418087bd1f6a3ecc4628665189e0ab405f800717f62e645c1940929ad02fe5db8abb171a2ef45bb8e37148626445278b050f6d001e005827f000e2fc45679583166a296a003c00b0a6a14cc2978281155e2d645b98b35038610bc4b6814b004225245a780d912c6037400380bf02290a06701952114b62aac59a427f97b62deca908b62845b00941138025120a0784127822d0c360cc405783010b7235ec00f84d70576030400580371e3e09fc5f495cb177e013c95289fb1706070c85783991cfa33f41d3833327e2095454988d3017625c41f7427f8602007c15d827f148e2a5446688cf19fa3a4c34b8bb884ff007c78f83010c3616e415d874b0e9a138c10b8e850c0e1a440d780d527c61b5c54984771c62391433695b1260e549436a842a849f18b448382c1093908b6012801f09ae241415d81e10182002c01b8fa3043e3f4c5498a3d1c6238b405780570602089c78f874b0e9a15dc25b822d17d2572c5e78bbf009e53745c181c3215e18441d383330732093c12a919c845b085c180801f045a4c1c33695b12a4a1efc36a802708564f0c5808b72845b0e9ca6082299c8a50c40d68df4844f18c4350809726e9087e318833081df24247d780ee841f137c573907d0f3a3c742f3815b12c106d6014857e823f21bc2f640f7825a516c4788905023e32d407b41099fd2321a06dc8f7193634c43468d0c815314bc29a800b028a2cec0a08b4f1016089a023c7a10d1a011a03ec7a121462014023cd31041d009601b807d17be03045fe852d02124b6c0128047180649cc6a18eff13f2302c5f58bc10d2e05bc6c7848116da19c441f8bd0808f009408492db006e01f45ef852d105e06d40548beb008e3a7464d8bc101b62db41148665189e22f4a6d8b9b13322f44627820d1d3a22f4159868b0c3214343be85b70bba08b49d6919905c602040f8821f050209fc29542e38c3213148d58283162d08b619c84f1263908a601b810925b606d40238c9b178202a45f580db16da070c012807d17be14b446392e91c6a0fd426d90dd0ad62f443ff8b071f96166c2d283330746048c375838314620354241819281b7042496d80471d3a009409a80d1189e22f40a94047815206d4012810925b6011c1da8dd311ee036a023c02502124b6c02380d1077646b40efcc4f0269011e01b8bc101522fac012810917ea4b6c03e8bdf01822ff456b800b16da070c0238665189e016c156820d29b60b245cd95410a6a14cc29787f5071e26645d7842f02960364114829b1bfd052e1fc814120da1222023c037178202a45f58b6d038600940848bf525b601f45ef80c117fa2b5c00581df09a2136c19c8d8f008e17a42dc86192332178405d80d3010200c40ed81e903e23d5415694db2a820e2c29a85330a5e2e6c5d7842f1676036433583f9129e274c1eb40d9928e25244fa892909d603648db4047806e2db45e08beb049a2f443ff8b0702962e6c1d1804706b5077e01b8b6d17822fac12690a117a21ffc583814b1736011c12880e982c61792023c03717fa002c07487bd049a02ec1168047127e077c82b8a311466120c4dd802912a1077e023893f006e2ff43fa852f105e002c01081df1d82286452f8a5d005238b4527895103920b8c640422d806e2ff43fa852f0a6a2e6c00580e9038620bc1268ad705ca415c0ef89731432045c01480d5168633dc41e821714be38b40e441df806e2ff43fa882f15ae002c7478a4714a626ec76081c9190225140ef899704590b9601b8bfd0fea20bc56b800b146228bc51989711c5a) (ReplayFast.packedGroup 6 0x67601b8005180601340038beb11960f2c56b8bdf114614cc29a852f0d2e379c4528a911532263c4c88a4f20f606641fb896f00b226e443e831705c20b7414c85370f6e1c844c04199806e001456b89da81c70014003886d10d200dc44c8ff518124b6c7b591bf16da0e2c82d404d800a001c01b804d17be226460483fb01c604564f189e1131e32e41ea87b3119d038e002800711324b6c434900d2ab600dc6048beb20be35bc5b6404d800a00dc5f58ad70a6614d429786971bce2a4454c898f132224ec83d804d16da038c0868115052e0fdc1ea4115928a254459c829905da086429b410d800a001c01b8beb10da06ec246848b07160fd488940e38d2e379c548899120f6263c54c852f0a6a14cc01b800515ae001c4358307061a2d3c0dd814500ca1924071866525022f42026c005006e2fac34b8de71522264483d8a991276263c297853515ae42bc0e19237061a2d3c4a2814500ca0f7406b829b1241001600380370c62013448288991136225c180801f043e015c08a8005009e2fa4ae58ad317062efc4fd81c31bce0e64857843502962a4c54c8307061a2d3c7188f4d00ca11345e780d503322e62002c005000e013444b801f11360c0421a81fc800b0434003804d112e0b9c44d8301003e087c08a8631120a226400282bb00162d7c5db8abb17762ee429a852f0f7e1a5c0ce8447119a4ae42248a91061e02fc5a741158c62225c10f8905000a21ac34193b7022a145c2ef419d8f7e2aec00f8bb9119e111c34b8a91152a2a6495c8991149e3a3c187907b190220ec4a48b15053624a40dc814501ae06720fec10d000e18c4173804d11360c0444b801f043e241444c8005057621ac0058cfd06262a5474788430b36045436a8b6717b242bc5f24115920e1a0c87b8f60821b001c173804d1132226c44b801f00ae0c0410f89050576002c5bf8b7b16ee2abc3df85350a5e33f421a8a93152228f44c78a4f298e320414d8b3b07ae0fe40fe80590e4627c425a404d800e0b9c318800b00ae200402687910f4645aca11810d231644cc00f87fd022a2b7c140824128ce54ca08ac8a102290a0600382e7009a1e8ca11879122d618c4086918b003e1ff41dc886d1f2e44cc626805700162b7c1208a931c5a1d343a5821709c63b9c96c951b00960a04757868e8503328c72281ad0c6221ac72e85df267a081c776411590d6228c3f483e10ca2439a086c04d0f461e4400382e700ae21b4435800b022a01ec096889f05760c0412783a7021a528488a8113235d093e988832f284504360038115113e043402687a30f220b9c02b863110da223c46d824f1cba46bc1ac8e071c8a56c414083e6849f001c173804d0f46045498882bb025a01ec3c8916b00ae18c4436886b10d2002c08985df0bc21344040820706b20fd416381f3042e1d345258e2d1276297c284887b21190456086804d0f46001c17394230f2245ac02b88010c62002c00f93f3000a56f41cc95af2a660e9c7558ad900d6093c10b8114800b21b44359115058203441df88b1000a48ca086c00705ce18c418a810d2b7a0efc1e38d54862b01343d1800705ce508c3c880570c62002c44f850d05764c441808315065f54cc1f3887b1a210c566b0819902462364197410d809a1e8c00382e728461e448b58057100218c4005852d003e4fcc1cc95af2a660e9c0cc8eab01fa2b64918800f00d6093c10b8e4508c60432127c7fd0e9a292c523892b152a263467e81f5229a0c02026c00705ce015c318886b10d2222c1bf889107160efc88c83b9009a0ba412784e30c0e3a142948f9d11b206bc37b86d7233e1944767404d800e0b9c3188891077244641df838b11160dfc02b8281125e0134a114281a94654cc43d8311227a023c140801e862321ec5dd94a32b7a54cc400847b069e04b48b5801f18862732173c63110d621a43ce90ec852738c4aa84281986656f213fccbf12a9093e4009533000e002c8b582230e9e292c4e4836b049e227c00f95c310f64c1a127d4fd10f6315a0ccc86b1e26328c697860703623b52060c62d12223582058ca5f14b638b465c956c81330cf444a4025819603ec8a74007804a0b8c0128199000e02c45ce920d0c62093c06083a70666358404c81632af2453c5799459052612fc81a926504fd02660128199000e02c45ce863106fe1e8c6b08333074e483412780991c8a328c21681ad020216e47aa8ee72b6e14344d14099800e00940cc80b1173a18c41bf87a3284635841998bf7241a2e1c0608bff049e2dbc005821703c607bc6ea887526220fd42dd85b917c2528c2e0801f025a23f4adf8bc307320c4c04c9544816300943188199049e001c060800b10f60b8c8b58b9516ce015c6b0837f10021e8ca11828129460a4c0b185bb17b202c46518d2f03c610b46ea931107ea124c5dd931f07320b6c243801f13c604b41398d3d115502c60608025049e001c0cc82e310f62e5402b8281052616f40b1863106fe1e8ca11804b06660e9c8b5800b020202240d685030702085c6ba93110baa148c2cd80b114821d32149c333074e21d49f88ea905260b960409257217d0a4e08081ef1e010a06318837f0f46358419983a700ae21ec2dc887527e202c43f493111d52034c14084d109b64b7c25d871b00622f647aa92f703de104c722829311c2007a140c0fd0c62))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71c4c581930c9241ec0ca8b4e821b00dc002812525b601d45b680e7170a001c026882f00123184605889f175e302403d8fa117be1ecc3fa87c117d602a43ff8bd115ae0ff418788ab150a2a1c53f8483057e32540c985f103ee0f6c0528b3680eb00dc0028007009a20bc0048c611816227c5d78125181201ec7d08bdf0ff615ec3e08beb01521ffc5e88ad7027a01d41fe88ab150a29fc5448483192a28d401493c1021a1b9c0e1844e827b41ec842905680eb2d3c2128e69005100260268037000a049460487c1000e2fac05487ff15ae21b4004807b113e2f7c7d08baf0a6614bc59a8a7f145a515c4558bc107ea0ffc1fe92d9051e2db45838075084900260268037000a049460487c125b6001c5f580a90ffe2f4456b800b18163c6c5498a91152a120c7168a4f1d1e137c3db883b027a2284a318009175e2db45838c49053609da09ec04d006e00140928c090f82001c5f5800b01522f446058f1b152a3a3c41d85491e422a4452787b7055e4b6c26f899104e61ffc56b8bdf11463e8409e83cb115619245fe816d1d0210143e38b84824b01340028007006e2fac05487ff17a22b5c00588991136225c5ef8baf181614cc29a852f0fee2b445488a95131e264452786411d1e41eca6387b1160a2c64092883b0dbe2af2054c04d105e0014003886d10d621a401b852d0c32086405484df0af249bc60b8e630bc62ff40dd80810416064439f8b9b2b320b2416281f324622d5c9ed41bb90d6225c66f81bb181502a610c8619009a0014003886b10d2002c01b92db17ea02a444c889b112e1efc5fe8baf18163a3465684f90f2a1fdc34881af01aa2e148638bc1251e012c1128ad90d06445c4bf919f05a61bba112c691175e302c3ca8b85218e2f0441787590dae23343b585891526085c2918a3d1c62132c391837303ea1bbc5cd4219800a001c4358869006e249496d8899112e02a45fe8e8d195a0964aef8fdc8153001401b800725b6225c6058899009a02a434181bb99fe04f2054c743015201340028037000e4b6c44b8c0b0fee226c5d7889917be2fd43df8619105e2b5c435800b21ba52848508e5d0bc2363c5b684d11192020410381bb1782247421a8cfd0dba4d4454a8a9709c63f8411741bb91362ebc44b886d04761bbc4bf8cff0d9d02a60268005006e001c96d889718161fdc44d8baf0c3220bc436886b10d2002c45988b52216428472e84d105a60b24040835903e60e2c10b81c91496291c4e48a95197a33f434f8b9a809b00140038037180602a40468037000a001c4348c03015207f45fe8619009a2f04436800b0a5a4b6c44d8897121a05bc210928f03762ebc605823b037223245c28cff189e06741938b9b074212920fed02d1d1a32b43c6881728b906ee3f188b31cb906e6a4592ea833b4c148d340e58842143a054c005006e2f440268bc11806001c436852d01524b6c44c8897009e05bc2108c0b04764b643528b8500ca260a054c037000a02a45d78bd1009a2f046018ad7000e21b4435886926fa1e6426f85ed1d861bd460490ed0fd6511c56c823b0c1a3e5c9a98b6d1f421ffc0ce8b8507162f7c5cd85330a6a03847058a15143a263c4c889c90c921ae407240a9800a00dc5e8804d1782300c003886d10d621a444d889f11424b6c6058bdf27fa29342058b6d173603843cc84df0bda06e420787eb160e082c06986db157a1794403842d02fe2ff464183e8809b00dc0028c0308fa01345d780a917a20014003889b25b62284436886b10d21e6426f85ed0dea06e4876873d0fd645140ce86330422034c9c040a9800a001c44d808d25b5013601b80051806001c026842f086a302c44b92db015206e64348ec315b102a601b800500f6001c44b92db173602a40cec037000a2f7c5f5869325b6001c43588690f32137c2f690ed0e7a1fac30686330416034c5b687270bc902a601b8005000e2f44046c799135501361e5847d006e0014601800710d20134605807b112e2f7c60492db07f604344e789891c6238b4545819d0372023472b81ba811b0014003889725b621b44358869006e02a431793df011a2f420dcc037000a2f7c60483fb021a262454589cf1c624b6c1e5847d000e21b443588690fe61eb40dc8bd1037618bc9ef808d9bd21a048e986850f0602320ddcfa128ad06e601b800525b6039c5c283cb000e187442b8d551736530c1c589f71449067601b8005009a302c6018b6d000a00dc003889718124b6c03d8bdf07f604344c789e3037206745f541b9a0b638741cc8b9b0e662e120cec005000e225c96d81998c5604863cc883881530014003889725b621ac434800b006e185c35d90f70c0644a4271955b0e96435a026c005000e01340548115913242d496d40a9809a232c1e5847d006e0014601800717be228c48580a9021a263c54890830d061a443528bd10c2e13347898709024206847ef410d806e001456b83d707aa05040a280e385320a5c5a740a9800e0fd4032d2eb0fc62b62026c037000a300c56b8beb009a2e140718bdf033a14d429786971bce2a4c5488a991c5a263c4c8893b20f606641fa83f7129202a414c829b169e24a40dd8065021a139a054c037000a2b5c29789450a6a0f740a280a916762d3c59c8bfd05da08943c780731735038e01b8005009a2e140038beb1132038c60483fb0229) (ReplayFast.packedGroup 6 0x18f4096807b09be07fc107812f0226178c8b6811e86931994107c631041d0cf618781510c4a0cde2dc84df10610cbe0a88dd7061e456417a81510c62483402581fe862b53148a7430f8c62054444883bd05ea054444588fd1dc64c446028bf717fe0dfcab542f5abde327447e8bc311f230140a8812d17da01ec0278b6f2b7e1bf4ae78bd30c22015c3188aef170e012c05a837f07162e7480d93c123da227c50e859b12ee24ec2958b0324163f5c26d84df017610b41fa957326ad0bb665281518f3a1e8c988879117fe1ea45c38c0502a22e7493f82ed148505463c887a30f520bd447e83ad00aa34ec715845d11fa04b40a8886d27110c1e0f1824885eb1e8c5e1879117fe1e7460287a9170e4c4402f82ef94ba0bb652780051ed90b8601b88ee85bb227c043846b2a9d0b1e38985c31cbd0b0619b8d8484b300c490c81891ec509061208731114a096400f8c7325990966739824184820b8c12c428d851a2fa206dc4df0c621c4406d42bf82fa517a147c3f507f6286c180846712d2162c697424180ae0afc18082c123ae01ec427801f086a0904452891b051e0e3407c92cb044634ca160c07b003e21ec98c92b2857f0afc1d388a500f6564a07cc78b12ea03e457742bf80f6007c2dd815d114221ec959959729b20cd472881030e2623ec86940f9818e03e214bc89f220d0a3e5be827316f10a0621a8277800a4952120c241194909ce34e8693003e01ec0274241848209cc3d1801f0d3a2294a5188a518e509ce120807b009e1a4c452879d2945096643d8fb084832294171935882a301541d68cd722ee05441c08383224e557a112c3b7295508662108083118d069645a88bb0d06061c16a80310e1e158c38281a501a2374c92341f790f230820ebc68d1359059e3458c4f0cf2226c20d81672855071626f929f037721bc42e41a990de1782092c87f160e034430681250c1e06ec0d485e6837721fc58380d10c1a06ec2f182b310ee4d8a0ddc1250c1e06a626f819190f22f92024c04907764144921412590fe47dc583860d18464aba027c12517c206445ee82e317b2015c5bd81a9176e04c40968bd7037a02bc180804f0f7e0c4c41e8a671276297c71688f1124e2e4493f842f17b6482caf78b62835304c409281d717c106561dc88fd025a347c8bc82ef14e62cba0c8c2e317b224145d5404f80ae0b8c43f8e71009e06fc5f04185842e0eb4048413190fe06140278130830b0b8c5ec8bab10fe06144848ec718990616057801f1d262edc02b8b7b05c61b545ec413197c204961718d8c822b25044aa410d8b72186c8828cdd0d1d036ead187390a5635643f740a98fe60712049c79d0c62137c0ff852b0e02441203ac4671bb2165ca8a921f035e06ac685404d866a0dd201bc08b010e1b4a017c89711ee230c462802f0d1a34c2017c89711ee00bc01b88c5118615a43f682cf200e225c47b9021009a239c01b944b11d21174369859301060acc976904b10e22bac433403799aa00da026cd3f238e00dea7b88ea805f23dc55188f7112e2314461802f0e5611745cd842d17fa300c7ac838b01de0ed45c2402f8e5623dc0c28c0317fa1fd444b807b17be2fac1db83a1076a2db45cd8b850eee38dc524898527822f4447488eb224e31ec17a93a48017225c06d40098e224df2003c39318a10016002800710da21ac4348037009a0024005862f1c0245fc068809318124b6c33286850d0206a45c287c126ae474c99a802f175d002e01b8005021a2e14004800b0d06001c44b889b113201d4054886b0c56177c2f084d109b6020456c8d8f040e4f1c7a9410d809a001401b80070016225c60587f701522f4444c8bdf0d4a226c5d780090d062db403a886b1c4a2e6c3158cdf0bbe17845fa84d109b602043df90c725ee2f02051c3932aa238cc7f8400b809a00dc0028c090f824b6c00480a917a2001c4358869001618ac945811515b2137c8768e1921ee2ff45ef806b04261e8433287f503222e145cd862317821f1c6f68c0b113e2eba03ac009000a00dc0548bd1009a001c4358869001614b4306807517fa1fd40868baf1136227c45092db18162f7c87b83450d4a44a454984df1cfa084c71685e3042e37049ff84e301450436004800710d60434700860d000a001c4358c2325b504360268037000a01d45fe87f50c1a0024003886b001604545ef810d112e302496d87c121ee2b6470c84df00d6084c332813103222e145cd8ded0c462f0208ac005022a001a086c005006e302c0548b6d0796013403a8bfd0fea18340048bd1000e21b4435863f0d4a228c341828519be177c5fa84d109b61efc56c80811b1e065203ac60d0012001401b80a917a20134003886d10d6043403a88991136225c341828517be2ebc60585df0d4a04945fa87bf1c022db456c84d1084e02040cac20706b20e2c0b68b9b29b61bbc5c290c7178105b622293492aa10496003886b2516002203ac00500e90436026882f000a001c01b8c611816225c03ad12525b500be5e0802f173500260268005000e21ac01b812525b600243fa8bfd0a9600dc0028007009a20bc0048c611816227c5d78125181201ec7d087c110da01d45b6810d14fe515c4558bc107ea4b62086c10d006e0014003804d105e00246308c0b113e2ebc0928c0900f63e845ef87fb01521ffc5f58bd115ae)) (q (ReplayFast.packedGroup 6 0x42419980a706ce20545038fc31d66003c06984f30299029e3c387110bda0cb43f587db0212137c2c680a710ea0d9c06993530bca228c0bf83bd232e0ddc232881914490ef6aee82a686cf1e1c82a432d8f0e1c4408484df0b1a17b410f8d31189e0d9a10fc78709be349c10581090b1a1c442f6916d2aba1794ad389bf010104263c390f0814f1e1c3888e6109be16343c387110bda08f412181631ca643b4319804b014e034c04092950061029e0538f6281ef1e1c38884f90b8a03f407d84d32be2132206dc1630bbe178426d80c90061031e06383cb1739031e06d8b9f025a2e4c0638b9700ae2dcc1968b950ee60f1c5ad8ab3114a241444b88f1173218c4447838b01ee0424348821f171a0c4c0e180af1d3a2e2c0de92791f6a3becaa288c514ca299c3328a3512763ddc5a6920a81ef036c5cf8631018e0cc4075c8f1112e02bc07580f681b718c41e58b9d120a2e640138b9311960ef4a1e83dd015e036a1eec3cb06622e721dec3bd07974eac196c0c700ae0f1c0a1c04b0f3a0b9c31884df03fe149c2dc84f1251223ec81c40db971a2e7c02b8b73078e2d6c5c5866d258e3bd2063cd8b018e009c31688a5146e54ca063c0c71732015c5b98b8d06260f1c0258b5b1726036c5ce8791028618c41968b8f173e02bc5c5866d1f922d4a06dc057078e012c45293ab0f0a036a063c905173a031c9d543c7a9b2089ca9943bd89ae2e72123c815144a49dc12380372499071631981c48777001432343b389c236ca1d8d52d1c4d0dd6a038c6286e72a9440a8a812bc6164c091436ba8d643fa1b0c22b086e0daa118c633068d06ce11881b312910cde5de94d916d24aa40968be700f62f6c5ff8669025a2f9c5ff83610c1a18445e6879d066d0d860968be703860d8437386ed0d2209042cd879d0c3616e464391ab207243b438a93ba86c32fec5178a4f05761f041a4c0050f690a563498af683a30a540e841cf874216cc2d69253039d0cf630c92a681272b9cafa921101250cbe6678f2a863318b433994d1114216ecae3833f2b2e057a062c7190e2e03147bf430f80961e4480c862509f223e42af42f591f22a02165d0e118f50a3e03d828f27cd01d647c889f00ea0a5a133c2cb0dd10156312801f00aa4f42117c2671d02137490c41318c4a0152013c03f120e18ec01f8d530c6e0cc40968ff7120e18dc447838b2be61ea43ce876d164a04c400f86dd120a02bc180866d05760bd420a80270d2208bc1878bf117021b545fd430f8cda08bc18794d7170653fc5cc430f8cda33f454993f51c6238b44a984e30daa182406a842a845f2efc5c68bbd01de2dda013c8d715262a4454a8a97147a38c47168a4f29ba009ca928bbc804f3a3c9fa95832b0e323c3df86d5004e08bc5ac42f58d4a235c5498a911c6238b45278ead29ba3e14174c005191d01564a19484807f0ba401f80550c621cc43d1892e85d318c4ac4803e85970c64029411f8d462842029c95128e900fe02a803f00a6047c30d82cb0f260ec4aba8d23234203fc74682e9195a4eec37981a88597047c02980550096050e2898e8d1c761e4437b411f80a6050caec80531b5a0b2c01f811f2ba90bb6a7880808597050c316912100a5050e01f8053111200fc967814317a50546ab18fc6828701545b78143173a03845f68611142e30145f6803f1e3630320a1c9b300a7301402a8b6f023e2fdc01f8c0d15b62ffc52a876f02a204c402b8b870286014c5e993a10b822a4c1108223043a38b45ce88112a96353c5a28bed0c221b6a029c143226600fc606811f0c62050c02a805700962e1c0a88bf7180a2ffc3b78a5517da4b445498e2d1bee38dc02984e3173a085c6558e85196203f436b83330b123b9c58b8f5b14364bdc07d414380ae2e1c01f811f17ee30345ff81511786204c602831302621dbc52a805516de2b6c1768df7215a0b2c5e98c4b274211c416d88112a962a642a98b450db618442d08a0d12a224840a181b70b010bb66068bff10263014189876f14aa291c7168a9514be4b444bd8caf1df6210c4a887d321750b2e01f8c0d023e18c402b8b87178630145fb8a5509c63a1434888cd152a3a3c9888efa830b168402c8a1080ef18c403b4151807e18c40c281511a021ea4ab7425783de1d741244151830a2fb401f8c0d023e18c45fb8c0517fe1dbc02a82570f4a3094ace81510d2255ec96742578fd218c42dd8d61074e0dfca60891b09764bbc50285df0bc60f8472091db0cee4bdc3288f8d083a4b8c17284c105964c3c2534185807e303408f94d100ae1fa425d8d3522720e9c9c34055aa6a00fc02a8185076618d408f833301a2060457982072b2607ec8c685e680ab06143568791030a353c5f6863526821ab43b680550766047c01f8c0d17fe29542be833301a2444c8008af31dce35d44694185970e047c5fb803f181a2e74af78bff044606148658faf17da244c6028053148e2a542be92d0830b57bc12b811f007e30343d1938682a300fc45090012b3a0614960411f807e1e7408f8feb0c4a04bc0a8891b0b72137c87685e324ca1c4c38a93bb190d054608f879d19e20e9c08f879d007e1894097892f0b72137c594411f8c62468ca6c803f023e18c4097c79d22724ddc639411f807e460c52c403f80f604b417a830f067a0d24197815105da23e447e803f212a) (ReplayFast.packedGroup 6 0x1feca9d42b7856e01f2196c5e50e1a138439b92e880fb251c3f8404f8aa22512004c07d174a013c5ef842b0012101420b87e71d7901f60278bdf00122edc03e839107360e745c88b7b16c60cb419990bc865b013c2078bde80fb0cb45f0804f17be10ac5eb807d0c2a2d8c22194a104123af218ac3a50666363c990943e80fb0cb45f08009176e013c5ef842b17ae01f421a88cb10f20c545ec8883041229b465c908312ce0cf47d14315809e2f7c43c8bd908e611043b683e916f6084487a88fb0e1901f60278bdf00fa0ffa157c8fb0e5e4faa042c619207101f61de8bd908922e9403e8d8f010a02a6437820909c217aa052c7150e22316c07683a5062902161de8bd908922e9403e8d8f0fca151c21483f523a2013c5ef842b17ae00245db8ac3014a2d8c30a839d015202145c890271c8d02a60278bdf11061db488040a5877a2f642248ba500fa0ecc6c74085885e29bc5368a79131e310449d8dc707aa0f5c2448487055e029461a407da3a22f8c6e18bdd00fa0ce43108b6301522dec1088c3f1a620c8a03ecbe31b862f748e8804f17be00245db807d16c63b345bd839b0f02113c44182090109113e5f191d100fa2d8c7668b7b00122edc5368c4120b22e4476d8bdb0e22110443a407d9b862f742158bd700122edc0548b7b04220d7c9e380bb172236fc03e8bc6815300245db804f17be0e742158bd70c2a1e044418a79127629dc51a8a751d1e00245db842b17ae070c0278bdf0c2a2b0c9128fd7085a2d3437580a9080511261de8bd9009e10ac00484170fcd0f7606a8dc6872b03449984377862618540e192251fae0fd45a688450dda1ef433288c686471c4c4714275a04231ea117c89711ee408466a8460810b10ac5eb804f17be0494307833c805718cc06d400980120214117827517b900260278bdf1d7a0c8c5c8800917c60cb45f086ef23a223dc9df91bc8013013c5ef83ff005610ac5eb832317222f1c210837714da32e478d950b17ba00245ed43778666113c96c8b628647013c5ef842b005604945e38bd7065a2f841918ba506ee3e944e58a930906366c705888316c60e54224437780162f8a191c32d17c2013c5ef842b005604945e38bd704f2039478188f717ba2dec5f18f1b072a4e3213fc27f09d900d6480803518f620748024035920240c401a402b805609d61ee840481cb226c4fc402b97ba00ac1178084805710ac5eb8bdd00561014210837701ca41941918a6f14ea29b45278a4719723a1c7f8842d174a324444d8335052232045ec8f0316f649fc5ed85b904e903962028be311ee03921eec90d01cb013c5ef887901ca2f62191c04f17be220c43c839717b208248e18b62816b11143de8276810b2f6c02780b517bd00ae5c88323042e0214271802b08e22f6c1ee874f192629b422d44718742140427f8243048a492401e946c88b7113c5b18fe30b2653ba015c08509c60c8c5c88333009e2f7c5ee802b047a2f6c3ba8dc1148e29d42278b63238649ec2b2823a8057013c5ef808506462e441ff842b009e2f7c377842103c63af4109922101ee4944015408586462e44215804f17be11c4121823d048a171420286ef0842021491c8ebd0e2203dc3c3845a81ef0ccc1d085bf1a26129c07e923c810b2e44191823d16f6021410b890d01ee1bbc0fa8421074210ac0278bdf020e113c1cf8a7519a6098418284b088e32f6c5c88323042e02142388bdd074210ac72c8b63089e29d45238dd10e9a2f8c3f989010f9e11ee37d8c7a88e331245238a75089e03de72c8b62810b013c5ef808517b602d61ee877517b902163b683231722013c5ef8def047a08bc12285c516f62f743bf8bd9016a03dc0428d1286472e44199832308e211a49308bdd0eda494c1ee850124550f760278bdf17b61dc43bc83dd17b111c65c883a106d22f8c2349253085a0ccc1c2918f16c6113c5368cb9119e1fcc6608bdb0a020df2191c36917c611a4216918f16c620bc1918a71089f10ac5eb804f17be1854196888317c221e41cf844f0ddd11a61d083330701059e346816688cb05f400b446383560b721c3c89708ba23dc1c381af0761117e5a68fd688ab4514270873f04160d5c07444538c5e0e941a3444f97b208445bd444981ce2dea06dc16324d6036a223c16324d6198a142c72b23fa18ac0d2828488870cb42208be088570cb45f0842b0883013c5ef8879204e2f62215c32d17c2013c5ef887919be2f62212c33b10a2106e15f83f2882b00146c3440f84223af2202c04f17be0ffe43b8be087fb409c66f432397ba013c5ef87810eea0c8c5bd8bdb0e22330a1f8c4531ef90fbe48b85ad0b66003c90c941308be0c8437f43e9809e2f7c3bc877f17b6040c5ec432986520ed4254422f905e013c5ef8323009e2f7c3c08b7b076a08ba1f3ce8d195a445c35e919e87bb2c845bd43cb89de35b20d0c3a10666494c253923d034251b21e3c1631a8a198a024d32b0c66012409a43bd809e21e45ef43afa866247a1bbc04f17be183430a83af16c50d9e2ba8c6302450cb6027887717bd091e2e2860a8207473405340b5903247ba053c78709be349c10580a7065a1e1c3888109124a4a2c87686310c66137c05a85ed0fd6034c2f2805b06b60f24123817f26a61f6c2c683bd153621d405c88a3020611548cb40a78f0e1c442f6832d0fd6))) (q (q (ReplayFast.packedGroup 6 0x5c643f8171080a00cc1d38027032a041c02b830e82e300741808033074e031c0138a2100ae2df45dc814317d206541cc8171036e085c15d8cfd152638c48a3836c836f009c5dc8057032a2df41cc8143018e007451082bb1b7505c65f391bb1b79050e0ca802700ae041c482817102864d620b8c03301f3241401f83a701f100ce0138241006607ec5f44033804e00cc5f28241003e00741808bb9086a015cab240338482007c0138287179200741808bb9086a065402b8b7d07322b1c1498be705b22fa47f6930106261ddc5498a95153238b4747893b2b72210c24681710aa606dc408803285b3009c12081fa852718c469642879e9e007418080271772090400f8435032a015c5be8399158e2f945778be70ee6204c1438be91fda0c4c67e8a93152a2a647168e8f1276254cadc8843091a05c45a48571036e2542143c027120a18947554241804e090469d88f126b23d3c120caef15ce009c120935884f70ccc57982e5229d0906478892701d5083e00294b283f72414ac94195832a009c1138b64832b00fc0138b6529b24bea0aec313003a0c0443f920b15ca10b421a83f507f639142028dd5007e0c1c17f95ac825b05141ec411397762f945bf8b671f324c52013d13d00ae18b401388a5003a460c08993f319b60e341cc80c72b7a0ccc0c0905901a246c416881fb0bcd044e01388a5025a007c8c1811315de4fcc00e830127ee0fec21a8cdb10f60c4c5f8848718864f92089c11323064fdc0134113825a00741d380c7077e460c1808027114a007c0ae920110f620040898bba82bb007418083a7018e460c01388a5025a007c61393f3230e336a089c87b230e2d9c14989e481630d8c51080ee815f095c46b401d803a02bc013815d032a18b4452952b27e500760ae8195015e18b40898bbd01622ed4096801f003a031c5bb8223041e002435295850ee628dc5dd420f815e009c0ae8195114a0c649f94195a26602be0578731016205740898287015e0024482803f02ba2ee40898bbd011e007c0b4c807024d02be0ae80b1022600740b48bbf109e2ef45dc80af007e015c143952502f600220b4c0af00ae0ee43188891003a044c058803f048206543b694250576007c7e98a931c5a50b499b863107722a547478483018e4ff40258ae701e605a43f495bd1076002425d86111e123e520cac0b10226227c47e8457271105ee0608a4282bb057405782d882bb11f40588113003a21fc0ae840500f604b40bd8bf1179a2f9c19b8e11120a18d44b2803e82f721fc0ae8405011e11f443f815d080a01ec004812d015e00fc0bd81950f3e02c40898631041e2b9c26f815b04f6343a0cac87f02ba101403d800908fa04b4057803f02f602c40898195009606fe318879d03fd065643f815d080a01ec00480af007e11f409694d902f702c4120801d018e2f2c5f28d3d17e603043928a4316ce49fc3188e6516fd05760bd815d01e6044ca6c80570285057623e801d018e10ec0ae88cb022600740589453119e3c5c4ca83c30481057600e80c70876232c08980b1152638c40ae8b1b179a266c13b415d803a031c21d88cb022609dc4ca880729b22da2058c113003a02c402b815d120a365401f801f032a0b6c0df930685b7057448282d990f600fa0cac15d1226390c0aec17b02ba0aec02b80b10226007406388a510f62eec5f98b7f17e21ddc16c415d8c4a02bc89980b1032a05a400493fd02ba228400e82db2af65654361958f081a0a841f883ea85b716e400e83431ad634aa0b4c2bb007e007c0939358816302c438985b905ce3942058c5b901620b9cacb40b18b7202c49dd8084816302c41a185b902d102c62dc80b101560212058c0b10b72565c450945f002e06ac64342579522062e4c883ba822702bc089913329d6007402b95ef2b6218b401f8a37193e0c4464e41139b16044a093c69701823f12089c0af007e007408980f91111044e0578113007e007402b95ef193a040c25c4113913e1e2c40a8c7911f25014a0195e7249e388c432859304e21da2049c4e3065d02462b48628803b0e9c906801d09ae0cec45085bb10ea01ec573863115de2244aca87a300d61fa46be959308a202448f8825680eb553ca2f806702fa347200ec09308ce227c19d812700ea044cad68441189e165c2318419186e0072089c075024e024c233812d113e0cec08982db03163914697945f05c3549c3ef42db88ce0cec4ea896902fe517c93641278126227c233812d067601d4abc82db024e03ec25f9104824f058c17093dd00fe12fc09342e1913e1f7c87d954f1dd60b8216dc09308ce34ba03ac093113e01d4233833b05b6110c1c486b51e46342c0be84fd002d110e049846706760afc72242f5a24e06bc91142bf913e07ac79182bf0fbd0b6e04984672151024e049817b815e00fa086c03f120a194c5aa8bf10eee2dfa058c17b02fe3b3a049c0b10126007c6d6800925f61a5c004801f01822a44abb88cc8183264433483ba816322940498c73114a024c6d6879709be2b9c318921103fe402c2d8810c812736b40498d4f10f618b4452801f00122eec5f880c106fe310c5f9876d241a2dfc07982db1c0602c4a51407588ce0bd403a444191e20a5a197c32f153d10ae1808bae881f23ec1964405803e302a1ffc5350a5e2dd21f4cc4f01b50f5619282d6877b) (ReplayFast.packedGroup 6 0x3ca1985930b1204bc1f5817d093e03ac7e187eb013d04be07892232866031400785890676119c03a8ab51e6247bc04f407588ce0cec44f807b00ea03c491180c508ce0cec44f807b0116109417b82a1232204bc55c93dd28be01a40bf8541026242fc095833e82631804499412f80f6227c233808b084a0bdc8c882a101e22ad491183a506a617fc723812f0e2603ec01b412f8df23502078c0c508ce0cec44f80f1025e04c4aa782fb0fbd04c603d945f00ce05f477589d4825f119c19d8389070630b417f881f07460922078c0c508ce0cec44f807b022607ac078838882270fac23283f281e30cec03d8467057e464406282fb001e206c2cb829701e204361d2810081e301ec52680071cce247a062c00708ce0cec44f807b0112021c06281af034e109407880fd244652044d8941f07da07940f887f3057e4644773810d224e247c9258007180a0e2c6048bd316de184c5c387811106463453a84551d1e1ef4846410d9092212c39d40c588ce0cec44f8389018a488c91681ab03d61f7a062c33b08ce0e240438089113e0314a5681ef1de6078c0f5882707e606ac0a7806100d90316003833b08ce0e0c1c480870112227c00d871308c60b74a40814f033e031440a87610eb61e2426987391e620fac02d82d5093e00c448f856315da1c1a062c0890676006c2338389010e209c0628248820b001c978409f800e0e0c1c482492802027c1388861123d030e06180b881d7001c6ec83af11dd031e5f695bf1f7103160038c0900ef1ccc9564057800e2b5c5d7814702820ffa02ac42d1dca4de43de92bd10f2265413b403f800e16e42f1835b06be12fc0f4820d1dba03ec1e44027800e22145e0401f894a232200ec275045d001e01380770e6218c4062801f01d60414899833118e6001c00e833300ae009c947804b0c6231349298493253613d42c48b2719563d6c58b92f7277500760138631066200fc43d83b919e21db47228d2f042e03f49cc920f0d224b0a003c0270e6204143188331226631cc01f93f9003e007418080c7088a009c3988631066244cc639928f2b7a00fc02b800719b61ff4a864007803e007418080c7088a009c39883b919e21db43188331226631cc94795bd00ae2e0c1118007138a38c45238a930e9e015427181e0820b009caec9019121204c2075c0c50c62009c1988027025e528a062c6312316009a03bc0770c62009c1dc80271006223c679891526b101de2f480270dba03141d687310c62200c5778cd92b66007c086800900ee03ac08240778bd21b740868009004e18c466c83ad100601dc57795b319620ccc00f803f0e62569413d86110132078c6ea84930706035415d86da821b009c31883ad1006007403b8aef19620ccc448857d07c209ec01b8f5f0132078c2498dd481d700fc09387fd22d503162f480c5004e0f143b691f50c6a57443d495711e1a034428e85e310d608a2062c02700ae18c41988631004e012c06385e9018a06fc8c5803f003a0c0400f95bd01c22be40a840c59b16009a053c18b13c5023e59d864e804f009c11380c4806701ec004402785c6029c019801d0602009c5de8bf116d2023c9f68057170203ac482916a81d70aec5fd8f9f2b01023e053802716d2015c0538bf122d6029c5c08bbd0066241415d8bfb01d6560a013c027011e0022013c027003a01ec26b801f007e564c07983a70cda201c13b408f8066009c04780570c6235841bf876d0f460434478803f262219a414788ab151624ec43d8508821b0aec1d3863f014e00cc013801d003e1a5c99c8a931c5a1d343a5821709c6328c7228477035a1b5c907810104f503ae546815c811f015c31f80a72b6204345bb8b7f011e2e0c32981130f7e0aec063801d060210bc053887f000a09dc0b8915d080a37dc52880eb09c638c41ee8caa82270aec053801d049e0c02086c63f021a023e482808f0225043600280c7014e0aec0b8810d1c6e1ddca114171814e00741808a431496293c4e494dd29ca5642086c8a5120a06f40868e36828745f45dd4113803a009c00f803f060221ec08940f986723c3c2788841195503160688635077e47a40138e9b003a025c28e911306ba46c42f340a7814e031448295ef0df9029e062887f014e4d1c20240e38f6e038c3da40a7814e03e45bc8bb5006603144828bcf004e007418088cb086a57bc5b084d724163e8c4f08cb9057635da07cc0a7176a00cc0628905179e00741808abf20ce4484478860d003e57bc9068b61018e03e426b8fa481f30e3c0e1874515262a5c54c8e31146a24ec22686eb0aa20c2c853859d05990316af78791018a1bf407c8cf0818b57bc01f805715de32740818143074e0d3a058c8710189029e0a180a7004e01ec26b8888814f57bc01980a70c1a18448908b5f16b2050c08195cb01622d9a053cdad00ae0074053803304e617a423a80c700120c0457780f9057606545af81712b9506569e0951f142a083c5df40a796ba029a0b8c0b116b1050e07c8aee816320bc3df82bb1df6083c52e4033804e00741808bb9032a041c02b8b7d0066050c5f480b117920e9c0638f911c6227948c3803f02e223c464e80ea82e300cc1d3802702862fa400e8195020e02c45e48f911c622a4c5108e87003d02c600e8033074e031c013805716fa2ee40a18be9032a0e640b880b117cd)) (q (ReplayFast.packedGroup 6 0x2ce04c80b30709018e23681230a0255a4031876a81631c6438b8333074a03b490d80b0843f0ccc231821f08cb1c4403a44638596438c4778fe51592003a10fc21f048611861999578843f0ccc43a939b11de205410f931088b71f0409844558cce11521b3c8f3112e0d9c8748c7a88b310cc0a283d682e71f6c0b944558cd62d0a1c6ca0b028e0e340b840b18e2202c2227c83d0aa6210a224c38f1a850bf68c782fd0b7d0dd61ba882283ff03ac0ff41a5834a47f2016cf2f0059110e0d68cc481f3186407c43418d060d02220c06b2bed0cb6813832c863323cc18c41cb83960122052c7130149109631f868e884718fc451441b8c7e1b5a00bc63f002d006631f8018883318fc2a1440d8c7e1502200c63f0a89059631f816487e718fc36840098cc200221f8c65900110f8e32e800882bf057c004415582aa00221f0c67700110f7633d800887b319fc004415782ae00221e4c67900110f1629d8008878719f400443bf8d8e00221dcc6b300110ec63588008875f19d400443ad8ce600221d5c5c700110e9e2dd8008871f2264004437f914200221bac719105107fe0ff9390834b069439542a1904a0422038c2a100e10dce150847486bb03ac6a640f9812e03e21a7c8f306e90d0e22e83b0868322e47ac42f986760be2000c0010ab50cf6a30812a866f048c8e240c38b8a030a198c62b156d0cb6104832c8633225c1b9414d871a56ba065c0cb0299072e31c81ca80a33e3c028431180022d12114c41704510c3e22c8d50814b0ce4052430b8bd20cf2180c79519190bde2e885d685eb240449841d191fe0742173c33b10a10b9630c91aa85c70e84a3642e1902e3c9216ec71108010b6e47b8aa285b323d4a7442cd902e3aca162c62b1e290afe31584228577227c61b42b1913e4c2a152d4a9025502162dc80848543308408441678682059a0eec2b103b90a7647a8cca852f1c54a3442938ef6051a147d36302550a2e6b18108850f0a2c0a8427b81e221e496142758e261c5407d4273826204340b88777039103d607a926681873b740614007800e408a138c0070a79098e00387fe849f001c49b402f800e00ba122c007277109060038d08801b001c006406f800e01ba114c0070fcd089e003829c8393001c0e44133800e04ca107c007281907fe00392ba83f7001c99341f1800e4b4a0f0c00723cd06fe00392b0837b001c95a41b7800e41020d6c007160d069e0038cfe832b001c72a417d800e0f220b8c007170905760038bea82b3001c56b4151800e2f020a7c0071239051e0038b9a8263001c601412f800e2462095c007181104a60038bd08227001c5b6410d800e2ff2084c00717e9041600387aa81e3001c609406398f6171403188ee81d7001c81e8b9b22c22f0203dc00700f600243ff8c091f42191a062d433235102de00392aa813f04145fb4061800e018496d4075800e4b6a030c4670676227c04f838900c23c8c4ea896905ee3cc40f2807504921c4475f873f097a02da03ac09f01e1018619d8467013e0e2444f806103d60bdc1f1954e80c301d416a80610fde159cacc833b08ce227c1f9809f070601ec1a883532382179439e816301d613f40894075800e018419d8467113e0fcc0be809f070601d403d80c501d613f4089801910ee0d4405b80ab2072137c2f2862b058903ae19d846707060e2444f875b048a2ad424f80ea818b0cec233809f07060e8c030833b08ce227c1f9817d013e0e0c1c4807b018a042408684fd0226006461691c506a202ac91186d30de61be40d4873a821b0cec233809f0712042444f83f31de61c441228739001e134c0ac410988ce0cec44f807b0112022c0898249103e1c44aef9222818b0cec233889f07e60e2403d81090226031404590e30491042619d889f09fa2b2462c40c5800e0cec23383830712227c61691c52446127caed40618676119c44f83f302fa027c1c487eb01e20434094810918f6078c03087410ff20312094c09f02fa1fac19d846707060e2435a82ff05e217141a8879910c21d0428a85050c0d0436372833b08ce0e24086810905fe00dc911410d8676119c44f83f3071201ec38a81e3022606ac030873a8213227c12488151f861e0c9118593245a4772078c33b08ce0e8c1c140c584c6181204fc4670676227c03d809f08360faa04fc09f08ce0cec44f807b018a0bec91180f12bca00dc16380fa81e3001c19d807b113e119c04f80c505f62ad417b80f107da3b9c8c89223123e1bcc37c86bb074a021c36240f1813e01eca2f817f0e3d0316aa782a700ce517a04fc4670676227c03d80c5054a027a062d2a10225027e44f809f0dca1954062810905e9031619d807b08ce0afc8c883a5013e399c080409f800e01ec04f9223052e031407e800f1036293448f40c58676119c03d82bf232201d404f9223052e031406a8877000e01ec0048bd10ffe2fac2f980c114290316003860d160e0eac094810303fe212c48f409f867601ec23382bf2322227c0d78c7b001e512c08083ab025204ac07587991f3901d6233833b113e01ec06280f1244601d408982a503d631ec1c4810d232101d6233833b113e01d41c482e10676119c03a838901e22ad491180c5113e01ec04f82f707d605f400c80b7015604bc37c9038825f021401b409f8676119c03a838301e22ad491180c5113e) (ReplayFast.packedGroup 6 0x10d40868cc11522263c1fa83a7036a04fc2ef813707c6163c30c86910c1a101421a810d19822a6449d815d006e20b431981130386429c245957d07320c142cd95a902e104de21583f502760f5a076c40502a210ac21a838f0792231c1fa83a702ba04dc0c381b5027e177c0d883e3027639040e0812901da259a0e0c60b09fe0bb20d8c42b07ea0544202815d0d22163c0d888190da6003c30e85fb022607047b480eb272d07065759072836310140a8842b086a05741df81af036204a44b38a99127603441fa81510226429c1c580eb069a0e0a0dac3f12726002209fcffd1d92195c1f14137880a05441c783c9118e0fd41d385e501b20e3c1e483a7001204ec127842b086a2344076ca91131e07ea06cc38f0ab24ba2065c3c91c6902fe38e813300c605743de80bf019603b4202869702a210f446a8a91132203641dd412d8b723ac430380fb097e2c5c4cf804a81b3036421540ed81961c7409980bf0856057403184050f7a03b406c85330d2e53d446640ed81961c7409980bf0856057403184050d2e05443e587c90f7e1ef406c80ed038204b421f86a31422057420285a3141104b60a8815d0382101434b88d515222a5c4c88a350dd2014c0ae84050d2e04fc32440ed8f7a036434b815102b2251c586843f11aa2a5c51a8b4081b3199471a40cb8e3a04cc05f842b02ba018c20286970f961f243df80070f5a0364076864f113605740a8899115222a7c8c081290196051a076c7ad080a203c0ae869702a2056421f8b39128a19ac0e0864b132228bc548826681b31eb4031871d026602fc215813b292a057420286970f7a234454889911c6a199432340cb8b72496475840bf82ba018c202815101b20014031840502ba1a5c0ac87c90f96032c05f8a4f13221c7409983770f7a1eec323829905361994335808f0c9e231c4a384b3028a2c342b68d8f080205ba065c9910d2e203440787ad025a19ac4a38b0d028a193a05fc0bf0e3a04cc457886b149e2644031840502a210d40ae86970f961f243df815911aa2a6449d80050f76191c14c866b0c9e25341e889bd2942044c85381c30732542205fc0630e3a0ddc09987bd0196226c0d3838f017e2324332818b01d904b6406880f0f5a192c0a2814116a103b62028151085603640ae40bf880a054444d842b071e069c435815d07ea22dc6c780d9086a1f2c3e48159131e02fc4a2812d01da2352096c7af025a2ce2076ca9912761f2c0ac87c9086a02fc4a689bd149e1efca50816f022614b485381c30f760e642458299062d03665488de681971c740998eff06ed018e38e837724e604ca020c063013e1ef4199803301e24c441bb889700820494ab38c9b01b249c409b80cb14ea29b453b80ed148e071c6d58a350716008c3df80f386ee4a3471e869301e257f45f88b672a961f143e184e90369032e0658377110647540798b66826f1ef49888c9b0196225c020956706ee03c419983a501da220c43c8e9d0cb6033c0c080d110ea363c45e81e90bca135438d40ed86ee03c40198a7514da291c0e38e3d01aa0e1410b87bf2bfa537a06cc6b706ed027e04f80d9112e4c4206cc063013e03c43de833301b211b417e8d89262201041bb80ed0fe60bfc17d8469245e2bfc1c586b72ace032c1bb87bf05162b2c5b38ba916fe220c9128a7514f23a3c49d845f080503b63de931100820bf42368d890096041419988ef11d223dc07683890bfa18041f240ed8d220bf402581050666085c11f85c510ea1c6c26284c7097e03b430683e481db0ddc065946b01e21ef44418a7514ee29e45238a35127604dc4638665054203b437392e6826f032c3de83f51b1e22f4284856b0f7e03b42cd86eb17d1036604f806318f6036494d882681b331ec06c40f3873a1efc5b540ed8f7e2dac0e18be881b323bc94d8122819703645df409f81e60d9c04f40c985ea1f3c1d0890103a211ea031c063112e21a406480890116207c8f782cc8193018c44b807500c621ac43487bd0196208400787871d12134c26e873b04160322065c06310d221ac06587870ec5032e065800f0f0e3b7a065c7bd0f0e3a2475d84f309ba1cec12180c9842600c406480ca80c71ef407682dd08ba048c236846f103e04dc170806323de1ada058c123103e0b2c280956906fa091a031c3010f7e03b416e82e108ba048c40f9263085a087c5dd8b7f17ca0e6c9128b670162018c09287dd07ea033a170c7bd08ba048c236813705c204c209bc31911e60d3c09b832a85c3048c40f846f08da1efc8f7810885bb03b410f82e106a20b741bbc1310f7e04221a8c8f515810b76199846301da1ef416e8719048653c41c0939b05663f944638e3506a233340f942dd81da1ef410f8c9b0666118c092924b05c209c401981631c9e1c5c05882dd15d60e2c4418a6d14ee071c6d58a3507be49c46338271110629dc6d5802314f224ec51a8a6d038e29d47478a6f1322058c349819301aa02e409d8271114a1efc3e287c30c922eec5b38b7f0a1219ac1bb840687bf04940118bcf17d22fcc5df828d16d61f2c3e481c320ae01f6375869b00f90b864798a80843f03b48138e5281db0ccc076821f15022b0447588e908c64c4440f8e5326963bcc0b1421f87be048c237881f23de1ef4170931081db087c091846501da0b36166931081db11bc46f846d23dd)))) (q (q (q (ReplayFast.packedGroup 6 0x238446e823302c2026e056809a830f00c462785e1030e231a15ec3c9074e1b744658691057a10840a7428d851a2342161c4d109290a3668b869107920e3c1d383f10a5a514c0818e8d2566573414642bd871e230446282d507e20f8c63594e2856b10ac00587b502b2038c02b83f907ad0a869eb860285370ce4904808085334b6443993de84ab21cc9048162849f0b041ad816322a20ce2124c619214249ec27c8e8d0096148c2b085890b6d08c626f810318022fec3c08231110629b465c836525964284104834a8463040c1c5839f04622da2102c7770eea05c20fcc3ad074e38620e8ccdf10d622fa0e2c1310eee1fd42028129022606b40ae82630ae6542c73e92b915260874110811b84aa25c4716811b2a960c42023c4df0f42011c60f415b952204ce5278348808f04cc023815b10d2103a099c7a102b6137c09c8c1f10e223ec2f282052b31002e005813306ee116c1fe812a82ff020487b8297053e44a2099c00b026605fc00587bd121623244db81c1884e2b620ddc3070e7d05fe0058683001604ce0cc813282e70c8417d8862826f0ee4383408f875e38d203dc2c3063a11e2001c79b000501be0a8890b23fa26dc34192eb0d1210141c7842b003e4f146a4401f8c1a185c31781292a8e044a005c7bd003e0424047840500660b2c086807b08b604c409587c50fea225c005815109be04dc0a3806f02e618cc0dd406f89be04c40868ac50e7e01bc0b881f5297505ce089820902ba070c0ac88c721460fd40948263133247b40fc866b087210dc58a4137912e04dc00d871308c104de813889718ca020419640a78dea556c949407b814e007c04784050596043408487bd000a2c840b8929f001621a409b8035028e04a403d8a231c6209e4150403d920221a443887130e2a00d41a190e9049200f2053c08f080a00cc00f810902ba1ef40a88173025619a4053826302ba00140e28113035a070c0a540a7811e1014019801f021205cc09582cb021a16e406180a702d310ac44f9597058e0204042414b8c8e421437340c3a4f6136406140a782ba1ef40538733043d029e0a88113038619a40ac8147085e03ac70e89e5014e052c71886990d2a1f341b0895081870ce42dc861d24f645fc2b2842526d605fc10580c281b30d6c1af821102f902c60588462807b00f41c4408f803e04243de80d9011e04ac22d81690856040c003929f021a2c840b88137028e11141118dbb07260a8209bc87110de21a405281c1026d05a600f81090206023c095845b01b2007c084815d0f7a04340b483a7049e04a4a858a931c624ff478181d1022605c413c8335026e051a13cc22313b9093e3de824e84cf23ec0424169821a04ac0b4815c836f1c4c788408f81b2007c084815d0f7a023c208827922e6243433283c90d2e040c12b8fd2811f007c0848247036e10ac45280d9003e05740ac87bd011e0e3c21088c6811f023c5489558811f1a5c00288071322293c1dd864f20f61eec2aa814505320ad414d83d300b2251c58a808f11ae2c3454b84e50b0506de00f8109020604340ae83c90d2e199412b8d6481b3007c084815d02a2036409582bd02260b2c0868267152226440db886b034e0e3c82e8665077506de0ae815104ce2a444c88a931c62044c1668363036e04ac16e866507760f2216ec12b0212232c3de82dc859b04ac0a8810911961ef40a382cd08563b6c0b8804705bb23040e2814e859b04ac11481088597007c0818108857b0364095801f0212232c0ae810704520824664842b0196053c1238109041e054421a81c313d633041fc8a97057a28d475342bd905e056416582bd00b10b2e0a8843502120564417820f00b2429c15a906a81b3229c22d801f02121ef406c82a1838a044a133ccc11aca10ec0db40d988b6007c08487bd04ce083c45480d8841f041c0a880eb07321ccc0b840d9820604340a8815d038627ac06c815102ba070c4658435041e10ac15086e7145e28b44c88cb9077635941d3837f1ca60432150c08504c5099e08381ad049f0364042424782060432001c21100060abc3a040bf87b202fa0afc15f0171087e2dc861909be428474b8cdd04123ae4035842483f70ecc18a405980b2295c3ec41d5871e06d20e8c3e107ba00c4109942905464d5c191808083830e843998f9705ee188c2b08b3f08623a5c012929f03631ccc02583a10e2623ec2c28da7094214942ca8502804b394c54e8024826f0e847cb862309c203b62f280d991f64a7a065c60d216e06b205fc3c3006102be04381e500a1003614d800c80c70e3c46188c10786216a00fc71d06ee02fc099890d0f7a018c06584211192313c193866513f2226c215838f034e21b420292d9003e0e840a38445015e0c9c48687bd0fe61e3442f40cb8e3a04cc1bb80bf00c61ef42108405021a27e444d842b034e24344648c4f064e032c044808719f656343b687a702e206741718146819724344648c4f064e1a3408689f910da032c0458f410eda036496c81d51b9d036644d842b034e051c751819d095a12a40b883c103a9032e48688c9189e0c9c3468665021a27e444d842b071e069c065814704ae469a065d253252d02fe38e813300c610141bb87bd02a202fc1c783a70792231c1fa80cb085610d4076810d19822a444c781370bca0364004813b03f504de20281510856) (ReplayFast.packedGroup 6 0x4c444b803300de051c0a8800102262664094861901f24664071842b085e00fc08680f101de05c405680e90d220372074c6051c7e180a01fc619007e32b206ec14702a210ac21781310386056408681610456062c4e089e3145e371c24486e901ba0fe458a40e38a1a0aec9b78c7b24ea383a027c01f080a49cc44b806f1406013c0688097022e1104018404f80de007c202889724e6280c0ae8033028e0544089804f0252098c0d693c1143a547c4bb842b194e105c19a80bb08820d6c1af803102fa080c26d80e8809f047400f840500de00ae44b88c50b721864223802b02fa3d52015c5b924e6225c30c844729e202b200fc00b028e054421d801f18c209da00fc14702a200ac341890b0d1211246a1842b10d6007c9ef90f70b6a3d82015c14702a2057401586650792460434b8256807f2bac01f402b82ba051c0a8804f02522b34089802b10d65282015c151028e057402781290e922a4c51e8acd02260344005806f0212481c07187e310a622ec4248097294218cc09a802b1c5221bc2f3817103ea078c26587230eca1dcc08640e382a2051c0ae804f02522b3408980d1022e4ba2027c1fb02ba051c0a8843b0016056400081cb0226070c0ef889b071e069c2158f6915262a4454b8a991c62293c51a893b06da113424480d507ee0fe478980e30c1a2ce402741df839616e40ae81470876077c8c08cc107c604342488cac83f705740a381510876232c005815900021a444688a9315222a647188991149e24ec0fd889b071e10ac1f981cb0226070c22690a7091a0fdc1fc8f27169e1ee41e8864e83f7051c0a8843b0d2223440ae88cb0002077c09483f3159a0e9ca50811283bf2a6449d85b90396044c0e1848907ea0f3c46341cb8b724a02037c1af00de10120d7c209204e225c196840f01a634c497488c709c23572037c06f0262409c0a3815108763a1c54c893b19be232c0a8800102ba08a40a7842b0a1e0fd46c790a70766044a037c14702a2000493987db080a01bc0ae806910d20e3c704893902e2088c12340698fb6082481392e9065a103c463806900d60d5c67c4193870642fc89381af11dd05961008069066609442f284d501f6284c05c935f02c903ae462807f935a053a000c0eb000201fc1b5825f03260e74013419390f22d9a03fc07f0d160606068811789b6255a03fc00101d60ccc1c58d8f019e0d6c1ac80d3006208341b5400181d6054408b8333071601fc06a80010302033c16881931c0e0e120c9c00101d6033c0c082d103bd00060a880eb06660e2c089839902e2066c0008d8f0062034c1ad4001871603ac0a88113073205c4100819b189e0ccc1198069071603ac0a88113073205c4100819b189e045c03f80d5248a0ccc00083590536153c19882630222231c8b988c9112e0e0c1c2814f08ee08e4137826b0b6242ca088c069021a15744d6856301e2044444b8e4f118a0e0c262822c822304c43fa88d30809000608884db0001044620b842b071603ac0a88113073205c4100811700fe0354922819b189e044419987bd116a3b142ae81b50217043409887f501e201a408980d502b20e1410b854f066204a4131815d01be072409e8a43149e038a000c0eb02a2044c1cc81710336313c1c582010bbe105c08b807f01aa4914086810b02220ccc00088691f7a0e1446082350102131c0da856b0b361c0c0ae9449080a16940914001882e10ac034838b01d60544089839902e2080408b807f0336313c085811102de101421a854f02520cc40ae826312ce2a4c5488a970906293c51a86eb0b3615ac296812904020354922810d02260ccc0e5887501020e3c259800b197600043dc416f86660804727411783f6044c1cc8171298a0844a7c88fb01a63e246c7407f82a203ac03f81710732044c0c080d1019e18cc1688d8f189e4b1203fc38b01d6054401084050336313c09a8333040208cc06983310062153c09481cb035a020403f83c5071e05bc0da814f2b7500860cd8c4f066649cc18080f1040208cc06980310a9e0ccc0cd8c4f040208cc05d8301021a49cc0988033026a044c1268129050a057413181ad0326070c50c8a1d09063a3c4bb8a3120ae154408b80210fea3b02119c35b13be1792100c5b902c6269c0e5c2350131066e21394da80ff17a419986db157a10b421a842b1136105c4438e6b15fe0d6403f8e39248a001a047c0d3074e0f241c784172912023c462829b0062157426a926507e103ae075819b242e072a0a9c42702a5066e1c68c1d02a1061e0cd911c82c30544098810d085e1fd462f40ad8b72225c30c854f01f202b46c7820d06be026e04d809e815b1fb40c3409b8d7614342a785b711ee23642dc809b020a065417280811b1e3d5204dc54f0c32026c6c7820d01f20b942788b1705060d6204fc54f11ea23cc44b86190b723a34302860309e24eec04f82010092363c9e38d93224e43aa04fc6190b72181430184f1277623cc74680f111ee23d42a7850d013e05740a881090262002c08681710fea380c189951914ba299c0a38a4f127603446c780fd1902044c158920b15ca0f34215409f9d1a23cc30c85b90c0a180c27893bb01e2153c47a88f7112e3c3c0688d8f040e3d540f0838b013e001443c8bf305162fc47b68f391105026e46e8c7b0b720c6c0b080ad053e026a056c5b918f6)) (q (ReplayFast.packedGroup 6 0x7843d3807d049621d414484c50086267c2cd80ea81af090406e80d7176904de53b8dab14da310465c80d301760194617866d026e26b4463838f050e01bc5b88bd5194e2e7a09bc28d048104d643c81f116ce05245e540eb835a29b453b8cb91b5628d41ae80eb17de2ee46ce8be681d7042c371407da3660b0c2d5840c80cb226c0758e348043004400086830c56111c032809307fa07dc09a802100fa09c44418a6d1972038c0f841358d0618ac008806501264af40df86a510f20dca049c38f074e06d409f85de80cb1a0c315844700360ce406980110002226c71a8689016207dc0498065009609c44418a6d038e04b43f683310ace158c15f91f70a56138c08285f509ee03545008ef2825b0a8ca15805105ce4afc00b85a9026d024e000801111361a0c71a80b103ee1a24315844701a604b43f683310ace158c1d391f7026a220c3b6829303e2009c290843b012504d65368cb901ba07c2096c01b067201ac10382a32856014423c801701160e9c29f930907e203c434881f7257a220c6689560823b554c373411988d6006208bc8690bb20ccc159868d0792059c343808106b213147428607245a0de400c8e6a82230d7c1038110822b08243458c4f02ce0452088c11106bd045619a935702230834122410b8d261a5c5ea41078d2e4f3a071c0e3176a2b445df40e381c62f3c6bf8ba281c71a948418ad11759037e3a98bac81bb1a948f040d7971e2f3c21d8e868163355c196406f9a2e2a7c5e4405f8cda345cac58ef6803f10d49cb89668023007c199815102b2000400580110cca1a0c1e48c4f0d160acc104815d055a109ca6d80cf02e2044c0e1805f026209c4189806f112e393c0548263035a1b9c0a58a2f146628e44c88e8f127619241de920b032e450c5a740a9819e536c02583330c32143405885b7020a420471085dd27de1c6a037c15100160044341815d003e313c213805f02620824a6d827102e20c4c1e484050d2e4ae202fc0110d0605740a8801f189e109c067811303860f243329273080a1a5c02f8129035a1abc373814b146228b429a8533090632e4795955905d609fa02fc001003e0ccc00886650d060f2462784270412042406794db02e205740a8811324e620bc156805f085601bc01f81fc80df101421a86970386002c0ac810d000e556440989eb24aa2a5c1fc8a3512f9017e00f83330022199434183c9189e109c10480cf02ba054408981c324e6101434b86190566226c6fe8167007e1c6c00384f11412166c09640118022002c00f815100be04c40378d8f084e10a4047862b0a9e136c19885e702520e9c1a981a5040210140b882710319023e6c790270fca13840548d5e80df04c4395840507fa0424315844700de10ac21a86d502e201f610193c680df0424395840518c204c444d8a0300ca05c4ac086d514ba10b452794b715fd019644d872b06660e8c0cd93c704060d6c14d9493015e0064047405f8022015e6a181c1004301946a14011803e004406880cf022e363a008c15d001605440ac80010226070c02b813100220fd420b8d8f085601bc2a784050252098c0d68033035e042409e802102e209c463e8fd700be279c4f080dd1f5a2c540a280df12b50086000815102ba044c02b8011082e01bc20281af003e00cc6c7854f035a10ac213800b06660e8c100830102160082008c057026205740a881130386002c00f8159000201f40198897035e23144638109013e04a413181ad015a10ac09e80d702e209c463e80110176017c06e920b13ca279c4b88fad0232037c58a40dd88662d3458a8fd71f5a279a02fc6eb14c23ad2008cc7d062609c444b88c5118e027c0e1833306c611041af87ed042a07d4703854709b6076c2f28011241627944f389791d1e3eb44c6805f03650046216939b11de1fccaa28b4d0021035e00f805700fa06bc44b88c5118e027c131833302a20e8c0cd820106020d6c010829b0fda035408840ad85f227542338836813f225c199854f0a1a466430c87ed024606a422382c9059e027c0f788dd060631ea03ec00b02a210140a78c61118a226c140842a80df10ac1fa8c61214e278465c8d770d2e0af202bc11302ba05440009273080a015c1fa84171b1e10ac2a78435214e5384094405780d204249398405105e05740a881130386007c199815900ae1f8c4d687e102d6034c1af835b074605c410a8e39003601bc0948263035a01f4215889b213e2a0c42a80ac80fb420c5498a95152e120c7d68a350aa201f2056c2e7281e2bfc0ab842d08320fcc62a832e80df16e484b4057a4e61014417815d02a2044c0e18159000238d4463842b071e069c21a8057025206b44b38a93152e2a6409e8483146a24ec2a8869b0dd6429c15b848c80af0544202842b086a21ac434800b02b207f430c810d000e4f3c2f084471cba27ac92a8a91152e02ec0ed82ad07f2263c52783ff00ae0ad406b894a80d31f6c2048068809f0d7c022c35b040605f200fc06f003e101444b9273008a1a0c8fe872b11ea280c6c785670ac6133c0688cb2808b007c20292730262002c0378109028e0544000815d009e313c1598427015a041c068815302e209c418980970c6638a42f181f509961c8c51f8a3b125624ec52e82691b323ad41de80450b3a0452056c04f189e109c15682b30cca057400f840524e6) (ReplayFast.packedGroup 6 0x1fb419c81108043002439581af24e6225c019801101a600843328c4f0d160acc2ee85d900a200ac022809b01d21a4441a40518e5649cc19994db1c9e012c5758064808b002439581ad00420acc34580bb035e49cc0088001008a00ae44b803315d653c47278081066a010c1614021801206bc9398897118a231c010809f005500860048897118e1ef439581af24e6004400081ad004202b402880f1110629d4747805500b321e45dd8bf316fe57f4adc8bf080ab225c39588c7015a014419988c524e60e8c0cd829b02de1fb4a8184c50326158c116405186662bac72381630036090c059835503e60b24154803710423932010c0090e5606b405d81af24e60044000802104e25712021c40d0b1e1644a5a402180121cac00881af0176010c9398033000201443ca802110e60ce416181ed0aba1032028c0bb035a011607895c480432bac3ca8e4f02c6008411b8f3a808725b443c81fe8043071c43c80708013004400480d1019e18cc04b8043072a38a40348e39004219941e48c4f0566081c2f184d1008a014476e8cad03e2437c43c930680a34af407f806e808b10b457f866c8043002404b8e2901a2010c03483951c7218cc0678011000201548e194a10352111c092886b074e078c95e86c91506527403787651526437c74a40098042010c03480090792313c15980450c32178c268833906be044410380fb1956181405c84f50356106a022c009189e0f243328021008601a4008804529b603ac0d6800510f22f9495981430295011609a80108013008400880090bd205d2004c02100aa010c034801100020024022886910d6226c7b185e10bca141c28d84d1026a505495e805100f6334403f40519bde3e043b387f311ca04ec0288a911322001443c92b30c9d01461a288cd0d2e2f22022c0210086002402a8069002200044638051150652743f1804506660d7c1ad83a3202e381c0f4876500fe064495e887914da042c96a8cee808b01142f085e509a2141c19c835f06b605f4101826d0ed2377a022c87302c601148f94055808601a40a788c5119221ac4368ef10bca0d7c26d9044801300840218069002200041c783a7118a231c02885e10bca053c429884909a2141c19c835f0012055c0aa820303c61da403f92bd10f229b49c28ceb17e100260048ffd07c5010e341862b07fa111c2f085e710d647ec26d8d431bd50086008800101a600842a78031008601a402a83c90bba017ca6d804b00b2038c03f8a6d1972022c44d807b03e1022e0008011008601a406980210a9e00c402f94db00aa1774025805901c601fc5368cb906660f242dc8875022e035a02cc61900b20196082908080bf01541e48665008601a406980210a9e00c4008800100ca075c07180dd10d221b444d88af011601fc5368cb91882017c951408b81c608343d3832507aa563442f8f870115037602180690042015433283c900ca004406e81f101c601ec07fca91132221e41dd869717c9022e30c8081055613c40458087233e106c30440e395d607f206ec1d701a6153c0188619066a059c343825d03c202043d384f105ca16ac0078f331d09019603480d30a9e00c4008824103221a5c41a40598c3216e427c824915d61e541504055808601a406980210a9e00c430c85b90022000403290a1088e024c268820706720144434805929b601540fe807f14da32e406bc07b257901fe86f888300fb21e4145407b820e4f8202ac37500aa13e46f8405981a6010c02880212142134419c854f00621864223820700ca024c03485b9002203fc0f08055135a1e9c19283d503d60a7c14485190a162184868860280ab053c120819111921a5c164827b042e4be2028c8c500fe231a021c0d30042153c01886190b72004434181b907fa428422384d1040e0ce41ac83750086014402c8b572462003c11f829f03e64be401f88c7059e0c0c1bc80550c0901660dc800100220ff434192bd0c32111c1f3866d01e23f44a298a91149e001443c8b9517e2495462f87bb0f7a085c14892f9118d014644d82a32856014400b40438d0642842a780310c3216e41c783b1012604b4a1583f10922489c76440218022000401081ad008601a402c86650792313c34582b30bba1764a6d804b00f603ac03e80d711061db443c80270a562f949598ba90b363f3a06bc1ad14da29dc65c81c7146a035c06e878d21fa3caa03ec011004201a402c86650792010c62794db01d606b434582b30bba1764025807b0002226c0b3808101c6220c3b6807d21bd038e5378a6d14ee264465c8a3501c60372075cbef178a2fe45b88b8902162d2a071c06f0d4a10b4324813b1cd503765e4810b088501ee1998011000209041389081110604145368aeb197221d444d80e280d3143c034814e80b3034c0108065008606b40088001114a01ec41789ad118e0e3c0028879004e07c45658b6717ca4acc5e58ba9270a1abc00f81c3027a259c1fb814b1522199c527894500b22ce43da40d7a79e01bc9e6884e80f7053c12088c5071e038c5498d9b11061db4138807301e1010e01081ad01a60044000804311061db409a8d3111f64402021c021035a29b453b8cb9188228d409b86650792010c617866d021601bc08e4043804204dc5368cb90792035c0eb85d90bba0acc3458c4f0cca02ec44d833502ce1a1c03d825d0102))) (q (q (ReplayFast.packedGroup 6 0x448680408027011c008802d0002007c01f8405112e23dc009845d05b20074062403f803e0044084802d025204c40008005191e108419986ef29b608ec5298203189e2a541e38f1b0c56057200fc011003e1014017c01100021084017401f802204c400f810d021200b4094803f00be057201fc0110262051c000890f007e1a0c352805d0856014c8d3401f8022000400f83710809007e0088109003e057401681290262017e78d80539522293c17440458002243421083b5065224b424b81a318da26b443688c906b2083413e932b2479010603187e3135a02fc686402d8002108403286190a9e454ca6d92f707d1007e000890f076a1084041904912fe21b400f4011800200446e986830082000400888f719920b6c016838b0742011443c8bf1172a57f45bf803b00fd0116000802d0742326c6e98c4f05a60b3c159842111ee225c810822f29e2401c825887115d60d7a020c00100220ed4016c0011936374c16d8340803b40cc6ad8ad5095e5472009c00119d2225c47b845d11d2165c00e9127104e512c07a831f2506060c009401d80020ea4674801d047a0e1a008c05f000201140088bef180e082402c8041044e21b41c78b7100a62e243c0839f110629b40e3806f173e454c37780d30416188c040854f07962f5401682e280df089c6038781073e220c53a8a4724fe08c2034c22525b2079c80b405f83e2004600885f70001010600083b7084203447b180588023010400880450002108419980cd22a61bbc1d08cc900b23e5c105838f115a188c0408103229e087c1e590bf143e0682020c0411f2600440228cc90412032c02c886911360e3c456805f1526366c03c888280b3082400084210162231a020c04700231adc00880010842033c008800107421bbc1998421008a0104138887905162d9c5bf839f110629b465c83651d0e4acc21680f70702015617892388083004400083a122a60ccc210804529b621e45658be50516575c02a805925662f2c1b28a9315222a5c00284831c5a293c51a825504760a6c62787b501e601041e281d480b30004199854f047501563ca8072808300041d4841108a229a419d8f0b1b6e2674a698c29054d004600085f7008a00441388f93008221e4145938d21c9010635b8ff9066a226c0088f9304e2011400088792bae0a2c5bf888314ea29b45238cb924fe233c1b28bf1085a4acc0268e39185616e457588748023011403e8001002201041c783c90042186402a8a91149e108410c88c71fa21ef41a44055808a3dbc02a91d700b24f2a020c011008a019435b804110f22a4c9598b9516ce2f2c2418f4880cb00042a780f90475017e7b7869700a900460228001113610441da931312b22c7419a825519ca313c00886d9015e02047cb8219003203c47e883f110f21a445ca8b67072e17ba02cc445051901566508ba6808b0ff40f883fd008a000448788790d06575c5ca805d12fe02d45d440538002108479e40419ede1a940208ba280a300041c783af2391013e1b28e870d2210b41f8944f2a0501063fb80408093185c26685b90d0600044bf86ef01a60244822404580021a0c8e4897f0dde0b4c56c40438d060f9a020cff114c500fe000890f0d0601741c783a700c622fc58982d52a06216c0ea8f448057002c5544027aaaa0432011c3c50ad5007e1ac820d04f9006e227818510850046a8181bc801316e430b86bb01d100060048d8f0d1606040048d8f0a9e009c00880090056006c00f8d8f0d16023c0c8803f000200440048d8f0d16023c00d803324e600ac00f8043035a220c020819114ee36ac011842d14f224ec51a8a6d038e225c199854707ea123c02291f71b06393c1d183011852064c38d404585be061c34982950d361bac22a8052808709c418080f08083004400483f51b1e1a2c047801b0056007c0008041032100b606a8e3c803f225c1998d8f0d1610a447a91fd053a159c2b1802d1ec2076438586bf0d82048c19b8c2d273642fc08093bb0bc9006e00d80091b1e153c345808f082e0fd40088001004e21e40f88b6717ca2f2c00f8ba8805700246c7868b011e105c008802b0066006c2a7819110f22f2c3498372808329e449d8489007f21e40a1402b8012363c345808f0022006c2a7813480430e9c04985e0803700246c7868b0852109c26d862b066216bc1e383a71ec2006c45d856b0802163c04481d3058900260088001001200cc44b9273035e1cac01080d1019e18cc04b80491c5207d40158665189e0acc15682070bc613440508041233200fc38d4041832209c4092888310f229bc53a8a7915962eec5e58b9517e62dfc98f899119a624ec3a8869304c2450c323821b07fd00ae04b80d10302231c22087ec8043002439581af24e6225c0198011004200ac199835b074609c40208665189e1a2c1598e4f015221e45b38bbb22362f92020c009035e49cc015802106660d6c1d1827106be010439588970022000446288c7013e110480b81ad0fda381c0f488830ace391c53a85e723ee3a3c02c8271110629b40e380331616237c77980d51c7a0642015c02100121cac0d79273112e004400080450056313c345811502220ce42688043263a125427180f101f206b44418a7514da291c62080df1b822eca021c043006500ae02288c700561792022c873009e058a015c4db09a2) (ReplayFast.packedGroup 6 0x23ec04092290a2206541bd82c9052d0026020803f0eea240c35d861f1e1e00fc681850d1d0a002406a806f09c62b64476807b00d6449c525823b2732272400f804f04460dba029c9031066114c033862300d61a042d7862b066217fc382401d90ee0154007801b003a010c0478059008a00fc0208775110629e449d8a6d188229d4747802f00ae014c023807080a700fc020805304be007a029c0531fae482c5a687f50805016601f80410eea220c53681c7002600bc01984df00b2013c9e0802123ee011c1858619016a33740494059805e00cc19983a11066097c7cb80d50c4638f405a802080ab004c014c4df01a218cc81c85e702c610c402d82c08037015443b801b001e00fc019802f00b2007c3bc8069011229d45368a77148e071c51a929d0026023c03e8043005e20bc3cc806d00421a4c014869b023e022a034c0130f32096a02cc877005e006c0078059011e004c3cd8043008a0074019825f009e01b4a1a802080b3039c009401b803601560cc8012807300e4010401b90ee003c017803f006617dc02180131642007c025801b009e0284a66802080370294480845d06d220cc06480fd111a30b2007c013001e21dc01f801d005a015402c8083008201a43ba8a93152a2a647168e8f12763e6c3a5804700821dd40228053003e01cc2018fdb0626088415c857107f22d1c00d405990ee0164027802d001e015400e803f002601846828277003e1ef409c405990ee00b40078045003a00fc0098733003e1de40308cfd1526366c441860d0241003e43b803f013a020c0168013001e013c02c8dbb04460096023801e801f004c43b802d015a0274041803f00821dd403c8453012e010c00780212742184c9c6400f874216e40078c65004901e60178697119a2a4c6cd807911050276009819910ee004c590801f015a00b400e803f005e1a5c058804f013a38cc41540b1815a02cc00940ad802607e443b80ad008200b401f801300c6016453d807980f202c4047406380a20e9c01f80410eea020c01680670c4613841f085df0c1a220c5368cb9119a02a403140ad802621dc00e803f1642007c01680b7015902ce05980a4804713841d383e10bca23ec2ef85ed1d2e147c0118080802b245c19983a1039e3e5c3f5862309c21a042188e970bca15ac47d80810a721cfc9298357095612a40e68014814b0ccc1d08f970c4613843f580a5253e16c40d840a78fd644040db88710e2a23ec33185e50e5e322a052c3a10f320ccc05280a6816f0e8419983a71f2e1fac31184e107c203b2036c267031d019e1d0833300ce107ca5294f905e500e62dc861721ee44a40358623083a084c48b87eb064e0c8c16b833929724cd40bf88fb0a2200e403685dd18fe2b8442c40b5861615a410f40b3964216e419983a11f2e188c3f584e11d2e025c01240b1876e18741a340af8c56111a056cd05009d003e1d186170b722d5c199830f047600e4007868102ca3a142d384fb09460a6a054c3e121b9028e081801281431e6430c808509be0c2c0c4852b0b62024a046c4f11e6d00d60468034813f0cec2dc837f1d62565c38982750102057a04dc03f00c63592018c3dd07c200c204ccb3912a2112c46740018002030a04bc0010845024e0008424811f0004152408b8002031a03bc00100ed0226000833c8107000452a407f8002369203ec0012b7d01ee000944c80f30004147407580024b02039c001211901c600094fc80df0004a6a406980024fa2032c0012885018e00092ce80c3000483c405f800202da02ec00126750166000938a80af0004956405580024e0a029c00115b50146000812e809f00045ce4049800204aa022c0011785010e0008b6e80830004602403f80022ffa017c00117d900b60008c0c804300045e9401f80022e1a00ec00117610056190800e8027000403a401180c20006000801503a2000400a890f00261084028801102e2007c098802f080a3184341829900ba044c215801d028e11141c980ef021a010c09486a502d9007600084210d0625fc14c801300921bbc1d082d30039007e02b80148023005402b8010803b405c7038098802b005400f8013000200746648059121a226c00881310856051c0b88405007e3fc200ec0150002108400f8013005a0e3c00e83c9074e004409888c7028e002c20287f700d2044c010833502b6013a010c01302e20f24215802101461864094401580020054017402d808a04240ae84050d2e00b4098805306c900b60ae8697002605c400f8147000210844fc804110d221b421592d9005a01540d6402d8002108400f8147002605c44fc886910da010421592d9005a0e2c089844502ba1a5c88f812900ab017c0ce805480bf1dcc02ac1fd021901160008421003e004c00889f9002a0104434886d25b207c40c886971ff221e45bf8ba905162d9c6828e2517e207f45e5404181ca000201fca931c5a49fc123401f8002007c19983a1005b0004210890d25b23e5c365401f802204c40ae802f080a3184005802d0022002c0178405003e000437782130416454c05d83a106661084009817102620e3c1d580bf1ca60094463810d04c61f941028e7d0bf24ae412981c4805b1a5c0ad8364803f00bc0088109002605740988001080a10843778c6100a63c6c4678129085a03dc02a846880270114009401d871e)) (q (ReplayFast.packedGroup 6 0x51c004802702a1002e0038003002600240a8810d04be05c41028313001a0bbc01540098006043400980090002000c0038005028e1fd422d801102e208140058e3680130004004801300a6001c0018001000a0434009800904be08141b482170066057400a826302f6072200ac3a11066097c199803304ea16e4723821f09be186460b809124520962004c0010006001c002810d080a1ff402f8009028e116c0088171040a002c7ea40118002011a004c0030012017c00083a10666011c014862b1f2e012c311806b0b5e0afc340833100de036c2618068801b0004002800308b5002600380050006043420287fd02ba049c00380030012051c0ae810d080a1ff402f8029022600340948263035a3c646ed400f808e05c2006c0070002000c02f84df021a10143fe8047015202140b8851104461ef4139800b8266290a004c0010006014402f80670c46000c000800700be13740ae810d080a1ff4014825f074e008c05483e1022606b40b882050f7a04a413185e51e423f4c05d83090ae639f4549821d04a6046a003c001000604c2000c0a3002606640018005001e0544003803302ba19a4009800104c6030451780290006098c0ae8113035a385a000c003000a001c009803302ba19a40078151001616e400081130012051c0b4800526b6515a004c003000a003c0a8815d0386004c1078007006619a4086800b00221ccc215817128ae0fec5438a7f1516294c64a898b1276202482d923715ca116418680090006005429a8b4f028205dc1ed80bd0019005632683d30f71003e00981990006001c007801500262c840b8810d002e051c002800304c604a4019815d0cd20eec5118e31005209e408940178742007200ac0372825003e0098035000f00140018007001e004c202812703320572007c00f00261e6426f8015002d003e00184050856003c00c8150800f000c0038404801f000c202800700262c840b8842b021a02dc0a38445044636ec001838b0726003c0894019886a002c00382768013000c0ac40058092000e0518013000a002443b803f0eea1de40208003003d005e1d3803c802b034c47d893c800b004c0818877000a0064010400590ee005c03f801500120014008804f00aa010c022803f0026475401d80248033004c0048005113e0cd41339198802f21dc00480150026000c00b91450826006c00c80208037004c00480150006005c8a284e110ee00fc0028011009e007c11180550096010c30980e12222138c3cc95568033004c0378058802b21dc01f8009000a227c00984571e060054026801f0522004403f804f1c6e105452140178012004c002801100aa05f402d889f00660cd406c81e101a6082c00b86d9023202aa00bc89f00660cd41f583ed054e02ac0438018802b00144808009113e115c0268d1f0066004c02a801502f2067c78587eb002e00641f78173054e0204a08401588160cd42569417064e39dc0f2835f01a633e2002c013020621dc0168013007e001402280150082006c027814d0049006e002801510ee010402a8043008a0e7401f802d002600bc00d80310042475466893a08063002419a806f0826084c1af88fb0b72185c5ab806b24621034986808d010100be00981f910ee01540218005008a0e7401680130012023c4418a6d1972027c04d4015802a015443b8043000a01141ce803f0026066400dc877005a0154047802f11063344aac40158012004c0018877000a011401f802d002a013c02e8e2f1b3900560048013000a21dc022802d00aa010c04f802123aa29b465c81990135001643b8055002600247818057003e00fc01680430e3a0054041801b0062013c111805d00ea290c5258a470d561aa4527892b139229d454a8099000a01944c9836f0f76077408782648063004c43b802d002a020c02a80091e06015c00d80790096126c03686228037005443b805500260024781802d003601745238a7500ca07e4047401b80aa002478180570036018a00ac87700aa004c0048f0300ae007c01f802d00620054027822300c201d403c86a500710056018887700aa004c0048f0300ae00b400a806100f100c60098031001101be2dc861721ee01ba02dc06b04264532001c2110f36000c55087eb01a64d5a018c3a700620abc47d803d8bca0f841ee939d26ad00c619a837f074e21d200ec36908ba0ccc7cb86230fd62cfc270803d03750026004805b003a00c2037c5b90c2e44a2036c6810c56040c18585af057e02bc19f80699eea082c251951a80b7002400e85f710ee015a02cc0b501510076009801d008d015e00f839f0085007600e8057001221dc0228391009d015e00e800900ee00c643b80450736007a00ec877001217dc021839f003e0e5c03b804e80370eb41d3862b015e177c2f084db25ed003e1d380d113fa084c018800f049e107c05340098026040c004400f8bca178439a84d90129002643b805500120084007801b003a010c02b8045008200fc3ba8613110629d45238e8f0c56004c02384df003e012c03f807b1e12100a02bc9030086184c020803f0eea18ac02b804f01c2004c02384df003e012c13c8223138a271c8888a47130a138c7cd85f30a461fcc34885a900de23b202bc0530025002643b801b003a003c00486bb0c3e3c3c68185b91d0a43dc278833100d6004c023808509be) (ReplayFast.packedGroup 0 0x4c08180010006004c00780050002000c003845b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471854 : (runProg 6 (evenMask 217) (s2471854,get4 s2471854 0) p2471854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h64 h90 h100 h106 h123
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471854 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z872,Z3665,Z872,Z872⟩,⟨Z1496,Z4157,Z1496,Z1496⟩,Z2214⟩,⟨⟨(R u71 Z308 71),(R u58 Z3066 58),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z3874,Z995,Z995⟩,Z1598,(R u106 Z2366 106)⟩,⟨⟨Z522,Z3299,Z522,Z522⟩,⟨(R u71 Z1156 71),Z3961,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1789,Z2475⟩,⟨⟨(R u70 Z670 70),Z3456,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1370 u123 123),Z4042,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1978 7),Z2665⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2850,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3735,Z905,Z905⟩,(R u90 Z1520 90),Z2255⟩,⟨⟨Z368,(R u121 Z3150 121),Z368,Z368⟩,⟨Z1032,Z3898,Z1032,Z1032⟩,Z1628,Z2390⟩,⟨⟨Z554,Z3317,Z554,Z554⟩,⟨Z1198,Z3979,Z1198,Z1198⟩,(R u100 Z1846 100),(R u58 Z2559 58)⟩,⟨⟨(R u71 Z717 71),Z3510,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u90 Z1402 90),Z4077,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R Z2033 u36 36),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2883 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3784,Z937,Z937⟩,Z1545,Z2278⟩,⟨⟨(R (R Z447 u26 26) u42 42),(R Z3205 u122 122),(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,⟨Z1084,Z3920,Z1084,Z1084⟩,(R u65 Z1679 65),Z2418⟩,⟨⟨Z590,Z3353,Z590,Z590⟩,⟨(R u121 Z1260 121),Z4001,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1902 u69 69) u117 117),(R Z2593 u122 122)⟩,⟨⟨Z755,Z3574,Z755,Z755⟩,⟨Z1418,Z4099,Z1418,Z1418⟩,(R u121 Z2102 121),(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2908,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z3829,Z973,Z973⟩,Z1570,Z2327⟩,⟨⟨Z484,Z3247,Z484,Z484⟩,⟨(R u7 Z1120 7),Z3938,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u106 Z1736 106),Z2453⟩,⟨⟨(R Z627 u69 69),Z3413,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u90 Z1321 90) u122 122),Z4022,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3614,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1460,Z4138,Z1460,Z1460⟩,(R (R u106 Z2166 106) u122 122),Z2793⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u53 Z2818 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z3684,Z878,Z878⟩,⟨(R Z1507 u26 26),Z4165,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z312 71),Z3097,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z3878,Z1000,Z1000⟩,(R Z1610 u64 64),Z2371⟩,⟨⟨Z532,Z3303,Z532,Z532⟩,⟨Z1170,Z3965,Z1170,Z1170⟩,(R u100 Z1828 100),Z2484⟩,⟨⟨(R u70 Z677 70),Z3465,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1374 u123 123),Z4047,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1993 71),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2856 u117 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3749,Z913,Z913⟩,(R u90 Z1526 90),Z2259⟩,⟨⟨(R u65 Z396 65),(R u58 Z3176 58),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3902,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1635,Z2396⟩,⟨⟨Z561,Z3321,Z561,Z561⟩,⟨Z1207,Z3985,Z1207,Z1207⟩,(R u100 Z1850 100),Z2571⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1406,Z4083,Z1406,Z1406⟩,(R u100 Z2042 100),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2887,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z3791,Z947,Z947⟩,Z1550,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u106 Z454 106),(R Z3210 u122 122),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1093 70),Z3924,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1687,Z2422⟩,⟨⟨(R Z601 u5 5),Z3375,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u90 Z1298 90),Z4007,(R u90 Z1298 90),(R u90 Z1298 90)⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨Z771,Z3579,Z771,Z771⟩,⟨Z1426,Z4124,Z1426,Z1426⟩,(R u121 Z2109 121),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2939 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3849,Z977,Z977⟩,Z1575,Z2332⟩,⟨⟨Z495,(R Z3259 u123 123),Z495,Z495⟩,⟨(R u7 Z1129 7),Z3943,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,(R Z2459 u64 64)⟩,⟨⟨(R Z632 u69 69),Z3425,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1339,Z4026,Z1339,Z1339⟩,(R u70 Z1951 70),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z828 65),Z3618,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1475,Z4143,Z1475,Z1475⟩,Z2170,(R Z2800 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z886 90),Z3696,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1511,Z2230⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z3882,Z1004,Z1004⟩,Z1614,Z2382⟩,⟨⟨Z537,Z3307,Z537,Z537⟩,⟨Z1178,Z3971,Z1178,Z1178⟩,(R u100 Z1833 100),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z691 7),Z3486,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1382,Z4068,Z1382,Z1382⟩,(R u71 Z2000 71),(R u100 Z2681 100)⟩⟩,⟨⟨⟨Z88,Z2865,Z88,Z88⟩,⟨Z924,Z3760,Z924,Z924⟩,Z1536,(R u106 (R u100 Z2263 100) 106)⟩,⟨⟨(R u65 Z408 65),Z3188,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z3906,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2409⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨Z1214,Z3989,Z1214,Z1214⟩,Z1863,Z2579⟩,⟨⟨(R u71 Z732 71),Z3531,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,Z4088,Z1410,Z1410⟩,(R u100 Z2049 100),(R u53 Z2710 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2895,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z3805,Z954,Z954⟩,Z1561,Z2305⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u70 Z1100 70),Z3928,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 (R u100 Z1721 100) 106),Z2429⟩,⟨⟨Z610,Z3382,Z610,Z610⟩,⟨(R u90 Z1306 90),Z4011,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u6 Z1920 6),(R Z2619 u59 59)⟩,⟨⟨Z784,Z3594,Z784,Z784⟩,⟨Z1436,Z4129,Z1436,Z1436⟩,(R u106 Z2148 106),Z2764⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2943 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z3860,Z982,Z982⟩,Z1581,(R Z2355 u42 42)⟩,⟨⟨Z506,Z3291,Z506,Z506⟩,⟨(R u71 Z1142 71),Z3949,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1774 100),Z2463⟩,⟨⟨(R u6 Z647 6),Z3434,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1347 u59 59),Z4031,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1965 7),Z2649⟩,⟨⟨(R u65 Z837 65),Z3641,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1479,Z4147,Z1479,Z1479⟩,(R (R Z2191 u41 41) u59 59),(R Z2804 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z3721,Z899,Z899⟩,Z1516,(R u106 (R u100 Z2251 100) 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3137 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u53 Z1019 53),Z3886,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1620,Z2386⟩,⟨⟨Z550,Z3311,Z550,Z550⟩,⟨Z1187,Z3975,Z1187,Z1187⟩,(R u100 Z1838 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z703 7),Z3500,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1392,Z4073,Z1392,Z1392⟩,Z2005,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3764,Z929,Z929⟩,Z1540,(R u100 Z2267 100)⟩,⟨⟨Z417,Z3198,Z417,Z417⟩,⟨(R u6 Z1073 6),Z3912,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z579,Z3337,Z579,Z579⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3997,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1879,(R Z2588 u122 122)⟩,⟨⟨Z746,Z3546,Z746,Z746⟩,⟨(R u90 Z1414 90),Z4094,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u121 (R u106 Z2093 106) 121),(R (R u53 (R Z2725 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z960,Z3823,Z960,Z960⟩,Z1565,Z2323⟩,⟨⟨Z477,Z3240,Z477,Z477⟩,⟨Z1110,Z3934,Z1110,Z1110⟩,(R u106 Z1727 106),Z2433⟩,⟨⟨Z618,Z3390,Z618,Z618⟩,⟨(R (R u90 Z1317 90) u122 122),Z4015,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R u70 Z1938 70),Z2626⟩,⟨⟨Z791,Z3602,Z791,Z791⟩,⟨(R Z1452 u61 61),Z4133,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u106 Z2156 106),Z2779⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u58 (R u57 Z2948 57) 58),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z3864,Z990,Z990⟩,Z1585,(R u106 Z2361 106)⟩,⟨⟨Z513,Z3295,Z513,Z513⟩,⟨(R u71 Z1150 71),Z3953,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1780 100),Z2467⟩,⟨⟨(R u70 Z661 70),Z3441,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,Z4038,Z1354,Z1354⟩,(R u7 Z1973 7),Z2656⟩,⟨⟨Z849,Z3647,Z849,Z849⟩,⟨Z1484,Z4152,Z1484,Z1484⟩,(R (R Z2196 u41 41) u59 59),(R u53 Z2809 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2814,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z873 90),Z3668,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨Z1497,Z4162,Z1497,Z1497⟩,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z309 71),(R (R Z3077 u59 59) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z997,Z3875,Z997,Z997⟩,Z1601,(R u106 Z2367 106)⟩,⟨⟨Z525,Z3300,Z525,Z525⟩,⟨Z1158,Z3962,Z1158,Z1158⟩,Z1798,Z2478⟩,⟨⟨(R u70 Z673 70),Z3458,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1371 u123 123),Z4044,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1979,Z2674⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2853 u117 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3737,Z907,Z907⟩,Z1522,Z2256⟩,⟨⟨(R u1 Z373 1),(R Z3155 u117 117),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3899,Z1035,Z1035⟩,Z1629,Z2393⟩,⟨⟨Z555,Z3318,Z555,Z555⟩,⟨Z1200,Z3980,Z1200,Z1200⟩,(R u100 Z1847 100),(R Z2564 u49 49)⟩,⟨⟨(R u71 Z720 71),Z3512,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1403 90),Z4080,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R Z2034 u36 36),(R u100 Z2690 100)⟩⟩,⟨⟨⟨Z141,(R Z2884 u64 64),Z141,Z141⟩,⟨Z939,Z3786,Z939,Z939⟩,Z1546,Z2285⟩,⟨⟨Z448,(R Z3206 u122 122),Z448,Z448⟩,⟨(R u70 Z1086 70),Z3921,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),Z2419⟩,⟨⟨Z593,Z3359,Z593,Z593⟩,⟨(R u121 Z1261 121),Z4002,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1903 u69 69) u117 117),Z2594⟩,⟨⟨Z758,Z3575,Z758,Z758⟩,⟨Z1419,Z4100,Z1419,Z1419⟩,(R u121 Z2104 121),(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2909,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z974,Z3830,Z974,Z974⟩,Z1571,Z2328⟩,⟨⟨Z487,Z3251,Z487,Z487⟩,⟨(R u7 Z1122 7),Z3940,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,(R Z2456 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3415,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4023,Z1322,Z1322⟩,(R u70 Z1947 70),(R Z2641 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3615,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1462,Z4139,Z1462,Z1462⟩,(R (R u106 Z2167 106) u122 122),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u53 Z2819 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z880 90),Z3686,(R u90 Z880 90),(R u90 Z880 90)⟩,⟨(R u90 Z1508 90),Z4166,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z313 71),(R (R Z3099 u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z3879,Z1001,Z1001⟩,(R Z1611 u64 64),(R u106 Z2372 106)⟩,⟨⟨Z533,Z3304,Z533,Z533⟩,⟨Z1172,Z3966,Z1172,Z1172⟩,(R u100 Z1829 100),Z2485⟩,⟨⟨(R u70 Z679 70),Z3467,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,Z4063,Z1375,Z1375⟩,(R u71 Z1994 71),Z2678⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2857,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3756,Z916,Z916⟩,Z1531,(R u106 (R u100 Z2260 100) 106)⟩,⟨⟨(R u65 Z399 65),(R (R Z3182 u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3903,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1636,Z2398⟩,⟨⟨Z563,Z3322,Z563,Z563⟩,⟨Z1210,Z3986,Z1210,Z1210⟩,(R u100 Z1851 100),Z2573⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1407,Z4084,Z1407,Z1407⟩,(R u100 Z2043 100),Z2695⟩⟩,⟨⟨⟨Z188,Z2890,Z188,Z188⟩,⟨Z950,Z3792,Z950,Z950⟩,Z1552,(R Z2300 u61 61)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3211,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u70 Z1095 70),Z3925,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,Z2424⟩,⟨⟨(R Z602 u5 5),Z3376,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1300 90),Z4008,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u6 Z1912 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z772,Z3589,Z772,Z772⟩,⟨Z1428,Z4125,Z1428,Z1428⟩,(R u106 Z2144 106),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2940 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3854,Z978,Z978⟩,Z1576,Z2333⟩,⟨⟨Z500,(R Z3260 u123 123),Z500,Z500⟩,⟨(R u7 Z1130 7),Z3944,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1768 u36 36),(R Z2460 u64 64)⟩,⟨⟨Z633,Z3427,Z633,Z633⟩,⟨(R (R Z1344 u25 25) u59 59),Z4028,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1952,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z830 65),Z3619,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1476,Z4144,Z1476,Z1476⟩,Z2175,(R Z2801 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z889 90),Z3716,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u90 Z1512 90),Z2233⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3103 u123 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u53 Z1008 53),Z3883,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1617,Z2383⟩,⟨⟨Z545,Z3308,Z545,Z545⟩,⟨Z1181,Z3972,Z1181,Z1181⟩,(R u100 Z1835 100),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z694 7),Z3488,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4069,Z1383,Z1383⟩,(R u71 Z2002 71),Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3761,Z925,Z925⟩,Z1537,(R u106 (R u100 Z2264 100) 106)⟩,⟨⟨(R u65 Z409 65),Z3192,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1065 6),Z3909,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1640,Z2410⟩,⟨⟨Z575,Z3331,Z575,Z575⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3990,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,(R u53 Z1866 53),Z2580⟩,⟨⟨Z735,Z3539,Z735,Z735⟩,⟨Z1411,Z4089,Z1411,Z1411⟩,Z2051,(R u53 Z2716 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2896,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z956,Z3806,Z956,Z956⟩,Z1562,Z2306⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R (R Z3235 u61 61) u64 64),(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u70 Z1102 70),Z3931,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1722 100),Z2430⟩,⟨⟨Z612,Z3384,Z612,Z612⟩,⟨(R u90 Z1307 90),Z4012,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u6 Z1921 6),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z786,Z3595,Z786,Z786⟩,⟨Z1442,Z4130,Z1442,Z1442⟩,(R u106 Z2150 106),Z2765⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2944 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3861,Z984,Z984⟩,Z1582,(R u106 Z2356 106)⟩,⟨⟨Z507,Z3292,Z507,Z507⟩,⟨(R u71 Z1144 71),Z3950,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1775 100),Z2464⟩,⟨⟨(R u6 Z650 6),Z3436,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4033,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1967 7),Z2651⟩,⟨⟨Z840,Z3642,Z840,Z840⟩,⟨Z1480,Z4149,Z1480,Z1480⟩,(R (R Z2193 u41 41) u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3722,Z900,Z900⟩,Z1517,(R u106 Z2252 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3138 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u53 Z1022 53),Z3895,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1623,Z2387⟩,⟨⟨Z551,Z3314,Z551,Z551⟩,⟨Z1190,Z3976,Z1190,Z1190⟩,(R u100 Z1839 100),(R Z2537 u117 117)⟩,⟨⟨(R u7 Z706 7),Z3501,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,Z4074,Z1393,Z1393⟩,Z2011,Z2686⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2880 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3776,Z931,Z931⟩,Z1541,Z2268⟩,⟨⟨Z421,Z3199,Z421,Z421⟩,⟨(R u6 Z1074 6),Z3913,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z580,Z3339,Z580,Z580⟩,⟨(R u121 Z1255 121),Z3998,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1883,(R Z2589 u122 122)⟩,⟨⟨Z749,Z3547,Z749,Z749⟩,⟨(R u90 Z1415 90),Z4095,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u121 (R u106 Z2096 106) 121),(R (R u53 (R Z2726 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2903,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z961,Z3826,Z961,Z961⟩,Z1566,Z2324⟩,⟨⟨Z478,Z3241,Z478,Z478⟩,⟨(R u7 Z1113 7),Z3935,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u106 (R u100 Z1730 100) 106),Z2434⟩,⟨⟨Z619,Z3405,Z619,Z619⟩,⟨(R (R u90 Z1318 90) u122 122),Z4017,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨Z792,Z3603,Z792,Z792⟩,⟨(R (R Z1453 u25 25) u61 61),Z4134,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u106 Z2158 106),Z2790⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u58 (R u57 Z2951 57) 58),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z991,Z3866,Z991,Z991⟩,Z1586,(R u106 Z2362 106)⟩,⟨⟨Z516,Z3296,Z516,Z516⟩,⟨(R u71 Z1152 71),Z3954,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,Z2468⟩,⟨⟨(R u70 Z664 70),Z3443,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1356,Z4039,Z1356,Z1356⟩,(R u7 Z1974 7),Z2658⟩,⟨⟨Z858,Z3651,Z858,Z858⟩,⟨Z1485,Z4154,Z1485,Z1485⟩,Z2201,(R u53 Z2810 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2815,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,Z3670,Z875,Z875⟩,⟨(R Z1502 u26 26),Z4163,(R Z1502 u26 26),(R Z1502 u26 26)⟩,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z310 71),Z3095,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z3876,Z998,Z998⟩,Z1608,(R u106 Z2368 106)⟩,⟨⟨Z526,Z3301,Z526,Z526⟩,⟨Z1163,Z3963,Z1163,Z1163⟩,(R u100 Z1826 100),Z2482⟩,⟨⟨(R u70 Z674 70),Z3460,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1372 u123 123),Z4045,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1988 71),Z2675⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2854 u117 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z3739,Z909,Z909⟩,Z1523,(R u100 Z2257 100)⟩,⟨⟨(R u1 Z379 1),Z3158,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3900,Z1041,Z1041⟩,Z1630,Z2394⟩,⟨⟨Z556,Z3319,Z556,Z556⟩,⟨Z1202,Z3981,Z1202,Z1202⟩,(R u100 Z1848 100),Z2568⟩,⟨⟨(R u71 Z721 71),Z3514,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1404 90),Z4081,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u100 Z2038 100),Z2691⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z2885 u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z942,Z3787,Z942,Z942⟩,Z1547,Z2291⟩,⟨⟨(R u90 Z450 90),(R Z3207 u122 122),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1089 70),Z3922,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),Z2420⟩,⟨⟨Z596,Z3372,Z596,Z596⟩,⟨(R u90 Z1296 90),Z4003,(R u90 Z1296 90),(R u90 Z1296 90)⟩,(R (R Z1904 u69 69) u117 117),Z2600⟩,⟨⟨Z761,Z3577,Z761,Z761⟩,⟨Z1420,Z4101,Z1420,Z1420⟩,(R u121 Z2106 121),(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2910,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z975,Z3831,Z975,Z975⟩,Z1572,Z2329⟩,⟨⟨Z490,Z3257,Z490,Z490⟩,⟨(R u7 Z1124 7),Z3941,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1758,Z2457⟩,⟨⟨(R Z630 u69 69),Z3422,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1328,Z4024,Z1328,Z1328⟩,(R u70 Z1949 70),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z824 65),Z3616,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1466,Z4140,Z1466,Z1466⟩,(R (R u106 Z2168 106) u122 122),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u53 Z2820 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z882 90),Z3689,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1509,Z4167,Z1509,Z1509⟩,Z2223⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z3880,Z1002,Z1002⟩,(R Z1612 u64 64),(R u106 Z2374 106)⟩,⟨⟨Z534,Z3305,Z534,Z534⟩,⟨Z1174,Z3967,Z1174,Z1174⟩,(R u100 Z1830 100),Z2486⟩,⟨⟨Z682,Z3469,Z682,Z682⟩,⟨Z1380,Z4064,Z1380,Z1380⟩,(R u71 Z1997 71),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2858 u117 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3758,Z919,Z919⟩,Z1534,(R u106 Z2261 106)⟩,⟨⟨(R u65 Z402 65),Z3186,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z3904,Z1057,Z1057⟩,Z1637,Z2399⟩,⟨⟨Z565,Z3324,Z565,Z565⟩,⟨Z1212,Z3987,Z1212,Z1212⟩,Z1852,Z2574⟩,⟨⟨(R u71 Z729 71),Z3522,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1408,Z4086,Z1408,Z1408⟩,Z2045,(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2892,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3801,Z951,Z951⟩,Z1553,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨(R u90 Z459 90),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1097 70),Z3926,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1715 u36 36) u42 42),Z2425⟩,⟨⟨Z607,Z3378,Z607,Z607⟩,⟨(R u90 Z1301 90),Z4009,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u6 Z1914 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z775,Z3591,Z775,Z775⟩,⟨Z1430,Z4126,Z1430,Z1430⟩,(R u106 Z2145 106),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2941 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3858,Z979,Z979⟩,Z1578,Z2343⟩,⟨⟨Z503,(R Z3262 u123 123),Z503,Z503⟩,⟨Z1132,Z3945,Z1132,Z1132⟩,(R Z1769 u36 36),(R Z2461 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3432,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4029,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1958,Z2647⟩,⟨⟨(R u65 Z832 65),Z3620,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1477,Z4145,Z1477,Z1477⟩,Z2177,(R Z2802 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2837,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3718,Z894,Z894⟩,(R u90 Z1513 90),Z2242⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1009,Z3884,Z1009,Z1009⟩,Z1618,Z2384⟩,⟨⟨Z548,Z3309,Z548,Z548⟩,⟨Z1184,Z3973,Z1184,Z1184⟩,(R u100 Z1836 100),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z697 7),Z3491,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1384,Z4070,Z1384,Z1384⟩,(R u71 Z2003 71),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2869,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3762,Z926,Z926⟩,Z1538,(R u106 Z2265 106)⟩,⟨⟨(R u65 Z411 65),Z3193,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),Z3910,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2411⟩,⟨⟨Z577,Z3333,Z577,Z577⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3995,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,(R u53 Z1869 53),Z2583⟩,⟨⟨Z739,Z3543,Z739,Z739⟩,⟨(R u90 Z1412 90),Z4092,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u100 Z2054 100),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2899,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z3809,Z957,Z957⟩,Z1563,Z2310⟩,⟨⟨Z474,(R (R Z3236 u59 59) u64 64),Z474,Z474⟩,⟨(R u70 Z1103 70),Z3932,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1724 106),Z2431⟩,⟨⟨Z613,Z3385,Z613,Z613⟩,⟨(R u90 Z1309 90),Z4013,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u6 Z1925 6),Z2623⟩,⟨⟨Z787,Z3596,Z787,Z787⟩,⟨(R (R Z1450 u25 25) u61 61),Z4131,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u106 Z2152 106),Z2766⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z3862,Z985,Z985⟩,Z1583,Z2358⟩,⟨⟨Z510,Z3293,Z510,Z510⟩,⟨(R u71 Z1146 71),Z3951,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1777 100),Z2465⟩,⟨⟨(R u6 Z653 6),Z3437,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1349,Z4034,Z1349,Z1349⟩,(R u7 Z1968 7),Z2652⟩,⟨⟨Z845,Z3644,Z845,Z845⟩,⟨Z1481,Z4150,Z1481,Z1481⟩,(R (R Z2194 u41 41) u59 59),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3724,Z902,Z902⟩,(R u90 Z1518 90),(R u106 Z2253 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3143 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z3896,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1625,Z2388⟩,⟨⟨Z552,Z3315,Z552,Z552⟩,⟨Z1193,Z3977,Z1193,Z1193⟩,(R u100 Z1841 100),Z2541⟩,⟨⟨Z709,Z3503,Z709,Z709⟩,⟨Z1394,Z4075,Z1394,Z1394⟩,Z2019,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2881 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3778,Z933,Z933⟩,Z1543,(R u100 Z2269 100)⟩,⟨⟨Z422,Z3200,Z422,Z422⟩,⟨(R u6 Z1077 6),Z3914,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1675 65),Z2415⟩,⟨⟨Z583,Z3341,Z583,Z583⟩,⟨(R u121 Z1257 121),Z3999,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1889,(R Z2591 u122 122)⟩,⟨⟨Z751,Z3550,Z751,Z751⟩,⟨(R u90 Z1416 90),Z4096,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u121 (R u106 Z2098 106) 121),Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2906,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z970,Z3827,Z970,Z970⟩,Z1567,Z2325⟩,⟨⟨Z480,Z3245,Z480,Z480⟩,⟨(R u7 Z1116 7),Z3936,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1731 100),Z2435⟩,⟨⟨Z622,Z3408,Z622,Z622⟩,⟨(R (R u90 Z1319 90) u122 122),Z4018,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R u70 Z1941 70),Z2633⟩,⟨⟨(R u1 Z798 1),Z3611,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4136,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u106 Z2161 106),Z2791⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u58 (R (R Z2972 u26 26) u42 42) 58),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3868,Z992,Z992⟩,Z1587,Z2363⟩,⟨⟨Z519,Z3297,Z519,Z519⟩,⟨(R u71 Z1153 71),Z3959,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1784,Z2469⟩,⟨⟨(R u70 Z667 70),Z3445,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4040,Z1365,Z1365⟩,(R u7 Z1976 7),Z2660⟩,⟨⟨(R Z866 u26 26),Z3661,(R Z866 u26 26),(R Z866 u26 26)⟩,⟨Z1490,Z4155,Z1490,Z1490⟩,Z2203,Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u53 Z2817 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z876 90),Z3680,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R Z1506 u26 26),Z4164,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z311 71),Z3096,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z3877,Z999,Z999⟩,(R Z1609 u64 64),Z2369⟩,⟨⟨Z527,Z3302,Z527,Z527⟩,⟨Z1168,Z3964,Z1168,Z1168⟩,(R u100 Z1827 100),Z2483⟩,⟨⟨(R u70 Z676 70),Z3463,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1373 u123 123),Z4046,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2855 u117 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3741,Z911,Z911⟩,(R u90 Z1525 90),(R u100 Z2258 100)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u58 Z3175 58),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3901,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1634,Z2395⟩,⟨⟨Z557,Z3320,Z557,Z557⟩,⟨Z1204,Z3982,Z1204,Z1204⟩,(R u100 Z1849 100),Z2570⟩,⟨⟨(R u71 Z723 71),Z3515,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1405 90),Z4082,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2039,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2886,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z945,Z3789,Z945,Z945⟩,Z1549,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u90 Z453 90),(R Z3209 u122 122),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1091 70),Z3923,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1685 65),Z2421⟩,⟨⟨Z599,Z3373,Z599,Z599⟩,⟨(R u90 Z1297 90),Z4004,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1905,Z2601⟩,⟨⟨Z763,Z3578,Z763,Z763⟩,⟨Z1421,Z4123,Z1421,Z1421⟩,(R u121 Z2107 121),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2911,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z3832,Z976,Z976⟩,Z1573,Z2331⟩,⟨⟨Z493,(R Z3258 u123 123),Z493,Z493⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,(R Z2458 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3424,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1330,Z4025,Z1330,Z1330⟩,(R u70 Z1950 70),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z826 65),Z3617,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1468,Z4141,Z1468,Z1468⟩,(R (R u106 Z2169 106) u122 122),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u53 Z2821 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3690,Z884,Z884⟩,Z1510,Z2229⟩,⟨⟨Z315,(R (R Z3101 u122 122) u123 123),Z315,Z315⟩,⟨Z1003,Z3881,Z1003,Z1003⟩,(R Z1613 u64 64),Z2379⟩,⟨⟨Z536,Z3306,Z536,Z536⟩,⟨Z1176,Z3968,Z1176,Z1176⟩,(R u100 Z1831 100),Z2487⟩,⟨⟨Z686,Z3483,Z686,Z686⟩,⟨Z1381,Z4067,Z1381,Z1381⟩,(R u71 Z1999 71),Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2859,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3759,Z921,Z921⟩,Z1535,(R u106 Z2262 106)⟩,⟨⟨(R u65 Z405 65),Z3187,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3905,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,Z2401⟩,⟨⟨Z567,Z3327,Z567,Z567⟩,⟨Z1213,Z3988,Z1213,Z1213⟩,(R u53 Z1860 53),Z2577⟩,⟨⟨(R u71 Z730 71),Z3525,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1409,Z4087,Z1409,Z1409⟩,(R u100 Z2048 100),(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2893,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3803,Z952,Z952⟩,Z1559,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u106 Z460 106),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1099 70),Z3927,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1720 100),Z2427⟩,⟨⟨Z609,Z3380,Z609,Z609⟩,⟨(R u90 Z1303 90),Z4010,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R u6 Z1915 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z781,Z3593,Z781,Z781⟩,⟨Z1431,Z4128,Z1431,Z1431⟩,(R u106 Z2147 106),(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2942 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z3859,Z981,Z981⟩,Z1579,Z2345⟩,⟨⟨Z504,(R Z3263 u123 123),Z504,Z504⟩,⟨(R u71 Z1139 71),Z3946,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1773 100),Z2462⟩,⟨⟨(R u6 Z642 6),Z3433,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4030,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1962 7),Z2648⟩,⟨⟨(R u65 Z834 65),Z3632,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1478,Z4146,Z1478,Z1478⟩,Z2179,(R Z2803 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2838,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3719,Z898,Z898⟩,(R u90 Z1514 90),(R u106 Z2250 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3132 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u53 Z1013 53),Z3885,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1619,Z2385⟩,⟨⟨Z549,Z3310,Z549,Z549⟩,⟨Z1186,Z3974,Z1186,Z1186⟩,(R u100 Z1837 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z700 7),Z3498,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1385,Z4071,Z1385,Z1385⟩,(R u71 Z2004 71),Z2684⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3763,Z928,Z928⟩,Z1539,(R u100 Z2266 100)⟩,⟨⟨(R u65 Z412 65),Z3194,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z3911,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),Z2412⟩,⟨⟨Z578,Z3335,Z578,Z578⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3996,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,(R Z1874 u5 5),Z2586⟩,⟨⟨Z745,Z3545,Z745,Z745⟩,⟨(R u90 Z1413 90),Z4093,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2061,(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2900,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z958,Z3817,Z958,Z958⟩,Z1564,Z2316⟩,⟨⟨Z475,(R (R Z3237 u59 59) u61 61),Z475,Z475⟩,⟨Z1105,Z3933,Z1105,Z1105⟩,Z1725,Z2432⟩,⟨⟨Z616,Z3388,Z616,Z616⟩,⟨(R u90 Z1312 90),Z4014,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u70 Z1935 70),Z2624⟩,⟨⟨Z789,Z3598,Z789,Z789⟩,⟨(R (R Z1451 u25 25) u61 61),Z4132,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u106 Z2154 106),Z2768⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u58 (R u57 Z2947 57) 58),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,Z3863,Z986,Z986⟩,Z1584,(R u106 Z2360 106)⟩,⟨⟨Z512,Z3294,Z512,Z512⟩,⟨(R u71 Z1148 71),Z3952,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1778 100),Z2466⟩,⟨⟨Z656,Z3439,Z656,Z656⟩,⟨Z1353,Z4035,Z1353,Z1353⟩,(R u7 Z1971 7),Z2654⟩,⟨⟨Z846,Z3645,Z846,Z846⟩,⟨Z1483,Z4151,Z1483,Z1483⟩,(R Z2195 u59 59),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2849,Z35,Z35⟩,⟨Z903,Z3733,Z903,Z903⟩,(R u90 Z1519 90),(R u100 Z2254 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3144 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1031,Z3897,Z1031,Z1031⟩,Z1626,Z2389⟩,⟨⟨Z553,Z3316,Z553,Z553⟩,⟨Z1194,Z3978,Z1194,Z1194⟩,(R u100 Z1842 100),(R u58 Z2552 58)⟩,⟨⟨(R u71 Z714 71),Z3508,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4076,Z1395,Z1395⟩,Z2025,Z2688⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3783,Z935,Z935⟩,Z1544,Z2276⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3204,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨Z1079,Z3919,Z1079,Z1079⟩,(R u65 Z1676 65),Z2416⟩,⟨⟨Z584,Z3351,Z584,Z584⟩,⟨(R u121 Z1258 121),Z4000,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1901 u69 69) u117 117),(R Z2592 u122 122)⟩,⟨⟨Z752,Z3572,Z752,Z752⟩,⟨(R u90 Z1417 90),Z4098,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u121 (R u106 Z2100 106) 121),(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2907,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3828,Z972,Z972⟩,Z1569,Z2326⟩,⟨⟨Z481,Z3246,Z481,Z481⟩,⟨(R u7 Z1118 7),Z3937,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u106 (R u100 Z1733 100) 106),Z2446⟩,⟨⟨Z625,Z3412,Z625,Z625⟩,⟨(R (R u90 Z1320 90) u122 122),Z4019,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u70 Z1944 70),Z2636⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1457,Z4137,Z1457,Z1457⟩,(R (R u106 Z2164 106) u122 122),Z2792⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z3873,Z994,Z994⟩,Z1595,Z2365⟩,⟨⟨Z521,Z3298,Z521,Z521⟩,⟨(R u71 Z1155 71),Z3960,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1786,Z2470⟩,⟨⟨(R u70 Z668 70),Z3446,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1369,Z4041,Z1369,Z1369⟩,(R u7 Z1977 7),Z2662⟩,⟨⟨(R Z870 u26 26),Z3663,(R Z870 u26 26),(R Z870 u26 26)⟩,⟨Z1491,Z4156,Z1491,Z1491⟩,Z2209,Z2812⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471854 ok2471854)
