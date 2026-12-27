import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640197) (lf 155653) (lf 155653)) (lf 11745468587) (lf 1712209) (lf 62129856946225)) (node (node (lf 1695879) (lf 917521) (lf 1695879) (lf 1695879)) (lf 103366442524820) (lf 48934106603593) (lf 17181819102)) (node (node (lf 84626873552489231146975240) (lf 126458065109076) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 139101174472885) (lf 121510733455565) (lf 3162395)) (node (lf 2214830105) (lf 7896134315035445444742) (lf 108203214782563297027211302) (lf 3473761))) (node (node (node (lf 172037) (lf 11274616839) (lf 172037) (lf 172037)) (lf 15906250925) (lf 6107586627) (lf 1007699)) (node (node (lf 1812111379) (lf 10201464856) (lf 1812111379) (lf 1812111379)) (lf 35737953443865) (lf 66526426767385) (lf 17249050873)) (node (node (lf 6789122479188201341064) (lf 136354072559706) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1153027620096835744) (lf 6376054863) (lf 3375413)) (node (lf 15235113123) (lf 972891882211819656) (lf 8121016361) (lf 3457393))) (node (node (node (lf 79791760605864921497911300) (lf 15435874311) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1071953480082866342) (lf 102762974726248130400632852) (lf 7852564533)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 136902151184565) (lf 1794139) (lf 3482023)) (node (node (lf 4093878293) (lf 138555109113976) (lf 4093878293) (lf 4093878293)) (lf 1613893) (lf 12987084340327048937504) (lf 3227973)) (node (lf 125906229502117) (lf 5167996997) (lf 109411845445267746617638954) (lf 3539321))) (node (node (node (lf 1679493) (lf 12885426193) (lf 1679493) (lf 1679493)) (lf 33538661834789) (lf 103366625961301253300994070) (lf 2072701)) (node (node (lf 10256524826167014998022) (lf 12885770304) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35738221977645) (lf 999920078253801626) (lf 3260687)) (node (lf 4228128799) (lf 8412670172895966150788) (lf 15504007363) (lf 3539285)) (node (lf 15503581351) (lf 15906611405) (lf 139104127590573) (lf 10200743941)))) (node (node (node (node (lf 1204357) (lf 868357) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 101553901283135817486237712) (lf 7583965233)) (node (node (lf 927837191354318982) (lf 16912449553) (lf 927837191354318982) (lf 927837191354318982)) (lf 1507494) (lf 8120901719) (lf 1949918)) (node (node (lf 84628054252200188107210760) (lf 138552693194836) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100905971869) (lf 139103053766813) (lf 3522845)) (node (lf 106113677910169) (lf 44535120453701) (lf 130857387704486) (lf 3424613))) (node (node (node (lf 1220741) (lf 12885426183) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 14295916691) (lf 679987)) (node (node (lf 10134659219) (lf 105564391079976) (lf 10134659219) (lf 10134659219)) (lf 12953526453) (lf 136903762043081) (lf 141304157634752)) (node (node (lf 7969822190145161560200) (lf 15301738596) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 5033730115) (lf 122610245099679) (lf 3522869)) (node (lf 55528894275619) (lf 58829979639883) (lf 7584129065) (lf 3359091))) (node (node (node (lf 7379454313395251101828) (lf 917511) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416605737) (lf 121510330785989) (lf 7986798679)) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (lf 106115288604825) (lf 104576584825608357357961290) (lf 3178761)) (node (lf 12684861595) (lf 55531042054213) (lf 6913040483) (lf 3342663)) (node (lf 8412526040113757855876) (lf 6241755205) (lf 1941613) (lf 3391869))) (node (node (node (lf 918828892453732484) (lf 14227767313) (lf 918828892453732484) (lf 918828892453732484)) (lf 93089501971846011145191444) (lf 122610110882003) (lf 114852675792889672121417788)) (node (node (lf 10671562903) (lf 116561655005256) (lf 10671562903) (lf 10671562903)) (lf 68723839311901) (lf 6241869909) (lf 3227925)) (node (lf 4228112407) (lf 56630687948871) (lf 59930162520133) (lf 3473751)) (node (lf 89462576903014139050622984) (lf 6376005711) (lf 138554371571884) (lf 12080021509)))) (node (node (node (node (lf 1335431) (lf 16643981317) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 1728595) (lf 958563)) (node (node (lf 401425) (lf 105563317338136) (lf 401425) (lf 401425)) (lf 1360022) (lf 66526426882073) (lf 70926889590849)) (node (node (lf 119307280507029) (lf 14362165334) (lf 119307280507029) (lf 119307280507029)) (lf 96718788228421268288241712) (lf 995415378645057692) (lf 3227941)) (node (lf 1335331) (lf 119310502125765) (lf 7584145509) (lf 3441003))) (node (node (node (lf 188423) (lf 14227767303) (lf 188423) (lf 188423)) (lf 4228243495) (lf 14698569923) (lf 8389599349)) (node (node (lf 14161207443) (lf 119858042454056) (lf 14161207443) (lf 14161207443)) (lf 12953526441) (lf 119311307448473) (lf 3219847)) (node (node (lf 14698127515) (lf 15435956326) (lf 14698127515) (lf 14698127515)) (lf 14161584323) (lf 14967038111) (lf 3408193)) (node (lf 88255274378863047984037892) (lf 120410416455883) (lf 8121098313) (lf 3506547))) (node (node (node (lf 237573) (lf 16912449543) (lf 237573) (lf 237573)) (lf 97318524526761) (lf 990910679573217476) (lf 17181909208)) (node (node (lf 117110136316053) (lf 136351522422836) (lf 117110136316053) (lf 117110136316053)) (lf 9150449853405299277976) (lf 122610379350227) (lf 3195149)) (node (lf 14832378013) (lf 125907840311491) (lf 7181492323) (lf 3342667)) (node (lf 11342766243) (lf 13758980293) (lf 62129722712109) (lf 3506557))) (node (node (node (lf 647199) (lf 14630469649) (lf 647199) (lf 647199)) (lf 93091568025196665124454420) (lf 122609976533143) (lf 141304224653501)) (node (node (lf 14429642899) (lf 126457259802696) (lf 14429642899) (lf 14429642899)) (lf 12953559213) (lf 68725718605909) (lf 3211543)) (node (lf 14966595743) (lf 127007083520195) (lf 125909316706469) (lf 3391835)) (node (lf 828759099802173604) (lf 14027448519) (lf 62129856929839) (lf 13422362629)))) (node (node (node (node (lf 1597603) (lf 1187847) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 5704933395) (lf 974947)) (node (node (lf 1450129) (lf 119856968712216) (lf 1450129) (lf 1450129)) (lf 66524816023605) (lf 66526426865689) (lf 8658034801)) (node (node (lf 119309428007063) (lf 125358956118106) (lf 119309428007063) (lf 119309428007063)) (lf 96718788228420168508112928) (lf 1826911) (lf 3457321)) (node (lf 11476967587) (lf 972891882211819716) (lf 8121098343) (lf 3342701))) (node (node (node (lf 1237127) (lf 14630469639) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 51132995624981) (lf 8389566565)) (node (node (lf 29138736029715) (lf 11275206696) (lf 29138736029715) (lf 29138736029715)) (lf 16711622825) (lf 977398781112287384) (lf 3326211)) (node (node (lf 14698111123) (lf 16643981418) (lf 14698111123) (lf 14698111123)) (lf 15235342531) (lf 6376005665) (lf 3522881)) (node (lf 125906229436579) (lf 119860593524939) (lf 61030211084363) (lf 3424633))) (node (node (node (lf 1417361) (lf 11274616849) (lf 1417361) (lf 1417361)) (lf 3557187619) (lf 990909030104334484) (lf 140754200232120)) (node (node (lf 7822230220957683957892) (lf 117660629778496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12617859226) (lf 122610245066907) (lf 3326221)) (node (lf 8117414157133615939732) (lf 125908377215173) (lf 7181459491) (lf 3375445)) (node (lf 15503532199) (lf 14832771277) (lf 68727060930637) (lf 1105925))) (node (node (node (lf 1433745) (lf 15435874321) (lf 1433745) (lf 1433745)) (lf 101716973625493) (lf 999917878962077846) (lf 140754468700348)) (node (node (lf 18143619768341) (lf 138551887888456) (lf 18143619768341) (lf 18143619768341)) (lf 12685058205) (lf 6241820701) (lf 3408153)) (node (lf 1318945) (lf 118211393151171) (lf 125909249589412) (lf 3318163)) (node (lf 828759099802157192) (lf 16040714443) (lf 16040911023) (lf 14362001413))))) (node (node (node (node (node (lf 548883) (lf 15301910628) (lf 548883) (lf 548883)) (lf 11611234467) (lf 7583965263) (lf 7584211025)) (node (node (lf 1433759) (lf 1187952) (lf 1433759) (lf 1433759)) (lf 101167217803412) (lf 66526426882133) (lf 2097390)) (node (node (lf 84628054144109948558278664) (lf 14227947604) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139101174472877) (lf 139103053766869) (lf 3195163)) (node (lf 4362346525) (lf 8486430125394151096454) (lf 127008828350631) (lf 3490145))) (node (node (node (lf 303109) (lf 11275395112) (lf 303109) (lf 303109)) (lf 12684992677) (lf 14430150867) (lf 1007667)) (node (node (lf 3422724115) (lf 136349643374616) (lf 3422724115) (lf 3422724115)) (lf 66524816023593) (lf 119311441764553) (lf 17249050817)) (node (node (lf 7969714099905612644488) (lf 138553095848026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1153027619828400288) (lf 6376054815) (lf 3391797)) (node (lf 1017906985415508131) (lf 972891882211803272) (lf 6912811049) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 15436144742) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 102762974708232082422267924) (lf 7852433461)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 101716973658265) (lf 52233044189259) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 46734143692867) (lf 12987084340326780502048) (lf 3342661)) (node (lf 6641602578041397330052) (lf 7315497035) (lf 109412288176133265261412394) (lf 3187075))) (node (node (node (lf 1417373) (lf 12886089792) (lf 1417373) (lf 1417373)) (lf 33538661834773) (lf 103367511432038939215151126) (lf 114852675792889672658419804)) (node (node (lf 10256777031044682629126) (lf 12885819456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35738221977629) (lf 990912328639266970) (lf 3293455)) (node (lf 2080595991) (lf 1630279) (lf 15504007331) (lf 3359063)) (node (lf 8486285992611741450374) (lf 8707854109071898132676) (lf 138554371768524) (lf 10201636888)))) (node (node (node (node (lf 1335429) (lf 1089642) (lf 1335429) (lf 1335429)) (lf 3020251173) (lf 114912858317001) (lf 111225898279995991998988336)) (node (node (lf 1187857) (lf 16912621692) (lf 1187857) (lf 1187857)) (lf 1507478) (lf 5973401625) (lf 2105473)) (node (node (lf 84628054252200188107194376) (lf 119861129461846) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9298023808193998979228) (lf 139103053717709) (lf 3277089)) (node (lf 725166411895472272) (lf 48933166964805) (lf 127008761233574) (lf 3457383))) (node (node (node (lf 1351813) (lf 12886007872) (lf 1351813) (lf 1351813)) (lf 3288719399) (lf 14698602707) (lf 111830139851395718072385586)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 12416622761) (lf 119311441666201) (lf 3162371)) (node (node (lf 1269787) (lf 136354743648356) (lf 1269787) (lf 1269787)) (lf 6644359235) (lf 14967070927) (lf 3277117)) (node (lf 29140078370853) (lf 58829979607107) (lf 8121000009) (lf 3391859))) (node (node (node (lf 237585) (lf 1106032) (lf 237585) (lf 237585)) (lf 62126769446957) (lf 121510599237829) (lf 2039929)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184553) (lf 104575551798932480008470554) (lf 3211529)) (node (lf 14832345243) (lf 97926681079912863791333380) (lf 7181475939) (lf 3457353)) (node (lf 1368103) (lf 7315497029) (lf 62129722712165) (lf 3416479))) (node (node (node (lf 253969) (lf 14228267092) (lf 253969) (lf 253969)) (lf 93091568025198314593337380) (lf 119311441748167) (lf 114852565098911132447113276)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 68723570810909) (lf 8389369947) (lf 3277077)) (node (lf 6375858207) (lf 98531217785703672605851654) (lf 107598678076771388835266596) (lf 3490135)) (node (lf 101716168335525) (lf 6375989323) (lf 1957999) (lf 12080685108)))) (node (node (node (node (lf 1597575) (lf 16644087928) (lf 1597575) (lf 1597575)) (lf 90673421238059478307651620) (lf 5839167571) (lf 958547)) (node (node (lf 663569) (lf 109961363914776) (lf 663569) (lf 663569)) (lf 1515577) (lf 5973385289) (lf 8658067569)) (node (node (lf 119307817394327) (lf 14362214486) (lf 119307817394327) (lf 119307817394327)) (lf 96718788228421268288241696) (lf 1135028616763703452) (lf 3309861)) (node (lf 2885984291) (lf 110514274869385) (lf 8121016421) (lf 3457387))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (lf 7449600047) (lf 14698569875) (lf 8121131109)) (node (node (lf 14161240211) (lf 125355600674856) (lf 14161240211) (lf 14161240211)) (lf 12953526425) (lf 136903762026649) (lf 3227907)) (node (node (lf 10671579283) (lf 136354877866086) (lf 10671579283) (lf 10671579283)) (lf 15235326147) (lf 1004422578034032798) (lf 3440961)) (node (lf 99517145063587) (lf 120410282221763) (lf 8121098281) (lf 3252619))) (node (node (node (lf 630813) (lf 16912539772) (lf 630813) (lf 630813)) (lf 106114751783081) (lf 8117540287063797563540) (lf 17181909176)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 12684976283) (lf 122610379350171) (lf 3244301)) (node (lf 12684861589) (lf 125908377182403) (lf 6913024067) (lf 3440973)) (node (lf 127004935774371) (lf 14832738507) (lf 68726792478821) (lf 3539325))) (node (node (node (lf 647215) (lf 14630920282) (lf 647215) (lf 647215)) (lf 93091568025198314593222676) (lf 999917878962176198) (lf 141304224522429)) (node (node (lf 14429708439) (lf 13422641224) (lf 14429708439) (lf 14429708439)) (lf 12953559197) (lf 51133398294557) (lf 3277079)) (node (lf 10671579287) (lf 118211393167559) (lf 130307497435301) (lf 3440987)) (node (lf 792726454291169416) (lf 14966989007) (lf 62129856897103) (lf 13422862408)))) (node (node (node (node (lf 873787397950718084) (lf 1187975) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 6107619411) (lf 974931)) (node (node (lf 1712273) (lf 125354526933016) (lf 1712273) (lf 1712273)) (lf 31339638497305) (lf 8120901705) (lf 70926621089857)) (node (node (lf 101715094446217) (lf 126458467762266) (lf 101715094446217) (lf 101715094446217)) (lf 141300197728441) (lf 6376087639) (lf 3391789)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 7584145481) (lf 3285391))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 51133264076821) (lf 8389566549)) (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (lf 16711622809) (lf 1117012018962530456) (lf 3350935)) (node (node (lf 981871590655615122) (lf 16912449642) (lf 981871590655615122) (lf 981871590655615122)) (lf 14161633475) (lf 12987084340327049003088) (lf 3547567)) (node (lf 99517413531813) (lf 119860593516738) (lf 59930565173323) (lf 3449251))) (node (node (node (lf 1679505) (lf 11275477032) (lf 1679505) (lf 1679505)) (lf 3557187603) (lf 990910679573102740) (lf 8389615723)) (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (lf 12617859226) (lf 122610245001371) (lf 3162383)) (node (lf 1302559) (lf 125908377247941) (lf 15504023779) (lf 3391829)) (node (lf 11745419427) (lf 15906513101) (lf 68727060930605) (lf 1106053))) (node (node (node (lf 1695889) (lf 15436226662) (lf 1695889) (lf 1695889)) (lf 103915996881045) (lf 999917328870719638) (lf 1153060608667254972)) (node (node (lf 31338296188951) (lf 117661971955796) (lf 31338296188951) (lf 31338296188951)) (lf 16980091061) (lf 8389369933) (lf 3424537)) (node (lf 2214846489) (lf 127007486173379) (lf 1062975421309026468) (lf 3375457)) (node (lf 1400875) (lf 14966972615) (lf 131407076245678) (lf 14362386518))))) (node (node (node (node (node (lf 548899) (lf 15435874309) (lf 548899) (lf 548899)) (lf 11745452195) (lf 7583965261) (lf 62129856716849)) (node (node (lf 1695903) (lf 16643981329) (lf 1695903) (lf 1695903)) (lf 103366241058964) (lf 48934106603545) (lf 2097374)) (node (node (lf 84628054252200188107210772) (lf 14227996756) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139101174472861) (lf 121510733455517) (lf 3244315)) (node (lf 4362346521) (lf 8486466157489704943750) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 565253) (lf 12080021511) (lf 565253) (lf 565253)) (lf 15906218149) (lf 14698586323) (lf 811091)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 66524816023577) (lf 136903762043093) (lf 17249018049)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1597507) (lf 52232909938719) (lf 3424565)) (node (lf 1351717) (lf 1663051) (lf 8121098341) (lf 3506545))) (node (node (node (lf 6198790635083801870468) (lf 868359) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 102762974726248130400518164) (lf 8121147495)) (node (node (lf 83417800140907063963435012) (lf 117659824472116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136901614280873) (lf 52232909905995) (lf 3547567)) (node (lf 10805813403) (lf 46734412128323) (lf 12987084339227268874272) (lf 3162439)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 109412288167125515646877738) (lf 3219847))) (node (node (node (lf 1679517) (lf 13422362641) (lf 1679517) (lf 1679517)) (lf 29140480991253) (lf 103367511405016791359471638) (lf 114852675792889672658419772)) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (lf 68723839311925) (lf 999919527894007962) (lf 3326223)) (node (lf 4228112411) (lf 56630687899719) (lf 1035953273856082082) (lf 3408215)) (node (lf 1384489) (lf 5436465227) (lf 138554371768492) (lf 11274616837)))) (node (node (node (node (lf 1597573) (lf 917509) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 114912791199888) (lf 974965)) (node (node (lf 139273) (lf 92369177608216) (lf 139273) (lf 139273)) (lf 12349390998) (lf 66526426882121) (lf 70926889590897)) (node (node (lf 84122774184073) (lf 125358687682646) (lf 84122774184073) (lf 84122774184073)) (lf 174826577051678) (lf 139103053717661) (lf 3522851)) (node (lf 864779649745649808) (lf 48933703852103) (lf 130857387475110) (lf 3359083))) (node (node (node (lf 1613957) (lf 13422362631) (lf 1613957) (lf 1613957)) (lf 4228259887) (lf 14430134467) (lf 1859795)) (node (node (lf 14161191059) (lf 116559507521576) (lf 14161191059) (lf 14161191059)) (lf 12416622745) (lf 136903762043033) (lf 3187075)) (node (node (lf 1270031589472165906) (lf 138553766936676) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 13356277955) (lf 14967070879) (lf 3309887)) (node (lf 55528894308389) (lf 12175256455500821782594) (lf 8120999977) (lf 3424627))) (node (node (node (lf 368657) (lf 16643981319) (lf 368657) (lf 368657)) (lf 62126769446953) (lf 119311307415701) (lf 113643749955258445950812216)) (node (node (lf 99516339658901) (lf 12080463924) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184537) (lf 104576584825608357357961242) (lf 3326217)) (node (lf 10805813397) (lf 117111478853827) (lf 6778806339) (lf 3162443)) (node (lf 56628003266595) (lf 100344827939109294114947140) (lf 68727060930667) (lf 3441021))) (node (node (node (lf 385041) (lf 14362001425) (lf 385041) (lf 385041)) (lf 93091568025198314593337364) (lf 122610110881943) (lf 114852675792886373586534460)) (node (node (lf 14429659287) (lf 119860189937736) (lf 14429659287) (lf 14429659287)) (lf 11658900734476825231388) (lf 6241869853) (lf 3326229)) (node (lf 10805829787) (lf 113812943986883) (lf 130307497681093) (lf 3539287)) (node (lf 101716168319113) (lf 6375989319) (lf 62129856929895) (lf 12885426181)))) (node (node (node (node (lf 1335443) (lf 16912449541) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 6107603027) (lf 958515)) (node (node (lf 1187977) (lf 116558433779736) (lf 1187977) (lf 1187977)) (lf 35737953542185) (lf 8120901717) (lf 70926889525313)) (node (node (lf 101715094462601) (lf 136353804124246) (lf 101715094462601) (lf 101715094462601)) (lf 96718788228421268288176160) (lf 1135028616763637916) (lf 3162407)) (node (lf 87650737709102135901454371) (lf 114912455614601) (lf 6913040457) (lf 3506539))) (node (node (node (lf 581639) (lf 14362001415) (lf 581639) (lf 581639)) (lf 11879702699) (lf 8043744303020015894674) (lf 8121131093)) (node (node (lf 945840594210685075) (lf 126455112319016) (lf 945840594210685075) (lf 945840594210685075)) (lf 16711688377) (lf 136903761928345) (lf 3260675)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 13624729795) (lf 6376104017) (lf 3473729)) (node (lf 125905424130211) (lf 120410416439491) (lf 7583899689) (lf 3375481))) (node (node (node (lf 9887797121271134814212) (lf 10200743953) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 797232803100295312) (lf 990910679573217428) (lf 140754200232120)) (node (node (lf 6641530511650192507012) (lf 109964048269376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1540266) (lf 121510733439131) (lf 3260685)) (node (lf 14832345237) (lf 117111747322053) (lf 6913024035) (lf 3211601)) (node (lf 11745435815) (lf 15906480331) (lf 68726792478765) (lf 3383707))) (node (node (node (lf 9961593105864873607174) (lf 15301640209) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103916265447589) (lf 999917878962176150) (lf 140754468831452)) (node (node (lf 7895918115861830975622) (lf 13422690376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980123837) (lf 6241820749) (lf 3326231)) (node (lf 14966579355) (lf 127007486189767) (lf 129757741859012) (lf 3490139)) (node (lf 828755251310133384) (lf 16040730831) (lf 62129856897071) (lf 14227767301)))) (node (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 5839151171) (lf 974899)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 66524279119913) (lf 5973286937) (lf 8658034753)) (node (node (lf 119307280490633) (lf 14630600794) (lf 119307280490633) (lf 119307280490633)) (lf 869298094524989600) (lf 6376087631) (lf 3522861)) (node (lf 11476983971) (lf 936859236700815496) (lf 7584145449) (lf 3408241))) (node (node (node (lf 1630343) (lf 15301640199) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 102762974726248130400632900) (lf 8389566517)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 106115288703145) (lf 1117012018962432152) (lf 3416479)) (node (node (lf 1946378261) (lf 16643981424) (lf 1946378261) (lf 1946378261)) (lf 15235375299) (lf 12986931216839938277408) (lf 3178821)) (node (lf 125905692598437) (lf 1679437) (lf 109412288176133265261609034) (lf 3473785))) (node (node (node (lf 1286277) (lf 12080021521) (lf 1286277) (lf 1286277)) (lf 1482805) (lf 1761367) (lf 8389615707)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 1392794) (lf 999920078253867210) (lf 3211535)) (node (lf 2214846491) (lf 7822338331541218279556) (lf 15369789635) (lf 3424597)) (node (lf 127005338427555) (lf 14832738501) (lf 110016382146554406048989228) (lf 1187845))) (node (node (node (lf 1302663) (lf 868369) (lf 1302663) (lf 1302663)) (lf 846777897163456660) (lf 1777753) (lf 139104060407996)) (node (node (lf 48930482233367) (lf 119860995244116) (lf 48930482233367) (lf 48930482233367)) (lf 16980091053) (lf 8389369885) (lf 3490073)) (node (lf 4362346527) (lf 127008023044291) (lf 129757741613220) (lf 3408225)) (node (lf 58827026571307) (lf 16040714439) (lf 7584211053) (lf 14630469637))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436128358) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95669055742114) (lf 7583965257) (lf 7584194641)) (node (node (lf 1695919) (lf 16644186232) (lf 1695919) (lf 1695919)) (lf 12416508055) (lf 5973401673) (lf 17181819102)) (node (node (lf 84628054252196339615170568) (lf 136353669906516) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139100905971885) (lf 139103053766861) (lf 3277083)) (node (lf 87045020344130017658339344) (lf 1646665) (lf 130857387704518) (lf 3539297))) (node (node (node (lf 1122437) (lf 12080701492) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 14295916739) (lf 811059)) (node (node (lf 3422773267) (lf 98967321215016) (lf 3422773267) (lf 3422773267)) (lf 66524279021593) (lf 119311441764505) (lf 141304224751809)) (node (node (lf 7969822190145161576584) (lf 15301689444) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4765294659) (lf 14967070935) (lf 3506485)) (node (lf 29139809902627) (lf 58829979623499) (lf 7584129097) (lf 3539313))) (node (node (node (lf 7379382255801213173892) (lf 1106026) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446959) (lf 119311307530437) (lf 8121147479)) (node (node (lf 117108257235091) (lf 119858847760436) (lf 117108257235091) (lf 117108257235091)) (lf 136901614280857) (lf 52232909840411) (lf 3383707)) (node (lf 10537361557) (lf 46734412161093) (lf 1859683) (lf 3211591)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 109412288176132714901618730) (lf 3375485))) (node (node (node (lf 1679533) (lf 13422960712) (lf 1679533) (lf 1679533)) (lf 33538661720085) (lf 103367511432038389123694614) (lf 114852675792889672658288700)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311917) (lf 1810525) (lf 3178773)) (node (lf 6375596059) (lf 56630687883331) (lf 1876069) (lf 3424599)) (node (lf 2751766537) (lf 5436465223) (lf 130307430383788) (lf 11275378728)))) (node (node (node (node (lf 1204359) (lf 1089648) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 114912791167120) (lf 1007733)) (node (node (lf 270353) (lf 98966247473176) (lf 270353) (lf 270353)) (lf 12349390998) (lf 48934106505241) (lf 8658067577)) (node (node (lf 101715094462613) (lf 126458199326806) (lf 101715094462613) (lf 101715094462613)) (lf 1581121) (lf 1135028616763703500) (lf 3178789)) (node (lf 864779649745617040) (lf 99135164195684672269221896) (lf 1071983720075411622) (lf 3391851))) (node (node (node (lf 73735) (lf 13422878792) (lf 73735) (lf 73735)) (lf 4228243499) (lf 14430134419) (lf 1851602)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 16711622837) (lf 136903762026697) (lf 3195139)) (node (node (lf 10537361555) (lf 15435907174) (lf 10537361555) (lf 10537361555)) (lf 13624713411) (lf 14967038159) (lf 3350935)) (node (lf 55528894341157) (lf 12175328513094859710530) (lf 6778593321) (lf 3473779))) (node (node (node (lf 630801) (lf 16644104312) (lf 630801) (lf 630801)) (lf 91882494582086001678942224) (lf 121510330671253) (lf 141303956054201)) (node (node (lf 117108525703317) (lf 12080513076) (lf 117108525703317) (lf 117108525703317)) (lf 136901614182553) (lf 104576584816600607743361050) (lf 3178765)) (node (lf 12684894365) (lf 125907571876035) (lf 6778806307) (lf 3195211)) (node (lf 10846892702916925472774) (lf 14027432139) (lf 62129722712141) (lf 3473789))) (node (node (node (lf 647185) (lf 14362484822) (lf 647185) (lf 647185)) (lf 93091568007182266614972436) (lf 122609976631447) (lf 141304224653533)) (node (node (lf 10671546515) (lf 125357748158536) (lf 10671546515) (lf 10671546515)) (lf 12953559221) (lf 51133398294605) (lf 3162391)) (node (lf 10805829783) (lf 118210990497987) (lf 130307497681061) (lf 3359067)) (node (lf 6789194545579406164104) (lf 14027448523) (lf 62129856929871) (lf 12885991488)))) (node (node (node (node (lf 1597587) (lf 16912523388) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 5704933443) (lf 1007735)) (node (node (lf 1319057) (lf 117657945423896) (lf 1319057) (lf 1319057)) (lf 35737953542169) (lf 5973385241) (lf 8658067521)) (node (node (lf 119307280507017) (lf 138552827412566) (lf 119307280507017) (lf 119307280507017)) (lf 96718788228421268019740704) (lf 1135028616360984732) (lf 3424553)) (node (lf 11208532131) (lf 119310502109321) (lf 6913040425) (lf 3539307))) (node (node (node (lf 1122439) (lf 14362402902) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 1744981) (lf 8121131061)) (node (node (lf 1220629) (lf 11275157544) (lf 1220629) (lf 1220629)) (lf 12416524441) (lf 1117012018962530504) (lf 3285391)) (node (node (lf 14698143899) (lf 917610) (lf 14698143899) (lf 14698143899)) (lf 14161600707) (lf 6376103969) (lf 3506497)) (node (lf 125905692565667) (lf 113263389532354) (lf 8120770601) (lf 3408249))) (node (node (node (lf 1286289) (lf 10201735192) (lf 1286289) (lf 1286289)) (lf 864788446912544912) (lf 972894631594852500) (lf 16711876792)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1540250) (lf 121510733373595) (lf 3293453)) (node (lf 14832607389) (lf 125907840344261) (lf 7181459523) (lf 3342673)) (node (lf 127005338443943) (lf 14027432133) (lf 68727060930661) (lf 57349))) (node (node (node (lf 1302673) (lf 15302008932) (lf 1302673) (lf 1302673)) (lf 103916265447573) (lf 972895731106496662) (lf 140754468831420)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 12685058221) (lf 8389369941) (lf 3375385)) (node (lf 14966579351) (lf 127008023060679) (lf 129757741858980) (lf 3539291)) (node (lf 828759099802173576) (lf 14966972619) (lf 16040911055) (lf 14228168788)))) (node (node (node (node (lf 73733) (lf 10201653272) (lf 73733) (lf 73733)) (lf 12685025453) (lf 5839151123) (lf 1007715)) (node (node (lf 1543675923) (lf 10201415704) (lf 1543675923) (lf 1543675923)) (lf 66524279119897) (lf 8120901657) (lf 8657969217)) (node (node (lf 119309428007061) (lf 14630649946) (lf 119309428007061) (lf 119309428007061)) (lf 1153027620096901280) (lf 6376087583) (lf 3309873)) (node (lf 15235080355) (lf 972888033719779464) (lf 8121016393) (lf 3441009))) (node (node (node (lf 1122313) (lf 15301927012) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 102762089264516544363790356) (lf 7852564565)) (node (node (lf 46731190542357) (lf 105565196386356) (lf 46731190542357) (lf 46731190542357)) (lf 106115288703129) (lf 1117012018828214424) (lf 3449251)) (node (node (lf 4093911069) (lf 16912449648) (lf 4093911069) (lf 4093911069)) (lf 8338874188302428700867) (lf 12987084340327049003040) (lf 3195205)) (node (lf 125906229469349) (lf 5436448843) (lf 109412288176133265261609002) (lf 3506553))) (node (node (node (lf 1417349) (lf 12080783412) (lf 1417349) (lf 1417349)) (lf 31339638579221) (lf 103367511432038939215151174) (lf 8255266907)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 1548349) (lf 999920078253867162) (lf 3244303)) (node (lf 2214846487) (lf 8412634141899923931268) (lf 15369789603) (lf 3490133)) (node (lf 15503515811) (lf 15906480325) (lf 139104127590605) (lf 1187973))) (node (node (node (lf 1433735) (lf 1187946) (lf 1433735) (lf 1433735)) (lf 103366442524836) (lf 5973401685) (lf 17248936159)) (node (node (lf 48932092846103) (lf 125358553464916) (lf 48932092846103) (lf 48932092846103)) (lf 16980091037) (lf 68725718556701) (lf 3522841)) (node (lf 35736342732825) (lf 127008023109831) (lf 1892455) (lf 3440993)) (node (lf 58827026554915) (lf 16040845519) (lf 62129856946257) (lf 14630821978))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd42c34a0385660a2a4e2c4a7138927fe31b8299143927e628c868493b30744146474b8f461d2a4e7c5c90ae927360ef828c9387146c29f49a9936a1eda3f6c22300d11f9615d86548ecf0b1c32947178d8e1d8c22f46fd81b60a2a361c7bb0ecd03f63ea8762803b036c4ef400181b600044088a230002204406d801d0fda0a2c15880fc803b000440880db1432007207eca1b0fc9007600e8001102203f434e86470042007c32687bf0d861bf4509401d8ff2000440880fd01b6007414f87170fda27e431b8025004600844e1861b0c3a191413788050e4e1b0c3af84430fea26a44ec49c38c6e270c31b802500460084391875b04de18a41458443056227fa38bc29f0c6e27340118021003e187438b49cd853e18dc010801f139a284a00ec0db0fd228843fc80011022036c4e78635003a27fe3fa87e5135316842db89a8939f000440882a50ff21fa407e80db0042007c509802500421be44e686bd0c3619143ad8443100a1fd44d387f10b6e280a4e6c6fd0d861efc4d6c69d0c9926a64d48804902b009401089ac8dcb0bbc13f46bb80ea1aec372400181fa036c0008a1713be1fa4311860f0046008400f826f0e461af437c89cf02151c5e13787230d7a1be4509400181b6285c38b80fd0002036c50489cd030a0094010801f02161bdc37c86c70d7a1dbc3ad8a0d0fd227fc50882df102a19e4273843f0fea140c3fe8a258836146c2664a1185ca27fa504ca11030a2822508ca0913be1fa44ff82e514211c5e06d8a170e2d27063ad87cb0ef91c5e3fc80fd01b60094010801f0e2e289425287f5139627043f64a298c52110a513c2f50cf1289638b86509383061408586f90d7a1d6c21f84e913821ff2509c1850215284635088148e2f282434587f901fa036c0128021003e1a8440a818502161be437d86bd0d7e1d6c3bf8717132e1fd44d6c4f7087d1c5e28c85270a7e13ac3fe4445855e195a07ec48b088a036c3fc80fd08fa1c5c32847bd82720b7238bc7bd102a125c32e87f50ffa149c4cb40fd81fa111207fc3010cf103f606d89cd01fa03fa139c7bb0e2d03fe23e865081fb1fe407f80db0046008434589df0fd21ef440a849705ca18f43fa8273132e1c9429386bf0ffa1f344d6400181fa036c000848b1422284c4084a23853e0a943f48a218fb21fb250fc3590ae9284e50f87ed1442287c3f6812b0fb2284a510c29f0fb21fa250fc021003e0a9408586fd0d861efc50d87e5003a287634e89e2943716cc4064a19901a00742d987e4942303f4000848b01b6277c3f48a11139925764ae8724942304ac14b8a10942f0a4c1454a1592ba1d72509c7e914231b044ff4a0f83b21622506c2af0ca5282e09586c094131a943f64a078bee1a02502c3770b0d280e3f28a0183b226fa4ffc0230042007c085816313ee1be24fec6bf0efd27ee157865493f31a6440649f78f961c8a4fac7bf13e71e1437e49f186b215e24f5c6bf0f711c063e1870093cf1ee43dd87328f7b1a84222c49f102110fe21f861308891c66318864c8d830b7c16b46b18c6e193207ec0db01f603f43588001030a05e43f686c113962042360c7ed0046008400f864713d62054318868f0c9a1edc3de86bd0d821c8c38c89f10fb21fa40b182df063e0c84158824313cd27c63f6812b13df0a2c4f6c31b05ad27ae09589e985ea0b5a4f3c1e90fc9279617d82d693c7191c326427b84f615ea4f0c0250042104c22149df855e0a2a4eec5e100d1276e165865293b31f940ec82b1051d275e0ec829093ab0ac414549d38f961f224e8c4a50cad273e0c289cd8fda272e15a828a933f0094010899e93930ae414549c78d4a0b0432949c5884611da3ecc2a9051500763ee87d9003a18cc31a86370c6220043fa87e9102a0aac4df81bf03a209fc14183070612032c034801b06b6177c2ae857a93871af43db864c8e531b1439449c18a4e1a12181c30300d126fe155828c937b1b0c3af49bb84de26e63af89b78f0a1c9a4dac7cb0eb526ce1628656936306fc13f49af8a4e11ea4d6c4eb0ccd1f5e3538703856a194a358c1cb04d3036c148416384d2185413940518d4619d2000c16300a200043eb80e30de21ac4381812c93570ad432a49a98fe2269e1bb899c934b0d641d149a3895e19424d0c3770b15267e20a8442933b108c251847692ff25fc391499b860219da4ccc3dd00d1265e21184a508e9265619483c1075a0d2c3a687c30e79264e2bc857707be0d724c8c5f907fa02224c7c54b0b9616fa4c6c54b0ba616f24c5c7c70f1b1f543c649898ac6006a4c3c3d5043601a24c2c20505b9260e10082d89303157c317497f8f961eda3c5c7a30f1525864b0800692fb14c4344497b8272137a4bcc463088225de3b186c70eb125d6283806892e71a8434246dd8dba1b4602a86b10da11aae355800692e3001c02a86ab0f861b3a4b7c6a10d0525b610d82d492d7080c17e82d492d30bbc16b49678c6e09aa4b2c2e50cc9258e1bb847286db0db41da833e92c301d435787c50db9257e36e807492bb1afc3e6495b83a6162a4acc0ed08ed255e1bb895583b2162a4a9c0d108ad2546465894f8b32233a4a6c9010b3224124a5c489093623aa4a4c947125624cc2c8893c928f251c49285991251251e2c985a512612516244890c9287250c24a848911f5250e483847f1229) (q (ReplayFast.packedGroup 6 0x27be4458099012e0c8c4f7831c946f217c54487b70d7a1f243da86c70ec626a44318a4f111618c4555886f0c8e28d428c84e70132025c03d8077052628dc299831d0912134c4f7c2df0cce27bc31080db08c52a264d48863149e222c3188aab10de220c51a82c901320254544829d10b61664516ca2d10f52a2604d809513c6169423e848d157621da4d4ca4f111618c4555886f110628d41648ac50f921af43db89a910be0a644f185a5151126a656287c90d7a1edc527888b0c622aac4378647110628d4164851909ce12242d889fd13c6219c42b84b113512a2624688771582219a4d4c2a51352215c07280d115112b16527888b0c62220c51a84e7158a198c2e6887e958b293c53b888a9587167c4334ac1813602541ac83a308fa12c44f182a510ad2afe07e877a957b199c53bc65b10fd28d6527888b146a1a3c4434a358d16293c4458099012e29dc34b8a3494ef293c53b888a949f2aac164807b00ee293a53bc69714ed2aee4d288669573026c04a85ad07460d6443b4ab781a204a255ac53f0cce2ace4e9877c9563025c04a80ed155f0aec0934aad8b62219a555c2c91106015c02d85270a2a2aac44385b110ce0b2402b805b0a4e145455588870136025425183a307420d641bb894695571a84552427384e61dfa554c207154f0bec16a49c581da27124fec49f13f92a96252865095472a4c31742c980b6015c16485270a212a862548656953f125c54ec1850a7d2a6e060826e92ef124c3adc4070a75134607681268593016c02b851710d60b2431a8643110e217c25bc6a114190b26268862f00ee01ec29984d3059214642738099012e206c3ef84b70d461d6c4bb855d0abe006c54d84bb0646047c08c80b495370ad454bc6a3152b026404b832292ef21ec435886f08fe146427389769527005400b85648eb718bc2ad875a92f31d943e587aa8eb71a8c02d80590bce294225bc62f10c612dc443875b0ab62a0443b475b90d621bc23f841300f6206c3ef887b0c9225e42ae855f070a006c3ad886709720d9422f87630d8e1d6453a80b701ca02d23adc09b012a12d442b839d030a0d0421e875b11061af434f877d0a7d25e643d886b10de11fc4bbc87712ee25e443349778c92104c1b2834908be25dc21e4979813602544bc833906660e724bcc09b012a01ec40d805b0fbe0e141b0839c896f218c435886f08fe026404a864b0d3a12dc54989ff13c6217c14982a310b607e40fb81bf03b225e2549c64708fe104c04d80950f6a1edc36386bd0ec61d6c22f843d06c61ab24c4c81b0fbe15844c44a8b8ab618ba4d4c097012a0a4c152812710ad25e643d859310ed0b2654a886b10de2a4c44384830c6a25e428c84e71352218c1648857152e2a2c3db86bd0eb629d406087d910bd2a5e04c809705260c8a545c9e30d32220a164c4830c8e18d4209809b012e02540938123059202dc42d8a750eb21b1c3b1845f06c616dc54549a98906191c31a8097012a1a744d44a9590d621bc54988870906191c31a89790a32139c04b809500b6015c34585170d46218c4d4c9fd10ae049c0918293016e19344d48a7493fb0a940c2864d0a7e27f43dc4a9380b6015c28b89fb8d4219424bcc86f10d61464273805b00ae036c28b847f12f2221c35089fb0caa217c54982930c86215c06082b514ea218c3ad81850d7a1be4082497990de11fc06d84130136025c04a86350c8e25e423180b70ec62a5c363885f0eb21ed4060843d13fe215c1a0886302520b2454a4a93812e025402b87df01ca0aec06c812893f72a4c54b89fb110d2a5e06d886f082618d4323848308c61d8c3638759087a0d0454b8a9910ce0d2443b8283037e16dc42d4a99813602541d14a97813602541558a9590b616dc1d188669513025c04a807710362a2407a4a9381b621bc05b89fb110e120c4bcc4130c6a191c4bc4a9181fa1ed2547c64314812a3610382dc95170e844334a89855a04a2268c4d100b6015c2884a87869210f2542c6930cc52a0e209843c9503220c2d4859110b629fe43d8a7d8132025415c8a2a94f7218c53cc2b514bd29de15a886294eb104c2204a738d26220a538c099012a0a4c5154a6f83be163a536c1df0b1529ae1db84e4947728ec44347398aca18ba362c6c50e7129a620984f7088228543354a67830a0412532c2b910b5298e04c809503f129861608a5f8132025c352832294930b7c395c2af04fd1ade04c809514910bb602a86d50d6e1cac1764a5d855a0a0a52dc5d30cc9296617d828492e3105c20c897094af0bec33c4a558d4219d2529c17f017a0412357c7c50d5d1b761bb839c841f1b7403a420d841e083418c4a5185ea19da527c5030a652936293868894970b140fc4a378132025c51b4a49857207e2367c6cf00a9291e04c809705260c72522c87b148707645104a41882628fe06084408d5b0d041ce46ab8d5a1aaa51ec36508bd28e651c87be947716944414a39937a110251bc299146b0c8c4314a3385ca1a44333474d8f861d32518c32f07a20d82143c197050e0a0a517c42509bd28b61588a2b83b207da181c3050605288e1ed83d70ae928861588288943b0f741ae4a1b87ba0d82508ca11143622ac2d488ee943716d42d388b2943324342c8890e942328444944a17900e200c509c55b0af1284647a85af117125d628489749413) (ReplayFast.packedGroup 6 0x1cbe3ef872e806f009c01b47bb80562c7a11ac235166d01260138048808b009c0224047804e011a020c08d005e0102044c7db0111004e009808880230044044400f801e022200dc84b00351ece41b801a8f6320cc00d47af9056006a3d6c85300351eae427801a8f53211c00d479b905e006a3c2c82700351de640f801a8eeb210c00d4771907e006a3b7c82300351dae41d801a8e5f206c00d407f80fe006a03ec07d003500f601e801a807700ec00d4037806e006a040c081003500e601c801a80ab1cbc02a40078e5e001a37ac72f0de91b3639786cc8ddb1cbc37640758ef201d236ac79b0da91ae63cd86b88d6b1e6c35a46b38f661aca388c7b30e211ba63d986e88e9f1f143a747158f861c52377c7c30ddd1c263dd87088ea71f2c3d546d98f961b6239dc7cb0ee11b8e3ea86e28e3b1f543b742138e76084a0cac73b0329050e39d81428dff1cec37f471b8f0a1dd2386c7850ed518ae3d8862a8e131eb431546e38f5218aa370c7af0c550f363a983cc84271c7410946d98e36084a0cac70d0329050e384814280eb1b8c03a46d58dc201d202ac6d900a91b4e36980548d731b5402a40078d72001a35ac6b5000d1ace359800694d318ec53446bf88661afa4fec69d13f9294e14b8a52946718f45194a5b8c72296a57cc2cf163127fe1598af8932312244ff424f807a26420e7c091049d061e04781868363008c0d840e38062038a070c03101c100ce01981ce86d700d41b5434b804a0d2a4cac0251329102604984088083007c02040c5804203124c6c65b13192c7e10b8b1e966f026459b4ab1895a2ac250ec02d1439286e0168a1a881f026c2074385807a0e121c0c03d07010e0e01e8382809300dc024440d8136103206ac02901a9035e01480d681b300a406c4255813209520c7c097031d011601b8044808f00dc023418b812e062a07ac03901e90d76016835c84af026412b41c9805607220c6c0970319078e01d81e286c300b41b0435f805a0d7a0e3c02b038d071601581c4838700ac0e14145812e0512590c02916412b9e1e88ae6946300b45184b39836606ec1034b37842a095a59ac1570a2e2cce033830a8f470dfc2c747938f461e4a598c04302511c963dd87248f1f1f2c3c74b2f82ea0b5a36dc6db00e92cb610d82068daf01543bc86d69657196c594c5cd0cc92c9e27588fc8d5f1abc00347418f661d02592c2df05a91d563aa873f8f8a1cfa591c4b50cb12c86055814701b12c7e0cc81c6963b010c0904b1b833a0b5258cc043096a049a58bc65d162b13ac3314b13842e0b520a2c16d028a062a4fac9f502112c46435883305620a2c14481d51622241c35286830d0a0ffc0bb808896230ac414481d912992c3e20d88fc8bcb0bbc18e45e38bc6019c2f247458f861d12586c1d905112c2e0ef82909613019403185e6827f1f343bf84fd0cce04fc29f4a6d8ac629b2583c23d040d2c1630b86230c9a25fc4b34b038a1a142c03441ed83da0e8a580c5210a860f9c22f4aff86360a2257ec47f15052bee141827f02a6035a57cc0e90515264e4c9802d0af12bde34b8ac08f571eac3154af5836a15da579c2b90ca52bc6014802d08ad2a1e2498415150d2bbe254865095db190c32088fe95d7108c252845495d3213c044433b89be138419d83b68a9315242a5892e8db71f0c36d4ae7865e0eda572c921095e23b24bcc62b12f2117a571c029005a1162570c12315bf0d8c56f46f380ea0384370879b0de52b7e06d846495bb196c2e9866295b712bc4d24ad98c76175c1a48ad78cc6285421e475d8f761d723c4c7bb0f112b56361845e8df71eec37d4ad38d4a19523bdc4a30ef52b462ae862e959f10ac3174acd8ec621fa565c0af05ad2b262f586888f171e2c3b44ac78136025440d807b07420e8c1a683848eb7121c3ad4ac58b3e26944334ac185ca18f43334abd837e217a4d2c09b012a2692340c6a10d011e863d187a0955b01e403d855b0bf52aae211862e9513108c2394a718ab626de0df85788ebf1d7c4db826c886b005400c84348dbf1b7c03a4a6b8b3216cc3dc4a4f81b60482505ca0b099928d609582d68d630a7c35849ef854e29c442d47c98d461a12164c2c90d7a1a123c1c7850f051dee21189628ec7196c2e686628e47109431746c7931616fa35ec6c7059201e403b805900ae1a2416a82d70d7a04ec00a82068d7b135409c86bd0c5d1b1e33982c900f6016c02b85170a2a1094344862f0d7a1afe00b813914d51af603d8079131217ea164c4e700ee206c28c82c9155621bc51a88830d7e221c4f78863149e0abc556885713be122c54480db01ea1dec3be80cb0d8e1af414087630f921c8c306861308c5293e4f78a4f00ee016402b830b05ae134c09d801500f22aee02c8ab7840e0b52556c097012a0b1c2598ab69513025c04a853b0a7e101c0c2886710ae12bc1638ab6946f2afc29f49ef8d7e26a653c88868e470b7c51a8a4f1116139c55e46bf955601dc40d89a910c61afc39187d901ea02bc4b447b9945a216a391c6bf1352218c44182c9012e025406882bf025212c455646bf955621bc24489a910c6139c527888b146a18c442f8a890f6e1af43e48a370f721afc3bf87230f6a1b1c3b18aab10de191c28c807b00ee14cc29f84d31116217c4f782b310ae0b5c16f86670c42188c23180f904d9))) (q (q (ReplayFast.packedGroup 6 0x30e61fc83b6986f163c2388688986712543d54c2b8906278a601c28905220acc07a40618516078c04180f48057203c61580610056285c409800d001600243ba8c3718660ae46014c33801630cc0f14c37801600240068289057216743b74c35830a03040824c33847e25ba030c02b142e1f5c409402d847e078a015c05f005a018401585e90af930c63528c02985f274c3984c2d8cb6199a528c6a314a1293e527846484630aac141422b846208ac1884a17801a00240058a17003530ae016802b14251ea63e187a89853196c5e04c278c7613c432e8666984b1054278844083570b840d5826a98470b841364c218e2206c2602c5f718092dd632182e316e9279e4f189e70625206e172863d018213dc24b826d0e4e1c944de87cd0882188457b4569801a002c00485691035307e11e82dc8ebf0304242875f1481307634a85d70cd92f4e02e802d0052018422b8bd3084a145260dc0a10259306611d8206982f140c60ac42508b1304e2a2810b080e0102578c42315e115a6006800b001213dc2b484250f610eb619483ac942f00b401585a50b32285a5c4c68f1711304611c8254981f18d453a4c0d8a361d6a605c6a30ced30261298240980f146c5f74c058bf20222571c1d5051d15a6006800b0012139c27b8ae30f61153e4e98663136a1d4c2b4843c8a9b15342a786aa9807017c013802b180307d40fc823704ad2ffe1678654971f00a40138b8e97fb04a4092816f03192fee2098a3d157e25da5fcc47f030a29045fbc9c10a7d2fd6352868497e71b8c3e343f787ee138a5f8c029004e0624074812097df1a7c3ad4a3d8c9228f25f6c631054e278a4b2c63d12c92fae19b83f107092fa61b3836912c12f9e183830900d1266633b8675060e0c244cc47ed8cee19d42bb81570fd92eee209848517752f9616b821905b92f8e0df857682ff0ba40bf831897c3153c12c875297bf0abc1444bdd84da26e42204bdb8a5e2f662fb868882d705ac4af4bd783b20ae40fa40b98172096c1364bd58022004c01c4bd3805200b422d44a18942123c48a4bd1882a13325e7c0a901a925fe24c80c10d6225fc1364bcd89062de25e5c5a511652ede37f876c8877104c05d843b176d2f2620987168c5726f43154bc7868202dc22149dd8bbe27725e2c42308a92f0e01a803108c92f062a88752977f156c5024bbd853a0a544724bbb8182110a5dcc6c30eba2de407c8a74976f038423143178542061418b4bb5865e0f441af4bb3956615125d8c6c50f0d2ebe2ab86b2975b108c251845092bb25741364bab88fa195a5d4c35908ad2e9e20e845e9687024c5a14ba5895a195a5d1c0db16f12e86209845e973f12d432b4aaf81da12b455749638952258a385c4af17191b56219862e830f061c36a870a878f150c1e3853e973b07842c74b9b828e02ac06a485f90be003c00980110f092c9e27b8b269733156c50f4b9786b2108c22b4b9585662d825c9c0110f55107e24f86b0813f1f443c1853e803f027c20f84628003008400f8001020d2e461ac857c971f03b40924b8d86b21142052c41f014a118a5c5c35308a1106620c80bb08812e2624a871892e319e433b85e112e9105e4b88a3f082e10643574b87868215e25c2c55b16b20df44c94b8389560ddc23b4b8183be0dfc2e34b7f882e0d1421e4ab190ae2ac44374b7d896a19425bdc4a907452de6209846296ef104c3844b75818609b22e3c013001e00ea1e1c5bf0786171a5b9c55b0aed2dc61fb8ae6947328e4326497189f213d436841a7834e06ac4b849bb818226ec51f4b6f880e127429d4a3f892e28fa5b6c8791082083a5b5c18502110e2e1c583890a752da621184a716cf03b423a44218aae10843a94b65853a19325b1c5790aea08940e14b6181da0a2a5afc24d0fa9008e010802304dd1c5e38b87b496bb11fc24388e88dd31ba43824b5b87fa0e025acc55b0b0d2d5e2138353067d2d562ad85748fcb12cc3f24b5389662d4a439c093011e150a3b5c90d0a3624622aac8730026003c008876a800f0d2c003874286570cac1f38441087a02ec1c483c50aa92d4e16686548e8b0aec329455586961cf43a286ab0aaa0daa5a8c8c70a3623125a7c75d0ee52d3620d846296972d2c1518299114d2d2e454829d117d2d262758920968f14bc298801287e70fcc1fd83a0968b22a42d488e296871014201820e968305d409d4b3f86b615ea59ec23d047e068a59dc1dd0b1d2cde01e803908ed2c7e450889d0b36224a207c3f3081d2c660c2854094d30fec1c24a5b8cba196c48e485389d62472427c5ed0b7920de41b89370ba624a2425c02b00520a0a423c17701e9210e24d849f1125208e1a6839a902f208c40b483f8ac2161a41dc5a90b6624aa024c095009120de2e685d7124d20ce24f889a905f115c0aa8450905710a4317482781e20a2a411c489093e225a40fc4890f65206e275876a902f245424588a29017231424488d08fff00f401d858e8f9706643e547eb85060a0411181c48fbf0a540d6826a8fb712bc32b47d5830a0a8418c47cb842e070a3e2c47f14d11f0e32d8a5a8037203c00d47b38ff61eca3d8c7f70f611ebe3f787ae8f5b205c3d647ab90261eaa3d4c80b0f511e6e3f9879a8f0b1fac3c247798fc61de23bac8070ee91dc640187708edf1f9c3b7476b8ffe1daa044c7df0111) (ReplayFast.packedGroup 6 0x289e16486a3144d31de134810498eb0bec33e4c3b90de104c1b1807900ee01ec437838508be0cdc19a8c3a950310bc216872e94772a0451d4c738f6a03f43178c718846201c4374c6f8d4619e2636c099012e0ac418e45e585521792390c72104d531ae00b80d4986b036c0768c3510ad31a614b856898cf10942aa4c658c5e318e21984310e5d318604c809503f2065c0fb47b9813202542cf85b70f7113fe31d82e909fe199a094c097012a015c09481270152036262fc2bb0cad317640c808b0fba203e123880e98b7067416e4a6b81320254535497b886625ea62cc4330862035c3978c5783720a124f7c9e313de166443d4c55868215d24e7c6630682273a629c9890c5d31461268318989f09d42bc8993189b0cc43174a29850602a43d4497f853e25fc0608a2898970ce41c146018c020c52539c339070926264c48a729893026c04a8359073926262ad887b1312221c623c5991105311609c82da958b2b1443d4c4381ca0482556c85b153306fc0fc4a7390ee220c4c485a5110d2626316807700f6016c1648989150221dc2ae855f076e1cbc54c8867095229cc619853294e72a0443b855b10fe2a64433809b012a157403d898909520e141ce8883155a0d0443782c90c5a1c2c435841300b60edc23e8a7300f201dc26e85550cbe13a456b868111152b5e2e6863b15ad30ee28c851b18752a664418a8110ee156c2cd887a94cb0b7c0b14989859218b404d8099012a016402d8a9910d6114422a83331106299443b835f1886158c4c480cb0742071c2c181f30b52216a621ca6510ee220c2c8887a9533220c53288771532169c4334c4189ee1d8a54cc05b086e299454c833306c130ee26e855494cb29944414c338272138a532c6570ab621ec2ce8a6498631a844454c1d86660d7a190c099012e0c82539c05900b61a2c539888b059219d460e85e687db0ccc1f64c1d955a1a0a4d4c9a910c5304604c809503b20adc0fb4c058c5e10a43974bf181a211525f5c1d303e5179604c80970bc92f9e5f3814712d12f9e1548280974f0a0c13f8153174d2f5617b82f900d12f4e2af828304fe15dc2bc815307be2e9e1138068971f0b141638044951f12145474b8185aa0b740a48b40966f108c59b45298abe15ea09ac4330a5204d426f4b37894a1142581c2fd0ced2bee3518af18bf21a0a54bc6a513b5285e068828093bb16242c3837103be00f21fbc42507ee28ba4ccc47f0c86030c4ba89c114e9261e058884692eb060c27c853e92e30e8c5f5839e9097054c06a481f8bda2332409c685108e0a42407c24b041d0c9e1938ba6900f01e403b807b0822109422f851b0aa900260048998900700245f347ff80122f523fdc00913b91fb600487ec8fef00244b847f380122e022e3c0090b8d01fe004807e80fb002403e4039801200e2040c009010100ee004803a8fdf002459b403d801200f23f3c0090ffd1f8e0048b028f53002457d430380120c0a353c00912e9105e004898680d3002403440278182061401386a70216105c36580408cb30ac454b43ed87be0d7a1f4c4b101a9062e0a8818a82d70fa40b5432385ca19b2044c46507da118a015c009007600e4148402783520964137400d8d161a0a005c68b15e500264078027001a002c00486990d261a7c40987ad0f5e0ad40444027805600340058009004e30cc013802b001a002c004849708fe1f8c3d982bb0645009e015800d001600243d8847d001a002c0048af1103e1fec32c80271025196623e800d0016002440f86591025009e23e848b0fc60aec01347858b4a006a3b7c17301e901762d287aa80570174407802b0b52200a02ec7e7001a002c004805d0572285c3d546a785c206bc0b145258836146c22f40df81be14945bc42eb8a321a220b7cb0705a902f6079829080bf0bac05e816280bb05bc006800b00121dbc3c2805d0d4a0a2c004805f0d4d1e160158803001a00240058b0d0eea164400d40898f9202240bb828a81131f2435182890d0608fc044476f8ede204c0b787798d4a194a3b7c7f3005616ac401429b8dfa11920b7c0090016003402e800b0012003442587850056200c0b787f70c7e1fbc14d87e30646009c25a87fb0fe60d243b787ad05ca13dc57e875d0f9a3074407429b80160024006884b0f0a00ac401816f0fee18fc3f7829b01ee03040c2828b01b6041437c89b50ad21eb435086a70caa1a1423684b88ad313dc2b446a78caa12a442386848ad3206c3148a3e82df0034004800b0d4e05bc3bc884b0f0a1fbc2b487ad0edf1a8432945698056200c006800b00121984172856917a612bc3f987a9030a1f443c18545080e203a353c00d0012002c02ec7ab0056200c2c985ad1876201a014c41b0a36118a013c05d0052009c5fe465993561a9c5e9416f80ba00a401387e5096604a4092816f17a61a9c0c64323895a2e3a14dc00b00120034149876f1026212c3c28c310f5e1a9414583230ef20a6c3f38c4102ee1a12191c293001600340048c310f5e0a243528bf118821a0c0058c050059017e14586a500be1964089868318220c8a620c293001600340048c310f5e0a2435281d50d0a1a0c044c3ff011130c60058009001a0a4c4258785052a1f9c6188652987f13dc541476f8056200c2c98807052600340058009161a16b43b74c3d8826119261dcb0d0fcd)) (q (ReplayFast.packedGroup 6 0x21dc2bc862f131201ec214842707021cbc0cb858a8f731f2c16a472b8b36220a335c07900ee01ec33546e9931229da335c51b0cd61552372ca2710c51b7658286668cd7262463242498bca218a122c01501a908b6514828a82d708b4435863b09ee19ac122886f02d6221c347888304921f345664249947621dc3ae8afd0b320d042d9887b14e2216a0b5c66b14c205aa122c249110e19ac0b582c10dca28ec43b866b131206e4122424982d629ac441416b8cd608b4435863b09ee28ec43b809b012a218c34b87b9100e1f343ae89eb02d6221c24a8b891856186c322886f087a21ec1a08a7110b616dc36e886682d7201c3e986c50fa21e0c3e3871d0f9a1d743dc88630d2e19ac12e822d10d618ec27b8a3b10ee262403c807700f605ac0dc824910de104c23f84410c5e318c2aa865d0a3625d429f8bd1030a05f405080c50dd204b2124c989048b2a04317416b883e216c431886b1312206404587dd0e560b7c3178411145a0a0c1638857092e06143ea8441087a151429f8313048a092405f83c50da205aa516c41110d6015c05b8277015a110406b8493173e219a403c7b910c61a5c335822d10d618ec27b8057147621dc4c4807900ee01ec3318b170cda185c310855505be28b44038887058e3164317480785be1a5c31d84f7147621dc4c48495147202dc4038284945b28ec43b898914591ee643186970cd608b4435863b09ee28ec43b898900f201dc03d82930f722c5c336855505be28b613f8807837231923dcc29310c628ec43b8099012a1ee444382a315591ee63e887830f9a1d741498863147621dc4c4807900ee01ec20f885b0542215c558847f14ea02dc5cf828310ce06e43178c630aaa146c4bb88828cd708b4435863b09ee025c04a807900ee01ec42f866b0526201c3dc8a2d10c60a54190829710b61f3442b8ab114fa1d743618129096a104c23f8a7510f6219c05b8365149d28b653c87b9900e0a4c03d807900ee217c116886b0c7613dc04d8097012a221c24a829f0532215c4318129145a1f343ae86c30f72219c255886f0826303c57e80b70682048456f839c945b0a64431868f045a21ac31d84f70cda0b7c523480780f601e403b885f013202544038887053a0a64322885b145a218a403c07b00f201dc42f822d100e215c14b8a7a900f0a4c03d807900ee217c525812910c612b414a886f10b6192453f466b80f601e403b885f045a21ac31d84f7100e221c5318a410c2e186c30e8a3f10ae19ac3e687251496218c172826b034a297c15d812894bf186c51d8877131211f45c3843c94970b3452f466b845a21ac31d84f70642198c33588630d1631e2520c807110e298c116886b1482125c23f8a4a94c701ec03c807710be08b4435863b09ee1d743e6832114f52906403888700f601e403b885f045a21ac31d84f7131229043e6832110c61a943178a9508220b3451f88569483201c443807b00f201dc42f822d10d618ec27b89890d86298c4378a4114ea2bf442b80b706822ae4317866100b2015c63182bb14f20c2c58d8288957321bc51d88771312025c04a807900ee01ec2aa802901b604841678b63086a18ba531c07b00f201dc42f822d10d618ec27b898914c628fc53bc4110c5d298e22e8a4b900e2ac44434807845a21ac24a868f00f601e403b885f0c7613dc51d8877131229dc33187cd0eba27ac38c8c2b0c3619144378a3f087a21ec42b8341182203b45858b6286431a5c191422d94ee08b2165c35308b108b651d88770642221c1648a4b15722bac4378beb10f6192456d886706ca314c51d887715b6219c6028857093a01ec03c8077083e217c11684270852201c397876518c2274c1658af710c5292e19088871572301420f898900ae20ac06a441f947621dc04c809514950c8603b807900f618c43478beb10f619141908857093e107c42f86b10f6e274c58b8c7a86432ae415b8a3b10ee0c8455c8a63036a1cbc0638097012a310a531cab9056e298c55c4abd81a226de1618282883f28ec43b841f17d62b1235ec2ab04fd107e4c4841f088f111c317441f947621dc55c81bf131215e2190cab9147621dc4c48057002e0d4c21383210592114422c84a7136e0352190ca3b10ee0d4c55c8989136e28ec43b8353084e0c8422c8451002e2fac43d805701aa12c45614321947621dc1a98beb10f6191455c898917da15e456384b110ae2af434783210f9a27ac20f432189ce1a3c31883230cda218c16f86bd06412fb65f58ac310f52fae4c48beb084e18ba5f5cbed157207645f5872f10ce262403d85890b160e0444182c91912322e2d888869913322433f8aa497d728ec43b8099012a06d45f54a4b837e292a644caeb0152265a602c4b3190d2fb655c8a3b10ee26241ac8c490af20dc40da8c04957328ec43b898910b6322443d8c8b110e1a3c2db8867157231241bb847d09620d8c43788570c8e2fb43da80fd100e18ba645c85b147621dc56d88670b6a220a644ca3b10ee16842d1888715b6219a5a9c6a516a5321e1678656990b0b1c32b4c83859e194a640c489005107160cc81c498ff191c5b0886e978b11f424a8489059221ac43780d1178926be21589ae98fb07441444c678846314a116c07900ee01ec27b84eb18ce21aa0e7c313063208b40e74c7b8aaa10946294c7985be0c8207fc6a301fd) (ReplayFast.packedGroup 6 0x58c05b80c110ae0834437809b04c2048415b81e684c3262403c807700f6036c08c80290aaa0a24317819718c5026e22388670136025c04a8ae10741083602b807b00f201dc124885f088e219c04b8095186a12ac09141a79106015c03d807900ee092442f86370116111c4338989013209ac4fb87b71322166443785b310f6255c42d409985be016404c807905be2aea04cc19905a9016603d807900ee092442f808b0132025402c843b1106069c4b382df05aa081c0ce81f303cf16cc42d41a780f601e403b824910be015c10687c10d8a1efc3c187b501fa1edc4da8a3b10ee26242bc88830682125434e86370c521874221843d0182030c13184e909ea1554567886f0c5e318c21c89e7083e148c0b48bcc8117015c03d807900ee092442f844710ce28ec43b8989034a15e41a08359110621ac34f86430876079c314861d04ca09840d38887092a022c27c8a38834f01ec03c80770492217c32180570d3e15a435b885710b6125c12681a7087f1cc43ea443b80f601e403b824910be28ec43b844710ce26242bc835910d6190c1a0872713ee26f43db820d110e15a442b8497018229dc221420d80f601e403b824910be28ec43b844710ce26242bc835910d6190c02b88830d3e12544c8820d0c99079e51d8877088e219c4c481a50af20d64435834100ae01ec03c80770492217c5ba81e7110e022c323820d944e21ba0f3c07b00f201dc124885f00ae190c0d285690d6e215c42d8497030a03040d386f903ce042a045c07b00f201dc124885f147621dc2238867131206942bc835910d6190c02b88830d3e0d0424a864d0f6e26d42f2807b00f201dc124885f147621dc2238867131206942bc835910d6190c02b88830d3e125432687b7136a0d042748555159e21bc209844304ce262451d8877034a15e41a0807b00f201dc124885f088e219c1ac886b0c86015c441869f092a19343db89b512fe13a42aa84f50f6a1f0436280fd01161f743178c63032210e410683190da609346104439832210e403d807900ee092442f80bb00ae20643ee817d0a6e117c21d83630de229b4357836710f5107e02b8b0118ba0c620b5c6ff0ec1016e0b585c9083e21ac4c48a3b10ee15dc0d2805b10ae13dc03d807900ee092442f863d00ae1a5c2b48887053210fc24a885b0e5630443e6887b13d6191438c4569888e219c094c2bb173d016e02b807b00f201dc124885f05ca18f414b80c102c626e42b440579352218c03d807900ee092442f844710ce28ec43b898900b2016c31b805710d60d644d28c4918ce12c420f857908fa0d8c4378857034a191c14f88830bd21a644f782c90f6e1ed44fb80fd18e2116435180b714ca19e202bc8630cd6216c02b86591115015e24a84f70dca1edc4e9805700f601e403b824910be1a3c31b8099012a0ac463681f905be069436e405789ee01ec03c80770492217c34786e50f6e274c3da80fd136a016c02b84370cc2145c24a844710ce18dc04d8099012a0a4c14f8a4703ee215c16f81d9025231fc33384ab0c4230ec356843c8dcb125404c80950dca0a4c0fb81d9188e21ea372c68f0e321914522466b8dca222c21fc16b0b92107c43584f7092a1a3c03d807900ee092442f81e50c6e28ec43b898900b215dc2ba81c30682065c21f87b7136a179653b843c887f01ec03c80770492217c14e863716ca278c322886f105621ea20fc44710ce28ec43b8989143d09be1ac8458834f27dc4da807b00f201dc124885f1032022c3ee8443087e18a427a84f9034e09ba124c249083e221c335885b0bca0a8c431466b84920a4c51d88770132025454c441f888e219c1248293083e216c5cf865310ae0a843528862849319ac124482b888e219c4c489a0900f0b7c397c0b7050119ae335847d0e5e1114443472f893e2f1442b466b8cd628ec43b844710ce0d644c4862f1056109c39786e9837215e2335c87f110e21ac31a869d147621dc4c4807900ee01ec335886f0dd22b3c2aa84e9144e19343db89b5087a0d042bc81bf100d289e22388671312191443d83770c5e29b4540466b90fe221c33582ab100f216c2d988828cd721ac44386350d3a278c3db89b50f6a03f42098647088e219c51d88770136025c04a8807144e06e4335845f179a0d8c06d839d178e0482513ca3b10ee26242bc8bc70505201e443886b0c6a1a744f187bf0f0628ec43b88570f520614403487f947621dc223886715b60abc435865315422e7c345886f10ae06143d488070efe1d746188a3b10ee26240b5863b09ee172462a8afc8f5300540dc87a8900f262403c807700f619ac29f84e918ca1552234c33108460d72223c87f1106111c403888b19160b2452a44479106322c02c805b0bd21a8423489890ca2111c23483871312016c626835c900f17340b5472b85320b945828a3288d3220c6458989147621dc2ba805900b617a4395886f00f201ec40385fb13121a84340865108d218ba403c72b10de201c53e805900b6262451d88770aea17a42bc8b63032e162c350862f08d61942403ca3b10ee220c53885b510b51d9e2568c848e570e1c51d88771312016402d845d0e5621ec2ba85e9144e28a435088070ca21d9c25c4a29870e1174395887b131228ec43b8579144e28a453e8b629453262403d8019032e0e042c54a279916220a403c9891476)))) (q (q (ReplayFast.packedGroup 6 0x3cc14582ab052214c4344818b15bf14c4079808316161614546847b085e01f23d1c6470c8a243c2db88af0c8e2b7a2dbc2ab161909560ef8563002217dc3d141458026003c00887b281ff051412a8645052216dc07f81e100b617dc00645b7828a0a2c15582910fb2095432286470b6e14645ad889d121e237c297852700b6246c11d8185093e191459c82d496b7078402d852f16af22bc56fc5b3122516de0a2828b05560a443ec85b703c22f6402d45b78c9626840c5c689047e078c0ce8aa6828b0954322864b0b6e2b7c0a2818b055622d42d989309673183430b82df05f624d451dc4eb1569062e0788289031614bc293881b04760b7451d82d483170a243428689047e1aa455382fb04fe066459c81e2828b0aa44b482ef0512051416a8b1b063a08ec10a820681ff1a3c34e893511be0aa418080ff0d46062c18f4b478b6622d259fc60906312cf6335868896770ff4344425783ee07d410e8256960b0aac3724adf8b6e03c45668adf15c230da580c60d0c2e2ba6593866695c3158c2b0803895bf16dc07881e117b61ffa2dbc6450c8e243c56685b711d629dc486855b0b12078403c4add89c62b9c22c45b78b5616dc48688af0ab60aac4f14adb83720a0a56bc1e105112b362fb85f910352a36527842d08f509563228647055a0a241458b6101d2039448781e103be016c2fb86890a56095417b82f902762a3212ac2d505ae04ec0318206846f08dc12a4acb82960b5a563c4f1099d2b1615d82b900892b0e2528a88957712bc55cc2b90cad2ac614481d1007529e62c48b5b0b150c265588307061229e2558caad0ff61122556c0d305092a6e0db857695330bcc1788068952b16cc45744498c5a15ec1ad8449150b19f4540c2ff05fa01a253fc6790cea29f617f87fa94f70e9c1074a798c5a01a43fd8b3e94ef16944894a6b884629dc535890e94ef108c21484270f6618b42cf85a10b2623ac457890d13e306d44f84a6b884610a421387b30c5a2c2c0ef8a6d0b1229ac1c0824f122605cc2d282dd121a06644f84a6b8c5a299e2fb868907f6163a4b5c96b00d1299631c863d1191298e3418685047a0ffc0074a6194c222cc2d0892494c3164c2d688b480af015c5c74a5f80ae2e9a52ac05717a5002602b80089007015c40147ff80ae1ffa3fdc0570ff51fb602b87ec8fef015c3fb47f380ae1fca008c0570021003e02b800e8027015c0094a4f80ae2d1a3f1c0570fc50c0e02b83028d4f015c353424f80ae093a20bc057082d011602b8044808f015c023406980ae01a2525c3750b19291e02b805b001e004c008803d0b19134615b84d08a0b015c282850100d1291620d851b1479290621184a708ad1f7e30e860d0fbd28fe16e8a3b829204ea51cc2b716c128ce2b185610f5528b62ae855f0f5528a602b80131725289e02b852b0a5a2ba2504c057141214c4297800e9413015c298852f00222d1c3d549ef80ae1f8c2f449e78c5a0f7c1f0845893c7015c0df8be30af20f7c5d349bd80ae2f524ddc4f7059126e602b839d073212d402249a98d522696341866b05212686354868493131a3c349893c8d231a3434888e292ff0b5411e868892af121c51e488b80ae0d645c685750af220bc1f0822500d1221e0788290910706d459e487f802e03d243dc5f90d1121de1b9847290df010c25d4167899e13240b38c1a90d7146406d846d16f22312433c1e10b1107260cb8c090391218e11182d490bf0ad4144485b88fe146c29d485788262fcc331482b80c6145a40fc5950b2223d240dc057001e1ffa40cc9010fcf232c46f851311391f76467881f11951ebe2cb859111710e561c9839507c51eb61e983b68edf081416a43ef879e139426e814b07b2145a1e7c3ef079e10323afca3109ca13740a583dd0a2d1cae24b818517ee1062372c1d505111b76060829714cd063e0c6818f029a010c09246b782a60c2a357c2b905ba06740f146ad80ae0044009800f0f590d861cf83a107ae0d82335c23f00b7015c02d465980ae14c45a38011001e00aa312cb2715090cae312832a8a27190c634450f8a1e0194289432b8c220caa2a7c63f0a9d188632d8ad68bcb190c5fc45c7806a2fa22b4c4851771155632189ba8a6f18d451c44478c861d7a0c3c08f030d10fe5df8b84887720145b643218c7a0c8221cc6431535108614b881a864718f419140df890a037a0d5c2950355107e3208be08833190c51f43ed8cbe1082164c63915b909ae31d8c2484c318d461542498c8e2f32106c6430831079e2b18b3a834f0ac457141218aba2d5a04dc56d07d902661cf83f10745025e02b8011001e004c3ba409580ae004400780130f5d01e65048078811702bc3b7407b85ae0a440b98acb01e901e602b800f002600443f3407791760764499405b8022171a02cc1c30af5015e02b807b00f201dc124885f00b20a6414b88870ad2215a02cc059110e016c44586a100ae28ec43b805b1116016444388830d3e01ec03c80770492217c223886715b621ac2b4885701820b2404586530cf20ae416f885b02c609344fb843e80b3015c03d807900ee092442f844710ce28ec43b898900b221ac4d28c4918ce11f41b1886f0c8e31cc4c8405980ae1a7403d807900ee092442f86370116025c04a849500b2069c314861d0c9a1edc3da87bf13ee03f44f988830132) (q (ReplayFast.packedGroup 6 0x30864de8284983718dc31988c8865f25ec19784dc982710cc6194c119822242432188d2982318f431d88c28fc318d43188908800300043f04c0f91aa237c604c59b11c5049e09388ce865f2b9c197808097f32994496864111a52fde196838097e71a4c34b88e297db0b0c1404beb886210cc0404be98c7e18d44954be1927e1a7c4734a89928626244838941122a104c5444bd5886210cc03f4665906e19925e9c75d0a252f3646e82e511912f165e28bc78c6218f44684bc5928218dc4694bb991f2167c49a4b95849a23725c4c837171224b25c7c20503452e2649d85cb127d2e1e318863b120d2a5654a892d0c7e24225c0c94b11ee121c48a41279196166c46040d9824a049c0a680d8967b00fc59e891496cb2414209891296b710ac2394b3d807e19244994b3b89ee23fa597c6310c6624b215fc2bf142d2b76162827e959f24c41b288f48a931524493855112492a2649e89391512241a54ac6390c7623fa546ca8d08fe122c44a4a8d91f6125c44b4a8989ee188253bc0e311a126264c4893f0d322502527ca6b171929060a982da935b05cc16e42bd807e12544d6427d837e0af413e4a3b8c5a156c23b847507f6312a1fbc42507ee2b9c2714a358a0610943fb86750ff605240a983f715b926be541843d082a242a4cec41b0a36122422f49678ab621de0da89928f670d04538472d94d6129c5f8471f88e611d41bf80eb10350c36396830c8ddf034452046478ab61622322ca310739186e3bd89a70a6214bc40d45858b5a2432276c0e505a103fe51a84cc807f03fc3238913007e2a5225fc55b11150f1e0ba82dd165e086610c820681ff03fc1c9c1ef06f314bc11c867f0cb20c960f082910f4611c40f342398d0607bc29785f90cb107be0f7818b0d12161444341ef8d1221ec5b68b0b16ea2a340e7c03b052103fe32280ff1261066e168828a81ff191401f8b4680a3014433c83050ff502762748418812f08ec148403f8c8a191c04e81ef121e2404535803f01fe14c42978527012e1ecc3ba862f03422e0207fc03f0c8e191404e81ef120229ac48780ff16d2073c47884a3028a11cc23a80f301e2025c59e87750c5e1a2406a819b0472090e1c981f2839f19140f785b1126105162518876807f19140f78647121e00fc46f8145149e06be0ea8a20828b19140f78647121e02744808145035d00fe32281ef0c8e243c04e890106f2051425f803f035f2a2425181a9926202e62d888f0807f191404e81ef1202051400b864714d6243c07f88cb0a62149c52781d5007e1b045cd813b0c5e14341998458807f191444e81850d3a127c14f8647121e187405c877f0f0e1bec39286c512ce0c640d2824303e600fc023810901b6267205cc6450c8e243c293891b0a32061434e849f053e29ac0f2861d0c1a0f1c29f854309ce13b405c81a913ee09b44b380b7035e186c22c41a98e620c64125893081730a7c3228879100a1b3c36b871f017227dc39883190c12073a05cc29f064a191c53586451082201430e860d04da02e44b380b70d5611640d4861b86a6249225fc30f03de1914323890f013a24041bc889d01fe232c325860d0c2e24d434782e513421464293891b093e061451d41458c8a07bc323809d12020ce40a240d588ae20bc06a437981da2da415b8ae3149d0ac622c811108a1095615b8b6483df191c12a81ef0ab624343238a7683df027412a864711f60516535862e826b158c317409d8c8e03fc04e88c50c8a232c5c780e3918216c4467409d813a0a4c586809d053e0a643228647121e237c5ca889c813b19143238145121e027406d80ed01e6227424c813501c624d4498868d01821264322861b0c1a13dc220875d0f9a1d8c49741358182187430d860d0a5e149c04b891b03aa13a422085550ec2069437f86dd020e237c01f82b104a607ba071c6450c8e243c076889d01b619143e488df01821264323890f0c3a186c30686dd0df226d44fb8419088609b421c84e906820b7c0d28947123625fc16a857d159e0684596409d8c8e19140a2890f013a038c00b87b3026a062c2988b5a826b0e0c2978b3a81c719140a2809d0c8e243c21b864b01c614c409a8775085a11d451c84be826b074405e40e38c8a051407186470c8a05144878135034f0754148413580260de4546409d8c8a05140d3809d01c71dd40e88290813b191c3228145121e1ecc4d786470c8a0514487815b013a079430d8a39104e2274158849911be1a740c2893101c6139c27481351235038e06084190ec226d437f877d020a304c07186ef0d9126be007837316b51ece0ea8886834f191c322890f0c3610b41b7847708f62a344d784ab0a32069c48d889d11be13a434e872a828b0764148864717122e3c0ec8a4b177217e40a280db01d203bc44b8ae10b160dc43d98a2111b2030424c86470c36183436e8a770df224344da81b5170e110a5dcc1d91712191c5c785890ab62e9e53b890c972703bc1484a4b8bee292a5c7c1d906ee29b43d14b898c8e095447585b112252e161fd868896cb03a4147425596ca076405e82550bf2158c2c7829108e221ea5bac37d00792db60798acc96cb07643d14b5b831614bc00747a3817a0a444438acd15c21e8c01c49558ab6255259cc7bf0f06150a3d1c37d0b1d062e078842f08f503fe07f87a301e61f64298864b1342) (ReplayFast.packedGroup 6 0x240a68dcbeb12051fde35087f719b333645404c8788fa321c5464bb78a5a1a122e3c47f0dba2edc5bc45978b8e165c49289290cda345e2ce88b28b2f165c2e34d1595261b5259dc75d0df61c9401345978b2e164433689bb8b5222d2336c6a115e5165e350893115e6165c45c45c78b8e23244658591119d171e2e38935125a164449f45c797c218fc2608d170cda243446e8b3b1252104c23f82e5106e249c191865b0c421f343e28929124e196c5f587cf0fa21e4c3c18d010d86249432488751002152468a870900e6148412c85c68cdb18fc68b8be11376243c46f8a4d12620b942eb866d0f9a1d7461f87e7069204a447849bb8b222f8448988e31a361f344dd89369a371d7461f851306923466450812911e9345e48088ff0b2224122e3c64908be007c2e34d159252249c41b859b1a27265442746af85161abc14849cf89ee26d44e989cf187d34462ce88bc95c70adc5714d0f856a016a686c00f002600443cd4d0b8bda240a684c3db0819107620e836712f11c4634b88d684e31e4c370426d8c861b3c36986ab0e2202ec1368271052a06c227cc643018613e42204cc581861102013c643004d07260e481c697d71a545f54c3f88fe30fa5ddc64317752b1e20a8ac697cf0be45f34027852e009a179c2f31971215e31d8856997b1094662432b806a0caa657c037197907263dd81c897f7124c5fd4c518a0632ba5f5c65b18a10c962fc8324878f020c1e3486b88fa21aa32cc52f0cb1266627c89988a6f00fc29b436d97d60db2177c06705dd30fe31d8c3e92cf00644b34ac78cba2b1a36ec4970db9216e274885a93fb00fc4fe4d07855a2d820c5c62d0315267601f899c857b18d415e4d05882a0272537c56314dd051621181448e5b117439649ef87c227ba441c55f110529162438a448fe707843f946b1807e1ac238cc03f0e31193601f864c99ab157c66a4cb58a0632d262ac69d18a90a3e325828e875b0f041d6498788de261a681c08f01220c62680c52319ff05f429f4cfd87aa179a656c4a908ea32b42394cfb8b4e2352674cce9119d33de67b8cf98b46166c45c4cf791ea16744554cf587aa15d252ac1b914a933ce0dc899299e30b1c5cf4cef859e2e7a676c36308020e62675c2650881035e055814701ad3386670893099d31a7c45f4ce7921a16a44574ce5919216a44534ce391d2190c460462b8c5610f2670c9290b2a23d2569c2c115a532f601e80811979337e04181e317bd33762cd88e89987003c6614cdb832e00ea66cc5df0a0e19d2343cccb0d0d335e074829090af13dc42b4b77967a2ddc48a4cd58bc206dc2bd4cd3830a227a118c1bf0461334648785ed122532be6578cb4999f0ab407a4ccd87fa0fe419f80809997021404185fa909f15444274cc98bf61a22663c07d193310cc64c4cc58382141464a43d387a61392661c01100261dc264dc06319351a1e296868694af140c52b46cd8d9a1d0a660c49f111d32fe46f8299119532f6206839a9977122448742f785ee1412558c43108662ac25f8c4b117e132e609882d6996f080416a4cb5884a1142629c093011e151217bc2f718a532ce04083b6945f04dc5f28a2e9963200c33e41c5842e0712657cc1509622e6a656c0f106de00f2655c0cb1829254e25889529953039401c4ca788fa250c40b8953884a254a64dc42501a6326a652ca9905ad28be2828a2e9947018c5f282f7027230c264fcc9f11f132861db8c12993f13dc4744c9d826e004264dc50508b1326609c897b17ca0b5c272850502ae0f4c28b4c97884a141422c83e908a10db61b6808083470bc458d81a29453003c514486390c6070a64ac45108b2034425e418b831632521dac3b5002520ae033882a98f3125463c4c9588f6324e2ae855f007132462188013026e1392647c8e505ca234226ac4d517c9323620388e899171a7c4704c89927e18e44944aed95320b6231fcaed118618fc4644c558d32238a4c1c2fd13052fa65f48c55120d32162698be50a0931fe10182dc98f70b0413f4c79893623a2639c693003526ae35289aa8edf1dbc0084b8f826e0b72594c563171e077400841a38406068a363c65b0b9a1b1c5944baf975e1b7a638c4a1120931461728b28962724dc4708c51116d0bbe4de8b1318410afe17782be98db24c4480892f092218825c7cb8f002131a662c828a97c32fcc5f04b5d96ba23ac24988fa949b124448044a189ee24fa248c4f712690e0e5ad8a4d07fa0e0a246c0e91035043e144810f05210a3e24684a1092223aa02dc05b10360a3a633c0af007131960ac806898c719ac1474c6189be138c2958ae68fd322544568b5f11ad126624c8915120e12144514499893223ec24888948047008c3f441db83b60a424abc90111f6255c4744c5d95222de25c3cb870fc225025cacb9511653166054803898ab18cc47f4c53837609fa624c3f915cd311e495864111a1310e23b80a90fdd13b6148828909da00e251ec917126a28f447c448d912e123444947ff801e1ffc02d82909877228c24b8906986f2ed41af83dd09b92d6e2938b5a986b23ac487859b122530ce4678763119930c6142827f055a035a0aac15502ae0a12615c6370c6a230a24cc4990906225a34dc93d0d3e2392348c69b0d2224f434a88e48d37239c4a0869b127d30962448916965f2cbc49586391281))) (q (q (ReplayFast.packedGroup 6 0xdec43d801286f717dc1bd85868a2f145c59a8ca086c3156c316837709520d8423b8657162704540224add84761ef256ac08300150ece26d83b315d92b3e1fd83ff0b0d20ae4898b6508bd002e00582dc8c13182449646bf968a23721e9c13907a625ea19dcb350676145e0328b328a0f20ac28b820702ae311216dc4e10a0e1a9c540820305b50f4e1e986be956300ec01e858a8f5b004c00887ac83bb16240ee819d171e291a197c97b09ba0cbc01e8037151f0f3c1ce4a4d85722c324f0c58b0cd6161a3dcc7b914fa15d24ecc9d902621fec2ba867d06ae2a024ecc4e106760f4467a49c987f226042728139108a33324ddc08b051525b615c86e492bb26f44b685e890d715442df485f8aba157c03f48458aba157c040481f95ea0db2402c2ef09f50db61b6834f01011ee63dc857890030a443fbc08b05b91fd665b80688ebf00645b143678c5e073c2ae813918260edc5f2836687df08942ba83d500d1073e4c0862f0aba324c0e742258af208942ba436780ca0c2a002c0050856149c1b384a916b60dbc34286a107de32643d689810ebe1fd2088c11112511fd625484a1157201145bd436786ce001421589810fee149c3178c990316157401e420f9012211443e820e8fcf200441e8875041d1ec61f085e88f5b00f401c847a8f1715742af87b08e2b03cc40d46f38de623a424b88928de7124c24e889487af0b3c5d243a187420e7c1eb840c8d9b33dc49886cb916a1b262da88f08d0f13943d684de8c1324fc300c5a91179009e24b802686c30e7c19983608bff23cc2d788b68bfb26ec49845978cfa0f8c540458191c633ec46e450987662a021a8c5750cfa0d4454044fd8a121a9c3fd81bd0aed13ee113830a89f303b44ec44a185762d82231c95d0ccd0a6e5db87fe800b001435286870d0a1a0c295866b10bd0a1e0df8adc845b23846698b128223345c4924005800a0abc14489df0536065c143811104590a6e00289df055e0a24231829b0fd6078c054808301ea0446088865688c700141628c7d000a0a6c5828463040e085c651446393be0b740458cef06cf33841b385a70863207c4784367924a166c47743478a5a331a177c06500c617a214dc005055e0a244ef829b0aba157c6498c5902720bbc60c82dc853700141578a5505350c8e4808cdd12090c864de8cb900d10a6e157862f0daa0a2c218803882d30b144f140058b2e001447d88d9118a1fdc48b89110c86244c61a8beb02521f345e98896800b165c27d800511be232c32187f7126a293434b82e5125e30b43e687d10eba1e0c3f3893102d217ac094868911e214643ad4169800a165c27d88df11961fdc49a82e50d2e2934321847f10f221044028413125e31b45f5865b0b9a1f343e787d10f8a1d743d0878301861f9c09488f11a0225dc20383470a42203c305400d82522272002c005001a238c2f688e0801b00142f5800d0b2e00143fb8c110bd6192427d822b02d2233c17284f708fe104c34485190bca228449b8129185a2b3c56a87cc82d317b446684f708fe104c14d875d0a2608340b48093011e17f45d941698c920a6c3618bc30be617d42f5816905d6118a0b4c2e50de605f468081690efa1e1c4e986c50c020c8214dc5eb0efe1f3419085ff05d614ea115c93f0bda24ea002c4fb0b2e0a6c3e68005117e190c3fb88e709ee23844718be10ec5002e5f28206800b165c3fb8be10b2e1fdc608829b0f9a13ec002800b11a500160028cf90b2e1fdc608800505361f3427d80dd05ca13dc3338623084201042ce8d1881bb344449f404189fa2232019c2e516bd001600284fb05361f342cb87f7119e3044469869f001713dc61940058b2e0a6c3e684fb000a166c3fb84a1127e2bdc32d8936800b13ec321829b0f9a1dfc39985970d9a002c3fb8643006600143b086ff0fea13dc210862315ed001632180330fee07942b380050a322a3c27382b905122ac44bd8c7d0aba00ea019c7f7114222945f5889e800b11fc00288a1114a13dc19186070a75001654784f51776104c23f84f90c8627840c28297018219242e3887300620374019810b0c1200143c5832680671be437b89f701fa0c9c1a580070e8609646118054800b192402086090d921b2c00283670aa61c54368858105c208ac01946cd8fee33bc64188f9193e1a2c1728c2d11e50a6e27d85970eba0a6c60488bf11aa04a44488a8f09ee1fdc473460980821b341a5429b85361b0c32484fb0b2e1fdc304859d114e0ae4558828b0cae324c4358c988c13165c3fb829b0df613ec304859d0b3622f447c8cef0feb229436e80db1391182614d859709f61d74324847f0a2616743048cf702522232304c7f70d860ae4558828b01b6324c5bc8519193113f609488aa853713ec2cb87f7119e0a6c49f875d119e144c450812919ed0a6e3618649082613f41678cef16ba2b3c14d44fd927e1d7428988a089f724044828d0b0b2e240446b89050d3e230c41888690fea1fdc60889091a3a2cfc29085230b3a166c45688e919de321c44a8297030a14d43048bb309fa13ec4074bb397660c8a29ac2e50d3e0c64398873513a61e8419185350c152cfe3fb88d712120b9434f859d0b3622b44748c8719de225414b81851a361f443e987830d8a2cfc2a14ab18c5e0ae45584d1f8d3e101427d853b15660c8a68ec9090b9a) (ReplayFast.packedGroup 6 0x250432d86630b5225243e688bb0bf21e2412881d70ad616340d28242881f0bcc1fbcb7100ba0d541a6803b03920fdc296852b182604c43d580690ede088c594894885e7321401d81c91272289c20e840f007624f44a08553007624ac2e584d705e601722a9c03b07650bce179833e89af196c2a587bd182604e40fd83a505ae171416f87930f9e1f0a20ec03b144e01742128cb5182e314425884e3130633f433e884b0f7a02a404b41c98a5a14ac0e48b33001e00443c28cc2839300ec0e4840f8bf225221f4c10f08a50b662128451182a12c45cd82d8876b140c52b86750cf20ed411385e6839332140e443c9866a29a21e2c3c9078a14ea190c1d70866158c2c442f1919e169446441c98a5a14ac3ff81c905e226f416a820106410bc601d8527084a01745f882f10a5a14ac1aa8cab108e1f644d443b78c5e01fe2b0856300fd07261db81c9153232e43fa429b982a0a6c19f41c9839201741aa806700ca10945518c96876f00ec17883b38d521a0a19fc42508a20fa460a41c985e214b4295805d00761a0c354833f03920edc54c840e83931aa403381c9165201fc1b8c1390f7a17f416b433f884a0d341b885610b1e0cfc11d83b285e3107402e8c750cfa2a0417e82ff06aa325c1788c17002a1ef462c8096883b149c02e84250bc62c2420e8bf1154e27940458096883b14b4295805d05e20ed41db8a81081f304c3b7807e876b10941aa83d518a2138a178c017069a325c628898285a7154c20e42c38b32167c47a411f884a140c26e84df02620b4c3448aa718922e6c60b405d8076017408f83b50a0a1404161850319320bc434482d5194a25fc2fd820309ae0ff4040812112910b0e01d83b50a060b0a1f7c55f15350ed602e83ef084a047c26e84df12f604dc1da840f00220fe434444178ff601a433e82230aed0b4e16984170cf9136e335823d097b2bfc16a43ef884a047c26e808715ce137c1e981310d36217c1f742c38d52047c342429b8262054c16b41b78f9a27ac326411f990a047a0d1c2c313c5047e34d852d0a56017414d811f16e20d4c1ad83f7182604c4034840f036e0044102855f034615dc16a895d09f5103e00d879b0b361dd214dc69b081e149c01d842513020a6c5b883531826006c3d585b10f350a6e2128c1508a212f406780c70ff60a6c2cb807f09b6002a34dc03b00ba252208fc03b0a4e109460a8451097a0ac408f828a8d03315434d461f91ee24f42cd89328bfb0c6c11d82888b8324b42d688bc80bb0174293837e8a13187c2e043838b6223ba19ec5a7125501f62b0856300f90a6e3fd867d0a12165a02ec42505362a2c02e887b186e2ed41bd8c9080bb0a6c01d852b0a5a2dc40ee8bf713c215842ad833d1826006c02e877085370a6c1bf437b8ac20dea1bfc87b0d1217dc51787fe86bb1094545429b8a5614b40ee835d05350d9e49c892b0ba625021aec52d0a5600ec2ad82250af20d744f08cbd03862ccc12781d70c8d0a6e642852b0a5a077401d84250a5a14ac60a8451097a031c14d8a271a1a16ac661429b80fe1584317403d927216c4479403b853612bc01d8425026a0d9c5ec8037884a0f4c1bf834d006e00f41d0437f884a11442808caf081a0dc41cc4367884a00ec09a829b095e1944295852d0cfe291c2198139190a0fdc228429b853600ec2938ac306fa0dfc2528425026a0f4c3f7435d8a5614b41ae433d8a0230744f0433983ae163214dc425007604d414d82b9055e0ce42ad86d5140e2ac219cc29b06722ed4212803b026a18bc2b08c1d186e1404295852d182601fc3ff4339855e0aec01d80d50c9e264c5db8af10ffd03562128cb508a203546428c988537109401d805b0535095e0ec8256853718bc2b1828b15ae0446045800a80b712cc32b403b884a00ec293805b195a2aec4c081110f5e17f202dc03b0a4e2b0c25284250c5e0ce41c1403b80b600ec257865706b22b1404c88128077016c212829b057600ec1a6862f0aca06840cf880085ef022c148429b8fb6016a01dcd1500b612bc212803b01a9073e2cd893480b7016c14d86a10d0210940e7813919320b5c2958c8506ce0fdc655405b80b601862598c5e80b7109436682b900b61a245518ccb01ea0a2a02dc52b0a5a1b9402d403b884a0abc3178a9317be067c01d833d00c2075459982f709b92cce295852d0025286e0078013006d05360c6814d02a21152409c425095e1c2c1ac888b0a0229cc20683988fcb12bc4d9429b853614ac342429b85361a0c3f28812940f0d4c5b142d990960b62409c0830cd608f43de86850a4e204a4c9c52b140d1a0634085170d4a298c3de44638c7a118a340c6810a562fd2340cb530a2e1a945fa82b50a4e1a0c4238c628a2f1a945db435d8702278219dc99316c6070c033835c865f0cbc042852d026e2edc5fa86a107620b5c16e833b033a2f7a1d8c13715a90cbe002868114360cbc00b813907621ef416b852b14c61ffc3508ad7055e145a50dc5631616077c5668588865f0014197852b0ffe17e403f81e10ac21622340c0050d4a2fd457885078a561ffa0eec563002217e40ee44338bf201fc1b8883e8763001443d8015086604e44bd800f09ca17dc1d886810a0d1fa63f48904865f0014599862d0ac2156c00d803d006e01fc0408cc30b4e1e6c1978a1b073a0f642064b339562)) (q (ReplayFast.packedGroup 6 0x149c28c8037098200f459e80531266090c07dc9391282196c5c38907122a250c49e8a890b9a31042cd87cd0f9e1b0c3c98ba1109e16441b4899480a7149c029803d05b1014e293803d167a00dc4a1819b061e08a428c81e7070e0bcc17b83211102212449b8c71127e24c44a485a1117209f43b2877d0f6e09245d0853f0a7609841b4815f01f61aec0c3875700a6102213ec635082626d44e98c2914ea30b405b82df04c609f44a8432186420c8e2cc892e864318d42cc85b3126a124445a8c410f9a1f443ae86c313d61e0c53a824904c214fc05b80f901b60a4c0bc8b1d11390bde0cd82438d460bd412182d485e700dc4a641e7807a0cfa0eec59f126102e62cc80b8807b149c2fc803d122a244c2d2890d0b66191c0eb88ae807b00dc0cd8afb170e2bc4296852b0a320bcc01e8939127a25042e6865b09ee198c3e887830eb623dc0ee8371086500f6179803d04c20a4c56b403d807e0bcc01b819b15f617e429389430a321ed407e8ba106c6079c01e843315ba163201ec943170e0bdc01e893685ef1efc3c1803f0f6a03f43db89d3136a17e417b84f7187e1d8c19142f7807e1ed407e8ba106c624fc47c85a7125a156c5ce42f3806e066c483890516220a6e2d988ac84d3164c48641b7853206dc560419b806e0cbc0cd41f18b5223720cdc52d033607c414d82f7129218bc1348a2c85b3243c2cc8912853707c40cd829b1262168458288b8853716642d98b05116909a609c87bd13ca1aa453141f1833617e434182f70d52279409c83b6833700dc29389430a320bcc1c381f1167a09a4408884d127224f4468891511ca24cc4838643082615442c8819b0b9a13dc5f5865b10ae347c31087cd04b609643618327000d066e499893d0b3a22ec4a48527006e0bdc48388e5122a234459e851912820cd414d80431146171c06d819a8537149c4c0852b05360d3c2ae83511a121fec1ce81310792138a14dc52714d21eac09c8c1318c22a3a134c52703e200dc28c894904d2241448988e3119e26443da80fd053509a601b85190a4e07c44a482f7129a25442cc890f11be26443da80fd04d2092214dc24905ee09a6134823b0f7a0a6a0f8c5f905e600dc29389430a321a0c354833506ba0d1c49c893d107624f449585cb006e241c47288d1110a213440885f9070e22ec19081d702721ef460982d703f608d43dd83a505be07c416c829311462cec0c287330efe1e442a183190c0a07221aec2f715150d1e01f85f905e600dc29389430a5a14ac28c82f103ba10cc3de823b0b1a0d8c1a3891311c620ac5488990868f00fc2d288ff121a23745e48990864723d41c5882a85e714b429585270a3200dc179867f0bf219ac11e8347167a250c53b83230c3e303c5dc8299052230d438c80db18b90d1e4a48cd905a90bce179861f067f0b0c0d443358d4e134c4c142f789b226145ea42f38a56149c17980170f7a0e0411d858c85e701fc43342d983ae010c0f94251969619320cdc1a7033507c60f887bb0481080e0a382d682f716b445c405d8bae233a01dc929113622cc5ca87d511b900de02e803b006e1a2c4c48a350769047e2ad822481ab332c344403782f6017406a803706b2326c08f82d8831306e4294411f8a06094201bc0d502f600ec01b89391256062408f805c83132cbc0c48948806f05ec01d820305e6112c01b894885e701741aa834d084a0bcc26e411f884a140c5f8811e837706ec35e4203807605ec06a820312910bce61c86888407109443d862f0ac615841018689068e17dc66183d30f09080e212850318ea137465583d5196503560bd805d01aa0d64101850305b30d7402e8359084a1a2431789c90bf6326442f4203884a137c4bd8131067d062601d8941127a109443d86890bd617dc514813709be139427383a50ec6262c4c64181826e2f9206ac2d90a0614140bd805d0076109406a834d089600dc31786850aca067c3548203097900de02e842510f61a2462485f709ca327401b40d585b2140c280850502f6017401d818103121a2468a86851996035435484a3153203d44bf82d50522275410181e2831305ec1bf418185b205ec02e84250962115c0c081890d1217ec1fe83f5073106260bd8689047e043a0c0c05d0962140c28085050076109434485f7081a060409b8bb709ca1a1c354833510462bb454c81890236085418e42d982f6017421284dd09be04dc34483f9189219ac16c8b9b08a6128c17b42d9884a05ec26f81370d1213741fc866b1892017425883e88593196c2de898b0cc9060643d824f0022286c1cd417b990a05ec21281810a5a01741ac8cab0a561ffc14dc85f0c5d09463fd8c74848708f4341418182f601741ac8c15084a2e342588b9b130206040054209919e228447186b1053e06143df89f318ed060602e817b06b2060411d8c15041202a4148420982f601741ac829a839314242e141818f7a0b620bdc05d00760724513893d12560bcc0bd81810a0a16a44a488bb0bf2075c0dd8251048616320c0c3f702f70bcc01d81c9144e08a4495893d1272213440885270a32017465389531146103c27385050a0608244a082c90fa21e0c29d853f030205ec5a1440f85e6072401d84251956103c01d8948881f28cc31742f38076072449c892b127a172c2a58a2700ba234432082f30682103c27385050a06) (ReplayFast.packedGroup 6 0x2774502807905b203bc14589df056a0aec34186bf00021a2c3508bf900fa045c12b8ce707f213ac245809e87f3226c146c5a91119095e48c85a91161027e20d851b0cba027c3e687d10e4a1b0c3c1845f0a7e0614672889b111a0b943ef41178c0224b204fc37f179a199a03ec91f1226233c450893f0916146c0c284eb0cba027c560402787ee158403e855b05b20fe4013840e8173000448f87790ca6238c34586a1030a2e2405c893e804f2a5c0ec80270572195c12b828d022e011a207c3f907ee158403e855b05b2158c50886890d06103c327828b015e002a207c657158a0fca1fcc3f70ac201f42ad82d90ffe2e4c07781d90b061a0c1458a110c9e2b141d042d987f20b6419081d9004e2e4c3ff43f9927a24a42d683f911721ffc0ec8b9287f316b42d588b9004e23d21fbc087010621ec192809487eb14bc298837706721ffa1f5c00111b50fa60218b6701da13440b8818e87ab192429243d385be1c6c3e88c2687a3122429f43cf87ba1fb21e5c2b9116d0f266858904876f0d2444943b5938211021d8c2af05010eb66268574873b12941bb877b07170fcc1d0438385f619dc33c8acb0ff50e0653c83370b150dfe34986390bae2c5a1b8c185093a15121b6c3c508790da632f8bc086bb1fec2f082ff156d0d0e27484150aa9014e0298260842318d44a6415588e205dc4f0414192aa0df40ec855b14ce066c4438ab11616220c38a413987ba0a140aa844f0a2104de00088708147274c4da865d082a309c331843d042205041e586cf0d72015437587430f320d0c05180c504c604dc09c87528147000c051854f06950d0e4da8415087a0f2c32e873b06920d0c2ee8137018a028c05087530b762b1a09bc9b5087a0f2c10681370d550d4632e800301422b1c5e883eb075d0cee2118aeb08ae0d6c28a408196b20df45df855b087e065c0f5833a80ff018c28a407d8ac601f403f8081148d0d1e48b84eb12150cf60008037867a00dc47d433d806e2c3a0c6c897153a23620b6cbe50d6e0b5a0a7c14f02da063216dc6a105b50cd654082d685b7129415c865484930d64257870b08b618b405b8579034a058a121c3d90c5a1c2a0c3cb27124613a448441398a9a155c2ee4137883e09642ee85590ea504c600e802881f705dc04a40bd9212245c49184e9138502e604f8b16812b0004299405395220922009c0370026110201bc4150826242a00dc91f0052244a009cb2709d2248a008c29705ca13c4223400f931621aa000c0010d1600dc00d8053000a264c04a800f0a2e2f82007c00f0026004463986ac812b1a2c578405380362624000401b80021a2c01b8bb700a600144c98af1001e004c008801b0d3e343c04a4053800202e43e4852b0d161a0c02982430bf502e6340800080a714b4295800115f62ccc514800f00221a6400d4001806e0cbc000403d95be02f2000c053000200f45ed894908561a241fc818680e7127c24a889480a700042158053007a0f4c3d681370762006434340018172000401b84c102622cf44998941127224544838b87127a2a2407d8c4100e61f3c3c9859105b502e609c8131007a1a2466580011932300c02985fb1292211405c8599058616841b681d111710bce2cc893e8173211449880b906da07445a341318272014c01e86850d1217dc3ff81370262002c0ef8afe85b7196c2cd85cd1a2504e600082f2826304dc16b4001807a1f240008053007a04c44998689199224f41fc859d0b36252445d88f7030e0b6c31684fc826304e447189130272000419a8085126200dc0298905128604c446789910f6e26d42d082c3067a22e219ac03d00a6332209cc001027216644874139806e014c000803d0d12332c09889430b3204e20c3c62f068e139209cc053007a1a242fd8037120232fc13087b7136a0cd2098c2fb154e27940988139030e30c40ce8217842e081a19ac037120218d42d885b3129223c419a88b4868f04e4422433d929218d4029803d19920cd634483f905b6139c3538a8309aa0d044e442db92f61384422881f02621fea000c03d0f920002104c95503b2066c12a824e833707643234181806a00c461e8834804f07645254001807a00dc4a180530d1217ac2fb86850ffe04dc0c089e505ae0b7400586a7150219c40fd8199033a158c58582db09be0f4414480db01d210442bd829305a20004482893d119e22840608208800307945f483a512860b641c3819b06c60004408884d110a241c49c88e51256234445185cb16761e440e44001807e19343db87b50f7e26d44fb80fd13e61194000886d106a23ec46c890d118a009c44b417b864224f40bd8928864320ec5e588ba85ef0b6449e89290b5623d216cc2d9067a23da029c037065e020c043803d00a61a1426d868880a7014c179c03d1341066e51883cf033621bc1cc42d98b4a0e0a07dc9411272196c4838885109a2e1c22e893d01f62a2462085cd0a42148c3e786bb0f261d441d6884e84fb0a4c37241e78b32238a0c3c289199e0a42029c053010e00f40f38933127a2524344823d0f7a217c2cd859d11ee061c45d41e780a6021c01e81e70d1208f43de885f04fa0b0c2cc85a1030e22e213ec9310b6216cc47881871169079e029894883370f3c322418789fa2762029c87b007b00f42968506807b00dc0cd803d000a1a94578403d8336))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc35086a5127e238c21088a1007e04a449e456f807e2bbc49e4565807e24f42548651007e24f448286a10d4a159449f88e30f9a1d742e185130add170e01f893d0002247c34586a118e21a9447185650fa21e0c2e188cf055e00fc550893c8b8700fc49e89051226146c23f853f030a15be09488a08acb00fc49e861701521a2c350893f18e2198a1e5c37706c229b426d8154838f0ae40e3415582aa28120e3cbd7145608740e3437d86fa20fa1a1c0010aa6170c2b28343149a171a1a1c5530d42197c1a181e50796194a1a1c553096e197c46687d711c215bc44f82970d42170c31188b709fa249c0d685ff0686194425789028adf154c35085650cbe2df4641856e8b8f22c427e85a9123113f628286a1096e16ac2ad84fd16c62bc41ae831c8aa7296c2a9893a8b871a8405745ab94fe1f8c2f08b02815f1a1434183ff199617ec4d2823d05aa0b7417f80af027515be47985b5116d114e59384531581068e37980a9083210f40d1889a8acb247c32f89368aab2acc61345538cbe248a2a7c8d7083222422a6c93f11ce22941b888f88a97166c4504237919e08dc46445298a52240a296c2b915410ede46f889d123624c448083b711e20274274852c8a67157c43b452d93820dc2295c91f11420d0c46744d785b6135c3508a7e8a53227c48e8d051199027644e891b013a232a292c90110d6240a282c6a104710ea61d48a7a89a32494324890c890b232c32488c4879f03d411f801503c50ede48d8415120103be4588415115902d605a802a807303bc01c4383858a0a0219bc575063b0f3c33a415589520ddc4b183ff02a90a7e2548aef06ee19fc5b6847884ff1a9434142378b4e230210ac27f114e0a7c4468b4b052600045b088b1115e146c24488a70c6e08dc10a88bd0d461f244ff85070d0508563e6877f09d6197429f866702f20b7c10a4237891200fc2684215863a08dc10a82d4846f08dc144427f8d3222e20e7c0fb0515068e1db88948153073c05486350c8623445c382fb015218d432181cf11a2068c142827f055a035c16b429b8e361e520d1c1cf17d20a6c2b7862f039e02a431a8b870c8623445f48383038206e414d850505f60b5c3fd812f005606fc45d81a3066e20fc2ce8932853702a431a8643039e23445c38be9070606e40e08c750d4e12140a58505053602cc5a086888537073c05486350c8623445f48b87053618ba282c2fb0cfe25fc5544485839e2e1c05486350c862794468429b83820bec0dc8a2d05ae02bc16a8097812e081a0e7c505039e3044350829b0472073c054864303463044350829b1196166c5778ce2853702a432181cf0a4e231414d888f090a304400086a1118e194c27485250f0e0ad445f8ce9153914960548643039e304435086530a4a0ad467445258d8a02a432181cf0a4e304400088c709d2231414d888f090a1494361877f0a7e06143eb88be8a4b02a432181cf0a4e30443508525114e231414d888f090a068c3068b7901b60b6445f824d0faa0b7c2878af116160d7433b452780022d42292caf3039e1a84608429b839e30443508744839f073c67881cf05360eb61578aa0853712dc054863b114a183448b8485138e239c5f081850002248c05e851b0efe0076361801d16f1073e0008a0d0d1602a425b863b11f2073c48b8481034618344918187181a1dfc3618130843f146c5fd41cf896e02a431d88f9075a073a0fcc2c5037e07e414d821f0d79073e0d180a90c76073a1d6c9c7015212dc31d8767008e145c1d688bc8a2f156c16281bf17c607e4110829a875b02a431d84b711f216d40d1429b837e3002108c0e519260eb401541a3815218ec31a8643127a233c25b893e82d3157c0e140cd819a0ab41404139827219f2054c0a904222414054829b0152192c5f4855b0fc230ac0df89e514b2068c06b40a9920a241c054816918221a8411c81691822241c35080a90c7e156c00084fd0d0a2b3c1e3809489fb10d44c041698152241c25b8a950ab605a445684fd19e216d447444fd920e12dc54a80a90ab605a45458517008a13f41d0c55b09b610b467984a9177e0ddc2fb83a089fb12dc47d8a8d09fa0b7c157852385ae035c140452186c6255228bc2d9120d02a648380a9115a24142ce89008a1f1a84284c6850d06332c283c3ff012902a60548505952a12dc31f450186e20614261854281532bcc35082b9182208c44f1878b0152277a27ec89511ae061448487110fd21cdc000878311fa061c4e144e587f605dc3ff44e38032158c53c44e18ae2116226fca670b1629e45fb875e89bb006400a8cdb0aed136e217842d00550e1631689bd04ee11541ee8456831f12d402180d915f2005c0c78085070a0e8226cc415123e23b42d3891889af0cbc336850e89ab23d4543892889a71dfc268c6c30dfa00a225ec43502690dc634f83708923233c4478ce9117e23041b8c40706e10326064802a891f2c840b644658d861d7401b8b5d0026255a229ca1504d5111e2ad8a130aee0f7c52f443f816e09dc5d58440886710a4213802b0c5a27c21ccc34d0731055623b815508e50a3e14789151146123c47b442b88462a2a212c5770aea07041ad806880e701cc61d441f8ab6107656789e0881f2a4432643f7920e13c449042d98d4a1c0a08bcaf7185e00ca04fc0270b0e0d8c50783f71422) (q (ReplayFast.packedGroup 6 0x246c3498134822f128403e85ed116a1d44349800106c20d0c44e8429055e045c3ee44298cae12a4366436190a613ac2f6891a835b2b042148852826b13ac000807d0bd60d0c07b836107ea173409a87dd117e06140d6877d13a61d8c2ff842b14c906b6248853f09520ddc50285190c5a11ca09ac07d068613ac1fa85eb0c7a1d8c3e687d10fa61d743c186c51a0a06b446b813505d62dba0d6c29703590fd646688e115820a5c1fa436180fa0d0c23e8497093a0d844e88135052623344708ac107eb1f443e987830d8a06b21b0c5eb11d20f2450283770c5a0d841fa8472826b03dc2f581350fba23043bd83f50cb504d603e85ed0c7a1d8c3e986c5026906b62f582e5030a0c6430286890a32150209ac9d100fa17ac09a82b90ea200cc45a407d8bd60d0c27e8001123e25bc49f84eb0ae2233c03e827f17e6238c0c28ac10f9a1f443c4875d0f06144c48289d1094a108c15c8ac50d1218bc28c85470a7e2c6424e840111ea0e8c0b48341171206b4494407d8bd625bc00080a304fe01f22b8c001123e0d0c2f5893712de24fc27584fd138e2fcc4718185088a11f42b889130a36106c29f877d13a61cec26484cd0b7204ac36086688ae311142f5868908da277a1c2c9d1094a108c5558385094a140c22b85710509196e022839c826b0df42528423026a03c4099865b08ed1ab6356877c8ea3238c47085ed11bd0f261e4890089ab13a426a47458e6623d239cc5ed07922474645821f12211cde49289270bda24a2399c8f10bda23ca115c22b12691a363468b2a8ad704ac26741ad8c8215ac0d68ab9117105b65cd816c8e4718c4319863711ce237432888be87d7146c1f5416986b212bc1d1839f07e205a238bc723065d194638b844f8fc60c1c22745038abe1942227c7e303820a143f181c10a1a1fec2278732827316ac38b87e30a0619bc0e08139050a1cce2bd8cd50ca11c5e1848c7509c31fec2ef80d31842138431743d1893e00fc28d802901f20f4202cc0670bbe016220fcb83095603ac20f84728d2b16cc4674419923e13f468288ce80830b94054869501de16745958041115903be2ce88b680831f342cc875d0b3a03bc45d84190b36010238ac59d123d1bf60a386b08dd702cc39c46e591e623d434a8b2a8dab1fdc4d246bf87fe03ea1ccc36f07311af61ee8c1c8d770ab450b46b7818e049201cc0390521107604a887a81cf1adc23b847301d6039c20e46b78c5a256c26d45d38baa174c3f342a997ce0aa414589690d631ac40b980148d63319c0b9801688a7030422946ad8ab6185a353c4af06b20e7c1d1837502d11a6e157868783be0a2232dc7f30521110e0cb81c282d710dc054844302d6041a06cc4ad01b1103650a8ac0843f13a410f416986b234242068a1f0afa019c0b4424387460e7c1f88d09081a090c50f465593c608c452a86518aba00aa323c4eb0811191655f8a448c7f2acc1b844098a3628dc522435186961d542044071882a197426684c906a204b403883ae86130c240dc80ca8c6b0adc25583e88bdf15842b18c58871b128c44541c9839217142f885ef175d0e261c4838d08791896065862e8c2f18ec4e740af800202ba232c0a908c9004e21b80128c031a5c5d940d582ea03520dbc631036d0b4e32482d28bff02a431245658aca26221eac03f07a914ce00c85328bfb18ec620413382662b522f1c4db188511e626d8cac885318f45f5413b884e2e2a065c427027500ae065802a825f04bc0154133826600aa078c0f10055031e063802a816702cc01540ad815a00aa09dc429005502ae055802a816302c40154017802e04ea00ac015027503d600a80f4804b0084209843701520094221442f81e60a2c4138c930c5d03ce079828a86e70dcc255847881e7136c217800101e60a240ce8a3f163517761b489368baf13a467f45c79246146c48b45c391d61924478456f814601f22b2c68b13b62f82295c51b080e30342a184eb08c513f605188a088c7239c0c288a480fb2f8403e88e2883313dc20c43d58826120c38b82608743146c1d0421184220a2a072c5eb04fd028e030812911ea317c256891301ca001448f893106ca11f41ea87650c9203dc0518c8319ed028e34586a10145036607682bb0092209c3b380d88843034452e43a18002247a072c2bb01c9028e48280a9123e24fc2758881109220344da80a30025039614481e1051603940748acd10362b8414fcb850b0d039e0738ae082ab0a7c5024057857603b402b89cd09b5015e15d84ad16ce25644138b7508e22c2a008c03f127a00444988649122612a402b8421088a233a02bc03f127a268c000891f007e24f4350893f09d61a94471868b002224c43248913084612a455c88b90c3a185c2228657119e0a4c15d82e515ee118c3e687d3016e1c9436284570fbe0d6401d4011802200fc526893c802300fc49e8011095e1f6c0aa839d1626269a008c8b9007e24f4000891f0c3a241402b891305b2238c0aa84b511420a841d08a0d119e14ac00881ad127e13f449443a19226000448f851b120a13a4450818508fa00fc49e868b0d42193c03e853f127e1dfc3be875d13a609ac4038b0082ab00fc49e82d911c600043288657088a1a2c35082bb00f9015e01f893d095215942108aef06c2195c46786a102aa015c1d08b88884300fc49e861d120a) (ReplayFast.packedGroup 6 0x12c027808108761674440410385ca340a048c34d08a10206026804f00d601b4037804b08d610a4081820f0ab60694048808d0126220420e88850b16072c040886902aa0b64094886d10c2215409b82a10d3e216c13981e8841f0ddc440820f049216cc442424990d202a4440886d0122023c0498027000204dc274851b08fe14f43bf87810eba1e844d7834116aa172416c848d0c15083e44081030ab602440498359173208942e489ef083a221401389a30fb612bc385868b0526116c065860b04f206643cf885d0e4a2c94124410382061074442410382062224440820f08571a7c163c7d710c1083e081888911020004438842b0f4a1e0c2d488750ab6284c2bb820f10da146c439847d13f5083e2ef855b041e1a84577420f88d218ba081c10310ba0134037804f00da012c035820f058e0d0c180863d009a01bc027806d009601ac107809101262204013860b0f3a274c2d4809f10ea21c42ad871688d71f9c2d4888086031a4c44042c780de01b4035804f009617245b985d282071074442830102060a0c142829305820b7c4308d030e6a1e842354103883a221418082c710aa040c23e8ad3110210ac3d386c510c20a845248d028603220434988890602123634f886086030c0463d4103883a2214081846b910210ae026806f009e01b4025806b041e009c2154103858e215405b808d011e1e7c37d810b02060a8406d87d910c110ae04880930c1617242e58b7310e90b1e20e8885058e2e7c214c8650b6a220220ec5b31101100e48f8c2712090fd6426881112c10f2606484588737192446f4385948621e21bec00110710d861a68c6b08ad0d7e201851d0a75044606584a30dde2eb422b882f008a00ac034836f02210c5e2ba82250bd10bae184844f01a2116213dc30906b2113c22c850301a61fec13d867a85cf147c2eb42378d721b4c38386b30652059a115c3c70d09075e56b848d051505fe0638456826b24742788902822f2bf423f83410a7633b45d0411187b20e6a038c07109bd01e605b83b0808306141508108804f009c526804080b7021c041841c804f010401385eb0252011402d86830d1201e42b1811701f6021c02d8110822f0a4414585830c9e0e2a03cc5eb0b12219c03c81df078d039609488a50916171c0548909030e02f42f2877f0f0e234c3ae86c514ea02dc1d882df16be16dc45e4081895e12fc1ac80cb032e284a03ec4870a55009e2f5896f0082016c0728027149a0cf4000807d17c2061c054808111c2236446a88e707d61d6c55987628103061c5ae83430102045c481891d1276244456c8c0d0d5a249a08bc1870b6a22b445788b1117a17f45598c06810323cc47488eb11da23e42fe87d10f06180c42d40278002039402d804100fa17ac1a18061149a25bc5f0802711e6235441687f110ca224c47588ab11da23e42f8848b030a0934150851b08361734275853f0efa1e1c4e9873b0d8a19a426684c9062e05fc17381650751009e0208061149a01f404080270b6a2232040c07d01ca16d44544027893a01f420385eb00822934000805b06861a7c0c28081116e22bc458851b0a861dfc3be86c313a6009c00088b10836146c2c3836308be183404f896f1179027e2e68b14810316d403e40718af2065c5b1405b80b60ad43bc805b8082016c04085eb00e22a2a040c3430082016c4e88081174a194c32b84a900021a845c4807d013e08dc23e81870152045c47f85a711d1045e077856309b2110405b8a4d0fd5027e0548b89030e027a040c0410bd6161c2c486890a621fca038c62d0b0e11ac32b405b80b601042f582af00e2156c0408588813f03bc04f84d9034503be5f089b50eba1df43e686630a99027e3798909112a235c64681850c0101c602085eb013d016e02d80410bd60df4555855b0ac601c42c6837701de31641bc899681df108c2528aeb0d7a115a038c5630ab6108c252858308e6178c32c8aeb08ae075c1ee8045073a0d7a02dc057008317ac020896f045501062f5804104fe045a020c07d0bda1a4c00083610bd60d0c13f805b07ea227c03083430bd601f413f87510d2600041b0805b0fba17b41fa889f008201c467788f280e317ac03e827f0ea2000402d87dd008217b41a1869306c20fd444f83d70e71016e2f5807d04fe17b40008071113e0b1c3b3805b0cae1ce425a88f280e317ac03e827f0ea200042f6836101ee01c41b888f301de04c6257844481df061434985eb0792125c175853e80e317ac13f807d00020d842f685f5113e1dfc361877d13a624741bf87370ea20d0c34981ad0fba03bc2ed85d90e761d7443e88090be604c4488838501520f2420a849709fe09ac21e820f0d9e147c380874d09920ca40384131913e000448e848b0c9204c2077c693068619a416f828701dd045e3a8807d0d2600041b08343125e246c2e68135113a045c0c2890f0916146c20d853f0efa274c39d8a0b0cd104d603e87510d2600041b085eb068610a456081350fa20b3c3c1842b0e6612d4021896d0d120a2c272838a885701f4000891b125e1a4c1b08c0d174a3342214c07d125e1734000891b06c20d0c3ee82c70ece016c32b890f0bfe12d428d87d10e8a1e0c5f7413582521b3208bc75100fa17342f6800106c20d0c08b83d7113a04d416289d1154217fc31f8744826b0f5c44e807d0002))) (q (q (ReplayFast.packedGroup 6 0x1be017882900da290c420404b809620f2018c035109a01b442084890061012e01a884d0b4a2122018c8350936039c416402f806a2134020804b14d600fc0178031091202043b686ff00de20741528b6a80df00d44268041009629ac01f848901021c343df8991104a032c06882ad02e22b6c09b8820809701b44208041006a2134049881d00960a4c1518299104220940ec8421137e095456b81b300de1ffa025c04b106a050401a884d007e122434e840f010105560ec82b70511024e0a0803501262132025c141006a2134025881d01270a94049404b80da210402084a716d20c940254141806a213403688410c662a2c41e4137806a21342d6883c821313742c5410786ee156c5df85f70b162b7c4f04041808220d403683931081040601a85b11099039e1bb84ab01cd010622e8831006a213401f848303021c343df804104c200d442686991091010601a884d00da2104080804110510406149806d108200d44268a4305160a2441081df054e20740eb806f86f632a2020c2a3053220842db8824806b00c401a8101106a010407e806f1062104c23f810680df010407e8101106a00c401a80011072106c28d84610916018440e4041808220a43ac806f105a00044e386a5107220944d188311a0a20741668b22810300c4014837c8083020441886f700da2104037882d020220d4017803108fe04244128cf1103a010452688208213020441886f700de20b401886dd02522072040c6f700de20b40808835005e00c455d806110422074245804080df21240378101106a00bc0188035000220e420d851b090e11843b4876d0e961bfc2d385b5107a20840408c05152e209440e8829052e2daa037c06f026d041e230851b06f901be42485b5104201b4420806f04122072037c387020203dc0378293021101be0808835106212041c3806f1052041c09bc83d0b4e2122083c0f71062040441a8107104a0b04084c4b90cad01be1c380f7008e040441a8831090201b4420830f021220f408388250a2e01ba083c41300da210401780310182041c0b586f90dee0d044fb80fd14262f0c0d2861d0871042607b8101106a20c42408413070e00bc018834902d6030441285af104212e44d941019092042441081010a5a20b2080c1010b4e20f2084c1010b5220f2080c06d10820504410855b02aa026e41685b5109102060368841005e00d442485b5080e20843d9838e80df21242da882080db020441a806d00de2bbc41685a315e62082049c02f0062127c34e818513ea1932047c2b709f101be036806f107a1644424406f80de020441a83d7103a135c428802f006200043528839109220a432e84eb030a02344128af7052e1f343e8875d0df61e0c682810102120dc441880b708fa2e5c416408d858a10ba040c031006a19240008839083601b428d84670eca1b0c4e9877f01021a2c35086a510a22124414865d09d61d6c2ce8af7105a20844128cef0fca207454f8830810301b4579806f90421674424406d909a1664424406b972206f43f1404f8abe15740bf404d8aea2522025c6590e3d001609b809b000a2224135886d04f201ac036804d00de012c027820f08760234442808110b2023c04984c10cba09cc275854109161dfc3be84090eba274c4328abb015221a43338d0500260b7c03c885c81372154002888904d621b413c806b00da0134037804b009e083c21d808d110a020442c808f026e33bc43284870c8d001609b800504d621b413c806b00da0134037804b009e083c21d808d110a063c42a86a11346122c43286450135063e0468885000a12cc04088590d422ffa002c08d110a0b1c0468885000a12dc42e4005861e0234442820f000a21c4434888100d601b4026806f0096013c21d826b10da192413c808110b2024c12e82a101822154167827308fe216c10f877f10ca1b0c5d1818e85430234442820f000a21c4135803710d202a44368279012613a423f83b510b509ae04688850102216415c808d110a2744150886104f2083c046888501022164434800510e213a41c0886509260c0462988750efe1df426b875d13a622241358c270cba2bdc05b82df070621721c0c08d15422212180c06b00da0134037804b009e083c2ca843a854302344428081152e216213cc08d110a0c04444842b1101083e04688850102293442c41e989b60ddc20f41cb89460d64219882e821718b41c04103889e11641ad88030509026e28d8872811b072c0408859011a11f424f849b092a122442a886510d221b415b842307d102360e588610d3a083c42e863703d2020442c808d011e193413c87bf0f82146413989f30f061b144368c531a06040c27382df11120b5c51c8b9b10aa042408580db018221a4211845908aa19f4317847b0722026a13cc1e9011e024c59c864c841f020442c82ab00de01b4035804f009601341078875037e111c21d85991101083e037806d00d6013c025804d041e164c21d42738a3604da124c2ab0ca9083e04085b710b107a604088590526072c43082a50532215442e81e908fa122424d849510da2194434817107d107a60e588610d3a0a4c01f808f012604dc0f4886d0a36134c2a141e98396218414c885d054a341c42a41cb9102020442c8599070905c655e81b30195053621184b316d22abc0b8814c810301ac036804d00de) (ReplayFast.packedGroup 6 0x2a4101892905b60b34477859b124a30140e98047038d0b3655d80a8840702a432088cf0b4e16a44608abb114d070606e80d1096e24f44a485b70641037606e81c1165e2fe40548445095e284431c80a9088a12bc47789290b36293449241c181ba02a41018bc70492080c06880a91176070447b85a312660b1e545810b8196108c0ef810a8383034410188bb01ba2f1c0548359038224f42ce8a8b12650a8e2ce893c840702a410182a3058a1952151c20301ba2a5c5f980a9180a18f444788bf0002231c27582c7118a122c15142c781520b062528ab8854702a4602888f030a184c30688c50a4e14fc3bf8abb0d862304522845f0a42232a13dc8eb0b6a244a101c0a9040612bc06e86cd0ab618f413d80a90d361892101c0dd0c7a080c222827b914e23042da88ce8407195c31e80a906b2080c13d88cb0d4e047c02282a30236116a13dc63d0406229c2ce88ce81bb03444a0827b126a0b0455c80dc83db0d641f083d903da2e42160c0d1128209ec49a80a9095e23e42cd893e84f703444a080a904f624b416084af11f2169c64442c1888a2fe213dc0d11282293413d42a781962a2a0e9c1d309c509ee05488bd04f612bc152c8f90b6a24fa13dc657117a09ec2ad80a9127e16d447c8359143e047c5b182a308b60c5c17783db048a046c1d142a38ab627bc50f427b815224fc13d88bd0b6a23e4150c4af040509ee0df89b3058a29c42268282840702a41ac81c108ae140c44540d181a218c4319892d0152192c5e28249117a16cc49f41c1815218b437480ca81c706fc5c840d1858218dc32583a501520344244849b01c62e0442188c1089e1cb2071c0a914d611f431b8359171a115c3f1844f19aa330446281c1018d034616086370152034453580d3118a038c25184bf12a107061b7812081c718dc16080d301c505e62868a7e82730d645d640d38152034c0e080a9089e04e2069c0a9089e034a068c2c10c9602a422e80d1089e05e4069c2a50152113c33880d282f302a4184844f04f632541ad88030273034c33d40d1858205e416080a90ff60e9430982a70a36183406886c308be0d8c0908637119e02a44a8850d0ab61a542d8858b114e23040e980c904dd034616080a901a21c8c09c87fb0a1a0c1463741398152034439182f501520344605872281a30b0405480d102720706401835b0bbe0a8a09cc0d102720b040bcc6370152233c2d881c0827329f416040d1854e0344273869d0efe146c1608637015219f43fd80d3119e16c44608139019e223c0c285430c6e1fec06988cf080e2304101813981520d6418786370c961164137845b0196229c258859d05a21a1c46540d38ff602a418480d30541034634e877f054e146c1608637074a02a429f853b030a1004068888f089e0564401813882b30d6c2ef83e281a31a743bf851b0a76100429f81790ee6184c30784cd025618dc068815905fa29f43bf80a90fc6233c5f788c106b2165a0acc6370efe1a7429f817901a214ec20080a902b217844678bef038323045cc895082b31f8c0ac87fb00d20d6c1f14159819e0562068c0a9089e0c2417580d106b6040c40181c118c90b0616080a9058e306c28588030d750b0631982c70602237434e82cd128a0a9c260876b121a306c273860d05da1dfc1608928860302a41638c1b0fc61a8c4cd821b154d0b3631989290c9602a4166832085db226c4198a9c859b0bdc4a4861b06ee17e419c42c7859a0b1c60d80a908461cb43198aab12520bb432c852f160a342402285b111de128c1cc8455071600ac23881da85db02a432582ed09460bda176c0a90846115423a85ef128d0b3660d82fb058e0b34167c2d505ae022c1488b1b04762cb2166c2fb015203445f68a59038a2a9a163cc7518350b0632586c30052036c4a48a0106410afe1aa8bac854f000414e42a5815232c41ad82a381520c24227845901a6140c212429d853a18dc46382a3015218cc48c844f18e90a8e14e86370c6602a400088c71232113c18484e085432ab42b98458853b18c4000892284f301ac137c43304dd09ce41b866284db03b45718a0884d7245428d8001124109860c0870684ab142c3f183030bc219da11bc16b00dd001600283f4805f00bc00282368393001401781c8843f001401783a8841f00bc002826c800f00bc00341b3805e0014407418f800a0bb20c0c02f0d6905c601786b282d700bc3554141805e00144af4137805e001436f4101800a00bc36d4075805e001403a40e7800a1ae204dc0050dad01560028054812700143694081800a1b42037c0050d9d01b61f588d8809724bc2cd88f28083247c2788904806b2d5c13088ad0b662412018c41509d2125429b402f809600c401a884d00da2104017881d054e16dc410402f8096010401782bf1051012e018802f105200d4426806d1082209414e8a43104100c6040803100de039c0494031806a213402588510d1e00c43db89d30c622c5c1be408180621ed407e8035109a00fc24480808127012c41b88508063024c4108035109a012c42886310d1e193424f80311039024e0378035109a012c42886310b5a20f4073868f09121932037c09b00de2082025c84900da2104025804101262e64080882c812700bc41486a30125039e01a884d008229ac41a806d1082156c1c64093809601042f087e314fd)) (q (ReplayFast.packedGroup 6 0x1a9423188e7127e04740238a4d01ca01140b48608821b0474023800113462bbc0c389090b8e245c0a688a5141a234c2f2810d11cd05365be8046823b0b645f0410d856a09fc2fb81cf0d09023613f86a5021901f60008552808f24fc47c82a5117a011c2d3892c808f011c1eb88a500fa24240008187152e004c04688d31a0a26d43be854c808f0004009807d1212105447c8493030e2a5c47385c7122e011c51e86c30efe2fbc49f40478002171c009807d121210540c38a9711ce159402388d30e560824452407d829a01f45388b5505de047203ec00100260b0448b841b0b8e23e460288a5093a2a5c03e414d8002004c16089170836171c47c8c05114a127454b8353029a01f651e86c30efe01f4579414d8582156c0a6407d8002004c345807d127d05360ec8a78824b0004009818712121054395852d0b8d0476153800112ce074c60284a5048a0cea08dc941127224f449985510bda1b1a080c2a10d1103762ae842d0c5d01b602f851917e9017e0698001002613ac08e85cd0002009c009865d01ba017c30880d10c7a16f429387930f9e0894334405f823a1734036805f024a0934000802701ba1d8c3e787d30f421b14305811b0a7209ec080852719e2225c1128b5e8203093414a853480bf0004009851b00bd026e0a486b080bf026c00080130a3a147c330834712261fe452681f90ed604040a6865d00da0374013811d0b9a2c5c3e687cf0eba1c943c9859b109e23ac1d384c519de225c02f8527037e06b202fc185052e14d402f81b2835b0b143f289b111f610fc1414101815218f4080409b922604742e68001149a07e43b5811d004e004c28e851f1226053432e806d01ba026c0d685ff02030924293409b8ff2079432e87cf0fa61e4c362884f10d6064c2cd83a7041623ac0d88cef0e1e1c4c44b810101360614123822f05d20c52112c2df043b0ec416b86fd13bd07e600080130a3629340a681f78b22244a023c1bf1366145c5098397008d07d60d9831882a321fc62c414d8236243a092c11b115d0476488811b8a360004009410d96fa0ad457982890516332c1e740dd8d1627e206ccc1b188d033e0ab8aca8133142c4b5404f8c5a013a030c68505161afc34140498d620a2a021c62d08a900ce244864b128629ac40b894b08fa00cc0218359097e115c0d2811b021a0a2a021c585115d00ce019864b1286205c4a5847d00c20122019c64b102e252c02182b7128611f40678033024a054422d834d18fa32a2024c043056e01243ff81d503ee094c0878bfc80c3192c40b894b0086250c23e80e913ae243c0d282688093010c15b804900d202641a6806103a232a435b406183ea08740fb404986aa102c1d14033856e2cc2009c0130066095c48f4033949a246c48f80130b222462009c22b00261a9446d40138c9600cc463804911da33c4030804500262b941ac8242802700cc46382af002501c611285750746288c2f4401380e201244768aa1121600cc4638cf1113223f424b822b0d42061c03088b101ba247c491868b0686247430b87630e621f345af875d05be1cbc009407180c222c448f855b0b3a246a030c033118e0124476822b0d42248c18789b3058a06fc3f284a9136223f448581f905be0e5c2be82830b920d0c05b87c48093247c1878033118e0e1c02385b51161011e0df89b303f2011c08e89b680670d0c11586a112460c3c34580331216012444c806111fa061c206851280c30c3c024825d123e129455c88b1008a05a42da88ec809304a42568ab90092053406c403380e223f40198359058e0a8a019c07111fa08ac48f86a112461a2c1518b5500c2172444c89650fa61b140198a4d11610a8e03888fd08ba192c48d82a311da2b943ed8ac5034901c622e822b0d42248c31e825d123e1a2c27b8ac10f9a1d742898afd11320d0409488ed00e2166c48d40718252156c104807084731f2c431422b8d0a0b2c2ad8acf0d0608e428380fb161608aa165c91b15e61c5445842a38b36247a150c08701060252101c5f1043d015602a874283970b7411d800a838f2b440e0c0f1051506961ac839f07460fc45398971111505e635085aa80d7143403541398272072c035c7fb00d5058e203850082b31df40a3c73b01fd05162978144825f140c317407f80ce01fa085c02b08a9037615080a881a70e8448940d181a2042c0e080dd02b224f405480d306b223dc2da88bb0ff614340b1812f028e24cc0e984231301034e0e080dd02b21fec054850d02c604bc0698579036a1ee20a3c0a90b36167447b89f1117504be06e815902f219c40e087fb0152143416b80a90196051c165812e82f307040ac80dd0ff605e40544163815218b42ae855f0ada0f220acc10b038203740688159127a0cdc054855b0cea19dc49987e30b36088c5c888f682b302a40e080dd02b21f8c1f780cb01a2042c31780a90fc6156c4998163172223dc2cd893c82c7156c49981bd054622ea0acc68b01a2042c06988d1038203741d280a90cfa0b7c54082f500020d6c0ac88e5124215d42be84010c5a15742af81a508b2114405b80c708fa228c14b818502c61c9c3c1854309861512069c1c101a60372085c0dd096e037433680a90382071c02281690d9a156c054804502d2042c31741c780c202a20e0c0dd01a202a40e08c47038e284425789fa838f) (ReplayFast.packedGroup 6 0x460258bf2801b012c3308be10fa21e0c21b804b151a01b4000801309ee19840c6800d0a5601c2006c437009600342b384f70fa21e0c546806d0002004c32e84150f8e1c74264853b07ca18ec3e6875d087a0ca41e0805d06a1003627b806d0fa21e0c03884f70fa21e0c21b8a8d00da063429d84010a7e000400984150c761f343ae8441087a0d043618007080e00440c280f911aa00342304011949a0fe2006c363149a26e2003c4f70c76011c036802508fa0034008804b011a1a2c00380790f9a1f443c1853f031a01c42b4889d0b22226a03cc025011a193c34580470022000404e8012800f0094046864f0d1600440238001002610dc00387a900f2309c16f8281050e0a2c66f815080f3159c012808d0d16011c025847d00da000400984f70f9a1f443ae878300e2017602e8078800f159c012808d0c9e1a2c0238011086e12e40258387001a11f403680010026001c04ecc2705be26ec16b408d808e1422003c65d082a13dc31d84370f9a1f1c3ae86c30e3a2054220843d103214a426484cd01420f04194834b0aa204f4003873d0e121c0412c888f118a037c0964011804a0aec25a8011011a0b7c04e88d50d4a0c7c08989ca813b000411282e5118102360238025096a004447588f101ee003423e806d0002004c32e841509ee18ec21b866101461a4c6138ab50f9a1f1c3ae86c308ca1c7421e8b79003e13241e0832902be0384378873f0b220d2a008c04700da00040098011014613dc349855512ed0046023806d0002004c32e841509ee0b7c008868b01de028a008c025096a2bcc366400d804a011c00684d1011a12d400885c2811b02d4012847d008e01b400080130cba13dc31d84370972023404e8697156a061444e8649112d02d602380b5090a0b9416c809c8023169c051400d804a11f4023806d0002004c32e841509ee10dc2b380110d2601e416f80e5097203dc00680ef82b225da072c0010026011c036802508fa159c00880790d26105427b8387001a0b6404e82250e56121204ec39b11b100460128047086e028c00884b880f3197420a84f70c761a4c6138ab50f9a1f1c3e8875d0e3a1e0c220843d099213341e28977065205741a5809d0e790096023806d0002004c27b804b17e601e461380250fa21e0c0388977001a03dc24b8a9f07360632006c0e50c9200344784079808e01e205ac001044901e616f804b00da0004009865d082a13dc03c877d00ba1d6438e80fe80f30b7c00080130cba051a02ec2df17e601b40008013082a13dc31d807112ee017468282e5112204a446a405d80ba125c54f844100f222fa02ec0e508fe29d405b83b1118204a44474025808e012c5f9806d0002004c32e841509ee18ec61387cd0f8e1f443ae86c30e3a1e0c266807112ee017407786e3014e009422280b4804b159c03680010026341412c80e508fe009461f8327078a001a077c05d0ace011c0258bf30002004c61387d10f0601b427b807112ee1f34361875d0c76111405a8d050172039644b812911d502e623f8ba1004a0cac42d40b5918a045c460407189fa2a7c471405d8002004c023806d00960174038847f121e07dc48640718cba105427b8bf3184e1f1c38e84cd0f9a1d7431d8ab50882057403880e50dce027638080bc80bb000400980470cc2012c5f9825d0ade017414580db013a11fc50c409d984e1f3436180291431017615d82b900b9012e15a86a500c1011e02589ab0942011c55c844500bb0174038c8e311ba164446f405d97e60004009841509ee18ec02e87cd0fa61d743628419013a01c41728513051a00ea038c59d114d01765f9865d162e199c57b805d1799012e05a86a50d1612a423e84a1008e0004009865d09ee18ec3308549106e09cc013807101de1f442c0812709aa1e0c112804b05922c7c0b1843111dd02d60238837095212840388a0d024d01c600080130cba105427b863b086e19840d182d901dd011e25080010026011c0388aa101720b6415788e3112222fc68288e10eba1f342fe4071808e1b3454b8c0e808f011c038847d092e2ae427e889d0b3a2232038c697061e0004009865d082a13dc31d84370cc2123c0828045021a12a405a862d00e20d0421e875d0f9a2bdc61940b58002004c32e84f7130218bc23c855d0a32196407880b5052204ac11d8bd107a60b52086c697061e0004009865d086e0edc09384530a96224a082c2b9154214cc07981c681cb10543e687c70fa21d7438e87830882133454f89750142031205ec0a1027a04b205cc68b0e062fca023c2af085d007605c811d008e0004009812905b222944738463127e0074550829305722b1415788bd11a605a40c38909082a125c3958d05018214643b084790dfe1b140828b5f01b60b7c58d8290803b011c05c812901ca00742578abb008a069200ec0470252229448b848b01ca24d432480010026106c2e382d908c6239c08e8187121202f4395877f003a234a05cc0e5126a24b408e804700020434452812508fa12a425785c70152061c484833d05b2239c39588d3055e164405c41258cae0ae4304410d808e33bc30440e5808e04a402381250262011c0868125075a245c352846311ce24fc08e800101c9049608686a5114a239c08e804711a605340d68125079506b61bb8ac30c360e7433f83390089053648b8001021a)))) (q (q (ReplayFast.packedGroup 6 0x14640bb865909ca1ffc28380f514de1a0c15982ad022a046459e868b00ca24545a488e511a22bdc3e686c3169a0fcc5c040658002004c03e80330e321ed407e8b4d11b223141a381b680a7001c0008013128200fc06880ff0d121a0c3458053012208140ce865905220a24612891701ea036c15982ad056e00a45e28a9104a1014e02982910396014c03280071282069c45e829103c2168449a406580a60a2c07f868300ca0b5418d809e80cb03fc06880530d0600041038063018e005c0598a8a80a7000400e800701b603fc341868b0d12146406889410002033c11d82890526019416b8c670d62052c06e891710fe014c08c813b1211019600080cf04760a2410080ff0d061a2457f806506160ab44c3862f0aba03c41504065800e03fc3418001010e033c11d8aff11ce0a2414980db0d161a2428c894100ca055c17c83b9178a041465480ed023204ec0814105800e14644a08001114a0a844fe80f108e204840c34103922e014c48440ff81a203fc0818105183e002a082c0010d62018c0a4816e8207001c4a082910cd617dc179893481ff03440008091033a03fc148409185aa024416e40ff81a22b3449a800705e62502068c0070002020c068817702e61a1400582d7004e2bfc35440d18522034434483c702ea316a068c083010a03440998b0b0bf50346003828b010600642ae83c70d0a24fc0688575165a0b5407dc31b0d5103460038941069e16c447c40c7800e0a440f189d50d51027e00383b281370d9420d8978812f1a7c5af407f8002004a036c199042d017e0f888a8807713a446b40078002001c15c896d18fa0a2c00ec00b0d6200360318149156d001e003800d003a00ec4b789730fc60ffc1e382fd196e1ffa01dc01d001a0b6403f803b02ae017c5ef89df0d62072a01dc2d505ae052c3588096803b003416c8007013201fc00e803b00be0b5c06a814b0029017e0ab830a80772f7c01389de801b001c01d8625001a017c0788333166d017e065805f18ce022c19982b080bf031c16e400d800e1894065806d05b2277c14582bb02da003457584590c9e0ccc34286830266141a01dc06d003a00ec14881db16361abc0a480d5002900ee03682d9000e009c1448bdf057605b401d8aeb01e900ee66581770d11009e0ce809b163500760138013003a197416c8be1000e2c2c2b181df15560a245ef805f0ade0a4c15d80cf00f607ec0cc82df100a15dc53288370cca015c3e787310f2608b44c7803a80db001c350896f12e603fc55285f70a0e03ec58583c680af274c39d84eb162e00de30980d10991001e02b8105003a001c456832f05b2061c3888103120a01b41978037000e240c009865d0152027c3e3871d0b3a1334480812b00b6042c0054103800e015c45689050b6a167447481031201041607f810502161a843418973078e141a085c32f0979041628280fe80af19b400e8007120a0074003805711fe29342c8890080af00740038b1111ae0cbc009865d057202a45798ab902161a2c23e81870cce1f343618105149a0a2c47d805701b61924014410b800e0b7c17282871185040e52683ca81ff1a8405740f98c6e193207bc8bf0ca2235a077c3ab074e08da072c45902060d6c2b98cb0819b03746334049855a033402482d6818f2f940058b07020102d612d817080a31a8c12a86a300a1023e258808e8113139c22881868027004c49080891236166448f40998a1a0262048c14900290226044837905420244148817709ca2b34537858f0016158463340898026248401f87fd10f61a14344868b0bee1ffc48f815b007a242c019809105120a4414980db02e603a416b8ad511320b7c18d856311b61aa40c282fb150202d4463862f077a193420887b50f7e1f0407e89f30d8a022452981f48123004c490891f03b216cc458408f81960244047402b818e00ac168408d8196024404640df855a279406b8a58819f0b5404dc09b05b902d6009829d1241028e2ad862f08660d6408f8a130146110c3e58423019602d414889ad01e902d605a8359023e156c50f84b113de116a05ac43306b2047c50980a30886043c21983591426028c3e580cb048a2e6c52040a386b2032c0dc8a128143157c4f8409d8d222f14647811a811f032c228845506aa0324034408d8196042a03cc0a9120e10541b440758622058418c40718d1a04d2030c0750619017624f8cbb0936227402388f080af015c4808007126a1a84498805d15de135c365405d800e143c49a405791be017444e81790002246c49a84eb00ad017660288b5126204a43644057800224d4003890100ae11f4245849d121e23c421186570e160d645d4888b105e01fc28a855f0a061ec40f681c31721015e0c28931000e240402b853f0a8a0dc428c806d080223c42528423132e0e645d4888b0abe316202bc9310002246c32e877d13a61e3c49780270ec6173430880d10b79012e1d384ef0991011e31a808f09b500962518a4e801b05b422a800d08ad00460de8b90801b0f740678514800f001c0068011004a0aec14481d70516077c1fd883f1951009602b82bb0cfe0182008c007001a0aec34485f703ad0036003800d06f2001c0f7800d8002004c0068011184e0b7c10e863b09ee001c025800d00220004009865d0cc6172461382df0cc215bc04e837f05720b545e687cb16e5) (q (ReplayFast.packedGroup 6 0x1aea056c567010601f42e580168013007c00485b70201002600f8393001a172403f8a8b0612049400482ad04210026006801f0b920024351868b07262a2c184804100fe0494054841101622d541ab8341066232c440180ad09ce0a0414980c5010e009c029803d01fe2a0c4e08a9e818b0104054864d0f6e26d421e80f7112a23ec28d89fc8163003400f85c907262a2c184807f024a156c184857506622874058867d189e0a2a004c55b001215d2052c0830b9a01f200fc01f0231027e1f3841b06d61d1c3a4874f0dea038405284cd0996197c1df83ae803f045409988c1026a04c401a810b117e1a742bf803f00fe156c05188c3013e105401884e9057a1edc3da87bf136a03f43c1843d027614ec08388c5133a007c19383e7018904ee09988c1022a041c29341358152028c06c41338266233a062c4e9006a125434e8031118a149c1ea83d112ea0dac06286ed0e9104ce2d88034823b00fc640409f806a027c24a811d118504c6006801b8d461a0c34283ff13d2006c0ba87fe805f146c017404986120122025c65f009504a62608514824f1304288401589820052092c4c1086902e626083ba805f13a405c4021804200ba090c64317b903962138360801f003c0204049889e0392000c0010091012e20a804a823f032c0bf402588ba009208ec4230719046e28582be82330bc401a4117929a00f208ac9510069043610a809082172d2c0858299021a237c1498b0c8227167c46a410f8cc20032086c10b0532079a085cb4b0526253c58688ca81e315742af80f0820b01f4081c01d005716740484007800e00aa03cc00700f1036600380d88203001c0bd40ff800e09aa07dc00704d900160038004809b001c02640f5800e0bda039c00700e50376003868081a3001c5bb40cf800e13b2063c007167902ae0038b8080ef001c03b40a7800e2ef204fc007101502760038816812b001c1684091800e22ea044c0071021021e00388e4810b001c25d4083800e24e203ec007127901c6003894080bb001c47b4053800e2452020c007128500f60038906806b001c4684027800e228a00ec0071265005e003892a8027001c4a4400f800e01cc0238c78801b003c000800d0106004c14881db0476078416a82dd0dd6052400b4013800e003400d868b001e2cbc000807d019e08ec11e820505121a241498519003a03c43d180ed09b618bc236833300260224013827314c21f340d789eb0069009e003800f165e22944fe88e714421702009c007001e003400080cf040a08ec00e87a30a9207ec00d868b165e004c03e894112720d9c4998b170f9e1e4c2df85ed127900760068001019e08f4080401b8106021c0008683134a08f4067400d8002003400e8041034218bc00d800718fa0adc4c386850002009c51086a8801b003c0008291003607640e8800b01aa1bac0068016806b1c64419859300b9006e003817b001f003c148803516360b5416b823b165a01b400d81e30ab618bc2bd83310165006e003800f052200d458d82d504762cb403681fb05ae0a2c149805300fa076415582b713aa03545e2857d0aee1a4404f809d0ffe18b42f583ff07fa11ec00d8359051e031c60782e5024d006e0038499003500d60078291006a067411d8218806b003c145829100e2089c2f483df006a2c2c0ec80a7142500d6003800105ba03540488149002e02ac059809500e2089c2f483df0f620b7c007828b0526014c22c80850d2213ec155803d006a24f4499859d11750216007828b0522275418d8a03007a021436a4095800e01c411385e907be003c145805301522f1c13a827713ce15e2038c00705ba052416f800f05160a4c1488053000201f404a81a703b20aac15b89d503a207ac06a8bc50616027c348857d002e1ffc1ff83fd068202cc23d807100220a3c063c0070c3e1c643db89d3181e1b942d881dc80e3001c000833d0932031c38c87b713a6199c0388402818f001c49c893d07ee1884483409585ba003c148803d010a031c06a866b012a1a22063c007001e0a44042828b161607843ff83c701f61a12042c001010a021c04881e30bee156c14f403d85ba0a44000803d0122031c0438bdb03c500f606a803d12f9031e003828b01f62692053c2750471015e11f8100801f0004067800f0002015c11e8689054203c42378ad0806b01f401a87b713a62ba2032c55d066215ea02bc00b040e018c358400f80020104102800e808326b4048400f83f6003a01bc2d701ae315a00dc0010e321edc00d813511c206dc466401b8f1e274c0008013003613c402085cd0a49006e61986670ec60b94471400f800e000401382890526157c029807d00ca1a2434285eb0d1600dc00d80ed0d5228841548bc5001e2aac003807300022c9c38c87b7136a14a438c87b713a61d8c49885a11171003e0038939169224cc49e87630b9a003a00dc0070002009c144805300ca1a2434280370d16031c59e801a806f001c56686a902e627b200dc001004e0a24149819101b601f401b87190c621edc3da89d301fa015c48883470035015e06d80010052004a00dc0db00021d8c00d4037800e00040098811127224545a4826b08362d343b286c30e76015c26684c9006e17542dd8753027e029c07740c7800e11f440b89431702045405181a480cb001c000802705120a4c06d801300fa) (ReplayFast.packedGroup 6 0x1c316804c800f009400b80630022028c2d580070fc619cc02881090085001e00b8359006a19f45c6845905fe12c41228c6b000d009600b8063014616ac01a801f00fe042c01f866f0ce2009401980f90f6a03f403480cb14d600a406d801480d32e3425882ce80c7018c03480630b3e06a2034c2c311e1018e00b8035003e2a2c21180cb14d600cc03189908033096405a40178026005c211805b00fe03d40658099003200d4536837501721ffc0ef8b0b051213940748173135a1a1403d8095066a1eec11a8671072a07ca00ac07f0522067458d82dd05fe035400a40638f6a03f4016c07f007e00a406d8b0a802f005c07a811b1502128c028802c802f018c009807d002e016c31785630ac2002c63389d70b520242031cba7006600d406c810b0c9a1ed407e807f023a036c00989d70201016600f8293052a01dc14440578c4618a426740438fc6026403d8cb703c500d601a87e3089e0c1c0dd8100806b02c417d80570ca219e433e82cf02362aac25185e70086023410d8221006a067c33f82410cb1015e32880f480a3051465b86590c363322024c0b3001500b62f3802c806b128c211847508e60dbc62c811b006a2aac40181a105a900d6251842308ea11cc1b78c5900c601fc5e780eb002a31fa016c0690fc611540a9867c805716742cc809080230044219862e8023003403580a104de157406487fb002100262e480ad002e0294038802b00120174008c359005a038c00880a100d609e402b857d011e2e6c62c81a700da0b72016c35900a200b4084803500321574312403580a200d418480f6806b01444c080070092116404a850b0516022c19a4007800e31a2016c35900fe108c251809d130220bc016809501ca0702016c4a3138a0dbc08f4009801200742cd807c8057002400e807d0056166c02e402b815a00b403f80830cbe002400e855100fa17442e78059007a13a420a80a9014a01c41c380970056009c03980ab0f92021c06e809b030a00d40378085088101be03f851f004e00f427484150cbe022405f806f01261c043a080bd06960eac267403580fe00f4274841501521dcc3bb875d0d8a00d422040ab80fe020c28c809b0d4602ba04dc03d09d202a4044808701ba026c062877d0e760152015c01d005601f204bc009015a00b403f80830cbe00742a8807d0ba2173c02c80a500e2025c055802b80ce03ec01540ab80fe00f427484150152197c0138073087a1d644da871d0efa2f4409589e90137021c06e8a9e812f002400e80ad005a01fc041865f0aa201f42e885cf00b200f427484150152029403885190f92021c06e8067004e01cc0c2843d010b26d43be86070a8900d6013803d0112030405f80350122063c04b4067895603b4087837303b6332202ac4150cbe13245e883ab00a9016601e84e9082a02a400e808900a603fc06880c70082016416987730dc6019c5e88759070e110402ac34b027a0152033c0ff00ba014c055809a80b3031c020862a8013002405680170b92029403880670ab617242bd803900fe18bc1c98085024a01640e180630446049c33e40858726156c31785c900a2042407b40678072156c2bb831d0d46156c03f862f00ce065c53686870b12093c66b809480cf070c065806700c6049c20b40398ab602140cd81d912aa15d41968039049d002612e8008810b157c57a40578aba0d4c2ba404f877a041c1e140458ca20bec291402d810a015c28c8045009e0384056802d00120412016c01704ba025407982890d122a2c4c0802c810b015c28c804500fe0384043804f004e061406e80ad002e021401e807309d200d468289b50efa1514303807c806b005c01a82ab085d0216211800d0c5e2a2c344813903160ff46254057808a013c07080ad002e172402b8423010a003431780f105160a4404a81eb027215f451d835b08962a12042c04500ae108c056801704ba002400e8085025e08c2042c07f0b920244042809d8846128c1ac8bad031220bc227811100ce04a2042c5a300b9015e03f80e1010e013c01380dd0c2a188c01e8073018a13a454f80c10efa00d439d8bd102562794006404580fe013c01380e101ba021c30e86290c2a02b400b85c900a603fc04e8057007a021406284e9153e02dc060877f006a1d74361823100122bf422f8045003a0d041b18365073e017202bc00d0ca201f407b862f151626042ae801d0b360174067805704f207545cd800a819f16ac03d8291019e0bfc3398bcf04dd03de0658449032e06d404a8288809f02b400b85c901ee00f4027800d021301fc084862f0196112404c8197033219f414882dd05fe03a400a41098ab615742af8ca905160a4415b805780ae078a027c423094e2da40768659052208ec00682d50c5e2a041ad804e81ef038405680170b9210dc07b849300820174084849300ba10dc02080470209043e26d8b668213156c0f483770211041e0fd8a8105a903de07b8a390726041207bc10f00e203dc01a82fb000103de07f805301c2037404380830112266407b807d0ba2173c03740f781fe038406e808700a6266412d8259010602240b580f70ba201f207bc25b04b203fc029808900fe187431486150c4613a407784c90ee61d7436183270879038600685c914a1035e17d8aa713ca035c140828505560712062c41509d20ed454f40b185f6))) (q (q (ReplayFast.packedGroup 5 0xb9c01880370c3200cc3c887950f2e1d7438d820d087a110401184cf0072099c1c9821f032a073400e40338cbe00ca01cc65f01de133c14d81c8806f01fc041865f0012105404480350aa2155c2ac801d0726005a01ac65f0dc21e4c019c5bf04061712018c41504b6096413180ef08822d3c02b402f80fe197c39d878f00422f442ac8519159216fa016c0ef004a00b4202834516fe1d741e6402d8cbe020407381410e0e17c409685bd0536133a012c08300121a7c0448171000a024c12385f1080a182a010c415136a110421e820d0e76197c0128b7f0041005e274808900a603fc51280170ee61d943be875d005d009632f8415136a1cec106844102e203bc3828166802f26d400b820d04c1008e27484150882022402980ff181a009402a40138026008c0f388de8047001c05480010216037432687b700fe00dc20a802d002600fc01c8599000e02a4000801f0216037432687bf0f0601fc01b84e9007e004c3db802d082a00e41af803101760b9c4da8d0513ee008c497889d0066197c1f687530ab205c409b82290cb200d201cc5dd126100de0098007129900b6009802d064624da016c001003e037403f810b0026001c054864d0f6e1efc3c1802d05ce26d44cf84e91a0a006428c851b006e166444e8035121d00de28c88a101a600d6033833e805b001c08b40138726003c000807f000e2a2c02d812506ba002c01c80b304720192007c013001e001c000801f00fe00f427480dd010e0e4c02980ff0bca009c0aa8100801f001c0168041001e0e4c530402d80260004085807f000e02a42bf8037006a00ec46e80dd057a1edc3da87bf136a1cec07e878305ce00b41c9890c807700d400380010216007c05480dd0c9a1edc4da803700fe010c01d88e300be05542a740438c9a1edc4da87bf0f061ed439d85a501fa15fc03f82e7072600b44894035800e00d447f403787260cf201ac0070b4a2412015c00707260102000c001005500ce3df87830f6a03f43db873b136a237c48782e70059000600382fb00020b5416b8037008a037c036897f04760a840668290805b13a421e8441007e146c4ce811d10b60f441938389013d00ae00382fb0002035a012c4f506d9006639d865f082a132400b83ab00321c1200bc415136a1cec22080bd17a1004620a84f31989001e06e8017000e0094051801d00fa00440154025800e017403e80250b360072012c017000e01f402e8a8b0846032c0e985b50121001e0038017004a238c051859911bd009600380250226237a012c00711aa0e4c0038035003e042c24d80f90f6a03f400b88d9151600b40654007802e018c0518359004a) (ReplayFast.packedGroup 4 0xc0c88007015201fc000801f0026021c01e807d001e0374002879d0efa0b9c274835f0ace008c00880190106002420a808902420304013800b004a0e4c545802100b60cc40244025803a031c2ce8a390121008600780010ab608243dc400b8ab2197c01a86e303261c82001c007015201fc000801f0026021c01e807d001e0374002879d0efa0b9c274835f0ace008c00880190106197c20a80890016000c05d820d02421d643b080590f1a1ca42a885ed009e083a005c083004a155c00540198c4e096c12c800a802301fc041865f001213a40c18011018625d43ac876101fe1e340a18393098e213c00e400b810600242748415011200b2002c0a90ace00f4011808300fe13a420a89b51a0a1104013800b0496008412f800500ea2ec4173400584b2020c03f84e90112006428e8004804327dc03f80a9035602441048a39003a031c03c400580fe10544da8441041a1e3c041865f00120224313826500321b6428c81fd0d1200142f583ab0b79002e03f84e9082a26d4220843d00221e3c39d80230106197c004808900420644017851f02fa0b9c02584cd0f0e015409581650d8a16d4005831304fa0242017c55900fe197c01981fb03fe0b7410f856a804701fc041865f001213a420a808905be0b8c17082d705aa04ac0fd802f0efa)) (q (ReplayFast.packedGroup 3 0x1c039804118f200ac0768067015e005414886590a5e136c11d82d50c5e11dc16e8671150219cc2ae8b21029e02e41ca8122800701fc00980830cbe0024003803d09d2037403e8415010e003c2b38001003e02a401180050e621d943be82e706be0044005800304960c64188818500c208cc01381fd0032048405d801d0042156400b401d80fe020c32f80090c3200942df82090f22024439281aa802f01fc041865f0012105404480210aa2155c00e818107261c1c0968016804309c42df40198c4e16fc3c887970eba33ac109400b810e007c03f829300b2029c14b810d051615fc0138a3901b6009401480528007) (ReplayFast.packedGroup 1 0x3400d800100fa000c0038073008200f4249805d008e0e4c0814001800611f4007800100fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h52 h91 h93 h117 h120 h122 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u93 Z1032 93),Z2011,Z2863⟩,⟨⟨(R u71 Z310 71),(R Z4007 u120 120),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1318 u89 89) u122 122),Z2225,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z548,Z4117,Z548,Z548⟩,Z1520,Z2360,Z3441⟩,⟨(R u48 Z752 48),Z1794,Z2620,Z3761⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3945,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1099 70),(R u57 Z2081 57),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z373 1),(R Z4028 u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1392,Z2243,(R u127 Z3291 127)⟩,⟨⟨Z574,Z4137,Z574,Z574⟩,(R Z1637 u95 95),(R u48 Z2387 48),Z3563⟩,⟨(R u65 Z837 65),(R Z1850 u116 116),(R u52 Z2656 52),Z3829⟩⟩,⟨⟨⟨Z164,Z3967,Z164,Z164⟩,(R Z1158 u95 95),Z2140,(R u57 Z2955 57)⟩,⟨⟨Z437,Z4051,Z437,Z437⟩,Z1414,Z2276,Z3335⟩,⟨⟨(R u6 Z650 6),Z4165,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1693,(R u48 Z2459 48),Z3635⟩,⟨Z889,(R u6 Z1912 6),Z2723,Z3864⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3989,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1274,Z2192,Z3158⟩,⟨⟨(R Z495 u27 27),(R Z4097 u117 117),(R Z495 u27 27),(R Z495 u27 27)⟩,Z1492,(R Z2326 u125 125),Z3386⟩,⟨(R u7 Z694 7),Z1744,(R u121 Z2528 121),Z3715⟩,⟨(R u91 Z942 91),(R u70 Z1951 70),Z2797,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3929 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1057,Z2034,(R u52 Z2878 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4011,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),(R u48 Z2229 48),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z552,Z4121,Z552,Z552⟩,Z1526,Z2365,Z3458⟩,⟨Z771,Z1800,(R (R Z2642 u116 116) u123 123),Z3778⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3953,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z396 65),Z4035,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1402 91),Z2257,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z579,(R Z4149 u120 120),Z579,Z579⟩,(R u1 Z1647 1),Z2421,Z3570⟩,⟨Z854,Z1866,(R u52 Z2660 52),Z3833⟩⟩,⟨⟨⟨Z190,(R Z3971 u120 120),Z190,Z190⟩,Z1174,Z2148,(R u57 Z3013 57)⟩,⟨⟨Z454,Z4056,Z454,Z454⟩,Z1418,Z2297,Z3351⟩,⟨(R u70 Z667 70),Z1707,(R u57 Z2490 57),Z3651⟩,⟨Z897,(R u6 Z1923 6),Z2753,Z3874⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3993,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1290,Z2197,Z3182⟩,⟨⟨(R u91 Z506 91),Z4102,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1497,(R u48 Z2330 48),Z3415⟩,⟨(R u7 Z703 7),Z1763,Z2547,Z3721⟩,⟨Z972,(R u7 Z1967 7),(R (R Z2803 u117 117) u120 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1077 6),Z2064,(R u57 Z2916 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4019,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z2233,Z3277⟩,⟨⟨Z557,(R Z4127 u117 117),Z557,Z557⟩,Z1609,(R Z2377 u112 112),Z3491⟩,⟨Z792,Z1827,(R u52 Z2648 52),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3957,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),(R u121 Z2107 121),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z409 65),Z4039,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u91 Z1406 91),Z2264,Z3320⟩,⟨⟨(R u93 Z616 93),(R Z4154 u120 120),(R u93 Z616 93),(R u93 Z616 93)⟩,(R u65 Z1675 65),(R u127 Z2427 127),Z3615⟩,⟨Z868,Z1880,(R u52 Z2664 52),Z3840⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3975,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1190,(R Z2164 u122 122),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z463,Z4060,Z463,Z463⟩,Z1427,Z2303,Z3373⟩,⟨(R u70 Z674 70),Z1725,(R u57 Z2499 57),Z3670⟩,⟨(R u91 Z926 91),(R u70 Z1938 70),Z2757,Z3878⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3997,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1294,Z2214,Z3199⟩,⟨⟨(R u91 Z516 91),Z4107,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u93 Z1509 93),Z2335,Z3424⟩,⟨(R u71 Z721 71),Z1775,Z2577,Z3735⟩,⟨(R Z999 u116 116),(R u71 Z1991 71),Z2810,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4023,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1388,Z2239,(R u48 Z3281 48)⟩,⟨⟨Z563,Z4133,Z563,Z563⟩,Z1613,Z2382,Z3512⟩,⟨(R u65 Z824 65),(R Z1846 u116 116),(R u52 Z2652 52),Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),Z2124,(R u57 Z2951 57)⟩,⟨⟨Z424,(R Z4044 u120 120),Z424,Z424⟩,(R u91 Z1410 91),(R Z2271 u112 112),Z3327⟩,⟨⟨(R u93 Z625 93),(R Z4159 u117 117),(R u93 Z625 93),(R u93 Z625 93)⟩,(R u65 Z1682 65),(R u48 Z2444 48),Z3619⟩,⟨Z880,(R (R Z1902 u69 69) u117 117),Z2703,Z3860⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3981,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1225 57),(R Z2168 u122 122),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),Z2315,Z3380⟩,⟨Z682,Z1733,(R u57 Z2506 57),Z3707⟩,⟨(R u91 Z933 91),(R u70 Z1946 70),Z2767,Z3896⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4003,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1309,(R Z2221 u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z528,Z4111,Z528,Z528⟩,(R u93 Z1513 93),(R u48 Z2342 48),Z3433⟩,⟨Z739,Z1783,(R (R Z2591 u116 116) u122 122),Z3756⟩,⟨(R Z1003 u116 116),(R u71 Z2000 71),(R u127 Z2850 127),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3926,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u93 Z1035 93),(R u48 Z2019 48),(R u52 Z2865 52)⟩,⟨⟨(R u71 Z311 71),(R Z4008 u120 120),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1319 u89 89) u122 122),Z2226,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z549,(R Z4118 u117 117),Z549,Z549⟩,Z1522,Z2361,Z3443⟩,⟨(R u48 Z755 48),Z1795,Z2636,Z3762⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3946,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),(R u121 Z2093 121),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z376 1),Z4029,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1393,Z2251,(R u127 Z3294 127)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,(R Z1638 u95 95),(R u48 Z2389 48),Z3564⟩,⟨(R Z840 u89 89),(R Z1851 u116 116),(R u52 Z2657 52),Z3830⟩⟩,⟨⟨⟨Z187,Z3968,Z187,Z187⟩,Z1163,Z2141,(R u57 Z2956 57)⟩,⟨⟨Z440,Z4052,Z440,Z440⟩,Z1415,Z2278,Z3337⟩,⟨Z656,Z1695,(R u48 Z2460 48),Z3641⟩,⟨Z892,(R u6 Z1915 6),Z2724,Z3866⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3990,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1275,Z2193,Z3179⟩,⟨⟨(R Z500 u27 27),(R Z4098 u120 120),(R Z500 u27 27),(R Z500 u27 27)⟩,Z1493,(R Z2327 u125 125),Z3388⟩,⟨(R u7 Z697 7),Z1746,(R u121 Z2529 121),Z3716⟩,⟨Z947,Z1952,(R (R Z2800 u117 117) u120 120),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3930 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1063 6),Z2038,Z2883⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),(R u48 Z2230 48),Z3264⟩,⟨⟨Z553,Z4123,Z553,Z553⟩,Z1533,Z2372,Z3472⟩,⟨(R Z787 u112 112),Z1801,(R (R Z2644 u116 116) u123 123),Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3954,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1116 7),(R u121 Z2102 121),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z399 65),Z4036,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1403 91),Z2258,Z3317⟩,⟨⟨Z580,Z4150,Z580,Z580⟩,(R u1 Z1656 1),(R u127 Z2422 127),Z3602⟩,⟨Z856,Z1869,(R u52 Z2661 52),Z3835⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3972 u120 120),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1178,Z2154,Z3052⟩,⟨⟨Z457,Z4057,Z457,Z457⟩,Z1419,Z2298,Z3352⟩,⟨(R u70 Z668 70),Z1716,(R u57 Z2493 57),Z3656⟩,⟨Z898,(R u6 Z1924 6),Z2754,Z3875⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3994,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1291,Z2198,Z3183⟩,⟨⟨Z507,Z4103,Z507,Z507⟩,Z1500,(R u48 Z2332 48),Z3417⟩,⟨(R u7 Z706 7),Z1769,Z2566,Z3722⟩,⟨Z979,(R u7 Z1973 7),Z2806,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3934,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1079,(R u57 Z2067 57),(R u57 Z2917 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4020,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1375,(R u48 Z2234 48),(R u48 Z3278 48)⟩,⟨⟨Z560,(R Z4128 u120 120),Z560,Z560⟩,Z1610,(R Z2378 u112 112),Z3495⟩,⟨(R u1 Z798 1),Z1829,(R u52 Z2649 52),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3958,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1130 7),(R u121 Z2109 121),(R u57 Z2948 57)⟩,⟨⟨(R u65 Z412 65),Z4041,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1407 91),Z2265,Z3321⟩,⟨⟨(R u93 Z618 93),Z4155,(R u93 Z618 93),(R u93 Z618 93)⟩,(R u65 Z1676 65),(R Z2430 u112 112),Z3616⟩,⟨Z873,Z1883,(R u52 Z2665 52),Z3854⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3976,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1194,Z2165,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z466,Z4061,Z466,Z466⟩,(R u93 Z1462 93),Z2306,Z3375⟩,⟨(R u70 Z676 70),Z1727,(R u57 Z2502 57),Z3674⟩,⟨Z928,(R u70 Z1940 70),Z2758,Z3879⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3998,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1295,(R Z2217 u123 123),Z3200⟩,⟨⟨(R u91 Z519 91),(R Z4108 u117 117),(R u91 Z519 91),(R u91 Z519 91)⟩,(R u93 Z1510 93),Z2336,Z3427⟩,⟨(R u71 Z723 71),Z1777,Z2586,Z3737⟩,⟨(R Z1000 u116 116),(R u71 Z1993 71),Z2812,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4025,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1389,(R u48 Z2240 48),Z3282⟩,⟨⟨Z567,Z4134,Z567,Z567⟩,Z1626,(R u48 Z2383 48),Z3528⟩,⟨(R u65 Z828 65),Z1847,(R u52 Z2653 52),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3962,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),Z2130,(R u57 Z2952 57)⟩,⟨⟨Z431,Z4045,Z431,Z431⟩,(R u91 Z1411 91),(R Z2272 u112 112),Z3328⟩,⟨⟨(R Z628 u69 69),(R Z4160 u117 117),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1684 65),(R u48 Z2456 48),Z3620⟩,⟨Z882,(R (R Z1904 u69 69) u117 117),Z2706,Z3861⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3982,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1226 57),(R Z2169 u122 122),(R u57 Z3110 57)⟩,⟨⟨Z474,Z4093,Z474,Z474⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2317,Z3382⟩,⟨Z686,Z1736,(R u121 Z2516 121),Z3708⟩,⟨(R u91 Z935 91),(R u70 Z1947 70),Z2768,Z3898⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4004,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1312,(R Z2222 u123 123),(R Z3208 u125 125)⟩,⟨⟨Z533,Z4113,Z533,Z533⟩,(R u93 Z1514 93),(R u48 Z2343 48),Z3434⟩,⟨(R u48 Z746 48),Z1784,(R Z2592 u122 122),Z3758⟩,⟨Z1004,(R u71 Z2002 71),(R (R Z2855 u117 117) u120 120),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3927,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u93 Z1041 93),(R u48 Z2025 48),Z2869⟩,⟨⟨(R u71 Z312 71),Z4009,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1320 u89 89) u122 122),Z2227,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z550,(R Z4119 u120 120),Z550,Z550⟩,Z1523,Z2362,Z3445⟩,⟨(R u48 Z758 48),Z1798,Z2639,Z3763⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3947,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1102 70),(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z379 1),Z4030,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1394,Z2252,(R u127 Z3297 127)⟩,⟨⟨Z577,Z4147,Z577,Z577⟩,Z1640,Z2395,Z3566⟩,⟨Z845,Z1852,(R u52 Z2658 52),Z3831⟩⟩,⟨⟨⟨Z188,(R Z3969 u117 117),Z188,Z188⟩,Z1168,Z2143,(R u57 Z3001 57)⟩,⟨⟨Z442,Z4053,Z442,Z442⟩,Z1416,Z2287,Z3339⟩,⟨(R u70 Z661 70),Z1698,(R u48 Z2461 48),Z3642⟩,⟨Z894,(R u6 Z1918 6),Z2725,Z3868⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3991,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1277,Z2194,Z3180⟩,⟨⟨(R u91 Z503 91),Z4099,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1494,(R Z2328 u125 125),Z3390⟩,⟨(R u7 Z700 7),Z1754,(R Z2537 u117 117),Z3718⟩,⟨Z951,(R u7 Z1962 7),(R (R Z2801 u117 117) u120 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3931 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),(R (R Z2061 u112 112) u120 120),(R u57 Z2914 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4015,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2231,Z3275⟩,⟨⟨Z555,Z4125,Z555,Z555⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),Z2374,Z3486⟩,⟨(R Z789 u112 112),Z1804,(R (R Z2645 u116 116) u123 123),Z3801⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3955,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1118 7),(R u121 Z2104 121),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z403 65),Z4037,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1404 91),Z2259,Z3318⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4151,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u65 Z1670 65),(R u127 Z2424 127),Z3611⟩,⟨Z860,(R Z1874 u5 5),(R u52 Z2662 52),Z3837⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3973,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1181,Z2158,Z3075⟩,⟨⟨Z459,(R Z4058 u117 117),Z459,Z459⟩,Z1420,Z2299,Z3359⟩,⟨(R u70 Z670 70),Z1721,(R u57 Z2496 57),Z3661⟩,⟨Z911,Z1926,Z2755,Z3876⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3995,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1292,Z2203,Z3184⟩,⟨⟨(R u91 Z510 91),Z4104,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1506 u29 29),(R u48 Z2333 48),Z3420⟩,⟨(R u71 Z714 71),Z1773,Z2573,Z3724⟩,⟨Z991,(R u7 Z1976 7),Z2807,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R u57 Z2070 57),(R u57 Z2918 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4021,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1386,(R u48 Z2235 48),Z3279⟩,⟨⟨Z561,Z4129,Z561,Z561⟩,Z1611,(R Z2379 u112 112),Z3498⟩,⟨Z814,Z1832,(R u52 Z2650 52),Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3959,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1139 71),Z2112,(R u57 Z2949 57)⟩,⟨⟨(R Z417 u89 89),Z4042,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u91 Z1408 91),Z2269,Z3323⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,(R u65 Z1679 65),(R u48 Z2437 48),Z3617⟩,⟨Z875,Z1889,(R u52 Z2666 52),Z3858⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3979,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1212 u120 120),(R Z2166 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z468,Z4090,Z468,Z468⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z2309,Z3376⟩,⟨(R u70 Z677 70),Z1730,(R u57 Z2503 57),Z3690⟩,⟨(R u91 Z929 91),(R u70 Z1941 70),Z2762,Z3881⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4001,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1306,(R Z2219 u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z522,(R Z4109 u120 120),Z522,Z522⟩,(R u93 Z1511 93),(R u48 Z2340 48),Z3430⟩,⟨(R u71 Z727 71),Z1778,(R (R Z2588 u116 116) u122 122),Z3739⟩,⟨(R Z1001 u116 116),(R u71 Z1994 71),Z2813,Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,(R u70 Z1095 70),(R u57 Z2078 57),(R u57 Z2922 57)⟩,⟨⟨Z368,Z4026,Z368,Z368⟩,Z1390,(R u48 Z2241 48),(R u48 Z3283 48)⟩,⟨⟨Z568,(R Z4135 u117 117),Z568,Z568⟩,(R Z1634 u95 95),(R u48 Z2384 48),Z3534⟩,⟨(R u65 Z830 65),(R Z1848 u116 116),(R u52 Z2654 52),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3965,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1152 71),Z2138,(R u57 Z2953 57)⟩,⟨⟨Z433,Z4046,Z433,Z433⟩,Z1412,(R Z2274 u112 112),Z3331⟩,⟨⟨(R u6 Z638 6),(R Z4162 u120 120),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u65 Z1685 65),(R u48 Z2457 48),Z3632⟩,⟨Z884,Z1905,Z2721,Z3862⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3983,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1269,Z2170,(R u57 Z3111 57)⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R Z2323 u125 125),Z3384⟩,⟨(R u7 Z688 7),Z1741,(R u121 Z2522 121),Z3710⟩,⟨Z937,(R u70 Z1949 70),Z2776,Z3900⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4005 u117 117),(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1316 u89 89),Z2223,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z534,Z4114,Z534,Z534⟩,(R u93 Z1516 93),(R u48 Z2345 48),Z3437⟩,⟨(R u48 Z749 48),Z1786,(R (R Z2593 u116 116) u122 122),Z3759⟩,⟨Z1008,(R u71 Z2003 71),(R u52 Z2860 52),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1053 u69 69) u117 117),(R u48 Z2028 48),(R u52 Z2871 52)⟩,⟨⟨(R u71 Z313 71),Z4010,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1356 91),(R u48 Z2228 48),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,Z1525,Z2363,Z3446⟩,⟨Z760,Z1799,(R (R Z2641 u116 116) u123 123),Z3764⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3948,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1103 70),(R u121 Z2098 121),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z385 1),Z4032,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1395,Z2253,Z3303⟩,⟨⟨Z578,(R Z4148 u117 117),Z578,Z578⟩,(R u1 Z1644 1),(R u127 Z2420 127),Z3569⟩,⟨Z847,Z1860,(R u52 Z2659 52),Z3832⟩⟩,⟨⟨⟨Z189,(R Z3970 u117 117),Z189,Z189⟩,Z1172,Z2145,(R u57 Z3002 57)⟩,⟨⟨Z451,Z4054,Z451,Z451⟩,Z1417,Z2291,Z3341⟩,⟨(R u70 Z664 70),Z1704,Z2488,Z3644⟩,⟨Z896,(R u6 Z1920 6),Z2726,Z3873⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3992,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1286,Z2196,Z3181⟩,⟨⟨Z504,Z4100,Z504,Z504⟩,Z1496,Z2329,Z3412⟩,⟨(R u7 Z701 7),Z1760,Z2541,Z3719⟩,⟨(R u52 Z967 52),(R u7 Z1965 7),(R (R Z2802 u117 117) u120 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3932 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),(R (R Z2062 u112 112) u120 120),(R u57 Z2915 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4016,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),Z2232,(R u48 Z3276 48)⟩,⟨⟨Z556,Z4126,Z556,Z556⟩,Z1587,(R Z2376 u112 112),Z3488⟩,⟨(R Z790 u112 112),Z1821,(R Z2646 u123 123),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3956,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1124 7),(R u121 Z2106 121),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4038,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1405 91),Z2263,Z3319⟩,⟨⟨(R u93 Z612 93),(R Z4153 u117 117),(R u93 Z612 93),(R u93 Z612 93)⟩,(R u65 Z1673 65),(R u127 Z2425 127),Z3613⟩,⟨Z863,(R Z1875 u5 5),(R u52 Z2663 52),Z3839⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3974,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1186,Z2161,Z3097⟩,⟨⟨Z460,(R Z4059 u120 120),Z460,Z460⟩,Z1421,Z2301,Z3372⟩,⟨(R u70 Z673 70),Z1722,(R u57 Z2497 57),Z3663⟩,⟨(R Z919 u27 27),(R u70 Z1935 70),Z2756,Z3877⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3996,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1293,Z2209,Z3198⟩,⟨⟨(R u91 Z512 91),Z4106,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u93 Z1508 93),Z2334,Z3422⟩,⟨(R u71 Z717 71),Z1774,Z2574,Z3733⟩,⟨Z998,(R u71 Z1988 71),Z2809,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R u57 Z2072 57),(R u57 Z2919 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4022,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1387,(R u48 Z2236 48),(R u48 Z3280 48)⟩,⟨⟨Z562,Z4130,Z562,Z562⟩,Z1612,(R Z2381 u112 112),Z3510⟩,⟨(R u65 Z821 65),Z1840,(R u52 Z2651 52),Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3960,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),Z2117,(R u57 Z2950 57)⟩,⟨⟨Z421,(R Z4043 u117 117),Z421,Z421⟩,(R u91 Z1409 91),(R Z2270 u112 112),Z3324⟩,⟨⟨(R u93 Z622 93),(R (R Z4158 u117 117) u120 120),(R u93 Z622 93),(R u93 Z622 93)⟩,(R u65 Z1681 65),(R u48 Z2439 48),Z3618⟩,⟨Z878,(R (R Z1901 u69 69) u117 117),(R u52 Z2667 52),Z3859⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3980,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1213 u120 120),(R Z2167 u122 122),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2311,Z3378⟩,⟨(R u70 Z679 70),Z1731,(R u57 Z2505 57),Z3696⟩,⟨Z931,(R u70 Z1944 70),Z2764,Z3895⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4002,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1307,(R Z2220 u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z527,Z4110,Z527,Z527⟩,(R u93 Z1512 93),(R u48 Z2341 48),Z3432⟩,⟨(R u71 Z730 71),Z1780,(R (R Z2589 u116 116) u122 122),Z3741⟩,⟨(R Z1002 u116 116),(R u71 Z1999 71),(R u127 Z2849 127),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3944,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z370 1),(R Z4027 u117 117),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1391,(R u48 Z2242 48),(R u48 Z3284 48)⟩,⟨⟨Z569,(R Z4136 u120 120),Z569,Z569⟩,(R Z1636 u95 95),(R u48 Z2386 48),Z3550⟩,⟨(R u65 Z834 65),(R Z1849 u116 116),(R u52 Z2655 52),Z3828⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R u71 Z1155 71),Z2139,(R u57 Z2954 57)⟩,⟨⟨Z434,Z4050,Z434,Z434⟩,Z1413,(R Z2275 u112 112),Z3333⟩,⟨⟨(R u6 Z647 6),(R Z4163 u120 120),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1687,(R u48 Z2458 48),Z3633⟩,⟨Z886,(R u6 Z1909 6),Z2722,Z3863⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3984,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1272,Z2191,(R u57 Z3122 57)⟩,⟨⟨Z481,Z4096,Z481,Z481⟩,Z1481,(R Z2325 u125 125),Z3385⟩,⟨(R u7 Z691 7),Z1742,(R u121 Z2523 121),Z3713⟩,⟨(R u91 Z939 91),(R u70 Z1950 70),Z2796,Z3902⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4006 u117 117),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1317 u89 89) u122 122),(R u48 Z2224 48),(R u127 Z3245 127)⟩,⟨⟨Z537,Z4116,Z537,Z537⟩,(R u93 Z1517 93),Z2348,Z3439⟩,⟨Z751,Z1789,Z2594,Z3760⟩,⟨Z1017,(R u71 Z2004 71),Z2862,Z3922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
