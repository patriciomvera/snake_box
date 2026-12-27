import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2223158 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 8560081976655523119240) (lf 123155503644696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118210990497987) (lf 1612349146718330950)) (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 138550948364346) (lf 62126769446953) (lf 62126769446953)) (lf 16040730831) (lf 139104127590605)) (node (node (lf 88520954929301) (lf 3359103) (lf 88520954929301) (lf 88520954929301)) (node (lf 864792845495894168) (lf 139653278580836) (lf 864792845495894168) (lf 864792845495894168)) (lf 66526426767385) (lf 8120901689)) (node (node (lf 123705863954585) (lf 14362001415) (lf 123705863954585) (lf 123705863954585)) (lf 9371810785588751548590) (lf 52232909938767) (lf 141304358969585))) (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 129204361715875) (lf 123156577386536) (lf 129204361715875) (lf 129204361715875)) (lf 128106595147913) (lf 66528037642341)) (node (node (lf 1234000593027235859) (lf 3318163) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 50031738707987) (lf 1089588) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026781) (lf 136904298930377) (lf 2089147)) (node (node (lf 11476983971) (lf 16912449543) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268019740704) (lf 140202699612375) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 3506491) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906250925) (lf 15301640244) (lf 15906250925) (lf 15906250925)) (lf 981897982156300482) (lf 136904835670185)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (node (lf 104465886920854) (lf 136353669906516) (lf 104465886920854) (lf 104465886920854)) (lf 120960574849172) (lf 111225898279995991998988336)) (node (node (lf 12684861589) (lf 15033475168) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 1810525) (lf 1720445434923434078)) (node (node (lf 56627600613411) (lf 13422960712) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933327044768) (lf 53332555800609) (lf 3195149))) (node (node (node (lf 1679493) (lf 3260741) (lf 1679493) (lf 1679493)) (node (lf 11879702695) (lf 128655075131446) (lf 11879702695) (lf 11879702695)) (lf 15906480325) (lf 62129722712109)) (node (node (lf 118209782161559) (lf 3309941) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279119913) (lf 131956025983066) (lf 66524279119913) (lf 66524279119913)) (lf 48934106603593) (lf 9445818463007429755056)) (node (node (lf 14966579355) (lf 1187975) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 123709890928797) (lf 70927023743073)) (node (node (lf 1384489) (lf 16107315312) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 9445746397716005191840) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (lf 963880284776317062) (lf 1612349146650951718)) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 106114751783081) (lf 117660629778496) (lf 106114751783081) (lf 106114751783081)) (lf 16040845519) (lf 62129856929895)) (node (node (lf 119307817394327) (lf 3473791) (lf 119307817394327) (lf 119307817394327)) (node (lf 33539064422427) (lf 16912449638) (lf 33539064422427) (lf 33539064422427)) (lf 119311441764505) (lf 136904835801273)) (node (node (lf 123708011454621) (lf 15033171975) (lf 123708011454621) (lf 123708011454621)) (lf 9371806279240076607646) (lf 69825364451359) (lf 141304224751841))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422562) (lf 131952670539816) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7969930299079227113608) (lf 66528037642313)) (node (node (lf 84672462880915) (lf 3473761) (lf 84672462880915) (lf 84672462880915)) (node (lf 34638307581975) (lf 128656283091016) (lf 34638307581975) (lf 34638307581975)) (lf 8855378520966094717072) (lf 1144046262788374702)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 8265118743802991411352) (lf 1144052859522465978)) (node (node (lf 29140078370853) (lf 10200743953) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744825) (lf 9371954918371161194702) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 3277119) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488486564) (lf 16643981364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5167996997) (lf 1925227)) (node (node (lf 30238650343447) (lf 3539307) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 123159664394326) (lf 31339772813337) (lf 31339772813337)) (lf 1540282755513507862) (lf 132507192107185)) (node (node (lf 2214846487) (lf 1089638) (lf 2214846487) (lf 2214846487)) (lf 1135012671898730668) (lf 53332555816989) (lf 14093889002892771967038)) (node (node (lf 56628003266595) (lf 14362484822) (lf 56628003266595) (lf 56628003266595)) (lf 5033746499) (lf 106390194929471084095471648) (lf 3326221))) (node (node (node (lf 918828892453732484) (lf 3260743) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226795) (lf 139650191573046) (lf 12819226795) (lf 12819226795)) (lf 5436465227) (lf 62129722662957)) (node (node (lf 6715326495144419672198) (lf 3424633) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023577) (lf 125359358771296) (lf 66524816023577) (lf 66524816023577)) (lf 53332287348761) (lf 991285)) (node (node (lf 1318945) (lf 11275395112) (lf 1318945) (lf 1318945)) (lf 69823216672799) (lf 139103053717661) (lf 70926889590881)) (node (node (lf 89464347826477860678582308) (lf 16912621692) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8412670172895966150788) (lf 1876069) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 11274715176) (lf 58827831861283) (lf 58827831861283)) (lf 57729796874311) (lf 57731273498697)) (node (node (lf 663569) (lf 3473751) (lf 663569) (lf 663569)) (node (lf 132504104607917) (lf 12885737536) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192783) (lf 62129856897071)) (node (node (lf 7969714099905612644488) (lf 1105925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1414164371881811994) (lf 138554169589866) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 119311441666201) (lf 136904768684216)) (node (node (lf 8265006124671624773776) (lf 835591) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356162593) (lf 123710025195727) (lf 141304224555201))) (node (node (node (lf 188423) (lf 3408183) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 12214255668) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666835849238) (lf 139651399532616) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1744981) (lf 1974385)) (node (node (lf 4093911069) (lf 13422862408) (lf 4093911069) (lf 4093911069)) (lf 68723839311917) (lf 52232909840411) (lf 17249050845)) (node (node (lf 125905424130211) (lf 426001) (lf 125905424130211) (lf 125905424130211)) (lf 106115557105825) (lf 9371954918370892693662) (lf 3416479))) (node (node (node (lf 237573) (lf 3408193) (lf 237573) (lf 237573)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (lf 7315497029) (lf 1630363545496281162)) (node (node (lf 47832446984211) (lf 3408241) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524816023607) (lf 131955757547606) (lf 66524816023607) (lf 66524816023607)) (lf 122610110881943) (lf 141303419347153)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 35738356244535) (lf 68725987057749) (lf 1153061708313116862)) (node (node (lf 88859811084653856798556166) (lf 15033573472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 111063963566275) (lf 123710025212065) (lf 3260687))) (node (node (node (lf 647215) (lf 3424585) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 117660227125306) (lf 16040583343) (lf 16040583343)) (lf 5302214727) (lf 139104127639781)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (lf 53332287332425) (lf 827477)) (node (node (lf 35736342732825) (lf 12214919222) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 53332690034775) (lf 70926889394241)) (node (node (lf 89464347826477860678565896) (lf 10200973336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630151028807) (lf 130307497435301) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 109962437656616) (lf 102816082665643) (lf 102816082665643)) (lf 99135754527527676485877768) (lf 62129454243881)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (node (lf 8855301943827497320592) (lf 138551351017536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62128917192777) (lf 61030076833871)) (node (node (lf 32437539397651) (lf 10201636888) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844155546) (lf 139654083887216) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709622493337) (lf 2072795)) (node (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (lf 35737953509409) (lf 123710025162911) (lf 141303419248833))) (node (node (node (lf 1237127) (lf 3522871) (lf 1237127) (lf 1237127)) (node (lf 12684992683) (lf 14227767348) (lf 12684992683) (lf 12684992683)) (lf 58829979607107) (lf 128108474212521)) (node (node (lf 117108525670547) (lf 3424615) (lf 117108525670547) (lf 117108525670547)) (node (lf 104465954168998) (lf 125358553464916) (lf 104465954168998) (lf 104465954168998)) (lf 121510330671253) (lf 70926084186161)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 106115557187757) (lf 14967087323) (lf 141304224653533)) (node (node (lf 1026915284114751620) (lf 12483436602) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7121298999747529801888) (lf 70925010329693) (lf 3547567))) (node (node (node (lf 1417361) (lf 3522881) (lf 1417361) (lf 1417361)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (lf 14027432133) (lf 1941613)) (node (node (lf 100615582834835) (lf 3506545) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542185) (lf 123159932829786) (lf 35737953542185) (lf 35737953542185)) (lf 999917878962077846) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 139103053766869) (lf 70927023841345)) (node (node (lf 100617059360931) (lf 1187942) (lf 100617059360931) (lf 100617059360931)) (lf 125908377182403) (lf 141302345490593) (lf 3522835))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 12483084346) (lf 62126769446959) (lf 62126769446959)) (lf 100949364644900102929465414) (lf 132507057823949)) (node (node (lf 84628054252200188107210772) (lf 3416479) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115288604825) (lf 128658162139236) (lf 106115288604825) (lf 106115288604825)) (lf 66526426865689) (lf 2039929)) (node (node (lf 87045020344130017658339344) (lf 13422362631) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866551) (lf 69825498701911) (lf 70926084087873)) (node (node (lf 101716168319113) (lf 109961363914776) (lf 101716168319113) (lf 101716168319113)) (lf 56630687883331) (lf 129757741613220) (lf 3178785))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 286725) (lf 286725)) (node (lf 8560118005452542083208) (lf 125354526933016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 1612349146718330918)) (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 139650460008506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13893198023) (lf 139104127590573)) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116994424628641944) (lf 15704342630) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 123709622509781) (lf 13872528070709319761976)) (node (node (lf 123708011454623) (lf 14362402902) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751548574) (lf 69825364451415) (lf 141304358969569))) (node (node (node (lf 303109) (lf 3309873) (lf 303109) (lf 303109)) (node (lf 837765199746654370) (lf 125355600674856) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013061) (lf 62129454227529)) (node (node (lf 10134659219) (lf 3375457) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 123158724870216) (lf 34638441930791) (lf 34638441930791)) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 10404224882845128286226) (lf 12214255621) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311931) (lf 123709622395033) (lf 1925339)) (node (node (lf 93469629776035) (lf 16912539772) (lf 93469629776035) (lf 93469629776035)) (lf 96718788228420168508112928) (lf 122610245099679) (lf 3195139))) (node (node (node (lf 110512261243017) (lf 3522875) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992677) (lf 835636) (lf 12684992677) (lf 12684992677)) (lf 1053955576194228418) (lf 1117024664621449416)) (node (node (lf 17044108140563) (lf 3391851) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 990910679573102740) (lf 111225898279995991730552880)) (node (node (lf 14832345237) (lf 15301640197) (lf 14832345237) (lf 14832345237)) (lf 139101174472877) (lf 53332555817045) (lf 1720445434923434046)) (node (node (lf 30239724216359) (lf 14227767313) (lf 30239724216359) (lf 30239724216359)) (lf 9445602263833815416992) (lf 70925010313297) (lf 3244301))) (node (node (node (lf 1417373) (lf 3342661) (lf 1417373) (lf 1417373)) (node (lf 12819243183) (lf 131953610063926) (lf 12819243183) (lf 12819243183)) (lf 15906611405) (lf 68726792478821)) (node (node (lf 118208171532435) (lf 3342709) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279119897) (lf 136354072559706) (lf 66524279119897) (lf 66524279119897)) (lf 48934106603545) (lf 1024121)) (node (node (lf 12819095703) (lf 10200743943) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 139103322218701) (lf 70927023743041)) (node (node (lf 26940786663433) (lf 16643981329) (lf 26940786663433) (lf 26940786663433)) (lf 7822338331541218279556) (lf 9445746397716005126304) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 136349643374616) (lf 32438747504683) (lf 32438747504683)) (lf 963883583378350214) (lf 1908841)) (node (node (lf 139273) (lf 3359063) (lf 139273) (lf 139273)) (node (lf 132504104607919) (lf 119859653066816) (lf 132504104607919) (lf 132504104607919)) (lf 8781650092566125297862) (lf 69826572574827)) (node (node (lf 119307280507017) (lf 3506559) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 17046683750) (lf 34638576050203) (lf 34638576050203)) (lf 136904298930391) (lf 140754200363224)) (node (node (lf 123708011454617) (lf 15033491552) (lf 123708011454617) (lf 123708011454617)) (lf 1581121) (lf 69825364418639) (lf 141304224751809))) (node (node (node (lf 1351813) (lf 3473717) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 1396149973103861798) (lf 131954818023496) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8855446076609906966672) (lf 1080995317913600174)) (node (node (lf 981871590655615122) (lf 12885426181) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977645) (lf 1794139) (lf 2072701)) (node (node (lf 55528357437477) (lf 10201735192) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744801) (lf 8265145767599913156766) (lf 3285391))) (node (node (node (lf 237585) (lf 3309887) (lf 237585) (lf 237585)) (node (lf 1433647) (lf 16912449588) (lf 1433647) (lf 1433647)) (lf 6241755211) (lf 61030211084363)) (node (node (lf 47830836387863) (lf 3342701) (lf 47830836387863) (lf 47830836387863)) (node (lf 66524279136309) (lf 125358687682646) (lf 66524279136309) (lf 66524279136309)) (lf 1540279456911376406) (lf 132507192074417)) (node (node (lf 4228128799) (lf 15704342533) (lf 4228128799) (lf 4228128799)) (lf 1135012671898730652) (lf 68725718605909) (lf 1720444884026638398)) (node (node (lf 56628540137507) (lf 14630469649) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 106390194929471083827036192) (lf 3162383))) (node (node (node (lf 253969) (lf 3342663) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (lf 5436465223) (lf 110016824881924623227781164)) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524279021593) (lf 15033221216) (lf 66524279021593) (lf 66524279021593)) (lf 66526426882121) (lf 1024101)) (node (node (lf 35736342749209) (lf 425991) (lf 35736342749209) (lf 35736342749209)) (lf 96111964126363120197550110) (lf 8265136760400524181660) (lf 70926889590849)) (node (node (lf 89464347790445215167578120) (lf 17046683665) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630279) (lf 13134568226422339960868) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 100066832859176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 99135754527527676485877828) (lf 57731273498665)) (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (node (lf 132504104607913) (lf 128655746220096) (lf 132504104607913) (lf 132504104607913)) (lf 53331750395977) (lf 69826572574799)) (node (node (lf 7969822186296669536392) (lf 139269) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1414163272302936090) (lf 139653681234026) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 136903762043033) (lf 1153058409375531192)) (node (node (lf 8265006124671624741008) (lf 1106022) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222010401) (lf 123710025195679) (lf 141303956250849))) (node (node (node (lf 319495) (lf 3424567) (lf 319495) (lf 319495)) (node (lf 4094042157) (lf 12482723892) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 132506789388457)) (node (node (lf 46731190542357) (lf 3424613) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 117661971955796) (lf 105015777091735) (lf 105015777091735)) (lf 6241820693) (lf 62129856946257)) (node (node (lf 6241394717) (lf 14227767301) (lf 6241394717) (lf 6241394717)) (lf 68723839311901) (lf 1558297154291458122) (lf 17249050813)) (node (node (lf 125905692565667) (lf 1187892) (lf 125905692565667) (lf 125905692565667)) (lf 141300197728417) (lf 9371950412022486253726) (lf 3449251))) (node (node (node (lf 368645) (lf 3440961) (lf 368645) (lf 368645)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (lf 7315628109) (lf 1630363545496281130)) (node (node (lf 47832447049751) (lf 3441009) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772715033) (lf 136353804124246) (lf 31339772715033) (lf 31339772715033)) (lf 122060287959238) (lf 132507057660081)) (node (node (lf 86441664369572614550798358) (lf 16643981317) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244527) (lf 123709890978005) (lf 2105473)) (node (node (lf 88859811120685952352403462) (lf 15301640209) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1613893) (lf 123710025179345) (lf 3293455))) (node (node (node (lf 9961593105864873607174) (lf 3457353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (lf 6375989323) (lf 130307900350669)) (node (node (lf 31338296188951) (lf 3219847) (lf 31338296188951) (lf 31338296188951)) (node (lf 101717107875993) (lf 138553498501216) (lf 101717107875993) (lf 101717107875993)) (lf 66526963769429) (lf 827445)) (node (node (lf 53328528777241) (lf 12483354682) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 69825498701915) (lf 70926621089889)) (node (node (lf 128104984289447) (lf 100065759117336) (lf 128104984289447) (lf 128104984289447)) (lf 56630687899719) (lf 129757943210180) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527527676485861384) (lf 66527500755017)) (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497287824) (lf 139650862661696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 101553310987325458780586000) (lf 61030076833839)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (lf 136903762026697) (lf 2072763)) (node (node (lf 1306066984232058915) (lf 16107233392) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 96716463925156082222497824) (lf 140202833862863) (lf 9482770506746634698944))) (node (node (node (lf 1368199) (lf 3359035) (lf 1368199) (lf 1368199)) (node (lf 15906218155) (lf 14362001460) (lf 15906218155) (lf 15906218155)) (lf 12175256455500821782594) (lf 136905372803273)) (node (node (lf 117108525703317) (lf 3457383) (lf 117108525703317) (lf 117108525703317)) (node (lf 104465954168982) (lf 14227914836) (lf 104465954168982) (lf 104465954168982)) (lf 120960776315076) (lf 62129454063665)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 106115557187741) (lf 14967070923) (lf 1153060608667254972)) (node (node (lf 1026915284316102788) (lf 12885426193) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9445602264933595545776) (lf 53332690051105) (lf 3383707))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (lf 14832771277) (lf 62129722712165)) (node (node (lf 118207768879251) (lf 3539313) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 125358956118106) (lf 35737953542169) (lf 35737953542169)) (lf 122060220711062) (lf 8892402629997261095088)) (node (node (lf 14966595743) (lf 17046683653) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 121510733455517) (lf 70927023808625)) (node (node (lf 783718705347707014) (lf 15704342545) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747322053) (lf 123709890896033) (lf 3162391))) (node (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 128655343566906) (lf 35737416605737) (lf 35737416605737)) (lf 14027448523) (lf 132507057823917)) (node (node (lf 84628054252196339615170568) (lf 3441021) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184553) (lf 131956697071716) (lf 136902151184553) (lf 136902151184553)) (lf 66526963769417) (lf 8658034777)) (node (node (lf 87046200935750735069642768) (lf 13422878792) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551833775) (lf 53332690001951) (lf 141304359002361)) (node (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (lf 56630687948871) (lf 1062977070777794724) (lf 3211553))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 548869) (lf 548869)) (node (lf 8560118009301034123400) (lf 10201382936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393151171) (lf 1612345848116068390)) (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 109964048269376) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 101715094462613) (lf 3408255) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 16107044966) (lf 1531963) (lf 1531963)) (lf 119311441764553) (lf 141303956185273)) (node (node (lf 106113677893785) (lf 14630469639) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588751483038) (lf 52232909938719) (lf 141304358969537))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 1053937981860438178) (lf 11275124776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035269) (lf 62129454227497)) (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 125357748158536) (lf 34638441930775) (lf 34638441930775)) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 10404368998033204142098) (lf 12214902838) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33539064504365) (lf 136904298930329) (lf 1925307)) (node (node (lf 1351717) (lf 17046683655) (lf 1351717) (lf 1351717)) (lf 106115691421857) (lf 140202699579599) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 3178813) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218149) (lf 15704342580) (lf 15906218149) (lf 15906218149)) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 30238247673875) (lf 3441003) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558581) (lf 139652204838996) (lf 35737953558581) (lf 35737953558581)) (lf 1761367) (lf 111225898279994892218925104)) (node (node (lf 14832607389) (lf 15301910628) (lf 14832607389) (lf 14832607389)) (lf 139101174472861) (lf 53332555817037) (lf 1720445434923302974)) (node (node (lf 56628003282983) (lf 14228267092) (lf 56628003282983) (lf 56628003282983)) (lf 4765294659) (lf 106390194929471084095537232) (lf 3260685))) (node (node (node (lf 1679517) (lf 3162439) (lf 1679517) (lf 1679517)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953443865) (lf 138553095848026) (lf 35737953443865) (lf 35737953443865)) (lf 53332287348809) (lf 991333)) (node (node (lf 14966579351) (lf 10201653272) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 139103322218653) (lf 70927023611969)) (node (node (lf 57727649128487) (lf 16644186232) (lf 57727649128487) (lf 57727649128487)) (lf 8412634141899923931268) (lf 9445746397715736690848) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 138548666662936) (lf 58827831877675) (lf 58827831877675)) (lf 963883583311200390) (lf 62129454243941)) (node (node (lf 270353) (lf 3408215) (lf 270353) (lf 270353)) (node (lf 106114751766697) (lf 123158187999296) (lf 106114751766697) (lf 106114751766697)) (lf 1712209) (lf 69826572574823)) (node (node (lf 101715631349909) (lf 3539327) (lf 101715631349909) (lf 101715631349909)) (node (lf 11584834534455803985946) (lf 131957099724906) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709622509721) (lf 140754200363192)) (node (node (lf 7084274890716363292816) (lf 15301640199) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356260913) (lf 69825364418591) (lf 141304224686305))) (node (node (node (lf 1613957) (lf 3506485) (lf 1613957) (lf 1613957)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 29138736029715) (lf 3514795) (lf 29138736029715) (lf 29138736029715)) (node (lf 1396149973103861782) (lf 136352864600136) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8855446076609906933904) (lf 1144046262788145326)) (node (node (lf 1286173) (lf 12885991488) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 52233044189259) (lf 8389369917)) (node (node (lf 55528894308389) (lf 11274616849) (lf 55528894308389) (lf 55528894308389)) (lf 106115557171377) (lf 9371954918371161194654) (lf 3326211))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 3288719403) (lf 17046683700) (lf 3288719403) (lf 3288719403)) (lf 7315497035) (lf 59930564976683)) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558569) (lf 14362132566) (lf 35737953558569) (lf 35737953558569)) (lf 12617996333166656798742) (lf 141303419347177)) (node (node (lf 2080595991) (lf 15704563818) (lf 2080595991) (lf 2080595991)) (lf 1135011022429847708) (lf 51133398294557) (lf 17249067231)) (node (node (lf 56628540203047) (lf 14630920282) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 106390194929469984315408416) (lf 3211535))) (node (node (node (lf 385041) (lf 3375433) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 109963645616186) (lf 12819226791) (lf 12819226791)) (lf 6376005711) (lf 132507057873125)) (node (node (lf 7896026205551422750854) (lf 3473785) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719529) (lf 128657893703776) (lf 106115288719529) (lf 106115288719529)) (lf 48934106505241) (lf 1024085)) (node (node (lf 53328528793625) (lf 1105972) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405495) (lf 9298167940976811278492) (lf 70926889525345)) (node (node (lf 89464347826474012186542088) (lf 17046839422) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56629748359235) (lf 130307766132933) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 102265856147496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 99135164195684672269221896) (lf 66528037642343)) (node (node (lf 1319057) (lf 3539287) (lf 1319057) (lf 1319057)) (node (lf 7084346957107568115856) (lf 131954281152576) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 62127843418185) (lf 69826572574767)) (node (node (lf 7969822190145161576584) (lf 1187845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1414164371814563866) (lf 136355548954736) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709622493385) (lf 2089213)) (node (node (lf 1335331) (lf 15704342535) (lf 1335331) (lf 1335331)) (lf 35738221944865) (lf 123710025162959) (lf 141303956250817))) (node (node (node (lf 581639) (lf 3473719) (lf 581639) (lf 581639)) (node (lf 7315267629) (lf 12885426228) (lf 7315267629) (lf 7315267629)) (lf 58829979623499) (lf 136904835899593)) (node (node (lf 46732801155093) (lf 3359079) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (lf 12544200349672429617172) (lf 62129856913457)) (node (node (lf 85837127663781805736280084) (lf 14228168788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95509714830349899919622172) (lf 1558297154291458074) (lf 16980484285)) (node (node (lf 125905692598437) (lf 12214255633) (lf 125905692598437) (lf 125905692598437)) (lf 106115288670369) (lf 1843297) (lf 3482023))) (node (node (node (lf 9887797121271134814212) (lf 3473729) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (lf 13758980293) (lf 1630363545428901930)) (node (node (lf 84022336846697872777953286) (lf 3457393) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136297) (lf 138552827412566) (lf 66524279136297) (lf 66524279136297)) (lf 122060287959190) (lf 132506789224625)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 139103322218715) (lf 70927023841393)) (node (node (lf 100616656707747) (lf 15302008932) (lf 100616656707747) (lf 100616656707747)) (lf 97926681115943859833552900) (lf 141302345490649) (lf 3326223))) (node (node (node (lf 1302673) (lf 3490121) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 123157785346106) (lf 35737416622121) (lf 35737416622121)) (lf 6375989319) (lf 130307900350637)) (node (node (lf 48930482233367) (lf 3375485) (lf 48930482233367) (lf 48930482233367)) (node (lf 136901614297257) (lf 139653010145376) (lf 136901614297257) (lf 136901614297257)) (lf 53332287332377) (lf 696373)) (node (node (lf 53330676293661) (lf 12885426183) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309487) (lf 53332690034719) (lf 70926621089857)) (node (node (lf 128104447402121) (lf 102264782405656) (lf 128104447402121) (lf 128104447402121)) (lf 47834057990211) (lf 129757943210148) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 114912455614661) (lf 66527500754985)) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 116561655005256) (lf 3557072917) (lf 3557072917)) (lf 101553901283135817486237712) (lf 69826438324303)) (node (node (lf 50029859659795) (lf 11275378728) (lf 50029859659795) (lf 50029859659795)) (node (lf 35738222026805) (lf 139654620758136) (lf 35738222026805) (lf 35738222026805)) (lf 119311307448473) (lf 2089195)) (node (node (lf 11208532131) (lf 16643981319) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268288241712) (lf 140202833862815) (lf 9482770504547611443392))) (node (node (node (lf 1630343) (lf 3391803) (lf 1630343) (lf 1630343)) (node (lf 11879686309) (lf 14630469684) (lf 11879686309) (lf 11879686309)) (lf 12175328513094859710530) (lf 136905372803241)) (node (node (lf 702645114753925252) (lf 3506535) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101167352037526) (lf 128657088397396) (lf 101167352037526) (lf 101167352037526)) (lf 120960776315028) (lf 111225898279995991999184976)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 139101174472891) (lf 14967070875) (lf 2089087)) (node (node (lf 1368103) (lf 12886089792) (lf 1368103) (lf 1368103)) (lf 9445602264933595545760) (lf 70925010329633) (lf 3178761))) (node (node (node (lf 1286277) (lf 3178821) (lf 1286277) (lf 1286277)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (lf 15906513101) (lf 68727060930667)) (node (node (lf 100615985504407) (lf 3195253) (lf 100615985504407) (lf 100615985504407)) (node (lf 66524816023605) (lf 14630568026) (lf 66524816023605) (lf 66524816023605)) (lf 1777753) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 69823350956079) (lf 123709890928845) (lf 70927023808609)) (node (node (lf 819750800968704134) (lf 15704662122) (lf 819750800968704134) (lf 819750800968704134)) (lf 125907840344261) (lf 9445746397716005191888) (lf 3211543))) (node (node (node (lf 1433735) (lf 3457359) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 131953878499386) (lf 62125695672361) (lf 62125695672361)) (lf 14027448519) (lf 139104396091597)) (node (node (lf 84628054252200188107210760) (lf 3473789) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136902151184537) (lf 136354743648356) (lf 136902151184537) (lf 136902151184537)) (lf 53332287234073) (lf 8121032793)) (node (node (lf 87046201075363972919820304) (lf 14227767303) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551833759) (lf 69825498701903) (lf 141304359002337)) (node (node (lf 101716705222793) (lf 117657945423896) (lf 101716705222793) (lf 101716705222793)) (lf 98530627489893313900199942) (lf 61029942616103) (lf 3277089))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034107016) (lf 128653061865496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 927851487757353094) (lf 13208364209916567142438)) (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (lf 16040714439) (lf 1957999)) (node (node (lf 101715631349911) (lf 3441023) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638710399003) (lf 16643981414) (lf 34638710399003) (lf 34638710399003)) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 123705863938201) (lf 14630838362) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588483047582) (lf 69825364451407) (lf 141304224751857))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 1053944579064430763) (lf 128654135607336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107668906181) (lf 57731139051561)) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 13422608456) (lf 31339772698647) (lf 31339772698647)) (lf 8265082710607389065360) (lf 1144046262788374734)) (node (node (lf 120407060603027) (lf 12482723845) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 136903761928345) (lf 1794235)) (node (node (lf 29139809902627) (lf 17046757502) (lf 29139809902627) (lf 29139809902627)) (lf 106115691389089) (lf 140202699579551) (lf 3227907))) (node (node (node (lf 7379382255801213173892) (lf 3309885) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906349229) (lf 16107044916) (lf 15906349229) (lf 15906349229)) (lf 5436448843) (lf 1117024664621220008)) (node (node (lf 47830433718291) (lf 3457387) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772813353) (lf 119861129461846) (lf 31339772813353) (lf 31339772813353)) (lf 1540282755513507910) (lf 132507192107217)) (node (node (lf 2214846491) (lf 835589) (lf 2214846491) (lf 2214846491)) (lf 864795044787617948) (lf 68725987057755) (lf 14093889002892771967038)) (node (node (lf 56628540153895) (lf 14362001425) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 106390194929471084095537184) (lf 3293453))) (node (node (node (lf 1679533) (lf 3227975) (lf 1679533) (lf 1679533)) (node (lf 11745452199) (lf 138550679928886) (lf 11745452199) (lf 11745452199)) (lf 1695823) (lf 62129722662989)) (node (node (lf 118209782210711) (lf 3375481) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524816023593) (lf 139652607492186) (lf 66524816023593) (lf 66524816023593)) (lf 66526963769431) (lf 991317)) (node (node (lf 14966841503) (lf 11274616839) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 139103053717709) (lf 70926889590897)) (node (node (lf 89462576903014139050622984) (lf 16912449553) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 8412670170696942895236) (lf 9445746396616225063072) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 139648178307096) (lf 58827831894059) (lf 58827831894059)) (lf 1646665) (lf 66527500755045)) (node (node (lf 401425) (lf 3424599) (lf 401425) (lf 401425)) (node (lf 132503030833321) (lf 125357211287616) (lf 132503030833321) (lf 132503030833321)) (lf 53331750412361) (lf 62129856897103)) (node (node (lf 101715094446217) (lf 57349) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414164371881812010) (lf 136355146301546) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 136903762043081) (lf 140754200232120)) (node (node (lf 8264866511433774596240) (lf 15301927012) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356260897) (lf 123710025195735) (lf 141304224686273))) (node (node (node (lf 73735) (lf 3359031) (lf 73735) (lf 73735)) (node (lf 7315234859) (lf 139649252048936) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443769480) (lf 136905372803301)) (node (node (lf 46731190509587) (lf 3539297) (lf 46731190509587) (lf 46731190509587)) (node (lf 1396146674501730326) (lf 138551887888456) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 8855446076609772716176) (lf 1144045712696787118)) (node (node (lf 2214830107) (lf 13422362629) (lf 2214830107) (lf 2214830107)) (lf 68723839311925) (lf 51133398212635) (lf 14020102025498287898684)) (node (node (lf 88255274378863047984037892) (lf 11275477032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557171361) (lf 9371954918371161129118) (lf 3350935))) (node (node (node (lf 630801) (lf 3375425) (lf 630801) (lf 630801)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (lf 6241787981) (lf 61030076604459)) (node (node (lf 47830836371475) (lf 3375473) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558553) (lf 128657222615126) (lf 35737953558553) (lf 35737953558553)) (lf 1540282755446259734) (lf 132507057856721)) (node (node (lf 4228112407) (lf 16107044869) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 53332555767885) (lf 141304358756543)) (node (node (lf 88858040197222780681601030) (lf 15033171985) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624729795) (lf 141302345490653) (lf 3244303))) (node (node (node (lf 647185) (lf 3408201) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (lf 7449747535) (lf 139104396091627)) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (lf 66526426882073) (lf 1024053)) (node (node (lf 53330676293663) (lf 12214255623) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 1826911) (lf 70926889525313)) (node (node (lf 89464347826477860678582280) (lf 92369177608216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47834058006599) (lf 128108474179749) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 105564391079976) (lf 96218878664867) (lf 96218878664867)) (lf 99135754527523827993837576) (lf 62129454243913)) (node (node (lf 1450129) (lf 3359067) (lf 1450129) (lf 1450129)) (node (lf 8855234388183685070992) (lf 136352327729216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62128917192781) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 10200743941) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107371) (lf 138554572243056) (lf 12685107371) (lf 12685107371)) (lf 136904298930389) (lf 2072811)) (node (node (lf 2617548835) (lf 15704580202) (lf 2617548835) (lf 2617548835)) (lf 70922862567457) (lf 140202833862871) (lf 141303956119745))) (node (node (node (lf 1122439) (lf 3506487) (lf 1122439) (lf 1122439)) (node (lf 11611234469) (lf 13422362676) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 136904835899561)) (node (node (lf 117108257235091) (lf 3408231) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (lf 121510599237829) (lf 62129722695761)) (node (node (lf 10537361557) (lf 14362001413) (lf 10537361557) (lf 10537361557)) (lf 95509714830349899516968988) (lf 1558297154224209946) (lf 16980353213)) (node (node (lf 774711505958748292) (lf 12215001142) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197630113) (lf 53332690051161) (lf 3514795))) (node (node (node (lf 1286289) (lf 3506497) (lf 1286289) (lf 1286289)) (node (lf 4228243499) (lf 117659958689846) (lf 4228243499) (lf 4228243499)) (lf 14832738507) (lf 1071986469458493610)) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279136281) (lf 139652339056726) (lf 66524279136281) (lf 66524279136281)) (lf 118761685827734) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 121510733455565) (lf 70927023841377)) (node (node (lf 100617059377319) (lf 835601) (lf 100617059377319) (lf 100617059377319)) (lf 117111478853827) (lf 141302345490641) (lf 3358995))) (node (node (node (lf 1433745) (lf 3539273) (lf 1433745) (lf 1433745)) (node (lf 62125695688745) (lf 125356808634426) (lf 62125695688745) (lf 62125695688745)) (lf 7449862223) (lf 139104396091621)) (node (node (lf 48932092846103) (lf 3391869) (lf 48932092846103) (lf 48932092846103)) (node (lf 136901614297241) (lf 15301656676) (lf 136901614297241) (lf 136901614297241)) (lf 48933972287513) (lf 13724936103171109584948)) (node (node (lf 53330676293657) (lf 12886007872) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 53332690001999) (lf 70926620958785)) (node (node (lf 101716705222821) (lf 105563317338136) (lf 101716705222821) (lf 101716705222821)) (lf 56630151012419) (lf 127558718357668) (lf 3408159)))) (node (node (node (node (lf 73733) (lf 3178801) (lf 73733) (lf 73733)) (node (lf 102816082649251) (lf 119858042454056) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147973) (lf 57731273269289)) (node (node (lf 1812127763) (lf 3539291) (lf 1812127763) (lf 1812127763)) (node (lf 11363464596172608667668) (lf 117661166649416) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132506252353743) (lf 69826438324271)) (node (node (lf 50031738740763) (lf 425989) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026797) (lf 139654889193596) (lf 35738222026797) (lf 35738222026797)) (lf 136903762026649) (lf 2089179)) (node (node (lf 11476967587) (lf 16644104312) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268288241696) (lf 122610245099727) (lf 3162371))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685025453) (lf 15033172020) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 954848892909928580) (lf 3539303) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855785096552431766) (lf 131955623329876) (lf 855785096552431766) (lf 855785096552431766)) (lf 118761551593620) (lf 111225898279995991999184944)) (node (node (lf 14832378013) (lf 15033171973) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 999920078253801626) (lf 70927023726655)) (node (node (lf 30239321546787) (lf 13422362641) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595480224) (lf 53332555800657) (lf 3178765))) (node (node (node (lf 1417349) (lf 3195205) (lf 1417349) (lf 1417349)) (node (lf 11879702699) (lf 12214648886) (lf 11879702699) (lf 11879702699)) (lf 14832738501) (lf 62129722712141)) (node (node (lf 118208171548823) (lf 3277173) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 128657491050586) (lf 31339638497305) (lf 31339638497305)) (lf 53332287348821) (lf 9445818464106941382832)) (node (node (lf 12819095707) (lf 1187847) (lf 12819095707) (lf 12819095707)) (lf 69823350956063) (lf 139103322218709) (lf 70927023808577)) (node (node (lf 819750800901554310) (lf 16107044881) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377215173) (lf 8302034753247350751392) (lf 3227927))) (node (node (node (lf 1695879) (lf 3490127) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 136351925076026) (lf 62126769446957) (lf 62126769446957)) (lf 14966989007) (lf 139104396091565)) (node (node (lf 84628054252200188107194376) (lf 3539325) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136901614182553) (lf 138553766936676) (lf 136901614182553) (lf 136901614182553)) (lf 66526963769369) (lf 8121032761)) (node (node (lf 106113677910169) (lf 14228185172) (lf 106113677910169) (lf 106113677910169)) (lf 7084410014100092207262) (lf 69825498701855) (lf 141304359002305)) (node (node (lf 6789194545579406164104) (lf 119856968712216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217821735768159698950) (lf 61029808136231) (lf 3391779))))))
set_option maxRecDepth 524288 in
private def p2223158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3ca8b74978f182c30c861f129e24bc3c08bc58a1e1c2a5e1c50b17712f063ae8bbf8ae61d125dec56f09a92eee2818bb98b2e13525d6c7bb105e0aaa2ddcb6312a501c606080710b7603345d64bb7863a0c3a5d6c923123606f45b1895317330bd415e45bb8b7624dc038891b16c6254c416894691130bec1498204905b182c5d4892b05f61c3438887950a1e253c30b892e90130d0c03445bb926e01c448d81bd01ea03cc0a680c100a2244c0018001121e2eb449180d70fb61f743f087a10f4a1eac3fc87f11012048c0e7825904aa247c374895305ea2e3415f8825105a1eec3db883b12022224187831d125605f45cc83730b7618f44ad894f0ec21d125d6c93700e2246c07a82a916c6254c5d68bb58c6e2ebe5d78942976724cc4ab850717631e2c3874baf8de6247a5d6cba912560bec4a385bd804a007c388870d0a16143c3c28795127e24bc4ad894f09321a3420d85bd17572e544364ba982ee24fc285870b174f1e245d2c91f17471bbc4ab4ba187b212ea5cfc3df0abe12ea5cdc75b0d1a1c0c3a18b9791ce2e564818900872f23a447588d2872b1b944a1430987e21802038c1bd01e605340608309072a182c03880cd12460e5c4a98b9708ce06f448f816900a2244c01180210002243c5ca892702461fc415e82c10f4a0bc41a783790f9a24ac4ad807302ee096c49f8b9b12021eec412829f065e2e7638d895697371d2c3a1856f0b061d4c3b187591276253c4ab8555093e178a5cac91f16de20943dd883b173224ac0bb831d172a24fa5ccc91f05e20afc1a7870d061e1e2c1948956972f247c5c883771256249c0bb831d16de24fc41287bb10762e56187891f06ae256c3c1870b16cb145c5b241d39226000c487807303a61f3c403c8e5100d01c61ca860b061203cc0a680c100a2244c000890f126e0e5c4a98b5f1246035c3ee87df0fc2247c3d287a90f561fc43e7880902462e3441287bb107601c40398259061e0ca418e895712562e4e3c58b8f85e21c32038c923037a0e5c4a9860b0006243c038846703a62e4430c861f1256253c49781770a1e2d8449f4b878e162e162838b8396ca247a1cbc61d128d0e5618481bd01e6053406080511226008c010801f0002243c5c380cd12462d8c4a9891f072a07c4406880f0f761ec4480882716de249c09183770fe20af416084670f4a0bc41a783790f9a24ac4ad807304b60a7c1cb874296df247c0118021053e0c7449582f105790e560de8923170a093c48f805112260004487839500e61f343d287f102462e0c5c78b6e96f71eec41d439588ce0ddc1ca892686ef0ddc160439588ce2e44495839507222dbc4818b7a9723245448882f1057e0dc41b7808686ef2454488837706ea021a5c7c7bb10760c3a5c3c30901e6053406080510046007c000890f126e2d7c49180d70fba1f7c3d287a90fe21f3c0918b6312a6247c5c688270f62203c5c381f0971b008c010829f0dea1bbc18e893312ae24ac2838b8b8f162e26178870e970f06f448f8913121e093c0398b8316de1eec5bd8b85869e0e4415f82f112552e0e139816906360e54194892b12ae0bc43c583c296f709cc0b4883b12020c3c18d839512560bc45bd83c297030f7c2184b7f882e2df63f9881496f71d4c3c2879512b6253c349874296f3105c3f9c7b710e90c2612a87f3128e0c2430586190c3e18744a7892f12a6247c37a86ef1266255c28d87870e152d6e28d870a861305345ad830901e6008c010801f03e2203c5bbc7b1104e2db25bac92b02ee24fa5b9c74b16cf223c47589068b7b1d0c3a587530b7a1c2c285893e90cf239443347f3829a09545ad830901de244448a801d03c2011407a80f300a200940118021003e00040f287f3024a2d7c5b38937128e2dbc3dd888b16c6254c48f829f0dea1bcc37788271266250c4ab87b110de2dcc49783f3082d2dce1ef851b0c6a10b438583eb0f12131c2b8893e96e31a5c3a145818b020fec2634b6f804600844128b6d853e247a5b5c6f312852d9e12a80c100a6244c01180210006000448784c501ae1f743ef87e10f4a1ea43d5881b0f9e202410a807303a61a6448f829f104a209c3dd87b1116a21bc5b3846b125d2d9e5b38b6987d618025b3cb5d16cb1bd44994b638dd2247a5aec50509ad16ee01280210ade16ec5aa881d896a24ca235c025003e11aa3f9c1e504aa014c4898003121e1fc43f987a50f561f343ee8805103a01cc10a8b5d123d2d863c9870a96bb03cc0118021053e20943dd88b516ba2d7e0e3894688d7105c235841a96bb000c000890f01ae074c1fd86990c012d6e02980510006000409182130fe6233440e4b59920622d25abc7830a4a1c3a5aac50709a92d4e2fb85f508c219ec0344b51920623025a7c1e9169b22d45a5c90310192d2606980d1165d2d1e3018b45906a2d0e46b88ba968303341564b3f838e0aaa59ec5f90be618dc0db4b3b8f9a1f0602a87a50f812ce634486028f3f1e7c0034b37800e01543cf88f10f7d2cd6481882e966722d43004b3186c21d0a597c1cb039a2cb600380730f4623cc3e64b2b8f9a01ca594c0e109ad2c9e5218615148d2c9616e8a5096472c8c56484fb153d2c8e27384eb15452c861688a5105ba28c2168c2cb05a228d2310c62115fa2c1c3068b148c43188457b861515f5188630786211609) (ReplayFast.packedGroup 6 0x16e420d85fd0e953036012801f181a1d1449f856f0a161eac26c860b07d6105a5f6c50f17d92fbe5f78395872a254a5f7c4dd17bf1c3c17d8bde975b13e40028bef175a0b0c16982d71236254c5fcc70d0e1e18dc28389430de224ca5f7c4f90182137407b8c0112a62fe45f7895a97f3137460089530df62fe2607c67f00d13006011801f0e1e1c2c17d860b123607b41558be7966a203227cc005029a008400f875309f20a9c5f380ff0fc61eec4808c01127e303c606c0511226000448787450e8615f42b9825b176530063c8879718192f9e477892f09ba2f9c5fbc947038e246c5fb82fb0e2113e600284f91801303e4ad877f0f0a30364ab86e312a51fae45687ea98032eb4164891e96f31d144978b7912152eb6010801f01fe2eb43f144f9818203dc27c895b0f0a2fbc4a944f989ba1d4c5fc441d89f213d420e4be792a613fc49f879117cd2fe660084d491df13f4280841d927e1e5c4a94071924624dc00280c100e223bc20e87f906a22ee64ad8721124d1076491893717f21374167841d12b62f6449984f5177224fa5eccbef12a61374011801f17761c2c49f860b09fa24bc31d8641129e246c3bc81ed0502204c5ec83a0883b0e2c606841d12a5303626e82cf181224cc27b892f17961d8c4a78c0b8c761c2a5e5cbff0e861c2c4a3863b179530264888b550e1615bc26b848517fe1d14603c7590ec61d944ab894f127e18ec2af8c05880e0f2c25d4bf992462fe449b4c038d2e18225fcc2cf072a254c60189570ea61ad45fc4c038ea61df43c4895b127e13d44998b55180315bc3a28bff920e1ecc41982aa97fb0f6c25d4bf985560e7c5f8c82f1206213a477c93700e2248c00280c1055223ba5bbc4dd16ed2fb65fb870a96ef1c2c5fb892f09fa13dc5f6441d883a2f9a474c7b311d123be26e82cf17e22ddc4ad8bf911de255a5fdc8e911d6214a477c75911de1354427856f17c92fe626e838b083a2df44a94bf38c7a2f7e5f98946883b1374077891509f213fc2808933127e24bc2af84bb097a2d7426a841d0b32179c09d818c96ef0b3c01180210e2a255c35a8bdf16ed2fde4a3864117e7071c48d4bf1859e1d4c5f8895b072a254c5f9895711de213c3dd89010e8a15bc5aa817c97eb1ec4461865497e72fc44ad8753059e1e2449f84f512662d542b7874512021eec427891f073e0c7438d8926872b137427c84ff0a0224cc49f892f072a2f9a2fec5fd128d0e562af84bb07be0e525f8c753059e008c010877d12ae1ad45bbc39f16ee21425f7c4f909fe2fb64998bbb127d1df63be877b127e13fc4a9407192460b3c0028021003e01c407f4beb8e8a11dc3a140718fc61eec417807117d6255c3f287b1104e2fb25efc76b0ee22f7c4a94bed8046008435a8b6c97d71c544ad8be986b60aaa038c14d01820aa40388957176a1dac3ac877112a6256c5efcbc3127d2ed63f387b310a623be1cf86b5865e247a038c7eb0f6e23bc3f387b310a61f8c3dd890100a2244c000890f00e21c544ad86b512a62df4285893f0eca0e843a28743049e11dc2b98bb380e604943e688f30fe12df63858b5f176a246a35ac75f07421d0c38182730d0e182c35a86e5129e250c33b86d880e31d4c1d0824f00e2256c3bd85ba80e31d4c02889130002243c3a2874308ee01cc3e687a50fe204942b9893f0f121e344a9894f0d6a1c0a002c0f301ea01c400280cd176624ac4918be9127e2d8c4a98b7d17492f465e8892e96fb0bc40128023003e1e2c386870f0c16247c37a86f31266250c28d86370c5e24bc48d894f093207b45be841a83e707cc5ef4be99256248c5b1895305e21e5c48f8b650e1d2f9e371895697cb1eec480874497c70a4c1e04be185ea2f7e0f3891a97bb07b448d4bdb90260e745ecc7b510a92f5e5a1860497a3105c1f9894697932d0c3014bb382ee24fc0b4891516c6254c48f86f30dde1bd44a1895712661e2428b855f0e1617842f386350c5e11fc2548ba987c212ea5bac3e100d120b63da8812800b24dc0028b6312a620b44958b7512b62ea4493836112460bc448f86ef0dea2eca5d4c91f0dde2e725bac91f0dde1c544ab48f78d0601a2458c2fb0e1921a63a987950e821a4c4a7482d926e03040bb893f0ff22f0c4ad47f9829a0144000890f06ae0d6c09180d70fe223cc3ee47e191f223da002c005128d1eae28585bd8f2e1c2a0bec6ed126500165b18953126e01c407a80f3029a03040288001121e16f449180d717a21f6c3ee87df0fc2256c3d087a50f521eac3fc87f10f9e21a4091812502fa246c416893f02ee15cc49582f1000920b6011801f0a16247c5c686ef104e255c3d88789101e1c2c30581ec82fb24dc5e8895b00a2244c17a882d125605f42b98005800a1a843a589010f7620941fecb8d123d00164898005121e01cc351874b120e1ecc45c86030c12182c1fe870d0c2e2f22416c2f502ee24fc2858bb50e211ace31b8b6a8b7b008c00f82ab105e1eec40685bd12362dd40f645bd855620d43da88bb105e1eec458886d004a008c00f882d0c062ea449582fb0b7a190431b863d125e250c4a7841b0d6617aa5d4cbb517512f56283871097a7141c3874b4b969624025e8cbc3127e05dc4958bcf85e20dcc15d4bcd8ea61e4c3a18bcb8d1a253a5e4c795129d2dd630586190c3e253c497850f0e16)) (q (ReplayFast.packedGroup 6 0x742dc892f09ee24cc5aa84d70b2a101c00b83cb097e12ec2b080bc83cb137427e80f58b7224ba001c1eb124624dc07b80f500060304000890f0efa053c06b891f0fbe1ea43e781e5069e247c3a984dd1226243c1ae835700e6249c2338377057606f417a891b03ce1e963dd8901177a1d04350894683cf008c010801f101a20940f3838d053d1df63be891f0fe2246c4a3891f0ea61e943ee893e8fe3137417a86b30e2107ae49b87f103d60d441ad8bb883d703dc07a84dd01821fe44ad8b7717b2251c49984f509ee24fc497870b0b2e18ec32084d9129e246c1f581ea8ff303dc26e80c10e16206c3b1894f17e618ec3fc481b81ee13740608b7d09ba2f2c3fccc09125e13dc49947f1926e000c06087f106b61df20f5c023003e2f1c14081eb169a18123f8c7f10efb256c3be8ba48fe31d4c48f87dd127e1e245d147dd89ba13f427a892f12662d542b78745120a1ec444c86ef0de6255c4a183df097615042ac853512751e963a98bcd0f2624044a787bb0502213c1d04003800616ea35ac3df0be50c1e33e86e080a319e437040058cfa303a001c005000601c40668923018201441a7891f0fba24ac1788125057e249c3f783070e1a0a9416f86b512361eec45a87a48fdf1e2c5d147dd85b60a94183832f0d472e74493405180060334491800500e20534060805105861a8c4ad87dd042a24ac1b986b5057e1eec48f88b505be1c343d2891a8fbb01443c2824c8d4703040a6800500060334491807100a20b0c35186b50f7622d448f82df12361c3430586410c7a251c497894f07e61f3634686008f4b182c0de8641128e24bc1f986048d6b0b0c436891f05be246c386860b004a007c3208bd08d47014416187530d4624ac3cb878b0f2a24fc4ab894f0af21d1448087bb1146172c2e384990aa224bc499851b0e2218d402946a3842a01420f9c68d0c1a180a091c3f3098d014e375894280a3008c010801f01fe1f8c3f387e90f761ecc3da890110a6204c35a891f054a0c6c028895b00a624ac178837307760afc13981bd03e61c32028c01f004203fc3f187bb12021f9c3d988530d6a247c091892b05e20144386870f0dea1bcc49989430a2e18bc49f8761129d04961b682ba80a301444898001121e1d143a1858b0b0604943f887a50f9a01cc351894680a71c8402989268247007c01080ff0fc61eec48087e70f66214c091875912ae1c6c493891f063a0a92091c12307411ad63a986b512561e5c3c2893f12b61ae62bc87448d6b1d4c1cf83a10246256c3bd86b512ad048e02889130002243c3a287430b16160c1298bb280e3137427784e909da254c49f892f174e16e2001cb630005014e18e891e800701440a68001121e01c415080d70fba1e943f88125024624dc002895300060c1c48f8053054a0b0c16f82db123624ac4a38bf90ea61e5c3c587850f2a24fc4ab895b129e15cc2a3868d0b8e0ff63a0839b972a228a152c0230042007c07f829f09f21f92029c0c100e2254c001834f123e0004028814d121e0a8406b87dd0f4a1fc40918307126e008c010801f09ba03dc14f88270f62203c029870f05ea0bc448d892b0ff2256c4a38bc703da06f41604053800201440a6890f00e20a8406b87dd0f4a1fc400180c112a6247c092852b126e014c49587f903cb256c3be8ba28007254c028814d0002243c03882a101ae1f743d287f1024a048c3ef87a90f9e24dc002800303ca0b0c1528b850e1d0d9e1368086866b221c2e682a78f66229a152c1e51226243c3a9824d0f2e1e2c3c28795127e255c4ad894f0ae6151c2e388a30f7624043a386930d2a01ca126c92b042b0b6c48f41e58042007c07f87e50f62209c1fe400392a601440a68001121e01c415080d70fba1e943f881250a56048c3ef87a90f9e206c3ed87a1103e24dc00280c109ba03dc00182f10e1e014e17887970f0a23bc20e892f12662d745aa84850b5e0dc415d400392a624dc02989130006243c49582a5123e2e3418e8825104e1eec3d8883b116a23044808851061e0e7c1cd824d00e6085421b84dd00a6244c153895b128e1a6432886b905061bd44998bd909ae07945b442a78b0e1a743a542a592560a9c4ad875305490a9e3a9877d12ae0c8c48f839f171a13e442842a592560ff4489890f104a209c3dd87b1120221443a187450742161c129807280e324dc002814d124601c449582a7054a0aa41b383350b7511be2378740866b24ac01280230042007c19a80ff0fd21ed44098873170e182c2fe81ed125e246c20d82fb0c7a1c3c4a7850b093224fa19ac92b0046008448f8bad101e1ec4413829f0dde0c1c02980510002048c3f787a1108a0cd25d6c4dd0046007c5d6892f09fa24fc3d5870f0c160bec5ee4bad8e1617f6011801f0c1619045ee45b98e1618d45d7436786ce16ea27cc8f9104d0d9e3a980511226000448787970f161e143ca893f12ae256c4a7836706c2249c09187f10f4a1f34039857d092221a448087bb114617242a3872712750a9e002814d0182008400f84f9175a0a9c5f780ff0fc61f943f487bb0f621ed4480888510e616e44ad85bb004a007c5f6892f170e182c2fe8417127e0fac2cb850b09b117f6012801f0c162fcc20d8499129d16e62dc85ba8b87163c26a45b9804a008400f8bed125e30345ef850b0a0e24fc49984b50b86) (ReplayFast.packedGroup 6 0x248c48d8467126e1c2c305863503ce24bc4a3880d07e60e3a233c70b09ae182c0f383eb128e20341c7c1c7042b1eec45a860483cf008c00f860b042900764a9891f0002245c3a986f50de61bbc499894312ae147c3c3877b0f121e2c4a7895b127e24ac00e89370af20e3c0f38710882b17cc39c84ba83cf18d431b892f1236251c27283f303ce131c126880c871f1d4c17b82ff1246246c1c7838c803b24ac00089170a3e030448a8911003a2d5420a87110c6a18dc0248115022604ec0ad8190882b03045aa856f0002245c17b82ff1246246c1bb838f92021eec40681e7128d0e362bc837786b61d1219ac5790d720aa65b384c6854f23ac447424d9206222a10acb5f03d9079e011801f0c32079614081f083a701cc1b587d1119a21220bec3f30c01000600085ba81eb11b4237405380e61ebc3ea400180020b0c029891f05be246c359870c81e712642e54053923e0b6c3f7892a800722d4481886c8003000c0608001019a248c065805301ea03cc495891f02fa2d9449f417d85e21c343058125124e009400f86f50de624cc4a1851b0c5e24bc4a7894709320fcc20d886d10de1eec3d888b5104e18140de8b6e81e703cc0bb893f0a2e2e0a079c91f054a03cc18e86a281eb248c07a817d02ee24fc0b4891f004a008c010801f0e1e1c2c2dc82f50c1624bc48d81d303e2203c40a87b10f6e209c4428875053e106c197848d12ae179c2a0855f1039074e140894f0c5e2daa07ac92301ea05f65c4892a81eb007c01080ff0fd21ed4439881312460094011870f0e1616e417a860b125e246c235841703da07c413a83f303a5014e0298ba7127d03ce19782a480a7248c029870701ea03cc00f802101fe1f9c3d988530fc61eec48082bb0ea60d3c1cf86b912b61dec1bc89570646249a029c05301eb05dc079c92b0f162e92029c01f004203fc3f487b510261f9c3d988a70fc61eec48087531246014c49587850f2a0bc44ad894f0e2204942bc89270e8a172c3a0886906c6126434681d30bfa24ba029c01f004203fc3f487b510261f9c3d988a70fc61eec48087531246008c48f82a5065e255c3c3877b129e256c2bc87450b961d041a7835d071a124434682bb03a62f82000c9370006030400080f300a62e14038c2c30e1d014e029850b0a0e143c49f8933125e09343a9802500421e2c3ca8957129e154424c83350969014e3a980250042085449587970f161e5449f8957129e014c4998551096a22143d888a5177a171a029c2c3004a007c5aa84d70ade1c441f5860b00a624bc24c84170b960a9c43840538c82246c16f891e800324dc5c28001126e000c060805312562e24491807105520094011801f0b72135c387870b125e0fac17d860b12362dfc0f640719712248c5ef8c0080a70304001893700022e0c0118021003e2d5426b856f090a01c43da87e9105603fc0bb893f1776256c029838f16d901c6385860b09ae0fac012801f10e6105c07a405387d61c2c4888c070e16182c012801f0b722de2000c937000603040128021003e1d4c02980010a16141c2878707127e24cc497817d12561e2c3ca895700e2253a0bec34f004a008400f817701fe1f943d88885096a15444ab877b12b60d6c15d8922800324dc00180c1000224ac3c5895702fa1e544a7878512b61e5c49f87531222009400f8b5509ae15bc1f5848508ce24bc24c841510e21ecc45385c50a823012000c753126e000c06080250042007c000895b0f061dec49f895702ee03fc3f287e70f621ecc44288a703ca2d544998551096907962b785a10b8e151c49d400180a6053c1a78753126e03044898001121e0d6c1ae892301ae0aec3ef82c1123e0bd43d481bd12361f3c0f387a500e5014e3a98937000603040128021003e014c49587970f161e143ca893f12ae256c4a781e50a0e143c499892f00e3154424c84b5110a1ec443788a5082a01c42e241e5804a008400f81e5125e12641bb89330aa212d444287b110de229420a85c507d615bc26c43778932009400f8b5509ae15bc1f5841517ca21b20f2c17d16aa2d742b784850e8a240448387bb0f662034419837703ca248a029c753126e000c06080250042007c029850b0a0e143c49f8933125e05dc07f87e50fce1fa43d887b30f6a22144538873096a15444ab8787129e12642e5841500e315bc1f584da80a71d4c0018021003e014c4ad87830ef624fc4ab8177176a03fa029c9370006030402989330ea601c449f87890dda255a038c021003e05dc07f87e30f76240426a856f0e89014e3a98937000603044888021003e2d5426b856f090a014c03880ff02ee24fc2e78c04883b0f2c203407197ca1f8a029c56f0ea6008400f874512021eec3f180ff02ee24fc3c485cf12ae12ec1ef8052800701c400143958cf201a2001c003072903de3dc8816800724dc07b84dd0182000c495841d123e2e24491877d05522eb440687bb116a2e1c37786f312ae250c317871509ae251c4a7895b07d6182634686088efb137406080f7083a2fbc600441d89ba1d4c3c2879511de10744ad894f125e24cc233cb5d08062d544a383eb0ade1a343a08901120e1eec3d9880d11720ddc4918bf70c0e17f430c871105f6246a1bbc2f117221c440de85fc83cb2fdc1554003926e030400181e483d723ac40841e583ca24fc26e80ef1222))) (q (q (ReplayFast.packedGroup 6 0x6ee01581ba832302540c841df8076077a0edc03b03b50fa601683e887cb00b41f241b9805606e20dbc02b036d301622a8c0498cb18dc3884c6382ee0b6c1cf4c618086045262fc9010e8506160c283c298bb1b6424086e098b70d3c3a148eb85922d02463c8d7118d20a64758828918723e44614c598946178a3e5c7cb00e5097620c841b078a0f5212dc25d04b60aaa62bc57f0e891f1e02a88a10f8d31562c184c698a7151c55a48d591aa235c4544c51819a0b241578b330999313e0c483be8f471e8c0034c4d84a2093c155485f91e6217a625c6411893149c3894c4792021afa622c0430a4e0452621c0cd13f531060e58602987f1a5c3a04c3d8c7a1c3261dc6370e192eb66068a38916b2eb445a4c398c822df261bc6410e2130d63f088d087bb0f742f943958cf60e52432c8f110c930ce312891298630d841884c2f96621d0c616c35714a1223e066888f18510e0e0b1816716a90e061c18081070130ae5d78b309853033427684ca97a32f443a14c27920e1d0a612c5690ace01a2611c5630aca01a20fcc1fb03f210c2610c06500ce0d1a60fc1670709307624c86890c2e197435e40dd86e2037415d4c1b88ba129a60cc2cd06a20aaa60bc6f114710d9e01d8366982b00a401684be9827143c6054c118c5e17ea607c23f068d303637a86f31571302628384bc980f10dc21a820f10251f2e47887ca980b0f342214c0195c6146c5504bf995fe1bcc5254bf7921e131a5f9c7810e1519be28d866e910f23ac44348b391d622ca3f3c8eb0fcd2f465e8890897db015c5d3855911152e0e3c2870e90e323ac438483990b620e25c0c03f135d243e5a1889080af015c5c1483b812e02541a7883b121e0f0241dc097012a20ea5bcc60d0f9a2d8c3a24b6d89ca2db2493c8e90e0522e61a782b880af015c5d3466f8c6a19ba02bc057170d19be04c80931701015e33789cd0b42026404a8be113c21c5c4ee80570c1618d431b89c113b226bc344856b13a212645f6870f0e2a278431a89c1093218dc4d789d90c1627b43d785730e82241c48488eb11ae22e446a8b790d8626dc140892697db1d4c3bd878b13da26f42b9874105022424361896191ae23522b5c7890bc9015e38b89dd17c2278433789cd0b42015c02d870b0ea61dec39c878913da27442b585730be60f7c4b0807913b21074269891117da27225f7c61702f92de6305863716f12fb648383d307be23ac4e088710c2e13941f9849908252f9631886b497c319dc04c80970f0e2f7e31786e08fdf0d5c3a1466f8fde2794337851711152dfe34683f311df0aa43a048bb819a0b3c48d835b111f2ccc15647ef8fde19ba3e7c7cf00e51fbe37186e713d2157c4e2466f939a015c02d856b0ada274426e8541170a279428d8507138227242b887150fde1e1c4f684dd0132025c4ec83f3098e224444988d7115a22ec485888f16fe1b7433788ef13b9223e3c389ed0132025c04a807700f21a1c35787410e9619bc3b2834f0dc226f438483c08fdf15c44f087af0932171445388eb111e1fba5eec3f317b3131c4488bd191ae22ec3004bcd8c2e27625e5c39b0b8d2f1e1b08745177f2d9415648ab915a22aa5ddc17712362ee62e38bb5849a228a2d5c1c7055d16865d385a1111601e403a85590abe16aa5d9c741175f1af4480c901175b240c4674b9d8dc627a22d0c5a1173a2e9e4f48ba58dde26ca5d1c2f702292e76445807900ea15642af85ae97231a243004b8d8ee6126427d85c48b43015c02d85970b421c542b647b78f6e22aa5c3c9e5170b1ba44d945fd81c217f25c1c7f113a92dfe04c80970dbe1ce436d47b391721ecc483874096fb143c3884b79935e2dde0e3860296df13c45b6c4990b892da63b1835b17fe0dda5b2c907106723ac4194b63920e2d7e47588b896771b9c4e247b7908a1edc46c4b33912622b441b49b9850207ba4adc6f51389249e17889bc92370334264488b938a1bd44d947bb819a1eec44584c892270a0435f49118d161d021c6c7650719243e17889b691df182c43a89d8918305dc07948858e361c644dc89cd10f30d5c5df4859921a0e7c3dcc7b910b121d61f988738d2e1802434c5790e81212624c86bc908b1de424c86c490770d3c1b083bf067a26e2417c6970c0520ae066882786a20ab2412c7190b6520762a083d30981206e41789030fc51e8e47987a2902f05dc1d14813967601ca408c0cd055d202646787f992062cca3f8c6f313651efe18e839e8f431efc02a479f8f421e7a3f7c12313b11f7e10682110a6a14cc08d8121087210d459b434b91e221e21a4c34b00c60d22028c4a300a11f761a288088fab117422c85f28f6b117c1f147b18f6228a450c861714491ec63d8862d0c3e2c123d8caab0c322a9a3d7c9e10ec227b23d4c2df007e03fa3d2cad70a0e2b123bec77d154e189c512477d8c22184c50c46b38e2a1c6458e857315c51a8e3b6876116361c5458e45fd8a12135a2ecc1d5057916ee46b88728b7319642f9446f8bb20452233c3df0985079e1b086b8803b254c00e84670586000448b81e70e1d11ae0de82bc88cf00744a98467123e1bcc377894312ae18dc3c5891b05b224aa233c2c30002245c38881e78a3e2e0a00ec9530002245c48f801d0dea1bcc49989430a3e079c387438f969a180a0f3c001122e147c06082f705fe) (ReplayFast.packedGroup 6 0x444664d1994ca34645054d1d8c5e2e3a68dcc8d161d1fee3fd8b2b02f2123c2e54d198ade15e46648ad29a2f141c28f89fc9a2b0f7c2fd4d1387be12ea59bc1a7166d344604f84c88afb144c66340f58afa03d2687ca450d16291a059c0b301fd34365238d0b8d1a290a684c61f1485341e1f5841299a7334c1554d058af2132206bc09f01ad2ef64188905055a1d140608bbc9a0705a41e14d018a4e33d267fca9b06a229a267ec513191133ee17783ba99f30f4c2fc40f581ea171267bca950d1a2a4267ac6350e15337617e8cdc99e718bc3864cf1863a05bc1cf4cef8026003c01d4ced8ca6113432a4ceb807e106a674c6971611339e33384970d79339666f831099c718745214ce18d162cc266fc7ff12193376289870e99b71a345984cd98b761fa266bc49909fa171266ac56f01822d52669c1c7148533461e283d4999f126434586bc999b141c3854ccb93ae26444094cc98a12331e07084d4998b07140e08b2c9987151424985c4998317dc2f98245036d32fe3ea84a6997b0a041ce4cbb81c20aea65cc281123932de0e3882e992f32dc24c8c9714c532de54282f114a532d65868499155132ce3178c9f09322c12658c8ab0b8932be5da8b6c995b32b455b84e1154532b626f84e5153932ae5b3874099531ae46318ca78f722432652c62f0be9328e1b08b3e99430a0416c839c993f18d45534c9d85fa1c4a64dc361055932664828740992f0bc454a4c958e2e2aa2649c3d907a1324657c869715ed323e1b283631025323634b8b069917147c644c2f70e1d321e34b8a42990b048459b4c838a3e31e2640c499083131fe048808d0b9531f65748acb0ae22b6a4e6c9cd0026003c008808698f70a0447c4007800e218a63cc2fd0e1d31de17b870c98eb05e43d687fc9793071c5e44c73947a15c451d42e798e60b9c16e8a1098e7285c1708a3498e331c416a82e1146131c650882cb14251ace3598c6f15b2160c5644c6f8ae615e456346b395ea2b5c2b88ae68b4f1acc57845a58b4a169c0094c6d88fe12142174c6b892e12444094c69819a1332633c03d0072135a625ca09140a30744fc4c2d88fe12b25cdc4ed1235269e0bb85c88ccb267c33249a386ae0d84528499f8e8a265c616499b8d121942332ca6b06ee293a331c665161a198c57d499786c21d122d6c499007e10622d4c5ad010616a24bfc16501d525de4bb897f09f61404500497f954613fc4fc497795e2282c27e8aac812725fc4bb4049812601224c9c99314260b3c4f7499385ca0b344f946658cba199457c498f93fe033452c497f92fe2b242778a009317261c2b684ba930f12fc0a184ba9307039415d497f89ce13fc4fe497b810e151c46b497795e22b4c2748a0a92e728fc51d84e71491240e0cf890292e327c417b8a3092db1834512496994ba0bdc501496587ca12ea4acc351059a0e724a4c51b127b18d4388491d82ee0b941d14903846e06da47cc351059a071c15588f397e20e72442c765110923c630a8b9a90d31d5c43447cd8c1a1f3200dc9510035239649c88f091c724d447248e1925a238a46fc92511c123764ac88de91af250446e48cd92aa235a456c95d119922864a688ac913b24c445048999242227244bc9191131224e4a4889690ff2514449487d923a21fa426c92910f9021e49e884c806f009c01b4049804e0122022c0270089011e0138046803f022c017801e8027004c04340118022021a007c00f010d006e4cd801a91e3260c00d48e592fe006a471c977003523864b8801a91bf268c00d48dd9316006a46bc99f003523364d3801a915b265c00d48a192f6006a44ec96d003522664b2801a912f264c00d4893931e006a43fc969003521f64b9801a909b261c00d407d80fa006a03dc07b003500f601e801a807700ec00d4037806e006a03fc07f003500e601c801a80ab213402a4007909a001a039c8a100e51f1646687c48f5b23343d64861919a21823d3c8e50f4d1f6647987d8903323c440c480391e2200a3edc8f10fb5066e47c819a90b723e444c483d91f220f23e4c9030f91210e4818896826b216c09a40a190b602823ffc85b10851fb642d87ec8fa322b43e847f7915a22723fac8ad112511e646b84788def237c37b47d991ba1bda3ebc8e30ded1f4e47086f688f321f423c47d190fe11e20cdc7ff0335054e3fb8152826b1fd409a40a18fb202823e4c7d7014101ce3e980728f8b1f4403940558f9201523e1c7c300a91eb63e28054800f1eb400347a78f4e001a5a4c03116912cbe0198b2e983b1db460e4c4585fe312a24dc63711610ffe17f8c4481bb0bbc06e4285811e0a12141c08f050505e6046817882f702340bd41af804606ba06bc03101ad035601880d483a300cc0e841cf8066073a1eac03507fd009601283d48083024424d401f803e010224ec09109392df631a8b7c9837026460d441d807a10723dac02d0f691a8e3b986a2895b0264256440d807a1032204c03d0811102e01e840a880f00f420343e7805a0f9a024c037009112be04c84ae894f026425344ab813212aa254c099095102f601480bc817f00a405f4297812e0a5a14ac09705290a6e04b829a831b02540c64193812a064a022c0370089011e01b8046831f02540c740e9807203a2075c03901d5077601d81dc81db00e407643e3805a0f8a14cc0970531)) (q (ReplayFast.packedGroup 6 0x21f43058df31ae225344498689004e0af40b18379128212642b5878b125a0a0408486c28ad7030438784dd0ad6144c49c83f31722243c265456b82c600340058009102a22621bcc7890e1e142c29280ea8213002c004800d11320b6402e834f1be635c44a688930d12009c46788db172a1ee46b5884d06f21d0c4ae406184da076a02ec02d005617dc6f98d71129a0034004800b112601743588ddd12aa226401380610c1618dc31a887d126204240ed82b905821c2417b8897007e2484041816501ce055c254856b1272250427483f3093236fc5c8492180122052084c92d0016002400688991262182c013808102120ae416082f7102b2494075410980160024006889905b20a0401381bd102a042417b8897007e07bc4068b59105e37f2084c02702120aea40ac6890f121dec4a0895d093220bc45a86c28213030438784dd021224e41f98dc2821313740058009001a226416c802719fa37342858897126a250401f80b502ee07bc3d487eb102901766f980271bba255402e800b00120bc43c582b9057630ec38781db010209841e0810901d6142c0c74259805a00ac2fb424f84b2093c1ce4027804e24826f2cb3309953056140891989321b0a013c0271232003400580090dea238c60a851f1bc93056004800d00161bd460a88e29bab142425f4b37865e1d641ce4359858a0d6406982ac835306a459b458b8b160fbc26347bf858a0d443df4dcf8d161d0a013c00d001600246f28009001600346ea800d001600240138dfa924b37346e740298fd6215a013c027125a37a44a08925001a002c00484e90dea238c01480870ae222ec6fec71512b937e6387870b0c6e0c026f4c009001600342618dd4804f009c004800b001a37a46fbc71b11b9206e07d881b055d31460e383f318a124a63ca863b0e25233634e87ca86d30da406482ac805300b401485590981009e006800b00122334004800b001a37a446e8df712ba249444c8df91282009c16489291bf7239437a88e31b9b141c60a40278012002c0068de911ba22643c58919004e147c6e7492992520d842bc8dcc804f00a4013800905fa337408b811302fe03b26fcc00b0012003444c84c38dea0034005800911c6145c2614df78e2a37ca6fac839055d37ce004800d0016375444c48cd9bba23326e6c4e91b9937c617e8b569bdf034c2644ded966a0aba6f5c3f318513776006800b001237726f4c6ef124133c61aa8cf09bcf15c45b64de58dd22332349c58b0d25378e2b88dc89bc3075c1b782be9bbf23346eec6e91131017e02f80270056080c10382610531376e2898dd985fe1c3a6ebc28103d1363e6c780fa92b30a044ac4dd58dde23726e9c3f3172137462c188ba96df048c5da8b6e928b251437988989b9f1bd449a4dcd819a0ab441b87f51235357e6af839e9b97056c0c84dc98ef22db26e3c5030979371633a867300d1370e2658dc1921e18126dfc003083136f60e380cd07e6187c01f8c291122225441687ed107207bc07e8391056136ee1fc83fb165936e637986f516020f7c5624db7894a10ba6dac3cb081936ce3778b1e9b63056c0c648d793a2004400788d691731d0c0de88b89b5f141c2694dad916a1afa6d5c15d01d136a61568259055d34763ca8d1c96eb12f425f814516e90f6e1ed8d5a9b4f157c2ee4da58022004c01c4da38b2a10726d0c4d7090a10726cfc50109da2b4a6cec51717111b3e36785e69b370244045841b137d36662af85630aaa015c49a87dd150d365e2c18aca9b2b128c2f348ef814602f2349c69307de23ba6c9c7971905364607e8d8f8fda22526c6c7971711362e1ab8d6a9b13302425f855d1b0f107c1e583e49b0b154c25e4cd999b233aa6c1c5e10bce11fc2544d6d85b235b26c0cb5f02f935fe3a089110d1a2c0a67ac7970a4233d26bec48d0bc906b60178033131a06b40f64d7b8122023c361436386c635e634a874291ef1a0447b4d778e2e1c6456f4d758276179a6b8c671005600b42fc45a18b4235c2261c029005a24d42af84c28b43025404c85a10bcd35ce2af84bc9ae3025404c85e49adf12342f34d6d86ae35ac65387449ad70c7465e4d698a2a154c6894d2b85ca34aa684ca371a122842668c4fd19a1359e1728177074135960e086029ac734343a04d618c6a0f7c2fb4d5f8f7222ba67cc1a519f135761ef8d5b8a0a12ea6acc5090979355e12881ee8f8b1564689417b8f8a05ea6aac5271279354e2fa85f90c6a0f8a6a8c3df097d110e5aa8c090146110a635c09118d5332e4a38cca9a9f144c3884ba381c2144c5d148439086228a6a6c35719430c746504d4b86ae1d126a4c51b1a25110e2838c09097634dc05e83cb0a7e019439184830885351e33685f29a8b0fac2fe4d3b8a9234ea6a1c35718c70c746314d4189ca04ce24c8b6d0266172a69fc4950cbe1af269ec1c715d534ee08d8534889714d422585368ffb00fc20b417982f21f163e287fc889f172c22785c69a73076415c4d37826e029405e4d358622214641e88509a671a3456e4cd1807e1064668841a990300d40178c8112f10f3e1e78483080d34c63f388a69a5f2d0c303436586ca0d8c5954d2d891e0fbc20c4d2b86ae349a694c51d1a25349e1918177073d26ce4d9800f0026004444c4c538aa2314a692c2ef1975348e0a7814b01f93486008887c9a3f) (q (ReplayFast.packedGroup 6 0x2e944f48719110a16bc4838b5f02fa36bc4e44097911627b402b89d113c2126402c89bd09f618a45ce805713a21de403b807500f21c5c38c888513ba2734483890912161a2c2b988e912c222ac38186c30732172a02dc88b13da015c4e88059137a27843bc8499138a13c45d3805713a201dc03a80790e2e1c644ee89cd0d1615cc2a183fd0b890166044840f0fe2275402b89d100b2016c5c3888b04460f8c04b86591c5a38cc2f689e10d0a277424c878b199a27245e68132812f2e1c3f889d50132025c356862f0f2a1b82356c08900b6103c11183e3111627b45c383d30fe2275402b89d100ee01d403c89e10f5e126435689dd0d162e944f4878b10761c6424d8c83139a26bc4d585730c5a13f43a38bab19d51ab6044888b081e01e403b89ed13b227843468617083a015c4e884990f5e01d43918717139a27a42b98741120e242c5af88ab02fa1fec4e484dd1c2d11461cd89308447088c445805713a2016402d86591c5a38cc4f0868513ba12644ec861708a1088e5c382230f162e9a111c88b170e022403b8079122a257c35683cd003201dc02c86570e4a088a4afc05713a22e1c48a89e109321fc44ea808907b2271427883d313b2257c30b841308360fcc4e48cdd09362e044d5495f9116277402b89d10f5e27844368871172a234c7138c1d13d124563f889d50132025c5ef488b8e2a2e9a3fdc5730a8e17121cbc3970e0502265c3808917da222c4e4445193c21a2402b89d100ee01d403c89ed0f5e1af44678b951c01052e01f82e503e1022604489d88267278402b89d113da1ebc3458baf1c69022604487f113aa015c4e8805900b617cc32c8e2d1c6627844ee86850932185c3448dd316be234c35e87150f5d02265c289e51c56272402b89d109ca1fc44ea89d907e6182c31789e10c6e26bc04489ed00f201dc03a8133117a1fd426385710e3e2732099c08913da374c38e89dc81130fcc02b89d1093213944af8089122a1d842bc868d0ff2228c467886d0266172c36186bd0832104c13b828104fa114401f81e30f82181c3fd8b43029624243a44e358af22442719c7f113aa19c45d34e3189ca048a717c015017938b63f889d50cee2e9a715cbed170a2794445cddf111538a637a89b29c4f1c544f6805713a201dc03a807913ba380648885731c01333e3168cce9c4b0d6c6b84e238c0e38866fa88be9c3f1e143854e1d8f2a327270dc78519052f9e1578be703d9386664180bc9c2f015c03a807909a61c8c2d74e158ae61d02682c4df1a09384e33487a09c230b3430981c70c06317e45f883917d130ce3458c5f186530463b2857306ed015e02b8ba69677160c091482585ee1c4213cc27918211636065858d099116e631681e5807e0b940f2447787a616e2236c46d08ee1af202bc0570f122e1a2d0c35b1681025614083a280af026404a80570bc6168403a807916762794285871510492cee38a8057013202542f185a100ea01e438c8b3b0b65155600b80bc80af155402b4b3b8a062cea707c4eb17b938365a1890910d1382e37789b29c13185c6f44e078b062732702c6f31365380e37489b281db045c08a80a301d9380638c89cc9b6b10bc6da84309bff0a4c36c4dfd8c7a0bd43864dfb8cb61942030c06105792146428830e9af309446bc4df38dea28c26f4c4ed17b9377e28384ba9bbb118c0a280689b9b197c21a86509b8b129428a85dc936f26dc008800f0026237a6d2c78f05261b826cec91713521f1a44bc9ab0022004c00788969ae30b14155454f892e153c4984d6b828202f2677ca37148e28ec30b83f317b2319e3448a4492ab2fb44aa4c259422290c5188a47146a28cc51f88f985021de447c4c23967e2b323dac4270f69304613f8812801300246d248f7801223da5bac0091b892d4e0048b74967b0024677407d801201f203dc00900f500e6004803880ff002403f403b801200ea4aec00918cd00f6004803c92ab0024612439580120e524a8c0091845001600480048fbb00243ee494d80122d4a4a2c009167901a6004806888ab160c3a0444188aa110211bc2370445250638a871b071124e609f818e926b15e426f88ba926315e42e2492d819a03e2492c63b12431484385406180c20aea44cc63d0e2520563cb8d9c8ad7057407541e98b0624420d5c571098d009e06082c0801b032c2c284c8801709ec0d581e880130024006800b004e2512261c157078111ae060846a86f3160c26442598b061d12084c5710991017e3c2870c80bb1e2c386402d8d1a224a015c2ef01c20492013c00d001600246ef800d00160024015802711320174006800b0012006c26189410ec237f2013c00d00160024015801b004e01743a988dd04b21dbc3aa876d0c6e23844ae894105e22e245ab83730a160ae415d81db010203aa015c02d005618bc2fb405d805a00ac6ee89551be601744a88677182101760068009001637744aa88931be635c44a6802d00561ac4344805d0bf619641bc870d0f1624b402f810910f90de6015802d00ba17ec32c8df31ae225340068009001637744aa88930d12009c17a82f110fa24b4084c6190502042435f405d9bba25546f98d71129a0034004800b11261a2444c80270c1618dc31a887d12620174178892d0502042436184990986250202ec00b1bba255402e863700c218d4498800d0012) (ReplayFast.packedGroup 6 0x2c7c58887b3161110fe3798afa87cf290c51d8a4506ce28da113c01907ce17bc113843f1aa639ba739c113022a04ec05f4d3d8dea29222a8caeb14f22a445218c6314090f8e69e8a20844f0f9c2f78727010a020c00c871f07120e14737862f1aa60bc403383e30ade167c2c88723044e068c0de82b70e32019431a8637009218bc00a860b1d263a1c74780bf1ce6044c26e85509ce739dc2a8c5510dda2af43d98aba8aa3154456b4e6f8e3239ca1f1c08300320054391853f0d4e04a403283e3083e109424543e78e4e0214041801907ce109c38f8389070a39bc5c4878b1cf93ab638c8e7c9cdf1c647374eab8e8a241c5af8ddd155e2b54588887516113aa657c8acb15ee21d45524ea79bba2c7a752cddd17f13a8e17387029d432c6c3748a4a9d3f1ba45264e93955e3a4c58b4e9d8dd62bea74dcb1f15aa15e45794e799cf22b2a74ccaeb0af22b3274bcb1915a215e45774e95994e38f2749cb1f15aa2c445798b0917560d9a748cad116322c145868e8d16df1a5c5ec455195ea2ac45628b0b0aa22dba747cb19160a1ecc5864c4b9896281a746cb0507e62aaa745cb011d131bcc5264e879d0e2c643ab8aee9d0f1d543b68af49d0b2c643ac8a949d072b4c2bc8af09d030a341244e7f8dd62ba273cc57915d139be73c8e6e9cfb39e46438afe9cf71dbc3b68a8c9cf31bac3768ab89cef39dc73c89fb09d22ada73cc4df09c6280273bcac9156613d44fe4e758dce28e2739ce730dde2c6c3738ac29ce7292c738c6e314911d9e3b38b1716361dcc5794e6f9cde2c6a736ce6d1c4f1ba47134e6f8dca2bfa736cafd0dd62c6a735c42308b20f8a734cba50bbd399e59782aa9ccb1bd44714e638dd621fa730c26d070d0d3603280670699397e3778a4c9cbb194c46188b69cb7071434d860282e300440b84d958f323652355c45908be179a23bc08101061aaa209c9610b761af423b8412872f1dd427d83971089321608d8c849cb3038417782be970b14145c24e57897e261c05e45a58b4a075c15f4e558baa173c25d422d998a12f411680bc9ca7179c2ca84a89ca312a42f34e4f8fba1cea456c2630db905c60078013115902ce0b880b297f70a341134ba995361dd458c48e58026003c00888e4835f13fc31581af1c7909565d48068845b019409d84a90bbd06be5fd8702832f065c12a822d035d39361fe85c8919b098414b469f8d3e2332725c6970fe139266048ddf028211840344801817601a20d7c1d1100206ba723c57309d222ea722c6410a360bd43884db18bce36c42ee4e438a3618ec5f94e3d8ef238f2720cc530e811ece34b87b3105d38fe32d8ace9c7b0a046b34e3b8de62b2a71cce3515a9308e52b8c23143938de3cb870e9c6b1bbc51d4341844200420eac1d50c8d0cee19d833900d10cfe1a0833f00d138ce21a88129c5b2b443448acc9c570db415c4e278dca290270bc6e31495377637586ef1481015e02b8ddc91ef015c47b4b7580ae2dd25a9c05716a5004602b8010801f015c007401380ae004a2d2c0570b490e5602b839492a3015c4a8400580ae00123eec0570fb9253602b894c808b015c022404780ae011a034c05700d1155e02b855b0aae01a2707c571024538061798cba9a3f015c0098d1e9bc32c641ad8a949a7b34f452d4dbd86b60ab25e8c68d0c2e2f426ddc5e10bca116c2544dab97222d141564d2180ae004c6904d43986a1af23b3cd430ece1da45774d4395e21db458a4d2d8ece1dac54a4d2b814603a2693c3f1091e1062662c0570aba15840344c878de22b0a633c74918a72d8c3014c258ec62fb61ad874897c329ac3af8a7e97bf1bb451c4bcd80ae0f7c68985f30bee261c231824500d12ebe17d870f18ca1e2c5c04bab917a1fd427285790245243e2bc8b7e9133071c30f860482330bec3ca8898815f0fcc2768367121e1332050c7c10f4602bc08c80a0974f005c07549bd82ba26f25d2c13b03192e7632e8a44970f04ec2ef4b858806134a48ac63f12292e065208b3d8dd6292a401c2d714612006401880086f70df41bd89b293db28dc2758a3a93d3059c2f149e580ae1b6436b8291094625443ee873a81c7038c03d49e1895217724eec3571469276628584d293ab29344e8cc871489272626f85710b89209e1628826938b1bcc53b49c1946a28cc1918c24937b029c09449af946a28c44f88a330cdf0b3c1a8866e8013015c00780089357291c6338a428a97314c55b854b15b1064e0c881930276010c089495f80ae0044009800f11b90fa6216842f08b20fa24adc043040d2456021820491c309bc03b489381ce135203bc05700ed222e276888a8b430b3c2d046a98ec238d2353c6a7010a1aa2445c2cd1b79221601a8dba907700cc66247f18c36383a3d7c6891c111ab63b28d2a8cdf1dc46934179811a05e22b5c7651a850e662728d2c86cf185c6e9423785da3782111c5031ae5035e0a680d6833f067c11b4133814e36aa04cc0570022003c0098892812f015c008800f00262382044c0a70ad501e602b836680ef004459e4075836e17e2030c2f71aa9015e03c807700ea26cc3f889d500ae27045c289e50cde256a02dc0e500c1015e02b8ba680b30d6c0e38d7080af1fc44ea805717c22e1a02bc059137a0224207805713a201d403c89e1111627b402d809713ca276420e86170d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0e7418b1c850f0a1c1244f378dd2291a79acaeb02fa2a8a799cacd12362812798cacf1236281a797c6e9147d08d636182350d790256548809514493cb61978a6a9e572d0c44c4f2994e2295c544835118453c9e529812314bd3c9655d8a550b56286a63fcc7f139d3afe75f8a329e472a541a88a62910b073406888849e43028c01c4f1f85960b8c4f949979e3e1a34531899714f93c7e53c899714bd3c763758a5c9e371bbc51f4f1994d60d6c5274f1789ae028c4ae4f159c2226da789cad51612048c5574f1185760ae401c81d900113c3e1b08a549e1b27f427589f8884f2a041b08a66884b109c21285dc9e172a045848b1114ce1a5c59841558a7e177c0aa86628b87140c2e14f0994ee0d5c5474f0795020d5c54c4f0594f60d5c5494f0386a22a3a2c8c5910d1a1a2c5814591960a1a5c586448b8b22122a77ecdaf1dfa135a780c62f0c760f9277fc6330c7e0f9277ec59f00111da63b48af316361ddc54c476b95aa292c53388eb14191da63b48a970ee22bc23b4c7690ed62a32054c723015134f65268a47148628dc76f8a3a8f6b12dc3da49c19382292a054c0a90a7234f277ccef91df62bbc3b18a8c9df71d843b28a949df32bd458c877915353bde5628ef38dea2932756c75f0eb62a5269ecead1a7a0f64742c71917bd04a674281289aa72af45628b71157534f675680a91a7a154c25b85590e3e354c779815f07be0d3c75984d307d63bd45578b09162e2f4458f4ef59cbe1bbc5238a4317a228da76ec0831db93bce2ac8ea09de329c406689f49ddf0f9c5234eb196222abc56a8b0906ce2c5a6a9c0a91d5a34f42ac8eb09a7b3ab42f780a908be354c69e8e758dd239d2776c3a707521792775ce0b12bd3ba655f8ab70ef22a1a69ecd3d158106be17481ae9a5b3ba46968b150ede2a5a774ca9916361dd458b4ee78dd629da47cc31d11f10ca61948323146922b613888ac9d5b02a475685591d493b963878ee385ea1912770cee115e61d9454c4ee18eb21d5c5464edd810a0e22731c013001e257c0088e6291f32a045798a6715322c2458b88f914593aee3c58cdc91670a4445940a98e4602a26d6c6ef148d16c6713840595fa1bcc52440a98e4e02a2113cb6316e1040e140876f0d1219746d640a98e3202a475d8eaf02061c7c5ef83d907be0f84750862f080a0e24042807d180a12a42038edd1dc216c428b8797044e1c3a770cc090a0e028c26b4edd8cc636bc765c5171d6510161b788151d66141c7608404837706ec58d4d0f9622299c5848cb7145926f6377895e8bab343c526453d94f21a3453e4381937a14fa159caef15d62bb452d8b25144102a638c80a8824f0c4453f40a9824e3aec38f8385010a040c131826904da09c41c08eaf0bde2f7c1ec83df07c201f476584bd0a7a02a415984d101b216c402385d503fe145c3234ecb81723b72742ce851d961dbc54d4edf87e62f42093cebb0e3e0e140428c050206098c1348eaf0bde14fc38c8bdf07b20f8403e81271dbb01a41a482489db72a245428a9106ce2a5275dc083180a3aea76cc31d06212f7e5ef8ed795861bd45254bdf8dde2f7a769c6ed14dd0dfe042837e9da31a5c3a546638cc614fa764c8eb16ca1d2a763ca6905962932331c66309793b0e3ca8b889d83167c009800f12b9101626a84d300120394202803c8bab174c2ea86dc9d733b546a54ce999d22c4273dce7b152a1dc45774eb5801e006a755c4f115913a9e73188dc964b071c59c42d185a229941628a9685a30b445924e198eba2bba628cb1915ea1dcc58e48b38f1e1b72113c3a9044d198e0528eb48bd72c5c54c877915e5089e1d385e682bf3a1c58f8b170ec22bca081c727020504a658f8b170ec62a62081c10302be00441348079025217bc0d140af955e2c445848ad5162e28340578a6683f72c145148aab14c628246288ad0815f033405741bb8dde29220afc16702be3b0429f41298e461c7c134826d01023b0c081801507a6182c6028129084e07ec0d181a51da2190431d84bd0e32089c3a9870f0376018c70c80bd05ee0e02113cea70ade0d3c3a28907121222cc4b0822715fe324457d8a231d8e198c35f836f05022a3a113c5eb0dd63b220fdceb90a7d04a60818c050e3e098c13880811d86006400a83e500ca019c22c81290a7e089c7688eab0ea61b7432281fb0e1e141c28b85b09d573b442b78719069e182c7698eab0e32163c28381bb0c7a07ec387879b175e1bcc3778afe9dab329c3564ed38e323a9a768c7191cd93b3e3318ec915fd3b3610f81a29d971d547424ec99622196c58b4ec794462bdc57c8a5d16e23b165b18cb69d87040c75685ef044e3b063918c049d331d143a18e970d1a3a6275fc6f514dd3af637789c0844f089c75dc16702be14fa113c01100f209a40d14103844e040c1ef8eae9d733ad425e4eb78e323a8275ac1370251040e393871f044e3abc2f787190206167c2c887231d423ace3178e9282071c8c041808507120e147598eb102062054749ce9317f71bbc085ca43147628fc5268a47146e2eac1f341038c8e07545fd82ed057a011c081810b09792c8e5918aad15a613945784eb3810602141c483851992011c7588bfb0887110c6d74bfb8c8e075417681a317f607fa758c62f1d433a84738c6ef1ce13abe38c8ea49d1f28fc3ab8a4c9cdf) (ReplayFast.packedGroup 6 0xdfa7dcc2e913e137ce6f98a549f6f2a5418e8a4687730a341dc4fb58c0a22f43fa81229f670fcc7954fb19ee60aac52a4faf95763dcc4084f9b98c6292a4ebc9d71f3626fa7d6c011002621fa7d5c1890bc5036e06d80389f53241c41985a090b321645b844ff947e13fc4f842e394660b8c4fa4fa796c61f327d2c35d18d50b7654882dd14853d4658b8a991ea22a027d1c6eb15a93e8641c82b09f3f19fc7cec3430e75235e00988d69f37024404589c707e61062441c2f903160f0a24ec88309393e660e38e209f2f1a841fd8600893b2cac24e816f0b9134860078d209f2b030407c4f93806a00cc3024f91867a1cea7c7c78d0e7522e634b88fb11ea2d7c5ca88b90c053e365ca8c0485c31ba41708a10829b3b64413814d013e2cba7c5ca7d1662298a23ac8c71211036606c803888db11b423a88d316be21ca7c4ca370596294a7c3ca39059629527c2c0ad10750b8617082eb13e1355e0e28d569f0717b40544f818e8a1d042ab868d0a713dfe2c887429d973b2c58e4f7d955e0fcc56a4c5f838e317c65b4f7b96222e4458b4d1f801e347a142c7cb103e0a127bcca2115da32dc52d49a3934633fa7bbca1d159a2ddc52b4f75956e126454e45db8bb60efa7b9ca1b038e29527b8c6ef14893dbe3da89b29edb00f401c84d89ed71bd451a4f698dea28fa7b3c63518193d965858a2f16262a6c5348a83164a2d1460c4f639b5a2c5a7b0cacb0de628ea7afccef148530366068a390de229027abc3bf0e0a0ee2788ce7f15e53c2e5368a19154e294c60c8a849c331d6c70c40a98e3202a2781c6f515853b6e76d8a92815302a45ef83d91d49086619d821900d13bf67708b1f15ea1dc454d4ef58dd62a3a76fc4e109c627e2755c7410d2e3aaa408ca55102227ea756cf0314ed2ea65d48b1d162a1d8c54b4ba99d5a2ea276aced5163a2a5c3b28af09dab3b543af875d15193b5657a877715353b361f984e117b10a1e3a28eab1222155a10cc219050d3b2e532835b152d3ac623f84890db93aae549837714c102a639380a89cd328fc708c6f315d1378652386f5157d362e3798b009a732eac0be4215842a21b263dc62f1d49311e14a86dc980b16443a0498394c20d6c549490f92221a2c62348098436068a3dac6f310fd170e58287551615155e6f08a628a732a441ad8a5e881300440ec840888f7241c5af8eb088133b3400840a98e3202a21dbc68d1c210ece21f8a4686531bcc57f40a99d4a1c6405441179426328452840a99d6e18d431b80490c5e17bc38f83d30c162f7c05487b50972155c2a9815f06521024353847b0a7614e417e8cdd022e044c1d983b702fe036c124895d042e087477e859107d60f3a29dca8116122c5c5168a4b14ce109c0e3868d16620b1c5ff45399d56120e3778a47148628444f88a31038e1a34169836117fe2cc223dc15f0d4e3b7c71a86ef121e28dc2728a3e881318bc2a986350c6e182c39185391d6615f46d783eb0d4e16441e78af316122abc58b8a2d141a180424c84fd117a1fcc67543cf8dde28dc5238a43147e29144048c1c87031bbc54043298aa618bc0af86350e4614e47598daf07d61a9c1948b09155e2c5c7838bd086533aac77a86ef13b902a65ef83e11d6e18d431b862f0e3e02a430583290e46120c25e898308120f3c331847b02be14ec05d83810ade1a9c2c885c31e1514ee69b8f5f0a7d11ee2c781548813120c25e80ab0c6a18dc317860b1d661e5c6c98d37081211ec2b781fb0a761d54057453b8812164429d8f0a88f714fc2ee847b1809260e31a881505e23acc15d898319760f3c0738d370a7e167c788490f9c6a1bbc51b8a471486243c51f46a79cbe2c7a0fdcaab15a2291c50484ed03f510262048ad68b87397c3a0890716be1bbc521859394222ddc518453b9c6a10243a089070dde28dc6c08a4288132c2c5178ab1149a29a450781c7007e0b1c06684ed10350ca65ef8eb70c6e18bc38f860b02521c8c24184090652122e7858b1e86533aac3778329148e290c5088a3518f628c2241c6350a0e3b2a204ceb70e3e18bc31b8bdf025217bc31a83e10e460d2405484bd0b2634dc20484830f361c3c16183cf0a7e15bc2458a81162e28b458f8a99149635fc6538d8a89173aac3778a4d142228d451f89f113563b543a043cf879e14ec6d744838b86039c24144098c5e1a9c31a8eb30812122a2c9c0bb016e0bdc6cf8069007634e40d08f56891712f41f086350c5e34dc73486630a7e122c2c98ba50bce1c1415d80a31e2139a6602853b010611ec7344f5f8b46167c695840709ad198e254808308fe198a7aec70505ee36c21c0c38109a927164e28a329eb72bdc7acc6f31485270637789c09eaf0a6c1244f5595220d4452f4f5395023aae3778a328bd739ec2f54cad995a2a7c7558ab291f323e454c4c53838e314c5984f518d1a1fba795cc191e5620d260cc1c718313cb61948f2d14653d3e65387ee9e9b0d5c69e4f4b8dd228ca7a4cd4b19ee1d027a3ca4d1e8b28cc6a58a349e17343c5b18f0a9e1b0b1c5244d9f8572041416044ef9e1a367c2778a9e9e87121420344838b1e140c3318c050906134a7a0c6ef14853b7e58b8b0915aa2abc2138ede924f249c4834f3f974a1782053c0a700712e765ce8a4699ff33fc5414f3d94f20d5c5484f3b8b7633aa79cc35b14d5)) (q (ReplayFast.packedGroup 6 0x71c7ea507d8f121c2a83dc795171d41e6419903ea0ef2a641ad8a668baf292c7128a988ba7174c2eb870aa0eb2b2c52e88eb140520464088ab2997b2a6c65e8a2e88eb194423a8742a0e72a7c5518aab0d522aa25f6cff9208915f6140857c855315e41548beca0e311f42f2506f8f2618f47fd506d80860bfc739506b8c32244a5e4cb0b16322a6c5348a4d145e0cbc14081c70af901665848b1f162e299c02c8a2d1fb620d430c8bc8a0d329443b18a62a0cf071c3468bfe9fd3225c472889d013226cc4db8d21019a138c05a82c9007e071c40d477d8efa2a947f48af6a0c726cc69080970026026483189b6a0cb08fc370506398be228281bc013001e0044472889d0132348481b88a081db0bf40c580eca0c314946ec86450e1517de30b8226848b17dc12285f291172b545848aaf141a28b44458a66a0bf0bfc632413d85160dbc09e49db961228b453381c71cdd252e4a5899513b6204a82ec943131a274c4094c3d85f61e5461e505b838e285a7ffca751ffe2a3282cc63d209501665848a4b153228b402c8a66a0af1b8436b826505293de65758a210c3e3de282acb0915e6283454c8a67162205dc167835b10b1414e3c38dfca0a33aac29c874489e313c454e84f513f113c627884fd13f5413e4f886ef14193f065338f398dde28c2255c42f085a1164255499f9f8229f24cbc2ad19363ce23a4c997133e3c643a4504d8c82412e17f8d4e9ed33da455b504994da305450a405b80b639ca823c2f5186d41161ad8bfe9d830bd461d45a395221ecc549459f8b3e168c0088ec0844f089c4395043858a0b3450850418de628c2613c833184d3f8e7f18a46a07f0b14156503d94ba298432d8a628bf706d42fd45d98b960e6c61f43c181c2176201dc079057900e601c803b057904f61e083bb027a063a5ffcbff0e8540ee4d990198dea406233cc2fd1aa90f7633c83dca07301940318684a06f1a5c81ac61f17b9312631a8c488427084c67649198c2e2462819c6ef162d40c624c903097db15e45f6503184f21b0a817cab100c229a27d2c3f90c0116b61f985ac8d7718bc6a343a38ef20b6c0bb85cb0d760e8c1d0832b065a0d7c7d2417382e6171a815c90711a6229c81585caa05b05bc2e5502b8e920e443614dc3806a00c40198dc29fd7149c442c6411fd50d661628833054e0d646b882ad110a131a814c5210c6a1c4a7d1cfa315953c7678e8a6681db14940764e3d8f7238f44f84d05920e0a9c6825027942e2c94528502594062974811c91b166620aa810c2fb0c821c4a80fcb671165407656b875515a1306e59988ea8dbf1b7c60d86d892530bf42938928a033003c0099018913b003c00980111139406e17f8c3aa033004447150098d122af27fbd00915ad3f663c3863d1fed128622e84aa860f12841834e998e7a3a627aec7091eb9016e00a805a9d83168c76041af8ee606ba2a7c7610a9d35363b18d4c9d6718440be4b258c322c92724c6b11fb1015e02b8e489ccf0ab406980d11ccd30d631a8eb28edf1dbc61a42878e7a0a1a2bec2c50af90cd627283349d731d5c75c4f5d85e23d72142c08f0509317e16c8c5e872f18a41cb4ccf8ec2333a2a7c4df0a9d1fee3ab87fa9393150c4e449e58f322792459c4e1024519fe33f88b29c93091c7244e0f89ca383a4d1c30513453fe61c58ff89f3f1e3c7cf44ef8ab212ea220c6f909dd0f361e6844080af091c02b50158f821e8459590150f3d256e17c895aa02f19c42fa50158d2207260e486028d1f1a3c5955013839a180a808c579187d403e5518a85146e15ac4fc4cdf86ae1fbc66f8ed89ecb2c2c7b28619145d3cce7998a5ea01b2acc54389fb105629527c5cb19160a16447c5500b8dc23174253500995121d945645007947e28d43b28a4c9fcb3f94523500598c62fc44754c4398862aca801cb65193540060bb88589fff296c60c8a2098472b345688a1d0c32308a7fdc5251ff5209629288249ffb1bbc4f84ffb85fe1c4a7fccfed059e27c27fbc2ff0e193fd655b8ab3150e2b1451c89fb06ae3fce2b58ca70d713fc617f8d549fdf2fc44154c9d8f2e149464e482b859e20aa7f6c2c5059227da7f5c2ff0e213fa630f8a2289171c642454fe795d61de45484fe5946a1de451f4fe39482196c52247f98ff2233c3614fe1953a1bd451b4fdf994e15aa644c52719113f765628ab70eca2a1a60bc6f3182d30ce32d8c329f932a3c3788a868cc73d0458441558cc60552245c71f0915308e7bb8b45184523ce16382df13e515f64798d7089173adc75286370c6a3e0c7e4860b1fba2f7c7eb850716aa36bc0af84bf07d61c8c0518e570afa122c72f8591079d3f7675b8ea50c6a3e0c5ef8fd70e463aca0a6c351029923e647c8a809fb72c5c3468b1e9fb316443448b129faf154c28b84ba9d6b004475a4f8b961a28a45318ec51f1536fe6df86009f5b003c7d64fd5917e0b4c6fac0cd1be93f4e5f88c1885632d941584fa1985203341698fa111293f462928c889f9f138427689fa866b0fcc19a4fcd87e63f2e2728bd89f9331ec75b4fc7802e03a2787cf0f14dd32466488b009f8b2af434b8ac49f672a045578a2d15323ecc5334c358646244c61a872e96a32d444674fc38d0606cc2fc4fc1960a3efe54a8a63183228a27decb031526298460c8a269f77090c1a3437f8106) (q (ReplayFast.packedGroup 6 0x34c42d645ff8502185c24c803f02ee173445388a903d621c44b089b9083217fc48c50b58d1a185c70650798b062dfa7f1cf831fad3836706817c9b0b145c6c24f4382ee29aa78ccb1f0ae62b926dccdb914193c165468a5b140220ac53a4db9953236e45334e1195922b542a38ac6871b3ea41c64db9963e3a6c7d483769b2328345168af31532299c5728aaf15aa05dc709803f019a3642683c7ed01f92f2e5068a9914ce2b0c58f8ae502ee13d42b98bcb182133fe2a18bca934733fc4d18f1899ab29ac3ac8a8098171d0c3a585831815263e4c78ac6985f29641ad8a8a98172b543ac8a8897e30c8c3974b798f26142c38543839b4210740418d2a80770bdc6648cbb01c217f424283830075265e58f8fdb0e81260e1bb835b0e9341e4483474794b615cc52c4665963e2bcc5068a6714962a6454085a30ad517ee07c8ea48b47213c5ca88531066199466a89968373135c2698165216903e628380bd0e220bd482590bf01f206e41ef8da10e6230242a8d0b91a5506e605e90bf1bbe255439c85fa81f342fc2d180bd2096141c38882f503ea42fc3bd87890f161d4c7a1874716ba2d541f5856f0e3603e46dc8a4c81f31d24483890d16be1ee40dc89a30aa203e45208b79148d06e653e8a770f9a29e207cc0f90e9224343dc89a30aa206e45478b7915291d1e06080bd2096141c38882f503ea0b0c85f87890f161dec3a98f430e2e1c6c1c885910e8e209e6178f190e851d1e483890d10661ee42dbd03d132e28c44f98a510ad6293a1c8cb1915362bd45268a69150633fc4138bf1181507d628390bc817b42fc3c4878b0ef63d0c28386370c821c1405e839101c233242fe8da1090a261c2778dcb0b5e2e8c1c181f5057d0e4630587890f161dec3a9874712aa377c60483d31b4202ec060806908c202a438b8e8b0b6e0e447f145b78b2220d44198b43120e0a1c2b78daf07d6180429c874287231644782903d1306126446988cf10e22e5414383910ade16dc6838dae8e8f1dec30587890f161d4c283874709ae134c060856f0e2e3a2c2c88287120e242441989611e0a3f8c81e898393062a3c5208e1114b940f651f8a8d1c22296a7f1c557152a291c81f8a629307260c4244f05946e2a145298e1186b640fa4c1cfe30cb640f44c1903f1525319e05484ee8e8f019c6c385a38e62377a1c8c7410e860e44546857315150e461ad855713062964529903d14b615cc24c890f0722393205ec6410a0e02f405140f9941e28145018a0913ea268c5bc40bd8c82368431b90bb01ca03e46d78d8700ca159c05e8c0881f3141c31b86410e32368485d80e7217e1c1430587890f161dec3a98f430ade16bc04280f90e6212f214cca8f03ff1bcc51a41b98ad6384207cc0e50182011c05580bd00ca018c1f2829900321c6c0dc81ff037a1c5c07c85910b46319c3a38a0498cf1ecc7828c668e8f3cf45758a4314f21d1c860cca718c503e658c8a9b15ea2ac45078a4d09fa126416d817701f136862838da0a17f141c8418ccd0e1e421c31b82f5217b028c85d8da19b422d5285dc507216a42e60418165216f10746d750b59a5603a425e80170ace0f927a1c63d0f0e3332051c4bf1cae028c00b8b551e86135a709c0cd09d20422333c6671c2537ae1538dea87572e8c1d58cba8b5729a42d58b0a9a6321b41268e0e997b145c83e4c518cee2f92605ca9b063a318c65e8feb141d2d3e1f683f116591d3e3ca8c0a82e715240b9454b8a962b945798543158516963a785a484070814101828d0371256e17c804312b60812405cc51162a1a8c5784577890212242f24265900a17cc04282650aee1b5a402c5f318ba1b842bbc423197d0fd616681c7169e2dda07cc0f91a62172a0e8c1d1100a202c3d180730aee0fd426350b38e3e29ca806c6ef14793ad62c1857314e2140c53a4e198f1a3712628ce1918a139265568617160d05ee7248b0a828f004c75a412f828e04bc0bd48a18026003c00888a09bcb2acc5378a551886379480650b1907a3b6245ac8b516ed3d565488aa7182a289225ac3d3096915467aa85509fff3ffc57550af883a17ca856cab7150e28e463189faa157071c0f7495b92b6077e0ce81de90a3298c1658a4684ff09fc33086be86a70c741a9820f10a23282854c0350062132c4c0427d8cc209f435f50a794ea296c1a88a8c9bdf25340da80688af715ec6f75075968a2c9269fcd3f20613c7e7ba8abe9ba72acc55f8a9d1ba62aea756c939077d205e53a89f5102e29aa12fc25f14810b461688b211491200e78f880313e1318617c8c608f771eec3f1425f94ba3ab483a419f84be067a759ca6d14ee3acc53850a58e2a3a82851c1b30be93e6e5798a811f362a62850cb17145a244c54c4dfb962e2c446fd8afe92b32a1452989591431427e0bb8a02a13b2d446fd509b85b227ba84cc51f20bd425e0c8813b027e12f284aca370de62a92849c9f121231bcc50150059502401454c508f9ae22a62846c3f3111d4016533835120093fbe7f7866ea1172ed42e5500595022a645798a67141a292c8028ad49ae31bbc51a47f987e612643fc4bd7838e187c4d98d7117ae20d2844cfd5112d421e28f8dd8916b22d460a503589da40d2842c6f3147d420e28d86410e152d6e31a8b5aa10338147d645ad89d218642d6507f87b233027eac3f31132) (ReplayFast.packedGroup 6 0xf446b8797022a2394008800f0026044c00d803902e2064464e8713112e0b0c17d82f11a4226dc4d980cd01323f540e3889d055e20d441b8b430fea1bd40f9837911c6207c7d64191822a23940b88147007a235c008800f0026044c00d802d1c6e0b0c17d82f105fa34844db8897019a0642101c3790b0632aa0c8c60b0132071c7108602828f11440c88709022a23940088013001e00f446b851711c6148444e8525112e044c00d800900ee051c4db809907e630a44488b4306ce228438b83e883230044009800f007a235c28b88e30a4214943cb800900ee11440c8820288a305c408a88e50022004c007803d11ae145c290889d0226006c01c80991d0a41e44e64203822a004c008800f006e01dc7f4849b05f6080a01ec451113a0044007801313661ed44d985b502260044009800f007a00dc31a84ab0a363992228c11511ca004400780130226006c04c861708a205c43468d3888a3004400780130226006c04c811511ca1c7c4e68e0f11222d0c1b3871d114110be2b983fd0ff50646178814786e60afa08ac013001e004408a8b9e8227004c008800f02260454444411380260044007811310fa227431d8037007a146c21683df1edd044e0a389b711ca0044009800f007a00dc43e889d022615f404b88d70072238c2178527112e24d40b8871f139a150c2b88bbb0ee20642217c0110026003c471803d006e21f444e811311ae18ec2be8097028e26dc01c842f091a3a145f989cd02e2150c3b284511821222643e889d0c760044009800f007a00dc08980090a1e3a1426c8bf30b5d21f60098011001e40ec7028fad1252225c444909910f9222681d800f0022004c08a88e501320fcc0a389b70afa025c444817106b62f5a494c0110026003c81d811511ca22240b8857d012e051c4db8039002600440078e0b11ba1c644e6858320461c6c42648898026004400781910e3e27340078011002640ec08a88e50afa025c0a389b700721bac7d6862f17e6145c28f88d712f6225c3b885711775174e38a8bde8afb01dc0098011001e00dc2e9857d1365174e31e88888afb40646908147136e1e540098011001e045464188e5112e109444e8fd50131109628d874e828f004c008800f1366051c68e87b4828f003c00880131366051c103c6ef03231c5446e4147801e0044009800900ee26cc37788dd05821c6c1c241158a0e2572089c5210ba500e60098011001e19942be889702260bdc01c4113884a051c0078011002613743328115022605c45f9862f1edd04562be8897084a051c007801100261374332895d11ca00dc49480ed113a139446b41138cca044c2be889713660bfc00780110026081c83186ef0e2e2372089c57d112e10940a38665040e13740098011001e00dc00481150226382c09d88dd032241bc38b90628afb10940a3800f0022004c26e866512ba239401e803709da13a444e85d311ad1096007801100261374332895d11ca109444e857d09ca235c3c48eea90ff004c008800f007115f62be866509ba1c3a2bec57d084a2274358903b09ba004c008800f12ba239427284ed11ae225c70588dd0abe35cc25d810d0d5639422bec425113a13740098011001e257447284e509da235c44b86650f0605c438280990f2e025c3c4895f0ea6209417f89b7136634840e3835b065e15f2212c6b12076199426e80110026003c01e803717961094382842d095641f41ef8e62884b199481d80130022003c5ad8ea70e2a137481d86650e3202648418d21002600440078b5b10fe1c2c004803d16ba23940b885b30d1a109446b84e9112e320c6448f15012d10962af842509752f2e0098011001e199481d89491edd2e7e71488e28ba718ec6db43e98dda257a103c4dd0022004c007803d006e182c04c82071a3e183c30d8615173d081e04c860b09ba0044009800f007a00dc00482070036183430b86191f5a227443e84ab085a10bc1ef88e320da225c27188e50ba63db2103c60b09ba0044009800f007a00dc0048bcb113a380c1f48b5d1796227426e80110026003c01e80370c16380c1f4809910fe184c43e842f094a235c472820709d2225a701cbcb113a13740088013001e00f43058037085e129446b842d00120f7c5f98e8511c616bc26f84d911c92f2e04c80130022003c30f861110fa3eb426e90c50232417c6fc88970f2613f446b4b9f828e3eb444e842d085e0f7c25288e309e6235a410c515173d207e6b4808690332e5c80846659c06347a2ebd0d10e1d072e0e582139d0a3bf4579854b1795072e7528af3219a2a64506817714ce0b3c58f835b1dfa279c4ab8a4b0cca37e4182879b0d6218bc388830103c22c2486a88330bae40fc0e581cd01822d542b790d7162233a482a8eab177a0cac196890d11861ee41d08283103e208440c82130f81435e31786bb179a368286acb0914ce0d6c4838b7121a71c9458847cd87e62eac3e650d18e2218f43cd50cf897e117c60446659dfa1992103c51f1109077e0ef8206a19b16d46dccad51dfa36e2865c519174136d6022843098db36d40418c6d219317742f290c7827e06326b5c55f044635ac39d50c585ea3192810c7970a424082861c5790ae229a438f8a58a17f302425f83e10ad9112e300860307e20fb441d8b2b0242112c3e04cb19962242a85eca5f14d21d843468e14a177)))) (q (q (ReplayFast.packedGroup 6 0x187c26e86b112fa22f445f87f301ee20e469381ef03da2cfc15782510462053c142835117d229bc3908ac489232d8c55e8e85156a1374559803d14362aec1de8a9d0c3e0fcc0b8848f8ba62b121dec03d1d0a2ad455d85210a4e143c31d8ab706562e3c5ef8493156e2a1c5ef873d0eca3fd4196432b93f60ef450d403d807a3032154c01b02ee14b42e541cd9202244201ece85156a2aec01e8ec1218a073455f832b05520e8e3c58bde865713743a985210f06142c54e8ac520f22aca154ca8716c62aec0e680f3157e00f486284dd1d821d4c17a8e85156a2af455b8bdf0ef6265c56289111216243445587b905521ecc0de832b1566080c0608b9886572adc31b8e85156a2aec5be904b1e3e27ec0bb848e855328e4499897d0c2e0e8c7f0806113f5073601e8ec100bb1e1c5ef403d807a30f402e8bdf007a1e1c6228c130cee295431b8e85156a2a1c0e68521094a40a437081fd18d907364fd8ab305522ada01ec05d1fd62f7c02e8abf007a0cac0e68ee916c62aec0798e77126a1dec77b8b9f065b1c6c537432b8c6e26ca0e6cbdf00ba00f45438a3914aa3a1455a8ee9039a0bfc624904d00861dec4cb80c113062b120e6cbdf00ba00f47748ab714aa28e454382c5157e3a1455a8abb16c62af449989c312fa27ec0bb82a9156624d43bd89971dee2da44c1835b0bb2073406488590922125c19542a99c8e124a01ecabf15763a1417d878b19ea0fa461c8c49156e39dc5628ab30ec200f202ecbdf0c6e2aec5b18abd153a01741548ab3065a051c55b84f117962f5e3c5849a97972a1c55d89fb1d0a2ad455b8f1f1dd205dc24784938e2a2b12247c5730bb10cb655d8a9d00ba2f7c52a8a3913f60b241548ab30c6e3a1455a8b63157a24cc4e1897d0f0e2de461e87151bf22adc7ee8a87158a3f1426e857302ee2fb41ad89830bb2073442c80c9091e124c195c32b065a204a154c9fb153a2f7c52a8b63157a13141f98fcf185222445a18367157e30f438d8de480bb2f7c52a863715760bfc6a78ab307e618dc17f8d4f15662d8c6328c3b00ba3f6426e85250ea61dec54380f3156e0aa45624bc59f521d0a408c7550c5a0b94140832306ae2f6c0f243bd9ee629541698a5513f62acc4088b331c250a5e3368ca484c70ef41e18263052d2e7e51c8a8706ae1fbc48687b91a9a42b47f88a1a96df305448087ee96c71c5c5ef4b3792021d024f4cd5f003516762ce8008908305f45b184548fef0c4429b87f7108127363778717163d0f3628d8bcc833f1b5c36c849f079a067c32b49bd8f123f424dbcb4516ed12ae0b38008881b0bf45d843ff8d6216d454d8ef918290e466578e0e832719047798ac50a361c445268ef3158a391453486410a361c2c3c58a9b058a1e1c3a980f915ae26cc17f8a0f019a1c6c1c840438a4e010c3208e7307fe005c0c98083081a12aa4d9c7891241265e3c4877b156e15cc562497b9a1a11524afc68d08a924a64948a428b8b23542e2401b8ef2006a4aeca4713e228fc7f28a35146e006e24c801a926b19045e24929946e22cc51d48e58a2e095425e8ba1017302e403d48e389c6363c26448df932e2c2246ec7991f5511062208ad3141613b45564255998a095246bc59909aa055c2ef48a1941e27fc10189fc8a472c04574857315b501fe58e8ad304062b8a03ec791030627a41de407b80f601fc03e8008840b062c2918c6083bf18f428f8dfd008e077c102489d8b062b9244bc7910fba0ef2444c785171d21fe646874a8ed31da438a8ed490fb101c20e884d802e395a40fcd751b611ed659983788e13431c2ee46658a3235ca2e6c25916ce0de2009ccb7168a004a2c2ca9b0e3e2a2a2bec03100660abc4b7446185f22f8a1f4c63700bd0b5631c86b4840f160c76641718b062dba0a5c7830e15051e285907c822b1bcc56d41138c5e3032079d009157d03b65658a8f204a29da04ccf651631025e23084ba810f13a45dd403d956a2afc52a8c430d1a080a01cca05160a2bac4608aa6806f052c67c8cea803705dc27e85cc80270b5465140118d1241aa007c77301e5002633280390026004400781130036045447280090132081c0b887610ec61d5434688d7012e237401b9021113a185c0be88bd0fea2cec04340378022004c00781130036002410381710eaa23743b088d70ec6025c38b8753022a239401c8d21006e237c40a8b891d0a14847039036806f004400780130226006c04c86190012081c0b8875511ba1d8446b8763012e1c5c45089b3022a239401b82a1196e071c16380ed117e37d444b402d8fea1322004c9b3007a235c0048789137900261038171028e025c008800f0026044c00d800900ee0fa4690857d11be00b42c28c5b0581161646f82d900360a0448687b91a9a2134160834f166e37da2bec3e9028e025c69082d9040e05c40a3809706b63484008800f0026044c00d9067013111460e38bfe87d3081c0b8803d11ae04544728011001e004c089801b00720fa44db80990d1a114444b8c451ff6227431b90791cc6021e38c808688a3081c0b88147012e0d6c08a88e5184e23aa1f4c2f510fd081e008800f0026081c4d94153823e05ac1aa8585019642c40a941f397ee181a0c8c1691af9051e01e88d7028e06442de811511ca026484086350c6e36346f8889d1a4242244db4191828e) (ReplayFast.packedGroup 6 0x22ac26383eb1d0a28f42a189c919ae171c2468fe101e212d42154491947631cc2bc871f1499108e5ef87150845123e06b86f51476010c4f884e302261ac4248442397be1c5c06b86f51476293421180d70dea28ec02189f109c609945088bdf0e3628cc526832d1462044c358848f092318d47af448f81ae1bd45268bdf0f121c6c51981130d622e3c3858a350a421d8c7a6432d819a0b4c48d8b331935099606b86f51476010c4f884e317be044c358832d1d821c5c518871b1466174c52685d506c20994211c583078b1c6451e43bd9a0a1aa2196c0d70dea28ec02189f109c62f7c08986b10ea61e2c3c4877b146a28fc52681770af23a146868a3d19fe1d02021cbdf01ae1bd41968a110c6e0e8c51f901b0ef6010c52643a38f123fea021c0d70dea28ec7428a3d0b06044c3588d0d14860bfc5ef85b509be1d841018b7f01823f84021878b18890cb606b86f514762f7c089832d146226f40308a3f195a3f841d18a4d0ec215e45bf8a428747035c37a832d146201845ef89bd195a28fc08986b10e3e31cc521871719dd0cb606b86f517be0cb419bc71514990cb608980d70dea28ec1968fe10c5a1ac45218e851a1a081c51e432d97be035c37a8635066e29340f0811301ae1bd4521861906590cde3bd8d00865b035c37a8e85147a290c15081130d6234342c18593168624243a08c250ec228d464e8a3e865718b45b7430d9ffe2d1415942858c063d52132cb73123509463bc8bba84630fcc0b841fd8ec61fba089c0d70dea291c606811317bd053e19a8ad48227035c37386f50cee29243c3862f022617d4385870d1fb21494402826505fa053a089c0d70dce1bd452487190c5e1e1c33b89f10226304c118905314620a1481484a504a207f4370428581ae1bd44f88a3b09c61b9c5248a3f18e61c544588ef3117628d2118c67701ae1b9c37a8a490f0e27c40898c130c5e011412882310be50946317878719ea12942908c6c8463044c06b86f50dce29243c38c131476138c38c862f0cee28fc63985f50c5e19dc3c3870b08461b8438682c31422290c6098a3b047a415c38a871b171e29345198a3106c2246c5998b3e8227035c37a8719147a3f8437a8a4309ee1b9c52487870c5e1c5c33b87150e3617d4385870d13aa29345198113146a08c4508905303ee28c44028b791ba228ea118c6e70dea292431787870e1619dc2fa81e10c3e081c51d8147100a05b6132814f847a0a52089c70d05862e3c61e8a3114220d840e38b3f0c3e2d1a079cb45167d02ce172803f0166396c079883b0896048418f820d061903ce0b5811f01fe12cc29a40d79cea001a061c661041a194a056c7a10f8e323c3e58847041e0cdc187409d8ae6244202ec59b0b3900f63168c14800f2b047428abb156a00f404e8113156e001c02e8ac5015a143c293832b111218d438a8e7c815b1e147b3870a80bb044c55b8abb007a286c02e8abf0c323a1455a8b63157a1d842b987b31ee60bc40568b7d181902b65b18abb00ba03cc55e803d14362afc0898ab70ec218647428ab50ae62444484896104fa1ecc7b98ab307462d8c55e87610ae624444838b5f1f2e3e9448288c31b9a242c45582a71266270c4be8b89191213744fd820302e616340639014800f2b0404e8113156e01747428ab516c62a740038abf15762af43a9878b0f0a2b0c5628c1d0ae63e34467400795822aec7428ab5007a017455f8b6301e602740898ab71eea001c54e8a1b0c322af449989c312fa1c34387864509ba17a406b8b911672396c6b28dd307e20fb40de8f7319ba27ec51c803f05be02b442e80c3023a030415e411d85be03f407d816d1f09030e3f287e9118616ec6e6825c815b1f2c3cf816d018602b408e80fd0f921f8a06bcac100ba00f455d8e85156a2afc5b180f3013a044c55b8f75000e1c3432285e90e1e137454e8a1b0c322af449989c312fa22dc45e88bf16be20f446187eb0fe61fd407b883911a637347078c1d156633744fd803f19d636fc693825d078a217443188610fb61bdc16f814f0462035c07d80fd015a0a740b6883b03d9035e15089331386030406b812514de0c44193832500a908c66ab8d2300a5053e50d8abb138625f452a8f25167e03246ab87ca800f2a7450d861916c62af4499897d05860bf417889fb09e2305c51c8a551ee600fc6df8b2507da22dc45e88bf11861fcc07b88391b9a07b4157825d034e03140034113957600f450d805d157e18645b18e85156a2af43cb85d3158a2f7c606871b19ea2a74089870f1b1a0b0c52a8f0f164a2d147d8411395761374089850b117a2acc3fa8b3a813b2f7c5608715158a02745ef41138a42142c6e9409d80ba2afc5438763007a2aec5b180f3147202744278b950fde0cb204ecabf150e286c6a6832c80bb017404e81130e1502767428ab5157612442858ab7029e2f7c38a8ac50ae602745a1890904a10276248850b156e3a1455a814f17be1c545628573007a286c1de8a9d0a2627ec01f8abb0c3e13745b18abd1266270c439882f07e20fb41288907121a1f9c3dc8231150e3f74172817701fa03fc04e883b0e3628e46788a6e84a32d8c5628abd187e3f74118cd1d1819053e01e8a1b15760ef454e861f16c62af452a814f196e123a0a7c03d1436124428989fb14aa0b4c55d8f73077a2a7401f850b156e)) (q (ReplayFast.packedGroup 6 0x3fe47f68a348bb303e402145d38ae630fa1ccc507008507d621b8e3282db1c5c586876115d903b60b68f5b0e3207d43c383991712010c28385170e2a1acc076871702da320c31d90950c1615343798a03159632446f4454d93e228ec4ea8de8873303b431d816d212a05b47ad871b0f0e07d42a68cfd0e2a1ae4076863b0c7a05b45d685070e1e028c1618da10182039407387170ba636bc2ec87b70ade0e623dbcaf9148229dc5018a8f15d22c0418e83570eca40021ccc3990f921eda402c9f509fa29d23e4d09309fa42123dbce890e1e0b0c849803f210a1bcc51a90071e8a05dc48387e701f91536021871902da04540b68f5b0e2a05b4076854d1ec21e1c0fa8c8b0c163a2c2c18717212637a464886f313a91b3e1f98fb48a9b03b431d816d212909d650f8583145d07d62a681f500861e1c64141f58d9e3d6402186cf208203b4367863d073203b431d86cf04ea03b431d816d03ea1edc4f887c79faa28ea3dbc6f30d9f1ae4076863b0c7a05b45118aa515ee2ae452e8a0303ea3f5456546b98962010a215c2bb057210ac4bf46278ac61f722ecc55f044635ac5d286ce8ba721f46c38085090e11f4033867d188d163656687b3159d06e626984d70372059469584be8a9b03b431e860b02da1c542a68a41144629745478af71602317c38b8af88a9b3d6438a854d0de603b431e8a4d142228c451a835b20862cfa2a6c0ed0e2a18f4305883516861bcc526859309ef1c5c4e843998de6284208ac115147909d63798a3681db05b43c387150e321c6c386870b0586137402185070a2e147c3598275116237f4076839920821acc4d180ed09ee1bcc2a644f7920e243441987b90b6e097c77844f5934629c456489fd1fee28ec5448a5721820dda13ac7190e2a1e1c38580430a0e145c359851f09ba1c3438d816d04ea0bc41cc84f50de6288c53b8acb14ba0cb450144f5942228ec5188a33065a27c21ccc7151d1509d63c3870b0086147c28b851b0a0e1374386871b0e321c540b682750ba62c0213ac301054209d45208f0909ea329c27b42758d661bcc50889b112d6247c51e8a3b147e28cc51a900713e228dc7a28251007e189c4838905121609d413d8871054e216c45583990b1a34ec66188128ba71c54744459d8dea2ad22cdc3611681161e04180810d5d13de5748acb09ee2a3a2a6c73d147a28ec803825889ef1d9435c44f595d229dc4b4856b151d13c65138a1910ea287226fc51b0085136651d8a3f18e628d481189f084bf097c3798a3b146a20ac4f844b786c23b4225acd9715b512ce50886f3144507de51881b78de629720b6c62f0f0e1c2c0db84b30c5e19dc2fa85f30f0e1c340fb816d075a1cec25b8042836f12cc31786770bea08f42f987870a2e254439d870d03ee0eb40db9057003239aa259c6770c5e1e1c3858805092f145c0214493949a27c451a8a3d146628ec518848f8b06408a0b6c80502da17d2225c763186504fe6dd8065027e278209ec08102790f7631883dc885700540ed4423963229f45708ad10b06352a1decc1f070a177c04184a881af157c7c7404381ae1bd4373804314910b3e3458c2a84a30d5c43c8ca71acd05263db801a822705dc16789e881e315c412840b39bc6235401e40ad8f221cea021c043181902866588d4a80872f7c38a804317be035c37a80ad107202844f8851320be284475d8a35016628fc38d89bd146628c460c8a428167044c06b86f5149a1d84059890912c2052402180ad014227c4289905f142220e401e8fe100c2355451882c306b6334a059c0d70dea2934059814901ae1bd405680a113e229340218bdf02261e2438d8cdd01e1052606b86f5149a342c08940ad81ae1bd4526890d015a02ce0598a3e81e328cc0fe8a348167044c3b086b101ae1bd47428d0d1c2a28f2056c90d117e010c5ef81130d62035c37a87890e36051c2858a330c1618dc3878a431a1a164c0fe82f11469028606b86f5149a010c5ef8113107202843a987630ec228d451f849b0e36142c5088a330e1e2e2452182c3194628c2050c0b301ae1bd452680ad014228fc2b980f0814315bc02180d70dea247c4d8896b17be044c35887890e36051c2858a330c1618d431b848b148634347f08a110e2e28f452285890b0e02840fe8b31146a2e2451840a18226035c483890516be230c6b28b911cb6030c6e683eb07da2cac26c80c1014102ce0218bdf01ae1bd427a84f7147e3f8431a8146815b035c37a80f10fda035c37a8a4d0086247c4d8896b17be044c35880ad0966150c2a68a3f0f121c6c0a3850b1466182c31a86370e1e290c6868fe114221c5c1618741007e2914483890501fe03ec3d98b5f10b6230c0a481c50186112a056c7ff01ae1bd45268bdf02261ac4059838b0e2e29142ea8911120a216c46185330a6a10dc05682658e3628ca056c1131b9a035c37a891f136225ac37680c3023e046c05640b38ffe1fb406b86f5149a010c48f89b112d62f7c08986b1146a099438d814714663d1430586350c6e0d5c4838905148634347f08a110e2e2f445af885b0c060fc41f680b31489099606b86f5146a293408986b1147e05dc2e388a3172a358a021cbdf0e2e010a078ce851479010e2e980d70dea108c51f8491091e29140218265008a28ec4f884e3022629343b086a9077a241c4858887054e) (q (ReplayFast.packedGroup 6 0x3c601d83410e4619c433680f105f62ebc1f4815f0dde1c1a078c67114de19b433887231ec617ac01d83410e4a401479680f114ae384454f89fd151229c41a8811281e33ff46b88f391fde29cc40289f50a8e03c2116ce35045a3e0448382a7168e3ff42768b9e8e0f2c5c58f8b0915ca2abc5068ad50be313b483c43418c6e0f3201dc0431796304c33686710ce62dd438e8043183e1dac32c87b10e4a00ec5848fdb1ea22404850403b8cda19cc5ba87230e3a2cdc0218adb0e4a304c3388c1f0ed619d42f888e5068200ea2f8ce35186608b62c1900c8077005428b85611b8e2f6c01d8daf045a04ec23e870686832cdc336867316ea1c740218adb0e4a15846098671183e1dac2b78c3317b6377c2cc85950be236841a082b5034530ce3d88e350a7a241c5af86ef148634340be8a368a7b1d047a4853c95b7304c336867116ea1c7459b80430e461e6c5ad8ada982719b4338867316ea1c7459b8043183e1dac391865905e220545e587b117b6304c5848ae51fb62abc613c84115a9304e3d88c1297b7141c4c385ed0e212b6e6458adb17b5307e3a9815f02522d6c60b4bc9817a28223b5c6710e3a1a9a271ca1f20ce2b72016cae514ce2b0c3b58a0d15aa20dc06684e30b0600b259bc043179619b43398b751792305c38e87230ce2196459b4c178f2e158428b8c158312360a59bc7b102be305458b8b1f16122b947ed8aaf166e2bca60ac15f0f62397c609c6ef148e28f46868a37147e2cde2b98b3710912f26338871d0cda2f2460686ef17ed2f2609480591792304c67b8a91146a285c52882c708a1304e79c90430dde21845214c0da0ee2c7a5fbc9e114612fb65798a9902ee28325f1c78517112f6e71c8bdb1e361bbc5238a3d148628444f890bb146d2f6e58b8b0915ca28b45798aaf217628325e5c63507992eee796872e9117222c54c4bad95462a844fc8a53150a151c27480f0973f1bbc51b4b9996122df65338b6f945a2d8e56a8a0d1faa2aba5a3cf331e4e132409180cd13f123962b088e49327264c4fb8a1705a629425a2ca7514b62a34500902315912be62c18a5706b62a22383c5df0e0e178a56dc507199a17b44c34ac1960a29e456e8a25140a2a44575828104a12af62769022956728842b98a1e94ef3f6c58449cd8df23a82402c80514d9267e3468af315aa2abc5d58bee92ff2a0c5368a75216a29c22d2c9cd1499155e3388ea0884715cc60243b3898a16d42b883b31d2d02f605e804280b7038417b804900b510562c1901f04b102f65239033017a1c6457040bd948e02f45318a77152a0b142d2851f082a2acc2118aef02962c644bf8ad10b06267c2ab8a29074640ca4cfc51f0ea61c2a4bfcccd0ea625fa211cab3148e02f45318a77152a0b1428f841515562c142118e0f15a2412c6668a29133e40ca211c2a7120e304458c84230e152ad638a8b1695672acc58c8a470e2a40ca559ca77152a169452380bd14c6147c20a873d15661d4c0948dd90c162c145148c5f0e2e2c32559ca9514c61cf452382c512fe2b442c18557145218dc21f497f8e7a291c6d080c112fe1bbc2b78573162e134c577841d08fa1e246d34a77948e40cc443c2fd0a3e2ec22d2c51f1b5a2c5c206851f1b5a2c5c2778ae1148e02f453185a514520b1c443870f133f1d4c3c4877b15de2c642b98556910f36b458b85a5145202f4531851f082a2aac5828887106a2d0c44c83eb1d1a2b446ea810509ad221e38d899e8b4b291c84c843e87671c7c57040bd948e0ecc64582f70a3e10544438ad101c2331c5948a77130e121420380bd170616946e58049174502f61d9851f110e2b444c38c8b14ee331c17b8711082a2acc6e5879b174602f40244ab38a3e0bdc55948878a3e0bdc4438ab3976240ca443c887082a147c17b87110c16322c55989bd20652ace2628aab15de1e6c74b84e50e2e3a42443cc8b08471dec81943b3948e40cc28f82f70e220ecc7c18ae1160a105454e8ad119161d4c1508aab0f16221c3bd8a951c1e0a9c483871b08452a760708da094ef395466344159b5a291c58b852714ee37843798afb0c6a0f7c20a455796322c1453185571f022d9459f4a779a020eca2cfc51f0e1d164e07c8a1a89171c6438f86a71d0a1c447c187190e3e1c3c7f1862f0f36252463287530c1616442c98727091630d42b7859f01460dbc5948e5907d606f41e78e6e94df3c6c5794a559ee22c422c9c7190cc618bc305859316862424602856f0e4e122a2c9c5910e32343c37785928dbf18f417d81190f2a0a4c28d81df010a1b7a4f4cc3f13d221ca221c5530b1e412c2214a1b8a0e333438882fb0f3527a62b783eb1b5d1e1e3c389f314620b6c52849e1946a0d6c52649c994b6430c52b499787860eec0ac893892ff2c645318983148d25a60a08fba926b1bcc57c49338b962ed448d48b58ef222d2136c26d03b9228e3178bf2910f03b457789bd14c521d6346904490c328d45088a4d1a1a1c261ad84508b87020c0c185991b7515de2e18b088897291451a8a4708962902240c13f0aee12043844847827e05646dd418d831a27dc84d89f0831b063416f82db142d063651a82e5142104fe6dd813f031920ae203847d01064322409cc63194227ba3e4cb1715322834579801b155d1ede72985e0806f1264140803d11a607ac43880368f0f) (ReplayFast.packedGroup 6 0x15fc81643818c46126413c899f0d8a1a543e5866685370a6c021405b8a26016a14dc9c514f20e8c50a83810da220541788d1d14ea252453e8ca514da27d440284990536141c5f18b8917622a0c3a98a810d1a328c2178a72853725fc5364261843a09240d1826105351b46368882715051b4636889c50702145c1d1887914d631cc7a948798c5e2d82368c8270da1205e1ec8a4e902705a45d146d194d60e8c50a881314fa0a0451982d914f21b44536861f14ea31b41c089c515061a34639887915021e6c46d8f2d19161ee440b4a4f80f63682368c38107462714030851b16b60f7c31a8045086210b423e84a10da21ad2250c4a10d6925fe5388c45217642ca1c0c9c517960e0453a8a7907462854527881314fa28cc4138a830e1229ac4bf89f5058e18640e38a6d188a201424c850701460f4c6d08a7b99d603046f6886c870329e41d18a15149e204c53e8a33104e2a0c3848a6b12fe27d44e285170f2e2d6c5368fd514e2028c2e18da11a56088c1c0497f938a32946c98a748e131a343b18708904f1c547a94813904e28ca1d1ca33074629c407c8380874725fc1d18a3305fe27d417d8a6b14f2293c4e28637104e29f44098a750a2e052c54189a30ec61a345e2481398da0e340bb8a830e3e29cc2b880871026151c24c8a8114da1dec5ad482781da0e021d1c97f138a18dc53c894914da29ec3a98bd514e20e8c3c087950f262a0c4d1833514e90e8e4e2863717aa29c453d8753129229b453c897f149e29f45d68a750f061e5c1d18a8313ea1a344138deb120d2eb62da8a7d14f61d4c4e2894914da25fc26284e519861c7c1f4877b14e642645d64cc3898a29f46228a7894f730ec4e2497f938a431417a8e451d82426428b850714da1d4c4fa8a711986145c53a850714e22a0c2bc8a7914da0fcc26e89c5099a29ec38b8a810e4625fc5398a7d19a634747a144cd987e241c1538b5f099a11ac6014cd38a8e2ee2661ca75138a3b043a990c509ba0bd453c871f07d232c43bd8a7314fa304c5dacbb51c1d32c63c08dfc995f03f407f80c1015632b66d084be977315c45dc8e0e98db1dc43bc8c6c99570f4c051452785ea175a206c527081931b66368a80994b3294076862f1502387428f8ed2994b3afc53e82fd14f2386c4a48c451d763d4a651c72309153116541876114da16d4538897f09ca2a0483c871914e52f8628f871096af426402143a394d629e48378a7d16ae2a0c5f0868d19462a044de87890746209c6ed8c450c6e241c5af8eb299471cac651804296af0bfc5ab4ca3950242647734c7387161c646398a750f12157c7e885170e1e1c2c5ad84bb1ae617b41f08c8d8e7605047ae8c898952020c23f8f3e98e729cc53c8a7d142a1864140868d17c20e2c639890912c21b0c43c848d0c6a018428d83df1b691c2616c870898e715cc29e435d8d2a0d743a14be1871633545f0876318db03b453e4c47817623dc2f983e107b2311c0344c638a0a2f3262dc51d1799188631081bb963a1c540dd462180862c543108e48989335cc2af80bb174223dc12a8c47a14602da310c621180f2c3c38b81ba8c431cf43058c4715a6301c74185150c41311e30585050c432f343104c07962a1a2c39e860b122224143108bcd0d6a137428e8a0b0cb2230c2628c3512a6267458a89e303761c6447b8ae300fe04b406580c30ca6301c3284c438cba1a2c2b981cd839a212261cc4a908fa16542694c3594fe305e38d8ea097b72e4448883eb0ade134a5ddc50d198d2dd65798499162d2d1e7c99014966f1de469f499f8ef240c22a6c54d1485168e15085a289eb1cf427a4993932636423b2c765205524ce4cf8b1e84bf0c1412f45b78f0e16da43cc779209121d62628b46902713a449947678ec621d230ec779102509463b2825081431d9405040b38ef202ca2ffc7790bfd03c607887668027187400940e58eca21e2007c4fb001d00f63bc803c817f157c70c407b81ca01ea05bc0b700f50296052807a8137026c03d4017802e02fa095c0170255005600a812a81d3005407440eb802a03aa0f2cb1703ca28b256dc2e51bad17fe17285fe94132c5c5168a9903cb079455748df941227dc4f78ca113e91f8648088488f6f15846e3813b0f6d155e01d855688cf02ec2b084668e0f2b84572875515cd19ce5728af30ae22b5201dc03b008508b678c88de81e31d4c24d85ea807700ec31b8b750cda0d04078904b0a0e028c8628da10e3a164c2b08dc7070634ac2cc8dae81e300ec84c80f082272c7c4cf8b0881e300ec1a086370e462dd433986710cda03c460b8517218a052c0948707045a1692078c03b068218dc39186710cda03c476090c50ea613743f088890e0e2b6c0898ae095b72b6c5ed47e1807603c486284dd1d821d4c39283410e4619c433686591ec629bc71c8c330ae21f8460988a5973e2aba3f0c8a7114a0a9c3f08f130a8e2eea078c03b06821c8c338866d01e2137459b85eb1ec629bc71c8bad186728f460fc6ef15c92eb62b88b47054e229c6098bad155d304e2b884991bce172c2a38bec966f03c426e803b06821c8c338866d05f60fa40af8b3715de2f6e56c8aeb15462b2483c8af4966f19b4338872300760d0417d83e902be1c1c07884dd15b7044c3b5cae115ce2b7455090b5158d044e3778a47149a290c51b90791475)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e45588ad70d6638223d2c42d1b1516ae5078a4d05be1e2c5858ac515ae1e946668b8b14d22c9445f86f310722c042d58b5b092e03046d040cb8196031c59643ff953618b41ff801b80362362430c4e51825006e172803f0c5a05dc27e84990fd61fcc45580ff19d6006c40ec0ab10391eee17b8be08f570bf45f0478395262aa4576801b140d1d463bd870a8da32f5402146cd8ae2021a348cccd008518ee7ef80e482f716440bd459797922b84577859715a117965e48ae115de2b44523859794c6306c7094585947a27c451885399c262ccc5a0417b82f61c5429c86ef135514e65848b170d122c420bdc17b163113de22e8d2c894313b459d44978a0e18d405144878dde0ac2240c8ab12b911de3748a3488df15c42bc858488bb1cac094805d1cf510b61ef86350a3610c4216847d09410ede1618dc717422c841e080b6874f0fcc2768c688707284c529803d14a101d6033868100e90ac61d38a4b066e0e9c52582b1149228c451a9043142213dc1c143b58e4627421d3ce710563010c5088a3114860c0451a9043074e0ac428d8a410e221c3c31d8a47076e29343bd8b3c856328c45088a3520860c041d38a43038e27c451b8fd51476141c0518da10e221c3c06086450d9a1e4c3c080a9147e29345fb8a3d056230421d3ca43038e27c44a48a370c3e00fc7ea8a3b0a0e028c5ea8da10c5e030452389b91bda20321c1c73d17ee28d4518875f08a2290a1beca350e7a291c3b18110828706d4100413f827e1e24752413f820e142c0a189d909ae16641be813f1a561b421bec50b1dca33320a5c5551c5e3c5a0a3c1070a16377c6e38ba50bce1aac61c41438a161c3c66681471dc6050a0a3c50b1b11050e08383830a16041c051413f8a16276426b8599022f34ac7e383e5097d041e00b81070f124182083cea5002f142c82f8017104a142c38882c3028e1eac02e814a802f142c82f8049002e1d4c3c487970e0a041c070805d00b21bbc088ca35148628c48218860820f11bc26a40178a16417c024870f19ba0b0c08384d509ae165420e84070032045c00b810d1baa010a00bcfd100ba04442f38143002e157c0a54117895211740338944820f142c3878107022e15bc6dd85e508fa276208bc50b0e1e03041618fd119ba417c05e805d022e1c6c094813f00ba337405e850b20be3f44060870f022e1c6c16181831b6604a47c0890710660abc156835b20b614e20c1c6ef14cd045e02e850b0e1e0b0c14d89a302961c5c7b285910e96241c48688330f72326c5189069022d052e09480590dde04fe5218861146101763c1849711e621e40a5870f0c6a017409f8bc3020e060a09fc8f30f0601747e8849710f202f438782fd029618d431b813f06fa1c841d381910c161c547d986ef146e040c50843a78e4204fc479878300ba3f4424b870f05fa052c31b8635152228d437787151f650df609f88f30f0601747e884970e3a1c3c17e814b0c6e18d45138b03148a0df438d869086fb298455483f315263cac14d413f8e3a2b3c479878300ba3f4452b8a3b092e052c31b8a1d159a1c3c17e8879017a0b0c3778b2515aa22fc38d88391e5101763c1849711e621e40a58635027e060c02e8be30e2a18dc1be437f959e38b461141838b2e134c8388dba827f017424b88f317c61c540a586370c6a1e0c38783a7030604fc3a8837d09a613542438a7086fb0df45cc413f8f06125c479870f00ba0ebc1da818902d22f8c38e87150586052c31b863510f215bc2cb85d1015e07ec0218255097612f42f685ef01560924104837f027e2a9c5028a5f09da1eec496437f959e2b3450e8a571c5a197472e8b2486fb3d0409fc6ef108d017638e88f3092e052c31a878310f201742cb8721027e0dfc23b8480827f165c4798497029618d43c188791126276409f847d2191017602e819194861bbc38a8b0880bb23cc24b814b0c6e18d4305878310f2064454a8a8515123b6c54989f7142e1a241f988bd007e13b45ec87f51b7e15bc614848d14a24324040847706fa01720c8c8f3092e052c31b8191120328443778900832306443d4ce350e2a2b520c8c8f3092e052c31a8191173e1c5455741e58e420a6a0c8ca7311e6125c0a5860b10f229d40c887151495064653983f30f06125c47988790296182c31a863714ea29e41b388bf01ee22f43f586890e2a28340f287af007e13b414e856f1b7e06443d44a79892e23cc43c8ab494eb1bbc523810382060d9a539ca450e2a1a463778b108d1f1a4434745dd80d233142ee8459097529c67e3840694db2abc55e8a0c92031c54516484794621f1e51b89f10f8e28421bfc75106fe211a479c7151d491b2e0768ea48023197400844c391e627c41698a308857142c6c64373922604f6480845481d71e54178813d06e62f3c15c842b03b61d4407586cb098504d63c985170e2502c6058813494d70d7c62b4a158b2a2e12449c599112527d603284a308be36c24cfc507133d27162838711133f0bdc051497f9c36010a413c6d918ba1aba402cb6503cd1b462ae8c08894f147c021437188b6129a0aec36f06e2002202ec05d0ea104ae095815d002904ae053815d02551b16519829b0dd229fa286c50d16511a8635083088d2b16241af874488c3062c3cc84608b7b145c2de4667834a35822bfc16301d510be66c80fa8747) (ReplayFast.packedGroup 6 0x26346898978840f023c01987bb193a25ac4b78975058a1d9a09ec0ed026b2684377896a81231c7c4d28033006a02444488b4318061c8c4ca4105806600d430440918e3e26944c48579006200d4267408f8122023c4b540998ec21d02048c08b133a182c01980350c5e18d44cc80911312085408240918116267431a89790c5e26643058033006200d402e80990d1a181c45e87f5012225f47f189850b06133a082c97909ca3202048c4c509c242a2047c6f31319022e374896a80df1b944c6406d892228fa035c63f1bfd017e57080ed15c5013e44e8ad4809b2a3461e8aee809726c41c78105008604d44e3805f00d601b4026806f0096013c665813d13c6022c4d680911352023c4f5805d0ef6273c84184e9137e2ed44eb408f812226a4021813d13c603b44ef8135138e017c035806d009a01bc025804f1996022c4d685f10b06023c4df860d0a3639144e989b515f203344dd898313610246021813d13c603b44ef808b135a0bfc28f809113d6023c3058710812304f44f180430a3e022c4d6877b1bb1023e09a89c700be01ac036804d00de012c0278ccb011e02445d64135827a278c04589ad170a17644f3405f827a278c04589ad00be279c07689df165a26ec17d813513d61d844e78207138e142c5d8420780d601b4026806f0096013c665813d13c6017c4f380ed13be2cb44dd813513d61d844e787171296022c4d69021137e185c346871913961d4c2c182070f5e270c84389a8826b26c404589ad027a278c02f89e701da277c59689bb05f601ac036804d00de012c02783e91679017e09e89e3011626b45628ad71376277c17d863d026a273c3ab805f13d504d609e89e3011626b456289bb15ae277c31e82fb026a010a5d1c6770fba035a4adc26f12b52e6628283df130d2d862ae8d9494f31464624491585260be448a49d7939e15c463f4877890a05723e2ccc9008501463198050871f1bbc4f3415b998e368c286408b8116278c09ec6e91361022e021806b00da0134037804b009e332c5c289e701da277c30c808b139e017428b89eb0d1a04f46c689b51362071c1c78b60827b2e144f3808b139e1e2428b8719139601ac036804d00de012c0278ccb01da277c02e89eb0d1a157c3e28619011e02444dd8b2d027a2f0c4e389d3020e377c0a38df901ce3682045cb8513ce022c082c7191395022e4d8808b13520b7c53c408b8b6a07843e28049137e01ac036804d00de012c0278ccb170a279c07689df011613944e38ebb137602344da87090e2a27aa046c51f19922e8c0ad909681171f144df806b00da0134037804b009e332c5c289e701da277c30c808b138e34c44eb408b8a3e1f144df806b00da0134037804b009e332c5c289e701da277c30c808b01223aec4dd8b2d011a366c20c83d307d6375426b85fd020a26d438787090ef627aa046c08d012221dc2dd80f711522d842e589b5169715bc6644a798f8a26fc035806d009a01bc025804f19962e144f380ed13be1864045808d135213f485d89c70a0e028c5cc8da110ee030468347c5970a279c3e289eb0ef626c40218b5b16951f165e289cf00d601b4026806f0096013c6658b8513ce03b44ef86190e7a1a343b08d7b119e2e545e189d30086146c3e28a790846272a5e2cb8513ce26cc035806d009a01bc025804f20ba2f0e37989b0975b1a3409e4b999b3632ac4eb4b858dde26c25b0c06b00da0134037804b009e332c047808b058e42aa5a5c06f00da01ac027804b009a2cf6379905c958b1dc43ac8ac4965b1d8c3bc8ac496432b9462a8ad496330a340344b1380d233145fe48e58be617d41f081b1036a239403445998b32002255ec61f15792c2e3198dfe96030f848054af985f63192509c4c314260b244f74af59516347452c4ae785922f1a56bc76d0eaa2b164f5805d139d2af61f986971b7d2ad60218ea11c4e14642af8ba095631d0422a8b310ade28ec5dd8a308b7307f45a585b8953b120c29d4a9b848605040344a838e821d0c57c8c2e94fb285c5288a9119ee11424d9c635136529e631a81930ce21ad2539ca731df929d63a98a2f19ba29ce0768ef894e304146d04a2f8ea6337477e40fd82ee0b9407e4a0f8a0e028a08bc5071b5e135c0b281168b4b293404c8b1901da36ca04cc6b10b4a02624dec3d31fad26ae377853a827b04f4361492d96b6010a3d2c6ef06f91a9e0c980428b571e5c24d419396b60ffc33c879a81333a2c35c8ac503261a9c3c48b5b0abe145c3858099137a2e2c6b984bb0bda0f8439d8141191236c204cc6b9158a064c28b86a70f121c2c31b8a2f0e362c2c5ad8ab116262c6453480991b26283c7ea85aa87ff2d6c4a4879b05f60fd6022842c83271ae43538af5158a2c640bd871916160ffc1fa8a2f032603e45588ad70d66199e30b8fcc87eb2c2c38c8af5163205ec30c87a515ae1acc1fa8fcd15610fd60bd83f50f162d6c74543f5881e2c6430c8a9b05023a24580902f0cce0fd23d2cb191d7624b43d28e8b12bb18d41ef8bd5021e3752496ca9b161618640f0851f15ea2ac402488b514d22a746648ba3130e372a1ffcb1316161c6457a8ac5163205ec507892d145e25744d58ab10b560ffa4d5cac5161605ec58c8719141e24b402287a492bb05ec58c8719141e24b40228a2f15ce2bd485d8ab10f4b1e94526492d8326)) (q (ReplayFast.packedGroup 6 0x241c38a8a4d0e363d1201ac90912c200d212bc16f04f108ce1078211005d033e30787c3062a083c10886df019e1e7a0e9c31102a30c3c297860880a70d5c6724041939a1ba41e2401f8dd21b94371891108e6373c1a781510e7a010c00f825700a61eb443d843b0a5607a44c6852313221a0447b812d132a184200fc6590dc62444239868b0086194c46188d1003e0d8c6bc86bf0d8218a40208881069610ec0f48eb50e36263200fc68b0cb2194c46188d111921ffc37286e3122211cc26e8dcf02a21cf402184b10dbe014c3d681d310ba2204435887b004a10ec29581e90a622634291899107aa23dc0968611003e18a402086c104660c4c38d8eb4803f01cc42586df11021ef432988c311a223243ff88c511d221c438186bf0d7a09f413f823300820c4c20b836b05ae007a0e9c4dd0dd21b940218dcf069e24440a886590dc61854236868d0e7a014c3d6887b087614ac0f48531131a148c34088f7025a264430889950ca6231446488c316be23a43ff88d1105e1c0c35f827f054608cc18981d2932b08241068eb5067e0c6451d8a3f026e088a4c8c93f0a0624da291c5230a062b2a4c6cad50a062bca012c449004911b6346846d0e82241c4828b5f11861804238899a82ab154c0aa45c9961e29141658a6088532bc45698e830ae21c7c57141658e2a2c7438d8a7f0b6a169c57186b10c42254c41e88c302ca194c6768655155a198421b87411212242c4b088ab0852152429787c3062910a624c8cd70b9204c408f811b065f1fcc025413186260c5409887c282cb16d438a85a7163a2c1c03fc4050d622bc43518621187e241c5af8b91121a1ee415387b3037a1a2c39e8ae302ca2b4c2148a2b08fe282c0498e1300fe299406082bd05820b0c176834f14922a5c0bb832e88ff18e462d804288532bc43518c3f120e2d7c34586b10c422b4c7d28f9715c624244b0873d1aca396c13e842900861a8c61f890510b6254c28e8d130a8214d429984350f9630d2214cad312a6282c049802f00fd05961f5873d00860f7c631850516ba18e42698165145616bc0e3847f14ca10a42fe8044865f2164197856b16361c6c53f498998e228ac7868a64930b2a3c1c68ae887fb1a341fe8cd68e271d4c0af862f0e25260656e8123154125f651d8a371faa27c20f9c1e116de16943d881f3117b07843d888bc92f32a7414d49758f3e183a4b7cafb01da2bfa4b5c2cd167d259e57b8a8f14461c24520496396122b546068ae5155e105456143a7943a09d450889ef143223ac59983a6894328ec51e89f1094228da4a5c37d0dde016244eca1d113a287c5128a2913de17c450c408b8116288a39fcaa7159a2b7450280cd09da080a0f9c5a50e0e15dc0f9889c815f013c05741f3838e169480e87550b062f245558e8d09da3e8439f81f2917b22f434681fa917b071c720489d94521d5451640cb8c5e2fe2025c04b18e900be017804b01951a3e017804b0d1d07d6025802f03e90e06017804b0701074e017804b03a50476025811c8353012c01781a8907700bc0258b4e83a300bc02581d0825f00bc025812e8fe700bc0258b368fbf012c733435980960d623e7c04b168d09e6017804b04f10536025814c893b00bc025849c8f9700bc0258c848d3f00bc025869e86cb00bc02583648f87012c0178c8e82f300bc0bc47c1805e31aa3d1c02f0f451e9e01787a68f3f00bc3cf47ad805e012c59547a1805e012c3e746df809600bc3e54053805e012c0294073805e012c03946bb80961eb202ac04b00a91a9602587c28c23012c3e0460f80961e82306c04b10751826017804b0fbd16660258b488aff012c597423d847a402a2bec38d13e111be546846f1511077e4238a4282331e5436f811905f60a4c352851b03bd133e30f817c87831bbc508438f857a15fc15c4215842a12ea131ccc51b8d08564fa83e4840f296c52887790ee2298c0768a66835b0f0c120826281171bac516406f8b2a166201ac629109100ce1488950805f00bc4c840319206195a017c08b006a01bc4c08033005e00c40218ccd17a6182c1618f93117e03dc41c82af12de0bc417a897512d6259c4dc81ad0c5e2662045c08b133904d62ca8bba81230bcc1e04035806a25aa047ce210c0900d601a86e9133900d64b58035134a1dec048403592d602444b5808f12ce00cc017803501da1e2c4cc89750d1a186416c8607020b2d344dc40918dde2682047c06f1302176409a406f820a2694103806f0ef604d2037c207020a2694037808f131a1834308857c811f02444c28031006a081c10a84cf112a20e408289a500de023c1c789670c32187c2bec99912f2390c4be86f512d50e3e38682c31d8215f2103c99d040e041438a89a4827b34540da8954820b01bc0488985006600c401a8583099e22445a18c03132a04144ce86150c36183c4cc8979131a19b45f28042820b02444c28031006a160c26788911686041409e8998833f1e4c01d86bb052e1c940cf406f812226140198031006a01bc4ce82151b82133a10ac5830ae2169402e898880df1b9c4be8dc309d625e403784dd011e2f32103c6e31341024604887191341024604886e31339024638f89a5006600bc01a8e850122145c7eb855307a604f44cc868d040e258c10a8607117a1fcc38c89a10dd62634689897909da105a10ac60d0c2e) (q (ReplayFast.packedGroup 6 0x290a175ca3f1476291c248849912360a9c45389070ff621a451e872302f5077e83d81de84af095c0f280430dde146c68442d79546187c575425783ca1bbc12b8d0884b730445b28be884af182c12d41e58c16007c58d8b091d4a079412b8a2d0c3e2abc12dcbcd0085095e3058b091d4a010c84c90c515f2052458b8617179a2aba126c3ff0e3e15b20fcc3df08c6116c0fc8d1482931c2c3c9814883cb007c58d8b090086137428d85170a0e147c5578ad51efa283430f8617145a2c5c61e8a9914960b6c0e58a671b72223c1a881e4839730f456a8af305ea32c458f8efd1d360cd47838725099a2c420a4cbf30395050e12081428123096c809405388e211a420c4041955e255c7be87fd10da2d64126860509960034063860c806b2abc56a8f7d099e000c3fe401f939a1ba40218e27006a007c4108a3e803f014c01a86e9008628dc51f855f012227c40a487170e2a293400f873b01ae1c6c3a98791148e17545198a350c521fbc1748926803f01043748e27008600d451f855f0e2e291421a843708721c54526809113e228dc48f80530cb223dc3408677025a291c2ea86290eb6095c23b8791182a1c6c281801f146628ec4828583040620f442d88c304fa194a12bc75b00820ba438188ed11ce25845ca827f06ba1a540fa41498dd202444f88035147e28dc0298e270086052447b86710cee0d140a08a47146a088c314877505d21c0c4768b431ddd052602186e9006a28fc2af8e2700821c5452687170e36052416b8a350ebe095a16bc0430e2a1f741f081310be6140c13cc60b0a99095e38a8c21082d0526021856f0b0628ec6e3850309aa05044774131808603d6033806504a902463748035147e1be455a80430a32157c48f80531c4e01043328a79097602ec38a80b70bda0f840348a4d032a08ac07a8717148a1c6c21c84351e961f2c04840f58ea61d7c39d87dd08ed02467a586e9008629e438a89d5149a157c28c84bb07c217b43058ab1120e24145af88e9107a1c0c048873b0f223a8c1db80d71ddd024618d87dd13ba0c42029ce27008613743748a37006a28fc2af84bb07c214044f884bd017601a41158715149a2e8405b819514f217b448f86fb00821c5c048871b148a275406b8ba31e9610e421a8ab1063628d43e580528123389c02184dd0dd228dc2758035147e157c28089f1097a1c545268ba1016e29e451d86fd0e021bec02086f90e2e1c6c52289d51e962ac4483883316be291c5218647172202441f58a3109ae030464d40359c4e1ba421985b5006a139c27d8a370086137437483df1a2612fc4aa8fc309fe28ec09880b6806b389c374804301ea28ec17580350e623572098c401192500d6374804107261ba416b86e9008203d451b814905d61d4c51d891f0b6a192421b84350e2a293412b878f148e00d448886610c9a2414485883d11562e34007852f0e3604c451942578dd2293451b87531c4e1be43ce82571486186c4938c3e84af1ba451a86f900860ba416882e713e217f43198cc9090a42ba0a4c2eb0ea61ba407a80411c4e28ec48f86f90086196447b86710cee04b45228a47086e10d43148149006a1dfc51a825711d21c0c16182e905a227c42fe8cbb06f6121466441498c52247c37c856f0a5a15cc2ba8a4d0efe28d413c8149072e27c466482d085d71ba407a80411c4e28ec021871705d6196447b86770ad2357451b833f072715cc19b433f8dd21c5401aca470ee6291452685d5006a2442175c0411c4e1ba40218717148a10d448f833f0e7615044aa871b0e2a08ac5198a4d0eba15cc1c9838b079227543a0890712160bac47488ab14221c0c2e3828d0586340a175c907120a242c474885b11561c0c69d85350b8e0bac08f804a87931ba43058ce30bea06d450843938ae61d743748a33123e1b943718a351e8a0d5c0508907120a242c474883d10b6230c4558d3b0a6a18242e3860f00aa047c187869f11960e4c32987030d6e19aa19fc6e901ea10cc0208e271476010c19f83e10fba28d43bb8715149a15cc20b433f8b6a09943ee833f0e6e010c26089690bf1099602180650ace0f6c23284c1097614242f98e2f11de01d431984ad185a11f426d40f5808215c407a82a7098e0f2423884c911d22d7c3748715149a1d7413286e9123e03045218b271a1a1c0c30182c3037a166415e8a3084cb1ba471380410ae2099438a8a4d0dd2010c38b8a4517ca28dc7258a42882f0c6c3748a35149a247c020833f14663d1c1ab8905107a216c188830f0a5e182416b43c58c6234521b5c629146d09963748e270cee291c3b98671148a23dc0968659123e01042b880f5054e131c1e4847109921c5452685d503d2241441e885b1186194c132827d886a030c30480cf8a5e033a07ac0410ae2389c374890701ea19c433b8a45148e1dcc488833681eb10cc71380410ae2241c021827d08ee229c41f86e901ea0c6c19e87dd14660f842b384650e2a1234526875d12621d042978687062608243278657148903d60208571120e09f423b88a711361ba407a8a470ee60daa07ac6e9123e0104021878f0e2a1c5c38d873b149a2914519854112aa1d743a280f5086a34ec11587c286d7290c4af833686c71fc452142d78e2e291212bc8d3114e18a40078257108909f613e804085470f84340846484fb1ddc2b886e90716) (ReplayFast.packedGroup 6 0x10c2838a0d155e2bcc54c8bed007e13f41728caf0072010c3f487e316862e544f48b110e4a1c8c14d80e515c90f3e46988cf16be2e544f4410382f61bbc0218397146e28ec5218f6307e6040c40a83ce82071bbc51b8a451476290c0818a3489ff28345848aaf15aa19cc6f444f794de169427b86ef141a2c245578ad519d23a6c6f444f7946e12442a641cb8086431428b84dd16122abc7be81ca87271bbc2a38393146913ae1ec884c89cf1bbc522817b14860f3c6d5805d13c1136e85c8da089b3117c6c38116899f30246ef80ab1f2a3682043c6ef146a27c451d8491010d132e4be8a42898f1e540218425141e333475283e107b23c02256cda101450ac60218ea506020ac4317894917aa1bbc445449d8dde2e72249c94b0b4911ce6138b0886e728d41b98a3a88e31bbc2a38b9d0ede28d2234c1f706fa1bcc4b341ff85363c241ab81fe83f313f40fc446589d221d222dcf5b01e703cc59244478a3613745648ac71a2e2a2454f8779109223540f6443b95ee2b2c63e8bdd1549105e42d8d3a82df12646e48e4d159a2b3c49b86a102dd10465e48aab09fa3a42200cf3515910ffe2d790b687b703e407689b3085a0a0c022417599e207d20b7c17502de1fca0e4c435087200e408f87cb023607d434d81c887931f842e9413d8c7215a409e43b78c7235745cc813d91ee04f2154c321023634d41cf41ed89320aa20cdc68d06e503260e3825a812300fc0e382d300722f9c0f680c9018a203c4068b59166a22645bb80910c9e066c41d43b586ae3d3c65043b3926a29121d0c12900ba17aa039c07302910bae02190990b6a1bbc4d789f1146e28c457c849b0f0a30f427e850705d616921cbc3c114590dee52386f312dd0dde66680f917aa1e2c180433387662b4211ec4990b8a21220fcc9fd1512230454f41e58ec230aa0a8c3a11469049e1f087dc821f2a5c58a8b0f12a62c745d4817b0fde337c48287cb1186030a01cc01f007207e40f28043021e19dc58a87150c42202c4108e48821f007c0f281f90072049c0a8860b00861ad42fa85f307c2043c4aa855f0479043e01c801f03ca182c0fc81270be61c5458e871b14fe010c1f086b5155a17d438b8b0f0e322b8c39d831b15361f7425e8a9709ba043c1ab8af104462b4c2c18b070d2e2dcc09141518c16010c2f983e10e2a18844058ba90abe393a093c1e50e36079438b801f0072049c587410f803e00e453f895306ae03942b9810e824f007c01c8a7f0ea629244a981e500861c6438a87330c422b8c58e878f01ae2a5c57885a706ae0c74072810f920a20f442d8151024d00e60fc81e50c16010c08780390a362d6c6898739027900e60f281f9021e2f5c021909901f2182c65e80ed06660ddc2d28a73076a0a6c1bd867102f61c643f786b3120e243441987b9201e00e426e90c509ea13941cb4039808607943058cbd06ee16941da829b03f2043c5eb909914e60ccc076837b0ce205ec3f7890d0f72403c48588ab120e0a9c07c87190d6600e21bdc3b505360dec02181e50c1632f40fc810f17ae0ddc53985a50666426407c80ed0e2e1c6439885f50be605ec35981b503620f841ec874100d2241c485890d01720a9c45587b9097a403c26e80398072185c0918ad0876b1c6c0f243a1946215f451d439794022b2452d80cd20790dee02181e50c1632f40fc810f17ae0ddc53985a50666426407c80ed0e161c6438b8ec109ba1acc1438907120a242c4868833107a22ac3dc871b0d6629cc2d2829b134613d42498b450b6e0cfc8078ed9131e14bc6f343778e2a07921aec4d914610cfe5238f230b2d0cce5eb80ed152a2a1430b8a90821f010c0f2860b197a03b40fc810f008a10b43d8433185360d5c2b588de821f010c0f2860b197a03b40fc8be10f62010c28f80ed07be10b408784be8507257421641f983ca1cac00f8405050625bc0fc825384a6288a0fcc0430c160a0c395896f01f23d8419881f915490cc60218cbd0a36411c7f590830ea22974501878b130a1692141c0430c1632f407686f3148e28fc3118625146e284428d90471fd603e43a88baf146227c47b085a5071a28d212bc2570c4a25b212bca290c262c120f2c1e51d49094e30c8af683f3185c57b41e583ca39c40f2825706ba010c84c86ef0c1628d44f881f9049a28fc3b8817700e6137428d8507146e28ec2488087146232c42d282530b8e172c2a38411147a131c1538907076a21a2043c771071a021c52685470e3e28f2129c8a7054e38c452140738086426437789f1146a093451f81770ee21ac448f81e10e2243145f982c314622fdc2d2838d147601cc4198dbd01822d542b783771216243445587b907420e7c626833106661cb40bb89a70b8e111c23484fd0c221272039c77110a6241c1d0839f14d61d0c5f58253066201cc4118282849b145c43c41f98086095c0f286ef06ba291c0fc833f198a06d46b0824c867f145c5238d13049b0cfc51b41f989ee010c84c86ef13e228d43058a3f06f6293438f8a3d0a8e07e451d84e9072507e637780430c16291c84c850717aa0e5c51b83df1ab62e640fc824c872f1bbc19f4393808642644f881771476124436685c71462229c72282a7146e383c521437b947e42644f88a350e7a286c3cd8a3b1d820e34518435d80861bbc17d8c3d129228dc523833f8c2e)))) (q (q (ReplayFast.packedGroup 6 0x255c5258b09035202420dfcfc1072e00fc7b18039045a169402e871d14de05ec27e8499083621b45ac8b770cc505b67e0839700721c8439387250b4a30cc52a8437087205b441a8b431a1e32dc7a0416d86d236a415787ad038e06fc4a387a282671c542d2871b0536015c0f88073006e010c28380a31b42136c0608d2b1812088c3988bd3058604cc0b68245129e2f245148a6315de2aac5828a4709fa024401f81c7053a206a122c76114b628841208aea8267010c01b81f106ee015c03986450a0e028c6d084db1a5630243988df90e6e088c49c871b0e2a1c641ff8edd1eae09cc1c58bd30182169414d871702f6131401c8f8b04a209145028a5f144a04cc55342458586010c12288d3079e20cc64d8a60848b05ec12286c284a3010c01b81f10a0e028c6d084db1a56088c02b807306ee191438a85a50e360a6c38b817b098a296c5008aa302662882122c2c302f6246464b8cb5143209061b080f28387070c604420192c22d0c14241c38aa23682099c361007e0b4c01c8bff16620f8c0e381c3120e32cc27e883310e20da40298cd110ce1e8202bc04301f207c40238073006e141c752863715f2094402e844311ca015c01d8729207209540da8245047609041008da109b604cc7308318807718dc01d88e484a301cc02180f90a0e3a9457c83a10c6e333445281f1209e3d8c01b803914de286c27e84990e3e1c74390874d186605ec6d783eb0826215445482eb03da2a620f8c04303e203e484c8ea483e3010c01b8073017a041c01c81f11d76386c4528a6f0b4a057c11687270e4a30cc52a85731886276a116c397053626ac5188d0d18a6290a0f8c03700e602f408381f10e2e1c6c38a817b0536268c2d28a750e86241c482890910662d7c41e89610223268c01c8111061a3ef478588491eaa19345db902683e3124c0f887211d7907c652580590e4223e2039c0370086141c01c80ed00e641647528397049a18bc4518a6f1a9e1eac2d282c303e2299c54c8a4b161208860648c5f18661c8c58841f180e603b4021803720b23a943178d4f0586141c45185a50f5609345178a6f072e1bbc51880f7946a2fdc52181c701922ffc619872313a901ce07680370086141c26380f70c7a01cc75240f7806e03b426382b0806f010c283852d218a012412880f7044200dc68e862f114629cc5ea8397031a29bc452904f007e13f411683d31b4203040f880fd211d07c601f80430a0e228c2d2862f00721fa43f1882d0b762e543fe841b07d61234269856f0e821a1c0f8803b19d21bbc4e841f18db617d413981a503e108b64cf80428443010c0468cdd05ee0eaa01bc0f704a2010c283852d218a00e401b8be305e216943898bd514de0e5c452904f01460f4c7c18c33043a12647b1421d89fa33ac43685bb172a22a43fd822c806f03dc1288a6f04a2087401b8f62843b094438e87250e4616946198573043900de296825101ee00dc2a082210086141c862803902f622948278a5509fa12641d0850701460f4c67585bb10e222a446987c9183a3d52110c0430a0e43141cb40378086377c1e98c09015603dc12885070a5a431401c83971ec60634537803716aa03044528499209e00fc27e842e806f094407b8a6f0086141c29690c51ec60e5c6ef83a1007215bc110871f0e3a1d343908c3302f6333414d85ed08e2423c5578a0d09fa00da110c25101ee29bc7b180430a0e14b486283971742377c1d080390b4a1e6c6668bd3149e36847c185ef056a068c104821d0e4a05ec52a8c05120a242446189610ca63d5432e8522843b094461980f714de010c283852d218a0e5c1d08ac10a7a148c48586ef0a8e120207bc2510086141c29690c500ba09340838d8d112616941d080f71812377c5d08ba507c230e42ef856f0b2a163c12e829b0e523d8c1cb80090072010c10e80b903b208840d1853d034a241c0f5827b0dde3ff451a8811146d09ee5048a0c84bb141c10fc00906ea34dc10e80b90282087c18c421d880e052a07bc52d04a2051c021824d0a0e36341d0805d0b4a041c86280390a8233142b085cf0aa62d54095821d0e520e5c7b1818d11de12fc1ec807b0366202410d81bd056a0adc18c831b14aa09745578a0d161200fc59c88bf01ee26e454c425d80721bbc5ce872f1172290a10ec0430a0e431433a8725008623bc1a484bf07b201ec0d98260828f010c28388931b1a0934083805d199a2f4c0a380a31fc633141ec85ef1b42293c15a88090346087439442518086141c0768b8b04a2157c3c48893028d094638a85a50e360a6c076871702f6010c2838b8b0e321cac29690c5009217a40468ef904f609444f78a1907362882128c039008612c4128892b13ee2a145498a8b151a00fc27e8573086a12644888907120a21c442d88c304ba34ec061805510c5094601c801f008612c40fe8281121224344b087b912261b0c6a687d70fa6094465a8aec84a311340fe8905118620f41ab828101861934187832100aa367449f8251127509ee07687151df2169438d829b0e321c5c395801f008612c44a78bc900be28a454a8b0d15de094421a817705ca0d5c31d827b055201543eb452d8086141c752872b01da1c5c38d871501f22e2c09f817b0536169477c852c87372acc5138a1f142e13f4488839b03d914b62598e69212a0a64195837a8a47) (ReplayFast.packedGroup 6 0x147c827872105361c7c619803715aa2a640a980c509ba0e5c38e8a55087217a421b803909622c24020869b004a217c3d640c58062169438a8ea500ba29bc390829b0e3e00dc0219099019e03146588fc1010e2b543398a6d1531031601885a50e2a3a94067805d14de22940219099209e13f438f8c330e3a00dc0bd80f107260312067c2fb07d1031601c84fe80e71dc40bb8bb880a71db411e4035974a05640ab82ba8063014c39e8037007201cc01880ed0e2e1c6438d817b006a03dc359810b019e03144fc8a9f15462aa45508aab154e0bc427487610f6611ac10140f781da010c28b8d8d0f12157c6b9870f09760bd432281310bda3232067c035006203b438b817b0e361c6403980530e7a00dc01c86b302161bcc0628b8b09ba10ec74880cf14022b246f48aea819f2e2c26e878b05e203b438b817b0072010c04c87610932242448589611156212436185cb0cb209cc0b483c30fba0d0c1f089450bf206741c740c58de60a6c0bd873d14e63d24483890d16be1ee42008edb1d5218dc198403580621c6c14d80ed0e2e05ec38c807300a61cf401b8039008632f45c986b3021629cc7a489071212242c4868b5f12c222ac3dc84011db6403c208816f0ad6337c29789fe80633a944528073209e014c39e80370072010c01880c50ea63b041cb80350dde1d647478815146900d639e804315aa2c242768de9006a013c4de8e9a818b00c44528073209e1cf401b80390866010c0628ad5161211cc6f48c330ade3a6c6c285531a6e14fa062c0311d4a2294039904f006e00e421980430dde28ec5218e0d108237a45378c330ade145c126872702620552018cea5114a01cc82780530e7a00dc219804300621bbc68689d5049a1c8c74780c5186500c63438ea50e7a29dc674866d052e072c01840c58d0e3a9439e80430dde28ec68689d509da093433682971a3a195c5378393120501ce029873d006e00e40218c8b0f761d4c03988a51d4a18bc06287231866033c68686ef14ed033e23986ef1c6a210452140c58086014c3dd80731d4a18bc28f90c5114a322c3a982f7006e00e40bd848b020611cc61940738086014c64587530a3e1cf401b803901da1c5c38c871b17161e2405e817b0d660a6c3a08907121224345af89610f7201cc1f384011db63d546a684f080e7010c0298c8b0ea61c5c076817b006e1cf43c487190d661d044838b5f017a00e406740538e7a00dc0218053018a01cc07687170e3205ec4438ef9150624244b08905107a241c5af883300e603b439e80c50086014c4438ef90e360a6c38b817b017a0444029807301da02f438b80370072010c067d0991d521bcc1f340c580a602bc039c0731f8102be021851f01da157c3c48d730976167c08686ab1b05014e01b80af14ae04640218053006e02bc564851714ae27f401c8ac7019e03dc07687170e361e240628ad102f60a6c387883503fa2d0c54482fb1eed03de01b80af00e6295a067c053006e02bc5648a5713fa241c4198073018b010c28b89370e2e1c6c3c48acf05361c3c21b843906c20b0c15582ad06d203142bf8acc815f014c01b8043015e03dc096813301da1c5c38d80cf02f60a6c5518aa106c2145c3c485830e1e1d2c16189071066166a099c073015d04b605781198e3201ca07bc0af00a600dc4fc8073019f010c07687170e321c6c0bd829b06c2033c48b8a01140e27fc28b8789086e10e42c1870f0e960b0c48388330fbe2812067c71b053603b438b817b0e32007c27680f71176033c2c1805e81ef1c6c14d836101da1c5c0bd8719008603dc28b8d73015603ec3c48df9053103ee27680cd0e7a2ec416182fb0b3620dc3f587f501f6246c01f827481ef1cf451f86b31d91033e2d08b6503f902be01c89f314a63f0407687170e3205ec52c85831bd2297a029c053015e27cc52984e91f82248c2bc80ed0e2e1c6438d8a6314c205ec52c829b0ec21a4c21a84390d52080c482890b107a216c46188ab1a76030c0678b6c815f014c2bc85b5006e02bc4fc84e912360a9c483807301da1c5c83940af80a600dc03984e50af200e407687170e321c6c0bd829b06c21d2c48389051212242c15388c312c222ac48d858b0af63cc448b8bc913fe10d424c87610186350419785ca80a716d439e803713fa295c54f84fd00e63d8407687170e321c6c2f48ad1159e1acc24c8761122213d44838bd7143a00fc1698039008612c4419887116be0da4675841900a60f1c224802510ba21941a586df07aa396c21e409188ca21d427289f880e72294752873d006e010c039824d0c5e29bc048851f20be1eac5f0839714e60b0c05786ef181a053c58440af8e7a03da048c0431d4a093453788a5006e00e4827805709ee13f41cb8723023230cc6dc8a73072501ce4528ea50e7a00dc0218f6300e64264827809105360d840578a4b0eaa34f2057c6ef05922c248468ad48123010c75290991ec61cf43938725015e3a4c37787550b562fdc69e40738e7a00dc01c8043072e124c02b8d9302be3a4c392822c80af132c3778b63161100de01c80430a0e00dc03981f100ae04cc1cb8f63209e3a9445284c31f82028c6d084db07a60f640608d2b01d2026c0b6829b037e1d4c6668f83012216942bb8c9b0eaa3f6c4db409198663a94021850700ba1c7453790bf14aa1db409684350872)) (q (ReplayFast.packedGroup 6 0x30cc02f80f10ec61a342ec8743131e1d2451e410395ba406c03f80b10b4a030c61980f19516287c15086f900be03b4384837c818728f48068ae501da296476080b10e2e05ec2d2807f15161be402f8763143e030c1da829a8187403438d8ae481631c54619407f98661c5451e80b100fe2b84317870d05fa27fc1c58af515ba126c50f8aa100863f546668ac680ff010c641807f147a126c358892d0086320c56e85a5143e040452c82c702060a6c1b080c301e1040e51e849b143e27fc16f8add020229640e38aa100863f5428b8ac7014636840608725055e41d456f4101902a010a03fc6b10b4a1be456c807f15ca040452c8b89171e0e6431a876a82031be424d85a50d622b6403f8ae5147a287c4ff82df15ba18640e380b10ed62a840218ccd092e368424c84fd07a629ea03fcad900fe28f2078c36109c5030e0798d770e0d02c65ad859c80ff017c3b08ae30e360a6c076871702f62b7c5eb8a1f0086221c5ad89ff154213f4316849915ba2d6c55089ff007e2af46df8ac707d6333424b8bd31b4236bc17880c10ade2b9c52c4073893200de8458e30804b1e8440381ce803f007c0128c07004a007c0398043016200dc0618aac80eb010c01cc06507c201d471784c0806f01cc00f8025007201fc569871915c61c5458e803704622c1a01bc025003e30d400f8025160e1374058807f15a600dc358804301e201cc38a855f1ae62c7425d80bb080a0f7c1f088f7155a02b41f98a9717520d5c5e840f1803e0094058807f0882040457190a501e1040601280430e3235a473640f1804a007c03f8441060a02c432480430a561ca4061c821080902e669d884302e502c60128ea1006e009400f8af10d4601fc2148ad312a600e438c871b0e2a2b8c53f8b1d086e10e421a868b03d22414484883d10b6230c0b289611a76030c32686090f8609f435e85bf0b9901fe01b80250072007c03f8aad01722bc435180730e321c542d38101163a244432580b08173009475080430a060434078801f004a01fc55680370e321c6c38a8a790abe2b8c53f8b1d141612ec5d0868b07c202e403488f70bea02b40d281b5152e16e451541018e2a2c7434586b115e2202c2d381cc81e300dc01280f100fe1ac432140f1803e00940788b06815b1f7405640f18bd2007c012807f155a00dc35880390086191c75b8ae300e61c5408085030abe12ec5d083e10bda17bc05c825501e21d4c7278ba881e308ac012801f0e2a2c7438d8a7f0e5610d421c80370d6219244a98043096204b408182090422044454b810f06ae1bdc07883210d7504463ee8e808173010c1118503003e009438d8a7f0e2a10d421c807f006e1ac432487b7017229243c88195021d040e21a84370222040a096c037007220fc41e8b5f120a2f6a088c0370c9214c4297812d1afd040e00f802512a6010c258831506260d943e183270fb1040638a8b1d15c61a243588af11016174c1e480b1920a19340b2407f806e009400f8043021a3adc5838ea10e2a208458e85a700fd00de012801f00862c5408180370202043201bc01f004a10140398719003e017c21a8437004a1c5458e871b14fe2c5401b8a970f1e040c4a98039008619dc5838a490d2e04443ee8ba30e762bc42d3854112aa08ac148900b0c6628ac08c8a65025a1d2c1a787c307760c9c69d811b05de0efc44f8a0b02d202c2096c01f004a254c483890516be216c0e4853482333b1425b41118cee10cc021856705460f842518264820701cc00f8025006e2a5c081810d155a2b4c58a803900861c6438a805f163a2c1c11884dd08822c8c0c58ba30abe3652086c025003e1012081c025003e101400f8025162a010c6288ea0806f007c012803714fe009460b4037803e009401b8357037504063188c6280e700947504037803e00940dd80251d6e00dc39e83050716007c0128b150c92010c57187290f1a01cc078883d120a21fc2af856f0b062b4c281822309aa17840808157174903c600f802512a60c4418780c58236047c059c20f041a07d2039c025003e0c745244037803e00944a98af100e62b8c2b980e5120e24145af883d10b634ec059831f018a083c01b81f4818b007c0128953062a072458340b3803e00944a981d280e7009475b4037804a007c08f8ed9149100960218025179600dc38b871b0e2a1694029c29b008203b40bd872b00860a641bd81ff03fa241c48688330f7201cc2598e4500a501ce6a6844a80a707dc021851b01f2221412f404181da1cac021851b17161e2c5d8908303ee0dec1d982c309660d8422d403780860094018cbcb1d49009601c8043006e00c42d2871f00ba1c5438e8c3314de229475280c5004a386c82784fd00821bbc2a3849100ae3d8c0bd8b9d00a5015e31781de808300c42d28715018a0e5c02180251c363a9401b80411a3a015c7e040418062169438a8043004a386c01b805d0e3e1c7401c817b09fd009601885a50e2a03141cb871d14aa229402e8a6f0e3e30cc390829b006e00e40128f6302f60e84238895715aa292c54c82d906a600f405988d111b6152446187b9018605d2012c0310b4a1c5475288a500ba29bc38f8c33006e010c45184dd0a3e413c01286ef0a8e28ec51a80731485009601885a50e2a3a9402188a30a3e017438f8037007213fc01885a50e2a292c0218ea51146) (q (ReplayFast.packedGroup 6 0xc082862f14ee05cc5578b090b5628b430f8797006a3df40548b1f009e2b544598891054e2d0c483874b0c0e0d3c0de81c714ce0bc47e882bf141a292c01f80b505be030447141058b5628b43cb8b09006a05cc64e8b8f16c6299a054cb091d0a016403d87ab006a05cc001809b1a3a30f45be409b92662c5a03dc03502e6000c3178113162d01667f185bc806b01ec51680350c5e2de45798173155e000c58f8b090c3e01642898d4f1c3a292c16182f7153208845334059806a18bc02c8795199a3b5a02cca0d161201ec51680350c5e2de40018b1f15323bf45f6805905ca026c52587230e4e2c4414d8f07063a216204dc0350c5e2de45798173155e13f403d8a2d1612187c0018b1f00be3b5c4e28da11496030431d80fd15021fa43f1872516862e544f48b1080f700d43179059187a016417a86d080b32de400181490a0e084a01ac043162e05cc5578003163e255c283803515f228b431680590b7a205408387971496125c7f18a67098628342e183d91b422c2453b805f038e00fc06080e917ce0abc04d81a7106a20cc4168b43120e07bc687860704ee1c9441d84270b121d2a02ccb1702e62abc283803515f228b4316804900062c7c579815f16ea016403d8105141a028c1e985ed0152087402f41058006057c58f8cdd05fa0eac29d407b80061c943938f1913b6043c73740598006057c5798b1702e62abc283803515f228b43168bd50f560bc402c87250e4e3c644ed40598006057c4bc8b1e806b141c58b8173155e000c58f8a99074200d4579879b0e16182c31b8b0914ee28b4195803d15020f3c8694035800601ec31b805900f605cc0838035102e125a01ac1470a0e224c03d8637145a000c0b9810707422a6458b8b1f1496125c1f085ef1872041460480350bbe15bc2ca8d6d08122a02082c07b02e6041c24b85ef0bda141c0a3870f1532283431b8a2d05ca2abc01f8fe30c16000c2e78cc51b5e0fac082834904c21ca2082ca2d16122a6458b872510123dec0de8104828f01ec0b98705028d01ee0b9810707422a642838b1700062c7c5ea8ccd00f600640ba889305ea28b4525819d0ade173c2ca8c09043e35b414d419d97aa141c0838b551b5e0ad44cf887d07c211f40ce8cc500d22e1c131419d8366428c11d81a282eb0e840b9810717aa0b0c0018a67181a06745aa80c102e9067666685cf01e101ee0b98ccd0a0e01ec2e7859518122e842038f1680f72f545aa819d05ea41fc03d419d96aa03041d08bd50586000c5338c0d02eb000c58f8a77177e1d0a0b9c4df0c6a292c5e68f0282df0e545f240cb8c6a032c3a786a681971e5c490400380062fe406583cd008503fe46888c3003e266a065c0030c6a2fe2001c003019605d4516805d15e62abc0b78ad509ca1c7c02f867300061e04385870d058605cc63b8889141a14a45f6803f16123c4c7be861f111a224444a885b0b761fb400f87fd01fe2074299417380061e0438584a702de2b540ba805d15e62abc272871f02e6264a0bac72105361c7c0b78ad500ba19cc00187810c7a22c4658870d1532299c17f8a6c82e705bc001878116121c3483d82fd16f903f601f80fc82df000c3c086910196000e0b7800315fe05cc3c28175190e2f4c66682fb0c8905d60b7800315fe2c2458b8aaf0c460174506871f0ce62b540868de882e71c7c02e816f00060e8454c8b17155e2bfc3118af3141a13f45ba805f021a05cc35e88d111b2230c45581ed0e3a37ea0b9c71d1d9d05be0b7897f153105be5578b171612185c02e8af30e3e1c740bd816f0ce62b547be8fca82df2c2438e817b155e2c5c30b838b00ba2dd4579817302de016c51688b514cd05ce0bd805d15e62c5c3bc8ecf0d7a2344461801f1bf5000e0b78a2d00ba28340018a9917da0b9402e8af3155e13f458b862d16ea1c7c02f8b090bfe42ec2a0854b15aa133c6ef87e907a63cea001c78500ba2bcc5578a0d09fa05bc5168b170c5a2dd438f805f161242ec56a871d1622010c6668bd3092e0bc41e98a6719d6000c592416f9dae1c7c0ba8ad500ba19cc5798aaf0c6e01fc50684fd019e2a6478982a7114e05bc7608a6714da05ca0bac05d0c6e01fc0678bd5199a0bd43c081750f921504078417580ba18dc6668bd514960bd45338753019e01fc5f68a99115e1ee43df81738e422a020b7c05d15e61c7c02f87530f02218458b416d8dde28442388a3e82cb0ccc577415995d604cc5664155944204cc50e414f803e11d2099c5790ae2169438f805e82633c6c3778490825b350c5f841158df21ba44b941119fa619ba087c1bd05e238aa086c71d02f503c60e18dde80ff0bfc5f0405f822a01fc02f8a8b0f1630ca02fc05f1479016e0308513218a0124046805a80bf01fc02f85a50ef6307a058cbcb0085017e51e8c1f00fe1e2456c86f900be28f405885d9143e03c40818aa1007a236c3dc8d4d0e360a6a081c3db008503c637c8d3300bd02c656e807f0f122b1c51e8ad901da1be402f87530d1a02c450f82810e1218643fc8a591542010c03083f481631be402f868d158e1cf403f87890d662b640588a59218a03c4483809881e3030c600859c81872d7c5f740b18df2017c346873d00fe1e243598ac715b20e3461289ff120e417c7f882a709ba260203fc6f900fe2a2c05885a501860a841ad810315ba) (ReplayFast.packedGroup 6 0x3f2057c5a500be15cc39581131dc21bbc05742078b4a017c2b9872b02263b840fdc6ef008618bc3dd8a43015e2d9c25041138086205428b872b0b4a017c3778ddd218a21e405883a10f6228d45218d0d148e28443928281173a291435f83cf06e5008e089825880430084011829e83ef0fac7468daf15a107d614d8a7e83e7169458e41f1887210d44ba41ef8c6617ca0f6c28f049107a62828d5083bf20ec5c841d3880600220e7c01f17e9017e02f8a3c839b1b1c36487990cfa00143ee856503120efc2f1827102ce122400441cb8f323164056405185260142094c79902521f742b184a30cfa178c1d886dc82531e6409481cb000a1b4c62741cb89461e644f280ad0daa176a094c79902521cec46e800483931e443ee88970776062458c41c38c722f3202fc05f0dd22b8a0dfc6ed000506ee03285030f6d06de0398a650dd228c2039c07303ed069e03d80f080e701cc7e0418390b6040600f853280e7010c0c18073008a069438a8100834b1cac02980ed08590406395805314b6060c4f98a5309fa03b45318a690ec2010c52f810101e2295c4e48b7e82031cac0298a5b01da298c53487610086297c0c189f30a8215643a383fc80e701cc0dd8a5a80e737cc52f85b5037e01cc17d8c3d034a013c53189c914ae294c0d3810114cd069e2a390b50386017a039c1bf1be601cc51885411a9206da039c18313e6072452b84e90b6a27245288177034e297c5298fc101da01cc53141c99be603e47e041bf837e3f020e1c71f14d1069617d8df30a0e06945ea41bf9be603e42da89c9037e04066f980f914ae03b4531818305f61c5c0278100837f28c40c189f31be603e452b84e90b6a272452881a702ee171c45382a710ea0d040db41a58c6e0bec5d88f1c8307010c51881c314a206fc0d287050a3e2ec40c141c3837e06943828043038618dc31e804f14ba298c5298a5f030a296c3758a670ef603e453487cd14ad070e1c581bf034a1c14021851f036e25243178a6314be061452d81830ef629a43468383119e2e5485e805f1f0613ba0d2c1a5008506fe0df8a531a0207da0dfc1bb14b6010c64190871e72299c38c8a5901da298c207871702f60e0c4678b950e2a42f20ddc1851461069e528820700a601743ac8a68834b3f040fb851f0e161cc40cfcc470979067631e807e830b1bbc0294175803e19420b9c4dd16a505ae31883df0a2a12940a38431036a01120a4c8f7017612fa0a3c515198a344a09fc2f9030904a633f8950824f062c2af851916c23e7c40084bc824722dc48289e882272d9c62a410f82d60d7c42c41058a4a31e205ac061150902be3a0872513a102a63ca8cf28137000c38d829b0e2a169402980ed15de18ec5e44053800603b43c48053015e026c1c580430abe145c25d84bd103e1164644409b80061c6c0018053013602a421580b5008503de285805d0b4a276426b856f01822efc3a540b5815e157c07840a98006014c14d809b016a017438c805f015e169407b80a91482280c5528acb14ba0b242cd80cd09da1ed2054c05d0e32017c076871702f6169405785ab01f6160c0fd810106c21d2c4838b5f0152284c1f3410194c227cc52987af14bd02a602e85a50e32017c2c185ab015e20cc153887509ba3b7c7d7855f0152049c25d40fb94762b3c5688a57143a2b34509824081ef000c0298101013502d62f4805d0e32169414d80af01da010c09f855f0a2e205425e80ab212a1bcc4f88a3b01f628c204dca3501361bcc547804301531e2465e855f0a2e1cec2f684ba813702bc3c48c2101362a3c7b58a87197a145c07b8df8813717a437880af150e366428b84bd028215544b2405380061c5c290907d0c6a0ecc02e85a50c92148483e86350e36014a03dc5070f2a283c26c870a80f3201464d404f8a3630da01accc7165215bc1f58fa70e8100b624282bd02ce01e2001ca4b065201ec04d8003163e00d4584804f181a02a458880b510f209342928e85005902a6001809b009e3034584807b163e00d456a8173155e02a45618e8509c2017c4b18105167502a6001809b009e30340b9803516123df403d8aaf021e2c7a027c173006a2c247be807b0136000c58f8aaf01523c1c027810f849a2c5c1d08bd0809f013c0018b1f013602a47838173006a2c247be807b15aa2abc5618e8509c2017c5908415020b0a9c09489070c5e067c3438c0a809f000c58f809b01523c1c584807b006a2b540b98aaf162233a405a862f0f2609344128ec11d0a2834516804f206902d60b980351efa026c5578003163e2c5c1d085f681532c2403d809b006a2b540b98003163e1c9c02f80a909ba21e458b83a112be1c9423d40a9806a000c03d8727163e013c04d80a9025209345ef40a99612000c58f80a9120e30fc86940a9961200d456a8173155e0a9c091407b813600d456a8173155e000c58f8af31d363bf4272807b1b722c247be80a90e4a2c4467484cd20220bd44838a2d0c3e3602054c0350006026c03d8a0d1dfa3a6c54c8b1f05363c1c6a5890d0f723e6a03dc07b0152299c3dd80428153000c04d8efd006a2bcc54c8b1f15aa05cc557835b066a2c2204dc03502e6000c58480a900f6026c68e8c3d0f2a299c516870d05fa2d8a054cb0900062c7c01a80a9009e05cc2d58a2d020a18bc05a8ac3102a364c0f98a66816b))))) (q (q (q (ReplayFast.packedGroup 6 0x39fa045c65d0c2e0c8c1a8812d17e2125447d88fd11ea2d7c4b08b7b18822e4413f831107da1f2a043c0030a8e000c0bd80110536025c5f8808b11fe185c3dc8086812f1274001408b80220a6c5f888fd11fe25843dc8849010f19bc5e4407b8a0e03b44518bf30c7a022a038c01700ba2a7c5648a1d00e203b461e819d010e000a038c05d15922b3c38f8011053605ec5688617093201c454487790e2a000c708865d025901c650e80cf1ec1005e02e80170ade1c7403d878500e2023e098801880e3071c2838b551b5e333403880c107d6182c157808f106a05ec697407b8e3a005c2b781c703c201741508011053601ec283871516aa36bc00180c107d6023c0bd87b10c0e22fc5af883911a63efc7ff8f0b183a3ef2047c1c703c21e0445180710efa023a03dc1e10542004414d8a8902620d44166800301da0dfa00bc71d002e006638a8002802f017478d8e35002e006430f8b9e802f141c0f082a100f6025c0528781002e35c2052c6451c3e3bd204bc07b0e3e017c4518bc9015e22dc4688b251896386c549407b80220a6c38f805f183202bc418401980220a6c07782d302220a840788507003205ec451807b1de9006628381c70c0622fc41c82af018212b2008c0110e36063a00ac2fb1761004600c8a35012e029402986ed00ba169400a8725002201cc51d8a45148628e428b85bd175e182c50881c70f66160c393805e812f029402e85a500a6004400a87530eaa025c0828a43148e249461e8846814b029407680030dda004400a8073012e30f43ca8a43147228442128c8312f9029600c8a35014a1c940bd8015002201cc39085a5014e1c6402f8a3b147e042c22a840d120e27c41538e12814f1c8400186ed002a1c945c08a390326042a052c71b0e42057a04bc01914690206076818e803300641c580690e4229ca034c05d00a61d642d24019803217a40d040678e2a07ca00cc6f900321c840f9401981ce0044039835b0716019c48388330032010c37787251bba0044039835b071600545218b9d049a28fc4b5815121322842033c6ed0e7a004400a87251efe1d0c6a99051192209340984019802201cc1ad87250dde007c39e89d508ea291200bccdd034d005638d8ea50086141c00a801907b22e844c380692132330431a862f002e019c38d808080cf019c04b89448103426439280030ada1c7c2d2848b05fa036a034c50709d60052031c183120900560528bcb0a0e004400a80a31b42136c0744015814a018c0d9880904361c9c5e58721002a141c008909903ba09b404280810632101c12384d30bea16bc317801680c7018c393805f0e36000c39085a51796141c392806904aa0f840518a75014d036e00887a480c70294393805f0e36000c00887211796141c03189871b42136c07480bb04c629d42d28725014f1bbc4ea81db147d029600a85070e4a00440528f2101c607a425f84bd014e018c2ad8569028a158402f80030e420ffc042822506320d3c1c38af901b633341d48bd481b700442d287250c1618bc0bd8e870e86241c5af81db0565029e0528f21024a1c9c28384bf03d2036c06080150022029c095860b0c5e17bc2f6871b0e42000c85f8c39090e00442d280030e4a05ec28380730f2e0cec10c8bd300de0b0c6d78eed07d60c641048123026e19745818a27038e388a09bcb0d160a28a47cc88728247169400186ef0e4a05ec5228a471486194c3aa88c3024504ae2838bd506ee0c042de90be814f141c392801100e603e431b8af9000642fc66686ef00ba2de43a98a4513aa27842d28b9d029d02962838b5509ae12145e58406802b141c00a80a5014e07a46564015826e1c9c095801502c22d520fbc4b515962e6c50141db8ae602bc64c414382861a1208bc507024a12fc1f283cb022d04163cb810483431c6c089419b9476063e377800282e735c4029409788c6025a01eca35146e00f4508415794760e4451b41398dde0542092c507219d004639380108227377400140118e420044073c71b0005022600180ed04ae094c4b740118086044c00882f106da38ac0928ddd0152252439280890342055c5fd850701ce028c1f0833b0632005409bc137027230220abc72b00563a4a044c01105e2010c6ee89490152044c09280c11c561c940bd818f0f623a1c0de836d0e56055c0ed80850102022428f802b01b2102c1ec8ba107a2115c4c540898b4a017c044850707fe028a044c0c1026202242c68ba70632080c790833902e5063e74389490e56017c2d2909918ca137428388a1040604c45648acd15a238441fe8a9e82af099c18b822503b6018c1dc909902ae063a057c85b0a8e0402008cddd0e4a1cac08985a51dc2017c02180af03261e6c76087b1033600445828b0318862a9a008c5a500be1ec40cd85730a8e1cac3cd8c8b1dc2301448588ab00221e0c58640118e561694770805f0f62066c2b98c05120e2d7c3cd8c8b10e60fac008850709ae030410e40118e561694770805f0f62066c2b98c05120e2d7c439890912c222742d48edb002207da0cdc72b1dc22bbc5468aed15d6288432e801103360f3c56440af8226010c0fd80af1e3507ee31783cc815f169402f85730c5e1cac0898ee1008602bc17a8bd503f502be021862f0f76081c5078da1018202bc10ec90704271f9c3778a35142227c451b80fd89fa) (ReplayFast.packedGroup 6 0x3140018547007604c402380bd1d4a1bbc0308156801b002c645800d0ea6011c05e87bb0a3e031401d8011053616943cd83571d3224343dc803d00c234f46508a25143228740aa868d0ccd00f6008829b008e00ec1ab8e9912122584482885b120e2d7c00f860b018a3d842598f5b02660a046b6868d0d7e247c5208ce71f4a359432c86690032319c02f40198f9614da006c047017a031401d8a91146a2a2423786ef00061dec2d2868d0cce02d414c400b824a002c00680af17960a62006c047152a2a4406281330b4a048c3468bcb0cce2a12005c0470076004414d803d1fca002c2d2812306ae2f2c69e400b824a031401e89f109d205dc0238a471422290c30c803b1fca247c099818d00220a6c38f805f011e02e45e58a410032214c42b81eb054e2d7c4558581001a06ac264844f07f2031c3e7860d0015006614080c500220a6c48e8323003100f6062812502660224047803d179612ca044c047018a00ec008829b0b4a29cc7a48ca7066100f6092818d008e1c7c02f808f1796424421f80c50ef2004414d831d026605dc274803d02a60a9405c885310ae07ac15386ef11563d6c2c081ab0112113c1fc84c9018e06a43068ada824b011c008829b0df22b3451d8a89143a2b4406481f3011e2f2c71d41239d4a1cac7b080110536169401d8a73008e031409984b303fe0dec14c8d6d0e8a3a544f8410d8102048c4fe408189ca043201ec7791971006e5088a3713e2291c00d803c808f00440768003018a00ec02180810b4a29cc023819d016201cc3c381250b461bbc4d7412582720312058c03b14e616940088003053603142938e450a0e1bbc51a8a43146e28ec1ab8334808f02c401d8081008603b40018ea50dde0e5c52181250262318c0234125946a00ec53985a5018a004414d8f471d72241c4f8883317c230644b840b181da31ea040c04301da000c01d801105361c7c7218781024a1374283851f016237f4040835c816302c4243412581da000c4518ddc816303140578c8b0161048e27e8a9e822305ec062803b153e2b2c5678ad1088e4274424410d89d227e2073d09f151d036e346853d120e242c06188ab03f227f2067c0c50a8e0e446698a9502ee2f22059c65301661942062c03b018a2bbc0678a21151a004414d8a3f01ce036a071c03b01f2141c2eb40cf81c6033a07bcf1b0005033e06780c581da0312067c03b01ee033c78d80030ef63b0473440cf81ee0bd401d80cf1e221e6c61d40cf819e041e38c805e819f169401d8a7301ee2bbc5758ac9019e17c45518e451ed103de01d8ac9019e03bc00890a71e0a20cc48380e70b4a29cc74c40e780763c6c00c40cf8076039c56480c51402033c7f58aa301da2f24546801105362bac38a861707e616945398357044e03a638b8aec81cf033c071c5d90189036e2d280c915d5033e01d8a21018a03b45e48a8d00220a6c37c8a3f15d6019c064cd4d0d1a329c0fe40c5800600ec78d408f807602c45648aeb154628fc500808115de023c3d780a715d902c60c887a9016203140648bc9010227c2064c71f00be383c4488b4302ee032400180ed0f621c5c0bd817c819313943b88cd2818b2aac07688a481631c7c02f85710ef21c54001854707222292057c71f00be00ec5468a1715222a1451a8a890dde383c001889101da1dec2dd8a95191616b44fb409b815e011c058871f00be291c377809a816300ec008829b0e3e017c02387b10e3a1c54086816d000502be51a80958dde0062043c04700922c1404380af148600ec7f38a2515d62a44008829b063a0b6465c809510262812057c03b008e2c147f38aeb0f6221544b08f5502f6290c053c6ef0e2e000a043c6f9010e02960c881f2810f28945488073059a004414d8047160a00ec7f38aeb00f63534521407b8022213c2d18b951d0a304402f404781da000c7a080ed007601ec0238a6e80f703b4034cd710005011e36580ed0006010c28388a30b4a18bc666875317aa0b0c008829b00760d5c02387bb00e601ec377839713aa1142023c0ed00060f04076800300861b2c5078da10182141c45185a5209e004414d86ad0426214a01dc053007601a46b8403b80860294053804700a6004402e85a50a2e021c86289a300e642643c380af0dde070c51b8a471a1a290c507803b01ee185c6d083eb0182139a057ce3500a5011e04380a70a2e01742d280530022431484c807313461e1c023805f04b2241c41986ef168227c2023c517218a01cc84c863700a61cac02e85a51fae35a41f080470e4605ec5ff81bd02862392053c053015e05cc05386ef00ba169426280111e9a0a6a053c053015e1bbc51d8107031a029a057c0b1010d029e0528011053601742d280530dde3cb45088a35148e0a041ab839d109e2e5468681fc814b0934043cddd00a501ee076807b058631ec5ea407b81da000c2d286ef142228d451f80c900e31c8c02f40178e3a005c008829b0e3e017c02e82a100e201ec0bd808714322aa44978aa3155603e4001876d0a8e197404b8785150a0d441918bf111fa23d44638b7b1336194c0628310812f141c5e98ccd1bb6022c31b84d90145021e283808717060bec48040878e2a021a045c507097a377c53880f0810f01ec0bd805d0e3e017c15080110536000c1d08d71010e2bb449f8a2115de022c2a080f12132)) (q (ReplayFast.packedGroup 6 0x844fb800b00e6033401d846f146a004414d86f915ce07cc38a80368043003400e8a89008e2a5451a8021018a00ec01e85a514e61bbc0018feb150a139402d8a870e32008c83c805e80b7002c03980c5001a00745448011053600ec01e8a730b4a079c48588ab008e2a540108a35120a3fac542849908de13942e58d41107a241c15389a301de24ac2a7857b0d26012c0bc832504160c3a01ec01d004200dc3bd908720363f2201bc01d00d100d600b8acc803b1be400e81f3012a00d200ec0350de600740058073018a011c77d8035058a004414d831d06a200840f0800d00762b2c57d8e79128626140f3807916d2280c4838905121a034c06882a7107a1ee4187824f03323fac55284e503a200a634680c2803b0074006873d007604c43598719000500760058011003a0084006803b16ae13d200ec00b00e603140238efb006a0b14008829b063a0d4401081e1001a00ec37c8133007a079c03c8bc9120e2414486801d01a603445b4883d0dde1ee4127830f000606645ab8037005213740408049827a344a014c2a7005100de0f3890d0f720b1418e824f120e0a9c03c80d101a60d4473b8028806b0084006800b00e6011c062803b00220a6c51d8a4700da00dc1618ff9006a3fac5208a371876426424c84e514721bb4001877b0b4a1c64050854300bd00de0058073001a00ec03680471fca004414d8351004203140248a41006e16947a38151120e42647f582a7125228e201bc00d1476008400580c50e3e161484c901b14721dec0df4035801601cc0068a3b008e291c01080c51ff23fac51b8037006a169201bc0211fd628dc00680368093003451d800b00e6004414d83510042031437c804903e61c7c2c28feb146e00de3788a39006e290a024c00b001a28ec0238a47004203140a88feb146e00d63e68a428043004401085a50016268c01d8a7300e6011c01a8a35142e0b1c53e403580421694005804706fa003400580470076004414d86ef00061c6402f833f00220a6c18e800b00e6410c010801f0b4a00344d1803b14e6031437c857301ca096c4c18d6d0fee241c482890d003a027c50e811f054e20f442d87b9061e14cc3df824f03321704014c35903a100860238011001600ec38a89c10005006e38a83a0801b010c00d8a91001a006c5428047152a28d4262800b00e6031401d80110536185c00b86ef0b4a29cc0018cf719b603e44848a17038e080200dc00d098a002c03980470076006c00b802101f21e6c04b402180220a6c00580730036003426280170b4a00ec53983510a0e011c062904306fa01ec5de831d066213e441e80bd0042336c3b38959120e2f4441983f107da053200dc507001a00a4043905f003500a600685fb010d0036021800d01f219046318ea4801b010c006850f0016011c01d802917aa1d4418082831d4900a6006863511e5003600580470b4a003401486351bba11a41bd40298076002c2d2800d0086011c6668bd50f360c040818469017900360218047007619042c9400b8d72003455d800b001a0642005c00d0016011c01d801b0f76016c17b807f01c6191200dca43008e00ec377800301f20114043842d1eb500360068029003628e2014c00b0a0e03e48628ea48037025400682f50016011c062803b00220a6c2d28a7301c62afc51c8a871d0a1a3402f863b13f6016c289803515710036005800d081e011c062803b00220a6c3d8804900c2169453980430a0e023405183d31b420304014868d0932006c51a89f70dde285c27e8ceb00061c5c436871915262e542e9805e80370d5c00d87ef194e1872014c047018a004414d8a951792291c514856b005203f2030c00d081e026c005400d808600340308ea480ff002c01d87bb011a10842fe4061808e002c283803b218a016c022842d11490036005804700220a6c07c800d07b6026c51b8a851556286406485a4801b002c07c872b0a0e1c540058047018a00ec008829b0b4a29cc1bd8299096607fc34680c90e86290448680351c79002e0218047018a00ec0058e4500c2003451a8a3b148e01b451b84e50c2e126401b85a51a1a030c3b24037818a011c52384991476139401d806d1fca28d438f805f019e00dc00181770ef6421c4f8400d8016011c062800d0ea61174760807f0ef20a6203fc04706f50036030800b1c8a011c062803b00220a6c37c800d017a2a545e48fb715562b440b2810d007a07cc38f805f1ec6033c3bd8ec106f500f61ab8ca8801b004414d80610016391402380c500760034843807f2132182c01e85a50f361c6402f8c6f1e92241c48482a716be25845b580891c1e4252044c68d15122a7c5658cdf0d42339c08f811b070100f6005800d210e018438f805f0ef600f2006c06100163914062810d01120034760808f1ec2425424c80370de6039a047c00b05ea1c343058ec10e1e1c7c7228047018a00ec0998c7d0e3a38fc088408980c2002c72280b1020e004414d85a5008e03142b980db13f218ec5424061808e00ec5828a431fce002c72286f900460294008829b018a2a445668a051e7a3fca011c047018a00ec008829b210e4264548894702b22b345538af70932139400685a50f360d5c7a480a10e322424485805f12c222ac01185450a920e8c1f78380801b1dec0c7400b8016322c3a9800d0e3e017c3bd8191007b) (q (ReplayFast.packedGroup 6 0x28e4050cbe5146d026e5f283df0a3a261c1ca409981c20bcc15e40038006346a04bc0030ed1025600185c88127000c168409180062622047c0030b61023600184288117000c5d4408980061882043c003088102060018eca80ff000c76a407b8006202a03cc003164501ce00181d480d3000c68c4061800625da02ec0030125016e00185a680b3000c515405780062bc2029c00312a5013e0018a96809b000c587404780060c0a022c00314c901060018b14807b000c58d403b80062ab201bc00315a500d60018a488063000c505402380062c1a010c00315f900760018e708037000c7504017800611dc54b401583620362008c6e91f7228d2006ce9f03e5002e5a8865080070034207800b002a1c64742800300221e5461e8c830036005c377805680373a140058795190600342078507141e2f4c6668ec31f0613640454011802a1c8c00840179d5e0052008c01500223a1400580591d5d004600a80110e3203da008c0150e32000c38f800d081e16d45fd80151d0a0034207800b0a0e0044757848b1f060bf40514011802a1c7c2d2800b0e32000c3ab85b51d0a00443d58bd50b260bc44bc401580861be400d81f30e2a000c7a08017002a16d437c801b03e6002c70d8003003a008c0108073187a003420786ef0f8d008e00a876d1b59007602f80150006151c00b85b50262003400586f9003607cc70d801d00423d046d683911c6900860058889196203aa00ec6f9003607cc00b800d081e01cc01a801700e6017c00a80030a8e16d4098800b0df2006c0f98e1b001a103c04882a70dde229c3318de712fa36b461e8a108037005c00a800d00220a6c00d807306c2007400186ef0eae28ec19a8a42803b004414d801b00e60d8400b805f002a15cc39e85b5001a103c00580ed0e2e221c2f2817b021a12643b080990e7e22f448390790c2e0e9c1538acf03ca2f5c32d81f68037017c00a85730e7a005c006840f0016007407687171726182c00d87610821006e005801d1726182c006840f002a16d439e80ed002e1c5c085805f0ae630144838b5f00362f5c3798ea88037002c00e871701da005c02f80150ae630144848961120a216c5c9860b02f61e2c00d851f0e7a00342078645003e104429988490a82196439d80750fb9007600582f1002e000c00e80a91d49007600a800d1e8236b485a8e348037017c00a8573002e00340058b8b17123b0c00187530a8e3d040cd83911b59005e005850700362e2c0018f4100be0054005850700362e2c001854717121d4c76180170b4a15cc006801d209e0ff47b1401d8b4a002c2838b890ea62e2c0018ec300be02f434681da803700542da80170b4a141c00580110036221c3d58c8314ea000c30587950dde2ebc116401b8022005400b85a500e6017c2b98507001a103c005829b014603c46d084db08be03047e383e515f2006c0018757098e120a00dc01105360d8400580ed0e2e2ec40bd82c320061d2a00bc507098a0034207800b17c601cc00b8715031e290a00ac6b9001a103c00586f9002a131400d8ab715d6141c00e81f3002e2f8c039401d8a0e002c010801d171629ba010c00b110e29ba00ec011053601cc1b08507147e0034207800b1402028c07882c91b4212e40608117055a2be441a86ef1686000c38b8f788037010c029872b00ba1694285800b0f2e0034207801105362f4c6418ccd102a022c17d80a30aba13641ec8f01153a1d546d640158d72017c006800b002a006c02e85a5030a28ec51c81050b0609e42de401b80be006c00a86b9001a002c37c8ab715d62b245768c8307e62804276801d02e207cc38a8a6e803b2bac006840f00160e2c16b8617009a288200dc00b0f161e5c07b40158d72017c006840f0016004414d801500ba16940c28a3b1472290c0828583102a145c4f88073175e13b41b0832d074d00560538a3e801b010c006801b003a005428d80210016032c752402180161694008829b0e2e0f6c0204015803a169428d800b084a005400580cb1f450056008800b05361c5c4438b8b002a03ea00ec00b0f0a2d6c38a8112803700340058a9f0a0e006c5f18073002e2a9a00dc5a5146e002c00d878b031d006e008829b146e003454f850700162e246668bd300e60b0c17d836114321bbc00180ed192a2aac0798c9f21290036006801b15462e7c029401b9796006c02e8e688037002c212851b00360bc4008807305fa0bec161829b0b4a007402984830eaa3a7200ec011053616941b08aef15d6288478880f301d1006e005893d0e1e2ec43cb8f10801b003400d800b0a362e2c178893d1d49006e005800d026616d42628011053624bc00d80ed0e321c5c4438c95172605ec555805f010227e43058aa70e2a2f642d283fb07f21d848398203120a08cc0e7401b973e000a006c00b001a221c00186ef146e002c44380030cf23772006c0730016004414d86f9001a011400d851b00621c640d28bb1058600741b08066803b017c03985850a72424200dc073001a286404089f9019a0b4c00d805f0212225441c82af038e2a9a00dc01105361c7c38c85a500061d5c03c400d80160bec02789f9146e03340058c3d0b6a004414d82c9001a384c02f871f0e3216940af8078801b0b24008829b0df2225437788390006166c033400b8076011c005801b14e5002e00e800d1512) (ReplayFast.packedGroup 6 0x1964410804d0046010401b80570d121c5403d81f301974044058c905015f230c0ba40ab80da290c5228a4d147628fc40c870280eb0edc00d403f8dd204042b98a3e803b1964026803f003a03640698041007a198432f86b9000e208401d871b03ea041c38a81f302f601342af804100a6008c30b8021097635cc5d083e1015a013c0458357044e02c41f583ed1e2e06543e58cdf0069008626e850300e9007601f80210cb200cc00e808f0036014638a878d0e7607cc00181070156010c38a81f3009e1e3438d81f506ae008c05780b10a0601445dd8ba1105502c601d80370b061d2c48382a716be2cec0be80870c1629e2055c71503e6013c38d81f506ae041c011856f0e96241c1538b5f008602bc01d809f006e05f459d860b09ba067c043409f8b2a01a204bc4a50dba1b5c11f863f052901a63c6873b0a06088c25d814100a2107405884a5083e4192028c2230282140c26b850d11dd0076021803f0abe0072019c6b9000e00fc019855f003500ce01f805103121e6435c80070066371401d804d0cb2007438a80ad1f3e1cec0f9810709460ec42ee80690dc101d6118803680a300cc01f87990cb2178c24f80ab0d72001c01f803500a2157c03a4051806a001c04f8659007e00840198051012e02b403a4097812e0d3204fc03f0676157404f409782ba1e641c581290fba366435784a30396025c1d782b880eb1bbc01e40518e2a0072019c08f0ade00fc3cc80210cb2006c38a8051020e00cc01d8075006e033c09380dd000e031427080cb019901d638a879900de0dbc14580db015a1cec2518075012e134415c83af1b29036e2e88737077d00ce3cc84a50c620f7437080330159033e3cc8107006e014438a856f010e032c4f280cd0b0e0312066c49f09121b5a065c60b0c62008c5ee803a81571e6439d801c80eb128c3cc82bb05820eb41d7809700ea178a04fc65901d2006a04bc28b04de1b7203ac4a30dba3ac435740218042010a02dc2c90061014638a80e28043013432c803f008a023c0288021003600be02787150abe035c38d81f3020e07d402d84bb1ae60f844b48141005e253401a80590046182c62f4021811e0144069803d007e013438a81f3008202040458dcf120e20a4022804f106601d448687b9120a20f45af85e9004200ec02980350126389481f8d7301561c6c083808903ea0c7476c8d4d061e093c14f80cf013e08440ef819680eb140c28c8037006223ac01a4051811e008401d803f009a196402880d3007a1c542af80ad020e07cc1f085f3097601a630584dd0a0600dc118802280a3023c01f805101ea023c03a803e80a3023c010803b008a00fc28c80310a0600dc3cc806900463f54028805880eb2e8c00d40699746007202dc4dd0a06146401b848f0061008602d80210de600d202dc03f015e034c410803c80ab2f943198293160217ca01fc03f018e07ca01fc043007e007600e803c807f1c6c011804d0d2e07d4395805b0e7a036c010805700a6196401f81070ae60064031888d120a01ec3a584b717ca0d3c022803b1a4a38c401b403f809a00fc0fa872b00b6036c010873d00ae014c32c8055020e018e00c89050ba501563a9807b0e761f741f081ef00e900662b9801f0d2e216c46181010a6e34ec32a8453023e083c11782110616015430887c100321d2c3d6890b07ee1f4201fc1f500b6036c010804d0e7a015c02986590a82255402f8035068615cc03480310046000c031875300f6032c1488059132e2f94023803b00c2060c013c61f007e1f9443788b7120a349c300882f0e960fb40de811d069e009a031c05700be15cc2a08063187d01a601189550686017c398809700d2241204bc69700ae15cc39e85d30e9612dc03d834f008a0a4467d406980ae017c2b985410305016e06d8021009a015c027809701da00f407380310046000c0348907120a20cc1538b5f107a216c02d81070e3607d40668541020103360668d29007503360298e0f006e14240cf860b006a180441780cd07d60fb40a685fd0089039e01a80ed007a039c078c71b03e9039e026804f05b6015c0bb809706ae0c74073406996e230fc1ad806881db1bbc01a40eb8cc2197c307405580aa232c33540e98f1e3e42073c8590045038e00181f281b717a404740d9809a010432d802081a7013432e8040819f0d5408f8310819b1a6418440cb8c660a3c85186d9019606d40f640cb84d608a2057c0cb015e05ba065c16b028e19ec1e240a3947e00d427984fb0145031e38a801a805b0384594802d198d02f63b080bc80eb01d404740c58a5616ca02fc55900bd030e30b865d0eda1a2424c80ff0d7902f634483c880eb01d400d40b980ca305205acc39095d02c628a8b12805f18cc6f74001800200ba057c51d08cd02a617181f4814f3e2401d40999f0e001a03bcec703e501b65938034802b1ba41738a3505d227c400a80a5146d005603b8a3b014e01b451f80431c4e006c19b8a3505d227c43bb82e701260b0c1b182dd1a1a274419a8633069e351c80b82bf07b2005203bc2e70126026451a82e913e23804173809303ae28d417489f101521f140b3848500ed02a605480928133024c1738a3505d202644f840a98bfa010a053c4c500da04540de82dd014e28dc30d86ce814f0b9c51a82e913e202960218e270093006c28e80488147)))) (q (q (ReplayFast.packedGroup 6 0x92c38d84071e2e065400880230112013c0f98041006a00c40fa801d009a03243d982db063a11b4087802480233a7c29e890711d21ba40088a370a0227c2014c093009207cc027871b03ea00dc020803b00e6241c014802280e7010406181fc80b717b40a44049811e004c2af871b009214648658665033e12ec05b80bb0bde0f8403982550346085c6cf838503020ef2024c107010e00444738b950dd20122008c01101290126526897b1475004e38a855f0102146400980490f1a1c6c05f84a50bce061c0c0800501ae02641a38c0f0472090c1eb86651d621b7405b88e103450126009808100b6013c02281f3008200d4047804900461c2402c405b9d3e004c040808f00921ba41be40138102146407780070abe016c38b878d0e36041c4d1801300a6013c022803b03e600d402681f5010600dc6ac80bb000a00bc0474083863a16d412c8583120e2414484890d130620cc41e87b901a22fa476c830f073e093c08d812f042208340b481f10d3a0fbc6b784788027016c0408e9f0e361c5c28c855f011e19dc86580d7097630840cf8eff0dd21b145088a43148a004c518405b80b61c5c74f80810a32157c38d89a301063564003808f2196033405b81b31efe241c48288331186007c3748017148a17545188be90caa06f410481a281071c5c04140b3972e0252041ce9f000e041c041890711d2025437489ec813712946d885e7027612f2040c08101272084047408181021c6c05980870136013c049810681671e342af82230a0602cc33b873b028236c40a5849f10f902ce281855f09761e3410a83cb0371026e04386e9002e293451889f1147622ec2c181068103026c02dc08103e61c5c02d409b8e2e157c083809b0a0612ec111809111ae2e9469585df09ae165443e40a7803e1ba452285d50ca1026e0038087012a239c5ca808300190256374870306d6291a049c04503e600c40fa848f006d023622a87410ae62b22041c08d01062a22005c00b0019024622c80b4811b160c1434083959e295c568835b1b9d01de5af8b250045016e026801d02f6053a02ac003029d00f630b80bc8033332465d88770bf9002e5e08106800f031c00387170035001e00c8055006a023437780070032002c02d8091012600f403b818b0106032c2304077800e024c00c803d0f1e07d404882930016016c161807707860eec0bf809a80ef006402b8007012600f404a802300ee000c01981b700a60c6c0838573096e241441e88c3082e30c408f80b281371e3c1d28edd07121cec1b888ac811b0064046871b0079023600c80ec80ab024404980070016016c046805500d501c60bf8070800f023c048805b08fe001a04cc51d0975001e0638077003600640208093000e1e4402b80f1003200ec24c80230d1a185c05381b6800f006401180c700ee006c01d81b7006a016c049809b06361f7419e81f50132062c31386f5000e146435584ba81331114020868d0c2e014c02b807b0932336c483890512122d7c41e8961186208d404c81068137031c03b80190082008c346803b0c2e006c005805b036e0244049808300ae126404d81f5014f079438b801c81371c6c00d40998c2e047c08d81210c221a943478c410f4e0fb430040838f22220c39d828d12a101563c7801a80331bfc021801b0122002c02d80930032049c3c78055011d01f6046806a803306dc165800b00b6024c4288083014e1c5c04a80c7149a1d6c372808f00ca28fc24c8a43011e019451f872b123e293438d8a3319c20b3c4828019020d01962af851909760f84056400b8016023a02ec293000a1e3c069405b836e200c02d8034801706dc03e82cb018e2934005805d0cda343202ec00b036e01f416580c713a9002e03e88030122036404c85570016029c04d80748017033c20781b700fa0b2c0638557012a036404c8a4d1006019432c809310a21d6c314805d147e002c424405d8316146470b86830d0212a402e40d98dce01f6067807d0035030e346802280fb06dc01a82c9006201940488093058623dc340834501b2030c3c8856511060a24004807d02c6081425440c38ce2031c03b8095036e05ec06140d9818e01dc3388095012606dc0bd868101220b0c0e480c380f6036a038c0df00e1029667080f080e314446304065818e06dc04880a5006a0b24018806508fe00ea032c0a5019e010403285b500f601dc32c80c301b215cc03840d98932008c34686171765030e03280cf014a01040db8077012a05ec06c803d0186008a06cc0410b6a01ec32c80d90e8624244b088490c2e008a06dc6590036053c06cc36101e1029606780650b6a01ec32c81b70596214404180a70c52126400d8671012a175435e800b803e002a041c803014a0242032c1b70122024c1618065059628fc70b86810105019603288f70035019602b809301220b0c032801b0107021404189410391034e1a2813e819f19dc00d40cd84aa02ec13140cb8f321f741a2833d000a189c2518edd115a12ac0e5408d922a18fc149895a80bb1e444a885e680031ba403a8053009a00740118041006200dc02c81f30d12186400d882100ba01ec02b808d08da40443d9890f120e07040e281e30fce2d7c7d28001023902ae03d80aa80eb01d400d82d50cb22084066871500f61ba44ea8a43148a293451d80cb147d033603a801b05aa) (ReplayFast.packedGroup 5 0x5e00282930c7e1e3c18387dd00d6209c39d858704e23ab2008c00505261e3c0e688271b4a09c425187dd0bb602b2004c009011e010c007c5030019002606380430002023c38b802303e6013400e80570082001c01d803d020d00060638000800f1c5c03a40019d3e041c0218f37000203bc008807b000a001c15082ef0e2e3cbc2b9801f0dd2247c52285d50012241c48282a710b6230c01f8537014e152407580190e361f6c08a8a3b1466080c688811f01a9001e003801100f61c5c3748a3114221754004862b120e2d7c5bb8a42800f0004077808f002201ec002838b0e2e01d40038591002e2414485885b118622ac7978573004a007c374803f014e14dc48f8a45146e28cc2a485450cc2047c025800e804b1c5c03a80050056009200bc74116960232003c007011e1c5c03a801100f6005c3748009146e241c27d88e90129000679b8043020e1c5c047801100f6005c01682e100520f7c0008d5b08461504482885b007d00a601682e10e2e004403d8061012a239c5ca8028805b005c2b98717011e17a4008807b0e5601d42c88741120e241447488c3005a1c6c05486e9014e247c52280631485000608a8001015500b6030809480531ba4004401780223cba00ac0e1002a01c411b81d2802b1444594401385de00b4692400d800a1e442af8821097602e41f0800c8023010c00287910abe023c41080110a0606ec12a88f71f3900460478821020e1c5c014400d91ee02b2005c00500ca146402d8a78800b00140214009948a027451f40058e2e031c002808b00fe157c04786770012013401780510089002600b80050ebe3a7a002c7150e2e00140f9804f003a013438d81f506ae0152002c0c7002e1ba404780090cee001400a8a4d147e290c051871b1466041c072890711d21c0c30d80a080130014047800d00121c5c38d80750dd2005451f8a4700da290c1be8a45146628441ab81af11e2089c4f88d4502290026006871b1e960d5c3748005002a28dc51f84fb0166002a002c7150026157c004878d0092088c2818893000a01bc0478ba50cee027c2f040058446157c0088a1500d202ec002406f8a06157c0ad84ba8093002438b80130abe01bc0838073011e19dc0244073820e14643c6855f017e12942f381870302001406280d7010a122404b406f80121c5c009855f0022023c33b810700930144014ce9f004b1ba45228a371476290c2c18e4a80231e342af851501350026009855f0052088c28188930976004459481350796002405b81d91b3e09a404780cd0366068a008c0290446157c28184bb0026224c1508ba5011e20845d080910bbe1c5c2b7806f0b2a)) (q (ReplayFast.packedGroup 4 0x140018791000e1cd40d640098e960de41a780c1058223341df4003818e1c5c047801303e6010c02b800700b2000c022804d0012010403d80a500ee241a004c00700b21c6c08381f50ae6008c62881190c3e00ea001c009000e023c08387170026013402c8003006e010c38a81f30046314403c803b0c3e08c2001c0050012023c009803500ae001c02c80530e2e013401981070e2a07cc2b980430046000c628803b002200c403080af004d004e047871b0e2e041c2f4872b0e2a3cbc3748a4d123e2914519875d0ae62754521874100c602c2008c5090025002638a808f0002015c020807b03e61c5c0bd801d009a002401b80110ae602c44884011800207cc026801d02f6001c02c8041008605d402f88c31aba2344667803a801300040f98717009a00740bd8057008202c43544007800e023c00487150021002600a8005000e023c33b86331b4a1c5c149801900121c5400b4015800a001c04786770c6636943c7829318ba0bb40ae83bb0faa1f72004c0050f1e017403e40078002019c021808f0012000401b8717000e013401d8023000201041b386171756015c08380210019002600280090f1e0a4c38a808f0cee18cc38b8da50022006400a8016803300143c7867718ba32fa008c0050f1e18cc38b867700222c2a00ac01500f9) (q (ReplayFast.packedGroup 1 0x2e8c0568001001a003c32c868311ee01340f984dd006e06240bd85830022011c0ba88c5118e0a9c48480088027000c04780430016157c00380388023) (ReplayFast.packedGroup 0 0x1b000a000c04781070f221c5c38a80070086157c00580130fba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223158 : (runProg 6 (evenMask 217) (s2223158,get4 s2223158 0) p2223158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  intro h58 h90 h115 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223158 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1000,Z4024,Z1000,Z1000⟩,Z1774,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1181,Z4088,Z1181,Z1181⟩,(R u71 Z1994 71),Z2796⟩,⟨⟨Z554,Z3880,Z554,Z554⟩,⟨(R Z1422 u90 90),Z4152,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2243,(R u58 Z3068 58)⟩,⟨⟨Z772,Z3959,Z772,Z772⟩,Z1582,Z2393,Z3295⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3546,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1043,Z4040,Z1043,Z1043⟩,Z1835,Z2658⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3756,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1322,Z4104,Z1322,Z1322⟩,Z2049,Z2823⟩,⟨⟨Z599,(R Z3908 u90 90),Z599,Z599⟩,Z1484,Z2266,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u65 Z830 65),Z3975,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1612,Z2420,Z3318⟩⟩,⟨⟨⟨Z162,Z3595,Z162,Z162⟩,⟨(R u70 Z1099 70),(R Z4056 u90 90),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1900 u69 69),Z2693⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,⟨(R (R Z1374 u89 89) u123 123),Z4120,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R (R Z2168 u105 105) u122 122),Z2883⟩,⟨⟨(R u70 Z676 70),Z3924,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,Z2329,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z902,Z3992,Z902,Z902⟩,Z1638,Z2448,Z3373⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3637,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1142 71),Z4072,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1950 70),Z2757⟩,⟨⟨Z510,Z3848,Z510,Z510⟩,⟨Z1390,Z4136,Z1390,Z1390⟩,Z2225,Z2911⟩,⟨⟨(R u71 Z727 71),Z3942,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2368,Z3272⟩,⟨⟨Z951,Z4008,Z951,Z951⟩,Z1736,Z2484,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z4028,Z1004,Z1004⟩,(R Z1796 u115 115),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z315,Z3713,Z315,Z315⟩,⟨Z1194,Z4092,Z1194,Z1194⟩,(R u71 Z2004 71),Z2807⟩,⟨⟨Z560,Z3884,Z560,Z560⟩,⟨Z1436,(R Z4156 u115 115),Z1436,Z1436⟩,Z2253,Z3098⟩,⟨⟨Z781,Z3963,Z781,Z781⟩,Z1586,Z2398,Z3302⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3566,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1056 u69 69),Z4044,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1847,Z2664⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3761,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1339,Z4108,Z1339,Z1339⟩,Z2060,(R Z2854 u115 115)⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1488,Z2271,(R u125 Z3155 125)⟩,⟨⟨Z856,Z3979,Z856,Z856⟩,Z1620,Z2429,Z3322⟩⟩,⟨⟨⟨Z190,Z3610,Z190,Z190⟩,⟨Z1105,(R Z4060 u90 90),Z1105,Z1105⟩,(R u6 Z1912 6),Z2700⟩,⟨⟨Z480,Z3809,Z480,Z480⟩,⟨Z1378,Z4124,Z1378,Z1378⟩,(R (R Z2193 u41 41) u59 59),Z2889⟩,⟨⟨(R u7 Z691 7),(R Z3928 u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1529 u90 90),Z2333,(R Z3236 u59 59)⟩,⟨⟨Z911,Z3996,Z911,Z911⟩,(R u1 Z1653 1),Z2459,Z3380⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3647,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1150 71),Z4076,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1962 7),Z2766⟩,⟨⟨Z521,Z3860,Z521,Z521⟩,⟨Z1394,Z4140,Z1394,Z1394⟩,Z2230,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z739,Z3946,Z739,Z739⟩,Z1553,Z2374,Z3276⟩,⟨⟨Z973,Z4012,Z973,Z973⟩,Z1744,Z2541,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,(R Z4032 u90 90),Z1022,Z1022⟩,Z1805,Z2650⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3721,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1204,(R Z4096 u115 115),Z1204,Z1204⟩,Z2019,Z2813⟩,⟨⟨Z575,Z3896,Z575,Z575⟩,⟨(R (R Z1451 u25 25) u61 61),Z4160,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2258,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z789,(R Z3967 u115 115),Z789,Z789⟩,Z1595,Z2410,Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3574,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1069 6),(R Z4048 u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1851,Z2685⟩,⟨⟨Z433,Z3775,Z433,Z433⟩,⟨(R Z1347 u59 59),Z4112,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2117,Z2859⟩,⟨⟨(R u6 Z647 6),Z3916,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1496,Z2291,(R u125 Z3187 125)⟩,⟨⟨Z875,(R Z3983 u90 90),Z875,Z875⟩,Z1627,Z2433,Z3331⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3615,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u7 Z1118 7),Z4064,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1924 6),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z490,Z3827,Z490,Z490⟩,⟨Z1382,Z4128,Z1382,Z1382⟩,Z2203,Z2899⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1535,Z2341,(R Z3262 u123 123)⟩,⟨⟨Z921,Z4000,Z921,Z921⟩,(R (R Z1687 u105 105) u113 113),Z2465,Z3386⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3654,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1156 71),Z4080,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1971 7),Z2784⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,⟨Z1408,Z4144,Z1408,Z1408⟩,Z2234,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z751,Z3950,Z751,Z751⟩,Z1566,Z2383,Z3280⟩,⟨⟨Z977,(R Z4016 u90 90),Z977,Z977⟩,Z1752,Z2586,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z4036,Z1032,Z1032⟩,Z1824,Z2654⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1213,Z4100,Z1213,Z1213⟩,Z2028,Z2818⟩,⟨⟨Z586,Z3904,Z586,Z586⟩,⟨(R Z1475 u89 89),Z4164,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2262,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z804 1),Z3971,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1604,Z2415,Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1091 70),(R Z4052 u90 90),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1869,Z2689⟩,⟨⟨Z454,Z3787,Z454,Z454⟩,⟨(R (R Z1370 u89 89) u123 123),Z4116,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2161,Z2874⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1509,(R u125 Z2305 125),Z3198⟩,⟨⟨(R Z896 u90 90),Z3988,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1634,Z2438,Z3339⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3619,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1127 7),Z4068,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1944 70),Z2753⟩,⟨⟨Z503,Z3831,Z503,Z503⟩,⟨Z1386,Z4132,Z1386,Z1386⟩,(R Z2221 u123 123),Z2907⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1540,Z2361,Z3268⟩,⟨⟨Z935,(R Z4004 u115 115),Z935,Z935⟩,Z1727,Z2471,Z3410⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1172,(R Z4084 u115 115),Z1172,Z1172⟩,Z1979,Z2791⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨Z1418,Z4148,Z1418,Z1418⟩,Z2239,Z3052⟩,⟨⟨Z760,Z3955,Z760,Z760⟩,Z1573,Z2388,Z3284⟩,⟨⟨Z991,Z4020,Z991,Z991⟩,Z1760,(R (R Z2592 u113 113) u122 122),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1001,Z4025,Z1001,Z1001⟩,Z1777,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1186,Z4089,Z1186,Z1186⟩,(R u71 Z1997 71),Z2797⟩,⟨⟨Z555,Z3881,Z555,Z555⟩,⟨(R Z1425 u90 90),(R Z4153 u115 115),(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2250,(R Z3077 u59 59)⟩,⟨⟨Z775,Z3960,Z775,Z775⟩,Z1583,Z2394,Z3296⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3550,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1051 u69 69),Z4041,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1836,Z2659⟩,⟨⟨(R u65 Z396 65),Z3758,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1327,Z4105,Z1327,Z1327⟩,Z2051,Z2824⟩,⟨⟨(R Z601 u5 5),Z3909,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1485,Z2267,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3976,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1613,Z2421,Z3319⟩⟩,⟨⟨⟨Z187,Z3596,Z187,Z187⟩,⟨(R u70 Z1100 70),(R (R Z4057 u90 90) u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1901 u69 69),(R Z2694 u115 115)⟩,⟨⟨Z475,Z3803,Z475,Z475⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,(R Z2169 u122 122),Z2884⟩,⟨⟨(R u70 Z677 70),Z3925,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1522,Z2330,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z903,Z3993,Z903,Z903⟩,Z1639,Z2449,Z3375⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3641,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1144 71),Z4073,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1951 70),Z2758⟩,⟨⟨Z513,Z3849,Z513,Z513⟩,⟨Z1391,Z4137,Z1391,Z1391⟩,Z2227,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z729 71),Z3943,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,Z2369,Z3273⟩,⟨⟨Z957,Z4009,Z957,Z957⟩,Z1741,Z2485,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,Z4029,Z1006,Z1006⟩,(R Z1797 u115 115),Z2647⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3716,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1198,Z4093,Z1198,Z1198⟩,Z2005,Z2808⟩,⟨⟨Z562,Z3885,Z562,Z562⟩,⟨Z1442,(R Z4157 u115 115),Z1442,Z1442⟩,Z2255,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z784,Z3964,Z784,Z784⟩,Z1587,Z2399,Z3303⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3568,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1057,Z4045,Z1057,Z1057⟩,Z1848,Z2665⟩,⟨⟨Z421,Z3762,Z421,Z421⟩,⟨(R (R Z1344 u25 25) u59 59),Z4109,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2061,(R Z2855 u115 115)⟩,⟨⟨(R Z628 u69 69),Z3913,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1492,Z2276,Z3158⟩,⟨⟨Z858,Z3980,Z858,Z858⟩,Z1623,Z2430,Z3324⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3611,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1110,(R Z4061 u90 90),Z1110,Z1110⟩,(R u6 Z1914 6),Z2703⟩,⟨⟨Z481,Z3817,Z481,Z481⟩,⟨Z1379,Z4125,Z1379,Z1379⟩,(R (R Z2194 u41 41) u59 59),Z2892⟩,⟨⟨(R u7 Z694 7),Z3929,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1530 u90 90),Z2335,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z913,Z3997,Z913,Z913⟩,(R u65 Z1670 65),Z2460,Z3382⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3651,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1152 71),Z4077,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1965 7),Z2779⟩,⟨⟨Z522,Z3861,Z522,Z522⟩,⟨Z1395,(R Z4141 u115 115),Z1395,Z1395⟩,Z2231,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z745,(R Z3947 u90 90),Z745,Z745⟩,Z1555,Z2377,Z3277⟩,⟨⟨Z974,Z4013,Z974,Z974⟩,Z1746,(R Z2564 u49 49),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1025 u5 5),Z4033,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1820,Z2651⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1207,Z4097,Z1207,Z1207⟩,Z2022,Z2814⟩,⟨⟨Z577,Z3899,Z577,Z577⟩,⟨(R (R Z1453 u25 25) u61 61),Z4161,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2259,(R Z3104 u122 122)⟩,⟨⟨Z790,(R Z3968 u115 115),Z790,Z790⟩,Z1599,Z2412,Z3307⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3575,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1071 6),(R Z4049 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,Z2686⟩,⟨⟨Z434,Z3778,Z434,Z434⟩,⟨Z1354,Z4113,Z1354,Z1354⟩,(R u58 Z2136 58),Z2862⟩,⟨⟨(R u6 Z648 6),Z3917,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1497,(R (R Z2297 u41 41) u61 61),(R u125 Z3188 125)⟩,⟨⟨Z878,(R Z3984 u90 90),Z878,Z878⟩,Z1629,Z2434,Z3333⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3616,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u7 Z1120 7),Z4065,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1925 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z493,Z3828,Z493,Z493⟩,⟨Z1383,Z4129,Z1383,Z1383⟩,(R (R Z2217 u105 105) u123 123),Z2901⟩,⟨⟨Z709,Z3933,Z709,Z709⟩,Z1536,Z2356,Z3264⟩,⟨⟨Z924,Z4001,Z924,Z924⟩,Z1693,Z2466,Z3388⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3656,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1163,Z4081,Z1163,Z1163⟩,(R u7 Z1973 7),Z2785⟩,⟨⟨Z533,Z3868,Z533,Z533⟩,⟨Z1409,Z4145,Z1409,Z1409⟩,Z2235,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z752,Z3952,Z752,Z752⟩,Z1567,Z2385,Z3281⟩,⟨⟨Z984,Z4017,Z984,Z984⟩,Z1754,(R (R Z2588 u113 113) u122 122),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,Z1825,Z2655⟩,⟨⟨Z368,Z3737,Z368,Z368⟩,⟨Z1214,Z4101,Z1214,Z1214⟩,Z2033,Z2819⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,⟨Z1481,Z4165,Z1481,Z1481⟩,Z2263,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3972,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1608,Z2416,Z3314⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3589,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1093 70),(R Z4053 u90 90),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1874 u5 5),Z2690⟩,⟨⟨Z460,Z3789,Z460,Z460⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4117 u115 115),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R (R Z2164 u105 105) u122 122),Z2878⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1510,(R u125 Z2316 125),(R Z3210 u122 122)⟩,⟨⟨(R Z897 u90 90),Z3989,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1635,Z2439,Z3341⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1129 7),Z4069,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1946 70),Z2754⟩,⟨⟨Z504,Z3832,Z504,Z504⟩,⟨Z1387,Z4133,Z1387,Z1387⟩,(R (R Z2222 u105 105) u123 123),Z2908⟩,⟨⟨(R u71 Z721 71),Z3937,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1541,Z2362,Z3269⟩,⟨⟨(R Z947 u115 115),Z4005,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1730,Z2476,Z3422⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3670,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1174,Z4085,Z1174,Z1174⟩,(R u71 Z1988 71),Z2792⟩,⟨⟨Z551,Z3876,Z551,Z551⟩,⟨Z1419,Z4149,Z1419,Z1419⟩,Z2240,(R u58 Z3064 58)⟩,⟨⟨Z761,Z3956,Z761,Z761⟩,Z1578,Z2389,Z3291⟩,⟨⟨Z992,Z4021,Z992,Z992⟩,Z1763,(R Z2593 u122 122),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1002,(R Z4026 u115 115),Z1002,Z1002⟩,Z1783,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1187,Z4090,Z1187,Z1187⟩,(R u71 Z2002 71),Z2803⟩,⟨⟨Z556,Z3882,Z556,Z556⟩,⟨Z1428,(R Z4154 u115 115),Z1428,Z1428⟩,Z2251,Z3096⟩,⟨⟨Z777,Z3961,Z777,Z777⟩,Z1584,Z2395,Z3297⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3563,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1053 u69 69),(R Z4042 u115 115),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1837,Z2660⟩,⟨⟨(R u65 Z399 65),Z3759,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1328,Z4106,Z1328,Z1328⟩,Z2054,Z2836⟩,⟨⟨(R Z602 u5 5),Z3910,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1486,Z2268,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z845,Z3977,Z845,Z845⟩,Z1616,Z2425,Z3320⟩⟩,⟨⟨⟨Z188,Z3598,Z188,Z188⟩,⟨(R u70 Z1102 70),(R Z4058 u90 90),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1905,(R Z2696 u115 115)⟩,⟨⟨Z477,Z3805,Z477,Z477⟩,⟨Z1376,Z4122,Z1376,Z1376⟩,Z2170,Z2885⟩,⟨⟨(R u70 Z679 70),Z3926,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1523,Z2331,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z905,Z3994,Z905,Z905⟩,(R u1 Z1644 1),Z2456,Z3376⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3642,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1146 71),Z4074,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1952,Z2764⟩,⟨⟨Z516,Z3854,Z516,Z516⟩,⟨Z1392,Z4138,Z1392,Z1392⟩,Z2228,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u71 Z730 71),Z3944,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,Z2371,Z3274⟩,⟨⟨Z958,Z4010,Z958,Z958⟩,Z1742,Z2486,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1013,Z4030,Z1013,Z1013⟩,(R Z1798 u115 115),Z2648⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3718,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1200,Z4094,Z1200,Z1200⟩,Z2011,Z2811⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R Z1449 u25 25),Z4158,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2256,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z786,Z3965,Z786,Z786⟩,Z1589,Z2401,Z3304⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3569,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1063 6),Z4046,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1849,Z2666⟩,⟨⟨Z424,Z3763,Z424,Z424⟩,⟨(R (R Z1345 u25 25) u59 59),Z4110,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2062,(R Z2857 u115 115)⟩,⟨⟨Z633,Z3914,Z633,Z633⟩,Z1493,Z2278,(R u58 Z3177 58)⟩,⟨⟨Z860,Z3981,Z860,Z860⟩,Z1624,Z2431,Z3327⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3613,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1113 7),(R Z4062 u90 90),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1915 6),Z2710⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨Z1380,(R Z4126 u115 115),Z1380,Z1380⟩,(R Z2195 u59 59),Z2896⟩,⟨⟨(R u7 Z697 7),Z3930,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1532 u90 90),Z2336,(R u125 Z3240 125)⟩,⟨⟨Z916,Z3998,Z916,Z916⟩,(R u65 Z1673 65),Z2461,Z3384⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3652,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1153 71),Z4078,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1967 7),Z2780⟩,⟨⟨Z526,Z3862,Z526,Z526⟩,⟨Z1406,Z4142,Z1406,Z1406⟩,Z2232,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z746,(R Z3948 u90 90),Z746,Z746⟩,Z1561,Z2379,Z3278⟩,⟨⟨Z975,Z4014,Z975,Z975⟩,Z1749,Z2579,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),Z4034,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1821,Z2652⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3724,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1210,Z4098,Z1210,Z1210⟩,Z2023,Z2815⟩,⟨⟨Z578,Z3900,Z578,Z578⟩,⟨(R (R Z1454 u25 25) u61 61),Z4162,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2260,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z792,Z3969,Z792,Z792⟩,Z1601,Z2413,Z3308⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3577,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1073 6),(R Z4050 u90 90),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1860,Z2687⟩,⟨⟨Z437,Z3784,Z437,Z437⟩,⟨Z1356,Z4114,Z1356,Z1356⟩,(R Z2139 u41 41),Z2866⟩,⟨⟨Z656,Z3918,Z656,Z656⟩,Z1505,(R (R Z2299 u41 41) u61 61),(R u125 Z3193 125)⟩,⟨⟨Z884,Z3985,Z884,Z884⟩,Z1630,Z2435,Z3335⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3617,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1122 7),Z4066,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1938 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z495,Z3829,Z495,Z495⟩,⟨Z1384,Z4130,Z1384,Z1384⟩,(R (R Z2219 u105 105) u123 123),Z2904⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1537,Z2358,Z3266⟩,⟨⟨Z926,Z4002,Z926,Z926⟩,Z1718,Z2467,Z3390⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3658,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1168,Z4082,Z1168,Z1168⟩,(R u7 Z1976 7),Z2786⟩,⟨⟨Z534,Z3873,Z534,Z534⟩,⟨Z1410,Z4146,Z1410,Z1410⟩,Z2236,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z755,Z3953,Z755,Z755⟩,Z1571,Z2386,Z3282⟩,⟨⟨Z987,Z4018,Z987,Z987⟩,Z1757,(R (R Z2589 u113 113) u122 122),Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z1037,Z4038,Z1037,Z1037⟩,Z1826,Z2656⟩,⟨⟨(R u1 Z370 1),Z3739,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u58 Z1289 58),Z4102,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z2034,Z2820⟩,⟨⟨Z593,Z3906,Z593,Z593⟩,⟨Z1482,Z4166,Z1482,Z1482⟩,Z2264,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u65 Z821 65),Z3973,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1609,Z2418,Z3315⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3591,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1095 70),(R Z4054 u90 90),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1875 u5 5),Z2691⟩,⟨⟨(R Z468 u90 90),Z3791,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4118,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R (R Z2166 u105 105) u122 122),Z2880⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1511,(R u125 Z2318 125),Z3211⟩,⟨⟨Z898,Z3990,Z898,Z898⟩,Z1636,Z2445,Z3351⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3632,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1130 7),Z4070,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1947 70),Z2755⟩,⟨⟨Z506,Z3843,Z506,Z506⟩,⟨Z1388,(R Z4134 u115 115),Z1388,Z1388⟩,Z2223,Z2909⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1543,Z2366,Z3270⟩,⟨⟨(R Z949 u115 115),Z4006,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1731,Z2482,Z3424⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3684,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1176,Z4086,Z1176,Z1176⟩,(R u71 Z1991 71),Z2793⟩,⟨⟨Z552,Z3877,Z552,Z552⟩,⟨Z1420,Z4150,Z1420,Z1420⟩,Z2241,(R u58 Z3066 58)⟩,⟨⟨Z763,Z3957,Z763,Z763⟩,Z1579,Z2390,Z3293⟩,⟨⟨Z994,Z4022,Z994,Z994⟩,Z1768,Z2601,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1003,Z4027,Z1003,Z1003⟩,(R Z1795 u115 115),(R Z2619 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1191,Z4091,Z1191,Z1191⟩,(R u71 Z2003 71),Z2806⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,⟨Z1431,(R Z4155 u115 115),Z1431,Z1431⟩,Z2252,Z3097⟩,⟨⟨Z778,Z3962,Z778,Z778⟩,Z1585,Z2396,Z3301⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3564,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1054 u69 69),Z4043,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1839,Z2663⟩,⟨⟨(R u65 Z405 65),Z3760,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1330,(R Z4107 u115 115),Z1330,Z1330⟩,Z2059,(R Z2853 u115 115)⟩,⟨⟨Z613,Z3911,Z613,Z613⟩,Z1487,Z2269,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z847,Z3978,Z847,Z847⟩,Z1619,Z2427,Z3321⟩⟩,⟨⟨⟨Z189,Z3603,Z189,Z189⟩,⟨(R u70 Z1103 70),(R Z4059 u90 90),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1909 6),(R Z2698 u115 115)⟩,⟨⟨Z478,Z3806,Z478,Z478⟩,⟨Z1377,Z4123,Z1377,Z1377⟩,(R (R Z2191 u41 41) u59 59),Z2888⟩,⟨⟨(R u7 Z688 7),(R Z3927 u115 115),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1528 u90 90),Z2332,(R Z3235 u61 61)⟩,⟨⟨Z907,Z3995,Z907,Z907⟩,(R u1 Z1647 1),Z2458,Z3378⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3645,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1148 71),Z4075,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1958,Z2765⟩,⟨⟨Z519,Z3858,Z519,Z519⟩,⟨Z1393,Z4139,Z1393,Z1393⟩,Z2229,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u71 Z732 71),Z3945,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1552,Z2372,Z3275⟩,⟨⟨Z972,Z4011,Z972,Z972⟩,Z1743,Z2487,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,Z4031,Z1019,Z1019⟩,Z1799,Z2649⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3719,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1202,Z4095,Z1202,Z1202⟩,Z2016,Z2812⟩,⟨⟨Z567,Z3895,Z567,Z567⟩,⟨(R (R Z1450 u25 25) u61 61),Z4159,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2257,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z787,Z3966,Z787,Z787⟩,Z1590,Z2409,Z3305⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3572,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1067 6),Z4047,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1850,Z2684⟩,⟨⟨Z428,Z3764,Z428,Z428⟩,⟨(R (R Z1346 u25 25) u59 59),Z4111,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2063,(R Z2858 u115 115)⟩,⟨⟨(R u6 Z635 6),Z3915,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1494,Z2285,(R Z3182 u61 61)⟩,⟨⟨Z868,Z3982,Z868,Z868⟩,Z1625,Z2432,Z3328⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3614,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1116 7),Z4063,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1920 6),Z2716⟩,⟨⟨Z487,Z3826,Z487,Z487⟩,⟨Z1381,Z4127,Z1381,Z1381⟩,(R (R Z2196 u41 41) u59 59),Z2897⟩,⟨⟨(R u7 Z703 7),Z3931,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,Z2340,Z3247⟩,⟨⟨Z919,Z3999,Z919,Z919⟩,(R u65 Z1679 65),Z2464,Z3385⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3653,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1155 71),Z4079,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1968 7),Z2781⟩,⟨⟨Z527,Z3863,Z527,Z527⟩,⟨Z1407,Z4143,Z1407,Z1407⟩,Z2233,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z749,Z3949,Z749,Z749⟩,Z1565,Z2382,Z3279⟩,⟨⟨Z976,Z4015,Z976,Z976⟩,Z1751,Z2583,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,Z4035,Z1031,Z1031⟩,Z1823,Z2653⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3733,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1212,Z4099,Z1212,Z1212⟩,Z2025,Z2817⟩,⟨⟨Z579,Z3903,Z579,Z579⟩,⟨(R u125 Z1463 125),Z4163,(R u125 Z1463 125),(R u125 Z1463 125)⟩,Z2261,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u1 Z795 1),Z3970,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1603,Z2414,Z3309⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3578,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1089 70),(R Z4051 u90 90),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,Z2688⟩,⟨⟨Z451,Z3786,Z451,Z451⟩,⟨Z1365,Z4115,Z1365,Z1365⟩,Z2154,Z2871⟩,⟨⟨(R u70 Z664 70),Z3919,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1507,(R (R Z2302 u41 41) u61 61),(R u125 Z3194 125)⟩,⟨⟨(R Z892 u90 90),Z3986,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1633,Z2436,Z3337⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3618,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1124 7),Z4067,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1940 70),(R Z2749 u113 113)⟩,⟨⟨Z500,Z3830,Z500,Z500⟩,⟨Z1385,Z4131,Z1385,Z1385⟩,(R (R Z2220 u105 105) u123 123),Z2906⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,Z2360,Z3267⟩,⟨⟨Z929,(R Z4003 u115 115),Z929,Z929⟩,Z1721,Z2469,Z3401⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3660,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1170,Z4083,Z1170,Z1170⟩,(R u7 Z1978 7),Z2790⟩,⟨⟨Z537,Z3874,Z537,Z537⟩,⟨Z1411,(R Z4147 u115 115),Z1411,Z1411⟩,Z2238,(R u58 Z2972 58)⟩,⟨⟨Z758,Z3954,Z758,Z758⟩,Z1572,Z2387,Z3283⟩,⟨⟨Z988,Z4019,Z988,Z988⟩,Z1758,(R (R Z2591 u113 113) u122 122),Z3462⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3545,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1041,Z4039,Z1041,Z1041⟩,Z1828,Z2657⟩,⟨⟨(R u1 Z379 1),Z3741,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1290 u25 25),Z4103,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2045,Z2821⟩,⟨⟨Z596,(R Z3907 u90 90),Z596,Z596⟩,⟨Z1483,Z4167,Z1483,Z1483⟩,Z2265,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u65 Z824 65),Z3974,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1610,Z2419,Z3317⟩⟩,⟨⟨⟨Z161,Z3593,Z161,Z161⟩,⟨(R u70 Z1097 70),(R Z4055 u90 90),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1880,Z2692⟩,⟨⟨(R Z472 u90 90),Z3792,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R Z1373 u123 123),Z4119,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R (R Z2167 u105 105) u122 122),Z2881⟩,⟨⟨(R u70 Z674 70),Z3923,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,(R Z2324 u105 105),Z3220⟩,⟨⟨Z900,Z3991,Z900,Z900⟩,Z1637,Z2446,Z3372⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3633,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1139 71),(R Z4071 u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1949 70),Z2756⟩,⟨⟨Z507,Z3847,Z507,Z507⟩,⟨Z1389,Z4135,Z1389,Z1389⟩,Z2224,Z2910⟩,⟨⟨(R u71 Z726 71),Z3940,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1544,Z2367,Z3271⟩,⟨⟨(R Z950 u115 115),Z4007,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1733,Z2483,Z3425⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3686,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1178,Z4087,Z1178,Z1178⟩,(R u71 Z1993 71),Z2794⟩,⟨⟨Z553,Z3879,Z553,Z553⟩,⟨Z1421,Z4151,Z1421,Z1421⟩,Z2242,(R u58 Z3067 58)⟩,⟨⟨Z771,Z3958,Z771,Z771⟩,Z1581,Z2392,Z3294⟩,⟨⟨Z998,Z4023,Z998,Z998⟩,Z1772,Z2613,Z3479⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223158 ok2223158)
