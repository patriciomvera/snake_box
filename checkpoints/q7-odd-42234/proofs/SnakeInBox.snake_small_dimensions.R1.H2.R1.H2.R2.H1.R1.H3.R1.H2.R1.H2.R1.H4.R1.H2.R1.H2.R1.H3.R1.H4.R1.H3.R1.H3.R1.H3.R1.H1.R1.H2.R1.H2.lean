import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s1529858 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483354682) (lf 286725) (lf 286725)) (lf 1433647) (lf 123709085573321) (lf 8658034777)) (node (node (lf 1319057) (lf 10201251864) (lf 1319057) (lf 1319057)) (lf 66524816023607) (lf 1826911) (lf 3187075)) (node (node (lf 4228128799) (lf 109964048269376) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 57731273498665) (lf 3440961)) (node (node (lf 56628540203047) (lf 139654620758136) (lf 56628540203047) (lf 56628540203047)) (lf 56629748359235) (lf 62129856929895) (lf 3375485))) (node (node (node (lf 188423) (lf 15704580202) (lf 188423) (lf 188423)) (lf 12819226791) (lf 1613973) (lf 2089087)) (node (node (lf 30238247673875) (lf 11275026472) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297269) (lf 106390194929471084095537232) (lf 3162383)) (node (node (lf 53330676293663) (lf 128656283091016) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 128108608659657) (lf 3342667)) (node (lf 22542605918217) (lf 99135754527527676485861384) (lf 132507192058031) (lf 139269))) (node (node (node (lf 368669) (lf 12215001142) (lf 368669) (lf 368669)) (lf 8855234388183685070992) (lf 53332287348761) (lf 70927023841377)) (node (node (lf 84628054144109948558278664) (lf 125356405981236) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 9150449853405433594024) (lf 9445746397715736690848) (lf 3522841)) (node (node (lf 2617548835) (lf 15435874394) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 9150666052579047833768) (lf 3514795)) (node (lf 8560118005452542083208) (lf 1679437) (lf 62129856946281) (lf 13422362629))) (node (node (node (lf 1302673) (lf 15704342545) (lf 1302673) (lf 1302673)) (lf 1396146674501730326) (lf 136903761928345) (lf 70926620958785)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 61029808136231) (lf 3391797)) (node (node (lf 99517413499043) (lf 136354743648356) (lf 99517413499043) (lf 99517413499043)) (lf 7121298999747529801888) (lf 68727060930661) (lf 3408241)) (node (lf 1417261) (lf 14027448519) (lf 132507057856721) (lf 16644087928)))) (node (node (node (node (lf 10872733828) (lf 13422878792) (lf 10872733828) (lf 10872733828)) (lf 7449485359) (lf 132506252353741) (lf 141303956185305)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 35737953542185) (lf 69825498701903) (lf 3350935)) (node (node (lf 10805829783) (lf 125357211287616) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 66527500755017) (lf 3547567)) (node (lf 100617059377319) (lf 56630687883331) (lf 69826572574823) (lf 3506557))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (lf 62125695688745) (lf 120960776175764) (lf 14093889002892771967038)) (node (node (lf 47832447000599) (lf 128654135607336) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 106390194929469984315408416) (lf 3326223)) (node (node (lf 87046201075363972919820304) (lf 139651399532616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117039) (lf 136904835915977) (lf 3408215)) (node (lf 57727649128485) (lf 8560262142083443769540) (lf 131407411994831) (lf 10200743941))) (node (node (node (lf 1679505) (lf 13422362641) (lf 1679505) (lf 1679505)) (lf 11363464596172608667668) (lf 66526963769417) (lf 70927023808577)) (node (node (lf 84628054252200188107194376) (lf 136351522422836) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1414164371881812010) (lf 6778560549) (lf 3178789)) (node (node (lf 11208532131) (lf 1015898) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268019740704) (lf 7449960491) (lf 3359079)) (node (lf 58827831877675) (lf 6241755205) (lf 62129856716849) (lf 1089626))) (node (node (node (lf 1433735) (lf 16643981329) (lf 1433735) (lf 1433735)) (lf 104465954168998) (lf 6241869851) (lf 141304358969537)) (node (node (lf 10537361557) (lf 105565599039546) (lf 10537361557) (lf 10537361557)) (lf 68723839311917) (lf 13208364209916567142438) (lf 3424567)) (node (node (lf 125906229469349) (lf 131956831289446) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 132507057873125) (lf 3506545)) (node (lf 4094009381) (lf 16040714439) (lf 8892402629997261095088) (lf 17046741118)))) (node (node (node (node (lf 303109) (lf 1106010) (lf 303109) (lf 303109)) (lf 7449600047) (lf 8855446076609906966672) (lf 140754200363224)) (node (node (lf 10182836931262867980292) (lf 10201563160) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 66524279119913) (lf 69825364451359) (lf 3514795)) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (lf 69823350956063) (lf 62129454227497) (lf 3375433)) (node (lf 127005875298467) (lf 113263121064070) (lf 69826572574767) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 17046757502) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446957) (lf 12617996333166656798742) (lf 140754603065566)) (node (node (lf 86871620378758) (lf 139649252048936) (lf 86871620378758) (lf 86871620378758)) (lf 136902151184565) (lf 141302345474257) (lf 3178773)) (node (node (lf 123705863938201) (lf 15435874390) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866551) (lf 132506789388457) (lf 3539287)) (node (lf 89464347826474012186542088) (lf 8560262142083443769480) (lf 140203773452463) (lf 12080021509))) (node (node (node (lf 1417373) (lf 737297) (lf 1417373) (lf 1417373)) (lf 103366442524836) (lf 15101272265) (lf 70926889590897)) (node (node (lf 7969822186296669536392) (lf 105565330604086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637226) (lf 128108474179749) (lf 3375401)) (node (node (lf 1351717) (lf 128657893703776) (lf 1351717) (lf 1351717)) (lf 106115691389089) (lf 130857723322538) (lf 3506535)) (node (lf 129204227498147) (lf 15906480325) (lf 111225344864161882050265136) (lf 15301910628))) (node (node (node (lf 1695919) (lf 17046683665) (lf 1695919) (lf 1695919)) (lf 104465886920854) (lf 53332555817037) (lf 141303956250849)) (node (node (lf 12684894365) (lf 123157785346106) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 130857454854310) (lf 3391803)) (node (node (lf 8412526040113556504708) (lf 131957099724906) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505183301) (lf 130307900350637) (lf 3408249)) (node (lf 15906218155) (lf 53331750412361) (lf 1024121) (lf 10200743943)))) (node (node (node (node (lf 1351813) (lf 15301927012) (lf 1351813) (lf 1351813)) (lf 16040468655) (lf 1777861) (lf 1153058409375531192)) (node (node (lf 12147957909) (lf 102265856147496) (lf 12147957909) (lf 12147957909)) (lf 66524279021593) (lf 123160269275294) (lf 3195149)) (node (node (lf 14966841503) (lf 13422510152) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 62129453998121) (lf 3490121)) (node (lf 8486322021408760414342) (lf 99135754527527676485877828) (lf 132507192090855) (lf 57349))) (node (node (node (lf 7379454313395251101828) (lf 11275477032) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030833321) (lf 1540282755446259734) (lf 140203706269886)) (node (node (lf 31338296188951) (lf 109963242962996) (lf 31338296188951) (lf 31338296188951)) (lf 136902151184553) (lf 9445746397716005191888) (lf 3408153)) (node (node (lf 8264866511433774596240) (lf 1015894) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833759) (lf 136905372803273) (lf 3408225)) (node (lf 128104447385737) (lf 7181393987) (lf 9372026984762365821102) (lf 12482723845))) (node (node (node (lf 253969) (lf 15301640209) (lf 253969) (lf 253969)) (lf 846777897163456660) (lf 14564270233) (lf 70926889525313)) (node (node (lf 50031738724379) (lf 123157516910646) (lf 50031738724379) (lf 50031738724379)) (lf 104466155389082) (lf 127558718357668) (lf 3506473)) (node (node (lf 55528894308389) (lf 139653010145376) (lf 55528894308389) (lf 55528894308389)) (lf 141300197728441) (lf 62129722712165) (lf 3441003)) (node (lf 129205167022243) (lf 647239) (lf 132507192107241) (lf 15704563818))) (node (node (node (lf 270353) (lf 100065759117336) (lf 270353) (lf 270353)) (lf 31339772813337) (lf 68725987057693) (lf 1157564758855909568)) (node (node (lf 14832607389) (lf 131953878499386) (lf 14832607389) (lf 14832607389)) (lf 864795044787683500) (lf 1908841) (lf 3277119)) (node (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (lf 15369609413) (lf 1080994218402152620) (lf 3506553)) (node (lf 12684992677) (lf 62128917192777) (lf 1024053) (lf 12080021511))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885426183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719403) (lf 132506252353743) (lf 8658034745)) (node (node (lf 1450129) (lf 10201284632) (lf 1450129) (lf 1450129)) (lf 31339772715033) (lf 53332690034775) (lf 3195139)) (node (node (lf 4228112407) (lf 12885606464) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 66528037642343) (lf 3473729)) (node (node (lf 88859811120685952352403462) (lf 17046683772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 47834058006599) (lf 69826572574827) (lf 3391869))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (lf 16040452263) (lf 14832836757) (lf 1720445434923434078)) (node (node (lf 47830433718291) (lf 123156577386536) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719529) (lf 106390194929471084095537184) (lf 3211535)) (node (node (lf 35736342732825) (lf 131954818023496) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372719) (lf 128108608659625) (lf 3178833)) (node (lf 26940786663433) (lf 119310502125765) (lf 140203907735759) (lf 1187845))) (node (node (node (lf 9887797121271134814212) (lf 12482723857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8855301943827497320592) (lf 66526426882121) (lf 70927023841345)) (node (node (lf 84628054252200188107210772) (lf 126455917625396) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405433495704) (lf 9445746396616225063072) (lf 3440927)) (node (node (lf 2885984291) (lf 15704342618) (lf 2885984291) (lf 2885984291)) (lf 35738356162593) (lf 1925227) (lf 3539297)) (node (lf 8560118009301034123400) (lf 663629) (lf 70926084202605) (lf 13422862408))) (node (node (node (lf 1433745) (lf 15704662122) (lf 1433745) (lf 1433745)) (lf 11437260579666835849238) (lf 1117015867454455960) (lf 70926084087873)) (node (node (lf 2214830101) (lf 136351656640566) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 1612349146718330950) (lf 3424565)) (node (node (lf 125905692565667) (lf 15301836900) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545776) (lf 62129722662989) (lf 3441009)) (node (lf 3288703013) (lf 14966989007) (lf 141303419347153) (lf 1015813)))) (node (node (node (node (lf 1089541) (lf 704519) (lf 1089541) (lf 1089541)) (lf 4228243499) (lf 132506252353737) (lf 141303956185273)) (node (node (lf 1234000593027235859) (lf 128653061865496) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737953542169) (lf 52232909938767) (lf 3416479)) (node (node (lf 12819112095) (lf 126456722931776) (lf 12819112095) (lf 12819112095)) (lf 35738356211759) (lf 66527500754985) (lf 3178821)) (node (lf 127005875314855) (lf 56630687948871) (lf 62129856897103) (lf 3359103))) (node (node (node (lf 1368199) (lf 1015815) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 52232775720983) (lf 141304358887615)) (node (node (lf 47832446984211) (lf 131952670539816) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297241) (lf 141302345490653) (lf 3358995)) (node (node (lf 106113677910169) (lf 737366) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117023) (lf 136904835915945) (lf 3424599)) (node (lf 89462576903014139050622984) (lf 7969930299079227113608) (lf 140203773485263) (lf 10201636888))) (node (node (node (lf 1286277) (lf 13422960712) (lf 1286277) (lf 1286277)) (lf 103916265447589) (lf 53332287234073) (lf 70927023743073)) (node (node (lf 101715094446217) (lf 12080611380) (lf 101715094446217) (lf 101715094446217)) (lf 1414164371881811994) (lf 13134568226422339960868) (lf 3195173)) (node (node (lf 11476967587) (lf 17046683738) (lf 11476967587) (lf 11476967587)) (lf 96718788228420168508112928) (lf 1630363545496281130) (lf 3408231)) (node (lf 58827831894059) (lf 14027432133) (lf 62129722499121) (lf 15033171973))) (node (node (node (lf 1695879) (lf 16644186232) (lf 1695879) (lf 1695879)) (lf 104465954168982) (lf 6376087579) (lf 141304358904033)) (node (node (lf 12684861595) (lf 109963645616186) (lf 12684861595) (lf 12684861595)) (lf 68723839311901) (lf 1612349146650951718) (lf 3473719)) (node (node (lf 125906229502117) (lf 136354877866086) (lf 125906229502117) (lf 125906229502117)) (lf 565315) (lf 132507057873101) (lf 3539313)) (node (lf 7315234853) (lf 16040845519) (lf 9445818464107209818288) (lf 1187847)))) (node (node (node (node (lf 565253) (lf 15033171975) (lf 565253) (lf 565253)) (lf 91277957943850287122169894) (lf 8855446076609906933904) (lf 140754200363192)) (node (node (lf 10182836931263069331460) (lf 139648178307096) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 35737953443865) (lf 69825364418639) (lf 3547567)) (node (node (lf 14966579355) (lf 12885917760) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 57731139051561) (lf 3408201)) (node (lf 127005875364007) (lf 126457260597382) (lf 69826438324327) (lf 3473791))) (node (node (node (lf 110512261243017) (lf 10200743953) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 1540282755513507862) (lf 140754603065534)) (node (node (lf 100065759912070) (lf 100067638165556) (lf 100065759912070) (lf 100065759912070)) (lf 101716973658265) (lf 141302345474209) (lf 3195157)) (node (node (lf 123708011454621) (lf 15704342614) (lf 123708011454621) (lf 123708011454621)) (lf 140200551866543) (lf 136904835899593) (lf 3391835)) (node (lf 89464347826477860678582280) (lf 8560262142083443753096) (lf 9372026984762366017742) (lf 12080685108))) (node (node (node (lf 1679517) (lf 1187930) (lf 1679517) (lf 1679517)) (lf 103366442524820) (lf 16711950553) (lf 70926889590881)) (node (node (lf 7969822190145161576584) (lf 109963377180726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637210) (lf 130307497435301) (lf 3408169)) (node (node (lf 29139809902627) (lf 131956428636256) (lf 29139809902627) (lf 29139809902627)) (lf 141300197744825) (lf 15839617194) (lf 3539303)) (node (lf 129205167038635) (lf 15906611405) (lf 111225898279995991998988336) (lf 15435874309))) (node (node (node (lf 927837191354318982) (lf 17046839422) (lf 927837191354318982) (lf 927837191354318982)) (lf 1515577) (lf 68725987057755) (lf 141303956250817)) (node (node (lf 14832378013) (lf 125356808634426) (lf 14832378013) (lf 14832378013)) (lf 103916399665309) (lf 127558852591782) (lf 3440955)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 11953940561512599404548) (lf 132507057823949) (lf 3424633)) (node (lf 11879686309) (lf 62128917192783) (lf 991333) (lf 10201653272)))) (node (node (node (node (lf 1613957) (lf 15435874311) (lf 1613957) (lf 1613957)) (lf 11745452199) (lf 1777813) (lf 8658067565)) (node (node (lf 12147990677) (lf 105564391079976) (lf 12147990677) (lf 12147990677)) (lf 106115288719541) (lf 139652943691934) (lf 3244301)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 66527500509225) (lf 3539273)) (node (lf 8486322024707362447494) (lf 99135164195684672269221896) (lf 140203907735787) (lf 1105925))) (node (node (node (lf 237585) (lf 12080021521) (lf 237585) (lf 237585)) (lf 132504104607917) (lf 1777753) (lf 2105473)) (node (node (lf 48930482233367) (lf 12080300084) (lf 48930482233367) (lf 48930482233367)) (lf 136902151184537) (lf 8302034753247350751392) (lf 3424537)) (node (node (lf 8265006124671624773776) (lf 17046683734) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084410014100092207262) (lf 136905372803241) (lf 3440993)) (node (lf 6789194545579406164104) (lf 1486237360290627650) (lf 9372026984762097385646) (lf 12483338298))) (node (node (node (lf 385041) (lf 15302008932) (lf 385041) (lf 385041)) (lf 1499191) (lf 16711884953) (lf 70926889394241)) (node (node (lf 50031738740763) (lf 125356540198966) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 129757741613220) (lf 3522857)) (node (node (lf 88255274414894044026257412) (lf 126459138850916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 141300197728433) (lf 68727060930667) (lf 3285391)) (node (lf 837765199746654370) (lf 778319) (lf 141303419363565) (lf 16107044869))) (node (node (node (lf 401425) (lf 102264782405656) (lf 401425) (lf 401425)) (lf 66524279136309) (lf 15101305037) (lf 1157564758318907584)) (node (node (lf 8117414157133615939732) (lf 136351925076026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864795044787683484) (lf 62129454243941) (lf 3350935)) (node (node (lf 56628003282983) (lf 16107143280) (lf 56628003282983) (lf 56628003282983)) (lf 1026932878649892996) (lf 1080994218401956012) (lf 3539321)) (node (lf 15906218149) (lf 101553310987325458780586000) (lf 827445) (lf 12080701492))))) (node (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 123709085556937) (lf 8121032761)) (node (node (lf 1712273) (lf 123155503644696) (lf 1712273) (lf 1712273)) (lf 66524279136297) (lf 69825498701915) (lf 3219847)) (node (node (lf 6375858207) (lf 12885639232) (lf 6375858207) (lf 6375858207)) (lf 35738356244527) (lf 62129454243913) (lf 3506497)) (node (lf 100616656707747) (lf 56630151028807) (lf 62129856929871) (lf 3416479))) (node (node (node (lf 581639) (lf 16107233392) (lf 581639) (lf 581639)) (lf 16040583343) (lf 14564237461) (lf 1720445434923434046)) (node (node (lf 30238650343447) (lf 125355600674856) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719513) (lf 106390194929471084095471648) (lf 3244303)) (node (node (lf 53328528777241) (lf 136352864600136) (lf 53328528777241) (lf 53328528777241)) (lf 106115691372703) (lf 136905372803303) (lf 3342673)) (node (lf 57727649128487) (lf 119310502109321) (lf 140203907735727) (lf 1089553))) (node (node (node (lf 1286289) (lf 12885426193) (lf 1286289) (lf 1286289)) (lf 1482805) (lf 48934106505241) (lf 70927023808625)) (node (node (lf 84628054252196339615170568) (lf 128654940913716) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1531963) (lf 1876069) (lf 3178785)) (node (node (lf 2886000675) (lf 16107044954) (lf 2886000675) (lf 2886000675)) (lf 96718788228421268288241712) (lf 7449976939) (lf 3375461)) (node (lf 8560118009301034107016) (lf 630853) (lf 62129856946225) (lf 704517))) (node (node (node (lf 1695889) (lf 16107044881) (lf 1695889) (lf 1695889)) (lf 101717107859607) (lf 6376104027) (lf 141304358969585)) (node (node (lf 6241394717) (lf 12214829110) (lf 6241394717) (lf 6241394717)) (lf 68723570860061) (lf 1612349146718330918) (lf 3359031)) (node (node (lf 125906229436579) (lf 139653278580836) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933327044768) (lf 62129722662957) (lf 3457393)) (node (lf 4094042157) (lf 16040730831) (lf 9445818464107210014928) (lf 1089660)))) (node (node (node (node (lf 73733) (lf 1106006) (lf 73733) (lf 73733)) (lf 4228243495) (lf 8265082710607389065360) (lf 141303956054201)) (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (lf 66524816023605) (lf 69825364451415) (lf 3449251)) (node (node (lf 14966595743) (lf 128655746220096) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 57731273269289) (lf 3195205)) (node (lf 100617059360931) (lf 98531217821735768159698950) (lf 62129856897071) (lf 3383707))) (node (node (node (lf 1630343) (lf 1106044) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 52232641372183) (lf 141304358756543)) (node (node (lf 47832447049751) (lf 136350717116456) (lf 47832447049751) (lf 47832447049751)) (lf 106115288703145) (lf 123710025179297) (lf 3391763)) (node (node (lf 123708011454623) (lf 15033172054) (lf 123708011454623) (lf 123708011454623)) (lf 105015911309487) (lf 136905372803301) (lf 3473751)) (node (lf 89464347826477860678582308) (lf 8560226109437932765320) (lf 140203773485231) (lf 11274616837))) (node (node (node (lf 1417349) (lf 704529) (lf 1417349) (lf 1417349)) (lf 103916265447573) (lf 66526963769369) (lf 70927023743041)) (node (node (lf 7969714099905612644488) (lf 139650057355316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272302936090) (lf 130307766132933) (lf 3227941)) (node (node (lf 11476983971) (lf 125359358771296) (lf 11476983971) (lf 11476983971)) (lf 106115691421881) (lf 131407546245291) (lf 3424615)) (node (lf 58827831861283) (lf 14832771277) (lf 111225898279995991999184976) (lf 15033475168))) (node (node (node (lf 1433759) (lf 1015825) (lf 1433759) (lf 1433759)) (lf 101167352037526) (lf 1558297154291458074) (lf 141304358904001)) (node (node (lf 14832345243) (lf 12482953274) (lf 14832345243) (lf 14832345243)) (lf 95507501207548606221221916) (lf 131407277777063) (lf 3506487)) (node (node (lf 6641602578041397330052) (lf 15436054630) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 581699) (lf 132507057873069) (lf 3252619)) (node (lf 11611234469) (lf 1071978771065200838) (lf 9445818464106941382832) (lf 1105937)))) (node (node (node (node (lf 1122437) (lf 15033491552) (lf 1122437) (lf 1122437)) (lf 11879702695) (lf 8855446076609772716176) (lf 140754200232120)) (node (node (lf 99516339658901) (lf 98967321215016) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023593) (lf 140202833862863) (lf 3383707)) (node (node (lf 12819095703) (lf 139650862661696) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 66528037642313) (lf 3424585)) (node (lf 6715398561535624495238) (lf 126457663250566) (lf 61030076833839) (lf 3506559))) (node (node (node (lf 6198790635083801870468) (lf 10201735192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91880723694654925561987088) (lf 1540279456911376406) (lf 140754602934462)) (node (node (lf 100066162565254) (lf 102266661453876) (lf 100066162565254) (lf 100066162565254)) (lf 136901614280873) (lf 123709622460577) (lf 3227925)) (node (node (lf 123708011454617) (lf 16107044950) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866527) (lf 136904835899561) (lf 3440987)) (node (lf 89464347826477860678565896) (lf 7181393997) (lf 9372026984762366017710) (lf 12214255621))) (node (node (node (lf 1679533) (lf 15033171985) (lf 1679533) (lf 1679533)) (lf 101167217803412) (lf 15101272217) (lf 70926889590849)) (node (node (lf 7969822190145161560200) (lf 12214517814) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 129757943210180) (lf 3424553)) (node (node (lf 29140078370853) (lf 136354475212896) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744817) (lf 15973834922) (lf 3359083)) (node (lf 102816082649251) (lf 1062970472298815684) (lf 111225898279995991730552880) (lf 15436128358))) (node (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (lf 35737953558581) (lf 53332555816989) (lf 141303956119745)) (node (node (lf 12684861589) (lf 126456320278586) (lf 12684861589) (lf 12684861589)) (lf 106115557138605) (lf 1071984270166769830) (lf 3522875)) (node (node (lf 30239321546787) (lf 15704490090) (lf 30239321546787) (lf 30239321546787)) (lf 13758963909) (lf 132507057823917) (lf 3449251)) (node (lf 12685025453) (lf 53331750395977) (lf 991285) (lf 11274616839)))) (node (node (node (node (lf 1105927) (lf 15436144742) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 1810629) (lf 8389500989)) (node (node (lf 810733705035423876) (lf 109962437656616) (lf 810733705035423876) (lf 810733705035423876)) (lf 101717107974313) (lf 1843297) (lf 3260685)) (node (node (lf 35736342749209) (lf 125357748158536) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405495) (lf 132506789404901) (lf 3162443)) (node (lf 8486322024707295297670) (lf 99135754527523827993837576) (lf 140203907735783) (lf 1089543))) (node (node (node (lf 368657) (lf 12080783412) (lf 368657) (lf 368657)) (lf 132504104607913) (lf 53332287348809) (lf 70927023841401)) (node (node (lf 48932092846103) (lf 12080332852) (lf 48932092846103) (lf 48932092846103)) (lf 136901614182553) (lf 9445746397716005191840) (lf 3473689)) (node (node (lf 8265006124671624741008) (lf 15033172058) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371810785588751483038) (lf 136904835670185) (lf 3473761)) (node (lf 8560118009301034123428) (lf 1486246156383649858) (lf 9372022478413690945710) (lf 12885426181))) (node (node (node (lf 647185) (lf 15435874321) (lf 647185) (lf 647185)) (lf 1396149973103861798) (lf 136904298930377) (lf 70926621089889)) (node (node (lf 50031738707987) (lf 126456051843126) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026805) (lf 1062977070777794724) (lf 3440943)) (node (node (lf 99517145063587) (lf 128658162139236) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728417) (lf 62129722712109) (lf 3342703)) (node (lf 1053937981860438178) (lf 909391) (lf 132507192074449) (lf 16107217008))) (node (node (node (lf 663569) (lf 105563317338136) (lf 663569) (lf 663569)) (lf 35737953558569) (lf 15101304989) (lf 1157561459784024256)) (node (node (lf 1302559) (lf 12483264570) (lf 1302559) (lf 1302559)) (lf 864795044787617948) (lf 66527500755045) (lf 3375425)) (node (node (lf 56628540153895) (lf 139654083887216) (lf 56628540153895) (lf 56628540153895)) (lf 1630279) (lf 1080994217999302828) (lf 3187075)) (node (lf 15906349229) (lf 101553901350691461298487312) (lf 2039929) (lf 12214255623))))) (node (node (node (node (node (lf 1335431) (lf 13422362631) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 132505178579145) (lf 13872528070709319761976)) (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (lf 66524279136281) (lf 69825498701911) (lf 3227907)) (node (node (lf 86441664369572614550798358) (lf 123158187999296) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356244511) (lf 62129454243881) (lf 3522881)) (node (lf 127004935774371) (lf 56630687899719) (lf 62129856929839) (lf 3441021))) (node (node (node (lf 1122439) (lf 16643981319) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 14832672917) (lf 1720445434923302974)) (node (node (lf 47830836387863) (lf 126455112319016) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184567) (lf 106390194929471083827036192) (lf 3260687)) (node (node (lf 53330676293657) (lf 13422788680) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117047) (lf 132506789404841) (lf 3359063)) (node (lf 57728185999399) (lf 128106595131529) (lf 140203773485287) (lf 1187973))) (node (node (node (lf 1417361) (lf 12886089792) (lf 1417361) (lf 1417361)) (lf 3557072917) (lf 66526426882073) (lf 70927023808609)) (node (node (lf 84628054252200188107210760) (lf 131953475846196) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638710399003) (lf 59930162274341) (lf 3391779)) (node (node (lf 1306066984232058915) (lf 16643981402) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 96718788228421268288241696) (lf 7315742763) (lf 3391845)) (node (lf 1400875) (lf 893005) (lf 70926084202545) (lf 1089622))) (node (node (node (lf 1302663) (lf 16107315312) (lf 1302663) (lf 1302663)) (lf 105015642742935) (lf 52233044189211) (lf 141304358969569)) (node (node (lf 10805813403) (lf 139650191573046) (lf 10805813403) (lf 10805813403)) (lf 68723839311925) (lf 1612345848116068390) (lf 3408183)) (node (node (lf 99517413531813) (lf 128658296356966) (lf 99517413531813) (lf 99517413531813)) (lf 9445602263833815416992) (lf 68727060930605) (lf 3482023)) (node (lf 7315267629) (lf 14966972615) (lf 9445818464107210014896) (lf 17046683653)))) (node (node (node (node (lf 172037) (lf 737287) (lf 172037) (lf 172037)) (lf 7449468967) (lf 8855378520966094717072) (lf 136904835801273)) (node (node (lf 29138736029715) (lf 136349643374616) (lf 29138736029715) (lf 29138736029715)) (lf 31339638497305) (lf 52232909938719) (lf 3482023)) (node (node (lf 10671579287) (lf 131954281152576) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 62129454227529) (lf 3162439)) (node (lf 127005338427555) (lf 127007486189767) (lf 69826572574799) (lf 3408255))) (node (node (node (lf 1122313) (lf 17046683655) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 1540282755513507910) (lf 140203773386943)) (node (node (lf 100615985504407) (lf 11275305000) (lf 100615985504407) (lf 100615985504407)) (lf 106115288703129) (lf 141302345490593) (lf 3424531)) (node (node (lf 106113677893785) (lf 15301640278) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309471) (lf 132506789388489) (lf 3490135)) (node (lf 89464347790445215167578120) (lf 8560262138234951729288) (lf 140203773452495) (lf 11275378728))) (node (node (node (lf 1679493) (lf 1187926) (lf 1679493) (lf 1679493)) (lf 101716973625493) (lf 66526426767385) (lf 70927023611969)) (node (node (lf 7969822190145161576596) (lf 102266795671606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105016045559979) (lf 130307766132901) (lf 3227943)) (node (node (lf 93469629776035) (lf 126458870415456) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744829) (lf 15973843179) (lf 3457383)) (node (lf 102815948431523) (lf 15906513101) (lf 111225898279995991999184944) (lf 15301640197))) (node (node (node (lf 1695903) (lf 1187964) (lf 1695903) (lf 1695903)) (lf 855785096552431766) (lf 1810525) (lf 141304358772929)) (node (node (lf 10805813397) (lf 12482986042) (lf 10805813397) (lf 10805813397)) (lf 106115557187765) (lf 130857454854342) (lf 3522871)) (node (node (lf 8412490009117514285188) (lf 139653412798566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1613893) (lf 130307900350669) (lf 3375481)) (node (lf 12684992683) (lf 1712209) (lf 9445818463007429755056) (lf 1187975)))) (node (node (node (node (lf 1220741) (lf 15301640199) (lf 1220741) (lf 1220741)) (lf 12819243183) (lf 1810649) (lf 136904768684216)) (node (node (lf 10537345173) (lf 100066832859176) (lf 10537345173) (lf 10537345173)) (lf 66524816023577) (lf 140202833862815) (lf 3178765)) (node (node (lf 14966579351) (lf 13422477384) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 66528037642281) (lf 3457353)) (node (lf 8486285992611741450374) (lf 1646665) (lf 110621361574202983892762670) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 11274616849) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 12617996333166656798742) (lf 1153061708313116862)) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 141302345375905) (lf 3375385)) (node (node (lf 7084274890716363292816) (lf 16643981398) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551833775) (lf 128108474212521) (lf 3375457)) (node (lf 128104447402149) (lf 7181393999) (lf 8855513644349823500462) (lf 12214902838))) (node (node (node (lf 918828892453732484) (lf 15033573472) (lf 918828892453732484) (lf 918828892453732484)) (lf 103366241058964) (lf 16711885001) (lf 70926889525345)) (node (node (lf 1269787) (lf 12214550582) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 129757943210148) (lf 3457321)) (node (node (lf 55528357437477) (lf 15033401440) (lf 55528357437477) (lf 55528357437477)) (lf 141300197744801) (lf 1941613) (lf 3391851)) (node (lf 129204361715875) (lf 663631) (lf 111225898279994892218925104) (lf 15704342533))) (node (node (node (lf 139273) (lf 98966247473176) (lf 139273) (lf 139273)) (lf 31339772813353) (lf 68725987057741) (lf 141303419248833)) (node (node (lf 14832345237) (lf 128655343566906) (lf 14832345237) (lf 14832345237)) (lf 106115557138589) (lf 130857387475110) (lf 3277117)) (node (node (lf 56627600613411) (lf 139653681234026) (lf 56627600613411) (lf 56627600613411)) (lf 15369576645) (lf 1080994218402152652) (lf 3473785)) (node (lf 15906250925) (lf 62128917192781) (lf 1024101) (lf 11275395112)))) (node (node (node (node (lf 73735) (lf 15704342535) (lf 73735) (lf 73735)) (lf 16040452267) (lf 1810581) (lf 14020102025498287898684)) (node (node (lf 1237015) (lf 11274993704) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 53332690051161) (lf 3326221)) (node (node (lf 53328528793625) (lf 126457259802696) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 136904835916005) (lf 3195211)) (node (lf 1384489) (lf 99135754527527676485877768) (lf 132507192058063) (lf 1106053))) (node (node (node (lf 630801) (lf 12214255633) (lf 630801) (lf 630801)) (lf 7084346957107568115856) (lf 66526963769431) (lf 70927023841393)) (node (node (lf 84626873552489231146975240) (lf 123157382692916) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 7084382990303170461848) (lf 9445746397716005126304) (lf 3490073)) (node (node (lf 1335331) (lf 15301640282) (lf 1335331) (lf 1335331)) (lf 9371810785588483047582) (lf 8855486620552901755048) (lf 3490145)) (node (lf 8560081976655523119240) (lf 1486246157188972620) (lf 1974385) (lf 12885991488))) (node (node (node (lf 9961593105864873607174) (lf 15436226662) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1396149973103861782) (lf 136904298930329) (lf 70926621089857)) (node (node (lf 10604478619) (lf 128655075131446) (lf 10604478619) (lf 10604478619)) (lf 68723839311931) (lf 1892455) (lf 3211569)) (node (node (lf 125905424130211) (lf 131956697071716) (lf 125905424130211) (lf 125905424130211)) (lf 141300197630113) (lf 68726792478821) (lf 3375473)) (node (lf 1053944579064430763) (lf 6375989319) (lf 141303419347177) (lf 16643981317))) (node (node (node (lf 1187977) (lf 109961363914776) (lf 1187977) (lf 1187977)) (lf 35737953558553) (lf 123160135041180) (lf 3162371)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 864795044384964764) (lf 57731273498697) (lf 3408193)) (node (node (lf 56628540137507) (lf 16644014200) (lf 56628540137507) (lf 56628540137507)) (lf 47833655337027) (lf 1957999) (lf 3219847)) (node (lf 8707709976289488486564) (lf 132505178595533) (lf 8658034793) (lf 12214919222))))))
set_option maxRecDepth 524288 in
private def p1529858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c3f146d788ae1f02345c7a30f36002c2fb87cf08ae05a401b825504a20714212809b03ea137402b8573048510b64e582730c2e13e431d879b0026003450c89bf0602088421687ad05261ef433a86690ce60d3c3e587e70fb6094421581490f16065c34a85290e22299a216c4f900260034516852b0f8227543e9431d8e921e3438840018176027c3e280a90f6a029c00087990dae1ef421687b114b60a9c30984f9063a1ee4009800d0bf61f3c22b852d0a3e1f043ed87d307f20e1c1d087110e261a5434587490dc2139c0b989d8885b1f1405487b5013e02ec05380010f321b5c3de82a70c2613e4006801113f626fc3a28301064e05cc34a87e70e92297c3f187ad03621b64348871913921f4c29285290fb61f0431f842c8daf1b5c0938a5a8daf003c00680c90d7a1a3c36b8717143a27923ccc7b50f32288c3d88011001e003430a8611055213e43d689a1036a1b4c34586e113cd268611987db0a5a2702216c013001a1b4436c86950d221e2c38c8627085a0e723ccc9df0f7900063da80010f961f8c2fc87b1143226fc1808173134100063da80010c1a1e6409387bd0fc617e43d88a2913f51e6631d800f001a032435b86950f161e643de86690fc61f9c50b842a8f33003400780c90d761a3438086b70d2a1e2c135863b06020d1c21587e706621e62000c7b50002049c3de8669054e1f8c3f384870bf21ec430b84f90cd21f9c153863b002200344fd89bf06020d3c0b9862704a21e2c0db86950f5a1b440d84001801a003c06486bd0d1e1b5c35d868d0e761adc34a878b0c761ed453487bd0cd219cc15387e70fb6185c18e84870f72189c253862314220c541fc85890002287c3e04a69801a003c06486bd0d1e1b5c35d868d0e0218ec3da8a6913cb27943d84a698022003450c89bf05420c040b98617068e13e416d81b104a206dc3d64a678f820fe41d040bd8542185a05dc0bb017a1f12532c57300ad298e3bd81b10db71a4c36d46d58eea1b52530c37709a9290e19389fa93cb27945214a5984e6004c006828b05261ec43d689bf0316184c3e984f90a7a1f044eaca59070e27543a84a5f8c26284c27c853d0a761f4c3e087db14bb0e1c2c484e294b7114c3e54a5989f205cc0c5853d0fa61f0452bc38709cd295613987110e8a1ec414787ad14aa184a3a2c7450e221b440098011001a26fc51181730c2613e452a87ad035e27243e985290a3e14943e087cf0fb60e842e584ca9393004c00684571391295627c8013001a284c29e89c90fa5294e22989f094a30e1c217431d863a09aa517c18b09e128760098011001a26fc15081730c2613e450f81b1143a1f023ccc7990f71286e19882d28857121c31340bd81521ed404f843b088e1104222842b017a1f7c3e587c114a2286c5174a178602286450b4a51944618443d88533138128be31d86750ce2199c3de87e30fb61f9c313878b0d2a1bf41a3834905ce08cc51787b0949f16bc3184a4d93da1cda521c011001e0034064824914861ae250dc3011435292e110807294931a3439d4a478a4a184250fc011001a13e429e8a1e948b0ac430a4a438f0a1b823a3c7850e8d29064c786d0947f1de435fc7410d7d28f64dc8736947714e430844eb8b2613aa51cc791146f1a34374825c946b1b94519c78d0df928c63468772945f1eb4516c53d13e128ae187825c94530a9c3cd800b069e17e42fb87b10f9e09440b28008940f0a9c33a8a06944f1a543c58626944b08f41b24a2385421852510c2a1140f114c30a49a18cce1f9c3f185f70bf21f3c3d88453137e0a8430b8a070a3e1eb44d087d2943f06c43d64a0789f2199c3f3818b0a7a1f4c3e08a07070e1e4c4cc84e6943b0e743d6838703161f4a50dc9cb14330a841354a178bf21ec250ac68f0dad284e29582b90c25284631d86730c46163c3ed4a0f8b3a18ca3c1c7850f05283628f84ee941719d43084a098a6a27024d0c011001a0a8430b861509f2281c0d889a10f15281e31d86710c4a16243ed4a058a3e185a501c66914030ac430949ff8c8e27f6242862693f70a6c13549f98afe13c24fbc2b9047a070a4fac53513e71f3c2fb87e293e30ad430b49ef8ede27b63c6878a93d71dcc3ba876293d31ddc30349e78492279617387e293c7199c3d0c4530c211e6616f87e280031e84000879900be060c35286cf8eda1b3a4f0c2a70c2527664df87b10022003c4ec824893bf0a9c30a49dd86ee0eca4edc9d30db1276617087e293af147c30849d5873a274e348871893a3115c30849cf8e561dd43c849cd856219cc30949cb8f6217e43f149c98f820e1c1ce49c78b2618924e2c48b071610ba4e1c7df0be21f8a4e0c5fb0f9d26fe150826c937b14944ddc6710c2126e63c68748936f199c22f8614936b0de4212825705ee26ce17a80569363136426b83d10aea015a4d5c3e9135526be0ec8554935b061c29584f28eab1e343aa49ab844a01ca4d4c6650c61269e2c0894e934b06b44d1c74913431e34368499f815a02ac0bf499d84ba13944cdc6eb13331d9c3a7417f82fe0604341c6830005265e054825e932b05f412e46a38d461a6602186858d0a1a624c9c58109c919fe33f80029323000c021867f0efa1a5a4c7c78d0dc926363a484e293170c4c312468380be1a0c3bf86a293131a8c02f4987831613ca4c2c15d04a9) (q (ReplayFast.packedGroup 6 0x292438c4aef8ce6291a576c67314892bae296861695d31dd438a4ae78dd2097a377c7090ddd2b964cc872c95c72b7c3814ab987f22ae254ac43d15292b1e5638a7110b52b8628f84f0958f12ac0428ac701020114024847f098221bc57086d78dae21ca570c853109e12ac0428ac701020114024847f098221bc246863b0be217e4435883d0ce219d455f8867108e20d4570884b13bb14cc4ee4ae1888a2b3c42082a10c2e147c568885e950b2a1430349dd810a01fc4ee4adf8ece1d9256ec5050d112b6e0a5855295b314bc5304ad78a5a17ba56ac1690a461362569c3090c492b1e5638ab108a621aa568c589070e1eb63d68622959f02a413f8a81061e2b36545825e8d4b1a9402f4acb870e10d2564c51d09a92b1e022804908fd2af61c3874f885e1cb43b3874f09c52aee054884e9557146c3034aa9949a128a53fc1270cc2128c3b9c7730c0d1cfe3a0873e8f030eac42546d78cce2ab234acaad10dd12ae2378481109e2aec55e878110ce2ac443586d7108e1a544208aab157e20d456384ab0c5a215c50c84411552027c53f8736958f1a544208aab156221ac20b8a22951317e443746958dae2ac4435878110ce2af4437884f090211bc54484ab10ae1a542208ac5906a2a9e55f8aa68d2b211c5558aa90e6e1a543938abf150220d255fc08100fe0adc22d8aae9553020403f84a109460fe4093884b106a115c15b8aae9513213c36b8847156221ac55e886f090211bc2fb85f910b620f4544843b0c221d142998835088a212a544caa90c2218543a285330a6a09cc41a884b10722a0401887310db62a22554c45b08a620d442b8a57824e2a04395cac309451b5e55d8ab110d61e044338abd10de213c240846f0cd228f442085f9107a291421d845b08ae114c41a884b10ae2a041fc86d70e5528f6334808301020c9c15383648f0321bc55d87810cca2ab23c0cabd10de2aec427848108de1e044238a5710822ac44358aa9010a020c30886130bda10ec22d845708a60aa42bf859d106a212c42b883910be049c1c3850d094628f42714a5788de213c55d8abd0f02211c4378481155a21bc52b859d10be2afc41c853b0c2210ec22d845708a620d442588570152049c1c384a3086e2b0e3708736957f05f455486110876116c22b8453106a212c42b8127070e14342518a3d09cd295e437808501062aa42f6478190de02140418081157e21045558ac306ca0d9c31782db0bda17ac27c85570c3e1e0434a87490be221ac292853b0a72217c41c884b02fa295a561c2b115592afe437808301020c9c1b282a715592af64378aad0c7621bc55e86150c26114c42b8657157d2af64378abd08a6215c32d884715830ac45534abd8c76184431d8abd108e196455fcaa910cd2af65228aa695770194030849a9573188c55bc5cd0f171e2c55ac78d0ebd2ace2dd854e956317c44374aaf81320352556c5f110d52aae553886e955314b42fb885a954f17e441e4aa58c2e0a9c33d4aa38b02138a550c65d07f211242504a9f953a0d22348c6910e7d2a76180857f0c650b06160809905851a3e3a7868f0dd6097254dc5250bd91a363a6868d0f22188a54cc12709452a5e0be84e4952b0fe42504a938c9a0c3c51c87b895231e44374c7750dd12a3e3c88a8d8eea1d32348ca690d221da2545c72f14931d04376477394921dca544c4f90a3e14b442f886702fa2a1e11981b2950b1b843b74a8385422102540c0a9086529fe34a8727086529f611985ce94f715fc2714a798b06188a3dec64f0f7929de15a861293fb064427b4707861227f2349c6930e0d29d62c984e294e7121c3114a718bee21ba537c3f90cae175a536c2a104a129ae1fc85cc94d3198c1fc85d694cf164c2724a5f85360d9a52dc0a914b30c0c12f46e58dca1e3435b4a558afe13ba514c5850d471a8c02f4a25815210d250fc75f131b1e344c64a1d8b26272234bc2b503891a0634b80428cff1a0433f4a17864e0d9238ec1c9039a11b406c80dd07720ed44c842fb8efa1c7217cc2fb00a20be2132c14904ca0952508c18b038528262d0818f09e127d6151826893cb27944fa889d0a2224724fac5190a1e22924f2c9e512bd27ce27c801900361f0c28984d90fa1279e1478031019127964918513115527664ec891f0a26229a4ecc4ff0a02227238bc7670e2d27561bb842893970c0c0b9825c93930c3c31249c3856e184a4e0c45b0c2926860b9826c8fcf1a54393842e8fb7116c30b47cb8d2a1d2427347c18b3626a237cc7df0df2272a3dec4870f730c3c31347b5890e10ac3d6c9cf085d1e663ba872a8e8b0adc30a46f980021ea422d80010f521d1400087a9056e027c3d1879b0016026406886f913ea00e23a2c2b70c2d1be615b86170a6627ca370c78d0e4d1b5e52484a08d4f08cc0da431b80be0c6c353875b0df11aa60b4853109ad1a261c384e2885b0ab451240bb85de0942000c001138502e602f86890d5100063e280a90f6a02ec04f800104e602e421686d70f620a3c3d68a090c251b5e04f87c501521ed40008273017602e42168a590f7a295434a86150f16296c50c83270fce0c0421586410fc510b621689ca8d170fe4253442d885a18ec50c89bf06021a2c3de86750cd219cc3e587e70fb6121c215878b0d2a1cdc25383f90dad1a2e110860904e602dc1a082930f5a) (ReplayFast.packedGroup 6 0x299a5d0c901054e234a5cfc97107f224825cec1ef0aa51bce37987350e3a0b225cdc36f02a213625ccc9cf0c452e5e3498796972b14b426b4b9384660a241a24b91857618625c7c31304bd2e361f48390971708a42ea4b89862e0c543514b878a4a184a5c2c45b17070aac30a4b81813e09aa4c8c0dd13212dd622d8b7496ff0fe41cf4b7d8a5218425bdc07d00f2129a5bcc94d125e120c49f485390a6001c37a4b7784661eaa5bac2bb0c292dce45e8483117509ee13d8285052222ca13dc89504f6225a163c2c708d92dc65b88b73127a12344964b73890a121c4954b7192b224ec241894a96df2554239894696db0f8c1f383b096d70c0c16f834487e70fdc1f986a296d3026c17b825296cf02a421b4b6591be157c46d4b638226037a5b0c299006206d25afc95908e6252a5aec57900ae0de426d4b5b843e088c0a74b5980e215543e481da96af2234444815b10fd2d561f1841296a70f9c1ca4b5192a211cc4a14b49959a2d225a7c30906262342566c627161e2b325a6c9770abe25925a5cb0f11c229e446f4b4991d21ee44674815902a25c42af895e961f0c4c31349a787f200c41cf48318032005c12a482d822e02c2414ca8b04c1209641288290892113c44248299236113443f482592aa223c225892490130dd41d5480190122002410c9a712a100e603f8038903b206444b827f10e92066149827d10f120562ad856112b920464a68473127d203644180a911ad2026404892d088e2212404c43f089a2202402c6f508e61e12400c955126e110444747ff805a00ac27b47fb829a09a23d7c14b0f5d1fde43b82ab11651fce12a825303f205ba3f7c4570fdb14a430b47e5860609f41a247d988ae1f4629986168f93153c0f885548f77049c149834a8f5f07b40b647ab860609f40be825d0f4f28d41a244a5894a1c542eb47a58c8229ca004c7dd00111e7e3e387f28f3b1efc3f7479b8f6e1fb23c6c7e50f351e163e6878c8eff1f843c247758fd21dfa3b6c7d90ee91d6e3e1876c8e831ecc3ad47338f561d02397c7d50e651c7e3e8872e8e131ebc38f46fb8f761c2237ac7c90df501ce3d380728de31e9c37a46dd8f4a1bc2013c015004d00763ce801c8017002c36e4039802a00e201ac015006900de00a803680e71e7c0394007800e01ca004c82500111fce40680088fdf201400447ed8ffe00223cdc82d00111e3640a80088f0b20a4004477f906200223bac82100111db640480088eb71fec00447418fe60022399c81d00111cbe40c80088e3f1fdc00447099002002237dc81100111bd63f780088de31fb4004406980d20022033c067001100b60168008805700ac0044027804e002200ec01d00111b763cd800880d701ac004402980520022021c6fb00851a1e3ad868680071db400146cd8eda1b3235ac76d0d691b2e3bf871e8d8f1dfc36546b38efe1aca34fc7750d3d051e3c2814681171e1404546c38f0a1cca360c7850de11a763c6869c8d5f1c2437a46ad8e121b02355c7410e5d084e36e8212828f1b1c0a341078d86041a045c6ad01151a7e357808a8d3b1aac04540438d3e010a34dc69b00851a1e34e804280071a1c0014b0b86ee13624dac01b1369267e010899e82ff008c0bf438d805a2c3a0adc657161504a603c81288123003c04840118022056a0c1c02303050dce012838c8027004c1b943fb80fa0fea049c00f01250ff603e83fc968f0ac405d4b07810a2c1a209c08508250e560168394872300b41c84393805a0e4a01cc027007110560428414881b02142064411810a1042207c085081d027600b809c8483020c120423f810608fa09bc081026d04f6040813c806b009c01a4037804e00da09cc081027126ae01689aa816300a405840b3805202ca0cdc02b033506560158194816b00a405a42438106090a09dc081027506660158198833b00ac0ce41978056065a1bdc01b06f505c600c817082df00640b7416d803205b25a2c5350c2d2d0e2238a8096831e2c3124b3f84f2265a59eca4d094d2cee0b9837d09e52ce615c8ab48dc71dd437147578f0a1d5a59bc11305a51a862b5856d00ad017e350805e966b125431b4b33873e0e841b48372956f0844107825c896b12d42f7476786de0e623b2c63f07f22adc53947158eca1d9c39e46df815209e41308a8b086d1a163ba8715073d08d611a80430d0a1b7a386c77f0e192cc61be84ee965f1e2c2e74b2d939e2a02595c4610c2d2ca60b98260964f101425d4b258b26188a591c1d905a12c8635b80c6963f0fbc1d54b1d8a76184a55ac5350c2529962e68749956a1d223a6c7910b1213ec3a6477d8f061d822bcc57514c915de2bb80550af11c3e3be870e963716242724b19831609a23a6c7750e9a139258bc51114f92c564c58625159b0c244684a3381522b34589472784fe049c540834714661c9a589c0a9088a10d2588c4e90e9a1dd43c88624961f0e441f083e90bd12c361ac834f04d12c2e1fc85810a0a156c2e640af864a02bc1354b0991ee0b7c4864b07879e1032582c27d16070c0c12e4b018a7629da57fc50d0d1f05f434784e2949700ac5254afd8b4a0ccc3194afb8a5a1372350c77d0d412be64a3845712312bde198827095eb2b942174af38cca1842578c2330bad1e06042807f06fa0e1c3c04a49849e13624eec45713b91aee3ba86ba8e33))) (q (q (ReplayFast.packedGroup 6 0xd1200ac00518e6005421d87d516c61ecc00d87bf0f6e005c002801904aa095c15a82b70c1a0b6c3848733009a0024119807306020c3c02587e90f9a049c331878d0c6a0d2c630848117ae1c12039c0050f3e006c3df800516c61ecc00b801904aa0ad4384804d001208cc15b873304ae0b6c3ea87b70152097c3748701068a013e32c878c809b001402687e90f1a00143cf804f002a121c3bf404f80361efc32187b7000a2d8c3d980170032095415b8733002a10ec3dc87910f322a043e3404d802a005c00c8b630f660954306801b0f7e1edc0268005009e0c0418186fb0c662bf431a8c6b0b36077408982d8809f00143cf8005009e1cbc5b187b3002e006412a82b70e660ad4384801508761f5400d87bf0f6e01cc3e6845d06861f0a039c005009e1cbc3db8b630f66005c00c8255056a1c240be87d5056e1ccc05482630dd201ca027c015009e1dfe22987cc809f1edc3ea8015002e00645b187b304aa1f1c00282b70e6602a4306804f15ce01ce380825705b6006c3df8127068e196c3c6404f8602283a00ac04f000a0054639804b8f6e006c3df830f0fd2199c03940158faa2d8c3d9801b0f7e1edc026804b002e001400c877f0c76095412b8c710fc20ad4384878d05fa196c32c86430f9a1f743f48a47002a2bf4397899d0afe26a424a8c6c8fab2d8c3d9827310611dfe5b187b300361efc00b800500321dfc37586e913321c0463887e104aa095c15a82b705b61c243998347068a08cc09387dd0f9a1f543388015000a291c39784e7000a291c39787c7070e184429c875a8eff00146498c710efd324e3db825f16c61ecc00b80050032095415b873301521e7a638c00518e11f565b187b300361efc3db8017000a006412a8257056a0b6c384834502fa08cc3ea89bd0fb92c461c3817d0b122c42648c3f90ba9322e04f8c8a83c7078c1a24c8f8a4e13c2039c01b0f7e1edc025800506020c0c31a86330df6125424b8072991b0b9c32183448927124c1c1842e9917046c0664c898b061892643c4810c61321608480b4990714ac30b4c61800a20125b1c00518c101ce5b18073043e0b62612c6150c2214d415f404f8096013c23f8c248dcb0314372826098f305f41c386de98df19cc29c861893e7029412f401b800a31e43c640158036005427c8c6f13e50d3612a834d04ad32061b583ba98ff1bbc130474198c21d0263ec2bb136d1bde2fc87408d0f263c13042ed8d0e1bdc1764c7b870e2c4a4cec17d133a09cc13b88310f6531e600b80190be21f842fc87b30562095263bc5f70f1931d62418a948f5b124c3d64c578906315a639c77f18e317c43c64c6f88160eca636c49700e531ae2d285a300e531a633a8a448b4313bc27985a10329319e0e081c5042a090a632c2bd0c29318e11987e498c317e43c64c5f870e2a8a62ec0d501a2316e084813a98b30c04319857f0e9d315e3318a9498ab15c42b7805698a70adc628c09904a5313e21a8c4d95ca139a625c3870a1a00c42738c49863a0e7a1a1c17d01520e1c286803116261cb43988a150d5a1bbc0d980c70686098a623c3e1072931161c4838b0d05310e20583b0988302a44494c3f8bf2260a61ec2df16ed30ee0b484d698730bac091834a986f097c614830d00bd30d6086813698670a844df8269065e02c2618c1690ae215bc128825501ea015a3c2c857000e1e12617c2a104d10f7e012869907bd30b63a485ce985716bc31c43df87be04144c44c2984be0834130437f86fe10d25eac67317a926ce5b489b2984f001c01445998b3213c2612c017003610a2611c44f088a24da564c3791591308603e80770742212260fc48d125d1eb62c783830f59307633a8b749837031c60cc6ad0e61305e33a89de982b12f426183e3081d2efe22e8bbe98270fbc2604c1180fa01ec2ea4c0f8b221892255cc0f0102021425584c2981f020404284c0981b149430b437388960dca605c3f908962ec41fa84a708f22fd2107c22f0bad0826104820f0365302614981270691301e1848be4980b14845304bfb8a662c2a1cccbfb0731300e1bf842e980311843e84bff845e159c2e743f380fa0fca5fec43717f71b8438847ed88c21fb25c9c2dd17252fe6184862697ef129c5d58bf5823e1a8a5f9c56909a92fc623a8bf081cb10f41fc8a9501ca129a5f8c0d908d92fbe018839c831b06341344bed85962fae36086fe86e700c41cf837307412dfe012801f16fe201a5f4c1a309d10c5e2c88b8a862b0c5c18a898887e30fc41c1839e97cf0b7c5f2c127068d2f8e41e80070e812f860818101018d2f7e003870897bb001c3bf4bdb8d820b2a5ecc78917af1cfc25143f588ee0fd25eac52d13c1003e22d88808003003c006800101890226044843297a7231c2c488c297a323142c188c6979f254c2c18950979b05340ed4bcb922a0c0c4734bc980ee01ec0da4bc78b12242a5e2c909176614b42c4890e9787257c2c1895c978324342c1890e977f14cc30841a98b9a06a42e94bbd8b9e173411483f2977715a42a04bb98ae2136a5dbc03107412ed628e84d687ef158c1fb85cc8d5f1abc3cb4bb39212147c4854bb187f2112c250437386d20dca5d7c85d10361a8a5d6c127018d05de0bd81770d052eae23883f587ea12825d4c4d909aa07ec0b64ba784660d125d2c1b5036605040c14ba382fa) (ReplayFast.packedGroup 6 0x3232342c0491072083442f8a7110b62774425851910ce2a6c439876500ca1a143ae47658102215c243884e8ebb20e4024820d10be29c442d89dd109614644338a9b10e6020442b86410c461e4437487990eba10ec22d88351502213a3aec8390092083442f8a7110b62774425851910ce2a6c43984f900c6018403289d7140a16f433982b7108e2f8c1e4c30f18d50836538885b0a161434435807593ba212a024caad041a1064538885b107201d442f851f0eba0df4277857f09e6213c4ee884b0102215c03180470092135426c8149032a0f24433857b0eca169c439475d907201d442f8a7110b6147c427808110ae27744258aa7106a112c018875d10ce2a6c43984870f020e741b784d902a20f24420828316ce1cb43cc8a150f2206c43d287a382e627e21e4ca7110b6147c26a806300c201941e485db0c260a8465843c994e2216c4ee806507911e060408857090e330a3aec83900ea217c538885b0102215c4ee884b154e20d4225803100ca195c1fc839f15d21d8c2e686858afe0f261c88a0c80eb213c040885714e2216c4ee884b154e20d42258031070e0f2443383f90d0a01d21e4ca7110b62774425884f070e2a9c41a8085010614b41e488470ce62f5430985ed108209cc2bf817d015213a42c5cc7f0ea50f26538885b0a5a27744258387154e20d4018808110ae0214041812705260f2443986650c2617b42bf84e30ea21afc2fc8ceb150620f21e4c08110ae196c09383870896121c3f3873719be128a106ca7110b620e41068a0510be0f2457588668793020442b8a7110b627744258aa7106a112c01883f900ea2ba45db839f06de1e0442740758102215c1fc86570e761d8c5788a6f0b9a211c114822f0afe020442b86570fd601d43d185890b1621cc6058669190d083641c8aa7106a29c442d89dd1096020442b87eb00ea018c03087a300ca09cc1e4852d0a3e182c433885f0cae0fe4106884705620a9c5f188410eba1cec3b18a6f0b9a08a4117857f0b12162c6058c8710e51d760be808110ae0fe422580310daa1ba457481b3036209845db839f0452054c1b483850eb90836040885707f2195c225803100ea1e8c10643c984e6020442b8a7110b627744258839154e20d4225803100ea1e8c2de88670cae0fe45608847041b049c1198af10ec61da43b586d515d21cfc34981b3036a2edc1cf84a9094e0d2c1a48c39041a07a41e483de8b7b29c442d80850106018c0328af319da211c33989d70bde17b42b485bc99db21cc040885704e620e4538885b13ba212c41a803100c6018403281270bf220f4150884119d61adc4f68ac710a533ae040885714e2216c4ee884b08962aec0634ce98ce62e42673c66916e9339656f8af099c7052c0b74ce1830a09a266fc08110ae018c030806508e6214a66ec3210c65336e376826099b30b6c50d4a9b8cca2a6a3aec7eb00ea1e8c05280a10d05165e3ae859699af020442b865710dd27d619389f499ab2d9c4274cd384c229040d844c78a2600c4149812704660fe4253873b0e7a1b545748adf036a2edc2638a6899a3116c6064ccf890a188a666c14902dd15962b28680999709f4280817d09ca1d4c3778a2a9683160c5a08b16958f193c24287b8958b2afc41a46d7931e265a255cac510dd020604084ab0ce21a5224dc48d14a102066658341095621bc36b84ab158e0214040806100ca188433c8453093612ea665c4ab10de211c33a8aac895721bc2558453155933261558616846308ac1184cc7864e18d254dc0850106167454d4cc58a3e184a661c7e70e21330604f8a18997f0a8c58c4cbd8a321a9e01882930d4d32ee174834499730c3c4cb49878a46261a65bc9990f261e9265ac505193532ce2fd8be2996317e45f143198632164431444938dc2124a657c0b501a532b61ca83b0995714ec154861284d71914311401784da005c1354ca98cb22daa653c3030fca2fae5f582c8994b07642a94ca184aa094407a8ca085e70944178c2f105e6015a651c25504a2135c26c80f507a232860fe80568ebb02e43ae4c0f840e303a64fc52b13e1327615a82b70069326e2228abc99330f4c07c8056992f0cac31a4c958b620ca43194a138cd2284a649c841000e1e6a324cc73122619244c14c738c7a195448a4c71922623f458188e498db026c06f4733906a001c3994c6b84ea0972623c3b3188e0eba630c8b9118e22ec28283870e9e31562c088c498632f5c12e825f02fa02a44444c27912a230c45988c7116e22d445f87ab8466198c3d54bd7932a24c24d9c14d0aa908c611886a2800b00144d94b63800a309a5aec00518a92b9e0028c30936300145ae4069800a01a2033c00500cd00a6002802880d70014035402b800a00aa016c00500591ffe00287fe8af300142bc46a1800a1a824d0c0051361015e0028056933b1234311483188b203323f4c1ed03b51f86002857f0b121ffc39747dd84a6095c15a816e8fab026c12b47cd890e1282137c2a304dd1f1e05480c28f8714e422e86108f7f11745be47b78a7618623d9c10f01611dfe2468a788e83120c2174705814e123c2194205813e26820eec48d0865044e04f830104d501ce22986670c29013624686268097120c2194019842e090a00bc221032d00561c38c4e800b001463887e10e82005400b80190542095200dc20d040a)) (q (ReplayFast.packedGroup 6 0x24c267bc273054228ac46a4cf58c4224ac426880b0f8a24b45b884730c4e1e3c3c186c10d86187c2ab82c9038e1c74554c5531265003e3108cd7126e24ac21d8453001e24b45b8812708e62aa43134cf384663022002ccd7126e001449684530cea2914678c8bb19df17e449c40059256335c49b879f090a189c3c78783127217e445d82b1000a09440b28ced8bee24ba002ccd7126e0ac40024b8d89e22e342794cdf8bf222ea002c2db19be0012675c6750c29337e495879f08e6187c2fb8557125e0de40b284da96372c6c49a4cd78be224e266ac1d7000d330e27b84f10a420e4265cc5b10c6532d61da86a28583094416082569857125461541e383d2078a0bac27d02ea28aa651c5f1119532662fb85f9118109ee139825504f501160228c98993b011464e4ca1808a3282179c04505e532360228ca2800b01140024b5d808a2d72573c04515cd26c602289b0800f01140034579808a15e2350c0450d4126d602289b4934301144d04035808a00d201bc045006d26ae02289aa80af011402b4c87929201344c14c5f808a0194003802d09e931562418a50989703c46284c45852e111c3034acb88862b2a613c1f902e1301e0fd825697bb01145ee4be98c661fa41384be7808a05a461d84d907a232825efc97d061e243a5e6c8d902fa253a1e6c4bd09820f3420742f1808a0bc25d7c0f905f92d8e0228bde906b011413684f3106a13c25b0cb610ca2194c4a94b6192aa195c4bc4b598ca219544874b3782322cda575c30f0626244c5a388fc95af088c0ca4399873210d2564c04508f611f402b4ac5951e1392324c64912fd2b063a886ab087a121c5284abf82fa143427347b7857219cc3db4abb870e111410d8ab395ca10da558c52b09e12ab625e85e309752a9e2ad88c4953714742784a898a4213c2541c593118929fe4608a718bee232a525c4950b4618c251ec40f097127760c381c090e702a4627486f8bf623ca435c8b7116a0b7c6134867822a0cea431c8f90ac223ca42fc8b7116621dc45a885b84fe0c0c34a4857808a2d8a427c8c718aa230a425c3371081211e2d58630908316b4319483d844a16da41cc045000e1e3241ac11513551fa61118065808a01921a1c44506851e7613f8cb88bdf11342f745b58c96212a2d9c5b300e216d2393c4410e4d0d0e13e83428f0300946224177804605da3aec58119691cbe2228c4a8de3193c60346958cb62f9a342c7d3175d17be14b8a7e8bd319643ae45bd8ae62b221f8c43d07e112ae1f58b588913146c5b0421b8a0a317a0d3c5a709ed021610d8bcc8107052c3f44081808a001c397407f808a001c3ce4075808a292a032c0070055018e1558c0080c30a6c1938268808f0c4c12e404590de2ab4538885b00ea29c442d808110ae021404185ef108e0114244886f156221ac2968a8309ae17a433281510afe21cc023806110822a2441e807f054220e430b843b00c6049c149803100ca1e440d340658d761b5406382050361018e55884ab10d50186437806300c2019465885ef108e2ac4435807f107209f42de87910d76020442b8abf106a049c0188cea8b7b21bc558886b008a1224541866510e6020c0428a7110b614b42f4857f0102215c0d3c7a5109d011e558886b10de17e441e807f1072143442f8ab1008e21aa024c30f02fa31aa023c48914e2216c28f84d7072e018c032886f072216f427981a70d0a0652022c4890092218c2f78781008e01143788ca505fa018c030806508422b6c12b8cb110dd012602488668bdf122434a8a7110b6021404189dd0a5a19cc2f749dd90ce2774024886293bb28f4032806315660e5c538885b0d2a147c26b8a7110b6147c4ee4a8394e2216c042808315ad28f63c086950cd228f420c8610947b1a5451e88410f0229c442d8669167220e467388350506020442b844b06de13e4296851f10ce217c1fc817d176e1c444c78abb04c127e62428473094127ae4f586068b7b01940a485bc93bb01941c886f1029213ca3c0c78114e2216c24484d48f0329c442d808110ae13e4427843d156221ac29685350a3e219c41c885f070e1e044ee842f070e020442b83f9087a1cb438b839f00622b124eec08110ae018c030806513f11e06558886b109e29c442d878109f229c442d852d10ce14d428f885f070e133c3d789dd1372317c4318a7b0aa127760408857087a29c442d851f10be0e1c27c852d10ce14d441c806500c601842678cd70f5e27743a886ab085e27e6241885293bb020442b843d070e0fe4388839f0ebe317c43185510afe2fa42ea40498092156c437484b890e29e23f5c33104d11f9e21e8a508f03136c244c557009109ae244858f04d50126024886e8ecb14b44e6475d85be318a024c5f110d601240d3c06500c60184658807f94e2216c29a808300fe069a34bc099041b0acc12a41a782d21a5a024caad10720124106885f09f2069c42086858d0a0644378468594e2216c4ee80650b7b0e4427941a78102215c41c8049041a217c538885b13ba212c28c8867153621cc32084f90eca1a140b984f109e615fc1be86230f221e640d3843b08b6335441a41a790720124106885f14e2216c4ee884b0a32219c54d88730102215c32084f90eca1a140b984f10afe188c3cb8693034a069c031806100ca275c50285bd0ce60adc4238be3061e) (ReplayFast.packedGroup 6 0x23da553caa7118d375e4e9876897972f2c47f4dd5861e23a26e9ca7911f12f1e5e3890e9ba30a741284dcf92622a044444d3b924622344708d3b1625079e2ea81e70b99373617388e89b97266455f4bd791da2354481830317ad37264698a5111b9371e5bd88549ae735cc4524dc5855a09526e1c54f043e154a2ddc06d0b75059e0b382509b8317dc46d4dbf8bf222fa6dec8e9061e233a357c6af059136ee49c896d14a2249a6dcc30311c920b61388269053e20b26dbc881088621fa6dac8fd06262392642c0d5190a03426d9c8fd0612244a6d8cdb10b12160c4b34db192d2164c4b84217843a085c0ff465f92f6197c48946619b62255c4bf866112252cfe49c88cb11ca2cfc4484db19b62244432d89549b63194c32a890683a7074c2a9486b90d6232a6bcc66914891bde37b88388f531ea46bc40f781ee03e412b4daf853a09526d6c8ed015221ea6d5cd63118d36a64ba8927127225b410d897a9b4f33d412c4da5996220e26d1cda316b225e432c89109b47244c4bf865f12f5368614f825483a307442a94d9f9aba23f448988cb1b3b0b743d54d9b85c20b7c45b4d999b32255c32789129b33190c32089069b2f20e46cac0071a491eae47e895711ca244c4b6897b0f5622ba6c9c957087e24e26c8c2f104ad31de63b871e9b1f17e446349c7951e271a616c2330cb216042ad8c2c9b1b34844c14d8b8bf220e2322cd0d130625fc322897a97a32f444664d6991ea162447c4bd791aa2f5c44f4d3799ea095a3d4cd371ad2196448a400180021ea2689cd13124d362648189011216086c487433b80e20cea397c17d0e5d2a0e54188c29a5734ac41c4d878ce6277a6c2c9750b2625b2699cd33121e196c4a94d838bf6258a6c0c593157935fe0be89929a1b34344c0863f12f135f64bd89130cc6255a69ccd39130625ec32589569af7014c02a82fc9af3260c4bd864d12252aee493897512da24e44bd8891157623926bbc9691156248c470888d18f224d2686c63d1a1935d64bc896b124a25cc4718937111e2aee0548aba9ae708cc4844d718bf617e44b14d67902a359c4b14d6f8bee260a6b6c22103aa053a6b5c333066a001a6b4c63f1a6d359e4ba855912f52e8e452895b12ba236c4e38a8f1745351631386251a8616246a24551844a08742a84d5d8bf221aa6a0cd610136058402b4d319a8217e446188bb117e233446388b91582358a651c5f91a61191e32389811aba260a464c8c90bf217d44bf48c9994623226b2c98312ea1a344b64d63918622ec462821b11712f365e688a29ac333d46afc29b04a1357632989589ab7353c4c14d539932352a696cd5b0be234b2323c6471aa625fa323c63d0c8e255a639c2af18a1192663986489ab725842fb897e9ab325742c9895a9aaf26042f889829aab17d44654d538c8225526a0c9271a8225ea6a8c2b504a1353e2fb89649a9b17dc4af4d4b92c635262fd88ca9a8f260c49c848712ad34d669a892e9a8b253c24389309a8725f449a848712a535064c1893912ea255c4b68ac1043534fe2c9874e9a7b25f44b4868d12e134ee4b48387124534e669c897d0c82254a69cc63f0cae256269bc97d0c86243a69ac487129934ce32c8657120d34c62f888c89a5f2d844bd897f0cba255a696c5f312c534ae2f88bdc9a5305fc12e4d27907234962fb871e9a47043c05a4d218bf223322cac0d5168a00e212cc169055a09620bdc17b0b2a139268fc0070ee934763948a8098e731cc4888643130127760ae89dc9a37120c21f842e9a330dbc56a4d178a4613c24c8c0d913212e9e32f8295174d345619c84970c71344e457889112f6269c4ab4d118bf61c7a687c18904e1323e2ce8c8e9a1b19444be4d0b87d60464112800683c7078c11681b49a13046c0634d078bda17940fb823e9a0b0a7458c4b3581e204da3cfc0070f3d064e0c980650b5e2cd2681c2f70271090e0e181c103e6090a680c5ab0c7133fe17e805301e203e420784ba947f0a640188607147e0312531c2990062298c3034cfd87c20e4267dc16504a933e60b58ca109b533de1988638848308541204cf585ee0bd402b47c98aaa1f240424cf385560aa401a4c358a7a115c15486169713130c61a84b89637115c29c8af2955307bc0ef4a67856201ca4d9c92f0bee24e23e2c66319e50b1e0af84d8800b335c49b879f0c42001418083090626240c46a8a07054e09a45b88173029a05240c28191113e24c416387c515521a362c9868d14cd1f1627c850109ae24ba163c79f000a0c4c46a83010612240c66b8937054e09a40c8893102e618845038b71125a24ac426880b0f8a155c16389330b26188c3c8878f151a1b0c3ab84eb17e2152c1ec83b503922e22163c79f000a0c4c46a83010612240c66b8937054e09a40a68621140e2dc449589390aae24b4239800f0c461e3c3c186c3058e187a007c57f0aa9001666b89370f3e0014481893905be003c67a8b1b0c4e120467b8cf9136624d267cccd7126e19c45238611126217844e384b9126611f435049b38c4a15fc2c18589126624c4676851f136613c267bcb1b0c4a24e466b89370f3e17e42fb88bb125e059426b852d0a3e24d42c48930963724e40028903001e335c49b879f0f1e1b043c88a8d0dd20b7c2fc85f711760b2449781c702ca053c0b98cf70c2e281427c852d1636)))) (q (q (q (ReplayFast.packedGroup 6 0x3b5603282429d273a4c4b488a70a32247a769c30f14713b461548ab494eb242c346890c938f271c53a427584ea09f444a4ecf84ea097a766cadf14f93b2e1b2836301e204e251cca390c493b264b28e730f49300615d8c009aa305a46a84b018cca2c02763c91312ea23944578581162d3b166cc86229d7b160475e4ec380a601442bd4e4182ca3902760c05102d6268275fc387157d3af62838d7f0e931d2453e4ebb856e0bca75cc535056a2f9a179c2f105e6094c0b5809500ad32462828c9095ef019442b8af719253ade2fc897a95c70fe45714eb591ca018c4934ae3846217524d3c387134d172e19a8634840f173c571834a8203081c2e589890202129a759c1250945302e187827518153ac62c083f9043614145324eaf804a00840118c4e9d030ccc19a807e88c3118429e8e809d5b188c2bf89ae965714e45954dc19b822392755c45f195d3aa66f188fc9d4f14d461d4ea58a6a27c20e0c1691d1a07140e08215033938765468e1c9d472a0454583669d43394449c4e9f82e630ba58bc4fb162e1d2454b4e9d857214f430c4b07806a32b20b8c2b902e21eda2f6c5ed160e179a420c32910811d6e003875a9cb70f3c2084d458c423512263c44b098d28fe2278a3e94c7146c5314d7f8a0e35fa694c5bf1cb5302e12f80ad015634a25dec657181519de6088bbc82e319dc0b8477d8cb21df21adc29b06b51e9e13a87a68f6b10f43da44c78cc6131a51fc51b147d298e2278a628b2b30042ca49f98c8227e264bc497192d396e26f8e5a9d370f4c2bd4c55887a31525a7c2c5169d3a161a08e849b6f17f46db4e9987ce0e42640c3c5190101160fe80449d2f01e403d834a9d2b06042724dcf9b9e237273ece7d118d0d6e0b48dd106b60712749ce930a1a14144554e939246141c44e4e9191b22c144514e8f8cea2802746c16519193a2e33486129d0f117c7434cc988be3322744c5f910ed3a1e15e86189d0b09e413f88768107370c0414e83856e3002613c33b0c712e4651a836694b719d422f8b90896b0a84309436784fe296a0e1c17d189d05c611e81c3038a0524613817106ce07ec25a427984ea09e443e4e81857a185a73fc50d114939f645b8663117d39ee119898d0ebe17525a0c559168133061808cc09cf309dc14788788f4f1e9c6354e778c6216ac1124dd79bae0e7a6cecd9d11f939d64bd8589130539ce4af858912c916ee03785ba9ce30f4c2be4e5b9b6216044bb4c3d9146236461e89069893396c47b44e39892138a737c2b708be0254098859483eb07cc0fa825698ff1d4c14180a918fd321604c82b708b6321271fcb1301520a0c71f87309707117c5c14e6d829200aa3dac3870f6939ae4ad8e698bee25b2541ca83119935666ac89649ca323f449388af12263944472477d85be29f43be861e9ccf02a414182608eab1d543af4bdd86520cac5ee4e6591f2226453e88e89cc725a4730c90f11c22c144554e5f92a2049c4454daf82d236ba72ec9310b0224d219dc06f0675396e5848b768b6f01bc03685b69cb319bc6634c978cde325a041c0830aa5391e4cc8a96844b18d41128e469a2b345419b88389caf15540f782fc9cab042c08a80d29ca7139c3a886ab14a13936726896a9ca30e1c6cd4e4f8106136a726cb0511c5392e003871e8f8f244c4ab88e512721f1c4484e49866e18ca723c33910711f1e09387c69c8b1e44374879c837707e40fa81ba9c870dbc2654e4183b2053a6e5c97b1226372c47e40ef81de03c41294e3f8dde098a71ec07d00f212a271dc1c7059938e6159888e99c703c425f46f185261bc265dc07900f60d22116c22d197507b60f68ce299f3015467c4e3792e225445cf85cc9c6b2a3c54b4e3391f2262c4704e31952e22b2226c891089a3882717c16915ce136a716c4cf0ade3282715c08f02ed38a617082c89c4f189c3118bdf0b1237ca712cdb10c4936ae5468da90bf236aa704ce0913010cbe493838712710cb6197832d000d388e25c835d0975388630385f1115e0a644484e1f83f20bfa5a7cb4f1795387644f8931152e235270dc5f9118938666888be29c2f157c4844e159a9a25ea6c7cd8f12f52ace34483871565384e6f689569c2323ac44e891f11a62c1448041cf839e0b62707c94d0cae257a6c4cd89121938362fb891c9bcf379c30a4d999b32260c4ac865b1229382e2fb89088b27188c2c98e049c13238c18789109c0f24243dc88da9c0b24343dc88de9c0722fc2fd894c9c03199457e47cb8f961c426ffc6650b3618ca6fecdb10c4537ee46f830f12192cbe53c8583165d37e60e7814e9bef25bc45889291276239c48a8343112537d64bd858313052f7e5ef88e09be7242c18788dc9be3076416c4ba391b624241878ba29bdf24242af890c9bdb17dc4a64ccb92da258c4bd88af122623942c48cca9bd7236c1898ba2943f17e445c88c7118622fc4628a1f02b537a62fc88fc9aef248c49a88c7111a11146bb4b77921a237c4b38b771151379e1588d5290df21bc45a4de58bee256a6f1c5f711e53786485830311b9377e47e8ddd8bf222d26edc5f9118535f66998d7c9b3b36744894dcd8d262e4a6e5c58915a5366e5828dcb0dd52c160be8b0493d31c5c4f44b599b36373445a465f96b2197a6eccbf9178e188a6dbcdb71846111c48b4dd38ab6173a5a5cb4b1ba6) (ReplayFast.packedGroup 6 0x24ac441890511422034018864f144e049c59042d38f321e4416947a18a4a19c43d0459f872233f4038859e969b2f2c5a78dbc94132d94472478f969a260a378c93f1292157c4a143a391ae0c3c482425f8a4a097c79f8d6b02ca2ed42ed86110832136212fc3a30ce2097a1d1c5251ad6059426c8eb91412273430883a319fa0e442cfc59f1a0d097e6b58165176a15cc2ab85251d1a0adc15082731342273431d86650bb62a6c0b98eb90136119c12b8d9116e20b6c5a487910f1e1e5c37487830d263ca4378861f08e6235c495880d04bd2a66440892d1532240a6b5c5251ad51bc644888af12261bc447e4f5f9e7e167c57b4f5d85be187a7adc6110ce2384a7acc53b13e1316e4c18e750c4527d62bf8638831306244fa4bc5880212e2169c7870e6a22dc12d8b490c4611cc23680d70be217dc4888909178a0b4c16d82f10c3e0de42ab84d485a7096c5a4862706020b4a58acb151b7a18920b3c16700ad159605484410095035622d80d501a210a40798c5a8ac7158c2b24c7b8f3231ea77ac7110dc23152759c16b00ad09261bb84570852023426c8151049131061be8a0c870b116c620893a87030e041c286829cab19cc51d41b988ea3aca0dbc2ab18a62e1404c845b0d2e185c0db81b904d22c3472a80d4963314ac58c4e559caa3bd276fc0851dbd3d5e08b8498935728bc4c38325135537de04c80d0998325e44b5899312e530664a28953009624d20cec22303392fee1f283eb0981119e2338c1917f5119e04d846704ae30660b2877488cf3d4c4498f55122a306407c88e704fe24a402982db05e2260c47f8bcb12763ae46fb87751296265c222851f13ae05943738ea30c76135c3c186c10aae0b2c233861e81f3026c15080bd04aa094c26880f9085130667aa89151ea6224c494809b00a610ec2298959024e366460c88e71b5e0a844588253052600c4178894b16e2260c47f847309461cec3a186bb0d26031c660869498333d542298d9908a6256449d843b1eaa24547a988931832260a7aac2b116d13d4e78b80391897026c15b845b189603524d2c27d02fa269454b4c19893a252c5b8847314ad030e046894b018630640254f518bf222f227ac17309e93d3e47e88f90cb223a27a6c16b09ad3c6e2d68f1a9e97148c61d4f49866218d23b6c0070ed93d1e2d886309e8b16947244f0d9e1a244a613c669184d3c962958a769b7323f46dc8f249e872b7c7964f418d5610d279fc51d09dd3a46748894e9717161c5c54d178316345a79ec55d045e173a79dc3890716267c2194af78a3e2bda798c2db174d29a643a8ea3112d0e0e1fc838314d23cc42534f299e5223c271cc8fb1c722442019c0331061301e0228c06858f14dc1634d0f866e343a79cc5211dc93cde11381fe97b3049c5ec861e9e6b2a346bf4e4d8be224e44488b4311c938e64718e4d06ce38e44564f3382c6135a798c12104613cbe4b3893312423afc4544f2d92f622bc53e89129e5724044698c6311393ca646c8b03120d3c9e45f88c714d222e24b0c97312c2157c4bf4f2592ae239449c88af11fa22441198367146a3022791c0bd1aa53c862fb8838984f16bc6134f1f8cca2e1a787c97b1e1e243a78ec59d1351090e0c582429e370cdc31c4f19851221d278bc45b1dc13c565618b669e270e1c5194d1d8f063472788c45714593c3e44688e112a624d447c8b919722216a763cd671d8e25b2786c5f9116d3c2e63f87329e1331fc43d4c6588b63192763c97b1d8e258a783cc7f16c53c16485887d12062404781c89b18fe2342774c5f71dd13a86750896c96af2d5c44249d18a662742780ca650d113bfe7258d791965269e2208507134d31fe1c38c7e98bf149462f4c7f957e05f463f4efd87222bda58cc18b055220d458c4efb91d623e428c88989df3155c26a8d6698bf167462f4ef7922622bc4938957098e22423f6c2b70fd932e61998cb89deb03bc09d49e18ce62782779ca09000d3bc6489830f11c93bbe1f383eb09dd3bb6491858312413a065e189649ad700ac01684f28b7313cc27782230b712f3e5e7895895ef13cc3f484ee935b14ac1c889ad072200ac27949b7866a0ccc6b58e8115ee392c040883916c600242b08659162d1e9e15b89b685cf0cd4199830117c635ac7408af7010220e45b1800905ce08cc0be86590f4d3a1e338853b1d0d296e33a845d1d3a296c5834eeb8a0e29f25a0c7a91306258c4bd8913115e2d044ba4e4792de25f448a88e7119a22c4173823302fa1e9a024c96d130625ec4728049115e39d437585071c8d39fe0be8589147127664ec8e7f12393ba6497891d12b6236c75f88a482e319c429d81711d0e00da73fce7f12b5385e3d982d89bf72d946fd830f1c2d3aae6598e4a826b0aec09a8eaa9dcf17dc4434ee589b207ec26a4ee3927225b44938891115e0d0c4724ee1857a2d12765c3210c6937ae46185f912d923ce6f588f2846f08dc1918eca9dbf088c2aa4d6592da22bc472817d1ac93b763eb881f10c21a8a3e7c7cf102e21643514b1d857219cc58e4e9191e23a44483404992da232c48988af009223926f9c55f1189164e2c98df30c4d3b6e0b98a389ccb21dc2fc88909cc717e445943b187620ebc1e58410987b39942e683f9187a255a6eace6311f1097e12f8b8f1ba93b6629a82b503813b5e4df80751431)) (q (ReplayFast.packedGroup 6 0x4d4004802d18d21f84675827305720a9c15d8b6319261ccc05481a70eb631fc0408af71d55079e0ee848d1731069e27c8b7d010205f42c584e4820300742298784803b00743ad849d026a001c01680270202001c00e875b0a66349a080c4570761007600381350012007404083f9093a1e7c5af8853090631543cc873b094220143c6401d800e0e5c00e89ad0e1100760038135001200b457b871f0a1e0fe424e84990f3e2d7c36e800b003a019424d81011a3e069c429876d09061564263807f0cd23b2c37d81e70e6a1cec3b18bf1094e2eac2e6820f1716047c51441e790a61e7c00388570f3217ec2b28be314861e6a080c49b0062001c09a8009005a2bdc38f850f07f21e7c5af86dd0016007424387e1092604045db837114e61e4c3ca8adf0e7e079c2ea80e5094e08a45fa4101890e143c1fc87110e2e2ba44f6873d0ec618a407281e707ee17542e686990201124e249871107e1126e3998007005a2bdc24d8e188deb001c0168b648937001c01388571dae321209ac0070dea001c24d875b0a72009c0168457075e0ddc38f8b490f0a04d403f8b1b1a3e1e7c5bd8c93158e1e443cc8565148e1cca24dc0071e42392c5ba873309363c5c384449b800e1e7c0168f211c963d7c040838716f6324c4fb8d1f16be2afc3a886ab09361bd25bac007005a3c847258f5f01021e7c5bd8c931e0e001c3c6853b13ee347c09a807f16f6324c0f987850ce2114c30c82b51961291e6428cb293ef001c3c68853000e1e7c09a807f16f6324c5af85f71c9614b4579845308b61e1440287330cb6120c52b41358f3e291c09a8b1b0eb504d6523813516f6324c62f808100ca001c01389f716c619cc63f87330576184a09ac065000e009c4fb8b6316f6324c5238c5f010205f44298b5f09f214e43ad879f070e139c627875101521aac3998c55026a1e12523c0071072291c2968d24948f0194003802713ee291c4e68be293ef14ec4fb4a479a3e2d8c5bd8c930ce62dd43cf8733173a1d6c5e5878508a6291c63f808097972e743ad867316ea1ccc003879f16c62dec6498b5f005a121c63c80811ebe349a5cec4571ca91bde4df86f696f7215c03289bf1b492d2622e8b4896bf1e7c5af875b16f6111439988390876001c013885701a202646584b7b800e1e346958b5f0eb61e7c2228733056e32c25b2caf71a212d7e695843b000e00b40138b5f16ca182c1d783771b2d2d96695800713a231da5afcd2b0fb2365a5a7c48d15252d2629c8c429013025c09880cc880b10144044b27856a0b4a0fdc9391b3207ea590c6310c66125468a4aeb890236ea56bc8cb0ca2231a2f6c47b164d08fe2f6823f1a0d083e2ae820e95a30c0474f4a998bee2522526ca0d144f2b5c279425d8c9e23b412e86e90f2210aa25cc4b9098203cc09b4a0f85522d124eec67508ba3a724d3cb9d00ad24ae24188d6906b3bd44d347ff846614141fc8031024e12a439d873d0daa2ba456f8a87073e138464847bd8b1214142064775891a2b42206ccb70d1108fe2068055047d1c9e028847e8d6b188c5a48e050afe26bc3ff469f930612144a444799cbe2432169c7a104be384c78f87a116e211e46068cd10a4a184c31d843b1e3e00043d0825f139a1ad40fd82d31a9d07ee0fd889085a714944e687a100023c7c606843b0c2618ec66884790d6a097c39384a305a61e443cc83a38bee10cc44380a911b50b4e122842b07460b4c563869e8e4f097c29289cd0e6e27b42fb8e068d6b24ec48188d5153229343dc469f824e21e2169c91310fa23441698a808d03241c46c888506ce23c20fdc91303f62392000c0010b430a8423cc52508f200ac41a4479805630ba1c2cb5f130508b61c2892c805706440154001800214944f8845b04be08b46e0438d8bee2392116c525139a097c3d080011602384c15a8f11006e27741c2838d045a11de489847312090e36448847311050e1649c8473125508b60f9877483f7260c6a381a283e739143de41a39c8a1ee2000c7a104be14944e680011e3e1994579859d163609cc15b843b011205d448388d9110a24b40d187310dde0d9c4788e01141e26a4683833507c612620d1ca8109023c720bac4730125030e61b8680811322444578957122623944a489271272049c2b280310152306a000c7a10a4a27346cc8001181a09cc15b808901862244457891311ca260c093830f1a8e24e45138441015210ac37e86b70f220d2406386e90346098a061c0010112303415b8525139a1e846cc847316e2252c46b892b110624141d18e450c4d024e2fb893e8113149412f8f5a800314944e687a11b32097c21d845b08ae1c9c0f981fb1c26116c21d8001122a239c49d8893070a207409380c304ad0006239890508e6116c40e88d708ee11e422b845b08760914676830f0f7a121c3c887950f2e1aec37487990e7e1a4c0008b7b0f3a21d43f8887f02ea08b4601869b0d6a000c04980ab01121a7a0fdcd99112222bc4ab891311ca260c6a38939124e2bac093827f006202a45138b2083e7115c292825f171a33340a481f303f60e342d0472788ae097c292872703f233345c647278e4e183420d82548e4f0b6c2928613049614943098273139a1e846cc825f16e2384c22d85fd0e4e11cc4a583a3169d1c9e448891311ca260c49c8aeb0e4d2d3e21d8af91296) (ReplayFast.packedGroup 6 0x2b062c489571272249c5608adc98b723fc47588f10f7a23b2621cdf11847342c4d7421584d208545254c1389062512004c0091b1d130e25e84c3092a103a004cc130012302415b845b12f617dc5a2895e983f312c02b4c0980723212004c45b1826302415586171d6e231c04c8c1b001205944c2853e983702646d041998292066260bc667128a11cc4a94c1392f638542fc8e83118d1fa63f583310cce18d43198497092a1fa2606ca911329302622d897b0bf2231c15b8a051c29300e5028d5297f336fc4ab4bf59c3625d25f8c09918b9044e089842a881b25444b38921081a24ca5f1cd850bee35625cac977172a25f25e5c2b90cf50d5650883551a092efe45b830f119924ae46c892b11a92e6622d82bd19052e5e1548c82930b0ad44c24b9592523ac44b74b8f8c6a293c7a3833500152e2e2538ac315010886110819a96f714b45794b778b123b4a5bac4df116e22544668bd3061e00725b2c5f917a104de09b83cd82160f3251eca3d10fa3c6443b4a3d947a0a3c145889a947b22dc1498894826f0f3451e813696c725ec489889112ae02ac49342799d0a09e445b4b5f890a2c9259dc3b719692a0e43b88bb1506326a596c87b089623c2588c44511092c3e1c38e52961711145674af798fe22ea057c0af00152bd6498868d126513d61be84f495a724c424689409563307c49f4a9d844608542f34a8f846616fc45c85191e4d2a163348cdc947b0f3402980f3147908de036823694e722a42af88a49497331c64b8a4a94cf25f447c8945126a12345fc4a27944e13ba184c3090e0e2e5c60446918d2202aa523c483148d295e4168f1a9497125400541f781520a0c5408a8b171d071615a81691e9607140fb816918cd29265bb88f6948f198c52b4681910a1a0446c86ed01523d02514c119093127de29a8a76905302a441485649337266c4ca49cf8aba07242a547e1892a1f824c3c37d130d26b615b845f1409215e04f81e690a70a3c06380c5023e38aa423c6350c6616dc1f5c3eb093120e63c1861e901b15a45ca43a58a6a07045a284d9074a00da402c78b15a51f8624b800a81231a24547899c810f031c0648087012113b673684ed09ad054e03781528f3f266c54b479b8c6218cc57e811900151e36217843509062032013c45b004d0cfe16b82d102220cfa3c2c58913391e063c88ac68edb2b0c52847158b9a1c5425040ab8cc60fe4055475b98b625b200bc2a11d1a05a409c80b1002d04e6150801700da04540cb8c2e81df03bc09c473583b20b5a2bec66b14950b1e0338377058d149e08480fa87a336dc49b888f088a249217bc2f7111e019c6118165124a148458542f785ee14846db431f89ae13540b5837900ad0bde0338db702ca2c2a12cc8930b06222a0dec31f05a10256029805105ee025412c857c82cf160c4bc415d80d60f4456a82ad00ce061c0ae814f02ce15dc2a68ab11a59059e293823d037901a60ae806780ce01a2035c2ad16d233d40b3406980d601a400547339302223c4a388e311f624dc2468b2d161d1c7e24689488e1323d448588dd06ce222237dc9630a2222ba37bc14903291bd602686dd939e077235ac5f112251a66010802304c21ff2108c6230422189a345c5351d1518a664b86671082170e0058495108d131e2468d3e8963146450a8717150e2cec1ce44a9891a1dfc35a44938a661f641bb89d1193a0ecc2588a4908510fde333861086e3170c2e2834a86930ce40054159867618cc1f5863482a701c419f41358542094a080c88b11be02b62208a568157049c22584a881031604775407f82fa1ddc4cc850b09c9013e2848a85159500b632e868a801734ac003c007026a0024005804f005a347a027c04f07ee002c0038135001220e432b878508a60dc2027c007001604d4027800880cb002c003813500120194027c04f00fd01960058007026a002441c865714ce1e12016c63f0f19002e003800b0f19009e15b8df68017002c68f810100fe215c6c58be31dae324c1878007026a0024016802716c609f46ca8081149a0192040cd9510ae362c5f18ed71926040403f802716c6002c68f830f0f3e001c09a800909f2147c299808116221d6a013cd8b17c6040409a8007004e0ad476a853518ed019673f8080803b05f451c400b803a1e14229801d0f0a199c080800700161c240328be3056a1852032c06518ca1cca032c07f0f3e2d7c30a8611055213e429e852b19261d6c04080a9070e10d4396873113321bbc3448a9d1d9d002e003885700ca002c37b879a8017001c09a800907ee0204283879f020201fc119801d0f0a199c5af86dd001609f40be8349015202ac05687330e8a2f8c0ac8c6b06020c2c31986350afe12040d6878102a626920d6caf509d105663cf817d000e04d400485070cce1bac50a8999035a05647258bbf1d7e1d6a1a4c3f7010205f4080807f04fa001c09a80090a0e1e7c119801d0f0a199c5af84930d5610cc24082610dd61ba456f87010c6a18c4180857f0692175424dc11b1825124e0be827d19b50fde003802d15ee349a1d8c6bf0d56031c219811b09020f320d3c0a906ce3a8c37684810d7e34241e64101803a1e1408081a71af22f8c37a837194161e7c0408eff0a6614d460b8c7d0eb62d8c7858c92834f040400e87850cea18443cf8d1f020200743c28675000e))) (q (q (ReplayFast.packedGroup 6 0x2d1415c810d07ee363c190896d11ca249c4ab889112720fe41c38505089602a41cc43219b1e17e413bc8bd116622e445f88bb116e21dc239844b148d04e623980aa821b007429a806702be136420c86110c762d1415c8a0f1e2e0b1c003856901f6363466f84bb1c4e1e443cc82e71d12111419040fb92f6260c4b68949124e224449c8073888a1dd200ec01d021a04e407d85690ade2d7403985c304ee155c7498343081e25b473a8dcb0f163cb2207c5690ade2d740398139068603ec2e18277000e337c20784bb891a3d42207ce9319be103c3c88a8d0bf2230c5e986891171103e3118dd91ad10d0e229847d00ce0d0c3d584bb081e0f944d747ab83b2310c0758c2305a10d0e07880e70e6904e607d856900e60074003867b13a204e207dc5690ade2d74039801d0b8609dc0038557140e03ec74983430d2b25b44a48e75124e1a06048893886873a4c1a14139970a04e22e1c63b1a721ea44e885c28c5b0024446427780e6001c6c6401d803a09dc07dc53308ae0ddc60080fa84ef15a42b78b5d003a170c03980070aae09da2e1c67508fa114c1d4c133182909de7498d39075225ec4c1896d129239d4493827712ad0ea669c8e931a420d0e2fc88c7117a2f4c45c88bf04ef121455c401d80e615a4003801d027a17e406a401d8f5201247238343178e242c45b889b11a209dc00e43439cc609d42fc8b75118504f6778898281ab2efc45940b392ae244c093889080e702cc03980070ad2043406a845b027103562b480730166043400380d5099a185c155813881ab02cc184810d007201cc5ae813d012e0aac06a413d8166043409e43098cd2277a110c62d07d9066e5358a7d120104f62b48073000e04e667881391b7e17e446388bd1186225443b8835117104e64bd896d129222bc4ab8927106a2242086c0630a66115c1bb80fb806a311a059c073000e2d742b78569033619a405985330fb2115c1bb82bf1752136404b814b08520114076873502720ea41ca83e90aa902ce0038cf10ad22d740038073033618ec33480b3012e00e42ab810d0612027c691822105f204f407d878710d611bc6ce82d596b2187a110cd2300ce02d408a8df0827b1e643748e111d2210f402588a1128223bc46b8b05120904362b48b5d000e01cc0cd866901e2039c03387351b3d02ce2ab8cf1065602cc110813d01e2039c085810d0c72153416a8d5c84430cac11083430b8624021a1c92b0656363c0eb83430906253c4518c7f11090d0e45089410686220a195cee3122508866bb803903ae0884173872d15be0cac2e1c90b1e0621f2195c5f9151e22520ebc91b123221fc469890108e606b62208a46833701cc0038b5d0ad2155c4e880391d26066c31a8633090215fc2d583eb1eae04340eb83091aee337c01c81ad064317e445c41ad8442376c1c3898d035a1d7c5e6865714d50c2604b845b0199088621d843d088a221404b80cc83af25b447288af12ae24e4493838702fa10f40d6419b93a200e403980070ad20c04110819b03ae0c84420832b001616ac31884811aee15540e3830912da23942d6c8af1272224463f89268613274418485f9117e21dc22088ba8613337c17387290f321b0439d83090b5a22fc45e88770cae11cc5d845ad9c5223d443d889918f2233a184c8b91c5223aa173cdcf1b9210cc52880a910fd075e4e880390442066c03980070ad228f4612843b01123574003856905ce16ac08c419b96ba025c673845b0c22133c266842900ce011407680f3029e1cd406681d710cd01ce0038b5d0ade15a43338629082203e4039847d08a6274415f8131098503e642583390b85005e40e887d11360a0c468400781f215bc00b82f1000e04664d78066800f16b42d5854d000e0cd416840658cce104419a83330b85005e00b8eb901f20194716860b056205640cd80670c6618c42aa811919a9019603280171d722d742b4855703b609cc158830913c635f403381650faa0b6c78787ab14ae1c043b187870c3e08b47828a5d0d0223d4444894f1bc21a5252ecf2b11d51a061c38a5d16221a0252ec47307f20e944504a578dd21e647488e1117ae1c2421e83870f19066e2d6854d0336019c4fbc165029d278e4f180f88823199c31a86330b5a1f82184c0f9061211741fb430983b60ac475c8065002e03e42b7856902720c2419d8457160d0c262b4856f01f2005c0ed82b102723ae40328035082227443068b6d0611104675c8065006a03e431a8d010613183465641db9d1a019a09cc41107c60cec680406596ba3a0c7a9401781f23ae42b8856f054238b46508e8d0272005c75d8065066e3b7c52b406583b601942d5855481f315bc07c82f11d760c241508a6d1c5a005a1d2c50715e10c2607c856f05e20c2403381d902ca2c8c6b6833e86133d545ae40f996ba3d545ae856906120a8407c8e2d08a619ec30943098f52119c2ab8b4d074a19ec4fb89d11ea63a4c1848d451e1e1e443c985890dd22b7c61e8e10861325a447a8941114e2224485894f04660c221d2c7a908ce026c23e845309260e947378429099a185c1398f0514ba23d456988dd1262222448f8a67888a3a8a52ecb4d14ba1e44312858914cd297674986e9151a37545eb8a5d1c210e9615a8169074a117c5a24c5f930623f44728939115e07dc4484b2d9b6a2cfa56ecb2d11d5) (ReplayFast.packedGroup 6 0xd8e47c88f1071623ac32f88f511da10f41c388ef0e821e6439d836318e90e2e12e83431d52018c22b89d106ee14cc01a83b3075e0f843ba85e314c109761a18ea911ea09746ef87350716115c3ec83770a6632743eac3b3075e0f843bace5b14c10e2e44c838b119d1cd61a18899119e377c47a8ea908a6124c1c5470791da20d4477425d919e0d0c44c8ea911ea14b412e8b1b15e623ac22d8f0911d909761a18899119e37a445a87070ce623a413e867111e22d3447f88f502fa0972383cea911ea0d0c44c88cf13a20e2e47688eb18123c221a1c343056a377a1b1c47311f90d0e3838ea911ea1f6447587350c7623b41a186650ce619c447f8b4d0f6a23c21a1cea911da1cd431d87d911d623d438388cf11f20d0c47886670cea0d8c47f887b0b122c5463d87908687127447c87350c763aa43ec88eb0e0e10f41c5868b11de3c5c1a1438b91f20e2c47a4735956a3aa2383cea90a6a283c1548c351da23c5c22988eb0c7623b4383872f88a623c447688ff090e23d4475838708763aa439788f7000e106426a472f964a1e443cc8a8d086e0814275472b88e619f2383c8f11d523b4431d8a0f08760aa447a868b0d4e23bc47c83210daf2b0c62a46a78cca32aa33ec4830e56315232fc65b11f910b6216852d0c9f116c674442d91f20aec47a8ce70fb20e2e24e8c5b11f90d8e47e8f171bc50a8e1c5874e847b08f4336832714860a8c21681091a050a8e19382a306c517be29189ab197d12f63f0863489772d7418f44ab82ba30ea250c95707f225ea24cccbd0156228a23ec66315c50ea654188c28113005c04443899582260a152c6211d890a362208b8a850319345bb40af8cc602ba118c5051e01013e221804e83cf12ec69741338c9e1c1a016c449005903b62d3854e812b25ec04a88ae819f22bc5318926815f0a4c3ff40958d4e249a019c891115e28fc493402f8ad2001c4bf896d127200bc44880af012a197c32287d511ca15a432f863b16ba15bc01988410fc100ce23e865f026618ec25e84bf08a20fbc493872f0bea22bc0198ad6812b02bc49c800712fe00bc4488447129215a44bd896d16ba15bc2ab80950eee1dbc56f89ed0f0a260c37080cf11ca0a1c5a180a9009e120421a892701da244c33781e700fe0b1c45741e78afe18dc18086d681db0df407640cf8ad225ec4b68949000e25fc49c856f16ba00bc04a876f13da1e144c1877715be02bc44884470aae033c2198acb086a1204493837d1cb2244c076c377058e11444578035163e0e92067c939005e001c4bf896d0ade2d742b4897b012a1dec349876f13da033c1808c87064e244c6aa856912f62d7404d80671b5e05944578f3104ad025649c897f1122111c2818c451c42025448940cf813e24e4003897f005e22442b4897b12da140c0678c45122627ec46440cf927200bc44880a7013e001c4bf8447129225b44e280af093a15a44bd850310da20ac2ab87770ede2b7c4cc89ed0f0a260c07685cd0b9e079c34480ce83cf080411587e11cb2244a067c0b90e4a033a076c96d138a1274436882b0afe16344fa8b21017212043f0866f0e4a294448980cf074a343c45740cf87860fea057c939000e25fc0178891088e25242b4897b12da140c436882b0fc62d7407085571a5e255c3ad80af0cfa244c0598297188a17bc3bb876f0ef611c456f89ed0dc21a4c2e189c50096029c1188a9f0b9d02be3ad89570ad2001c697893912fe00bc4488447129225ec4b68b5d0ade02bc3b789ed0dc2170c0258b43013e239452188c8815f25fc2818e21012b2324019c09b1b4d00be2b4897b000e25fc4b6850312922d741468d2f12ae1d6c6c980af01da04bc017860711920a1404a402f927225b443687e30ede1b843a089c5009636ec1c4809f133e1de439f8777142a140c04b845906ee00cc41880cf085222bc017827308de01fc0d985c9094103b6057825b000e25fc1468d930eb6255c2b48d2f129224e44bd896d0a0621b43f18b5d12260a04303876f131e1b843a08dbb1e7631c404b845906ee10a402280ed0e6a019a057c8e5051a001c2b480af0cfa155c5ae8d2f12ae25fc6c981e71cee025c152857f0c660cc419c8499095615540a58da111910a964bd897f12da140c1528daf11910a9648988af1e5a0a544f541e792f625fc4b685031cea170c3c988c915be025c6d78f2c815f001c4bf828d1b2615a46978939129225b44bd8b5d025e0a9404b80af130639d40f38ac1013e116406740af87520c9c15280af0b561554134814d00cd02be15280ae875301c403684991e350a364b6800712fe15a45ae828d0eea0ea23eac63b0c8a212c5254775927210ec22184c3124d0ea622a83a8812b025445743a996ba15a44a4856f0752130e04b847d13a90ea609884c30c7611f41d444c3924e24e44bd8775130611f433784c2851b24e44bd896d0a06197c489809708fa115421484cd06ee019c4938443070e1f5404f804f04e60a3474688ca8fab025c22a847d08520dbc0988809019e00bc13989e907391eae3708b128eb725244ab84831271170e34f875a897718ec59c8d7c85ab11cc16a440f917a17e44a4434389060b9c3cc873b0642075c493432189060fe463a84a708e602ca086c8ef15ba21ec2398a46800f00741638535000e15a478b806702be13641b78419141e)) (q (ReplayFast.packedGroup 6 0x185c595853b00720bd464c40ef8be225841f485f112c220540db83ff163608ec338877501de37bc3c7842303e6282429c84571e4508ee2f88961102a06dc1ff8457147506de69684230de206dc504855f047629cc63f83e98e6a17dc3df423b84761dd40db8a090abe0e1c40a8e870e6a2c4c3cc879107d21e3c5808c9887d303bc6f78dfb0c86013211dc1b71412157c1c380ef1bde205421e865b0bca1d042fc872d0f3208ec4cc8791157e1ee45398b010f1d06de2af839701de37bc40a83e90bf208ec15084e70eea196c378872b024e1cd417a81b70071186e2fb895c8bcb120c37844e78bf208ec40a840b8ce228821f4c815087a11143ba87350ce22e12077cc990be2258440a82b101de0ffc22b8c6e81df20542f8896108460e5c30e8735088a17c44b082b107d2186c20585e50e5a1e644cc879101de3a2c3c78be30c4503be40a85f112c20e5c30e855f08460e1c158855709f214ec2738a7302e605f450480ef185d18763398b850c9e14ec60445e588460fa4528855e82e327740b843e98de20fa43ba848308450fa62f889610bee0fa22afc55f081720542f889610a4a17942ce878f081619043218775021a37ba205c5f112c218742058dee8c3b32642f2857f102a16743c785f112c22104504830f0c4a1e5c34982d30f4209cc15b87750c3a2f9439a45e58be225844208a09102a1e6c3c785e50c7619cc3388def1bf61dd43db8735024e09fc3788ac70f2e1a4c30e83468f6f17c44b088150a4a1f6c15b88308bcb1e6c40a85f112c214942ab85e507de219c3db88150be2258429289c319311ede3c787350eea1ffc1ff844b0f6e1bc23ffc5f10cbe25823dbc841141227e439d87990aca108a3cdc8150be2258429285570cca17943cd80190ffe08ec4e187b70e691e6e3328b8f07c61e6a3dbc8150be2258429288410ffe08ec4e687b70845219e40a85f10f422582431c66b15fa1f84318484b94622aaa420c8150be225842d088318bf208ea3ffc2451931157e4ad855f12cd1ede50487a10eea2e446f7440b902a14944e68c9887d320541f4852502190fa63df881508a61edc01a8a73140e282439a895b0ce6155c2118c7f07fe14e42058b4914b60fa42f247cd98fe24ba3dfc5fd12c21efc15b8c988f7f258440a8cd113821f6c595863b0cca19cc27c853b0f1e2e8c01c82f51aa51dd64a6855f12a1108e499855f125d0ffe490855f12390c96191832500150d36595803905eb026422d8b85189619c462e423b9be62302077c323064a002c6c380ef04760d346b083ff084610941ea423b999a02c44df40ef8ce60bd411d8a5f140e03ba39ac88b0abe221a35ec7e10c6d19b62ce851d176a19b454d8a9d0ded043e08780de892319bc50b431189220c4431343cb8a522a945be43af81560d0c39e41618a3e115c1bb83af07660e3c3ba410d88a6282a013cac30ac900666ef8027003204345cc87ed18110436013810d056205843d08f4f003204341588161004e1e8447e8de30a3e114c1fb88ff092623ac47c887b119e23bc4768dad088a0f2a24cc453049e05ac2698ac908510dee26b816f82ca019a0b0c10d056223a400c88cf004e058447c825f1d51058643d88f106f623b40d688ee821b04340138cc51d51043601387ef11d60b4c47c816111e20fe456e887b0032233c1bd863b021a226429588ed02de23fc3e684870e761cdc3cc89ed11fa2d9c3d2837d14a905be1bd8027142623bc0d688e8821b009c3f7816115ba23c416988f910f60064467816f0cd223f4474810d11d905be00c88cf033e18ec01387ef11d60b4c47c88f107f20dec47f8ea90a3e3a3451388ed06fa1f342438f1482c3009c22986bc8033009c15081610032109435e4019804e0a843f7872f006e21ec0b082d306f6094c12a81f90e6a10ec22985e302de14ac7928d0514220d5400c416f91d623e447883f902a207e41b788991df605bc5db83790e361c5c67a86db0e7a126447447358542095412981f9193e28142f1816e8e5f0a843f78b9908b62e1460d8c53007207e46258aaf00ae0d746bd41618542009c397845b170a02640b084288e5f009c36ec0670bc70a840c885e28d7b2814754416180ce107c015825304aa2c340b08bae8bc709a4254c9bf08df0454058437b8bc6114c1bd8ddf11fa009c05e851f1bc50dee47e8ddd0bc6114c47e837b0926378a1bdc8ed119e178c1bd8675004e114c64f89bd11f2199c47f863b11d6302443d8dad088a23bc1e5c6dd09510dee46780270bc6114c4de88f908de1efc30889d70c2a23ac27c852b04e622643978c0918d221ec474803111da36b4222837b0852023404d80c5171223f47a786bd07de218c672437b86f6014c1e58b888e5f009c2f1845313ae21ba383c51915e1178e2f188fc8cbf115c5be45e391e211cc47744b1966210ba216c57f0c4505b60a4816c87c319ec5c24343852600c450a84b1173632f212ec45f0e89009e75488f50686226412e8027140e0a9c5ea88f10fb223e4216887b0e0e23aa1b1c53314c1009e47e8ddd1d520d8c1f0866711fe18ec229838b11f20d0c47a849311d600e447788ed070e12343c280730f2221ec3cc8027013e10e207cc0f908210f861b1825d08a6288c6ef438b8a5a26ea1b1c8e904ba3aa4478865f0716377c15083630a5a02f425a86650e5d) (ReplayFast.packedGroup 6 0x19f449a441188020fdc20888ab0a6a3532208c969124618b463f8934880314cc70a85330a520fdc30d85330a520fdc2c08de487ef25b44bd858112e90f3628f8d5a876339d44b6438d8a3e13521a8c66f192a12f2199c3331b450cee241890486671ea40328d3284eb122c24786a484bb1d343c2422386ee14cc22b87d4843f2ea426c84d50292176c5704205947e0814531410b9196042c65141378fc2172c005410b857e042c45d88b3116e21dc3f788b9026e019478f88bd117e231c73e8483024e069e1fc828c826f21dc45988b70fde22e422280a9119a035409b86f5117904de31d864d170e231a085c89511660afc53f88c310ee1f6457b88b881f32a1c34386d081df114c6014095916e1884463864d116e230c459827516e901960778667012a2e0c229838b0012097430a82bb07ee14cc29a89d701f2042c03281371bd613e472885f91172092c44a413780ca03e40778667012a2e0c229825d0c2a0aec1fb85350a6613145d988b70bf23942032c667012a0974229861505763c3433380ef08a6025412e89d71bd603bc08580f908a60e2c04a80090cce09741fb85350a6613e403288b9112a092c465406581de114c1fb8535034e114c077838b0cce275c03283330b6e15fc07c809517060fdc29985350072185413984f90bf2249c6d488e5070e1d4c0be868f0dde0c041308635013e1f84404821f01be0b62085c667012a019412e8bf480cb03bc33380951706114c30a82bb07ee14cc4eb838b00ca104400381590aa2088a07cc667012a09746784095812a03e4314866708a603bc30a89d7071618c431a883d06a22fea07cc45301de02541848c690c52199c1fb85350a66275c1c584811576376c2fc8740812b03bc22983f70a66199c4eb838b012a019420880f9000e0cec2a887e1026d0256333845301de185413983f70a6a14cc27c89d707160254498891f12ce25a4444890b114e08cc0188445071a2374054832b0cb20ec4199857f0216374a1d8c8dd121600643848a3519510e36333845301de275c30a82a11bd50256077845307ee14d429984f90cce275c1c58095121e24044818d89121a21f444d8581070e1d4401884450e9e1aac271848116260fbc46884b900da16dc19c86bc812b03bc22983f70a6a14cc333861507160254455889f113a22a443a821b070e1d443558b13112e0a8419ac895034f17e4457409581de114c1fb853509f2199c4eb838b012a24cc49a8e5d046624e42fc86591176374c5118e1d0ec50256077845307ee14cc27c86670716069c04a8923124e160411985f90cb222e46e98a230ec63cd44694095834e03bc22983f70a6a14cc27c866713ae0e2c04a8019092a0ccc2bf832b0d12092c3a886ab0c3102561c381a701de114c1fb85350a6613e433389d70716366c19a80951196288c1954095834e0e1c6cd866708a603bc1c583f709f214cc29a8335071a086c3a986db0ea21afc2c08891012a1d740188445048e1204271849b13cd0e3622980ef071625ea19ac5f90496231c51188e0849730b410d41a781de114c1fb85330cce1854490888b18fe237c1508bf4829f17e44ba410b8ec61da435d83b1018e046c5fd40ef81de17dc333838d0216354c3d3814f08a631a42d787a109ce006430a82b504e6288c49388af122624e44728891006211140d3410b9aa6199c2298615056a0fdc5118c69029e0e34077853f0b4a168c2ee87e100161304085853d0f15088e3f0800b00de0f320a7cd53029e0064333845307ee13e42118401071a0cd43f085b10afe1dd4077414f892e0e3419a87e1043e088c31780ef14e2199c229861505a2092c0a742e185b60b8416880188803114c200433588a60cd4200cc691aa50cd622984230cce2df43e1878f071a15fc0778735136e0cd420084b904ba17dc6a547358cce114c1fb84f908462df43e1838d0f1e15fc07780190f3603e439a479b907a354c511833a8f1f199c31a477594461cd62fb891311ca25b4457879f16090e3607787350cce114c6a98a2307191cd66a9845318d203bc39a85f712251cd63cd89391aa61e9c3cd8667066600642298a230eea31a40778615056a1e3c73487a10e6a12044938a6711211e6e2fb80ee8f1f137c3c5c5f71d411dd66a9866708a6185415a827307ee288c3d38c690666006407787c30a5217dc3c58411122625b4457897b11ca0c0c3ba478b8cce114c6a98a2301de17dc47284531aa60fdc29480ef0bee25b433387c30bee25ec333845307ee185415a85290f4e09cc2fb86310fc2087418085550f15053e0a780668f1722bc3bacc310dd626646bf89748e8322cc45c887715ee225239ac637067604da199c6330c620ccc3f046f18c6239243f045e58bee25d224bc5fb01dd125633383310fd23d2431982ab092e1f8424a821f0bc903be4b18c9908a6199c6348a230c2a242446d82b5114a258c378895f0cb21cd4273806512b625740778ebc8e6b258c2298c6912121bc44af86670c2a0ad44528a2311b61e9c44380190bd21c043748367125d1bc633384530c2a0ad44528a2311b61e9c44389bd0f86256c30ec7cd1239186669d89348bcb385c5f4455f9cf221dc14188b28a7b199c70084bc89cf199c5c78cb90fc1108e22e853d07ed0ffe2958a2e87d329f417ac78b133908ee33884530c3106de22d82ab1b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x13c40b9837d041e225c44a88a107e7120c36f420f87f215fc1be851900620e7c388898f07220f9c31b8301167e17e410743a592522f3c44988b11276239c1fc844b0a3200c405482610e320e7a1b8c0af01ae15fc1b082e909e205cc506837d04c6053c5028e8b087624a45e7889311620fe428c8031073e1c444c7802b05d50d8615d87da85d3053c0578d7102ae0ba46b742eb9276399c47342e99406354a0abc96514062302080c39f13b62a1a06bc3f70202098c0a78495015e035c5018dea8203098c0a7849500ca208432b80af0b0204040ab87db19ce0af41558c488203122c1318581015e0404211888a820315fc0a78263092a2a14200858112860194410865706c202bc05b81010156248422b80bd11be0904499415784c61604445814f092a01941b081011042055c20080ab1242195c0578b090bf2213c22b8f11017a29220abc14f04c6125405781568203098c0a78495015e04040abca0309150406131814f092a019441085810e721e0c2fb81570e861a4c39e8adf0e761e64445858d0cae0d84057840108f217e442782e90b8a040458483710f7609cc5f388a88203098c0a7849500ca20841b085810e761e6420086570bf2213c499888b12861104241810100960a841988b8085d3250c3eb881f0cae187c16d82e905d6354449988a908821c141f983a481af1004131814f092a0194410865706c2259c4a0855b092e222409389310882120c0d684a311ba1ce43c186c31eba187c23688f505b6035c50d44978bf202bc4278423856e1f6a1b0c82116a211cc2c0894084c7363c0a7897d128a01944a980af12e225ec239862d14060ccc487812704c602f421d89350906128c39c87830d8611b42a280d71eba187c66c88f884c702bc0a7897d1406243c4bd8333128a01944a984730c5a238412cc9350483120c056414f829e25ec0a780091b6202bc12c8bc1021a098c120879906c21b744704361829e18b43108bcf126a11040548c18848302bc6d882591782098c158814f0c5a18840868bcf126a11046a18d390afe1cec3c886270602125c5a58b4705de13c421184730946385408d84ab02d609041b04497829e36c413180090db9098e3108b6484b3053c49a814f0c420d042fc8bd1015e096405e8bdf11c236c430b82730c8618b42bf80a90846123402687910dd21e6413184f50871096631085f917a20d040a7862d015e114c49a8bcf0cf607cc25a88e0829f1884057858312ea053c3ed845b0c220aec33d85f71786053c2c189751b6218844d68b64829f02bc6d88583029e2544229861704e604345e0862104b225d42bf85f70bf22f0c5e8849305420ad45708eed11be22a40b98519006228ac5208a86829f18842c1897516ca188412c814f1782160c4ba80af0562185c21d849b173e125c4fc8942892f160c3108259029e2f046d880af093600dc50082b1092e22a41aa88df0e761e6449985651285126e057814f17820ac422b8616892f188412c858312ea21843eb881f0b1e164477685190062125c38b8ae90ec6126c39e8bbd090e24ca24dc519045e159c53744978b062e7c77680af1b62188412c814f17820ac430b843b0afe2cc41cf414f893a160c31080af068219ec0a78bd1096a237c0f98932829f160c0a741f7888a07da211c9450b06250a200c90f121a1604485420f917a21dc45985651516265a0abc95b12ba16044af40af815e147c0ab8422836b195c31f895100ca25da0abc157015e147c295840109f2125c4a4896312f622bc4938df50b0a161c03289570942339c44880310896127c39d8763041e171c49c8d490936239414185650e5a285438b81b509922eda107c06512ae339c44888af10da20ac3f1820f1272112c24180e517ed127e673889100ca255c4b187990bf6232c49c849b0aca239224bc0af0a3e10047068157092e02bc28f849f0bee339c443449f8a3e3854049851f093e02dc03285f71932383c4a68473125e2de454a873b0f32012c1d184b9813e290a24fc0650876112c6bc8e028937290c2f18028892f02bc28f8496891f114c6344157815e147c0ab8065091e37d4057851f02ae019424bc5f71d01123e03285e51d01055e057851f02ae108e30d897482af02bc28f8e151aa602bc28f84010a5613e42c38e1302ae0f7e45785f71149055e6be8d670072108c3f1886d1292258c493891307f21c1c3b187690ed60b8c36a8ae90e7e1a4c77b8891197a2d8c3e2849f02ae11d423883df1a25108e0ba8e0b0466104477386911c19104601c82e3856e116c6258bf0815f100427c8db107ee1044211848f0a6a00e424a806505c620840578967114e2504485855b08e608cc3488ddb092e2222057c0390b0222a44868b51015e222c2fc88c5092f116c15b8f5317e102be22580ae892b34a44b742e3891e1004208842307ee36c42bf849512de259c3e9885d103625040328a850ab6161c41080190cae11cc67388890896125c30f82e505c639742418a950e761e643828b3a892f1e2439f8c751261125629a8581128634a403288210b0222a42118ce7111620d4499448f88220fdc2478de507ed123e2c0861a8847247c2c08920882336c4208897d0afe108c19386690c65108e316840112460fdc6d8897d00ca254c225894508e6108c4b4448b8bf2213a208c41111c1108e6be890f024e) (q (ReplayFast.packedGroup 6 0x125e42a843d1099122e01e803f00b2016c02e803b091612563e785f710d91006438840110a9122e28f846688f3026441944778ca221b2233c86906e317c443641b786e2260c0db845308ce27c4690446788ee06da175c2eb06e107a64b2847903d22d742338d8c88f30dc41c2c45307150dc60db8371070a11e42958c831796184223cc38503d206dc6b789650a6a001c26b815f00cd11de29a8d5a870b06dc1b889831eb234821b8cd8d06e206dc1c28b270cf63c921b8c1b7070a14ac61f8370870b0e140db82b9187e23346ad84718a6a2f9a1c2c95908b6224c48a81271b3225bc22b8929127610ec1c2898288db0e1c3d544238aae135a203c66f06a20ca42d78bdc880319bc2d3832887cf209c3ef8682865318cc31883290fc10f8649a865712590f3615c8b44874b195c31f83a390e2019442a422b89aa3b942bd42138ef61a4c518822b00360c142c381cb04250d2e4d98ab1091a2a6217ac53303870ac40ed41b785ea06dc6ad8175036e356c2998c3f119a115c1bb87d908ce32742bc83b315f6101c75941b7987e233445882f5036e0e8c6ad8893125225641a5893b12de14340e18bd512fa20d44a543a3987e23340db889305ea2564494893b087a245409389831b32356c1a5896f070b1cac4a5434b84be147c0f48467097506de0db8c091b1906de174834b0a5a06dc4c1434b85ea0f8417483cd170a19cc4be863b05ea2564494893b087a25bc5b883850eda2a521a1c1270526031a17ac27712fa0bae229838b1ab509de4c18d2100ce09dc6b7896505d6059426b84db0c16108467d42eb8b7e07a46b7896508ce2d7213bc98308a609dc5118d2084ef09dc4948d6f12ca114c4eb896f130622c428c81c31126302469041c39276111449d88e701520e1c0e141118222037a13bcd5b08ba30fc24988cc84c70bd42ea422d8ce21f0a10cc62104b622dc46188bb117a035444a8643181a0132107c675167105d64e88175043107a66ad89831a4225dc4be89830ab607a4229809308ce124c4948c69122a0ccc75288b1041e146453e851f140a26b43b1876b063e02f413988930daa1a4c24c88e7006217a426c8a8700320de40b9857b1bf2019a107c1e908a6124c494897d12de14144c18c69122a25dc458824b127507a64ac8d3903d2224c6ad82191b1a08b4494897d116214641fc80310896024c4bb89830ab629ac3b18ae907420dbc121851f041d090e0b784d8845b25dc4be89830ab634e44ac8535056a24ec3098b95095619ea10cc9d10fb219ec15c8035044507a64c18d4f130607a415b8d2083d307a422d897712fa260c2ad8d3912b22814107cb95127507a66ad89d102eb14cc1b0867a829f029c051868281af0ffc50882190485024e0a7802700ca15fc05780d7012605d42fc88cd08a6185c15b889313e222c449d825b09de13c41be817305d61bb435585f7162625942498928838b01c41c84175804e01940a788e7012602bc2fc88cd08a602f2049c02700ca0712013c093004e035c057857f034e26ca049c09302ea009c06b814f015e15fc32f81a71a9e19a4705417582ea024c01380d7015e15fc0d387ed193105d61d28093004e035c13180af0afe069c0f481750bee24fc44381ad11b507a6049857f015e035c01381a71bd9024e01380d701261fbc1508cf31196088c6c141c5829e260a049c57f015e035c0138093034f2a24061c37700ce052426c409384c625d42c2875b1292053c4c180af01ae009c6b3865f0cd2258c47285fb1226197c31d87ef04e6115c4b1886d10561f8c4ab88cb0fda3c4464e8891016622bc37d8565035a0a3411987290e6211d423883ef0e8e1bbc34980c307660d2c0f48e42804f083c057826301ae35f40138933122e24b449c822d1206156c1fc8cef1176108c01b888101561cf456f85f70e0e24bc0e2889e804f083c2bf80af04c6035c6be80270126069c4ab89270eb6128421e84231a9628341be842f0e5a09dc38b85c10ece3be213bc72d15be1c1c5cc88ae834f02bc01381a70bf2108c45f41a7804e035c1d281a70bf22e6460488b8834f15fc13180d7041e0e940578d7d0126009c1f3843d090611cc62b873b0f3212c2049c905120e24044898477067610f463a873b0f3210bc2fb837d141a2422013c20f04c60e946be810103ae024c482890711a221f401383208127098c10783a51afa024c080c957124e23943ad88910166069a049c037041e02bc13180d7074a075c2fc8277068624f444181011142071404943438afe098c06b820f074a35f40eb8343087a120c190873b0f321e3462083a286870e94131820f0afe02bc06b81d70bf209dc01b88d9110a1114200872d1bda07141a188a2818702a413f80c288032c4c1be8a0d1bd90c8621e832087cf2e646048f50874b15fc05780d7005613c2080c26308960fe406b80af0afe00c4149851909de13c41be817302010ba615587da841f035c0a780af041e284c1748371919a057461d8d5a85d3053c61f420f815e035c1b08263029e15fc1748a0d09e20df40b9837104e60a9c1d2866907220f9c31b8301041e24b446c8885123638fc451420f85620d841078e6487e713640a48ba8841f19a44eb843b05620a9c139857f09e205cc506837d068217f4107891715f22e841f988b8841f19a44eb843b0afe28341b08cf10afe) (ReplayFast.packedGroup 6 0x1b7a01dc9571292244c4728891035a24e2006c029001a007c351402990a201ec436884d0296016402d803d00ba00ec01f81190d0a0dc44348029106e01e403e807710aa03041468473088220fc33e8c35109101de1b8886900ca21c40b88029106e01dc432823b056a12aa03bc37110d20194438886d005220dc0d5807682e30dc44348029106e13e429d817080f720cc436884d0296016402d803d00ba00ec01f81190d0a0dc44348029106e01e4428807b10e201942308855109210f4395407b90a20dc44348029106e0af403b88650a761f6a03bc86d00b2016c01e805d007600fc08c868506e221a42fb807710b2141403d417180ee219203dc7d9109101de426814b00b2016c01e805d007600fc08c868500f601f403b414b90da0dc44348029106e0e341d2884510ca0ae429d814b10aa1904745887082970dc44348029106e0e3442283a510ca14ec15c823a82330dc44348029106e14ac08c863b14ee052c436838d074a2114432820f02e1052e08c814b10aa1904436411982961884014883706e221a4295884d096220ec4f88b27087621941278855098203041248737060227b46828a790c4620fc430857f06260464421424f86e221a40148837096220ec2958a52849301e403e80c1167a10aa0a5c86d10e20dc443482491e3e052a124c37110d200a441b81ab856a127a0a5c86510a20dc4434887100ca2154239824903562114438814b06e221a4032885510a200a441b8b991066213412083ff107d09260a5837110d2019442a8029106e01ec02e805b00b200fc01d807d007a15fc2d38edd0ab6174c3b4873f1c7a10ec64141ab90e20dc44348029142620da0a5c37110d2019442a8029106e052c50988448297196c43641378cd6218c57e85a3026d03062418850817f0a7429b8be680d301a434b402988ce21b402c805b007a017401d803f01821a1401488650a0e17e441d884d017e052c22e85f7092621620a5c86510aa21441d2807b00f201f42398483094a155c2b0814a817f21340148865074a016402d803d00ba00ec01f80c10d0a141c03c88490356215405f872b10a106ae02c805b007a017401d803f0d0a01ec03e806510e21624131885082970d8c42c40bf892e212203bc58904c500a624f8029108a1d941d14029833e0d042fc883b005209cc149827d10660d3441f40298bf220ec1c680771d2e32ec16d82df0602210c014883f061e21c403286650c6a18cc59b83ea805329b46178a19029200a203bc5f910760e3402c805b007a017401d803f01821a1403d80770e021bf436a89ed017e13e428685011092216422b8af310e2052c05e8151107e05f40d5414b80b2016c01e805d007600fc0608685101a3b740a58a1d107d052e1508c8c817f1b5435d883b00b2016c01e805d007600fc060868500f601dc03c8bc9036605440b9817d107e0a844df8255013e023405f8478818300f401f805900b6017401d849501820544171807b00ee01f40a5884906e221a428f824910ca024c28c824f179206bc1398173198a185c279863b08760df46eb8c10849f147c03d807d0db21b544e987630baa174431d855713ae135421d84c884930dc4434825f0955052e0a58521018613ca0a5c40110ca213429080c105c601ec03e8377180a3b942ab8e9b064a21a4049865f0fde069c22b863b04e610a403385d3049e21440a587630ebe20ec37189ed04922674438862b05c221b2192cc050aae1004432838f0182054403d807d0a2e0c9436a876308ee175a192c07b00ee2f240d78273050a0a540b9883f108a0c94134440186e221a41d7c5210cbe069c2ed8c04818321b4060849e874700f401f805900b6017401d849a871b196c32183a281830b8c1b88869075e030412a825704e60ac416d88451d2e1c0c4368adf097a0e3443240c186e221a41d7808d013220cc060843b08020ac46348617092e14a4424440185c621b425e8865071a1dac34987630d7601dc03c8845052602fc74b82db14da20fc054884c875f0ebc43283a510d90ebe29287a1139a21b442a865b108903061b8886905c603041c68865097a21b21c6c03d00ba00fc02d803b00b23b742df80930719030604c8833011a0dc4434803d00ba00fc02d803b00b201dc03c87630d760324060827305060a4c04f8251107e21144fd834f10da331424d438d80f601f42e98c110aae156427c84d710b10b8e245886d09561004171845f075e01ec03e82b1140612f4747861710ca10ec260873b0e7a2ba456f85d70aae158442c82f5071a13261b78c20898310ec42a88711b8e121c426445f85c612ac245837110d23a3c26042e390da0b8c1d7c5f110d10b8e436805d00b6016401f803b007a126c22f886d0956122c25e886510aa21140cf84c9109200e424b82e310660ebc2398850899312f40ba44c190da12ac24584bd10ca144428c8859109205d60d385a702e912f602e805b00b200fc01d803d04be126e2fb87ce88bf12ac422848b0f42219422f849b0a22146442c884908ba124a22fc2730526185c22f8832893712ac3d08865108a122c200886d09363a5c65d82db05be0c044218b2300cd10064368401108a0ccc32a865b10d21e8442a44018c76280443486530c7a1002258c5f910d912ae436849f8bf220ea24dc48b00f601dc38087030daa2b7c0d987a31821))) (q (q (ReplayFast.packedGroup 6 0x25ec28b8e210ede27b437085b5009612e46ab43cb8be222442f989630bfa23244728e4d050e1aac3bc8607077713e412143a582d222ba1cdc38d0be217cc4b185fd07360e8e1bb88c900ce059426c82570a5e0114697845108510e6e31d88c9013615e43228da31a5e1144033841f0652325c0b28b5b0fc22f14005438f82de136a1c6c5f10be6258c1bb84db070717c42f989630bfa05bc4644307860e036c5f68ba68703071c4fb42a387ba0a8a1b8c65d154211243b9420b8be22522082c5f114f20f6c644810506e2082c1c043718aae17c453c83db0b06152c3ab87610706303c2e785d30a2a0fec39182fb06e10e0e2f88a7907b63224082838181721c841b8c3bb0efe24e2009c3c500250d36493897b12da14144ba832f138e36cc6da8a071191059e0498166867715cc26e4339882615dc1ea416782ce25ca10ec955126e120c4a34075801601d410e89f684eb24240f9894c847722ec45c8c7f10ed025629d82b50475012604a85f9009101ce44f82751142229c455887500e62272192c17d158a188a13ac8ab0c7e22ba014c02907cd007600e802904e9053e00e8029029d0c6e014801d16750c5600e802906350c4e014885285db00a42b142e3803a00a41c042e1805200742cb42bd805200741c14291803a00a423e4235805208d2144c029181509f601482ec84ef00740148990849f00a400e8c368493007433b41e9803a00a418a41bd805200743794003803a000a0d7c01d0cfd06b600e8029131106ae00e80290d49017e014801d00bd02e600e80290171010e014804282ff00a434d4177805205da0afc01d00521c720a5c02902fd0466483833b120503e62968579063d0306286868880fb22bc472896d124e0cbc57f406384e600f62fc82190fed009617781bc803f09b400f8268804709b42378268804326fc617801f867202c200ec15f003a1b844058021004a203c03e8438803b007440d80c1100e14a400f8803021a007c401801d1036030440380230cd2197a011c01f1006007440d80c1100e008c3fc82b10fdd008e00f88031016204c4178487003a206c06088070a52008c0128b9d08ae0d841e587f1007a1ff200fc6b70182201c405801d103603e43fe81191026007c3f887ed00c5007e00f8021024e09fc22080c6823303e4368801d103603044038023003e117441585f90ff21fb43d08a2d103a208c3fa8a870926144440b40f9803a206c06088070a52115c05e80628183202c00e881b0046007c0a580c1087a111440987f1183a07a45cc88030fea08cc07c86d1150e06bc144827d02a21fe460d87fc81f3202c0d6882f04921b8408c880a8183202c0d6882f02960e5c00e881b004200940d587f117321fd428c80c11026121c5fe8b7e8183052c00e881b03561fc45cc87f50a32116c011801f0042307440180c10a3e2814664827301f21ff20d5c1ad105e202c0d58249891a203a0f4c453029614643fa81e9105506ae405814b072e008401284370e5a285438b82490ff2093c4098b7f0a1e06ac40b424f8296007440d8023003e123c2298803193e1fd4149824e849300944058021086e1cb450a814b003a206c011801f0dbe1ff41248813140e114c4018b9705161fd4127c519150d0926012880b035a20bc01084370f321e44396871702960e5c00e881b0c962dfc2878519102e1fd42168d16835b052c1cb880b003a206c00f8021004a0194407881300fa10f4218872d0e621c5c3568b7f0a1e146440b87f503563c5c50987f90fe2200c1458bac8297208c41581ad1056007440d825f029507a600e881b193e052a0d6c5f7102d06ae00e881b003e009412f88230a320fe43fa8d190735018e03187f882e3268c54340638bf220aa00ec80b00420094407801d02e220bc0af807d00ca10e440987990e76018c31d86651056208c2398a950a0e17e440387f51e221fe2031c15f02e220bc00e8063102e13ec27f81ac80c7203c010802502be01f421c87310dde05c4417801d00c606ac3fa85070a1a06b64118b1b100d06ae30982731da21a620afc15f104d05c600e880f00460084012848d08721cb44cc84eb103e05c441385030a1213f44118807102e15a456c4171905617dc4078021004a123421c872d133220ac01184eb103e007426f8817000e17e41b187f9100e3a9c28687f4803b203c0118021004a0074413807d189a10e203ec48d090606dc0328812803b3abc221880700fa018c26283770039057e2f8882a829717e43fc41198042009421c406380c6030640b85f71055018e031882709f2008c012852d0a66208c08c88130f96030208cc063104e14b4411853509f2008c010802500ca09dc2c484e90ea21aac407848d08710306403843d16fd018e03185f50ff1018e27c802300420094627806300fb17cc40b4063888e1fc421f88130886201c21d837700c601ee04c842909b6301c56440638bea05bc3fc401d89be10ec40b8c4709aa1364033815109be10ec40b8023003e0084012816502be1fe43fa803500f6209c3e8801d00c609cc40f87fd0d321bac66989990a0e13ac0048af303d101ee21d8023003e009421f82910a16204c0d884c30da215e45ae89b910462a8c40f4079925e221c51288da80ef006402d87910dd217e4596405d8e3e24e202dc98b1256188a02cc18700cd00fe241803d8882) (ReplayFast.packedGroup 6 0x179a001c5f1008a249c2f989630bfa2324020802f06f201ac48980691122113c14b86070ee21dbc4c786e119ae17c42fe88c900d6244c4488297008a00dc2f9896302d2013c046809b00ce015c09f80031ba20a740c281ba800717c402289271122113c3f1820b11ca3934054846b18520dfc04580030039013e0b48daf1b2223941b388fc805f17f446485f10be6258c020816909b617c42fe88c90be6258c020804312f62b544b68045124e07340b4802f12ea335c10d875113321aac3bb860704e601ec2f8892712da2b2c04f83870bfa232444880fb162631144728a430d69010e2988242808317c402289270be6258c3f185fd1192082c45780410086073403f8cd7019215d42b48ac912ea10a41dc83b708aa019c12188911c4204fc28e82990eee25b44cc804f02f6053a064c5f10bfa23242f9838f12c5012e2b9847b009501fe04d857909b605ac5648057009710241ea40438842010402585fd119217c42f9896306f20dbc2df8045007222bc24e8927041601fc4488e2100620a643bb876f0ef6285438b86e10d262edc5f783c307ae0ff439187250706364469b88fd1226010c2ba8bb5065e25b2021c7e300ae24e407087050086017c18281e280ff17c42f989630bfa232422a816f0be222bc2fe88c91836364412b8d3711ca09ec47e82db12262aac181876f0ef6263c3498a5919160d1a025c5f1008a033c49340418be2011449380cf0be217cc4b1804106f20dbc0228927115e25ec025838307ba082c21085f10bfa232412a8d911a6e095c13988fd12260b6c555830704661ddc3bd8a150e2e1a4c6318ba711ca0c1460d81ab11221b3c0188bef174a138454340418be2011449388af070617f446481cd00822aac710827300f7026412a40418bfa17c42f98963008a249c025838309b623240e6820b0eee1dbc3bc8a150e2e263c37086bf00fe0954020845500f5010624e8cd704e617c42fe88c9008a249c0e683dd12f622bc2f98963041617d444880310412032424481b302821c140d6805f03561acc36386c50d9e0044020808702520d0412182c30a82096c26f8182819317c40228927006209cc1ee85fd119217cc2e4823307420e7c35a836900260a6c38588e500be2f844f9407f8ef21afc3bb8717142a0f744bd88af124e258c3f1808d0132026c019889116ba00c414c8975041203241da858101fe06b40d589390e1a1b3c0548b330b922e92025c5f10be6258c2fe88c9009605bc2ab85f10be6258c26d83790bfa23242f885f312c6155c26d807f084234da03fc5f112f622bc4898233052a17cc4b185fd008a155c49388c909ae150403f8aab05ee026460d8d9104ae239447e82db194e1f942a386fd12ea27b40768b151aad01fe2ab820b0be217f43b789ed00fe25d40768d57133a335a03fc7790d7e1ddc50a8295078e17c402289270be6258c3f185fd119217d42ae854700fe023404c806711220bdc09f8031197a032400881230d9a05fa03fc7710d820a542f887e30bfa23241058d9104ae23f416d830704260b3406c831a809717c44578045124e17cc4b185fd1192012c4ba838300fe073426d8b5d0ade026c12a8273155634dc7a1877680ff17c42f98963124e17f4464837900fe15c47a681d30a8223f40768d5701c63584472810513de262a071c913100a3cb203fc5fd119217c42f9896306f222bc02b809b04aa34dc13989391e5a110c4258762809717c42f989630bfa23240b785f10be6258c2fe88c9009601fc21d84551c421ddc56f8f2d136a136a03fc04b0be2011449380e30be217cc4b185fd11920de403f810511ca306c448844f1c4101fe3bb807f15be015c796809b1a6d04162f888af050a2aac067c44319ad01fe4bd87710eee1d5c56f854b1e5a173c0e38cf51e6d012e10583b70772150c02285f10be6258c3f185fd119217d4761807f06f2015c0f081fd03e2095c046809900ce00cc448804b027e27dc47281730142033c0d786c9002101fe10583b5077217c44bd88af093a011449385fd119207340718455127238843b887770ede1d5c56f89ed0a963cb42e78f3d020a080c1138d5700fe239414d8491095a3962071c5f1008a249c0e6820b076e0ee44bd804b01c623920e6c4431271038e2f888af050a082c02289270be6258c2fe88c915561dc43bb875715be152c2e78f3d040601ec66b807f915e249c4488031050a2aac3bc86bf0ede1b843f1870501520c6c01980e3018d012e2f8897b115e249c3f185fd1192306c448844f05322aac3b887770eae2b7c2a58f2d0b9e080c14d82550176023447e8033039a053c66b40458be217cc4b185fd11920ddc1c685570736011422883ad09f2133c29785210a6e01ec4bd896d005e0fdc4578891006a25d466b84471c421ddc03f8adf133223947968aa31ac20df4202404587360e342ab85f10be6258c1bb85fd1192255c02583ad09f2133c29785210a6e00bc1fb89750776113404c8257008a10a21ddc8af12da25ec3bb876f15be26644f68f2d1afe264c2e188e502e601821d6c3770485012e2f8895707360e342f9896306ee17f4464820b0876116449c875b079602fc02580b3077600d42ab83771c421ddc3b7877915be1b8439f8d1b094e0df41f783ad0a5e1484796802f07ed012e2f888af0bfa23242f9896305362da45ae857912ea)) (q (ReplayFast.packedGroup 6 0x13e44b680c91e2e283c1e6808f12f614141638926811f184433880c0807f000c4bf802d12da03243f1843b08ae114c22d8927006e255c49c832f1122143428288af12f62c7448980cf11960a2c06c88e503f611b451986650d6e0c0418689490f8e00fc04786330b3625d41dc83b70295036658e893912ae0aa435389831b321ed41808ce100cd033e0298ed88193354c4b184fb09fe140470a8927115e115c7ac402d800625fc0168d5312c6032422b89270a26143c4578b271c2903266a984f9193e02f430b86fb056e0ac470a87a1018100b6001897f09f200b478b808b172e0f34055838b01832bcc0fd40ab800625fc04582c7124e0f345cb88e513ae18ec78b889112f602ac4c1813d127202a422286f5129102ae001897f172e019404ec1011271022e22b805980ce061c5c6402d805a13e402c8457010f2e3420c83f280f722bc22b892708b62244018893908a6255c21d837d072201c403d819517aa244c2cf863b0c1a19944c18d47085e1cc43cc86ad0f22044c1a1407b82e624e40c888e50eb61b7a02cc02d119613e402c838b15de2bcc4ab8913130601ac278817300ce064447283c90dd21e044a4406b93ae0ebc2ed8bb51cda2e3202cca05115e00b427c897b0a32249c1bb8a611e7213643d78045085201641158ec3079e027406583b280b325240d3857f127229844bd89d70c76232c5ae85a71b1a05d407a80e9133a043416b8797122636cc6e688fc808b298456481751d3500b627c825f12f600744578519075a249a00ec169193e0ad456a842504a9000e2fe85f10be6082c4648963008a249c00184f90bfe181428d85150a1222bc4bd896d02d2014c2de8bb50ad223942bc815d12ea026c48983b9076a08346c88257006e23f416d8303003a0d141138059037d0076472891311fa0c0c3f187010dfe1ba43608c7105920b2c0e4814504ed005655b8e948007082c2f8800312ae00b4448801d11ca01144938449002a0a1c303876f0dc2159466b406987b20f5c1cf402d8be2007447285f312c617f44648099005a09cc14283a504a900b62f885fd119202642f98963005a1ad4030c2af008100b62f88045124e000c4ab8449002a181c3b786e113da082c00e88e50be6258c2fe8ac71aae01a42f8800312f61d6c2f8800312ae082c00e88e5008a249c22480150c0e1dbc4f68ac70ef21cfc370898f0eee2b7c3f18371005a2eac23a81211272315468d82bd07b20a4455b854505c1007600a85f1008a249c00185f312c617f4464820b003a01844bd806b00eb05bc60d406b9226255c224889101660a5c30387790e7e02ac232802c80c317c410580450006005400e8913124e255c22485f312c617f44648053115e0a54303876f0dc20184034c92712ae112449c875b1b76346c2ce837d1e7d01862f88045124e000c4ab8449002a082c00e89130bfa23242f9896300a622bc14a86070ef21cfc35f876f0dc227b42fa8d570d3e0c4410881330c4623f41ee805f0d62018414f82f30b7a36ea030c957112202cc01881b9010d014e2988033853a2f9a00ec5fd119217c42f9896305362da4019801d008100ce7598d60803b17c42fe88c9013202344ab89270782007425080531486018404f8033030a019a029c5f112f617cc4b185fd119202641a0825b1aae014c2f780fa80a717c42fe88c901322244046892708921f8c2f988af0066113401887770ede2b7c38b89ed062e2ccc13589ff0e1a040c0f48314803b01542f885fd1192026444885f312c6023414d8b690af226c43548151040a22ba00ac0030be217cc4b185fd119218ec69786470cc2005414d806116d215e40298099046e08f418f851d032e059400e8d4080a70a6c020ccfb00cd005600185fd0cc234bc2f885f312c6232400a806702ca34dc029801d80aa26c200ac5f111ca000c2fe86610c8e34bc02289270be6258c4648099013622442bc86a90cda22bc4b68c7f19ad000e2f880450be6258c2fe80030c06007400a8041084223241bc88e5115e249c49c80691a6e33d40a884d118e622440188c7f015225b46698173171901a63248da30afa04dc1c88ea10b3a3cfa025cac9083e301c1c740418be2007402285f312c617f44648cd700ce0e3c1218165008215cc28e807f12da364469b8e50808318ec46486451b4601041a88329192e16bc03a40419192150412140158006180431d85f1008a249c2fe88c9008219146d1829b14860184193809f02e608541b2812d0326335c00a896c808317f446485f1000600744578601008a17cc4b1804100d20a6c5b4805706f2012a034c5fd0be2000c31d86490de216942d187e104490106464863b124e0154028816b0aea306c6b08bb5112219244b6803109b60dbc02080690bd607d42138425171101a649383ef08060e8438886e1009e2bac31b404f866e0d22020c8910afe249c49c832f005f030418e8bee803b18ec2f885f312c617f4464801d053a2f9c29886451b460624525401d8bfa23242f885f312c605a43008045124e082c472801d00d22244017804306f2015c035809b1226095c6c882db127223f40278ea306061b9c2358bda805f17c42f989630bfa23244bd8da300d60ab41bc8e2f15aa335c4ba896d0152086c5728aca803b014402a88c902d218ec03580691b4600dc298857904722ed479981bf033a) (ReplayFast.packedGroup 6 0x221c158803f11b600044ec822d1636259413a892e800317dc15b88870562242446d80010f42253432d80ed925e035e4a68909048224fa022c4f90c2e115c4ec82d313c900fe6968d5309f202f422b89b3007e27642d089e4807f17dc27c80bd08ae24741748037110e114c21d84b50c760a8401f895f0a0a256c1aa80d6807f17dc4a68b27163a256c48481270e5624fa019c02d09f200fc6518045006600fc02284f9000622b407689250a1a25ac07dc06703222e32076c03f005a03b46514045805a00fc65184f9008a03fc1d680fa81ff0264159816904a903ee001803f005a328c022816f124a22b4286896b0a3225e42de84f919463b0402b80390132238c5da8d9104aa15a447d8273055e25cc48882c101ee0c0c16f80f101f61f7c5c6894716de08740b98a37037903ee2de805708aa20245568067022e3bbc7794045800600fc0168ca309f2011445680ed124a1464286897912d616f47608057013603ec12a8d37058503ee0b78ca281db13e41d64045805a00fc65184f9075a00fc001888f09f200dc02c8003007e24940168ca302d2238c27c896b0382141413982ad12f22444022804d1b2223ec1818f13126d0356001891112f20114651804d1b2223ec471849d16de216c37f878308463d72026c09b134101161bc833a807f00fc75c802d007e011478b85f909f222dc43b804d070a22fc32d812701aa10ec22b88b911762dcc05688b30d4e0bac07680fb094502b632d80ad01f711cc45e40ed8e761cdc3cc89ed0fce1e94461857f1a2d035678b85f910ee22dc1c288bf141e2bcc45982eb03e622ea026c03f1e2e00b42fc8877008a22dc19980ed00ca114c0db8a0f1166035445d879d0dd21e4402688bc81db0ccc78b85f910ee22dc45f88bd08e622ec22080c99e2e21dc09388bb16e6090425188b30e7630d43cc88b918aa10bc4c388c2808b3c5c2fc84f905722c7410783cd0fb21a2c0f3843b036e011445c88c710ee141446180c9116603a645f88bb118e2dcc1fc8a810f321cec4fc88bc81930ae402288bb0d1606dc1e6843b0316345c4d5826f0afe215c45e40459e2e0ae43ec8037167200741ad8ed8807f00b42fc84f9007e10ec22b845308b6011404381c30191021e4e689e1112a22fc45d88771166157c3a08b7301522a044618731171a1bbc5944045807e114c22b802d0bf2011419980870cb622fc451825f01d9011601f845b08a6115c01685f9000601140db810501f63a4c064811301fe03a2089ce930bf2032407d889d11561b7408940ff88b6114c22b86dd01fe146409040ff911a24d44a280ff11c1041622b85f909f219940438105112a22e428688c30b3a167c79f410588b6114c22b84f904be12d409181051145048e09180ed0252143443f8af901fe234a094c8891282237407fc4730481021e48088b701fe226a022c03f005a000c043804481ff143412f890a810f17e421d845708a6116c07f84f9025222e42868087118504a627c825f024603b4243812905ce1e643c882a50b2604b62bf80070a9d04a615081da81db03b448d4123922e143449840ff9136228c44a889d10ea227c12f8127114e038e39588a0808b188422d845308ae17e427c80fb019219ec25a8045113621d444b81f3113d011627c84571d2617e406484530c4219ec25a804501c503a64808519121d038e26b8165171a289c0e286f6808b13e42fc84570192090c22d84f90bf2115c06484530c4219ec25a801706f210942698d9101d21464787403f805a17e427c86110c2e18ec01f8065021a0e2c0db80e306ee0eb444a88c7116e22f42838233118630140d38f390aae22ec2bf8045133a10a43c98adf0ba60fbc1d980cb819600d2071c03f00ca06dc1c584f9021a185c13986110c7600b42fc800301c63a4c0648379017a0adc1bd849901d2048c44d8897061e03fc00c887511420014246844514d1048e27c861706f6126405e8065036e0e2c08682730c2218ec001851917be243c47080ff0032048c2bf81670f9213c2091c8e11c6628e43cb81a50d262daa074c87f113a248c469890104660c3c07480ff9b22026c03384bb00ae059c76d8df881d3240400c8b6b0e021ba41b38916807f13e430b86110c7600b42fc803f01d2032405e82b7056219ec07d80ff022604860eb89168227146444d810590ea228444b84730482227a07fc63b111a251448788e1182e096207dc91b114614644a940ed8a1a253a074c02d0bf200fc07180e906f213e4308863b0ce62bcc05e8617056e03b407c809b04be0bac0338b7102ca27dc4068d9104ae071c2c98019169a0b6c35740ed84be0bac0cc80f90136364400c8b71000a2b343c886e90f32384474887e70e1103a627c8af305d61844339861704e6225445f88b9116e1434461806b09e205cc0338191117a22cc5638a911455038e27c861101c6090c44a88b9043e143446140e389f2090c064c89511721464463403f89f2185c2fc8377075a00fc46183af0183058479c8035008a032c214403f8bf213e41d6889506ee185c13984df0a0e231c72a8af3119a311c10c8cf3116500b627c800312fe00b44b680c9007e0304457850d0a0e25ec070c92706ee2fcc4ba800312fe395448986110ce2255c58d8983075a232c31d896d0fc625241dc83b716be1e443748c47127200d41448eb48183)))) (q (q (q (ReplayFast.packedGroup 6 0x2646048c1b026a1cbc01581ed161a09a403387eb06020cb40db80870126359c5a086250bee1e4c4528ecd1211009630a86dd004a123c03840258dba185403886dd1af200fc17780bb04a607b416b802518d900fe0db89b3003200fc2fb8891124e351c2228c5e807f221c45288db123a34d40fb403391b600cc497403b856e0a8415880010a4a14a428f8e15007617dc44388db121224744d98445006601940db8ab1159d00ce4a683f9006500ee0008529124e0ac448982a111ca0adc4488525003a147c70a89b3088a040403281b700ba2b3a00ec7a900ca35f2000c03f008e007403686110c2e02f464f82730562327415b80011c2a18ec4d98071007617dc03b888711b60194082403b9366258c44888e5122622bc01d8065036e01740d1403b91222394054891312921f8c016895700761d6c05984410aca11d414687290e620fbc1eb87470d5a1bbc1d9834304c2093c1b781a105da132a000c2b7056202f4000808e80e326cc0388065036e01dc493889111ca0174585891280ef17dc089888680e338544d9863b020217dc443810511b501b600e8047007e115c0368067171a106c0a4825480db116c229845708760ac415082b500da0004044406d85420ac4035c4531c2a35f44d9845b08a6115c08085f71022221c06b88da803b011c00e80598832090a00ec03f008e00741d6837b0aae097c01686110c2e02f431d82730562019c5c68243029205cc1bc84211b22095c00c81fd0af61f242bf85a7036e2d340028a3911a2238444b83e911ad011e01f802d1aa6011c5fc8065021a06dc22989bd01de1ea46c7827300b217e449c80ab12260cd40358b8d02e6019c0c888e500ba2a4a035c453137a363c03281b71aa60d8c0d38557081e15fc1f44059807e011c5fc8453137a363c032810d0f5206dc6a9802d117622dc02c8363034e0b1c2ab840f0afe0fa419a405981f600fc0238bf9021a22dc45d80ef04e6114c4de8d8f00ca06dc4598b8d02e62d3c2074047881e12746a9803f00b21e6403d806b018200fc02c879900f601ac374849d1aa600b40b980c307e60de403680fb0dee065403884d7029a01bc77784190c22185c1398087012615ec76181fd01be0b5c61380190c7606dc33d804706c201dc45940878b521552038cd5301860fcc1c88a0d0afe0de40b98d8f066a1274526814d09da106430886170c7609cc03885a7036e2dc433d862306c20d641a9879505a21cfc03b8125119501c631d85571aa628342bf8d8f0b7215ec334862b03fa066c168876118e21e0c16a406d80e201b477e406b9aa60ebc24e8b8d07e6021c49389390eb610f4217837d141a10640358d52810f0ebc01c849d0bf211cc04388b9116e2dcc45d843d0cb610bc219837d013e28342bf859d036e188c3ca873f0946046c093887708b61084066407b9aa600fc78b80590f3201ec05585f9117621dc2b28b19116501ee0a58d5280b3354c3b187910252030c03d8059007e354c061849d005a0fcc19a806701f610640a4818f029a184426b863b0aae022c6c780e90cd2066c2bf89af004d03a60db8b711d5a024c091408b9aa62bbc0358af31342283419f839101d6054c16c407b9aa600fc09480c30f221cec380849d0032022c1f9807b0bf204946c7808701d222da043c64f15de10ec0434125818617e445c84730cae31d445d407b9aa600fc094870101160fcc1b7833500321e443b1849d119601ec6c7812511220ba41b088e51afa244c1818b92824b1274061892709421f8c0b9802d051e00c42258bb70e361ab436d81b10366054412381550452135c4f38557023e049418d89750ae202142aa857f0b4e34e40d4407b9196354c1f98019093a04cc3278bd515de10ec03d875b18be16745064133922603a609981b708322bca045cd5301863c5c0c580e90156022c58e808e81d33c5c24e85f910be21dc45c88b3167219a458e844b01d206da094c03f028204dc19a80190f22354c57081290afe1e1c3b18759093a00b40a280ab03ce363c2fc84730f6223145538f5d0c3e0ed44e7854b1ba60b940e58234828b127458e8c8f1b32333c0db41379aa600fc24e82c5026e05140a5c3af00b105166a98f170f222b84094857f0f0e1d8c39d849d005a02ac0f38d8f0bf211cc3d8887716e6231455388bb0c3e11040dc83b51ba60794064827c828300fc6a9849d033e04da094c57f093a16642d38128826f04dc060cb8d06ee115c06087d8826f0ebc5c64129836e1214091c1b71a72188a090c275110d045e6098934808b21f44828829120500fe46480030fbe25fc696837b007e2444033824308420594746894706ee0de412b8d9104e603ec5c6805905b623ec4718173115a0c0c58186e70dd21b04361870105960b242f4846b08d2057c4bc856912e500fe6968067048610840b283791a6d00ce4a689090cc6049c5bc828c805b13e401685f7006634b46a9803f11b6011415a8f1114ee27c43ed891d0876114c4d98887022e2c74580827512c9045e2fb894d0c7634b42fc895f07f204140ab84870f5a2a041468799023e1cec3c883f513f216d418c83bf0d9606b2082c63b022d01162fb803f11b634b46a9804505620adc4438105066626cc0898065022f204406b411393660ccc2fb890911b625943ce86e90f222ac470341058bee354c6968045056e) (ReplayFast.packedGroup 6 0x2bb459584108097354c15b87db08b61d1431d80990b7e14fc62882550fe605440fc8149009610a47388ac915b601340498669175e1fac76385f712b6242446d8d73134a2292026c5bf0c76354c0db834b0cf62c341778d650bee23ca025c2b70fb60dd41d38c1e808f16ec19e4043933635fa020c96911c222ac3cf8e6080570ddc3ec8533188e10a416380ca805300b43448387087a1d2c3a786c1022e046416483f90cc6151c118401b9192006c69640258b120fa200dc0030002010401288e3003600a4492896b005a019c49b8387008e22b407f888f07a202a45898c4f0e5a05cc4cc89f70d1215fc025809b08420e3c0218b5d005625e2025c8e312d60e1c07f888f16261cc4377816504aa095c6e282731c720b3c78981d51c121f8431c404792d624dc1c3806702ca238c63f8abf111e1d4c04c845500761bbc12b8047055e0bc471c4029800625ac016837708a20b1c49b83ad08520e3c456852f0132026c0be888f16ba0a0c054858b1981006e0b78003004a238c000896b00520ddc1bc89250096026412a8d371b2209cc48888fb003624da025c02900060ddc492837906de255401288e3000225ac016888f104a24dc054838718fe0e6445683f912f214c4001895512fe16fc0268d370cc20352014c00312fe2dbc0128041128e0004001895511c625ac0168243071e24dc10e80290132026c447857916ba15944bc8d7512e61cb429b8581133238c2014c003043a24dc1c7802d0852095c21d82db005224942318b0f01fe05f445640298876155c49b897f0746116430f8d1d111d0096020800312fe00044b5802512aa2dbc0b78c1b111e00a41c7821d1002155c025842904aa095c231829b05b60e8c5ec891080970e3c2ab88010006087449b888f12aa00b404d841b0af22d744bc8b6112e616043ae874f124a0df405f803507560fbc38a40299836223c4bf8b6f12aa251c4b5837706f224944128d6112221984093867d126d00960b78041000600044b5802d183600941bb80bf08a222b401a83ad0852019c1c7852f0136155c5ae897912e616040148d5f1222368c04087630ec22a343ab84e50a9605cc1c0402988a209346508405079e2d4c1ca85ed1c4601bc59a40259836000c0128daf053a3744029809b05b600a44b98e2f15ce0de44d34029800625e44bf855b000625e4492888f12fe251c000896b005a24dc1e883870eba086c263848108ca1d2c6ab8e590f06368c30f402580062494020800112d600b445680250052136c26c89730a8201fc2bc85e10bb2177c214825701e212fc378843b126e12046c08980804b000c4928c1b111e00c44a3800112d600b41b783791ac22444210893707a2095c6c88387004a0e7416d88fb12e61c4c38886c113721b843448a510afe11ac71d8554808310740b7804b01ee010423f403f80aa1c9a015c21b12e500a626d8bbb09b10056018817d050600b466981b1014a028436986d11372263c55f8a97002a15240a382e2804b000c4bf8947000225ac0168387088a092c5f784c712f21c446ab866b137229ec378401b870e0c0c7898d9b111e03fc45640018036232400d80010a3e354a00dc00100360094014851f0a52183c304852b0a4a00ac36e84530832105c20d825304aa33d417781ed007e01842bb85a70aa901862a983d506722d54527405d8aae154c6b3402b8052000428f802500361b74292806a8053000c0008d2d0a3a25e429188ad004a006c290846312fe10ec01680670832105c20d816519f6251c1c7825704e6155c02e802b053627dc4888333038e08cc0308029059e3904416897319ee15fc2a5875514f900a60e3897f0666244416d81fd1a5a23ec6bd857b0a9a330c0148c2a80c325fc199891112f224dc4c0867907d215fc0b389fd1c82395c74c8cfd19c50176161840705de3434399402580360004001845b0132115422c893712aa24944bf8d2d0a3a25e469780251222019c20c8165128e2dbc1c7825718ae155c16d88390e71009604c80608037009400080031a5a1484291851d115a25e402e888f05ee019c0b28947126e01b402382551a6e095c6c882731222368c16182db11f608cc01589f7038e07bc5d7842906de006c04f827100530c045f583448037000c47d82db1b46244409f8925006225e40168071018e0d0c08e895500ea1ca439687310d82285438b8693059a2a1c034839d003603741b6802880eb10d421981dd06fa12046ab89fd0b5e33fa038c6b90d6e1b0437082cd08d610ca036c003126e251c696806702ca04fc0008521124a148c45680310a3a00b4046809b08420e3c2ab8b5d12e60ee41db806d00aa01c4471802b13ee071c03b807504e60a4c128826912220bbc1918aa880ef25cc4a3813f12f21f7c04f814f04da09c41008587049a0a6c08881df1222368c50d83e9130101d606286b90d6e1d5c370854b086a15fc1be84f680e3000c14180a9018a1b9435b81790dc22a04382846b0d3a00a2036c1650a42249429188ad0062328402b827303e227dc0b9802b11c602a4372405d800600940008d2d0a3a25e4291897f013201d401d8273055e368c45689110466238c033816505820b6c02382f111f617a46538701038e1ba44e589f6808f0de4214804187a60e3a01dc09900810096000802d0a3e14a429585250076185431d8e15004a)) (q (ReplayFast.packedGroup 6 0x5f40028003002217dc443828304c202a44d94003805a006c049800d152e1d4c377817d000a000c008c8910506003e13080a91271000e016801b0126003454b8a8d0ec60024002819f006a00042fc800310fa222c43b848f04462d5a001c02d01262a5c546876317fe1d4c377817d050626541308103001e24342ad8dd30b9a08a41eb805f0d921c8c001400f82fa00b40498a970ea61bbc14182610152003c2ad8932801f00b40498a970ea61bbc141899502fa09840818a8d0ec62ffc2fc85cd0b9e0f5c114805f0d921c8c00188c5091e088c71b400387ae0f0c0be802d152e1d4c377828304c202a400186f90bf213143a587570a96003c00a83fb093a088c48b400f82860042006c01b01260024002819f006a0004016896d1216259c4b488891cd617dc2fc855b1186123c111894f123e0fe4018844b14d61d8c5748799073e0e84034836d00261c2c38782fb06e615946404009800a067c01a801b000200b41a08009001e0074049802b001a25b44b389691112156c53e875f0ed227b439f803b139206da01dc96900ca2504111894f0272247a006c02d00020024007801b06820074049802b000a096c40c819f006a05f454b87510ea61aac377899514560c3418581b700ca088c30c8a97151a1d8c3a986db02fa096c40c8233150e29f44d285d5078e07ac1eb800d00761284493403b951a1d8c3a986931ba630e4445402b9c2a39ac6b38749152d003e004800504b6206400d8001005a003c0158b1b1cd605f412d88190682067c01d87530dde09844d9832b01523b9a01dc25b033e3ba4195402b9cd605f40db8be30f3e28aa014c665135208fc1f18d06801f006c000800504b6067c1a0800f0a5a0eb41c2837b01f215cc04d802b005200e602c8b7a805705bc6c84029803606dc18783411b32067c000825b000a0cac0048819003230c416f86e70dd61ba436089990f220b24797854900b5003e6a982bf02161f642fc832a8013067c00d80010012003c003852d101a154c1bd87ae801f0024002825b10320d040cf801b000200b46a98e6b001e1b9c37586c113322a5c2bf854f0ada15ac350809b005200ac03286650f8218cc0ac8a28805706dc1878d530052006401582db0592071c2aa402b84ae07b42aa4029935e0bc43ee400f82fa265451583011bfe06da004c0050682006c000801d005238540048e6b0aa6096c40c817d050206dc03285570056258c0078b1680570d042fb881101da221a004c0291c2a08cc00d8341003a067c12d80050002071c00580190012332c0db80651b7100a600d8341003a001412d8819000200b4003854f06c6154c2bf8029112225b44bd892702fa2a5c01881708053071c1a0819f04b6002c00c804104660022005c1d900cd002616f8ca6800b006c000802d08b6012c770803b000a0aac15d800900ca0e14014400980360014155845b005a00040258ee100760cd405b8bf9001200ac01c85f911861fdc45c88bb16e6002a01cc9270eb625b449c88e5001710f40be8b0e8013006c00282bb04e600b4000804b0076116c77080b7007e00241cb89d10a660d8c0038e9b0cca038401e81b68013107400d802d0002012c01d8bf900ce001415d82ab04e6116c7708335001618442968d7d001200a403080af00a2211c180807d0bf22a9a014c049036d002e01f841d05760aac025803b08b63b8405b863b0c1613540038e9b0cca06dc5b880631ac9001600d845b005a00040258ee10fb2185401c804d000a107c2ca80d101e60424259813a800b00b4000801b0096002c033842100c2006c0168001009600ec3ed8029081e01940db87d90a5a0134004845b0c2a18ec7708335012600142ab80530bf2249c340896c80a722dc1f488ba800b006c016800100961f6c29680930016108401d8029081e01940db87d908b6019c04b804d0012185431d8ee100720cd426d87af1c3e058c02b83d507de12dc069810f05ae00641a680050bf2098c11988b6805300b4000801b0096116c0058067012e01343ed852d0012185431d8ee10fb200e401d833517f219ec207842100a60bfc02b8061012601442ab83d508262d541f2806f0c7204ec06f8301195e286c00c80551196249c489897512da24e416e802880a7058c26d855717720146049819b1b561d8a005c02d0002006c025845b009a1f6c29680090c2a18ec77087d9007200ec19a859501a210a4084839300ce0de426684d1016a103c029800b00ae04c40738bf90cf6105450d801900a209a40428553012601544938913094225b41978e7a80ab17e42398aa70efa22da028c04f0c560882005c0d1021201440e88c5d00ca12dc25785b307da002c10b818c80a7042417c80f105fe037c6fc8267039d013600d845b0c2a00b4000804b009a01542ca835d00a5015601680010036012c22d8ce70c2a19d43ed852d0fb200ec04b806700aa015c1bc8d3100c3001c2a98ca51b86393a02ac02d0002006c025845b00ce339c01d86150cea1f6c29687d902c610845dc8d3080a7116c77087d9007218543ed859501a210a4095812f06ae0d7c0338379099a134405a80570ff607fa026c45b0c2a19d477087d9007200ec20f841d007e165406880f302560d5c23f80b507a609a40b684da80770adc01d404b9aa60264025898500cd012e6a982b708b61d140258e150ce2) (ReplayFast.packedGroup 6 0x33e431d855719420f3c00b801506122c341a781b716e205cc50c8073081a37f469e8af501621a3459787930f2a03f43e9891f129e08bc56f873f01ca092200ac2a105fa19ec3f58331029a005200bc01b0542185431d809b012600040048393000a00b40328c69036e16cc17e8073186605cc0a6801506020cb471283ed0f26120456f8d3d14fa29d200ace171431004e04985f9066a22e445d88c31b1e0e1c00b8a07143d003e1548471001d002e00d852d070a019c0048005000200b4005801305423a32005c01b0a5a0e145ea802d0002001400480110bf22dec3328f45087601640058029081e2fe445c88bb118621dc051857f09062aca008c89112da249c4ba8939065e252422284c7036e019400a857f004e2f54353852d0cca004200bc5f91172231445d88c3049622da00ac89112da249c49c875b1935004e5fc81b7002617e4448896d124e24e46c28d471935002e00d845317f210ec19a8009000a0004016800b0bf222e445d88c310ee2dcc64d8c610afe00467a280288017103c00d845317f210ec0048005000200b43f1889112da25d449c800b001a0edc1dc80a702ed003e507845317f2003c69880110bf2004e45c8b7307510046507845312da0364493400f941e114c5fc843b1da218ec3538669081e024c007896d124e24e43ad8abc801f17e423980c9116d00364b6892712721d6c587400b80120014000802d0fc622444b6892712720cbc4658031086a313c39687310e2e1ab41ce83f106d60c4a004c003000a006c00084570016239461a8035001a14cc004400d80ce006c001800b11ca354c002800d095230ba006c01b0006002c47284571aa602f429c8e15144618ec1508963186a22bc000896d000a2244016817302920534536825500ba0b6c07a8949136609740db80650cd202cc48982930466081c2bf8027135e395a005c01b08ae000c0028001005a17dc0058d531cd6236c4438f11144602f41ef863b0a7238544d98067127e00344df8a19029205341808a6d00ba0b6c1a789091ae60a4c0128345036e1bfc03287831022187a006c00100360014001800b1aa617dc46d8f1100ce115c05e85391c2a288c31d8035054239ac01680b100de04541ca826902e605240a6826500ba10841d583ef001a154c1e78ca0801b02bc53284e4801717e422b87d1001e14cc4598cf300130ddc62340038006002c6a98335058e00240058d8f1aa6001400d8001005a00442fc88c310ee22e445d838716261cb44cc800d1ac50046493800112da0014448800b1aa6002400d802d12720cbc589872d133236a4006c12d0d11002e00d800d0016003e29983ac8017003400d800900160074001825b000a000401b8ed910ea229c00b889b113a22ac44f8c7b1e261cec18781b700ca228419088a2801b006c004800b000600140008e151cd60f7c788800d0bee221c48e890904fe096c01989b300ca3c4c18781b6801b006c00183df1e220004735800b04b600144488913124e09fc0068065027a3c4c4d9400d800a002470a801b003a096c04e400b8012000c12d800500360004247800b1c2a39ac1ef8f11001a0e244ab80051122249c22580091c2a0fe40008e6b003600b4334894913660cbc3ad80a90aca313c1cc875d05461d3c3cc818106d60f141de857f0e422a1431980b900320c0408f80db020d00367358e15091e17dc7078887129a247422589b3070e01e43cc873b16f220445d8400b80360ac424782450012000c12d800500021f6401b8ed9115e228c455889d114e21d412d889f070e1ef458981b70e5a19a456f89990016056c79740098006006c0048b1d066a1d941ef40098006096c002801b000200b400483850a5a003413c8bf9001e22444b6808f127207ec21d84570cca0cbc493875b18b228ca007c5f9116e21dc45d8b7301590036004852d070a0eb401b80cf10ea22bc453889b113e228c44e865b024e1104071400984b6354c4d983df012a2c040db81fb0bee0482001c25b000a006c000819f0012000c00685f70bf2003c484801712160e140be8045120d003e5ce800f0eca39ac30e8886801f08ec461400d9122244c4b68b9d124e31fc49c4003801200140cf80350036000401680031122244c4b6828302fa24e40548c7f04c2249c375845713322a5c1d880651af2088c6a94003800600240cf825b000a006c00085f7001a242400383631e0900362fc800d000a006c000800f12d2222473588c312620bd4247891f129e25042b28473158631d2007c5f9001a000c002819f04b6006c000802d001e19d433481b70022001c2a7857f16e20c92008c5f71c2626cc7398e351d91003e005845713a2379a005c741148a2804158853f000e154c005808304aa109426d400d800a006c000863b001e17dc00686570c7e06dc032894f110a253449689d118fe246a007c01b003a18ec0cf8005000200b4448896d02fa003c522843b08ae0cbc4398938801f25b431d8d5313a216b2001c00500360004016809300060044448896d050605f454b87530dde003a008c63b001a195c31f81b5036e01944a788850506010c1808846801b007431d8e151b1e18b44b489d1091e248c63f83e08007006c0498009000a067c01a825b000200b40068a970ea21aac0018e151b1e243c24782230c31000e016801b0126003454b87530dde))) (q (q (ReplayFast.packedGroup 3 0x221c6a982a11cd601944a6844b13662de45878173003d001e001800b000200140048037003623942fc88b31db2225c46988dd10f200b446b88d5070e111400388df098e06dc007806511c220d446c400f8a5a00e2003c0090006002c469800510f223942fc88b300362354222800111ba0e1c01b8ed9112e00b4003854f071e15fc1b7802e8017001400d800100ce002c0038ca503a2153c6e185530106053440684db06f2108420e8057001e008c15382f9002209c43d985270161004602385ab009d003e1508cfa8017006c0338009000a00040168011001e002c04980130542059467d82510136106c210861509b6) (ReplayFast.packedGroup 2 0x354c00d802d00ca114c634840b036e007434a400b800e354c0018dc1003600047358009000a00b42fb891d0016003c4a6806508a631a40db8e7313660074048893e801f38542fb891d1cd6127432b893f102226cc36b8c74801717dc4438d531cd6002c0db840b129a112c4d98641090e1ed45688b0e8017)) (q (ReplayFast.packedGroup 1 0x3704005800f124e22444ab844b1aa60a8473589b3001a351c587817300450036493889112ae112c6a9800d02e60082007c007001600240018dc10002) (ReplayFast.packedGroup 0 0x168001003600140018009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1529858 : (runProg 6 (evenMask 217) (s1529858,get4 s1529858 0) p1529858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  intro h37 h58 h105 h106 h123 h126
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s1529858 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1110,Z2042,(R u58 Z3064 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4022 u107 107),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1382,Z2382,Z3318⟩,⟨⟨(R u7 Z694 7),Z4090,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1534,Z2651,Z3616⟩,⟨⟨Z916,Z4166,Z916,Z916⟩,Z1749,Z2807,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R u106 (R u105 Z2152 105) 106),Z3211⟩,⟨⟨Z477,(R Z4039 u109 109),Z477,Z477⟩,Z1405,Z2456,Z3382⟩,⟨⟨Z749,Z4108,Z749,Z749⟩,Z1564,Z2676,Z3670⟩,⟨Z954,Z1825,Z2839,Z3899⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3986,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1212,Z2230,Z3267⟩,⟨⟨Z549,Z4056,Z549,Z549⟩,Z1423,Z2486,Z3439⟩,⟨⟨(R u1 Z795 1),(R Z4134 u109 109),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1587,Z2698,Z3763⟩,⟨Z1001,Z1905,Z2860,Z3915⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4005,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1346 u25 25) u59 59),Z2269,Z3283⟩,⟨⟨Z633,Z4073,Z633,Z633⟩,Z1488,Z2613,Z3564⟩,⟨⟨Z876,Z4150,Z876,Z876⟩,Z1634,Z2764,Z3827⟩,⟨Z1057,(R u71 Z1991 71),Z2897,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3956,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u7 Z1120 7),Z2051,Z3095⟩,⟨⟨(R u1 Z379 1),Z4026,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1386,Z2390,Z3328⟩,⟨⟨(R u71 Z717 71),Z4095,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,Z2655,Z3620⟩,⟨Z929,Z1760,Z2811,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1170,(R (R u106 Z2169 106) u122 122),(R Z3236 u59 59)⟩,⟨⟨Z484,Z4043,Z484,Z484⟩,Z1410,Z2461,Z3390⟩,⟨⟨Z763,Z4112,Z763,Z763⟩,Z1569,Z2681,Z3718⟩,⟨Z964,Z1846,Z2844,Z3903⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3991,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1290 u25 25),Z2240,Z3271⟩,⟨⟨Z553,Z4060,Z553,Z553⟩,(R (R Z1450 u25 25) u61 61),(R u58 Z2561 58),Z3488⟩,⟨⟨(R u65 Z821 65),(R (R Z4138 u109 109) u126 126),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1612,(R u37 Z2716 37),Z3784⟩,⟨Z1013,(R u6 Z1923 6),Z2869,(R Z3922 u109 109)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4009,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1370 u89 89) u123 123),(R u37 Z2285 37),Z3297⟩,⟨⟨(R u70 Z664 70),Z4077,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1496,(R Z2619 u59 59),Z3575⟩,⟨⟨Z886,Z4154,Z886,Z886⟩,(R u1 Z1644 1),Z2780,Z3831⟩,⟨(R u6 Z1074 6),(R u71 Z2003 71),Z2908,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3962 u109 109),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1130 7),Z2061,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z446 u42 42),(R Z4030 u126 126),(R Z446 u42 42),(R Z446 u42 42)⟩,Z1390,Z2398,Z3337⟩,⟨⟨(R u71 Z726 71),Z4099,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1544,Z2660,Z3652⟩,⟨Z939,(R (R Z1794 u97 97) u107 107),Z2815,Z3883⟩⟩,⟨⟨⟨Z161,Z3978,Z161,Z161⟩,Z1178,(R Z2192 u41 41),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z4047,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,Z1414,Z2475,Z3412⟩,⟨⟨Z778,(R Z4126 u107 107),Z778,Z778⟩,Z1573,Z2686,Z3724⟩,⟨Z975,Z1850,Z2850,Z3907⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3997 u109 109),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1317 u89 89) u122 122),(R u106 Z2260 106),Z3275⟩,⟨⟨Z577,Z4064,Z577,Z577⟩,(R (R Z1476 u89 89) u125 125),Z2583,Z3508⟩,⟨⟨Z845,Z4142,Z845,Z845⟩,Z1619,(R (R Z2748 u113 113) u125 125),Z3791⟩,⟨Z1037,(R u70 Z1950 70),Z2882,Z3926⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4013,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1374 u89 89) u123 123),Z2331,Z3307⟩,⟨⟨(R u70 Z673 70),Z4082,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,(R (R Z2642 u113 113) u123 123),Z3591⟩,⟨⟨Z896,Z4158,Z896,Z896⟩,Z1705,Z2786,Z3859⟩,⟨(R u70 Z1093 70),Z2016,(R u58 (R u57 Z2947 57) 58),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3966,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1146 71),(R u106 (R u105 Z2145 105) 106),(R Z3104 u122 122)⟩,⟨⟨(R u106 Z463 106),Z4034,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1395,(R (R Z2430 u107 107) u109 109),Z3373⟩,⟨⟨(R u71 Z732 71),(R Z4104 u109 109),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1552,Z2666,Z3658⟩,⟨Z948,Z1820,Z2833,Z3895⟩⟩,⟨⟨⟨Z190,Z3982,Z190,Z190⟩,Z1202,(R (R Z2196 u41 41) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z533,Z4051,Z533,Z533⟩,Z1419,Z2482,Z3433⟩,⟨⟨Z787,(R (R Z4130 u107 107) u126 126),Z787,Z787⟩,Z1579,Z2690,Z3759⟩,⟨Z993,(R u37 Z1869 37),Z2856,Z3911⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4001,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1321 u122 122),(R u106 Z2264 106),Z3279⟩,⟨⟨Z590,Z4069,Z590,Z590⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2591 u113 113) u122 122),Z3514⟩,⟨⟨Z860,Z4146,Z860,Z860⟩,Z1626,Z2754,Z3805⟩,⟨Z1048,(R u37 (R u7 Z1971 7) 37),Z2886,Z3930⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4017,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1378,Z2345,(R Z3312 u126 126)⟩,⟨⟨(R u70 Z679 70),Z4086,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1529 u126 126),Z2647,Z3610⟩,⟨⟨Z903,Z4162,Z903,Z903⟩,(R u106 Z1736 106),(R Z2801 u126 126),Z3863⟩,⟨(R u70 Z1100 70),Z2028,(R u58 (R u57 Z2953 57) 58),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1113 7),Z2045,(R u58 Z3065 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4023 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1383,Z2383,Z3319⟩,⟨⟨(R u7 Z703 7),(R Z4092 u107 107),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1535,Z2652,Z3617⟩,⟨⟨Z924,(R Z4167 u126 126),Z924,Z924⟩,Z1751,Z2808,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3971,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),(R u106 Z2156 106),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,Z1406,Z2458,Z3384⟩,⟨⟨Z751,Z4109,Z751,Z751⟩,Z1565,Z2677,Z3689⟩,⟨Z957,Z1827,Z2840,Z3900⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3987,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1213,Z2231,Z3268⟩,⟨⟨Z550,Z4057,Z550,Z550⟩,Z1426,Z2487,Z3463⟩,⟨⟨(R u1 Z798 1),(R Z4135 u109 109),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1595,Z2700,Z3764⟩,⟨Z1002,(R u37 (R u6 Z1909 6) 37),Z2861,Z3916⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4006,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1347 u59 59),(R Z2274 u107 107),Z3284⟩,⟨⟨(R u6 Z644 6),Z4074,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,(R (R Z2615 u49 49) u59 59),Z3566⟩,⟨⟨Z878,(R Z4151 u126 126),Z878,Z878⟩,Z1635,Z2765,Z3828⟩,⟨(R u6 Z1069 6),(R u71 Z1993 71),Z2899,(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3959 u107 107),Z35,Z35⟩,(R u7 Z1124 7),Z2054,Z3096⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4027,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1387,Z2393,Z3331⟩,⟨⟨(R u71 Z720 71),Z4096,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1539,Z2656,Z3632⟩,⟨Z933,Z1763,Z2812,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3975 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1172,Z2177,Z3246⟩,⟨⟨Z490,Z4044,Z490,Z490⟩,Z1411,Z2464,Z3401⟩,⟨⟨Z771,(R (R Z4123 u107 107) u109 109),Z771,Z771⟩,Z1570,Z2682,Z3719⟩,⟨Z972,Z1847,Z2846,Z3904⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3992,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1306,Z2241,Z3272⟩,⟨⟨Z567,(R Z4061 u126 126),Z567,Z567⟩,(R (R Z1451 u25 25) u61 61),(R Z2564 u49 49),Z3489⟩,⟨⟨(R u65 Z824 65),(R Z4139 u109 109),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1613,(R (R Z2722 u49 49) u61 61),Z3786⟩,⟨Z1019,(R u70 Z1944 70),Z2875,Z3923⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4010,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1371 u89 89) u123 123),(R u37 Z2291 37),Z3298⟩,⟨⟨(R u70 Z667 70),Z4078,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1497,(R (R Z2620 u49 49) u59 59),Z3577⟩,⟨⟨Z889,Z4155,Z889,Z889⟩,(R u37 (R u1 Z1647 1) 37),Z2782,Z3832⟩,⟨(R u6 Z1076 6),(R u71 Z2004 71),Z2909,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3963,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1132,Z2062,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z447 u42 42),Z4031,(R Z447 u42 42),(R Z447 u42 42)⟩,Z1392,Z2399,Z3339⟩,⟨⟨(R u71 Z727 71),(R Z4100 u126 126),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2663,Z3653⟩,⟨Z942,(R (R Z1796 u97 97) u107 107),Z2817,Z3884⟩⟩,⟨⟨⟨Z187,Z3979,Z187,Z187⟩,Z1181,(R (R Z2193 u41 41) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z524 u73 73) u107 107),Z4048,(R (R Z524 u73 73) u107 107),(R (R Z524 u73 73) u107 107)⟩,Z1415,Z2477,Z3413⟩,⟨⟨Z781,(R Z4127 u107 107),Z781,Z781⟩,Z1575,Z2687,Z3735⟩,⟨Z976,Z1851,Z2853,Z3908⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3998 u109 109),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1318 u89 89) u122 122),(R u106 Z2261 106),Z3276⟩,⟨⟨Z578,Z4065,Z578,Z578⟩,(R (R Z1477 u89 89) u125 125),Z2586,Z3509⟩,⟨⟨Z847,Z4143,Z847,Z847⟩,Z1620,(R (R (R Z2751 u101 101) u113 113) u125 125),Z3792⟩,⟨Z1039,(R u70 Z1951 70),Z2883,Z3927⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4014,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1375,Z2332,Z3308⟩,⟨⟨(R u70 Z674 70),Z4083,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1513,(R (R Z2644 u113 113) u123 123),Z3593⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,(R Z1718 u42 42),Z2791,Z3860⟩,⟨(R u70 Z1095 70),Z2019,(R u58 (R u57 Z2948 57) 58),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3967,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1148 71),(R u106 (R u105 Z2147 105) 106),(R u58 Z3169 58)⟩,⟨⟨(R u106 Z466 106),Z4035,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1402,(R (R Z2434 u107 107) u109 109),Z3375⟩,⟨⟨Z739,Z4105,Z739,Z739⟩,Z1555,Z2667,Z3660⟩,⟨Z949,Z1821,Z2834,Z3896⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3983,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1204,Z2223,Z3264⟩,⟨⟨Z534,(R Z4053 u107 107),Z534,Z534⟩,Z1420,Z2483,Z3434⟩,⟨⟨Z789,(R Z4131 u107 107),Z789,Z789⟩,Z1581,Z2691,Z3760⟩,⟨Z998,(R u37 (R Z1874 u5 5) 37),Z2857,Z3912⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4002,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1322,(R u106 Z2265 106),Z3280⟩,⟨⟨Z596,Z4070,Z596,Z596⟩,Z1481,(R (R Z2592 u113 113) u122 122),Z3515⟩,⟨⟨Z870,Z4147,Z870,Z870⟩,Z1628,Z2755,Z3823⟩,⟨(R Z1051 u69 69),(R u37 (R u7 Z1973 7) 37),Z2887,Z3931⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4018,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1379,(R u106 Z2366 106),(R Z3314 u126 126)⟩,⟨⟨Z682,Z4087,Z682,Z682⟩,(R Z1530 u126 126),Z2648,Z3613⟩,⟨⟨Z905,(R Z4163 u126 126),Z905,Z905⟩,(R Z1742 u97 97),(R Z2803 u126 126),Z3864⟩,⟨(R u70 Z1102 70),Z2033,(R u58 (R u57 Z2955 57) 58),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1116 7),Z2048,(R u58 Z3067 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4024,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1384,Z2385,Z3320⟩,⟨⟨(R u7 Z706 7),(R Z4093 u109 109),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1536,Z2653,Z3618⟩,⟨Z926,Z1752,Z2809,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),(R u106 Z2158 106),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z480,Z4041,Z480,Z480⟩,Z1407,Z2459,Z3385⟩,⟨⟨Z752,Z4110,Z752,Z752⟩,Z1566,Z2678,Z3696⟩,⟨Z958,Z1840,Z2841,Z3901⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3989,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1269,Z2232,Z3269⟩,⟨⟨Z551,Z4058,Z551,Z551⟩,Z1428,Z2541,Z3469⟩,⟨⟨(R u1 Z804 1),(R Z4136 u109 109),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1609,(R u37 Z2703 37),Z3775⟩,⟨Z1003,(R u37 (R u6 Z1912 6) 37),Z2863,(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4007,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1356,(R u37 Z2278 37),Z3295⟩,⟨⟨(R u6 Z648 6),(R Z4075 u126 126),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1491,(R (R Z2616 u49 49) u59 59),Z3572⟩,⟨⟨Z880,Z4152,Z880,Z880⟩,Z1638,Z2766,Z3829⟩,⟨(R u6 Z1071 6),(R u71 Z1994 71),Z2906,(R Z3936 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3960 u107 107),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1127 7),Z2059,Z3097⟩,⟨⟨Z421,Z4028,Z421,Z421⟩,Z1388,Z2394,Z3333⟩,⟨⟨(R u71 Z721 71),Z4097,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1540,Z2657,Z3633⟩,⟨Z935,Z1772,Z2813,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3976 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1174,Z2188,Z3247⟩,⟨⟨Z493,Z4045,Z493,Z493⟩,Z1412,Z2468,Z3403⟩,⟨⟨Z775,(R Z4124 u107 107),Z775,Z775⟩,Z1571,Z2684,Z3721⟩,⟨Z973,Z1848,Z2847,Z3905⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3995 u107 107),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1307,Z2242,Z3273⟩,⟨⟨Z575,Z4062,Z575,Z575⟩,(R (R Z1453 u25 25) u61 61),Z2579,Z3491⟩,⟨⟨(R u65 Z830 65),Z4140,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1614,Z2730,Z3787⟩,⟨Z1022,(R u70 Z1946 70),Z2880,Z3924⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4011 u126 126),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2299 u41 41) u61 61),Z3299⟩,⟨⟨(R u70 Z668 70),(R Z4080 u107 107),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1502,Z2627,Z3578⟩,⟨⟨Z892,(R Z4156 u126 126),Z892,Z892⟩,(R u37 (R u1 Z1653 1) 37),Z2783,Z3854⟩,⟨(R u70 Z1089 70),(R Z2005 u101 101),Z2910,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3964,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1142 71),Z2063,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,Z1393,Z2416,Z3341⟩,⟨⟨(R u71 Z729 71),Z4101,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1549,Z2664,Z3654⟩,⟨Z945,(R (R Z1798 u97 97) u107 107),Z2819,Z3885⟩⟩,⟨⟨⟨Z188,Z3980,Z188,Z188⟩,Z1184,(R (R Z2194 u41 41) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z4049,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,Z1416,Z2479,Z3415⟩,⟨⟨Z784,(R Z4128 u107 107),Z784,Z784⟩,Z1576,Z2688,Z3737⟩,⟨Z977,(R u37 Z1860 37),Z2854,Z3909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3999,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1319 u89 89) u122 122),(R u106 Z2262 106),Z3277⟩,⟨⟨Z579,(R Z4067 u107 107),Z579,Z579⟩,(R Z1478 u125 125),(R (R Z2588 u113 113) u122 122),Z3510⟩,⟨⟨Z856,Z4144,Z856,Z856⟩,Z1622,(R (R (R Z2752 u101 101) u113 113) u125 125),Z3801⟩,⟨Z1041,(R Z1952 u101 101),Z2884,Z3928⟩⟩,⟨⟨⟨Z315,Z4015,Z315,Z315⟩,Z1376,Z2333,Z3309⟩,⟨⟨(R u70 Z676 70),Z4084,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1518,(R Z2645 u123 123),Z3596⟩,⟨⟨Z900,(R Z4160 u126 126),Z900,Z900⟩,(R u106 Z1730 106),Z2792,Z3861⟩,⟨(R u70 Z1097 70),Z2022,(R u58 (R u57 Z2950 57) 58),Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z3968,Z88,Z88⟩,(R u71 Z1150 71),(R u106 (R u105 Z2148 105) 106),(R u58 Z3176 58)⟩,⟨⟨(R Z468 u73 73),Z4036,(R Z468 u73 73),(R Z468 u73 73)⟩,Z1403,Z2435,Z3376⟩,⟨⟨Z745,Z4106,Z745,Z745⟩,Z1561,Z2674,Z3661⟩,⟨Z950,Z1823,Z2837,Z3897⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3984,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1207,Z2228,Z3265⟩,⟨⟨Z537,(R Z4054 u109 109),Z537,Z537⟩,Z1421,Z2484,Z3436⟩,⟨⟨Z790,(R Z4132 u109 109),Z790,Z790⟩,Z1584,Z2693,Z3761⟩,⟨Z999,(R u37 (R Z1875 u5 5) 37),Z2858,Z3913⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4003,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1344 u25 25) u59 59),Z2266,Z3281⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,Z1482,(R Z2593 u122 122),Z3539⟩,⟨⟨Z873,Z4148,Z873,Z873⟩,Z1629,Z2757,Z3825⟩,⟨(R Z1053 u69 69),(R u37 (R u7 Z1974 7) 37),Z2891,Z3932⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4019,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1380,(R u106 Z2368 106),(R Z3316 u126 126)⟩,⟨⟨Z686,(R Z4088 u126 126),Z686,Z686⟩,(R Z1531 u126 126),Z2649,Z3614⟩,⟨⟨Z907,Z4164,Z907,Z907⟩,Z1746,(R Z2805 u126 126),Z3866⟩,⟨(R u70 Z1103 70),Z2035,Z3052,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),Z2049,(R Z3077 u59 59)⟩,⟨⟨(R u1 Z370 1),Z4025,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1385,Z2388,Z3321⟩,⟨⟨Z709,Z4094,Z709,Z709⟩,Z1537,Z2654,Z3619⟩,⟨Z928,Z1754,Z2810,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1163,(R u106 Z2161 106),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z481,Z4042,Z481,Z481⟩,Z1408,Z2460,Z3386⟩,⟨⟨Z758,(R Z4111 u126 126),Z758,Z758⟩,Z1567,Z2680,Z3716⟩,⟨Z960,Z1841,Z2843,Z3902⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3990,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u58 Z1289 58),Z2233,Z3270⟩,⟨⟨Z552,Z4059,Z552,Z552⟩,Z1431,Z2560,Z3479⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4137 u109 109),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1610,(R u37 Z2710 37),Z3776⟩,⟨Z1004,(R u37 (R u6 Z1915 6) 37),Z2868,(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4008,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1365,Z2280,Z3296⟩,⟨⟨(R u70 Z661 70),Z4076,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1494,(R (R Z2618 u49 49) u59 59),Z3574⟩,⟨⟨Z882,Z4153,Z882,Z882⟩,Z1639,Z2768,Z3830⟩,⟨(R u6 Z1073 6),(R u71 Z2002 71),Z2907,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3961 u109 109),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1129 7),Z2060,Z3098⟩,⟨⟨Z424,Z4029,Z424,Z424⟩,Z1389,Z2395,Z3335⟩,⟨⟨(R u71 Z723 71),Z4098,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,Z2659,Z3642⟩,⟨Z937,Z1778,Z2814,Z3882⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,Z1176,(R (R Z2191 u41 41) u59 59),Z3257⟩,⟨⟨Z506,(R Z4046 u126 126),Z506,Z506⟩,Z1413,Z2471,Z3405⟩,⟨⟨Z777,(R Z4125 u107 107),Z777,Z777⟩,Z1572,Z2685,Z3722⟩,⟨Z974,Z1849,Z2849,Z3906⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3996 u107 107),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1309,Z2243,Z3274⟩,⟨⟨Z576,Z4063,Z576,Z576⟩,Z1456,Z2580,Z3501⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4141,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1617,(R (R (R Z2747 u101 101) u113 113) u125 125),Z3789⟩,⟨Z1035,(R u70 Z1947 70),Z2881,Z3925⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4012 u126 126),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1373 u123 123),Z2329,Z3300⟩,⟨⟨(R u70 Z670 70),(R Z4081 u109 109),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1508,(R (R Z2641 u113 113) u123 123),Z3579⟩,⟨⟨Z894,Z4157,Z894,Z894⟩,Z1693,Z2785,Z3858⟩,⟨(R u70 Z1091 70),Z2011,Z2911,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3965,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1144 71),(R u106 (R u105 Z2144 105) 106),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u106 Z460 106),Z4033,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1394,Z2418,Z3372⟩,⟨⟨(R u71 Z730 71),(R Z4103 u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1550,Z2665,Z3656⟩,⟨Z947,Z1799,Z2832,Z3886⟩⟩,⟨⟨⟨Z189,Z3981,Z189,Z189⟩,Z1198,(R Z2195 u59 59),(R Z3262 u123 123)⟩,⟨⟨Z527,Z4050,Z527,Z527⟩,Z1417,Z2481,Z3432⟩,⟨⟨Z786,(R Z4129 u107 107),Z786,Z786⟩,Z1578,Z2689,Z3758⟩,⟨Z981,(R u37 Z1866 37),Z2855,Z3910⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4000,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1320 u89 89) u122 122),(R u106 Z2263 106),Z3278⟩,⟨⟨Z580,(R Z4068 u109 109),Z580,Z580⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3512⟩,⟨⟨Z858,(R Z4145 u126 126),Z858,Z858⟩,Z1623,Z2753,Z3803⟩,⟨Z1043,(R u37 (R u7 Z1962 7) 37),Z2885,Z3929⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4016,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1377,Z2343,Z3310⟩,⟨⟨(R u70 Z677 70),Z4085,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1519,(R (R Z2646 u113 113) u123 123),Z3602⟩,⟨⟨Z902,Z4161,Z902,Z902⟩,(R u106 Z1733 106),(R Z2800 u126 126),Z3862⟩,⟨(R u70 Z1099 70),Z2025,(R u58 (R u57 Z2951 57) 58),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u106 (R u105 Z2150 105) 106),(R Z3182 u61 61)⟩,⟨⟨Z474,(R Z4038 u107 107),Z474,Z474⟩,Z1404,Z2436,Z3380⟩,⟨⟨Z746,Z4107,Z746,Z746⟩,Z1563,Z2675,Z3663⟩,⟨Z951,Z1824,Z2838,Z3898⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3985,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1210,Z2229,Z3266⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,Z1422,Z2485,Z3437⟩,⟨⟨Z792,(R Z4133 u109 109),Z792,Z792⟩,Z1585,Z2696,Z3762⟩,⟨Z1000,(R u37 (R Z1876 u5 5) 37),Z2859,Z3914⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4004,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1345 u25 25) u59 59),Z2268,Z3282⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z4072,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1485,Z2594,Z3546⟩,⟨⟨Z875,Z4149,Z875,Z875⟩,Z1633,Z2758,Z3826⟩,⟨(R Z1054 u69 69),(R u7 Z1976 7),Z2896,Z3933⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4020,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1381,(R (R Z2379 u109 109) u126 126),Z3317⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1533 u126 126),Z2650,Z3615⟩,⟨⟨Z913,(R Z4165 u126 126),Z913,Z913⟩,Z1748,Z2806,Z3868⟩,⟨Z1105,Z2040,(R u58 Z3063 58),Z3950⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1529858 ok1529858)
