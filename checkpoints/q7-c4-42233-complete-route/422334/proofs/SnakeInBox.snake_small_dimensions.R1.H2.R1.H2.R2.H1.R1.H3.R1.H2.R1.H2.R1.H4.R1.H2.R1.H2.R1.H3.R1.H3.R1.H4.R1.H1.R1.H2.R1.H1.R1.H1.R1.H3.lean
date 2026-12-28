import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11275395112) (lf 155653) (lf 155653)) (lf 11611234467) (lf 7449862223) (lf 62129856929895)) (node (node (lf 1433759) (lf 136349643374616) (lf 1433759) (lf 1433759)) (lf 1507494) (lf 122609976533143) (lf 1153060608667254972)) (node (node (lf 84628054252200188107194376) (lf 126459138850916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9298023808193998979228) (lf 139103053766861) (lf 3473689)) (node (lf 864779649745649808) (lf 8486430125394151096454) (lf 131407277777095) (lf 3391851))) (node (node (node (lf 565253) (lf 15436144742) (lf 565253) (lf 565253)) (lf 15906250925) (lf 7583965261) (lf 13577312605488510795824)) (node (node (lf 1234000593027235859) (lf 117659824472116) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12953526453) (lf 5973385289) (lf 8658034801)) (node (lf 1269787) (lf 5033746499) (lf 52232909938719) (lf 3350935)) (node (lf 99517145063587) (lf 128107668906181) (lf 132506789404873) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 12886089792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 14698569875) (lf 1859795)) (node (node (lf 117108525670547) (lf 136352327729216) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184553) (lf 136903762026649) (lf 3187075)) (node (lf 10537361557) (lf 55531042054213) (lf 15504023779) (lf 3539273)) (node (lf 10846892702916925472774) (lf 981897982156300482) (lf 8855486620552901755048) (lf 10200743941))) (node (node (node (lf 1679493) (lf 16107315312) (lf 1679493) (lf 1679493)) (lf 8855301943827497320592) (lf 972894631594852500) (lf 141303956185273)) (node (node (lf 10671562903) (lf 131955623329876) (lf 10671562903) (lf 10671562903)) (lf 12953559221) (lf 122610245001371) (lf 3244301)) (node (lf 6375858207) (lf 56630151028807) (lf 130307766132901) (lf 3318163)) (node (lf 10920724715757726105608) (lf 15906480331) (lf 62129722662989) (lf 15301640197)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 16040730831) (lf 62129856897071)) (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 1360022) (lf 999917878962077846) (lf 2097390)) (node (node (lf 119307817394327) (lf 138553766936676) (lf 119307817394327) (lf 119307817394327)) (lf 96718788228421268288176160) (lf 1135028616763703500) (lf 3227941)) (node (lf 11208532131) (lf 12101460473106039095364) (lf 127008828350631) (lf 3375473))) (node (node (node (lf 1613957) (lf 16107233392) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 132505178579145) (lf 132507192107241)) (node (node (lf 14161207443) (lf 12080463924) (lf 14161207443) (lf 14161207443)) (lf 12953526441) (lf 8120901705) (lf 17249050873)) (node (lf 10537361555) (lf 15235326147) (lf 14967038159) (lf 3506497)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 128108608430249) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 14228267092) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446959) (lf 119311307530437) (lf 991317)) (node (node (lf 117110136316053) (lf 119860189937736) (lf 117110136316053) (lf 117110136316053)) (lf 12684976283) (lf 1117012018962530456) (lf 3326211)) (node (lf 12684894365) (lf 125908377182403) (lf 15504007331) (lf 3391829)) (node (lf 11745435815) (lf 5167996997) (lf 1630363545496281162) (lf 12080021509))) (node (node (node (lf 918828892453732484) (lf 16912621692) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557072917) (lf 1540282755513507910) (lf 140754200363192)) (node (node (lf 14429642899) (lf 125358687682646) (lf 14429642899) (lf 14429642899)) (lf 12685058221) (lf 999920078253801626) (lf 3211535)) (node (lf 14966579355) (lf 98531217785703672605851654) (lf 1062977070778040484) (lf 3473761)) (node (lf 101716168335525) (lf 14832738501) (lf 139104396091621) (lf 868357)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 14966972615) (lf 16175194319)) (node (node (lf 663569) (lf 125355600674856) (lf 663569) (lf 663569)) (lf 66524816023605) (lf 48934106603593) (lf 1949918)) (node (node (lf 101715094446217) (lf 138553901154406) (lf 101715094446217) (lf 101715094446217)) (lf 869298094524989600) (lf 1135028616360984732) (lf 3424553)) (node (lf 15235080355) (lf 114912455614661) (lf 1044962122311188646) (lf 3482023))) (node (node (node (lf 581639) (lf 16912539772) (lf 581639) (lf 581639)) (lf 4228243499) (lf 14430150867) (lf 141303419314385)) (node (node (lf 29138736029715) (lf 109964048269376) (lf 29138736029715) (lf 29138736029715)) (lf 16711622825) (lf 119311441764553) (lf 17249018049)) (node (lf 14698111123) (lf 14161633475) (lf 6376071249) (lf 3260741)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 136904835899593) (lf 3506557))) (node (node (node (lf 630801) (lf 14630920282) (lf 630801) (lf 630801)) (lf 62126769446953) (lf 117112149942421) (lf 1024053)) (node (node (lf 7822230220957683957892) (lf 131954818023496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12617859226) (lf 1558297154291458122) (lf 3514795)) (node (lf 14832607389) (lf 125908377247941) (lf 1603340847750348836) (lf 3473751)) (node (lf 127005338427555) (lf 7315529805) (lf 62129722712165) (lf 13422362629))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 101716973625493) (lf 12617996333166656798742) (lf 14020102025498287898684)) (node (node (lf 18143619768329) (lf 136353804124246) (lf 18143619768329) (lf 18143619768329)) (lf 16980091037) (lf 6241869909) (lf 3178773)) (node (lf 4362346527) (lf 118211393167559) (lf 1892455) (lf 3424613)) (node (lf 128105521160357) (lf 5436465227) (lf 139104396091565) (lf 16644087928)))) (node (node (node (node (lf 1089541) (lf 14630838362) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 5436465225) (lf 1080995317645164718)) (node (node (lf 1712273) (lf 138549740404776) (lf 1712273) (lf 1712273)) (lf 35737953443865) (lf 5973401625) (lf 70926889590849)) (node (node (lf 7969714099905612644488) (lf 136355548954736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1153027619828400288) (lf 6376087583) (lf 3391797)) (node (lf 55528088969251) (lf 128107132035271) (lf 136904835916005) (lf 3252619))) (node (node (node (lf 1630343) (lf 11275477032) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 14698602707) (lf 8892402629997261095088)) (node (node (lf 83418980840616371454885892) (lf 125357211287616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136902151184565) (lf 119311441666201) (lf 141304224686273)) (node (lf 4093911069) (lf 42336097181763) (lf 12987084340327049003040) (lf 3375433)) (node (lf 8412526040113757855876) (lf 58829979607107) (lf 136905372803241) (lf 1106053))) (node (node (node (lf 1417361) (lf 15436226662) (lf 1417361) (lf 1417361)) (lf 132504104607919) (lf 121510330671253) (lf 13724936103171109584948)) (node (node (lf 47830836387863) (lf 119860995244116) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311925) (lf 122610379350171) (lf 3211529)) (node (lf 2080595991) (lf 8412670172895966150788) (lf 130307497681093) (lf 3391835)) (node (lf 1384489) (lf 100344827939109294114947140) (lf 68726792478821) (lf 14362001413))) (node (node (node (lf 1695889) (lf 125354526933016) (lf 1695889) (lf 1695889)) (lf 103366442524820) (lf 119311441748119) (lf 139104127525053)) (node (node (lf 84628054144109948558278664) (lf 14630600794) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139101174472877) (lf 8389369941) (lf 3211543)) (node (lf 4362346521) (lf 127007486173379) (lf 196819494158374) (lf 3457383)) (node (lf 8560118009301034123400) (lf 6375989323) (lf 1135039063399366828) (lf 1187975))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021511) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745452195) (lf 14027448523) (lf 62129856929871)) (node (node (lf 1695903) (lf 138548666662936) (lf 1695903) (lf 1695903)) (lf 1507478) (lf 999917878962176198) (lf 139104060407996)) (node (node (lf 88520954929301) (lf 15301689444) (lf 88520954929301) (lf 88520954929301)) (lf 174826577051678) (lf 139103053766813) (lf 3490073)) (node (lf 864779649745617040) (lf 8486466157489704943750) (lf 131407277777063) (lf 3457387))) (node (node (node (lf 1122437) (lf 868359) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 7583965257) (lf 111225898279995991998988336)) (node (node (lf 10134659219) (lf 119858847760436) (lf 10134659219) (lf 10134659219)) (lf 12416622761) (lf 8120901717) (lf 70926621089857)) (node (lf 50029859659795) (lf 13356277955) (lf 14967070935) (lf 3408193)) (node (lf 125905424130211) (lf 119310502109321) (lf 132506789404841) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 13422362641) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1071953480082866342) (lf 8043744303020015894674) (lf 1851602)) (node (node (lf 117110136283283) (lf 138551351017536) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184537) (lf 136903761928345) (lf 3195139)) (node (lf 12684861595) (lf 97926681115943859833552900) (lf 15369789635) (lf 3490125)) (node (lf 96218610196643) (lf 113263389532354) (lf 9150666052579047833768) (lf 10201636888))) (node (node (node (lf 1417373) (lf 16643981329) (lf 1417373) (lf 1417373)) (lf 8855301943827363070096) (lf 990909030104334484) (lf 141303956054201)) (node (node (lf 118208171548823) (lf 136353669906516) (lf 118208171548823) (lf 118208171548823)) (lf 12953559213) (lf 120410684874907) (lf 3260685)) (node (lf 10805829783) (lf 56630687899719) (lf 128108474179749) (lf 3375457)) (node (lf 10920724719606218145800) (lf 14027432133) (lf 62129722662957) (lf 15301910628)))) (node (node (node (node (lf 1204359) (lf 13422362631) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 13893198023) (lf 61030076833839)) (node (node (lf 139273) (lf 116559507521576) (lf 139273) (lf 139273)) (lf 1515577) (lf 999917328870719638) (lf 2097374)) (node (node (lf 101715094462601) (lf 15435907174) (lf 101715094462601) (lf 101715094462601)) (lf 96718788228421268019740704) (lf 995415378645057692) (lf 3162407)) (node (lf 11476967587) (lf 12101460469257547055112) (lf 131407143297191) (lf 3408241))) (node (node (node (lf 73735) (lf 16643981319) (lf 73735) (lf 73735)) (lf 3288719399) (lf 941365585509941392) (lf 141303419363565)) (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 12953526425) (lf 5973286937) (lf 17249050865)) (node (lf 14698127515) (lf 13624729795) (lf 14967038111) (lf 3522881)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 136905372803301) (lf 3219847))) (node (node (node (lf 7379454313395251101828) (lf 14362001425) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416605737) (lf 119311307530389) (lf 991285)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 1540266) (lf 1117012018962432152) (lf 3416479)) (node (lf 14832378013) (lf 117111747322053) (lf 1035953273856082082) (lf 3359063)) (node (lf 127005338443943) (lf 6241755211) (lf 1630363545496281130) (lf 12080685108))) (node (node (node (lf 253969) (lf 92369177608216) (lf 253969) (lf 253969)) (lf 11363464596172608667668) (lf 12617996333166656798742) (lf 140754200232120)) (node (node (lf 14429708439) (lf 126458199326806) (lf 14429708439) (lf 14429708439)) (lf 12685058205) (lf 990912328639266970) (lf 3244303)) (node (lf 14966579351) (lf 98531217821735768159698950) (lf 1044961022799544484) (lf 3490145)) (node (lf 128104447402149) (lf 15906480325) (lf 132507057823949) (lf 1089642)))) (node (node (node (node (lf 1597587) (lf 14362001415) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 16040714439) (lf 16175194287)) (node (node (lf 1187977) (lf 126455112319016) (lf 1187977) (lf 1187977)) (lf 31339638497305) (lf 48934106603545) (lf 2105473)) (node (node (lf 119307280490633) (lf 16107044970) (lf 119307280490633) (lf 119307280490633)) (lf 1153027620096901296) (lf 1826911) (lf 3457321)) (node (lf 15235113123) (lf 119310502125765) (lf 1071984270166769830) (lf 3506545))) (node (node (node (lf 1122439) (lf 10200743953) (lf 1122439) (lf 1122439)) (lf 4228243495) (lf 14698586323) (lf 141303419314353)) (node (node (lf 46730922074131) (lf 116561118134336) (lf 46730922074131) (lf 46730922074131)) (lf 16711622809) (lf 136903762043093) (lf 17248952513)) (node (lf 981871590655615122) (lf 15235375299) (lf 6241853521) (lf 3342661)) (node (lf 6641602578041397330052) (lf 1663051) (lf 136904835899561) (lf 3383707))) (node (node (node (lf 237573) (lf 15301640209) (lf 237573) (lf 237573)) (lf 106114751783085) (lf 121510599237829) (lf 827477)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (lf 1392794) (lf 1558297154291458074) (lf 3547567)) (node (lf 8117414157133615939732) (lf 7822338331541218279556) (lf 130307766132963) (lf 3490135)) (node (lf 15503515811) (lf 6241755205) (lf 68727060930667) (lf 13422862408))) (node (node (node (lf 9961593105864873607174) (lf 116558433779736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 1540282755446259734) (lf 141304224653533)) (node (node (lf 31338296188951) (lf 138552827412566) (lf 31338296188951) (lf 31338296188951)) (lf 106115557138605) (lf 6241869901) (lf 3227925)) (node (lf 35736342732825) (lf 127007486189767) (lf 61029808136231) (lf 3359079)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 139104127590605) (lf 16912449541)))) (node (node (node (node (lf 73733) (lf 15301640199) (lf 73733) (lf 73733)) (lf 15906218155) (lf 7583965263) (lf 1974385)) (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (lf 66524816023593) (lf 66526426882121) (lf 8658067569)) (node (node (lf 7969822186296669536392) (lf 138554572243056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9445602263833815416992) (lf 6376054863) (lf 3424565)) (node (lf 55528357437477) (lf 128107668906183) (lf 128108608659657) (lf 3375481))) (node (node (node (lf 1122313) (lf 12080021521) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 14430134467) (lf 9445818464107209818288)) (node (node (lf 99516071190675) (lf 126456722931776) (lf 99516071190675) (lf 99516071190675)) (lf 101716973658265) (lf 136903762043033) (lf 141303956250817)) (node (lf 6241394717) (lf 46734143692867) (lf 12987084340327048937504) (lf 3424585)) (node (lf 1368103) (lf 120410416455883) (lf 136904835670185) (lf 1187845))) (node (node (node (lf 1679505) (lf 868369) (lf 1679505) (lf 1679505)) (lf 106114751766697) (lf 990910679573217476) (lf 2039929)) (node (node (lf 10256777031044682629126) (lf 125358553464916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723839311917) (lf 121510733439131) (lf 3227913)) (node (lf 4228112411) (lf 1630279) (lf 130307497681061) (lf 3440987)) (node (lf 89462576903014139050622984) (lf 14027432139) (lf 59930565189709) (lf 14362386518))) (node (node (node (lf 1302663) (lf 126454038577176) (lf 1302663) (lf 1302663)) (lf 101167217803412) (lf 122610110881991) (lf 140754468831452)) (node (node (lf 84628054252200188107210772) (lf 131956025983066) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139101174472861) (lf 121510733455565) (lf 3375385)) (node (lf 106113677910169) (lf 127008023044291) (lf 131407277777123) (lf 3506535)) (node (lf 8560118009301034107016) (lf 7449731147) (lf 1080994217999302828) (lf 10200743943))))) (node (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (lf 95669055742114) (lf 14027448519) (lf 62129856929839)) (node (node (lf 1695919) (lf 98967321215016) (lf 1695919) (lf 1695919)) (lf 12349390998) (lf 999917878962176150) (lf 17248936159)) (node (node (lf 101715094462613) (lf 131956697071716) (lf 101715094462613) (lf 101715094462613)) (lf 1581121) (lf 139103053717709) (lf 3522841)) (node (lf 1335331) (lf 1646665) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 1220741) (lf 1106026) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 101553901283135817486237712) (lf 13577380161132323012656)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 12416622745) (lf 5973385241) (lf 8658034753)) (node (lf 1270031589472165906) (lf 13624713411) (lf 14967070927) (lf 3440961)) (node (lf 99517413499043) (lf 128106595131529) (lf 136904835915977) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 13422960712) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 1744981) (lf 1024121)) (node (node (lf 99516339658901) (lf 116561655005256) (lf 99516339658901) (lf 99516339658901)) (lf 136901614182553) (lf 1117012018962530504) (lf 3219847)) (node (lf 14832345243) (lf 117111478853827) (lf 15369789603) (lf 3178833)) (node (lf 11342766243) (lf 119860593516738) (lf 9150666052578913616040) (lf 11274616837))) (node (node (node (lf 1679517) (lf 16644186232) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 14429659287) (lf 138552693194836) (lf 14429659287) (lf 14429659287)) (lf 12953559197) (lf 999920078253867210) (lf 3326221)) (node (lf 14966595743) (lf 56630687883331) (lf 130307497435301) (lf 3408225)) (node (lf 10920724719606218129416) (lf 14832771277) (lf 68727060930605) (lf 15435874309)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 14966972619) (lf 16175194343)) (node (node (lf 270353) (lf 117659019165736) (lf 270353) (lf 270353)) (lf 35737953542185) (lf 1777753) (lf 17181819102)) (node (node (lf 119309428007063) (lf 131956831289446) (lf 119309428007063) (lf 119309428007063)) (lf 96718788228420168508112928) (lf 1135028616763703452) (lf 3375401)) (node (lf 15235063971) (lf 12101460473106039095304) (lf 1071984270166999238) (lf 3441009))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (lf 7449485359) (lf 1080978823360118928) (lf 141303419363561)) (node (node (lf 945840594210685075) (lf 136351522422836) (lf 945840594210685075) (lf 945840594210685075)) (lf 16711688377) (lf 8120901657) (lf 17249050817)) (node (lf 10671579283) (lf 14161600707) (lf 1004422578034032798) (lf 3547567)) (node (lf 125905692598437) (lf 8560262138234951729288) (lf 132506789388489) (lf 3391869))) (node (node (node (lf 237585) (lf 14362484822) (lf 237585) (lf 237585)) (lf 62125695672361) (lf 121510330785989) (lf 1024101)) (node (node (lf 6641530511650192507012) (lf 126457259802696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1540250) (lf 1794139) (lf 3449251)) (node (lf 12684861589) (lf 125907840344261) (lf 1876069) (lf 3408215)) (node (lf 15503532199) (lf 7315497035) (lf 1630363545428901930) (lf 12885426181))) (node (node (node (lf 385041) (lf 98966247473176) (lf 385041) (lf 385041)) (lf 103916265447589) (lf 1540282755513507862) (lf 136904768684216)) (node (node (lf 7895918115861830975622) (lf 14362165334) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980091061) (lf 999919527894007962) (lf 3293455)) (node (lf 1318945) (lf 118210990497987) (lf 1062975421309026468) (lf 3514795)) (node (lf 101716705222823) (lf 15906611405) (lf 132507057823917) (lf 16107217008)))) (node (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 16040845519) (lf 16040911055)) (node (node (lf 1319057) (lf 11275157544) (lf 1319057) (lf 1319057)) (lf 66524279119913) (lf 5973401673) (lf 70926889590897)) (node (node (lf 119309428007061) (lf 16643981418) (lf 119309428007061) (lf 119309428007061)) (lf 1153027620096901280) (lf 6376087639) (lf 3506473)) (node (lf 1017906985415508131) (lf 128106595147973) (lf 1071983720075411622) (lf 3539313))) (node (node (node (lf 1237127) (lf 10201735192) (lf 1237127) (lf 1237127)) (lf 7449468967) (lf 14295916739) (lf 9445818464107210014928)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 106115288703145) (lf 119311441764505) (lf 141304224751857)) (node (lf 1286173) (lf 8338874188302428700867) (lf 6241787937) (lf 3227975)) (node (lf 8412490009117514285188) (lf 58829979623499) (lf 128108474212521) (lf 57349))) (node (node (node (lf 9887797121271134814212) (lf 15302008932) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849709) (lf 121510599237781) (lf 827445)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 1548349) (lf 122610379350227) (lf 3383707)) (node (lf 1302559) (lf 8412634141899923931268) (lf 128108474425541) (lf 3539287)) (node (lf 15503581351) (lf 7315497029) (lf 62129722712141) (lf 14227767301))) (node (node (node (lf 1302673) (lf 117657945423896) (lf 1302673) (lf 1302673)) (lf 846777897163456660) (lf 122610110882003) (lf 141304224653501)) (node (node (lf 31337759301641) (lf 125358956118106) (lf 31337759301641) (lf 31337759301641)) (lf 106115557138589) (lf 8389369947) (lf 3277077)) (node (lf 2214830105) (lf 127008023060679) (lf 196819964190790) (lf 3408231)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 139104127590573) (lf 16912523388)))) (node (node (node (node (lf 172037) (lf 15301927012) (lf 172037) (lf 172037)) (lf 11879686309) (lf 5436448841) (lf 13577380161132323242064)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 66524816023577) (lf 48934106505241) (lf 70926889525313)) (node (node (lf 7969822190145161576584) (lf 138555109113976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4765294659) (lf 6376054815) (lf 3277117)) (node (lf 55528894308389) (lf 119310502125705) (lf 128108608659625) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 12080783412) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 14430134419) (lf 9445818464106941382832)) (node (node (lf 117108257235091) (lf 12885770304) (lf 117108257235091) (lf 117108257235091)) (lf 136901614280873) (lf 136903762026697) (lf 1157563659344281792)) (node (lf 4093878293) (lf 46734412161093) (lf 12987084340326780502048) (lf 3457353)) (node (lf 56627600613411) (lf 120410282221763) (lf 9150666052579048063176) (lf 1089553))) (node (node (node (lf 1286277) (lf 1187946) (lf 1286277) (lf 1286277)) (lf 132504104607913) (lf 8117540287063797563540) (lf 1693423836756377656)) (node (node (lf 10268893331) (lf 126458065109076) (lf 10268893331) (lf 10268893331)) (lf 68723839311901) (lf 122610245066955) (lf 3178765)) (node (lf 4228112407) (lf 56629748359235) (lf 125909316706469) (lf 3473755)) (node (lf 10920724719606218145828) (lf 13758980293) (lf 59930565189677) (lf 14630469637))) (node (node (node (lf 1433735) (lf 10201415704) (lf 1433735) (lf 1433735)) (lf 103366241058964) (lf 122610110881943) (lf 140754468831420)) (node (node (lf 84628054252196339615170568) (lf 136354072559706) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139100905971885) (lf 139103053766869) (lf 3408153)) (node (lf 106113677893785) (lf 127008023109831) (lf 128108608643271) (lf 3539303)) (node (lf 1400875) (lf 6375989319) (lf 1135039063399170220) (lf 10201653272))))) (node (node (node (node (node (lf 1335429) (lf 12885426183) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 14966989007) (lf 62129856897103)) (node (node (lf 927837191354318982) (lf 105564391079976) (lf 927837191354318982) (lf 927837191354318982)) (lf 12349390998) (lf 972895731106496662) (lf 17181819102)) (node (node (lf 119307280507029) (lf 136354743648356) (lf 119307280507029) (lf 119307280507029)) (lf 96718788228421268288241712) (lf 139103053717661) (lf 3195163)) (node (lf 2886000675) (lf 44535120453641) (lf 131407143526567) (lf 3285391))) (node (node (node (lf 1351813) (lf 16107044871) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 114912858317001) (lf 13577380161132188794928)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 16711622837) (lf 48933972287513) (lf 8657969217)) (node (lf 10671595675) (lf 14161584323) (lf 14967070879) (lf 3473729)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 136904835915945) (lf 3539321))) (node (node (node (lf 6198790635083801870468) (lf 14227767313) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695688745) (lf 12544200349672429617172) (lf 991333)) (node (node (lf 117108525703317) (lf 117661166649416) (lf 117108525703317) (lf 117108525703317)) (lf 9150449853405299277976) (lf 977398781112287384) (lf 3285391)) (node (lf 10805813397) (lf 125907571876035) (lf 15504007363) (lf 3211601)) (node (lf 127004935774371) (lf 5436448843) (lf 61030211084363) (lf 11275378728))) (node (node (node (lf 1679533) (lf 16912449553) (lf 1679533) (lf 1679533)) (lf 4094074917) (lf 1761367) (lf 140754200363224)) (node (node (lf 10671546515) (lf 119861129461846) (lf 10671546515) (lf 10671546515)) (lf 16980123837) (lf 999920078253867162) (lf 3162383)) (node (lf 10671579287) (lf 56630687948871) (lf 1062977070778040516) (lf 3440993)) (node (lf 97318121824421) (lf 15906513101) (lf 110016824868412175078228012) (lf 15436128358)))) (node (node (node (node (lf 1597575) (lf 14227767303) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 16040714443) (lf 132507192058031)) (node (node (lf 401425) (lf 119858042454056) (lf 401425) (lf 401425)) (lf 35737953542169) (lf 5973401685) (lf 17181819102)) (node (node (lf 119307817394325) (lf 136354877866086) (lf 119307817394325) (lf 119307817394325)) (lf 141300197728441) (lf 1135028616763637916) (lf 3408169)) (node (lf 11476983971) (lf 12101460473106039078920) (lf 1071984270166999206) (lf 3457393))) (node (node (node (lf 319495) (lf 16912449543) (lf 319495) (lf 319495)) (lf 3154468903) (lf 1080978823360086160) (lf 141303419347177)) (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 12416524441) (lf 66526426767385) (lf 17249018097)) (node (lf 14698143899) (lf 15235342531) (lf 6376104025) (lf 3178821)) (node (lf 125906229469349) (lf 8560262142083443769480) (lf 132506789388457) (lf 3416479))) (node (node (node (lf 368657) (lf 14630469649) (lf 368657) (lf 368657)) (lf 62126769446957) (lf 121510330785941) (lf 1024085)) (node (node (lf 7822122132367603810436) (lf 13422641224) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12617859226) (lf 52233044189259) (lf 3482023)) (node (lf 14832345237) (lf 125908377215173) (lf 59930162274341) (lf 3424599)) (node (lf 11745419427) (lf 6241787981) (lf 1941613) (lf 12885991488))) (node (node (node (lf 647185) (lf 105563317338136) (lf 647185) (lf 647185)) (lf 103916265447573) (lf 1540279456911376406) (lf 2072701)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 16980091053) (lf 1810525) (lf 3358995)) (node (lf 2214846489) (lf 127007083520195) (lf 1062977070777794724) (lf 3539297)) (node (lf 128105521160359) (lf 8707854109071898132676) (lf 139104396091597) (lf 16643981317)))) (node (node (node (node (lf 873787397950718084) (lf 14630469639) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 1712209) (lf 16040911023)) (node (node (lf 1450129) (lf 136350717116456) (lf 1450129) (lf 1450129)) (lf 66524279119897) (lf 8120901719) (lf 8658067577)) (node (node (lf 6789122479188201341064) (lf 16912449642) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1153027620096835744) (lf 6376087631) (lf 3522857)) (node (lf 1351717) (lf 119311039013063) (lf 132506789404901) (lf 3277173))) (node (node (node (lf 1368199) (lf 11274616849) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 14295916691) (lf 9445818464107210014896)) (node (node (lf 46732801155093) (lf 119859653066816) (lf 46732801155093) (lf 46732801155093)) (lf 106115288703129) (lf 136903762043081) (lf 141304224751809)) (node (lf 4093878299) (lf 1613893) (lf 12987084340327049003088) (lf 3342663)) (node (lf 8412526040113556504708) (lf 58829979639883) (lf 136905372803273) (lf 1089543))) (node (node (node (lf 1286289) (lf 15435874321) (lf 1286289) (lf 1286289)) (lf 106114751783081) (lf 119311307415701) (lf 696373)) (node (node (lf 47830433718291) (lf 117661971955796) (lf 47830433718291) (lf 47830433718291)) (lf 35738221977629) (lf 122610379350219) (lf 3178761)) (node (lf 4228128799) (lf 8412670170696942895236) (lf 128108474425509) (lf 3359067)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 62129722712109) (lf 14228168788))) (node (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (lf 103366442524836) (lf 119311441748167) (lf 141304224522429)) (node (node (lf 84626873552489231146975240) (lf 126458467762266) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 139101174472885) (lf 6241869853) (lf 3162391)) (node (lf 4362346525) (lf 118211393151171) (lf 196819964190758) (lf 3424615)) (node (lf 8560118005452542083208) (lf 5302214727) (lf 1135039063399366860) (lf 1187847)))) (node (node (node (node (lf 303109) (lf 15435874311) (lf 303109) (lf 303109)) (lf 12685025453) (lf 62127843418185) (lf 13577380161132323242032)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (lf 66524279021593) (lf 66526426882073) (lf 8658067521)) (node (lf 7969822190145161560200) (lf 5033730115) (lf 52232909938767) (lf 3309887)) (node (lf 88255274414894044026257412) (lf 119311039013061) (lf 136905372803303) (lf 3424633))) (node (node (node (lf 79790579942186610048679940) (lf 12885426193) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452267) (lf 14698569923) (lf 9445818463007429755056)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (lf 136901614280857) (lf 119311307448473) (lf 3162371)) (node (lf 10805813403) (lf 55530505183301) (lf 12987084339227268874272) (lf 3490121)) (node (lf 56628003282983) (lf 120410416439491) (lf 9150666052579048063144) (lf 1187973))) (node (node (node (lf 1417349) (lf 16107044881) (lf 1417349) (lf 1417349)) (lf 7084346957107568115856) (lf 990910679573217428) (lf 141303956185305)) (node (node (lf 118207768879251) (lf 14227947604) (lf 118207768879251) (lf 118207768879251)) (lf 11658900734476825231388) (lf 122610245066907) (lf 3195149)) (node (lf 6375596055) (lf 47834058006599) (lf 130307766132933) (lf 3539291)) (node (lf 10920688686960707141640) (lf 14832738507) (lf 68727060930661) (lf 14630821978))) (node (node (node (lf 1695879) (lf 131951596797976) (lf 1695879) (lf 1695879)) (lf 12416508055) (lf 122609976631447) (lf 140754468700348)) (node (node (lf 84628054252200188107210760) (lf 138553095848026) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100905971869) (lf 121510733455517) (lf 3424537)) (node (lf 725166411895472272) (lf 7896134315035445444742) (lf 128108608643239) (lf 3359083)) (node (lf 11745468587) (lf 7449731143) (lf 1957999) (lf 11274616839))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29265248a4694ab0af43344a499492191c329886510921aa422a867e94a7074c2c84a5182f21b2a527c3c309d92936355867c94971aac33d4a49948e1cae32a8a348da71b4c3954a478c9a21a2522c2a71079290e0bc80fa9483108c34d8626947f025c04a86b1063128f616a8a3b854e09da51cc4230c3928de35384230c4d1c7614f865c8d8f13bc23142df80aa1b8c363871d05bd28d6176883c94670a9413d4a3189de0cdc2314a2f85da09f2516c64710c928ae3298848816b0a9c13d40b38fee1eec04480b3016a2502514c2ed0cfd289e354867a944b05dc374c6e900e5288e173867c944313f42964a1f86c6108c2bb8a1d888e0e2249cc7890f6624e250dc5230d21286615e81fa942f1a944204a1582f214f2509c6ab0c7d1b7636e80548d830a7c41c46bf8d821afa508c36308d1283e18c8840941b0c941ee835884ff062413f827a941710cc2734a098bde267a503c67f0cfa141c4e84a05839a07e24c3c2fb130d280e1f383e30acd183e30781d10b1d28061f4835293ff0fa41ac49fb8a8215aa2f8c9fb0be217bc281806913fb0bec33f49fb8cf619f417c8502928f0a4c01e81008a07140c4a3468f8c261a3a4fcc2f704f127de1b9858c93eb034c4c6498f896a263a4f8c5a10b1d27b6289868a93d70714142473d8f221cf24f4c1d30509278e28a853893b7088c03449b78376163a4d8c2b30cd5266615f866893171b543b985789313155432147dd81a60a0a3a7c7a10e9d1f663d9874a8f9b0afc33547c584a20792381c0d313591b3617f82fd0d990a5e1b18574800300043f7864b01a61f244f580010fde0a7414b801d00361c0c4f84749856a26da389c2b513151b362f780688003034c4f480008d97108c29e44478ee61ecc39c40018d9a0a5c00080d30f9a26640bc8021003a006c08086fb0dfa1c0436a86cb0d9e1d5c3a487130e7a1f143e489db0fb20b543f9867f09de111c3ea84fd0fba145426947d985b2276a3e6c7cd02f2278a3e6c9e3135a1f244ed82d913d91b3606989e90fb20a5c0698021003a006c36689b109661f544cb89890f9927ce173867e9363034c4cc86cd0fb20a5c0698021003a006c4d887d5131305e408086fd0d961d2422384f113121f724d8c01d003626c4367870113e305e408049b18862121c1ad802100361cf41c589b093df0c8c1c049ed8d521fca366c9e30d261f6414b80d30042007400d86a90fe605e408086fd0dfe1b2c36687490ece27b44b387d509f2111a4f6c5130a4614e427a87dc93c30a9c33649c182620b4a14bc2971381270e2f58068937b0bdc33f47178da61c5a14bc29713791c463d08710937b123425589b193c21f4214bc0d3135a1f244e186510fe500064de80d3000212644d882970fdd27ae4c687cc93cf0d3c2b3429793d61f3414b89eb0f9a04844c689e693a317bc4e84297852e26343e449eb803a006c14e81010e071c0c36887a50d4a19724d8c9bd0002126406989ad0f922664090828f136127a6145828293cf1f244d8c9bf13b51f16010801f003625bc15381bb0cd21f140f089b10fa1279609089be93c71ac43e649e193aa199c3e485b10caa1f824efc6150d0d27761ba858c93b7007c00e801b020209ac38c86fc93b31b343b349d78b3e199a4eac2a70cd51f1600f801b0b761f124e9c2b90cd51c663d7871893a317c403449cf8f4a27363b68702939725a43b149c98d9a1e7a4e3c79f0f421c924e2c5bb1301270e35489c1895a1fba4dfc2d5059926f606981790f9a26f44cb87ee937b1f344de86450fe526f609089bb85ce0b324dcc2f705420c524dbc25d063126d617682cc936709cc2b647c583c21f124d8c38b0f8a0d8c0e687e4935f0d4403449ad854e0a0a4d5c6cf0e2526a62fa8068934f07344d2c2a9050d268e306868893430aa4141499f8a0a19ea3d6c7af0f592676259866c933712cc33549998f9a265e1568282932b073414249938d62264615c8668931f10c4243498d85420a0a4c5c25d06352626291868a930f0be4034498585460a124c1c6b70cd5260615e866c8bcf18042f3497f8f3e1e843c647b58f461972383c6b70df30ab433446c5837605660698288824b0ab414340538d5a19ea000c15900a600043da80db0df21b14383812492fb0ab4335497b869e0ec24bcc73f0e2925de2cc86668e7f1b4439f4975897a199a4b9c2b90d7619a239ac7990e69147e28f836708d125c617b831a92df0a9c142496d8d5a25ae17b867c92d31ecc3b9495587be25524b3c431096612124b2c56b0ad20fac2f6806892c715ac2b483eb06a5258630b8413010d257e2e885ca8eff1ecc3bf495d8d5e1a1a4adc549002d25661f0821b00d1255e10182d292ab0f8433d495383fe0b3a4a8c5450c85253e30886ab0d0d1de63c887788d871b0c001494d8a561a424a5c13109cd25262b685670b6606ca4a3c50100d12516354868a8dd31ba436fc0550d8a1b7a4a1c6010aed1afe35f80029283000c02a86bf0f521b7249fc201059524f635486889277086c16549398ee615d249bc20105de0b2a49ac2e1059924ce1ba84828f570efc19a46c380e61b0c3d586e892631ba4039492f838e1642496c0e5090d24ae0e685909253068413d492781921182492c0c904f5248e24b84a9118d248624b88e8923f247c251849711ad247e471848f11e1) (q (ReplayFast.packedGroup 6 0x2540c140478066011a024c033009105fe04a817e81db00d4076435380520d4a130c09704c106e601381b8830302540c041d7806e075a1acc02906b10d560148354836f009c0db41b5804e06d20d9c02703652bc61ee8af0941b00a45064b418b6619b259fc1510a222cf603383008f2318dc204863e8f071e443c147a183760d6c2c8471b8f421c6a3c0c7af0f012cee0ff8242967305a416646e78dce01ca59bc21b04092cd620b853c96670e341c7831d06852cc627a88d88f1f1e3c3c887688e771e8439d838c965f0b541654b2d8ba2237a595c18b036d2ca60c782ca964f0d6c2c64b25842e0b2a591c5b30cd12a7630e8773953a1dca590c34d0acd2c7e1708310938701cc37386d68bf317b44e145f78bee019c2fc4b1d839a0a0258dc1d305112c6603280630bf525562728227028625540344a538a92294a58bc23f04092c56283850500d12c4e28d853d07e611a2588c30f05012c3e3578666961b108c30085d30c392c2e13d8277029a033a584c0e10505258e4b180290ad52c1e1f3842a8b7316e452a4b05834615a2580c5b915ef0ac4334472b96021abc3958af71607184c3444b018a52253a57fc0250052118257ec5ab0add2bee32b865511b52be621884b308bd1cae35785870cfe2ae4395885495ef2bdc01a803705112bde0438af58a561a2a579c82d010d0cc627384e906620f0a373c7a90dcd2bc619283c295df00940a689d08d9b1f8c36688a494ef0a2c53b4aed8d261a2a575c2510c4d256e04c809306b60d8c4ad4a8d86c62a324bdc4bd12f51dc63d0877095d30bb413c46ff8f421bfa573c69f14b52b96358866a95c71aec4eb4ae18d76274a56fc7a10e7524ce2588932951301dc02c8a8895bb1de42ba4adb8d561a2a56cc5430c852b5e21c864295ab06bc2b64ad3814e0b32568c4690aea2b3e3bc8750959b2b0c3934a79892a29e2565c9c90cb92b262cc858e958f12bc32e497b8b6225ea533ca670cb925ee04c809312f52b16354868695871e443c74ac18d52199a55fc36308460e2255ec07700f2150430c4abb8862190a55cc5e90132025c35a8ab78b5618fa55ac43109052ac62a081af0b3a15aa367c6cf0d0d25c604b8095057225c2556c011002a110a375c6eb00e52aa62cb856693cb27942694a6382420b32527c6cf0d1528860bc86a50a72283e3cf865c93971ab434545878d9e161c345476b8eda1daa499c4311265256e1d488448dab10cc32145878b0e016c02b86d50d56143c2888433059601dc02c82050326190a36ac5870d9e01dc03a805900ae1a4416582cd0daa04cc00882048dab136c09886d50c85161e33b86cf00f2016c02c80570b0e0c0435985110a1e10cc34886430daa1d2e0098131149d1b5603c807712b618622c3c05700b619dc288850f086621a436786910c862a8403c80770d5e0a9c14085870c311b3e277851314c61b3c4268a0f139621845548865155a21045108a9b106a26b424c8ab101a61d8c36a874b08d928865568a2100ea016402b8301059a1364099801100ee0164559c20505952a6e04a8093057e130454d4ab1812a024c29b8539084605e44228835097a0afc54d4aaf954a14e2556caa9155728fc4324aa994422a9a551c5d310b9272e510886913961abc55049cb941e288443486cf109a298c28984ef154621045538865139616ac32688549397026404b86670c7a123426084bd0bfe183441a884510b205e41b18539139615d2553c64510d12a963ec8762954721a404b809506320ab4550c64510c9283e5108869141e2a7e34b8864941f1a4c5108869012e025454f869f141d2a7e5108a9f10d128863678a6300f201d45104a9f8d3e296254ec7b30f112a6e064811e9533025404980e5152f0acc08e4a9594ee2102546c85d14d318042ba4a2d8d42108c25485368d9f28b4430805700b6148c2878a630a2613bc54688650d5212cc33586670d9e215432a8a448da31b443b546cf8b3216c42d98859108a20e452c84230d4e094454a878f0d9e1da429b84ab14d12a563128a938c022172548c7110ecd2a3602b805b0a46143c53186470c962154546883c951f030c13e4a8d886201dc02c895115170814543c2ed059528d604a809305160a7441a80e5096a0472516c05700b6148c2878a630132025c3558a2d149a18fc54388650c9628d24c7c0e5131d2a1e21884b30b5616dc3358a8710a928b602b805b0a46143c2f48855145a015c02d85230a1e1aac53184b30cce18a43444a87950e195441e4a8983260812543c05b0f7e09bc321846106520d52542ca750c85298e02d805714c6148c2854a8389761f32540c59f0c7929fe25b866c94fb05e429c4a7b894229e621185368eef1e843bb4a6d81ca0472531c05b00ae298c28846d1946e1b443c94a63909229b453187f90f7e190c32486570ca6219441e88550d52150c2a28017054e19a42d88557098e02ec13d4a778d5a025c04a831894eb0044009854a94e70cbc19483aa92b71fe43df854712b529c62a0864294db212453689d98c9221923cfc9d90f3d29be12881e294db016c02b85110d5229ac4ea883c94d7195c4244a69856620d2533c7d90f35299603a8057015604ca531c4d500b6015c2854a6184a2187a52fc09701260ac45024a5d8652190a52dc841147f0ab451f4a59855a210252bc2d50d05) (ReplayFast.packedGroup 6 0x5444ed4c2385de0bc458a806907d619ea610c4fd0cfe19ec17782f107d601a260fc14505a13076166821905a5306e0d7856885bb0944312417385ba05cc1864c1983760a0260bc2a70501058601886df02c130563b9861e982714a41fec6150d2105861fe8161126130460e682b103ed2f2635d8bc8935f117c2308151135d303e02283ac981b0034007803493df121c20889ee981712bc24e88f095530d445544c098122022c1c78842980f028c0664c05872a0c8c1aa4c038122023c31249a98be626a2600cbbd033a214a5ffc43108bd2f562a08bd497fb0a5414688c097f7167c3364a5789de295a5fcc29902f20c2a5fbc1bd0aed2fd619283dd06a92fce5eb846297a3166c5e84be58db61b82210cbe507110f5621083d50c392ee60cb8bb897e310c4258845a97df15042e14bed89861f7a5f5c5690ada16c41a94be9869e11825f3c09116d12f963ec8738952f12ec33647f989861fe23b1c0e509762a5a376c6ed0ec52f8e202842c97c312f45e24bd997b213925efc4410c8504ee2118a79027614f25eec41f0baa18725edc03d07152f660b484ea879f14f41e7853897af050405280cc96f700c40158b7b10152f562cd89dc86bf10641af838c97a720f4005800f001a1d62598c4f916612f462a089e6979f0d3c4fd4bcd886211820abc15d02ae03fa5e5c00d0f0d1ec63d8876b0a712f262d586f8803b106429e4001803a006c00080fc978f0d3c2b74bc5869e116a5e1c34908b52f0633f867d0bea140a5dfc4bb13612ef6045808f03c92eee116823503b92ee619b856c976f20d454c884c976b12dc5bc4bb38b62199a5d3c2c3174d2ec625b83b0975f003c0058036975b00f41c74bab8a82165c2b445e18bc2108430e49558cfe19ec4aa84e6975310345784ba7897619aa5d2c59913f52e8e21184ab0a6d2e862598666973f215c40f86e8973b05e407f4b9b886212d45ccc0e509092e5e0df81bd0d851076279841d0a6d2e562b58567044a06ca501ca0308552e4e0728282972309443e34b8f9226108c4674b8d866e065c4fd4b8b891e12544624b8986c62b425c3c41306fd2e162a085990b192e0e21a834906692e062a08566848f091c3124b7f8b3e19a25bec4c113611cde260873696f7108c1c64b798b4a199a5bbc091011a14f2428c8e90a2a23d2396c851001e002c006872c8e6f0b0c3354343856619a2001c03107ee0d0c001873696eb228c28a88a096e7145446b4b7196e20a6c148888496e3221c14a889a96df13d447e4b6d8a5214ac0074b6b880e10441d74b698842106c3744b67873e0e8431c4b6581960bd413c4b6382d204ca5b0c16502fd2d7e2fc806916bb0d442b64b5b847e09040ca4b5983a216525abc5a10b192d5601c8035090d2d4e203842e96a310441c14b4f89ea23e25a6c6010b91292652488548bbf177c48985d912092d2e211803d07192d26013802504f52d1e0b580ec96572cac5a2c4a9095a21c2595c8810956234a40ac3450751203640a880c9063151c2c6482d8c86063413b404b8126012a2efc5d30bbe240a414c4ad10f1209627a88f4904311840a7845a903b10dc321481981d20a0a40ac497095a21d2408c4970f5d0e6e2c7859507361712406c8f109322202404c8a1092e22b2402c039006e16523e1c18b0f85200613d8279044606d23fec4bd0ff3169433647f5897a1f7e2d8866c8f8f05e414c830c8f87085c0d947bf8a761ee63c78626802f1fb400b47af8fb61eba3d4c7d70f511e663e787988f2f1fd43cb47878fe21e1a3b6c7eb0ed91d863e987608eb31f2c3ac47578f861d5a3a9c7e70ea51d0e3f187428e631f1c398472d8fbe1cb2043c7bf010d1c863df87208067008c01947b3804e2caa025c0230095011e01180468093008c02440418116010201fc08b007d010e0458042808300ac020403f805600fa021c02b0085021e3dc8086801f003c043400d801a021a005c00b010d005e41480168f5f205400b47a99022005a3ccc809002d1e5e41880168f0f20b400b476d904a005a3b0c80d002d1d6640280168eaf1ff400b47539042005a3a1c81d002d1cc640080168e5b206400b47218ff2005a03ec07d002d01ee03d8016807300e400b4037806e005a019c033002d01fe03f8016806b00d400b40558e420152001c721000501ce3b080728d931e1c364470b8f0e1cc2384c7990e111bce3cc86f28db71e6436d47058f521c2a37bc7a90ded1bbe3d7875881431ecc05046ed8f661d5a372c72d0e090f663b683d88dc71db43a946598f2e19621ecc74307b1028637780a080e71bb403940558dca0152370c6e100a91b26371805480071b24001474b88821d2a2f8c6b90be12c3634d8b0c8d9b17a43664b098c020a5a4b0c2ab16111a3e359868e8c1f1524307436b8072258205cc01d0171067e00f819e81b700b406d41c1805e07021b4c03106d50d0e0188368804300841a140418036010201fc01b007d109604884248087006c0214b438b6229fa595c2171655288e35b8a2292e31adc4b84b0781322c1a54cc4bb153127be01c89ee940300a45004a5f8b4e297a4ffc02913fd10be04c842e870700e41c1437f80720dfa1c0c03907010d5e0148356809700cc025442b813210aa216c0990859033601280cc819f009406740d1804a034212fc09704bd098e04b82628307))) (q (q (ReplayFast.packedGroup 6 0x29245738849097a2a242314ae79572194c42a4a8986521fc250bcabd0d111ef650b8a9f10d22a243de4aab9556210254fcae7153d31fe1a48721086e030c2c3845e98fb249441a4c7b8192117a58fc097012a2c7a63ccc77028224d263bc2a104f131d62e885c898df09ec13b814d18dd31ce17482eb00d131c62a2827b04ee15a42b5814d07d631be113806898db12745c44c678862319a634c5450ad9319e259845a98cb0fb40a8806898c708e431c4c5d85de19f2628c67f0cf60bc44b24c418baa0ed42e44c3f8d5a309e30b8688984b1ae412e863e9847032413c440d886610345054c2181522d1a608c3b1184e0eb2606c14d01992f3644e88ab11420d8c5688bc18c0222a25ddc68b168e0a225d7c24f0dd12e9634182d5061900160028c2096d300146114b5f800a30925aac005181926a600289a893b700144ed49af800a26ba4aac00512a92d260028bc0962b00145d74b0b800a2d7a03ec00500f901ee002807a806b001401a407f800a01fa01bc005006d2bfe0028b548073001401c4805800a2012503c005162917e600285f893a300145854987800a281a4b2c00513a1256600289868be300142f84503800a140a4a4c00512b125060028964902300144a44069800a01a23f8c3eb06a91fb625f80cc8fd7087c13047e784f209f415e81b48fc706fc5dd85768333066c0cc89408fb70d341d547d7800a00dc01a82888fa71a4c34447cb82b2042205ac6ab0d11021e0b380ec8033145423440098a261a42003cb17059500160028009000e021c00c87e30fa61f2c15380b48fa7006432a87e28f9f03ac14447b78452075a3abc5830d111cc635886688d33184c34846958c9a1e5a084c51508d902d63238786810f00643f18007000a00245a486550eb101861b18c2c80bb169c6084029881e0f0a013c6910c5a1a2a011c6b3134500660148009000e0014013801900461e1c03087970d2a1fb462e8009000e00140118787003201843cb86950fda1a643cc8c4100b901860048007000a008c3c38019004e1a843f68c510bd22eac35087ed00bb1a4c04340238032002400380050046005c02e82ad021101760048007000a008c00b805d00c2006405a81098d4e1f3a05ac69313961a241408241082a1862030c009000e0014011801700321a6c3cb405f8506075c04080ec8047017400c86930b56018433440198052009c00c87f100be008c3f685e915f9008e00c87f10046017601480271749008e02e87cf0c36017c3f580190fe200a40048007000a009c3a98601021215bc2b585cf0c82008c05a82b1187d02d600380b503ad008e00380050012008c3ac828105120a2c15982b101a61d5c39882510c3e1e3437f87d315fe1f5c25287b68fa700240038005091a2e7401e8761097a1f5c3dbc179016e03ea084c05f0fd6002400280070ea6180402e87cf00321fc401187590b6616c439887d304a20a343db81d705020a241598757007a042407587db09320d8c2118c2914d104260048005000e1d5c069810901d91ede3e78007000a00240118759051a09443e98601010202d414082890566034c3ab80ed007a04265b487d7094e02dc07e870115860c1a05ac2411279017602f80190fe2017400382ad0d6e0a041418b230cd619a42cc81d7010208e418c810902fd0186158808680bf0024002800700321fc43cb80230ca21d62012c24103ad008e012802701690066014802700321f9c2a0856d0b9e27ec2cd87d30012001c0028597002e318c39880230bfe1edc254865d0f462b0c51c4023804600a401380190fce15042b689fb0b36165c631865b00be0024003806105a60b342fe820505ce0bb4042823d0b2a31a41bf402380321f9c2a086430d22017400284df16c500660048007000a318c39887b70cb600a40128023004e15c463387cf18da005c12888110f461e9c56187790da62f342e7856f0b861fac30085d70c4a15d42bb841706b606ec0df83a900320b5413e828105120434163401980320c325e6c009000e001463187310f6e20443d18ac318ce1f3c636801704a2319430f4811805200940048007000a197424686490f522f344084c6d8ae2318c0048007000a021c35586450f2d021e00386890d16021c309816b03ae0a22634c281051203941634c678012001c0028c6918cd31ae359868898d3009401382a104f51ede14582950f6d318e0048007000a318c633c64b0eb1310615485af18813196300876c98c700940138c61854609ea628c5e918a1317e151828098bb165c4fd4c5b8d6a275a62cc251060f108c312420984120c1a2d1c5a30b1d315e5f2803e8a37169c336401d8a36007262ac23f05a52da62598b6898a708f41024c518052009c2d7856e989f13f4626c43308c52da62188afe8f7b0b9c16547b796921f2a00cc7bd0f6e00640bb817116d129e628a8a7882730c2c09c8306989712e42424c498d5a19f2623c2570485311628a8c2e988707241434c418046009c12e81fa810f184c3088086987f017c0118027187b07dc0fd823904c130ee162866a94832b0c5204c39823e046c61bc163030130d65088aa514f52f8e1d68be3076130ce358868a986316ec336440d881a13aa617c6a714f130b62378c2b959e15e2614c4470719309e196840507050d9e1b283670d85309617e82ff00d1276e33e867b0ad2) (ReplayFast.packedGroup 6 0x20e403c807700ea2f4c64784a108462edc523803d0e0226ac39e838d14b61a9c12886250ae6078a126c58718ce328442a8077054e2a6465c81a903ae0a02059ca6510ca328442a85b3016620e42338bb70532296a059ca6510ca328442a85b30b32119c2c38c67195a2b7c38886ff1092128442c883908462edc1538a99007a2eb419e833b1972065c0f281e1050609340de80d3016603f265cca13050532b637f884908ce291e41c807900ee01d45e984a1176e02dc523894694cb01dc03a807914ca325e4e48c97193b192c5e94c978d4212a463f88410cba0a2c2c38ca110aa07d432488490862116c25a8835053e20e40d7856d04ee173c17b8c85846621a263fc65d146a18a2532cc850b9e328442a81f50ada31fc21c8c9714ca062c1694c858f1a1a8421182330c3a189c4348c9d1942215442082511072167465642338466321250bc6b3142d32de0fa81a9196532d625186970cb932ce64b864299630c0459482808f7b0db41d442338c8a2194119807900ee01d43de8c82954316cc39d47bd994221542d9809701261ef254dc0c915030aec13d4a45854609da50cc4490c85256e21a8642925f328442a859d03ea01e421b84310e420dfc49747bd835e286239dc4c107a70b14336420b841e082c0ee4233954220e41e9873b10b2328442a897b108a2a6c41a8a81147e2184420829904651cee259884d194221544bd8845153620d4255803d06c6256c43084230e761ef24adcca110aa16ac35786690ca229121e9cca110aa20e41e98a5910b232c4650885512f6211454d8835095600f42c384230f7a2b7c5d6838d066e256c633884c8f7b1e343de4a598b3219b21e9c839153620d4650885512f6211414583d30b56218452c823388461a6c255803d01121eec11943d38516328442a897b108a20e454d8835095600f404487bb161e218434d842319662104119c17904a22bac3c687930f2a1c4456f876b0da6078c0f28bad071a14fc29e830d061605cc119820f07a60582659c6b10ccd32c64308caf8b562c3a54dc07900ee01d454d8c828e6f1ac439b4cad95262162655cac315d532a60c581b49387270c01f4bff891a128c24b8587109221340648bfe994f07141404ca585361972650c64d0c8e19544348865194220f2651c43118fd285e1708a169943161c3548a289933004464c4c9f8d5a26f264ec5870e0b1ab44f941c18e0a070264dc2ed0d0532660c489d0992f10f421d872095031abc5404c958d5a19fa649c1bb18bd27c630689f0963f0a8458f4c9180260332647c293176d153e01e829902f20944211853d0ece1da43888adf158607945d6854f146d084e106821306190f5e1eb83d10a7d32363218441087e1c82645c32b07012ebe1248bae9503026404b860d150132262cc8668990f063c169494b8882252a3e2c03d05321f1263fc1f50c851006551886087eb0fd4200861c925716744954abd84a20c3254ac3270c8528ae1458a94942709ec05189d08d830cbc1c046298c92212227cc32f070507be14481ef050507d60fa84f910ca191c42a41f589f2219432085430a8a1c84324864b109220f406181f50aaa161c23141f5957a1b0427c88650c9221242a285430e42192c41e80c30a82216442e8a2b10d218a432080970126284c43086010cba1e8c39e87790aea15dc1ad81bb190e2114584884d0b0e118c22f83370aba12d421181f5106a2eb441c4abd89f22194325883d0c9221242a28641091a161c63f845a8d8313e44328649109215142a187210c9620f4061828b157a09ec41a81af0d81321e04c8093069e0eaa29ac2dd04a214d41864a138132025c2f48a12990304c41684abd812a024c14580dd022d292605e84ca945713e455047478e8e10923decb0d10b913e6320807500f2016c2c387bd145621542a1854507861c8427c8845096e2924573852c949328ac42a854109f221142d880990126150c03c87bd096e0e0c1d5855914922af42c3864117c221243278ac510d113e602d8079145621542a183c30f7a161c320807700ea320455e84f90a262b1427288690e5a145464344f99902218451588550a82216442e8abd0f7a18a427c893d10d113e6211848d161a1e343c987770ed62c2429b884d09f212cc4244c819456215455c88690f7a3204643c84d096632163278848990328ac42a85ab0132025c64086af0c793206515885508ce16ac5248559157221a41c285450a861c843de858700ee01d403c862b1902320e3288bd2990319044cc84c70186118a524c099012e1abc31f4a4782f2296a515c54d0f7a161c02d8a491456190425e8a9f08c51ef664088550f7a1aa45234c819906218432085871902212422d832908be01dc03a807900b615042a28be110b20e0442e83c30e42211430080a5017a028c2758835090e1cb4426851518d9320e35787bc99031ef453dc64f14f52b9e09884ea94f71aa443447bd8cce161c320805b0f7a21842d585b710aa2a7c22d8a2a8f7b199c2c386290c82186c3de886915ce150455e85b10aaa2164343885d108a116c2898b0d10921e4c27c876b14f52b9e42a87bd148d2a7e1948354942f025c04a83168f7b186c333858700b2016c33d85530bf518a6314805900b61a4c54f88690b0e19ec50b85fa8c531a4c54f88690f7a21942c3867b0c822ae43e986290cce)) (q (ReplayFast.packedGroup 6 0x2245e98057108a25ec424833d106a02dc2c381f50cd219fc15882d5107209ac1288719080118a6163828083eb01e403b807501122f4c02b8845194221540fa81970ad60d3c53544018e461f1a19ec057108a328442a824d85662fb2119c07900ee01d40448c8281332aac04bc07900ee01d40448c9c81270d3c231408981320224432809310722c7c14d8840812702641458057108a328442a8097012606bc2da81fa8133026419e413b85420a0204cc057108a328442a8099091a04ec43282a70fbd04ee2568bff10690266650885500ae21140fa808902760d3c04c88690466173c20085668133328442a8057108a0d3c43286a503ea161c04c85670ada16d42d68c7d0cba20e443088350f4e09440bc86d317490266650885500ae21141a786a503ea09344308643103a10d439081a90ad616d42cd865d107221643d1825115860262200c5ad1546218209dc08913b102662e78a930c3d025615282808113328442a8057108a25ec2d882a7109229ec334405b802206a44e8405780ae093402d88650d5e026202dcaa700ae09345274059864e10c41a9405790ba0164430840110d2015c2c3868280af218402c840110d204ec432805b0baa175c2548ca110aa0254420842303ea01dc03a807905aa015c42c80891072167460d8c9c81131a9c3fb80890f76094414d865d0f461e9c56186d305ba0c34302860308eb05c451240578952108c02b833703ea11dc4268abb08e904ee2c38a2680b718a44308ca300b5016604a884110c21a9c2118057066e328442a81f50b9e157c42e805910ca12a44ec805b18fe28d43d1813b0e7a17fc3008389164e216202dc0570952108c19b884d0c9620f402d885908ef2c241b18a1c80b7328442a8057069212a41c281f50d9e190c497883880b3016402d85fd0d52328442a80570abe07d43338a1908eb015c1c281f500b62a541a944018ba608ca04ccca110aa026404b8ab6812b28fc23a88690466100404a8a17107911d64328ca110aa12a402b833703ea29dc2c38053049a157c09d88610bfe108c350865d0f461cf41c4835b10ba18042c68858827712a42e7824d10c2108c350861d023325fc32e40958c96219202bc095109a04ec42c81f51942215402b8567049a218408c88650d42108c02c805b0bfa173c2b584750f462b0c30e85ff0b1e062465944758d4212a463f8a2b0cb904ee0fa8ca110aa015c2b3824d10c2046443286a1084621742e78095109a01dc03a80790c02187464b878c823307d4650885500ae159c126805900b617f404a884d00ee01e408c861903ea1aa4562866708ea190a08cc095109a015c08c8a5f00b2016c0fa8ca110aa159c12685fd0ad62e540c485910d52190c23b86668233016402d81f51942215402b8567049a17f443085cf0ad6065c04a884d156225c441c884104a228dc3c6871101ea20d408bc4bb057e19b207ac03d0532079204ac057070a328442a81f500b2016c233809510b2159c12685fd022e046435480f50cce26642634119870a015c233809510b207d465088550ad6045c08c8a5f172904660fa8079002a06241bf8590822f015c04a885908ce0e144ec80f583ea328442a856b0c8607d403c8437086a0dfc39081890b2102ce3e182ca812b15c402b8ca110aa07d403b80790ace173c126886110ba1864211860116121ddc3c687d30c39015e650885503ea02cc426849501ea21942d585b30b32218441c885906c6015c04a856d0352045c23487510ef22a3208bc07700ea01e454c409590c2108c02c805b0b9e21742fe8b0912e21ddc420878d0d4e2baa02bc0f510ca02cc4268ca110aa16ac2cc81f500ee016403c805b00ae15b42fe86191279015e65088550b5621842cc8859124a125465088550b3221641b185ab10c216cc41c807900ee01d402c81b30022108c0fa80950126015c39c838d007a20d4546877b0dc611a4237851501a61cb4321843301a2045c332811881eb02cc650885501ea16742cb8861176e04ec42e4c7d994221540d480c908c610dc21a8720827720e403b807500f23274350884d092a328442a807700ea01e40d486cf0bae17542e9886918fa1e8c3d28ac30ed604ec54cc51515321cb209dc6a1084612543fb80890f7628b409d853d09de1b7464f884102e20b7430286030dcd1b3e350823310d21b3c3c689c918fb1974324828b05360a7c4248841106a0bdc6114bb7816603d465088550b3a20e42cb88610d42213424a81f500b2016c2b685cf0bfa192c41e86cf0f1a272432e864905160a7c63e88488d9f108c30e8aeb0bfe210464f86ad0d9d2a8e551823281eb02cc426865b070a21645db88610b86321407a892592d22a3207ac6a1084621341b18495012e024c3cd87390cba19241c6828b1092192c0f9883d0376249461680f5106932165db807900ee01d465088550cb60e142e181af1939293e3558a4f14952ede126858714962a9a54cc1f51919296e24a8a10867b2c7c42040b38166218419e8a5b1079299607282a50509296e650885503ea093465b856c867b02cc430824d194221542d585af04ca0cf44ecc9d91091291e0728288867b161c650885503ea016402b84310ada116c23181b3096a0cee00880cc849b328442a85cf0bd23212059c5871942215453288650b6616646338859109202cc3c6824d08ce) (ReplayFast.packedGroup 6 0x3fa305c1bf0c1615da206c433081a2bc42754d198c7618d411b82150b5e097a4ccc06905e6266268bc3e905e5345628a849708d1344e2a0859d0346258a688c29b04a23432687cc8b096a31ea62bc4b5125e032422f83e9140e2d7c0d582748e3f05dc0bc8c5686071c7c181492f81922c7a185c92f0615343635184a9023228da685c5950b2615042e24d098a8216742c74d058a563412683c6ab192d3416294807497ff2ffc4744d0381ba0b1a531ca6309a534062a0859b14392ce60b482d31672086610c820499ff22644418b4b1235162e2c58cfd8a52331434286cf19cb07541448ce50902161a662c6890b1614a430b86ce8b17331467186910b16285a662c69112fe339c58d8ce9198a33ee01b828899f31acc3454cf7847a0a2205ac61301690dc6258837083e701240f94cf588c220840664b6d98862db2679c463020e116a675c2af19d533c62a4864299df07241444ced88221a42675c0e1050d168e30685a299d30dec01c4ce781d6331a672c7cf0512285c6638ccf19ca00d2495c541125533961bd8594849703a466742098412092c0f24ce381d210f42454ce18c7a18d4110825e80f714ac07580811636162c662848b087a01ea492c9250595337e1518b1c99bb1a940fa4cdb8a721bb42694cd985ea05fa4e3c4ad138e328a66bccd30d2133560a780ce99a7184c3088b5484c31cb434841f983f207dc10e826099a30a8c41a4ccf8a92151c01a4ccd93a2033c03181b4939f0a7c01e865d139e03f2665c1a904f533260ea8280998f185430b8848998b2db421d848a938f271c32e431787da1adc6628317029624ec0344cc587da08840348cc3828a0b3212dc2c106260c5412d814b00d1330658186890c2221224ccc0c504f10bce17a82f300d10fae57c8c67029a0fac03447cd93321f3426185c0997f0acc1588046956b12cc55a4cbd8b7612f4158866c997721f414e88bc992f261c64b8cb2996f12f42db8b0e996719f433d850516bd328e3538ca2995b068c2b54ca384a22fe2650c67f0cf6325e2f78b5e970f163c5c38590991f06a42b64c8d8c220032642c1a505fa09f25aecc8505fa0bfc5ae4c8b886210dc21a87af0c8a191c32588f311d2228417681a9190b320c4d48c7e9907032c13e42e585ca0b8c0344c7f8c8215b41a8844d18fb1a0c639c2f105de01a2638c67f0cf631be17889a898cb0ed43744b5d8c8201a44d48b5c98a31aac623cbd3130e0bbc5034bff8ba223b25e9c6ab1749083e32086150d2210442ca4209841e082249bc93700d12f2e326865111492f06344868b047e10540054bb789e223f202bc05718c92e9602b8c50973f015c638400580ae00125b4c05716d12d7e02b8b5e96ab015c5aa49a980ae26a24edc05713b526be02b89ae92ab015c4aa4b4980ae2d22585c0571615003602b800c8017015c005400f80ae003a5b6c05716d9281e02b8a068bf3015c2fc46cd80ae1b32577c05715dd261e02b898692cb015c4b2495980ae25622f8c0570be1140e02b850286d7015c1b5494980ae25224a0c0571281011e02b80468093015c024406980ae01a25cbc05700ea002c007800d0072164a536c2af14d92e0e02b84ff09f601a25acc51514212c7e21884b508c12c5621a843704f6068401a4af38292308a569c29d093e1972567c2d3028604ca55cc2af17252ade2a185450f0d2aae02b8b5f0cfa2aa6112827c954f015c0078bca9547015c292852715e52a6602b8a990a5614a40054a9980ae14ac294800d16da1e1a54ac057140e17f2549c64107d60fb42314a8d80ae06bc60d856b07d631ba544c05718e529ee113822504e929de02b8b5f0bd22c82535c6bd14bf1a243968288949f1af43454a438d2e1a6c48c4a3f859608fc348441986c210641c64421884211ba51ac4fb09d528ae47485150a19288602b85e91642276a50ec057069e2f142b3856b10420fb4112806888e32b3c2384a1781d20a224fbc1a316b5276600980ec92ff185c348497b8ba622a24b8c5970b1d107e2cd858e86e30dc4241433f883e0cfc1c446878c221a1a497c17117cd24960fe85ca90d307542c748658312311c0dc486184460b2a42ec2ad0501216624785150a6d215653488a8909b018c288484980ae002c5aa484591562f04453484187be0f0a41ec2030595100e20183db085920e650684ed09ca05141f48510827f04fc166483583920a0240ec0b7051e290a0c1c1810306051c022811a8fef053418047e585620b4c0c781d68fa705ac39647bb80ae0034007800b0f2d1e66140872d848201d602b80748d9f015c2958b6d001a002c3eb450d895a1b3a284c057028201a20ccc50900ca143200fc01f03310d9e01883668e4700bc5cb4477893611da390c60118d91c663f28b9e8d9f0a74510401d892a00721afc5eb15510b7635182dc864312541af40038642000a2c3c54916b1102e2a18b828803102c645433d8ab22a22119c3ad080a0ec20fac057001a002c0078798813327dc0444087814e021a04bc2cd0512059c56980ec8113015c005800f001a201203cc897039a243a03ac00d1629015e650885500ae211403a85b1012e219203bc1b30ad901d604c807900ee01d40448bd303ea0a441478865067a20d20fac09710ca08cc43486a90132328442a823310d2025c4328ab910c21a9c03c807700ea)))) (q (q (ReplayFast.packedGroup 6 0x2f64292834d072b20f4006434d8eb219443cb41c38386090a0dcc1b903e2370c0978abf069a0e542928d89016a003231dc6130d6618ea1cac1f11b6506e60f8834d037216fc2de83a1072a35046e1812f1b6614946db4abf83e20d346be8ba915ce378250fc4e509ce0f740958068900b04bc16945a98d5636220dcc34d03e206e4206812f026236cc29185251ace37842a4800d0c2e20120dcc34d03e2115c1ac8357141a354403385a915ce2f6427281b9143d2af62a48d4b03a2003250fc5251bc215246a58583100913761008194869b26240f8c1f1069a289c56b434d83e2289c32081f10866158c5f5806700ca0d3422b8a1f0b56158c32084dd0cc21ac46584447957e111c6c944dd8d161a242928b5b0c310d362cc85a506ad07c655e8a4b08820d3426e8abd1bc216fc3418433141a190469e8b25032a07c41404b25838a16fa56bc4331a5d2af61a684571add287e22087d689bb0d34219835900ce115c1ab85a90372283422084dd0eb219543a1434d88821f5c1a684330b360c942b184dd8c8235dc26e8b29041e352a26ec6411a7a0b4c0ca84df0b061a421a6c4571a9a10cc2208d75069a158c5258433064a10e434184570c820cdc69e82d3032a137c0dd86910bfe364450f434d88660d3463e834d0b5a11046ba8abd09ba137c1668d3d05a52af634586910d7a36bc274812b00d20b8c49f44c5922622f455e889488af131422b83e908b22e0c34aca89164a35fa22bc4c50866326c56b89891b920e8422b866517ea09ec3218ae7031a1a526e4c4c50866262464d845f0186372467886958d2a1d0a6e4c4c50866117c56b89891bca2fd46d0843308be030c2928dc89bcb032c4c4834b151201a416586430402152a6f1c2e11a7137863c38ddf8c8e1d0a6cbc3511afd35c65388d8895af131464d8d8913ff10cc4c444c5898a0fa44ff8a890ac60b3413e82771b2a04c46cb44c59ae20e841ab855515ae158c26284c70cca09ec08389ac9ae3326c6b88d2e9bbb2264488891b122e230c6dfc60114c135de09785271b7d35c66b88ae70aaa158c6ee85990b622fac0328dd51936375c3218b8b1aee34f40ca81bb135a034c6ef891111e6018446a4ddf9716193c69588dd00c2231269ec2c9040636fc69e8dde8843108c1b184209b9326b41538dc91b49352e6a5800c9bbf149c0064ddd993634ca6b8c3dd141a2a242b182cb059a35fc0988509040235c26edcdbb050524e6328889d1156229c454893916193766153827b0c8606344004d579ac2355a5c5cb8b118e128446b4dd584fa09dc15f80ce994b32946ea4dd79a82286c2098380957f2444479891b157e23526eac6491115041614081050511126e24d8c0b093e231a143c07510920a1a6e9c411070137462e9861e9b9f029c01a497b92f622aa6e6c73f0f2537260b58dc89b971cf45d64dc982ce13a26e3c15300d1371639682869b87139c275852515e137061448075039e00da6dfc6911b5e13a2106c625041a18726dec87311162e444594a1f9a8a234c48788f1143e24620e7c1cf051134ce6998d79123935266a48890900b02242c388049b77028c01a4db98c8e236a6dbcb5503920a0414482af1ac536d630b81cb0b2936ce3488daf09c936c60d582769b5f103c5784dad920e19544564dab890e028c57f4d0385120a0468180349b5323cc4888a1111a9369e1448281054a30826d2c283050200d40e78848893721d424d887096ab002c5aa80750511368e44084a511c536865fa835507d2139231dc2590c75367e27681450a21367634b891d0d4a230a34bc6970d3e23026a0c5231a81366e28182ef16912e8e5d188729b3309f413b8d97854a033a6cac14f02a209f208ec11d1155364e48b88d511e62444584891a9b23192c6c7c649113d363648c86a71181362e47086a71165271e14e89c69b1334ec6c3c9071b0b193448e4d838d6e25f26c0c6b7174d35fe544827c982b192c32388a48d3b094434e86010ba630526bec94b1ae21392573c44115cd2a3e1798a8e86a70d4c6bdc8e51ae7195c45743538ca235ca192c3dd064a0d4a1bbc48506ee35026bcc6490c8a23923e0ca130509000600087c099ff33fc46a4d77887e11043cb864f0f5135d63d486490f0d35ce327889e9ae32bc4192807e9adf2f2c6b6c9091ad719544574d698d7625f21bbc0e906ee00e26b3c3951acb0c8c1bf4d63814e03b26b0c69b0d3e22fa6afc2bb04f1357629284e51ab710fc220807e9ab3194c32489069aaf246c35388c29aab10fc220807c9aa7192446f4d51872a0c8c1ab4d4d9a9a353e3228651115911ee23d837e9a9b247432588ae9a93094445c45df8bbe35244844d4b840606526a4c9170ba2246a699c6451a6534be69789090ca623926a3cd3f019606940344d459246234c24a88f088ef108c23b4d4396121dce3b98b0c823b229c45088a916122272068c11b023a051c0684d418872120a69fc2f3054209da69ec52509d134ee3228647121134e615b8c229a6f2dc432e4d35921a0d8c4684d338c9e238a698c64711d134be326864f11b534b6696848f093221ca696c8d7094a21d2695c64f11ad34a6521891b0d422472693c3e306a534960a682d09a47059c1694d21823e2d040254d1f8b5a279a68ec1af056a09d268dc6410a82121c24284110d81057e0b7853902be) (q (ReplayFast.packedGroup 6 0x16b45104a778b5a29da62bc2bb18ad0fae02b83ea98f30bac63c4d9b80363872690c4331bfd1dce2b8877290cb00cc6fb47b38f6621922a7c6a70a9d30d62508c3499cb13f46cd43779ab60dda38fc01b0e3d2fb630b8ce49673020459c467997da348218bc679062d2aae0338aaa8d9f14a4367469580ce1a52689c0151a25315e2188c56903b129440e485989e22162716c2a51725345e2188d1688af190422b43eb844e0faa715c43106e1107e2a0841e9a1f119c6874a9587da2a524fbc54513ed2d6624a8b58946b10cc51a4e058a8a38126f6c4fd1bd929763528a5c9c530a844fc449b8cb6126a23dc41108f50d7e2a0835e984311fc6104057844e015a713c08d011e0c32712c51d1c4705c429c4d75896e12146ba84829c27384c4554e21835e29125cfc1a9173d38765758e1c9c3f1c5c3ca4e1d849e1c7a70dc1a912c5386615f8bec9c2f0a9c3344e1586b6105c1d349d1888210fc1408e0913a1033e0528141019d384e353889a9c2314042818b5f044a19f2707c8c50cae22724d8c4c31361383615385530c851dce455889d023a1dcc4544dcd9b9a0e32572c2b915c937de01c807f1bed154e2ab855317e5382e04081d7182d350e46f88c51a86235a614cc290ae9369615389ad182e36940c480e119711d0e00587429c13062401b4955886613f44aa4e078be6140433d468d87b61a323c4c0e105111dfe3bf87889c0b17d40d3856c9c0706c42b64e0182f221f26fec1af18c1366e6cd8dec9a830a9407645a98826103c19a807e87b7020c0408618874b16a401385250a4e37f46a084db0c5e0f6c1d24d418bd23502602c441180935063558d409bff06c45c18abe87bf0f7c276485790ae37a442145a98b52009c29285271bfb330452f4743801a003c3a1486180c62182346c5270d19037e06f803484571de456186090aee08ac30f4a2989fa28a26fdc4ad10d937e645d8291114d37de21683a89b6329ec5c14d399b622e0a68bc92f1bea345c69c431b828e052413c417d8d721a0418d817d12c937d625f8c7a9be704ac1664df183fe0b2a577c4fd130e19ec4b28aef028637be2068c4c9bdb10cc22d4deb8122023429f4de98122022c4258363071936c61748db09bcf00fc1c744d5825e307426a4de5895a20ca6f0cb5f0d05372610f825e9b87128c4234db981a603ea6d9c031005e15e2654c2171951367e0bb853e9b37313425f8bd69aef034c07f4d7581d20db401c4d5d85360a744354d5181863132671c4bf124d323606e803497e715b413d85430a8a376a13ac0c504e9249e2198926941713545c18bf290c310cc0658ce289c702c439144db8abe063226bc29301f913565c18a0a87b7009c2d685231a9a19041ed8abf1a650f6e0138c8d09b2135c5448a351a650efe1e18ae6874b06342b683a5035206c426d886115120b8413683bf0c620fbc1ed8d5105a50f6e2718642877f0efc169820509aa35541ed84ea877f04c409783bf16060a1a430cd5105950e960c6856d0b5e1f0c43082cb1aba1acc1d2812b05a535760d987c303120b4c095812f074a35746a5800c9abb184c12c8242877f0efc6ae4d4b8a4a1a1a646cd4b0599136e0c6856d09b618b464681b10352354416984d90d21358e46a836311e535461028d550c85323635985af0f8621845c18b3f0595136e0c6856d191a06c40d484db15120b841f284d505a6352e26c802689b70b3426d8642991b16bc3e1886103662e0c1658151167e01a41f282d30c7613640978c8d0d1921862d787c310c135066cd867a9a7b0b4c1218d19825e0032671cb8308c532c621f84e709ca04ac1de8068980b04c44a58c1d059a13b45c1815107be14424ccc4331706118c3f6845a89bb0b8c59484dc856f0adc4cc4aa780162a9a5f5c86103652f6632e864511320a7c4414abf88b6118c06484ca88af338c22b43bf877e01fa4ffc3bf001d2136033884c83e3128c0f844d5962e346222bc35909150e96111830086b3150c2a28034864b10fc007812f09d9063626a818d128a0e941928a0c831b06341f483a5064a0d6421f84d510710c962b18555074a13540c683e908ae16c45f5868b064a10fc3548d9e88af063422b85031312136c60e44ff8846231222bcd33074b115c26a818d07d227fc6028ab50d161ac43308b8308b213fc2298433157e0e9460e812f0302047c6b1828288af063427e8d89031a13f41a484571a992e8e35388bc96b72e8c4624b25923619344824afb85ca0b3a56bcbcd114d11c614b836308e12afe54f8642944f2bec44f8653114913560c68a270a06135426c85250a4e254c0074a5d8d4222fa4a9c2ef12a5289e0c683e9144e14440a884d90599289e41e818c941b35646dc88e289ab06341f484d5107a26241ac483d89b230745c143a184020b4a1abc2b904ed0d3632b88e4846f0b2c11b831283e7051c5b041f1895223120c6c18d087e29720dcc69b002d06360f88457107a06344a584e51afa26246d08a0d0742117c3218c0d032204120c6c1b9144e20f40f88ba909d604ac5ec8ae70372115c1a68cf10a4a00344c48643031a064449f81f306b20d5c03383a1060225f6358897c83e707cc1d0845f020a30320f9c3550b82019c180873704ae0b040f9493f8d5e2c0a1a6cba915ce0d3241ec1f108ae1a0c41e8d7d127e287a41ecba915ce) (ReplayFast.packedGroup 6 0x1f7c2d8834f197e08cc621402580be10cc01282b3006e0d14321854b0326064473241c9810e0a22012cbbb0d5e1aa42fb805f197a12f4219866d031a116c41e8024806f38ec02f84bd086600dc67a40258d22190c14081910049017e5dd86a903921abc48d88d508462444479849506c61cdc4618693122e364c5f984470c021ddc2ef833718521e34143803b18b20c1c44c82450b660ac402f81fb035e1dca0e4c33303911dce3b981ad03f608842b747738866282a199cbbb0d521cdc2198cfb026230141668525107a208c2068d50850f10cc26082b30cda136c23080bd19f507265dd86af0392249c328877283932eec35480371add017e2928527106a0a1a01bc433054e190c53a8c17032200dc199805f039239d469c84e49ceb1494293800e8303002c0078032828f06040a3814b08bd36c605e8460924f13042198c7b01920afc6d884c1057e249c0c6866c9c5f19344744c43886612f45f0834f143a13ec27c842d074d271625e89c497772eec292868a97772eec6214dc5867a06325ddc68916fa2eea002c0051bd9356e1a48b950cca33d2606cc0d059d2eee040872d047e270434585231775333625e85bb0ccd1dce3b988a693bf14944ef41f38d1607cc18a47378e6e2b143588bc1138125d62d889748e6f1cdc2928c328e6f1cdc6664b4b89322d2a666cac50d6230cc15685230d122d1c6e243bf8b3e0efa562c6b11c7d0dfe1bf8e7086633334400407f80fe020c293812f1c7e30cc3548441059a0b4c198818f182d11060978c80877f18345cb407f86322b146ad807f002604c422089c1059a14945e08b550d52332415383be9ab7152458d81d3198e0a042c786610d1101fe18c8d5b00fe14945aa8cc90cc2309a6adc3191cea14945aa861700fa07542a3858e958b0c643588c33184e20e62928b548f57230c44c88d50a9e220a2c3c015001a0dfc30b85868f530afc3fc41d18a92003430b81d08a03185c03e836f106101fe18c8599088225fc28085470af61ea403f8ac50c9e1eea280c441063225fc2808e791c5d140618c86151ab601fc3d58ac51071110618c897f00221104098894b001613b430a83bb158a140273dcdbd11c139d618c8e750a8e15043d4807d00fe39e632987429cef0f942164e759ce60de44bf800e86f318541bc858c9c8f1aec37c4b3f80ae18e21dfc511167e0efa640c0810e95217642e86688c1f183c0064b3d99520b421dec4e1077a2bea426c411082a16323a5ce4705a50f7e09883df12950cc659f83310a23019459e4501909a14441028151190113a627485010a0631cc10082d087bf0f7c3a54e73806e00e42c847ab86f21eaa402c00f001a395a0e8c58f03a2063c4028b96963b0ac458e4e718b221cb42c64e6f8b1e104c2c845a9881e254427681311cd216a249dc2b1106917f6544893b0bf939b62a1854500f939ae32888a69cd3150c2a2807e9ccf27444f94e658512398e04382d29cc337c40344e5f802a2e5272ec94b040607fc658807c9047190c67d854302622b9c1e18c1d1045396e618856707c201a267dc9510c86150c1ac8cfa986315ac1128566976306c413e4b49858a2d02411c065060110fe25b868d18620a04023866117610c6621f8823063234ba411c52312890c6621f843912a22d242918643180a115c2a1803884b3096418c47e98fd2208c42d86e89cb31f8440d88530dd1395e01c8035091539561f28e538c7e18d411d825e9c9f150c2a287a89c9703ac4244b018d6a2c02703c0b702010ebe1d783ad07c610b25c7cb8f117930c61588c3096470ac4591484189da21042734d779aee122a5c7ce01171e14f2492c5cf0cea24926d2c68307de31ca6a1c3bd18e534ae21c8483080213924f9c227060127ae07289ea8d1b0acc5c9431986320c4c0a4817e862f1ac418b89f2887f10fc34686bb127e352c621ce3f16a9217616184c68d1b10fc358868d0d161a24292872d10b910fe21f88d71886194c4744c43887e2d2469588f2887f381c21f86af1a9638fc62145b98d5e16e2262c8bd1c02131221fce07087e34bc17686a90cfa19fc58c85031c22086c6408dd4887f381c21f8c538b562c863578e168bd717ac59049d180ca27425f9c91b11aa38f448b49d180c617f221fce07054e0a044d6843f0a8615141ac8dbb02621a5462982d2887f381c4d680d3054e0a040dd8e4b1692355c726864317be393c21f89d11c1236945cf824d0a4a136c3488bf30bfe173c72988dd11c2350c4724e539caa394c45f88bd1c7a22c272ac64f1221394e2bb877b0eee1b8c3c6846f1a6a0d8c53088889ca32a246f980689c9f0a9c3218bdf050610fc01a4e4d8b660af45464e4b971609346964e498c02245a723cc1d040939161588b409c87108c5d7862496970d8c5a54e418d5e2c02703ca2706a62d263548b491c0e31ca71fc5270d1505d60ba85389c7b18042118a9d161138ee53a8bde9c73092430f4e3789860f4e2dd83d28fcb0a0c3f282889c6b130c2db866c9c671acc67c8b031545310e49f884900ea25ba583c2af188518de31e8b070c6d38c615682869c5f002c007800d0f51387630088de95ef16ec57b4dff87ce10b26fbc69f1165366e3538d9a84c303ac13047b38f6606da2a7c4ab0a9d154e2aa85528e3f023438f49c78d42271a4e7c4af139d0c5e18b8a229443))) (q (q (ReplayFast.packedGroup 6 0x7423b826105920b3e1428b82859303340128037003a11dc130843309ce04bc34c8aa70c221a4200ec0cd04c200dc012843309fa255435584e7088e230400e8d2b096a043e21984fd09ca139c095810f0d222a1c6d78bd7189d0076469890f12322454300842309fa218c41584331a8a23c419983631612175c2ea8c290ef61ddc39f876b0f1a0e241838c59066e092438f8abf189e14f400e8bd70a3a03bc4e1411586b60e1c6bb40cd85920b3c06684fb1706098401b8a89147e045467c8a1b0d2a0b2c30c845504020dda1ddc025149d0b3e08a82c91bc624d4043898c8593009406684fd1a9904560668b83022a0984142c691183a094e3098611025e2d5208ac025019a13f416740cd84c200dc21984e509ce100412980cd0916029c0b38cd3143503360128253074a10cc13084e709ca04ac066843317ea35f450f85f90a8a069c2b440cd8866098427280cd09ce04bc4ff812b1296009412983a5157e0b242fc8c4d08b6396c2b78bd7022a0d6470482848593094c044843304c20334273812f0d2218443a1864d0f75094e066803708660984272840109ce094c245816705922122129c03704a60334219826109ca139c4a5812f13fe135400682c9881e1a4212bc9a900d21a0c111856884a70984066843309ce1394095812f021e2a1c1658c7307763272087c2c912921a0a066c261010a0204066810f14361a2c396823f03872c44165410f88660984272808515e2009455f80cd088e1a3c273803707be04ac72e84d91cda313422d8e5b17ae170c08a810f04ae094c65884d513ee070a26cc261019a34ec223c6ad12a9033606682610d31033601280cd059f1af4130868a819b0214219826109ca2bc42738c4f1bda05040528e5d150e033408a8081010a1e6434842618a4a111c13080250a4e0e9426c82cf154d13661308025074a111c04482cf0a4e149432287ba859f149430982ce888f09840448025088e361c29380250a4a111c5538261074a148c219895109b22ea41a48ae700f913662198c4d08b6132c06380bd0bf22adc2b3444784c2009404485270a4a148c2198d3b1a9a191455f87bb0c862ea45738e6c881b04ac0a682cc84c320f4130426385762a32130c2630a4e14942918037004a0984694844709b62ea41a48351081a2b9c095806909aa069c00682030a8a13742b482cb0bfa27ca26ac76d002e1ebc3b087530f2e174c71e4477922a246448e85d30665111e29180250866098455f8d4c84c3098c5a98523006e0094219895104c20cdc5d4834915ce1db400b87af0f0e1d8423b875284c310cc626845b0996031c05e89a904c2369403e84e10e95098e012826309fa3622131c0251b1200dc36a8379088e0ca42a582030596064454f8067067a103429185270a4a2da402986851a7a36dc1314447804a148c2198c4d08b6132c679811505050ff652e8d8c86f3149c2928e75001a152a199c8d311e2245448c8e3d121d0c96187823d050100de01b852306fd0b8e48d889914c2230a0e8c91b122e31d448440898d562bba01bc37f107a149c292858703a200dc306802508660b8c1928aa3001602246e2864b157e1d62192cbd3004a10cc581807d0d6618bc0988ae7031a0b341e18abf0a210b8e01b81d10c1a10cc2a38e75134618cc317863105c6138419582d3047a1652171c18d0a8e0cd427583ef0b0a04ac59d8068806f0dfc2198a71006d094e1718253062109864d486831a86369201bc52503a200942e280371ace06346e287f11b6a39d201bc5270a4a2d5401285270a4a161c2198c2704c200dc03e81311bde292422d4037886600da130cb8309f613f426c81ff15f61af20e8c43304c229c45fa83250a4a149c0e8860f1aca18347388b9710622a7c03e813114690c964bf8da117ea0de419241d184c200942928527175207446b28e710a8e150419e833315ce01f45cb86850cf63622130c26106fd0de62a3837886ff25fc348861509aa2d521b8c43314e1098601284330a4a149c0e8837104c218345cb82cf189a116c26581d502090df648a89070bb22472167cb8309f613640ff825508562cfc16743718a4e14940128541186215ac1b88e711a4206cc73a836b03963422130c5270a4a00941be8b550c2e309c0ea86bd0b1e164c1308dec86fb20f438280251b1100de2a38642804b00dc25e80250b4a32dc2198cf106fa0ff4019c43307be0dfc1a2803300720eba1bfc43308b613ec432842d06de0e9a1bec433004a33c401b84bd0b4a199c29285270d0a2e5c2808131107a103422d4037806e00942918ab506f60df4259843319e20f7c57f43718a4a149c1bf433389f613f454f85f7031a39c2197cd7f05d2085c16842878d5e2dfa130c54708f50916306895c806f10cc0128cf1006e0acc15882a7048a15042cc8bdf1ab639ca122c037048a2fd4219802519e2190c2a38a9f1b4213ec292852715ce01f45aa4245854e0acc01282330cc6277c71f8c2716a908ce2198ded08b633d441e8c04806f10cc0128233004a130452c803683f307340fc42338c8615241418cc900bf021c3a54037804a10cc2608b7d17f619b435485f7031a116c01284330c8620f42bd8690804b10cc5dd86a9004a148c4b3803706e235d41308951182e35ba01bc0250a462ad425984330c860cbc6eb402597761abc02f8025097a) (ReplayFast.packedGroup 6 0x4c2129c4ad094621ca0e1c0e3189504be0958439038600e41ef8805025e110400a8840844f1524400412b803a34cc113801d03860cac01c869115b60f6c09582531159089e113803906560dc44a78083003a070c09582c886e300e40e1869115b61862185cadb11c104e609c830a844f00740e1832b0c3600e434883db02563642098c64306e213b2095c2ed150e26d40958131044e36640c78377842e08121b8c1311cd1093e12785d70c3d091e3028246866724ac0e6832f19d60daa197c1cd1a110cae01c801d03861a4430a868b16aa04bc16682d30e9631cc33a818b0a9213a41ee856d1419070e00e807f03850c962a089708387070c142c01d1a65089e1408d410511070e1138039050a070c32b88ac85cb2f7472142858c92089e00e88e3007236440e1c2ed038637c428140398072149c41c4039803a00e411383190d62309a113c039003a34cc100c6ad05ce10341654039807224fc01c801d016a34ca01cc01d00fe00e203ec2a7199100e603e8039044e149c12a864304022ada12ac01d141901f6291801d00fa192446b407d803a354c00e807d0c92238203ec64900f9080609889c1136a1af45e0407d8a4601f4113801d123e144c45988dd040233446524201923e1e8c3cd87790fb2080203ec2270c2e1a2401c86bd136a04c403e4227844e22b400e82538cae238a100c20108d9089e00e8d9084031b144a1418189fe238201cc4df12ae3552014c8d711c2231458488dc803b00e45c1801d050a00a2044c21d0c7100e6219801d09ce00a4129801d0d21009625f8c0e803b009401483a500721494293800b01122ea457380291706095400e834f0c2638ec0ea859304860e4410d8638811300e4014801d030216b40448d5101862e0c1008370830300a429285270072002c309801d086602246a880c31706118410082551c7616840ea81810655022641e85250a4e00e4044800a83030e5c31c4089802600a4044801d02622b9c16683c308520f8431d8510807300a4044801d004a0b9411385270a4a00a400e802510c20c9473a8075001a00e40c0832b074a0eac214806906660cba1b8c1b10add0cbe21983790c850cae30685a10b250c9641e8227189a00746718523168e0a0c144826f062308f416542278052022400e8025044e0b961a78d88844f20f411342339076300441b4227877600720a0c141059908564828879112235243e388b88403015c554418d8b6a32b2087c59b0a8230c2019c3db0d2100a6113801d006600a41a78861021e06320bdc1a918d1043e27e8446805300cc11380250052241c6c2810f003900a60198227003a05ec1a2834b00522e0c22c832f1afe04c40d28dde805300741a58345086600a4272410f886613f46fa810e839306ac522417b82f634ea014c0290d21070e72e82ca82f7089c019801d19c6043a019c227003a00cc1a7817b09fa06361b8801d069e10cc34886430b5218646028e6c82f710cc273894b02560c92019c1c909fa17dc5c18227003a0094219817b068a114c0c680330c861a2c2a581910d7a08040e14033803a10cc4bf86911b5e18542768d19006505ee0e484fd09f62e0c113801d004a05ec10a86911c761a2c1ed82330d7a12c417280ed147e0b2c14489a10402075a10ac22706fd05ee0e48227003a009421984bf08c205ec10a86910c32104c2048376842b089c3488241020905ee00e84bf09fa13ec5c1802508661a4430a842d08ee04bc71f84ed10821af4195881515f60b940bd8111042a0c420e4c227003a10cc27284e7025e1a442078daf0e5a10045eb845d09620722200c433044e139c097869109ca103c3968daf003a12fc200447792fe0dac0068181075109860bc87b10ce1089e41e822708660984293801d069e35442928b551cda190a223c9a91935103611f868884c3089c00e834f189a10cc5e284bf17ae2544130874a8593192c4554261803a089c1a78261047a313416480a305110b26113801d069e0eea130c9c10591089e0128261003a1a141138d888803041422e42c98866116c62684bf17ae3032113c4fd145219ec33f82c9044e17ea130c83d04c10ef66f08b5f15510dde1d383a9008a16fa167c5bf008e0eaa130c5270a4a2d54167826115120b2c0ff8e5084c300942918433003a37d413085270a4a0d2c6a88b47131a29aa03ec6430a8e152403e42cf86ee0b3c1728df31cc10eee626840d06490b3e167801d0696019c0328433150a26621bbc02504c20cd635e8688864b10cc22d87ed18990b3e13085270a4a007401286890d7a0cd419283c305ca0b3a192c6bd00ce1ecc55e807d0262270419282cc866b10cc1a2836f0a8e165419a823d077909861bb801d19361a0c63982ef05e20d2c4cc8261189e00444e08dbb19ed0dde291801d086617dc58c83771bea2a1c4da808719ed0dde2938525003a098416483c318e60b3e573839500f90b26219834b07c23394275426180260d144cc8ce512a500de06e8036819b1ce43ec8a10806f0a94141401d84c22bb41308037004a10cc06688d3122a243c00e891d05920b3c71989190c02174c586878d0f161ddc3c0864d169a241c1d984e5170613ec6a6857512a206c41ad8a8f0816395a199c1b10bda15ba167c2c9003a09841dd82cf006e10cc27284e7129610040978cd709150b260668025006e)) (q (ReplayFast.packedGroup 6 0x48c07f80a10df509a6471830b0146237418c88d911c217f41b384ff055a19a42e0854d0cd61234462888b11be1f5442387750ef61df43bb8781139a1cfc37187170f1a31045ac8b0d11ae2e9c439803d175a30a420c8b33063a1c2c32c82930fba03f407f80b104d205bc39181e086cf238c051888b06162384459825111ba17f446f8d8b06ce0d4c47282a71ba21e343bb82810a4f06ec4a1436791c60c2c4598d8b11ba028c44588e111be1aa41b38bbf008e149c3c687930f2a1ddc3b586d314d2250c6de835b03760b5460b867f13da1a2c51384ef16b614a425b85b1075d149e47082510bfa237c6df86250a4e0604263c4b717650d9e354830b098d027e04f83668e571aa4263c68b0d120f6c223c41505090c2e357830b13aa199c2d58a2686170c2c39584288617028c1858429098e0d0c2d58447144d10a61a98d2f0b56385a185c61b01460c6426184b70b6e011c70b8a2706a617a4525830b149a28840a885430a162d4421487da8147028c3cbcd2f0262289a3c8c47902f2133c29e40a396461aa415885b306a637f45468e4f014626b23c3c873116605e44728df71cf61ca4005876b11b20e944f14773873e190a3b6c0150a922e1a3acc55d08c502e607f8101013a02e22c2ce6f0b222e1c6b28e5e8a23166442e8976873f10f421d87d684df1904544826f08be0fa4230425b98e61ad4504419984a22bac2e7858480ff01fc0cc86a900fe066458082b104b624ec3458d050501096e57b825b0b4e0e7c33382c5098d096e03f851113da096c0cc813109de1d6470747618ece1d3c3ee81088eb3194c59188e91172241448086a71869144628888dd04b6362c4f684ef0bfa238457b82b1164606043358527091a1ade30e878f0a6d11e635384230af5096e03f819905ce288c35b83ed04b5030606087d6820f2e7c13d8283020e028c6dd8a1306b20d242b5431b897619942598cb90506158c23c8e0c82ff0c6c0bf4753886e10d43eb86410e870d3c0c6449d868a0e9a24dc49b11e2220424e88d28e27094c389888114e210dc21a84310fae302c0d488d30b362f3a389c2530e26166c24d8737886229c2389c2530e2629c2398c5690ace06c41a880688e2710dc21a84310fae126c0d48bce84a7094c6d14705844a06d235cc78f0c4505f6398870505ee0ad412e86b912ca1c4c0a5817c8e0b1c1417b800b193e0fb4285814f1a3a2c62398c2b50e6227e405189a68e630bdc15a82790d5a1c1466a89bc8e0b0b8415a86cb84f209dc06181a10fae151c4ad46c58b7e39dc1d846998d621be234ac8ab0d1f194448d463f8bd22b5231bc00b116d060e0228b9901ca29b40b281828c6b125c29c46338b661cc201cc039132118be4d5873d14de1e841c5460f87d2276a2fece1d11c117de503844f190917c615c898282631aa409845ed90f6243452888cc826304c4176867d0cfe0fb42c380110bda01a416680a5155517b6031814f0fcd04c6176867d0cfe0fb42c382cb0436281c0348131029e062c3f345d989660dd42d289330b532dac1d7458785da19f433f8cc3135109d65c3832d0b2100e635482b905ee327c2c382f700720ae435487cd1352158413a4587862a1a2c0a58b608b0b03d45dc8bac8af705e4255853e8a5b232c2e888ce8a4f2cb446d452583560bf45224523935217d41788ab28a3b1a843654075909201d44d2451185620e7a280c5e91495135631b84d519c113ee64f803916320952276c2bf172513ae495837b039a16742a08e6f065e285c7398b1b13ee392a274c3e904fa365422c850a89cf002c42744e588622be423084e186a2143a09bc177026e0c3226fc3c3169513761288423007a05e429f87670ed21c4456f8ac314de0e342b9830689b310c4260811f124e24bc63d83e90a1d1356215806704bd11de031850e88bb380445e43319002028c19844538dca03fa223c6b5174a0bb433e89651b2a051459e44418c1a04aa21cc59f1641103e60e87f7059910063548400881b31cc16643e1896610c41f0440189660ac433543e193de259a1efc43108c233d4051801312ce374c24343dd898210dc6d843c38e721f645ac43bf8bd2347a135c34f097a2f842328641015e15ac0cb826a82eb13dc0ba43bb976e238a1d2cb3111fe13c4472439f8b4e19a20f5c2b309822a6c33681eb05010de61cf86a916fa0de21cfc54d16490dfe381810886f3194c470437182d60a12195c36f068e0eaa164c8e511e623fc27889e2850b002c296425587da142a11dc919121e250c48a4201834207140fb41f59542012c08fc0cb057e1304579811e816b06e42b38085047602d431a41b98ace1e4431f80b5873e280a01cc2f70d6e19f200ec9870c561a0a007c59d18350036443829f10dd002e01c8693003a02d40fa831913be08040058527158a09146ab400b8016003c00683bf03721eea100c693184d07d614280b580721a4c00e8e3f016a0c644ef8c27077e002c007800d002e1a9c71881f4816b00e43498e3f04aa272c2928201016a212452f4201807209544e585250d261a2416482010c31095601c86931c7e0ff46a58b0304a90b262938525007230fc73a8aa70016003435085f1002d095666e8aa68073007403f8038826336546ea407b80f61f3a097c5ed0c7104ae2a085970b1900e6097812b0072095421c8691081e) (ReplayFast.packedGroup 6 0xdc32788d5013e186c08b80490152230c0cc80b111320af40d781fb02fa087c52240b1813e00dc3278319022e220c05887150ed60e9423c4199815200dc098864f00b6045c024809f0c36003c44c800b0331003e2a082bd035e003c0fd822102f906662a080370c9e04c405488c311aa016c08b8883094e027c30d8d57074a108c23c87670ed21c4456f8ac3033102a64c9805b837202a4153855300b61dca058c0370c9e220c14c803d013e1f145378197037602c2054c1b90b661664153855300b60a0c70580ed0152190a0dcc0370c9e04c42cc891111aa13b4479849106c606e43a887790af207c60dd8c16837300dc3278319003223fa0bec1af1879027e01b864f0c92195c04f8919115604c448d41038b66295204fc09f006e194c6978a270c9204c4483409f813e00dc3278649123a1abc01b864f0c9210a448e409f813e00dc32b8649115a16ac35a85e90cf619f4081895905f20fa41f28afd0ace3094091c5450365040e2f486b50cfa19ec2d582ef18e601fc72a40bf84be18e204fc6ab0b0d00de01b80290cb628346bc8d91024602fc35581230052196c5068d911c42027a05fc67d0cfe26a42b08d94813f02fc01488e1024635e446e8d910bfa027c45982a11c521ab44c681f302060c5204fc88b00521a84091865b141a35e46c8829b04a2027c2e789a90c3e06e43c682531595027e09180291af2196c01b800b11b228346c8868309de05f404f8d9903e2237a04fc88b00520a6c35080bf0cb600dc00588d911ba28346c887d5108e065c2ab81a90c860e7c46b891f194a14543ce87a30f361e9456886ef13561de43ec876b09a62fdc3f181091c4a027a0bec4ef1b2a06e42ab81a910e6190c1cf8b730a19048e0148d7905da364201bc0291af2364432d8a0d0b0e048c45980370bd2238435185f316be02fc46e85fd11be17d42e78925059a1e04284878b145e29840be41b9818a06e201bc0291b22196c5068247001615a40d485670246190c1cf8327088600dc46f42478052048c32d8a0d11be393c01bc8b3005235e46c8803710e6091c5258adb09de098e289850c848f00a46c88037116602fc46e88e1048e0b540f8424791662384351865b10e6094c14e865d0f461e9c3bc86d31286324c73d41f180521a8c00588d9017e23746bc8d910cb61a0c27781f110e6094c14e850d0cba14543d188d70ef2149c50b41f1817606e61528278830313a4341417d835e222a091c0291af2364417b8c49005236446bc865b141a17d42f982b710e602fc46e85e90bfa238446f85cf04a61a8469f81af0aca222c14f865d0f461e6c4b4804714d20d6c561861d082e0eac0c040bf8052196c5068d791b22150409188e10d4206e445982470b9e05f42f985f5111607c43d18ac30e7a0adc1298873008e098c185831d017e1f5c0d48d3e817f26a405f8e28863b15041a3836f06560eb46ff84c908122772185c8c509fe00f430e838d0bfe2c9a131c9a90ac2365464f41f191160adc0f84247805236446bc81b912da22ca0f8c65b04a61c7443941b98246238401486a10cb628342a08d910faa211c407800b11b206e4445829b04a2098c2cd88c509fe07c4688865d0b9e1e8c3cd87a5158626ac39e87d90ed60b742ff830b0b2a06ec0ee8197042215b419b838907fe237c2ea8247063a13bc516853f0a32289218ec12311c200a432d8a0d04c6166c0dc888b118a34442e78d91193635e2185c54106b60e2468a833711ae15b40d4877284c700a40dc888b0536048c470800b11b235e4350865b141a15046c882630b220d6c18581a90c860e7c46b891f14ce3452185c00b0a8215a44fd85f313520c8c5af89630c860c2c1ba844284c7048c47081b911160944014829b0d42196c5068d791b2206ec131430b817e09f2131c65b14e2098c0cb81a903ba0e7c4d5891f0f69098e17685410ad228bc0a089a8837300a432d8a0d0a8235e46c8859d035e26d45178263019d049605f87d6824700a46bc865b141a15042cb85e90ace048c22080291af2196c50685e90646280452541238052364432d8a0d0a8235e405ac5e914ee2932050c3911a4d00a647180290142238405a843906a502d647180290142238462d86b50b3e2e94098807f144e15042f481b9144619f405a8dc88143238c01480a106a61aa466280a106a6238c3548029144e1504091800b024a1a2c4268b390509049655689508143048c00588d9014222cc01488e311be04c44728d2f074a174c2a08e4d1116094409281170f52235c4628c4514821da2092c8e3026234bc01485411c9a29c409180a10c36011c09282698a820e7c21d8e1b096e2f541ba8615075d049609888d71a5a1e1c16a82a7059a033c13c41238052238c2cc879681630a9c3e040a386b624aa050c61b11c600a435880b1198a00a447180a1014502c60058d2f09f6289a051c6b10a21028647180290b4a1a62014c8e306160d9c01480a1096e1a642d8872b1a5d02863588ae50cce16c4513402991c60d9c35888e311ba0c6446c80a3061623842fe836709fe0ab4462888b11be1f54423880f0cd219ac2e0848d0a9a09a453489430c162fdc014836106ba06ec5d3831b10e6227c01e829301421cbc05880d501a6049206ac29301fe03f40b784e281631bf438087810e7a310459940a18dce1afc0b780d50162))))) (q (q (q (ReplayFast.packedGroup 6 0x19c2f980768d3b26a434045a38d3a2c220f4c5410b3218342d18b8503d235944fd45218a42036423641c38d9e38ac0e18b54893b0db424e478787d22a7a3b9c2a518451d7625982b3054e0f7a3abc4b315c1039e1a980e706e205a43f24353927e0d4c57a8b548e9313044eb4035806a0a2208fc0c90982047c61c472b98f20a8414189350e3b1c740b380108e3b373c0b3801288eb069413e43d18a6e14e41e884748e1711e4317876886e7166425e834f075a0ec41b981228da30a9c35fc1d305011ad667886430a8e030a347c4bd16f11a1e0c481b28c5f0a6401e8541135618bc5c687c481a312ec06840b189e202c233dc0e907c1048e1a78dff085a279c2b780670245199e5468dfd173e19662a180c28c7b13d43074613954a2d62307c515155e2d621fac33707bd0aa6260866c845b108c51c862707ea08b4373425d84ba1acc4c682a90e92058c66c42a985520c4a305cb5d035204ca03acb0318d60aa43458611050605ac03a45eb8a8e15246dd45959202193448845878afe074c295c1330c85149e211891a85cb1a9c17240cd892a0332291c6a71c8504e63538138814f002c053451d84b61caa10fc6a7043d137635384dc806705a4019451b89521472096c12d190114463538c58887b0e7c6d54437886a2f0a099c4350265030e06187d6825b04b43eb40e981d21f5a05ec0bd0fad02ee05d87d6815702ac3eb4133886e1f5a052c0a50fad026e04d87d68027004c0994011802204ca076c01101d90d6621e828310320d6432144dd85321372281c8831132273c46a443d85060e7c21e800b01d60a040c78acf165113fe2788e2289f723fc28a88f289d314542118a790a7a13d42214493802e21fa221c8c302f2220a1eeca3914c222c21bcc1a90329089617b89bd0cfa053c708822507da2a5428543438a2a124a0f5c5f306a214141f740dd8bfe0a7a00bc017006d034607282b30096206427680d0802f13041bc80dd056619b40f583dd068622ac06484e308c210d400b81a906f617021a1cb7d0d521a3a0f5c4c1056619b40f585630686246c22184e3819228ca0f5cb7d0d520de406e84c1056619b42e0891b03d6110a161c2c30d620a04345868912c210543964493801623ea1bcc24d06f10d0e3548b7c81bb037415983430eae0a02244c4c10cd5037606e82b314b20de61bc89048887194445540dd8cc6197c14081d5050603740708cc71092333c220cced0b190ade15b89dc88530acc072842913d20e7a214c2b309762e64496881919d2120458d441985661fe21ffc0c918710eee0bb853c858b38bc479405d8b4e0ac402e41b789820b1428d405d80ba281410e81b6875f163c0f6863c80cb019458c8de086f70af4494436786f620c21aecc71140e17d462e40a78d161a2420a83db0c32297c11f82cb05a60bc40538132851f0d74149828f110d0d7644d829911090d4e2948686868f246c461888308f223520dcc43d087606e42958529184237020dcc43103721a2a03fc40100fe1aa4638432d876e319212dc25b006d0cae1b18c2b14210c7607682410022075a18acc3318d6265c3088370861722244468a111125096e35a825b130d02b605687d681cf2d54142861312b900d6073803485f3183c33d42b7896e2ed41ba868519ce122214fc6b10d110966040825884bf16b42f5417f850626e40b1817e819f1ab44e58961088e1a2204fc3710505016e01b844f0d0500de02d80370c92195c4568d3305da00dc324865700b622b404f827d04ee0a9406782cc84ab1b4423c42538ed611e210fcc450f1e3162094c5c7146d027e02d8a0d043e156c321805b006e19246998657115a28342c386ad118206c40d4821f04aa0bb416689a902521f5c2f98e51077623f409089150ac2173c34981af112e027c1cf832d11e220c428a890f09a618045308ac30eb9087e01b86490cae016c4568d33141a161c0d481b11936140c129814504aa087c0558b630d21087e02d80370c92195c4568a0d1a66087c321425585da1a1451f8a8a84a7016c69980370c92195c4da88ac843f06c417681a9156e0b3405382cb03e733dc10240a98cfe095433e405b8f2e016c1a9831700b60d4c35480a9198a016c01b86571136027c353800b114613c410f886d03e60d4c35480a9114e2c8c442829909ba131c707421f80b60d4c3548bbf015107ce2528036815300dc32b805b048e2284054886d09260d4c04f861b043e002c35488a30cd213c40f9876f055a226c7098a7c83e700dc32b805b048e087c1a986a90cd2027c30d81f3055a384a0f9c6d3006e195c02d824706a6002c45184f1114202a4436849303e61d3c3b3853902f20c5c44d41f3806e195c02d8247043e0d4c35481f3110a2284054886d0926027c30d846d01a61a6444d82510f8e0b543958c271636148c33e424780162dd210fc0370cae016c45080a910da124c04f861b0b3216c456b41f39646016c0dcc6a906a502a601b865700b609341a98b8b013e186c00586a916ea0d0c2cc8ad680b7016c70c805b015205f61538b42815304c401b864f1106027c30d88f3092602a44618d5702f2002c47f817d059106663a7870308d902a602d85b11325016e005805b0d2600dc098864f11aa02a44798491013e23fc1d28a7902fb1d9c3a7837e80b7016c70b40b18a2a30d2054c05b0262) (q (ReplayFast.packedGroup 6 0x1a9441f82f70c8e214c01b80cb0f2e1a72062c8050fee1fb4027806f00a201b4026806b018a1fc240ac2d505ee389c41f480585160a6c13b82f7107d03162a080af0116023432e87a30f4a1cf44e68101106603144d4856d0ad20cdc2cd8c088ff3008c42f47f78c8a28bc43347ed8fda1fdc0648dc28fef196c037806d00d60144026804f0e261fc63238e588fdb1234322886704fa0bf43238853006e182c4d747e7869611923edc4a3095212b424b884710861f6c41947e3866e30220cec19d011e022c0ef47db9a2e212a26cc4a109561254423883309b2212a3eac5b30ccd1f4606084628aab19042aa47c18016205a3d5c345192211823c3cc8d050513a609984b1125e2fc42308821008e030c034836d09d11b0e30587970192118a2fec60b069e1e5c2ecc4630cb2032c4d489b30d0113fe28c84fe8b272ce43454589817a1182297c4fd0d050536111814d00d1007e24c87110e9e1ddc00c810906ca035c06e801f0fc513a61f283a88663326419844c381921e6223ec179053203fa21ec4b315c61d5c1ef441f80ce0fb47294375857a2d0216dc0470245072e24a8ad081bb036406b86c280bf0b545c8400980be2c74004409982e6107a02fc00901ba17fc0fa8419008e072c34486910132152416d8371010a072c02f42db85120a0c2c486630b5102662ff858f10d202640e98b3882e712f4680834f026606244fd4161892a13a206ec037001603740e5800908fa07d42ff80ef163a24f46ab8161119e22c440587d1108621c4463888911922354302849902f2094414c85150ba613d429c87650ede1eb437786d30ce2134c2688bf902e60b6c0ad832c82c303742ff81f5001224f46ab80ef163a002c0e5847d084605841ba887d10d621d443b8883092a13a42e981b999561da20b0c0dd1aae21bc23e80dd117a181400580090bfe06e40b08d6e86eb12ac23e84230bfe07d40048b1d0016072c353817906ea223444785150a7a1d9c3a7843d0c8215043d8893d1add10f6005888f0a2a16341ad846886eb11f435384ab084600240fa85ff007a0a6421e83750c82124c3c98aeb127a177a249c299007a05e42558423139a1cfc3b58101175a11e40578a3086eb0dd42c6443d8a822e141bac58f06b606ec24943678bfe0cba1aac56b03122e52137c5490a8e030c11341cb806e09bc00481f50bfe0d9c55d85410a92072c2c9837506aa36ec67e896686ab10c42598af90f0e11820e5c5490a8210c42598589090610f43678af908c2072c1f480470bb20d52249c38d12f229ba137c429001317fc004893d0f6500262ff8009053e1f52004c47d0c02002424940ef85660aa2004c5ff08fa0a7c300800b03ea002443e82bf022e0aa4336852f0986233a004c5ff08fa0a7c3d5800b0c021f040fa80ef04de11e4467800906ff12f44f0400982f21a6c2ff85fd094a002429c426f88fa07d430087670e9e19341a38651108a0dfc476826f006d0dfe43e800b11f212641bf47d58f5611f434d800b0f82242c47b85d30fb621ec3ea817911d6126428a85390eca1eb437789e50ce11f6e32881f5108a0afc15480368fab1f54153865110891f560fa899d006d1f065a784f50c0223da249c651115111f623e85ff127a1a5223ec00b11f617fc0fa8913127a246c27a84931326358445f817913c2123423e88ef0a2a14e43b287ad0dde134426985c7024226fc338447d83ea27842ff869108fa26b2137c99d096610c455d826f09661964230855d04f91eee069812101591ed62a3854901851eae45f88bd0c0222ea2fec5fd11b90c4e503805704420c4a0fac5ff127a07d2297c6010bfa23e45d180b111d90d1e48089030c0224120fac00b0bfe0a7c0fa8599068e1f0448b434783ea16645928d6f03ea16643dd85a70c0a05820cdc587182d05860b088990c9a22420b0cd570bbe012c3da87f310ce23fc48488d51186194c2118aeb11ca1e343c9879507fe1c4456f876b0da61eac44187c5068e328c297819b09ee13cc0b08cfe8f6b1ed427a87cf8c9a23d23dac7b50c9a22e23dac2510f6a1f3c12a864d11951f3e32688788f6b012c01b83ff857e047a0fac7bb0f661f3c3ea87b50b66012c00580dd1aae0ffc485889311ee22ec2e984f504a20954735803703ea21ea1ffc04b0c02225447c88bd169e1f5c43e8651115207d446f80b109da23b20fac4c1057e07d41ff47d7895613723dac7cf0f661f5c3da87b28faf18043e047d5919a180446747cf8f661eec2ff849311a212ac00588fb09ea243400b8691053e1a246ab88bf0cc205e4141860f184223bc32186cf127619442e0855311551f3632c85558aaa11823ddc7bb0b622c923ddc5b10b4a1ecc3dd87c18c9a240a3ddc5b10b4a1ecc30087b58c9a24023d9c9111c92246a3d8c6b51bb11ebe2cc8b80881f2f5c20747a1896616642d883de8f3309ec0d889af04f118de32286470c96230c45c878f113509a628a863682470d3c2d884bd07620eb420281228373002c45b88bf084612ac443803d01de0e140258b8506b60e3439e876909d222d40dc8a710b3210c413441b9837229c23c7c78f0f2f281c17e87968cb3151432c4797940e06c413e8a070362141c4d484590f2d06061ae878f140e13f433981b1030209f43cbc56d1c0a19623c7c60b19361d664d485f3019635fc3ac864280ef) (ReplayFast.packedGroup 6 0x1c6407a886704b6217c0ec808f0122047c0b2883309be212c25984310be220fc35384930f26041a0b2c04b098217c41ff411f907605944198293023d05960ec80390096210c07a886702fe12544258d81028f10c42608b9b0ec605940a3417f8072210c035806d009e01bc026805100b21c640bf884b0786215a0bfc039108603d4433825b10be022c0488d81107e1a9c0bf838d06b6263a0bfc08d01221cf43b4853d024b144c5cd411f8072210c035806d009e01bc026805100b21c6407a886704b6217c045808d106612ac26f884b09660f7c0ed83e10e82034c229403980b203d4433825b10be0764354811f0d4e20fc01c883b006e25d43f6411f81ea219c12d800901ea219c35484e704b6217c0ec8c030f1a1e4c388876b023e26c44198125108e12f44ea897d051e08ca092c08d01221294278853e823f02444ba84c7108e216442540f581ea047c425885f09ce1a6c047808d012213d428a87bf0ba6216a08fc11f107603d442f869b0cde0764047809109ce13d40bf81251bd61da4561810682ff05fc035806d009e01bc0268051168602820bfc11f054e20ea092c8430096136208fc0f510be1a6c0478091023e01ac036804f00de013402880590e32049456f884302fe212c24a8de882ff1a3402c812502fe2b7c37f884304ca0234419819d108e12ac0edcc0907ea215a0cec0b7094e251a0bfcadf0dfe0164045808d091a215c25d84b31066211c1498e06824b049425e8657108d049607a885f0d36193442981250f2a1b4c3ef828b055a20fc16c8e26824b1fdc42f411f8f1a041e004862481eb03d441f86bb00b204940bf811f1812215c19b8ba7087a041a08fc06b00da013c037804d00a203d441f811f10761d0438b82ad17920a0472c81bb033905fe2db8e46824b12346b4411f81ea20fc035806d009e01bc026805100b21c645e486bb0df216dc4218d69091a0ae40ec8c17135a06ec08f8e2d0eae0cc208fc84b1bd20d8c4c5873881eb07641828651107603d41458299106638d4025811f020f193c42340f58ca220ec34f805903b203d471382d51476305c0c4831103ad03d632880f50e4903de153810713c103d656f87110dfe20ec035806d009e01bc026805100b21c64047808b011a2ef40f1819703760a9c4b7827b01a602bc07b88331c6a03245328843108e212c2488de881130d1422d4059809e0144035806d00de01340448e5900b202d632388628143193472c4059809e0144035806d00de01340448e5900b2065c050804f00de0144036804d00d61fa40478091177a1c443c6864d10ce096c42f80090ba21882050c04f00de0144036804d00d61fa40448e5900b2065c0478091051602842cf85a510be002442185d10ff2188441d878d0e2219343298867108e1aa4244883301ea05fc41f40a18516013c028806b00da01bc02680891cb219a432686a910cd022602c8197011e022c04885410112210c05088630b3202d442f8009024a2ef40ef828b0376322433685910d2612341ad8dcd180504962cc8541011e024438a87110e7e1e3431286210d26173c4bb8567091a1f8a05ac0a110c601640cb825b10ce04942cc8541011e022c04680910c1a0a1c58784e715920a2c24684f5037602d429f412586ae208a050c541006e191432588671076182c321408980b202240508541103102862cd8541032e023c045809110be02844318591037605cc42382b70d320934425883f1066139c14c86a710b202d654881da8143217c2cd85410d42023c04585910b1a06ec2ff81df1c3e300a044c0370112217c2cd80590a82023c048834f17a230c42e78a950142218c004868f0ffa12f45f0869305161194099862304e2062c3c6883b0e362cbc13540a197a2173c044885f00b2065c047809101421c443c686a10c4d0286047808b177a077c1458c1881130dbc2cd80590a82076405a886308720264306858f06aa06242b280a1011206ca04cc59b0d1e02643158bd0816b02d42a083bf0d3902d62a0805904be0764423812510ce17a405a829500d2088c526429580c606cc0c489f0824b150402c825f06de065c047808b052a20ec0d881a900d2049417a8cb50f4626ac0ed81bb10090bd6145829b04f20bd441f48058a8227c214ac54100b2065c047808b052a20143d189ab03b606ec4f848198c1a2d5a192c60d0649201614a8cb4818b192c41d4059818a20ec02c87f18c96218a3f6c06f00da01ac028804d009e1fc202cc0c510761fe43f6886704b6217c02c86a70e0e20fa3fcc04f00de0144036804d00d616643f8c6551cb101663f6886704b6217c005884f018a20ec40287930ed6195442985410b3227ec2b48059109614545bb848d158101662f9854100b21aa45da405980b2190a3f6c0c50ca220ea1abc69b0ff10316062886306ae1fb413d827d05160ae416a883f1c4e1c9c56188188fdb0314431835703b21fb441980470fe212344188835057219b426c85a5108520d621c885f100a1e54369883f053228f47134831818a04c443143579062217c34d886706ae1a9c41f435785ee0d5a418c25b0b3e25cc43388238d3e20fa3f8c0c510c61fc440cc8050872217a402c61b0fef002460147f18fda20cc057808b011a1e3437f810101f20a64069898d107d1fb60648036818b031434ec64510cd03163fb80c50d26))) (q (q (ReplayFast.packedGroup 6 0x3bc3fd406f80de201c027881f0046202c2d289930d62200c347808c80ff00b408487c080df01bc40786fb009e207c011880b005e204c015802d091e01fc40187a90ff611f458e87fe80ff01bc40786fb0046202c027881f005a207420c87fa80df1bec027881f0046202c2d2802f102600ac0168cbd01de1ffc3fd849908f9008e0118385005e204c01680310016205c28a849508d61d4439e8b7a804700dc0178813009e207c015802d0062209c24a800b0d5e0a1c40b8749051614543fd846b0eaa1b9407f81790046201a035c46b0a2a1f02017c04f103e00ac016803100d6206c0378bb5101601fc3fd80b7100e040c3ff802f101e129c1a0838b0e821b9423e402f816e201c03f87fb02061ffc14c804f103e01bc5da880b005e00ac259843113ae209c537811f89261c52081c04f163a207a05bc06b103602dc2598102816f01bc4e98803055a266c046c657101d01fe0278429103d01be354806b011a206a035c06f00d60ab4403804f103e10a43fd84eb0ffe16642a082b7101600ac01684ab08fa1c0431786af104d01ae035806f809e207c52c848d168601bc5bd8287104d01be027881f09d61ffc2cc899d101e296454b87fb091a00ac01687410dca01ba035c4c710162c8c3ff8bbf0ff612ac015802d00620a9c1568803100e11f4380873d0cae0e2c40783370f422e82027cdb3016e013c08f88031b6602dc40d807f00d6204c153899b0207194c40740b78efa1c5c0358813023e01fc017802b016e200c08187ff02fa07840cb8a83054e266c65c417d80fe01ac409811f051619a418d866a816f1df43bd89cd02fa203c08f807f00d6204c263880b005600b45df8b230ff61ffc05b84a709ad05f638b811f00fe01ac409802f00562e844cd85ab0b660a2c41387ff14de0ab4403411f80fe01ac409802b006220ac01b86450c96191c645882f1006206c3cb85fd1a1e202c3fd84af1b661dec39f838b066e1762050c6cf0d150246170868b046e1b3a03fc0a1023e206c048880300fe20ac03588130c92203c64584b1178a1e5c0b2c645105d0286050807f1056202c2548b7b02fe1ce2050c0a10d66209a050c0a1105e201c0358813005e00ac08f881b02ca05f43ff86ab104e29bc386817f92d236ca0bec11f1036024440180a1105e06bc1768a4482cb0a2c1ac411f80fe191c41540a180fe1914415409180fe192c415407f80fe206c354808d8c9a20ba045c41116da0e0203fc07f10061aa4328882e80ff01fc354882e80ff01fc00584f5102d01fe03f87ff00d6204c35786b1104e201c04587fb0fae05f4405408b80d613b4409407f80d6204c03f882f00ea19444014075857a0d62037c65708fa200c4c9880680db2f1c0d68a0680d7002c40b802f005a00c428a8c2b08e501463bd86e316b1013e32a881a803700e400d8be50085013601c801b00561ba201cc4e702ca024443380a1109601d4035806d009e01bc0268051023e1c640458863007220dc04684f50932183c4218cbd006d0596419809110ce0284425807500d601b4027806f009a014408f87190116218c01c8837011a139c71b8843092a18f2048c4e7006e0284425807500d601b4027806f009a014408f87190116218c01c883702ca20cc3548ccd0932210c309809082cb022c4318037098200e441b86a9187502860458863007220dc158808b10c600e441b806f00da01ac028804d009e05944ce84010b66028443341658116218c01c8837108e194c429807f0c9e219a03ac08b10c601d4433825b10be1a9c18b883e80eb1a4c01c88370d3e1a6c41f807510bd047e045886300722c7441b411989620d3c3a98820820f19041cf81890ad103d63208274818b1e5c231835116be09f2058c7531789024628a8b76811f329c099408b818a022c01c8837006e191c27181af10a5022e01c88370c8e214c04580b5006d022e0478833011a022c0588039106e191c4298dfd015e04044e687a50e021cf40488843158e0e3c01b86450d420cdc32c88670c7e217a05ac2a30b6a199a058cde50162125c42540b1891a00e441b82a313d60e7c3ed84a90306210a047c039106e0a2c047883f053a0a44419883b0162123424b84a90946212c421884700b2060a058c08f107e1a94145808d0122139c058884b0a2a1d8429e40b1811e20fc148883b053a38b4419408f8c8a219c356808f0516192c41d82f713f2089413b408f818a1acc01c883704ba26344b08cc080b32a6c0d08132807300e443180c500b2217c04788670d56325c01b408f8072191443140598072218c34e803910c6016441f80c50d5a00e443186a1011e024464f82f70fb613bc33e8deb0b9e1ee202cc03910c61a84058883b00b200e4431829b012226ac38887270f1a20543238aeb006e214c2e787970d05016641d803910c60a6c350866f00d601b4027806f009a014402c8719011e022c04881e3177a06f40cb80b5033e1c243c280f5102a1c9c56186250bce2baa07ac03910c60a6c350806b00da013c037804d00a2016438c809104ee1fa4152860110660b742568118816b00e405a40b18fe200e6035806d009e01bc026805100b21c640ec80f510ce096c42f80391086041c4238319109e047c41f86a709e202c43eb884b01a220ca08fc0f5062e219a083c4e70072210c035806d009e01bc026805100b2) (ReplayFast.packedGroup 6 0x22843e480370b9e26a42f48135115222ac1db83b504ea1ab444d825f13921974145829d172621b213ac7c90a26133c28c86ad113605fc12a8b9b10d909ae06f835d006d098e1a78bf0838719f40e18c7284a713bc22a8dbb017a1214131886c8387267c01b40fb806e070c12980370f2e03ea0e1c0370f2e070c64d402581be196c1d9803708ce00943cb827504d6070e01b87970cea070a13ac0370c161e5c2fe8abf06a22d7c07dc1c30d01009606f82370a2a03ec3a789c904ea192c01b8141004a22ac5268a4b140e088c5d588a714b622742d68bc6828300dc029c6ad00a619f42828958804b1a84234835b0282192c44d86a108d20d6c01b88a714b634dc5698025113909d606f89a905e2192c06f85e911561a844d482370a2a03ec3a7846906b627243bb864b006e141c233867f0d5a226c0a0811d1a6e2b4c012c34f0b6a00944364141925634da07dc0df006e03ec31b81411352141c134c2fb1929050601b80fb0c6e0b9c01b80fb189218da07dc0df076600dc0a080fb04a72d7c1a885f304d103ee0a080fb09de094c52580fb079608dc27b814104a6145406f864b076600dc4558275113a2f44422864b006e2f44453834f05aa13bc352876715a20d6c16c85b5004a21b46d2817916690b6635283050f1a1c944428b710a690ade1fd83f715a109d611b85150c96060c1db88a883071d9c28d81710f921e3412f81830b8e22a2129cc6f01bd050611b80fb09ee0f2c27786a50f1a1d9c28a80df0c9600dc34185cf135217a40e187c9115222ac1db825f113a094c063886d02f2050429e425f8f1a1d9c28d828f146d0506352878d0c96173c4d485e9038622a44558423113a0504129c037069e0c14325865b08c6024c2328133110a12fc6df82c70d7e229a0e1c9a9006e182c065825e81f71a943b382370a2a037c32583b3006e14e429b8179082e0f1c1f880fb10da1e5c0e18b5f0301070e1a885f307dd03ee35287670a2a14dc20b853902da1d6c26981210c9603ec0e182ef18de1d9c01b8a07149622ac617889d069e36920e1c64b0ece1a9429c816d01f61f2429b841702ee389401b81c3040e17d40378103149a22ac617889d069e2f4425f8e05114e04cc304858915a20d6c20541c3940e054c4d4806906a20fba0a9c0c702a503ee01b87970c161b0c0648351018a2d7c0d88dc681bf037c01b80fb182a14145af877281bf191c07d81c311721a9406f8921046e133442884ef10f209d414e8a0e838700dc0e180fa81bf03ec06f80370387305409eca070d5a25ac10d8a8681bf094c01b843101f6281c1038c150a0a2d7c27781c30a260adc09e80c9163e12d42418485064611d406f413d8c8e22e4448829b120a352401b86a108621f84325864510f220a40bc865d0f461e943d386911586273424986d30bfe187c4658215079a12c40be813d1b72121215bc1c91829070e32388b9120a070c2868878838700dc2188c150c8e315c448829b0522232c6f881c285231a8451684a9141d09d643c882914f9094e01b8d07182903ee07d8c9f182903ee129864711720a4413a8c15006e10c468785cf0c8e196c55d8d07120a03ec367852919a22fb46ff8891008e16fc68888cb0962127422f85a9018612040e740fb8c8e305401b8d0f10f20a7448286a3105205e407d84b111962b1c3cf851a84a7191c45c8c15006e0a4413a82370c96144c2678abb04a61b345af89050d460ada129c647182a00dc6878879053a19fc41486930d5605e448280fb0962094a07dc647182a00dc68788790862117c2418485015e0d6c06985eb01f624041a38add0e010ade3238905182a00dc6878879053a09c4129c8cb158e094c3d24291982a0bb413a8291052b0b2c166808705122ca411e8b3685230bb401b80c91abe28bc6548a86851f05c40bf427599363052138c34b17e108de005823684d700dc6f0835104d300dc305879708c6032c32c87310ada06c40d4827300d2030c34083ef081618c41cc8405085d08de11b864b114609a401b864711ea1e5c64d4269846e192c32380370016228c47a87970c161d6212fcc830aca118a11bc645001623fa010c3c9004108ce2da806d01271d4c049422d81ca2c1c54c40dd91e2145400588fc8073241412d89088047008c01c80dc803f008c01c801e844b008c01c83d083bf008c01c822c83b700e4011832c81ab00e406a4139804604e20cfc02300720b920cec0391b35060e01180390a4505fe0118039175d05f601c82de82cb008c5f34103804600e449840b7804600e437540a98072008c3734073804600e4039408d80721b2202ac03900a901fe01c86e080df00e436f406b80721b72027c0390e4500c613488b4805b00b40c48c16805f05a4223402d8d26062c1fe8d9d192e002c65082ed183e02a2015c6690cd612dc2e04023804620ac0b28023105600c4017802d0056201c32588030f2e014a016c02b100e1ab4018802f0bea281c638402b804620ac017804f191600ac016849700fe1d54372806b0ff60a745ce406b804620ac017804f0c96200c09980c9054a332c018404f804620ac027881f0c8e29c440d4031804620ac323881a805f203c01186491055008e0168031005e204c03787d90046203c247806a804701bc3ec804f103e008c40585a5005e204c01680310016205c28a846b0932)) (q (ReplayFast.packedGroup 6 0x152401b854701861904179802d08c6117c258833d193500b601b85490a8e030c2828a0716be09f410b8a86803b0bcc01b8643026600740168b5f04fa320c02d80690436074c0ca402d806e190c09981d3006e190c00e82f5086210d41798b8704e600b42258a2e84e7141464d402d806e141423280c907ce0ec41768a45008d007617a80370c8610c421a813305e606840c481a50b1e16445c38a07003a119406480cb04e6011c034805b07ce0ec200ec35b006e04cc0d28a07004210c447883b3091a0e5c06e84690ea22b0c00e83ef1bc100762ff80370266069450380210342225c1d980fb0b9e00742f78919193e23040168a60803b00dc503801c85eb00dc3218431086a04cc1d982f301f611442268c8505ea06242c78b87069600765af8de1003a17ea17ac03708a228bc179c0371b121504321813305ce11440d48d9685c300dc32085430a8a15643e842c183d229f214dc6b90a7909ae104864284b312f4560423781920aec25f80451bea2c5408d42299a0e246210eca71041304cc21881d301e907a63b387650e9e1bbc23687bb09a5071e27780211a9e0ecc01b805707da31dc28788c10d2e05140bc85390ece1d3c234826b08d9071608a813283070af43ea415f89663912051c037154221b40bc88a1048e14e43b38cbd0e9e22745ac84690146229a088c2c10c6502761b9810f008e0274088846482af04cc538412f8a820a1c357860d03d204ac20283ae822b071c3b640db80c604bc10e8940813b150454a89e6804b12f417b402184b20094322818311aa12a432389090cb6353411b84cd006e071446180211236027406484e305ea37f40cb81a909f62264099829b04a2197414887a30f3613bc56189ab0fb2118c28881dd1b5215742b185ff136d027646184a91106110c14e865d0f4a1dac23c84cf0a3500860128645046e060c12c81c511862354254864712121fcc32d8d4d0c9600dc222825d11320a6c32e87a30f361e943d389ab0e7a1f644e6876b0da60bcc233843105ea220c221803d08fa0404057809d00422f6c1c783f7022a0f1c28986cf05c205d411486f10de601fc05481570411008601b8445066e0c7c01084630e5e13bc37b815f01b50bd621880c9054a12d43cc42f391aa12a426688f309f636a468a860d06b604aa170c883088600f40ba80b884bb16bc1518666838b196c6a681c505c231da0e2c0370c8a191c484865b1a9a196406480af131a04ec0698503038a14aa12cc6450c8e0094484865b1a9a00dc3498d291b3a0a8409d8b650bf20bcc064865904b20974398859703ae06a417d8d4685e700dc1508b650bf204ec6fe8c7719960bd4179813308c60d7c1f2863b03ad0bee0338b0a85eb00dc1a882f3176201a2171c6591afd09d62b68bef0add060e13a81830b9e19143238025121200dc1a7865b1a9a0bd417b85610b5a166c2da87b3122e0b8c17d80c904fa015c23242fb910612b45ec42e39222246c3d18ac30ef20b8c4a181bb02750bde01b834f05ce118432c8a1c85eb009432282750306191c48480370cb6353411b84cd091a12c425f88f309f602d417a8443008e173c1a78bd90f461e6c3d28ac30fb21dac68a853d06b6105c1d585ad0b36377217ac65b1a9a2f643cd87d913ea0422173c0370c8204cc0d4856a84eb060c3228647004a242401b834f0cb6353411b84cd04ea0b9423183ed1b3a143c0a2893485cb00dc1a78d4d0c8204cc0d4856b0b5a34a213acd4d006e032c2fc8d28830719143238025121200dc1a7865b1a9a060c13a82d901961964701806885bf00dc3208c8f02650b6613a8d4d1b3a0bcc63b42758d2600dc6a680df17a20d3c03382750c82150c2a2865909d2118c23083e5097e34a402385ad07562d443454275806e347c69441838c8a009401b86471212196c6a680df069e08dc26683b30306019c13a81a909d223cc16c80c90186220c205849f06b62f643cd87d91a290b66322865b1a9a019c01b86471212037c1a784cd04ea06a427488f30266118c23084ef091a12fc27d8bd90f3a1e6c37787d909a63454084812104d509d632280370c8e242432d8d4d01be0d3c2b68bc70c82151432c827b0aaa13a423184bf09de13ec441850d054218da0c1c6450c8e00944848037069e196c6a682370766060c13a856d0cb209f213ac645006e191c484865b1a9a037c1a781b1035201a409984e9019620844798463091a12fc0a28bd90f361f6468a810904d70d6c0698253881602b20c1c0250cb62a246a640df835e16d45e3402581be192c32d83b3006e009424b84a9011635145a2889d0f2e343a045c03719161234325834f178a118450387971c0a37ec45081830179009606f864b076600dc0128c8b01f62284135808b069e12c41318461140e38140c1864b006e094c356863683070db4205408b84d61a4c3258025076608dc06f80fb11421f2401b889d05b2060c1fc84cf0a320504355889b1156108c45483b501161e9416f876b0b8e14fc0bb827481171a4c32e808b1a6d0b7e21187a30f4a2b0c3b58d9f033d060e32583b301be03ec454864b076608dc06f802501f6227416c826b0d26228401b81410d56226c455818301162dc20c1c3b5076e197414889c909ee060a045c89b05160a74275886d01ca263c0458b9a85b309ac349864b004a0ecc11b80df01f6) (ReplayFast.packedGroup 6 0x118a00cc3b301f600840058003003a006403ec03709c622046ca84ef11fa00e428783ed05be15b42b785430a8a196413d87cd1bfa0a8424688c11b3a05e403e84e911e203740ca407d891a15142a184cb01d202b4090828903ae021436084570a26336a00cc01d0042000c01b81a90266006402d846100fa0a9432185430f0d01f624688d3035e225c0d481b109de243c44084cb0c86150c2ad855701d202b41418145054201a446083e509ba246420f807d0d82115c36782890d0a318a03ec0850c2202fa02dc0370266016200cc037035204cc00c80598cb2190a00cc037036200840d781a9003a13a406e88f1070a04cc44b84ef076603ec48e800b11fa000c48787ef08c2123425f82b71102011c0e382d9003206f40df805902121d343a787ad0ece05d429b8539078e05e40b788c1015231dc3a2806b05aa10942f2867080b30084001890f056e002c47e87ef00460ee448a4019804200dc0998461097e22042468197001623f4001890f07660164069805b00320d6c20581e9015a14e409080f301e2134c0f087170ebd016e01b813307661d343a886ef0ef2134c2bc812106b6094a02cc021001623f4001890f021230b43a8874f06b61de43b38537082e0eac2d6823a8073019c23b401d806e0d4422c8d7f006e1134002c55d0c85000e0108037000600146d68541003a1b5447e401d804200140018dad0a8200dc2958021000a000c6d68541003a190a016c69306b9007600280031a9a007401b84310d5a1a2c0678c211635007600e8005000600846d68037086223c448a85971232167444b859b11a623042c38d45005a1e343a787ca805b09440948510800b000c00e80370b3216942d3859f00b2001432f84c1001600b41044005800600742cc8d6f000a1aa43354005803a166400180371ade1984002820900b2167c2d385a5056600b610b8bcb007235bc004805b005a173c29685d10cfa21e445c82d50d4e14445668b90805b085c0168655119621e445c8d49084612ac0bc86a704aa133c14d402d914a2274436802d1135016e454865512050166001801d0b3235bc6c1801d006e199404e4003803a00dc0cd8003003a00dc21886430afe151c67880e90511000e010805911021fbc03e848d04ca00742b883b3006e23c402d866f01f6241c07e8641026610cc225818511fa161c71488c1029a225c26583850b4224641cd80dd07fa09442ff80030ea21d543a78ac30da61d9c2f08a610f8e05d42f1817c800711b423480d7000505360d08c6081fb00dc35a80210766016c07d8059006e38a432188c10a92151c0da405b9b1229c4010801d1b12165c48c859d112e01f42a0891d006e04cc224844b19960b7c2e7858705420de44608d6103fa369c48a86910bfe172c3bf8a6080b301f401b84c100b205346c44059803a01f401b84c1097e0ecc07d80fd00b600dc02c864280b70ecc07d805b006d03f601b8d070b8901f61d980fd01f601f401b80c900b60a943b98e290c862d7c17f80590a0a11941a5804b187101f603e801d004200dc0fc88f108620874243824b0c8508762be864283f3119c07e801d006e0bb42c3809682b3030c22f40fd80fa008401b8d89043a22043898259026606a407e81f91afd03f60108037086223c46c48133003a166c469859d112e00f42cb8541015e114416f85cf122a161c1bc81fd02b203f4139c28b050103f607e86fd0df61e043ec85cb08de17fc1ad8d0a84b301f46b8421d80fa36240a6803683f300dc1a8846507da0b7a07ac0c901ea130a0a6c0c914e20a9407acccb026501f600e85990b4e01f204ec587050101f601b87b10da204ca016c54f099e053200ec01d005a2784016801d006e12f425982a700fa04cc07a844b031209ea03ec01d005a0a9c01b801d097a1304024802d050e02744c9807d03f1027604e802d003a1ec401b409d805a150404e864302e700dc22482e6813b00744f0802c804b009401b409991fe1944451402d805a35bc2a0801d006e087404c825902e6027212cc02d04b235ba04ccd6f006e1cdc6b78037013215042c2835514322c3a10ecb1d003905ce00e802d1ade00dc0b9821c84d322643288884813b16141a784bd013a1fd212cc541157600da01cc8ab0caa00e210bc8910caa2212104c8a30caa23d20a6c25104a901761a188ee805b0074098801d006e00b43548ba0805b00dc00e802d01de0534678805d0e0e096c10488a51156226c123886d110a153c12c889c80bb017465e8048841300dc337865500721c1c45c86a701de21e412d8891158212f446584930e2a1ca43e282670429053601b801d04b20822016c3b3003a03ec01b825b01de29c41048b1d05b50076010801d1b5a15043218021003a36b46a68541042e159c01b8c31140e17cc2b5802d026608240d181d30316053423284bf0c510536284814d05a1085e010801d1b5a150401b834f04d500b6010801d1b5a15046a68217005a190a10bc021003a35346d680370a82159c61889a9140e09a2016c03706a211344ac8c94803b00dc179801d0a92151c0618e29005a008400e8549006e151c061864107660bcc07d88c100b606d666f81b50a0a2a4c64d41b5910223c401b80c316be09f40da870515560ef4297869309de23f406e880d058106560f4853880b7151c2a482a5191a2654137402d803a)))) (q (q (ReplayFast.packedGroup 6 0x146a680411b5a098c4788003121e140448c8601001623f41da83b700ae1ddc3c6877b0dc6008c3f7805f0b9e26a46df861f026a225c0bf875301262f14063848d0a42220202fc021006e00146a680411b5a098c06e834f00ae1dec3b58023001623f41d9807109ee01fc0aa8171006e1a0c6398da5082e109c29e8b55050a123440686910482017a03fc041000a35340108003121e36b428089190c02008c02b87770f1a002c47e83b5076e1fbc1d9817f0c4a105c6d24071806e01040028d4d0042000c4878dad0a022464300802300ae1ddc3c6824f04c603741a7877b0ed6002c47e87ef0766369420b86250a7609240bb817103b5010602b87770f1a1df436987170ef61dac37187750dde008c0108005115a36b46a6800b11fa000c48787ef006e13bc2838a071352081c0a088c1122a027448c860100da234c00c889717fa0944312807f008201c428c813902b6134a036c02116b201b4478407f82ee0b5c183830d11a60a3400c8896808318041da83b70042230401b8a07040e1fbc03f819f02fe076c36d88d30032225c5fe81bf03c6077402082671721027601080051a9a36b401b80958d560d72036c037076e008446087ef0c02108c23c888100b6049429d405b82ee05c40cf4057804200146d68037122a000c4878d4d06ba1aac48c805b157623c458488d3069e015c11d81bb0d5a190c3a98281058e12fc02fc10508c9016e02b83b3006e00840028dad0006243c6a6835d0d56246448a8a6906b6102c11d81bb0c82151402d868318e60d442318dbb0511016e17089a880af0ecc01b8021000a36b4001890f1a9a0d743558919122a29a41ad840b047606ec3568a070cee37c402d85451a0600644698b0911e22a6402b405b800a353401b80211b5a0d7433986770006243c3558919122a2aec4788b0911a60d3c00c80b30ad9015e01b8431091625440744043806e00b60a089a90a0e27f2011c021000a36b46a6802d006d00662da85070031007e2da8263023200664d4806c800b008401b80051b1208a400c80051b1200dc00f8cb30046281c33b81c8804700146c48c9b003f00640028d89006e007c15a8c9f0d5a0c4a00fc5cf0042007c00c8005120e362400588fd0006243c01b88c10046032415d8c5714f623c406e8a07046e234c6a2842306c62d643a8874f019a2b0c3b3838d067e28dc0ce853c804700640028d89006e008c50380570391008e01088c100b60e1400f8019000a241c6c4800b11fa000c01b804306962d7c01184310962117c06581c900d1008e0108881118223c406e880d0546008c13c4043870a008444088c1006e2fc447880dd101a008c0a6813308c5008e010890f056e173c0ec80af0046010c36b805f02ea1d9c3b4874f04561484054405f80861b5c010890f122a18041da861b0036017c12787510f1a1e2c29087770f0202a411d822f12bd008e010890f122a18041da83b9056e05e430d81d90fde008c0ba805f0e021d4407c852101a605fc4c2861f03761e343bb823a80bf008448789150c02186c3f78ac30ef21e0c115824f0476257c03581870381008e010890f122a180430d87ef0ece1d943b486ff0eee1e0411580f90476257c0c3802280b7008444085cf003e002c47e8003121e234c595842300a21da456180950c3901462118790803f00dc0028d890d2632cc00c8021003e230415a83131379007e30d830507f900660028d89006e016c68383fd004200dc0028d891a0e246400c843111e2002c47e8003121e007c02f88d3012a014414b401f8042016c4608897006e00146c48d071232094400c8059086223c40998185120e002c47e8003121e1fbc5af8de10b9e037404a861f0ee61e343c98881101a1dac14c8179056e05d41e7801e80bf008401b80051b12341c48c8003121e017c04ac6011229017e01b834b0042016c4608897000a3624683891904a2000c2df890f00be173c1f3861f0f1a1ddc2ba835b074e12fc167405f8042225c01b80051b12341c48c801900b2016c460834b04a2000c48783b30d060fbc16a84170c4a1e343ca87770da615dc5c881bb012a220202dc037000a362400c8c9f00b317dc0994019800a362401b8019027a00146c48c9f0033008401b80051b12341c48c80191182225c4838003121e0ff448a85d10c0236fc3c6878b0f2a1dc43c086d312be07f402c80c911022cbc5c84059804200dc23183370aa2065c271827d00be220200cc021118200146c480371a0e0ff40108037000a362468389190a0a2d7c2778643112e002c47e8003121e1dcc44081790fae234c02c801901ba14e43b286ef14c500666c480370a0a2d7c3b980471a0e12c400c40599b1200dc2828b5f0ee6011c683848d101a006600c84590d8a00762948e2a803300dc2828b5f140e09f423081a5068a152a002c01900420ecc07d891d0016000c487803716de00142718881003a016421882df01ba20342e7805b08ca09ec13e84cb05420b5417282611181016e16f85cf006e10c4406802101ba23c444080cb089617e448c8a43122a18043908ad111a60d6c05a80470752105c35b40598042000c00583b301f60064002801d006e0164231401d806e138c440891d16de23f4487834f06a2234c5958d3f118236740bc860f11e20b8c55d4005806e06a40998005006e06a4099801900b6) (q (ReplayFast.packedGroup 6 0x3c6d4874f0ece30bc48d85b91af5003e07888e5022216cc097800f1ae503c62d9815f01e603d4558812f0f5e274407840f58016057c47984fb11aa16cc39d88830956044407a40f38016057c47984fb11aa16cc39d8883095604441a480f301eb36a43a7876701ea2c8a079c15f0a8203ca07ac00b00461a4c3578161123503ce2d981cd170d03c60ab800b1a26045439d84b306761392073c0050d2103662a1843b0c8501060a1871c801f06bc2d38981001e27ec1d1804081a326c41568af7062a0a0414183db0639033e60a8dac819b054466140bf8a0a24da048c64108bd009624b865b123e322c4068923091a34c41a784610192192c4044023804a23fc01188f50caa04c4451402f85721ac449a868b012200bc14f40b38d5e0d4a04dc0210d1501c6211849506c614f4066838d02e200fc36d80b6804b1f3c011c023004a1ac445b40258136232403880251145026e03888a3006e060c01186af11f6026c47b8071114600dc35488ff111e02cc33085531576239c2d188f8816701c44518037008621dc44780230d5e23ec051c2a701ee2e7c0cb8133023e1f1204dc071114600dc021887709560e1402480230d5e23ec1828599001e223c01e862f0e021c0c23e4041835e0dd4020804902262a0204cc24d09763914025814701a101c601186a90ca223fa02fc7c317d501060d785b3057a07dc0fd82390fd628ea011c68b004615042cc884d0d12331422383711636164a011c689082a008405383db11fe1cb43288c17114500863448415127e039a00bc5990d31001604280810509000e01b8003000a008c00b805f004235bc153804100e20264357899a8133235444184ab1ade002c0f880ce80e3008c02f804111aa005c44184ab004235bc0018595164a002c47f8071058a033c5ac81bb0e9e04ec3b38d5702c101c60118041000a017c0108d6f054e005c441800b11fe2c9446a84ab006e12cc4cd8ae50d26230c02887691586002459285df147101060118021000a000c02f80170c9a21e44658041164a193446585951ade1a6c00588f5104a01c4162861314f101c6326800b104a232c01b84b315ca22e423c876915862c3448140418c9a21e46b782a70b2a00dc00586af133612ac162885118320caa010c037000a00844a884310866017c00b80230006010404c807101360a9c140818f1cc626b204dc0090ca2227445088a706c624e204cc0370562028a038c0050b5600dc5e480030046005c02f802112a210cc21880410ca232bc3578b03091a05cc05980570132227445088a710da035c2ff851508e1010607885ff00122f2472085ab0d5e0362010c05f002e008c0028003006e008405f82a7055a0ac4134809b001632bc00486951aae01c402080f19106244446a88f309f631b204dc005017e03542a1809b0006017c01b802105620a9c15686650cc602ce0118005091a09a402f80170006002c0598651113a2284453886d048e31b45e685ff01b32c0c02b40b380460264246805f002e000c3f988831222245c47980b3019e0edc1dc80d9009d0356295803681471f54722848d16461a4c0058e410d62026400480a31222235447984fb1711028e32884f50146226a067c91111aa23cc27d832a817f005c01b8003000a017c0108283010e0a0405ac2d3047a1d2a059c05f002e008c00187f31106244446a88f31ac622bc01e846f185a1d443aa873d0dca0e2c190831f01a90086099802115b20276074828280bf0014011805f1ade26b401b8003000a005c011805f1ade271404e80b3086a04cc25e89e10b6e2c944ea8693008e0a9c2ca80ed01060e0c14081bb04fe177c22883a9082e07d454e857681670a9c01b86431bb20a0c05980c31c162762059c191182d02766b78037054e271421886431bb2032c04e83450696152c03482e9105902766b78037138a10c46ec803718ce032c2188643138a12f44ea800b0a1e00e41f284e9032210fa02fc037097a1f7c2d88e45197e2c3c02f407f869e0eb41d8840509f2304450e40258b620092036caf918ce02bc6dc83e080bf00dc2d880250245015e357895d09aa101c6704017800a0acc00b40418ca225ea00bc037000a1304011804116921fd4025805f002e015c22786790236052c61b4017806e000c00280230082130421b806d017a031c02f82a90b56005c335869316921fd4021826907662544218845100fe01a403885cf07de10bc5a984090d2101fe2a281a70ada173c038c00907ba1e343bb8d930ca20472036c0050046010401b84c100be2d243fa804b008619e408d845f08ca04cc219835100da01c409f806880e3018c61c406d82c6052418080110741017e161800480af00dc02b814f08b2017c03383ed12a2010c05e85431021017e005850e80af00dc15484c10cf211840a584db09c1010e26082bf01e901066b78037019201041bd84c107a604cc22f846107d22a7c2954041806e35bc15f80c904f620040c4828080470014001851d000a00dc354868b0d9e1a2411f81c307d60b2a010c02106921d72010c4310eba254433d4005804224540108003121e00146a68dad0082140448c86010046015c3bb878d0086230400588fd076e1dec3b586e30fde00dc02f88d316b2108c51c805b00da23c42e784cf08621a0c29e848d08b60d4463940438d5a010a02fc021006e) (ReplayFast.packedGroup 6 0x4141668dcf0e3a051406c89d90c92043421b88e4820b002c066823d050207fc00386890d222c440828301054a3084321854301d20012082c00905d63532003c097020a044c0038c550e95001e005871d00c6050c003411380120a24141872d048218540eb811185463532082c0970016031c0c781050511031e16580c705a50416004800b00820a0404b823f16aa184420a868b020a03b415586bc820b002c2a281050e5622bc32b8abb11c9041600486bc812f00240058081012e05ac0b380cd0d221a2c3a582cd0042064c0208b110d7a18ac3168568812f0a2404b8691167205a46434097851202040418097025a064458d8189031e18641698169024e009c4a0409780120a0c1448081002a150c59c868b012e18342c181050ace2cdc165810f861e1af2082c009123a0d2432488e4812f020c00a82890102186404b81d681ef0024141828903ae26840f781ed0c721af2068c0090669025e004891d001200dc6a6825d1a75010e00c80b0807b002c011403982ee0a3a018c8b5006222f445d88bf10de1c84458402183160dda004c00b0011005e3a5871d00c6050c5594009806e00f40048017127a2514503841516720bbc6f88b54802f002401e80210072005c0a88097182e26b438e80b4802f0b2c16681450e3a07ca004c03d002e008401b80bf007200240218097059a00cc0a28010812f05441804043982e01044d6403d806e025c295803d008603a41948c66808704cc0218dcf010e0ca4679404381a20b4a01ec0370a5604cc01e8021135a0a0c159840f00862be4231866306521a2c344812d088d025e01e80170012025c14481cf16521f940a180330021025e01e8017004200dc0208281182e0acc207809715f203b204bc3db02d61a42020c18f00822ca2004c0170012008401b8b1b0a92074c6788abb0502305c1078371056603343458097031619847338569179500f601b86a9127a251407b803d0c2a111c1b88b1b1671040e37784f501fb000c26840fb892a2e2207bc25b0d52029a07ac659018903ce3028e38818b118c06283510aca3782078c06f0e8d030e29b846907e60892011c023018503be32c855d1b2d02ee2588be8804702ec451802311ea0bb40c0803681a330743a58b1701cd01ce3558adb005601cc34440238046191c47e402d8d5a00b2044c4bf011102fe28380be818f050c00840c3818e23fa050c6ab1345022609980890141012e2da804a817b02f406182c6813f04cc044809e819b0b2c020c04105a5031e011864511f902ee011864b11f902ce2a086430ea60d3c087859b13f602cc343854113e2166c3a9834f021e27ec05986870f8610c409980bb0512348c07640bb81760d3c087859b0a82279c25f8a9508c902ee3a9834f021e166c4fd80b30d0e04142cd8753069e27ec05987c302660cec5eb8d2481670d3c09981a913f5028e2a28742814304cc22d845f06960304034409f8266056204dc6050205026621b845f08b602f406383510a8a095a03ac3fd0d2600ac6ce868915b601ce308844706e205a459c8c87051100366ae800c80db01cc18140578a2a18d2021c40f08be010c230404b835a2f1a021c3e9019a143a017c5490a8e02ec113402b96060282010c29f0d620ab43458281050610543e940178d5e1a2c4d180208013010c00b8009009600ac53f82b1197e0a9c4578123069900ae0048043049a00bc00b802b097a32f4023807e80570024021824d110623cc24c800b09f6005c34c84430056239416486570ece0664457404b8012010c65b8c531af5010e0048043097a00da021c01713c235b2017c0090832005c004802f06fe00da017c02f0d5e002458e8037008e048c6b6402f802e002434788e51c2e35ca015c693002e00ac34c809b1aad00ae3498009176a00ac156829f0c2a027c345402b8d26268c6ab4017801216942db85bb0b62005c35882ad00560a7c35880d0802f00242db8d571186169448885b1123616ec44c89170bbe003e6df878b0f02000c5a640098012390400b800f1c8e0022007c01711aa003c4798495001613ec004802f122236a43a88779127e015c2ff8296805f1834122800500ad005e46a800f11e6125400584fb00121abc2cf89111ac62b442ff802112b9003e05980099236235400b800f1212220c25585270016008c01788c31aae245c00485df0c3a1e2c3c987810ed6014463a402f92121954017403d8c2e2e8436785811569005e00b82c31185005e46a80171222002c004803d09f623cc6b181ca807b235418285270132002448d86a70bbe18743c587810006074200bc305006e06dc01e804b12120ffc6b5400f9236003c44c88d50016220c25580171186110c0218599007a0e94385404385322354255891b0a4e002c011891109ba137c27783a511e601b46338701066e372a017c02f115d005e35888d51106003c44c891b0016008c00b891109be23cc01b82ad133500f6007889911aa246c2938043115e16642a0873711e6161424a81bb06aa0cdc03a8883007a0a4c5d687410e2e29bc34c88c280eb166407740438b32003c44c88d5132610e4461891b00ea010c051888280eb10e448d85991326230c007889911aa002c01183a511ca12843858883022e23cc004821e801f003c07888e500ea35ca007c00b01e2239446a84a1074a044446184fb11e6))) (q (q (ReplayFast.packedGroup 6 0x1e6c3d287a7158626ac3ec876b0da6078c0f28d15021206fc2b982dd14c20844061813909ee05740b2405780da020c00b889b11561a8c0278045008e221401d803d0016015c537870f13561c4437787a30f1a19740a380030a6614c426840578376291a022c03b007a04c400b80830016226c02285b510da01c40bc865d0f361e943ec89cd0ed603fc08080d3015e015c05d889f09e21434289808b0909015e04188a1048e345470a853c809f01b401d803d0106005c44d88ab0d4604c4005848d073a013c32e80450f4a21b44e6876b02f203fc08080d3015e02c445080d100ae13bc04940b1802e226c041803d0962227c278850d0a26122c045c119073d01b601e8083002e226c45586a30262002c453808b091a19743d187a50ef21dac02785b500da12e4258886d113e05e4278853f082e052c1d5406d8f4a1dac3cd87d9091a020c45082471a2a19241ad889f075612fc20b8a1510d9013e0418017113622ac351800b091a19743d386d30f4a1dac3cd87d90f4626ac45387c9007a2214128806d1142091c68a81090a3e0d9405884bf10da05e43e385210a1a05d406b83cf009e13d4105817c8163363c041406d802e226c455888504a2020c351800b091a19743d386d30f4a1dac3d18ac3007a12e4258814710da03bc44f841b138e1f1c27f82d500da0a0459487b6811700f40418017113622ac3518131001602c40a48467029a197401b80d90116007407e84030f7a04fa0a6c8ab114e1e8c5618779028e105c1d4814b86b621520a3c8850106005c44d81471155052601e8083002e226c45586a3026202c444288a1004a34dc3d1879b15861f6468a835b0752105c0a3c84505b902c62da8be307620f9405880368263020c1a78d8e802f001c35686890d1610544dd801702d22d52017c541005d04be08781308087010c09740518d4e0142062c60b01890516266850e828713342854011899a0042009c4cd002505062668aac827f13341e0413d899a0f12011c4fd004504ee4dd8006826b040c2f6413182062e3a097c10f098901462558050825b043c10a4129886a1eaa062c797018904963508a38824704cc2c4411f8862071208ec54104dd046e1518200823315140c640bb886202ea07ec50504e101c66fd8082808732ec066400b8c962dc444d829d10da002c021889c801704644508247004a226c14e886d0d4a2dc40ec8c1501b2002c01183331bf20cac5c48a5b046a1d343a786ef0ece03f427785011156181c038411996e2226c14e8ab910d9010e01b8c1501b212fc02140758a8615140744009801201d205ec0090179033e00480ce81bb002406e4117801209d2089c00904590446004849a821f00241fe410d80120df2085c009157d041e0048d58820b00246a24079801201e2081c009165503de004880c81df002416340ed8012225a075c0090fdd039e00488c081a3002426440cd80122452063c009123102d6004891c815700244694097801223c2041c009115901fe004888080fb00242e1407b8012243a02fc0090b7900ce0048906805700242e24027801216fa00bc081010a002c3448a5f047e0332003c0091b1200160028289000e2ca416582cd047a2cdc010801703ae1504321856d064e02aa00bc009000a005a003c0050512001c0c7823d0431001e00380050056009c14182890b061a2418780d0804f00240028007005607bc16982830512002c01980c703ae0214013402b801200141418111000e0b4c00282890056017c03d80330e5a0a14348407b80120014144805f000e0a0c58d81d516aa2ce4087868a80bf002c0418085018e075c30a8541088100ae169828900160104063802b010a304c0eb4041806601ec4a6402b80120a0c013c10f14bd001e1698143000a0a2400585f90082025c003807f0d9e005458d8189018e009c2b78083020e122c24283930701001e004802b000e001402081430bf20a0c144800b010a02040e7824104720754009839f078a017c05a86311312036454483ef0c8a01f206cc0091a9902d631c856f07c602d42158391090d017e136805e816b0f8c5b3842a812f0a2404b807f014b0904073409785a60a2400585450312031c0b480270ad101fe0eb860d0256165c348841116722e5a020c009002f044414140058016033400b800b008208fc348800501d211fc56c40418e960814031871c802f002c0208203002d010669180c6802f00240058007002e1a44345804101d62d5430886bd0e563532020c00b00820a0400380170d221a2c03f80d30c8a0024005802311e2037423681030e9901fe004848d101a247c6a282ab021602cc03f862d0d79005e004800b00820a040b586cf01da0a946a740078012002c04b80070d22005c0638203031e1b3c144828101da0a946a64017802e0a2405a801705120a0c00386890d261a4404b800b0242036411e82cb02860c3c00980ab014a33bc14481d5122202140dd8513000a03bc1ad83810af202ec3ba86ef01ed03be00488c305060a2c48e8487091a19743ce86ef01ee263c3218883058e143407786c681ef002c01183a509a5036600b8283000e1a24348809716aa104420380d90596050c18780d1025617e407b40d9800e1a4404b8b55080e005c344800b040a2cdc03180f7002602ac53840178016005c0048097123a002c066823d0502) (ReplayFast.packedGroup 6 0x1da43b786ef15861b4c26980f31946056c09b81da803b1dcc0e48047096200742c5842d004e2f8c539845908ea152a00bc02905da005c683878f003319fc34180190529006e0dc853c803303f455d84b10bf6024404f821b044200640c8868504861b3a00bc2ed0156341c063807f01ce1e3c019801b0b1603742a780ed05461b2a006c0210a0a0a2c00b8029001a023c32180f5004a191c14e8878804b191c45c4021802e0a2c5af877304f209dc06580690356003200bc00905161f7400b401b803e00f200bc0e7002e006c076829900fe138c0648773097e088c5af8a070fcd006e00b80e705161494503808f0042032c03480fd0a4a281c0478021015e337c03d8d07018e00f411b807f03b20e1404b80dd01ee04240bc87510eaa1d3c56186e50ece05d41e780f900360334300824e804309e4231834b16bd005e14580ab1a0e031c01080ed0a4a281c0478643004a032462b801708c6025c082807b066e1082012cd07007a00942c5801e804b00840558097022209cc0dd806100f10086073829900fe03241458ae8803f039c06380cd000201ec03f80ab0c0228e43c587930f021dac0288b4c803312c4218848509060db46dd80fd00322aec5af8193059500662588431090a120c1b68dbb00c600f460380e300220e82005c00b0ea6190a005c0070032028c0498543018226a400f40018b9e00940198045001602d401b80010156007e1a7801f0b6a037c02580a3003208cc021856f01122f5c6dd8cef00420b4a00fc34f005a007c0178035002a150c2954035805a00d43058038806b00b44a88035018a118c07785050506021c2064035817a376a00fc34f007a10c4258803b12a2208400f80ef0252027200fc4b1131e0db40914001808a002c05a8025006600dc016800901ce0334000807b018e180401e85cf070a007c3c6878b0f261e543a787810ed61b4c5ac809700aa00d4029807d0085015621183850baa175c07585cf00fe040c0bc857b00a214f427784f70b9a146428b868300d601b416a80a904620c2200fc0cd00f6031c300801f012e037407d401f805a039c066807b018e180428880ed070a10c455d89510a8601d468d805508f6007a02ac0e919de1b3c245405382262e6a022c025008a00da026c4d10dda14e2022c033012a001a01ac98f1ba62e6a000c025006615042e78001006a165c5d583250c1a159c0958045080a0132022c0db0c72079c34340358002009401985cf001602d402285410b9e15b401a803d0c86162c029814100ee06cc031822302861a0a029c58b0a82190c2e7802d005e00e2022c541007a01142b1864300a6162c63f814080a7150406a4045806a15042b482f90d5a150401e8643008a062452986bf0b1e0dac3c480ee808b06cc099806700c6050c12b40358a821674022832f039a24ac2b38323006a0daa027c42f027a07aa000c265000101361c88a02808b151458240438a860d242b3403f8156008c05f8b590266025c25a864301ca346a00fc431000e190c5388691003e115c20986c0807710c4258834f17e205ec410879709d2019c0a24039826631fc0c481a301de0a02017c03d005e190c0998c7f017e06240c5868305120b4c17880e1002100be2a085430a8a32341418289055e02940eb402985da1dca012c54d004a0434355802f188e00a2017c54d020d0006003802f01420004012c0cd018e17440194001800e02842e7800300021a4c4b5810e8003000c00385cf006e000467880591935000600385cf000600bc01b8053088a162c0128cdf014200f409986430a8e005c08e87b5051619743cd87a50fb227343b5803917fe19743d289cd00021e9c369876b0f361f643ce86ef026619bc28a810901a602b4090803b08ba22f443e8043079e084c0ba817c807719bc2e885d70baa134c09684f702f900e60128001122623bc48288bf00ba21fc68a85dd0bb605e40ba808d0a7a2c4c37a80f1070e02e2017c003000e29c43058036802f15242a382a5191a2654017400b819a174c0634005823e29c2001c0050006227401b80b3019d000e00b80830016226c3528005095222a401c85cf0006036406785e91156344432e88850f3a1e041b385c8807303640028039014222aa01cc8a9010612a400b800b11361a9400285710f9200f4211865d0f461e944e48ac30e7a1dac01c841d0522146c1dd84f102e205e402285d10bae00ec03780550c061b643998511007e2cca022c25f0c06049201cc08309521a9432e87a50ed61e8c39e8ac308461f2428c85170a2a01146868d1103be03cc36b80b70e6a013423c8039007e0ed41ec838d06720da2026c4f300ad011628b8519010612a4352865d0f4e1b4c3d2876b0f462b0c32288af08461f2401d853f00da295c186403b8bae17540bb805b00de026a01cc6a50952108c0278d0c800b033c01c8073000900e60418017113622ac35188a70f9200f4005803b113a12a432e87a30f4a2b0c39e876b108a108c25486a305ba18743128249009a0d840228519016e1b6c036803902f20f546f3406d8a7e0f5c02bc4f702fd013621186a30c4a092410682dd09520e341c483d50e3e146c29f85190a2e13dc026404f807214fa022c4230a7a107401c403b802e020c005889b11561a8c45387c9007a01b401d804f008a2214128805711420094123865d0f46)) (q (ReplayFast.packedGroup 4 0x1a2420a8c3f16aa05a409d4001806e0004628810e8003004400180e7012a0014059807b018e0004066800b001e03b2002c03d0006033400080ab00220254063800500f638f4300801f1472025c3c68431096a1d3c01f800c800b004404a80090026001405f8156800b00142a0803d0d0631cc1a88077022e00544a88189041e013a002c59d0009004e008835d0006000404a80c70156108c07389a90ce619d4538843102660374082801301da006c0b6817900fe054c093839503a6083a001c0090c96000a009c59d0229004600480ce801b116c04c83510abe31f2004c00905da1dcc3c78d07007a003400b801109de281c28280590c8600743238879145622e2008c78f1a0e0064006c77300221e5c68384ef002e0034081865d0f4a1dac32388791172232c23c89048023341c3c7868300ca1dcc0108abb0b1600f416682cb002601040088b368043005c0068d070f1e040c32e87a50ed61e6c3ec87a3158601242e7803d004204cc645802300be00c408d85151a2a04bc18581351b7e34d2011c1330c8209ac0e98c5f00550086321833d0215004e01e808501020b341ca80130a95005e07380eb001a0334000801709de008c503850500b21e5c10382fd03921dcc076807f02f2341c063825104aa02ac321801d01ba03dc29c804d0eca) (ReplayFast.packedGroup 0 0x1c03980010d5a029c00089cb0d5a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  intro h48 h52 h58 h91 h93 h117 h122 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3946,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u93 Z1035 93),(R u7 Z1978 7),Z2807⟩,⟨⟨(R u71 Z311 71),Z4029,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2214,(R Z3208 u125 125)⟩,⟨⟨Z553,Z4147,Z553,Z553⟩,Z1533,Z2363,Z3436⟩,⟨(R Z789 u112 112),Z1795,Z2626,Z3803⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3968,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),(R u48 Z2025 48),(R Z2882 u52 52)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4053,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u91 Z1402 91),(R u48 Z2234 48),(R u48 Z3281 48)⟩,⟨Z580,(R u1 Z1653 1),Z2395,Z3613⟩,⟨Z873,Z1839,Z2679,Z3861⟩⟩,⟨⟨⟨Z163,Z3990,Z163,Z163⟩,(R u71 Z1155 71),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z454,Z4099,Z454,Z454⟩,Z1419,Z2265,Z3318⟩,⟨(R u70 Z664 70),Z1707,(R u121 Z2516 121),Z3660⟩,⟨(R Z919 u27 27),(R Z1900 u69 69),Z2696,Z3903⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4008,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1213,(R Z2167 u122 122),Z3096⟩,⟨⟨(R u91 Z506 91),Z4119,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u93 Z1508 93),Z2317,Z3375⟩,⟨(R u7 Z706 7),Z1752,Z2580,Z3756⟩,⟨(R Z975 u52 52),(R u70 Z1941 70),Z2765,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),(R u71 Z1994 71),Z2813⟩,⟨⟨Z315,Z4036,Z315,Z315⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R Z2221 u123 123),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z560,Z4151,Z560,Z560⟩,Z1611,(R Z2376 u112 112),Z3491⟩,⟨(R u65 Z821 65),(R Z1820 u52 52),Z2636,Z3826⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3972,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,Z2049,Z2886⟩,⟨⟨(R u65 Z409 65),(R Z4058 u117 117),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u91 Z1406 91),(R u48 Z2240 48),(R u127 Z3291 127)⟩,⟨(R u93 Z612 93),(R u65 Z1676 65),(R u127 Z2425 127),Z3618⟩,⟨Z880,Z1847,Z2683,Z3866⟩⟩,⟨⟨⟨Z189,Z3994,Z189,Z189⟩,Z1172,Z2145,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z463,Z4104,Z463,Z463⟩,(R u93 Z1462 93),(R Z2272 u112 112),Z3327⟩,⟨(R u70 Z673 70),Z1727,(R u121 Z2529 121),Z3708⟩,⟨(R u91 Z929 91),(R u6 Z1912 6),(R (R Z2721 u49 49) u61 61),Z3907⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4012,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u58 Z1289 58),(R (R Z2191 u41 41) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u91 Z516 91),Z4125,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u93 Z1512 93),(R Z2326 u125 125),Z3384⟩,⟨(R u71 Z727 71),Z1769,(R Z2589 u122 122),Z3761⟩,⟨Z979,(R u70 Z1949 70),Z2790,(R Z3929 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1076 6),(R u71 Z2002 71),(R u127 Z2840 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4041,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1388,Z2225,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z567,Z4156,Z567,Z567⟩,(R Z1634 u95 95),(R Z2381 u112 112),Z3510⟩,⟨(R u65 Z834 65),Z1826,(R Z2644 u123 123),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1124 7),(R u121 Z2093 121),Z2902⟩,⟨⟨Z424,Z4090,Z424,Z424⟩,(R u91 Z1410 91),Z2251,(R u127 Z3297 127)⟩,⟨(R u93 Z625 93),(R u65 Z1684 65),(R u48 Z2440 48),Z3637⟩,⟨Z889,Z1851,Z2687,Z3878⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3998,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1181,Z2152,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z472,Z4109,Z472,Z472⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),(R (R Z2297 u41 41) u61 61),Z3337⟩,⟨(R u70 Z679 70),Z1736,(R (R Z2564 u49 49) u52 52),Z3721⟩,⟨Z937,(R u6 Z1921 6),Z2754,Z3915⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4020,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1309,(R Z2195 u59 59),(R Z3182 u61 61)⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,(R u93 Z1517 93),(R u48 Z2330 48),Z3412⟩,⟨(R u48 Z749 48),Z1777,Z2594,Z3778⟩,⟨Z992,(R u7 Z1962 7),Z2794,Z3934⟩⟩⟩,⟨⟨⟨⟨Z35,Z3962,Z35,Z35⟩,(R u70 Z1091 70),(R u48 Z2016 48),(R Z2855 u117 117)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4046,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1392,(R u48 Z2230 48),Z3277⟩,⟨⟨Z575,Z4162,Z575,Z575⟩,(R Z1638 u95 95),(R u48 Z2386 48),Z3564⟩,⟨Z849,Z1831,Z2675,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3982,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),(R u121 Z2102 121),Z2908⟩,⟨⟨Z446,Z4095,Z446,Z446⟩,Z1414,Z2258,Z3305⟩,⟨(R u6 Z647 6),Z1694,(R u48 Z2458 48),Z3652⟩,⟨Z897,Z1869,Z2691,Z3898⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4004,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1198,Z2161,(R u58 Z2972 58)⟩,⟨⟨Z481,Z4114,Z481,Z481⟩,Z1494,Z2306,Z3352⟩,⟨(R u7 Z697 7),Z1744,Z2573,Z3735⟩,⟨Z951,Z1926,Z2758,Z3919⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4025,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1318 u89 89) u122 122),Z2200,Z3204⟩,⟨⟨Z549,(R Z4135 u117 117),Z549,Z549⟩,Z1522,(R u48 Z2341 48),Z3424⟩,⟨(R u48 Z758 48),Z1784,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3789⟩,⟨Z1002,(R u7 Z1973 7),(R Z2801 u117 117),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3947,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u93 Z1041 93),(R u71 Z1988 71),Z2809⟩,⟨⟨(R u71 Z312 71),Z4030,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),(R Z2217 u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z554,(R Z4148 u117 117),Z554,Z554⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),Z2365,Z3437⟩,⟨(R Z790 u112 112),Z1798,Z2627,Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3969 u117 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R u48 Z2028 48),Z2883⟩,⟨⟨(R u65 Z396 65),Z4054,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1403 91),(R u48 Z2235 48),Z3282⟩,⟨Z593,(R u65 Z1670 65),(R u127 Z2420 127),Z3615⟩,⟨Z875,Z1840,Z2680,Z3862⟩⟩,⟨⟨⟨Z164,Z3991,Z164,Z164⟩,(R Z1158 u95 95),Z2112,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z457,Z4100,Z457,Z457⟩,Z1420,Z2269,Z3319⟩,⟨(R u70 Z667 70),Z1718,(R u121 Z2522 121),Z3677⟩,⟨Z925,(R (R Z1901 u69 69) u117 117),Z2698,Z3904⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4009,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1215,(R Z2168 u122 122),Z3097⟩,⟨⟨Z507,Z4120,Z507,Z507⟩,(R u93 Z1509 93),Z2320,Z3376⟩,⟨(R u71 Z717 71),Z1754,Z2583,Z3758⟩,⟨(R Z976 u52 52),(R u70 Z1944 70),Z2766,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1071 6),(R u71 Z1997 71),Z2819⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4037,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1375,(R Z2222 u123 123),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z561,(R Z4153 u117 117),Z561,Z561⟩,Z1612,(R Z2377 u112 112),Z3498⟩,⟨(R u65 Z824 65),(R Z1823 u52 52),Z2639,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1116 7),(R Z2059 u112 112),Z2887⟩,⟨⟨(R u65 Z412 65),Z4059,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1407 91),(R u48 Z2241 48),(R u127 Z3292 127)⟩,⟨(R u93 Z616 93),(R u65 Z1679 65),(R u127 Z2427 127),Z3619⟩,⟨Z882,Z1848,Z2684,Z3868⟩⟩,⟨⟨⟨Z190,Z3995,Z190,Z190⟩,Z1174,Z2147,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z466,Z4106,Z466,Z466⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R Z2274 u112 112),Z3331⟩,⟨(R u70 Z674 70),Z1730,(R Z2537 u117 117),Z3716⟩,⟨Z931,(R u6 Z1914 6),(R (R Z2722 u49 49) u61 61),Z3908⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4015,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1290 u25 25),(R Z2192 u41 41),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u91 Z519 91),Z4126,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u93 Z1513 93),(R Z2327 u125 125),Z3385⟩,⟨(R u71 Z730 71),Z1772,(R Z2591 u122 122),Z3762⟩,⟨Z981,(R u70 Z1950 70),Z2791,(R Z3930 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1077 6),(R u71 Z2003 71),(R u127 Z2841 127)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4042,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1389,Z2227,Z3264⟩,⟨⟨Z568,(R Z4158 u117 117),Z568,Z568⟩,(R Z1635 u95 95),Z2382,Z3512⟩,⟨(R u65 Z837 65),Z1827,(R Z2645 u123 123),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3979,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1127 7),(R u121 Z2096 121),Z2903⟩,⟨⟨Z425,Z4091,Z425,Z425⟩,(R u91 Z1411 91),Z2252,(R u127 Z3299 127)⟩,⟨(R Z628 u69 69),(R u65 Z1685 65),(R u48 Z2446 48),Z3641⟩,⟨Z892,Z1852,Z2688,Z3881⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4001,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1191,Z2154,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z474,Z4110,Z474,Z474⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R (R Z2299 u41 41) u61 61),Z3339⟩,⟨Z682,Z1741,Z2568,Z3722⟩,⟨(R u91 Z939 91),(R u6 Z1923 6),Z2755,Z3916⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4021,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,(R (R Z2196 u41 41) u59 59),Z3198⟩,⟨⟨Z533,Z4130,Z533,Z533⟩,Z1518,(R u48 Z2331 48),Z3415⟩,⟨Z751,Z1778,Z2613,Z3784⟩,⟨Z998,(R u7 Z1965 7),Z2796,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3965,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R u48 Z2019 48),Z2859⟩,⟨⟨Z368,Z4050,Z368,Z368⟩,Z1393,Z2231,(R u48 Z3278 48)⟩,⟨⟨Z577,Z4163,Z577,Z577⟩,Z1639,(R u48 Z2387 48),Z3566⟩,⟨Z858,Z1833,Z2676,Z3858⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,(R u71 Z1146 71),(R u121 Z2104 121),Z2909⟩,⟨⟨Z450,Z4096,Z450,Z450⟩,Z1415,Z2259,Z3308⟩,⟨(R u6 Z648 6),Z1695,(R u48 Z2459 48),Z3654⟩,⟨Z898,Z1880,Z2693,Z3900⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4005 u117 117),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1200,(R Z2164 u122 122),Z3052⟩,⟨⟨(R Z500 u27 27),Z4116,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1496,Z2309,Z3353⟩,⟨(R u7 Z700 7),Z1746,Z2574,Z3737⟩,⟨Z972,(R u70 Z1935 70),Z2759,Z3920⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4026,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1319 u89 89) u122 122),Z2201,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z550,Z4136,Z550,Z550⟩,Z1523,Z2360,Z3432⟩,⟨Z771,Z1786,Z2621,Z3791⟩,⟨Z1003,(R u7 Z1974 7),(R Z2802 u117 117),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1053 u69 69) u117 117),(R u71 Z1991 71),Z2810⟩,⟨⟨(R u71 Z313 71),Z4032,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2219 u123 123),(R u127 Z3245 127)⟩,⟨⟨Z556,Z4149,Z556,Z556⟩,Z1587,Z2372,Z3439⟩,⟨Z792,Z1799,Z2630,Z3813⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3970 u117 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),Z2034,(R Z2884 u52 52)⟩,⟨⟨(R u65 Z399 65),Z4056,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1404 91),(R u48 Z2236 48),(R u48 Z3283 48)⟩,⟨(R (R Z601 u5 5) u29 29),(R u65 Z1673 65),(R u127 Z2422 127),Z3616⟩,⟨Z876,Z1841,Z2681,Z3863⟩⟩,⟨⟨⟨Z187,Z3992,Z187,Z187⟩,Z1163,Z2117,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,Z1421,(R Z2270 u112 112),Z3320⟩,⟨(R u70 Z668 70),Z1721,(R u121 Z2523 121),Z3689⟩,⟨(R u91 Z926 91),(R (R Z1904 u69 69) u117 117),Z2699,Z3905⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4010,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,(R Z2169 u122 122),Z3098⟩,⟨⟨(R u91 Z510 91),Z4121,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u93 Z1510 93),(R Z2323 u125 125),Z3380⟩,⟨(R u71 Z721 71),Z1760,Z2586,Z3759⟩,⟨(R Z977 u52 52),(R u70 Z1946 70),Z2768,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1073 6),(R u71 Z1999 71),(R u127 Z2837 127)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4038,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1386,Z2223,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z563,Z4154,Z563,Z563⟩,Z1613,(R Z2378 u112 112),Z3508⟩,⟨(R u65 Z828 65),(R Z1824 u52 52),(R Z2641 u123 123),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3974,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1120 7),(R Z2061 u112 112),Z2890⟩,⟨⟨(R Z417 u89 89),Z4060,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u91 Z1408 91),(R u48 Z2242 48),(R u127 Z3294 127)⟩,⟨(R u93 Z618 93),(R u65 Z1681 65),(R Z2430 u112 112),Z3620⟩,⟨Z884,Z1849,Z2685,Z3874⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3996,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1176,Z2148,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z468,Z4107,Z468,Z468⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2276,Z3333⟩,⟨(R u70 Z676 70),Z1731,Z2541,Z3718⟩,⟨(R u91 Z933 91),(R u6 Z1915 6),(R (R Z2726 u49 49) u61 61),Z3913⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4016,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1306,(R (R Z2193 u41 41) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z522,(R Z4127 u117 117),Z522,Z522⟩,(R u93 Z1514 93),(R Z2328 u125 125),Z3388⟩,⟨Z739,Z1774,(R Z2592 u122 122),Z3763⟩,⟨Z982,(R u70 Z1951 70),Z2792,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R u71 Z2004 71),(R u127 Z2849 127)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4043 u117 117),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1390,(R u48 Z2228 48),Z3275⟩,⟨⟨Z569,(R Z4159 u117 117),Z569,Z569⟩,(R Z1636 u95 95),(R u48 Z2383 48),Z3514⟩,⟨(R Z840 u89 89),Z1828,(R Z2646 u123 123),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3980,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1129 7),(R u121 Z2098 121),Z2906⟩,⟨⟨Z434,Z4092,Z434,Z434⟩,Z1412,Z2253,Z3301⟩,⟨Z633,Z1687,(R u48 Z2450 48),Z3645⟩,⟨Z894,Z1860,Z2689,Z3895⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4002,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1193,Z2156,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z475,Z4111,Z475,Z475⟩,Z1481,Z2303,Z3341⟩,⟨Z686,Z1742,Z2570,Z3724⟩,⟨(R u91 Z942 91),(R u6 Z1924 6),Z2756,Z3917⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4022,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1316 u89 89),Z2197,Z3199⟩,⟨⟨Z535,Z4133,Z535,Z535⟩,Z1519,(R u48 Z2332 48),Z3417⟩,⟨(R u48 Z752 48),Z1780,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3786⟩,⟨Z1000,(R u7 Z1967 7),Z2797,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3966,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),(R u48 Z2022 48),(R Z2880 u52 52)⟩,⟨⟨(R u1 Z370 1),Z4051,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1394,Z2232,Z3279⟩,⟨⟨Z578,Z4165,Z578,Z578⟩,(R u1 Z1644 1),(R u48 Z2389 48),Z3602⟩,⟨Z860,Z1834,Z2677,Z3859⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,(R u71 Z1148 71),(R u121 Z2106 121),Z2910⟩,⟨⟨Z451,(R Z4097 u117 117),Z451,Z451⟩,Z1416,Z2263,(R Z3316 u112 112)⟩,⟨(R u6 Z650 6),Z1704,(R u48 Z2460 48),Z3656⟩,⟨Z902,Z1883,Z2694,Z3901⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4006 u117 117),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1207,Z2165,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨(R u91 Z503 91),Z4117,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1497,Z2313,Z3372⟩,⟨(R u7 Z703 7),Z1749,Z2577,Z3738⟩,⟨(R Z973 u52 52),(R u70 Z1938 70),Z2760,Z3921⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4027 u117 117),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1320 u89 89) u122 122),Z2203,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z551,Z4137,Z551,Z551⟩,Z1525,Z2361,Z3433⟩,⟨Z777,Z1789,Z2623,Z3792⟩,⟨Z1004,(R u7 Z1976 7),(R Z2803 u117 117),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3953,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1057,(R u71 Z1993 71),Z2812⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4035,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),(R Z2220 u123 123),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z557,Z4150,Z557,Z557⟩,Z1609,Z2374,Z3443⟩,⟨(R u1 Z804 1),Z1806,Z2633,Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3971,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),Z2038,(R Z2885 u52 52)⟩,⟨⟨(R u65 Z405 65),Z4057,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1405 91),Z2238,(R u48 Z3284 48)⟩,⟨(R u93 Z609 93),(R u65 Z1675 65),(R u127 Z2424 127),Z3617⟩,⟨Z878,Z1846,Z2682,Z3864⟩⟩,⟨⟨⟨Z188,Z3993,Z188,Z188⟩,Z1170,(R Z2139 u41 41),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,Z1427,(R Z2271 u112 112),Z3324⟩,⟨(R u70 Z670 70),Z1722,(R u121 Z2528 121),Z3690⟩,⟨Z928,(R u6 Z1909 6),Z2703,Z3906⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4011,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u58 Z1287 58),Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u91 Z512 91),Z4123,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u93 Z1511 93),(R Z2325 u125 125),Z3382⟩,⟨(R u71 Z723 71),Z1763,(R Z2588 u122 122),Z3760⟩,⟨Z978,(R u70 Z1947 70),Z2778,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3957,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1074 6),(R u71 Z2000 71),Z2839⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4039,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1387,(R u48 Z2224 48),(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨⟨Z566,Z4155,Z566,Z566⟩,Z1626,(R Z2379 u112 112),Z3509⟩,⟨(R u65 Z830 65),(R Z1825 u52 52),(R Z2642 u123 123),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3975,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1122 7),(R Z2062 u112 112),Z2896⟩,⟨⟨Z421,Z4061,Z421,Z421⟩,(R u91 Z1409 91),Z2243,(R u127 Z3295 127)⟩,⟨(R u93 Z622 93),(R u65 Z1682 65),(R u48 Z2436 48),Z3632⟩,⟨Z886,Z1850,Z2686,Z3875⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3997,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1178,Z2150,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z469,(R Z4108 u117 117),Z469,Z469⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),Z2278,Z3335⟩,⟨(R u70 Z677 70),Z1733,Z2560,Z3719⟩,⟨(R u91 Z935 91),(R u6 Z1920 6),Z2753,Z3914⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4019,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1307,(R (R Z2194 u41 41) u59 59),Z3158⟩,⟨⟨Z527,Z4128,Z527,Z527⟩,(R u93 Z1516 93),Z2329,Z3401⟩,⟨(R u48 Z746 48),Z1775,(R Z2593 u122 122),Z3764⟩,⟨Z986,Z1952,Z2793,Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),Z2011,(R u127 Z2850 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4045,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1391,(R u48 Z2229 48),(R u48 Z3276 48)⟩,⟨⟨Z574,(R Z4160 u117 117),Z574,Z574⟩,(R Z1637 u95 95),(R u48 Z2384 48),Z3515⟩,⟨Z845,Z1830,Z2674,Z3847⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3981,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),(R u121 Z2100 121),Z2907⟩,⟨⟨Z437,Z4093,Z437,Z437⟩,Z1413,Z2257,Z3303⟩,⟨(R u6 Z641 6),Z1693,(R u48 Z2456 48),Z3651⟩,⟨Z896,Z1866,Z2690,Z3897⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4003,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1194,Z2158,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z478,Z4113,Z478,Z478⟩,Z1493,Z2304,Z3351⟩,⟨(R u7 Z694 7),Z1743,Z2571,Z3733⟩,⟨Z947,(R u6 Z1925 6),Z2757,Z3918⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4023,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1317 u89 89) u122 122),Z2198,Z3200⟩,⟨⟨Z548,Z4134,Z548,Z548⟩,Z1520,(R u48 Z2333 48),Z3422⟩,⟨(R u48 Z755 48),Z1783,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3787⟩,⟨Z1001,(R u7 Z1971 7),(R Z2800 u117 117),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3967,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),Z2023,(R Z2881 u52 52)⟩,⟨⟨(R u1 Z379 1),Z4052,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1395,Z2233,(R u48 Z3280 48)⟩,⟨Z579,(R u1 Z1647 1),Z2393,Z3611⟩,⟨Z870,Z1836,Z2678,Z3860⟩⟩,⟨⟨⟨Z162,Z3989,Z162,Z162⟩,(R u71 Z1152 71),(R u121 Z2107 121),Z2911⟩,⟨⟨Z453,Z4098,Z453,Z453⟩,Z1417,Z2264,Z3317⟩,⟨(R u70 Z661 70),Z1705,(R u48 Z2461 48),Z3658⟩,⟨Z905,Z1889,Z2695,Z3902⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4007,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1210,(R Z2166 u122 122),Z3095⟩,⟨⟨Z504,(R Z4118 u117 117),Z504,Z504⟩,(R Z1506 u29 29),Z2315,Z3373⟩,⟨(R u7 Z704 7),Z1751,Z2579,Z3741⟩,⟨(R Z974 u52 52),(R u70 Z1940 70),Z2764,Z3922⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4028,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u91 Z1356 91),Z2209,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z552,Z4138,Z552,Z552⟩,Z1526,Z2362,Z3434⟩,⟨(R Z787 u112 112),Z1794,Z2624,Z3801⟩,⟨(R u93 Z1032 93),(R u7 Z1977 7),Z2806,Z3945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
