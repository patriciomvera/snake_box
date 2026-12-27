import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8389500989) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 15704342533) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211759) (lf 122060489179290)) (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 14630469649) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840311491) (lf 123710025179345)) (node (node (lf 1253401) (lf 3490115) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 14227767350) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 66527500738633)) (node (node (lf 4228128799) (lf 3285391) (lf 4228128799) (lf 4228128799)) (node (lf 66524279021593) (lf 131956025983066) (lf 66524279021593) (lf 66524279021593)) (lf 8855446076609906966672) (lf 139104127590573))) (node (node (node (lf 303109) (lf 8389599297) (lf 303109) (lf 303109)) (node (lf 30239724199971) (lf 12080021511) (lf 30239724199971) (lf 30239724199971)) (lf 4362592317) (lf 105180088500219139439820828)) (node (node (lf 3422724115) (lf 3522851) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 92369177608216) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 7181492323)) (node (node (lf 119309428007061) (lf 3342667) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782372) (lf 125356808634426) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 14966579351) (lf 3473785) (lf 14966579351) (lf 14966579351)) (node (lf 103916399583387) (lf 983142) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456545771540) (lf 132507192090831))) (node (node (node (lf 40134926082057) (lf 3260675) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 15033171975) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 869299194305118368) (lf 139103053717709)) (node (node (lf 46732801155093) (lf 3326251) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 98967321215016) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077023240) (lf 130307766132901)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638441930791) (lf 138551351017536) (lf 34638441930791) (lf 34638441930791)) (lf 7449731143) (lf 1941613)) (node (node (lf 123705863938201) (lf 1105925) (lf 123705863938201) (lf 123705863938201)) (lf 35738221977645) (lf 1540282755446358038) (lf 132507192107217))) (node (node (node (lf 1417349) (lf 3244301) (lf 1417349) (lf 1417349)) (node (lf 32438747504683) (lf 11274616849) (lf 32438747504683) (lf 32438747504683)) (lf 46734143692867) (lf 12913153249393756454942)) (node (node (lf 7822230220957885309060) (lf 3506487) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91880723694654925561987088) (lf 102266661453876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262138234951729288) (lf 13208364209916567142438)) (node (node (lf 2214830101) (lf 3424613) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136309) (lf 128657088397396) (lf 66524279136309) (lf 66524279136309)) (lf 62128917192777) (lf 110016382146554406048989228)) (node (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 51133398278171) (lf 1007667)))) (node (node (node (node (lf 1335429) (lf 16980476124) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 983045) (lf 125905692598437) (lf 125905692598437)) (lf 11732417495893935505438) (lf 68725987057755)) (node (node (lf 1187857) (lf 3424537) (lf 1187857) (lf 1187857)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 123709890896033)) (node (node (lf 10330320810210796666888) (lf 3342661) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959873587) (lf 15301640246) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 66528037642281)) (node (node (lf 4228112407) (lf 3482023) (lf 4228112407) (lf 4228112407)) (node (lf 106115288604825) (lf 15033221216) (lf 106115288604825) (lf 106115288604825)) (lf 5704933443) (lf 9298240007368015970476))) (node (node (node (lf 1351813) (lf 8121098337) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 12482723847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96716463925156082222497824) (lf 139103322218715)) (node (node (lf 82814444134824463330082835) (lf 3309861) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 105563317338136) (lf 12684992677) (lf 12684992677)) (lf 98530627489893313900199942) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3375445) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608667668) (lf 12483231802) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 109412288176133265261609034)) (node (node (lf 35736342749209) (lf 3219847) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844155546) (lf 138554169589866) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237781) (lf 16040943823))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 835591) (lf 128104984289447) (lf 128104984289447)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 86321931657363) (lf 3326257) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 109962437656616) (lf 11745452199) (lf 11745452199)) (lf 128107132035271) (lf 129757943210148)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680279) (lf 123158724870216) (lf 34638307680279) (lf 34638307680279)) (lf 14966989007) (lf 62129722712109)) (node (node (lf 8264866511433774596240) (lf 1187845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311901) (lf 123709622493385) (lf 132507191877809))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 442385) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 15101321423)) (node (node (lf 30238650343447) (lf 3440955) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 12080300084) (lf 106114751783085) (lf 106114751783085)) (lf 50033081294923) (lf 66527500755045)) (node (node (lf 10805813403) (lf 3359079) (lf 10805813403) (lf 10805813403)) (node (lf 31339772715033) (lf 14630469718) (lf 31339772715033) (lf 31339772715033)) (lf 114912858317001) (lf 132507057873069)) (node (node (lf 29139809902627) (lf 14227767301) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 104576584825608357357961242) (lf 1666398938913718322)))) (node (node (node (node (lf 1597575) (lf 139104060407996) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 139271) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575611) (lf 51133398294557)) (node (node (lf 663569) (lf 3244315) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 15704342545) (lf 7315267629) (lf 7315267629)) (lf 8412670170696942895236) (lf 1013431976714764448)) (node (node (lf 10330428900450345582600) (lf 3375433) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 983094) (lf 3959840787) (lf 3959840787)) (lf 5167996997) (lf 128108474212521)) (node (node (lf 10805829787) (lf 3473779) (lf 10805829787) (lf 10805829787)) (node (lf 105565532782744) (lf 138553498501216) (lf 105565532782744) (lf 105565532782744)) (lf 5839151123) (lf 62129856929895))) (node (node (node (lf 188423) (lf 1729450434685173824) (lf 188423) (lf 188423)) (node (lf 95668720124038) (lf 13422362631) (lf 95668720124038) (lf 95668720124038)) (lf 106115691389105) (lf 121510733455517)) (node (node (lf 84672462880915) (lf 3375401) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 119856968712216) (lf 1433647) (lf 1433647)) (lf 113263121064070) (lf 59930430971941)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 12885606464) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 131407546245291)) (node (node (lf 87046200935750735069642768) (lf 3441021) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026805) (lf 990910679573102740) (lf 7584211053))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 16107044871) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 1826911)) (node (node (lf 117110136283283) (lf 3424565) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 114912455598217) (lf 57731273482311)) (node (node (lf 120409073901723) (lf 3342687) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947542) (lf 131954818023496) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714443) (lf 68726792478797)) (node (node (lf 2885984291) (lf 10201636888) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 123159866671304) (lf 1085498367919587536))) (node (node (node (lf 647185) (lf 3293455) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 12885426193) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 1008928926708908190)) (node (node (lf 47830836371475) (lf 3211583) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607919) (lf 12080431156) (lf 132504104607919) (lf 132504104607919)) (lf 12175256455500821782594) (lf 62129454243913)) (node (node (lf 10805813397) (lf 3506535) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 15704342614) (lf 35737953542169) (lf 35737953542169)) (lf 132505178595529) (lf 139104127639757)) (node (node (lf 29140078370853) (lf 14630469637) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 122610379350219) (lf 8389615707)))) (node (node (node (node (lf 873787397950718084) (lf 16040845503) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 10200743943) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 68725987057749)) (node (node (lf 1712273) (lf 3178785) (lf 1712273) (lf 1712273)) (node (lf 90673421238059478307651620) (lf 983057) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 47833655337027) (lf 6913040483)) (node (node (lf 119309428007063) (lf 3162443) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661834789) (lf 116560715481146) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 128108407095464)) (node (node (lf 10671579287) (lf 3375481) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665770) (lf 15301804132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51132995625029) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 31338833174537) (lf 704519) (lf 31338833174537) (lf 31338833174537)) (lf 106115557105825) (lf 139103322218709)) (node (node (lf 46731190509587) (lf 3162411) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 40136939708425) (lf 13134568226422340206628)) (node (node (lf 32437673615379) (lf 3424599) (lf 32437673615379) (lf 32437673615379)) (node (lf 103366241058964) (lf 12885737536) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 130857723322538)) (node (node (lf 106113677910169) (lf 3178881) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504349) (lf 990910679573102740) (lf 7584194641))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 16912449543) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 117110136348821) (lf 3359031) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 131952670539816) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013001) (lf 13208364209916567371846)) (node (node (lf 981886983818403986) (lf 3490145) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 119860995244116) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 62129722662957)) (node (node (lf 3422904355) (lf 12080685108) (lf 3422904355) (lf 3422904355)) (lf 103916399665325) (lf 1794139) (lf 1085498367650955440))) (node (node (node (lf 1695889) (lf 3522835) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 14227767313) (lf 129204361715875) (lf 129204361715875)) (lf 112713432342723) (lf 12986944728738600452128)) (node (node (lf 87421443301523) (lf 3375425) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 138550545711156) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 57731273269289)) (node (node (lf 14832345237) (lf 3441003) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 123159932829786) (lf 66524279119897) (lf 66524279119897)) (lf 132506252353741) (lf 132507057823917)) (node (node (lf 88253503491431971867082756) (lf 15301640197) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564735) (lf 122060556427466) (lf 8255135803))))) (node (node (node (node (node (lf 548883) (lf 8389369917) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 15704563818) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211743) (lf 1810525)) (node (node (lf 1695903) (lf 3277079) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 14630920282) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377182403) (lf 123710025179297)) (node (node (lf 31337759301653) (lf 3178821) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959857203) (lf 704566) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 66527500738601)) (node (node (lf 6375612447) (lf 3309935) (lf 6375612447) (lf 6375612447)) (node (lf 106115288703145) (lf 14630715482) (lf 106115288703145) (lf 106115288703145)) (lf 8855446076609772716176) (lf 9298240007368016167116))) (node (node (node (lf 565253) (lf 8389533793) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 12080701492) (lf 56628003266595) (lf 56628003266595)) (lf 35738356162593) (lf 105181121531399715726917660)) (node (node (lf 5570207763) (lf 3178789) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 56630151012419) (lf 6913024067)) (node (node (lf 119309428072601) (lf 3178833) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608782356) (lf 12483084346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 59930565173291)) (node (node (lf 14966841503) (lf 3506553) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 16912449638) (lf 105015911211163) (lf 105015911211163)) (lf 1531270608053633044) (lf 132507192090799))) (node (node (node (lf 79790579942186610048679940) (lf 3293443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 15033491552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194305052832) (lf 139103053717661)) (node (node (lf 46732801187861) (lf 3457325) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 11274731560) (lf 11879702695) (lf 11879702695)) (lf 12101532530700077006856) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638441930775) (lf 116561655005256) (lf 34638441930775) (lf 34638441930775)) (lf 7449862223) (lf 62129722712165)) (node (node (lf 123708011454621) (lf 1089543) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977629) (lf 1540278906820018198) (lf 132507192107185))) (node (node (node (lf 1679493) (lf 3260685) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 11275477032) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 105565196386356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443769480) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558569) (lf 131955623329876) (lf 35737953558569) (lf 35737953558569)) (lf 101553310987325458780586000) (lf 132507057873125)) (node (node (lf 11476983971) (lf 12885426181) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 51133398212635) (lf 811091)))) (node (node (node (node (lf 1597573) (lf 16980476092) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 1089656) (lf 125906229469349) (lf 125906229469349)) (lf 11732417495893667069982) (lf 53332555816989)) (node (node (lf 139273) (lf 3473689) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 123709622460577)) (node (node (lf 10330428900450345598996) (lf 3162439) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3691405347) (lf 835638) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 6375596055) (lf 3359091) (lf 6375596055) (lf 6375596055)) (node (lf 105565532881064) (lf 128657893703776) (lf 105565532881064) (lf 105565532881064)) (lf 5704933395) (lf 9298226494919463764140))) (node (node (node (lf 1613957) (lf 8121098305) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 12483354682) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3326245) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 109961363914776) (lf 15906218149) (lf 15906218149)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 7969822186296669536392) (lf 3391829) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447589) (lf 138550948364346) (lf 103916265447589) (lf 103916265447589)) (lf 14832738501) (lf 109412288176133265261609002)) (node (node (lf 35736342732825) (lf 3375485) (lf 35736342732825) (lf 35736342732825)) (node (lf 103366643761306) (lf 16107110512) (lf 103366643761306) (lf 103366643761306)) (lf 119311307415701) (lf 16040943791))) (node (node (node (lf 6198790635083801870468) (lf 3449251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 1106022) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 99516071190675) (lf 3309875) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (lf 128107668906183) (lf 1062977070777794724)) (node (node (lf 120409073885339) (lf 3342685) (lf 120409073885339) (lf 120409073885339)) (node (lf 30239992635415) (lf 125357748158536) (lf 30239992635415) (lf 30239992635415)) (lf 16040730831) (lf 68726792478821)) (node (node (lf 8265006124671624773776) (lf 1089553) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570810925) (lf 123709622493337) (lf 132507057856721))) (node (node (node (lf 918828892453732484) (lf 3211535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 1187894) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 15101321375)) (node (node (lf 47830836387863) (lf 3522875) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (lf 58829979623499) (lf 57731273498697)) (node (node (lf 10537361557) (lf 3408231) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136297) (lf 15033172054) (lf 66524279136297) (lf 66524279136297)) (lf 123709085573325) (lf 139104127639781)) (node (node (lf 55528088969251) (lf 14228168788) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 104576584825608357357895706) (lf 8121032761)))) (node (node (node (node (lf 1335443) (lf 1958111) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1187847) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575599) (lf 68725718605901)) (node (node (lf 1187977) (lf 3277083) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 15704662122) (lf 4094009381) (lf 4094009381)) (lf 8412670172895966150788) (lf 1013431976714698912)) (node (node (lf 88520954929301) (lf 3408201) (lf 88520954929301) (lf 88520954929301)) (node (lf 92484965266054652776169490) (lf 16912449590) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436448837) (lf 132506789159081)) (node (node (lf 10805829783) (lf 3506547) (lf 10805829783) (lf 10805829783)) (node (lf 1531963) (lf 15301656676) (lf 1531963) (lf 1531963)) (lf 6107586627) (lf 62129856897103))) (node (node (node (lf 319495) (lf 1729450434148171840) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 13422878792) (lf 1384489) (lf 1384489)) (lf 106115691389089) (lf 139103053766861)) (node (node (lf 1220629) (lf 3408169) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 123155503644696) (lf 4228259887) (lf 4228259887)) (lf 113263053914246) (lf 57731139018789)) (node (node (lf 32437673631771) (lf 3539285) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524836) (lf 119859653066816) (lf 103366442524836) (lf 103366442524836)) (lf 1695823) (lf 130307900137643)) (node (node (lf 87046201075363972919820304) (lf 3473789) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738222026797) (lf 120960776315028) (lf 7584211025))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 16107233392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 99516339658901) (lf 3473717) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 125355600674856) (lf 16040583343) (lf 16040583343)) (lf 128107668906181) (lf 57731273252903)) (node (node (lf 120409073868947) (lf 3375457) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437233557518980268054) (lf 13422755912) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972615) (lf 68726792478765)) (node (node (lf 6644080675) (lf 11274616837) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 123159866671256) (lf 1085498367919587504))) (node (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 12886089792) (lf 129204227498147) (lf 129204227498147)) (lf 97926090784102505085681668) (lf 1843297)) (node (node (lf 47832446984211) (lf 3277119) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766697) (lf 128654940913716) (lf 106114751766697) (lf 106114751766697)) (lf 12175328513094859710530) (lf 62129454243881)) (node (node (lf 12684894365) (lf 3539303) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 16107044950) (lf 66524816023605) (lf 66524816023605)) (lf 132506252353743) (lf 139104127639725)) (node (node (lf 55528357437477) (lf 14630821978) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401632412) (lf 122610379350171) (lf 8389615675)))) (node (node (node (node (lf 1089541) (lf 15973728446) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 10201653272) (lf 30239724216359) (lf 30239724216359)) (lf 864796144299262110) (lf 53332555767837)) (node (node (lf 1204243) (lf 3211553) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 1187960) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 7181475939)) (node (node (lf 88520954912905) (lf 3195211) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661834773) (lf 12482953274) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 131957033337000)) (node (node (lf 12819095707) (lf 3408249) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550665754) (lf 138553766936676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 46734814781461) (lf 13503521126143666798638))) (node (node (node (lf 1368199) (lf 3195139) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 1106006) (lf 57727112241161) (lf 57727112241161)) (lf 106115288670369) (lf 123709890928797)) (node (node (lf 46732801122323) (lf 3195179) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 131951596797976) (lf 4228243495) (lf 4228243495)) (lf 57729259986953) (lf 13134550210374361710628)) (node (node (lf 50031738740763) (lf 3473751) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 128655746220096) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 123705863954585) (lf 3211649) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 47834326425623) (lf 7584161873))) (node (node (node (lf 1417361) (lf 3326217) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 16912539772) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 6641530511650192507012) (lf 3408183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 11275272232) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769540) (lf 13208364209916567371814)) (node (node (lf 981886983952621714) (lf 3514795) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953558581) (lf 123159530176596) (lf 35737953558581) (lf 35737953558581)) (lf 1712209) (lf 68727060930637)) (node (node (lf 6644129827) (lf 442373) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 52233044189259) (lf 1085497268139327664))) (node (node (node (lf 1302663) (lf 3178773) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 14228267092) (lf 129205167055019) (lf 129205167055019)) (lf 117111478853827) (lf 123710025212121)) (node (node (lf 83573018345606) (lf 3408193) (lf 83573018345606) (lf 83573018345606)) (node (lf 7084346957107568115856) (lf 12482723894) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 66528037642341)) (node (node (lf 14832607389) (lf 3457387) (lf 14832607389) (lf 14832607389)) (node (lf 35737953443865) (lf 125358956118106) (lf 35737953443865) (lf 35737953443865)) (lf 132506252353737) (lf 139104396091597)) (node (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 999920078253801626) (lf 2072701))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14020088513050138345532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 16107044869) (lf 125906229436579) (lf 125906229436579)) (lf 34638576148527) (lf 53332555817045)) (node (node (lf 1695919) (lf 3375385) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 15033171985) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 123710025113761)) (node (node (lf 31338296188951) (lf 3195205) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187619) (lf 14630469686) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 57731139051561)) (node (node (lf 2080595991) (lf 3342703) (lf 2080595991) (lf 2080595991)) (node (lf 106115288703129) (lf 138553095848026) (lf 106115288703129) (lf 106115288703129)) (lf 5839167571) (lf 9298240007368016167084))) (node (node (node (lf 1122437) (lf 8389533761) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 442375) (lf 56628540137507) (lf 56628540137507)) (lf 4362592305) (lf 123709890978005)) (node (node (lf 1812127763) (lf 3227941) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 10200989720) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 128655343566906) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 59930564976683)) (node (node (lf 8191210140627843104918) (lf 3539321) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222637226) (lf 131957099724906) (lf 104466222637226) (lf 104466222637226)) (lf 1531274456545656852) (lf 16175194319))) (node (node (node (lf 79791760533807327459983364) (lf 3326211) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678565896) (lf 15301640199) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869299194036617376) (lf 9298167940976811344076)) (node (node (lf 83417800140907063963435012) (lf 3522861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 102265856147496) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772698647) (lf 13422477384) (lf 31339772698647) (lf 31339772698647)) (lf 14027448523) (lf 68727060930667)) (node (node (lf 123708011454617) (lf 1106053) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311925) (lf 1540282755446259734) (lf 132507192074449))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 12080021521) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 15101321435)) (node (node (lf 30238247673875) (lf 3359035) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491191824) (lf 109963242962996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 6241361941) (lf 3506533) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558553) (lf 14228062292) (lf 35737953558553) (lf 35737953558553)) (lf 101553901283135817486237712) (lf 139104396091627)) (node (node (lf 93469629776035) (lf 12885991488) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138589) (lf 52232909905995) (lf 811059)))) (node (node (node (node (lf 1204359) (lf 16980345020) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 51133398294605)) (node (node (lf 270353) (lf 3490073) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 835601) (lf 3288703013) (lf 3288703013)) (lf 7822338331541218279556) (lf 1013431976714764496)) (node (node (lf 10330428896601853558792) (lf 3227975) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3691405331) (lf 15704342582) (lf 3691405331) (lf 3691405331)) (lf 1053962173398212802) (lf 132506789388489)) (node (node (lf 6375858207) (lf 3391859) (lf 6375858207) (lf 6375858207)) (node (lf 105565532881048) (lf 131956428636256) (lf 105565532881048) (lf 105565532881048)) (lf 6107619411) (lf 9298240007367613317292))) (node (node (node (lf 1105927) (lf 8120967233) (lf 1105927) (lf 1105927)) (node (lf 92370185240710) (lf 12885426183) (lf 92370185240710) (lf 92370185240710)) (lf 106115691421873) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 116558433779736) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 59930162520133)) (node (node (lf 7969822190145161576584) (lf 3424597) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (lf 15906480325) (lf 109412288167125515646877738)) (node (node (lf 53330676293657) (lf 3391869) (lf 53330676293657) (lf 53330676293657)) (node (lf 104466155389082) (lf 138554572243056) (lf 104466155389082) (lf 104466155389082)) (lf 121510330671253) (lf 1080995317913600174))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 15704342535) (lf 128104984289445) (lf 128104984289445)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 117108257235091) (lf 3375413) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 11274993704) (lf 16040452267) (lf 16040452267)) (lf 119311039013061) (lf 127558718357668)) (node (node (lf 102815008776339) (lf 3244383) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 13422608456) (lf 34638307581975) (lf 34638307581975)) (lf 13893198023) (lf 59930565189709)) (node (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 119311307448473) (lf 132507057660081))) (node (node (node (lf 253969) (lf 3244303) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 12482723857) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 14967070927)) (node (node (lf 47832447000599) (lf 3178813) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783081) (lf 123157382692916) (lf 106114751783081) (lf 106114751783081)) (lf 58829979639883) (lf 57731273498665)) (node (node (lf 12684861595) (lf 3424615) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136281) (lf 15301640278) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595533) (lf 130307900350669)) (node (node (lf 29140078338083) (lf 704517) (lf 29140078338083) (lf 29140078338083)) (lf 139100905971885) (lf 104576584816600607743361050) (lf 206716307046456)))) (node (node (node (node (lf 1597587) (lf 1958079) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 12953575583) (lf 68725718605853)) (node (node (lf 1319057) (lf 3490077) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 16107044881) (lf 7315234853) (lf 7315234853)) (lf 8412670172896167501956) (lf 1013431976446263456)) (node (node (lf 119307280507029) (lf 3457353) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 105565599039546) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 131957033566408)) (node (node (lf 12819112095) (lf 3539315) (lf 12819112095) (lf 12819112095)) (node (lf 33539064487979) (lf 128658162139236) (lf 33539064487979) (lf 33539064487979)) (lf 6107586579) (lf 62129856897071))) (node (node (node (lf 581639) (lf 1729448235124916288) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 14227767303) (lf 22542605918217) (lf 22542605918217)) (lf 106115691323553) (lf 139103053766813)) (node (node (lf 29138736029715) (lf 3457321) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 125354526933016) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 59930162274341)) (node (node (lf 32437539397651) (lf 3359063) (lf 32437539397651) (lf 32437539397651)) (node (lf 103366442524820) (lf 123158187999296) (lf 103366442524820) (lf 103366442524820)) (lf 5436465223) (lf 131407411765419)) (node (node (lf 88521357631641) (lf 3539325) (lf 88521357631641) (lf 88521357631641)) (lf 68723839311931) (lf 118761551593620) (lf 7584210993))) (node (node (node (lf 630801) (lf 3178761) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 983047) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 53332690034767)) (node (node (lf 117108525703317) (lf 3506485) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 11275124776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595131529) (lf 56631493189671)) (node (node (lf 837756402579759250) (lf 3408225) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835849238) (lf 138551887888456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714439) (lf 68727060930661)) (node (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 119311240331416) (lf 8892402629997261095088))) (node (node (node (lf 1302673) (lf 3391763) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 13422362641) (lf 129205167038635) (lf 129205167038635)) (lf 97926681079912863791333380) (lf 6510338141)) (node (node (lf 47832447049751) (lf 3309887) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833321) (lf 131953475846196) (lf 132503030833321) (lf 132503030833321)) (lf 12175328519692063703115) (lf 66527500755017)) (node (node (lf 14832378013) (lf 3359083) (lf 14832378013) (lf 14832378013)) (node (lf 31339638497305) (lf 983126) (lf 31339638497305) (lf 31339638497305)) (lf 123709085556937) (lf 139104396091621)) (node (node (lf 55528894308389) (lf 15033171973) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 121510733373595) (lf 8255266907)))) (node (node (node (node (lf 73733) (lf 8389599345) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 11274616839) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 68725718556749)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 6778806339)) (node (node (lf 101715631349909) (lf 3244363) (lf 101715631349909) (lf 101715631349909)) (node (lf 29140480991253) (lf 119859250413626) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 1925227)) (node (node (lf 14966579355) (lf 3424633) (lf 14966579355) (lf 14966579355)) (node (lf 94905178115550791936065562) (lf 15704342630) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 51132995510293) (lf 13503521126143398363182))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 14630469639) (lf 57727112224777) (lf 57727112224777)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 29139004497941) (lf 3244331) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 10201530392) (lf 7449468967) (lf 7449468967)) (lf 12101532530700077023300) (lf 13134568226422339960868)) (node (node (lf 50031738707987) (lf 3490135) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772796967) (lf 131954281152576) (lf 31339772796967) (lf 31339772796967)) (lf 6375989323) (lf 129758144315562)) (node (node (lf 123708011454623) (lf 3244417) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860077) (lf 52232641372183) (lf 111225344864161882050265136))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 52232909938767)) (node (node (lf 7822122132367603810436) (lf 3424567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 138549740404776) (lf 35737416605737) (lf 35737416605737)) (lf 7969930299079227113608) (lf 108202919607636519910162470)) (node (node (lf 1286173) (lf 3375461) (lf 1286173) (lf 1286173)) (node (lf 31339772813353) (lf 125358553464916) (lf 31339772813353) (lf 31339772813353)) (lf 53331750412361) (lf 68726792429645)) (node (node (lf 87650737709102135901454371) (lf 1089590) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 67626341212251) (lf 1007715))) (node (node (node (lf 1433735) (lf 3195157) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 704529) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 123710025212113)) (node (node (lf 86871620378758) (lf 3522881) (lf 86871620378758) (lf 86871620378758)) (node (lf 8855234388183685070992) (lf 12885426230) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206375243971) (lf 62129454227529)) (node (node (lf 8117414157133615939732) (lf 3244397) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023593) (lf 14630568026) (lf 66524816023593) (lf 66524816023593)) (lf 8265082710607389065360) (lf 139104396091565)) (node (node (lf 95119098552483) (lf 835589) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 122060556427418) (lf 8389615725))))) (node (node (node (node (node (lf 1204357) (lf 139104127525053) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 16107217008) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148511) (lf 53332555817037)) (node (node (lf 927837191354318982) (lf 3408153) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 15033573472) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 123709890961569)) (node (node (lf 31337759301641) (lf 3227973) (lf 31337759301641) (lf 31337759301641)) (node (lf 3557187603) (lf 15033172022) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 66528037642313)) (node (node (lf 6375596059) (lf 3457393) (lf 6375596059) (lf 6375596059)) (node (lf 101716973658265) (lf 125359358771296) (lf 101716973658265) (lf 101716973658265)) (lf 6107603027) (lf 8855504637150434525356))) (node (node (node (lf 1220741) (lf 8389402689) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 1105974) (lf 56628540203047) (lf 56628540203047)) (lf 4362592289) (lf 123709890977997)) (node (node (lf 3422740499) (lf 3260709) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 102264782405656) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464594523139899412) (lf 131953878499386) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 58830516477995)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (node (lf 104466222637210) (lf 15704457322) (lf 104466222637210) (lf 104466222637210)) (lf 121510599237829) (lf 16175194287))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 15301927012) (lf 97318121824421) (lf 97318121824421)) (lf 869298094524989600) (lf 8265136760400524181660)) (node (node (lf 83418980732527781374738436) (lf 3178801) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 105564391079976) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 129757943210180)) (node (node (lf 102814874558611) (lf 3490139) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680295) (lf 119860189937736) (lf 34638307680295) (lf 34638307680295)) (lf 14027448519) (lf 62129722712141)) (node (node (lf 7084274890716363292816) (lf 139269) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311917) (lf 12617996332616565440534) (lf 132507192074417))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 12080783412) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 123710025195679)) (node (node (lf 47830433718291) (lf 3391803) (lf 47830433718291) (lf 47830433718291)) (node (lf 97318524526761) (lf 116560312827956) (lf 97318524526761) (lf 97318524526761)) (lf 1663051) (lf 62129454243941)) (node (node (lf 85837127663781805736280084) (lf 3539301) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524816023607) (lf 138552693194836) (lf 66524816023607) (lf 66524816023607)) (lf 101553901350691461298487312) (lf 132507057873101)) (node (node (lf 1351717) (lf 13422862408) (lf 1351717) (lf 1351717)) (lf 139101174472885) (lf 104576584825608357357961290) (lf 679987)))) (node (node (node (node (lf 1335431) (lf 139104060407996) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 68725718605909)) (node (node (lf 401425) (lf 3522841) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 1187942) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 8302034753247350751392)) (node (node (lf 10330428900450345598984) (lf 3342663) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 16107044918) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 132506789388457)) (node (node (lf 86441664369572614550798358) (lf 3424627) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101716906541208) (lf 15033368672) (lf 101716906541208) (lf 101716906541208)) (lf 5839151171) (lf 1957999))) (node (node (node (lf 73735) (lf 7584096321) (lf 73735) (lf 73735)) (node (lf 95668787273862) (lf 12886007872) (lf 95668787273862) (lf 95668787273862)) (lf 106115691421857) (lf 139103053766869)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 10201251864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 109964519030918) (lf 59930430971973)) (node (node (lf 7969822190145161560200) (lf 3473749) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973625493) (lf 116561118134336) (lf 101716973625493) (lf 101716973625493)) (lf 15906611405) (lf 131407546245323)) (node (node (lf 87045020344130017658339344) (lf 3416479) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1548349) (lf 16912449656) (lf 1548349) (lf 1548349)) (lf 120960776315076) (lf 1974385))) (node (node (node (lf 7379454313395251101828) (lf 3514795) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 15704580202) (lf 128105521160357) (lf 128105521160357)) (lf 5570601027) (lf 9298167940976408625308)) (node (node (lf 117108525670547) (lf 3391797) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 129757741613220)) (node (node (lf 120407194820755) (lf 3318163) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835947558) (lf 128656283091016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972619) (lf 59930565189677)) (node (node (lf 2617548835) (lf 10200743941) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899919622172) (lf 123709622395033) (lf 132506789224625))) (node (node (node (lf 385041) (lf 3260687) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 12483436602) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 14967070879)) (node (node (lf 30238650327059) (lf 3277117) (lf 30238650327059) (lf 30238650327059)) (node (lf 132503030849705) (lf 125356405981236) (lf 132503030849705) (lf 132503030849705)) (lf 58829979607107) (lf 66528037642343)) (node (node (lf 14832345243) (lf 3457383) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 835670) (lf 35737953542185) (lf 35737953542185)) (lf 123709085573321) (lf 130307900350637)) (node (node (lf 55528894275619) (lf 1089622) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 104576584825607806998102042) (lf 8389615723)))) (node (node (node (node (lf 1597603) (lf 1827007) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 1187975) (lf 30239321546787) (lf 30239321546787)) (lf 12819325103) (lf 53332555767885)) (node (node (lf 1450129) (lf 3522847) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 16107315312) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 1013430876934635680)) (node (node (lf 119307817394327) (lf 3490121) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638579221) (lf 109963645616186) (lf 31339638579221) (lf 31339638579221)) (lf 6241755205) (lf 131957033566376)) (node (node (lf 14966595743) (lf 3252619) (lf 14966595743) (lf 14966595743)) (node (lf 67624193450027) (lf 131956697071716) (lf 67624193450027) (lf 67624193450027)) (lf 1744981) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 3162371) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 14228185172) (lf 57727112241189) (lf 57727112241189)) (lf 106115557171377) (lf 123709890928845)) (node (node (lf 46730922074131) (lf 3522857) (lf 46730922074131) (lf 46730922074131)) (node (lf 3154468903) (lf 10201382936) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 13134568226422340206660)) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167217803412) (lf 125357211287616) (lf 101167217803412) (lf 101167217803412)) (lf 6376005711) (lf 130857723322570)) (node (node (lf 123705863954589) (lf 3383707) (lf 123705863954589) (lf 123705863954589)) (lf 33539064504365) (lf 120960574849172) (lf 7584194665))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 1106040) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 117110136316053) (lf 3522869) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 128654135607336) (lf 1450033) (lf 1450033)) (lf 128107668971721) (lf 61029808136231)) (node (node (lf 981871590655615122) (lf 3440993) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579116744491030) (lf 14227783764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040845519) (lf 62129722662989)) (node (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 123159866572952) (lf 1085498367919390896))) (node (node (node (lf 1433745) (lf 3490067) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 13422960712) (lf 102816082649251) (lf 102816082649251)) (lf 97926681115943859833552900) (lf 6510321745)) (node (node (lf 84022336846697872777953286) (lf 3350935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 12080578612) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 12684861589) (lf 3391851) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 16912449622) (lf 66524279119913) (lf 66524279119913)) (lf 132505178579145) (lf 132507057823949)) (node (node (lf 55528894341157) (lf 15033475168) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 122610245001371) (lf 8255266875)))) (node (node (node (node (lf 172037) (lf 8389599329) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 11275395112) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 68725718556701)) (node (node (lf 1812111379) (lf 3359011) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 6778806307)) (node (node (lf 119307817394325) (lf 3293515) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339638464533) (lf 123157785346106) (lf 31339638464533) (lf 31339638464533)) (lf 13758980293) (lf 61030211084363)) (node (node (lf 12819095703) (lf 3449251) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559963) (lf 16107044966) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456545771588) (lf 16175194347))) (node (node (node (lf 1122313) (lf 3227907) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 14630838362) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 869299194305118384) (lf 139103322218653)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 138548666662936) (lf 7449600047) (lf 7449600047)) (lf 12101532526851584983048) (lf 130307766132933)) (node (node (lf 10404224882845128286226) (lf 3539287) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772796951) (lf 12885884992) (lf 31339772796951) (lf 31339772796951)) (lf 6375989319) (lf 130857655943338)) (node (node (lf 106113677893785) (lf 3277185) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 1540282755446358086) (lf 132507192107241))) (node (node (node (lf 1286277) (lf 3195149) (lf 1286277) (lf 1286277)) (node (lf 25841543503907) (lf 10201735192) (lf 25841543503907) (lf 25841543503907)) (lf 1613893) (lf 52232909938719)) (node (node (lf 7822230220957683957892) (lf 3473719) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 12080037940) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 13208337187768711561254)) (node (node (lf 1946378261) (lf 3391845) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813337) (lf 14227914836) (lf 31339772813337) (lf 31339772813337)) (lf 62127843434569) (lf 68726792429613)) (node (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 51133398278219) (lf 1007699))) (node (node (node (lf 1695879) (lf 3227925) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 1187926) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289283) (lf 123710025212065)) (node (node (lf 86871553228934) (lf 3547567) (lf 86871553228934) (lf 86871553228934)) (node (lf 8855301943827497287824) (lf 13422362678) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314784459) (lf 62129454227497)) (node (node (lf 1302559) (lf 3244399) (lf 1302559) (lf 1302559)) (node (lf 66524816023577) (lf 128657491050586) (lf 66524816023577) (lf 66524816023577)) (lf 8855378520966094717072) (lf 139104127590605)) (node (node (lf 99517145063587) (lf 1089638) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244511) (lf 120960977551514) (lf 8389501021))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc1f68cde99d31a843778ce789421b62672c3831951338e1c18c8299c3180c4064cdf8ef601aa66ec3d1066521ce1c182f90879211e039884710e5336e1dd839a99b325a44db891099af163432985e899ab0f744074cd387ae2032668c77700d522de42888b6999f31e461d4c63804600846314ccd89121b1a665c77b0fb533263bb87da998f1dd44054cc58ef632da5e5cbcb11a1330e5e5892c99831a6436c4cbf8d321b7a167c2cf010d23b647683ce997b26bc4674cbb8dea1fb265cc9af12bd32de3be806a996b268c659c95b111932c631b8caf890a16ba656c84b133932ae1f3880c99530be42224ca787ba0e9a652c48b0b6e328e19886ce9943008c00f8c98993f1e9464ec5730fad326e245806a993316142d148b5909a22d264bc7e9192b23344db898a88ff11fc2d74c938f0201aa648c6411011323e4d789ac991b2f744664c8b88222f52644c95f0db6321e424896a990b316c1204c8385f2111a640c383066531fe31285fc91af214446b4c7d87d201aa63dc84f126131e62d18c7792c626244974c75864a31ce4988c7192b62352637c9af125531b660b88d298d7122431c85ae98d30e0c105825298cf30fc4cc4c65893e1b62631c6990d7531863f68c5f922a26244d048af932e22ba62ec85311c9316e45a884d18a931664298c5793321fb262ac9a10fd9245e427891698a71dac4054c51894e16fc2a186d8921b21b44cb890c989f1dd44044c4d8b1a197425385be985330a44674c4b87ce111a624c3e71015311e25386a10f2e1b62622c30307760c82621c6a30b1e1fa2620c30106ba087c19286df119a30fe4db8968987b14ac0354c3b88de1aea61cc6990d7130de1f1806a986b1fd42c387e8986314846184903889a144427884751232269c4814c2f8d9a1b24296877900d5306e13e873e981f1a6c3a1872a980b24ac4af85a30d7602cc0f3833898071a6c3a5872897ff26dc4ba4bfb8a460a840354bed97da2e2c3f78b91180a20345fd8c0517da2e2c3fa8b790bfa2fec5ff839f10352fee5f68b8b0fea2de4607814b150e30143f78b9113ee300c1ef806b07ae202459a877b17f5300e5f68b8b180a1fbc6014c0f97da2e2c3f78b9113ee2a1c3fa8b79180a290c6078417074e20241f083df00d6148c2ff4bff90262ffa458c23f12d226dc4584bff980a2fb45c587f516f22a1c5218c1b185e2ffa60dcc0517da2e2c3fa8b79183630be2a885f8983730145f68b8b0fde2e443fa8b79150e27dc6178c1b07c201ac619c5f91863148c4044c1b97da2e2c3fa8b79150e290c1d283a7059a306a617cbed17161fbc5c887f516f22a1c52183df074a0e9c1368c1b82a2021a5ffc41917fd30165f68b8b0fde2e443fa8b790c662a1c4fb863500d60f7c6028c1b074930b62cf849708be1172602cbed17161fbc5c887f516f218cc54389f70c6a01ac1ef8411166a2e3c405877d180930ae4af8c29935e266a613c0f501e63072612cab301822bb2611c34f0db6308646f8c1f931225ba60ec225044e2f3e5e7800498370a844054bf3816616825f6cc1b17222fb45f9873304ea2a1c4fb8c1d07c201ac2908808983b306c5c88bed17e61ccc4054c1b97e62fb413d827d04ea2a1c52189f70fe22de4283850509fe0064043806b1836054c20c817b074d306e5f98bed04f609f45438a4313ee1fc45bc8507181e006460cc1530bf9305e4268962982b03b41a84c1388de167a606c21f069d302e2e085a117f3302c49a4bf397f22fb413d8275150e290c4fb8c0d17221fc45bc81510296303c5f9806b0bf214bc39b4c0d981a20345fc8c0d150e27dc0b78c118ee2202a5fccc13182218045bc87f1172230543b2881b171a10445fc8b34982b1cdc609ca43150e30345f98419074d30466068817074d30365f6827b150e290c1d08c0d17221fc45bc8601181f19bc3368086981b2a1c4fb83d717e22cd45fd879f0e6d302e4298928981300140fb8be0980318cc0354bed97da0eac5218a8718022fcc39f873917da27dc5f88b910fe22de42828087180f105c1d64c0197da10641d64bf187c21dc25f6ca87148627dc5f8816d17da05445f98bfd8e721cfc156852300d52fb65f8816d150e27dc5bc8bfd0fe22fb25f8ca8713ee30040a9814716f20e943f88bf117221dc439c4c0590562e32600c9f714862a1c1d2819b17e21ce439f852318020064602814b0a0a01ac04382ab059e0792602cb7902ae1fc40b78c03901a2e42600ca871486140c5ffc417010d2fc60cd8a8714860b4c5f84bfd96f21fc45c883d7166a1ce43cf8bfb971a2fe64158b8e97ef079c0f24bf58f561ce25f9c7ab17e31ea4043486b90d62fbe02b883d10bd2fb63b88b9097d71e4436d4be9906e00125f3c5070e792f964158b3497c700145f0c057106e269c42e4bdf93322f764db88d897b70a841d247718ee61dc40354bd98a0a2f5e33685f897ab0f441d34bd388de2d225e8c35906c20ccc5764bcf80e620ec4d4886a979b21ac0394bcb909626c25e4c98b136e26625e3c4590e6d2f1606b85b49787035c19b4bc18dca1bbc37a86f716a22b64244820b0d992efe57886ef15e92ef61b98afc97772bf45dcc37d15852ede5af86ef16c52ed65d98afd06e62b7a5d9c36106ce2b8a5d8cbb117322e843738baa97632ec45c986ef172d2ec637486fb173d) (q (ReplayFast.packedGroup 6 0x35fc35b42358dba298c0c181f514ce079c11a8a5f01ae0ce211ac6dd14c607d453381e706722a6c53f86dd14c61c0c08883590fda268c427888d1332214c46c818301662f8411a4c0588da1ada5e1c58f17d108d61ac8097012a04340858041046a29dc2e48a87035a29cc535835507f2110a088c6dd14c607d453381e70666060c53f8a9b0dba298c4d68a93075e04445e18a9f0fde1d2c4024bc38e06079c0fa8a671786297c1c087ed1346213c4468d7b150e172453b8041066e02cc0868be181da29aa42fc0ed10bb0fec1a841118dba298c0fa8a6714fe060c54d8703131a257c549869b0c0606ac1f383dd14e629bc1be87f70fda268c427888d10ba361c0fa8a6703ce145c19b80b301ae044452f485d8b220c443f441ab8d56026404b809500ba016c54f878b103e208440e8a8714e62a5c349844510321f5a088c38103ea299c0f581f31426272404483e71af629cc54385c914ee01042318111000a06ac5f04183953629fc36e8a630e0607d453381eb03e626344af892b03ce2a4c02c89cd14f616146bb8d6d150e060c6b8833708de02cc53b85a10b9e037404d885e83072a4c495898d0dba298c0f981eb03ea299c53f895f15361c0c53d8d771ada1a6c2c281e714262724044807900ba01644e6835903062a7c6b48a5f1aea180c6c48339180a03742348015013602b4002850b106e20e442e80570c2217fc5414d759aee35d42d084691ad53626549892b12be1b7453181f303d607d45338a9b0e0629fc34d898d14f616146bb8d6d06b2060c54f83dd14de1fdc3f48311150e180c42f8d878d6e36163a0880890bf180c0f581f31426272404c8095011211a400288371072217402b8611150620f6332869283071fb44d1884f111a26644298935150e29ec6bb85850d36284c4e480890e961adc6a4846914ee173c52f8d6b0b42187c02b885d10be20e441e88371136001407385c10216060c41081b29adb2a6c53d858503ce19cc2e98d6d0b4202cc19b8d83870a35e26b6c69b0b0a284c4e480890c32186c54f805710ba20e441b8d691ae20ccc23483dd000a29bc1888d6c9ad3048419c8d6914d536063018d7f88be16da6bec81f150d35ee1f38d79905a29ca6bbc69b0e9a11c435b4d758d361adc2d2859f0e9a16246b54d7391b226dc4424d718b0a168c6b7c0b3066d350604c80970e821d0c6a04d6d8fee1fa26b5ca131392022405b80bf17c535a61ee8a6f1acf1fdc18487e88dbb1b745474d658132025c3a087da9ac70e0c5334d618d361d0c37d86b68973170c25c810c915b0014456883b935220ea435c86b00e5357e24b85c29ab703b42e14d5981da0d4a36ec98d15261a6c355805d00b61b7454b8787153620744158829153e29cc543880b10120f9c1eb86390c52299c5378a7b15060c0c61a496986020d4236ec1e715261a6c04c80970126356436e87410e961f5c3ed8a9f0f1e1c4c54d880b1ab6094410a86db12d2214c4cc87ed1aba299c1f38a7306ce29aa6aec36114d5356e54d8d590d360d643f6899910a625a436c8d5b14ed35663748a9a9933030464c46dd92be079c549869b0d6e117c36e8a7708de29ec54d8d5906b229ac1b0836d14ce2f0c52f4d5995261a6c0f3845f0dba29dc54d809701261fb44cc885312d2356412882151abd3566549869b03ce117c36e8a7708de29ec54d87ed1332214c4b4893511b2118c3558099012e017402d8d5d0f1e1f5c3c58d591abf356c36f4d598f2e079c5358d6107f2357c1c1838914ce297c1808d5906a1358636b87970f1e284c4e480891036194453f8c270b89357e03b807507f2106c6af8a6707ba20342d483389abf29ac50989c901120c041a88c2714fd357636c8d5b894229fa6acca131392022407280e918391b7604c809701261c4c3ec825509be096c3c78215092e0d6436e896910a626643f68a9a9aaf1d0461c4d5590ba015a6a9c099012e1b9437d8d409aa319443494d4f8822110a6a6c5851a9703042d04d498e0211bc35b4d4798f21ada5f4c83917d1351625085be9a87111c5394d3d9a7a268a6a0c7db152d34fe37280971516347437d8a969a7b31ec2d04d3b812e02544108a73100a0ebc1dd8443082229ba69cc0c1064534de23786b71a6b31dc2cf4d3384c6099c2f485e7026e04f427784eb17c524664d389189a63116428f8492992334bc63e877b192134be406880b0c863312696c325064e0d641d78446999315e46644c7d87d631f2695c5290a4a1b1a693cd271a5318f43bf88089a4f324c404880b0c7e31f2692cc310a11348e297806b0c7e1e2a690c52b0919347e29584929a3b016c02e80990f161f6a68bcd130efe1e0468b4d1b8d9a27ea68ccd130efa1dec68bcc0100d634561f5880c9a27202440583e918011c166898b4d0e0a2b52689c6eb0dda2b22600c635180125d62a885450fb1179640289ab10a625d44c587290bca1fa2688c7a50ae21f62687c389038a04b2686c5cf0d29342e1f38334990707146414d098fda34046504cb782ea14bc65b4d078e26096a48ac9891229341624485b89a0728043a589f89a0331bc4cd4cff855201aa67ecc6f0b4924e64cf893899f72fe42df4cf9936e24d267bcc3f12b933ce67989fc99eb27b407689da99e7318c4fc4cf190de26044794cef841633b638786c899d71df41f6880a99bf) (ReplayFast.packedGroup 6 0x26ac6d78a671a761d043ed8db78dca1fb26d7c3590706298c3f6870b1b5e29da6dac941131617a43f4813106020c245338c8b14dd21261ac8099012e26b43ec88490dca36ce62c8934935b1e7c54786a1152521261ac8099012e1f643eb86e50e821fb469f899b14be21241c289ad1a76299a472c70d151e1a6454547278fe2194404c8097012a111422383f9103210441d787d714de29ac3a08309100a26ac42988e51282262c1cc85e70fd2097439384e70e7e2a4a6d8c53500f201d431786390ce136be04c80930dca1c0c2728489151536b64af8c389b571e446d4c6a10db1368618083209a7b02cc69e4d9981a20ce26c1c38b01ae0e4269ec45f0b69321e0fa8c38989730fc494490d921a01ca616c0c106492f8610f86da933b087c3f486db190e263246ec99f11b925b64cf896c9097030469e87ec9073025c04a835906ce312c539453580ba016429a864f0cca193229aca7b14fe1614328860300f201d45f08a870ce236842f885f3102e2a6c2e885d314d614d4425899910a624d42e080e31071212e04b80951096111453983671a59212e1ac83851a5a29ca41cc0950126266c424892b1b1a02cc6c181248a6b040454d8a6b0b0a19443018a17139a299c1b08d991332266c41c8853109224d449585c11b1a038c05980b10032073429a48398b0a26644cd8853109224d44958c2d0b7d14d65358a67096a2a6c2c28a13139202244cc899b133a214c424884b126a24ac4ab85c10b7e167c6c6809d01ea112c0618005106e20e444c89231b4e10740d786791052144c29a85649b4f35e454d4d99905a36645394da5927a256c4704d8f926e26bc4c64d7d8b0a128423785bf17f2167a5f0ca7b14fe16143288603012a024c33d8d8f17c22a6c5398d7d1a5a26644cd8853109224d44958d8d0166049c6d1cd9d14bd34b64108d2d153d35f604a809306b20dfc0968a5e9a5b026404b87ed0dca20ac54b8c0b8fb61dd454786e915152f866d08a7b14fe2a6c6c786510c06017402c8d2d14be368c3328d9b0c9a1fb46be8a6701822f846054d7d8dca026404b809507ce111c22183831032298c3ec8d7c9b4716146cf4da194f629fc54d8d8f0b0a1944301805d00b22a1c327882d14e634b452f8d9b1b32367e4cc8853126a367669f8a6a9b370db45354d998132025c04a87ed0dca20a454b87d90fb6206440384429a5b161404c8095012604b4093838906b202cc5318d8d125224ac4298849126a266c2df87ed092e1b943858d2c909f0c9446a884f1262363267dccfb1b19365e36f845f092e13726c7c0e314f629fc2c286510c06026404a80931b1e299c54d85c1181624d405980c110a6297c4948999025e167c1ac845f0fda1b942728d9594ee364637a8a8e9b1f363c54d80e314fe161404c8095012601d450b85c1126a214c49489990b3e117c07e812f06b20e1c6c84d93870235fa6c8c7ed14c61b9438584e514ed363e0718a7f0166302e2c28c0a9b0b33e44cc4d7f8e161fb26bec709152d34fe07685c09a5b138c53b484d909a0c8a667c099012e1e7c3b287d6992b16142cf484d99f223320d5ca931aa606ac52f8d3f14f602cc34d8a9b109a2a1c2e78a7f14ee1614380846f199d213653f8a9b1526354c0d58a5f1a7e29ec059884d153e048434d8097012a16144168a73088e111420883e714de299c53583031ace32546964d3f8166213454f869b01ae17342d48a9b14ce29dc3808d3f133621244af8d850d7134fe6ae87ec909b1a6c3a5884d14f6172c47ecd7d1535213654d881f150e173c53f8a770b0a23f20d5cd53035621346bf8d3f153536362c285a09b17339c5474d3f953e1aac549869b012e02544108d3f14e61ae4223895f06b236264248d8793361fb26c0cc2b0d7135fe08081ab15362a4c34d807700b601644e6880d0b5229ec06e8013015a0a041d58a6f0fee29ac53f8a8f06120db42c28d758dd22f263f48bc90fd9359602e80591ac935c6314880c9adb1b9426f4d658b52191a63cc50b0c0121360d5874115261d2c4058a9e835702cc5498a9b03561d043a58a9f109a0cc41968c791ada266c424892b1012180c2d48a7b0b42161453f484d83562a6c1d780b31aa6299c1bc8329119e21244cd87ed15261d0c54b86e51ac906ae54d83af0166354c549869b0356299c1bc832911a621344b18d690d7106ae1d78a930d360cc41968c790d72257c4b088491096266c4d88d6d03562a7c30187ef100935b61f38a7306fe1fb263cc09701261b94381825b14c523f66a4846f18f1214642888fc9aa7044454d4cc39986201236ec0ed03070c241a84111822221244b5899b030629cc0f38a930d36025c0498a8f0dd21fb41ac837f06fa20b452f8a63150e09442e7821514fe29dc25086de8307079c0c186dd14c6354c1ac87ed1ad31ba45474d53812e0254049825b0dca1fb422383e71aba299a36ec097012a07d43818a6707ce1fb41ac84468307079c549869b0d56017402d8a9f0f16060c5318d530132025c04987ed06b220741288a97042a1f5c54782358f1e1b6a0c1c7030fda0dac535411195261a6c4af89ad0dba298c0fa8a6715361c0c0c18111046a0ebc1968d6914e60f9c54f87ef0e961adc6c088049ad32a4c36e8a631536060c088823503ea299c196870312be1a6c4108a9f105a2a1c31c88090e82))) (q (ReplayFast.packedGroup 6 0x33c60398cf1081137d66f483a69be709f41d24df1875e37be0f383209bdb15ec3ed4deb842a09426eec57b038637726f4c19102d207226f3c049038a173c0964de19bc21b626f2c3d107aa037a6f1c58d16b137863f185c29bbf15ec3ec4ddd8f0a1f6a6edc20b19b9376624386c699a30eb41d2816d17f916f62de83528f0b1de466847838f0601a43c2490b934e242a6ebc06700ca1e1a6eac5fd0bf20ab40b68c3100d5374e16682809ba3190c320806a9b9f18f431f806a9b9b019c03483f09b970cdc199817701b93726294857c9a6f1a6469b4dc786c6371618483fb069d26364c687e898471a8461142cf80760b3a6e1c2ef0f4e1f626e0c027005616d2609c587182536fe15283f09b7b0c0c1808afa986b11bc61a86b7182e26426d1c1f51b46321a6d6ca57010d363e34c869b1739359e6b38d8f1a7d2fde5fb8c3890d3269c4344da398da0c826a1c4590a15350636c8cf70d6d337e01381771989257e3f48d8f0b7d24ae4fd8cdf15dd220e013802b0b6d1b765478a7f011218bc53d85850c522a1c54d85350c061b742e9892b0ba103de03980f710de2604441492b95362a2c374882d105229cc54b8da71256333c3f684cb1526354c4cd8d41135e36b2495ca8b0d322a6c3748099012e02540498da70fda266c4cc89af136e257c49588cf11b216846a1859f0166117c26f87170712111c222812507ce0fe40718a6b12d2299a6a1cccf1aa61ae43a0880b075e0f9c1eb8a6714de214e18183208dbb2a2c3748a7b0b0a025c04a809300ea01644e6805d105a29cc36e8a5f1a86368c42984931a620054300815508220f5c2214da39b46038c2e14d43926e24d44d789b7125626642d08d430fd9368e34c80950126049c09680b3070a0e245358a671b46298a429c0990126125c25088529b771b9c35b4db9875e2012496c99f125925864cf89609113267c4444da383ea31026bdc33914cd238e47f88e29073207c54f40898a6a026404a805900ba02246bd8da30c722a1c54d88391b1536d62508d798b7e1b64638cc1f1275316604c8093142e01e427184e508f612ca41cca9b151e31c454586990dd2368c31c8a871506180c53f8ccf14d62a4c41c87f51af216343298c591b69368e04485350132025402c805d1b4531c604485350132025402c805d18e2368e34a864a9a8702cc1ac812e98e32a6c63880890a6a026404a8695150e350c6c5c829152d350e04c80971a85261e4c489869b130f744054c719536022429a8099012a016402e8c711af71a543234c7198e22a5c31c8829150d35963868ccc98e31dd404485350132025c04a86950fb62a1c372870d0e1e2a6c53b8a631aca299c1bb8c710fd935963ba8a9b1af6202a638c9a1131225bc6c58a7e8113022453f4931926231c41914d2d88be167a621cd89125504663a189c881132a6c54181190a6a016402e86031aca197432f8da301121932509c3af1015272634d86b8849f0d34370408994f6093c40d8a6b151e0224088cc0b0dde2a5a044c83907f2284c04489c902222a5c4158a73082229bc3fc83090fda266c4cc89af136e263446c8c4312c70d44613834e9073357441c41118132025c66787d715261d043ba86a11516044435c895d12be258c4db89af1312262c4cd892f186a1fb46c68317107320e4533424f94f6163469685cf049e369e6ae8da714cd093e53b8d910fda266c4d08999135e26244db892b12de24d46c6859f0166117c2378a8b1b16093a436c86d00e5093e53b8095012601dc03c8a8f0f5a12843b585c30d8e1b3c071871b049e0492696c78f14f616345098099012602244e48a5f0baa366c6dc8a73105634b454b899b1342333c60589ad135e26245498a8f125626344b78d8d0b3e30d436c86db016e117c225849703ae001426f883f0e26265c531886d043a01ca6dccdb9152e36c436ecd9b012e025436e4db99b36025c04a8c0b0dbb212c3f68a6713320f9c4db844311b21b726d1c1190a6a17242e5863914ee297c54f8da3103a208454b8a731b221fb44d08999131226dc4b788d90dba206c6c5c78f135a362a36ec3f9082229ac36e8a6e9b5f03b46cac4a10b85359608c805900ba36bc6b28db90c9a17246ca4db998162a5c6d8c6ef151d36be6ae8a671b46369e41c8a6a9b47046402c805d0c9a172c6cd8a5e9acb0464541858d0fda26644db89350b7e36bc53b85cf1b45046654180950126016402e8a870c8e192c6b281191b4e04942e6835914fe29dc54d858d0ca636443f68999136e24d42df8daf89422a3a6d3ca9b14be2a1c4148a971b36302c6d387ec9817026404b86e51815369e53f8999136e24d42c686531b39350e3ba87d68233180c6d38a6f14fe194c2c687f901c6284c04b8095011201d450b89c914d603f418481190b822a6c49b893d135e256c473894311c220a454b8ccf152634cc6d7839906a20ebc1b38d429b5f025c04a83f907f611145394da781c6025c04a8075142e369c54d8a6b151e29fc07e80ff0b1a194c2e68119015e170453b8445194e24d437a8bb318b1369e2088da692b3256c4ac4d3b802a054c63c485389ba29da424c58d1a7d1c9e549879f0fad14d66d88a9f14fe14d432886031536208440f881d14e62a1c54b86250cf62a0c2c687f10e4e34ec4298a6b0fe216344248db49a770d6404c80971332) (q (ReplayFast.packedGroup 6 0x2252475c9af131902a64d780a891cf26bc4a148cb935e239a43cc9b710f121c64db8870918b26dc4a0429991fe0a620eec8ff03b9063e47f818e90df23fc43748c391fe23aa447c8ff111d11564ad845482cf256c0b3486792b6219a450c95b128d227e4ad893c90eb262443a47e9932a1fa244bc9930fd122564c787e890f3262c3f4487793221fa222ac90108a90c4e46583128533231414c487591860a620eec8a103b921c644f81dc831f225c0c74167912a059a054c875015121be43c80a890cf21dc054407390e201ca431c86f00e5015e433805690c3218402b484590c6015a002c8450009210e421800490832104002483f907e001271fc52f00d517963f785e49a671fdc6994c358d3630d26a0c6991a8134de3758d36984f00c46134c1d8066307265bc095196d212e1bc884a906f008441b492b8eea24aa68ec0971a3933a63c88ce8990f1bb464342e5811e0b92171c08f05c506be04681ae836702340d941b1811a06c2063c01f018d0b8604782e083f300840fc41fb804207ea114c033045112a601a84a8895700d42554475804611d2481c023120511ce011847288ef008c23b45638122158a022c01d0089010e00e80428acf02442b3456581221592023c01d008d031600f80c498071fbc6014e07853a381a6edc3831bb5372604c8dc89a4300ac6904d1f8056347a259c03d096512be01e84ae896300f4258449180561242027c037009d160e04c85828afb02642be4581813216022bfc0990afd036e01380da81bb009c06e40df804e037a17ec09705f90bee04b82fa85ff025c17f41c7812a071a025c0370095013601b804c839302540e440fd807203f207dc03901f508be01d822e81ff00e407f448d80561232070c02701c1072e04a81ca845b00ec1164231807608c2249c02b0925123e015848e892b00ac24a42138052084a108c0290421083e014820e9bd302546f44d438a3e350a698c02b1a6120de34c86a30d4a00140fd8837134e228a71ec06907ed2236208888c9c7701240964e398a0a17e271bc5050e7938d60e286969c671a4c34681c50ba938c63b2880a9c5b141439b4e2b837e111a714c5570a921f626f2c7d30a961f6a6eec5050ab12ede1af8c14911b377417c888d176e2d926eec88d0dca29ec4f58b5f1c522d0c7168b65176e38c41c48de50af637743ed844307aa1e126f2ca7b16b638ac6f24e3194f627ac21f844507ae37745b38e2f903e2d6a716cb5f111a2d743748b649c57207c1eb8b669c53223437a8b6492f726244bd4e27829617f2712c049025d23464cf88d092ef26bc4bb4e2382d21102710c26d05a9387e0b783a69c3b06741d34e0d8b1a2d5a65bc80b196e203265ac7670ed201aa4b7c275074921a64348072926b13e439b488d96022d944468b4316ae25bc1ac838907062ab457380ed060224d43f6496f96ca22345a18e1d16b62d5c5808a7b13d638345b3881d16c60be421f844507a207145738aad06020d843f680ed126b32d44d08999131226dc5af896f126a3782706c3d7087e0bcc7064e1d96ca29ec3398829103e2d8c5b382f907ae10fc1c48de49c370a841404de1894237826d4c4a11b5138663cf876709fe1cda70bc65110350afe15f82bd069d385605e83cd0645384e6f786ca9c2305941914e0f9a7e1f9c1a94e0383c20e92432c057129e21926ffc58d0b7d37d63048b589be317e429187da919f1f4c29487d8911b08cc20e8b01096a233c1ac8b6507122ab41c1888d15cd379e0e1844291b31a645ae488d86020e4c53c89e9146a32d45ab80ed0fda26844cc89a3131226dc4ad896f11b224d4446835306a20aec5af8dfb1bc2129c2528de7030233c26f3c10f0216011c05a8857107720ec0024de59bea110a65ac78f103619445ab8b5f01da1fb44cc89b711b224d41a986d70b89241e4cb8906919f2c0453d89eb1bca1c446ed8ae70602379c556835f1be20bcc5b287ed133626bc4678cb5075e0f54190806b03ce121c3664cb596022d5c6f38aad01da37946ed8ae706be0c043888df105e62d943f68999136e23641a9821505da29ec4f58441074e0e940d38169196a01ac12b848704021b1c3b682809be32c046f28ddb15ce379c556835f16ae03b4388843f088a0ebc0d38e0316ca32d63f68cb51bfd379e5808de51bb62b9c180871114f627ac0248b6506c21fb44cd89af119e379c17682f31bd601ac24386c70d9a1db40f3820105020c841d783a49bd70f540df84409bcf10fc6f8825a9bcb2c045ab8a7b13d6379455680ed16ca0db43f6899b1332268c4d789b712b6233c46c888d1bd60be41798b631bce20745b383d71c1b373c4064de79bce2d92704c925120b26a44824deb960210fc22283af07a2069c5738dff06020c846f583529bcb27ac5b28e0905f22d8c6f28de790522d6a6f2c0491bca379a705c3d7101538265b2804916ba2c045ab841d072629e451a843f075e0f44573830106c238243f64deb83ce37aa6f2c5cf038a04bc6f284409c13266c4d08999135e26244db88cf12de236419081e704b60944389821516be2d8c1a9834f0d3203d46fb86da9c0f07841094e0580920492701c30104b609640f38215064232341a94e0181da2ab26ffc03f00922ab4076836d021d37960558de49bfb0a741d24dfb844a1a9436d4df9890e1b2a6fbc7930f2a) (ReplayFast.packedGroup 6 0x15fa79fce7518220fa46e74f3d812a026434a4f3b8c72203279cc0350062170a79bc855008931ae2e48c6a9e6b1a844754f3398a60fac6934f318c1a167a797c5c90c4a3b72796c4a10db21f8c2df42b5856a0af41214f2b843e399210cc6a504321b6a794c4590a3e123a793c5fd1dfa16da792c4a109793c8e42c88609e433c5425e4f1f8b0e167a78ec4991e2d3c6e05985b685670acc1214f1986ea34e278bc58f0b7d3c5667c89109e2716142df45478a8e1602781cf030bf13c463b186c69e1f0a7c39c4f0d8d9e3c2e4e0873c9e13186c0618d8c9e0b182c7824f07974e1a6c5cc4f05826e17a2781c19d0bfd3c060d7886311393bfe27387369dfb05ac05680da97bf2f7c7324e1186060ee47084efb83d20c9277cc76b0d9d3bde02184c09deb097439c455d8aba12742604ef38ebe26ba778c70d0d913bbe28e857c898711ac2614eed94ce0034008800f130137d630c8df49dd712242da40a5830a02940a04ee98dca1b320c0c1890302043a4a4c6990dda1aea310c621108a2522773c00f12853b96007898c9dc702742c885c099eb007c00e8cf502193b8627f857c9dbf12243654edd891216ba76dc8531d223b660f48be29daf120c2d74ed58b1602ec2d04ed3983e21da768c5410b7d3b2e4348ecb1799368e3178809101a368c6ea4ecf8d362bca766c80d10161e046004ecb9aaa119441d4ec98d3e1a7441d4ec78e1a1f4a762c1e304fd3b0e02282409d8321e44ae86b89d7f305c35c4ebd856a0af411f445188a223aa232c58908ca167a75dc59f08be1b3a75cc3af10193ade34d8b709d6b09cc39c4eb38b0a1702758c58511293abe18183b91d5b030c1914eab832e110a754c011001a00ea753c76f0d9d368e1f58c7d186214b42ff8da30b6d37564068dd5101139fe73a86330c6a39fa752c54f1a85368e0568da29d471a945e74ea18c36185c5f74e9f86ee3a461818e908b370c943f1859b0d75222e48a888a98eb030463a8d4a9d3b165441f4e9b951a29244354d3d83ea34f274cc70b169534f665c8cbd0d7634f41924e978d4e3a562c988ea9d27087410c8bce9d230edc0f883209d1b1dac7468dd110113a3e2ca859302762f3a746c78110160aa414f86cf0e721cf424185511a493a2e00f802106493a2647489451a660e62743c76b1012202c363852b02f6191a742c0b30b6921d606a85b88767282c54d8e81174d0b760f983b305ba098c43a4e83827a2f8a740ce750c86190473fc77118fa202a73ecb8716da194c5bd4e7b8a6621a2541ca8300220034007893c9cf311d400289089cef1a645be48758e9e21d273ac809101a0fac3b84e73835e211444e490f806a14ec2558005121d39c630b84710b3d39be4cd8e6d8d3223aa735caeb0ca62ba2427c0c1109d39a6734837d06e62b02734cac706ee2b8a733ce6706d60ddc56f4e6795820d845614a0f8762283a732c309069d398e137873a9cc32e3c3048b829cbf09f46684e5d81b20f9419a4e5b81da171272cce5915860e045524e5986da0dac5504e57961a1d2c5844245870201041224e55832e0722729c78500d6122c3674e51859a0b440f24e4f84fa32d439c4e4d996a1cda725c0850a9e1cfc4e2827e9c931fcc3f78b249c8f154c2a7845c9c8b154c2594e438fe21fbc5bf4e41971618245bf4e078f221ca26d1c19d02a906ae0d58a8a94b7363c3a586b694af1a6c35b4a3f947e2e943a58b9694a700a40138336949f36941a94a4b890a1372523c1a101fd290e37f87091731013e049804e86f70dec561836515410dee1bd8363154928fe3a28755172928ee5058a9b00d528de5848a1715bd28ce55880ed160928be2da81790b5d285629a862d142928ae3f887f31639289e14d8738944723ac36f8a1f8b760d4a50dc6cf138307844e04a1783ea311250ac5f10c6227140354a0f86060dbc0fa832093e7141c22e49c58e6e0a8439f49c1853a083a4dbcbc70916142439b49af83e630e24d4c6ed1b4500665038018933f27bc4cf499793d6265a4cac9e51329264e4ee89929323283c4c8498f93ee263a4c6ca0b1319262e501898a9313279c4c4498193b226024adc9d112b5253e4ff894e928f27ec4a3494393aa250a4a0c9e1128124f64f9893c810f2734043491f939a247a48dc9cb123500de0128036805b270c01648f7803623da4d3c0291c0d013e012804e80970094025404d804a0132022c08b0089010e0458042808f022c0234045805e0112021c02f0085011e0178046810f271404340118022021a007c00f010d003600680868033294c00c499f947600624cbca370031265651780189327289c00c499194b600624c7ca430031263652b80189317293c00c4989946600624c0ca230031256e50d8018929f292c00c4947948e00624a1ca1f003125065158018927b28fc00c491f942e006248dca15003101f603e801880f701ec00c403d807a006201dc03b003100de01b8018805b00b400c48f79382006203fc07f003100e601c801880af23dc02b400591ee0012464c8f71191230647b88c0915723dc455485b91ee216a039c94f00e5210e4a788429203253c48f48639302218a422c981108921064c08840914f2604453483f932e20fa452c997114921fe4cb887e90b3265c42c48ff9352246a45dc9a9117521f64d4887c9173269c45c4895933e)))) (q (q (ReplayFast.packedGroup 6 0x54409289e10712250c10f86e11cca3f9e2028fb282b3002400580070fda266467c899b197a27dc20a808300be3cf44c88809101a0ebc1eb8323018227440dc8fe71e0624f40ac86530b82038c40981a49fcf002c031872f0a153cb60bf878f1b8227fc0058009000e26341b087ed133233e44d08c1f13ee272c00d8dfb1fce27442e689e71e5a128432c85c30db21b843518c269fcf268c659899919f22f74004800b000e26344fb83610602272c4e1801b020203b469f85d705760d4c2e18659096a087c7d98869016a2154023810c81f7277433d8f6f00160024003898d06c210543c7866b129e1bfc3f6899919f203ec4cb8dc10b9617244ad8daf13cd03ee4ee83610fda268460f8dfb133233e45ee89a3037a0c040bf89cb1386002c004801b000e3fc47f3895b01f603b406081a50576170c09888671f653f9e01380250b9e279c25085c30dc2038c10f8fe702493fc61b087ed133233e45ee899b18de0c044e589c3004e009400d86910c06212c76a89d1024e3fbe07182bb1f66170a37fc02b00521b943748d1a82331bfc08c4fd781823e027b7c02b004e002c0048007131a27bc2c2858d132e24f42db862f0c4a264479ec81f13ed280e0058009000e19bc7fc467b93ba3cf404287a7059a1eac7b78a030016001c0048019131a018c2858ffb0056009c0058009000e3fc44cb8dc10b6e19ec41489f699d321e44cc4a038016001c004894f14063fdc7fa80190056018c01486cd09661b94674857f0e223fba7b7cf3d0f56280c00580070012253c3d3801900c6104c166806113f61e1c7eb8f6f13193fde0058009000e1fbc3fb8991200625027ebc00b000e00247eb80189fe3002c00480070b0a267a7ebc00b0012001c7f8898c9e7b27740308009010e1e942ab85550aa2152c3d482811fee3fec674c00b0012001c00c894f1fae280c03080631fea3cf43c4900313c21fdc6744fd7805600940058009000e1b943788fd699d3002c0038009129e1a8400c878f005600a4366898d13de3ffc38889e711d625ac674500388220f5c1d25001804e00a41f383389ffb0d641b08ffc9fff002c0038009129e250c10f86db183e26847ff87ed13193ffe1ac835d1ffb294c4ec4ff58016002400383091fea10444a04ffb80c2017c0158063000e00a47fd815508220e941eb87890d9d3fee0058009000e18047fcc93d0b1a27ba7fbca0b010e1ea4501800b0012001c3d2801913f6253c03180610f0e0a0440a8ff11edf27740058009000e27bc07f8ff51ede1fbc3fb89911c1625027b7c6e70d4210740058009000e23ac40e882912d626444fb8ce9101620244c483e71ede180c7f289811096256a7fac00b0012001c1848301128227647f9c3d107493fc601580270016002400389ef0b0a16344cb893d0b6e18bc40e89909fdf250c7f6c7910d4226727f5c2c705f93fa62c385a09fcf0e244ea4fe5804e00940e285cf024d3f8e289851519293f862c3884a9fbf0e2472a4f57838a1a4434985cf1ead3f7679a8a029fb716342c28fd9927a265c31785b69faf137c4c446ad98de23ac356859e9fab16342f34fd3838a11127e8c57b09c93f3e3d387a5010d3f3634e869f17d1169649885a49f9712846d5484d8b0a03044268d3e9f931d9439b454789c2151c2724fc788e211a45f14fc58b0a2fe669f8bf91a953f0e2a785fe9c7f0cd4199880b101a034c1558e3e939307dc4e44fc18ede1db40354fbf843e1a8c1a980f3107d3ef606b83349f77019c032878a9f73170c7dbcc710dbd3ed625086f900821b7c66cccd90981108e10f80ed09421be40208d5b127624fc45a888f11c6090c087842306a93c5625080411ab63c542604fb3894a129c5e74fb187da0fbc0354c3d901620241f683ef187933fe40588090d9205ec67f4fad87be0f847d64faf91c61fa27d6cdd100d614b44044fab8ec61f427d4c585018224c42d14fa788ae12ca7d2c57b0d2d3e8e32c8e5a9f4325ac36d4f9f82de0eaa7cec3a7075a0a7c1fb4f9b874e0a7c1d64c8986021b9c34c8c871352087c4ae83c5187e2f7436d8353069e06246fb42b7843e32220eac2b703aa09a27ccc3a707560b2c70d4f9784161b2208cc69b1e9204627cac3510576100c4344f938d723e463f28320832f065c0e344738a2211ca7c7cbed0ff22c7a7c6c46f0b0e3e2e7a486b69f13082c3b7876d06660cdc0bb806a9f0f1fcc5f68b1e9f0b2a1c007800d131d30260f78c089f071a7c18288ea9f030eec3078c73864631cc2d04f7f870a337215dc35105760d4a7bec58f0932170a7bdc0b5060e0c8a64dc5b30b6a05ec64d4c379cba30da7bcc711009213825f5c6a117d53dde36086c30a613dd6007801100713dce0f38c449ee3117c2d74f6f8c7218f4314808913d631f45974f6d8af21a5a7b5c2f708853da62c385e89ecf0bdc3eb4f65838a11027b1cc2906453d860e8828b04d53d7e37d8ad29ebb31ec44b4f5b838a1a4269cc3711a713d662c28aca9eaf15142bf4f558d4623aa7a9c2ad07e13d462628457091d3d3e31285b29e9b1bfc08c4f4b8c7e203279fc6910d2e15242bf411983ea046273ace750c7e3cfa7a4cc1710ed324e3bf8c929e673ccc5bf8a031a2d3d1e0b886969e8b11ac25e4f339e661dac79ec02900561b3a29acf3d012a026429a86969e8718e42d94f418916) (q (ReplayFast.packedGroup 6 0x208441589f71322281c42c87ed0dca14dc4ea8d1b13f624ac36548598dfe001c004800b004e00a400d89d9066e27744cc8bdd06a20d3c4a7821f13aa0e1c7f2895a8dff006c4ec835914a514de3818ee913f514562c3860f0b41018607180608037018c4f2801b13ee002c0048007105a26321e1c86103e322940fd401b800e002c004801b133d017e13d8c068037277443889d10602018c4f2835b00160024003898d00be173c26187ed13322f74043801b08020d3c11389fe810f0c041ad840301ea0d4200dc06313ca27741ad83011b8227ac0058009000e263443889d100be173c26187ed133632f4171899919f2268448a89e70b0a0c544e589c3004e00940438857179a12742df85c30a6e038c07984bd098211ac230804304660e2c092868700363f64190401b9396270c00d81ed83e23b62043c06313ca27741ad83011b8227ac0058009000e263443889d100be173c26187ed133632f4171899919f2268448a89e70b0a272c4e1801b010e215442c8869093a16fc2e1853701e612f4235846110c220ec1e081ed06410b8e1e18eac810f1fb44cd8c6f1396002c004801b000e021c1d783c5078226441718bee8987279c37a89fe810f1fb44cd89a1197a245419183210176272c4e1801b098620ec0f481ed0086021a261c9cb0036118424c8c95097a12fc28a8f3d00850b8e2358ce11929021e5f78fe3098501860d3812680bf0c54031887113a23ae41c582331b8227ac0058009000e26342c289dd060227941ad882b1042281c4c88f6313ce291c0d381bb1f9e3fc41fc894f0dfe1fb44cd8999134a32f45ee885106a20d3c07a822700be203440586030e821dd469b89fa80bf0fe418a89e51396270c030805f075e0fc41908429082e0a3417180871cf6231a7f8c00b0012001c40d86ff0ca2253c7eec7ed1b0a3512523c027004a00240038029024e03fc5238081033e1a5440d82310f8a1f2412a4d1b801600240038d1b0e02281c7b189889fa3266467c89a1122a12846a284bd0ca2156c3464f63805600943898fd09b8321c44e885cb1b813ae60138025000e04ac097819301fd24ce234883e90e3001c005800900c627944ee835b131a21c4301830113ca00ac013800b0012001c41089911d721bfc2db89eb01823d8c3f6487180160024003898d13ba0c540318101071a0c044f2835b004a00a443889eb01823f7449e858710961684372892912662f7446b8323064a10841a78215046e095c4ea4fdd800e0024005806313ca27741ad8301131a21c44f5882113223f744fb8d71075e24c44cf487180c62794003800b00123f744fb898d10e23fbe41089909fcf1fd435088969fcb03b44cf4fdd80160024003898d00c620b44f24fdb8ca634fa25cc0c10b0a3ea419188cd11aa33e465984b8926303044988d4c9fb30ebc1e2880d132135ce0868d7306a53e8610f8fa09e7b07c45f74ee9805600a47744e45813e04fa501c70f0d9523be44b87e911d631ec46b899b0b460c9435987ec879f0f3c42288ee9303238c441c9a50fd921c631c88828cf71a644af4397866e10ac19c434d889a13c2031c0070012002c031899113ba19ec4c68ffd0dfe253c4f78a470fda266467c8f3d0ca2002c00480070cca24f42c68d3f1a8a27447f2898881f7238c1a9406393ba018c7fe8a0a80c7001c0058009131a0024003800b0cf627bc32889dd00c6256c07d889f13461bfc3f640fb81da00ac013800b0012001c69f8eb30699018e0048007001640044c089dd060219ec32880fb0056009c7f786ff129e39144f78a470fda266c4d08999197a307c67c8fdd1406021c1588fdb00c50d362c68fd880c733e4180841d1396270c01580250016002400d8063000e17042df8d4501ea03cc1a684a713123ecc43180731fca37ec35288f3130623ac20487f7072e1e6c43887af03d207bc2c089d513f61c4426f4a038012001c005900113020c0432889cb1386017c01380250036018c0bf81b90cd619bc5018127024a17042df8d45071203cc4c489430b9a191c40683af07ae0c844f081e91fcd3f76328805f00560094005800900c6001c2a4866d0cd224f42c68d45131213742e68647101a0f5c4f08e4b0ff23f727f7c009000e002c8008981060219444e589c3004a002c004801b000e00a437f894f13de1fb44cc8bdd19f20d3c1a88215044e087c11280f501e63ecc4ea85bf07120944501858f05da021c2998c1c8cf703ec4ee8027004a002c0048007005219ec4c0830110360fe42098415131a27bc07f8ffd0dfe253c11887ed13322f741a78351043e03b44ea89d10712094421a81249faf161c7eb4f6f81ea170233dc02700520cdc19c842b103503ee4ee8027001600240038029131a03ec4ec89ef0dfe3ff419b8339129e0e0c1c283d11286256c4f0821f01da0c2433d87ec9e5b361469f467b933205665ee835281f7002c0048007133e002c004800713ba19ec7b7898d0102009401480fb02b21b9468d8a07129e08c437b89d505f2095268dc6e5005600a437d8d1a8dff002c00480070dfe253a0acc0090016001c4c68361060210540bf878f1396270c02f801b00c61fb44cd89a1133231bc60f8bdd19f23cb44f581590c06191c4258ed50cde27440dc894f1bf63fc47f781a49fe337ec0dc817f1396270c01380250016002400d80070332) (ReplayFast.packedGroup 6 0x2a2c3ba876b152e2a4c35087911b6a29dc2e485cf14f6016453383e7105629ca6cfca9b151e044453f807500ee01e4808805b1506163404c80950d26194429a8d9f0b96172452f8a771b363f726cfca8f0d3229fc03a807700f2404402d8a830b1a2a6c80987410132025434986510a6a29ec6cf85cf14ee35148008d489b3f2a3c54d811114fe01d403b80792022016c541858d01320254349865114be366c6cf87eca0272024808c6290111403e39c8a92a01b18bc044500b82a60eaa804c74b0d71401e03b807500f218643078a870cca2a0a7fcc6510ca63fe2802c5851b69400e0a985fe8e4f026404b87410e961c9a6a7c097012a353a4d4c35d1351400665c89369fff23ac46d8c149df70c1477d4ffd88be1b1a7fdc12f025a02ac07f4ff98bf22a0a7fbc0d70b653e9e2718fa709c93fd61da8afa9fe30be43e94fef87d61dc27f2c3dd07493f663a18728943f1f9c50f4ec393322f743f0835301e603b41a781890fba268460f88b50db6128415f8fb310d207ac42a8ec29f9f09f439e4fad866e0ccc0bb8fac9f870ccc7e0c3d907b601aa7d8c33706661b2436681770a5a3eb6156806a97eb09ec5fa4f89874e0eb40bd829f00d53dd6297817b00d53a762c98e9c9ec705a40ab4f3d9e2e18fc6808c891e570f7c4054f17901a20241f08c8893c327843b84ee98b6e1b1419c4ed98af617243464c058eba3012766ca6b001e003400889929d7b0be43ed4eb98046008435e4ead8b160c2c41f4ea981a203640ab4e8d9f8617f24adca5f001e0044006895a8cf70c0433d4e8186020d6c1a74e7f82ee036a73dc79115e539d672f834f06a2087c0768ab69cbf2dbc7958b1a9ca7134c6904e4f8ff223aa61ec44b1e2d001e0038c3c9c9b001c7d64c37800e30da71fc0071f6137560038f749927001c6494dd1800e3f02608c0071821373e0038e809b97001c7c44cff800e33fa64dc007193537060038dd49b63001c7664da3800e39fa689c0071a2535b60038ea89aa3001c6d14d2f800e394a693c0071d19348e0038e4e9a37001c72f407d800e01f268cc0071c9928560038a1480f7001c03d4039800e00e203fc00700fd00ee003803a807b001c01e4cb7800e32da68bc0071ba11e1600387849a03001c6e74cd1800e334265ac007196933860038dca998b001c6974c91800e348a644c007198931f60038c90985f001c68b4c0b800e349a604c00718f930060038d1897fb001c6004bfb800e2fea5f8c007185d01ae003806a9477001c5fe4771800e1dc241ec00717e101763f6882918162a5a02dc099012a20f202cc59700ba016c02c8a3b181201e403a8077150616343288d5d0baa297c0608d9d0132024c49b889f18de268c2d187ed08be35b2604c07900ea01dc541858d0ca2357424b85bf113e268c6d887ec980f0d746444a538b9a036a523c5cd024d282e28f8508940f05b40aa49fb891616da4f3c639101127963aa8c38927b0a7413f491f800e279c1f3807d127a247c1c182fd054e202a48fc93d07ce32ac003891f06660cd415181791ba238fc06e493d87ce203400383e7127a247c4f28c1113ce202c649852f0f0e250e1558332927b001c1f3891f13ca30444c589fb13ce00641ac8383131a250c4c987091016324c4a3869b0822250418487f71052263c6b88639127a265c4ffc5871791279600389e70032247c032898d13ca32aa4fdc3e7087e110c1c289fb02ea20324fdc00713ce0f9c03d807d00fe247c60881c9195619fc4fbc7ad1035279e1f389e70efa202a4f3c3e713ce20324f7c1710885279e00389e70706247c1f3880b198a1dd40bc8211067127ae0ba81c893cf0f9c4f382f905ee202c3ba82110665279e00383e7196e111a4f2cdcf1052263a4f0c3ef1019277640689d982f20cd24eac0071ce927462388469181113d662884a509ea1152148c69913a227344e582908a7f170c29f85c0939b30e44d789cc85233a4c5e6823f05222fba4e5c21d1d7a1b6a085c5c11396042a4e8c1f3139b07ac5f149c38602264a438cd010b451bfe3e086928a6f1284261c58d0ca616fa0d6c0eb0359063e09d83ff031d06b632f8eb280c70ec418189a88057118c34e86ba805306b4085402790aa010a012c58d0ca6170200dc5850b85002e2fc85570e6d00260eb81cf0641001e0058009000e263400d89fb139a281c03189e5005600a441089910eea1b3a00dc87113ba002c0048007131a14dc37f801b13b2018c4f28027005220844168337132227dc4e189e1004a27441c385cf1286130c3f6899917ba3cac4a7402593ba006c4ec80070012002c4c6806313ca20844c889c313c20c2443886ff004a279c38087ed13322f747f28350804b009c014801b13b20cdc0318101072227740038009001626344f288211322270c4f08309105a27dc4e68a0710e214dc37f802b004a15ec2e4871313de137c4f580ed092e16141a88da50b85162e186858b11d527360058009000e2634031882b13c921c60058009000e21c24e5c1a71aa114de00d89d900c627944ee800b0012001c29b83091282270c4c888211415270e013802912570f7419c453780160024003853710e326344ee806313ca0fec4a0801b13b2009c014833907ba3fba42cc7ef1e6914de505801b13b2009c01486ff0672018c4f289cd0056002c0048007105a))) (q (q (ReplayFast.packedGroup 6 0x1f4417b85791a0230244084fd98e82156c3e84eef8a8a3bba7ebc29b05f53f2e02c8685038632d43eb45538aa602627d9c2a907493e4e23785850d32351449b8f81997231bc35b87ff0b3d3c6e250874b1a813c1622b8d1e9e0311bc25086eb1a813bde2c28d369de72b841848ade9d8b1484285485d86b6217251bca3715853ab60cf841a9d3718042fc816f02a93a5e05781549bab01640068dd49d271a646dd4e7b95ea39ec5784df59bea2d6c3078b789c9734c430085f902de14ac3274db988d2258a6d3ced31b5500a60608371005136862c2895f0fd2129c25288e312c515862c286e7094211bc2b08f211a893676180858501da03041af8c1511b623846378cb3113e1684301810a9b3701640078011001a26426c8c4b309c2138c29284929b17079c4f24d7b88be13826b6c04904b535ae02482589ad30b4403ac05900e9301e3aa8c069ac71bcc7f64d4f8b0e353a426c3011099296e38e8a5a93cb1b9c4f249c98e9e2722324c05902d601aa322c64500ce19226aec7e51d59274601089d088470d8c2114d53806a3eca6a7c3031f0134760198e9299c30c0c7eb484d86be2132667c08d1e0131664fe8e9a86df1a6c7ec406386de018a487c7f91e09114e229890e95371fd474b4a8b8aae392a122c70b04892a1e3768ef294ef1bc47e54473889a11ca4a7c2c91d8924f60f0893c91fb0164007800d0022253a167c059001e00340088994813301641674075801e35b202cc059153501760f3845f0d95016602e8059150e01d46c54097933632f442940758132025c47e87da80bb017453b80751516016462c8a8698db12242db4c598e1a362a54fc30906a52a3e059833494ff3ff464a4a7b8026081467049ad878a01de1ad8da080bb2a6c03b8a9f135a117c6d3805d151e202202ec059150e180c53f900d00ba29ec4cd8a9798de3252547c059150e23f46c54a73816a0c92535cd430bf1298e4e083a4935b26b403a8a8b00b22a1c36388fd152e20a454d49ad953601645438d8b14fe2a3c2508059150e1b9403a8a8b0e1e23f453589ad103e20b454f8c4914e526b6531836b043e23f403a8a8b0fda268460f86cf0dbe26b44e086a1201d23f603a8a8b0eea23f24d6c78f135a1b6a5dbc0c106be0c8a549c0d714df0e1c19b4a5f84163202480c0fb12e520e663688528dbb078410841ab84fa1ce203aca9b1ad22a6c02c8a8700ea20e20c1c3fb0305024e1c385cd01ae389203ac059150e2a6c03a8d8a80f332e465e8f9280eb333c549869b0d561b7404c80931202266c4cc8cb919f206ac53b807914f620243a086b70d72117c6a9807509b906ae6678901133632e4549869b0d561b7440487410d6e352422f81ab14f524066d387ec80f31aac36e88090e82333c54780791aa62a6c3748c3880f3316435586dd199e24044048741151e1a6404c809300f21b9461c86b71aa6117c25984dc91fb2a7c03bc05911f901d653f8585092e0164543807700ea01e453f84b30b7e116c7fc49af8026077c6704903802e124a480c47b035523961808352915b0c044d888dd06a506ae2d781ab0b6d073e34f81cf0d711c9e45682288a6b05542fe44f1870a3ef21cac301176d0cfe34c86da86371d646aa431384b609640ef8212812b1d944044089857a2f3202dcf1b06450166044805914f6026404a807700ea01e429a85cb0b922a6c52f8a7f14ee366c6c887ed133233e402d8693150619442c68d9c8113016453d86250111027630e846b0b3d016602c8a9f1536027440e8a9683b3215477b409d951e027418d87270a6a173c53b8a7f0b0a016454f8099012e07643eb87411a6e0c4c54586a10ec62a4a18dc059153e026404a8603200e1a4a189c09701321f5c3a084a10dca161469b8a8b0ec61c3c3608a9314c60c4c4b586df043e29aa189c7ef18de323c42c85a1100a02cc18d83af1af5076639385350b9e29dc53f84a1013a1b9454d858501320254049878f135a35e436c865112d625c460f869318de227c4d086030b861fb42d080e306b202cc092409d94fe1c9c29a8a9b0b9e29dc2c28059153e026404b80950fb61f643a0878f0f3e26b45478a9309421bd43f78d790db219444b58971183e1a4c6378c8f12ee216444f89a10c0602242cf872b0e52170c3f685a1100a1764235846103b20e5429e84f1013a357419f890106251c9e5478a5f00b22a7c54d8d9b103a2a5c53f85970a6a175403b807500f2240c372870d11ca1c4c3f68a8b14c6266c3938cb918de30e435b89af03d611a42388d6b0a2a3634541860300b5240e52f8059153e2a6c4108a731b36207454b85970a6a29fc2ea84b50b0a026404b80950126377c3ed878f0f3e26b43a08a931a3a1fbc35590110d26180c04485d914d603b4537890311b624dc4cd85c30fda125c37b86d309be298c1a986c50602358c12d490398de25dc2cf87290a7a240a537c7ef1a7e359c49b8a6f191e36e46a7501180b22a7c54d881d152e025c2cb853514fe17544108a731bbe1e7c54987ef01321f6c3a0858514be025432890071032110c1d78805136224e46ce500183c20ce24a8c84712a21982768c5431da13f7610283389b6b1d8c7fe4d9f81ba0ce2533c1e71871044628385f880b34044406901314fe01d403b80792022016c541858d1536026404a86930ca214d454781111b3e) (ReplayFast.packedGroup 6 0xe7c0a5871b03ca01ac12482aea1bb435c361866d010a4374388822f03ca0e8c2fe50dd802e123428f85f8a1b72be420f8af6a1b3005c246851f0a4a12bc2ac50d7a1ae0e7c74650d78cda1c5c38a84cf21ae134c3468e4aa1af3a3424283a3029601ac0fe82af0492079286ac8b7175a2ebc4148b90a1a71334292848ca1a3052c0bb83aaa19f30741a750cd80d613fc68c50cb833e06641d640af833202bc07f50c99746183c5be50c78942161425e8917112d4316033806907e9430e202840717994306105838306753d2e4bb896a98173d2c6054ec386f232ea6d3c21d0f321b6a486c6a11b4d12a610f89a1183e0cfc2a0899917ba1f847618353069e0afc2548189121942fe7468d430bfd42f63178db110121dac649816d02ee42ee74685ff1a8616da85cc7d70fa20b0414d870f05f542de64a859f0b0e2da2844c06b210a422285ac6d92167319c3f64d0d8af63432858c70f1f2d42be02485cf025d42b601f84c091eb081c19d440b80e623d42054e83826e3a0a855cad10e122e32854c809101a0fac64950a78b6a28bc06d50a585da0942851ce55088542866048810a13f0b143eb509d8fb21f4415382faa1372294430499f80220034007899ea13320b41675097966220b45b5509590422e8a849c70915a94246035848b0b5d423e15182fc8ccf172c81785b2826b199c09a43cf8712071409440299f8a03b4616884d0c32186c30b802903ee0f3a846c6e906c21fb2845c52f1c3f387c221817517b601aa70fc52f054e387c0354f459fc63d12844c0d30669421e30785eca10b0f941f1806aa10714b403550818bfa17e40a584ff00d541fe46e88950d46258a83ed07b15520d9c552507b86fe0db457e41978d2e065c34650798fee1fd458e5069998a41a483bc80b101241d63208e3ea0e70a7c141507187ce0ccc4058cab055614bc3c3506f8c7632d2832c25d20c941b60ff8332a0d7203440490698ef638fa833c279001d41964748398a0c70eac0cd8156a0c30f541e9806aa0bf0c0442c505d87c20f7c035505b901a20241f08c92a0b313ac43550579e2e33141ef8d16a0ab0ccc6c18338a0a73aa419c505190f22334190504f8942257a826d04b15a61bdc5c9504b8dd21c0c56a504997361c0c56e4fef971e18145c1405980b23fba7bac0591ee93e2602c8f889f5b01647d64fc380b23f0a4f0c05913c13cf602c8f3c9e2f016478b4fb180b23ec24eac05913a9001e02c80069c9b01647264c3780b230da71fc0591c7d324e02c8c929e6701647994dd180b23742608c0591821373e02c8dce9b9701646e54cff80b233fa64dc0591935370602c8dc09b6301646d84d1380b2344a6a8c0591aa134be02c8d2e9a4f01646934d2380b2348a68dc0591a35346602c8d18801f0164007400d80b20032008c0590021345e02c8d168f0b01643c24d0180b23402668c05919a132d602c8cb499bf016466f4cc580b23312648c0591921322602c8c8898fb016463e4c2f80b230ba605c0591815302602c8c08980301646004bfd80b22ff25fdc05917f52fc602c8bf080970164025404d80b20132035c05900d528ee02c8a3a8ee301643b8483d80b220f214bc6e903ee30e414b8320a08f1a6437486b6a08b0164318862d00d50fce06b83f2a0131a6c80450438552084a1b8c3711ef5410615583389dcb01640088ee49b5b0164336866f1b5940fe3298b749f2f01641058f970d9a14b47d6503b987e2f7481287e506a53f06583821f17113ef602c8fc087e701647de8337186e0aa40bd83f29dcf0ab4155833a9c3b034c1c2833492cf01643b8873891db01640088ee6916f22dc40e881f171922de5c788231755107e40e882116790a3e0d18e1c847f0d7410f86ed0d3207d435d895d12ce30fc5ee88b711ae0cfc36f834f06a6272c11f8321064a15040c4828f083e058c43488ec9e433c842e150318b6616dc2e4848ea05f016431b863b00d535763f08d5ca05b18b42ff49dd80b240ac81d876b100e1dc43b9816f02f218fc81689dd074e0eac19c835904fa079c1088383070e0fe45f687650ed61d045d887dd205e1ae45cc882d166d40be60b89a112ba2f743f087ed16222dd460a8abca05b0164815903b0ee218fc3b29031205a40bc58f8829165140f639e8737059a09fa81dc0592062202c1ee902b07da340458f83e7162a40b471f85210e6e1e7c417902ea06b0164007800d00222502818c059205640b43fc903107ce0fb471f817b16663404290903516f140e640a8736a06f0d9c4b1503580b220bc5c0879f1a3140ce165827ea06301643fc902b205a0e4c4058c110eca18fc8178b7910522e0a817cb270ff22e02816c0590c6618d471f8c10a05701644f0880893bb01641ee89dd1821368e02c8da2a05301643ba8dd919fd409e02c84891dba1b1c3668a2f0a5e0aac0355025843e1be436f4c71894229dc63885c490df005c2818280826b016427f806b0c5605142fe40b997de20ec05c813510dd3a5e0cc8e96a04705c40e350218346407280fc70108de12f280ec19b0bf9406e0b486929ad71c4c6b5501980923fea80bc36d15bd405618487f90b0e23aa454c21f044a07e2421c1f9108622a2809c1c50d2939162f685e7030e3912808c7130fb5403e17587d6a01b1a6c5e45007882a104c7764ff985ee111a7f6c0590fa6)) (q (ReplayFast.packedGroup 6 0x455e1be90fea24b00542839124a29b18ac03540e1902e038289dcb670b0a2dda070c249227603822d2cb6516522e9c5ba8ba115ee161464a86a106063d721bacb6516522b6c55e8af701820dd418185a4a13f05e48a640e181c2427c12491558c5e189486a5153963603b455350efa1de2bd28a8cba916aa2ddc5d18a77175944fe84290c0a13f092454580e1227a18bc82285ad0c62122431286c307f2117c372870f009e427c2ad910b0f9e02142a2841b0c02055474b839700260a14157842f085604947da8e670fda26844cc891517ba397c89f881f16aa3c945d1513f96923c945c4509fa08a427c2099141227d427e89e909f0835038654586c304921b946908e53099e1c4438680e0a29f10cc34a514d82f60ce2070c60301c218a48a4cc2f2263117c00391312292452e5c78bab105e2cfa8a4d0971cd243fa898cb6316b620bc59750ff98863252070d0d50c5643fc89e85350c02350c042841b0d2a0714219842f06660382881d131104b107c5d58825167d43fe86a860307f21a548818433038a10bc19d90ff226e2d9c5bb8b1315f2367455f5137903a2d8c55d90f510962bd2881d101220644c65a08baf10562eb2881d103083e2ca45d38adb17422c445d583091ac543fe5b28b7516222bdc6ce8abca1f3155c0084a8ba1f2092489885f121fe068c545881914292a2e68f80171516004271bc29f0e7909ce1398e37001d44c612490f9225244dc23d90450c5e16b4267852b1ea2452c8a48415082645343d4800f226145366ee8eb52263366c0069130a293411440a8eb52072360c2fa841b1d5a45228a5c24921f244a4267852b0f3e2f1c24985ad208a3ad47b38d8308363ab40cd9149816201ea1bdce6906f62cfa8a3cd9b001a3e1440f8ee4a13f0b4c84f5145a10a0cd2894c52b1e5244a424750f9902e43e28a1cd9b225a36b287cc24921f244ee00a8459224943e687c913d0492411431786250a56123c267913b227e106c86a91418f4a3d9a89fd13d1a860034892513d8106066c6a18600a277092487c84cf0c5e189416982c50fae435289cd0970fda266c65c8c6f0d7632545ae50f98492347c69890f8a26f34c468f9129802a44968198600a1f3005481988170c0140ce0b7819b02a93d1e7a385b29c733ef419c4249a04238e48199129224a43e412488190cda19945e38809226b2634899d12d1b3540ce87c8e39210209d48994e39a04243e412488171b0617f471c815500ca40cc899c8150e7138e671c800ca2632634897c81d003144b6008912b903e3e1286cc5f90bfa3ca429a90d8a253360c87c512796120db455a50ff85a61cda87cd0ff21f14496006854f2005448e4108d9aa243306488985f8a1f3202487c4d99a10a366288bc72107313ed65d38b5317422b6c5888b75157a1a847da51058a3e116424650f9a22e4414361824908260a1487c8489091642fc40a88170bf2350c2a29113029201ac7b3871b05e60abc217911f8d26435287cc8170bf2350c28f84590a8a1234269870d21f1397e5818e5f159944765c68b8917162c1c5de8ad0a237421419c4cf596522bdc181839a939f33d44e75117902e445a88ccb31165a2ce453b8b3ca22f17f42fc819b1a864456042841aa20b441487fc249217e054c88990fe9f6b087c7da51139a86116403f4d41894235027a7c5351e9d444634087d6a21f442c3eb5105902e4412886c3870669442e26785250af9441688290bf033614d42fc851f08b243642475109801a0062883cc2b14b52ef610f8bea97672ecc588835b167d2ece5d98bbca20b34c487f4535815a14d2881d0f5220620945975103a1ea16144128b30a203392459587f71751435e18485851ac53a3621986968bf7133c2928494849317ec124902121ad17ee1249021001e0b2c04c85fb0d8607922fdcd83010217ec0098e8d09a616cc29a90be9d1b09246a180171d1a123a80eca3f203a2e6a87fc8170bf117ee12490fb0bf543f613b81e4a1f7105c20c800ea1af105c007501d97521d0c5d645fb8492435c36185fb1a86360c00781a31b0640740074d8385a60b2c39c45fb9b0617ec0d190fa8bf717ec0a290fb801e026416581e4a1af005c2498d311d1b019c6c1cd830346066c2fd4d838026435a29ac16b02a9092629a8d83010a020c009866d17b217e474684f702aa01940b5816d02d20a0c12490d989a616ca66dc30319b5092600b848f0d864364124871aa1df2bc45748af314ee2b92124c1e504960924223841a8a6b360c0428083002e43bc3618bd709ee14142a7848d0e2214d287cc68d21a943de35086da8a6b08bc29a50f596c616145b950f396c21a845af45358026079414180650a693f067e08ad0a1e32c6c2c28b18a1df360c0418d310026005c249806721af05542ff4d83810a435c74683a31b061b0c86cc70f21c1360e86c8d8321ad43b621887d69b073a340a58083002e19b45eb84f70a8a123c26984d50e261a340358411039616cc6c18ffb1dfa43ae1018fc2a1b3435c875870d0cda1e9486c50eb9a622f5a874cbaf172220b45a0423f9736296454e8ba315ba2c4c57c8301047d439e3708b4f09422dc2872cb9f09422d42871cd8f172a1a845c950e1845e079286fc33306720e1c06e50dd9e9a2b2a86bc66d21ae17e427b905d101d435e86b86c321ba3a34244848b0746) (ReplayFast.packedGroup 6 0x10ec3178d210e1a1c4431486030dca452221dca6b0a56124436180e10dca10ec8e984890c6216b482290d521d21c3c8eb878f0f4e1e7c3d291d5234e0a7c84291d11b5a18048a390e1029e26328e8d1db103e2e8c5bb8add16aa2ea48e88af8a3b72d245b58b8917162b448e88aec9b8f087c6e351d585ee110c21f82af223647548ecc1b9071d475e7b3881b0a92442a8eac7a70f3e1e940078284a3a7348438690d4887729ac139860309221b0c070845f0dca18943328d21099e1c44386843b16522ebc5d08adb16ca2dd4412901316222af410f8309192a03b41b48159125110ee295862b00d61894332860308be1a5440d841f202606f472c87ed133631bc8b4908506720ccc29a843b0c020abc39a90f8a2d344dc8c9441f883e45a28dac4a1236a1fb28e8c6a106ee42d625090b4a39f172c7fb51cd933635fa21bc337086e0ce2640d0851901472e0598338a3930e3c22251c78d0a110a8e2d0b90e71470606a86668017141400542e985d20aba8d2c2a507e929ae4048a6aa30b2e246738b4897cb2dbc69f8ab685732f945c6426b873a0e6c15c826aa0371fcc8c24a6ba03619bc248915b14d6020404186c31e0617f428f8191029e45f403d873521c21c442bf911e94d719bc0418a6aa2b719bc0418f030bfa147c6a1879f22f9406e24880e1234a122c244915b0cca17f42fc91bd23822f642bf91c3203605528e1c00d0292463e8c7806aa38319948dfd1a70bf146f633291a723771e7c40d515ba2b643528dcce8b13ad456e8ad8bd9221612443cf91b7a3061ce43eb90b905ee0bc413f515ba2b64352711c16d1c45456e07090e9234e17e4336910b10261f5c178915b1b5946d64d08c1f204946ce5948ba716a62b6c5d08b75167e2c4418486a109420fec812839b118625ca8d8c4a1204946be58d8b0316620fec72f51ad95fe35145854f2595fe3c9458551a5a34a19942fc9173220946ae184895e93df05dc4f751a5a34a43528d4c43f08860e246f451a79a8643e4336881aa34b12443869105091a17e42ff80670a4a19b48a387a70fae0bc487451a391ba23a284dd09b03f1468659e83fb161d46668cc8b00a33f0c24588519d844e466e0798d528157161469f4039815600e28ccc3fb165d459e8ca87ec8923459c248481987060cda248c8190921465e39b82cd0e7946561b083791549206640c866522da17e42fe84d3099e34c4347819121b1464e5bb8b6715f2326455f519186b211120e5ca4702560e240e5518f8f5609bc39c4491892243528c6c2070665462e2c28f8aa31334c42fc915f8cca43522f8c5f1217e45d42d950f98aa2350a248d0f90922457c04a518787e20a7c4b3518587760e728c1d0670e71460651387d6a2fb05140a7917d00d545fe2fc91750bfd124687c879f092214ac68f9045091e133c7b38491103243a2248d0f90f3e03845ec8491099e45fc40d8f670fae19bc1788739001e09fa8bfc4910e26133c87c879f0e721f5c1608fd6a2fb3ad403d517b8a6a0ce28bccb77174635145aa517787f62c4a779cdbd1de545d60ce8534943f30fc5ee8a1f0dbd3c6e5cc8ba716a62dd478d8ba0a2e7134c267868ca2e32c245868e5714ad45b6794848f0a5617e287cd0f922cf20248afc62f1a3d43e624884d3099e40b407090e921f245548aec7a705e21f5a8aac66d0cde450a87cc71309aa392c40d84850f4e1e943e385f11a8618c42d68601015e43e48a38191088a291c1c75147801a055287cd08509e237a4221502d8cca1a3440cc6251a3d17c62fc90d90106350a248cf29091e124438c80670a4a14ac8168bd71e06055400687a705de1f5a17fc3fb166d0926331855881c3038412491470be220648a384830d86038487c913d08b20924295845f22aa435431582ff00d5436e16582c5055d0bfe31580150c061b9420b841122ce18041d1839f055e0bfc86f90db176620945b3915f175d45568a382490a56038440c845908ae43e489e8483082e457400885490ae618040b7864ea28f038440c90f90492451c8aa916ca1f3116439e8d83178e0e8c30081a321f145be87f9096a2db038440c913d0bf6115c22c9167082e00448b5c8150ab145a65d6882b1681459e20b866d00214586584836115dd451e124914722c1459613a873ca2c73cac5fe516181c2206422c84570bf645728afd0ff16ed457620b8419002219b43d28558a2b31c3c389848ea27b068c89e4eb79d6e2db240cc2491032451e312862f01c21044874ca8b21d1443e5bb8af916260e5455f4ddd8cda1ea46ee4e538f3e1ce2545ca8b167e209c5c74a8b903e208459a48198492347c690870d0e22133c361827301c21b94295860308be2064332862908222a2c4128b6716ee2ebc73390fe951710447de8fc306720e4408e86949033347c86a85f197fa0f7c6d842738b4e394a070c0e1049209cc2f888190e6d09ce0708a8b0d8609242959125221e18ac3128d211ca6133c0358d8322b2451c6c183f9083609cc80990390a0a401c766899f001a256c6ce8996a2b3451c20d9085229f453c1995147832a1a52887c24901c244945459147091218bc822910f0e1e4352887c0e10e361e7c39b87390a0a0a6c887514781c22a2c12486e51a421c443868d830a56180c8ac8415185e193c0b786010a0a451a8adcf85103e366a8acd13121a9))))) (q (q (q (ReplayFast.packedGroup 6 0x5540c88c2f23ea11f42e8801508be1b9438791591016013c40d8007075e1e3c06f812706ea312c41691da9ed718ac3438e219ed601aa503c4cf0876116400a82b9001614ac070860102de055403580830102064450389f717ce0a7c14d84432205281e267843b08b20ae43008015001605bc0aa819101020ba4295806b026211f400b86c30c06038422f86e50e1e4564880828510361e3c3e382af075e38842228a0706b216943f689a1183e43f487f8b6116be36a45a150fd959a2dbc5b88b03043e43da710d1012366312c4108b6715ba455c5bb4c4b965e2cc457e82ef21fd133e26791630015133e71082b9001614ac0708c4b09a6133c23e871121fa440c86a90610c5601ac80983a5071e0a6c21f4c4b9c421b0c17482b9001614ac30180e108be1b94882848d0e360054300816f00d6193c8b28c4b1f7a437a625d10320c222341798443038a312c89b8ba116a62eac5d38b7515ee2c4425087ef0b0a4772344c6890885388617482b9001614ac070870f0e1a123400b8f89225a08b40b78151002201ac3d382eb1c41441e565821f16013f7e87b86e109422d3a78dc5730491123e34c8ce685d3002c312862f21aa002c174862f0c4a411431882b901c2123c00a845908f618047ef81550322456478d50b5a2ee2caa78dd0e921c61c6417a845f0dca475c222878f06b23c6c5d78b7716aa42d45d14f1b9e36207c3f68b87220e2e2a8acc79f178d3f7e07082b9001614ac174848f08b2411423d87190c0218943178fdf21d145060768ab8a25b1e9440d448f81c2002c29582e90c5e1894822845f087643f4247915907263e24267823f02a60544874915d228244b477242e98016189431790d5001618bc24190fd09121894070843b0d864114318852b0e1e3e240a985f502a2459417490e8a17f1a8436f42e98dca475c174878f0f4a47447724fdf85ea41848d44f7f85ee418415742e7962e2b245a68aff1b8e2cb215ccf7f001642fc314863517fa477c29580e123ea1c5c15c8b8f175620bc59f82f31fbd0ae6336866f00220b9c15c8fdf9812110c7ef843ea3eb002c31491f3985e47be8a582b9857220b4885c82916793dfe00590bf0c522ff48ef866d0cde442c7bf8010a17f477c33790bea3bf002c2f9852b01c23e2421d5119a2322cea8dfcb6316e62c3c4268abaa2f70e94160843e85d34184174806a9e070bc4221400b8016116478185f8940f42145038339066605141c280dc940f281c8bd518996ca16145ba515b86d62c02890cb011ab22ab217fc2ff16413c0e4048f02a19b2b9c0fa8aca9e07002c22c8f03217f457c3368665002243a4885915ca05b03b44724fb3933233e48bc4f7f8f4e403a174c26d05d12eee4b08a5a8bef16146a243f797760bbe1b3836b158d07f613683a4801710ec07081fd00160bbc8f9908123de0f4c88142ef90220fdc40d85f90e6a0e92005c1fd087603842fb800b0bfa0e84729400b81c210ec0fe85f700160bbc28f8d311c9a418433290e88017038421d81fd001617de40883f7210209d472943f79be60fdc80191df13190fde2fb83a685df17fc1d0873c8017002c21d879f0cca1ce48858275219a0f548e241fda242456c21d80e1217e05440fe83f70e263ca45eb800f0f4e09dc11582ef05a90fde0fe843b2242456c87e80e10e32134c2678f7f101240b485f814b22aa1e9c13b83a522ba403c1fb4f7f887603848fb82711f663dfa0fec43b2242456c07087170e2a202485f8151237e19b4007822b02964624242806b03fa464a8adc6c3224247d43878f7e8a9315242ab87d69eff10ec8ad91f90cda19948858f7ea3f317e48fb8d4304e2021487051f78bf217f428f814b00d547d607091a70bf247ce332880921a9448621d91211d4a400c8f9898d1e2e477e33291dea3e710ec89090bf0cca054c4c7898d23e320a400c51ef887642048f3c3df101d464e13881e4989745446259192a3bb0c044864d099a1227a28ead1ad160544c613e83aca1fb10ec07090fd226214ac2d690451bfb3ef46fe8e38a26310ec66a90fd2262134c2d591d51e52400c8ee91e6a3db0f4427851e78e3247b40ff91e6a3db1c6440c90e8a3d72cdc3a58b3aa3bb43f421d913109a616ac8ee91d58d86122c71c5131a26243f42d980d1087633548f3843b21fa038466a8ff70b660364068913123da475428f8485009a1c6478190d517ae47aa8eacfbd23aa01aa8f6d0d50d86122c6978fbd23ab0e9413891e6a26343f421d80e10b6644c48ea91dd9e5247728f5c1ff001e09dc11582ef074a0cb412851d5899e4792898c0d909163ef403583a504ea09c43329120a1fb10ec07086e521fa180c2958d1f1a423ef436187110e1a0e9c84f81531b3e47543149130a3d30ce40908332a3c32e6c889c81f170d3dfe0078f7f1ca20b0c3eb50fd81c210ec8898cd5200643f48f091e717ae456c0078277074a0f4487451e7931a477e4c8881f131d43f68ef843a9eff43f40074d9f87a23dfc6cf51e58cca1a328f1c79f2199478621d8cd521aa477e070911323bb19942fc51d58d86121c7de8e39074a0e9c0a5864901ba09c47bf841f1319444e28f8d311f7a1b0c1d283a71c72054c324827504e2444a8e9cac117c22b7a8a4d17f217e350c041853494d72e4c56a8b39141e2bc2248cb3907f62c2a21dc49114d6) (q (ReplayFast.packedGroup 6 0x1b9421d8dc10c062ff46758af717662e8434c8b7516ca16145948309174e1fdc475896b126e236c54c8a55141216946288db888771d9421d52478c4a49c2894cd310e3215c495087a51b5a1564923837509ee1f5c3c58bfb055643846cc807e93530c241dd89a8a1b344a486c52a38b22196c60e52a1996a17ea94fc81b253b066c938529b9b8e2c42393c6e510361e3c67386db16222d4c10f871315b5073e5ba8a9914aa282437282330e262d4c2508da908c6351465f85c50f2e16440e78c270e4d4a663fb924ca52f0c244754a2393322f744d08c1f13360dac10f830914454a563c7881aa52749bc9384a1786ee285a08dc2f90706133c82283e3040e48dc671833b0236013291aca8d246a29d2948c00f0022251a947c6df069621e2946c66524cd4a2e5918b1b162e43c46a24a6397fa1df4531528996be2d5c2478b42a50f020c04287a50836206a63cd147002231e2942c3750a154a0e5908b25162e2c643a58d48a5031044909527f8cca18ac93ec1c30d2549ee4f785b70b66134c2eb8719037e49e61c48444a4eb18c493a5277882e346c03e52758bfa0514939d0d924e317f429a85b69dc33b84336857c9dc31e7c40d90390bf63b82531cbfd0c660bd42be87d68877298c032879f0876259a8c0c79f0af64602896c06522592f5e2098bd6a4df1054337881aa4db205c1d185fca2fb084484f43a3a2fa0e8c20d526b81762742934c62f101a20241ee8e3f0a5a148c8bf85b6a4cf18a46e0485b8d3230e44e886b68593216c48441e38592078c118526582a601fa931c361161d49862e685aea4bf18cc404525d87060f9c8c68bfca4b713dc27d84b2a14b2714840494ba31a01aa115c22b2149188e02b894b0c4549661b08968a4af09f40f2525582e205cc19a4d6f8c06231c6c682071add434686f90d10671494e8d483a6939b337c40444f58d32266c4d08999134632e464788eb183e33e4543920b208e0c4427a8469100a0efc4e652519022111c0df8c88a4430f8c8c645998b9a3fda27ac69911d60c3c1888cb92416187c6aa89190b322fa452d84f4a2c7458c7614cfd88de33f22ccc4690b3223ac188830f17d11f2e3e5922119113aae0d18eaaa49f0b2c1d3524d860621e2925c29f14753f2e17887a31f9549265a9862517322e8434c85f909ce2dd43948f4b1b51491e3e382f105ee34c403584f70ab149161558faca48702cc6c6524191b60d3a85dc62f198a02544048c8919be05b485d4f5b8b963d6a91fcc1f157e2684761523d8b0a2c0291dc77d07d220427c2c0111f09398e65a87a31cc548e6830840d0885166e65c8cbd0b3623aa67ecec3018233f44cd52378706081c12852358122022c53e84a1098148ce1c38abc863b0c742d1523185f20e0c842843ea41f15e4907522f8f961da48fa8cb4a45b0f648c6522b95e60eec5925229a10a489a8fac8c70d2605a42fe5169a08a45a42fc84ff23e9489e1c49225838a111a911c507138948860b98692a43f38fc406521d9a62486e0a88f9b22d142068229080a427418490945318ece13fc2bb84850c5a14c2476c00d11d9486671f880ea42f248c2b252158f460bc42068fcb0885484e1d383a502964842907c7670016483a908c27500d5483e3b384ff0c4e14c2906c03500661b7a26ac5c909a91b7614e86dca41711c43ae86b6a41307146865207832205a40e35205860223aa901c5af0b6e173477e52018c4a3b628ffc1f5201147f63288e329eab2b5c5868be117393b6e7aa8edaa3f70e0c8fc4bc58b9a2f128fcc20b1b961b3a8fbc6a30db137860b78600849f12841278de0a3eb19242db51df95ca0d8457f51dd95ce0d84580512d81b244b28d9c847124e46ca8edc3bb06060e628ebc86d1f7f1a947df51d186ee0e0455142b3843a0aca8d9c4bf0982144c2b35177958a0dac57d516f8d7e002a5edc3d317b545a682285fca2c7319c6d4515986022b948d88ac097af1e9c17882d486f70dec5eb515796aa12845bb514d8f4a1f5a2b6c56d0fad298e5fe8808841f083c1548a62a2733ef41d3512da08a16da174c15305d23062866c5fd0bf2052c27d806aa113054c60c8f9b074e180482288c702f614843274a538b6e294c2d74ee58d26135c34840e1938203841074e97870a4222698c00d1dc9281e2c28d9493ef4204463c627229917ee28287a10e6d14062068f0289ab18942d744cf8b5e16dc06b85d68753083471c438b841a1b3a172c869118e0b921bdc50100fd0dd6280801085d318042908fbd05730e9c1d582cb0501038615483a881bf00440a8860080170ba406f8d31001614ac24982b90bf618045fe86290c6a005430180e11e563a5c0aa8083010206441ba84cf13ed0dd624a84d509a6124c22f86e522b21c4c40590e3000e0ebc604838b025a0dec1ba916f227243345ae45fb85d2037c005852b0926005424a84d30bf634c415c8e4b0c0218ac50380e1001614ac17480df09260ae4725862b00d634c4300849509a617ec301845f0dca05448b290e3225a1c5c80e910320c2223480982f3087e0d641c1915717322ebc5d38b1116ea2bdc3f783012315455e6219168a26f081c86f512da25a0044625c7a71035281e0aa81910d290f1659f83c515ed133e5f3843b853e202a06fc4cf08760384005860305720ba450386350c5211643008e97002a) (ReplayFast.packedGroup 6 0x4a0c58b8b2112ba128461f8cf910f22bec65f834b1b2919de38790e30e261b945b08b9d17522dc45a78b950b0a12842378f81161a24dc4b5899b0c47365465f83450fd91316099870f21c61c4c88086e50bb213145cd8b771746283454e8b6716264b345aa846f0b0a0c244ae8929218e1aec2cf85a31f1635dc14a867702cb059431144c5800a04cc38790e30e264404372881f1e4a13145c38b6b16922d6c48b8b069e4b2e4c5af8b6f169a245c58544c5800a2084099870f21c61c4c88086e5098a2cdc5988afd165a2cbc48bc74b08de0c248c544c5800a04cc38790e30e26440437284c51cae2c045818b0915fe352477b846f12ca180c48b8e330ab63c92262c713253e0be438786e5061213145a28b5716da1d2c6a48c1713421fb4846836d15d248a455744c58e264a7c17c92c70e1e1b942628b5d13d229e45a190d70b1e4a843f689a11332307c944878f17ba27a440d926f07f24b2c29992e2a5430db48ee922915594a7e2bc86271c65435e250874b10b23e2c49b896b08c636546288c27197d13162c2885910f224dc4b5899b12521fb41b684c51adf12849508d94898b0d6417c91df155635bc9138e330af24212099c00522021b9486a91030266157489490192492131494f881d16ee2d9c58990d715b94a7e58792bd15b20dac3f65249964e20745955019974a20745d444c58aba1b9435084c523b2207458992cd13321fb41ac836d20322afa8eccb0f25a6266c3f6835906da2aec80cc5cf038a4062894d2db24dd15765cf881d1745131635084c5103a2ddc5b38b1316aa161418484a1121913165b98b0f25a643d4872893712d6266c2e18043a5421fb2002d1010dca2ca45d08ba7175e1a840028b7500862b6c2ae91d90e322e643a58b110612087c4d48af7098a1e3c3df8be1001625cc5e288e325f5131638c917321d24b1c93a926f1a6244a426284cb0a9a4bbc2da51d995b62dd45d78ba116521b948b7870d16a61284924878f0f8e1e9c3e287a50f7e339c69892c112d643a45888cbd082a0c2436781e7257e2bdc8ec835d06414926594881b16220fe4958821f204a41144b9877911c61b3c732820d248f0d7457b455d80862b6c5ba8ba10d422ebc59486e516ca16142ae8b99248e1e3c58883091339491e3a586a11532282440d8b1107f20c2410f885910ee236c4b58c1706ae369c65f8c3901ea03cc0f58d528abb2dd45d08b290e1a2d4c2508b110612073e769902480872dd45d086a1175e2ca454c8a5514121b9411987130e1e2d4c5cc84a10e9622ac5b29247171e43a49638b110612073c3c787a5091e3504698896b12e2118c0bf8cb912ee23ac48b889f18721cac2c881d104ca20fc5f4886d10aa15747d18042839f2ca45888309258e2e3c37286a116ea1c4c5a9870f17321d2c4558b6509422a64504881b24de436469892b10a66180c3169249126e25ac6738cbf0f32085408d8af7077620144d88961112a1adc0e7858f2545492665c8c8f187220140f383bb19022bda923c62518fe49242fc878f1e524a7a455c58508de467c7c54005974e2e8459491010bb243545d58b11061204cc5b28b75000a16146b18ada826745cc38a916f25b2491c96d881a800b2dd41198309175e1d145d087910d422a6452a8a090dca2d942c28eb10fd2225c486885910ee25e425084a7094a25ac60b87290e562d4c6fd86db04c609943888c2717321adc61c8d77069a02e44908bcd1156015c00281f9018604cc43352fb957a4be6076836906a54bde181890c8b07160c96b88c6a5eb248445588a8a4d7030c93552f391d20e6a978c413082a34c2758ceb116e94bbe29a8600a5db2b5456b86a115962b3456b8ac10b0a4a62975c5510a15328e651880ea5d32e7459d8b0d1b8e2b5a973cb3b06ce2c32972cb6f0f222dca971cb5f146a29e45ab8963160144560419114a5c32bbc34c8af0a5bf0b3c1fd8ecca5bb15542a8845d00fd4b6e04180810f594b6631292b0a3eb1ea428292d7118e17e2716c7a91c5904d646381350bf145a646385f909fe15fc8fa806a9e5f45bc797871b22d2470e1048ea69bbb460c8e1807c8b07021428292d70e7e1cdc13f876d002e160c2578ddc9c0f1a8470352bd96e62e9458792bd15b14b5e28289c4a5ab374495752cba06a23f4008800f133e003476687f3132e251c18485850d3221e28b9c62518fe45cc7728191259545161c19144a4430e0c91052d3a1ea4a5c58752d1882610546cd52cf85e610f2966cb2b16ce2ddc5898585061221e2965c62518fe172429a85b0a5932d9c5bb8d4d15f14a6e94d8ba0a58f1e9c209881aa36f371c61090249dc31064844807a9c331e7c3b18e191dc246da962cbfd25870aa436752b58bfa1a4c8a3c19102d2451a8ecc3af256a110c8ec843ea583189463f85b70d26064429a52bf841a411426752bd8d42288a942d2bd1c6617e42bc857325094af6463862b0c4e1de417b8c9f18f14aee27b806aa573148430051079632441c7328b00a56f397c566836b16054ad677683bb20694ace3cf8763255d476e3f991daa56317f42db819b0a694abe6c18739255b24f436752ab97fa1df479552a9823e048422252a1868a1b7a6f0c505254237845ec50a58a0a4292953c4f70bf11c9e85d8b650b0a1c9c21d896b174e2c44952c7f7252d36e658883f92176))) (q (q (ReplayFast.packedGroup 6 0x1c548fa871722061574924867710361eac4558b73103a2dda455c6e511561b946cd8b67026a06f41798ee5088a180c1ac83890706310c55f80c115f122ae3f9881d21ea2c3c5cb83090d3223ac8ec899b026a06f43f682f3232119de209841525a2003c0068011225d046e002879f103637844c7811b22e619dc8b792d8823700143cf8de1131e206c08d922f1156002c9578718931f206c87492c724de4b44007800d0022263c40f8d3091571e7c6f0881b245e15ec8c08d830747231c95a411b8dca1c4c387811b16522e845d78b6516a62dd45cc8b110fe6161434c846f11560c2443c87ff1252325208dc0050f3e378438984b10e1e206c08d90e91c964b1c93792d113e644aa08dc0050f3e378438984b10e1e206c372920f245e125439c8d8313e624f408d841b1d5a0e8c93681350c060a7c75a807b016202cc5358c37188637065bb8db190422cc2621cc431b1930de1ac8333176929ae5b3818d90422cba08dc79f05f249bc3eb92d123064b2c47e800d133e156c4888989128e265c250901e800b0014262811b031a499c8f98716831b00146d8870d21c6063400284c51b621c34871926702361b946008dc1212e2ff46758e691de61fb44cd8cbd21e230dc53550f1963e20b458a4c3793322f744cd92e90fee30dc91e88ea9b630014262811b0e3245bc6d88775258a2022262c62f1b81046e00286e50bb2046c389871124ce438c2628a0914aa2a645948ba1174e2d945ba8b9917562e3c3fb85850e862c44184887711d624347c58c1f12f624dc25384a508e22fac7038227184e0d342e089210cb6211a262d2671b72435c39384c5173e43664148b88a1af20ac4168b8c8e4f442c59a44c594c61fdc8718f81098a1c9c4148b6a9f032c3c792c829160d36e65938829163d131653187f70989298e5d288291715131687185d90e4e20a45c58b870e861312393d2d3172e266c8468af524ba32aa262c309171a2e2c5c38b5b0f22161443b88791f16243460b8c1f12f6266423884a718722fac7038c0f211a0d3413192f48237001408d926723e61c5211cc77f24bd046e002870f21c6046c0c6cb2917422dd45cc8727180236e208dc00524ce300408d8b89026720b459c411b800a499c6009097000a499c38790e30dca37049438bfd14c633ac3c78bb50fda268460f918519ce20b459640058dca4404002811b031a04cc8b984c482670634002813302364404372871922de08e4262c97309ea35dc26288429aef2ddc40f8b6a89eb2c4c40f8b06898b131440f8f25175113165688d77171508e648b87c52581063600281330236440437285d904721c34871818d16462b545af8b6f16160dac2c28309179106368718f811042207c880818d15a225cc58384c516d50636871818d164a2dc486c8b0c831b438c0c68b1b159a27b453e8a3916ae2c0c5b68b310612482486b899b1342266465c88eb0b16307c5ee8a5b2012113c87e92b703d620ec3cb90c2831b438c27a89df14da2b1458c90f122ee2bec58a821f24121fb4553899b1342266407688eb0b16307c5ee8cf91d663ee41858da706aa06346a944f5a1c6436472b8b011612276c5348a2515862bf42c284f52412435a86ccc3721ae482417787eca1af39643f64c378612266c5118f5911d508e600286e502363e0440f910104722e2c58f8b8916d630dc5834f81a2022cac5bb8ba317522c4c792cadd1aef1a842624239800a04cc08d871922de208411c8b39258e35bc3e387c50f4a1efc71988fd118e10540de92c3088508e600288210266046c38c86e504722dc45868ad716760dac10f8d6f0fda1e3c4d08c1f1fbd08e6002811b0dca1a8411c8b1b158a45dc58b91b515f508e60028821023644043728239166230dc57e42398ce60014099811b0e3245bc3d791010dca35bc3c787c50f7e38cc463838b1cce3bcc11c90b321f908e661b8b0114d2289457f8ac30b0a08e26b7d2c724de4a1211cc4a10d4221dc43c885912be245460f8999126e369c36f87ed18a2365411c818b236530de3508309186e161443b887910b2307c4cc89370fda0dac6b78ac8986f2b2c262c36b14461fb208dc4c502661c3c8718713000a19dc421897302362ea45e8c81f171525ce595881f163d210e5c48623903e2e8a08dc7130e1e19dc87482f9258e4404372884317362ddc5898b55061212844b1811b10ee21e44758c1f133224dc31149638f1e1e946738d9b25a2307c4d087ed06b20db422281b9157d046e5bb858f0e262d542508a9d14b228343878b9b0dca206c93783f925a2436493885330c5a411408d86df12e6307c47189a112c642341ac8af9186e463208dcb770b22163c5aa84a1153a28345c88215184e307408d865b15f217146d2925890871c4c387867704661b9440f8b8713ea29045428b6b16922c1c3a5830921ae163c2c88bd10f1e339c4b58c1f197225dc4d08c390e564234131826710852f465b58713169212845428a4113ea1c3c5c392c70dca206c93a926f07f2436493986030c5a31e42998d770dbe25ac4b98cb9191e238c61c880512c6079c1d78bd09aef2dac54289f5042a309c08d8aed06c2260492c46778c4a17e47948677250e245c3d387c52569245e96c881a8cef189496392930f8a1e9495a44c5800a04cc38790e30e2644043728677098a2c6c5918b2b21e2) (ReplayFast.packedGroup 6 0x2ca40028c33011104264bd887681131aac1818b7516ca16145d08a55153228245d787f3077621e43f4887711d625744d588e31186307c49b808917562ec43aa920b2546201430f8b1117de216c62890c301e60d5c1138cdb02722f32044cb6516ea1614475893710ee307c43c8885119a24a47698b53241215ec55e80c11e3232646a68323064e2b6c23886030c3e0d640f386b301120be434980e704b6069c01f8108814b497493380a49e0b173c0dd8690814b49745d08005014a1a643508b99174e440c453c7630f3e206c3e88737255e15ec88240a5965249745ba800516ca0c0c5d787f30b0a1fa446188e310f2233459f83b1174217648818f0516222ecc94d83fb00ee2174740822523b6336c14581fb114e3abc44980a49e0b2d9418183b11a722af43558a0f1da62b6c5a980490af6173c93984e31e0a13924a8c8eb126e12842e1818b10ee307c628901f0dbe0af44a852738af6173c8f2525d9742497434c8b99240649cc61790d4a4e7300434c8b990d422e9c2fd879f131d49765c78b7516ca16145948ba115322824002920324ba1ebc86a9293254e30bc2c18b1112ba24a449b896b17622e9c9608c511b562fac93984a5184e3b5433a85c0a4bb2dd45d5925d257d332e2bb8ccaa583030c30d85a0a57f2e3c1818585175e1fcc1dd8619258e21e488489291356233422f8b111a9a201455e8741257e31140f386b50d962e6295fc35906ba2b6c17c8de51a624bc40dc84449d4339c49518bef1d424af606185a0a54f0c0c47592918fee4a42951c75903ee30e292ecc011755480e5c78b3f104e0c5459f8b8f175e4a0c5948b3f171e2d9421d925c89531bb4254424f8dea093a0e5c04903953e4e3758f92900f201c70550298e1a40a270ec3e51c39123e375848e977b1bcc5de50878b0e421a693d0bd1a4d34a66758d0120d5302e6058d291811433e1a880f501e6433a148c6ed052100a61af802882cb1bf40b24e898fea3a222f8c5f10b5d288e37b8a229c3317ec70c41cb8b9a072a8b9c38522e545663f29158a2f718bc90147cb9eea1f2a172c08f05c9422e206917a9ed7189c7b54807900e422a81dc21f20753c5637c8f149bc319b46f046778cee107a7bfc0691efd37f60348dfca29316b48a44da78d42369a843c7f1210d2176180885c9d0f349c7434e6380ca398a93bc7ab24ed48de1799236a5431df47b3501b8606406a892d1250221336e3f98cdaa53f1ba43f64efb86ee3bea5d9c315176521be042886e869b14441a64f6383223d8a505c45914153dd61568f74a5274a64948cda3174d088e5f78d55179a088c5f4528981ea2c42044cc511532295450481e703de07d40fb8adb17de355417c8be9250a129455e86df0db2170c0758088a50b0e246b65283905e2eaa111c79504461b6a93ac793179949ce5d58ba1153229545d88b990e86216a936c6a10dd239c414b8c511aaa21a492fc799044e43da92ecaf717422e9c35087f706062dd42c2889511d223ac46d9299119a24a41d88a9914aa28245d98b1105c60fec0438e8110ba36840798399044e089432c867504c63b2a92ccb5b105a2cba2fdc7630bf548f604f826aa45f438c475522997ca2c2a907c5230f0d47d610686c8a3e70a948ecc7db1bca15f28e1c323253223328dac2390eea33fa8c8cb39166e2cc459d8b2d0fee3b4a700ce0116ad46367d8820b04b6095c1768230978716445e14fb1840a3ec28c5c52b0d8d3c2e350887884030804785518583ce01da785c7630d8e1b248828f0aa30717f430088c7220a1de436342018ec61b1c36491050412080481e5181841629ba7ecd197127a1cf2769c5850d323b4a42fc30906ca217a36bc6d70b853b4e7698fd8a18f0c247d78dc69fb3161434c8877182e11bc375848f218e1adc3c78fd881bb02b40b580dca2e70cd408f8535033611028b4c6ed201144be34c846f2211193e89791690c9d44be297912ea2d305ec0ba8446a25f149c3ed49d987ca2762895c6f915a5442e5788ae715de2ba477b8ae49ae32bbc3a18af2986735c43148c33181144267ae859ea1af33ac5fe906aa03f3b4c67345c58cb61712646cc8d141d3e8664788049eb34b2455f4f2f8a5e1e3275ac20d1dce1b3a756c07b00fe01f463c4e69801e442266cccd90db130de5938ba50d4230da6a0c2a3054a0ce20b2c58508de123c6a0896b0eb21d5c0b24e4b89fe189c2fc4c3795b22c3c9698fa093e7003494848ab913e225a393cf59159905966378c9502ca168a08dc627254d0016002811b24ce160e21d858317562e3c4178da3167d160e21d90d71b461c9a08dc005023643542c18f2f22e61c522c1c11b2206435400286e5115645bc2c1871123ea27cc978881b0f5630dc69849f3a1aa440c2ae92490cee206c3c787ab186e267c4f98d9a986f04d40de8ea714d70a8c154844293e71fcc40e8a0514a22a5456c8b0f043e0dac18487ed134226645118c1f17ba1a8c35286e11cca0d4c25390c301e620ea2c1c8ab22de046c86a80050e36160c8e191688b0700143d485050b0617e2455c11b21aa440c00286e523ea22ac5048a5515322ca45d08baf16ca2e645d58b110fe61d54978881b0f1e1eac698817f026a0a1c5ba80b986121a642c288770fd23e2c60f847108d21b6436d8dfb094e089c61380b9179922ae002811b21aa)) (q (ReplayFast.packedGroup 6 0x2e6297ecba717321d2c5d752fb8e021c0c5644a37946e2bea97ace3907b20a741d552ef8cda19bc0084fa39aa603b47d18c1d11c901860598060a14b19b43d490a4a5c724043f38422a5b31edc3eb800b0afa16dc28e917e8b5314d44f785a9039217fc22190c50a15036e4f780daa597240425087e31ab52406250821f06d203b448090249d6b106404083ad9d6a0eb2964caef258b2db45848395156944868908b56a57309d43b487389a77054c69d8c189c7b019c71e4d3ba57234ea961caef06022c2295fc4a10cf54aae350872aa36315bc2568375049144ae5d18b9b175a3d646ddc69918ee36ea668c5730cc61f6417b8435118e1a4a382c70519a22d2a78dcb6d16962e4c58491b115a5386e6f3878499a344ac5c94bfb84f63342257ce1b17f6005c00784af1e354a9e1558212a19b231c86652939f1217f2136cc1904ee09b4866807ca5233d2c3944bb786022eda944cb7716ce2d542c286f1203d1b3636682ab0d8d33de67b8bbca507019c032878ca4ef0b4439f525d94022934548886aa08727e45228a8910d51e262978788934f01249428259134e077c82183a4a49f2be4589830115f22c4c55f920386be30b28fbd24f07550bee3ed87d1058e0bea8cec74b15e5160627184e10a4a16024b4cb2f12d22b9a762c6011d8a17f24b4c35b12d13d765848b0d0e862c3a24ac52d0929352e7ae8d4a911f201c66940298602161469f8937127e32f44478028926724b444a859f061a0c2c4994cfb8b0a33ea8cdc6dd04220aa4805514b8eee3762869c065041a2fc2799c57709bd3b867de8fc3066a0834069806a9d8f1b3c00586c89d6b3e6c1404ea1894a47da164c047059211d2716cb4f0df22b5a631cca118ee318a70cc035006200cc7dc45078832141a6f8cdf102a6017a283c151226202043378ee10a0e037a6f8c7ab04f649dc283873e9b474aac78b4a8b86b6237449c80871d020d448ce85be8f6303d48cd464f996a1f5a2fdca8b00ba2bdc5ba8b290c9e30bc5d087b10d422e9c2fd90d49ab30e0c7cb4d138e223e5a2fdc79f0bf649bc4a88d308f632c445b28b8f1652193c6178baf0c321fcc2c2830910f24424494845f0b4202cc86a8b29185e2ebc3f98b650b0a0c2447588db17421ec432880050d9a1b1c105820d0eee2b6c8428e97043e0cd455e83591ab11ec62c2830911d624dc41385f7157a2d4c1c2870d1d6a1b1c3bb8e968c9f2c445d08b990d322d942c28b8f14aa2a6450483090c9e30046558da31a262eac5d88bfd174e1d0414387f70f2202e4475865b01ea1ec2327c30917321a645b28585171e2ebc3f9861911d621e488488db12d62574494846f0b422d4c05990d50c9e2b6c376821f0db61e3c97d8adb17320e1470e8337066a079c36e916914762e9a327cb65171e2ebc30c858506121fcc43c89290b4202cc1c1871305f2451470c864f0aee19446f84e198b0a0c2443c89290b4202cc884845f11d6255449b895f104e3acc24b8abd01c6012470284df034e156c33c42c384b6095c16182309517017457b8a8b175e435c8a54dc986123b4a6d6c5bb0dbd35be4b5902499330c248274c33956a2c2469f8da510bd209e18488ab1a7d017602e86651742017441386990d422e9c9018b990cde36b461790d512a31eac17887631d8e3862413cb8f16522d9402e882706062dd43288dad12a230bc600929117622eac5cc82b10b0a2e8452a8a991412225c43c895f18f6227c4ae84a71d663a849448bcc92a336b4158841d06062dd42c28ba114aa19445d783bb0fe61864758889712be457c4ab89b118f6227c25388052582353475987411622457407a855b199e19e2413cb65171e2dd45948b3f00ba2e844138baf25062cfc1818a55153228243288b1117660fec6d087f708762e9a442c93d0e711ede3ec8dc90fa50c9e0068011064d1ec649b8eb28d670034008800f131116963fb8da0864f003c4cb41398ec6360a088ced510b5029629485808113163c252895e80bb17640028ba116520c0c92e80a500ba1a643508b99174e3ccc5d783bb01122c4419381c502721a44349811121a61b1c3b68f570bf10c9e5ba8b650b0a2af45db80ed06be23345ee8cf90403239436a85c2827318ac4638dd11c5a4bc453586c881131a645cc86a1174e2d9418a87630112235463d820116ea2af47fe8c9881132e9c5cc8763165217647998baf07760c0c5b2831504022af40608f1906460c9c56d835903ce0be4365825b0fb61344026405d814a49740448b99181602245cc80a524ba2dd45b28ba1000a2ebc02e8bab16520c0c2c287f311d624dc43b8c1f10f223344d583bb0ce6295454c85d916222edc55e81c502721a442e78b530bee1bc44a841398c06231c40287b10f6e407c5f08b5315b60bcc104928480bb2d94594830316ea16143f98879119a24a41dd80891732029492e8005062a04e43b185a50182326402e83268b4b2af4100d20904010f0e1dd87f3060603046a68f19064e1ffc30e861f0e560a2c13383c28273497405287af16ca2ca41818b750b0a1fcc43b8c1f10f2233449483bb01122e6420e867317422954504831516222edc55e81392412180c5a985a51ade1284230878f106a1b8c76a89bb044a20ea09cc1c516222dd4939869316a635bc2a587c909424bc4222902507122b6a044c0a524ba) (ReplayFast.packedGroup 6 0x9b44d48e7ea02f053c8a390330885388680b90851c41405e2bb852324b61f6c26f82f90095350e87c8d430ae234443e88f4f85ee1e2a523c049148d38f60a2812124de49c431890450c5a0bdc6888c78829f053c63c4c7f809209524d4c015028a42ec09081532006105c1d3850b0aee148c8ae8e3c8c4b1e146b244ff96222b6c4d48ba0898b1f4c7ba843f08863954091811d0b6905160908145202e189433285c918fe13142fc84ff22061a440de92811e9d405e0a290d51b9e47ba7dac0491f4d3e8e3818ad8946f3bcc4cd8999197a2f741a98a3716253e864b18aee9e4f3dd48204ea7973633045d14e3b8b1e07bc7d148ad81da22b26f0cb77157e2be458983792059377604185051d3536661c6825299032ecc5da8af689ab465480b8aa2828b04840a2915f21aa18942e485f90d1a15bc6a184d4828b42f40a2454d8a9a116c76244fb871238ea0aac06709f601ec0aa4c4ba4c23c9a5ecc2050d9d07f620b81fc94a72eb457a83bb164d23069828b2284db19bc336812125de0034136850a8c5f230448441458c5e49a4404880d028a0ab43c3497597521a6c5cd496396120bfc962443b95ea1bec57744338096137a136c067090a294a0a2c4850a4645ec2ff412182420514136879f087610ca48bcde1131d133e36487d5058224f2136c26d028a04842678e4b0c4a13145ec857f22064ad4442c4130f56206a267c1210b064352136c4cf028a04848408df1214a09b43dbc5071a61133e0a28121098a1edc3cf843390363784219898f000a392c48b91250c4a31fc8b69021099d1ede0a284c502424354881862518fe2f642fc867709fe206c2bf87ab0d26484c8a344cf8ec6377444286c888674ae48404375841a3a9a136c62f0ee6479a0a2c1210cda19bc33281451b9e450c09081451b9e457c3cf86650cde19b46f8841312a24c241788a1525b249ec65a424b8d4602220a2c665024243a4317809523dd048612584c5099e18942fc84e7028a04841368b53174e2e845d78b7525222eaa090c6250bf231fc9638375000a04821bad2c70c4a3d6c2fc8c7f0822054440d91bd06ea1e94975800f0b6e01a41408ff31df909b612584cf0c4a05147ad8c7f026217e4262912904da14d4219855d20321a849248ef30f6e20745b98a95140a2d4455d8b0f15ea439437a836d1d860eec4cd89a1197a232c42c8c1f1ef6336c2c786d90dbe101c94e47b796aa2be491f9150828b092c26786250bf2139c63f84c522064c2c625855b0af215cc002850b1a86005c48b878f0f4e1f043e4914706ea1a440a285cb00d601342db86c704623bf43db8fb5040e09523dbd0e320fa171484187ed133626844bb8c1f22de25d4601930c8b8b425459c44cf8496131486a90e90f6e282452a8a9916a62e9c5c78ba1175e2dd4588921d0d42001459484cf0612180c31890450c5a0bdc8ec87411eea1e141558b990b8a2bdc2788c808b8b1bac18486a10fde12841dd88051362258449c896d112a36a436f858f0b221e5c61385c525511ede12584c521d243549638d77108613d48d38005220225cc2678631208a18b44b182f707c647643a087850556438c8418d990f6e1e3c3d29133082a110c21f819106b20e0c30087ed09ce266c51189770e522b5a267c24b000a131487490d5258e17e426785fc92c7092c26290e909ea469c4b983092202001442190d50c0618c4822862d05ee47643a0878521c6258c40f8b8715da42341dd8fa11335258e84190e909ea43549638a0d153a2d5457c8b9b12c60d8494f898f1036266c4cc853307f223ac5ee858f219d469e26290e921aa4b1c208881b0f4a486c8994121a34e1e9487c9147256a49c42bc87c9028a1054035844307c604828d3c6250bf2245c40d8cd11a8510ce938851f234e350c8428545066a10cc349530f8dde1bd45a8426d8c4a17e463f841102a6206c8d385510f5a16bc2db826d058e172c1d283d101b54a4635087ef0f221d149488a76a61b2e4c5a58b6d0dea339a625cc7f02a218942fc930b0af215cc2858375082e312a985cc7f0c4a479434985cb240d320655e8c8112022b6a90ed2c70822206c3d2921ca4672c4494d885f24662b6a954c6eb2012123c0f787990f2e2f3a94ec79718391ede3ec87b724de151474d51a585ea081c12d516f96e22d3c2478b9492eb2e8c5bb8b551752420c6d444cf815e133c8a48d43234e25d42d9843105f210d42eb804f0249133e12585fd099e4a74090d0bb0bfa206c3d2914724e216dc2d781451dfa04848d250838dd2354637a8b4a8be34214278424b8cda19bc3328d51217617c431890450c5a15f4874914305ee4c24209915d1eea1e14150843f0e32092c5eb45f19aa242ec332866f0cda450c6a890bb0cca43a4954866d0f4e4c24178841325b217c48b7878513de16da2f8c71924f617c42eb8389088a10fc08f82ad210616da954cd5121761994337866d2286354485d866521d2104433693092552002c5ed852d22de1e2a954c41105e216dc2d792a90bad4c263d382f10f6d43ee007827721f60e928b9d08522e54c1e1c38f96a60b2bc41dd8ba2a34b11048d284449aa3457c85e9307260a457c6a88809101a49a47a9cdd71ea54c1698293078c5e457a982c66522be334c8f753039c9a2032980d061074d053e0a78ec4a5ff1c1c5a546fd8dfa)))) (q (q (ReplayFast.packedGroup 6 0x1fb44cd8d4310524b4a248cdb914c61fdc7c090e304da20a45cb8af525a62e7c4cd908c84db2bb41b0826c8473002c63c91ef21ae08e42fd8005176a46d484b90e304da20b45978b3b1672133459b4239a3de435c0058c790ca219b4337850b0f4e17ec24882390eea40a4404857d201e2ff2248d0f1176a425c871826d0b4a20b48cc849117722cec266c585253e13344cc45a5a1e22ed484b8ef321c609b44168b2f145a278c59d8a711672169457e426d97122d6c5c58b8715da09b44cc929e98f331e46d14e9ba11a266c4d08999197231bc65e8c1f19f23c242f9926c9b47368c8f7450b9a6242647c24155801a3b1474d800d02aa142a7afc89f0b853d4e5b3881d16c525a64b48b009bbb141496b873f1bba004c13f4bd3816638121abc3091bf63a845e18bd317d2089c20280f306ad312e3ca8c4a9e9f0be46b58f4ba50a077c1184efd85f20e0c6348fb104613ab6581836115d13a96587836115e939fe4308d55107e2f4c07982ba9c7b082c3654e3b82964aea710c0171d89350e5e28b5a98f310441eb880b17b62ff46694c67853a0a0232cc4a70cb12f165c486a11789312e113833e803700d4018801b14712f4e4348be901e614fa32cc6591e252f165b58b1f160e1614952426d96d62c7c5c3858504d92ee617f8b088e131c1c3848ac89487032c1c84a1f92fe2eac7d18b9692ff290c7af8ada8dfb1bf45d58b970e022d4237ec97f0dfa2d4a50acb5308de2e624d4cb5b17a62e1a4bfc6fb25fd22b61b38b368a6b14d42fe485797121bbc5c647b197e20824035465b86961b7a2f9c65b1edd16ee1b38bb88b532e943fb8b9f0d42002c2a6d2d3133514c63cf8faa89ff00c407b44d98b0a266c4cc88eb19f21a9478987b11d65134e41f897e89a310fc2229061210a0ab40b983f4899b2c5494c8ae2898b2e2437a8b48865b420c5a682eb8e022e4a142c827157909b634d9298829f20347a98808828b4c3c5a68707173d04865c48b5b169217dc5b540db96b63acc5b5400b8242051400586652401002e0a290bb00161e7c0a780db122d053e0a2800b0f3e42ec874926f024214c46f892c705e2104c1368951142a49ec0a7426d828a0484298879f05e2104c13687d90c6227bc2db84cd0b6509b665a806b05d61f4a0a7ccb5231d002e0a290bb024243a4005814f258e17cc142847b090a09b484285f90c0218c482282f709a6405a142c1452176053c2f9910121d24b1c0058121225a2f144d4878f0f4a001419690450c5a0bdc1f18c79082a110c21f819106b20e0c86986011d8a012c87184e70a9a005c26f82850f820abc0f384c5174e2e6497e8b1117422b6c39486ed1e962f82262d1011aee25cc27a884323c2413494f899b144632e456b900915b90cb60028bc5225a49c42fc85fd25620644710414f8016051485d90e90242204c40b80db05e2053c24284c5210a18c427890a2829f44b45e28e5508861114842832d0c5a16da06dc66f0cda051485d91428017051485d90e90242036c244847b090a002c96385f3220209b42fc86010c0618c482282f709a6263c63c9147029e1e3c89e807b0886111400290e3075e3dd483982a906b21f6c0f290e109a208541c484d915ee2ebc5ba92fd157a2c44456880489b3210c62591e089a7051409080051a2109b609084850912051485d80051a85002e09080db0912117c0a290bb21d219b43378ea504da440440984c51de6205c318904521c60bdc00587d30e823dd41508443087e39541ac838909fe41346bb913309ea210c8f0904709a62f5a005c12101b6122440990e3098a4114752826d028a42ec8748ef32202117c372800b0e2645543a082a109fe399c5eb8d7709ea210c8f0904709a708547c58a1f12b91316752826d229204842428489028a42ec87485b3099a134c3e88f4f0fb109b6337866d0242121423d8145217643a4830826d200643ec03e913481b7051485d90e90242036c3018631208a18b417b84c5258e17cc8808ef313521e940028c7902fe105436690e30b5213645048a99171e2bdc5948b99175e2dd497e8abd16222e841dd835f100a03b44d888d111ba24e444a88531ef60aec71d44d9898a051485d90e901b618b431885f3258e26a43d28c79082a048482282f7000a1b342d4814f214e438c0bf878f1de6440425a8d7712e613d442191e10dd2215c7ba907305521f6c26c8c4b071e399c8708445253e3ab40d38a230b75312e374825504b608541ac86db18ce4a7a0a7c015029d215e0bf8443087e069c0c88359071e3b1411985bb88921fb44cd89a1134632f44758c1f196646e42c88dfb0db21b6c906883b094e16ec42b8c1d008e043c52e45a9a1d206e4222838909fe41342d449a98be6051485d90e9258e001471e45f3828a42ec73f90e8898b204c06d826d0cde051485d90e9208a0bdc3188121102e131487486e50e1a1c4c2d489eb239116a627f90e90b9a16d4059811d075e16a227fcaf716522e645d792fd09fd16a68718ef3220235dc4b984f51086399c3f6899b144632f41918ac0823b110c08e843e84db17cc3168145217643a42088f8881b70484625866f0cda26a40a290bb21d2048440b85af0b6e17348bf826d05e2036c00a85a89353051485d90e9135239fe8d3921c9353051485d90e9082219b409085af0b6e173477e85ff074e) (q (ReplayFast.packedGroup 6 0xe7e2c286e9253e43fc4d0899908d2307c67c86df184e170a091cb13005219943d2881b08222d041b385730a66054452c8a0d153a002c5b385f90bfa479434984f702960e7c0e3811f00d649cc0918335050e2d5457c86f509420c043f6899b134226646378cbd122a307c5ee82e31e8a497c043886a8b07010c0a88d9b0052199400591030822206c84485510a9617e493f86030c4e231c8308bdb074a09c414e829b25ba3b1c6cf844308be40740e2912a899b231c2fc8e3b0bf9054601486650832054494986270bf9010e01486650016010c5b28ba716ea2e84588858501122ebc3f784cd17561e9c963881b167e105c162800500ba2ca43ec8af7061215ec42c8b5311b63b4c6e3923317323e5c56d44cd81122ebc3f7800b16ca00a43328b750b0a2e843508b110f5e1d14881841310360b3416382d104da001402e8b2915ee0c2443b8d63182e2b6c1c18c6904a6362c5cc426d8d4200a433283a520c20f443138af70bf20c04273889512f2381a021c0290cca002c1368005099a1fec40e88210b0616943d392c710362cec58a8afd165e2cc416286a1061216143ec88590af624dc4b5899b165a1bd42508043140d16960148665099a1fec40e858304da39240058005010a2c9c80c8b0f16c643d48818677061216a4350881b10f21e3c16382d1119a16942fd8c370fda0e0c1b68445038a2aea2fdcbb10dee31a456c45a5964e0c245298af506c20c843f68bb703ce1bdc9878abb18fe2b622c1cb9f258e1712266c0290cca09b4002800b099a160c2d287a7258e4a3440d910116262ea45a082c50d420d9c3ec857b16aa1bd49668c568b4b00a433292671759160e014928d1745133613680290cca021400587af1056499c80c8b410aba19dc8808b130d421bbc40d92cd058e26643f6835906da11140e28abe84db00a433280850016105c40d80890f4e0b3469d83a52206157480c83af20c20f441e986a10c4e43342fc807d0a3a39443468e3303ce173c136881d0fde2c3c87a8af506020d84828426d96ce2eb457c924f0dde30a48b340db8b0a1a844cd89a11332216460f8cf906122c5c37a84a10cb6281a044d28d0053036c014808921aa45543cf891681b7002c014808501020ac46f887ab011219b486a90e9131e0bc44a884130bf619448f0897309ea210c374830901b6133440f858518c62a7452c823915f209b41ac8385253e3cb455f426d8052111421f925507c6478a11cc58506c242344cd8999197231bc65e8cf9052e3c2473886590be621aa06dcb5b13ea2a145c88f8709b23e4c846929f16922bb41ac836b088a2b4492a8713196a3fc2044c583005308e433690e9001643540149155011200142fd910112e613d4421830901b609b4266881f17521a8496689990cde478477e85a515b919be769929f16aa0d641b5836d15ba3d3c55f426d92e613d4184884322022d6c5c88b8b178a1614350899b10f2257413691e11dfa2b442d2c36b09231bdc3f6426d8dd23b4c94f900916920d641b5836d03ce2b4455982f91ad9036e42184f512e619b487490d501b6133440f858517522be43508361253224a44cc87ed0dee1bd456e8b5505f2344489992d102422afc7ac86751acd04860dc927881b72d6c5c88b8b15da2f142c286a107760d8494c899b0fda233437b84c5188a2edc56881e715660be49424089a2aa43a486a841110361e940448151226634c2044ce21075900a611c866d21d2002c86a84130f4e0bc496386510052022413685fb220225cc27a884301b6133440f858517521a848d58d6709422afc5aa83850e1a10fc467908481b72d6c5c58bc50b0a1a8449b8d6702422acc3868385119e13443e94089805208e4874841321aa1e9c963865105e20ac4336800b011217ec8808ef312e613d44218491099a207c2c28a9d141a2ea457c80db09b21a841b088cf0fa6359c3f684d1157e1bdc1c48adc89232d6c4fa8a8517162bb42c284d90d420d846b387ed15661b9437b88cf0fa62b441c484d081130ac433690e9083a435404484cd0b0a124438680db174e2c445d08baf15ee2d4c3f786a10602413a06dc70f103e399c06d449185e2233c3e9906124721e148fb81bf1bd1036e372870d1f661fb2044c39317122d6c5c789f514822a145f68b0717162bb4350858506020d844af88970fd20224253889f11c6036c86780f519e100a611c90e908264354963865105e20ac4336800b21c600a413685fb220225cc8f084f510860c243748491099a207c2c28c63153a2ea48d58895112e359c26c88e9113e2afc3f68eb30be60e141a180f3087e354c1d7826707311246374830916b627d45428b911716161426c8f9310f2359c3f68b4912ba2acc1ac836b20122b440f380491a0d09b61e88bd52116110c0a583851ca900a611c90e908264354963865105e20ac4336800b005217ec27a826d0b4a1332014c66d092200a4266466d9aee2dd2014c39321c643a486a85850b4a282454c8ba716222e845d792fd17322bdc3f78f93060200a443c8b53157a25746438adb07121c4c4d345a58b0a438c8f084f51086207c3748e19153a28345d48af906020d8474d44cd96ca207c5b3449197122d6c5c789f5150a2dac5f68b07170e2bb4846830109b108e611c8c01047230bc8718c79001617ec5d88a631b7212443fb907106b2) (ReplayFast.packedGroup 6 0x52c0148665000a010c2fa81230ff644040a98249075a10540de926f099a0b241d1858524de1e3c01481bd082a05fc33280db06ae1fb437b86f51586169457f435794d2276c57d86a1133626844cc8859183e33e4779831119ca2b0c37b90f718a23a8468e40db8d421614937878f005206f420a866501b61fb494f86f70dea0d5c5628ac913a6298418492090af621e444a8aa1256a1a5449488cd12f20f0c4638f6b07c62b021abc6a10b0a49bc3c78029037a105433282f90242110c22283af07063bcc42c8879112a221c49488cd12f2273c1ab837b0a7b15ec2c1437b95562b9453a83c286af2a9c5db8ae081b7161401486651336036c42c857b1de64ad434a8627210a3daa164c043029600a409185f502a61fec12483ad037a1054585837b008617d458584cd029600a43328123000a054c3fd8249075a06f420a91010a7a17ec8718d8f0d4e0b2456a8d7f169a15ec95a927f0d2a231c5f882a91ed50b265918b0b061208cc17c83571dfa048446a8af111822adc65980c11f5224c4076810d0a2e12e416445fb8fda2c8c1848a8d13fa1614937878f005206f420a866510f2225449488cd12f217ec56a904b1afe2d34904857b156e4ad434a83c3118e3dac1f18af08bf70be40908443088a2adc1d78383176e2bc229ec14b1646010c2fa8b0b061213342c2800b00521994091800502a61fec12483ad037a10540bf9101133626646378cbd11d648bc5ee8cf90d4e1aa41ab8ad50a7a434c46385fd256a1a442bd857922e6175229ecb230612292454689fd0b0a1fec57888c1176e3a7c7578ab71cfe482404e8b4c899b010c0a5800b0052199409185f5000a054c3fd8249075a49bc3c781bd082a440458c8b0121e62d7c29e84cd06b20dac22282f91595133626687ec8a7b00a4332800b0dee1bd456585a5168513365808309146a29e44f4817f133626645118cbd12ee21645ee8cf91596163c2c882f9024211145568e0122420e0c15d8225183a2b9c6a9883f1c2a396c2d4853d0e510eb600580290cca00140a987fb0b8a2c545978afd0b0a0c2442c899b075a0d645da907d05de3e5c0dd8d0d23210eb60148665253e1fb459b86f70dea2b1c596857b256a18ac463820917e10e8e1ac84450f920bdc1d1437b86b20dac22282f915a90d5e58582f91dfa048457888c1176e2ada0aac6f51659054e01486650022003c0aa414b82a2048c3fd8043005219940a5839f0bea2cec208881b0f4a40620a5c00b02461fec02180290cca20742fa814b02a6104440d90890f4a15441748b6316e617e45ed83d30c060e94138829d05364b74763843f08be2ec41ac90fe82a70eb40218123001617d40a587ef00521fec41285c5165e2cc42b987a50d42161432d893702a60ba403484f7166e4a7c1ac90eb17690ba601486650999054e0058b2f0b0a1e9401485730cca2bf40a8837b125221e4180830d06162b8c1ab807f1832054c174862725ea13dc0658b37089341f494f435793c628b40058b2f0a6600a433985d9089246c441f835686f71e9401485730cca0dec2fd8c19176a231c94f84f7166d196e35087a5005215cc57e800b165e1fbc65c8c6f11d60c0457185fb0cc22cdc374874b253e30e46a4866e8bf7002c59780290cca0dec60c815305d2180c3138bf325e90dee3d280290ae6002c59781510cca26541bd90cd2362180c27b8b2d0b3e11bc59b43ad8086048c00585f5029614cc3f780290cca05443fd899b1342266460f8bdd19f20eb42b987a510360fe420885c5165e2cc457e86a10b0a23ac1808ae30bf6196c59b84f70cc20ba403f465b95fa002c59785850fde1a84475830115c6278c5168a7119720e4c01485d90dd21d2c61c8d490cb619be0f38b2d06b241f47e1862724e519860148665040a13dc76388c71c4e1e1232dc5850fde1a84475897719721ba43a590471872497c2348d5d117a2474436834d01ea1cb41aa828b03a917ee4f18a2d00162cbc29980290ce6176422491b11aba0d5e596894d06ad0eb60218123001617d40a5881d005219943fd88250aba43d4587841110b2206c84483010a962bd493f83d11b3e380c2fd414b903a0544014800b11fa267c1938ecd0022003400782cf0b0a006420883ad029617ec77689c306c221644cd87ed211a1b9437b86f513e623b4359878505f237b22fdc3d11b3e319c1d245f59042048a2d4c7510ea621821cfc011001a003c4c543578bee281c0c58660824702245d48043005219945d18123000a44041ab8083073e1e9440d8cd108350e7e014866502362cac350800b16ce2ddc2c28bad22061bbc3c88b13259a0c244cc88eb1ac64a243f6896b15ba15bc1b0836d17d649fc57c8abf042a01ac024923686af02240918b2b2202010c00580290cca00145d48ba30d422d9c5bb858514b2283454e86731b3605fc58992cd0612266447588db126e25ac12487af073e2d0441992d1037a49bc4dc878f06ae1bdc37a8add16aa169617c857b0886160e95a8f750fb50e7e1b3885f0fda2afc37a81bb1a1a2d52124d1292205048e0448ba90086002c5d186a116ee29645068a9d16ce00a433281511b3614cc2c185730f4a206c58983f908222d041b381230c06189c46384f717361ba494f839f1886266424b84a501662f7412490370bea0c0497a8af889ef1de476382a30fad))) (q (q (ReplayFast.packedGroup 6 0x1102283c19f03421a3c86a83e7087a093486f4039833e141c3898535007211e426e85750a4e14a486a83e7101d14d60cf850703421c443898017048e14d486a43c38a7a0f0c2d0453d8b0e16145b445358aea137468f868e848f07fc1f390de812704541c48049048e020c0dc918d012614d400b8d908a6b04541c4824703723894024819f05860cc42204247848e032c07f4507a10a4b3c03545058ad2137a27bcb81171a00945b94115822a0e2419a8389022e173c1f384af21aa0be46888d6b19ca105404c44af8e26435221bc3891a150f0e6fa860517090eb6042808105da096404c843c855f421447a806a848f0e2419a8049048e0abc12c42e99a164352123c3ad07120cdc12381ff05d10eb61c4833703fe0cd40e281b9085e08c404282d106f7002c338881a864f005407f42e9871208c4164c41308890abe68582f9087238942e790d485470de41838a7284d32024294869682c7152c2ab869482a302840b18be282970d8c10f88b117c105264058809026b18f471f411b8b1a3f6a044cdd10d9e0834102903d0a4201aa02ec2690e59010e1c38d12805328545b2400b80521994021811b001605245b28043005219945d08b7501122c445d7814b165200143f9830900ba440c3cf88a7053a206c5cc81351da634c45a982c51bbd01760a480290cca010c00580890296017457b8e4b25e222140a88d3084db0d9455e414b8292010c6f887b68293010c0148665023600a43328043001602240a58149110a0a8c136879f237649bc20880111d9a40d4006800f11fa267c1938005114e1fcc1848947053a3b4c46389890af64ad2136c0290cca0224151888500162e7c58780db0cee141c0de8b270fe604d4725820314d605447638af5172e423434c854c8293010c0148665001602242e291030f3e206c1368005224a229c14e8135118e478c2fe816902920abc34988210af62cc458a8b2f15fa2cdc59687f31b910abe04c8b4116260d9c5cd86e9253e366c4cd82cb1b0632e43a08bf7132109b63cf80290cca09b2151cbad25a246ea14ec769144e1f4a136d2b913ed052e01486650086002c04487af0296207488186770aba49245b38a9d141a29645bb8b13110a206c37785850612366c3c7817f037a04d4725828702a22be41b087ed133626844cc8cb9197a307c5ee8cf91d5e3a846fd8e7f040629ac7638b9b0eae11c48234203854e0ab422141518052199409a81bd110a002c842844308820bcc151829b054e10dc1c290e117ce00e406e81a4829702246f88151024720746cd411b810a1ea46ee85050f5200a43328c1b13ee1804911926481b7004473440438052199406d812302362eac3d2881b008600146689114808700a4332812301b6046c5d587a510360fe40058b6516ea16140448baf162215cc5d08083174e010c20882e9167e13dc0a5822f15b6427438c821f06c646c4124830115ee09b4101919b131909b603491931c723f0c521898c84932164920414b81b6046c5d581230f4a00a42b982e909ee2e6404492fd00ca2e9c5d787ef00162d945ba858516222e84350808300860bd43ec87d70dca1c4c25782ab055a28540a58f8b06022bda08dc00b01b62d945ba858502462e9c3d78089175e1d143f78ba10f221a8402180290cca2c4441282491652046c002805d06122bdc42c88951ac642144b5897915b629dc955838316a609741bd88c7040e0bcc157928504a61e0c53d823084931ebc06d812301122ebc412800b16ca2dd42c28ba70e8a1fbc5d0879100521994208881b21120ba41368bdb04ba09c414e92ab25ba3b1c4bc845f17322ec45dd414b8016402c868412381b6010c698815116522c441848089175e002c5d38b65005219945ba8585000a2e8402e86a110b22bdc4b5812302962cfc97881bd24de33943c78adb17c21be43768b53173215ec8a590d324fe01aa0a5c12301b6010c698815116522c4418480892202002c5b28b750b0a2e9c5d086a1112a23a45d7885911b600a4332800507f60ed442f839b157a04c40dd8d0d16a63b4c8c18b988247036c0218d310112092206dc14b0052199406d800502460eb416483c3099b1fec80c43ad829600a433280db000a0b241e183ad024612e640e8b72875b052c014866501b6001416483ad07871e94668881a875b00a433282c90296036c002811b02461fec880800b103a157492490f5161e1a84969830911b624dc4cd83ad06b20d841b5836d15ea2b6455d9085244e0dec17988c6875b00a458787ed17621bdc9878ad90ade49fc03582f304124a1455d83a381da0d4c36985c286f7020c01486650a6a0cd2164c14b0052199406d8123250e209206dc1230296010c01480db16e20e7c5868153082a06f493787ad05920d641b5844505f22b5a164c39f00522c940a98b9d24de1eb43c78b0d061219941648ad7043e1bdc3f689a11332307c5ee8fdf06a648248a042c9873e00a493787ad037a10545928b0d0612002c5b0866505f23394090922b15e62ae449880ed0c0612e495a857b169d054e4108b3a81b7052c02180290cca17d400280db133e2dbc5818b310d42105489481bd24de1e3c0a982c9159a0d5e37b90b317c10b264cf8029037a10540058b570cca0be4672812108862ba455783af176e32f44cd8ec30a7a2d120a9cb031d5a0dac6728acc81b7) (ReplayFast.packedGroup 6 0xd844ca41cb839623f211ac011001e00344e183091dda322c4a041cb8396253c359899919f23b340058a8302463e144c68dd51d9a002c54181231f0a34c4008800f001a00dc00284fb0712049477685cd01660d844cf89970c0a310a0e5c94f0d66266467c89a1183e266c65e80751d9a002c54181231f0a08cc6988011001e003448d803711ee00b44c5895b000a0e2477689c306c2072c05983250646079c149899f022609442618025189a10d425280f3184e206c41b823483970044007800d129e1acc0028eed138606fc4d08c1f1baa3b340918f851a62246c47b802d131e251c0e58951132e1c4c4cf8239189600624c5c99919f23b340058a8313163e124caceed123e44ca4c7c99919f23b340058a8302463e143888951131b256c4c5c11b133d25460918f851a620044007800d01be0be48f8494f933233e40058a8302463e1429b899e9033082c40c41238246267a438cec3018221c2100c57b0e26138a091cd310022003c006891b006e23dc0168dd500162a0c766858d129e00640918eed13860d844a889890fda266c4d08999197a23ac60f8bdd19f223f435186a504021fbc0f386b31316256c0768d3f0546170c15d865f1aa5262e2e78d0e84032544008800f001a253c0918eed1386002c541858d1a623b341b0801913121fb44cd88eb04021a644a349899a621bbc47e495180162a0c008800f001a1fc43fa899113aa0e7a100c94f02463bb46988ecd06c2003c006801100321bbc3f6899b1386002c541858d040223ac3f88c0b1321080669883610dde1fb44cc8cf917ba268460f858d0022003c006891b006e23dc01680750d461fbc359871104ae0e244ad80ed04011fbe62686ef0b1a35142508d950cbe1fba091c00f001a004400c8d31123e048a4a7c00b150616346ea80751d9a34c4008800f001a00dc17c894f0e261c3c35988fd128e12844a88eed070609444c4895b06da356c6c2929e93130e0c0e29227066204924a8c94f11fa0044007800d0e1e251c34c8d310e261acc25086e505f2002c541858d1d9a270c1b087ed133626644758cf90ff21fc46ad89411322256c1eb9226929f0be40058a830b1a01d47668d31001e0044006803d006e096412a838307123bb44ad80ed129e1acc4a688fc929f15ec26f87db0d8a4a9a4a6cd951b0a3b0a46ac2f90e26377a24fc83d093d219e181858d027a039c05a8f7b10ce2352211d2e30fc6108a48bc77500221a84363839f1a420252463c6050ca63f12460c21f06ba0c0407692cb1b4a239245ec639012922c606a81c1024d229e79d8639055a2022439c821189e2642435cd250e6d20ce2c786a711d5203e5ea83d102ae3d8c033816b10e6142471c86dd0ec61cda3f7c0f3184e1b8436f87951d451f5657c881d15e91ede0bd864c8d1f149429586928ce30714809812f0ab642b2337c4e11e3e2e12332cb15105643c44108b271a522caa330c3e7198d196e346869502ea071a315c4ed0f2e1ca2313cf7502f61b3c29584591c6e01aa300c7030fda30ac80445fd870648b22fdc00b150117d63f885988b4b194c2ccc00b1609161613283988b072dac2c28b5a8b03002c263453d95fa3fd458944c7898e14f45ab45779cae2c4a2b4ce6522a60d522a6cb7b170a1d2c5bf450794662da2282c5150b4613865aa846f173513262378d46898f14f46f144b39682183c59744af8c724c0a18dc7570635127e40687731a01116e3ba8d64886f126c24f8bce875b3fbc5b242e99bea2e145c8860516cd0b0e1b083010e0227fa157c80b10120f7c68042478d5223aa095c4971af504764a79276822b068408940a580d6324c6ec403b96ca3fbc29e85a0800b029401d80050712342c08f83e723d20f9c1c4824d088d001601d83e7000a02942e683890092047417982ed00d610dc065811f048e247c08a84150881047601d83891a164a140ff83890092096401d83e7014a047c1d68230822b11e400884ad0a0900ee05285cf0076132c26390d505f2370c06f403b814a001408e803b010a0452002c0050712034c0df8e04823b020405281158b9e12bc06f82f921a9037e1c480491e96096201dc0a50b9e0e24024803b0196003415782ed095e09646b490d50aee1f5429684de807702942e784af00920e2408a80a50b9e43541c48049234a01ac1c4804905f215dc6b584df08f200ea052c0050712012468780df014a0ba408e84af1f4e13842c08525234a01aa08ec0050092029468784af000a13ec02483890256032c17481b9022a00f400882ed05860964198809902390ba6052800500920e2409580cb1a1e12bc86a838900920be42b88259250a138c0ef84ad007504560ff822b001d044e0058670814b02940028049071204ac06580d701be091c48f84fb037212b40088413000a13ec02483890256032c06b80df048e247c0dc84ad00220bb41f3811c814b01241c480050256032c06b80df048e247c1f38d0f014a44dc03540a588f2138426e87130ad20294293880e81f314bc32340df8712034c0df8e2481272eac5d08beb174d00e691b806a800b045400280d70b6a16642959144800b024c3898115071201240028ffb038a044c1744005812602bc389811507120124041808101f2067c0dc81a11c4a034c01c84c90966116c2839013000a037c6538644800b0014322853587ce)) (q (ReplayFast.packedGroup 6 0x256e29685b692a3147439b494fa0c2103c2214949838a173c27d494796ca183c5c149418d261a442bd85d4923f3024220491b96462ce4585885f156d245e63f8d9885370a6c17e48fd96360c2458148f78b923b72476c65d218508062e78049040122ee309880490e7035c2e58f4290d71fe40058b328a6b0e1429a480f871232a2135c8bb107604f413546b58e223332359c58d203d0f861578c930c7e0f84406450b8ed62024363852b19fd134e69c8bb715f9124e406863f18210df65b68b3718662c82167c3dd07560ae403280690542191c66a42b38a5a16ba12cc5af0b6614b4324423587ba418c7f2415b8dba0cca01ec3dd101620346298c930f0205bc84f8205057100b600688fc80231c0c8ff400f808246ca006c03d11da34c437b800b150600343f6899b005a16344cf400d807a23b46988011001e00340ad402d9a620044007800d007a23b437b802d1342056c3f6402d8022003c0068d310032251c34c800b150609646cd87f111d632e401e88ed11ee00b445a8c1f046a45a44a489e513261a6437b836b043e2f84186830b139632fc2a0844b09a61e6a11ac011001e00346988019128e1a640058a8304b2366c3f888eb13863bb465c803d11da2a1c6478c6f0dee246c47b802d03ce07ac15989971d9a21ac008800d001e0c244a089c31dda002c11a83d120a50ace3f8860f0a2a482c2cf84690d6a05444024259997a32e4008800f001a00644a38d31007a23b412c8eed06ee270c0fa8c8706421d0450942598022003c006891f10d508663fa8f3483131dac78640db86d626645ee821f1cca1014203830919f231348eb8a22806f26645ee821f06d6268460f86f70db61f941a9834f03121a8c370821919f222d412780ed01e6354c5f48f370565006601e88ed1a621bdc008800f001a0964167815b0fda00dc4d08c1f1d9a087c06d899118fa373c00c8beb073d036e01e88ed1a621bdc12c82cf001a003c008815b006e3b3410f87ed1342307c00587fb2266267c1be8eed01b61f9411a86df02ae3aa4250863b18da1aca06dc37d1dda002c541800d001e0044698803d11da1bdc12c82cf02b600dc4cf858d103a036c3f6899b092621641cf87630f3e26da1bec00b150634c401e88ed0dee0034007801102b61fb44cc8cf9006e267c626858d103a036c3f88ecd043e2f744d08c1f1336246c47b802d138623941a7885911d606241cf8fbf10da1d8c15f8d65049e1aca0adc36b132500de698800f002200344cb837d1b36207406d800b1506183c3f891330b0e00f447686f704b20b3c3f6899b134231bc4738c1f0b3e117c01b8eed1d9a124c3f2823517c204c40ad878f1ed2104470b4493807a23b4766821f1a621bdc3f6899917ba266c0058011001a21641a7839f07f21d8c3cf86cf0e72203c49e4037801e0044006899700162a0c63785150166239c30787f10b0e00f44768d310dee00dc6ea89c3109621644ad839f038a1d8c3cf81270e6e173c27385090a3a14848fe85e686fb002c5418587007a23b469886f704b20b3c008800f001a246c47b802d123e302c7768f8506ee270c3f688290c0a266c06d8c6f197a1dd476a92c110160ebc1eb8c091282143c3fc8eda84b3002c541803d11da34c4008800f001a10741be88211056142c4c880db10e61dd43018d010c72202c4cb82a90fda161c4cd81cb98de3aea01ecd31001e00440068075059e00f44cb81cb13e62084285882b132218e443980da839709640e58d9a84b334c40078011001a01d41678951001e0044006803d132e01d412c86390a150966008800f001a00f44cb906900ea331478b88091b9a337c28586ab002240c201ec075059e34c4008800f001a0964301882b01b621cc4a38ecd0022003c006800b1506096430789910c0620243558075001e0044006800b15060964307899110d63bb41678d311056036c3028f850b2e00f401b87650ef60e7c24987f50d360b0c35987130af6137a12cc011001e00344c980750022003c006825913863bb4435c2cf1a620044007800d10d5096603a82cf1a620044007800d04b23bb4435c8210a1620ac4c88d2901b5096603a82cf1a62002c541800f0022003412c87f10fea21ac4c842599a6201d4167912311fa01d41678d31122e002c54182590022003c00688f7005a253c435c39f10d62546415801890d7002c3b2879f10d5253e1b385870d4222543f48897221223ac4a288e318f6266c2f38e811daa1fb484684eb089a089437a8e78922f34c403a82cf0022003c00681cb1322142c41580db1e7a19440078011001a072c4c88075059e34c441580db0a1634a47768ecd13860dcc47e800b1506161c12c891b11ee00b44a0841b0ff20ec440d89170646267c3cf83211d5e02ec32e865f073e41fc35088e925320e6449481d1051609947654259801e004400681cb132209644a78940893f127c157494f9a6201d4167850b10563cf406d49179a620dcc4668cbd10f2266c350869910561fb41cf89f301b61b946939029122d096603a92de839701d416788211a61048e67c8bdd182a03b43f3830d0616354c2e1407582463e14698800f0022003401b807500162a0c0e586e51312036c17c825904aa0d641c1838903ce3bb44ad89c3129e265c63e9132929f18142c38c7483973b340918d310022003c00681cb0fda) (ReplayFast.packedGroup 6 0x1fe406d495981c6252456e84b5038216345d686ef14b22834059817901a62be41bb87ed1886266c4cc860d18de32f467c85a31df61a443288c3d162603cc73c43cf83822eb43778da3079e05e44ac4da396aa128454e8a59141a2b74027812d06b21fb42e88b1282b31dac5bb8763175a2ebc3778dd102b2172c2e78b6716aa281c44f89a30fda2c4c338c36106d61f543c68adc82b337440e0876b0ec6002c5c2876f0eda19c46828159175d341606a863b1a0905665bb8bad0dde2d9c0ac8da30ca219ac7598ffb113e01244d18e971cce1fb26d1d0130d2215bc7ba8677088105661ac838507121fb45898af915ba2664180821f02b119c60e08b770b1a2eb45d786ef16aa12846ca893b113e24544d189591eea05e43f683590ce22f1422382ed1775367e32f80f51d6536465b387f116b1351e5c28b910ca62dda667c17302d227ca4acc1c31e7d249691491ad0b8235140768aaa921705cc0b8833883cb08140f2489ba1922d7a43ec4471b46110227bc45f1ef1130e2e69026895714bc220843f02ea0a9c035433d8ca6364207cc703201903de587800b170203dc07c8c4d173d03de19e8d9f0b9a2eac339800b21aa43d444f89a301ed03e619e8d9f0b9a2eac339800b21aa43d407c8c6f18f6266c07bc7ed095603dc57a44ab80160f9c12fccab035e387432341af995614bc40540f98ce64354005833d0b9a2d8c0d7815d1e122bd41f380f9195506be339800b1702194c19e85cd16c6181464a8c3d09ee03cc87a85f30986435425a841d02022944502825f0a1e11c47f1851118122e5c6298d470bce251447389550cf206bc44c890b17d212ac18586a51129097e5d5867300162e04329833d0b9a2d8c3028c95187a363427b80f321ea17cc2618d9f21aa12d420e8101152a2944502887d04be159433c895712b232b43f6889b15ea0314002887b15b2242c37b84aa913719cc07bc6e501ee2ec212fc923124a242c12f886890fb06bc66788991136242c12fcbe910fa24145f784ab06161a94112825f018a11d40fb929f03ba269227bc673001613da6d1c2c5211d367e5d5836b06c22b640028af49b37035c655838520ee3b9c68b4a138fda17461b589a1133200dc60f8bdd19f240ec81280f50fc61f947df8ed1057e21b219ec6730ba22d445d58673173e439437a90d51b9e002c5d28b810d42163432984c31a4a24dc44f89a300162e0410c87ed067a2c3a07bce871425029e3f284a10b0e24dc4b585f7189a170c67386df0cbe029c1a582bd01ed35be250858d0d4208646b74d99975a1fc46c8c00b1701363e2c692be9a7b0c0434c835d0dda34f25f1c7711c1520f62f485e702be11345f143df9b160f7c41e8d171011362e40686431821360e18081f51d8135ee20884408b4b2c1c2d28b0293d7111c21f819513d535b60bb82a906620fc26a1ce431a862ea26aed05b1a2e1e047954d4797021fd45d24d438fea2e1269dc7a90f5600b2276c4ed20b134c618188969a4b12847db8d448d0f1a1c6174d138c7a3022683c3fb150533fe5be858716bd33c603480650c8e48ea668cf510ab124063f387e30b1a2d1c5678ab1160a24045be4cc3960616345824ca9a1c624ac47549cd998a18e44e68f42994f2b141818ac0816302c403d4c799d9e2bba63ac415088531a65918b171a6e2c62495d079164a1fe45bf423587ba24ac1d580ad02d608d262bc70d22951c9e72c8e6718ae2b443938ac7104220ac56e8d2915b11c9e7338c5715a207143f5835915861c9c56c881d15ba0f9c655880b088e318e1538d008e4f07141648bbb18c6105401685730f4a1a4c39387d71eea111a393c42d0e4d318e0e282c917763434564800b159e34a456e87f1088246ec40d83d115ae1e3c56a8ac50d420c243598acc85930bc4164472780162b3c6948add0fe2071422084470826105420882f7005a2b142b986690f4a0c243498d0d0c0640bc56a8ac9066a27643938acb225e3a5c0598ad30a56168496a89291e162b5a62bc82d103e20a45638add15b20f9c4058e1d191130de56b874b15a530ce2978f751c3d30be68083e91ff130660e285cf0d2d2ff635288eb03ae1b7a5fcc63910212fde40680f981f2202a519c3ef146504d6815813509252fce0058e6a949f03b408d8369043e293a360c80b101a324c360909e97cf2f6c1f683ef19260b7e680880882970b7c0a54089807a1dac8158c53000e05ec0444bdb901620343c08d00977719a45dd4bc58882111c16282fc831330c42958188977719ac01647a39ebe225a3d0c7a10f4600b25dcc5c90b01119e41d846717dd245e389891695070c247d78e6494f70c241808b2b07b62be2291c7390e7e148c2844a738a5616d2531c0d502f616ca529d05d0c823c5a521c6a11715044665c8c6f022128ce6eb880a944f2bb45b58bf91565285620c84170059284e5c08b0f173e2e941808fe6819f033c03d49f78602480a4f9c27d0755274e27880d7210a12142da49cb8d463a524e1c415082600324d3d02f2121267e06c863b0b65265e1558210932b3ae44fc49939c6a43524c8c5150c1e330a4c7c1a11ff5103e20783a4931b103c016478d80ce01941f280d321821e324c5c06b0c8e0bcc913407d961e0db455d407b80f601f24a5c899036501fe1c18e5d210a252a03ec07f00fa00b24c4c04d04ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38864258dec9c131fec97e8df70e8228fc6f88e01193e00b420a8db9209a37645488dd5001615343fe90e31c3e38241818e209c0345743d3857b0e321f4a6f8c7fb25fa002c2a68df70ffa438c51f874105f23804209915d258e15e43288685247237c44078e090b1a15dc4138dc89c031d0451f87fb25fa37dc17c8c9f15223754005854d0ffa438c01681bd082a11141ac8577060238042bd8de305d63882700ca911baa1fec51f82f925fa37dc3a08c9f005a06f420a84450aee0c041ac800b0a9a1ff48718e011c412a463fd92fd1bee28fc3a08a91186e0be47138413082a38d664f802c9c4f0be46729231037a15e48ae914d00592a463fd85770ff64bf4119904d1bb237dc3fe90e3147e1d045488e270612382420890b3172608cc78d8be10af61e3c719d15d1b71389e119904d0ff63764005854d21c638866f88d038b1a2f22548c7fb25fa002c2a687fd21c62a4468188eb0b1a37c2681c233209a1fec6ec8d8695231fec97e8233209a37643ff83091c120f4420883a50dba37c45488ded2396310a548c7fb25fa37dc1848e09082237c411983d1074a1b74645874b173a2a445268dd90016340c19c8ea901024a7c6dc878f006d325e1808c97176d387e0de87c90af2253a70bc49d01ea1612704cb250e962c8268fcd1f0d190bae84182ea9c0721e449485149c031b9475e904c848f0c2c1234ddda10a10b42b64dd99bba376461b4df7a3c2207c3a58b8a9beb173c7d24df196e21d2c5b64ded96c21d2c5ae4de3969e1d2c5a54ddd95ba37662bb836b25f937568ce8aee9b932ae43a58ab49b8f4214220843f03860bdc0354db99776206a6bcc30906d603e269ec1bd18e931a6809915d17752ece17a901093bf071440745b9a05e16e2477cd8b20ea40aa3d6cd3d11b5199658b85371635166e3f286d506a514d60f7859b1f05134e2bd8da2858f2ca457d82c70ca2134c3328b231636002c58e858d0f5a2c9c6058b210dce104c59287430d3615944778aa7038a14d45d98ae105da277a477cb1d0b1a2c8459186e7164a1e4434d88ef094e35e2163c4d318162c843328b231636002c58e858d0f5a2c9c3738413164a1d0c34d881b15f60b1c5d98aa722a60db447787ed1b0a14fa5d9c565038a14d42228ae10712277e6c18ac48ccb134c5dd8afb0cca2ca458d8b2516461eb459387910a66302c590874300162c742c688ef154e277c2e785cb162e3c0458c49df838a302c59090130d2215bc301863918d123be58e858d16422c8c3738b250f22277c536836d0fda266c4d089991952307c67c830d17d63a84424865f18391eb64778b288ccb2c8c5dd89c310362ca447787ac89a72ca458a8b2509a62c6c6e38b291a522b845d986649b471c4c6e146659a523bcc0058b1d0b1a2c8c10c899b253e40a459044d396522c546dc8f3b114e19941f881771b463d0c2e584d29b8f20ac59346658cca2ca26dccb290cca2c54570837316322c5c0058b1d164a159459186a10dea36f44ff496592ca31ec64a45659b4a1594495c00b12553696595800b145515964ea85649b472c9c4158b148acb002c5158b2b09262c9c58a882b1651124e3cf80950c7e340492584928aaf11d4704856480eb0be42bd871311aa1f6c3b287750efa3224648927d0386155c755844305a601d2614cc2b14ad23be6948ef315f62b840058b1d18fa302c58c8b2118522a9c6d1907911dd368e4ea8b2491df07142c383610d3603e447782c3158a02cc58b8389215d30a60058b1d18fa2c642c38c0b16422bec6948ae106c23bcc06089d521c624ac47744d380162c74553841d21e219945708afb09a62c6479d88a707e205dc7a18b1b22a617242c68b17129a2c8a269c41d0cca43c47798afb15c22a9c1bf800b163a161c5918b1b22a6253458b857b205236745908421253e30a42694d25860e02ec192459b8fbe1f8c3f3859a989704f42c2c309107e20ec43690c30b0903362e585b31dae03324acc6991a49088e9068222907b007c41e43c38b2e0f0a338c7e51f7d054600f81508c571a8431545dd8dce4a8a1e7c6391db1055e3738c4a81a3002c73b407b81a201ea0a3c14700f505360a6807a8193032403d40cd819a01ea065c0cb00f502b6056807a8137026c03d4015802a055a009c01302ad03fe00980fe82b312cc599412384322e9206dc6f715b100663b58763175a2ebc5d186ef00162e1454e8a59141a37443a08b770b1a036c55f83cf083e070c589836d01da05645b387ed133626844cc8c6f197a261c67c8d3f1b2a06b43288b550246221401b8add0bba1c4420f8bad0dde156c2b787bd00320b5c63a8d59075e2edc57c415981da0db43b1876b00162e142c68bad0dde37443b681590ca236cc2e041598c7603b420f81c30d221a4c2e4855b16aa3c544a68add02b21f52091c78f0f2a206c1fc81228bbb1a4c3018f7502f243047ac43cf8ed61d8c86a415981b244fa06dc76b0ec643543b58b7700162e145d18baf0ec637443b6841f02b2036c2e585cf16262d9c5d68ba30dde0f3c33887ec879f2ddc5d18b55094216343778a9d14b228344cd89a1133231bc60f8cf90fde45e43518461251e17742cf40db81c610740e08bad0dde2a7452c8a0d0d560f3c682894916ce2b744ac812906b20e143f68b1315f2266407a821f060200dc5ee834f1bee) (q (ReplayFast.packedGroup 6 0x79c4298ed30ebb2e9c174c361161909ce06382e9082a104c0168bbb193e15cc3d282f7086a1f443498695205e1c343678273220a0e7e22b855885d3031c3fd82e9258e46ec40d87a5073e169e36786c9037a1a3c00587c70f8a34f434986950b4e1eda174c0c70cd22eec3d3915d05e215ec33e86810d0a11143e983590dca1b3c063800b08be282c39b8ba716fe2dc45ce8b4f0b1a3f443f640c78016232c65e87f307760c0c06388b70eba2e3c5c38a8d138e0ba45c5879f0e6e1ce412e839907f228448dd42e9997a0eec181875d171e0ba45688377188a07a474887fb13ea290400588650d5a323c3f98c25100a1d4439188eb0b1a19b2612c9f514821ab446583030c26185443088bf10b22e224e3c75d05d22b4465e8b8f06ee311474880c7170e27d4520800b10ca1fec45b86ad1196323c3f983bb06061d043b18785100a39040ae861310c222fc42c884285d31d745c780c7170e27d4520800b10ca1fec87488b70d5a232c65e8c8f0fe60eec181870f05f20ba41fc84150826476c66d84f51f0a04ec09e83610a66379462287410ec607444028e4115361612174c7fb21d222dc17c80c70eba2e1c3878cbd171e2a3400588650d5a25dc4658c8f0fe60eec18183151dae0c8c05989c70e821d8c3bb88051c82134430182e915360e2455984f51ef6309440d87d91c5231b42be4c2593ea29043c787a50f4e2e247c2862b255605fc1338584938f0be43878ff11bca271c3d38f8516b604846124ed785f21c3c1ac8379088a2acc0df8bf0951b0eec3fd81e710a60d8427a475d801621943fd90e9116e031c64787f307760c5440f8609173220143a0875d151a2e9c769c79f0e722704767c70f1fe12a360058865103e0c0c540475d8016219440f83030eba2e9c540cba116ea285e2c688588ebb323c1dd87f30016219430488050e82031c40f8b990ff643a445b875d0f3e46ec39b8a118a9e282c36749c78e1e0be43658de50fb6122c244857c8e47232c54d8723142122fe2f08e9d03a2406a063c00b018e21965c1881f16f11fae1fc875f9dea476a063c8b70d56239c64787f30776031c40f8609100a1d0451f879f0e6e139c81f8fd516e91d76465879f0e6e002c1fc92f123b6140c27c825d0aa1031e3fd8cbd19720eec5c7875d018e07dc42987eb1872210a063cc8f07761fcc3ae88050c2618544fa8a4100161ab44bb830310c2031c720869b11d6177c74e82670e59031e4fa8c8f07761fcc3ae88050c261854356886110fe219445f8d550c1e2e3c52087fb119632f4181871d09ea0d84622832303de031c74e8f7b138d1d763fd90e9116e32f45c78a1715a20be44fa8a410d561ab446587f307760c0c3a08a3f0ebe1d743cf8ff10fae13d43898eef06c22e2439d8c45139609740f78a119d060e724e3cfcd11d525f622182fd1fd60214040837a8d5b2a644e38a8100aa0144037807100a601b435690430fe60c0c508897d11d5284634c8a8c938f17642fd46ad8bf61ab44bec58d14f91ab63568a7900e201bc036805500a2014c65e87f307760c0c475881f103a2a1454a8761188a0c8c0f380b308a225f43b1925d0d422a324bec6c90dca1fb462f92348ec30d8453446ad991e1fcc1dd83031d9e201454c881d0bf6161c356858711d62844038806f00da01544e3805100a631bc62c89cb04321a9476a8761107e25f2767c60f0bf5114624485c90b69113e22784508a2f146428b88049d9b01a4032864c9d8f3ff42cf4ec588ba02c2760d0c307313aee34f830f10f134863b58c530a163be440486270e223482226c84510c2224c41f844d1c893ae600b85509d5f0aa40bb806a9d5328cc5fb4ea395762cf4587885f16e53a6e5bf860f16c13a562ba848709c93a1e49e80851415289e5138b5a9937035c64d4e778d9e120c03d4e71837a253a0cdc19b002539ae1ae91db234630322a8c7390e7a15442844e6981d6039c5e74e57920a11d22e3c4970b8d2a5e7898a97126d27ae68b8f75054e27aa0c7c0eb031d39561dd8bb69ca31bdc10c8d869c970f9c43e8332990b0e040208c8499370cdc1068c9b0669031e06380012479392632e865f10d938ee2508e5a9947328c71bcd1707da38da651cca3192603641f78ee89947392471d8ca29c9316dc71dc48b243138de68b820d0672345c1068643192616b4367485198423032030c3b111ae238c42883230306018421447958f2a49d2713c06b205e1a3429285ae9c4318e40a74e098b1a3ffa6fbc1bd00590b6616c84289be32bc45be8ded96be338455b4c77861230d23a5c46f0e9642dc63b8a569bc72ac40608b589bab1b9487b45bd843e16f43714dc9843e341a548c58d0cbe03ac2e042bd8dbe0af436c4a3f8a9a47ac3fd882125f91ffe17c85768ffb40bc76c45778af640422a6d0e3147e1fec3fe92fd1bee002c2a68a911baa37c46ec904d1c120bdc1788bbb0ffe372461b8ded13fe0c042bb4c37a05e3d6a3ffc7ff1bc61fec97e8e0905ae37c48268dd9186e2a446ea80410fda268445a8245048607d45c9821f0aed1ffe3fd92fd1bee28fc70482f117760bdc6f8904d15223754005854d0ffe15ec9048dc91c421a348178fe11bd938865dc85c91c4138263fd92fd1be241345488dd51bee1ffc51f8741193e38045dd802d037a382434a87db0e322ee468685c91b92) (ReplayFast.packedGroup 6 0x23ac34c8b9916220d7c55e826b07f2104c97891db17761ea412e87eb0e7e1d043b688050c063d5a135c359062a07142228441218a0a941fa817b04d62eec6dc86930d221ea42e7857e84d70bb4588835d15b5074e1818159001609cc0ac8ba1197a3114005815917062dd42c687f3060623ac0e98b11174e028c5d58a0914aa1ab447388cb191e0eec4e584cd100a0a543ad826b1d060e6c47685e8899b05640058b8316ea16343f9830311d61a645cc8b11197a0eec19180b3188a079c06383930c06251c2288b53099a021420987ab0b6e1f0450589b7157a01344e2873f023a1afc46082c104aa2b6a266c15916ea0eec3f9800b1706163418188eb0d322e6465e8c45018e0c8c059894708a22d4c25080a317561bc430189cb03a62c445048a550d5a232c5dd8f5b157a16dc7bd80ed1182117c41d8f21106e157c1458ec082b3031c051800b0d5a239c4658cbd191e1fcc1dd830302b217847458c45064602cc3918bbb099a20745288b81161e2e7c5b989cb0b1a23ac0e98699172e13a43d4881b07f21fac8ed8cdb0e820a2c45d8e8289d32e042c68a5103ce1fcc01681bd117e20143a082950d9e09ac505873d04ba0e641ce90c31d06197427485e6917f180c30786930d222d8c2e48f410b6d1336051815909991c8e05181590ff640642098085197a0eec18187f3018e028c2f08323188a002c35687ab110a194439180b311ce323c63787fb103a15745288b8116e6163447581d30d322e5c3e08b630c1e3b542cf88050a2e0a5441e47c1838a172c33385b5040626da391ccbd07760c0c19180b30146031c00587f30ff61c8c40e855d17022c3c5b991bf01da1634413894d0d322d442288b968e47207455d45e186c2149640e8b0e82b3028c40e92630016028c1dd8c8f103a2e0450286ad119632f43f987fb060631141918159100a184c30a852510c20a2c1ce85e110b21572292c0a300162e043078b630c06281452880b306062a6c06388cb0fe61fec45f88eb0d521a6c41f8b97016a114455d81c50b96264c79f85250b61056605183bb103a2814528800b17020c0c35687f30ea2056447585bf8b1a2dca2d3c2c9177505663f986a90ea61c8a051c00b02b2028c612858d138e312a0dbca8d14a9028e0db8159191e0eec3f980a30e82201430180c700161fec18183150726169c5dd87a708260bc42df87d918da0d643e08b8319a316345ba4c6d887e431426847c18dca1f8c3a08cbd19720c8c05985b708be1afc35b8b6d1a062dea2d3c1b702b2323c1dd87f301461d044028603018e002c4658cbd06060e4c963875f10360fe420a8cdb0bc2169c5c1475fa58e1e946fb86fe836f16040acc7f30606028c4758c8f07761d04402800b0ff6056444d86a10d323a6c3b18b5d0c1e2dea0acc7f30606028c0db88eb10420e4c0638c8f07761d0440281590c0632f43af87c1258e206c20a85a68f831fec18a86511776104c2df82f10fb21b943e086970886080c16485cb0b924314035835913de1fb44cc8cf90b6e1afc50bc92524521f1634c8b6c8f833f2c0e1878521c516fe5dd84130a521f3434086850b7d1d7e59c86a10d32054c3b18b368b7f080c03589ef0b65169e01685730d1a172c3498ed90836465493e843506461e143ec80b30b6e3ca42968cd0836f0c0c3f9800b174209cc5d388eb0ec61a645cc41598c06002c3cf87a50f4e1f045dd802d0d2606dc3c28ca88147002c181815904e616fc3d287a7005a056400583031042028c20a875e8147028c2df87a50f4e00b40ac871d018e002c65e83bb0ff60c0c18a839310b232a42e281bd086e079c4298359088a0be473344378f4e2eec3d285a70059028e41085bf02b2002c6258a17018e1e943d3802d037a2eec0bf800b0d5a32f464787f307760c0c66183611ee616043c7871d06c20c8c05980a30f8a172c5dc84370b1a2d1c55886f522c510de51c89ed0b021f8c2e58bb9155e2d1437a8ec31342307c36c8dfb24be10da3e2c6950b661f1430186c9147e2012625cc250b1a2cc25e7ca5514122f3a612cb8310422cca546c8211459285e5b7858d16f9271e4108b748b7f05640638cbd07760c0c18a89c70b7e2dd45b78ead10b20c8c54685808b7f002c18185bf1742285c5c145bf818e002c65e83bb060616fc2c6858119862df41b08323151b02cc5408bbb22ba19f434085b29503206c4e18c9f0ae60bdc21a8833a05e1a4a2dfc7f3060620cc38e800b0d5a232c65e83bb10b223ac35490e3161627f45248361188a0c8c0f386c90dca1c345a687ed133233e42df865110360fe466d8b7d0cbe197462545bf8b7e3b8c70b85c0938f002c3ae88210ebf2ccc598858d10b22ce23aec00b04e72a045c14159818e0eec181827302a61e7c0ac8b3f11962c441fd875e82b31e7c3f988cb0e6e139c00588e70ff620845998b310b1a1ce412e839907f2206c6dc86510cd20b042f38a0b2222180c2d7815882a7054c5d3427380161ab44658cbd191e1fcc1dd8303072609cc4e38a3f16fe29345008b950eba201462286130c2a07dc43088bf1951271e063800b11ce232c65e87f307760c0c18a879f0e6e139c3f591bb1b72271c328866922ba0bc41ac8a0b0cfa1a0470083230b5e0e242c08de31be223ac2f386990c1e2d724e3c79f237636e47e582c884e732f41dd831504e6))) (q (ReplayFast.packedGroup 6 0x2c1c4148b0f18fa06bc74b8c0119e11ece2e787b2899b13341b589d30b3213341b589b7160e28644148b0e9433176427884cd06d626dc1c284f51a1633c406981af00d52786547851493a713341b583e709ea26de266836b0b9e1ecc589838511d9169e0e285a691db071440e8b0f0b4f169c9044447888e0a9c5e2473b8e82139c39d47b3838a00141c289b71c9513360028726897f07146fa43818b9a274a0dbc3dd1e7502262e588a70c723cec43985af14c639341f8403598ae434c74b401b9492006c51c402f83ce26b200dc00b147a163479c802f14aa1ba452286ef14a2002c51e86f7143a00d452c801b0ec629343bb858d126e08640448a2106022892044c20b1f5a0e0c0db401b806a296401786e9148a1bdc50e86f514621bbc528800b147a022400d8ccd1469006e00d860f126e31bc64a845f0d96082c51088211a9a028c5168a1914523fc417c841100aa1e940908d68806b00bc3748a450dea28c4377902914a100ce76f82091a2d00be52a800b147a1634044802f146a006c70c89370d421a646378a4d148a00cc2858a58806720743078a511b6a3252017c02f1482207c414882d14b2294463e8a2c805f002c51e858d006600bc52c89e70c7200d45288d2918fa1dd479e8095144a2ed45168a291256438c6834035805e296431c8f3b001628f42c68035105628b46e78cab07ae29345108a2912564bda018ccdf1e8500be0058a3d0b1a20740db8a51005e28c403684cd143a28641c088ec805f2074528800b147a1634044802f006200d46ca8e1912761a8434c8915149a29146da84be899b07142e592090af613345dd8c69205e104c101408994aa0224510800b147a16343728033005e00c401a8f391f7223b449d869906ee245460f8a45143a1b84387871114a228c43d984c08113002c51e858d0dca00cc01880351f7223b43508699149a29140448a59103a29443878a1d06d62892476c7ed1b0a3ce245dc565111728ac3fc8b8491132fcc57647f38dca1b1c5d847eb84fa09d40a6814309fa01aa3b0c73718623022048c765101630243b2879f011f30c439b40478e263fc200ec051003a3c8c023405180a22a62045c00b183218fc4c540719e761c8c604406f8c6e3db2036c7130af6370c5dd88d50ffe0be43d2802d037a34f47ba869280ab0be4048405181160142029c70f1ab101460478a7514fa01b4037805300e2014402a87eb18b1023e0478a7c8bf701241c481c512923fec0d0819f186e0bcc09040758ffe01d4274c77b1811023e5368a690ec201c4037806d00aa014402985fb0b1a023c538882d117620844158a8514ca2a7454a8493076240a492e87f321c64a6447c408f94da17ec3fc858d001601b4037805300e2014402a8c5914d20c240478a6111da2a5417c87131112222c688865113c2270c963881b150a00b43ff8d3d037a1d7c29784e90f6d23b6036806f00a601c4028805518b229a453683090ec2207441488ed153a2a1482189d5253e32a44cd488b8bf61fe42c68a690612023c530807100de01b402a805100a60be43898d111386222454e881f150a23544ef879f14ba49743508826911329a40478a6100e201bc036805500a2014c622902914ca410c737908c8117022c444841114e12226416882110563372048c3891ad5022e036806f00a601c4028805518b2222c0458a95103a20ac54e888f14e1022e53e85fb0116255c4448a9d1e7a3c5c5428603012122260478a611042207c5388a8511aa1ffc046c81318661d7a045c58d0ec224b44448cad01164a7c52e8a89011a40a453c8a9c9117222c5428c6111162a1440f888f1539222e66d8a71055e2a7453a808f14c201c4037806d00aa0144029881d152a277c62c8a5d14fa1bd4045888b2469336e410882b19b534ae388902699bb2a1466dca9d1e7a2a5265bc14700d529e60478a610d6a1c4453c86c70c1e34b241bcc3120b902360478a6111da2a543ba8a9d103e208454289df14e1022e53487610116023441b4cb18b96199c06a89a698db0e247b242af87ae0abc619880c98c320b45384091811a02444f086788fd71d8437a84a10fd5312e4cd929e93c3194c2fd47618ec229c44f0882d15091d864f08a850ec220a454a476198961d845324c5b9a564762625c9e1150a023c5308c45103e2a72622c3e7196e338a4f0c359011e2984534836106da0d9c5328a5d14e207144f08c2f85f22a4e4ef87c1210a2a362bc82c9082a2eec01686930a5e45324f0c08f14c22a54005881d11da2a741f389d51b3632ac0d78a331315271e3878cc8938b035c54982070ccd26de6178fa4811f2a64036806f00a601c4028805518b21bdc047808b14d20dac10f8c5b048511ee23d85ae932718e43ba90a091db20744158829153a29c46058a84917f1c0c3f648bb90422a74416882b150a34a454a483781da043a3f9c08f011a0fec21447eb8116024463084c08f830e14912475d870633723adc2f300d51c8e2e48cb08d7f01ac8178cae8d5b183c3aa8ef68bc318e44f0455f8f0a1de48e044e98ffe3dd4266c5c91f4909ce2e591888253049409485cf009d09ae0e2922503a715cc6f287d91c523dd437f40c7862a399c1b08b0715fa277c8ca40a38ff6028c88180a302b2002c5c180c71196323c3f983bb0ff60c0c1c981d316ea16343ae8ba71742) (q (ReplayFast.packedGroup 6 0x202c3a087730172072420888bb16522e9c5d58ba10f221a840058b830fea180c5048c6116ea163443b889512f625146b641c9882222ec5d089c308262e9c5d586a100162e0c3fa8c0b1e762eec5cc8bb116ca3e342c38b53121a21dc2b7849712f6381c273916a81732e9c5d58ba10f221a840058b830fea1d0450481c91a02302c79d828704062e645d88b65098e2dd444781c5058e2af458880b90cbe359a0e4c4ab174e2eac5d087910d42002c5c18b8f03922bdc1c28383157a2c4456d86f317c225c444f811b16e90726255800b17062e9c3fa86030a5e2eac0e48b991926190c5b2858717421a8458883011ac638620e4cba717562e843c886a10e821aac3738dd70f0e0a9c1018b1112fa07241c48adb056e321a4bed2db1d56206a3b9c80d0c06202c3a08dcf18a630445cc815d02de1dcc57b8bb112fa10441d3497d97421a640058b8316ca161c59487f919b625f270ccd4b15b60e2455e497d92ba24a476a885a8ee72034608817902de322c45d8b1113ba05d46298b9913aa373c5b2880b0ee614bc504833516ea45145d0835912fa318434c83f914e1385e56d8b11157a2dd4700c0fb16a522be81591ef0f3e1d94405817b1c7e21b62908d18845321b44578228980f1f9c3f08c3f19f2301a6fbd0f721cd37d6345887c9b6b47ec245807e9b4b0da46064da18bd235ee473893692970434087886902c2252a276c26504c613b2484cab10ca62aca2a9c0571211068e0d1855291ff23fc279485190a22ef26b6ca3925550ff61fe84ec9ad719048f98d1680671c443218c93006523d61c388f49aab01ec2d9433d867a2dca226c3bd089923fe47f8a489aa7035c8c04cf1891633c2699c87f10c134b641f8bcc871703641c5806a8e4b1c941ce4d1d9fb21b3a4d3c06900ce269a685cd6d0d9d34263868ede99f7202440586411811035606a817c978709941338bc281e303c4526453b8a76381a678c7770d951d760ff875c85d32e9c1748af299bb085451892570135336e45d8878995b1d4c3a88a4098c32e3c62ccb750ca6002c5c1460b8bde17ac536860b10c1309e7338adb248e2c42447c411111d19c66fd8a6519810afe3f2899917ba0dac01b8671057e21b260ec99919f2268460f8c07a51e170a485ccef04161e1484f890b0d2529ce34c8ffe87e73fdc8f680d714e60fca600c83f10d92fce5be8d45168d246e48d8b6e91b3210444947c591b22d7a3c0d0a90c82345c604878110150b963e28b6e84830904121828d05c924065268a4081f71be407d416593e205945bd48c190d229020e7c90109422fcc46081cf0d422ae25f9c4a115422b5c07686a10f4503ee250821f01da0da46ad8fb9127e1f9407d4befa05e2fa6159806a979f02d441f405180a22f3a226c0511ce5006e00d805108992f3600d80511c912f0e00d80511cd11e5600d80510f29161600d80510b0913b6028801b09d9029e00d8051014d20f600d80511079174600d80510ba10c6e028831a8223006c028811088cf014400d846683db014400d81ec806f006c02880368fdf014400d87ee82a3006c0288150976b006c0288fc6801f006c028800e89b3014426c4a9d80a2426a54cc01b00a239fa11cc01b00a208e22d4c0510b512a5602890ce89ff014427f4a8f80362f0a545c0511515088e02882229513006c73c4933803624ca0b2c05102c92a16028801b24d5216e028801b10b502e6028801b01710b9600d82e494fb014400d91b28817014400d840a94f3014400d90c294eb006c0288e8294e3014400d8da094db006c74e49d1803601444e8429180a2006c1484671803619c2534c05100363e52532c0511aa5298600d8051180d297600d8ec88c4301443104a598036014476548418036210241dc01b10752956028801b1d11294600d80511d1d20fe00d883e949b006c5f44a49803601445e6486d80360144436486980a2006c434484780360144423486380360144431407380360144039484580a2211202bc05100ad21860288860948b01445f74a4180a2355251ec0511a3928e600d80511a6528d60288c269463014460e4a2d80d24912514c4a119f5289637c8ce694430f442074a1da5f63a645694a139f9e148475c44338b9e10ca481c90317410bbe028801b09420bbc509490396522cfc56d90c7162104ce5c48133174123b61ee8f9f17ed22ee8cf8b2891171cfc2a785228f67002c1f38ea88b4f222c6d244cd8dee2e7a254c90304210e061c28e4a84bf002c1c0803507ce1ecc12f44478436089c56a429b80160e141e88c8b0822056c71181b9002a004c065833481b70b0414d4035801613344768381098e00141c280db006a07142e785a702b622ec924830911d6111c84283e30aea404c60c86691eea148433b84451fd61cdc80c86a10ab9111e0058bc510fa111c2208ecd21b62eec348415b87a235ea01ac381000a0e1425a8d77006a286450e91e10e0634244218051003628648f087031342307c34c821f0dbe12942548a2312e60f44208815b074928664e98adc806b43540028385006a286206dc4cd000a0e144cd8a1901b6287686a80358e1a00d206dc385000a13344cd85a70fda157437780da943328642d3897f8fda25fc56c88bf172d28668f087ed117e41244e9c81f15a126de00b903c91db0e144db8b1311da13d24dbc3e70f66) (ReplayFast.packedGroup 6 0x110c274800b16fa08bc2a684431eea17943d38b6f0b1a4b1c328844506b2080c3a08ba11746188c19581e5196a2fec58589ef07ca103c5918af10cce028c49b8be48c472e8c222835908863dd43c289ef07aa0f945918af10146266c3f686e50fb2377c3408b4d0b661c2c6f889df15a917965dd86ff1b71153617887c31b71103e6c388e7191e2df45d187f116be226c6218f69100a02cc09883af02f907965ce8ba3045e002c5c98fbb0656079455b81c5040601ac2bc8f6d1832172c5a68b5f11361d2a0f2cba1045e19cc0f2800b16fa2c2c5b7858d1b6634fa195cb9317424134380806d169908be5d0800b16fa10442098415045e2c8c0168b0b038a070c21a87f90f4a15cc1848ab7229a1f641b68785196a1b948718ba1001638d45be42838146361a117c41116462c2c1848413082a00b42b987a500162df43fc8bbb07f22e843498695048a08bc817863b0b963d9c3c28cb5156e2dbc871836d1c1109162098415005a10b47ba914c845f104c20a802d0f4a15cc5dd869308d62e8c2088b231742002c1178ad519c60be49138af1232a37c2117c00b08261054016857317761a4c3d2846b0d2a2c2c2088ba1045e14bc1b58b2306120fe45d1864d0bca05e45788335070a10c473a87d911c61b94441422f97422c2c1b58b5f08261054016857317761a5434987a508222c8c0058b7d0fae1f44876842d0dca1a1c3f68ba31336179463789e115e1079632892c71712002c6dc91bb0f4a2e7401681bd03ca3a6c70f8cff0d261a546198ecd045e0914645829b07a2288406e90011ba5091656a8b8918662c2c20e800b16fa2e8c3f88ba115e2031c18080f9172610dc0f389c1081e0ebc83083211cde32f43728d86845f1ffc4ef85d483cb2e2432892c71b721e9401681bd083a2e8c5d0800b164615340f28c75088a0d641178579210a1edc57886910bca37c47248ad4845f002c67f8b23258e36e43d2802d037a46ec5ce8b7d17461fc45d086931eea1edc862838306562b5421b822e83cb002c67f8b231b721e9401681bd0ca246ec5ce8b7d17461fc45d082d705f20bdc3e387c30f922b54141869303ca11043db8e6f045f2e4c6bc8b0a83cb36e43d2802d037a194434a869315aa002c44d8cff16be46ec5ce8b7d17461fc45d089fd06b217945788385161608bc55b8d7906122e4c21b86c71cde07940f3845f00d644242cf816f0d521a9c494892f034a2f7445a80e3048a0aec5a6847d16de026c69645e5862a028c6f8899b0b9e35fc5a6454d971236e43d2802d037a19442a6844305ee1f24419454d971236e43d2802d037a05fc0058b7d0ca215347ad8693156e15e45b790850cba188c578454d875e19448dd8b9d0f1e2e8c0058b7d0c0640bc7ba83e305522bc421b83030a9a438c2f24e9b882236e43d2802d037a387c349902f0c6e3a6617b894e8c47002c5be858d17122e841bc8e991746028c44388db126e266c3f68e9b169a188c036904c9d370de43f68b0b072a03b46ad8405097712ec4a54e999742002c5be83cf117a18e479e8b4d189e24ac6de82eb21c638d66818b6e999b0c0415d46cd8af617248ae8bbb0ffa1a5417b81bd1c69188e66688430c46122481786cd199a1c342ae46239d3a188c666ce99199a1c345cf8e9b0c72436274dc70d1d363a7647b8b889d3720a45cf42098e1a12242e4857b1d221394104804a9d333a645cf90d918d6157274cc77908b6210c748c5c9205e3b72747c5c9204d3a2e0698bf09d1313ac30685e69c570e24715446ba5423402227cc6f0fc643cc2cf85a1089e11ac71486a90d4a2e72741c2f9244d386e38782f91c363fc273fcaf301822ae2420c7391fae1f5a279c137018a2104440435d89e63912148c35d0602092c34c867b03ea23ac43b87e910f2442425388b3126e25ac60b88d7125211c42f98d2525820a4204fc09f02be04fa73ec605225d39e65ff88790e521cac18784ef09d6098c4804e73829a0e9a738c4710c1a3252236ca8f08d91eb618087ad1819116622c86c69cdf1ddc8c5433d867a2e32726ca4d114538a605d80c3120128664348cac8b7b1fec3288c61116e19b4874881f00162de47c38e291212194427a800b16f216349638843143216f41b0836b15da1c9c01a805305f22d2473e8e4909421a6401687a5103610444b983091822290e3d1896b068a32fa2dec651258e286442184f500162de432e865f0b1a27d43f689a1183e39348dd8a430b7a2e2c60e830d061639a692f8a649c9b0fe4208880f061225ca724c4150241286642186f71c9228644e1802d05f20482724c8430dca131437b8d1105f22862407c99b1332272c5ee8a948b7b194427a92c71036290c421878f0f4a23ac01688db12d606e44078a1906d616f2714c58d103e3e3c3fd84f5020227d41b68e2906120c044b98aed191610441e88de91036210c671878f1432390637b80370fd938a6076836d1c52290c1fc8c1511c2238c44f89a50b861fb43688b88948746ec52188429c5303b41b688eb0f46236c4cd83530fda1b4c4214be9967a0d9c587446d88da29020bbc63902ee0ab45f44e238e1a130a70cc643191135b666290e8982316347c788ea8dcf350c373897d97f636e23b9c7d70ae615e4738802c8dcf28ac3f8841118490ade3b1870f0e6e15143e841c9810a020408940b9901a)))) (q (q (ReplayFast.packedGroup 6 0x1fe4225c6991a05109e2e48b11056e0e741d6c82115f90e760268aff154a2b0c5888dcf16262c2c37a839d113e268c76187ed15be0d6440e8e5d161e1e7c17c80390c9d0e766e78b1316222bfc58586f50016330c5818aa5160a24945488c4d0ca20e7476187ed15be0d6440e8e5d161e1e7c65a8a80873b22146e78b131616128458886f50bea2b0c4cd89a1183e2ff41ce8db516121a6465f82bd04510e76588899b15be028c57d8e9b0a490ade588839d1612109c3cf87630e72359457f870b16162c0c25083ad154a175c0208d931342266448a8cf909820adc2ad8651150242e21d6cb03073a2c2421382330ec62c2c5888d6515fe1c2c0058b050b962c1c29b889f13460eb2213c39d16122c4458784270ed60ffa213cb0f1622109c4f383fe884f2c3c7928b10873b2c441ce8b0f084e373c4158afc884f0e74587842596220ffe40e8b12873b08cc588839d0b9a172472c88bf133632f41fe8c7d20d20f7c57e8adf141e2bea1fec4f516210e760058cc316221c0c119839d154a172c2d283ad133233e48ea43ad96221fb427a8e671b360fda1cecaff16061ebc588870300162c140808d930bae26844cc8673122a307c67c8a91056e1974585869909420af400742b78016330c8ea429990762974132c4630d6d08860128265053200941108ba717424bc43d48265082222ec5888b2908260fe40488baf073a1a645cc82b70ec62b6c39c873704ba24f42a28e6b21da0ccc57b439d80162ebc7308b83004a4bc41108ba716ea163463087a904ca104459488bb16220fe401d87f90fd2225c44a88c3114226c41cc85e7100a097439d403b9cc22e0c5ba858d18c21fe40128b8f14120efc1dd83bd11d6225c57b893718f6228408d85e70bd22af409e84f116ca00ec85b80c50a2234ca110c00b170600942088b290ff222ec978853307f22e3c504839d0f5e2dd4630858d06ca088463e8baf1cc20eb44a2897914aa243c51c85e70bd20ef4400872b09d604ec52088690f322e821d6c00b170616342088b290ff222ec44a422180162e0c5ba858d004a31842088b290ff222ec58892f10a660fe45c78a0916ca0eb447587e9112e22544af9109126e228452a844b0b8217cc744890f147203cc1fe887b110221a4526884504420a4c0ee43fd804a2c445ba800b17061634630841111762ca43fc88eb126e17040798b8f112e22844878c7b00760fe450483ad112a29546b3841d07fa03144df83bb10610ff61d68b6517062dd42c68c610ff22e3c50488eb112e22546b3893718f6228452a85c100763a2448780f3108a0edc062439d84ca009414cc0b921a909961328299174e0d963508ba085330994012842d25e21ea45d082990d3243545cc876306c90996012842d075e002c5c1841116521fe49788265174e1ea45ba858d05322ebc86a8e6106ca1d044028cdb13550d963eb87370ae23bba14ccc0900b224d2132c3af00162e0c012841116521fe445d92f10a660fe45c78a0916ea31842c6829921aa30241f3850f15ee34c43f488a11186243c67a83990276098c13288c08533002c5c18b750b1a0094630842d082222ec59492f10f4a0a64604877b0ad90a661d78b830ff20fe45048baf1cc2225452a4025971e2cfc87491ef01d235b41d78a5316520a944048c4f012a1d046448cdf1e0e2e9c0b9906900162e0c81f8b9915ee2e840318adb06061fe45048b750b1a34c444a889f004a29541ff8298804b16346a28b530ff222544bc862b0fd2230c504824b004a038c5238abd17860e742f1872c85332e6457b87f91a62228418188950fd2282452a8a3907fa10940fb8298854b41a45298b291b9a190c70c8d17054a0a7c1548ba106ca2e9c35084d7084d0ff657b83030ff2282469888951142295448783fd0bcd135e2a49286884f2cfc58883fb20d232045d08af70606002c5c187f9084e1e3c26b8b5323b21b94311c6b316e9135e6848c811622002c5c187f915ee2cfc5cc84d715b6245c10a8cd11a0d135e646929a884f1f4c3eb857d0e1a135c3898b990f5a2b6a1b2c79f12cd03a68f780e918c2002c1d68b8321d22cfc5c78f1716220d9457b8c810602109c5d385e58eca1e7c40588371f91109e5d08b7516ca161c4178a090fea1a842748a711d62257c4aa84270802100c4a284a1094e19e44348e89242d0d9600590e9115e0b3a074cb29167e2c441fd88bb00162e0c3fc8b650b0e47bc8748b8f141240fc5d080e919022bdc1d88b7514e21a8434c86a5174e2e64545876b20ca394a167c3dd17ee23b484f816f03c20b3a074cb11115e2e9c5d086a116ca002c5c185870fea3fbc8358b8f167e282459488bb1206336c1fd87e9112a24a44618365075e202c3ba80e917310d962c387f507360e6452a8137027604f4131826504ce195452c40e9971e2d946098b530fea161c350889512f213a449b88db07f61d04644862b02f205d42f28abd06ca167c2d08a8303060ca423480b7044a03a402845e5870e3814071802516e913a65b285870431132e402800b128d0ca61138401069d0a8e3fd8e430f3e1b9a0f8c1f110c106561bc80c1185a0a8c1948305149a0f2c52040398ae615e4918908519c606540e180990071103e20a91ba865732d43d087d11ece132c03584f90ab1080e5888abd16522d945c18af706be33820f2c22f0a9a) (q (ReplayFast.packedGroup 6 0x2dfa2f1c42f0e6d141e40d92151b7111ae0ac8b850ada22fc5c1416780e22e045c187010e062d1c46a8ace80f305645c28071170200e457580790af2418458e80a31336059c21cc56d0fda2e0a0b3c071170201e42bd8b471706041e37a8b7c80f30ebc0ac8b850ada01c45c0808b170600e457581670e8201e45bd878507aa2c74051899b0fda1b942a687d880f301c45c08159170a041c2b6808b170600e4575867313e210e456789df05f2235455887d9168e1b943f68b7d13361a6465c8c8f197a01e46028d49100a07dc58286210602385221cc159170a15b45c1803915d61c0c0fa80791b0d059e0388b81011638ca0acc159011601c45c08167087211ac28386850f9a110a235c43900e22e040458b8300722bac23588110e821d946448b7f03861a6c220844306b20be4567856b917e1c0c0fa8d80887301c45c08b8300722bac1d783d718122c742bc877b0fa21f5c37282f9159e0ddc0fa8097812e1fb20b3c167181218f42bc877b0d2610e43eb416782ce141c64487cd1bcd141e2bc8fed21421f3c344416788d6204493e8c8880e3022c0b38b85055e15ac5bf8167170a022c01c8aeb163a302c40d8db9160a2dec3288b7d21c601c42838acf19ee3d32283c2ed0712178a038cb69160a2ac42838c711ace2d1c03884c68bc719445b4803915d60d5c21f844500ce01a41d781c50d060b7c5588bef109a2d622b5c16713aa2e12217c27b04ea1fac01684f910de32da216c52912a10d5e604891f087e070c3ad408b970600e457584c1011508d631c863f1a0218f41f4898a82cb10344c6415998162dea045c23507f200e45758673082210542098bbb160a36f458e802d02b21fec60589d516f62dfc5b48b7d06ae2e043a188510f222b3c045856f0ad62d1c60481651e762d62045cb7d16d2302c5bd8b0507f200e4575842d0c72340431e8b591e0236741f48b4701162ac2216c41317761a4c217880c86af15cc64f87d908d61f2c4064159970600e45758b8502b2266c21683571b6e1f62216cb830ae620745c0423597060b142168235082a00b42b985e2846b10b45c182350bc72e042f1881d1709178e4068c63101512466058b8486af059c5c04235858a2eec17c8acf086a10c401c8aeb0d2a1a4c3438b8507f210445828b1d1b7a028c46d8c0d16f900e65be85e317022e0c11a8b050ada00e43c787a70f3e1e945bf89c3005a1a840de8ce506ae2b3a01cc5e317022e0c11a8b050ada190c35b863b11c6269401c82f909222b3a01ccb83046a15b401c87ec8d6f178c5c08b83046a190c582856d043e2b3c17c80391302178c5c08b83046a2c1410f8acf00a62dec34c806d168e104458e8309138614cc1fc81070ada27c45b48a950942163c327cc1d0fd9190e2f18b81170608d4582856d103636e432882f116d200e43278ab10fda26645ee8cf90c8638ec10f8b4700da2b3a327c385038a0b22321cb69160a2ac42838e0e8c770fe42088e65163917ce2b98579005a4214963841305e2471a2f8c2f9070610fa01cc6e50bc62e045c187d9119e377c8428b470f821c2c0268039159d178e0b38235970a27541f38b7f18162dec2f18cab1e76312468082a1046a2c744958b83160a250c1c18acf098e35e22f1cb85181627546248cab055632422ebc575183111fe23f8d548ae307142e5806f0be115b643284f106b22e0c40e8c2517022c141b6836b15622b3c0e28c2e89e32bac5c184c186c22c12242d0d305f50a8e0798a6483af100c5244167903a2e0a083c2a31455041649b8c6f197a35344018bb68207102443188f2819f16bc2d98485019e01aa039c0730b92109a039c00b160a0adc58687f516222bfc21386730b962a945818cc309e21ebc081810519f22a440b381d719f23b4461f807313061e7437a84a1020e1b7a0ebc7991615059e3508b0a820f21e40eb82291b26317c00741058f5e002c6618b03009a2a943398aff160a2c444ae899912222c2c37a84a10d423b0c3cc879715be34a458985f51b261fb4561835900a60be4584900903ce094410a89591f72197c0838a7c82072c0c57f82b7161a2c44081893b183e15c2081c42709e22c0c2e58aff056e2c3458885f30bc613042eb800b19862c0c5528aff160a2c444cc8b0b124a1bd46ca8ec30ada194456f89711a522c4c2fa86150fda4b1c74d810502062bec09b83bf02cd178e0058b03154a2bfc58287f5162213ac2f1899916161a84761856d15be25ac694897716261d4439445f396062bfc58885d70016330c5818aa515fe2c143fa8b1113322c2c49286a11d8615b43288adf12d634a44bb8b130bea1d4c9638e9b0e56098c57d44c180162c1421385cb154a2c4458184f10f5e330c3398aff13b6015c49385f31332244458586f50942365462685670982041c3f645f5875a2c422f9cb0315fe0adc58685e39622175e61f8571961615b637a8da88a4b1fd447583111cf113c65888b0f07fe2bfc58887070016109c58185cb160a0adc58687f50c7220ac57e8c0b1956334c58484d51de6135e34d8d02884f2c1c588882d09ea20a457e8c7d161d0e7683490571de50ade15b85cb07390ade15b839d960e2c4441684f51b9e2bf215bcb110b922bfc15b86f516150ade5858aa516220adc2e4839d20f62c0c0058b05084e2c4c4f3849f0ed623bc57d8ef31612) (ReplayFast.packedGroup 6 0x2e145c1807915d62c74181814116f600245bc803116b22da40ec8b7f168e27c45c085990eca1e7c1b08239211a011c202844717bd00c60ec803116fd07660ec80d1170a00e663e803883b31c740a08b7b170601e45758b1d0606131c654899b032b4234582414180f22bac58e830301a22e145c1800916f227c40a08b5910522e0485487750c06202c5b484c7181230c429585271a3a2dfc49586a1112e23ac8848d4b18f6227c4b5899b1daa19640ec8b47032a1c343f68ebd06ee2b3a0ecc6f51b52128450385f708c21e6485f818b146a13fa0e7c76b18a6302461884871a3906560688b8517061b9437786f717022b3c3ba82f902b3202c6658c08828303443c08b8482170f4419c83350706084203cc07916fe00245bc8b8310ca20a45c28063170101e6004886500f22e140858b7a80f32e0c004871d16f221944148b85170201e48348c45163a24ac2638acf1af22c12085c00916f22e0c41486611701039e41d8a7881a30024432407999a631f4167406387ce38c201cc00916f22e0c4148b80806300245bc8b8310ca20b45c28dcf166500265c18039166620ac5828b8100122bac01c80e680132e0c01c8b3306ce2e0401889f110422e145be8f3d163a124c5bf892b0d4200245be8b8300722ccc1b387ed211a056437a8b7b168e1dd42bd8bb305bd00261fd83b10602266c4cc8cbd11962f74171885d1b8a0c8c004839b017606140a088eb1122162441f4031807201e401c8b331706042c5ac8f3b114e279c31c819515d603445a3806300723c5c627839d117a32243e58031160a2df4495817316d2172c349804d071a073c3e68312832b2d6401c8b33170620844158b8520d22e020b3c9e71e7617841ee892a820f32947de402790d2009c53e40cf88f6033a068c03916b201e45c180391666018c1e7810a80c700e45998b83160a0d9c0318b4701a2041c3f640d18072266467c807916d2018c5a38b050ca200e45be8bf31c7603445584063960a06545758301170600e4599836702ce2eec5b48063102615ec6d18acf16fa087c37b81d91342266460f8bdd1b8a239458e8bfb16fe3cf43508b850dce36b443c41d997062eec0b3857b16fa368c56786f700722ccc58283670fd9065601c80e702cf2e0c01c810b1665018e01c8b3300c62e0c085c82b1701034604484c680c72eec162881300722ccc5c1841716d22c740688b7b02162d1c2bd8da30fae2b3c5be874100c620845758d291709042e5c1881317762da40688b7b082e2c74582830900722ccc1b383f90ca227c425a87010fda26844cc8915183e2f7467c8dc510be3c740858b7d17e6123c2508a95044a2a3c29c81d8821700e45998b1d133632f45078aeb01cf34a403c40d180722ccc5828417163a0b1409c8b7d16fe1a840388b47094246dc567870f0fa61dd403ccc25170901c62bd870d0fb100e601c8aeb1706130403c8b8100e22e0c40e8b85014a34ec073807100f22e0c5c0881d170a029469d8b7f18162dec068803915d62c145be86ef0f1e107433990b30e862e0c377815719822f840b3897b0a76042a0b3cc551705042e3a186ef182e261c4bd85dd1ac2381c1a6851112422464464892305c21ef425b856281cf223c49540a593aa4b6a04bd2110aa101e603880790f861e9c3d28bbb005a1d7c7ba8d3c80f32e0c03c8b470ffe2b3c05280970c0601e45a3803915d6042c36680e6821701e45a3857b0b9e31a2073cb5917062ac4263884a812f2e0c01c8aeb00f22d1c3ff8acf06ee059c3f68b7d02ce01e45a3857b1832025c5c287ff159e1b34558803915d6378c5c18b59134632cc4cc8cf91342307c4cd8cbd00722bac1bb80710f1e27c45b484c71d42310c085861d0c3e039c0f6819482cf01e45a387ff02b32b3c5c180a58dee2df204bcb8300722bac03c8b470ffe2b3c1bb857b012e48ec4088c19075e0f5c1f58ab118fa2c745ac83031e3232f44cd87ed117e1b940528b7a812f2e0c01c8aeb00f22d1c3ff8acf06ee15ec68082f70fb61b943868b7b16fa1fb434c80710f1e268460f8be1160901e601c8aeb170605645bd870100f22e145be869902ce08d456781f5012e18e45ac8c3b185635fa04bc03915d605645bd8235159e07d403c8b8502ce2e0c3808811075e0f5c04b8b1c846b05645bd8b7d0d322e0c38080710f1e00e4575823513be2ac476189a1183e339c5b4423582b201e45c28b7b16fa08d440890a105f20b4c2158a8c846b00e45758b830c0618e411a8b5919fa2ac2169c07105a606f43d2802c82cf00e4278407997062dec380807882b32e0c08380790921022e17c89c680f301e45bf8b7d0ada2e0c3f680710f1e268460f8da916d101e63cf8071811601c45c0807902ce386c5678159170a2e0c5be86f70c4210e231dc57b0e1a1f42310c621011601c45c0807902b22e1401c8aeb1336028c58e881b1b72457434285008c43022c0388b8100f2059c3c2846b838609662a6844282cf01e40388b8102b22e14045803915d62e0c5bd816708d62d1c21c899b1972028c58e862116fe28fc34d80111a922b3c5ac82f90886206c6dc83a703fa1a14341867f04b24572310cb7b00722bac0458071170205645c281670872266c03c80a30a0e2c72235c16700f201c45c08159170a022c01c8aeb11aa2b3c235899b1972028c8ff8b1d0a0e))) (q (q (ReplayFast.packedGroup 6 0x1b64064915701761ad45b3405f8016169c00487f11626066c08983af012e002c00487f10b4e00340018b9b0f3e0454240805e822b002c00487f116ee2be404b8017001a169c69d841900062e6c00c8ba3175e1e7c6cc86ef0f1e1f843ee86cf0d8e079c107871106422d544698c1f19cd044e00585a7001a1e7c1e8910281931f7436d86d91bf6089c53240978016169c0068d3b0832025c898809b074e00243f88ba3175e1e7c6cc86ef02fe1e3c50687e10fba2ddc589819b0192038c3f689a11332307c5ee86d91bf60aec53240c98016169c00487f1001a34ec20c8097074e204c3cf81a502e6032457c8c8b2205032618a8f9d037a435204bc00b0b4e00243f8800d1a76000c5cd80190f3e06740a18191029a10b413e8a131f9e147488f4003801600243f8800d17462ebc3cf8d990dde169c69d841902fe1e3c50680970e821cc41d28b13033603245bb83a10226000c25387ed0fba266c4d08cb9183e1ae419f81e719b9032600585a700121fc40068d3b0832025c39883a51626066c3cf86ab25060ab4035872f0192045204bc00b0b4e003469d8419012e37cc73980970016003406485a71a7610641d282750e6a0a3a04bc00b001a1e7c06480090fe22ebc2d38d3b012e06840c990cb03321cd426040978192025c006879f2206002c00487f116ee003440983c3075e1e7c35587170e2a34ec2d387e120c20f4457c90d5037a25243918ee5157e364430189308787002c2d380090fe22c4c0cdc3c3175d032600580090fe22ebc2d380c9082e125c08940c98016169c0068d3b083200243f88497074e0644589811303362eba04bc00b0b4e003469d84190192025c6f98e72812f002c2d380090fe22ebc04b841796260f0e1b3836116820f4457c40978192002c2d380090fe200345d187a91a761e3c5d78a0d0fc21f7c20b83c3026205340a18fcf012e282c28e8b770742044c079915709b6137c720929f15ba266c4cc8049015233e455f8ee3016e351c2e48b668787002c2d3800d1a761064898809b0743002c00487f1001a2e8c5d7879f1b321bbc69d817f0f1e28341d041998016169c00487f1001a2e8c5d7879f1b321bbc69d817f0f1e2834865819904fa0f0c04d841707432ddc94f89a1183e055c33840c9801600243f8800d175e1e7c2d38d3b01921cf48b2828f074211e40d081930983435420f90610d1e117223cc00b0b4e003469d84190f3e00243f88baf08f2069486a81bd083d11e6006879f1a7619ac86a4417801600243f88b128787002c00487f10b4e2c4c2608bae851f002c00487f1001a169c69d8419175e0e9c0a1819100d62c4c08a819b86b20d9c2208b40822b002c00487f11746044c8ab847908b9044e00580090fe21aac0068ba3175e1e7c6cc86ef0f1e42cc75340c9801600342d38d3b08321cd41d284fd001a002c3cf85a700bf4184881400d8016169c064800d00be1ce413d8bbb0e6e153c089841909fa13b498090e880bf003439b800b0b4e032427680090fe2017c5dd8651051e2e6c0cd854f1416142408a852100121fc45d785a716262e8c05880b30786423420b90e8878700243f88b770b4e2fb43ef899b133231bc67c83c322f234fc5b39261157d13b6005800d0336169c263c5e30e7113061b383611682105e6458af88193206c00687390016169c0cd8737085e09ec00487f116260a3c5cd8baf07f21064208802d1682140c27c8367012e2ddc5d186e913021f841a88c1501c6032455f428f8016003439b85a70e7209ec20b8419005a151414790b92205032606480b0882f206c00585a7001a1ce413d8bbb21d20a3e147800b0b4e104440d428f8016169c006873903361cdc2178c8b04f62eec2a78a0b21aa3b3c50d400d801600243f880190019051e1b08af8801b00340a3823f001600340a38bfb0b4d08fe6dc90d4828f002c2d384112205003600580090fe22e6c3a0819b175e28343fc85a70fc21da45bb8b1317461ba40068b4121d20d9c4be83f9082e106440b802d0a66051c5aa87fd1b221fb44cd899919722f7482384691529051e37487e10fda266c4cc8cb917ba411c2318a94801b2e8c65a841107aa46ec1088bfb074e0a3c4cb800d028e05ac723833908be08fa25bc79b108e2612108c41107aa0be428392528337002c2d3801704fa306c68d888b0a461514208819b13e6084451d8173096d066e00585a71a36306c00b827d0a46222c2a2800b0b4e10440cd816f199e12de34990e889231e9c016447b8b3e168405f8bb4888f28245948ba7027a04dc0ca443988922cfa216cdd1012d060e1848faf030510ae71b880c879f092c3028699046a23ac44b8a71221203d41a2896b114211c40ab8beb11fe179a1cec4a10b1a257a1c6c00b00110d3630586070bd50b8639584ed0e5107860f08c6685a707bc0ca42cf8afe1a4a159c52f05650b1639b8bc709fa28bc03542358b1a22ac2e0421184fa3dd450941ed81fa02c20ecc30302762254979419589de13ac48041419a2e033a018c1e71df100265c18031166600244168b7881a3173477540798b36170a01cc79f10361f5c2a4842d0af900be01786c880632df40688b85111e03445c2803100722d62018cb8302822dec03c8aeb032a05045bd803108de266467c899b18de00245bc8b69216e19d42fb4031970600245bc882901a2) (ReplayFast.packedGroup 6 0x47c8418367162a2cdc5968b3106121a64250858d022d047e0058009000622ec5ba8b531732163425086eb0d32045e4758a428193032407ed07d162209b459f40c981fa000c06481158bea2c4a064c0c5019235445cc40fd8b1a37045ba40c9818a2e644fc837d16422db43f6865d0612203a062c699018a266422488bb16ea3ffc55e40c597ba33e443c856911fa0c241a58d95162d02c65888b75050a2ca204dc05f0f3e00e404186690ae64a1c04d868d0d26031405881c70baa408c03385b720623ca41cf40b18f3e19a402f92870382045c08f8d23196a346426385030161031604185cf01fa071c9039023199e02c428184ad0ab1026e3cf805f0cd24a1c95c8f3d0ae614cc0418039001600248178581019205e40ba816f02f61a544f9809b0e6e15643a080c51a1a12b40f640c582f605e430185d5018a44348be40c581c2420c0018c8122161fb44cd8cb919e6031407fc3ad162503164cd8301101e0b94475409b8ae619a402f92871e7a1e7c95c902f019205bc0bd83ab13e605e40ae85810c06000c1c98533010a020c01c800b0012139c2818733013602c43eb87d11082038c07e86e50e2609345378101018a2c445a98b6517322bdc180912e818b320400187ed1336266463788e717ba179c2f68969030e04fc282866f1122224c43f8863104203146668afc81931e7c005886d0c99017e02f822f082a205c4e180ff0286032483786cc8193017c20a879f102e08bc4e180ff0286180c90480c90ae610441fc803913aa000c2c08127209a39643f68115027204920a1c5730d1a49f419541399bba0f9465a4127962222ec5ba8adb17322af41b48a72824b0fe48268e590fda266c4cc8cb918de2f7488385a10166045408e8397066a079c6ab90ec823b2c8455a8b0915a60c246d2411593322f744cd8ef31cda4b2207fc0c900be08bc4e185730f3e205c208803913aa000c38287190fa21f6414e8741196a10c421a927d13b21a54301902f02f23bcc61385810baa04a407180e10fda266c4cc8a3711d633e436a85c305c903865ba8b5301fe2d92064c05f045e270c2b9881700da0be464f8cb50ed2070c93e8695048a40bc74185d480bf00e44ea80030f3e002c00491bb12fa36e43288fcb0cd219ac17882c908860d6402f8e630e7e1cdc68c811d04f21d047ba81e507ca27bc0b682131de6032422f80e1071e01b424a804d0b660adc12a86e5022a1fb44cd8cb9208e2e6c59080a315dd04565ba8b5315ee363c5cc40e1897e199c24a40c986b2000c00585b70b0203241c784bf09621c1422e80b101c603845ba8b53175e2d944a380ff9dee2e62070c7ed133626644758cf90b820b92064c38900da03f42588ec480bf1e7c6dc91bb1f960b241ac82f1088619a4328897d00722754001800b1416038465a87670e663dd40f283e513de14245eb8ef30b6e005c1168581071201b402f9083019103861ac82f10cd61944001800b22ba1f4c888857b0be619f437287191de616bc1c4858100be03263f6899b133223ac67c8a1680bf080c5d740398f3e002c3b1805f0e6e00e40648ecf01c246ec6dc854f0cd6457450585f3143503863cf8039019203843b187370c7608bc959881715024412064c0390f3e1d8c39b805f001642e42b98a0b019204e401684192565032601c879f0ec6017c85c85730e6e002c2bc85090c76139c4be881b1b72124c32886850d0219ac1378125058a0c9c372870f0b02013c0648b7516a62e845d78b65128e28a470b80b3024d03262c08003001600241fb87ed133626644738bdd19f2179c17391af1a8a226a01cc0390192038602f879f0ec606ac39b842f001610447678c8b2376038450840c980721794874403981fe0454064879f0ec61cdc02f800b00120494372870d0e1e3bbc01c893d0d9e147c882814323763d9c87683f91cb201ac72e87ed13322f7467c8e5f0b1a249448485a5072a22220a1c79f0ec61cdc005805f024a1c3477790b880731e7c3b187370016017c092870d05960b0401c41258ec6049207fc79f0ec61cdc02f800b01fe1c34092c6c91d0e3c4207fc79f0ec61cdc02f8eef099e1e7c3b187371dde045402f870f009e050c8dd915d081e3d9c87687d7127a09fc21a86cf01fe04b488285ab0249050e3cf87630e6e3bbc8e241158f3e1d8c39b805f0016153c0e48a0b25590326064870d0a621e7c3b1873701921c34005851d0a8a116428440c98f3e1d8c39b8eef01922d4c2738113801600245ba8c610b1a2e846a28d7b012d032602f87630f3e024485c4097801600245ba858d18c2000c5d78e610bcd017e3b18e52801b1bdc42540038006002c6a14003812e002c00487f1001a169c69d841900062e6c00c879f0f562ebc02f80c9074e0e940a1819104ea01ac24086cf04160bf4221841e8193017c00580090fe22c4c04b800d0b4e34ec0018b9b00322e8c5d7879f1b321bbc3d487df15f20d84064845f141611f4241848122ca2d546c8806b10e2050c55f87ed036a266c637859f0b46180c059817c8193002c00487f11626000c5cd80190d9e002c00487f115f2025c00b800d0b4e34ec20c820f03ce002c00487f1175e0d840068ba30f3e366437787ed001600243f88b77175e0d840068d3b00062e6c00c8ba30f3e3664377817f0f1e28343f087dd1336268465e8c1f064a)) (q (ReplayFast.packedGroup 6 0x3e2c80f890d08be2b9424b85cf009215bc26e40a595d2309c22e8af709aa07141ac823913aa02941ab896b04d2173c8774459984e104c176845888f3201c779446788ce11e223ec21915e111e6576882915ed119e4d08c1f133625dc65c87af15be275c1c682bf1816104411692e115de2bc44ea8ae112563bcc5798d711cf62a6c475872b17d630e46fd859504c6393445442bf9342307c4cd87af057e302c0528ae9045a4b8422e8af123a6275473d42bf8f5e08e2157c0f5057d02961c68ae90b1a2bc440d80a51a760abc5798ef30431117656f8bbb08260e342c6865115ee0bb422c845d07122a8c69f889f134608e4605822d0fd911765dd8413071a1634328843f088a071433f8aa304720f5c4ea82c7215224ac871882688b30d647e984d486c716ec588836315b5112e18191c28453062c000c6df057a08a400084fe887721ac926401f8fc6007a030c30100c105de0bb89e688731f9460344378942174221ac63913d5063e0d4818e835706ac26342cb8fea0b2a219c5d90c9510c62ec864c885f176432340138bb2004a00ac5d9002910b62ec8644883f176428444178bb21432004c5ff001110563168008881f18c400443f38c6a00221e1c63300110e86331800886b718a400440ff8f5e2ec200fc7e501fd006e00f801a80c30d6c03040c98dd603221cfc7f70b090b863fa82e082ef05dc79d439786d639021cac5cd0bf50e3e605843686fb160c513417d82fa4472151c0f50545063e32f818e86e71fdc6bc42698c7a09a21a5cde1175d0cfe95b8b748657172435f43278e1e1ec2175c5130aad0b2e2c38e88858b0e141f942c1803e38a2063c373018d0ade21984da853b1c2c64240238046119a147c023176900860108a9c8513008c5444285901643520d7c3e7035d09fe7ba84aa84fb173468242798fea18aa13ac5cb116109be5f48baa84db1dbc8fa4255896a0baa11cc7d515ed08b621d8af6842713145c7421190ae2e3a107cead16e9080e8f08b9883db43c459441e592e62ca20e3c843174106d69248b28836315745d041a5a5ce2e9a0d0d019174d06768ef8b52833745845cc4199a3ba2d920c9d1771651061e84b8b7482fb42ac5c7416d977e2bda0b5c72715b505367338ada827f2774001409b8bf2002201dcae3007320b4576402b95f22ebc1b98b40801700ac047800b083a43a201aca3108020d52005c039011e000c015879f0016002401a8b3f175e2e645888b751742163434c809b0e8232d401d813f04222bdc56d81478dda360a01dcb111cc222ec5948cdb135620141d7803a8137026c01c808f006a2e6459f8ba10d32002c0048b750b1a00ac630879f16222ebc7308003027e2bdc39b830109ce225c45085e6813700e4047803517322e8434c800b00122dd42c6879f000600ac45d889711423bfc04b408f8f3e1d944058761012a023c2f2879f02f6461a047c7650f3e202c0478e3e806b00ac8748035013600e4015813f0286207c57c4143801600240018d77108613d48f0858d0d3242341808ce8806b026c01c802b001600245c38b3508222c1c5c491bb0ca204fc5768301006904fe3cf92b90822346c01c8c8b0216131c0b58cb4806b1ba434c8b6b0b1a2c1c00188eb019208d44cd8b4901da00d204dc039000600ac0058009013604fc5c88b89160e2dac5c38b1f0d321ba4184858d1822032449b899b169216f469f8035a11a2acc01a8aec827f026c0158973005600e4001800b001204fc2138d771086207c8f083090b1a194c34c8827235623ac55f9157133600d48468af8827f00ac01c800b001216040a191bb07f235dc329813e828716040158039000619446bb884309ea207c8f0813f0d320c244138a0d16ce10148d58abf0472455c12f8af8827f000c6bb884309ea207c8f086990612209c5068b6723562afc538915704be051a09cc469077a054204dd0e9005700e43cf800b0012017c2498003013625f46dc811500562cfc58a8b3715fa2cc418486990dd2163447580c913362cb42bd8da307ee4a7a015c79f0072017c249809b12fa04546dc80030016002409c813f16562ddc5898b9b07f616341b38699005637242bd8da315b904fe41081398f3e00e402f8493013625f408a8db90006002c0048b1116ea2ca45cc858d07f61a6401584d31205026e04d805f022b17145d040ff8d3a1a7c54c409b87f2017c01c800b0012026c50a8493000600ac2bd80ff162222ec5ba8b3f16522e642c6869911d6240c46d885f022a2af2093c821166d03fe02f83f90136285424980ff1656045e4108b1481ff017c2498dc10072017c1fc809b142a124c015800b001216342bd800301fe0c2408b8b370d3223ac46d899b0872173c08f83f7181a2b1a08fc7131f69045e184857b00060d9c4108b9b0d3237247ff8add157e045638980490b9e3e9a015c71d0055032634c858d1a06128408b402b801600240648101000619cc08f8115024e282445d8b7516a62cfc5948baf1732163437583b50d322a0c0c188eb10f22254113822501ea03cc47d895d11d230141cc839b026e00ac44c8a4103620a24214402b917229347b0802a824f04540019083024e2c5459b8b310612112a093d083027e04e42c68126827f1a644108b9a8273000c093812510422d52093c82116ed0496250864e823f0454001800b0012) (ReplayFast.packedGroup 6 0x4865c78b650c0a161c5d08a0916ea318475891090496251443c839d1ed224a425a85a108ea057c2a94113974e2e84350838d0fea026c0508b99171e1ebc012841d08662d942c3860502261fec6638c0916ea3184884850f04960e7441884b51cae26ea089cb8f071a10cc5b286050b0e00945d380a101362e8435087f517321d04089870d02560be40298ff11bca2bdc3d389c3005a04846a58abc82572e6438684b5175e2e3c1c68b650c0a161c5d086a10fea1d040958af72212130443c880108be2ca446686cb096237ba095cb99071a1fd45d086a1025612d414d8b2909831d445c78b650c0a161c5d086a10fea28245ba8c611d624424125894508ea243c260412b8e1a2e3c1c68b650c0a161c0258b7518c244242e9812b12bd134e30285871a95044e5d3838d004a028404d8ba10d421fd45cc874116a6044c38f84d315b61be431144d38e1e0be462d87da8227044c5a944cf871a2e3c5ba80971af614da1cecc6116a60e745ba4433871a33442194137826e04ec50c443381422e645d3809b0e820e345c78ba10d421fd45ba8897113e14dc21944c7866a0ce41058390898b117c88444c1920e16a2258cb1115b60d641b48c27157a315c77044ad843e4be2219cd6516a510b6301859e87e70fcc2564415866a0ccc06e84aa881f0c0410f8af7057333bc56d409b804a22ec588830115ee0a6c04d427186022c4204dc7e70fc202845cc8b8f0e822af458888bb06022bdc1e8809b0962180c71b8baf014a09c415c842d09550ae63a080a1173222ec588830115ee026c2588e37175e0294138909f08661d040508b9911762c441808af7013612c471b8baf014a09c430183d1157a1f9c3f08b8f00d214ac5ec842d057109c620a840f00d608347bf82711cee38e2258c38d16220c0457b88bb0e8233545d78abd0fce1f845c78609191610b65ba8c610262368408d409b96ca2e3c588830115ee22ec3a0809b19aa2ebc30c83d1157a1f9c3f0838d085a0ce4255813116ea31846d080aa885b2bdc06e8c8a81372c441808af70e8210b404d8bae885b1fec216838c895b0f0c03540cb802a004c06544ab875647dc0f04495901620241e18c0883bb099c0ee44938d36099c0f781dd844a077204dcc490049002604d917500110a962e68cae81d329b443040a18d5603c497e874101422d9463e8cc5054a2022050c6ab174e4bf407880e901422dd2074cc6116ea2e3c1c686050b0e165c3fa8a090e8220244058ba1162205ec6be842f16a6149c3e8871309262b6c1488af681432e3c1c686050d562e9c078874f0e9a1a6c63087a70f4a00b4074838d0b1a2e9c3fa8a0918de239c475845d1b1a167c7b48b29014220f409881cd1d6903a63558b8f071a18142cb858d174e1fd497e874f0d36318424a86af192a442449488c50bce3da4255888f01d112ae594830f088d12565d0838d18c224dc6ff84a50b1a1704626896b0f1e1a6c50486db146a2c42249c74120d23124074445d8fea239c22e84ef0bcd120e2528469152d120659d882d1715117647388eb1ed20c3c53a422d8e122b643858b5081e32e9c5d58743173102965d38745175500ee2c688a3114a21a45e685c1187a03c201cc03900160afa01ccaf7014a2b8c240838d014a2b8c01c845d045a00ec5728af315de2bc457b882d15da3cf477984830432312a241c38d0b0e2ee4241422d845a2bda241c9cd15cd00ee1c68af30fea2bdc578803915de1ba4970845d15be2ba42c6812480732bc40528ae315ee0afc01c803b090109f6350879718c90826104827d0c4908261048e910ef2342201dc03b15c2002c57986a1071a1fd40528ae30eea331c6278adf13ce373431f8ae70b0e431c1938ac080772bdc052803a80730afc24180a515c62bdc79e8038890702945718af70903208457c447d8b9234aa233c99b0a4a266222ec0a519010afe0528af715c608b64158af4814b029415f8af7045a2bb215fcadf014a2bb457b838d00162bcc3fa881f15f231f4447858115c22ba444482bf15ca2bc41bdc6a119310afe0528aed15ee207c57c9029014a2bdc576881f15f22224574888f15c231f42c0838d00162bcc3fa8adf15de31e41b9882715822a8c17c80550e26344472490071ad20dea116c82915e9029657b82bf014a05b4116845d158201b457286f515e1117657b82bf014a05b422e822c82db13544ef8c26814b2bd40b680a4857f2bdc15f84d5045a05b4372900715ee1e942b987d905f22b0422ec6f715e10afe2098bbb200e2bdc0e2823915ca0afc2b98693048a3a0c6138ac10e1608b215fd00708262eec11c8ae515ee2bd438380a5814a08b2134c9990d4633e461f87ee847315bc2e79012845b08b456f8af713ae0e3411c8ac104d2266c4d08999183e33e415f8ef308222bc4574803722b21e3c2bd8db9103645743288c33109212fc55142bf871a002c5798ae90b1a11f2134c7ed15ed08b61c68ae915be275c57a822d08ce0afc00183f90822401c7798533101e2bc211ccae900da2b9456f8af7071a16343f6899919f208e44ef8aa301da36545784239871a002c57987f505f22bdc20890071de61e942b98d030fb21c3c63c422d8f5e2bdc11c8c0b045a1fb4052c38d0f5e08e44ea8af30fea39ec5788c0b18f235c4577822d15d2163457b84d5184e029420890071de6))))) (q (q (q (ReplayFast.packedGroup 6 0x1246408359033e0be438980551c92344412d8d69119e02640ef8ff109a21dd4953419f96221354588819f06af0d6c583419f984e320458884df06b212140cf857506ae0ffc75244df89aa173c26a8c8108b22eec80944db9a021a5a0cfc5cf06b2309c0248c81038a343c0cf8ffa890b13546138c8102da482410081a300a9103e17c8ebd07431dec6448c091c550d6e01c882924c50d2637986ef15b50b3618a8377029900ce1668c6b23de0b3401990a885b30c0458942cd8e223a3c86a42b98c063fa41ad41fb99de15ec386848482c3138c2aa8fa682971c3c56d413785e20b343eb4113802a02b2017c02f071903c62b983a10d25026e35381fa805f044c04d802f175e04dc1f080f0826f044c0178baf1e7a026a050c70f05f206f4664894e805f2e9c3a980a5147e1fd40508b651622026c504874116ea2e8409b878f0f2e1e6438f863b16a6052c56d8cef1d9e2bdc0178b3e82971284350860f0b0e087c6b786f901f60c2c1868fb90872029c07a892911ce296428a815f210d04de08980a501362e845ba80a116ca183c51f858707262c445d38741026e0c042078af719de0ae40b08945125a25b46ea814a857333bc5d0841117aa0f4414d8ff301ba385c7ee8dfd1ba618ea0b0cadb16220c0457b8741081e1a843a887530fea2cfc1b18161187e43dc51286e516a6434c2bd82fa82c32cfc56d830d06162d9430785870e8224a447c814b0dca1c345f08b5312e21284802889f192a145462685c30cbe006c23088010692058416c805082973b1c5b2413797421a845ba8b650c1e161c3fa8b1109d221e44b58929119a04dc59f814b15ee33bc56d899d0dca29fa0a5cb11135a00bc0f38ef116a504de5d08b7516ca104426d89df00a62af46a68af6822702845b28b1101362e9c504874112562ca445d811302960ae497e8baf071a183c2c38ba10d4213a443c889712d62334450813709b60be40298c9f15ee4bc472a89df1579136e5b2838d0b0e2b6c10f899d0dc61b9437c849716a615ec26282b6826f1e5c3cc871f026e421a251c2c10b410ea61af8abc8573044c04d874110160a561f482de8297044c04d814b01e107ee35482c0822724ac0508ba7167e044c64081fb01e22eac3a487470d562ca457b83b116220fec5b28a09071a161c5d086a1218e4a642258a83119a030c11281f100ed07ee0898c8115ee2ca459f80a116ca2e9c14a92fd175e0e342c380a311b61d4c35583b116220fec5048e8117424a6c35082252532112c46680c303f626b214ac09b0e820a541ad8808852b2ca459f811315ee0ec46408b1107f622ec49580a116ca2e9c50487410b0e0ae45d086a109d2336c0ec844b112a2a0c4b588cd018623a4113822500ee0e640f382950e420ea43a686b10582290436c84a310d10ea66768b98857302845b2858716522cfc588892b174e2b6c5d0812b8d42431a089c09b02264bf469480f082272ca449580a116ca2e9c3a0812b02260ae2095c09b014a2f9c5d7411396222cfc5d086a1218e161c1c640a189be136c0958b3f022602845a98b1101361d045d083a9117633bc56d84ed041a40bc8e78abd08462dd2276ccef20aa0f641ed8d2e87532e9c26f87410136044c09584db13ce2ebc0018b3f01422d4c1d48b29076a33bc58883fb17422b6c1b1929b0df2087c46d8c231196445a1d4cba119de0e345ba858d1c2e473c06b8cb10c6e0ea226fcba70e82026c089812b09b6279c5d78003167e02845a98af7005f0e34588830116ea2e842c68d6f0d4221e456d88cd0e1e00ba0fdc1fb114a16a226dc09b0e8202944f38bae8257044c04d812b029702946058bae8257044c04d814b134e052c3a081130256028404d84db0d9e0aa475785b889b72e9c5d086a116a62c4426d8abd0ae23a0c36786c715ee2b6c0f386e516ea12847428c4089b72dd44c98b5309b62e9a0a5c741022602845a98b1101362e9c2e58b75157a052c5fc84db88ea13065d084a1175e03ec6ad8adb126e014c82f8af689631a8425087a282972dd423a85cb157a2dd40a58ba101f6022c56d414b8b962af45ba899320c242145d78b2915ee028c49b8d5b09422e82095c11301422d4c588809b14121d042458993175e04ac2e58b75157a03b40a583af20c2421459488bb15ee028c1af88db126e305454f8f7d080e0e342c68867174214fc518414b9622172c55e8b7501da16ac245899300062d4c5d3814b22362e8457b86a109420c043d184758b1a0e320a5c5cb157a2dd458886c302960be456d838d0b1a03ec5d0414b9bca1f6c34592f1088504ae089848b01361d040958433193e34f40a5802d0d861e9c3e9443385ee0bc4817806b1776070c348414b993e34f4978802d071e110c40d868522b904ae5d3809b022602841c6848b20c222ec5a98b110e822e840a58bbb16ea1e9c6b7812a8297122c4c98baf1742421457b90611652028c49b8b5302962af45ba858d1b5d052e6348c370ae60aa4978838f103504ae7678ada8227026c3a081128143026c3a080a10227279c97e40a1813608240528c6b175d026e5d3874101422e645d086a1022602945d58baf0f2204ac3c08b3f01362d4c588848917562e8435a86cf0fe62b6c0f3814a8137026c5d38ba10d420e343fa84b5073904ae5d38ba102262eac3a3874901421a841c687f50136) (q (ReplayFast.packedGroup 6 0x11c01f81c51906277c5468c08807f0914640805902c62ebc04882e906ca1fd401f8af7060209820b1c2451902309c1148029007e2bdc18080590fe204b617c800b1c92031c38787131e0e2e841ce8c9f25e2277a033c1630ee5016602c83591902309c11481df00ce435407fc38d009207142e78e25025a3fec0bc84310cd615d4809406783be08a46138c81072a435402ccc8100ce302461382290052077c02c828480cf09cc32081990786161c03382451902309c114802903be01645c78bab007e2bdc1808a09174209fc14a8b290ff2073c0cd80ff16ea318434c82350cf60d0c25383ce852b2f8c640427f848a2e8432081990786161c301850f007e2bdc1808c8105d200bc3c886a10fea225443c89791c0e223c27787f5005e1cac49485871652099c13184a284e700a4404405980b2344c60c85751811077e0ef824519022e84447838d048a2ca43fc81df0052320467d8199175609cc5c7860516a6161c01f8af706022824378912f173242a405c83af181230c42958d1d05d213a43c886a112d61b6c44a834118b22952139c029190208a4613829500b1077e1228b53175600fc57b8301071a077c17481db12d62e845ba858d0431077e1148c81048a2ebc45b81c5071a000c5a98bab007e2bdc1808029184e0d645d08b750de2163404c819d25e240e440b88150a8a140c27c8f570d2a180c2e58199091a44bc9578b98833b110422290c505e60bb4035823f177605ec3d482ce81332dd45d0838d000610445fa8099088211145dd878f20c21acc34786991732067412686ce83b72e8453b8b74833b2fd42088bbb08824184078c68f0d8d02665fa84110e6e139c6dc84ce80b3489c40882f31a01011e0cf8046805300fc0ed8c81184e08a402c8359013200fc57b830101e200a413f8b6480530264114805900163c1c0788b8f1902309c1528baf071a1824014803f15ee0c040018587221103c60148c81184e08a402c82a5175e00fc57b830100060d6404c82f9038a277c91281df1eea06740cc82d104e60c4c65a83f51e0e0594884860f01e10c4e1148c81184e026402c82a500be3eea168c2f9244a3dd40ef81c5054a3db402f878a833b07142e5806f033a01aa014c359184e08a404c805919020be412d845f00520b440e292250b96077c0378f7510ea01aa168c09906b2309c114805919020be412d8029007e2bdc180827e854b0be41d0427f85f2096c1c6800b18fa3c1c0018261873a2e8212dc0490e260c4c155825a845300fc26a83a915ed069e07a80f300a1016612281a716a62eac04c819b184e32041c68b7500b22ebc94190d503be08a45d086ad033108a62e58bee80b30e341228b750b1a02640d38b53007e2bdc1808bab190201646e783b31e0e1fd443b8c1f14ee2e8202ccc81071a02640d386fd048a2d4c01f8af70602066c3a08199186a2e9c02c80b8834f0e3413082e90fea091404c8f070f060d646408c2704522e3c01f8af706022eac0cd874116ea31842c6889510ee21e44758957182e24a449b827f034e0a940cc86050b4219e418f87bb0d710a9605c8c091eea0a9213fc38d0b1a012413f8b650b9a02e427d8c0901c614a42e38a4a84ff16343028eb30b42038c5e94261848a0d646408c27013208a45c7838d007e2bdc1808bab1412066c1308dcf0ee201640cc81bf0882161c5d88ba107f24bc4208853316522dd463087f9079d098612283591902309c04c8229171e2eac4118bae845301240e285cf03be08a44ea8f2f025908a60e282290f0509160ed803e8453077c3c3852909b5083e6f58784813300fc04c81db86c200e204ccc8101321dd40e94099990202649788c2706b2076c17c877709a1076e640809925e200fc57b835f157a309c1ac90d5038a111413f82ed005a2eec78286930a5215fa04cc741007e309c640853301320e3401c836106020d7c55e81d300062ebc86a8669038a08e45a981df186e06642c3860f041e206c1fc841116520eec40289b1135624b462e839b073204f409d8b751b1a167c04e889508c2076c160826100a1083e33487a90a961e2434941df85e60ab491341d399260fac05c419d80ca470204cc03f184e320417c870f0eea1ddc1ac80390f4a0d8426887d90ae6088201fcc81184e0d6458884d5007e026458782f90e1e392406387750eee1344209802d03be09ac58340c785f23fc46f28490813300fc640842518162c443d78356807f2c4404c835719022c4404c8ea5007e066c26a8359038a110420881d2813300fc58884d5184e32041ac82f9244a3924715843f082600b43d283fd071a48949288c8918fa1f5c293842e807f2c440cd8adf007e2c3c5858099160e031c26a8c81038a11645dd89c30ae609143494099961602640ce8c810ce6077c1c68c7d0332083c2d286051af900fe01f80990f5e1c5201fcb11033600fc75283ff19020f5c0e9cef315f6074c5858699013206745888701041e2c2c04c819d16222b7c1bc8c270466128423a88eb203e257c3d1896b0f2608a20e9c7f90b3100fe0cd8b0b0d3202640ce8b110e0213546408c2706b20be40e9840f18120fa42ad88cf06261e3c01f8cd90942083a0e9cc2719020be45888adf09aa077c58380c7038a074c4e141df9626207c588412d825a263c348419f80aa1c4c17c82d101bd026658884d5184e) (ReplayFast.packedGroup 6 0x313440741978d3220ac59c41618f8a393c58c4083a1c6001c01c8c81071a005c2c0819b1e7a3bcc49588eb1336065c3f686e5209a0cb402485cf0af6370c0b0811f1b72020c20d419ba1c632045d887ed1336266465c8c6f06c205dc0c388790fea2e944158b3a830f2ec49618301060e3d7442d8b0a82c7125c15b41499a5228cc1ad41338caa066a01dc3910829001e0038b75004a001c588838d002e2d942c38b3f141234a40a48be7026a28cc3a08b99174e3c1c1ad87f5165222ec1fd88eb10f2225c43b88db12522284738803b03ae2b6c50f8e650306085c10d82dd1f1603cc13f403b800e005c5b28135174e34a45d58be717323c1c1c687f50b0e28cc1ad88bb10f225745888b2911d622544bc896b126e05243a08a09062a08cc5d08bb1189a497c3c88dfb1d264aac35c803b04c607e2003c1dd000e2f9c0af403d97162c1c5c48b1f06120862003c38d04de161c0ee8be723de12040c3813320d633ac01e8cc70eea07b471f80070a4e058c17d81d70dca1c343f6899b1332086467c83090b4a46b2137c1dd17ce005c92c42458d420d0a0eec26f03ba057e00591ee82771a6c4cd899918de239c4758cf91d7603142cf85a10bd2179c1888dff08ba11bc0af813b08a61d3c233879914c90776137824504e60a14137848120d6180c137838d002e1a6c3fa81ed24b2161c1b189e315fa0dcc1848ac711d621e444a87e92212266c4ae892911d22514238846902661684374844901660e1c19b81e703ba1ae43a0874f101629d41d787250bd90d8e1c6801724b2161c0f687f50d3620b45838367061223ac4cd835fa53e04ca142d06b07ba3624644909f02de12aa139d1ef04df34a41378b3710562e5a137c38d002e34a409a83610b0e28cc1ad82c7125605243a0826f10561bec59d8afd0d360c241b988eb10f230d47c58ac712d6266c4948b2d08be1fb41ac80fd0b9e012414285750f0e487c1398ee6850b137424b828484df0e3400b8d29026a0d842c38a3306b60b1c495826f06be266c5d887ec86c32d8c4158b2e86bf2e94587869b252d0d6e0a4838d07ba203468082a11e4e3f941d584190026044a04fcc6f1daa31bc2c3859f08d23e0c46c809e86af150c25b409f8b0e31bc04f4343933623ac4d08c1f133210e42c582471cd1027e47385a1013e3da218ec76b1012314c0bd87390e6e0a7c618806a860b32844f642b984fa1a842c384a1011217dc85f865f147909fe234828f107e29d43088bcd1ed109ce05982b881f307d43fa85870d361fb407c899b060a0c1c65c8c6f13921aec0bb828e84ab1bd42bb8b4282ef161c30892bc82e71cf420f82a90c4d059e2c3837282bb0d9c57f87011611053e28c851b1929050665c8c6f11d60c7461d40c58b0e11c4798408988c213bc24c8454802f059c06283df1b1637341c6800b23de18e445383f102e602242e48691028219a4335801720ce107c69d873e811303146c583df02ce002c8f788a707e205cc0ae863910121d04779802900720e341d78dcd1a4e022479f8073029e2cfc5cc8b2916ea2af45d083fb0ff21a64704414f8dfa3bcc01481970fda32e465e899919e60c845ee891b04fe3e8434c882b1d2617740f78b2d162a2cc4236843a818b059c062838d007205dc01291ef0902320482b845b0fea094c34d81ed060600941c6814f0dd204ca129c025048b2cdc4168b8682ef03140b386391e76229c2e481770b6212242578e2107e215ec0b98696818b059c1c68039018a35744958245004a47bc2408c8103da35b46278775060635ac09986e50d42053a122c0c51aba059c31c8f3b114e313c6e683f102e63cfc2e5802900e6094c0a287ed1342266460f8bdd223220ac13f40c582ce03140128245162103160b38039071a320406291ef0902415c3fa81ed060604cc8719083029f340c0c340c582ce00e4640838d21c6053c79e8ef3125602240cb88eb0b1a0314598419791b6266c4b1929f123503160a7827301123cf449582c702ce3bcc31c88090e8232041c689cd0b6e01cc22f83fb032e2d2c5a68b450b1a03120cbd0e304aa340c3f68b6d18522dc20a7cf3b075e18e440488a702ce00e46408bb1029e02243c38dd7095e14a43f68197133601cc65e830100b50d063328b2285c328240178ba70f220b8218fcb2716e62e7c58782e90ff231344e58a9485db055c610832884cb095413241df8b92077a139c639101a337c4f3425382ce09160448b7516a62af4076838d174e1fd42c68039060212c45d042298ff215920efc57b1e8e065a0dbc3011a05059e0b381df04a63cea0b3c27303be18e44778229071a41a40db88730292059c90f8a33058e14a40cb807306120bb45d38f0704890bb618486fd05da2cdc59884d716750bb641583fb05d909ce0ef863904e610aa189c49d0cba37fa176c92b172e2c9c5d28abb161e2dcc184869b1c110ba68d08b2685a32a9c08d8b1a859f106400a429596962db429b8b92850b36ac59c427f9d462c9a139ce3f07ba1dfc2458d0b0b6d098623f806a84a70fb41f7832a848b2cfc1fd87f5157a38245ba422981fa21cc0efd06923dd075e1b183f7167d01be0e285cb00dd066e32b8a48833310040eb41798dd630d20b1c70f1c79016612882530e26013201fd06d00f500a61c68c271902016417c8245005208a41ac8163175e))) (q (q (ReplayFast.packedGroup 6 0x4fc50f897f0e2e266c4cc8cb919f204cc3f2909f03ce12a42a386b9052a2e1a099cc6f0ba60584475859f05ca117c2a389250ca626a2018c083000e007c6518dcf00620d6444790e3125604cc5cb8ad9173e2dcc5878b27144622fa099ca1f0fda268460f882902f903de5b892e521f9020e003801f035e31241c18083145a01aa041c007003e32ac1c189d88063001c6248cab1b3610d200fc007071a00e400f87812152020c166858100b600c45028ad9173e2dcc5878e51072e2e943c7831c818b2c1c5688b891f1e2d6c5c585871ac5020e003801f2152180c605878100720e342c0805b00622c3c5c68b9f16e62d8c19e8fc5157603dc0418ba50fea1a844af9109092e13dc8724083800e1e04285831d1a7634841268e488063007c0038c0b0f0216040148039071a020c4cd89a11332307c67c88290061016e0038ef3082211e2018ccbd160e27d45c48f8f16d60c044e5805b0fde314c0188b4881071fb4414821080b72e2410c8b8a803f00e41c68029003e2e5c587830117622e7c34c8083174a1fd409980c5003e00a401c8b0f06022ec4003805b19f503161c6801f005200e4587830117622e5c5cf869901062e943fa80c5026727fc5b140c5803e2e340148039161e0c045d88b97173e1a640418ba5140a001c1c68cfb111e1d0459387ed0fea1a64180899b1342269465c8cbd1196239c4bb88eb1536307c249829704f2165492f883b14a229e4099834d07360ee40ca4083800e0e346e78581111e1fb45938e4f1335007e0c5801f00c2438c5d88029000e00e41c687ed133626844cc8cb918de307c67c8581010605dc0c388eb0fea2e545868b71173a03146268d9f0bba055c92e40839972020c7798160803f20a40148039071a2d6c2c38b87160e27d45ad8f8f02f62dac37d871d003d062e0148007007233ec4478bb11de6062c02dcf3b0c720ebc604852d1b0e32f402d418b9052001c6e7802900720e340bdcb87160e2e2c5b58f8f0df60c0426b4031800e0ebc6048321090e00c20b9cb07156621245b5414d96de1634914414b8702001a09ed1d10299020e0418b5c82470e140e28e4a81530c242c3813d01ca02dc054409f961e2bd45cf83011cd9020e5b08ae7111a437203bccf91b3d007e3f6899919f2367c4cd8c6f02ee03145ee88e7197a32e418088eb0a6a1a7400f81f70eb20c841928d250d7a0edc2ce883f013e224448e865d06b901864ea8006804b161c70640178b1a03b44a64009800e18e46698dcf092a302c79d82ad241e3024004895a800f018401280070072018403b8b1106020e340058ba70fea020c6278603198e0ebc3ba801716ca161c59f83e116522e84095814b032d0426084872a80ef01845d58b3f105e01da00dc58718de16842cf8ed511ce1fd409184650035048e3fa858718de239c76a85a1107e06544488e4480ef01840418007071a2e3c1f08bdb1b9a05cc0308b11167e2e3c04183e116520fec5ed83af071a08a40038039060200a45d5801716ca161c5d38ba10d4221dc22581d912f6030c17040618106001c01c838d002e3204030800b198e313c3ba83af0c0601dc57e8b2f16722cec18085870fea1a8472891090fd22b1c22f88d70e1e384a03bc82d0106018462786030eea331c005800719020e34091858702f6062c03b8b07161a34043fa86a11ca20aa48848ac308be280a03bc0610316048c0bd8083189e180c66383af0eea002c003803919020e3403b899b0fda1b9437a86f7032e2e2c5a78ad71a0215ec5d941978b0e1fd435091090fd2117c46b91850d9501de0308123071a161c0418c4f0c06331c1d78775000e00e465e807703ce072a0c5c00700720c047798f3d160d05ee1c68587010601846638c4f02f6180c3ba800719022e2468082a90396266c3f686e517e1048e0418061198e313c0bd87750016001c01c8c81002e2d6c5af8b6116020f841638dbf2332048c46d899b220e09543f6412386020e342c0821881df048c5cf406180c219cc8f74061800e00e46408083071a005c0308b2f166a2ce459e858707c22f6c3778229162a0ebc3f68303133623ac10c8c6f197a3e4459d81e7031501868f7800700723204041838d07c22f6c7798229075e3734077882b161e2c9c1748061174a05ce3b5831d10120b7c3d4829f02e501865cf85870d42394410c92991a0e1fa464b8ad91336233410a8abb0fda0c84372814503ce31fc2e7804905ae01820c5c76b1df2202422f842c81df005c1b04083810603bc012418597422c4418084e882bf1d5c2388dbb018903be041815f071a005c0038039010616040c28c810316266c87180ef11d5062e1af825281df0c0407741858fea1202077cafd105a2c1a041c38d002e020c5b2858717322cfc504800700722c44014830101de1c74005849f17562ec45d08b2904520bb434c8879112a0fec1d8895d119a23a4191885307320b8c05d8f6110b622e418d40ef871a020c5d387f51e0e00bc003803916220c04014801716ca161c5cc8b3f14122e842748879112e21dc46d8929119a22844bd832902ee031413c819714822914534886903320614077818b069e17bc1128194832f07dc1e080768107001c640838d002e020c005849f1de608a45d887ed133632e4679899919f22f742c0831f133233e44cd88eb05ca065c5848b9305fe) (ReplayFast.packedGroup 6 0x24dc4b5899b22f209f494f8b7722ae197c1bb80011b29007e015801f209a1ba4036805b90422ce200fc00b005628fc01c838d0b0e183c425882100b6018400f87ed133631bc0bb811080c3002c01c838d15722aa4036813d01f22a8202dc00b00720e345ce8ab71672007c03680f915a900ae0038ba30dd2000c003802b0016438c1c6858700721fb402ac99b05b223aa015c007007200ac03682cc8063000c0a0401f99020b34904820100aa068c4ef401d96322234597400987aa0312001c003000f001c00f8c0b003a03cc004401d803e34a4004c007003e007401886391b9e334c495812d15b62bdc5cc83b316520c0c0308bab0012334408c4031800e007c4ea805b00622e6400e8a1f005e2e9c09f8b7480b7001c00f89d500b62e647838123174e00bc5b28af70b0e1fd400e8adb1622051c5d0405b824600740038039059a018c02d8ad71596223c3fa8587194e0252031c01d00720b340038b9516ba1fd42c3888f1de6025202dc01d00720b3400f800700b60c040318b610b0e223c114809480c70c04381801d059a007c00387f50d36023c4f4888f0b022d5c1638b5f02c21fa410f8493133a236c4b588e50dbe1e64151405b803a00e41668b01161a1c0c07c8038803f007c02d800718fa03ca02dc01f00b6001c1f38cc701e5016e02d8007003e0f9c03180910171018e02d8b65003e001c5d38f07071a03cc62480750b0e1fd46448c611c3a02c202dc007003e0f9c00e80310246018c02d892b1956312466386031912160470e8e590266026c5698ad115ae2b145668aa10d3604d632988268137007400f80310246001c031805b07ce331c65586030b0231246448e1d1cb204cc495809b026a0c2404a413596420b446c288be8137026c5c341339256276c5618b0d16122c0457d8b030b4a04ec45f409b96b62e2c0b38b1e80b7001c0318284803f00740038029003e2b6c57b805b0f0231f403a83b317322eac05c8b2903ea3d341d7883880b7007c00e800700b601d404d8ba70122142c0e7871a8137007c5b2838d0b0e016c57b8b110602007456d87f501362eac6b18ba081370e343fa80072152007c57b8b1106021dd46638c09174214ac36386a10e1a0e7203ac88f000d016e00f8b6515ee2e3c00e8adb162228240038b99071a18142c3888f17422dd46308b290ff20a4200fc007003e31f401c801f025a01d4003877500b624ac7798123005200748548cc7004a180c1d78c090a1e14ac09986c70dca1c343f6899b133232f447592ed23723a7c19190f3089e026c5a74133964a2b147288b22825b007c0038c7d003e048c00f8029003a001c012888f00163bcc4958095a09a438c5e4408f8e0603e203ac007003a314c04a81891811017e2c38e5080b7382c003401d800e0074605800700b600743ba870f1d7a0be40ac8134803b016c003801d00ea34a4014808f16ea2c0c574888f00be31f4180892b0b02057a047c05b000e007403a8029071a1634047888f18fa24ac779815f173200bc5d38b5316ca05e45d0401d800e016c099801d16ea2dac5b68b0315d20e344478c7d00160c044958b571d6e134c1618aaf02962d1200ec05b0292002c2c68007005204b44478ef3125600740afd0e3065a2f2200ec05b0292002c003888f12563bcc01c8c7d025a00a42c68233096a057c0b290e311d6266c00e4165970e2d7458488c7156900763f6929f003a2d7a0afc00702970a94023412d80b60524005858d000e31845d38f0715ee2c4444787f5060202c4152812c8293016c091c123000d018663e800680b7001c0188bab16ea0184355838d18161e0485481d301e602e42c6805b18120f5c28785210a562ca468e87f9174200bc5d386a10f220424131812080c300c45cc8ba10d322ec45ba8a091756001c5888061005e2e9c3c8838d0b1a1fd40798af700520c0409f890d203e23ac43b8f8b0b2e223c25384a511b625ec5948a9506de29e44828472827f00c458880f315ee0c04014838d0fea16345d58ba10f221a640038b65030a243443b87e91f1625ac2528c1711ae11c46fd89c905820c8c1d780b881e700c400383e7017101860188b1117322e8434c8bb116ea28245d58007027e0e340308dcf111e16345c78c6116ca2ca445d815f0c0a1fe48d584830162336c4758235094e00144ae892912d603d40798af70bba05dc111413f80622e845ba8bab000e2d4c6e78b6500c22e3c6308560826b1dd462d4133988a001a072c5871cf900763748b8916162adc0608301112e1fa46a58c7b1966235c30b861b0b4627dc0fb89d1003a03940864123892a1df464483f31a2903160b284428107161c3f6884b133618443068cbd13ee2edc14981f08063001c1c6801f195631243018741010600c46058135029218e4680822921c60b1c14385810246287c72c897f133632e463788eb132a0c24188830f16122c0423d8aa48063020c003801f035e0f9c655838d006210bc0328175178a0d642c08133027e031456c8b9f1ca22e9209fc0070062007c09987b3010632ac0d7838d085e05d40a585d30b02012c1f38065178a0d640b78c8b189223f4360909f0d8a151c11687ed1336266401e8cf90ca62492062c829018904ce00f8083000e32ac0d7838d006210bc0ba814b0ba6160402583e700ca2f141ac816f191631243a086030ed6)) (q (ReplayFast.packedGroup 6 0x8844ae88cd08be236c4bc81ef013e0ca4043827901aa292205ec01117421074008800b03da3c1c5d38af704e202541c68b991412051c33980010f5e02d456d806d16a62c4441a86eb137226f405e8b2901362af45ba80ed0b1a128413740bd8776028c46d896b04fa497c434840703b20d3c1128a6c816b09c41c681f50dda3344110405781d2015c4d889b3016a02f4468897b06420b4c60140d59412172c2e48abd16a60dc414c40afa05e0714037906100d609d405780d484433afc0bc409580222bdc031800b04e23c1c0178221171e051c1c6860916ea16340bb808f114226ac16f80e902620ebc1dd83a7038d000e001809481cb000c072410980060422122c003048904ae001812a85c7000c25842e180060e72003c00709810486001812085bf000c66b419d800e067204cc007013103fe00380fe85bb001c21842d980060dea16bc0072169032600180c8824b000c09240b1800602c204bc007012d08fe003823e8307000c0c14235800608d20ecc00303b10b4600184ca858f000c70442c58006113a123c003048d0b0e0018e788583001c42142ad800e0b12154c003101d0a960018cda852f000c75d42958006145a149c00722ad0a4600190c6850b001c6ec427f8006340a139c003139509be00187a284b7001c53d4255800e1e32129c00709650936001912e8497001c89d422d800e14f2114c0032355088e00184d88437001c2684217800e25d2108c007221d080e003834a83f3000c1254115800e04520f8c003255507b600392fc83cb000c88441dd800624ca0e9c003203d073e00383fc838f001c0f241c3800e071a0dac007036906c600381b0836f000c51141af80063ac20d1c0070cd906860018e068337001c0d04199800e19da0cbc0072205062e001890c8313000c5384187800627fa0c2c0031ac505f60018f6882f7000c7c54179800621da0bbc003112d05d6001889482db000c3f44167800621e20b2c00311d50586001895e82bf001c506415980061cb20a5c007175105260038b12828f001c5d74143800e2d020a0c00715f104fe0038abe827b001c5b3413b800e2eb209ac007174504ce0038b90825b001c5aa4123800e2dda08cc003181d04460038b9a81f3000c39540f380061ca2074c003100903160038adc8173001c5954011800e00445cd80b9103a2e5a05cc00700222e6c09380110016438c9618b9300aa02e4826806d210502e6001838d1a062db202ac0070405004600880550071027e2d785b50c0602cc02b4055800e050a008c0390022312c02a80b9071a027c2c684b8813f000c40e809e8187001c16c40b98072004405c805500720e3462580030d32030c475858d1b61030e18083ac8173000401c80550022312c00180c300da002c51f87af00221a64374838d0ce632e464780a319e630e482380c511d616345b88b45163602e404d8aae818b000c0f781f7001628fc1c68301060e0c6440285170c2a2904526826515fd030e0058a3f0022312c0018699071a32e46438acd1586163490240558072004434c929f000e01541c64011800e00440d840bb9b720bf469e8d3a8023001c08a8011133602ec036832d0fd902ee003800300162e8c51f90e3071a413456a8b6f161616346c14011800e000c0058b9d21c62e8c1c68cb900222b540368b6f16160cb40db40b980061ba465c8c3903de25dc13c89c9191e301476180b913420c1c18c8915003e185440240b9997a216470a80e881373a0c037906080bb000c520819511720172048c007000616344ba8b91026a2afa02ac02b0b1a2dda015c003000e0152004c1c300110006000802b17322ec40018007175e2d941c6858717421a645d5875515ee2c44180889710ee3e2c63d8c1713ca2a1428a408f80063c1c138887880c7001c86a402b800e00047a9800100562e5c003881d173500ae014800300020e342c38039005620745cf809f189500ae0018007071a161c5d1869916260c046ba4001800e000401590e880c3001c874402b80c62d945cc802b16a601845d0402b80c62d94000800700062ebc5c7861915ee2e645d08699071a002c2c3802f04e2352c43c8abd12ba321c56d802b008d01d672480c680c700a4003806316ce00047174063800e000410180010072000c003838d0016161c871806311d6312c0e34063800e0c041fe405780060c8c5e58804800300045cc8ba116ca015c5a98061800e2ebc1c6800b0b0e183c0178d3680af00045cc8b6515ee00a40038003001609c40178baf071a183c2c3857b17421a6400e80610182015c55e86e50dda173c56d8049098a1392030c007000609c41c685871c062eba02bc003071a161c5d0869901763d2442d403180062642015c2f90712096a00ec3cd0c3e030c639400180022b9c5ae87c516be1ba40058029000e2d9c51f8b5d0fda15ac4cd88211596028c00e401f80ae29044938a4d0ace118c24d84bc8003001c001838d0072002c2c390e300022e6c3078a3f258622544d88821100a2cdc1dd8b210822007c0b6815e803f001c001800117360e3400592c310422cdc01c858700da0b3404a4001803e00a4001838d001600e40008587065a183c51f90e3005634dc0af830115fd00ae0018587169a2dbc23784c91f1a0c5c87f40018006001c19690e3071a161c5aa84e117462ea416188710062) (ReplayFast.packedGroup 6 0x194494a824e80730e2423e80fe805b40bc2e480ce802f018c003c029002e051c00383c5001600bc5d3803904e228241c6805717421a845ba858d02ce05d44d588cd12f20b440748321064609e403086030c261854059820916a612842d985cb05c6058455e80eb0bb603cc0ac87990516230200bc02d000e00e4005838d00ae005c0a181230296030c09a858d0d42086400d816711b604b4466857b041204f472880c51b462eec032813f1a721084108406584121c342bd85cf009234343468e9503820b7200bc0070072002c1c68017004a0194057882102a6094c5978b3115fa2aa43508d4d060231ec0bb4065871a005c012800700160194410811502a62cc457e8b2d0d42019e37a812480cb0e340058039000e005c033802d00ca015a033c025104204540a98afd01be2b1a032cc570b9e15ec08f83270cd2070434a4017805a001c01c800b071a015c1048065002e208408a8aa9165a019c59c8b3115fa1a842c6830102c9019601680570412001c658806900ca0c9c037c82113c6011e59c8b3115fa2cb4563808705dd00b60038060803b18245ad400d8f0a37e403540078072015c0068b75162200741c6858d00162e9c1388ba10432236c0158abd000e023c5a9806d15b500ae5d0800b174e0e340458b531ade2b6c3878046803b0e340a38b8f0c122dd42c6800b005e2e9c1388b110d562e84350821905c205d449b870d128a26c408d809701d22af427583cb09860482006c039005600340918149026a0e342c680c30016052c350821911b6006c096806d01160314047813e80371bd413f400d805600e4005838d005a0094037801b001a2dbc5af8b0b156e2b543078301018203b4425884f046e08f46b9400d804a00743508075001a0c0472880d502ee2b2c0608c7b0c1e3632006cb01154a003456140759606037c566401d96c22ae40068ad680370e34012800b00ea27f41178b9d16be2c2c56a860f060200740508b4d1afe1c2c4cd818701460b143a9801a814307142bd85cf097e31a47ba825880eb0e3401280750116021c3f6899b134226644d18219183e33e4183830113b62c0c04dcb0115fe0ae4561408b838a15ec2e784bf241231a47ba86691776270c781407580162d845008b71161a2b5c04683010dee48243f6865117760ac4111406f805a00ac01c800b071a015c387806d01163bcc02381bb00ea37b40df404785f2277c1c4826b138608ba016c02b0ce600e4005838d00ae1ebc1048047011a00b403789fd16de2c2c5a68ab715aa0c040768d930e16010413f899913461aa43538bdd19f232cc15d814d021a2f3c5e6406f8d42021c3f6899b1342266445a8915183e33e4037858d18a2086449283010cbe2a9457f8ac3001f1284007406f810e1fb44d18cb3139e26645ee89a1183e266c5a28b03155e2b3413e830124be087c7288da500822a6c14e8595030207a4600402d808e00ac02b8209007200b4779806f16462d3456a80a3239901be2e5855f18d201bc2198c9f038a00b40058209011a0e3435080871386110c1d78a6300d629ac14f838f103636e433e82d50b66033410a80b3039a0c8c46988cd183e2f740b386df1bee16342ca85930a8227b45818b1b01ce0cfa046cb9d14022dc45868b4f1c5a2b5c21b87ec808f00ac02b82090ce6107401c800b071a011c00b808b1de601d45918b6f16162d3455b80a30b1a03b444388db126e266c2e182bb0a7e2a4425d87ec8117022c387841101424184063808d1c3501d677980750b1a2d1458d809b155d01d610c88db126e266c3f686f5168a2bfc1d18aaa802f2e745b88b0d169e005c55c404785f21c3c2af8074805700e4005838d00ae00ac01280bd024604f40a4814b02660c0430286531f8a04fc09a81230ca605240af86a11ca205840c480c505260fe438782f90712011c0cf88cf043502f61c6800b00722f4401580bd0386009440f8b0715a2037e1808e50817b015c1c6800b00722f4405e81ed111a183c40f81cf0b7a0df205ec1f501bd00ae1c680bd024604cc329813500720524180838d02461634005814b00ae1a8410c802b02c2236c3f682930da6388c10140bd80ae0e34005803917a2076405e820f03ea07bc160420f83861a84043881f16d62c1c5a4858d024907d6208870f05f20e24724820f018d07660ec81c3071a002c01c8bd103df1a8440f81a3039e16f4559830101da08d20f6c81f0386068c0e381cf0b7a2acc350858d1acd07667118056837f2c8c3508b19016a061a0ddcb2516c239fc6a740df8e1e0be41c48e49018e1e140df82c901be207c0e382130505035655b8aa11ca22ae2006c60f001902f605e87ed103e084a05ec99b1332028c67c8341163d026e051806793363b0a00dc60f191e091c00d83cb01d100b6104809b005a013c03340af80b604d2007c00f0082087415a86e080cf06f40378e99015d00b62e5809b038a01bc0279061015e14043bc82f700ce00b205acb230dea2c5a047c3010959021e37b86f51591015e0088147017a0f1400581ed1e0e2e9c57b8271012a0e345cc8a0900022e8405a8adb010e1b943758b530af617246d18bbb0d1a1a543fe8603050e0bd43ec8d110f1e00b402b81bb1579021e0088ba1028e02f41e28b3f001607b47838ba715ee09c404a838d173200045888b750b1a023c0bd885902ea)))) (q (q (ReplayFast.packedGroup 6 0x8c01ecd8700160e3440f8b5b0b0e00f2011c02301464134196806d0385028e005802321c62c8c1c68b0b0fda0c244cd81650b1a2dba011c0a3209a008c3f640af8002267c19583e30d9a0aac2bd80af08262eec8a740af8002267c19583e30d9a0a9c221857b0b5e139433f87bf1035008e00080a3209a207c00590e3147e0e344cd89a1133232e46478977183e2f7467c80af0ae2033406f811d208e0cfc2c6829702ce0c241888aa5161a2b0c0608da704f22a1c3018a911492008c073c3bf01d1037e0008571209a32e46798977083a002c87187af071a039c78d80df011a02f461c830904f2000c132801b14f2165456681eb1075039e0008571009625dc65c841d00160e342bd85c901be0c240b2858d159a2db410f8d97208d037e1c68aa5161a2b0c5818da704f22a4420540cd800215c457d8ac5154e2f8410f878f019a0fe42b440cd871a206c58d8651109102be4cd8cb919e626645ee897700160e3402a8b1f17162b4461c827903d63f04583803d1cca16542c980e68147207c051832d0dd201b45c340a38fda000417c8383103e002c8718a3f071a266c4cc8cb917ba028c05780cd0ae2033c81780c1061239940b282150b1a01645338b6c819f488400040cd80160e34063c03d018716340d140af8002002c51f90e30146266c65c8cf312ee232c647881f0f5e0e341fc85f1075e03a430180af0ae201b405e80c10612101c0b28273003616542ef8b6d16e2056461c827903a20e7a060c0731ee245c205ecaff168a00e455540af92ee232c01e8b8b160e16542c985df04f2101c1cf826702b1028e00089a1183e266c65c82f90706071c590857100da30e40268b1703ce094410a86df09422c6a04fccef0001026618289e8812b133456c4087810e2d343858ad4812744144db848c81070ccc00040759b6a000202bc00116461bdc3778ac500a62c9a022c067025900e618480ed0fda266c4d0899902ca307c5ee8cf90b22163c60a8a9f0576101c1128a3114ca1b6472d879706ad00a61de80e8802f161c3078515052e02dc23d40118002081c0ff902f04c1001e18a8001800e065c014801117420e340038bab15ee051c000801716ea16345888301008a2e9c42c818512d62b6c0ed8b53007211f4041860f16c901160088017008a2c44208838d174200045ba858d15ee051c003803700ae2d943078083038a01d404a8bbb05fa024c221871b07aa41846e880f0812b1eac5fd40938b9e07141c68bbb05fa08e434890130012149c16e408396ca0c045ba8abd1a9a03b44948bdd19f201e40b3407580222bdc58883010822001c5d581c5071231b401c83d516a63744378809880af01142088011002e00dc57b8b1106020e4c1c68ba100022dd42c686ab000e2eac20e8597205e32c404188f7157a24dc49f8b5301da09cc47186f1094201d466683511a761ea4409817f037a1a4c204855b0afe23c4790850f120a11da022c38d00222e84000801716ea16340038bab15ee051c59480a3077625ac02280a5174e1a84225929914ee02cc4d58b5301d2183c2288b64808b00440a38af71652028c4b5893711b622cc1dd83031742000400b8b75071a001c5d58a091622024c5b2860f1262025456d8349043e303454f83f9080a101c02b878f0f261ed440d88690486194442a85f70089015e6fd8056812b00445948af70606051c1dd8b75071a183c4988abd038a2c44051893711b61634504800700720e245a9819d07f2313454a86a308c20792049c011002e2c440a38af7014624dc46d83bb06060e345d0800116ea16345048007010640bc0498abd01da219c60a8ccd11ca101c1128a651ab5024e3b78b11174207140478adb181a0fe453586c90d9e122438d408f85e639249138d3b1e1d020e588838d0b1a23dc5a984a11ab62af40e285cb196201a479f400180222e841c6800717562bdc0a38001012a2e645d885970d321d540418b1116ea0c042c68165044205e40bd896b03ee25ec0478ba70126076c3c88109034207543178472811f001c0088bab15ee020c5948b110d320e345ba858d060205944b58157028e1d540bd845f14c22b6c208841d011e2af416380750f1e34ec36c817f094e040a047c5cb18da0ebc04f4083828e1d5434c838d14120c0c05183bb126e25ac5ba858d044205d40bd816d03ee26c422f829511ae03a419186031c2202cc52285b10b92172c5a980830f2a123a041cb7515222af202bc2a30dc100de1e9896e8023001c02b815f028204d409d86ef01860e34091858d00220b3406281490fda087c4cd8999006e05945ee8793055e0d4a008c007071a015c091858d002e0504061813b026a1bbc0af82330052052400886ab00ca04b401c847d027e04f43f6808313361a940b240658dde006c13487ec80af005c003881d057e06c402b8abb00ca2b6437b80af13322f74587808f16e502be0038abb06f21fb2032c007057e207455d837900220e345878b73060203b42c6894d16a211f45b1860f020a353442585c312521b440b34057800e2074502838d03620afc5b9858d00ae0b3456c8b0f0602019405180ef036a104403a80a18f1e0e5a03acbfb047d019637b8d8680af001c1c6881d16e6163400b8a0503620afc0148b0f00220c0401c814516a21fb44cd89a11332028c60f8cf9036a31346a284110552) (q (ReplayFast.packedGroup 6 0x2e7c5b18b511976266c4cc8c6f19f214545b980b3140e20640718128811b20745cb8b9f164e2d8c5878b510c1e01962c383090499016640e800f1762010c1c68b97173e2c9c5b18b0f0d32161c02c4043801e010c412405f86120192024d1cf0001010e0008041001e01240d8881d1782010c3f6899b13322f7402f40438002003c40e8a05009206c45e081b50082005c0468abb03361a840218b0e80bf013c1c68b27161e017c18480750b7e03ba046c00109120dd4748405f973e2c9c5878abb15b20c242568b728093003c5d8881d00be01243f6404f8002172c06b8385038a04bc4e2804e80bf0e345cb8b9f164e2c3c5a8830901922dca024c00104be003c5d8899b197233cc5cb8b9f164e2c3c55d8699008700e45b94041801e018a00dd03d0d8e147c04940178002035c068400f801e04d400d80c5002e050c005814b0d4202e41c6814905221634091401b801e005c0a181350016052c35080b90036052416b8309027e0e3416381228037000400781350016052c350838d070e006c021820b0e1e354c0968e8b06762fc409e814904b6010200dc01b001e04d405c838d02220524184803d025a032409140418b0e32ec0b38998807b00041c3857b0e26173c10080491b46139422b91a517761ff468f401b80c2005e00781350172005c00d80c50dee0524184803d027e002c0a586a102be1ebc01c8122803704d40a483090016052c350838d00da04b400d8122807b0004005814b071a03042b8803d0189005e00781350172005c09681330dea0e343f6899919f214dc0914017800204cc09a838d005204fc00b8053018a05241848a4f024500f602f813c802f00a4005838d02920244091400f80160e340078041011a005c05a81150dea2aac5968b4f15fe2d14350858d01da060a00bc041001e0264000803d002e15ec02086e51b862eec485408d80020104372801701360232051c1151042055204dc001002e003c02080430133045437b8821158d023698380868083003c00587af071a010404687ed1332268c5ee8cb3139e246c04c809b0d4203ca04dcb0d16762dc442f8ab881332c9435080f0811b002c007804100c2005c3d7838d04121fb44cd899918de2f7404c891b0186208459d86a10145010600780170016010402d808d022a04041c686a101e21fb44d08999183e2f7467c91af05ce16342508c4d1a8a006c0338d95057a197c18884fe80b70004387930680af42c400040418002003c00b800b008600f4104805b071a00943f680c3133626645ee92e901fe086201ec061001f000400b800b071a1074029800f0dca015c0438029007a19cc104857b004a03540208ad5045e2c2c5af8b6f0612183c076809b110e236c49b82bb06a606b429f886304762274086810f017e06ca04dc001071a08240128c6f0b3e117c62b90d30d8e4214235806a8083009437286f715ae2b0c5658acd0d420c2430781e501da117c0b1826e807b003c01e86f7038500f6000801700a6274a014c25f0001003e000801700a610741c6800f16462b540148ab7007a19cc585830901362d346c980411332268c5ee8cf919662dbc73a814d01da2a44202865d1295026e0008b0b00522adc029838d0e1a08242bd8b5f004a183c5b787ed01da43fc4cc845f19f2357c15b403d801e070a014c001070a070c0e2822f059211146e38bbb1b72153434787c70d8d003e000801700a6107400587af071a00f404d8673005202343f686a1134226644d180f1116a245460f8bdd19f232cc4e780bd04fa031c007803924be0cfc5668407043e0104120400f9586003c58140c795422a940db8aae8053000404d803d002e014c005838d041200943f6899b134226646378c8f183e2f7467c80990186035406386a1043223f4184830f062231445488b011586183c6c68da7017e21a452c8cad00510356552830901a9031e5868ad716e20c2425640c3933631bc04c802501d62c6a04dc00b071a1fb44cd881f018d00f6000801700a6002c01e8571011602343f686a1133626844cc89a318de307c04c809a807b00041c2801700a6002c1c6825f007a326c039808d0fda1a844cd80f10612030c0b24017802e037c081c1270dd2045206fc017022a361c06f800b002e438c6478c6f197228fc1c6802502ca045c1878821166e2cbc12990472416145409c80e8801f2a4400740df8fda26645ee899b0016005c06f90e3071a46bc2c68165022e03fe18483ac81bf1fb40058a3f21c6005c03080230f5e0e344cd8cb9191e33cc06f80f101e72084051c0a315f903c657d8b1b162e163403340df80461ebc2bd8da317763b6430180e9104208b458a80a3966200e45544023938a000200bc017209a0cb403681c3002e4134196806d0dd2444a00bc0230016438c1c6801716462d7c2c38b0b00b30c240b28d86802f1fb40058a3f0046028c02c90e3071a266c4d08999134632e463780df183e33cc04d802502ce23f40758309154a2c045618a87002d03ae4cc8cf915f62c9458c80cd9b3e091204dccf900160e340458025011a059c47e80cd06120c4404d40cd95f6019c58b40598fda0004060806d05f20e0c00590e3071a266c4cc8cb919f2037c61c81e700b203349638651004a4a2c8ea830902cd037e5908b09202a2d72066c001135e08c2060c00105f20e0c0e28a928147) (ReplayFast.packedGroup 6 0x8403880958016065a038c00f003a024403e806f820a037405c4055881a09ec0904021803a00841c68821032e045459889e31552002c2c6907b02a62bf43f680ed133626844cc8043048e307c67c830d0872497c5488a64807f0ebc0414021801e024403e8133004200fc067838d020a00540c8811680430084085401d80aa00740cb40498c060122022c1250129007602a800f0016007402d83f700de052c0a4807100e604d4125812300761a84022406f801e007402d800b00aa01c4037803b8b9e15ec0ab8c570f0a035c06181c1023e1a5c0b78f98800300ec000415783f600020aac819000100fe01f8000829b131c0004107820e00020a2c5f10001042e0858000828317cc00041398ae20002099c75d000104be15680008253242c000412786ea0002090cff30001047e7ee8000823b297c000411782b60002029c0530001043e14d8000821b09b400041059916000203dc07b000103ce4cf8000804317f40004005800a0002003c007004103c68fc800081df37f400040e7a13e0002072d11b0001038e71c800081bf415400040d9a10a000206bcfbd000103567e1800081a73ec400040d19b960002067ce5d0001032e6ed800081930f9400040c781b20002061c0d30001030619c800081730cd400040a787b20002049c3db000102461e88000811f0834000408d840a000203fc20b000101f61c1800080ef0e14000401d801e002c1c6805500e201cc2c0801d027a057c088814b01e6052409a81230dd201da00ec00f00e201cc2c0800b071a015400e83f7209a20840a9811513c62cdc5988afd165e01de94f824500ee266200ec00b147e003c0388073071a015401e801c80e7000406b91cf0cce3c9c6fe8d41142a205464e407180aa0182032c6e91cd1015e89c800080ab000414d800e804f00041c283d1071a322c2088ff30dba036c19d843d01a606e4065401180020be41e88c8b082246a2007c00f002203f4007801107ee00440cb802700ae003a014c0010442059c0f3892924860cea013c00f004e00441fb4027804e003c008805500e203cc1c6800b034a28fc0148091022d00a60008055001e00440798a3f0052069403880d70b96199c2d985b511ea180c22f83af01d226c44b0917114ae22b202ac011032e004401e80608053004403040278022065a00ec11510422cdc5988b2f04a63bdc5964011801e004472c8011001e0414008800f0052000400e81c5001e0044013811f04be04841c6860f0b0e064c08083590016021c0b5836b13b62c0c5868b0b0d42128407585150b3e02cc230812901c60b8c7dc8311014e0c3c10e883f179a03c2013c02700220e340078017016a064c0638121084e0dac566858d0ca620a456c800b15ae0b6456a40278022003c0828011001e009c014c81d0239009e0078011004e047c0148121071a183c2c38a1d00160a140b5836b16122c342378d3514ad009e000825f009e0076008800f103e031a008c001001e007407f801100a601ca008c00f003a03fc0398027001e0074893838d01fe004406a860f0b0e002c0368a3f01be34dc0868aaa804f003c00e80ff103e030a00ec011003a015403e8027017204ec0a4830900c600040e2838d027a161c1058005026a0a4c0c5814b00321b3c04791050126465c5dd868e804f0004008838d003a001402a800f06b2082c03e8065004a19cc0808233036206d440e8b63161e2d445b9860f0612128403f8913126e25ac6cf8a070626009c1a282b124be1b840cd878f047e0ccc0cc8dcb126a421203fc001041603bc08781ca80fb00043728d5880cb00740314055800200141c680e70002001400e8011011a0e3200ec001000a00441c680c100a6007405c8111027a04d40a4812d02660c24072401d871a071c00e81c3103e01540e78b5b00ca2d22008c001001e00446a9805300f900460078011024e01f607f8073903a01f2008c00f06b2049c06f80ff01a2449c40f80c300da013406780c900e600048178e5d00fe0044713847f04562eea064c38d001e0db41848aab01922aba093c001071a001409380e78172044409a81230292039c09641278002008c002838d0386207c0e781c700aa068c0738b48824b1bbc849412195920dac57f411fa2b62b2a08ecb0f06d62b62068c0d1001d046e00087111ab1043e12a8dd080e30574038410d86da2bfa082c0c506d6052207fc14906da04fa079c14306ce052202bc35900ad03c60038c6f11ce05946c6817d06220c3c27940eb925231bc053816681cf0c2406440df956e0db458540d596020db455640d1954e0db457d40c795a20dac58340c3960e0db455940bd9d2e000204dc00117b21b1c3678375205e16dc2d7807b07160cbc19884fd013502d600083850b96326a04dcdf51eed02464108b2d166e2cbc63b8afc80f318540734071965a1c0459b401d8c1e007202fc0010e4601fa02cd0d3000101064d880e880730bc4038400f80720104091800f017204fc1c6858d027604d4377814901da0c24021c7ed1336266403c8164808300e400781350172065c09d815f071a00a4096814900be048a01cc00f104a2074000800f00860164020838d173e2c9c5028b631576161c5878b7300721b9437b8d5915b100e607687ed0072266403ccbdd19f201e2020c81d0002003c0208029038a0e1402c8043071a))) (q (q (ReplayFast.packedGroup 6 0x4459f801501fa2af40768183173200bc30186150c26005c5a986eb09420b8c6ad8fb9061a10e41858937068e089c4ae88f912ee01748048a5704f20f1c1468463085206a40284017802600440ef4015800600241c68b750b1a004c0088b3f1742002c5d386a1005e01cc1528b2913560ed402480e880270184008c00300160e345d0801100a62b6c0098b1116ea163400a80171176043c04881050822048470b80dd023e03bc6e980390501005e0018ba10022014c56d801316222dd41c6858d002a002c5d384e90056236c00e4015800602d41048e011579004e00180110d561074005802f174e0e343d78013002a005c0878091020a104409080dd03c2030200bc003001200345888b6516ea16346308b8f0c122e843508b2911760a9416c8d67045207940ba823503f226ac4a984a705d6251407a807901d219e4165844c802b000c008805315b6002c5d38ba11622005c45d810f020a104400a8120802f0e34004800316ea1634350885905c2236c00b801d895a2af2009c1c9258d004600480031742002c5d386a1005e0e345ba858d00222c440098b650c1e0384045806d157a2b6c076821f06d2044c00cc00316222ca445d8a9f11c605b2009c00300222c441c68b750b1a2e645d0800b174e1a840178139157a004c56d804b0dda03ec5a985c90af61b3407980af05660cac22f80d905420aac0bd80e5010601c445d401380062dd40088b11157a03b41c6858d00162e9c5d0806d16a60b8c45d809108220512008c00900060e345c7860918c22dd42c68b991742002c5d386a100222b6c3768b110026043c0828abd026234fc6bd82de80270024001838d171e18245ba858d005e22ec0ba8221128a07cc0f582df088e025a008c00318c20e345ba858d1742002c5d386a1002222ec058800505c1003e12e81f0801b000c5044009828e000e0018009026a1bbc37b86f502760314006812c8013000c0098099000601140058087001e0024372801d01220414208812100320374060811f01de07846e982f1258e377c0e44019803a003c10480159bd2019a009c009001e032c0cb8009001e032c00180a3001b002400780cb003a008403f800d018203748fb80610af62eec094400d80061b9400780a701260032004c0030012040c001832d209a2ec4007806d0021002600181110dd204d2001c009002604ec0218009002604ec09a815f001e000c08280cb00ca03143f681491342307c5de814b003206ac3c783970245004e004800b024600740048013027a03fc3f6899919f205240a5838d0b0e04d40af80cc802700540098196802b00240918003001e004c0128021002a035c2458009026a0524062821f003a012c0a586a1028604fc1c6858d01da108c7dc812d092e1c34799402580260252004c0250012065a012c009003a03f4012838d00061fb44cd8c6f005a05340598515031900b600e8009001e03f43f689a31966273c00180d70eee027c62b8821008d00960128009032e003c0018021002a035c3bb80610c6e041a00ac00f000600741c8802d071a053406f80c7011a005425582cf015900561c683a5074e0a0405680810029009604a8009801e0e34001801d0122041420880cb0242012c03480db0026019406e811f018203bc03d81e11ba60214040808f00120094221881b002a01ac3f686510d0a1a0c33f8417134226647bb8fa7183e33e449280f680f7000c00780cb0141004e001800f01961044090806901b60414048838d011e34f422181690026005403d80ef205e27ec035408f80c601a60078411024204140488003003a002c03480dd023e03040778dd303c2206c04282f10a02072434280090f0a4572034c00b001e10440908105071a000c00e806702d206446f48785002600540a08137050201ec07740678122110c28082f703c203040638d2e80cb007400780cb1cb100b6034808f01a9008603f870f013e33c43c280c701c5000e00e8021022200b4001813b032e04d407f929f133604444bb800f012210441d2825d00ca1e4408c4065803a003c08280dd0822024405c814a805b0084001802d0276010e4158142805b0e3400780910042044400e81350d321044032814901fe048c2c6804300ce052c09680371be600b2032c06300070084005814b003a04fc09a838d0006050c1bf81490246010e0108111003a04fc0af858d01da4a7c02189a113320c2c21c830d183e33e4548806480070e3401081350016085c0a58111003a04fc0af800f012210440a480ff028a048c062858d01da087c0018397117e3ee4185830d0f3226645328cf915210086085801d0042028472c8821071a00943f6899b133232e467c8cf30186003c00e81138122041420880dd02421b74060410b803a008400780a11cb22084085839100c2054c5638b3713c6011c391860103ce0352085c0210142438c51f800f0122104409086dd0182031c007841102420974082801d014239641c687ed133233e408581150f1e206c6dc866b04ee044a08ac9a1183e266c4bb80f91ea9042e40f801d0b7a05ca050c81d001e002c412806303622b64502841100aa2c3c6dc80a116e5033e04881050822037405cc0371be6042a038c5ad1d1a0482010c02100e2007405c80fd071a1fb42c0899b133232e467c8cf31042030e08a8153165e2bf40668b308173) (ReplayFast.packedGroup 5 0xc004838d1742004c5cc869916ea005400b8b650c1e16343aa8349004e01dc45d82a5044226ac0f3803f01d1005e001838d0b1a2c4456d821f002e013c70b401780060e342c68b110b921c8c079812f00d62af41b480ed0032104401b40158002018a009c0030012002c1c68ba100fa004c03f807502362d945a985870c1e1bc45ba84a10106055407880d1075e02cc22f81cb0062244c3dc84bc802700040058009000601f4588838d17422e645d887550d32018c5ba858d000a2d4c38a8012800b000c004838d16ea163403e800500be2d943078015012201ba00ac00b000600245d086990eaa22ec152802913560ebc07440138d5a12845b28023157a01340768d5b1f7224dc10a8cb914ce095a008c00108fa12242e4809b024e374481780c70b61002e0008003175500060018ba1071a002c5d3802f00222dd42c68017002a007455e8013003e2ca40008e1718ae035a00fc009001a000c5b2860f0b1a2cfc35083b505a200c44d889b3135626d405f80b7125a24e40ba897b0586063c626830f0f322964028826309de0562009c003003a2af400a8017002600445d0800b174e1a84017838d0e1e01fc58880fd003e22ec04f805917e21ddc07380e30c9205c402b8817128100760018009002a2d9400b838d16ea16340098011167e2e840058ba70d4200bc0808b11003a2b6c0958b2900762d4c25086f9204a35bc21c80eb12e20c2c4d58515013a022416883c702a1007602d8016802b000c5888013002e08245a9838d16ea16340088b3f1742002c5d386a1002a2af407e80ed01f6060c56d80211651005e0048003001a0e345ba858d0026004459f8ba100162e9c350802f1732005c5b2860f01c2007401e8abd162203f4076801f061a0c2c01289b1125a237449c81dd0b3e02ac0d68c4d179a11a401a4025800600340048b650c1e163459f82d1078e0f242108195051e3c7c4948bff17ba33e460186d706a9007e001800916ca2dd459f81af058e26c421082d0803b0024001800d071a2d94307858d167e2e845d386a1005e2b6c3768b1103ae087c00e89b112c223744b6817514ae497c62386df061a0c2c23481a714ca100c1aa401d800600245b28b3f17420b441e383c908420924186830b051e259452d4017800600240068b99071a2dd42c680130ce6004459f8ba100162e9c350802f0f5e005455e8b1101fa03b40c18b29003a005c5a986eb09420b8c6ad830d08720c2c49b895d135624444bb8c0501d209e41e383c9003d005e00980110af6172400b8723205e035c0fe8bbb0cb61a5420c92071f350076006800900062c445d0800b174e1a841c68b750b1a)) (q (ReplayFast.packedGroup 4 0x1a843c88005000e2d4c007841103b604844b5825d12ee03e2007c00300162d4c37887910d420e3445d8b750b1a074a003c0090002002c0018ba70d4202941c6800715b60d24668800e800f00040018009014a032c08e803311760ebc5b285870c1e05d402040058012000c0008ba1001a2e9c052838d17622dd42c68015001e2b6c003807d000a0244208812121161c5463681e303c22622007c00b00062c443c886a1030a2f8445d896b082204844bb800e800b00040018015176200145cc40078002000c004800b071a2dd42c68bb117322e840068ba70f221a840528b2911760a940ba8109044226ac4bc826704c601e40d084eb000d00360008003071a2e84588801315b6005c5ba858d001a2d4c38d80fb021a2af403b80d3002a02d40e28117017a1db400d400d8016000c0008b750d562b6c1a4838d096a00445b28015003a2af400680910822015401b80ba801b0024006800300162c4407683690c1e163410f8b2900322a7c35286a311b6237c4708c6f0152261c44f8c95107606b462682890f2a01440a7851305b61ef200ec077038a045c00e80c901b2121c2eb85211ba2347200ec00110fa020a008c0010022018a00bc00317422c440098adb043e0e345cc869916ea163400a8017003a2af41b480ed019e006200ec00b0002) (ReplayFast.packedGroup 0 0x1032e0004004800b00062e8400680a5174e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h44 h58 h64 h123 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3173 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3929,Z875,Z875⟩,Z1539,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3997,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1725,Z2466⟩,⟨⟨Z527,Z3629,Z527,Z527⟩,⟨(R u57 Z1220 57),(R Z4066 u91 91),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,Z2661⟩,⟨⟨(R u7 Z694 7),Z3823,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1395,Z4136,Z1395,Z1395⟩,Z2061,Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3277 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z909,Z3947,Z909,Z909⟩,(R u64 Z1591 64),Z2351⟩,⟨⟨(R u1 Z376 1),Z3486,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z4015,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,(R u57 Z2499 57)⟩,⟨⟨Z569,Z3670,Z569,Z569⟩,⟨(R Z1291 u58 58),Z4083,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨(R u71 Z730 71),Z3862,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1462,(R (R Z4155 u115 115) u124 124),Z1462,Z1462⟩,(R (R Z2140 u44 44) u58 58),Z2835⟩⟩,⟨⟨⟨Z161,Z3323,Z161,Z161⟩,⟨Z975,Z3963,Z975,Z975⟩,(R Z1636 u128 128),Z2372⟩,⟨⟨Z437,Z3525,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4032,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1824 u44 44),Z2580⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1327,Z4100,Z1327,Z1327⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨Z778,Z3896,Z778,Z778⟩,Z1492,(R (R Z2193 u44 44) u59 59),Z2888⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3375,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1006,Z3981,Z1006,Z1006⟩,Z1695,(R Z2406 u63 63)⟩,⟨⟨Z473,Z3578,Z473,Z473⟩,⟨Z1184,Z4049,Z1184,Z1184⟩,Z1849,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3778,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1379,Z4118,Z1379,Z1379⟩,Z2028,Z2776⟩,⟨⟨(R u65 Z824 65),Z3912,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2283,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R Z3933 u124 124),Z884,Z884⟩,(R Z1558 u63 63),Z2332⟩,⟨⟨Z315,Z3434,Z315,Z315⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,Z2476⟩,⟨⟨(R Z549 u44 44),Z3641,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1229 57),(R Z4070 u91 91),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),Z2665⟩,⟨⟨(R u7 Z703 7),Z3830,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1418,(R Z4141 u115 115),Z1418,Z1418⟩,(R u57 Z2072 57),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3281 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3951,Z919,Z919⟩,Z1608,Z2358⟩,⟨⟨Z391,Z3495,Z391,Z391⟩,⟨(R u70 Z1100 70),Z4019,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1768,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3707,Z576,Z576⟩,⟨(R Z1295 u58 58),(R Z4087 u124 124),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2721⟩,⟨⟨Z745,Z3868,Z745,Z745⟩,⟨(R Z1478 u125 125),Z4160,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2156,(R u127 Z2846 127)⟩⟩,⟨⟨⟨Z187,Z3331,Z187,Z187⟩,⟨Z984,(R Z3967 u115 115),Z984,Z984⟩,Z1640,Z2378⟩,⟨⟨Z448,Z3551,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4036,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1831,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,⟨Z1334,Z4105,Z1334,Z1334⟩,(R u71 Z1993 71),Z2757⟩,⟨⟨Z787,Z3900,Z787,Z787⟩,Z1497,Z2260,Z2895⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),(R Z3985 u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R u127 Z2416 127)⟩,⟨⟨Z480,Z3593,Z480,Z480⟩,⟨Z1191,(R Z4053 u107 107),Z1191,Z1191⟩,Z1854,Z2649⟩,⟨⟨(R u70 Z661 70),Z3784,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1383,(R Z4123 u107 107),Z1383,Z1383⟩,Z2038,Z2783⟩,⟨⟨Z847,Z3917,Z847,Z847⟩,Z1522,Z2299,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3210 u122 122) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3939,Z894,Z894⟩,(R u127 Z1564 127),Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3445,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z4005,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1743,(R Z2484 u128 128)⟩,⟨⟨(R Z553 u44 44),Z3652,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),(R (R Z4074 u91 91) u124 124),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1912 6),Z2689⟩,⟨⟨(R u71 Z714 71),Z3839,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1426 u91 91) u124 124),Z4145,(R (R Z1426 u91 91) u124 124),(R (R Z1426 u91 91) u124 124)⟩,(R u57 Z2080 57),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u64 (R Z3286 u63 63) 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z950 u91 91) u115 115),Z3955,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1618,Z2362⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3508,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z4023,Z1110,Z1110⟩,(R (R Z1797 u107 107) u115 115),Z2554⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,⟨Z1312,(R Z4092 u107 107),Z1312,Z1312⟩,Z1952,Z2730⟩,⟨⟨Z761,Z3876,Z761,Z761⟩,Z1482,(R Z2165 u105 105),(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3339,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3971,Z998,Z998⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z457,Z3566,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1838,Z2597⟩,⟨⟨Z622,Z3757,Z622,Z622⟩,⟨(R Z1345 u59 59),Z4109,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2000 71),Z2761⟩,⟨⟨(R u1 Z798 1),Z3904,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1508,(R (R Z2270 u107 107) u124 124),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3388,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z3989,Z1035,Z1035⟩,Z1710,(R Z2430 u107 107)⟩,⟨⟨Z487,Z3608,Z487,Z487⟩,⟨Z1198,(R Z4057 u115 115),Z1198,Z1198⟩,(R Z1874 u5 5),Z2653⟩,⟨⟨(R u70 Z670 70),Z3791,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,(R Z4127 u107 107),Z1387,Z1387⟩,Z2043,Z2787⟩,⟨⟨Z856,Z3921,Z856,Z856⟩,Z1528,Z2304,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u127 Z3257 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3943,Z902,Z902⟩,(R u127 Z1576 127),Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3469,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1079,(R Z4009 u124 124),Z1079,Z1079⟩,Z1748,(R u57 Z2490 57)⟩,⟨⟨Z563,Z3661,Z563,Z563⟩,⟨Z1274,Z4079,Z1274,Z1274⟩,(R u6 Z1924 6),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u71 Z723 71),Z3858,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1450,(R Z4150 u124 124),Z1450,Z1450⟩,Z2122,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3318,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z959,(R Z3959 u107 107),Z959,Z959⟩,Z1627,Z2367⟩,⟨⟨Z428,Z3517,Z428,Z428⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1803,(R Z2563 u58 58)⟩,⟨⟨Z592,Z3719,Z592,Z592⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4096 u115 115),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z771,Z3887,Z771,Z771⟩,Z1487,(R Z2169 u122 122),(R u64 Z2873 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z3975,Z1002,Z1002⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨Z466,Z3572,Z466,Z466⟩,⟨Z1168,Z4044,Z1168,Z1168⟩,Z1843,(R Z2615 u59 59)⟩,⟨⟨(R Z631 u69 69),Z3762,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1375,Z4114,Z1375,Z1375⟩,Z2005,Z2766⟩,⟨⟨(R u1 Z809 1),Z3908,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1512,Z2276,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3410,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3993,Z1043,Z1043⟩,Z1720,(R Z2457 u44 44)⟩,⟨⟨Z501,Z3614,Z501,Z501⟩,⟨Z1207,Z4061,Z1207,Z1207⟩,Z1881,Z2657⟩,⟨⟨(R u70 Z677 70),Z3805,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,Z4132,Z1391,Z1391⟩,Z2051,Z2792⟩,⟨⟨Z866,Z3925,Z866,Z866⟩,Z1534,(R (R Z2323 u105 105) u125 125),(R u57 Z3124 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3174 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3930,Z876,Z876⟩,Z1540,Z2329⟩,⟨⟨(R u71 Z312 71),Z3427,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3998,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1727,Z2468⟩,⟨⟨Z530,Z3632,Z530,Z530⟩,⟨(R u57 Z1223 57),(R (R Z4067 u91 91) u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2662⟩,⟨⟨(R u7 Z695 7),Z3824,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1412,(R Z4137 u124 124),Z1412,Z1412⟩,Z2063,Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3278 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3948,Z911,Z911⟩,Z1595,Z2353⟩,⟨⟨(R u1 Z377 1),Z3488,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1758,(R u57 Z2502 57)⟩,⟨⟨Z572,Z3689,Z572,Z572⟩,⟨(R Z1292 u58 58),(R Z4084 u115 115),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2707⟩,⟨⟨(R u71 Z732 71),Z3863,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1468,(R Z4156 u115 115),Z1468,Z1468⟩,(R (R Z2141 u44 44) u58 58),Z2836⟩⟩,⟨⟨⟨Z162,Z3325,Z162,Z162⟩,⟨Z976,Z3964,Z976,Z976⟩,(R Z1637 u128 128),Z2374⟩,⟨⟨Z440,Z3531,Z440,Z440⟩,⟨(R u71 Z1142 71),(R Z4033 u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1825 u44 44),Z2583⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,⟨Z1328,Z4102,Z1328,Z1328⟩,(R u7 Z1978 7),Z2754⟩,⟨⟨Z781,Z3897,Z781,Z781⟩,Z1493,(R (R Z2194 u44 44) u59 59),Z2889⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3376,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z3982,Z1013,Z1013⟩,Z1696,Z2410⟩,⟨⟨Z474,Z3579,Z474,Z474⟩,⟨Z1186,Z4050,Z1186,Z1186⟩,Z1850,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1380,Z4119,Z1380,Z1380⟩,Z2033,Z2780⟩,⟨⟨(R u65 Z830 65),Z3913,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2285,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,(R Z3934 u124 124),Z886,Z886⟩,(R Z1559 u63 63),Z2333⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3436,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,Z2479⟩,⟨⟨(R Z550 u44 44),Z3642,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1231 57),(R (R Z4071 u91 91) u115 115),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),Z2667⟩,⟨⟨(R u7 Z704 7),Z3833,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1423 u91 91) u124 124),Z4142,(R (R Z1423 u91 91) u124 124),(R (R Z1423 u91 91) u124 124)⟩,(R u57 Z2074 57),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3282 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3952,Z925,Z925⟩,Z1614,Z2359⟩,⟨⟨(R u65 Z396 65),Z3496,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4020,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1769,Z2541⟩,⟨⟨Z577,Z3708,Z577,Z577⟩,⟨Z1306,Z4088,Z1306,Z1306⟩,(R u70 Z1949 70),Z2722⟩,⟨⟨Z751,Z3873,Z751,Z751⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4162 u124 124),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2158,(R u127 Z2847 127)⟩⟩,⟨⟨⟨Z188,Z3333,Z188,Z188⟩,⟨Z986,(R Z3968 u115 115),Z986,Z986⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨Z450,Z3560,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4037,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1833,(R Z2590 u113 113)⟩,⟨⟨Z616,Z3749,Z616,Z616⟩,⟨Z1336,Z4106,Z1336,Z1336⟩,(R u71 Z1994 71),Z2758⟩,⟨⟨Z789,Z3901,Z789,Z789⟩,Z1499,Z2262,Z2897⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3384,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),(R Z3986 u91 91),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,(R u127 Z2418 127)⟩,⟨⟨Z481,Z3596,Z481,Z481⟩,⟨Z1193,Z4054,Z1193,Z1193⟩,Z1860,Z2650⟩,⟨⟨(R u70 Z664 70),Z3786,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1384,(R Z4124 u107 107),Z1384,Z1384⟩,Z2039,Z2784⟩,⟨⟨Z849,Z3918,Z849,Z849⟩,Z1523,Z2300,(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u127 (R u123 Z3254 123) 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3940,Z896,Z896⟩,(R u127 Z1569 127),Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3446,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4006,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1744,(R Z2485 u128 128)⟩,⟨⟨Z554,Z3653,Z554,Z554⟩,⟨Z1237,(R Z4075 u91 91),Z1237,Z1237⟩,(R u6 Z1918 6),Z2692⟩,⟨⟨(R u71 Z717 71),Z3840,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1428,(R Z4147 u115 115),Z1428,Z1428⟩,(R u57 Z2081 57),Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u64 (R Z3288 u63 63) 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3956,Z951,Z951⟩,Z1619,Z2363⟩,⟨⟨Z421,Z3509,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4024,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1798 u107 107) u115 115),Z2557⟩,⟨⟨Z583,Z3715,Z583,Z583⟩,⟨(R (R Z1317 u89 89) u122 122),Z4093,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1958,Z2736⟩,⟨⟨Z763,Z3877,Z763,Z763⟩,Z1483,(R (R Z2166 u105 105) u122 122),(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3341,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z3972,Z999,Z999⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨Z459,Z3568,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4041,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1839,Z2604⟩,⟨⟨Z625,Z3758,Z625,Z625⟩,⟨(R Z1346 u59 59),(R Z4110 u124 124),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2002 71),Z2762⟩,⟨⟨(R u1 Z802 1),Z3905,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,(R (R Z2272 u107 107) u124 124),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3990,Z1037,Z1037⟩,Z1715,Z2435⟩,⟨⟨Z490,Z3610,Z490,Z490⟩,⟨Z1200,Z4058,Z1200,Z1200⟩,(R Z1875 u5 5),Z2654⟩,⟨⟨(R u70 Z673 70),Z3792,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,(R Z4128 u107 107),Z1388,Z1388⟩,Z2045,Z2788⟩,⟨⟨Z858,Z3922,Z858,Z858⟩,Z1531,Z2306,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z35,Z35⟩,⟨Z903,Z3944,Z903,Z903⟩,(R Z1581 u91 91),Z2342⟩,⟨⟨Z368,Z3470,Z368,Z368⟩,⟨(R u70 Z1086 70),(R Z4010 u124 124),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,(R u57 Z2493 57)⟩,⟨⟨Z564,Z3663,Z564,Z564⟩,⟨Z1275,(R Z4080 u107 107),Z1275,Z1275⟩,(R u6 Z1925 6),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u71 Z726 71),Z3859,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1451,Z4151,Z1451,Z1451⟩,Z2126,(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3319,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R Z3960 u107 107),Z961,Z961⟩,Z1630,Z2368⟩,⟨⟨Z431,Z3519,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4028,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1809,(R Z2565 u58 58)⟩,⟨⟨Z596,Z3721,Z596,Z596⟩,⟨(R Z1321 u122 122),Z4097,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨Z772,Z3888,Z772,Z772⟩,Z1488,Z2185,(R u64 Z2876 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3359,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,Z3976,Z1003,Z1003⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z468,Z3574,Z468,Z468⟩,⟨Z1170,(R Z4045 u124 124),Z1170,Z1170⟩,Z1846,(R Z2616 u59 59)⟩,⟨⟨(R Z632 u69 69),Z3763,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1376,Z4115,Z1376,Z1376⟩,Z2011,Z2767⟩,⟨⟨(R u1 Z811 1),(R Z3909 u91 91),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,Z2278,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3412,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3994,Z1045,Z1045⟩,Z1721,Z2462⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3615,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨Z1210,(R Z4063 u91 91),Z1210,Z1210⟩,Z1883,Z2658⟩,⟨⟨(R u70 Z679 70),Z3806,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1392,Z4133,Z1392,Z1392⟩,Z2054,Z2793⟩,⟨⟨Z868,Z3926,Z868,Z868⟩,Z1535,(R Z2324 u105 105),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3183 u58 58),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3931,Z880,Z880⟩,Z1545,Z2330⟩,⟨⟨(R u71 Z313 71),Z3432,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z3999,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,Z2470⟩,⟨⟨Z533,Z3633,Z533,Z533⟩,⟨(R u57 Z1225 57),(R Z4068 u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,Z2663⟩,⟨⟨(R u7 Z697 7),Z3825,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1413,Z4138,Z1413,Z1413⟩,(R u57 Z2067 57),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3279 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,(R Z3949 u91 91),Z913,Z913⟩,(R u64 Z1596 64),Z2356⟩,⟨⟨(R u1 Z379 1),Z3491,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),(R Z4017 u91 91),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4085,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2710⟩,⟨⟨Z735,Z3864,Z735,Z735⟩,⟨(R (R Z1476 u89 89) u125 125),Z4158,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2143 u44 44) u58 58),(R u127 Z2840 127)⟩⟩,⟨⟨⟨Z163,Z3327,Z163,Z163⟩,⟨Z977,Z3965,Z977,Z977⟩,(R Z1638 u128 128),Z2376⟩,⟨⟨Z442,Z3534,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4034,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,Z2586⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,⟨Z1330,(R Z4103 u107 107),Z1330,Z1330⟩,(R u71 Z1988 71),Z2755⟩,⟨⟨Z784,Z3898,Z784,Z784⟩,Z1494,(R (R Z2195 u44 44) u59 59),Z2891⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3983,Z1019,Z1019⟩,Z1698,(R u127 Z2411 127)⟩,⟨⟨Z477,Z3589,Z477,Z477⟩,⟨Z1187,Z4051,Z1187,Z1187⟩,Z1851,Z2647⟩,⟨⟨(R u6 Z651 6),Z3782,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1381,(R Z4120 u124 124),Z1381,Z1381⟩,Z2034,Z2781⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3914,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1519,Z2287,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3935,Z889,Z889⟩,Z1562,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3437,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),(R Z4003 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1741,(R Z2482 u128 128)⟩,⟨⟨(R Z551 u44 44),Z3645,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1232 57),(R Z4072 u91 91),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1904 u69 69),Z2685⟩,⟨⟨(R u7 Z706 7),Z3835,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1424 u91 91) u124 124),Z4143,(R (R Z1424 u91 91) u124 124),(R (R Z1424 u91 91) u124 124)⟩,(R u57 Z2076 57),Z2805⟩⟩,⟨⟨⟨Z88,(R u64 Z3283 64),Z88,Z88⟩,⟨(R (R Z948 u91 91) u115 115),Z3953,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1615,Z2360⟩,⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z4021,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,Z2547⟩,⟨⟨Z578,Z3710,Z578,Z578⟩,⟨Z1307,Z4090,Z1307,Z1307⟩,(R u70 Z1950 70),Z2725⟩,⟨⟨Z758,Z3874,Z758,Z758⟩,⟨(R (R Z1480 u89 89) u125 125),Z4163,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2161,(R Z2855 u115 115)⟩⟩,⟨⟨⟨Z189,Z3335,Z189,Z189⟩,⟨Z990,Z3969,Z990,Z990⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z451,Z3563,Z451,Z451⟩,⟨(R u71 Z1152 71),(R Z4038 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1836,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z618,Z3753,Z618,Z618⟩,⟨Z1339,(R Z4107 u115 115),Z1339,Z1339⟩,(R u71 Z1997 71),Z2759⟩,⟨⟨Z792,Z3902,Z792,Z792⟩,Z1500,Z2264,Z2901⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3385,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z3987,Z1032,Z1032⟩,Z1705,(R u127 Z2422 127)⟩,⟨⟨Z484,Z3598,Z484,Z484⟩,⟨Z1194,Z4055,Z1194,Z1194⟩,Z1866,Z2651⟩,⟨⟨(R u70 Z667 70),Z3787,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1385,(R Z4125 u107 107),Z1385,Z1385⟩,Z2040,Z2785⟩,⟨⟨Z850,(R Z3919 u107 107),Z850,Z850⟩,Z1525,Z2301,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u127 (R u123 Z3255 123) 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3941,Z898,Z898⟩,(R u127 Z1570 127),Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3456,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z4007,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1745,(R Z2486 u128 128)⟩,⟨⟨Z557,Z3656,Z557,Z557⟩,⟨Z1269,Z4077,Z1269,Z1269⟩,(R u6 Z1920 6),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u71 Z720 71),Z3841,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1433,Z4148,Z1433,Z1433⟩,(R u57 Z2083 57),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 (R Z3289 u63 63) 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z3957,Z954,Z954⟩,Z1621,Z2365⟩,⟨⟨Z424,Z3512,Z424,Z424⟩,⟨(R u7 Z1120 7),Z4025,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,Z2560⟩,⟨⟨Z586,Z3716,Z586,Z586⟩,⟨(R (R Z1318 u89 89) u122 122),Z4094,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2742⟩,⟨⟨Z766,Z3879,Z766,Z766⟩,Z1485,(R (R Z2167 u105 105) u122 122),(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3351,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,(R Z3973 u124 124),Z1000,Z1000⟩,Z1661,Z2384⟩,⟨⟨Z460,Z3569,Z460,Z460⟩,⟨Z1158,(R Z4042 u115 115),Z1158,Z1158⟩,Z1841,Z2610⟩,⟨⟨(R Z627 u69 69),Z3759,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1347 u59 59),Z4111,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2003 71),Z2764⟩,⟨⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,(R (R Z2273 u107 107) u124 124),Z2908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3403,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z3991,Z1039,Z1039⟩,Z1716,(R u64 Z2438 64)⟩,⟨⟨Z493,Z3611,Z493,Z493⟩,⟨Z1202,Z4059,Z1202,Z1202⟩,(R Z1876 u5 5),Z2655⟩,⟨⟨(R u70 Z674 70),Z3801,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1389,(R (R Z4129 u107 107) u124 124),Z1389,Z1389⟩,Z2048,Z2790⟩,⟨⟨Z860,Z3923,Z860,Z860⟩,Z1532,Z2311,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3275 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3945,Z905,Z905⟩,Z1587,Z2346⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,(R u57 Z2496 57)⟩,⟨⟨Z565,Z3665,Z565,Z565⟩,⟨Z1277,Z4081,Z1277,Z1277⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨(R u71 Z727 71),Z3860,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1453,(R Z4153 u115 115),Z1453,Z1453⟩,Z2135,(R Z2831 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3320,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z967,Z3961,Z967,Z967⟩,Z1634,Z2369⟩,⟨⟨Z433,Z3521,Z433,Z433⟩,⟨(R u7 Z1129 7),(R Z4029 u124 124),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1820 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z599,Z3722,Z599,Z599⟩,⟨Z1324,Z4098,Z1324,Z1324⟩,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z775,Z3889,Z775,Z775⟩,Z1490,Z2188,Z2882⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2393⟩,⟨⟨Z469,Z3575,Z469,Z469⟩,⟨Z1174,Z4046,Z1174,Z1174⟩,Z1847,Z2617⟩,⟨⟨Z633,Z3775,Z633,Z633⟩,⟨Z1377,Z4116,Z1377,Z1377⟩,Z2016,Z2770⟩,⟨⟨Z814,(R Z3910 u91 91),Z814,Z814⟩,Z1514,Z2279,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3413,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,(R Z3995 u107 107),Z1048,Z1048⟩,Z1722,Z2463⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3619,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨Z1212,(R Z4064 u91 91),Z1212,Z1212⟩,Z1884,Z2659⟩,⟨⟨Z682,Z3813,Z682,Z682⟩,⟨Z1393,(R Z4134 u115 115),Z1393,Z1393⟩,Z2059,Z2794⟩,⟨⟨Z872,(R Z3927 u115 115),Z872,Z872⟩,Z1536,(R (R Z2325 u105 105) u125 125),(R u64 Z3160 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3932,Z882,Z882⟩,Z1546,Z2331⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3433,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z4000,Z1057,Z1057⟩,Z1731,Z2474⟩,⟨⟨Z535,Z3635,Z535,Z535⟩,⟨(R u57 Z1226 57),(R Z4069 u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,Z2664⟩,⟨⟨(R u7 Z701 7),Z3829,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1415,Z4140,Z1415,Z1415⟩,(R u57 Z2070 57),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3280 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,(R Z3950 u91 91),Z916,Z916⟩,(R u64 Z1597 64),Z2357⟩,⟨⟨(R u1 Z382 1),Z3493,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4018,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,(R u57 Z2505 57)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,⟨(R Z1294 u58 58),Z4086,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2719⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4159 u124 124),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2154,(R u127 Z2841 127)⟩⟩,⟨⟨⟨Z164,Z3328,Z164,Z164⟩,⟨Z978,Z3966,Z978,Z978⟩,(R Z1639 u128 128),Z2377⟩,⟨⟨Z443,Z3545,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4035,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z612,Z3739,Z612,Z612⟩,⟨Z1333,Z4104,Z1333,Z1333⟩,(R u71 Z1991 71),Z2756⟩,⟨⟨Z786,Z3899,Z786,Z786⟩,Z1496,(R Z2196 u59 59),Z2892⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3984,Z1022,Z1022⟩,Z1699,Z2412⟩,⟨⟨Z478,Z3591,Z478,Z478⟩,⟨Z1190,Z4052,Z1190,Z1190⟩,Z1852,Z2648⟩,⟨⟨Z656,Z3783,Z656,Z656⟩,⟨Z1382,Z4121,Z1382,Z1382⟩,Z2035,Z2782⟩,⟨⟨Z845,Z3916,Z845,Z845⟩,Z1520,Z2297,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3209 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3936,Z892,Z892⟩,Z1563,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3439,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),(R Z4004 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,Z2483⟩,⟨⟨(R Z552 u44 44),Z3651,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),(R Z4073 u91 91),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,Z2686⟩,⟨⟨Z709,Z3837,Z709,Z709⟩,⟨(R (R Z1425 u91 91) u124 124),(R Z4144 u124 124),(R (R Z1425 u91 91) u124 124),(R (R Z1425 u91 91) u124 124)⟩,(R u57 Z2078 57),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 Z3284 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z949 u91 91) u115 115),Z3954,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1616,Z2361⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,(R Z4022 u107 107),Z1105,Z1105⟩,(R (R Z1796 u107 107) u115 115),Z2553⟩,⟨⟨Z579,Z3712,Z579,Z579⟩,⟨Z1309,Z4091,Z1309,Z1309⟩,(R u70 Z1951 70),Z2729⟩,⟨⟨Z760,Z3875,Z760,Z760⟩,⟨Z1481,(R Z4165 u124 124),Z1481,Z1481⟩,(R (R Z2164 u105 105) u122 122),Z2859⟩⟩,⟨⟨⟨Z190,Z3337,Z190,Z190⟩,⟨Z992,Z3970,Z992,Z992⟩,(R u1 Z1649 1),Z2381⟩,⟨⟨Z454,Z3564,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z619,Z3756,Z619,Z619⟩,⟨(R Z1344 u59 59),Z4108,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1999 71),Z2760⟩,⟨⟨(R u1 Z795 1),Z3903,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1505,Z2267,Z2904⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3386,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z3988,Z1034,Z1034⟩,Z1707,(R u127 Z2424 127)⟩,⟨⟨Z486,Z3602,Z486,Z486⟩,⟨Z1196,Z4056,Z1196,Z1196⟩,Z1869,Z2652⟩,⟨⟨(R u70 Z668 70),Z3789,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,(R (R Z4126 u107 107) u115 115),Z1386,Z1386⟩,Z2042,Z2786⟩,⟨⟨Z854,(R Z3920 u107 107),Z854,Z854⟩,Z1526,Z2302,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u127 (R u123 Z3256 123) 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3942,Z900,Z900⟩,(R u127 Z1575 127),Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3467,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4008,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R Z2487 u128 128)⟩,⟨⟨Z560,Z3658,Z560,Z560⟩,⟨Z1272,Z4078,Z1272,Z1272⟩,(R u6 Z1923 6),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u71 Z721 71),Z3854,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1443,Z4149,Z1443,Z1443⟩,Z2117,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3317,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z955,Z3958,Z955,Z955⟩,Z1624,Z2366⟩,⟨⟨Z425,Z3515,Z425,Z425⟩,⟨(R u7 Z1122 7),(R Z4026 u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,(R Z2562 u58 58)⟩,⟨⟨Z590,Z3718,Z590,Z590⟩,⟨(R (R Z1319 u89 89) u122 122),Z4095,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z769,Z3881,Z769,Z769⟩,Z1486,(R (R Z2168 u105 105) u122 122),(R u64 Z2870 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,(R Z3974 u124 124),Z1001,Z1001⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z463,Z3570,Z463,Z463⟩,⟨Z1163,Z4043,Z1163,Z1163⟩,Z1842,Z2613⟩,⟨⟨(R Z628 u69 69),Z3760,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1348 u59 59),(R Z4113 u107 107),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2004 71),Z2765⟩,⟨⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,(R (R Z2274 u107 107) u124 124),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3408,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z3992,Z1041,Z1041⟩,Z1718,(R u64 Z2449 64)⟩,⟨⟨Z495,Z3613,Z495,Z495⟩,⟨Z1204,(R Z4060 u124 124),Z1204,Z1204⟩,Z1880,Z2656⟩,⟨⟨(R u70 Z676 70),Z3803,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,(R Z4130 u107 107),Z1390,Z1390⟩,Z2049,Z2791⟩,⟨⟨Z863,Z3924,Z863,Z863⟩,Z1533,Z2317,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3276 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3946,Z907,Z907⟩,Z1589,Z2348⟩,⟨⟨(R u1 Z373 1),Z3477,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,(R u57 Z2497 57)⟩,⟨⟨Z566,Z3668,Z566,Z566⟩,⟨Z1283,Z4082,Z1283,Z1283⟩,(R u70 Z1938 70),Z2703⟩,⟨⟨(R u71 Z729 71),Z3861,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1457,(R Z4154 u115 115),Z1457,Z1457⟩,(R (R Z2138 u44 44) u58 58),(R u127 Z2834 127)⟩⟩,⟨⟨⟨Z141,Z3321,Z141,Z141⟩,⟨Z973,Z3962,Z973,Z973⟩,(R Z1635 u128 128),Z2371⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,⟨(R u7 Z1130 7),Z4030,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1823 u44 44),Z2579⟩,⟨⟨(R Z601 u5 5),Z3724,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1325,(R Z4099 u124 124),Z1325,Z1325⟩,(R u7 Z1976 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z777,Z3890,Z777,Z777⟩,Z1491,(R (R Z2191 u44 44) u59 59),Z2886⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3373,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1005,Z3980,Z1005,Z1005⟩,Z1693,Z2395⟩,⟨⟨Z472,Z3577,Z472,Z472⟩,⟨Z1181,(R Z4048 u91 91),Z1181,Z1181⟩,Z1848,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3776,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1378,(R Z4117 u115 115),Z1378,Z1378⟩,Z2017,Z2771⟩,⟨⟨(R u65 Z821 65),Z3911,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2281,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3415,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),(R Z3996 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1724,Z2465⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3620,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨Z1214,(R Z4065 u91 91),Z1214,Z1214⟩,Z1886,Z2660⟩,⟨⟨Z686,Z3821,Z686,Z686⟩,⟨Z1394,Z4135,Z1394,Z1394⟩,Z2060,Z2796⟩,⟨⟨Z873,(R Z3928 u115 115),Z873,Z873⟩,Z1537,(R (R Z2327 u105 105) u125 125),(R u64 Z3172 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
