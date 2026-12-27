import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17047289928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751766533) (lf 1794253) (lf 811091)) (node (lf 86321394720901) (lf 3288719399) (lf 119311307530437) (lf 3326247)) (node (lf 83418980840616371454885892) (lf 104465887019158) (lf 123709890928845) (lf 2080903)) (node (lf 4228112407) (lf 1597507) (lf 531485236082032678) (lf 138550545711156))) (node (node (node (lf 2483134469) (lf 17047388244) (lf 2483134469) (lf 2483134469)) (lf 810740302977712260) (lf 15906513101) (lf 2072701)) (node (lf 1433735) (lf 16040583343) (lf 123709622509781) (lf 3342667)) (node (lf 1253401) (lf 846779546229620890) (lf 1843297) (lf 138548666662936)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 128108474212521) (lf 105565599039546))) (node (node (lf 1122439) (lf 8486285992611741450374) (lf 6510223437) (lf 3162371)) (node (lf 11879587985) (lf 106114751733905) (lf 6376104027) (lf 10200743943)) (node (lf 32437539397651) (lf 35738356244511) (lf 1859683) (lf 126454307012636)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 8389501005) (lf 12885549120))) (node (node (lf 92919001325701) (lf 1044931881915957384) (lf 5839151123) (lf 3162383)) (node (lf 29138736029715) (lf 1482805) (lf 68725987057749) (lf 13422362631)) (node (lf 51129237020685) (lf 140200551833775) (lf 55531914428452) (lf 126455112319016)) (node (lf 6644080675) (lf 119311039013061) (lf 139654017433774) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 15033172047) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 5436448837) (lf 1859795)) (node (lf 112160656171140) (lf 4228243495) (lf 120960574963908) (lf 3178821)) (node (lf 10256524826167014998022) (lf 1531963) (lf 123709890863261) (lf 12215058456)) (node (lf 10805829783) (lf 811075) (lf 131407143526599) (lf 1491011))) (node (node (node (lf 2508919334607006007301) (lf 138552827412566) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1368103) (lf 15906611405) (lf 68727664902236)) (node (lf 1140957193) (lf 35737416622121) (lf 123709622509721) (lf 3277149)) (node (lf 13745371906056) (lf 139101174472891) (lf 53332555735073) (lf 12215091228)) (node (lf 35736342700049) (lf 125907840344261) (lf 7315742819) (lf 12482895930))) (node (node (lf 1122313) (lf 26391030841380) (lf 6510223377) (lf 3252619)) (node (lf 1204243) (lf 3557187619) (lf 14832853203) (lf 11274616839)) (node (lf 87421711769747) (lf 106115691405471) (lf 7181492323) (lf 12215189544)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 8389501029) (lf 123158187999296))) (node (node (lf 110511187435657) (lf 7181131819) (lf 14698602707) (lf 3293455)) (node (lf 46732801122323) (lf 29140413874196) (lf 68725987057693) (lf 1695879)) (node (lf 121508719763613) (lf 1581121) (lf 130307766132933) (lf 102266661453876)) (node (lf 11476983971) (lf 128107668906121) (lf 7382859824) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 16913129596) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 6241755205) (lf 974951)) (node (lf 385031) (lf 11879702695) (lf 531476438915366934) (lf 3211591)) (node (lf 100615985504407) (lf 549473243359428634) (lf 139103053717661) (lf 13087473688)) (node (lf 12819095703) (lf 1859779) (lf 1071984270166999238) (lf 1695926))) (node (node (node (lf 11074117765) (lf 138553498501216) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 778319) (lf 16980345020)) (node (lf 3288604689) (lf 401449) (lf 119311307448473) (lf 3211631)) (node (lf 119307817394327) (lf 106115557138589) (lf 53332488618016) (lf 13087506460)) (node (lf 88521357631641) (lf 125907571875973) (lf 8389501035) (lf 123157785346106))) (node (node (lf 22541666230281) (lf 92919941079177) (lf 1008921229322191048) (lf 3350935)) (node (lf 5570207763) (lf 12148170915) (lf 1810525) (lf 1490951)) (node (lf 102815008776339) (lf 140200686117047) (lf 15504007331) (lf 13087604776)) (node (lf 7084274890716363292816) (lf 44535120453701) (lf 15906668748) (lf 17047224384))) (node (node (lf 7379382255801213173892) (lf 7315218469) (lf 1744981) (lf 3211543)) (node (lf 29138736029701) (lf 12617949362) (lf 68725718491165) (lf 15033171975)) (node (lf 990895282651873420) (lf 35738289045536) (lf 1062977070778040484) (lf 109963242962996)) (node (lf 1351717) (lf 8560262142083443769480) (lf 7248412720) (lf 2080835)))) (node (node (node (node (lf 872488965) (lf 123159530176596) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 7315496973) (lf 8389615707)) (node (lf 1187975) (lf 12819226795) (lf 118761685926038) (lf 3195211)) (node (lf 118209782210711) (lf 105015911276699) (lf 53332690034719) (lf 117657945423896)) (node (lf 53328528793625) (lf 55531042054213) (lf 1071983720075411622) (lf 15302312036))) (node (node (node (lf 73735) (lf 17047519332) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 1958095) (lf 17114710206)) (node (lf 11879456909) (lf 35737416572945) (lf 977398781112287384) (lf 3342703)) (node (lf 118757994471574) (lf 864795044787683484) (lf 123709823844512) (lf 116558702215196)) (node (lf 123705863954585) (lf 8412634141899923931268) (lf 8389501035) (lf 17047175226))) (node (node (lf 79790579942186610048679940) (lf 128104447385737) (lf 5839167571) (lf 3326217)) (node (lf 12013756563) (lf 12282388627) (lf 68725718605909) (lf 12885426183)) (node (lf 981886983952621714) (lf 105015911309471) (lf 59930162520101) (lf 116559507521576)) (node (lf 8265006124671490523280) (lf 43985364631560) (lf 7449927727) (lf 1597519))) (node (node (lf 1946296333) (lf 59376446767116) (lf 50583239802948) (lf 3178785)) (node (lf 46732801187861) (lf 100617327796375) (lf 139103322218715) (lf 15436144742)) (node (lf 2214846487) (lf 106115624304816) (lf 1892455) (lf 117659824472116)) (node (lf 3557072931) (lf 876623) (lf 974899) (lf 117661166649416))))) (node (node (node (node (node (lf 1106053) (lf 14227767375) (lf 1106053) (lf 1106053)) (lf 6778331173) (lf 1794243) (lf 811059)) (node (lf 112710479126669) (lf 4228259887) (lf 990910679573217476) (lf 3211583)) (node (lf 1237015) (lf 100617260679318) (lf 139103322218709) (lf 85772107743256)) (node (lf 6375596055) (lf 565315) (lf 131407277777123) (lf 17047126068))) (node (node (node (lf 2483200005) (lf 123159664394326) (lf 2483200005) (lf 2483200005)) (lf 1026919682362613922) (lf 14832738501) (lf 68727664902236)) (node (lf 1433759) (lf 1450033) (lf 119311441764553) (lf 3211601)) (node (lf 13745439023113) (lf 855786745484361882) (lf 53332690051153) (lf 17046896664)) (node (lf 35736342732817) (lf 97926681079912863791333380) (lf 128108541542600) (lf 12482797626))) (node (node (lf 1237127) (lf 1384489) (lf 6510223433) (lf 3187075)) (node (lf 14027071633) (lf 105564995960976) (lf 6241869907) (lf 10201653272)) (node (lf 50031738724379) (lf 1432179320012783646) (lf 6913040483) (lf 138548935098396)) (node (lf 106113677893777) (lf 98531217785703672605851654) (lf 1024109) (lf 13893107776))) (node (node (lf 110511187370117) (lf 1044931881915941000) (lf 14430150867) (lf 3211535)) (node (lf 46730922074131) (lf 3557179428) (lf 53332555767837) (lf 13422878792)) (node (lf 414348759850500116) (lf 140200551833759) (lf 59380406452260) (lf 138549740404776)) (node (lf 11208532131) (lf 128107668906181) (lf 7449976913) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 15301640271) (lf 1204359) (lf 1204359)) (lf 3557072901) (lf 6241787981) (lf 1859763)) (node (lf 385041) (lf 7449468967) (lf 120960776315076) (lf 3195205)) (node (lf 87421443301523) (lf 279255615845777434) (lf 139103322218653) (lf 102264782405656)) (node (lf 12819112095) (lf 1614019) (lf 131407143526567) (lf 1597622))) (node (node (node (lf 9463472261) (lf 17047404630) (lf 9463472261) (lf 9463472261)) (lf 56627600613411) (lf 15906480269) (lf 8389492828)) (node (lf 2214731785) (lf 4362477615) (lf 119311441666201) (lf 3211615)) (node (lf 17593863946248) (lf 103916399665309) (lf 53332622934096) (lf 102265050841116)) (node (lf 53330676293657) (lf 112713432342661) (lf 4501501009324950700074) (lf 13893058618))) (node (node (lf 22541666164741) (lf 26391030841352) (lf 101553310987325458780586000) (lf 3260675)) (node (lf 1543675923) (lf 3557187603) (lf 14832853147) (lf 11275395112)) (node (lf 102815008792731) (lf 140200686117051) (lf 6913024035) (lf 102265856147496)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 7315693645) (lf 125357211287616))) (node (node (lf 110512261177481) (lf 11678343330) (lf 14430134419) (lf 3326223)) (node (lf 15944596496389) (lf 3557064724) (lf 68725718556749) (lf 14228185172)) (node (lf 846764701413228684) (lf 35738356162593) (lf 130307766132901) (lf 105565196386356)) (node (lf 12013854883) (lf 7969930299079227113608) (lf 60480387940400) (lf 15436636262)))) (node (node (node (node (lf 1597603) (lf 2080847) (lf 1597603) (lf 1597603)) (lf 99517145063587) (lf 7315497029) (lf 974935)) (node (lf 647199) (lf 12819243183) (lf 531472590289027094) (lf 3227975)) (node (lf 118209782161559) (lf 549471593488007194) (lf 139103053652125) (lf 109961363914776)) (node (lf 1318945) (lf 1613893) (lf 1071984270166999206) (lf 14228570196))) (node (node (node (lf 13221601413) (lf 17047486560) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 909391) (lf 139104060407996)) (node (lf 5436088337) (lf 4362477585) (lf 123709622395033) (lf 3244399)) (node (lf 119307280507017) (lf 139101174472885) (lf 123709890961617) (lf 109961632350236)) (node (lf 106113677910173) (lf 125908377247941) (lf 893035) (lf 125356808634426))) (node (node (lf 40133852274697) (lf 97318121824393) (lf 941365585509941392) (lf 3178761)) (node (lf 3025491222364862709779) (lf 12148170899) (lf 53332555817045) (lf 1491079)) (node (lf 120409073868947) (lf 140200686117039) (lf 1035953273856082082) (lf 109962437656616)) (node (lf 8265006124671624773784) (lf 44535120437257) (lf 16913375436) (lf 13422362691))) (node (node (lf 7379454313395251101828) (lf 26391097933836) (lf 51132995624981) (lf 3227927)) (node (lf 46732801155093) (lf 12148162724) (lf 105180088500219139439820828) (lf 15033491552)) (node (lf 990895282853224588) (lf 4362469408) (lf 1044961022799544484) (lf 12080242740)) (node (lf 2751766563) (lf 8560262142083443753096) (lf 1007735) (lf 2080963)))) (node (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 3984911095072614285324) (lf 8389615675)) (node (lf 1302673) (lf 16040452267) (lf 972895731106496662) (lf 3244363)) (node (lf 6715326495144419672198) (lf 855787295844221098) (lf 53332690001951) (lf 123155503644696)) (node (lf 53330676293663) (lf 55530236715013) (lf 128108608659657) (lf 15436529766))) (node (node (node (lf 188423) (lf 138553901154406) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 1712209) (lf 2089150)) (node (lf 10805715081) (lf 4362477609) (lf 1008925627905540248) (lf 3252619)) (node (lf 118757524684936) (lf 1135012671898730652) (lf 123709823778976) (lf 117658213859356)) (node (lf 123708011454623) (lf 8412670172895966150788) (lf 8389501029) (lf 12885450816))) (node (node (lf 79791760533807327459983364) (lf 792726454291169416) (lf 6107603027) (lf 3178765)) (node (lf 14161240211) (lf 12550824099) (lf 51133398294557) (lf 12886007872)) (node (lf 1286173) (lf 140200551866551) (lf 59930162274341) (lf 117659019165736)) (node (lf 1335331) (lf 43985364615176) (lf 13503516619794991923246) (lf 14227767363))) (node (node (lf 1946263557) (lf 59376849420300) (lf 50583239802900) (lf 3277089)) (node (lf 46732801122309) (lf 105015642742935) (lf 139103053766869) (lf 16912449543)) (node (lf 4228128799) (lf 106115624304800) (lf 531485236082262086) (lf 123157382692916)) (node (lf 6778298403) (lf 876635) (lf 1007715) (lf 123158724870216))))) (node (node (node (node (node (lf 1204357) (lf 14228774996) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 119860593524930) (lf 679987)) (node (lf 112159850864772) (lf 7449485359) (lf 120960776315090) (lf 3277119)) (node (lf 17044108140563) (lf 104465886920854) (lf 123709890928797) (lf 92369177608216)) (node (lf 6375858207) (lf 581699) (lf 131407277777063) (lf 12483739706))) (node (node (node (lf 4630683653) (lf 125358687682646) (lf 4630683653) (lf 4630683653)) (lf 1026913085091496068) (lf 15906480325) (lf 8389607532)) (node (lf 927837191354318982) (lf 4362477615) (lf 119311441764505) (lf 3244369)) (node (lf 18143619751945) (lf 106115557187765) (lf 53332690051105) (lf 92369446043676)) (node (lf 53328528777233) (lf 97926681115943859833552900) (lf 128108407095464) (lf 13087752250))) (node (node (lf 1368199) (lf 26940786647049) (lf 53331750363153) (lf 3195139)) (node (lf 14027202705) (lf 1466419) (lf 6241869851) (lf 10469212167)) (node (lf 10404368998033204142098) (lf 106115691405495) (lf 7181475939) (lf 17046929436)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 893005) (lf 116561118134336))) (node (node (lf 110512261111941) (lf 1400875) (lf 14698586323) (lf 3244303)) (node (lf 29139004465171) (lf 3557179412) (lf 68725987057741) (lf 647175)) (node (lf 103914654638235) (lf 7084410014100092207262) (lf 130307497681093) (lf 17047027752)) (node (lf 12013838499) (lf 119310502109321) (lf 7315529777) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 15435874383) (lf 1335431) (lf 1335431)) (lf 6778429477) (lf 7315529805) (lf 1728691)) (node (lf 647185) (lf 7449600047) (lf 1761367) (lf 3227973)) (node (lf 100615582834835) (lf 549473243359494186) (lf 139103053717709) (lf 105563317338136)) (node (lf 10671579287) (lf 1630403) (lf 127008828350631) (lf 13423263816))) (node (node (node (lf 11074084997) (lf 125359358771296) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 663631) (lf 16980476124)) (node (lf 3288473609) (lf 4362477609) (lf 123709622493385) (lf 3318163)) (node (lf 17593863929864) (lf 139100906021045) (lf 53332622934048) (lf 105563585773596)) (node (lf 53330676293649) (lf 125908377215173) (lf 1941613) (lf 116560715481146))) (node (node (lf 40133852209157) (lf 26391030824968) (lf 123709085556881) (lf 3285391)) (node (lf 1812111379) (lf 12282405043) (lf 14698569883) (lf 12080021511)) (node (lf 102814874558611) (lf 106115691372719) (lf 15504023779) (lf 105564391079976)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 8389501005) (lf 126456722931776))) (node (node (lf 110512261243017) (lf 12483674283) (lf 14698569875) (lf 3178773)) (node (lf 29139004497941) (lf 103915996995749) (lf 51132995575837) (lf 14362001415)) (node (lf 990879889489084556) (lf 4362584112) (lf 128108474179749) (lf 12080144436)) (node (lf 15235080355) (lf 8560226109437932765320) (lf 60480387940400) (lf 16912449603)))) (node (node (node (node (lf 873787397950718084) (lf 2080975) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 5167947789) (lf 7986798679)) (node (lf 647215) (lf 16040468655) (lf 531476438915268630) (lf 3342663)) (node (lf 100615985488019) (lf 105016045559987) (lf 8265136760400524181660) (lf 10201194520)) (node (lf 35736342749213) (lf 46734412161093) (lf 1044962122311188646) (lf 14362787926))) (node (node (node (lf 13221798021) (lf 126459138850916) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 1712335) (lf 139104060407996)) (node (lf 5436219409) (lf 532529) (lf 1008925627905638600) (lf 3285391)) (node (lf 119307817394313) (lf 139101174472861) (lf 123709890961569) (lf 10469629980)) (node (lf 123705863954589) (lf 125908377182341) (lf 68726792478821) (lf 126456320278586))) (node (node (lf 40134926016521) (lf 128104447402121) (lf 1008921229322190992) (lf 3211529)) (node (lf 10403111059) (lf 12550856883) (lf 68725987057755) (lf 12482723847)) (node (lf 837756402579759250) (lf 140200686117023) (lf 1876069) (lf 11274936360)) (node (lf 8265006124671624773776) (lf 43985364631620) (lf 1957999) (lf 13423370312))) (node (node (lf 7379454317793767399558) (lf 59376849469476) (lf 46734814781461) (lf 3277079)) (node (lf 29139004465157) (lf 103366241173668) (lf 105181121517887267174711324) (lf 15301927012)) (node (lf 1302559) (lf 106115691323553) (lf 1062975421309026468) (lf 13893009460)) (node (lf 29139809902627) (lf 647245) (lf 974947) (lf 13422420040)))) (node (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 14027432133) (lf 8255266875)) (node (lf 1433745) (lf 12819226791) (lf 118761685827734) (lf 3260747)) (node (lf 7895918115861830975622) (lf 855787295844221082) (lf 52232909938719) (lf 125354526933016)) (node (lf 18143888220177) (lf 55531042086981) (lf 128108608659625) (lf 16912924796))) (node (node (node (lf 319495) (lf 17047535718) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 53331750395977) (lf 17114710206)) (node (lf 11879456905) (lf 4362477585) (lf 1008925627771322520) (lf 3187075)) (node (lf 972865490711134344) (lf 1564735) (lf 123709555343520) (lf 123155772080156)) (node (lf 88521223381137) (lf 1630279) (lf 7315693645) (lf 13087801408))) (node (node (lf 79791760605864921497911300) (lf 1044931881915957412) (lf 5704933395) (lf 3195149)) (node (lf 945853788618670227) (lf 12550824083) (lf 68725718605853) (lf 1105987)) (node (lf 51129237069837) (lf 140200551866543) (lf 59380406698052) (lf 123156577386536)) (node (lf 2617548835) (lf 119310502125765) (lf 140203773452463) (lf 14228676692))) (node (node (lf 5167620109) (lf 1433647) (lf 46734747664404) (lf 3211559)) (node (lf 83417800140907063963435012) (lf 855784546461073558) (lf 121510733455517) (lf 16912539772)) (node (lf 4228112411) (lf 106115624206496) (lf 531485236082262054) (lf 125356405981236)) (node (lf 55528894275619) (lf 12175328519692063703106) (lf 1007699) (lf 125357748158536))))) (node (node (node (node (node (lf 1335429) (lf 14362001487) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 1679437) (lf 549504032302579762)) (node (lf 112160656195725) (lf 4228243499) (lf 118761551708356) (lf 3350935)) (node (lf 47830433718291) (lf 855784546461073558) (lf 139103322218701) (lf 98966247473176)) (node (lf 10805829787) (lf 680003) (lf 128108608413863) (lf 12886392896))) (node (node (node (lf 4630814725) (lf 126458199326806) (lf 4630814725) (lf 4630814725)) (lf 1026919682362613892) (lf 13758931085) (lf 8389607516)) (node (lf 1187857) (lf 401455) (lf 123709622509769) (lf 3244381)) (node (lf 17593863946260) (lf 106115557187741) (lf 53332689952801) (lf 98966515908636)) (node (lf 53330676293661) (lf 117111747322053) (lf 7449976939) (lf 109963645616186))) (node (node (lf 1630343) (lf 216195324652584968) (lf 5436416017) (lf 3227907)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 6376087579) (lf 10470088732)) (node (lf 10404369013426501148690) (lf 106115691405487) (lf 6778806307) (lf 98967321215016)) (node (lf 123708011454621) (lf 127008023060679) (lf 68726792429645) (lf 117660629778496))) (node (node (lf 92919001391241) (lf 3959808043) (lf 14295916691) (lf 3260687)) (node (lf 46731190509587) (lf 29140413874196) (lf 53332555702301) (lf 1105999)) (node (lf 103914386186381) (lf 9371810785588751483038) (lf 125909316706469) (lf 12215287860)) (node (lf 15235063971) (lf 128106595131529) (lf 7382859856) (lf 15302418532)))) (node (node (node (node (lf 1335443) (lf 16912449615) (lf 1335443) (lf 1335443)) (lf 6778298373) (lf 5436448781) (lf 15168323762)) (node (lf 253959) (lf 11879702699) (lf 531476438915366982) (lf 3342661)) (node (lf 118207768879251) (lf 549473243359494170) (lf 121510330736797) (lf 10201096216)) (node (lf 12819095707) (lf 1728707) (lf 131407143297191) (lf 1491023))) (node (node (node (lf 13221568645) (lf 126458870415456) (lf 13221568645) (lf 13221568645)) (lf 10847144907794593103878) (lf 647239) (lf 16980476092)) (node (lf 5435957257) (lf 3288670225) (lf 123709622493337) (lf 3342687)) (node (lf 88520954929289) (lf 139100906021021) (lf 53332622835744) (lf 10469531676)) (node (lf 87046200935750735069642768) (lf 117111478853765) (lf 7315742821) (lf 117660227125306))) (node (node (lf 40134925950981) (lf 97318121824421) (lf 123709085524113) (lf 3326211)) (node (lf 3422724115) (lf 12550840499) (lf 120960977617050) (lf 12080701492)) (node (lf 120409073885339) (lf 106115691372703) (lf 15369789603) (lf 11274838056)) (node (lf 123708011454609) (lf 1646665) (lf 139104127590605) (lf 138551351017536))) (node (node (lf 6198790635083801870468) (lf 3288686629) (lf 8043744303020015894674) (lf 3195157)) (node (lf 46731190542357) (lf 103366241173668) (lf 68725718556701) (lf 14362402902)) (node (lf 990895282853224602) (lf 4362584096) (lf 1062977070778040516) (lf 13087703092)) (node (lf 8338730055520019054755) (lf 8560262138234951729288) (lf 7382630448) (lf 16913031292)))) (node (node (node (node (lf 1089541) (lf 117661971955796) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 7315628109) (lf 8389615723)) (node (lf 9961593105864873607174) (lf 11745452199) (lf 118761685926086) (lf 3162443)) (node (lf 118209782145171) (lf 105016045559979) (lf 53332690034775) (lf 116558433779736)) (node (lf 35736342749209) (lf 55530505183301) (lf 1071984270166769830) (lf 15033876576))) (node (node (node (lf 882795696314450053) (lf 138553766936676) (lf 882795696314450053) (lf 882795696314450053)) (lf 127005338443943) (lf 1695943) (lf 2089198)) (node (lf 10805715085) (lf 401425) (lf 1008925627905638552) (lf 3309935)) (node (lf 87971199107208) (lf 139100905971869) (lf 123709823844560) (lf 13892812828)) (node (lf 106113677910169) (lf 7822338331541218279556) (lf 7315742821) (lf 138550948364346))) (node (node (lf 40134926082057) (lf 97318121808009) (lf 1728595) (lf 3227913)) (node (lf 12013723795) (lf 12282388643) (lf 53332555816989) (lf 12483354682)) (node (lf 981871590655615122) (lf 105015911309487) (lf 59930162520133) (lf 13892911144)) (node (lf 8265006124671624741008) (lf 40136872591368) (lf 7449960551) (lf 647235))) (node (node (lf 1155085) (lf 59376849469452) (lf 51132995510293) (lf 3244315)) (node (lf 46731190509573) (lf 12617949348) (lf 123709890978005) (lf 15435874311)) (node (lf 2214846491) (lf 869299194305052832) (lf 1062977070777794724) (lf 116560312827956)) (node (lf 55528088969251) (lf 745551) (lf 974931) (lf 116561655005256)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 14832771277) (lf 8255135803)) (node (lf 1302663) (lf 16040452263) (lf 118211594469526) (lf 3293515)) (node (lf 7896026205551422750854) (lf 855787295844155546) (lf 12913153249393756454942) (lf 126454038577176)) (node (lf 35736342732825) (lf 55531042021381) (lf 128108608430249) (lf 2080950))) (node (node (node (lf 581639) (lf 17047715964) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 5436448841) (lf 17114710206)) (node (lf 14026940553) (lf 106114751783081) (lf 1794139) (lf 3219847)) (node (lf 118757994471560) (lf 35738356244527) (lf 1013430876934635680) (lf 125354795368476)) (node (lf 106113677893785) (lf 56630687899719) (lf 893029) (lf 109964048269376))) (node (node (lf 92918464454789) (lf 1044928033423917192) (lf 6107619411) (lf 3244301)) (node (lf 15944596496403) (lf 6863008549520194945170) (lf 53332555767885) (lf 1597575)) (node (lf 18143888187405) (lf 140200551866527) (lf 59380406698020) (lf 125355600674856)) (node (lf 2885984291) (lf 110514274869385) (lf 131407076245678) (lf 14362001475))) (node (node (lf 9887797112474236461060) (lf 3288719403) (lf 50583239688212) (lf 3309863)) (node (lf 83418980732527781374738436) (lf 104465887019174) (lf 139103053766813) (lf 2080775)) (node (lf 6375596059) (lf 106115489988768) (lf 531481387455791142) (lf 126455917625396)) (node (lf 3557105701) (lf 1679555) (lf 1007667) (lf 138551887888456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a420c2b506d9 0x145c2964843875a 0x139c298484589ae 0x6d405248478882) (w 0x186c3124849838a 0x2136199862e9097 0x1a6a427c5030c59 0x41fe86470d76)) (q (w 0x26c04e836490a3 0x215616382e290a7 0x4323c6490c8d 0x191435f86628c93) (w 0x183a42bc001012e 0x69c1b7485988da 0x21760d5836e90b7 0xb8a42fc2c705c9))) (q (q (w 0x73c0524861840e 0x83417148638376 0x219e0ff82e290cb 0x19aa434c4e90a59) (w 0x1a54328c0970ca2 0x21b60e580a490d7 0x18ea437c4670909 0x16b4312487186a2)) (q (w 0x21d6231849690e7 0x126243bc5110c69 0xb6400a487988c6 0x21f60cf837290f7) (w 0x21fe16982d10029 0x22062a6859d0b25 0xbc2441c4670c1d 0x140c242488585a6)))) (q (q (q (w 0x222619e863a910f 0x1212445c5110c61 0x153c307488d8a0a 0x18242408572911f) (w 0xc0c0c8811c9123 0x1afc34c489385fe 0x225604b83fd0cc6 0x183a44bc5d90bae)) (q (w 0xccc31841e783ce 0x1e9436b80149133 0x226e23380dc8f4b 0x11fa3eec7dd0029) (w 0xf1c2ca489d89c6 0x22862688632913f 0x121a451c4ef0c55 0x10741dd48a58c12))) (q (q (w 0x12121ddc3f107de 0xd2c31d48a788ca 0x22ae16882ee9153 0xbba456c34b0639) (w 0xafc05248af8426 0xafc11a82609163 0x8c416b83029167 0x22de0c580a4916b)) (q (w 0xb5c17e42938526 0x22ee00a88b98462 0x8d445ec34d0609 0xd261a480a4917f) (w 0x23061c5838d07dd 0xd4431c48c3802a 0x231e2a18560918b 0xc02464c3ad0ae5))))) (q (q (q (q (w 0x163c31f48cb85b2 0x233630d86268b1f 0xf1c24d48cf89de 0x234e31d883291a3) (w 0x18b246ac23904bd 0xc0246bc4250846 0xf1c3ad48d986c6 0x236e30886130ec2)) (q (w 0x97a46ec54d0add 0x8d405248df842a 0x238e1a2830091c3 0x23961a983550149) (w 0x1444473c3350c61 0x23ae19e830091d3 0x142c476c3370c61 0x23c62e4862a91df))) (q (q (w 0xbf2479c1bf026d 0xc0217ec23506ae 0xcbc31848f586b6 0xd2247cc51111ef) (w 0xd641804347868e 0x144423184848693 0x21ee16b887a91f7 0xd761ae835f0149)) (q (w 0xd7e12d82950c7d 0x234e0dc818b11a5 0xbca47ec2350605 0x1a641fe48ff8436) (w 0x24061e3849e8d33 0x189a481c3ad0add 0xa5413049058bfe 0x181423e4907853e)))) (q (q (q (w 0x2bc1ea490985ca 0x1164248490b87ae 0x2b40558370921b 0x74c04d81d8921f) (w 0xf342cf83c883a7 0x244622485f083b3 0x157a489c6bf0c89 0x44c46849158a86)) (q (w 0x190c34b83fc91a3 0x1a5c35e86888c87 0xa5405246978746 0xf1c43a49178182) (w 0x18c1d783ee9233 0x24760f882e29237 0x125a48fc1110149 0xed42b9492188d2))) (q (q (w 0x118c3074923843a 0xeb42cd8572924b 0x119424449278a9a 0x190435e866c9253) (w 0x29207fc00101fe 0x87412f492b8182 0x24be2dd8624925b 0xd0c33386b50d09)) (q (w 0xb3c1774931812e 0xb041be4933864a 0x132c0ab49358392 0x88c003822682af) (w 0xb541a2831c8447 0x24de07982ea844f 0x1892494c4fb1251 0x97249cc55f0bf6)))))) (q (q (q (q (q (w 0x166c2ca493b8b3a 0xc0a49ec54d078e 0x110c1ec493f8226 0x21b60dc886c9283) (w 0x15cc212802f076d 0x248c10e825f0ae2 0x251616388669287 0x18a44a3c5fb0abd)) (q (w 0x25261d885728c53 0x5624a5c0570251 0x193434e494d831a 0x1a76354864d87fa) (w 0xbfa354c2010499 0x4bc12d494f8462 0x254e079847c92a3 0xc024aac59d0ae1))) (q (q (w 0x184441e49578226 0x68402b812c92b3 0x257619e82fe92b7 0xdca4afc39908fd) (w 0x180423e49618576 0x16fc2af49638ac2 0x138c4af49658a86 0x3544a6495f81f2)) (q (w 0x259e0d58126929b 0x126a4b4c3990ac5 0x150c2ae496b8226 0x25be0cf836e92db) (w 0xc0a34dc69b07f9 0x110c2984971822e 0x25d6213857492e7 0x11ea177c21b05dd)))) (q (q (q (w 0x69c1b9497788b2 0x25ee11c82fe92f3 0x1e7a147c28f04d9 0xe4c1eb497d8602) (w 0x260619982f092ff 0x25a4c1c2b512f1 0xad41b946638cc6 0x261e0d08530930b)) (q (w 0x224a4c4c3bf0afd 0x181423d498b8462 0xf6a4c7c2e7131b 0xe644b649918886) (w 0x264e116893092db 0x11ea4cac5fd08f5 0x152c428499789c2 0x1b41f749998a92))) (q (q (w 0x26760f8825a9337 0xf9e01783e700e1 0x134428888f1107d 0x3cc096499f8916) (w 0x268e19882f69343 0x267c41089a10f06 0x20e40df87230326 0xf9c02485a107d2)) (q (w 0x267e38081bf0386 0x122c4d2c4d112e5 0x268c3c180f31042 0x64c0e38833025a) (w 0x3b409649a79002 0xbcc30684869353 0x2084077812c9357 0x1d144d487831356))))) (q (q (q (q (w 0x20ca4d3c193134e 0x26143e849ad92e6 0x269e0c989a7135f 0x1e7a4d8c1931309) (w 0x26ce081860d0606 0x20cc4dac9a50911 0x26cc4d887d1038e 0x26a409588210e8a)) (q (w 0x1c8c40081931342 0x134429a89ac838f 0x122229ac8010326 0x268c4d749ad9366) (w 0x26b441080ef0e8a 0x1c8c096812b0a6a 0x269c0e387830326 0x1c403a802d04aa))) (q (q (w 0x2ec1f380490e46 0x21fc17940758e02 0x26ba0e3c7010fe6 0x1e0c4d48745133e) (w 0x12412c8065038e 0x13f420241c78326 0x20843a2848b0a1e 0x1fcc40a89a11352)) (q (w 0x25843e842558326 0x3bc3a289a30a6b 0x9543c189ab1042 0x1e7a12ac193025a) (w 0xb412a499f859a 0xfa40e3876500de 0xf9c024872300ea 0xc0203ac7010176)))) (q (q (q (w 0x2ec47e80a50316 0x40c38088150f3e 0x1fcc037887f0256 0x64c02487230e02) (w 0x186c49741c78176 0xf9e4cf82f284ab 0x22da0e3c1c7005a 0xfa61818301053a)) (q (w 0x1e7a43fc44507b1 0x40c380881507d2 0x12b424548b78176 0x22dc09548fd8a0a) (w 0x22de39181930092 0x22dc3c182c510c1 0x22de0328765038e 0x133a4cfc60d0601))) (q (q (w 0xab44bc49a789f6 0x1d1441987d1135b 0x6c443681b70eca 0x20540e389b380da) (w 0x26ca4dbc0a30e02 0x26ce0518701102a 0x1d943cf80651175 0x226c19787b9128a)) (q (w 0x26844d488210e8a 0x1c043f989b30e46 0x61c0c581930092 0x22ee4db87830312) (w 0x1bc00a88b90f3d 0x226c28881710056 0x26844d488210e8a 0x12438087f30e46))))))) (q (q (q (q (q (q (w 0x62c0c480bb0326 0x14d43b2402b830e 0xac037c06d036e 0x26dc3c181931176) (w 0x12141f284888057 0x1d14288802b0c1a 0x1e0c4d089a91042 0x1c8c0c98049136e)) (q (w 0x6240c5897c8057 0x14d443d879e8a6b 0x1c043f9802b00c6 0x14d607682e48057) (w 0x26a245dc33305ed 0x1c8a4d9c1930092 0x1be0c989b300de 0xbc45b85731071))) (q (q (w 0xc04305887b005a 0x1c043f980750f3e 0x62c03787450362 0x1be0e387830312) (w 0x1034350c6a107f9 0x14c434386190c2e 0x25c335862b0c4e 0x13a41b982b90552)) (q (w 0x1d943a288330fa2 0x1b40d8886d036e 0x2054015883f00de 0x1bfc3f888130e02) (w 0xae0ba80a30326 0x1240e389a90f05 0x1d14391819300df 0x6e440a87011092)))) (q (q (q (w 0x13a431341758146 0x1bc39141b98c36 0x64c0d981b70e8a 0x122c23184ba80df) (w 0x21ee288866b8912 0x16b42e485771071 0x20fc33584d10c56 0x1d44d0882110f6)) (q (w 0xb401781c70f06 0x1c04391807103a6 0xac05d81930092 0xb92037c17500de) (w 0x71e07c8075931a 0x2084242860d12f9 0x26943a2897309c6 0x20cc03781350362))) (q (q (w 0x62c0c4819302ea 0x195a015c02b1002 0x40c249406f8d76 0x5d6270862a826b) (w 0x1aec34641d38b76 0x1af432080008caf 0x117c28b848e8c83 0x1a361cc89628cd7)) (q (w 0xb9245bc35b0c75 0x1b5c052497d920a 0x24b6032892c931b 0x219a4d2c2390609) (w 0x241417149b3920a 0x8dc2ee8592936f 0x26ee22185f09373 0x18aa4dec4590925))))) (q (q (q (q (w 0x17f423c49bf8b86 0xc9c18e49c18c4e 0x19c06349c385aa 0x113c472863a938b) (w 0x2726227853c938f 0x272e1b083630149 0x273624c860d0605 0x1c324e7c2c11161)) (q (w 0x7fc3a449d190e2 0x14f24eac2eb13a7 0xd3405249c7938e 0x43409b434d869e) (w 0xbfc08888e093af 0x16b42bb48e18602 0x180423a856093b3 0x276e22c847888eb))) (q (q (w 0x1e524e3c4a7138d 0x132c0b549dd8c26 0x199e35a86668997 0xff24efc6430d11) (w 0x40c09c46978d2e 0xd2c40a834693c3 0x27961e3849c93c7 0x1b7e36f86e90809)) (q (w 0x1ba636b89c70f5d 0x19e24e3c0f905c9 0x123a4f3c6610d7a 0x25a4f4c52b07a2) (w 0x17542f349e793ce 0x27b62ea863e93d7 0x1d124f7c4430bde 0x3e44be49f19152)))) (q (q (q (w 0x7ae0f5860e93e7 0xc1a4fac0f305c9 0x11402182d5068a 0x27e61a8830493ef) (w 0x1ee24fdc06d027d 0x1eac4c649fd86a2 0x1c0440a834c931b 0x18ec3dc49ff86a2)) (q (w 0x280e089849c9403 0x1f42502c63b0e45 0x4641804a0786c2 0x432386769413) (w 0x23320a2c1450c8f 0x53418e467789c2 0x27ce27789f29417 0x25f22c7c58f060d))) (q (q (w 0x157a506c0f309de 0x153c0f74a0f8c06 0xa4e06082929423 0x15f2509c4e10c45) (w 0x19140004a158baa 0xb2410286488c8b 0x244c3384a178596 0x199c04b49138002)) (q (w 0x266e1e3899a8ccf 0x189a50cc3c70b21 0x150c2be4a1b932a 0xf2e1c683ca943b) (w 0xf321e4c38d0791 0xe442a943cd871a 0x178621c85e08aa7 0x11ba1dcc38b0771)))))) (q (q (q (q (q (w 0x11411f446f871e 0x177e21c85de847f 0x46a120c0450481 0x10c08f411b8086) (w 0x476021811c823f 0x1152228c43508a1 0x10d42294455886a 0x1c60208070886b)) (q (w 0xeda039c04100e5 0x10e448b43b78716 0x245e1ad863e88a7 0xf02225c42d0895) (w 0xfc1e143c1807e 0xf1601f83c48787 0x16a02cc03900b1 0xe402e405b8072))) (q (q (w 0xe861c183a080bb 0x147a1d2c3830749 0x10cc2ed451f8862 0xe8e1c183a28bb7) (w 0x8ba084c03b0211 0xb5417e422f807a 0x7661c681d885fb 0x269a48dc4b11235)) (q (w 0xd144e149a788ca 0x287e16a83009387 0xeea510c3630c75 0xe244cc43bb9182) (w 0x250e00489429183 0x2327c64f0001 0x199404b40018c96 0x198633080968c97)))) (q (q (q (w 0xff204bc669012d 0x1af433043fd8d3e 0x197635f865c8cc3 0x1a2a332c6bf0cdd) (w 0x1afc32246698d7e 0x19be35f86988c8b 0x19ca345c6bb0d25 0x1ad400046738d76)) (q (w 0x25e35680968003 0x19621fec6ad07f9 0x1a1c34046598d0e 0x193e343864e8d03) (w 0x521c8c3910029 0xffc00a438b8716 0xe3e1c7801487ff 0x521c0c3810029))) (q (q (w 0x100c00a438d871a 0x1a1e3ec80148807 0x52349c7d50029 0x1fcc00a46998ea2) (w 0x1ab63f380148d3f 0x5235ac7310029 0x1f8400a46bb8fd6 0x1afe3b780148d7b)) (q (w 0x52398c7bd0029 0x1c4400a47518f16 0x1dbe3f780148e23 0x101200ac7e50029) (w 0x2420240118022 0x4e00984048013 0xf0a1e0c3850781 0xe141e243c3870a))))) (q (q (q (q (w 0xf0621783c0878b 0xf121e1c42f0785 0x10dc1e543c5885e 0xf2621b83c88797) (w 0xe021e6c4370799 0x11c1c643818dba 0x10163738686871b 0x1a4a0ecc43703b1)) (q (w 0x1b2c34c44378dc6 0x1a4e380869e8d0f 0x1ad234cc6f50d59 0x1be435d469f8d8e) (w 0x1ad637786bc8d5b 0x1afa35dc6eb0fb9 0x1b6c39846bd8d9e 0x1b1e36987508d7f))) (q (q (w 0x1dba361c6c30e21 0x1bcc00a46db8dfa 0x1b763d586e8802b 0x1aea371c38b0911) (w 0x54c20146e78022 0x1bae30684888dd3 0x137427886170d35 0xc7a377c62b0c4a)) (q (w 0x52e1a380a50296 0x119c085815101b9 0x17c063410b85ba 0xb541ad831a82a3) (w 0x1ba6374831c863f 0x1bce21484250911 0x1bd616482cb0c91 0x100a37cc14f1385)))) (q (q (q (w 0x29237ec2dd05b6 0x42c09b82fd00ce 0x16c444a410b821a 0x1bc442b47118556) (w 0x2772398c7e31012 0x35408f475190f2 0x1d3c42b476f831a 0x10941db478b8eaa)) (q (w 0x17c23dec5730ae2 0x21ac1e247d5856a 0xac42f847d9885e 0x1f8610189148fbb) (w 0x1b9a3f2c63b0f05 0x15c4a046e78026 0x4c008869e8fcf 0x4c00887a48fd7))) (q (q (w 0x1fce156836c8fdf 0x125a435c5ad0be1 0x4c1c749418c12 0x1264023846908d6) (w 0x110444a4999893a 0x288e2df89689387 0x17a2500c33d1401 0x2435f4a258562)) (q (w 0x1af2513c0130022 0x28a600980110012 0x17b2515c45d08f5 0x1e413d4a2d8bb6) (w 0x18ec3a24079855e 0x28c602b824c945f 0x5ca519c5270be1 0x16b4316407780ee)))))))) (q (q (q (q (q (q (q (w 0x1fbe00487ee946b 0x28de325868b0785 0xe4c51cc3bd07a9 0x16b42ea856f0b22) (w 0x28ee2a685f10bde 0x16b451ec5d50bd1 0x134c26f86a0947f 0x165414f85e09483)) (q (w 0xa741204a438b22 0x3bc271847a948b 0x2400886c6948f 0x1cf2524c7910026) (w 0x18da525c1ab033e 0x80c2af4a4d8baa 0x1dd63ba8a28949f 0x28f431c4a298b9e))) (q (q (w 0xec01c812894a3 0x1fae00487ea8253 0x289a529ca350abd 0x18ec41047c38f86) (w 0x17a419e89ec944f 0x2437349ed86da 0x295615085e08dcf 0x295e1d4859b0add)) (q (w 0x296622d84d308f5 0x157a52dc103024d 0x27aa2d7c5af0a8a 0x27b24f5c6390b5a) (w 0x4434349ed856a 0x1d5e3ab80090026 0x16bc2b1839d0cdd 0x7ce0f9824c94bb)))) (q (q (q (w 0x297e22d84c108f5 0x2986154833f06d9 0x298e0cb834106dd 0x299623d841108f9) (w 0x299e21684310a5d 0x29a61c783910c1d 0x176a535c6570745 0x10cc2f74a6d8d6e)) (q (w 0x14642964a6f885a 0x29ce16682f094e3 0x1cb253ac6b90bb5 0x49a53bc333066e) (w 0x7dc2af4a798302 0x29ee37a869a83ef 0xdca53ec1ff126d 0x2a0615d8a7f8356))) (q (q (w 0x4b2541c6131219 0x9320cec051033a 0x22243f942af855e 0x1b9e40286e6950b) (w 0x2612402c20710a9 0x4436d4a87833e 0x204640880130012 0xbfa544c3510601)) (q (w 0x176a545c2cd06a2 0x16f43374a8d8d62 0x92a2dec5af14ba 0x7c417b4a5d845e) (w 0x9cc20c807e951f 0x6a4325441984ea 0x12e02586a89523 0x1d22354c5d70af5))))) (q (q (q (q (w 0x170c3124a9390e2 0x15c254bc61b152b 0x7da54cc54d0b36 0x10cc2f341f78a8e) (w 0xe0c23c4a9b885a 0x10c42954a9d870e 0x17043114a9f885a 0x13ca551c4eb1543)) (q (w 0x6a41b944f38d3a 0x2252552c2b90d3b 0x1912553c6f10fc6 0x2aae3318aa983ea) (w 0x1922556c28d1129 0x1b1a557c69b0a8e 0x15fa558c2d305a2 0x15142ae4ab38c02))) (q (q (w 0x5de0bb830e956b 0x2ade14582850491 0xdba55cc68f0745 0x14b20bbc34102ee) (w 0x293a0bcc1790306 0x117423e4abb8a8a 0x2a9e4048aa6957b 0x183a55fc4e10c4d)) (q (w 0xdea560c46d05a6 0x110444b4ac3869a 0x225e2f885e90892 0xbca562c2bb10f9) (w 0x180423c4ac7859a 0xa7c11f4ac98aba 0x2b362ca85911597 0x1caa567c5d50af5)))) (q (q (q (w 0x22942b94ad18662 0x19a432a4ad3875a 0x14743254ad58742 0xb641c5451d8d36) (w 0x11844284ad785ae 0xb341814ad988be 0x2aee2db8aba95b7 0xbfc180823d123d)) (q (w 0x13dc29c491f869a 0x2b7e422869a95bb 0x2aaa570c22912b9 0xb544714aab840a) (w 0x2b8e2f183d491c7 0x282a572c1e904d5 0xa5c5724a0b85ba 0xa7e14f863895cb))) (q (q (w 0x66c1b7429d853a 0x1e1430d879c95cf 0x2bae1da838a95d3 0x1fba576c4b1090d) (w 0x15342ca4aef88ca 0xb4c1688aea95e3 0x1fba575c2f31356 0x36426747ef8f56)) (q (w 0x2b3e567863695e7 0xbba4c5c2d11315 0xa842ef42ef8666 0x29ca57ac63b0c6e) (w 0xb041bf4af78666 0xde257dc1c315f3 0x2b0c1a681b31162 0xd842ef48b195f6)))))) (q (q (q (q (q (w 0xdc2561c6370c76 0x10a43184afd8356 0x18bc57fc5d10853 0x2c0e27d86309603) (w 0x17ba582c5bf0bd1 0x193c3474b078886 0x2c2e01a83b69613 0x256a50aca150c71)) (q (w 0x11244e1495b81da 0x2c361d784869387 0x4ea587c4fb0909 0x15ea588c487005e) (w 0x118c2414b138c02 0x2c5e22c848e962b 0x196e330865b00fd 0x17ba585cb0b0add))) (q (q (w 0x110c2974b198a4e 0x2c7628185389637 0x15cc2b885cf076d 0xe4c2ae4b1f8a9e) (w 0x24c2591c3eb1643 0xefc1ec4b258a36 0x2ca60658108964f 0xb92595c5d90bdd)) (q (w 0x189250bc2eb142e 0x1c4444a8b2d8c2e 0x16c45964b2f8556 0x2cb61d6848a8b63) (w 0x1a6a598c5bb0abd 0x283c1714b338b6a 0x1bd407082e4966b 0x2cde331864b0c8a)))) (q (q (q (w 0xbac17180f10de9 0x2cee26884849673 0x225259ec5fb0ab9 0x4da59fc51b0a2e) (w 0x6b41b94b418326 0x6b444a4b438572 0x2d1e2928626968b 0x189420b84d50d35)) (q (w 0x18643134b498c4e 0x18aa5a6c4d51697 0x17fc3124b4f89aa 0x2d4e19e836c96a3) (w 0x1e925aac3bf1379 0x18ea5abc2d105a6 0x1274235811b0322 0x180c2bf411b892e))) (q (q (w 0x2d6e0f8857296b3 0x19ba5aecb3b0c4d 0x147a5afc4d509ca 0x170438846ab8d56) (w 0x17243d94711857a 0x2d8e1e38a0296c3 0xe9259ecb3d0c49 0x2bc2f84b65803e)) (q (w 0x6cc0524b67815a 0x3943224b698386 0x180c0f0821105ca 0x7862f2855d0ac6) (w 0x198a5b5c1fd0c91 0x78605a839303c2 0x2db617186030ac1 0x7840ca8a0106dd))))) (q (q (q (q (w 0x78636a87a30f52 0xb9407280f50c91 0xb92500c6030a8e 0xaac0f04b6f81ca) (w 0xb8c2ac8b3c83c3 0x17ec31285570c06 0x17a414685da8aaf 0x12bc24581e106da)) (q (w 0x150c22187b10a06 0xb8c2ac86b30a8a 0x1c2c3d186d51402 0xb9407c87ad01da) (w 0x7862ab87b70c06 0x2b7a577c7ab15dd 0x140c3d881a70882 0xf1c3d78aef090a))) (q (q (w 0x1b41f983f1074e 0x7843d384b10b3e 0x81c3d6870b0e96 0xb9417180f901da) (w 0x1b543d187a91402 0x150c3da85450c06 0x78621d85570f6e 0x179c2f882850bb5)) (q (w 0x280417186b30ab2 0x151430186d50f46 0x21820f0c1e10a86 0x44c4e645578c06) (w 0x1e1425486b38472 0x1e12430c6130f5e 0x1e92500c2c512f6 0x96c08682d700c2)))) (q (q (q (w 0x2b7e11c830505fe 0xa0614282810af9 0x192c32486f516dd 0xdbc0ca81a30502) (w 0xe6448442818c22 0x2dc6252848695df 0x134428189050f6d 0x1c2c5b9c4af0916)) (q (w 0x3e407683930f5a 0x1ec417182eb0ac2 0x2dd610681e112f2 0x14b405a81850c95) (w 0x1a6a05ac2830a62 0xdbc05a84d70b5e 0x1ea45b987b1034e 0x1eb438586d50f46))) (q (q (w 0x3d41c983970c92 0xb2416580f901da 0x1e8c17182eb0ac2 0x8343d381e10daa) (w 0xe4c5b94b7596ea 0x157c20983a096e7 0x190434484710ac2 0xbac16482cb01ea)) (q (w 0x78436a87a305c6 0x4fa5bbcb75079e 0x1e1411c82610526 0x2de63d586d71402) (w 0x2dee09f81890275 0xdca5bec0ad1261 0xa041b64b7f857a 0x2dde1068b768503))))))) (q (q (q (q (q (q (w 0xb925c0c4e3038d 0x2e043d884b316f2 0x167c5bb87ad01f2 0xc1a5bccb7500da) (w 0x1e1419e823914b6 0x67c17282c506de 0x1eb407c8b790e16 0x81c1754a5b96ee)) (q (w 0x296c5c1c74b16f3 0x296e5bb87ad01f2 0x12cc47081cb0a71 0x2e1619e87ab0dae) (w 0x4b41b980ad00b9 0x13445c2870b033e 0x1e143228655038e 0xb14165874b0502))) (q (q (w 0xb9410381fd0422 0x1b543d187a905d6 0x3e45ba83cf03c2 0x296c3da8b810f62) (w 0x1ee20f0cb770f5a 0xd4c31c42818dba 0x73429c46dd8bba 0x296e25981e10f42)) (q (w 0x1eb407c89770501 0x13444db87b70a06 0x1e840e6820714b6 0x13a44db428183c2) (w 0x190434483a0936f 0x263e07c898e94b7 0x3d4164841314b5 0xb8c2af856101ca)))) (q (q (q (w 0x1e8c4c7855705d6 0x263e10383cf0daa 0x15845bac3930915 0x138c3d684b10aae) (w 0x1ec4103898f09a2 0x3e434642818502 0x12bc58e498f840e 0x145c4f44b1d839a)) (q (w 0x2dc62318b708a2f 0x1a6c26b85170f5e 0xe4c1cb86491576 0x181416482cb01ea) (w 0xb8c17585610bf2 0x1e8c3d48b1d0f62 0x81c0f087a10daa 0xa043d3898f0f5a))) (q (q (w 0x2dcc2b044d78aae 0x26dc2ab87b105c6 0x263c3d684d70f6e 0x1d2c10382810f4e) (w 0x1c2c0768b828503 0x16b445042818502 0x155e10682ea89af 0x157c3d685ad109d)) (q (w 0xb8c175860301f2 0x2d4417148a1841a 0x8344dbc5c9131f 0x13742788b32963b) (w 0x24143248b338c4a 0x39407a85ff0592 0x2cca5a8c2eb05c6 0x2cce2ff89050dea))))) (q (q (q (q (w 0x1a6c26ec4dd1695 0x192437785c70b6a 0x84459982e501ca 0x22843db8b5103fa) (w 0x171e36a87a30f52 0x1ec4450c4e911e1 0x191c0a34b338b8e 0x8e408989f8828f)) (q (w 0x184c3da87af0f72 0x129424e46478c22 0x145c3d789f98226 0x19241e7869b0796) (w 0xb2416580f514b6 0xbac20985b70c0a 0x83448a88c705c6 0x1b5c36a87a30f52))) (q (q (w 0x1ec43c281c70f5a 0xc125a5c5790b8e 0xd340528b518222 0x28025b9c2c1057e) (w 0x96c0f882e313fa 0x2d2c3da823916e6 0x7843d082810f0a 0x2b7a4fec6d70f56)) (q (w 0x19c1a68a01123a 0x1ed411c8b7313fa 0x1eac36b87851696 0x1b5e14081e10f42) (w 0x8440bc84c7028d 0x58c29682c90596 0x68429a82eb024e 0x1e8c36b870b01da)))) (q (q (q (w 0x51e2e387b10daa 0x1e1432385350e15 0x7843d081470bf2 0x83452941478502) (w 0x1edc0a384d10c06 0x2aba0a3c8651666 0x18042ae41638a8a 0x83459a41e188fa)) (q (w 0x185c2da86248503 0x14b64ca8622898f 0x2436f82df14d1 0x22aa16fc0130022) (w 0x10ac4ba45c7842e 0x61e0c3892a8857 0x1e0a323c7370fd5 0x20e4400882112be))) (q (q (w 0x8541c685948daf 0x25c239bc54d043a 0x2f412f47ab85b2 0xb5c1c640bd84ba) (w 0xb5c11d83028fd7 0x25c625088869257 0x25d6078804d0259 0x4724cac4b10915)) (q (w 0x9fc42b418d831a 0x6b41b5830d03be 0x27f61a2837890af 0x982500c8710e89) (w 0x9aa529c041008a 0xdda190c3210532 0x1f32557c32716d2 0xcc45394adf856a)))))) (q (q (q (q (q (w 0x2d2e15a87c49667 0xbda5bbc2b50f8d 0x13bc23d4b838432 0xcac1784b8581de) (w 0x2e262ea85ec970f 0x1a4a457c2d1115d 0x11525c5c2130432 0x87413144558842)) (q (w 0x16b42f64b8d80ca 0xb04135814a971f 0xbfc11a8231155e 0x52e16a8345064e) (w 0xbfc130806b0699 0x3540c6426b94a6 0x294e11c8302831b 0x19603283b107d9))) (q (q (w 0x1222557cab30925 0x2e464918ab38c12 0x9824a7c2d7129d 0xbca5c9c25d005a) (w 0xd8417f4b9583e2 0x2f41614b97846a 0xb4c1794b9984ba 0x10c02283029737)) (q (w 0x121421183b8973b 0x2c842434423890e 0x2e7e268862a9643 0x2e4428784fd0011) (w 0xbec24f4b91876a 0x8641c74ba18c7e 0x18341794ba38426 0x179a5d2c4671746)))) (q (q (q (w 0x2040b54ba7949a 0x10c02283049753 0x2eb62ef86389757 0x16fc5d7c20d1229) (w 0xde41a98b689763 0x9a42d54bb386fe 0x64417f45ab8bae 0xe6c4284bb58606)) (q (w 0x150c4c44bb7872e 0x11ac08b849e9773 0xdec15f8b689777 0x17c1314b6986f2) (w 0xcd44584bbd8582 0x8d41ab82fe9163 0x1c412f435785aa 0x28240524071817a))) (q (q (w 0x11c1e44a09869a 0x224e5ce88928793 0x127a504c60b1411 0xf5217cc60d05f2) (w 0x16745784bbf8726 0x8e42cf826a95e3 0x1684496426b8c16 0x167c135889e925b)) (q (w 0xafc504426b8472 0xf1c13585950582 0xbfa135c59f0472 0x28261a2889f85aa) (w 0x15da5e0c23915e1 0x16841d8806508aa 0xc740ab863488ab 0x2c4c24941578652))))) (q (q (q (q (w 0x2cc05885ec9627 0x17b61df8b128163 0x3c00283210dd1 0x1a4a0a9c15305ba) (w 0x1ba640a80130022 0x158228fc6af0a3d 0xf52357c39b0422 0xac0ea4bc38886)) (q (w 0x2f161d684868057 0x47a5e3c01b01fd 0x864179411f96f6 0x2f2e07c82e69793) (w 0x1a5435083c10d51 0x7a60f482408d53 0x116c22e864f0d51 0x205400486e88483))) (q (q (w 0xcfc0d6864a8d53 0xf2a374c36d06e6 0x11c1e643cb808e 0x76602381d8879b) (w 0x1f625abc2cf16ad 0x153452b47d9807e 0x2e362d08b8c94af 0x14d2032c5a100c9)) (q (w 0x167439b4bcd858e 0x234625588d08e6f 0x250a015c0bb0055 0x2e741f4492d925a) (w 0x1e2e364878a87d3 0x262a4a1c38715b1 0x1c58f498b801e 0x296e1c18a5a95b3)))) (q (q (q (w 0x2c4a22ac21d08a9 0x10c428e4b138c2a 0x2c7e2188b3e8a3b 0x2c924e1c42d1385) (w 0xe0c5db4b258862 0x2d653380b4967f 0x225a28bc45f0a2d 0xaf4597489794de)) (q (w 0x25c62318970857b 0x262a0a9c00b02a5 0x2c085498b801a 0x2cbe04e85de8217) (w 0x18b25dbc067026d 0x12c44524bcf89f6 0x279c0d748a5875a 0x2f46254853893cf))) (q (q (w 0x8fa5e9c6590d29 0x16442a888c50dba 0x7d432445978b2e 0xa641b348c5840a) (w 0xa665da82ff03de 0xc721b3c4e50c55 0xe640f04bd5829e 0xb8c138862483c3)) (q (w 0x1baa138c2c70626 0x5640b54bd7876a 0x114a0b5c37506aa 0x2f6631c837b0366) (w 0xdd40b584cb02e5 0x1e443cf8bb317b2 0x2ac401882cf0da6 0x284a0b5c88505ee))))))))) (q (q (q (q (q (q (q (q (w 0xd2c18d43758c36 0x5ae0b582f08997 0x1bd2071c0e31455 0x1434524479181ea) (w 0xb3c1784a1389f6 0x5c405b80849457 0x15443f408582de 0x5c62f9862482df)) (q (w 0x1d72214c4290c5d 0xaec3a3487f8576 0x2f661ad87669767 0x2ca2351c6a30895) (w 0x3ec07489139226 0x2f7611d82fe97b7 0x19142d78ab71519 0x3cc38e4a8d8bd2))) (q (q (w 0xd5c0524bdf9036 0xd1c5b44bb5976a 0x20521a3c32715f6 0xc0221cc4390c6e) (w 0x129443a48158206 0x2da6089849e95f7 0xee25f0c1f10491 0x12142b6803507c6)) (q (w 0x6b43284be38912 0x2f9e19682f097cb 0xc0a5f4c1ff05d5 0x119c1c74beb821a) (w 0x2fbe10b821f17db 0x18aa3c8c79105d5 0x18aa278c5c109e2 0x17041b34bf18b82)))) (q (q (q (w 0x2fce1df848e86cf 0x2fd607080f10c9d 0x2dfa5fbc64f0d29 0xb544ab4bf9835a) (w 0x2ff61c983ec97f7 0x29ca5ffc1ab1309 0xcb43184c01866e 0xb9c1c98b5a9807)) (q (w 0x17dc2fc80f312a6 0x3016251887496b7 0x14343234c07878e 0x2042604c51109f6) (w 0x207c3a1850f09fa 0x30362f9892e9817 0x293a4d4c19f1351 0x81c1734c0f8b7e))) (q (q (w 0xac41264c118bf2 0x3141304c1383fe 0x24b403840bf817e 0x98a038c54d0e6e) (w 0x16740384c158546 0x24ee39b893a982f 0x1f0a60cc2071661 0x212260dc72d09fe)) (q (w 0x10e405248498872 0x218e21c8862814b 0xfa2436c43910d9 0x10e447043e98872) (w 0x239621c88e491c3 0x272a1aec43906b9 0x10e414949cb8872 0xd3621c834c8527))))) (q (q (q (q (w 0x2662009c4390025 0x10e408549998872 0x4621c80108217 0x247a004c4390011) (w 0x10e45c8491f8872 0x52e21c814a9723 0x22c216fc43905bd 0x10e45b948b18872)) (q (w 0x61e21c818696e7 0x9aa4e7c439139d 0x10e45da426b8872 0xd1e21c8346976b) (w 0x2c6a21cc5ad0ae1 0x17cc5ae4c1d830a 0x307e28687c296bb 0x18ec31b8b2f1395))) (q (q (w 0x17e44fa4b2f808e 0x308e30a882a9843 0x10e2612c39307b5 0xa0c59b443983e2) (w 0x30a60c0812a984f 0x1b9a615cc210fed 0x142c3a24c2d89fe 0x142c39c4c2f9066)) (q (w 0x30843e24c319032 0x30d643887969867 0x30de02180470935 0x184c415891912b1) (w 0x208407981269233 0xf1c24e81031232 0x6ac309882b12b2 0x1f9a48cc7d11066)))) (q (q (q (w 0x4ac081849d077a 0x20ac48c880100ae 0x1f4441981ab0c26 0x166c2a68b5a8fcf) (w 0x20840798c111072 0x184c41589590946 0x7d40c08b369233 0xb8c552836f0552)) (q (w 0x15c095897506e6 0x6ac3f389191002 0x1fc437f85f91066 0x20823f3c7d11026) (w 0x25c4415491993ea 0x2d7441f4c398c26 0x20ac23184a11872 0x1d9448c87e70c26))) (q (q (w 0x2a0441147e78bf2 0x2f1261cc6130f8e 0x30e261dc4a308c6 0x3b43a04c07980e) (w 0x20d42428c110a22 0x128c3088c071876 0x1d6a603cc3908c6 0x301c30988db180a)) (q (w 0x2f3443d872c91b7 0xb643d086bf076a 0x118c30782d505ae 0x184c54087c70f0e) (w 0x1cf2602c54d0242 0x541da89a910f6 0x118c30782d705b2 0x1fec3cb882300ae)))))) (q (q (q (q (q (w 0x184c2a68c050f92 0xac4518487b8242 0x2a043e587bf040e 0x28c24d4c8db10f6) (w 0x1f243fd820710fe 0x236c43d89a9105a 0x1f34540882e90f7 0x122243dc87b0c22)) (q (w 0xed44da49a989a2 0x183c16b82d90d0e 0x1d2430887610a9a 0x26d6309875b08c6) (w 0x3840c281fd0f15 0xdbc1718bf90556 0x6ac2fc837305ca 0x1d7c0d589751636))) (q (q (w 0x1d743a981ab136a 0x21ee46d887b0e9a 0x166c2a688731205 0xb5430748738be6) (w 0x25d6009843691b7 0x38446285b10d35 0x217c17184e509aa 0x118c46d87a1119a)) (q (w 0x1f343e387870a9a 0x1f043dd86d90f9e 0x184c30885f91502 0xb8c0fa8730936b) (w 0x3840bb8aa514c2 0x236c3d882e501e2 0x1e5c411854d08c6 0x17e44da87c9105e)))) (q (q (q (w 0x184c308887b0be6 0x20c4497882c936b 0x26d443d85f31502 0x1f3c60c87ca954b) (w 0x21ec2fa89b5154a 0x139426a82bc936b 0x1d2c1b981770c4e 0x17cc2fc854d11b6)) (q (w 0x6ac364874f0eaa 0x1d2430887610e9a 0x2a96309875b08c6 0x2a94602c92f0ebd) (w 0x21ec4da87630eba 0x144c616487b8be6 0x2a964fa8758936b 0x30cc43d85f91502))) (q (q (w 0x27d440c4c0790f6 0x17e443d8c071823 0x301e19e87f290f7 0xf5a3f3ca850fcd) (w 0x3b4396850516ea 0x40c3df80571296 0x21d424c83bd078e 0x18443e684630942)) (q (w 0x23d24a5c6130f8e 0x252c61948f585aa 0x2d723f3c87b0fce 0x12844b8876308c6) (w 0x1f9c43d86130eb6 0x1f9e2fc87e7154a 0x10a443dc4fb0d51 0x17e4433494b8c62))))) (q (q (q (q (w 0x2a962e7862c950b 0x21c43cd4b758a1a 0x44009838a9833 0xed41d986df185b) (w 0x88600482209867 0x4400480130029 0x304e02b8c129873 0x2a9261dc87113b9)) (q (w 0x3640aa4c3d8a0e 0x310607982e6987f 0x121a08dc3c70235 0x140416f4c43876a) (w 0xd4c431853915ba 0x30dc31d83510696 0x1f9a431c4630942 0x1f9e54287651526))) (q (q (w 0x1faa549c3c507a9 0x2b7630787eb85b2 0x184c41584631246 0x1e7c11c859d15e2) (w 0x30de4ac854d0fce 0x2082622c46b0c1d 0x16742a68c3716b6 0x21925adc7e712b2)) (q (w 0x143443d4c378bf2 0x2d6c61b883890f7 0x30de0f8885496b7 0xdca623c2350149) (w 0x208c0d58c4996ee 0x30246054c4b8c26 0x1fac5784c0b88e2 0xb541834c4d8472)))) (q (q (q (w 0x10441ea4c4f86b6 0x314e2868c3898a3 0x15345788b9115b9 0x20b256ec2390b3a) (w 0x1cf41718add041a 0x2ffc3cb82e501da 0x2b7623187e70bf2 0xdca3a0c8fb0e81)) (q (w 0x2b7441781ab15be 0x183a56ec6111896 0x16742a68923189a 0x110c34a8a9295bf) (w 0x7f41c987bf0c9e 0x23ec17184890946 0x3b4070872d0a22 0x1eec2fc82e501e2))) (q (q (w 0x2b7c3e587c90db2 0x184c3e384630f9e 0x1f9c30887cd0f0e 0xf245784a9395ba) (w 0x24bc412487390e6 0x118c56f487390e6 0x245e2ea89169897 0x118c56f8c0d0f95)) (q (w 0x2b743e687c70f0e 0x1f9c30886131526 0x2a4c61d8b5a9527 0x18ec0c78c3e95bb) (w 0xd4462682fe987f 0x1bf461f4c558472 0x2dd43078a49134e 0x31543ce86d311d2))))))) (q (q (q (q (q (q (w 0x118c2ce854d1246 0x16545c987ea8dfb 0x2a4a5c9c60b0472 0x1ca261fcb5b10e2) (w 0x30fc3ce88e90a6a 0x2b5a29aca930bf2 0x134412d86eb005e 0x273c171862703e2)) (q (w 0xc1417f80430232 0x17cc2fc823906a2 0x10e431241198fce 0x10e62f985f905c6) (w 0x1e62474c59d0a9a 0x4644748c3f925e 0x2d6c3f385f30a6a 0x209a08ccadd1526))) (q (q (w 0x52a29ac6110c26 0x3064549414b93ee 0x46608c861116b6 0x27d408c8bff0f89) (w 0x30843c948278bf2 0x17e44138c1093ef 0x27dc5ad88710232 0x20ac4b881198232)) (q (w 0x209e2fc89190c26 0x24662d68b770bd1 0x4644b888410f8d 0x27de31d833d0c26) (w 0x184c2fc89f5102d 0xf1c4a085949527 0x1f124a0c4a70b3e 0x31346224add9082)))) (q (q (q (w 0x15342b9821d0e6e 0x2b72608c2390b3a 0x18ec19e89f71842 0x21cc4144827904e) (w 0x1d0a439c6130be6 0x118c25080ed111a 0x2d7408c85f905ca 0x46443984a108c6)) (q (w 0x21ce41387e70472 0x16662cc81d90b25 0x30340908bdf05c9 0x27de4fa881e911b) (w 0xf5409285e506e5 0x16b42bb839307ae 0xb94171817103e2 0x1f9c2ce85f91856))) (q (q (w 0x1f9c11c8af1077a 0x2a4c4a089f7111a 0x1f9c11c81190bf2 0x5c44fa87c482e3) (w 0x5c62fc882710e6 0x248c36380d70c1d 0x163461f80d788c6 0x1d442f982330b0e)) (q (w 0x161e4ee84a110ea 0x1534038800f01ad 0xf1c2c38c3f0b3a 0x12843a8879d10ea) (w 0x1f9c2f989dd12e2 0x1c60b881210232 0x1e4a06bc4a70235 0x5c4038811b93ea))))) (q (q (q (q (w 0x2b0c4ac40718bf2 0x1c603886110f36 0x46461d82e110c5 0x21c408d807116b6) (w 0x1c60388b5b0bf2 0x24b208cc0610275 0xa4c09b411b8b3a 0x8e418283031726)) (q (w 0x30343ce417180c2 0x2c1a2f2c7990b0f 0x6f409f47518576 0x209e03480a48fcf) (w 0x1f9a42bc19b10ad 0x44405247e780d2 0x272c17f8301047a 0x17d42b04863973a))) (q (q (w 0x8c0748aa890e7 0x22362fc82e505c6 0x20610e8081006d 0x238246fc23111bd) (w 0x1652470cb9d1396 0x2a8c34d492d8476 0x2e224fbc5f30b62 0x21b44e44a938876)) (q (w 0x12a4597849c9547 0x14442454aa98226 0x2b762ee85989587 0x8e447080a50c16) (w 0x2d6e1e5849c965f 0x213c3168bcf18a5 0x2e262f98abe96bb 0x2f7e27c850705bd)))) (q (q (q (w 0x29260cc42905bd 0x22244204c21837a 0x30ee00886c29857 0xdba61fc4a511f5) (w 0x16b45d34c55867a 0x315e05c816c974f 0x29262cc8710e11 0x98262dc1c9036e)) (q (w 0xfba62ec23916e6 0xea62cd83c70752 0x236262fc23916e5 0x1f641ec4c618222) (w 0x21e608988788fb3 0x44c4d28a850ec9 0x1c8c309882b0f3e 0x1fac1814c6380e2))) (q (q (w 0x44c09c4c6595e2 0x31a619e884098cf 0x3192631c7d118c6 0x1ee20b8c23902e2) (w 0x318c4718c65928a 0x184c415879f0226 0xd32635c0710e46 0x31ac3b289a5176e)) (q (w 0x1e7c089870118c6 0x1c439186131056 0x316c11e88bc869b 0x44c1a68193135e) (w 0x1e7c39187011056 0x198a1a6c61300e2 0x5dc5308bf9111a 0x922446c5f30bf2)))))) (q (q (q (q (q (w 0x26be11488bd83fe 0x1f724e9c9d305c5 0x118c2434c638b5a 0x141c004899898d7) (w 0x11a4023886d17a2 0x1c0a4ccc499093a 0x66c5564c6d92f2 0x1fcc5fc87510b62)) (q (w 0x144c3e14aad92c2 0x30ea637c72d09fe 0x21e261dc0090026 0x129409c4879894a) (w 0x13e45244c718226 0xf145e9805898e7 0x28ea5e9c3d507b6 0x24f43898443056a))) (q (q (w 0xe644c84a3b8b3a 0x28ec432871c98eb 0x1c6c30987190bf2 0x1c454287050472) (w 0x1abc06688569477 0xc3c1b6836f05c6 0x215c17140cd85ca 0x3ec074836d06de)) (q (w 0x215e2f985f905ca 0xd340388a3b13a1 0x16fc106855e9477 0x1ad408d882518ef) (w 0xbfc4a7810d0c16 0x1d6c11c85f5134a 0x5c263cc613150a 0x2e640238737021a)))) (q (q (q (w 0x31ee11c859d15e2 0x1b42cf8c3711a9 0x30dc06687f8986f 0xd843d78c7b104a) (w 0x1d6c63c833d06b6 0x1bb440387df1046 0x17d42f985f90f8e 0x28ec542834d0c26)) (q (w 0x31ee2558b62819b 0x7c41c989eb0ae9 0x3ec5fc82e317a6 0x31ec3a9844305ca) (w 0x17e42a688790eb2 0x2694309861100e2 0x27ae542834d0226 0xe4c1cc8b710eb1))) (q (q (w 0x110c3578bf917a6 0x27ac3af8c7b0ea6 0x17d44d2874d0eba 0x2a14309861100e2) (w 0x1abe51d80cd0226 0x1d5443c88570eb1 0x1d2c54286c90e9e 0x2a1419e834d06b6)) (q (w 0x28ec542874d0eba 0x313243cc6af019a 0x27ae30582390236 0x12944fc8b110719) (w 0x8344394b118226 0x110c5e948738732 0x5c1cc89cb014e 0x1afc3df87cb0006))))) (q (q (q (q (w 0x2c4463487c50f92 0x183416b88d113d6 0x21e411c87ab0606 0x1c406681130d5e) (w 0x2a141a686130c22 0x3361a688711476 0x1abe634863b0699 0x98c3c981f11795)) (q (w 0x27742fc859d0dfa 0x1bf65428749069a 0x1ca437e8c770f31 0x273c033837f066a) (w 0x316c31d835511ca 0x17d435787870dba 0x2a143a486d30c42 0x3341a680710e12))) (q (q (w 0x184c63c87188beb 0x23a43ce46af80e2 0x3342fa8a850e92 0x3342fa85868dfb) (w 0x17d437e87988beb 0x77c3c540cd819a 0xaac0bb830d10aa 0xb9407d80e906da)) (q (w 0x272c3a6874b014e 0x1d6419e835106b6 0x11c30684630b1e 0x44c254849d0932) (w 0x17cc2fc87050eb6 0x2a141a6861300e2 0x175448c4177819a 0x213c24286090b32)))) (q (q (q (w 0x1c438c84af0a06 0x33430981770472 0x163c43988168b1f 0xf2457888250ff2) (w 0xd341ad8861186e 0x1c438c86af019a 0x163e30981770472 0x163c2fac92f1051)) (q (w 0x30dc1e48af1104a 0x17cc357835b10c2 0x1c438c81770472 0x163e1a680cd0c26) (w 0x24d45d58111165d 0x1c642c78351134a 0x5dc1a6861300e2 0x30f408d83b68b1f))) (q (q (w 0x15344a089711822 0x1bc02c46af8472 0x13641eb890b13ee 0xb9407d862708ee) (w 0x1abc3908c4b0e2e 0x17cc2fc8af1077a 0x1c4c3878715150a 0x8e4066858f1282)) (q (w 0x215223bc07102ee 0xd6c38586af841a 0x1c74038834d0c76 0x273223bc07108ee) (w 0x163c23b81130952 0x5de06681770472 0x11de61e8c7317a1 0x21b423b84390f39)))))))) (q (q (q (q (q (q (q (w 0x1b4c2a6859d1372 0x1c245428749019a 0x5dc1a689dd00e2 0x118c44385868873) (w 0x1c438480cd0952 0x5dc21c879913ba 0x1ca42858bd088ef 0xb942ee80f910da)) (q (w 0x11dc3c985e50c6e 0x33436985f90872 0xd344ee80710e12 0x2f141e540cd82ee) (w 0x14d4252846313f2 0x3343cd80710e3e 0x26bc62741778c22 0x1bdc4ac888d0f6a))) (q (q (w 0x1c7c089880d0fd2 0xaec29a879b00e2 0xd3606686110ec2 0x30344bc87411075) (w 0x20742528177106a 0x1c7c29a82bb069a 0x334308876100e2 0x5de30880cd0f9a)) (q (w 0xf2c1a6c06d0275 0x10e608984a513f2 0x215c4b5833d133d 0x1fa437b834d0796) (w 0x23d43da87cd101a 0x10e440e89590226 0x1c438f879b02ee 0xd3630880cd0a6a)))) (q (q (q (w 0xcf418282f90601 0xd3425583cb10ae 0x1ed440687e90dee 0x1f344ac811311ea) (w 0x1e6c0bb8439103a 0x33429a80710e3e 0x1e6c4ac88710c22 0x272a0bbc0cd0c22)) (q (w 0x18dc31d82a11546 0x44c254849d008e 0x5dc554882e808f 0x14d44ac871f0f36) (w 0x1c60388611019a 0xa62066c5511259 0x8e416685510426 0x11ac08b849882ef))) (q (q (w 0xbcc10c8422869b 0x7c4156824c8873 0x161e0de83e888ef 0x161a2c7c04f0de9) (w 0xaac3ec45878262 0x217c3d245e58886 0x18bc2218c628bf3 0x18641ca8aac8def)) (q (w 0x20fc55f84e11382 0x1d9440086f70dfb 0x1bde37f87f11026 0xcbc3c18c650ec9) (w 0x1d9437e88008e3f 0x1c7c37f87f11026 0x222c41046f78dee 0x24c237bc71f0dee))))) (q (q (q (q (w 0x9240cd81ad0512 0x1bf60ff896106da 0x1354272858f0d35 0xab40ff8867049a) (w 0x200441f89b30b62 0x1bfc3f888130eca 0x92226ac6f70f06 0x26b43a2458f855a)) (q (w 0x135626a87650def 0x1bb238fc79105c5 0x1d0601d803f137a 0x91a3b0c42f146d) (w 0x1904144865300b6 0xb24165893101f6 0x7fc433836d05d6 0x66c0d68945055a))) (q (q (w 0x1fc437f83cf0242 0x1d944b088211026 0x13563c184d50962 0x1c7a3c5c2cb16dd) (w 0x68c3254791918a 0x135441947a5832a 0x179421b44d58fa2 0x6b409b804900c2)) (q (w 0xcf41b6836f0326 0x12ac3d589a51256 0x8e42bc848d0226 0xdb4162895c8bcb) (w 0x9840f882a305c6 0x8e4036859f11aa 0x26940cd8c548f6b 0xbfa2f2c1130bca)))) (q (q (q (w 0x1f6611c82d518d2 0x20e43ec86af0f71 0x1ed42f283c915e2 0x13563c184d50472) (w 0x20ca0a3c1470f65 0x1d9226ac7d109aa 0xbfc2f2c33d0fe6 0x163a3ecc4d5059a)) (q (w 0x1d942c7c2f303e2 0x1f6411484d5059a 0x315418047d98fa2 0x15445e483908fd3) (w 0x203452a8598901b 0x2b6c17f8113021a 0xb345ce87d90472 0x10441344d589aa))) (q (q (w 0xec01f84948fb3 0x209e1df8732903b 0x20be27f85130d51 0x9240cd81ad1325) (w 0x25143f981ff12c2 0x1d9426a883d055a 0x20d63c186ff1026 0x20ca41dc0ab13cd)) (q (w 0x19d40844835906a 0x20d43e848578cce 0x16c45a28960906b 0xbfc14b81e890c3) (w 0x30e20f4c2d50636 0xb345f3429789fe 0x21e65228ada90e7 0x221e10f82170029)))))) (q (q (q (q (q (w 0x12540b7846110ad 0x301c1804857891e 0x1f4441a82cd0226 0x300437b488d8eca) (w 0xcf4487805a91a3 0x7a432982f708ee 0x104c3dc86430656 0x18ac30d86170c32)) (q (w 0x204c3f881210c4e 0x2c920f4c83f0eca 0xdbc1b982830572 0x1d140d381b910d2) (w 0x265c4ed802503d2 0xf3c468883f09c2 0x223441584b508b2 0x20cc37f883508e2))) (q (q (w 0x7a626a87650fa2 0xd0442b8b4712c1 0x163c3dc822d0c36 0x1bfc09087f3170e) (w 0x20041df88331026 0xae6252882b0962 0x21a41b782a91649 0x1d140d381b912f2)) (q (w 0x5bc468883f0572 0x12c44158801077e 0xb340f48821094a 0x1f4441986ff106a) (w 0x5be26a883d0eca 0x7a65d58c470609 0x4da154c1b11841 0x1b8a15cc067037a)))) (q (q (q (w 0x82c3244477871e 0x287c1ac80a48b1f 0x2921acc2b905fa 0xae409b86e38362) (w 0x86435a483580c2 0x86435d48578426 0xae437148698426 0xec404084548dc7)) (q (w 0x84c10c801488ab 0x23a662a81e8911b 0x20d409b80a30326 0x2eec15c869300c2) (w 0x1d1408988b50e02 0x242e41987831702 0xb345dd8b8b05e5 0x12ac41083cb1216))) (q (q (w 0x6c4474490b894a 0x6c615c81370326 0x1154474cbb11071 0x31a44a7445580da) (w 0x6c408684550d26 0x23a222ac7d100da 0x11543a248e98b42 0x20f42388b81096a)) (q (w 0x13540b7890b079a 0x15fa22ac7d11066 0x243e46080ff03ba 0x246623080cb0925) (w 0x217c2048027121e 0x1ee41eb83d910aa 0x56c0d883590092 0x204c3f886ff0242))))) (q (q (q (q (w 0x244a1acc3bf0e02 0x123c24980f50a36 0x180c300854b05ca 0xcf418282290afe) (w 0x1d140d3878b06de 0x1fc437f812106b2 0x2d921acc3bf0cd6 0x1554593841313be)) (q (w 0x110c44b8bc30bae 0x96c12f82a30b46 0xefc40987f10dfe 0x8a448e883d1002) (w 0x146c30286010afe 0x4cc24a84931626 0x20041df866b0206 0xd6441e88210962))) (q (q (w 0x115441084b11002 0x5bc485882b107a 0x11563e8883309aa 0x86c24ac9651071) (w 0x1e0c16682f303e2 0x5bc26a883d08aa 0x11560898b5a82df 0x91e15681ff048d)) (q (w 0x135630687eb12d5 0xb241658039178d 0x7fc433824d05d6 0x104c52d466b855a) (w 0xfa2485c2c9112f 0x243e09d81390176 0x18c3f549138226 0x115424e89130276)))) (q (q (q (w 0x1e2c3c844558226 0x11644f489da8f23 0x11be266846e923b 0x244a495c1810921) (w 0x13ec60f492d859a 0x25661148ada9283 0xfa24aec10d0275 0x2b5c086813d0186)) (q (w 0xfc41f783b11186 0x25ae03685a111be 0xfba4b8c0410275 0x264e03683ad0b42) (w 0x8e42ce873711a9 0xa6418b81ee933f 0xa66118894f0a9e 0x84c5d1838b090d))) (q (q (w 0x4ec1798bc90086 0x86c5f68422862f 0x18402082f30426 0x257418b442380da) (w 0xb924d9c2cd0846 0x1a4a4e6c2cb01d2 0x251437e49dd821a 0x1bf640986ff055a)) (q (w 0x1d924efca611555 0x1bf63e888330dfa 0x27a621d83eb1001 0x27a24acc10d12b1) (w 0x124c29883bd07a2 0x4ec09f81030326 0xa2443043d18726 0x146c156836d0496))))))) (q (q (q (q (q (q (w 0x1bfc48e83950a2e 0x13844ed88130fe2 0x1a5a1cac8d1107e 0x16c42e485cd0c32) (w 0x1fc41ca862b0c4e 0x13844ed80251026 0x1164468883f132e 0x13844ed83d10092)) (q (w 0x20ac22c88d1107e 0x1d9437e8783125a 0xe5641987d102de 0x23a413082a306e5) (w 0x2941df82351002 0x40c0c981bd0926 0x1c040d8813f16f6 0xf4647b87b88363))) (q (q (w 0x20ac22c81b11079 0x20cc5c0874508aa 0x6c60b783950fa2 0x19d4371827d0ccd) (w 0x111423d8b290272 0xf6428d81030a46 0x20041df848f137a 0x11640d8804900da)) (q (w 0x48441e84551056 0x1c0440986ff02de 0x20cc5c08745072a 0x9f64d8813e8363) (w 0x20e2222c16f0fa2 0x20041e48af118ea 0x1acc222804900da 0x20cc0b781b10472)))) (q (q (q (w 0xa4c17f41b1872a 0x6f4052823504b6 0x257409f8b7b1716 0x19c2222c2cd0e02) (w 0x9459480fd0cca 0x11ec23c81830196 0x11641df8493091e 0x2b6c0bb89dc8a2f)) (q (w 0x5de41e8239176a 0x19c03688010a2e 0x20ac270844500c2 0x56c6008913107e) (w 0x1e0c16687010242 0x25745c58ac6888b 0x6c43c1839502de 0xefc4f089bc8a2f))) (q (q (w 0x20040bb89131056 0x184033806d0056 0x1e0c16684450a2e 0x1c040b783950362) (w 0x19aa015c8211066 0x1f4423887f10242 0xb2c07f417782b6 0x5dc01541b18592)) (q (w 0xe564d6883282ef 0x1f441ca81770e89 0x198a0bbc7830eca 0x29842d8862716be) (w 0xab45a183730336 0x2e1c41f87b90c36 0x204c3f886ff1802 0x5dc41986f7059a))))) (q (q (q (q (w 0x3fa0bbc7d10eca 0xb8c2bf802303ba 0x1814300846105ca 0xefc1ac81030926) (w 0xe563f886ff0242 0xe54400806d04f9 0x11c441e84551056 0x56c4d987831066)) (q (w 0xe561068b6c84fb 0x20fa222cac30726 0x2bc441c8445163a 0x8e435987b50792) (w 0x5dc4d9878304fa 0x9f63e8816f0056 0x3d40ee86490169 0xb94171857f09a2))) (q (q (w 0x115c3028601090a 0x1bfc1ac81030926 0x1e2c4bc84710fe2 0x1e0c0d3836f077e) (w 0xf2c4fc882b1366 0xfc205ac83d1002 0x2dec0ea80c311d2 0x1b44d98783027e)) (q (w 0x20f405a8455079a 0x5dc13e87451066 0x2d63e8816f0056 0xb14030899d05c5) (w 0x253c17f810d0d26 0xa8c1b7833d134a 0x69c05a823906e6 0x1f44419827d0e8a)))) (q (q (q (w 0xac0bb89b30f06 0x87c363402b82de 0x87c10b8686816b 0x5de1cf856082df) (w 0x18ba0eec2cf0c1d 0x2cc4f3427d8ad6 0x16440f18aca86b3 0x105c2b144458b2a)) (q (w 0x145e5fb83c288ab 0xee2291c2cf17cd 0x85c05a40338066 0x15860cd8be4816b) (w 0x5da2b5c4fb18a5 0xb3c5c341778412 0x199e16e88588413 0x183a335c3b10aed))) (q (q (w 0x7e4171467585b6 0xbda359c6f50d2f 0x1b1a371c729066e 0xcdc44282130432) (w 0x2af2371c7290dc6 0x2e0c35f46f781d2 0xbda37ec8af110a 0x1f523dac88510d2)) (q (w 0x10e242cc5bf0886 0xc5c23382f30436 0x5a409f43178846 0x10e62ce85728847) (w 0xbda430c465161d 0x218461948af911a 0x249c5f7848691a3 0x2e2c17b48e9875a)))))) (q (q (q (q (q (w 0xbda4aec885123b 0xac3cf4997843e 0x26760f889d88057 0x1c3a22ac41108a9) (w 0xe1c1c187db12a6 0x26c637a82e292a7 0x29ea4ecc6570741 0x27764be82e509b2)) (q (w 0x15f24f0c5cf0c69 0x86436149e98512 0x6432d49eb8426 0x196e28989e08033) (w 0x5ba4f0c32b05ed 0x86434f416f8436 0x136431349f78e4a 0x28de22c8bf2943f))) (q (q (w 0x272251dc2130db5 0x2cc0d749c98966 0x295615a8b04948b 0x37608a814901b9) (w 0x1ec107804d0051 0x1362d889dc8053 0x297203dc0c90c91 0x65c548411583e6)) (q (w 0x7ce28588f68293 0x25d6008800912e9 0xdca41dc0391075 0x103422549dd8346) (w 0x92a206c5e90bde 0xe401e86c90576 0x29ee16582e494bb 0x2ac2542c06704b5)))) (q (q (q (w 0x109c0194a91859a 0x109e281856a8067 0x5aa2b5c1c9176d 0xb5c5ee416b8662) (w 0x2aa630a8bb89547 0x1d82555c4b11619 0x185451b4761807e 0x10e62a68438946f)) (q (w 0x3724e4c1cb1391 0x153408d40dd85b2 0x266e255899a8237 0x20d202fc05f0101) (w 0x18742d540818006 0x17b630a85ec8b57 0x5c241acb9d1769 0xe240b141718b3a))) (q (q (w 0x66054801882c7 0x2662054c42d06b1 0xb5c14c43598952 0xa61cd80288533) (w 0x266a120c5f70481 0x16cc2d543898b3e 0x16ae16a88348737 0x9c200cc0390031)) (q (w 0x85414c42718c36 0xa607580288533 0x1dc2120c4590481 0x17de3bc877f16c6) (w 0x29a241ac0a90be1 0x11ba4ccc0090026 0x1a0435c40db81b6 0x1a0610c8a3a88df))))) (q (q (q (q (w 0xbca4cdcae10491 0x130444a4a3b843e 0x2ac63b7816c955b 0xe2a55ec2d70d79) (w 0xed42454abf806a 0x2b2e2d08ad29587 0x117e260845f091d 0xfa2570c5490af5)) (q (w 0x16e435041c5838a 0x109c31845b98b9a 0x2c3e5ea8a48961b 0x1dfe3bf83c70ef1) (w 0xbaa359c6b30c91 0x2c4e07d8b118416 0x2c2c2b84b258d66 0x287e30c8a1e9617))) (q (q (w 0x2702597c4eb17e1 0x1e7a5a2c4eb073a 0x28ba5a3c63b14e6 0x8403f4a2f8656) (w 0x2d1a010c27704ea 0x26140cf833d145e 0x1f7c376889480ff 0x2d1e10f82f4945f)) (q (w 0x2b1a5adc613162d 0xaf434e4b5f8432 0x287c2d88b2f112a 0x10bc58b88068d3b) (w 0x204c37f869c96c7 0x1ee419f83410fe2 0x28ba03fc07f1112 0x6a45bf469d900e)))) (q (q (q (w 0x2dbe50f8850945f 0x2d8a53cc17b14f1 0x9c0264b718862 0x25f427589371212) (w 0x3cc3f888130dfe 0x2426444879e809b 0x222403f804d0f05 0x1fe0d58a66809b)) (q (w 0x20c24bec1f11461 0x922284c7430a12 0x444cc4b838406 0x2ed622d847a970f) (w 0x177a5c3c6df170d 0x115c523429b8536 0x3bc2718976976f 0x29e45be89a0978b))) (q (q (w 0xb941b982c70506 0x10c45ad49a181e6 0x173c46e4b7d885e 0x2a1c3a24bc791ae) (w 0x13441f88ef1797 0x20544b348ef9112 0x1d1407782cd067a 0x242416682f1066e)) (q (w 0x23bc419804d107e 0x217c3dc48159112 0x13441f874503e6 0x136444883301e6) (w 0x1bfc026819f1341 0x222440a87831026 0x1340d589a0809b 0x20543c188130dfe)))))))))) (q (q (q (q (q (w 0xcdc31a404d9112 0x20560248bfc83e7 0x2102477c8850d8d 0xb345ce404d809a) (w 0x259e13681ee9213 0x1d9a4d0c35b05fd 0xd6c5d64bd380e2 0x62e0c58364975b)) (q (w 0x25a25eec2c70f09 0xa5c3184be5841a 0xa4c05d826097cf 0xfcc0ec83ea97df) (w 0x177e2bc85de87e7 0x2daa289c513052d 0x3843594b6b8422 0x102c2794bf185ca))) (q (q (w 0x2fc637a8bf097ef 0x2ff634d86191691 0x196c5ea8a0b1331 0x266619782d506b6) (w 0x2eb2505cc330ae9 0x2eb61ad835712f6 0x2f3c606c50d05bd 0x17342794c118c5a)) (q (w 0x23345e68625098a 0x307e2d8861b04e2 0x1892610c2a506d9 0x1ca42e1820915d2) (w 0x124a61bc985033e 0x2ce21c3c385070e 0x17a259ccbf10416 0x65c60f8931051a)))) (q (q (q (w 0x170c4c28a2f1082 0x1b443c78767056a 0x30dc290804d0f12 0x2ffc3cb41978f3a) (w 0x5ec6144197832e 0x307e16682fe97e3 0xaa4c4c6131311 0xbfa614c1cb18b6)) (q (w 0x5620f2c1e303ca 0x31a0acc46708ca 0x78c112824f04a2 0xc041818b9d1396) (w 0x30de166816d129a 0xf8c13082fb0c75 0x75c25d80c10176 0x11dc44d80dd022e))) (q (q (w 0x86410984850912 0x5a41548849174a 0x2e5c48482f302ca 0x59659982cd14e6) (w 0x1b6c34385c90fc1 0x420ebc6ad0d32 0x143c5c346ad899e 0x1e8412a87ca8a1f)) (q (w 0x24261b7889b8f9e 0x249c10b821f0719 0x13f4166850e9873 0x311e54087208a1f) (w 0x189c315861b16c1 0x20c4623876296c3 0x17d44124c4796c2 0x1c622fac5f30c26))))) (q (q (w 0x2ab2625c8231502 0x124c1c38491085e 0x8a414483070206 0x92401c833d02f6) (w 0x9341b680ab08aa 0x115615689610406 0x2a0638e8a811059 0x301222acc4b08aa)) (w 0x2ab63a587630c36 0x2ab412482031501 0x1503 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,14631403653),(8,14631403667),(9,14631403683),(10,1008895386771816544),(12,23576857594766550171230217),(16,81002014753200038746488848),(20,454903696485195781),(21,1144037463540572278),(25,125357748953229),(35,9408852905719020052633),(37,26391030734853),(38,5704785945),(44,9740061028098951421956),(45,9740205143287027277828),(46,9740205152083120300036),(47,8449491584205209084037),(50,8449545644995675234437),(55,3252489),(56,974901),(57,900812294115631236),(58,50583239565332),(59,990895282853224461),(60,486411302160539665),(61,14647376859956772913156),(63,53331616079897),(64,6420228132309881241733),(66,8117486230120816656516),(75,14942214005766452543494),(82,95668115996806),(84,237708969987889299084955287558),(88,60480387555345),(90,1031424382374027410),(94,1044928033423917201),(95,1044950023857815697),(102,1044962120432017571),(107,77077544409622790849085592),(109,117661972979867),(110,945856537733341331),(113,50583239335955),(127,1703885825068828578298268649308164),(132,1252017190694215698),(133,64382199801014222205427859),(138,10847144908894574551048),(140,972870438513459333),(141,1040457419346722949),(142,963857191877664914),(143,65289890285392778077814920),(148,1677885447),(154,680108420758126662),(162,1825580282690812405835944039596036),(163,1026922973514604573),(164,119686534126683053747281926),(165,869297544702009501),(168,62870636635070970534658181),(169,120409141239955),(171,5132033995760096718173271728816274),(172,959382731590189211),(177,250093812170447533423001124868),(178,77076880137666259110338717),(181,106115087376541),(183,1031423831544315944),(184,69823915515782244624154758),(186,68726725288021),(187,454917444138770437),(188,53332488216599),(195,797232802361991302),(197,7084410014100092207265),(198,117658147291287),(203,138550679445529),(206,184663529318678545),(216,1703885830812074789711195846787076),(220,68725986779165),(226,8301859089768447713430),(227,50583239565341),(233,68726255525973),(235,76170813164908629290270852),(236,128107467563177),(238,124258908332213),(240,486444290798067732),(242,104465886912675),(243,115460667646115),(244,7010586999660775391376),(245,124258908168355),(249,1139540462862246045),(251,59380406231075),(260,12550840477),(272,8043699249428670226594),(273,125356406538405),(275,869298094726373530),(279,1324114368627269666),(287,819750800968704162),(288,140212619938585350100124480939458646032388),(291,292763115588993032),(298,8389435451),(309,69823399088026170202333318),(312,68723436593178),(318,1139538814198841509),(320,7248584757),(327,12483698859),(329,105015240040582),(331,9335061429123290472544),(332,76775239019109756154749091),(333,16040902827),(334,17114194087),(335,140200484659367),(340,783714856385847430),(343,22542404427784),(348,761194658957279377),(350,2535524053240387856300673834663942),(367,981896881436541108),(375,9335083931726721204393),(380,968382783818195111),(382,842273747377660054),(395,65289853472984818926297241),(399,1148521271623344298),(400,7047503015703278272666),(419,869297543762387078),(420,842273747578904726),(422,118761685704851),(427,102816619552937),(428,9335065929422369661078),(430,1148522920890466438),(431,77076031551403474180931720),(435,8389402701),(442,563009333559468091),(448,89070240825411),(451,64877025058838),(452,8523364146487770816665),(453,887298196832829572),(454,109412279795844),(455,950348591616016516),(456,1022406185653944452),(458,6778552373),(461,58830785101883),(464,11953868503918762827780),(465,11953940561512800755716),(466,11953940565911115702276),(468,69823915664426324584898696),(475,954875284611965060),(476,1026932878649892996),(477,574473094970082794893887996036),(480,179226167279687),(481,179227241021511),(482,179227241136199),(484,14362935495),(485,15436677319),(486,15436792007),(488,1144053408338255930),(499,17047134372),(500,824256599149428880),(505,65289890402512759688601736),(510,14942340130748496445506),(511,923326993851793540),(513,986377388634980484),(514,89070240825423),(518,12396707466273219805200),(524,80999800990782208260308996),(529,8154433762013520011400),(531,139103053717600),(532,16980222140),(533,1031448573240443021),(538,114912656949392),(539,900808995714924616),(540,1040457421158686884),(546,70126220951332925597876389),(549,12396644407632368042000),(552,123159329734856),(553,1076457628526428294),(554,2542589881193813207954900443244361146960453673),(559,531475889428029510),(567,3006759),(570,454910297178931221),(571,8117526748223073468548),(586,139653278392356),(611,8389484645),(613,9408708775686597656746),(618,7969961814379738636420),(619,139100838273117),(622,8389353501),(632,8389238813),(633,2150173130585465956269840052797468),(644,9298154421375527026716),(647,995412627919642781),(649,1139533865859391584),(651,252561531298705554139634515972),(654,8032096675049588280127517135863814),(655,1837521430901375006),(657,16980074677),(662,563009333223923732),(666,15436791927),(681,126459139874978),(683,6778429460),(688,123616244075262640916799494),(693,869287647083937937),(707,8006711184589094887577),(711,119988322805680798748000262),(715,77077802695573816066187432),(716,8781690634858845773990),(725,842273746974982288),(727,7181475876),(728,1024107),(732,15053106174029839581250),(734,118780688424810906686865444),(739,125906699329699),(749,1648378493627318318),(751,16040444007),(752,17047609518),(754,139650795896897),(758,495452589698654230),(762,138553767673975),(763,534845411969048621400455708724),(764,6862918458832794853396),(788,563009333827960868),(800,14351864145614343290884),(801,14352044320389790793794),(802,14499438098204019703812),(803,119860458913820),(804,14647012050793696116740),(805,14610172612439680614406),(806,14794766178158820032578),(807,15089733908562725355524),(808,15089787958356128956422),(811,3252549),(812,3350793),(813,1139536613564973213),(814,3219725),(816,14351918195407746891782),(817,14462598659850004201478),(818,3219733),(819,124259512311955),(820,3219781),(821,8707908163812029923461),(823,14499618272979467206722),(825,3252503),(826,124258908332195),(827,68725986992187),(832,9297974257601974780028),(835,756693807639068712),(837,3252551),(838,454910296507842580),(841,139648849559684),(843,3557179427),(844,1026909785281298532),(845,14610298737421724516418),(846,529870376669163829950157144080),(847,729668911339962396),(848,15053020595190753755202),(849,14462679743887837822992),(852,17047437516),(853,1765463836863447070),(854,990907380433895571),(855,6778478645),(857,14647012061239056580612),(858,963859390498111574),(861,954852191243370580),(862,810737003167514676),(863,864780198695960640),(865,729666712316706840),(867,100066430959748),(875,76775202215699648395091997),(877,1134996176338190460),(878,140203236270255),(879,14631403655),(881,1139510773430951964),(883,119860996178004),(884,980477830443131674390876635142),(885,120960574849203),(887,14610384315710249123869),(889,130306423800013),(890,14647012061241271173124),(891,46733808017427),(892,986394433817075869),(894,864794494696235072),(904,2535571098588731946571302363709446),(911,14647012061240264728582),(920,554626153516774707917492453380),(923,8523427179288354660498),(928,117655663714311),(936,495449290224181289),(939,119860459012136),(944,3763460089245669244944),(951,117659959255191),(954,119860459110452),(959,7416487432919978786868),(965,3557007379),(968,14647012061240600272902),(978,119686534126683053747314694),(981,118209782268051),(986,954866487243645012),(990,70126147164364328548991108),(993,119860459208768),(1002,7248412737),(1004,905319193217540233),(1006,7248412713),(1008,59380540940329),(1010,12752158772),(1011,972888030967963793),(1012,824256598410534944),(1013,109413689352324),(1015,119860459159610),(1017,4362584105),(1026,55529297059881),(1030,69823841719803699407241350),(1032,138553096503420),(1034,8560226109437931724809),(1038,64877494984711),(1043,7379400247656378327068),(1047,139654957080733),(1050,2190737936190730283264697402851334),(1053,237708063293524588113074257929),(1056,532542),(1057,8449599696438547857609),(1058,436899197472735261),(1059,53331481591837),(1060,1013405584475791494),(1061,8389492795),(1062,139104060186805),(1063,139104060448981),(1064,2150158270771006118228631549427716),(1065,864796144299327633),(1066,3959857188),(1067,7896021708000048857174),(1068,55531847360577),(1069,53330676531229),(1070,53330676531225),(1071,3959857172),(1072,139102919524565),(1073,9408879909723054481552),(1074,6778429490),(1075,3557179433),(1076,7822234731705210650708),(1077,15905456176),(1078,1013405584475758726),(1079,120960776315027),(1080,17114341559),(1081,139100771770549),(1082,118761685950662),(1083,1139540462392541341),(1084,69520282108335583481053334),(1085,139654957080789),(1086,35737349365785),(1087,1008898681950707761),(1088,1071983720276500646),(1089,124259109585043),(1090,12617949331),(1091,8449617691592382103648),(1092,2089023),(1093,139102516641949),(1094,8264956589474239889504),(1095,125908175700131),(1096,8560320693827207323812),(1097,7896030720147173081234),(1098,2150158270771006118235229424582662),(1099,269896318663066720822047588356),(1100,139102986444981),(1101,1135032463309357120),(1102,436895897662758932),(1103,104466155495590),(1104,68726255525917),(1105,68726725189661),(1106,1031449123533430937),(1107,120960977666261),(1108,17114341563),(1109,103366241058979),(1110,9408708775686597656730),(1111,8264988121268969685088),(1112,9334921796641772249222),(1113,8560158545546373832840),(1114,100616656674966),(1115,17114292407),(1116,855784545857069206),(1117,139101174407332),(1118,29140279697446),(1119,869295345141883030),(1120,255045572327589054522597621764),(1121,574469467638996418572978274436),(1122,119988322805682997972582406),(1123,56631627382820),(1124,8560320698775009566884),(1125,104465886789779),(1126,8389361723),(1127,68725181472797),(1128,1139536614303375557),(1129,88521357598816),(1130,8560329682331811217544),(1131,16980222149),(1132,1148518522240098454),(1133,124258908332215),(1134,1062977070912282820),(1135,8560320675132556468360),(1136,9408663734191557648528),(1137,106115422937238),(1138,1148524020670529670),(1139,139102986444957),(1140,69823915664425224804671622),(1141,100617260548159),(1142,139102986346653),(1143,846776797651812484),(1144,8389435484),(1145,869281050014171272),(1146,140200283398294),(1147,139102986395805),(1148,139102516633757),(1149,1139529467410686109),(1150,1013427027637207197),(1151,125906229543081),(1152,1040449725517078678),(1153,8707908163813708046537),(1154,8389361715),(1155,1076487866035806344),(1156,9298185939430253510688),(1157,2210990642487842662560749511032836),(1158,531476438915391510),(1159,972878136772599958),(1160,59380137852945),(1161,972895729294393497),(1162,59380540940324),(1163,140200283398255),(1164,531472589483319315),(1165,8560248627436069265541),(1166,1144017671593205906),(1167,69822587350213885338714246),(1168,120411020517574),(1169,8560320698775009304709),(1170,124259244089522),(1171,1040457422299799716),(1172,139102919499972),(1173,4353854987594686259231),(1174,972895729294418073),(1175,8389607525),(1176,23576378033472625478598662),(1177,106115422920868),(1178,869299193029795985),(1179,46732801245209),(1180,68726725320740),(1181,8523427183136846692498),(1182,1040457422434017446),(1183,968374537145335961),(1184,1139532216055365696),(1185,262469585527588075253608267780),(1186,3959857193),(1187,67627213692964),(1188,8560320698774203957381),(1189,139654957015228),(1190,119859250946199),(1191,104465886945443),(1192,53198971810228306418278551),(1193,116558433640501),(1194,8707903660214080315556),(1195,968378385771675801),(1196,824258247879974951),(1197,3578997142212260896793),(1198,139650594676905),(1199,3726679198787327926301),(1200,4362412064),(1201,454910296172298260),(1202,6913040420),(1203,68311171798758370649079971),(1204,486444290798067748),(1205,567041827403446286853348728966),(1206,486445391383535689),(1207,35738288889881),(1208,118757524684935),(1209,53332488560672),(1210,119860459274312),(1211,50583374045204),(1212,53330676416541),(1213,1040435979809603753),(1214,743134073912107033),(1215,108306794856456),(1216,139101174407346),(1217,6510092317),(1218,532512),(1219,436899746758762521),(1220,463924643527991334),(1221,7896030721796641939608),(1222,837765198806908986),(1223,68726724927524),(1224,53331213451272),(1225,69218973125754597615673497),(1226,990909029500354713),(1227,125906699329669),(1228,77078356084361038207885446),(1229,6752310006349205676068),(1230,1044961020785565733),(1231,8523427186985137225864),(1232,1148520721599053990),(1233,106115020128413),(1234,1040435979809530006),(1235,139102919499930),(1236,117112082825309),(1237,972894630655205540),(1238,53330676359197),(1239,91812778082345),(1240,14647012061240264540164),(1241,7969952807180618244249),(1242,1139532215987970132),(1243,68726255165476),(1244,9408884439714182324393),(1245,59380138057776),(1246,531472590490353686),(1247,1024092),(1248,68725651447876),(1249,262472608100405034160608231430),(1250,62870636635070971071570060),(1251,46732801359901),(1252,123708548259985),(1253,1148522920622030982),(1254,5704687635),(1255,869292046204256390),(1256,1148518520494489624),(1257,100066832850994),(1258,100066832850964),(1259,824246703007883400),(1260,14647093138680357363716),(1261,50583374045252),(1262,35737349365777),(1263,106179065928800743338298495913529268371462),(1264,102816485245085),(1265,869299743993495686),(1266,1040450275608436886),(1267,1947304454500553425822304321011718),(1268,4353927053985890951215),(1269,6678482553739794333720),(1270,17113645121),(1271,1148522365094273072),(1272,106115422715932),(1273,68725181423645),(1274,46732801359897),(1275,54709981492775205646696476),(1276,968391031162069145),(1277,972888031773327513),(1278,869298094726373552),(1279,106115691372688),(1280,106115154280476),(1281,972895730301067417),(1282,12751929368),(1283,864796144097943616),(1284,106115422937254),(1285,8707894651365021622436),(1286,562996686222499865),(1287,59380406312996),(1288,8449410519962276364451),(1289,139103053717686),(1290,9408695226399170773030),(1291,14647012061240600199174),(1292,8781695141208057897161),(1293,68725651447828),(1294,531485236082286630),(1295,8389353557),(1296,17114259615),(1297,55531042054180),(1298,7382859817),(1299,14228635732),(1300,9335119980317432512564),(1301,12617998517),(1302,110620697468896131712155694),(1303,4362280977),(1304,328789163828871193),(1305,486442092445696033),(1306,16980344941),(1307,463922444504834121),(1308,109406776270916),(1309,125906229543045),(1310,16039903280),(1311,16040960048),(1312,123314344747336099095494722),(1313,1144041864204927174),(1314,87046201151925166585118744),(1315,436895898602283033),(1316,14631403702),(1317,1008892082800304153),(1318,2089071),(1319,59380406698025),(1320,140200484110384),(1321,1040432131183288470),(1322,7382802497),(1323,1062976521022054601),(1324,53332421550100),(1325,207996898847158477818741964804),(1326,11274821639),(1327,52232909922324),(1328,35738087710761),(1329,35738087579673),(1330,46734747738132),(1331,6510207008),(1332,801729803912790148),(1333,14647165196274395291652),(1334,1819515279467397166),(1335,647216),(1336,436899747496984607),(1337,12617965749),(1338,1837529677976879150),(1339,1139514621720789020),(1340,34636696854548),(1341,3556933651),(1342,46732801286169),(1343,53330676416537),(1344,5111731788484843924143019705892902),(1345,51682885672982),(1346,6494015113553259995281),(1347,4362313753),(1348,1148524020133937302),(1349,1148524020133961894),(1350,147018932215478466456184367503375276752900),(1351,12617949221),(1352,12148170884),(1353,131405666156592),(1354,1024122),(1355,1024059),(1356,1062976521022021796),(1357,884815),(1358,6174711875),(1359,6510313551),(1360,68727664771149),(1361,127006345191587),(1362,139103590645965),(1363,554629177676250378731163729936),(1364,463926292795432998),(1365,959382182840967301),(1366,1135032462906556456),(1367,4353895519990527082518),(1368,66498816105011255945912460),(1369,124809335447748),(1370,59380809375812),(1371,61026049794084),(1372,15052993565896005427204),(1373,7181475881),(1374,6752319077326712242228),(1375,887299847174111366),(1376,124259512262803),(1377,1031445275444158597),(1378,35736879603737),(1379,12282405028),(1380,486444291267928132),(1381,8449581680389965291684),(1382,70126220951332925597876386),(1383,1148482783078531142),(1384,7121294495048188510236),(1385,8560320693277451428004),(1386,9777152703221035737092),(1387,887309743919513732),(1388,76473118411316372855619747),(1389,100617462005910),(1390,77077544414125838975705254),(1391,8523427203480563409065),(1392,531485236350738502),(1393,499959486921359428),(1394,1400999),(1395,53330676531231),(1396,138550948839547),(1397,8449581680388623073414),(1398,959382182841319577),(1399,454910296507981844),(1400,1040457421292904614),(1401,990912328639078547),(1402,2089190),(1403,139101174423733),(1404,869298093518225553),(1405,118211795796121),(1406,436884902143983641),(1407,139104127582396),(1408,16980410556),(1409,139102919499964),(1410,7382802480),(1411,60479649685552),(1412,11990680904179520684036),(1413,71335183677961896250147016),(1414,139102516641888),(1415,61662227409873644037750941),(1416,3556933637),(1417,5704687621),(1418,990910679707459780),(1419,531476438915391558),(1420,495449291700437025),(1421,53332622778400),(1422,8389435445),(1423,2150175607069896720337866078683142),(1424,7969952822019125715042),(1425,534852968530387144605004767330),(1426,14647097636781151109126),(1427,463918595744276488),(1428,1252017190694215701),(1429,56630217932847),(1430,1031445275444158665),(1431,8389304397),(1432,68726255534116),(1433,106115154485405),(1434,59380406329380),(1435,12961311729172318836749695477174288388),(1436,1787965339506778118),(1437,118761551708253),(1438,68726725320772),(1439,2150185509078721673959301611405318),(1440,84122706968609),(1441,53330676359185),(1442,68726255427661),(1443,1031427680909017221),(1444,119688268377364150849486914),(1445,116561118134321),(1446,8389402715),(1447,68726725288027),(1448,855784545655709849),(1449,12818325552),(1450,4353895519991534002198),(1451,99517815881786),(1452,531481385576587302),(1453,51682885673030),(1454,139104060350560),(1455,100617462030469),(1456,125356808839260),(1457,963835197752254543),(1458,11953940565911115702281),(1459,7247896585),(1460,968389381894627481),(1461,119989614136321549866778630),(1462,55529901039652),(1463,20771337580030681127386411199438569476),(1464,117655663714383),(1465,58337423101966889293914246),(1466,139103590588621),(1467,117660629778481),(1468,55528894308372),(1469,118757927362696),(1470,5839167567),(1471,4362338321),(1472,53332018634781),(1473,55528558764070),(1474,562996688168656921),(1475,14631403698),(1476,68727463485525),(1477,1144013822497169554),(1478,1031434827398979717),(1479,130299510521904),(1480,8560320691625230835845),(1481,8560329682332482404521),(1482,12148162597),(1483,1148518522240229545),(1484,8560154036998541459620),(1485,12148048019),(1486,12282380423),(1487,14832083052),(1488,77077802619001077528715431),(1489,7785341243557791547526),(1490,959382731254734982),(1491,17114701904),(1492,6936696433977169420421),(1493,12752183431),(1494,1148520721599053993),(1495,59380540940341),(1496,6913040437),(1497,810740296265924657),(1498,50583642480660),(1499,950312853393612825),(1500,4353895527688249614374),(1501,118210789040275),(1502,8560158537849054044293),(1503,108307264643142),(1504,1040457421293019305),(1505,53331213467716),(1506,436896998315237401),(1507,1139538264577581261),(1508,99517749076101),(1509,139648446242841),(1510,32439150026777),(1511,139104060399829),(1512,1013430876867133593),(1513,12215287927),(1514,8080529691580627828893),(1515,1031445275242553477),(1516,1148522920890761268),(1517,1724168240415099279843836362399750),(1518,102266795630643),(1519,9335065932721710088372),(1520,90712930852902),(1521,8597173647378755453093),(1522,486444290798067765),(1523,9335061419776367894624),(1524,3557105684),(1525,824256599484997779),(1526,959382729979379844),(1527,70124744955084256478109830),(1528,34636696854536),(1529,4353895523839958990921),(1530,123615100264523036400721926),(1531,2150173130585465956271489454456860),(1532,6510092305),(1533,968378386040152217),(1534,119688268305301607734149186),(1535,6510092313),(1536,139100503318685),(1537,139102986395829),(1539,12818325545),(1540,139103053717532),(1541,121510330073116),(1542,76472712533407704160846004),(1543,6778798121),(1544,9335115467919564652724),(1545,40135731519513),(1546,1044928033289470001),(1547,69823915592343439161884818),(1548,9335034389382376636596),(1549,9335047908977753456668),(1550,436889300257472543),(1551,104465887043750),(1552,4362584111),(1553,139652338999399),(1554,108307264643080),(1555,106179065888221067641339624942728562917380),(1556,76773209737630265895862390),(1557,2089025),(1558,981896882174345348),(1559,1144053408404865052),(1560,9335047913369357680668),(1561,125908712857797),(1562,140202766508128),(1563,23295224929398606322422115467801447370495097929860),(1564,69823915650907828718575762),(1565,119860458881048),(1566,139103590686925),(1567,1139528917520195737),(1568,382835108740366361),(1569,1031443076219551877),(1570,124259243802771),(1571,623990696836528799333864931393),(1572,963875879145447456),(1575,1148520721598955670),(1576,418878750978547782),(1578,12818325536),(1579,8117364617537714864273),(1580,140200685797400),(1581,869290396399902854),(1582,574474000815766656490729963654),(1583,69822587350213336656715910),(1584,1148518522240098457),(1586,139650459410473),(1587,972895729294246041),(1588,1564737),(1589,118761685950660),(1590,5756068751471416836120),(1591,1139532214645030940),(1592,968391030155247769),(1597,1040449724912951449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc602c2031461 0x2a043e5874d0e1a 0x1c1442e875c9503 0x25340b6485d8fe6) (w 0x8a40c98307129b 0xcf41568a8106e6 0xc1e556889b10ba 0xc1a42ec217071d)) (q (w 0x7941b088490552 0x107461b8165044a 0x2ccc01983b90802 0xcdc1958b9d0a1e) (w 0xb34179803505e2 0x12043f3811c860f 0xd8c4e5830308c6 0x3c0f281e303ce))) (q (q (w 0x79e1668b9d05e6 0xc0c130818d18ad 0x31c0b386ac883b 0xf941f0841d049e) (w 0x2f8c05284a30962 0x5945d280dd090a 0x79c1128abf172e 0x2e742878307074e)) (q (w 0xb34179803505e2 0x159c4418abe81bb 0x2e7417980dd042e 0x87c42e40dd859a) (w 0x23640c6816c82cb 0x7140b64167836a 0x12ec0b38159023a 0x4da08ec46708c6)))) (q (q (q (w 0x4740b3c587129a 0x2e94112802d0062 0xbcc5ce846702ca 0x374245848908ca) (w 0xb3428782f10656 0x16c455d8836823b 0x17d45568c4708aa 0x59c08e88fd1136)) (q (w 0x2ccc112802d0062 0x115c17883370656 0x122c5d2846508c6 0x374244846702ca) (w 0xb341798b9d0a1e 0x59c0418b86805b 0x272c18188930266 0x119401681e503c6))) (q (q (w 0x1224245846308ce 0xbcc5ce832b01ba 0xb6166850f05e2 0x1e64041c5c91271) (w 0x2d40f880dd8f3a 0x12241788467066e 0x1ec374411d8dd6 0x1e343cd822b009e)) (q (w 0x1e24368878f016a 0x92412687970682 0x1e140f882ad0fe6 0x1e1a03dc21b0e92) (w 0x10447941338662 0x221455f86bf0086 0x12bc104807b0266 0x159c2228217006a))))) (q (q (q (q (w 0x4741e4821b0ada 0x4da03dc02d094a 0x372099c16d0ede 0x1ec1dc842503e6) (w 0xb40f8811d006a 0x47611b8adc80f7 0x11dc1548ab10101 0x264161825a82cf)) (q (w 0x4740b38041008a 0x182c5cd89a3005a 0x16520b3c2f305a2 0x258455641b58b4a) (w 0x1f2c101874c838b 0x6d414e823e83cf 0x12941e4802d02ce 0x1bac01982d10c16))) (q (q (w 0x4ca0b3c07b05e6 0x75c01781c50326 0x37601980dd03ce 0x6d6020806108ed) (w 0xa8c19e829f04b5 0xbdc19b83731212 0x7164d182090102 0x2d5c34c82550db5)) (q (w 0xbcc1688b9b038a 0x82444d82f7066e 0x4c417b83371346 0x3740da81330326) (w 0x824016803302ce 0xb445cd89a3094a 0xbcc37582f7066e 0x1b4c1c540dd80f6)))) (q (q (q (w 0xb4437580dd076a 0xb403d82f31736 0x376021897080f7 0x5b208fc11f0275) (w 0x1cc05d809b02b2 0x3740b28033023e 0x118c1798317006a 0x122c242886f0c1a)) (q (w 0xd6016820900f6 0xcdc01681970e11 0x13445b0879c80e7 0xd6195802d006a) (w 0x12c403684230909 0xb43638467006a 0xb44778073044a 0xb45cd86c6806b))) (q (q (w 0x37c0964035806a 0x1ee1588b8280e7 0x15d204dc2cd11fd 0x175c57040bb9566) (w 0x18ac272869a81bb 0x1764054411f8b62 0x2fb2099c5e90be2 0x249c4218923042a)) (q (w 0x15e457a41598a9a 0x5b632b86a482cf 0x65e30b85b50c45 0xc0a0dac32b0e59) (w 0x4d63068457026a 0x7163d0832f0e59 0xb8c17582c701da 0x7ce0118b3683af)))))) (q (q (q (q (q (w 0x172c13d84150ac5 0x93e4308b86847f 0x441c5838f0905 0xa7636f80130012) (w 0x1d343e687e10f95 0x88c0f18598853f 0x18341d3824e83c7 0x12b428184850916)) (q (w 0x248c10a838c8447 0xaa656585a11326 0xb0e1d783a71859 0x2772183cbdd05c5) (w 0x13742788895057a 0x81c4c742bd8b62 0x7244f143178b76 0x26fa1d3c37f06f2))) (q (q (w 0x43c24d43e189d2 0x8745de410f88d6 0x10562d0866a87cb 0x16c45978a1f0d35) (w 0x1294089813a883b 0x15344aa442380da 0x1564261860688ab 0x131c312841709e6)) (q (w 0x186c1638071119a 0x1b42cf825e8903 0x126e2dd86288907 0x2dba251c5c3131d) (w 0x38453d44c3939a 0x140e0ff84a289d3 0x143e0fa82c905c5 0x181a2acc5030f9d)))) (q (q (q (w 0xb43e845678b52 0x15b62ac876b0f0e 0x1f3a2c3c0250745 0xdd43d045b58b86) (w 0x16d42b687c50f9e 0xcac539878686eb 0xdd62ac876b06ea 0x124424781070a2d)) (q (w 0x20e1018082820f 0x9340bd82891075 0x2fda28bc36d0492 0x18ac2f886190a52) (w 0x15662e185b10c4a 0x15b61da89290011 0x16d61d685111329 0x1c426184730acd))) (q (q (w 0x217c1638627082e 0xb6415c88e0882f 0x2a1447044c3821a 0x20f22b3c2d70462) (w 0x21e418045f595ea 0x19ae166800f021a 0x2cf234cc3930ac5 0x138c4c346ad8b92)) (q (w 0x132e16784ca8dbf 0x1f723b7c2b10095 0x2344245479b8b86 0x20f62ac89608f9b) (w 0x309a32cc6590d71 0xdcc0c080ad003a 0x6ac093812d06de 0x7617282c905d6))))) (q (q (q (q (w 0x2c42056cb4313bd 0xb1c189418181e2 0x118c25284848627 0x217619489fc9093) (w 0x2b2a43cc3290c61 0xa342f748838962 0x15b40a7808491a3 0x53e2588992810b)) (q (w 0x4c662d8131117d 0xba22b6c26f0be1 0xba61d28025004e 0x273417183410159) (w 0x93a056c2c70fe6 0x93e242860d11ae 0x23661a282d50635 0x219410685bf141d))) (q (q (w 0x1e942c7871e91df 0x145c1b9458f8f16 0xb8c0fe84168e3f 0xb1c577862501f6) (w 0x11bc2ed44178c36 0xdec16089e288df 0x1c021d3c329074e 0x114021898d189e)) (q (w 0x1b4c050809f0132 0x27e5a0836e8133 0x1b2a050c8710d25 0xa8c0f8825b0fe6) (w 0xcf4367836d10aa 0x10c1818305059a 0x26436980450082 0x3400580030d7e)))) (q (q (q (w 0x1a4c1a88baa8083 0x34001800b0082 0xc9445640038da6 0x15e41e5400b859e) (w 0x1062bc85a2801b 0x17d2021c5790799 0x15e42a940458a9a 0xf2e2c585f48133)) (q (w 0x17d21e6c5830be9 0x16442fa454d8b1a 0x160e2ca85f48aa7 0x17d22c5c5930be9) (w 0x167c2fa458d8b36 0x164e2ce85f48b23 0x17d211cc2390be9 0x16242fa45518aa2))) (q (q (w 0x16562ee85f48b13 0x17d22c2c5850be9 0x8ec2fa43c7878e 0x8ce11985f48477) (w 0x17d211bc2370be9 0x24f42fa423d847a 0x167649385f48b37 0x17d22cfc9b90be9)) (q (w 0x295c2fa45a39532 0x1b2e48f85f48bbb 0x17d2367cacd0be9 0x23742fa46d391aa) (w 0x1e2e52185f48e03 0x17d2456ca190be9 0x1cdc2fa46dd8dba 0x235657885f48e6f))))))) (q (q (q (q (q (q (w 0x17d246ec9010be9 0x9ac2fa45978b2e 0x23ce60b85f484d7 0x17d247ec93b0be9) (w 0x2a8c2fa48ff93ca 0x16662cc85f49203 0x17d208dc11b0be9 0x31742fa417182e2)) (q (w 0xe261c485f49213 0x17d2066c0cd0be9 0x26942fa491f95be 0x24e65c985f4924f) (w 0x17d206bc0d70be9 0xea42fa48819102 0x14d62bc85348753 0x17d249dcc7b0be9))) (q (q (w 0x317c2fa486390c6 0x111622285f4927b 0x17d24a6c99f0be9 0x23a42fa44398872) (w 0x25565e085f491d3 0x17d24b8c97b0be9 0x20342fa497b94a6 0x261e5e385f4901b)) (q (w 0x17d24c6cc390be9 0x15e414f44838906 0x115622a85f4853f 0x17d20f1c1e30be9) (w 0x5642fa411d823a 0xa6e2bc829a82b3 0x160a2bcc5790cd5 0x302c23b45f58472)))) (q (q (q (w 0x263e00180ed0cd7 0xe3c1c888db0d8d 0x263c2fc800311b7 0x188435f804d0d76) (w 0x2a4453445f98d7a 0xc1b485f9131f 0x100c46d87ee8bf3 0x1aea1ffc00307fe)) (q (w 0xc268804d08ee 0x1fbc46683fe8fdf 0x1fbe001898e87ff 0xffe1ff85f90db5) (w 0x30822fcc0030cd5 0x298c0f9866b867e 0xb1c17181f905ca 0x9c426285b883e7))) (q (q (w 0x9c630d8625119a 0x23920f9ca2f03e5 0x1316001863b1392 0x21b2052c0030149) (w 0xc22945b98006 0xd76001835c88a7 0xa4a436c0031395 0xc1c742938006)) (q (w 0x230e00188c2871f 0xe42201c0030805 0xc1c543918006 0x236e0018a688717) (w 0x1b2a472c00315d5 0xc56b46cb8006 0x264e0018ba2931f 0x2dca458c0031161))))) (q (q (q (q (w 0xc0c349958006 0x267e00189ce830f 0xd1a135c00304d5 0xc0b843478006) (w 0x2426001890882e3 0x24f24d1c00318b5 0xc23b493d8006 0x25ae001896a88ef)) (q (w 0x23a24d2c0031749 0xc40648e98006 0x26e60018bee901b 0x2afa4ccc0031331) (w 0xc16149cb8006 0x59600181648587 0x30a20acc00302b1 0xc09849cf8006))) (q (q (w 0xe00183a68263 0x2921d3c2c11389 0xdec14881890182 0xa4661a88328313) (w 0x17644f449c58f92 0xb94498860313bb 0x5ec07c81a310be 0x1c415a83731082)) (q (w 0x18d432d829693bf 0x4cc2d6873d065e 0x2064026880913be 0xad41b9884102f6) (w 0x30943fd42978de2 0x5430584150aea 0x130c053894f11c2 0x1d7439880a91076)))) (q (q (q (w 0xcfc07d81f103f2 0x1e5c42f8855128a 0x4cc2d682970f62 0xcf40bd89df0e7a) (w 0xad442089cd06e6 0x13438d86f11012 0x292054c8191066 0x105604082978222)) (q (w 0x145a41dc2390905 0x1e5a4f1c37303fe 0x278c4f2c75d12e2 0xad419e880902b6) (w 0x2fa44f249e39082 0x1344f1873d01f2 0x17c24f1c841067a 0x19042d68679148a))) (q (q (w 0x3e40f881f908aa 0xb94171875d01f6 0x5ec4f182c510ce 0x1f8c4208373139a) (w 0x278e15a804d0de2 0x2f9a45ec2b11179 0x27fc1be49e58cb6 0xcbc289863293d3)) (q (w 0x24540fb8a8c8c67 0x90c37887e310fe 0x20b410386330b5a 0x1ec419789e50f92) (w 0x3e4074873d128a 0xa4440c8be901f6 0x2a44f146339062 0x16b414040a99032)))))) (q (q (q (q (q (w 0x1f2441880a9105a 0x144c31640a98522 0x2a440c80f90e7a 0x2eb43d840a99062) (w 0xb943cb82c5058e 0x20cc319875d0152 0x16b44f688328153 0x198c14382728a27)) (q (w 0x3d40d1815f0c8a 0xb2c3cb89990e7a 0xbac17187b10592 0x1bc43f1880910aa) (w 0x40c2f6463382f6 0x2fec2ec88f51046 0x1bc440487971262 0x17b63d887fb067a))) (q (q (w 0x217c19f80e50e61 0x68c38d88830bda 0x279a2f6c17b033e 0x1bc43f18809166e) (w 0x1fec593882293c7 0x2cc38d85b5187e 0xcfc4f181a90156 0x1cf443b832f0f62)) (q (w 0x7c410581f90bda 0x20b41b9817b0c66 0x16d647782b51082 0xdcc0158a4b0e35) (w 0xda40ad82b50b6a 0x144431645b580e2 0x17b42da873c8bdb 0x12c40ac45138a26)))) (q (q (q (w 0x1c6c4f6802a82b3 0x16b415a83731496 0x56c1b4807116ba 0x175415a85e88b6b) (w 0x17b622a88810b5a 0x8e42f688ef1059 0xb1c17181f10f2e 0x1cf447c85130f62)) (q (w 0x2a605488310b6a 0x1cc2289c32f10ed 0xb2416580ab0036 0xbac126828902f6) (w 0x21044b08867117a 0x2a43ae887f03fe 0x108c00689f88153 0x154416b860e8157))) (q (q (w 0xaa625882a88b6b 0x8e448f846711f9 0x2a605489c48bdb 0x89c1bd82bf030d) (w 0x61e194885d068a 0x21627d84010109 0x2612200c885115d 0x29cc3cb46339496)) (q (w 0x20c4054877b066e 0xa443e4871b0c66 0x2a4200877a8e63 0x1dec16687968803) (w 0x1dec17980a91047 0xad41b848318152 0x19c19e809e90bb 0x184401588e10602))))) (q (q (q (q (w 0xa443e4810d12f6 0x1cc420082ed111a 0x1e5c054877b1062 0xab44cd87f28523) (w 0xa443ae82030803 0x1e5c054877b059a 0x20c61668a3a8e63 0x1fcc0b3833d1201)) (q (w 0x20c4148875d002a 0x2a43bd8731105a 0x10060f88400802b 0x1dec16680151736) (w 0x1e5c148875d0152 0x2a6022860e802b 0x20ca148c6330e35 0xf1c0874015802a))) (q (q (w 0x1cc61998b0c821f 0x271243bc3331601 0x22442444015802a 0x10a43fc3ad15a6) (w 0x22461d6814f18d6 0x1f22457c1bf06f9 0x1a6c0a5840b0faa 0x212c39e86190f62)) (q (w 0x1bbc2d886250c56 0x170c281875d1672 0x5440487e30de2 0x1f2247ec71b0f2e) (w 0xd6c4f688e1126a 0x189430d87b105aa 0x54281875d0b86 0x242247ec8fd0f2e)))) (q (q (q (w 0x20ca480c59100da 0x27fc18048fd91fa 0x20ca484c2cd0ad6 0x23f43bd82cd1512) (w 0x221c041882c9337 0xbcc4e2c88d0eba 0x1dec4cd810d059a 0x1ec24cdc01511fa)) (q (w 0x17cc30d802b116e 0x522f9c99b002a 0x170c2f9899b8c4a 0xc9417845f3802a) (w 0x189430d87b1059e 0x12c447449e3802a 0x1ec419287c891d3 0x279e2d0894893cb))) (q (q (w 0xd2c265829b0c7d 0x17cc3cb429b864a 0x17ce19287b08997 0x13446789e505e9) (w 0x1c6c00a88c91032 0x23f43bd82d10996 0xa6c3e447978a9e 0x20cc30d87b1150e)) (q (w 0x1c6c3cb858d0c4a 0x23f43bd85c30996 0x186c2f9429b802a 0x18cc3e4892f1156) (w 0x1dec00a84cb0e36 0x8ec0f745f391fa 0x125e1e384968f2f 0xa6c416815b0be5)))))))) (q (q (q (q (q (q (q (w 0x9c27789d88537 0x157c31584f10dde 0x17ce31285fb0aba 0x189430d89e10f61) (w 0x23f43bd85c30ddf 0xa6e14d873d002a 0x20f6158804d1079 0x3c00a89c50535)) (q (w 0x1ec214dc8fd0ef6 0x1bbc00a48cf9096 0x170c51881f10ddf 0x1dec265871b0562) (w 0x34a4ecc01511fa 0x2a9c0ae8161020a 0x9dc42885ff0bfa 0x26fc26e86250b62))) (q (q (w 0x284413289d90e7a 0x8a41458447087e 0x20b4125879b0bd2 0x28c40f882030402) (w 0x1f8c37880570562 0x170c265871b1012 0x1dec16881db002a 0xc9446740d391fa)) (q (w 0x56c31987c91156 0x542e184cb0e36 0x1dec069875d111a 0x1cf2082c00f11fa) (w 0x1d7444681050dde 0x3c14d87fb01a6 0x5447e877b0b86 0x41647e882281a7)))) (q (q (q (w 0x41447e82f30ef5 0x2c0a689c4820b 0x2e143d888330e7a 0x170c4cd85fd0c36) (w 0x23f43bd8105002a 0x132c38d804d0f92 0xe840b6844a8017 0x2e7c244415d8812)) (q (w 0x20b444383ad08ce 0x2c40c85c30106 0x7c41588a310ff6 0x1dec265871b020a) (w 0x5863ae801511fa 0x20ca0b6c33105e1 0x18840b687c9006a 0x2c40c80d3002a))) (q (q (w 0x86c44682d30432 0x23f43bd810502c2 0x2c26582908017 0x2c4f187c88017) (w 0x23f43bd80150b86 0xb4410982f28017 0xd616c8bea802b 0x34e20b848110a9)) (q (w 0x22fa082c10d11e9 0x5864d1823512a2 0x26c20b6c06713d1 0x80650b88c501f6) (w 0x1c8c0058bff0fa1 0x20fa015c0710056 0x59c4094277862e 0xa2e5b8880282cf))))) (q (q (q (q (w 0xf62148cb090749 0x44c3c7429b80ae 0xe9640384630932 0x129429584d10915) (w 0x14aa20bc431085a 0x115c218842d1352 0x10bc20b8807091e 0xa4220bc0710862)) (q (w 0x1184171820703ea 0x12bc1d2848f0c0a 0x10bc23884170016 0x1f5c1fa86e50862) (w 0x15d20fac0710726 0x114219842d171e 0x9160b381f1048a 0x22a43e082bb14dd))) (q (q (w 0x204c12288550f52 0x7d440183991016 0xf641ea804f0726 0x10bc216829b0e2a) (w 0x16ec316880e809f 0x14ac2f384d10b5a 0x7d62188433085a 0x1c04122c5ad1535)) (q (w 0x59c0fa880b0b26 0x10b45df804f0eaa 0xad453741f5885e 0x170c427880e8523) (w 0xe9645487a88537 0x7d4005829b1535 0xe94409429b848a 0xa443e080f310be)))) (q (q (q (w 0x2a6a1d2c29b1006 0x30f458544178b86 0x16fc4058593008a 0x44c5ef44478b5a) (w 0x1e3a1accbd106b2 0xb841ac83c912aa 0x1c540e68003079e 0x1b740278755074a)) (q (w 0x2c20b880f1026 0xa443e0816703ea 0xc5f2880a8007 0x200c20b880f088e) (w 0x1d540fa800b0536 0xe0b383cf009e 0x35a027c4c51025 0x1c40278b6304d6))) (q (q (w 0x200c40981670862 0x13e00187f50446 0xeac4e4835d05bd 0x18ec02389210776) (w 0x164417083c70712 0x1b4259881302ce 0x200c3e0804d0e2a 0x11e00187f50446)) (q (w 0x13c0238b5b100d 0x88c4018431085e 0x160a023c0030fea 0xb544b8404f878e) (w 0x11c015816706b6 0x1c5403686d28057 0x164442a807f03e2 0x1ea40b380030fea)))))) (q (q (q (q (q (w 0x11c00587c10056 0x4d459d852a8057 0x9ac4038b5b1006 0x10b403882390056) (w 0xc3fa8431085e 0xae023800b02ce 0x10b429584d70bcd 0x1e3a06bc4310866)) (q (w 0x12ac145402b8056 0xcd406b41f58962 0x1f0453381a10e6a 0xac0fa871500fe) (w 0x2c03880030fea 0x2c5c401402b808e 0x1c425384ad100e 0xc3fa8431085e))) (q (q (w 0x440048404808f 0x71c39a41f58026 0x16e429c84d10a16 0x88c401804d0e2a) (w 0xc3fa85910b3e 0xac0b38047008a 0x16440ac40479026 0x248447b82de82b3)) (q (w 0xf1c49d84ab0752 0x2e045ad8735100e 0x10bc17081591006 0x1b40b3802b0862) (w 0x11c005807f0e2a 0x56600187f50f82 0x2c0ac84d1153d 0x1772023c7c1008e)))) (q (q (q (w 0x2a7c00541598b9e 0x5640fa84d109f2 0x59c00187f50056 0xb1c4e38734838f) (w 0x21e431887a9066a 0x1e3a023c047038e 0x11c4018465123e 0x59c015815903ea)) (q (w 0x2a015c0030fea 0x12bc0054047895a 0x88e285800a838f 0x2a0e0c1c10015) (w 0x141c005426b8a0a 0xa6e280800a8517 0x2a1acc44f0015 0x14cc00543a5889a))) (q (q (w 0xeae259800a8753 0x2a1ddc4a70015 0x128400544058952 0x7360e6800a888f) (w 0x2a225c4f70015 0x6ec005444d89f2 0x73e0e7800a8377 0x2a0e5c1cb0015)) (q (w 0x14dc005444f8a7e 0x120629c800a88c3 0x2a250c53b0015 0x1484228400b8a7a) (w 0x129e29084ba88a3 0x752254c5210a29 0x148425b41d58a42 0x12be29084bc895b))))) (q (q (q (q (w 0x30c2259c5210969 0x2744e744b5884e 0xe9e0e483a6896f 0x2fca087c4ab021d) (w 0x12c444844bb8c2a 0x13162dd85f2897b 0x10cc21682b10bdd 0x7d2015c02b0eaa)) (q (w 0x1dcc44c828b089a 0x1dcc19980d70056 0x1fc38a402b8056 0x121a03fc4b1008e) (w 0x14ac21340d78586 0x123c22b848509a2 0x1fc218842f085a 0x35a0fac02b0f82))) (q (q (w 0x184c0fa40d788c6 0x1fc43080d7100e 0x1e3a03fc02b0f82 0x18345be869d1226) (w 0xfd404a8093011a 0x13438a83f907ee 0x1a7206bc02b0f82 0x24c0468b7d092e)) (q (w 0xfe41fb83f5012a 0x23603f880301ae 0x2342558b7d100d 0x1fc401804d0e2a) (w 0x18ba015c02b0f82 0xaec518407f848a 0xccc14887c0811b 0x1fd4001877300fe)))) (q (q (q (w 0x177a001c1670056 0x30c230402b8542 0x114481407f8902 0x105c40740938b1a) (w 0x86c5cd40038006 0x35e2028a02812b 0x59e2ec82a70bdd 0x183a0fac04d0e11)) (q (w 0x4c1104245899a 0x1ce44fa87028443 0xa9e0c9844e8523 0xf221fac2391101) (w 0xfde4aa82390f56 0x23021fcc0031261 0xc38844178006 0x10be001864a885b))) (q (q (w 0x1982218c0030d35 0xc04b44338006 0x123e0018662812f 0x1a8224bc0030ca1) (w 0xc33744cb8006 0x135e001864c899b 0xff227bc0030c85 0xc2de43fd8006)) (q (w 0x13ce00184f289f3 0x250a280c0031129 0xc59b45058006 0x142e0018b488a0f) (w 0x2cfa28ac0031481 0xc37445218006 0x90600182408a57 0x1582299c0030f49))))))) (q (q (q (q (q (q (w 0xc0b145378006 0x66001801882c7 0x21420a4c0030291 0xc15e45398006) (w 0x1076001841c857b 0x7208fc003023d 0xc38f401d8006 0x14f600185588a77)) (q (w 0x9c20f9c00303e5 0xc2c742718006 0x145e00185168a7f 0x277a056c0030159) (w 0xc26245598006 0x1586001883c898b 0x2ff2069c00301a5 0x43456d40038006))) (q (q (w 0x167e14587c28b1f 0x10ba2a9c5d50aa5 0x2dd45c345b98c92 0x17c420780188b7b) (w 0xdb41a0824d04f6 0xaf200cc2ad14c2 0x170c2f4853d051a 0x1d9a15ec37302f6)) (q (w 0x2b5402e440f8dc6 0x17f632b84308be7 0xb3430746338742 0x20ac6118b548c87) (w 0x192e18089570206 0x1936232844b1085 0x19461d5811311fd 0x1aea330c44d0dcd)))) (q (q (q (w 0xc944428b470b8e 0x172448a4663859e 0x207c19987b48cdf 0x1a7616687928d37) (w 0x1a8631884290cc1 0x18ea36ec35b1041 0x73c05246e586ba 0x212c3d646e98376)) (q (w 0x18dc1b085de8ddf 0x1aea378c8210c76 0x182c16982d113ce 0x157c2a086428e23) (w 0x1c6e425881e8e2b 0x18ea38fc34115cd 0x2bfc426473590da 0x1f1439eca97103e))) (q (q (w 0x1e4a3aac71717fe 0x130e17b88690986 0x130c3ac82030031 0x1d6200cc5bf0e72) (w 0x640d389610f6a 0x1d5439e87c51042 0x293441040199036 0x7c1e9815c8987)) (q (w 0x9342b185f116ce 0x5762df82030562 0x1cf654b86a1103d 0x5060a081430a71) (w 0x208200cc0190e79 0x1d563e2873d9856 0x16fc3aa83330e35 0x289a00cc0191036))))) (q (q (q (q (w 0x1e4c00c87ad0dba 0x1b76145862c8033 0x1b9a38dc2cd18c1 0x1aea3aec44d0516) (w 0x279c2418b9b0466 0x1aea3b9c0450436 0x1eb23bdc885132e 0x3004104881f152e)) (q (w 0xac44bc87390f26 0x7c42d685a28f1f 0x8a42ea82490bd2 0x12bc2c6859b115a) (w 0x2eec35d44af808a 0x12bc418893f0476 0x275c35d47a5859a 0x16340e48069019a))) (q (q (w 0x12b425986cb1062 0x168a3d2c2cd0f4a 0x20842228597147e 0x90c02284b30b1a) (w 0xac43c787c50f4a 0x213440f45978032 0x110c2f8879b0b5a 0x165c25784ab0fee)) (q (w 0x64158878f0f8a 0x64434d8364895f 0x11a40ee849f0c76 0x1e2c2e986e70c42) (w 0x10944aa88d5046e 0x115402285930ae6 0x6425787590436 0x12b43b984b283bb)))) (q (q (q (w 0x64257875903ba 0x207c0dc873883bb 0x198c19983310f5a 0x1e3c35d87c5110a) (w 0x15cc3ac8217043e 0x12b42c683dd0ee6 0x1dea1b2c0450792 0x207c19983dd8b8e)) (q (w 0x1f1433187ad152e 0x2efc2b944ad8f1e 0x12b43ac821b0b26 0xd941e387f70886) (w 0x6402281dd077a 0xbc60a85f083bb 0x15cc1e784430f7a 0x11542d680450b26))) (q (q (w 0x8e43c9402f8436 0x97c1ef88d486cb 0x1142c9857306ca 0x6401787f70436) (w 0xd9629e8372805f 0xcdc3e289790e71 0xbc3ac82b10666 0x1324321879287bf)) (q (w 0x18c421486e7008a 0x26ea1efc01907be 0x1e4a256c5c30562 0x218c3c944af9666) (w 0x29fc38b88210fce 0x77425787c50d3a 0x207c25687f70562 0xbe017875907be)))))) (q (q (q (q (q (w 0x207c01783e10e71 0x130c2f4402f87be 0x198431641dd8562 0x16b42e185dd103e) (w 0x77600c802f03ba 0xf7e3e283330d41 0xbbc3e28b4b10f9 0x1c5c38887390ba6)) (q (w 0x16342b984250ee6 0x1d6410d8455008a 0x1e4a0eec01903ba 0xbbe0178405125a) (w 0x18b42d68a3d0c6d 0x1a841998b4b0eba 0x17a2212c821005e 0x2a5c15887ad122e))) (q (q (w 0x170c3c989550eb2 0xbbc1e48425103e 0x6641081dd0032 0x1e4c54b88b70f59) (w 0x2a1c1ef41dd9042 0x6438b81dd103e 0x23b200cc02f0e72 0x1eb20eec15b096a)) (q (w 0x77440f8a971152 0xd92177c02f0032 0x1f6c17787c51696 0x640ee881f02b6) (w 0x1e4a00cc821005e 0xdb200cc0190de2 0xcfc2dc402f857a 0x15ea0eec84103f2)))) (q (q (q (w 0x4344a642ef877e 0x8c324436582e2 0x13a413f81df0292 0xdb41b7885510be) (w 0x10ba0efc2c7061a 0x5265b5814916fe 0xbaa1efc9cd1649 0x2422013c027004a)) (q (w 0xb441794425821a 0x20c43cf44ad8436 0x12b604a84ad0d26 0x71c25888591001) (w 0x1e7c21289b30fa2 0xf9c5c584ad1072 0x11d40fd8538895f 0x11fc22d845d01ee))) (q (q (w 0xb3449f40f788f2 0x184c3cf82391056 0xe6435644758c22 0x2084256883908ff) (w 0x13b426544b5895e 0x39c23c864f09b6 0x2ad430085470046 0xe642ae81e10ac6)) (q (w 0xcdc3a285bf03c3 0x1bfc25a883f12ba 0x208425688390fe2 0x12dc1f444ad895e) (w 0x2b1c5c5810d026e 0x1b423a879f059a 0x2c8a23ac4ad1002 0x25b2256c43b0bc6))))) (q (q (q (q (w 0x150c1cc857b15c6 0x2a5c3dc44af877e 0x130e57b879e896b 0x35448e44cb8fa2) (w 0x1e7c192822711c6 0x1f44265883f096a 0x8244b7874481ab 0x25c419e884b0f72)) (q (w 0x3543cf82cd122a 0x17240f884750e46 0x8261f3821b1072 0x82441f8c011795) (w 0x1e7c06a84750e46 0x122402383b881ab 0x3fa002c005090a 0x255429f83bf1232))) (q (q (w 0x1fc437f882b0792 0x200406a878300e2 0x82c0fc888318e2 0x215419f872303e2) (w 0xdcc0c9836d03e6 0x11c43f886ff10be 0x82615a80d50f06 0x122c1df804912fd)) (q (w 0x2ac0e3882b027e 0x21432d86a88093 0x1244004085865e 0x1d1407687231106) (w 0x109c06a8783010a 0x1a144ee83428093 0xb24165820b0002 0x1bfc17282eb0c06)))) (q (q (q (w 0x1c8a000c0710fe2 0x1d1434980ed0216 0x1240428215043a 0x1d12024c0d50f06) (w 0x4024897911f2 0xcf40bd819312e2 0xb5415a884106e6 0x3543c182090f72)) (q (w 0x16a42d382ee8003 0x2e62024c6170c4a 0x17b423382950e6e 0x8e448f83f50b26) (w 0x42e2d088c8810b 0x394208852114b5 0xb942ae862b1146 0x17fc2fd86170c32))) (q (q (w 0x26dc0fe82110c4a 0x82637f81fd8b76 0x15740bb839d0a71 0x65c0fb86230bf6) (w 0x8462a18c0e82ef 0x2822113c2d31889 0x1fc21a42ef8472 0xaae1558b2a8773)) (q (w 0x20840e3826b0915 0x1ca21f3c3930732 0xfd63b3816b82d6 0x104603684b1027d) (w 0x11d619683330f41 0x279a25ac0450ae1 0xafc4d144cb843a 0x13b656887a0857f))))))))) (q (q (q (q (q (q (q (q (w 0x6d627683250369 0x27ea1bac3750e59 0x109c43744ed8756 0x8cc0274521838e) (w 0xebc1c7404f8aa2 0xa94217453d88ce 0x2a159c2b3054b 0x1cd4005c1cb06b2)) (q (w 0x1924159852a8a7f 0x15c642a871f03f2 0xe3a1efc3df0839 0x10c1b2441d88ce) (w 0x1b4211814f0af7 0x8c41df8134829f 0x234c0524135810a 0xed405d44238396))) (q (q (w 0x85408540bb843a 0x168e2d0887e8b2f 0x5b22d3c44710e9 0x16e612d85a982c2) (w 0x4c424386d70e89 0x24041be88af039a 0x1eca098c365127a 0x4c22eec837152e)) (q (w 0x44408980a5023a 0xb6416b89271396 0x27fc305860d059a 0x4c649a811d8d96) (w 0x166409883510bc1 0x182c08e809d0472 0x4c408981368263 0x1662098c11d0392)))) (q (q (q (w 0x12ca1c8c3910bc2 0x182420f83a50912 0x1774598883e874b 0xea4316836505de) (w 0x15041d285d108a2 0xd9411c89010b32 0x5442f081c9027e 0x24f44e583910062)) (q (w 0x4740e4809d03e2 0x25c41a88303021a 0xc611c8131127e 0xc42a885e103c5) (w 0x4c44b8893f06a2 0x47404e83650472 0x24fc1a883908063 0x25c421282130432))) (q (q (w 0x47404e8031059a 0x24e436540318472 0x24f4018806704b2 0xc611c893d0b72) (w 0x4762d482531329 0x6dc08e8111026d 0x2ec23b411d933e 0xefc3088aae8177)) (q (w 0x54615f81608263 0xdf44ff82fb0ad5 0x4760a8811d0b72 0x4f20a8c8b10e89) (w 0x15f20b0c06d0756 0x50c28f41b78bf6 0x17ec2ec830f092e 0x12ec4c485810306))))) (q (q (q (q (w 0x50e1df8615155e 0x94403389ff0609 0x268c09b41c9823a 0x10401841e3917e) (w 0x94e08681e284a3 0x94608e821504a1 0xc408e821d0081 0x96412880a084b3)) (q (w 0x125401840a184a6 0x1684438811d03e2 0xbec49a40318142 0x2864cf80a504c2) (w 0x282128c34f16a1 0xc445981e30222 0x724097816c8063 0xc608e803104ae))) (q (q (w 0x242a050c2350149 0x21941ca8915019e 0x1ffa067c20d0aae 0x134446680870a22) (w 0x182c37587a70856 0xdc05c88e10b56 0x10412d8801076a 0x2684147408784be)) (q (w 0x21c21b82d71422 0x200412d825f0082 0x47647787fc810f 0x4fc15a8979038d) (w 0xdc02f80b70e66 0x4763b8811d076a 0x2d7c08e8a210149 0x21c11a8231086e)))) (q (q (q (w 0x21e40080310f7e 0x8743b880cf0ff9 0x33e37080170432 0x85408ec9650ff9) (w 0x7c40678437025f 0x5b616b88e0819f 0x7260308067086e 0x72423880cf010d)) (q (w 0x7c409740879002 0x10dc10e811c819f 0x4ca067c1f1019e 0x44c2598223146a) (w 0x64c0bd8137027e 0xf7c39983730ffe 0x48415a85591082 0x1dc43fb87d30dc2))) (q (q (w 0x72401887bf16be 0x2842043c0871002 0x97c4d08041051e 0x10dc16b82310ace) (w 0x20040e480cf010e 0x4dc0c987e8810f 0xb6401887bf019f 0x200208ec087021a)) (q (w 0xb6408e806711c2 0xb640674087810e 0x4da067c067021a 0xcf4325411d896e) (w 0x20fc00088211082 0x8c0fc864f04e2 0x1abc42f88551072 0x1fc437f80c9010e)))))) (q (q (q (q (q (w 0x616c80cf11c2 0x1ee417e83490149 0x33c470810d0002 0x64c624400185b2) (w 0x1ad2067c031027e 0x4be030806702da 0x33e09781c7019d 0x268411489170af9)) (q (w 0xb1430182c70f5e 0x30741fc41338c22 0x25e40d3885b0506 0xb5447080a7019e) (w 0x15c20b6c6ed0612 0x39407a87df0dda 0x3e440b816d0f5e 0x33c000808705ca))) (q (q (w 0x417280f9102e 0x2e0439e40878266 0x3404380ab01ae 0x26641ef8828810f) (w 0xed440b87df0dda 0x1de416a88e100be 0xd6c4a786b516be 0x1f1a055c82b020a)) (q (w 0x1de44158031010e 0x31403240cf96be 0x1cec0678065971a 0x253c02186b50156) (w 0xd6c08288e112e2 0x1cea055c82b05aa 0x1f1c1da805f010e 0xf244aa882b0062)))) (q (q (q (w 0x2102099cb5f0ef2 0x1bb40ee898502f6 0x1bdc17180a70fbe 0xb1c00b80310f8e) (w 0x2d7c3bc80ab0f5e 0x1cec02f8393102e 0xf244aa8133019e 0x105411a835e80bf)) (q (w 0xc43e380870e76 0x87403083c912aa 0x20ac4368b5f0ef2 0x43bc405f80be) (w 0x1f1c02f86b5012a 0x17e1e489550062 0x2e5c043c26d1421 0x17c16b8231042a))) (q (q (w 0xc0202fc0ab1056 0x263c35a810d18d2 0x1f1c2d088df0762 0x1de2067c06d0062) (w 0x4ce0f8821b10aa 0xfb42bb843b10d5 0x4cc13182a3019e 0x1b41b280430b42)) (q (w 0x17e05587af00be 0x125c29b85190a5d 0xf04348869509f2 0x7c42be857f0bb2) (w 0x2fc40b82630452 0x12c41d5843b018a 0x150c1f783ed0a6a 0xf3c3ef86ed0086))))) (q (q (q (q (w 0x1de2055c0a700da 0xd442b80c591de 0x2ac11c8483019f 0x17c41280310f8e) (w 0x31616680c48157 0x209441580ab11c2 0x2ec441240ab80be 0x17d4166877900be)) (q (w 0x4ce05583c90c16 0x209411c80cf0da5 0x20ac470806700be 0x71c4b68816819f) (w 0x16fc42c81cb027e 0x7265d8877882db 0x1fe4018816d0f8d 0x20ac470882500ce))) (q (q (w 0x2ac09980cf00be 0x16642ea8a548157 0x20343578778819f 0x3144d087af019e) (w 0x20ac11c8035018b 0xc43e3805f104a 0x1de442b82f2819f 0x17c06788251762)) (q (w 0xb340e44133806a 0x205c2698a7082db 0xeac26684970a6e 0x102434886950962) (w 0x175c2ec83c1095a 0x28742bf855d0be2 0xf3c2a187df0dda 0x238409980a70452)))) (q (q (q (w 0x1844020806d02da 0x1f1c5bb85bf019e 0x2ac0ec882b0062 0x1572055c05f104a) (w 0x150c1c981338b7e 0x2ac02f88250472 0xa4c0b682fe8393 0x17c41283e3027e)) (q (w 0x4bc4e5825f04b6 0x2ac41581c9006a 0x272c12f805f0082 0x72401a812f0156) (w 0x72401a80c51056 0x209441580310f8e 0x84c56340ab80be 0x33c0558bb10ef2))) (q (q (w 0x1c9a02fc05f104a 0x2f2435f40ab8572 0x244c255800d1776 0x22d401882cd12f6) (w 0x83417340c58226 0x33e3d082c70f96 0x87401b83931139 0x12dc05b88f5019e)) (q (w 0x101409b807107d2 0x1f14062876b01f2 0x44c030813b094a 0x3424f40cf8062) (w 0x1834030813b0956 0x44c040872d019e 0x257c3e540cf8062 0x20439680cf02e2))))))) (q (q (q (q (q (q (w 0x1efc06284050ed6 0x4ec25287c50956 0x206018811300c2 0x2740518a0703d1) (w 0x20601881130102 0x8e4255800d1775 0x1afc16c87ab1226 0x44c45a80310102)) (q (w 0x3417c408180be 0x255c30684990956 0x17c0898927060a 0x101408981188147) (w 0x72c09e40c580be 0x3450140cf80ce 0x8e406783e902c2 0x101406284d5127e))) (q (q (w 0x17a062c05f0226 0xdbc040411998ce 0x4640518193067a 0xcf404f80808233) (w 0x236c040c0610146 0x18342358113116a 0x2da402f409f80be 0x2041c6409f813e)) (q (w 0x3411c88b50f56 0x44c08c84ab013e 0x69c62a405f80be 0x2063c1886d0156) (w 0x27e18585ff0621 0x87401b40a384fe 0x2ee43be4037876a 0x28840f480b7006e)))) (q (q (q (w 0x4ec25887710f06 0xc141148061026e 0x17c04089270c2a 0x466033811c816f) (w 0x2dc08ec8cb0d79 0x47205bc0811172 0x47645c813700c2 0x2040f48a210f05)) (q (w 0x1df42a18a14825f 0xb6435e84b3171a 0x46409d80c10602 0x2dc0978067023a) (w 0x123418282291172 0x17c04089270c2a 0x1dc45aa89548103 0x2de309848d0792))) (q (q (w 0x87403280a104bd 0xd9446f80430d7a 0x123405b806d0b42 0x444086810300be) (w 0x1e0c43687e480cb 0x2174519890c8143 0xcf430985bf056a 0x17c032877d0206)) (q (w 0x2de3bb87e50102 0x4663b888590ef9 0x159a08ec86d0c7d 0xebc46386bd03e2) (w 0x30406183eb0726 0x1af2060c4b100da 0x23844a7860d1556 0x30420840c390da))))) (q (q (q (q (w 0x76408c85910186 0x2dc040810d091a 0x2fa060c77d00be 0x246c1f886bd0462) (w 0x1dc205fc0670962 0x123402180bf10b2 0x17c05b8081021a 0x17542c540438efa)) (q (w 0x16fc2af8a550a82 0x10c11c86d303e2 0x10e060877d00ce 0x1af403089070239) (w 0x10c052886d129e 0x204088810d0182 0xa5408e40438f06 0xdc12d80b9014a))) (q (q (w 0x21a01bc061043a 0xb5c10a8b971342 0x1e0c01b80878d7a 0x1dc44aa81310452) (w 0x2dc021814f0792 0x204081810d0222 0x21a01bc05f091a 0x50a021c783006a)) (q (w 0x11641df861316b2 0x5840e387710eee 0x72c06780ab067a 0x23841808769014e) (w 0x1af416c810d020a 0x10c11482310472 0xdc366805f0f06 0x20608e87828087)))) (q (q (q (w 0x297c043c4cd0d55 0x21b40f440ab94ca 0xdc3c181370396 0x4da05bc04300c2) (w 0x18401b80b711a6 0x22032c0650086 0x310c56184650536 0x10c0328777038e)) (q (w 0x114c0404043806e 0x72c052823504b6 0xdc0e38b7b027e 0xa6c225800880cb) (w 0x1c03289cb0916 0xdc0e3813b021a 0xb5c4708782800f 0x4340e580070d7a))) (q (q (w 0xdc0e3813b027e 0x2e5c01a8abc800f 0x1c0308783046a 0x444469813880c3) (w 0x1c0338061014a 0xfca003c037038e 0xe643b883ab06b2 0x1662030c0670726)) (q (w 0x15042a185d50472 0x16fc246855d14aa 0x1c3bb80a100c2 0x123401b80430efa) (w 0x1794180400780be 0xde38d8111059a 0x190a021c2cd121d 0x25641244061808a)))))) (q (q (q (q (q (w 0xb3420082f280cb 0x109c4e5848a8103 0x1d92050c1c70a42 0x2d4c0f240b78102) (w 0x2fe22684a08173 0xa2a060c5cf0021 0x18b400881590966 0x89c233846d0182)) (q (w 0x43402280430c86 0x20c410b87ef0af2 0x30e16682f30436 0x133a067c55112cd) (w 0xeac0054105848a 0x42e2a7810a8017 0x122a027c591009d 0x109c02384850a7a))) (q (q (w 0x4660f88ac68223 0xb3400781ed1125 0x2642b28488801f 0x183c2138b5d001e) (w 0x264c179400f859a 0x28a04cc467059a 0xdb40d48507028a 0x25bc0ef861f06de)) (q (w 0xb1c17280e101e2 0x9c44b40a394c6 0x2db459a82c90596 0x1cdc05e402785c6) (w 0x164c11c80350b56 0x118c2238484823b 0x4c614483f8825f 0x13743c885b10861)))) (q (q (q (w 0xb5c447413b89e2 0x50e0c48378827b 0x1a61d58069027d 0x185c0b0c6190861) (w 0x5c62fe83a282db 0x176a0c4c4730c0d 0x6a62ae8ab50a86 0x15a42b285530bcd)) (q (w 0x59417a41c98b5a 0x7662a786748397 0xe84012801f0259 0x77e023864c83bb) (w 0xefc22a81c90871 0x8c0fc80ff1232 0x110c17282e303e2 0x1d3403887bb0db2))) (q (q (w 0x21943e541e390ce 0x30fc3e383c903c6 0xb1c1e7815b0242 0xf541df845483c7) (w 0x122c1c987d1174e 0x110c1e787c7094e 0x17142b6809e83d3 0x130427a818502fe)) (q (w 0x59c4b9852f0a0e 0xf6c1e28053024a 0x118c244839307aa 0x1a4435381e9091a) (w 0x7c40fc86450c92 0xb9417180f101c2 0x1abc3a687cb0886 0x18840f1870d128a))))) (q (q (q (q (w 0x1eec36c851102b6 0x1dac19787a1058e 0x23ea029c335066e 0x141424940e1888e) (w 0xf541eb843f0246 0x24a420387c28247 0x5120bfc39305d2 0x1874189830d02fa)) (q (w 0x51616383fb04d2 0x48c1df89550f0d 0x1f1c1e4817f028a 0x13a45fa868f01c2) (w 0xb8c0fc820b05ca 0x2514357874d0f96 0x1eec36c83cf02b6 0x1c419787a1058e))) (q (q (w 0x14c19a83370ed6 0x30cc3e540e19116 0x144424588610d5e 0x14c070870d038e) (w 0xcdc19a87a10ed6 0x239a029c88b065e 0x26ea070c7c5136a 0x14c07041238b5a)) (q (w 0x3863f0874680a7 0x24420a2c2150215 0x23bc3b5417d856e 0x11940b28a0a82ff) (w 0xb8a0f1c60908ce 0x189435985ff0416 0x11342cf411f823e 0xe6454e80f683d3)))) (q (q (q (w 0x1d2207bc5cb0b6e 0x123a0f6c79d081e 0x14ba10cc19b035a 0x133210ec5310982) (w 0x4ca118c5b70b96 0x2f343dc41338a86 0x3543c18187048b 0x54401888710e46)) (q (w 0x2f340a3415190e2 0x94e5008728828f 0x150c1cc839d0481 0x95e1c585728483) (w 0x5de311861902ed 0x113a0d4c1a90bd1 0x13438342598876 0x2b3a130c77704bf))) (q (q (w 0x23ca138c615077e 0x2a82147c3f70472 0x26ec41a429389ca 0x1fcc15682bc852b) (w 0xeac0238260856f 0xae628d892a84c3 0xe6a0dbc611036d 0x170c2f442bd8a92)) (q (w 0x20441118646857f 0x88c14585088447 0xb9e2c384788447 0x4c00480110719) (w 0xbbe1d5848085d3 0xf5217ac21f0d25 0x1d9a17cc3d916ca 0x940b842fb800e)))))))) (q (q (q (q (q (q (q (w 0x270450d86170826 0x5c650f86270c56 0xa162f882850bcd 0xbf63e88bff0e45) (w 0xc0e15a8bff18d9 0x10741e487370215 0x210a185c46308ce 0x16344a4430d808e)) (q (w 0x1fcc382430f843e 0x15341e58ba08623 0x27ac05e43138c12 0x1c3431b83cd0622) (w 0x1c438383131516 0x45c391886d067a 0x2f630886130e32 0x2f424f85890c6d))) (q (q (w 0x184430987190c12 0x2f6391863b0e46 0x89c18889eb158d 0x281419e83510e1a) (w 0x1c1c30987190e46 0x30ea05ec0bd00e2 0x21a08bc44d0516 0x2a4c31e428b8306)) (q (w 0x21040c9833d0942 0x18b42d682b5130a 0x45e3868723022e 0x45e08b8c590e45) (w 0x45c60089830e05 0x8442ed8a548623 0x3d407285708627 0x45c360870f05ca)))) (q (q (q (w 0x3d61888707058e 0x168c05d81230e25 0x15c438e87050192 0x1c3c1068945056a) (w 0x215401181f10d82 0x144408b82c705ca 0x2c9c4aa41238e06 0xef4293871300b2)) (q (w 0x124c248810b00de 0x1c6438283730a56 0x4f42318945056a 0x32c06881f10e3e) (w 0x48c0ed802301fe 0xb9438784710d82 0x3d442a8bf9058e 0x45c1888707017a))) (q (q (w 0x1be477871c80b3 0x166188870700b2 0x2fe438f82a50a55 0x3a407d8570817b) (w 0x1c3c02c871705ca 0x1c1c16381170d82 0x260c08b40598622 0x32c4cc87028197)) (q (w 0x1bc02c870b0e46 0x1c8c4e883110e0e 0x1be2df87dc80b3 0x2892065c2b11609) (w 0x59424340d18b5a 0xed41c540f59356 0xf7444285c701ea 0x1e1c02f874c81eb))))) (q (q (q (q (w 0x48e1c584868217 0x96c12e806d0081 0x1734359816c827b 0x14602882ae84b7) (w 0x4400483ff0d85 0x9061cf824084bb 0x7d63c381f50f25 0xa9622e80e708f5)) (q (w 0x46604c81190e29 0x1d9212ec01304b9 0xabe3e887230062 0xc46389804d0fed) (w 0xd26390804d103d 0x142a111c44d0445 0x47c2d886b304b6 0xa861508422823f))) (q (q (w 0xa444a280310e49 0xa4639482c708e2 0x3a407d84170311 0x13ac30882c705ca) (w 0x2b1c394418989b2 0xd7e02f8728869f 0x60c2758617010d 0x26f43158625143e)) (q (w 0x1cbc3998827146e 0x6da1bec5c30c22 0x1cac4d08229122e 0x1d142e1884b0c4a) (w 0x6de3948727059a 0x2384211806906f9 0x1ca416a835700be 0x5b417188c50e4a)))) (q (q (q (w 0x189439584eb0bfe 0x1d144e6884b0c56 0x1b142e181b702ea 0x1cb402687030e5e) (w 0xeac29f406984a6 0x1cb43a2804d0e06 0x2f6c17241b784a6 0x60c1bec6030a96)) (q (w 0x209c25d8271137a 0x3406b873b08b2 0x1cbc36281b70e66 0x1ca402687030c22) (w 0xe46129872d0e8a 0x9c44de851b06f9 0x1b1422c88270976 0x1d1402686110e5e))) (q (q (w 0x1ccc1c882530e5a 0x313c15689ae84e3 0x1d1443382c70e56 0x1c921bec2530e5a) (w 0x1cec089837d00be 0x1cb4026870304e2 0x862138c72904a6 0xaec4b0824b045a)) (q (w 0x1904322865300b6 0xdf60268b430a1e 0xdbc14182b9091d 0xaaa141c6c506e6) (w 0x8640848a830a4e 0x184433882830336 0xdf4392805f08b2 0xe445898271079e)))))) (q (q (q (q (q (w 0x1ca4362872f139a 0x94c396804d0e06 0xa0e164869684e3 0xa0c3228bf904e1) (w 0x1b144e683911626 0x9c6129872d0e5e 0x2384053866b091d 0x298424740a7859a)) (q (w 0x1b1405387251686 0x20439640a78e3e 0x9c4393872504a6 0x3f452c42ab8e52) (w 0x231c0648231073e 0x84c39f89f7122a 0x13439781f10436 0x1994129872d0e4e))) (q (q (w 0x29c1558ac70486 0x13438188730e56 0x1cb43a282710e4e 0x1ca4034874304a6) (w 0x12bc061873e814f 0x1ccc00680d70e76 0x9c439380a7036e 0x13438186110e52)) (q (w 0x94c39680690e86 0x19c1b285d080d3 0x1fcc392872910da 0x1c0c214863b067a) (w 0x18bc0348745009a 0x35e3108222814f 0x29e05382530e59 0xb8419c82910e55)))) (q (q (q (w 0x20453b40fd814e 0x20607e8727014e 0x43434f8213019d 0x1c944bd82391792) (w 0xb34431809d0102 0x1d14026870300d2 0x29c07e872714ee 0x25c53640818e52)) (q (w 0x20445b8744813b 0x80421840818e52 0x273450f8b2f0b62 0x33e454872a814f) (w 0x1b4027810f1185 0x2a5c067404f8b22 0x2c2067c0810e86 0x1adc0d7808b0bb6))) (q (q (w 0x135c1fe817b0cf6 0x16c41b6837302ea 0x170c15a8a1f165e 0x2c4067872c8163) (w 0x1d0c034872f0e8a 0x27c439640698102 0x2a5c3958069009a 0x25c2034c0810e86)) (q (w 0xad439482cd16a6 0x2e5412440818e5a 0xcf416682ff0452 0x1cb415687f30e52) (w 0x1ca2040c0810e4a 0x1cb4420833d12e2 0xcfc28340cf85b6 0x1c0c5318a2f0146))))) (q (q (q (q (w 0x1b14246872900be 0x217c01181db0e5e 0xcfc0a4402390aa 0x1c0c2748a630146) (w 0x3f6477873e8147 0x8c11983c911aa 0x1ca441d80a28047 0x7c4011859d0e7e)) (q (w 0x1b14067872b10aa 0x1c9c03487390e5e 0x8e0ed872d0102 0x6c165812501fd) (w 0x9345f4886712c2 0x1c9415d80a383fe 0x1cbc36281db0046 0x1cb4040872700d2))) (q (q (w 0x22c02a81148047 0x2a423285bc80ab 0xb8c16280690e72 0x3f439384a30e86) (w 0xa3421740cf8e4e 0x17c42f4817b0166 0x192415a884106e6 0x16b4491869f0192)) (q (w 0x1cfc22a8593008a 0x82c0fc820d0e4a 0x8c06781f103fe 0x1cbc36280810e4e) (w 0x8e39680690e72 0x10ec25f89c3017d 0x17c432385d90bae 0x1b142d685cf0bd2)))) (q (q (q (w 0x143c05140818e5e 0x28e39984bd0e4a 0x1ce45ae83031376 0x1b1401787430102) (w 0x21040bd872f00d2 0x1cb415a83730326 0xefc1af40b38046 0x1ce425e873305f2)) (q (w 0xfe205fc55500d2 0x19a405f8725128a 0x1b142ec85e30432 0xad41b9817b0046) (w 0xc0c05985c51082 0x28a059c72d17f2 0x1ce439786c50886 0xc0c15a802300d2))) (q (q (w 0x2cc2f740a38e5a 0x2d7439682b50146 0x64c0bd87430102 0xad44208373005e) (w 0x1ce4011872f0d8a 0x3a040c72d00d2 0x1ca400685a70186 0x2dd4323846503be)) (q (w 0x1c9c01180690e72 0x102c628400f8102 0xba051c45f09e6 0x1cbc362802f856a) (w 0x1cb4007874300d2 0x19b40808a78801f 0x12c3248641085e 0x15e4381805115fa))))))) (q (q (q (w 0x1a7c116822b0192 0x7c410b821f0492 0x3c034872f0d8a 0xab401180810e4e) (w 0x26c563872d0e4a 0x3e39480810e4e 0x296a025c2d1111d 0x157c2ae820f03f6)) (q (w 0x1a625889b280a3 0x20600785bf0e7d 0x157c39381f1069d 0x8c2a18081175e) (w 0x47a007c00f0e7e 0xd32011c4e90302 0x28e40e44081888e 0x94c00740b38726))) (q (w 0x16ec2778176801f 0x7dc237822e817f 0x80c03d8ab71576 0x24542f4807b8b7e) (w 0x30e10185bf0562 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,495231330306088107722226016309),(1,14610384314612012646466),(2,68916889244808478203207776),(3,6752319071829623316532),(4,14631403653),(5,110511187435616),(6,13423403111),(7,1277980),(8,14631403667),(9,14631403683),(10,12148088995),(12,14228562004),(14,29318886388635601662541830),(16,81002014753200038746488848),(17,37782510936667715266617350),(19,3726620644844004212742),(20,454903696485195781),(21,16040583271),(22,1148535015250239645),(23,562996137339396102),(24,106115154387097),(25,125357748953229),(26,100616455266451),(27,6752323574879898247233),(32,128108407095399),(33,972878136973926550),(34,15369789542),(35,119311307448416),(36,4612217502014202634313),(37,125908175724707),(38,5704785945),(39,65289927264458114644082790),(40,267425577478527591366917242886),(41,1139497023025258560),(42,10847144922638604115985),(44,139100503080984),(45,9740205143287027277828),(46,9740205152083120300036),(47,100616656592982),(48,1031439775671165030),(50,55315034657855527914381348),(52,7859218299542832488601),(55,6778650665),(56,974901),(57,144131132672335880),(58,50583239565332),(59,990895282853224461),(60,486411302160539665),(61,61029741273129),(63,120960775757920),(64,968391030155141216),(65,8389435433),(66,8449568158045003128934),(67,32040076422541273087885342),(70,328798509677707289),(73,1062975420436652134),(74,125906229469331),(75,1823983139865886726),(76,959382731389051049),(77,125906363785385),(78,33551602663442038795665414),(79,34088820228122),(80,9335011858738245214304),(81,19608263110958094480606956787748847644),(82,11678236816),(83,4612068860683155218438),(84,125908175700070),(85,262472306053435594436354752532),(86,240186059730293568344982626310),(88,37782695381590455030611992),(89,8744788123561736405065),(90,1031424382374027410),(91,1144014922814128193),(92,824249452457369648),(93,71335072956957907634897042),(94,1783478783115223046),(95,309515538334534090759407288326),(96,1139541013222342803),(97,827433),(98,824251650809790550),(101,7382802473),(102,1044943977483362406),(104,15905701929),(105,2535551293361307642464812377800710),(106,17047134377),(107,139103052759068),(109,117661972979867),(110,64878367531078),(112,6641584530653377765428),(113,50583239335955),(122,1031443074541592660),(123,32946955241179434201620486),(130,1017934476763349170),(131,160630226750391141527820944769468277506052),(132,1252017190694215698),(133,864775246866546728),(136,1139527817203302496),(139,139098422247448),(140,7859137233649222385765),(141,1031417234541551718),(142,8449451059505949515878),(145,7969952822022749962372),(148,1677885447),(151,120960709206112),(152,2324550983508281131014),(153,6913040452),(154,38053472055057526437713285005703831625),(157,4611983285142604193798),(158,68915265733147416218247271),(160,2150123604822501335320604474130436),(161,869299194304979095),(162,1031441426146468003),(163,1026922973178863641),(165,869297544702009501),(167,8449568162992805453977),(168,139101174423721),(169,120409141239955),(171,5132033995760096718173271728816274),(172,1139536613565079654),(174,55531780341801),(176,14610384323958465462338),(177,30529029805961730265759748),(178,1031440325292630162),(179,6912868399),(181,106115087376412),(182,1783494180170465346),(183,1031423831544315944),(184,4612136428973364674626),(186,68726725288021),(188,53332488216599),(190,7248551953),(191,105565196689472),(195,1139516821147672745),(196,309521885859291475597326721030),(197,7084410014100092207265),(198,117658147291287),(203,68726658211932),(206,184663529318678545),(212,13503503106245048795182),(216,1703885830812074789711195846787076),(218,851279839670779932),(220,68725986779165),(221,106113677910112),(224,88521223381088),(226,9334917296333632520220),(227,119311307055200),(229,8449559148646590988434),(230,106113677860960),(231,106113677795424),(233,68726255525973),(234,7084274890716363227233),(235,76471642491565117270163481),(236,125908175773859),(238,97926090784102505085403161),(240,32644723754743981976821766),(241,1062975420436734133),(242,104465886912675),(243,1026926279431553061),(244,1139532214645293120),(245,124258908168355),(246,819723305392341020),(249,2435262984144589889542),(250,116561118937240),(251,59380406231075),(254,563005482315522054),(260,1143983031607271453),(264,6913040425),(268,14462684238689358585862),(270,53332421509152),(272,981896881033773221),(275,124259243827347),(279,1324114368627269666),(281,92919941062758),(283,96218610196582),(284,100616656707686),(285,100616522457190),(286,100617059360870),(287,55530504978468),(288,255046176606053935253157068806),(290,1144016563490496537),(291,292763115588993032),(295,1139531666501050565),(296,869295344537821337),(298,8389435451),(299,70126147164337937719640196),(300,990910676015513681),(301,309522188311985693354258120708),(302,119860458881089),(303,810731501515186228),(304,8006792250477536354356),(309,121510330343520),(315,1144052850595635241),(318,1139538814198841509),(320,7248584757),(321,434211),(322,7248412719),(325,32040076422541273087885335),(327,8449509606301105324134),(329,68727664812109),(330,2190680990948923155772052043137030),(331,824254399589310608),(332,76775239019109756154749091),(333,121510330736736),(334,990911779286196428),(335,8412580081106236006464),(336,1076465325107781728),(338,50583239368723),(339,990910679236739105),(340,69219342060636069860417682),(343,1144014914961342488),(345,1783461189855199238),(347,4612064357084333154310),(350,7181492283),(351,8389509168),(353,119861063262405),(367,981896881436541108),(371,802215371997000544479961743381),(372,14631403719),(375,990902429678772320),(378,9371977413275996668050),(381,810740851927425076),(382,139650862874721),(387,102266795630628),(389,567040921078020953258503209062),(390,8449599694789079015520),(391,8449626709787826757734),(392,954873082366459969),(393,13503494099045592711209),(395,68726255165481),(399,1148521271623344298),(400,7047503015703278272666),(419,106115422822557),(420,1135023664531472449),(427,102816619552937),(428,114912455172192),(430,140200551866512),(434,8449433037409784758374),(435,8389402701),(442,9298023757608678400028),(448,89070240825411),(451,64877025058838),(452,7933005282983690838118),(453,108312768168068),(454,109412279795844),(455,116009349562500),(464,11953868503918762827780),(465,11953940561512800755716),(467,7674714822310257369228),(469,119310501748832),(475,954875284611965060),(476,8117540284864371687520),(477,119311441666144),(481,179227241021511),(483,118210990497894),(484,14362935495),(488,1144053408338255930),(495,562996687095111686),(496,8389402653),(498,8560320680630114459781),(499,76772582512274372160987205),(506,106115086319644),(508,2324550987356571828230),(510,1824016129241743426),(513,120407396073604),(514,119311441272928),(518,12396707466273219805200),(520,959377232891216025),(524,80999800990782208260308996),(526,117112149655684),(529,95668317397088),(531,139103053717600),(532,16980222140),(534,309517956370640773950334025734),(536,1783483732595408962),(537,1751925545827958790),(538,114912656949392),(540,1031432078150107238),(546,70126036357782601903415398),(549,121510733455456),(550,139103053766752),(552,114912656949345),(553,131403519107230),(554,1062975417483559014),(560,120960776274016),(570,1139514621720789050),(575,68726255427657),(576,120960775880800),(583,1765436344710070278),(587,1841997538375368710),(589,68726255484964),(592,120960239009888),(593,8389042212),(596,8154442781860312612961),(601,977398781112287329),(602,1062977070777532518),(605,463922444504809545),(609,139654956851381),(610,563005483590893597),(611,8389484645),(613,1031448572972048517),(614,1769972933713297474),(622,8389353501),(628,3556974611),(630,905316444572688480),(632,8389238813),(635,1751958535203815490),(636,14499595754981800034340),(640,262470491963644309505084358662),(641,8389042217),(647,3557105699),(649,1139540462392533149),(650,15053020599040051159106),(651,237704134358433848958984093720),(654,8032096675049588280127517135863814),(656,1139527813981954144),(657,16980074677),(662,563009333223923732),(665,14610114065644726231046),(667,15089873537195483340806),(668,262470491963644302907209203716),(669,29016617963676006952960024),(680,15235047526),(688,4611983291739673952281),(696,240180317295729885810335465476),(701,69218899275718010443341960),(705,1044959371652808806),(706,131407277252710),(709,1071984269830963302),(710,128108474212454),(711,824258248752439443),(712,128106594902118),(713,128108473950310),(714,140203772993638),(715,8449626716386238996643),(717,1031442525658071142),(718,1031441426146426982),(727,7181475876),(728,1024107),(730,115461003173990),(739,125906699329699),(749,1648378493627318318),(751,16040444007),(761,207996898847158481117142654980),(763,534845411969048621400455708724),(764,7859042638813111222300),(766,1463728159052103746),(788,563009333827960868),(793,262470492258837264976979705860),(801,124258908299445),(802,14499438098204019703812),(804,14647012050793696116740),(807,15089733908562725355524),(808,7933005275835791097952),(811,3252549),(812,3006729),(813,1139536613564973213),(814,3219725),(819,124259512311955),(823,68726389776420),(825,3252503),(827,68725986992187),(832,9297974257601974780028),(835,756693807639068712),(837,3252551),(838,454910296507842580),(841,139648849559684),(844,108309143920676),(849,14462679743887837822992),(852,17047437516),(854,8389435460),(858,963859390498111574),(862,810737003167514676),(863,864780198695960640),(867,100066430959748),(871,70126036357782601903390822),(877,1134996176338190460),(878,139104060285024),(879,436895898468065305),(881,1139510773430951964),(882,17114292368),(884,106114550341728),(885,120960574849203),(887,954865383973421140),(889,130306423800013),(890,14647012061241271173124),(892,986394433817075869),(894,864794494696235072),(896,1062977070777794662),(911,53330676506655),(920,1139527816666587232),(923,8449369985366539518054),(926,14227767361),(928,117655663714311),(936,495449290224181289),(938,14228652116),(939,119860459012136),(944,3763460089245669244944),(951,2751668229),(954,119860459110452),(959,7416487432919978786868),(968,14647012061240600272902),(971,68311061118291729234288742),(990,70126147164364328548991108),(993,119860459208768),(998,1139536614571835605),(1002,7248412737),(1004,905319193217540233),(1008,59380540940329),(1013,109413689352324),(1017,4362584105),(1026,55529297059881),(1034,8560226109437931724809),(1038,64877494984711),(1047,139654957080733),(1048,125906363785349),(1053,7416415369282788204646),(1056,532542),(1058,436899197472735261),(1059,53331481591837),(1060,120960709206169),(1062,139104060186805),(1065,864796144299327633),(1066,3959857188),(1068,55531847360577),(1071,3959857172),(1072,139102919524565),(1075,3557179433),(1077,15905456176),(1080,17114341559),(1083,139103523315893),(1084,139102986444987),(1085,139654957080789),(1088,1071982616738316390),(1090,12617949331),(1092,2089023),(1097,7896030720147173081234),(1100,139102986444981),(1101,1135032463309357120),(1103,104466155495590),(1104,68726255525917),(1106,1031449123533430937),(1107,120960977666261),(1108,17114341563),(1110,8781695138458540515430),(1112,1139516820879122589),(1115,17114292407),(1117,139101174407332),(1118,3557105702),(1124,8560320698775009566884),(1128,43984693362735),(1130,1031433177661751398),(1131,16980222149),(1132,869298094726373546),(1133,97867407704196),(1134,968389382095683686),(1138,1031443076219314340),(1140,8449568162992671105126),(1141,100617260548159),(1143,827445),(1144,8389435484),(1147,139102986395805),(1154,8389361715),(1158,531476438915391510),(1162,59380540940324),(1167,8449568167940607778918),(1169,8560320698775009304709),(1170,124259244089522),(1171,855784545856962662),(1172,139102919499972),(1174,972895729294418073),(1175,8389607525),(1177,106115422920868),(1179,46732801245209),(1184,1139532216055365696),(1186,3959857193),(1187,67627213692964),(1189,139654957015228),(1191,104465886945443),(1193,116558433640501),(1194,1031433178601300070),(1197,3578997142212260896793),(1200,4362412064),(1201,454910296172298260),(1204,486444290798067748),(1205,69218973071709751813152921),(1206,486445391383535689),(1208,855784546461098086),(1209,53332488560672),(1210,119860459274312),(1211,50583374045204),(1212,53330676416541),(1214,743134073912107033),(1216,139101174407346),(1217,6510092317),(1218,532512),(1219,1139538264443166822),(1221,7896030721796641939608),(1222,69218862391245859177250918),(1224,53331213451272),(1230,1044961020785565733),(1231,106114751733918),(1234,117112149811369),(1235,139102919499930),(1238,53330676359197),(1243,68726255165476),(1244,8560149530649933652113),(1245,59380138057776),(1246,531472590490353686),(1247,1024092),(1248,68725651447876),(1251,46732801359901),(1254,5704687635),(1257,100066832850994),(1258,100066832850964),(1261,50583374045252),(1271,1148522365094273072),(1273,68725181423645),(1274,46732801359897),(1285,8707894651365021622436),(1286,562996686222499865),(1287,59380406312996),(1289,139103053717686),(1293,68725651447828),(1295,8389353557),(1297,55531042054180),(1298,7382859817),(1300,9335119980317432512564),(1301,12617998517),(1302,110620697468896131712155694),(1304,328789163828871193),(1307,463922444504834121),(1315,436895898602283033),(1316,14631403702),(1319,59380406698025),(1320,140200484110384),(1322,7382802497),(1324,53332421550100),(1326,11274821639),(1328,35738087710761),(1330,46734747738132),(1333,14647165196274395291652),(1337,12617965749),(1338,1837529677976879150),(1339,1139514621720789020),(1340,34636696854548),(1342,46732801286169),(1345,51682885672982),(1347,4362313753),(1351,12617949221),(1352,12148170884),(1354,1024122),(1355,1024059),(1358,6174711875),(1362,139103590645965),(1364,463926292795432998),(1365,959382182840967301),(1371,61026049794084),(1372,15052993565896005427204),(1373,7181475881),(1376,124259512262803),(1378,35736879603737),(1379,12282405028),(1380,486444291267928132),(1388,76473118411316372855619747),(1394,1400999),(1396,138550948839547),(1398,959382182841319577),(1401,990912328639078547),(1403,139101174423733),(1404,869298093518225553),(1405,118211795796121),(1408,16980410556),(1409,139102919499964),(1411,60479649685552),(1414,139102516641888),(1415,61662227409873644037750941),(1417,5704687621),(1418,990910679707459780),(1419,531476438915391558),(1420,495449291700437025),(1421,53332622778400),(1422,8389435445),(1423,2150175607069896720337866078683142),(1424,7969952822019125715042),(1428,1252017190694215701),(1430,1031445275444158665),(1431,8389304397),(1434,59380406329380),(1441,53330676359185),(1442,68726255427661),(1443,1031427680909017221),(1446,8389402715),(1447,68726725288027),(1453,51682885673030),(1454,139104060350560),(1455,100617462030469),(1461,119989614136321549866778630),(1468,55528894308372),(1469,118757927362696),(1472,53332018634781),(1475,14631403698),(1476,68727463485525),(1480,8560320691625230835845),(1482,12148162597),(1492,6936696433977169420421),(1496,6913040437),(1497,810740296265924657),(1498,50583642480660),(1499,950312853393612825),(1505,53331213467716),(1506,436896998315237401),(1510,32439150026777),(1511,139104060399829),(1513,12215287927),(1514,8080529691580627828893),(1515,1031445275242553477),(1516,1148522920890761268),(1517,1724168240415099279843836362399750),(1518,102266795630643),(1520,90712930852902),(1524,3557105684),(1528,34636696854536),(1532,6510092305),(1535,6510092313),(1537,139102986395829),(1538,454903697760395289),(1539,12818325545),(1540,139103053717532),(1542,76472712533407704160846004),(1544,9335115467919564652724),(1545,40135731519513),(1548,9335034389382376636596),(1549,9335047908977753456668),(1551,104465887043750),(1557,2089025),(1559,1144053408404865052),(1561,125908712857797),(1568,382835108740366361),(1569,1031443076219551877),(1575,1148520721598955670),(1586,139650459410473),(1591,1139532214645030940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9205bc0b70f3d 0x32641c80d50186 0x130c05bc0b70fa1 0x221417a40cf81aa) (w 0x1ee419289330b8e 0x33c41f80c9152e 0x4ea05bc0d5016e 0x2dc3c187f10dfe)) (q (w 0x14cc14488bc8193 0x1bfc3c887f312c2 0x33e05b87830fe2 0x9442d6810d02ad) (w 0x1c8c1328275060a 0x8a4194834511b2 0x22f43dc80ed058a 0xac40ff8be910ce))) (q (q (w 0x2dc3c1815b128a 0x1f42064c0c9107e 0x3263cf80c9019e 0x33e05b85030f05) (w 0x1ee432d86f90d51 0xcd406189451072 0x20fc00780b70f06 0x1e7c06487d1019e)) (q (w 0x21540cd8130819f 0x145c3f98b430492 0x7fc09086ff06e6 0x33c15680b70f06) (w 0x20141e840d58192 0x208400782770a22 0x32406a8723009a 0x3f605b8783019e)))) (q (q (q (w 0x173c12e8c0717a9 0x319416a8513065e 0x1e0c391804d1042 0x128c41f40ff816e) (w 0x7fc07e883901fe 0x32400780cf01aa 0x3263cf80b70f06 0x4fc09c8067052d)) (q (w 0x13b440040cf8846 0x82400780d30382 0x2dc3c187f10dfe 0x1b42bd896a81a7) (w 0x356062848d0756 0x121400081350175 0x189441085ad038e 0x255431384d10312))) (q (q (w 0x1c437f88010792 0x2dc3c180c5091a 0x1f4406988390c36 0x1d9441f879f0062) (w 0x271c00740bb8192 0x53c27688210382 0xb1c06988390176 0x1e7c0648765107e)) (q (w 0x33a05dc0b70f06 0x1d941d580d386ae 0x2ec3dc879f0192 0x3fe135800e81fb) (w 0xa2a069c1c701a5 0x28dc4de8b2f143e 0xefc02480d31042 0x2ec3dc87f1023a))))) (q (q (q (q (w 0x20fc06280fd1002 0x1c43cf80c90eca 0x1ab2024c0b70f06 0x20e4104800f07ce) (w 0x20fc07e88010092 0x13b2024c0b70f06 0x1e0a05dc00f0382 0x1ee2069c0b7163a)) (q (w 0x3243b28a97068e 0x165c20e40fd907e 0x9ac5c8830d0c12 0x3f43e8804d1042) (w 0x1c8c06988390b42 0x3243b2883f0092 0x18944ce82ea81fb 0xb9441085ff075a))) (q (q (w 0x3f400780ed141a 0x1d9406988390b42 0x1c8c05b8783107e 0x1bd2069c0c90092) (w 0xb9417584310416 0x1bfc07684dd09e2 0x2dc3c185b10fe2 0x3f60248723107e)) (q (w 0x1e0c17285ff1529 0x18aa080c83f016e 0xefc051862704b6 0x1bfc078812f1056) (w 0x1e0c27480710fe2 0x3c1358471016e 0x34c2d888010202 0x3f40248723107e)))) (q (q (q (w 0x255409783c88147 0x1d943cf826b0146 0x3f400780d30192 0x3c61ef88208147) (w 0x20fc3f886ff0146 0x582051c0b70f06 0x1ab44978b6b072e 0x16c40518839136e)) (q (w 0x1c8c069880109d2 0x1fc437f883f0092 0x1e0a024c0b70f06 0x23da051c0b711de) (w 0x20e2069c00f185e 0xa0c5ed40fd8146 0x26f406e81830156 0x1fc437f83bf0976))) (q (q (w 0x2dc3c1812100e2 0x3243b280c508b2 0x35440040ab8f3e 0x3243b280fd0156) (w 0x10ec15340ab8f3e 0x2d742d687d5130a 0x2ac4108427038e 0x1d9401887d10092)) (q (w 0x1ef2055c79f0192 0x46c06a80350e6e 0x11411c8593010a 0x1d9407e80ab0062) (w 0x34a042c79f0192 0x7cc4c287b9033e 0x2dc3c187f10dfe 0x61c122800e8157)))))) (q (q (q (q (q (w 0x1e0c05587d11162 0x1243b2879f016e 0x12606480850e46 0x11448f89230615) (w 0x2164aa85930472 0xf24246805f051d 0x1d943cf80ab92aa 0x5443cf40c58192)) (q (w 0x2c7a069c0c90eca 0x26ec5fc81670826 0xad42218bc301ba 0x1c43f886ff16b6) (w 0xefc02480b70f06 0x1f44026872300be 0x34c3cf80c90eca 0x2a9435440d59042))) (q (q (w 0x1a4c1da892910f6 0x2ffc39180010532 0x1e7c05b87831296 0x35402480c90eca) (w 0x34c3e88801018a 0x12442c87d08003 0x31600088391002 0xabc0a388b1001d)) (q (w 0x1e7c0628369030e 0x1e0c00080c90eca 0x20bc47b4001816e 0x2c4c4e685710f72) (w 0x53c4108b81001e 0xc43e880a31072 0x2dc3c187f10dfe 0x12406487650f3e)))) (q (q (q (w 0x22c417e40018002 0x3243b280010092 0x743e840a38f3e 0x3b45e687b9030e) (w 0x1fc437f80a3001e 0x1d943cf80b70f06 0x439180490192 0x1bfc5a680228003)) (q (w 0x1c8c05b87830fe2 0x3243cf87650062 0x76000883f0092 0xba011c14b001d) (w 0x1f4423887f10dfe 0x3c4000883f003a 0x1fc437f8001107e 0x13a000c0b70f06))) (q (q (w 0x119c576401d8956 0xe22024c3ad0552 0x704007404f8762 0x2de0b782f28147) (w 0x782062ca970e95 0x13bc4df40c981ee 0xcc43b1800f01a7 0x206ac74d0666)) (q (w 0x35606a80dd9856 0x1d64007802d0e91 0x260c016c00101aa 0x3de0ad833a81e3) (w 0x3f61848369005a 0x1d640e38a870e09 0x406078802d01aa 0x169405081330199))))) (q (q (q (q (w 0x2b1c1e483930ebe 0x1484424848b016e 0x109c1e78a870e0a 0x2e408840a1859a) (w 0x2843a982b5158e 0x3c407e87490202 0xb606a8759005a 0xbe364874f005d)) (q (w 0x1d2c196876301aa 0x3143b1402d805a 0xb43a68333064a 0x28621085d0805b) (w 0x2de00081bd0dc9 0x205cc6390001 0xc645d440cd8c76 0x431d835d062a))) (q (q (w 0xb5436340b7816e 0x2de16e82db016e 0xf7a06ac5c302e9 0x3c639086c10e1e) (w 0x1d6207ec3110f7d 0xa72080c74d009a 0x274a087c427038e 0x7ba088c76717ba)) (q (w 0xd243e741158466 0x47611e858a8237 0x208fc8890001 0x173c08741258b2a) (w 0x13f4007410f96ba 0x4ce23286428263 0x232209ac4ff001d 0x3a09cc54f042e)))) (q (q (q (w 0xd6c000414782e6 0x52e52880008293 0x2fa20a7c8a90001 0x14c007415781da) (w 0x29aa029c0ed01e6 0x16c41b38003004a 0x2001c4e11382 0x6c417141618c6e)) (q (w 0x7740d4416785d6 0x10cc04b86890d6e 0x1974134802082e7 0x2d0c53082190a02) (w 0x3a010c3730336 0x22dc00041778656 0x60e0cd842c8303 0x61e4de805f14b9))) (q (q (w 0x60c01f86c10da2 0x13340cd86711652 0xe0c209836f06da 0x5d44e086171436) (w 0x13840268627169a 0x16ec4f780028307 0x2a7400387470576 0xcf42708a1b02ea)) (q (w 0x13438380010306 0x862001c7670e7a 0x25cc221836b11a2 0x2441a1418989c2) (w 0x156c0b88189011e 0x1334341800305c6 0x241430b84130306 0x189c5a681751382))))))) (q (q (q (q (q (q (w 0x1cf42708a9d0cee 0x332001c73d1712 0x82047c00117b2 0x137c28a80218b66) (w 0xcfc24b897909a6 0x1c7c5fc82b506da 0x1c7c01085008123 0xdb419f897917f2)) (q (w 0xc4c1734021856a 0x841fd845b14b2 0x125c35c80bd0cae 0x2fe415a836d067e) (w 0x17c2010c0910e3e 0x27bc01085c50882 0xdb4003833d0e8e 0x1db43c182b50ece))) (q (q (w 0x1cf402687070d9a 0x15c2003c08f0ed2 0x2c4c4e686fb0fda 0x7e442a40218e7a) (w 0x1d3c2928960811f 0x297405e8649153a 0x192459483868123 0x12343a080bd0ce6)) (q (w 0x164047809100be 0x273438f885f009a 0x15c2047c0711626 0x8404786d10f12) (w 0x8639e89cd1626 0x149c36888d107f1 0x261415a8bf9030a 0x1c00180211082)))) (q (q (q (w 0xec01f8186811f 0xfe41468b188077 0x261415a8bf9030a 0x84038803b1082) (w 0x1c04780590006 0x1e7201dc73d009a 0x401fc63b06b6 0x8401d87b7011f)) (q (w 0x17a010c0070006 0x19cc3ce81091506 0x1edc05e871f139a 0x1bec0268721011e) (w 0x1cf400180070042 0x2b401f87b68077 0x1c000803b0ec6 0xc3f686fb0e7a))) (q (q (w 0x86414384188077 0xacc1b9836d035a 0xb2437a86450cbe 0x2b9418f403f85c6) (w 0x1d2c089832f189e 0x424541805f0eb6 0x7e40ff86450ce2 0x2e040078571007e)) (q (w 0x2c4c026800100b2 0x1dc139408f939a 0x64c3d18287065e 0x25140ff8b4307f2) (w 0x1d3c3f98961055a 0x2a745ad84d100be 0x2e04007808f070a 0x1b2203bc04d00b2))))) (q (q (q (q (w 0xf440e805f048e 0x261201cc0710072 0xe403b803d8336 0x8439e804d00b2) (w 0xfa010c0070076 0x27343c486d1007a 0x1cf40038b811626 0x1b442b840398042)) (q (w 0x210419e8b0e807b 0x1e1419780b70cb6 0xda401e81f50f32 0x8345898b81001e) (w 0xe43c4873d139a 0x1e003803b0042 0xc02010c8710001 0xe61668c1f0286))) (q (q (w 0x1cf40268007022d 0xfe2ea80b8807b 0x17c4aa848d0791 0x126452804880bf) (w 0x1daa038c1c70915 0xb344b840778502 0x2462268898811f 0x12056c045061d)) (q (w 0x7c2f9400588ce 0x2f630681ca816f 0x75a084c3830c65 0x2074083411381ba) (w 0x50e1a88000820f 0x20b8c34b0001 0xd84000418386c6 0x6261a98000830f)))) (q (q (q (w 0x3a000c3550001 0xcc4007414d829a 0x6b619a800e833f 0x3a0d8c337001d) (w 0xcbc00741b7864e 0x6fe0df800e837b 0x3a0e0c1c3001d 0x6cc007416982d2)) (q (w 0x5560ad8154801f 0x742044c15b0111 0x56c25441b382b6 0x56e0ad81d48387) (w 0x179c0e4c5d502c1 0x18c42148c1a8397 0xac06641d194ee 0x1d84249402b82c2))) (q (q (w 0xd6406341d588b2 0x18e031813e818f 0x36e30780db0639 0x179a0ebc58502c1) (w 0x52405c403f807e 0x77e07f848a83b7 0x1f0a098c131114d 0x2184213848b11ae)) (q (w 0x4c461941f3838e 0xc5c3e5813b03be 0x1b640e381f30f9e 0x4ec1ba41f38f76) (w 0x7e63dd86d90f9e 0x7cc0fc89410f99 0x80447787ca8403 0x9400d89908403)))))) (q (q (q (q (q (w 0x1b640ff81668413 0x8ba105c4710f76 0x22f45838213956e 0x16b459a42198562) (w 0x19f40ff82188447 0x82410580e50c8a 0x804258850f0f7e 0x4843dd86d903e6)) (q (w 0x84c45e40e597d2 0x31bc0f9c63501a2 0xb8c16387a1037a 0x191433e81f901f2) (w 0x1d5407480fb0a1e 0x1eec36c8be901ca 0x19f40f941f983fe 0xb243d08645037a))) (q (q (w 0x1eec36c82e3058e 0x29c3e780d703fe 0x3e407d80e903f2 0x1b645f480e50eaa) (w 0x14c1ba40a78f76 0xbac49b802701da 0x18d2072c6d9040e 0xdd460481ff0226)) (q (w 0x3a604987bf12b6 0x134431a82c70389 0x3cc1ba807505ca 0x3943e580e90eaa) (w 0x1d207dc0a70e1a 0x1d5407980fb09c6 0x1c3407287cb01d2 0x55c3864075814e)))) (q (q (q (w 0x54c44940e5814e 0x1e1c3d0859b037a 0xb1416387bf0452 0x219c3e18a310492) (w 0xdd42e782b103fe 0x1d4053870d01ca 0x3a61038b3481cb 0x1d42d680e50f96)) (q (w 0x11f45328ab880eb 0x27d410286050c9e 0x39627480f3126e 0x11c0ab80ff1659) (w 0x1b641e780e50eaa 0x143c03a870d0f76 0x29c2d680e90f96 0x29c609870c808f))) (q (q (w 0x11c072c7bf00eb 0x1c3453e8754808f 0x24c07240e9814e 0x9a023c04701d2) (w 0x1d52013c6d908e2 0x81c03a8027126e 0x29c38680470f96 0x11e23f87ca804f)) (q (w 0x1ada03ac1bf06fd 0xe5c20d4097812e 0x1f62e584e700fa 0x1f0a053c55103d5) (w 0x62405240e584ba 0x71c47240e98002 0x441c7812281f7 0x112c0e380090026))))) (q (q (q (q (w 0x44e026873c8027 0x51a013c0270e99 0x6f431840338066 0xce01981de828f) (w 0x32a00ec04f0039 0x174c25a404f80f6 0x15e02b89908197 0x3320a9c3930d59)) (q (w 0x10f403e415790a6 0x626563879c80fb 0x7920e2c1430171 0x4fc11287d9030e) (w 0x2b9417f406380c6 0x5dc0a4831b027f 0x7ae0c382fe83cb 0x1fca0f9c1490601))) (q (q (w 0xb04074411f823e 0x73e0e78af883f3 0x1e6201cc1430071 0x3a406641ff8042) (w 0x8160e48b068403 0x82606b80a305dd 0x7fe0ff80dd0f95 0xce07f81c70065)) (q (w 0x227a105c1250845 0xf0c58b42138292 0xeac12c806e8433 0x11c24d87bf09a2) (w 0x77a037c1ff0146 0x1d540efc1c70d32 0x1d342e481e700de 0x184c2fb406f83fe)))) (q (q (q (w 0xdc03182f683cf 0x2c743a3802d0e92 0x1d4c1d5803783fe 0x1bc04180a308fe) (w 0xdc019406383fe 0xb40318755038e 0x1bc58e80830e8e 0x18c2019c0a303fe)) (q (w 0xaec29d40378362 0x7fc03d8a5480c7 0xcc3e785bf122a 0x1efa037c1ff0406) (w 0x7fc2df89690412 0x7260e48a548147 0x8260ff82030146 0x8243aa85bf03bd))) (q (q (w 0x1be0ff820300de 0x35c01b88ef0e8d 0x7fc019806f0ec6 0x1be5078c408067) (w 0x7fa0efc1170e41 0xdc0bf42098106 0x7fc10487cf01ae 0x77c026815c8413)) (q (w 0x82401981ff0106 0xcc06e874c8067 0x1eec36c813a8067 0xa8406640838ed6) (w 0x1efc1d581610902 0x7a410380f90d1a 0x1d541118b5c8277 0x1f3c3b582070276)))))))) (q (q (q (q (q (q (q (w 0x3b45bc413b8106 0x20c3e7813b022e 0x24b43c340838ed6 0x7fc0198083080a) (w 0x25dc07380be81db 0x1eec36c80ed0f8e 0xcc3aa84ef03fe 0x2fc14d8012817f)) (q (w 0x7fc0a980708027 0x14b2009c0bf0026 0x2fe27780ef0b76 0xcc009870d02ba) (w 0x1fc0d9401383fe 0x2bc516407f8902 0x1954358805b0116 0x136c0738bb480b7))) (q (q (w 0x7c02d84f90c8a 0x93455d856303ee 0x16fc10189690fc2 0xac43dd86d90242) (w 0x13e435185ea803f 0x25dc26d807b033a 0xe742df87e112d2 0x16e10180ef12c6)) (q (w 0x12740f4819100fd 0x1f1c1e383bb019a 0x25a43f087bf00b6 0x80c3dd801f022e) (w 0x1c200fc5bf0562 0x16e21381c7049e 0x1472038c01f0eaa 0x18041d081070cae)))) (q (q (q (w 0x158c11f81f704ce 0x9d43b78a4f1576 0xa7c3098c0500f2 0x80c3dd86d90f8e) (w 0x45c09781ff0b7e 0x109c586847500e2 0x1f3c158801f0eaa 0x7fc01980830026)) (q (w 0x52409f83228027 0x1c627788f0803f 0x2c09281830149 0x2f4a005c161019a) (w 0xca03cc61103ce 0xce0ff875500e2 0x1c2a009c11f0025 0x11c4017407184aa))) (q (q (w 0xbe01980130e9a 0x23bc3a3802d1601 0x7fc009802f0ec6 0xbe309810a8027) (w 0x1efa019c23503d5 0x1312023c0470176 0x7fc02384ef0192 0x11e00987bb0db2)) (q (w 0x35c10680370ed5 0x118203dc1ff0146 0xeac0f4862d0142 0x16fc03d81e10f7e) (w 0x1eec36c80470f9e 0x332023c75503fe 0x71c3c380cf030e 0x14e2023c013008e))))) (q (q (q (q (w 0x188c1cf81fb0c32 0x38c5648629032e 0x226a03dcb450b92 0x2c743b582cd03ca) (w 0x1fe3e781ff0f0e 0x16fc3b5820d00dd 0x1d5403f80d7006e 0x1be023870d03fe)) (q (w 0x2d7401b85ad00ed 0x1bc07f81ff00fe 0x7c0c681f280df 0x20e05f870c803f) (w 0x22e1668b951445 0x8e41ac89b90941 0x60c2ef80a50b22 0x22c3df80cd02c2))) (q (q (w 0x1dc166803303d2 0x1d5404187cf0b7e 0x4c023878700de 0x2c740ff403383fe) (w 0x7c07b40838f9e 0x20c3b582cd05e2 0x7e0378787008e 0x20e36c81fd0ed5)) (q (w 0x1afc07b8149129d 0x20c5af82cd05e2 0x7fc3e7801f0102 0xcc03787870026) (w 0x1bcc00286be803f 0x1dc5af80991316 0x4bc0ff85ad084e 0xcc00f842716ba)))) (q (q (q (w 0x163c380470026 0x1d9a009c8ef03fd 0x724002401f91de 0x843ce400583fe) (w 0x11e151814a8067 0x114a037cae9125d 0x1de1bd83790376 0x50c0b8806f03fd)) (q (w 0x1401980cd000a 0x2e2037cb010067 0xccc088407780ee 0x1403781430652) (w 0x1da037c0cd0066 0x7a03bc1cf01d2 0x840ff80770666 0x16002803300de))) (q (q (w 0x1d2200fc10d11d5 0x772019c02d14e6 0x157c27285450bfa 0x1be5a786290ac6) (w 0x7fa03bca8f1229 0xcc3a340818186 0x20604081ff11de 0x1d52041c4430395)) (q (w 0x146c486408b82ea 0x1bac5c3409982f2 0x110c01f40a19252 0x1bf412a81b4807f) (w 0x7fc3e78b1d0ed6 0x22e2df808a8147 0x1a0448a82390069 0x22c3ce818903e2)))))) (q (q (q (q (q (w 0xd647782fb0b7e 0x7fc4dd81190f19 0x2a440b482f08117 0x10442588aab090a) (w 0x28aa045c9a50116 0x22c01a40a582ee 0x28c47782b505f6 0x140ff85bf0102)) (q (w 0x1ee270807a806b 0x1c2045cbff0e0d 0x23bc04580a517fe 0x1c45ff872080e3) (w 0x7fc002803500fe 0x12c409882c2806b 0x21643b884b10916 0x7fc0038c0911de))) (q (q (w 0x1b8a038c005006a 0x20403881b114e6 0x5fc0ff4071806a 0x6c437e407f80e2) (w 0xd4040807100fe 0x6a432c805c80e3 0x2fc453c80b70036 0xdc452a828d02e6)) (q (w 0x1f5422184490882 0xad438386cd0356 0x1c23885bf11de 0x1c40ff80810486) (w 0x29cc0f6401b800a 0x90c00d82e10362 0x6e01a86210102 0x6c00981d10ed5)))) (q (q (q (w 0x144c1801b806a 0x40c13f81d4806b 0x57c09b827b04f2 0x181a038c193034a) (w 0x14e430f82f3058a 0xaf412082a5073a 0x7c40fd820f1592 0x150c2df84e3122a)) (q (w 0x2694590407f8c22 0x11d403f87550962 0x16fc3dd86d90dfa 0x1fe5d8876b0a86) (w 0x1ca045c241148d 0x5f40458051016e 0x24540fd855d108e 0x1ce2a185bf0342))) (q (q (w 0x1c3403f88a10f9d 0x1eec36c824300e6 0x21140b1407f879e 0x138c04c855f00e2) (w 0x7c441d878680e3 0xe243e3897700e2 0xa941c9839d073e 0xf3c36c84e31592)) (q (w 0xbe121802f00da 0x148c5bd815702b5 0x23bc3b5841100d2 0x1b401787550962) (w 0x2372017c07f0b7e 0x49c3e38103176e 0x1fc07781a1178a 0x1e1a017c02f0e1a))))) (q (q (q (q (w 0x1d54477876b0232 0x1f3a017c5bf005e 0x140ff802f07c2 0x6e01a801b0102) (w 0x6c3df85bf0105 0x6e00281ff006a 0x6b41bd81f900e9 0x74c3bb402f837e)) (q (w 0x1da01acbb10f02 0x104401a8069833e 0xd60df85bf005e 0xc40ff8bb10ecd) (w 0x21dc00d40718036 0x1d4450879c80eb 0x14018803500e2 0x38201ac1ff0036))) (q (q (w 0xd40ff85bf1762 0x1fe2df807680e3 0xd4038802d03fe 0xd60ff85bf0fc2) (w 0xa8c13180670401 0x24543a381f10be2 0x1043b884430422 0x6c00285bf1762)) (q (w 0x21dc020c1ff006a 0x1a40ff40678036 0xd43ff88a10036 0x7fc2df80670082) (w 0x67c17b4069800a 0x207c57d882880e3 0x8a455480711142 0x25b42f882a3027a)))) (q (q (q (w 0x1a4221891503e2 0xd400680050b7e 0x7fc033801b0082 0xb42e48076801b) (w 0x1040ff800d0ec6 0x360ff821100ce 0x2ec43a381510ecd 0x7fc108801b03fe)) (q (w 0x1d1c0118766806b 0x228412a82030ed2 0xd45d887810cde 0x8e00d800503fe) (w 0x3a201ac01b10ee 0x67c1bc837f0382 0x3a4007837a8083 0x67c02082c1133e))) (q (q (w 0x8c0cf807e801f 0x27a020c1ff0036 0x9bc0a08501030a 0x17c414287b70bae) (w 0x2c6c10e817d0bce 0x7c40fd807d1266 0x1cc48a84430052 0x1bec39087ed0342)) (q (w 0x1402088a10b7e 0xd4011800d0036 0x360ff821103fe 0x8e00d81ad1601) (w 0x5c40db804706ed 0x17240df8a970ed2 0x18a4294806e8053 0x664142848e806b))))))) (q (q (q (q (q (q (w 0x1bc01a8293099a 0x5f45a789470b5e 0x42201ac07b0b92 0x83c35684c706ce) (w 0x1ec2e48b4f006a 0x2a5c3b48171007e 0x1db436680290e0e 0x1e040ff801b0b92)) (q (w 0x8e00280130046 0xa63a380310ecd 0x4b421d877f1029 0x3bc36f8bc51592) (w 0x1912018c1a109c6 0x17402886550a8e 0x49c09580eb01be 0x1d9c0a18926806b))) (q (q (w 0x164401880350206 0x211c0be80830ee2 0x16fc01487070342 0x3400d800503fe) (w 0x1d1c011876d0d9a 0x7143b340238026 0x8c2df8a250baa 0x4e00981ff0036)) (q (w 0x50c047402380ea 0x6c00780128053 0xf84014879c801f 0x340098023000a) (w 0x4c019800f0036 0x14006804e800b 0x67c01c400583fe 0x3e09a8a48801b)))) (q (q (q (w 0x3062009c4350941 0x1200dc631026a 0x53c3b440238aaa 0x15cc1d980ca8053) (w 0x1402285930436 0x2a5c3c240318e92 0x1e8201cc14f006b 0xc40528561152e)) (q (w 0xc45628786807f 0xc601c8767007e 0xe622584650209 0x282a018c0310f39) (w 0x95a01fc005008a 0x248c10d8095002a 0x5600280450b26 0xbdc252821f0d69))) (q (q (w 0x11c444280f50b8e 0xf841fa4041800a 0x1074176860e808f 0x71c10f821701ea) (w 0x11c4384804701f6 0x143b38031008a 0x11e47480048063 0x1e1c36882b70e91)) (q (w 0x1d9c018801508e2 0x13e01080318f3a 0x11c415b80850e8d 0x13c002876b0d9a) (w 0x5ba027c0310f02 0x146002802d110a 0x1202ec3ad0009 0x15d400240678436))))) (q (q (q (q (w 0x1be2b7800480d3 0x12038c3b50009 0x173c00240738766 0x8e01183a280eb) (w 0x1203bc2170009 0x854002407b843e 0x1fe2b4800480fb 0x12040c5730009)) (q (w 0x28a4002408b9246 0x25656c8004811f 0x1204cc7370009 0x30cc002409f8b8e) (w 0x29662180048147 0x12057c0b50009 0x263400240b587ca 0x26e04d8004816f))) (q (q (w 0x1205cc1650009 0x166c00240bb8872 0x30e2ce8004817f 0x12064c58d0009) (w 0x261c00240cb91aa 0x37e3808004819f 0x12022c0450009 0x255400240e188aa)) (q (w 0x39e440800481c7 0x12075c5930009 0x20c400240ed82b2 0x3ee5a3800481eb) (w 0x1207fc4cb0009 0x78c002410386ca 0x24e0498004820b 0x12054c0a90009)))) (q (q (q (w 0x2f40024107828a 0x4260ec8004817b 0x12060c0c10009 0x2ac00240ad815a) (w 0x12e02580048157 0x12085c27d0009 0x21400240498092 0x2ce0598004810b)) (q (w 0x1208cc1390009 0x2f5c002405f80be 0x43e0878004824f 0x12030c0610009) (w 0x10740304005803a 0x4ae08688da803b 0x3d456380770039 0x1b6c00f87f2803b))) (q (q (w 0xc400e804e803f 0x13e03985d28063 0x1ce07080b30101 0x114070804f0101) (w 0x3640aa404f81d6 0x13c2818748825b 0x53c183404f8062 0x13c06e878703e2)) (q (w 0x13e3c486210062 0x1d1c38380570ee1 0x4c64358068825f 0x1d1c1c982b10886) (w 0x4c209ac12f0ee2 0x110c02b82b10726 0x3ac022807280af 0x13e027879c80e7)))))) (q (q (q (q (q (w 0x174098c929011d 0xb4c05b41378126 0x19c20e84450152 0x30c09b80ad0232) (w 0x4205bc0450192 0x2cc0984119979e 0x1f435e80cf0232 0x114075808b00e6)) (q (w 0x4d4158897c8167 0x1dc422180b30e8e 0x25d2059c0b7008a 0x10a458185ad0106) (w 0x1efa041c333109a 0x374041874d00ae 0x28c406e87be80af 0x15c0f880510562))) (q (q (w 0x2dc05980150106 0xb140544051808a 0x41c0f8841d05c6 0x114075808b0186) (w 0x374029878c80af 0x7c4221807280a7 0x15c02982eb0f1a 0x3b4494822080af)) (q (w 0xb8402ec05d0186 0x1cc02989d480e7 0x146384805100ae 0x14e20180d9134d) (w 0x3643b581550359 0x269c06e8315031e 0x2c340478039019a 0x2a1c3c3405796ba)))) (q (q (q (w 0x11402b8731006e 0x63c0964037884e 0xb7c01c80cd134e 0x3743c38879035a) (w 0x2d7403a803705c2 0x1442138117161a 0x1a201bc045009e 0x414030403983e2)) (q (w 0x4cc06e876a80a3 0x8401b407381ca 0x9c04280368107 0x20e01880dd0106) (w 0x1eea047c085004d 0x20c01b80dd0042 0x34404987708107 0x71415885d5160e))) (q (q (w 0x2ce0428af70e8e 0x1dac1c980390119 0x1443b8812f0e8e 0x2cc04280450126) (w 0xe601b808300b2 0x2cc01c807500e5 0xe601b8083008a 0x4cc028c075170d)) (q (w 0x11402b8b5d059a 0xe601b80830072 0xe406e8021011d 0x1db40184037806e) (w 0x1dc03283808073 0x3d41568ac703e2 0xe43dd80150066 0x1b3a00ac0370062))))) (q (q (q (q (w 0x112c2404031808a 0xe64d687488067 0x199c08480a50805 0x140c062405788ca) (w 0x1ce11b80e680cb 0x13a041c021009d 0x13a00ac083002a 0x25143db40838302)) (q (w 0x21404180650ec6 0x10200ac04f002a 0xe9c10040418666 0xbc067808908a2) (w 0x812027c0eb005f 0x1dc402787470562 0x542468041016e 0xdc2528463014a))) (q (q (w 0x54024804e80cb 0xdc2528463014a 0x10a44338756809f 0xdc252832900ae) (w 0x1940228925058a 0x52027c04f002a 0x13ec42440579822 0x15c03a82df00cb)) (q (w 0xdc2468041009e 0x22c0174041802a 0xdc022804901d6 0x284c43c402f802a) (w 0x17602e8014809f 0x1fc2c180a70061 0xb7c23284fb0912 0x1741e4805700ea)))) (q (q (q (w 0x104017804f008a 0x42c018404f802a 0x260416883c905ee 0xbc02780470666) (w 0xbe00a80370082 0x71c0e68033021d 0xbe00a8037005e 0xb742fc89830d7d)) (q (w 0x2c52019c62105b6 0xbc0198c0d0146 0x129423180a5124a 0xdc00a804500ca) (w 0x89c02581228083 0x129423180a50082 0x172020c037008a 0x2a2023c0370092))) (q (q (w 0x32c119841d00a6 0x22c02080470792 0x12600a804501d6 0x37c03a803305bd) (w 0x107405480490146 0x3ac04580cb0466 0x11c02083c9008a 0x18d2019c02f002a)) (q (w 0xa3404e404180a2 0x110c4dd85ef0b66 0xdcc1b6819b0f1a 0x1e1c15a8bf914ba) (w 0xce0238033005e 0x12c024c1270805 0x119427d8ac10152 0x1d401f404f808a))))))))) (q (q (q (q (q (q (w 0x122405084670172 0x250201fc04f0146 0xcc01f8c091306 0xdc02d802f002a) (w 0xb64024402f802a 0x119427d85b50152 0x10405186ea8067 0x1a1c43386bc807f)) (q (w 0x1dc43a887468093 0x16cc53a404f8ed6 0x258414687d50a6e 0x1d1c02784430fe6) (w 0x13e3b586cd0ee2 0x1e8a029c23b05fd 0x1a40f8816710aa 0x14c20e801700e2))) (q (q (w 0x11c402280a900a2 0xdc01f81bd0242 0x49c2fc40178066 0xcf400b82d705b2) (w 0xdcc0d3836d14ba 0x1884027808f056a 0x840238085002a 0xcc5c34017805e)) (q (w 0x12201fc0150a1a 0xb1416b82d90012 0x21400b850d007e 0x43c00a802f0066) (w 0xdc0178033003a 0x19c0704015802a 0x7603d88ba802f 0xf7a017c12500e5)))) (q (q (q (w 0x1e743b384e1153a 0xce00a87930da2 0x2e040d6814f0035 0xcc3b380150f26) (w 0xce45680da8037 0x2ba01bc16b0035 0x1e141928933110a 0x6c01b879d0372)) (q (w 0x12c00e8402806f 0x3c0e18ac10992 0xdc19988990852 0x3e00a80450036) (w 0x3c00a80070f0d 0x53419080da8037 0x7604f80bd08d6 0x3c3aa80d50f39))) (q (q (w 0xe43c34037802a 0x2b04060862e8073 0x11416780fb11b6 0x2b04008403f813e) (w 0x3b40568031071a 0x4604f80450192 0x29842ed8bf9012d 0x1e142d987f30682)) (q (w 0x1e3401f87511376 0x1e1c3a482b50022 0x3c0d886e30da2 0x1e32008c0370036) (w 0x1e540d3800512e6 0xe4c4ed81f50f0e 0x1d5427180670176 0x3c0088039002a))))) (q (q (q (q (w 0x5dc00e40058036 0x3e022860f002a 0x70a008c4690151 0x1e241ef401b8992) (w 0x7600a87550da2 0xa63c08a970051 0x2a5c3d186d507bd 0xa43ce85c30dde)) (q (w 0x1daa014c015029e 0x743ce403184be 0x5aa00ec0290ece 0x6600a801901a6) (w 0x7401a82cf001d 0x7400c875501a6 0x18c2007c79d002a 0x25200cc0d7035a))) (q (q (w 0x1ac063401d80fa 0x2a2014c0ff0112 0x2d4201846d15e6 0xa400e82df089a) (w 0x33400080e9133e 0xbc06786e9029e 0x6400a804501d6 0x6603a86dc8003)) (q (w 0x3c000814f0221 0x35c0a34001800a 0xa606e8786803b 0xd63a3811f0ed5) (w 0x2922000c0010051 0x142014c0910032 0xde1678c03089a 0x19c02282d10229)))) (q (q (q (w 0xfe56080c08073 0x334429818b0025 0xe2c0568009089a 0xdc1368039007e) (w 0x5c05d8075005e 0x4014804500ce 0x582004c005001e 0x4e22684810416)) (q (w 0x18c40668c070059 0x643c38a49089a 0x3c00080290012 0x160108001800a) (w 0x2602281250239 0x1c12007c0ff0fd5 0x4a41ef40178202 0x3c400a875501e6))) (q (q (w 0x1d54018811b12a6 0x40a014c005002a 0x862017c05f00da 0x5ec21880870d16) (w 0xdb42d88a1f165e 0x194403c877906e6 0x2ecc3b683cf04c2 0xc601780150006)) (q (w 0x19e433f8055035d 0x2cbc0bd84f707fa 0xdb44b085b1143e 0x4840188771006f) (w 0xc5d987470eda 0x1e043b5802f002a 0x9a018c0150eaa 0x14018803981ba)))))) (q (q (q (q (q (w 0xc60008029005e 0x94011865702d9 0x276c4bb85c10c4e 0xf3c32887790c56) (w 0xf4c12540238eda 0xfe414682890bde 0x189c0d181950c36 0x1dc41b987f31382)) (q (w 0x13bc0018bb30046 0x1b343c0876b0e8e 0xe01780150eaa 0x103412583d308f9) (w 0x1a9414682890bde 0x6543f9879107f2 0xb941b986050346 0x1fb43b182bb10be))) (q (q (w 0x9c01d89f30df6 0xbc018800301f2 0x5401480050eaa 0x3543aa40038002) (w 0x3400a811b0047 0xca012c0010006 0x6d415f81490baa 0x11454b82b10f42)) (q (w 0x404d8017059a 0x2c2014c0c9002a 0x1d54014804d0e1e 0x4001800d0236) (w 0x76c3d04029802a 0xac415f8a970baa 0x404d8015002e 0xaec38780368063)))) (q (q (q (w 0xa407e8031009a 0x1d5408d8017004a 0x400a809b001a 0x67c011400d8006) (w 0x54001800114e6 0x18c54b81b4802f 0xbc0168121002e 0x345398ac703e2)) (q (w 0x1f3a00bc0030002 0xb403b8017003e 0x3d45398ac7033e 0xc166800d005e) (w 0x34c3aa400d8002 0x3400a8021002f 0x2f84563401f8002 0x50c17f82290562))) (q (q (w 0x7c08d8763059a 0x400180150136 0xc0411d812a803f 0x3d41668143183e) (w 0x22140f980f68043 0x5a011c2cd021a 0x3da00bc0150042 0x1b6c11d809f0426)) (q (w 0x8400b80f50046 0x4001800d003e 0xc6c57280be8007 0xb540a481bd01b6) (w 0x7ba006c015008a 0x2a4236838f0132 0x3fc00782e904da 0x34013823901c6))))) (q (q (q (q (w 0x11406480ed0012 0x1d32006c0030002 0x3407e8c130156 0x40018059002a) (w 0x24dc0f880ba801b 0x115c23e8393004e 0x2f343d082d50152 0x1d543b580f3001a)) (q (w 0x401e8059000a 0x1d2a006c0150006 0x1dd2007c0f917d2 0x1dac00382610026) (w 0x2a009c0ed002a 0x540098027000e 0x4006802f0006 0xa541b9400b800a))) (q (q (w 0x16b43f9833f0682 0x35c00e862d0ed2 0x1d1c3b88007055a 0xc01c86cd0ed6) (w 0x340178121002a 0x1e00580050002 0x3e442f8181001d 0x143aa8007006a)) (q (w 0x400a800d005e 0x1e0d88a72800b 0x2e00080050006 0x10404f88850805) (w 0x2e43cb88da801b 0xcb4316803f04da 0x11400d8009001a 0x403082cd002a)))) (q (q (q (w 0xc05680ed0192 0x2e2004c00b000a 0x360378081007e 0x1d5402c80ef08f9) (w 0x43405c400f802a 0xeac009cac70086 0x240068393001e 0x2bdc02280c90016)) (q (w 0x14001806108ae 0x291c02c40098002 0x89c259400b8eaa 0x11456380130172) (w 0x115c00480070016 0xc0028af700c2 0x1182003c0150002 0x14400884b90772))) (q (q (w 0x2400c82cd0c5a 0xc00280150002 0x16408981e9000e 0xc003801515ee) (w 0x163a005c001000a 0x2b1c03080b903ae 0x3d400c83b7001a 0x18400480070016)) (q (w 0x540228003000a 0x2b0002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h28 h30 h44 h52 h56 h58 h60 h63 h64 h74 h92 h111 h117 h120 h122 h123 h125 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4113 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u22 Z876 22),(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨Z284,(R u7 Z1135 7),Z2145,Z3506⟩,⟨Z465,(R (R Z1390 u92 92) u123 123),Z2366,(R Z3938 u63 63)⟩,⟨(R u7 Z722 7),Z1659,(R (R Z2619 u52 52) u179 179),Z4032⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4139 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z911 u86 86),(R u101 Z1934 101),Z3158⟩,⟨(R u71 Z328 71),(R u71 Z1175 71),Z2250,Z3670⟩,⟨Z546,(R Z1498 u125 125),Z2435,Z3958⟩,⟨Z771,Z1734,Z2689,Z4050⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z966,(R u56 Z2025 56),Z3317⟩,⟨(R u71 Z368 71),Z1225,(R u37 Z2278 37),Z3895⟩,⟨Z605,Z1556,Z2488,Z3975⟩,⟨Z797,Z1787,(R u56 Z2767 56),Z4068⟩⟩,⟨⟨Z181,(R Z1021 u92 92),(R u57 Z2080 57),Z3382⟩,⟨Z443,Z1288,Z2341,Z3915⟩,⟨Z670,Z1597,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3994⟩,⟨(R u1 Z821 1),Z1855,(R (R Z2856 u117 117) u120 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨(R (R Z298 u69 69) u86 86),(R u7 Z1146 7),(R (R Z2168 u74 74) u122 122),Z3632⟩,⟨(R Z514 u27 27),Z1447,Z2370,(R Z3943 u27 27)⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z2632,(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4145,(R Z61 u130 130),(R Z61 u130 130)⟩,Z917,(R u101 Z1939 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z335 7),Z1187,Z2256,Z3746⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1530,Z2450,(R Z3963 u27 27)⟩,⟨Z775,Z1750,(R u37 Z2706 37),Z4054⟩⟩,⟨⟨Z141,(R (R (R Z992 u28 28) u52 52) u148 148),(R u56 Z2031 56),Z3322⟩,⟨Z387,(R u57 Z1244 57),(R u101 Z2307 101),Z3899⟩,⟨Z626,Z1582,(R u57 Z2499 57),(R Z3982 u27 27)⟩,⟨Z801,Z1813,(R u22 Z2771 22),Z4072⟩⟩,⟨⟨Z185,(R u22 Z1032 22),(R u121 Z2102 121),Z3388⟩,⟨Z450,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2345,Z3920⟩,⟨Z694,Z1606,Z2579,Z4018⟩,⟨(R u65 Z849 65),Z1864,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4129,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,(R u37 Z1910 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z312 7),(R u71 Z1161 71),(R (R Z2193 u44 44) u171 171),Z3644⟩,⟨Z525,(R (R Z1471 u30 30) u157 157),Z2374,Z3947⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),(R Z4040 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z342 7),(R u56 (R u22 Z1195 22) 56),Z2264,Z3820⟩,⟨Z579,Z1538,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3967⟩,⟨Z785,Z1754,(R u56 Z2755 56),Z4058⟩⟩,⟨⟨Z158,Z999,(R Z2058 u120 120),Z3328⟩,⟨(R u1 Z396 1),(R u121 Z1270 121),Z2329,(R Z3905 u27 27)⟩,⟨Z637,Z1586,(R u121 Z2529 121),Z3986⟩,⟨Z805,Z1819,(R (R (R Z2802 u86 86) u117 117) u120 120),(R Z4078 u63 63)⟩⟩,⟨⟨Z189,(R u22 Z1083 22),Z2117,Z3424⟩,⟨Z454,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2349,Z3925⟩,⟨(R Z703 u74 74),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z4022⟩,⟨Z864,Z1869,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4101 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4133,(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,(R u37 Z1915 37),(R u57 Z3111 57)⟩,⟨(R u71 Z319 71),(R u71 Z1169 71),(R (R Z2219 u111 111) u123 123),Z3663⟩,⟨Z538,Z1485,Z2386,Z3952⟩,⟨Z765,Z1726,(R Z2646 u123 123),(R Z4044 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4157 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z363 71),Z1199,(R Z2273 u124 124),Z3825⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1547 u86 86),(R (R Z2484 u111 111) u128 128),Z3971⟩,⟨Z791,Z1761,(R u22 Z2762 22),(R Z4064 u63 63)⟩⟩,⟨⟨Z162,Z1012,(R u57 Z2067 57),Z3359⟩,⟨(R u65 Z430 65),(R u121 Z1277 121),Z2335,Z3909⟩,⟨(R Z651 u69 69),Z1591,Z2548,Z3990⟩,⟨Z810,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2813 56),Z4083⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R u22 Z1101 22) u30 30) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3469⟩,⟨Z459,Z1381,Z2358,Z3930⟩,⟨(R u7 Z710 7),(R (R Z1654 u92 92) u128 128),Z2594,Z4026⟩,⟨(R u22 Z869 22),(R u37 Z1880 37),(R u57 Z2922 57),Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u22 Z877 22),(R u101 Z1898 101),(R u57 Z2927 57)⟩,⟨Z288,(R u7 Z1137 7),(R Z2164 u122 122),Z3608⟩,⟨Z493,(R (R Z1391 u92 92) u123 123),Z2367,Z3939⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),Z2621,(R Z4033 u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z912 u86 86),(R u101 Z1936 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z330 71),Z1182,Z2251,Z3690⟩,⟨Z548,(R Z1499 u125 125),Z2437,(R Z3959 u63 63)⟩,⟨Z772,Z1735,(R (R Z2694 u120 120) u124 124),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z970,(R u56 Z2028 56),Z3318⟩,⟨(R u71 Z369 71),(R (R Z1232 u86 86) u120 120),(R u37 Z2281 37),Z3896⟩,⟨Z609,(R (R Z1579 u27 27) u63 63),(R u57 Z2490 57),Z3978⟩,⟨Z798,Z1788,(R u56 (R u22 Z2768 22) 56),Z4069⟩⟩,⟨⟨Z182,(R Z1022 u92 92),(R u121 Z2093 121),Z3384⟩,⟨Z444,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2342,Z3916⟩,⟨(R (R Z675 u30 30) u142 142),Z1598,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3997⟩,⟨(R u65 Z840 65),Z1858,(R u56 Z2862 56),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z881 22),(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨(R u7 Z305 7),(R u7 Z1148 7),(R (R Z2169 u74 74) u122 122),Z3633⟩,⟨Z520,(R (R Z1468 u30 30) u157 157),Z2371,Z3944⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),Z2633,(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,Z921,(R u101 Z1941 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z339 7),(R u56 Z1191 56),Z2258,Z3752⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1532,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3964⟩,⟨Z777,Z1751,(R Z2722 u181 181),Z4055⟩⟩,⟨⟨Z155,(R (R (R Z995 u28 28) u52 52) u148 148),Z2033,Z3323⟩,⟨(R u1 Z389 1),(R u57 Z1245 57),(R u101 Z2311 101),Z3900⟩,⟨Z628,Z1583,(R u57 Z2503 57),Z3983⟩,⟨Z802,Z1814,(R u22 Z2772 22),Z4073⟩⟩,⟨⟨Z186,(R (R (R Z1072 u69 69) u86 86) u117 117),(R u121 Z2106 121),Z3390⟩,⟨Z451,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2346,Z3922⟩,⟨(R Z699 u74 74),Z1614,Z2580,Z4019⟩,⟨(R u65 Z851 65),Z1866,(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4130 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,Z892,(R u37 Z1911 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z315 7),(R u71 Z1163 71),(R (R Z2194 u44 44) u171 171),Z3645⟩,⟨Z529,(R (R Z1472 u30 30) u157 157),Z2375,Z3948⟩,⟨Z758,Z1712,(R Z2642 u123 123),(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4152 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u37 (R u7 Z1974 7) 37),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u7 Z343 7),(R u22 Z1196 22),Z2267,Z3821⟩,⟨Z581,Z1539,Z2472,Z3968⟩,⟨Z787,Z1755,(R u56 (R u22 Z2757 22) 56),Z4059⟩⟩,⟨⟨Z159,Z1002,(R Z2060 u120 120),Z3351⟩,⟨(R Z410 u137 137),(R u121 Z1271 121),Z2330,(R Z3906 u27 27)⟩,⟨Z644,Z1588,(R Z2537 u117 117),Z3987⟩,⟨Z807,Z1831,(R (R (R Z2803 u86 86) u117 117) u120 120),Z4079⟩⟩,⟨⟨Z190,(R (R (R u22 Z1097 22) u30 30) u150 150),Z2124,Z3425⟩,⟨Z456,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2351,Z3926⟩,⟨(R Z704 u74 74),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2591 u122 122),Z4023⟩,⟨(R u22 Z865 22),Z1870,(R u57 Z2919 57),(R Z4102 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4134,(R u1 Z37 1),(R u1 Z37 1)⟩,Z905,(R Z1931 u166 166),(R u57 Z3112 57)⟩,⟨(R u71 Z320 71),(R u71 Z1171 71),(R Z2220 u123 123),Z3665⟩,⟨Z540,(R Z1495 u125 125),Z2389,Z3953⟩,⟨Z768,Z1728,Z2676,(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,Z2011,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u71 Z365 71),(R u56 Z1200 56),(R Z2274 u124 124),Z3854⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1550 u86 86),(R (R Z2485 u111 111) u128 128),Z3972⟩,⟨Z794,Z1763,(R u56 Z2764 56),Z4065⟩⟩,⟨⟨Z163,(R Z1017 u92 92),(R u57 Z2070 57),Z3372⟩,⟨(R u65 Z431 65),(R u121 Z1279 121),Z2336,Z3910⟩,⟨Z652,Z1592,Z2560,Z3991⟩,⟨Z811,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2832 u63 63),Z4085⟩⟩,⟨⟨(R u22 Z264 22),(R (R (R u22 Z1102 22) u30 30) u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3472⟩,⟨Z460,Z1384,Z2361,Z3935⟩,⟨(R u7 Z713 7),(R (R Z1655 u92 92) u128 128),(R (R Z2615 u52 52) u179 179),Z4027⟩,⟨(R u22 Z871 22),(R u37 Z1885 37),(R u57 Z2923 57),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z2928 57)⟩,⟨(R (R Z296 u69 69) u86 86),(R u7 Z1139 7),(R (R Z2166 u74 74) u122 122),Z3610⟩,⟨Z494,(R (R Z1392 u92 92) u123 123),Z2368,Z3940⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),Z2627,(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4141,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z913 u86 86),(R u101 Z1937 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u22 Z1184 22),Z2253,Z3691⟩,⟨Z557,Z1527,Z2439,Z3960⟩,⟨Z773,Z1737,(R (R Z2699 u120 120) u124 124),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z982,Z2029,Z3319⟩,⟨(R u71 Z370 71),Z1235,(R u37 Z2285 37),Z3897⟩,⟨(R Z621 u5 5),Z1580,(R u57 Z2493 57),(R Z3979 u63 63)⟩,⟨Z799,Z1791,(R u56 (R u22 Z2769 22) 56),Z4070⟩⟩,⟨⟨Z183,Z1023,(R u121 Z2096 121),Z3385⟩,⟨Z446,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2343,Z3917⟩,⟨Z681,Z1600,Z2573,(R Z3998 u63 63)⟩,⟨(R u65 Z845 65),Z1859,(R u56 Z2875 56),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z882 22),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨(R u7 Z306 7),(R u7 Z1149 7),Z2170,Z3635⟩,⟨Z522,(R (R Z1469 u30 30) u157 157),Z2372,Z3945⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2636,(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z340 7),(R u22 Z1193 22),Z2260,Z3756⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1533,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3965⟩,⟨Z778,Z1752,Z2753,Z4056⟩⟩,⟨⟨Z156,(R (R (R Z996 u28 28) u52 52) u148 148),Z2052,Z3324⟩,⟨(R u1 Z392 1),(R u121 Z1265 121),(R u101 Z2320 101),Z3903⟩,⟨Z631,Z1584,(R u121 Z2516 121),Z3984⟩,⟨Z803,Z1817,(R u22 Z2773 22),Z4074⟩⟩,⟨⟨Z187,(R (R (R Z1073 u69 69) u86 86) u117 117),(R u121 Z2109 121),Z3412⟩,⟨Z452,Z1319,Z2347,Z3923⟩,⟨(R Z700 u74 74),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2583,Z4020⟩,⟨(R u65 Z853 65),Z1867,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4131 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u37 Z1912 37),(R u57 Z3013 57)⟩,⟨(R u7 Z316 7),(R u71 Z1165 71),(R (R Z2195 u44 44) u171 171),Z3651⟩,⟨Z531,Z1474,Z2377,Z3949⟩,⟨Z761,Z1723,(R Z2644 u123 123),(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4153,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u101 (R u71 Z1988 71) 101),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z344 7),(R u56 (R u22 Z1197 22) 56),(R Z2270 u124 124),Z3823⟩,⟨Z590,Z1542,Z2474,Z3969⟩,⟨Z788,Z1758,Z2758,Z4060⟩⟩,⟨⟨Z160,Z1006,(R Z2061 u120 120),Z3352⟩,⟨(R u65 Z424 65),(R u121 Z1274 121),Z2332,Z3907⟩,⟨(R Z646 u69 69),Z1589,Z2541,Z3988⟩,⟨Z808,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2806,Z4080⟩⟩,⟨⟨Z192,(R (R (R u22 Z1098 22) u30 30) u150 150),Z2126,Z3427⟩,⟨Z457,(R (R Z1339 u74 74) u122 122),Z2354,Z3928⟩,⟨Z705,Z1640,(R Z2592 u122 122),Z4024⟩,⟨Z866,(R u37 Z1873 37),(R u57 Z2920 57),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4135,(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,(R u101 Z1932 101),(R u57 Z3123 57)⟩,⟨(R u71 Z321 71),(R u71 Z1172 71),(R (R Z2221 u111 111) u123 123),Z3666⟩,⟨Z541,(R Z1496 u125 125),Z2395,Z3954⟩,⟨Z769,Z1729,Z2677,(R Z4048 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4161 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,Z2022,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨(R u71 Z366 71),(R u56 Z1202 56),(R Z2275 u124 124),Z3866⟩,⟨(R Z597 u92 92),Z1553,(R (R Z2486 u111 111) u128 128),Z3973⟩,⟨Z795,Z1765,(R u56 Z2765 56),Z4066⟩⟩,⟨⟨Z164,(R Z1018 u92 92),(R u57 Z2074 57),Z3373⟩,⟨(R Z436 u74 74),(R u121 Z1280 121),Z2339,Z3913⟩,⟨Z661,Z1594,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3992⟩,⟨(R u1 Z814 1),Z1846,Z2850,Z4086⟩⟩,⟨⟨(R u22 Z267 22),Z1129,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3500⟩,⟨Z461,(R Z1388 u92 92),Z2362,Z3936⟩,⟨(R u7 Z719 7),(R (R Z1657 u92 92) u128 128),(R (R Z2616 u52 52) u179 179),Z4028⟩,⟨Z873,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,Z1905,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z297 u69 69) u86 86),(R u7 Z1143 7),(R (R Z2167 u74 74) u122 122),Z3613⟩,⟨Z497,(R Z1393 u123 123),Z2369,Z3942⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),Z2630,(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z916 u86 86),(R u101 Z1938 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z334,(R u56 (R u22 Z1186 22) 56),Z2254,Z3745⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1529,Z2444,Z3962⟩,⟨Z774,Z1749,(R u37 Z2703 37),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z991 u28 28) u148 148),(R u56 Z2030 56),Z3321⟩,⟨Z386,(R u57 Z1242 57),(R u37 Z2291 37),Z3898⟩,⟨(R Z625 u5 5),Z1581,(R u57 Z2497 57),Z3981⟩,⟨Z800,Z1799,Z2770,Z4071⟩⟩,⟨⟨Z184,(R u22 Z1025 22),(R u121 Z2100 121),Z3386⟩,⟨Z447,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2344,Z3919⟩,⟨Z686,Z1603,Z2577,(R Z4017 u27 27)⟩,⟨(R u65 Z847 65),Z1860,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z883 22),(R u37 Z1909 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u7 Z311 7),(R u71 Z1158 71),(R (R Z2191 u44 44) u171 171),Z3641⟩,⟨Z523,(R (R Z1470 u30 30) u157 157),Z2373,Z3946⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),Z2639,(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z943 u27 27),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z341 7),(R u22 Z1194 22),Z2262,Z3757⟩,⟨Z577,Z1536,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3966⟩,⟨Z780,Z1753,(R u56 Z2754 56),Z4057⟩⟩,⟨⟨Z157,Z997,Z2055,Z3327⟩,⟨(R u1 Z395 1),(R u121 Z1268 121),(R (R Z2325 u111 111) u125 125),Z3904⟩,⟨Z635,Z1585,(R u121 Z2523 121),Z3985⟩,⟨Z804,Z1818,Z2796,Z4077⟩⟩,⟨⟨Z188,(R u22 Z1077 22),Z2112,Z3413⟩,⟨Z453,(R (R Z1336 u92 92) u122 122),Z2348,Z3924⟩,⟨(R Z701 u74 74),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2588 u122 122),Z4021⟩,⟨Z859,Z1868,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4100⟩⟩⟩,⟨⟨⟨⟨Z35,Z4132,Z35,Z35⟩,Z899,(R u37 Z1913 37),(R u57 Z3110 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1167 71),(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨Z535,Z1475,Z2383,Z3951⟩,⟨Z764,Z1724,(R Z2645 u123 123),(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4156,(R Z87 u74 74),(R Z87 u74 74)⟩,Z950,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u71 Z362 71),(R u56 (R u22 Z1198 22) 56),(R Z2272 u124 124),Z3824⟩,⟨(R (R Z593 u74 74) u92 92),Z1545,(R (R Z2482 u111 111) u128 128),Z3970⟩,⟨Z790,Z1760,(R u22 Z2760 22),Z4063⟩⟩,⟨⟨Z161,Z1008,Z2064,Z3353⟩,⟨(R u65 Z427 65),(R u121 Z1276 121),Z2333,Z3908⟩,⟨(R Z647 u69 69),Z1590,Z2547,Z3989⟩,⟨Z809,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2807 56),Z4081⟩⟩,⟨⟨Z247,(R (R (R u22 Z1100 22) u30 30) u150 150),Z2135,Z3445⟩,⟨Z458,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2356,Z3929⟩,⟨(R u7 Z707 7),(R Z1653 u92 92),(R Z2593 u122 122),Z4025⟩,⟨Z868,(R u37 Z1879 37),(R u57 Z2921 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4138,(R u1 Z39 1),(R u1 Z39 1)⟩,Z910,(R u101 Z1933 101),(R u57 Z3124 57)⟩,⟨(R u71 Z327 71),(R u71 Z1174 71),(R (R Z2222 u111 111) u123 123),Z3668⟩,⟨Z545,(R Z1497 u125 125),(R Z2406 u63 63),Z3955⟩,⟨Z770,Z1732,Z2683,(R (R Z4049 u27 27) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4167 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,(R u56 Z2023 56),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u71 Z367 71),Z1213,Z2276,Z3868⟩,⟨(R (R Z598 u74 74) u92 92),Z1555,(R Z2487 u128 128),Z3974⟩,⟨Z796,Z1773,(R u56 (R u22 Z2766 22) 56),Z4067⟩⟩,⟨⟨Z179,(R Z1020 u92 92),(R u57 Z2076 57),Z3375⟩,⟨Z441,Z1282,Z2340,Z3914⟩,⟨Z663,Z1595,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3993⟩,⟨(R u1 Z817 1),Z1848,(R (R Z2855 u117 117) u120 120),Z4087⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1132 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3505⟩,⟨Z462,(R (R Z1389 u92 92) u123 123),Z2365,(R Z3937 u63 63)⟩,⟨(R u7 Z720 7),(R (R Z1658 u92 92) u128 128),(R (R Z2618 u52 52) u179 179),Z4029⟩,⟨(R u22 Z875 22),(R u101 Z1890 101),(R u57 Z2925 57),Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
