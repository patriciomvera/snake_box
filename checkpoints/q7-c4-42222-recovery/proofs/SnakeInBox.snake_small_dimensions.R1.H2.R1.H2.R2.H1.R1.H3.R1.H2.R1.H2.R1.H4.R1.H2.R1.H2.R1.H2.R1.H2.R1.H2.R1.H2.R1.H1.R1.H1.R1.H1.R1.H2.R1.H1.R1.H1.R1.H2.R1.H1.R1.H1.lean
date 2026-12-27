import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12482797626) (lf 548869) (lf 548869)) (lf 55528894308389) (lf 44535120453701) (lf 1007667)) (node (node (lf 95118293082253) (lf 2080980) (lf 95118293082253) (lf 95118293082253)) (lf 102266259734699) (lf 114912724066449) (lf 3326235)) (node (lf 100615582834835) (lf 12282388643) (lf 68725987057693) (lf 12080021511)) (node (lf 1302559) (lf 106115691405495) (lf 1062975421309026468) (lf 138548935098396))) (node (node (node (lf 1409359877) (lf 13893107776) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 8560262142083443769480) (lf 8255135803)) (node (lf 1302673) (lf 1433647) (lf 8043744303020015894674) (lf 3211583)) (node (lf 13745371906056) (lf 12617949348) (lf 139103053717661) (lf 1695879)) (node (lf 35736342749213) (lf 9371810785588751483038) (lf 1071984270166999206) (lf 126455112319016))) (node (node (node (lf 319495) (lf 15033172035) (lf 319495) (lf 319495)) (lf 127005338443943) (lf 6241787981) (lf 17114710206)) (node (lf 10805715081) (lf 12819226791) (lf 118761685926038) (lf 3293515)) (node (lf 87421711769747) (lf 105016045559979) (lf 123709823844560) (lf 11543969816)) (node (lf 123705863954589) (lf 680003) (lf 68726792478821) (lf 15436447846))) (node (node (node (lf 84122371432581) (lf 17047289928) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 8707854109071898083468) (lf 3244301)) (node (lf 14161240211) (lf 106114751766697) (lf 1008925627771322520) (lf 3211631)) (node (lf 144131132739452940) (lf 106115557138589) (lf 1876069) (lf 92369446043676)) (node (lf 1335331) (lf 125907571875973) (lf 140203773452463) (lf 17047126068)))) (node (node (node (node (lf 1106053) (lf 13893058618) (lf 1106053) (lf 1106053)) (lf 10773348921001831055364) (lf 43985364631620) (lf 549504032302579762)) (node (node (lf 112710479093893) (lf 138552827412566) (lf 112710479093893) (lf 112710479093893)) (lf 130304007577771) (lf 941365585509941392) (lf 3195173)) (node (lf 118209782161559) (lf 6863008549520194945170) (lf 123709890978005) (lf 12482723847)) (node (lf 4228112407) (lf 106115691372719) (lf 61029808136231) (lf 12215189544))) (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 745551) (lf 8389607532)) (node (lf 927837191354318982) (lf 7449485359) (lf 121510599237829) (lf 3350935)) (node (lf 119307817394327) (lf 104465887019174) (lf 53332690001951) (lf 14362402902)) (node (lf 53330676293663) (lf 4362584096) (lf 128108608659625) (lf 1491116))) (node (node (node (lf 1368199) (lf 15435874371) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 7315497029) (lf 3195139)) (node (lf 14027071633) (lf 1450033) (lf 123709622509781) (lf 3342673)) (node (lf 120407060603027) (lf 855787295844221082) (lf 1013430876934635680) (lf 105563317338136)) (node (lf 88521223381137) (lf 1728707) (lf 68726792429645) (lf 102266661453876))) (node (node (node (lf 110511187370117) (lf 15033172047) (lf 110511187370117) (lf 110511187370117)) (lf 792726454291169416) (lf 909391) (lf 3244303)) (node (lf 29139004465171) (lf 864788446912544912) (lf 6241869851) (lf 3342703)) (node (lf 88521223397517) (lf 139101174472861) (lf 59380406698052) (lf 102265050841116)) (node (lf 11208532131) (lf 7822338331541218279556) (lf 7449976881) (lf 1597622)))) (node (node (node (node (lf 1204359) (lf 125356808634426) (lf 1204359) (lf 1204359)) (lf 99517413499043) (lf 43985364615176) (lf 15168323762)) (node (node (lf 385041) (lf 138553498501216) (lf 385041) (lf 385041)) (lf 97318390243469) (lf 5839151123) (lf 3309863)) (node (lf 7895918115861830975622) (lf 3557179412) (lf 139103053766813) (lf 548871)) (node (lf 10805829783) (lf 140200686117023) (lf 531485236082032678) (lf 13087604776))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 876635) (lf 16980476124)) (node (lf 2214731785) (lf 7449468967) (lf 120960574963908) (lf 3342661)) (node (lf 118757994471574) (lf 855784546461073558) (lf 53332690051153) (lf 15301927012)) (node (lf 53330676293661) (lf 106115624304816) (lf 128108541313192) (lf 1597612))) (node (node (node (lf 40133852209157) (lf 2080963) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 15906513101) (lf 3293443)) (node (lf 1543675923) (lf 35737416572945) (lf 123709622509721) (lf 3342685)) (node (lf 837756402579759250) (lf 106115557187757) (lf 6778806307) (lf 10201194520)) (node (lf 123705863938193) (lf 55530236715013) (lf 139104127393965) (lf 109963242962996))) (node (node (node (lf 110512261177481) (lf 16913129596) (lf 110512261177481) (lf 110512261177481)) (lf 1044931881915957384) (lf 1712209) (lf 3227925)) (node (lf 29139004465157) (lf 3557187619) (lf 14698569883) (lf 10200743943)) (node (lf 121506840682637) (lf 139100905906333) (lf 128108474425541) (lf 109961632350236)) (node (lf 15235080355) (lf 56630687899719) (lf 7382859824) (lf 1736886)))) (node (node (node (node (lf 1597603) (lf 12885450816) (lf 1597603) (lf 1597603)) (lf 95119098552453) (lf 8560262142083443769540) (lf 8389615723)) (node (node (lf 647199) (lf 17047519332) (lf 647199) (lf 647199)) (lf 8707655931444491223180) (lf 14295916691) (lf 3244331)) (node (lf 13745439023113) (lf 103366241173668) (lf 139103322218701) (lf 13422362631)) (node (lf 12819095703) (lf 140200551866543) (lf 131407143526567) (lf 14228455464))) (node (node (node (lf 882795696314450053) (lf 1736771) (lf 882795696314450053) (lf 882795696314450053)) (lf 96218610196643) (lf 1794243) (lf 139104060407996)) (node (lf 5436219409) (lf 16040468655) (lf 531476438915366934) (lf 3162443)) (node (lf 1269787) (lf 549473243359494170) (lf 53332622934048) (lf 2080775)) (node (lf 53330676293649) (lf 106115489988768) (lf 7181459499) (lf 1736876))) (node (node (node (lf 40134926082057) (lf 123158724870216) (lf 40134926082057) (lf 40134926082057)) (lf 26391030841352) (lf 13758931085) (lf 3211529)) (node (lf 3422740499) (lf 11215908654132681310224) (lf 119311307448473) (lf 3342687)) (node (lf 1286173) (lf 103916399599773) (lf 15504023779) (lf 125354526933016)) (node (lf 123708011454617) (lf 117111747322053) (lf 7449960551) (lf 117659824472116))) (node (node (node (lf 7379454313395251101828) (lf 15034122336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 6510223433) (lf 3277079)) (node (lf 47830433718291) (lf 12550840499) (lf 53332555816989) (lf 11274616839)) (node (lf 990895282853224602) (lf 1564735) (lf 128108474179749) (lf 117658213859356)) (node (lf 29139809902627) (lf 7896134315035445444742) (lf 974947) (lf 15436529766))))) (node (node (node (node (node (lf 286739) (lf 13087752250) (lf 286739) (lf 286739)) (lf 55528088969221) (lf 40136939708425) (lf 811091)) (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 102266259726498) (lf 123709085556881) (lf 3178785)) (node (lf 118207768879251) (lf 12282388627) (lf 68725718491165) (lf 12080701492)) (node (lf 2214846491) (lf 106115691405487) (lf 1062977070777794724) (lf 17046929436))) (node (node (node (lf 2483101701) (lf 14228652096) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 8560262142083443753096) (lf 2072701)) (node (lf 1433745) (lf 3288719403) (lf 121510599237843) (lf 3244351)) (node (lf 17593863946248) (lf 100617327796375) (lf 139103053652125) (lf 1736711)) (node (lf 53328528793629) (lf 1581121) (lf 1044962122311188646) (lf 138549740404776))) (node (node (node (lf 581639) (lf 15033983072) (lf 581639) (lf 581639)) (lf 127005875314855) (lf 7315529805) (lf 17114710206)) (node (lf 11879456905) (lf 16040452263) (lf 972895731106496662) (lf 3342667)) (node (lf 102815008792731) (lf 105015911211163) (lf 123709823844512) (lf 98966247473176)) (node (lf 106113677910169) (lf 811075) (lf 8389501029) (lf 16912842876))) (node (node (node (lf 92918464454789) (lf 1736783) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289447) (lf 663631) (lf 3326221)) (node (lf 945853788618670227) (lf 97318390276241) (lf 1794139) (lf 3244399)) (node (lf 414348759850500116) (lf 139101174472885) (lf 59930162520133) (lf 11544002588)) (node (lf 2617548835) (lf 125908377247941) (lf 139654017630414) (lf 12483739706)))) (node (node (node (node (lf 1204357) (lf 14228602938) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 360328107062231048) (lf 1859795)) (node (node (lf 112711552966797) (lf 17047404630) (lf 112711552966797) (lf 112711552966797)) (lf 103915460059301) (lf 1008921229322190992) (lf 3227941)) (node (lf 100615985488019) (lf 1482805) (lf 139103322218715) (lf 12483354682)) (node (lf 6375596055) (lf 106115691372703) (lf 531485236082262086) (lf 102265856147496))) (node (node (node (lf 4630683653) (lf 126456722931776) (lf 4630683653) (lf 4630683653)) (lf 8412526040113757855906) (lf 876623) (lf 8389607516)) (node (lf 1187857) (lf 4228243499) (lf 990910679573217476) (lf 3178821)) (node (lf 119307280507017) (lf 104465887019158) (lf 12913153249393756454942) (lf 15033171975)) (node (lf 35736342732825) (lf 35738289045536) (lf 128108608430249) (lf 12483657786))) (node (node (node (lf 1630343) (lf 16912449603) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 7315628109) (lf 3227907)) (node (lf 14027202705) (lf 35737416622121) (lf 119311441764553) (lf 3342675)) (node (lf 120409073885339) (lf 855787295844155546) (lf 1859683) (lf 10201096216)) (node (lf 106113677893785) (lf 1859779) (lf 139104127590605) (lf 105565196386356))) (node (node (node (lf 110512261111941) (lf 15301640271) (lf 110512261111941) (lf 110512261111941)) (lf 1044931881915957412) (lf 1712335) (lf 3260687)) (node (lf 15944596496389) (lf 864788446912512144) (lf 8255168603) (lf 3252619)) (node (lf 103914654638235) (lf 103915996946589) (lf 59380406698020) (lf 105563585773596)) (node (lf 12013838499) (lf 8412634141899923931268) (lf 7449747505) (lf 13423263816)))) (node (node (node (node (lf 1335431) (lf 126456320278586) (lf 1335431) (lf 1335431)) (lf 125905692565667) (lf 119311039013061) (lf 974951)) (node (node (lf 647185) (lf 17047486560) (lf 647185) (lf 647185)) (lf 130304007577741) (lf 12470404365078690807826) (lf 3326247)) (node (lf 7896026205551422750854) (lf 29140413874196) (lf 123709890928845) (lf 1597447)) (node (lf 12819112095) (lf 105015911309487) (lf 131407277777123) (lf 109962437656616))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 12175328519692063703106) (lf 16980476092)) (node (lf 3288473609) (lf 7449600047) (lf 120960776315076) (lf 3211591)) (node (lf 118757524684936) (lf 1531963) (lf 53332689952801) (lf 15435874311)) (node (lf 35736342700049) (lf 106115624304800) (lf 128108407095464) (lf 13423181896))) (node (node (node (lf 40134925950981) (lf 13422420040) (lf 40134925950981) (lf 40134925950981)) (lf 26940786647049) (lf 14027432077) (lf 3326211)) (node (lf 1812111379) (lf 4362477609) (lf 119311441666201) (lf 3211615)) (node (lf 981871590655615122) (lf 139101174472891) (lf 7181492323) (lf 14228324376)) (node (lf 123708011454621) (lf 11953832472922519257092) (lf 138554371768524) (lf 12080242740))) (node (node (node (lf 110512261243017) (lf 2080847) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915941000) (lf 53331750395977) (lf 3326229)) (node (lf 10182728842672787832836) (lf 3557187603) (lf 120960977617050) (lf 10201653272)) (node (lf 121508719763613) (lf 7084401006900703232156) (lf 130307497681093) (lf 10469629980)) (node (lf 15235113123) (lf 98531217785703672605851654) (lf 7382630448) (lf 14362787926)))) (node (node (node (node (lf 873787397950718084) (lf 13087801408) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 7969930299079227113608) (lf 8389615707)) (node (node (lf 647215) (lf 138553901154406) (lf 647215) (lf 647215)) (lf 8707709976289488486540) (lf 14698602707) (lf 3309867)) (node (lf 18143619751945) (lf 12617949362) (lf 139103322218653) (lf 13422878792)) (node (lf 855771900802187414) (lf 140200551866527) (lf 127008828350631) (lf 117659019165736))) (node (node (node (lf 1105927) (lf 1736899) (lf 1105927) (lf 1105927)) (lf 100616656707747) (lf 119860593524930) (lf 2089198)) (node (lf 10805715085) (lf 11745452199) (lf 531472590289027094) (lf 3195211)) (node (lf 50031738724379) (lf 549473243359428634) (lf 53332622835744) (lf 2080903)) (node (lf 87046200935750735069642768) (lf 1597507) (lf 1941613) (lf 14362706006))) (node (node (node (lf 79790579942186610048679940) (lf 125357748158536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26391030824968) (lf 15906611405) (lf 3227913)) (node (lf 10403111059) (lf 97318524526761) (lf 123709622395033) (lf 3228003)) (node (lf 18143888236565) (lf 139100906021037) (lf 15369789603) (lf 126454038577176)) (node (lf 123708011454609) (lf 125907840344261) (lf 7449960495) (lf 123157382692916))) (node (node (node (lf 1207006482650996740) (lf 15302557796) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 102815948431523) (lf 53331750363153) (lf 3195163)) (node (lf 47830836387863) (lf 12148170915) (lf 68725718605853) (lf 11275395112)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 1062977070778040516) (lf 123155772080156)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 974899) (lf 16912924796))))) (node (node (node (node (node (lf 548899) (lf 109963645616186) (lf 548899) (lf 548899)) (lf 55528894275589) (lf 44535120453641) (lf 811059)) (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 97318390292645) (lf 123709085524113) (lf 3244321)) (node (lf 100615985504407) (lf 12550824099) (lf 12839366271999406604316) (lf 1490951)) (node (lf 4228128799) (lf 106115691405471) (lf 1892455) (lf 11544100904))) (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 647245) (lf 68727732019293)) (node (lf 1302663) (lf 3288719399) (lf 119311307530437) (lf 3277119)) (node (lf 17593863929864) (lf 105015642742935) (lf 9298167940976811278492) (lf 1736839)) (node (lf 35736342749209) (lf 35738356162593) (lf 1071983720075411622) (lf 17047027752))) (node (node (node (lf 1122439) (lf 15301640259) (lf 1122439) (lf 1122439)) (lf 100617059360931) (lf 5436448781) (lf 3162371)) (node (lf 14026940553) (lf 16040583343) (lf 118761685827734) (lf 3211601)) (node (lf 120407194837147) (lf 102816351084699) (lf 123709823778976) (lf 12215058456)) (node (lf 123705863954585) (lf 1614019) (lf 7315693645) (lf 2080940))) (node (node (node (lf 110510650499205) (lf 1736911) (lf 110510650499205) (lf 110510650499205)) (lf 97318121808009) (lf 647239) (lf 3162383)) (node (lf 15944596496403) (lf 106114751766673) (lf 6376104027) (lf 3285391)) (node (lf 414348759850500108) (lf 106115557073053) (lf 59930162520101) (lf 98966515908636)) (node (lf 2885984291) (lf 117111747289221) (lf 131407076245678) (lf 12886392896)))) (node (node (node (node (lf 1335429) (lf 117660227125306) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 40136872591368) (lf 1859763)) (node (node (lf 918828892453732493) (lf 125359358771296) (lf 918828892453732493) (lf 918828892453732493)) (lf 130303739125925) (lf 1728595) (lf 3211559)) (node (lf 118209782145171) (lf 29140480991253) (lf 139103053766869) (lf 12885426183)) (node (lf 6375858207) (lf 140200686117047) (lf 531485236082262054) (lf 105564391079976))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 745539) (lf 68727664902236)) (node (lf 1140957193) (lf 7449468971) (lf 120960776315090) (lf 3195205)) (node (lf 87971199107208) (lf 100617260679318) (lf 12913148743045081579550) (lf 15033491552)) (node (lf 53328528777241) (lf 4362469408) (lf 128108474212521) (lf 12886310976))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 8486322024707362447494) (lf 14027432133) (lf 3252619)) (node (lf 7674638256168252833928) (lf 3288719401) (lf 119311441764505) (lf 3244381)) (node (lf 120409073901723) (lf 846779546229620890) (lf 6913040483) (lf 13087473688)) (node (lf 123705863938201) (lf 1613893) (lf 139104127590573) (lf 12080144436))) (node (node (node (lf 92919001391241) (lf 15435874383) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 1695943) (lf 3326223)) (node (lf 29139004497941) (lf 1466419) (lf 6376087579) (lf 3187075)) (node (lf 121506840682651) (lf 139100905971885) (lf 55531914428452) (lf 10469531676)) (node (lf 15235063971) (lf 8412670172895966150788) (lf 7315529777) (lf 1491023)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 125906229436579) (lf 128107668906181) (lf 974935)) (node (node (lf 253959) (lf 126459138850916) (lf 253959) (lf 253959)) (lf 6936768500368374268044) (lf 14430150867) (lf 3162411)) (node (lf 1253401) (lf 29140413874196) (lf 139103322218709) (lf 1105987)) (node (lf 10671579287) (lf 105015911309471) (lf 128108608413863) (lf 11274936360))) (node (node (node (lf 13221601413) (lf 647235) (lf 13221601413) (lf 13221601413)) (lf 10846892702916925472774) (lf 1679555) (lf 16980345020)) (node (lf 5435957257) (lf 11879702699) (lf 1761367) (lf 3227975)) (node (lf 972865490711134344) (lf 279255615845777434) (lf 53332555735073) (lf 16912449543)) (node (lf 53328528744465) (lf 869299194305052832) (lf 7449976939) (lf 1409103))) (node (node (node (lf 22541666230281) (lf 14228717640) (lf 22541666230281) (lf 22541666230281)) (lf 26391030841380) (lf 14832738501) (lf 3350935)) (node (lf 5570207763) (lf 3288670225) (lf 123709622493385) (lf 3277151)) (node (lf 981886983952629915) (lf 103916399665325) (lf 6913024035) (lf 117657945423896)) (node (lf 106113677861009) (lf 97926681079912863791333380) (lf 130307430383788) (lf 13893009460))) (node (node (node (lf 6198790635083801870468) (lf 2080975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1342130966160039970) (lf 5436448841) (lf 3211543)) (node (lf 1237015) (lf 3959840787) (lf 1810525) (lf 10469212167)) (node (lf 846764701413228684) (lf 9298023808194401632412) (lf 125909316706469) (lf 13892812828)) (node (lf 8338730055520019054755) (lf 98531217821735768159698950) (lf 7248412720) (lf 15033876576)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 8560226109437932765320) (lf 8389615675)) (node (node (lf 9961593105864873607174) (lf 17047535718) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709974640019669132) (lf 14430134419) (lf 3178801)) (node (lf 144128933447761928) (lf 12148162724) (lf 139103053717709) (lf 647175)) (node (lf 1318945) (lf 140200551833775) (lf 131407143297191) (lf 123156577386536))) (node (node (node (lf 73735) (lf 14362001475) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 1679437) (lf 17114710206)) (node (lf 11879456909) (lf 12819226795) (lf 531476438915268630) (lf 3244363)) (node (lf 10404368998033204142098) (lf 549471593488007194) (lf 53332488618016) (lf 85772107743256)) (node (lf 88521357631641) (lf 565315) (lf 7315742821) (lf 15033794656))) (node (node (node (lf 79791760533807327459983364) (lf 126457259802696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121824421) (lf 14832738445) (lf 3326217)) (node (lf 12013723795) (lf 106114751783085) (lf 1008925627905638600) (lf 3309923)) (node (lf 51129237069845) (lf 139100906021021) (lf 15504007331) (lf 138548666662936)) (node (lf 8265006124671624773776) (lf 125908377215173) (lf 7449927727) (lf 125356405981236))) (node (node (node (lf 86321394720901) (lf 15436775526) (lf 86321394720901) (lf 86321394720901)) (lf 102816082649251) (lf 6510223377) (lf 3244315)) (node (lf 10256524826167014998022) (lf 12148170899) (lf 68725987057741) (lf 1409031)) (node (lf 990895282651873420) (lf 35738356244511) (lf 1062977070778040484) (lf 125354795368476)) (node (lf 55528894275619) (lf 8486466157489704943750) (lf 1007715) (lf 2080950))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482895930) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773132748219717271556) (lf 44535120437257) (lf 679987)) (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 103915728511147) (lf 1008921229322191048) (lf 3178789)) (node (lf 118208171548823) (lf 12550824083) (lf 12839492372788972978204) (lf 1491079)) (node (lf 4228112411) (lf 140200686117051) (lf 61029808365607) (lf 98967321215016))) (node (node (node (lf 1409392645) (lf 123158187999296) (lf 1409392645) (lf 1409392645)) (lf 125905692565637) (lf 745549) (lf 68727664902236)) (node (lf 1433735) (lf 4228259887) (lf 121510330785989) (lf 3326271)) (node (lf 88520954929289) (lf 855784546461073558) (lf 53332690034775) (lf 14362001415)) (node (lf 53328528793625) (lf 4362584112) (lf 128108608659657) (lf 12081004596))) (node (node (node (lf 1237127) (lf 15302418532) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 6241755205) (lf 3187075)) (node (lf 11879587985) (lf 8781505959783715651750) (lf 118211594469526) (lf 3244369)) (node (lf 102814874558611) (lf 855787295844221098) (lf 123709555343520) (lf 102264782405656)) (node (lf 123708011454623) (lf 1630403) (lf 8389501005) (lf 12215287860))) (node (node (node (lf 92919001325701) (lf 14362001487) (lf 92919001325701) (lf 92919001325701)) (lf 128104447385737) (lf 778319) (lf 3211535)) (node (lf 29138736029715) (lf 106114751733905) (lf 6241869907) (lf 3309935)) (node (lf 414348759850450956) (lf 139101174472877) (lf 59930162274341) (lf 12215091228)) (node (lf 6644080675) (lf 125908377182341) (lf 139654017433774) (lf 1491011)))) (node (node (node (node (lf 1597573) (lf 123157785346106) (lf 1597573) (lf 1597573)) (lf 125905424130211) (lf 43985364631560) (lf 1728691)) (node (node (lf 253969) (lf 126458870415456) (lf 253969) (lf 253969)) (lf 130303739125901) (lf 6107619411) (lf 3227943)) (node (lf 118209782210711) (lf 3557179428) (lf 121510733455517) (lf 12886007872)) (node (lf 10805829787) (lf 140200686117039) (lf 531481387455791142) (lf 11274838056))) (node (node (node (lf 11074084997) (lf 17047224384) (lf 11074084997) (lf 11074084997)) (lf 8412526040113757855876) (lf 876611) (lf 8389492828)) (node (lf 3288473613) (lf 4228243495) (lf 118761551708356) (lf 3227973)) (node (lf 972865490711134344) (lf 104465886920854) (lf 1843297) (lf 15301640199)) (node (lf 35736342732817) (lf 869299194305052832) (lf 128108541542600) (lf 1409091))) (node (node (node (lf 22541666164741) (lf 2080835) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 14832771277) (lf 3285391)) (node (lf 1204243) (lf 4362477615) (lf 123709622509769) (lf 3277149)) (node (lf 120409073868947) (lf 855786745484361882) (lf 7181475939) (lf 109961363914776)) (node (lf 106113677893777) (lf 55530505183301) (lf 130307497500845) (lf 13087703092))) (node (node (node (lf 110511187435657) (lf 16912449615) (lf 110511187435657) (lf 110511187435657)) (lf 1044928033423917192) (lf 1958095) (lf 3178773)) (node (lf 29138736029701) (lf 3959857203) (lf 14832853147) (lf 3219847)) (node (lf 103914386186381) (lf 139100905971869) (lf 59380406452260) (lf 13087506460)) (node (lf 11476983971) (lf 1630279) (lf 7382859856) (lf 1695926)))) (node (node (node (node (lf 1597587) (lf 17047175226) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 119310502109321) (lf 7986798679)) (node (node (lf 385055) (lf 138553766936676) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 14698586323) (lf 3195179)) (node (lf 18143619768341) (lf 3557064724) (lf 123709890928797) (lf 1597575)) (node (lf 12819095707) (lf 140200551866551) (lf 131407143526599) (lf 13892911144))) (node (node (node (lf 13221798021) (lf 1597519) (lf 13221798021) (lf 13221798021)) (lf 10847144907794593103878) (lf 1794253) (lf 139104060407996)) (node (lf 5436088337) (lf 12819243183) (lf 531476438915366982) (lf 3342663)) (node (lf 118757994471560) (lf 549473243359494186) (lf 53332622934096) (lf 16912539772)) (node (lf 53330676293657) (lf 106115624206496) (lf 7315742819) (lf 1695916))) (node (node (node (lf 40134926016521) (lf 117661166649416) (lf 40134926016521) (lf 40134926016521)) (lf 22542538801160) (lf 15906480325) (lf 3178761)) (node (lf 1812127763) (lf 4362477585) (lf 123709622493337) (lf 3318163)) (node (lf 981886983952621714) (lf 103916399665309) (lf 106993846205060452603936802) (lf 123155503644696)) (node (lf 123705863905425) (lf 11953940561512599404548) (lf 1957999) (lf 14228553780))) (node (node (node (lf 7379382255801213173892) (lf 14363033686) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 96218878664867) (lf 6510223437) (lf 3227927)) (node (lf 17044108140563) (lf 12282405043) (lf 68725987057755) (lf 10470088732)) (node (lf 990879889489084556) (lf 9298023808193998979228) (lf 130307766132933) (lf 14228357148)) (node (lf 1351717) (lf 127008023060679) (lf 1007735) (lf 15302312036)))) (node (node (node (node (lf 872488965) (lf 12885549120) (lf 872488965) (lf 872488965)) (lf 125906229469349) (lf 8560262138234951729288) (lf 8255266875)) (node (node (lf 1187975) (lf 17047715964) (lf 1187975) (lf 1187975)) (lf 8707709976289488437388) (lf 14698569875) (lf 3162431)) (node (lf 17593863946260) (lf 103366241173668) (lf 121510330736797) (lf 1105999)) (node (lf 18144022470681) (lf 140200551833759) (lf 1071984270166999238) (lf 125355600674856))) (node (node (node (lf 188423) (lf 14362894422) (lf 188423) (lf 188423)) (lf 100617059377319) (lf 5436448837) (lf 2089150)) (node (lf 14026940557) (lf 16040452267) (lf 118761685926086) (lf 3260747)) (node (lf 10404369013426501148690) (lf 4501284809600976371738) (lf 123709890961617) (lf 92369177608216)) (node (lf 106113677910173) (lf 581699) (lf 8389501035) (lf 15302230116))) (node (node (node (lf 79791760605864921497911300) (lf 138551887888456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 92919941079177) (lf 15906480269) (lf 3195149)) (node (lf 12013756563) (lf 106114751783081) (lf 1008925627905540248) (lf 3342691)) (node (lf 51129505521685) (lf 106115557138605) (lf 1035953273856082082) (lf 17046896664)) (node (lf 8265006124671624741008) (lf 117111478853765) (lf 13503516619794991923246) (lf 138550545711156))) (node (node (node (lf 95117487743109) (lf 16913170556) (lf 95117487743109) (lf 95117487743109)) (lf 95669055742114) (lf 101553310987325458780586000) (lf 3277083)) (node (lf 10256777031044682629126) (lf 12550856883) (lf 53332555702301) (lf 1409159)) (node (lf 990895282853224588) (lf 1432179320012783646) (lf 1044961022799544484) (lf 126454307012636)) (node (lf 29139809902597) (lf 1646665) (lf 1007699) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2450c3dd0955 0x14f2451c4f90a4e 0x2a227fc47709fe 0x1a72452c1d10382) (w 0x18a234ec6650dda 0xd8c31948a78c3a 0x22ae28a86309153 0x10cc32586eb0d79)) (q (w 0x147421d48ad800e 0x126c26348af8a1a 0x22ce177830e9163 0x1c325c64d0c95) (w 0x192437786668c9b 0x157a45ac007013a 0x127c30848b783da 0x22ee0d883a89173))) (q (q (w 0xc4245ec1b70751 0x80418748bf85de 0x71c0ed80a89183 0x231628085389187) (w 0x195604e86550cd9 0x20414f466d8d6e 0x232627a8626918f 0x17c33286ed0cad)) (q (w 0x75c05448cb813a 0x233e0fb8272919b 0x18fa468c4990959 0x16ec31448d3871a) (w 0x235e24a84be91ab 0xeb246cc4950981 0x16a42d048db8356 0x126430848dd8ab2)))) (q (q (q (w 0x238617e831a91bf 0x12b2471c4950985 0xde431f48e58a2a 0x23a6290863491cf) (w 0x12b2457c8af0c69 0x156c30848eb8a2e 0xcb40cc811091db 0x1bbc35d48ef8652)) (q (w 0x23c604e84330cce 0x1842479c5dd0bb2 0xd8c31a48f583da 0x200c385801a91ef) (w 0x23e624c80e29007 0x23ee39288650151 0x1efa41dc83b0035 0x173431c48fd842e))) (q (q (w 0x1a5e377869691ff 0x18ca480c4d90265 0x1bbc33d49038b9a 0x24161fb85a28cf7) (w 0x12ba483c4f50c6d 0xd9c31949098c16 0x125c256490b8b9a 0x243e1c3863e921b)) (q (w 0xc62488c2fb0631 0xb7c0544913841a 0xb7c11f8270922b 0x8ec180832c922f) (w 0x246e0c980a89233 0xc04193491d856e 0xe24197491f8476 0x2a2491c23f1243))))) (q (q (q (q (w 0x15342b64385870a 0x249e1ee857e924b 0x190a494c3030655 0x1874315459d8b3a) (w 0x24b624c84ae9257 0x224a497c3f70985 0xdb418c49318c7e 0x24d6121826e9267)) (q (w 0x24de22b84550c61 0x15fa49cc39f0655 0x844499493b8ab2 0x1e841fb879a927b) (w 0x15f249fc6130c2a 0x84418f49418b9a 0x25162ac857a9287 0x2a24a3c2bd0151))) (q (q (w 0xe440544949847e 0x22bc3c0494b871e 0x14841b48634915f 0x253e1bc832a929b) (w 0xc9a4a8c60b0959 0x255611f89538726 0x18d24abc3970655 0x2a24acc52106ba)) (q (w 0x64c4a3495b85b6 0xe124a3c349069a 0xe5419543858706 0x148424a84ac92bb) (w 0x258613d834c92bf 0x258e13482b90c85 0x24c60e281931261 0xd1a4b2c21f0639)))) (q (q (q (w 0xd541a449678726 0x1aee35d843292d3 0x18e24b5c14711f1 0xf742bd496d8b76) (w 0x259e13c896692df 0x25c60a183950691 0x18aa4b9c9670152 0x16ec14d49758c02)) (q (w 0x25e613d834692ef 0x25ee0e581cd104d 0x179c16282bf068d 0xff42d583f892fb) (w 0x2606377864892ff 0x24ba4c1c54d0ad5 0x1ae4219492f8212 0xae405446478c8e))) (q (q (w 0xfdc46b46b9818e 0x261e24b84aa930b 0xea24c4c1f7061d 0x414054498b833a) (w 0x263e24d84be931b 0x264611083e70afd 0x15fa4c9c4950c21 0x26562ac83dd0b4e)) (q (w 0x19ba4cbc4970961 0x1c07986450dda 0x266606380a88cdf 0x18a24cdc22104dd) (w 0x1b94352499d8b86 0x267e04e837f0cd6 0x26860ea82e7076d 0x8ae115800d045d)))))) (q (q (q (q (q (w 0x8be17f83810691 0x18a24cbc50d132d 0x9aa4d1c56b0bfa 0x169c2d149a58b52) (w 0xcb24d3c55907ee 0x11e420749a98212 0x7160e288cc9357 0x15fc22b803107d1)) (q (w 0x2644110826f0afa 0x23362fe856a87d3 0xf842bf462d8c5a 0x26be02c8120935b) (w 0xa0a4d8c19502ad 0xa7a141c2bb03de 0x193c35f49b38116 0x1602327c6cf0866))) (q (q (w 0x8ec19446bf87c6 0x26d609382688d9f 0xcaa4dbc5a90af9 0x184c44e49b98212) (w 0x26f602c81249377 0xde419449bf835a 0x270e16983ac9383 0x130a4d8c0db1361)) (q (w 0x6ac1d449c58212 0x272635e8432938f 0x14f24e5c10d0659 0x11642c049cd88f2) (w 0x2746112831e939f 0xca24e9c1b10759 0xad414049d58486 0x275e045829c856b)))) (q (q (q (w 0xc62333c6670139 0x1a7404e49d986be 0x170c2b442d985b2 0xb9416e80a88d3b) (w 0x27761f8858e93b7 0x16024efc1cf0709 0x11e420849e18b76 0x154c2aa88ac93c7)) (q (w 0x279e039841e93cb 0x18ba4f4c1f704d1 0x13d44e649eb8b86 0x27be076812493db) (w 0x12c24f8c36b0f89 0x143c21d49f393da 0xde419849f58a3e 0x27e617b87fc93ef))) (q (q (w 0x27d6428887513e9 0x26724fdc9c3105d 0x27e418e49fd8c3a 0xcac160891a93f3) (w 0x11ec207491b865a 0x145c26a84b288f7 0x280628684f293ff 0x1f12501c36d0f89)) (q (w 0x281e3c18a0586e2 0x96a504c0ed0621 0xd5418f4a0b8402 0x1b0c2194a0d85f2) (w 0x283e280862a8d87 0x125426f4a118c3a 0x1484509c4b10966 0x285e16989d2942b))))) (q (q (q (q (w 0x196a50cc55d0c21 0x3d425d465b8dd6 0x1abe37586ae9437 0x28763768645000d) (w 0x287e04081c902fd 0x28862478527096d 0xa52511c27b03e9 0x1302512c20b04f6)) (q (w 0xe5c31f4a2781ea 0x28ae4ba83109453 0xc42516c70b0151 0x1ac4cd4a2f8bf6) (w 0x28c6121832e9337 0x1682519c975061d 0x17d251ac2410bc2 0x42409a4a3788f2))) (q (q (w 0xe741cf80a89473 0x28f619282689477 0x28fe260860f0659 0x1d22520c2e71229) (w 0xe240544a4391a6 0x4144a443898716 0x24ea4a4c32b0652 0x16ec2c1493b8436)) (q (w 0x40e08184c0948b 0x5d21f6c3c507d9 0x18543f94a478102 0x292e27783489493) (w 0x1f8a526c5bb0c4d 0x1b943354a4f9256 0x191e32386aa8cd7 0x1b961c388750709)))) (q (q (q (w 0x10ea344c6ef0d11 0x1a0a38bc7170e42 0x12da390c6650dda 0x272200c5370802) (w 0x175c32147218e42 0xd6417f897294a3 0x294e27a892a92e7 0x12439d838d065d)) (q (w 0x8043ac4a55808e 0x20245164a578e7e 0x1cec43a8388945b 0x1241934a59871a) (w 0x28b405482ff008e 0x296e31f8816864f 0x1d7a52ec1090989 0x117414d4a5f8c7e))) (q (q (w 0x43c195429b88b6 0x298649587fe88bb 0x4f4003864b0cf9 0x298e0a383488c97) (w 0xcc2532c2e30151 0x1bb4343459d8b3a 0x191600382090c8a 0x15aa533c8bf0ffd)) (q (w 0x17843214a698c0a 0x29b62ad81f494d7 0x163248ec0c71239 0x1bac36d4a6f8bae) (w 0x1af621985570d7a 0x1a538c06304d1 0x7fc32646498c92 0x19d2539c2f305e2))))))) (q (q (q (q (q (q (w 0x2724c0c0071302 0xfdc4f3466b8cd6 0x29d62a6858c93cf 0xfea53bc2bf04fd) (w 0xf1c1fc43fb878e 0xff61e383fc87f3 0x22da2afc3cb0abd 0x11bc2f348b78796)) (q (w 0x178e23785e28bcf 0x12821f5c3c507d5 0x12412744a18792 0x179623785e4849f) (w 0x932125c0490495 0x11c089424d8092 0x44602381108227 0x122a243c46b090d))) (q (q (w 0x11ac244448b88d6 0x1de022807688d7 0x1e203ac04500e9 0xbec49e4079808a) (w 0x1ae623786b88913 0x3fa49ec3970c85 0x118c23f40ff807e 0xfce02183f288ff)) (q (w 0x16a1fac04307e9 0xf402e405b807a 0x17e01e805e80bb 0xf5a1e9c3bd07a5) (w 0x119c29543d7877a 0x14b6233852c8a57 0xf522efc4690bbd 0xf0c2ab43d5877a)))) (q (q (q (w 0x124e1e084928aaf 0x8d207ec03f01f9 0x10411b42358082 0x255617f8954846f) (w 0x25fa4b3c2ff12cd 0x125c500497f878e 0x29e617f832a9403 0x232a53dc39f0c7d)) (q (w 0x11bc4be48cb807a 0x27961e189e492fb 0xfa2457c76f115d 0x194c00343e9801e) (w 0x1e32880068ca7 0x272328c6690139 0x1b04219409d8cca 0x124e36584928867))) (q (q (w 0x155a332c6df0aad 0x1b742ab46698db6 0x1a5637686948aaf 0x27234fc6ed0d3d) (w 0x1bbc32f409d8dda 0x1ab637786ac8cbf 0x1aea324c6ef0c91 0x1bac35a46bb8dde)) (q (w 0x19c637586708d6b 0x1a2a33bc6eb0ced 0x1bac347468b8dd6 0x19a637586688d1f) (w 0x10ca003c6d7000d 0x1aa432e44338dae 0x198e35486628cbb 0x1a02339c6a90ce5))))) (q (q (q (q (w 0x1aa434946818d52 0x1a9e35486a68d27 0x6a329c6a90ca5 0xf1400d43cb8796) (w 0x10d621a801a878b 0x6a1e4c3c90035 0xf1c00d43bb8776 0x10e621c801a878f)) (q (w 0x6a354c7130035 0x20cc00d46c1906e 0x1b5e3d8801a8d97 0x6a36dc7910035) (w 0x211c00d46dd90a2 0x1bae3b7801a8dbf 0x6a376c83f0035 0x206c00d46ef8f9e))) (q (q (w 0x1dbe3f4801a8e27 0x6a3a6c74d0035 0x210c00d4791909a 0x5e00b843a8037) (w 0x10ea007c00f0875 0xefc1f940198032 0xfd61df83f487e7 0xfd21f9c46507e5)) (q (w 0x11b41fd43f588ca 0xfe623683f887f7 0xeea1fec46d07f9 0x12c1e343bb8e2a) (w 0x10ee01d86a8878f 0x25fa354c71f0d81 0x1c6c365446d88da 0x1b2e37f86d68d83)))) (q (q (q (w 0x1b7236bc6fb0db5 0x1cc436f46db8e76 0x1b7e37b86ea8dbb 0x20ea375c7290dd9) (w 0x1c0c37746ed8e4a 0x1bde38787128ddf 0x1d32389c7070edd 0x1cdc3c846f38de6)) (q (w 0x6e396801a8e4b 0x1bda396c775115d 0x3c410827b002e 0x1724104474d9042) (w 0x287432686871392 0x1e461e284b08edf 0x1bb23d8c60f060a 0x53c21c47cf802e))) (q (q (w 0x1d84100877c829f 0x206e30784b08fd3 0x4dc09684cd0225 0x140c30c89c88227) (w 0x20ce317862909f6 0xe1405481430695 0x20de1a882dd05ca 0xd1a41dc0630199)) (q (w 0xd2a41fc2ff072e 0x1932421c143072a 0xe2423c2f105e6 0x10e2147c28f051a) (w 0xd3a426c307060a 0xa7a428c2ff072e 0x174e1f380370ba6 0x2a403682e304d1)))))) (q (q (q (q (q (w 0xcb419481050726 0x22be17f820b0476 0xc9e17182db064d 0x25fe1dd86a91169) (w 0x23c2463c359118d 0x22d253ec2cf0b7e 0x29fe42088690e56 0x2922540c88d03fa)) (q (w 0x1e3c45a4a8391b2 0x6c40b14a858f2a 0x19b41fa4a878a02 0x18fc3f0466d88ca) (w 0x1f3e00c87ce9513 0x1b7a545c0591355 0x200a546c019002e 0x17d2547c019002e))) (q (q (w 0x182c25f4a918b76 0x5c00c86ca9527 0x1c34d8274952b 0x127400c83c88d37) (w 0x1314260804b0936 0x2a6623b88f0952f 0xe9a4a1c2fb1285 0xde452d4a9b85a6)) (q (w 0x1bda54ec3a714b7 0x2a7e00c8017001e 0x6400b800f0ddd 0x2a560078a949543) (w 0x96a551c63f0f89 0x6d40924aa580b2 0x16ec318405580aa 0x2a3e0078a8e954f)))) (q (q (q (w 0xfca554c54d0b1d 0x10221f9c6510d6a 0xb041254aab87de 0x3c00b8712955b) (w 0x1dea3f7c7ef0032 0x2a82557c1b70356 0xf409047d58faa 0x3c5464aa1807e)) (q (w 0x20864108a9e951b 0x2a7e11880f50661 0xee41d9838b13b5 0x2ac60ab81768717) (w 0x2ace1bc863f1101 0x1f3a528c37914a1 0xb142f347cf801e 0xf6c2d3857a956b))) (q (q (w 0x16f42a7856a87b7 0x6400b86d68af7 0x17144e44ab7801e 0x2aee11183209573) (w 0x18223cbc797156d 0x3fa55bc3c10786 0xdec1d34abd9302 0xdf41d44abf8596)) (q (w 0xac42f94ac1834a 0xb3402c847904b2 0x118c233853a9587 0xf241e58610958b) (w 0xeae16983aa958f 0x2b261b6836f0ec5 0x2b2e23184690be5 0x48a566c2f70635))))) (q (q (q (q (w 0x95a567c03f007a 0x8944464ad180b2 0x8c12c4ad38f7a 0x62408f4ad584aa) (w 0x15aa56cc1a715af 0xb4c3d641fb83f6 0x2b760db83ac95b7 0x21943e74adf85a6)) (q (w 0x219610088b28f9f 0x1c92570c8d30fe1 0x21c400c800f002e 0xbdc1c6832890e3) (w 0x2b9637085de95c7 0x9622edc5db0be1 0x78c12c4ae7846e 0x21c01c4ae984b6))) (q (q (w 0x2bb60fb832095d7 0x1942577c55b0b01 0xe341d94af18366 0x2bd624d861095e7) (w 0x23c257bc8d30f11 0x2be643588450e5e 0x1ed437e87af11e1 0x15642d3857c95f7)) (q (w 0x7ee2a881fa95fb 0x2bfe23184690bdd 0x2c0623184670a6d 0x1412581c5c70c4d) (w 0x79c304464f8c9e 0x2c1e02c840c960b 0x2c2616881b30759 0x2c2e395884111e1)))) (q (q (q (w 0x199c586c1f90c91 0x39c0778b0c961f 0x2c2445f830f0cce 0x2c461778abf1582) (w 0x23c24ecc22513b1 0x91c2d04b138566 0x1a5c3334b158aba 0x1bd43b688f08d2f)) (q (w 0x27242a8864c962f 0x176e16685da9633 0x2c6e17e82fb0e25 0x163a58ecacd0ecd) (w 0x153c2b44b1f8c06 0xea40c183389643 0x21a4585418386fa 0x127c17e86109617))) (q (q (w 0x2c961c483b29647 0x17c423e847711e5 0xb4c46d48f38bea 0x2c9e17b831c91b7) (w 0x235a594c36b063d 0x24242bf4b2b89ae 0x3e445a4b2d87ba 0xc0c1e24b2f81f6)) (q (w 0x4244714b318602 0x123c24888ac9667 0x2cde17b832c966b 0xca419582491319) (w 0x3ac092498d8712 0x14242a1404f809e 0x135c30788ea9673 0x2cf645189c89677)))))))) (q (q (q (q (q (q (q (w 0x2c3a513ca27023d 0x85c5064b0f83fe 0x9fe0f7827e967f 0x25e2531c30714c5) (w 0x8141894979860a 0x9fe15d827e9683 0xaee16082c30c79 0x1fea5a1c1a90751)) (q (w 0x2a3a5a2c7e30c3a 0x125c5474b478a3a 0x2d2e30784ac9693 0x168a5a3c50d168d) (w 0x20245474b4d8ab2 0x18c41b685d4951f 0x6b408f4b4f8c6a 0x18d44048b4696a3))) (q (q (w 0x2d4e1f8880c968f 0x17925aac44311e1 0x2d5e31f863b058a 0x2d660e782e70771) (w 0xe240df89150761 0x179248acb59164a 0x2c9631d863f073a 0x17ca5acc45b0c69)) (q (w 0x194c3584b5b88f2 0x29be537863c96bb 0x2a625afc0ed137d 0xf7c2574a9988fa) (w 0x2d8e28684ac96c3 0x2d9625780310265 0x103a5b3c6030b15 0x12542554b69809a)))) (q (q (q (w 0x2db61e8884696d7 0x24ca55cc5bd1571 0x11e429d4b6f842e 0x2dce4ed83b096e3) (w 0x2bce579838d037e 0x2dd618082470661 0x2dde10982271005 0x267a5bcc3cd0ad1)) (q (w 0xac3374b7b8a52 0x2dfe2fe862696fb 0x103a5c0c4f50c55 0x34407e4b8387e2) (w 0x2e1e2ee85f2970b 0x23125bbcb770f55 0x29cc1884b89835a 0x18643144a73862e))) (q (q (w 0xb3c53e88f11717 0x2e2e2df8b8a971b 0x9525c7c3dd0965 0x2e4e1698b918402) (w 0x106a5cac2010add 0x170c2b54b978192 0x2e6e2e089c89733 0x2dca5bfcb7f0ad1)) (q (w 0x2dce0e781bf0712 0xc42534ca69061d 0x1944324884701ce 0x3bc4234b9d8cce) (w 0x2e8618b830f173f 0x15a25d1c4f50959 0x149c4784ba58bfa 0x6740964ba78a52))))) (q (q (q (q (w 0xb440dc83ac9753 0x2eb62e1856e9757 0x18a422584f71391 0x186c3154baf8c56) (w 0x18ba5d9c4f71763 0x18043144bb589ee 0x2ee61bc83a6976f 0x1aea5ddcba30c55)) (q (w 0x14aa5dec4f709fa 0xfc425e46d38da6 0xb5c2e38a7c977f 0x2f060f1830e94fb) (w 0xf5a5d2cba50c51 0x6fc0544bc3804a 0x3a43244bc5839e 0x79c1028bc78622))) (q (q (w 0x17b42b4856f0c0a 0x2f2e0fe864c9793 0x2e41e68bc90ccd 0xc3c302856c9793) (w 0x68452d83a8979b 0x1c2440088071792 0x3a4078864c94b7 0x154630285510622)) (q (w 0x2f1a5e4c0e90621 0x2f1e0fe8205108e 0x2e9252dc2cf14b5 0x158c302830f0aca) (w 0x177a2b1c5fd0c52 0x296c1d385f10566 0x203c28a84d70966 0x1b8c2a7854d08f2)))) (q (q (q (w 0x1c242a8830f0aca 0x202c07687471002 0x158c40a86050622 0x2d264048b4894b7) (w 0x203c0d884771679 0x20345a484ad0a2a 0x108c21083d907ee 0x201426c85ab00e6)) (q (w 0x202c3a3878b14b6 0xc4418780ed0402 0x1c2440088070aa2 0x1534409854f0c0a) (w 0x108e2388563102a 0x17bc2fa82a90bbd 0x154418786e30aca 0x153c30287091002))) (q (q (w 0x2302211c4230a9a 0x42451f45518c0a 0x20343f184d10486 0x125440545638c2a) (w 0xbb44ea87e28dc7 0x28b4150865094b7 0x41403681a1035e 0xde419682690752)) (q (w 0xbb4384880714b6 0x27da52dc7e30486 0x6ac08f83a901ea 0x1f8c1218a5b0e8e) (w 0x200418882ed108e 0x19c40149f78e12 0xca413481010602 0x7dc3f18243065e)))))) (q (q (q (q (q (w 0x1e2c1bc87470592 0xb3c3334a5b9026 0x296c1d481a1035e 0x27dc07480ed0c92) (w 0x201c4098a9d0592 0x7f40fb87091002 0x27de100878b040a 0x296e15482a50b19)) (q (w 0x194432688471791 0xea40d081af14b6 0x17a42b44a9d8c26 0x59c274813e967b) (w 0x23c0d780af02c2 0x59c27489c8811f 0x1ec0d085d902c2 0x2cf41e7808f0cce))) (q (q (w 0x19f434882350b1a 0x211c00386490cc2 0x7f4100831105e6 0x2d4a057ca5b040a) (w 0x8d4407858f1656 0x68454e818d16e2 0x1c2440088070cce 0x202c10281fd0402)) (q (w 0x4fe211861314b6 0x203437184cd095d 0x104420783cd07e2 0x1a4409f80b90166) (w 0x3b400386490e8e 0x200440380af01d2 0x8140fe84230e12 0x1942003c80b0c26)))) (q (q (q (w 0xacc11a80af8d1e 0x20341f8858b0b1e 0x1d1c26b87e31666 0xe9c0d081ab035e) (w 0x184c3848807075a 0x202c00389d3101e 0x7f44fb858507f6 0x2014211870b0402)) (q (w 0x14544ba8814800f 0x4fe26b84b309ea 0x3b41e6880b0e8e 0x203c18783170ada) (w 0x586003842313a6 0x14e405c818d0ca1 0x2722330c2a70a7a 0xea433084f90af6))) (q (q (w 0x201c09f880f0362 0x202c3a387091002 0x3c41e683cf0c9a 0x15b417882f301da) (w 0x1c24400830f062e 0x58400388050846 0x15ac22483d2800f 0x3c450e86ab0ada)) (q (w 0xc3c18b82f105e6 0xffc21187091002 0x644099413f800e 0x41409a4161826e) (w 0x4940598b9c8d23 0xa9c0d880ed15b2 0x267c0c6853a8dc7 0x9a4118858d0bd6))))) (q (q (q (q (w 0x184c384880705ae 0xeb416483a9054e 0x1b8c3a380730362 0x201c0d883a9075a) (w 0x1c21187091002 0x1e2c10281fd03ee 0xeb22f5c13f0402 0x27de0d786e385ae)) (q (w 0x1c2c11f81c5026d 0x7143484ad99012 0x2b6413482db064e 0x202438583790fc6) (w 0xe9a193c07309aa 0x62408e4691953a 0x1964047805f173a 0x211c52d86490cfa))) (q (q (w 0x6ac18883ad05e6 0x1a44193874701da 0x201c30985eb101e 0xffc21187091002) (w 0x8140fe81f7000e 0x4fc3d582010f16 0x3d4026811c811f 0x1f8c121833104da)) (q (w 0x1c2d581f705da 0xeb4164837901da 0x23c40981ab0752 0xc4409f82010f16) (w 0x24d43f1411d81da 0x16ac08e874700e6 0x8043c5808f1026 0x202c003813f03ee)))) (q (q (q (w 0x17841c7863c800f 0x4762808a32811f 0x4fe50e86ab07a5 0x1002193c3cd0965) (w 0x16ec48344018a4e 0xd9c5a3880a8847 0x1e3d580070ffe 0x2e6a2f5cbb7061d)) (q (w 0x19f631484fb0a06 0x180417889750c9a 0xc5c18780e901e2 0x25d4423867c8d23) (w 0x13ec5d8467d8c02 0x17242e089c909f7 0xc44074864d1066 0x1a440fe82050cfa))) (q (q (w 0x20044038007102a 0x3b451540078e12 0x14044f5467d8a02 0x42426684c48e17) (w 0x204e08089009013 0x2a4480c105065d 0x241e17382df0712 0x2c62519c0ed145d)) (q (w 0x17043144a9d8a9e 0x39c1894ad98c32 0x2b1a58cc20105e6 0x5c00787170612) (w 0x11c45843098032 0x22c621c86eb078e 0x273a488c2151221 0xb040fa445f88be))))))) (q (q (q (q (q (q (w 0x63c4cc42c1857a 0x1dd63ba8a8c9333 0x168a4b4c2f912d1 0x1564110820f078e) (w 0x272e18189ca939f 0x9ba15bc2b714c9 0xf1a061c26b0186 0x91c1964a658602)) (q (w 0x13244724a8d8602 0x3bc02881249657 0x2cf626c84b29667 0x22d25a3c1950221) (w 0xe9419b81e50546 0x170c4c148b58372 0x2d4e1c083b09693 0x9c25cdc8d30f05))) (q (q (w 0x2f125d8c0450092 0x1bda163c3af058e 0x2b325e7c3010606 0x874190436186c2) (w 0x2f4e53b864297a3 0x9ca489c2fb1225 0xe225eac06b0442 0x2ec4194827100e2)) (q (w 0x36e06d8b469763 0x2d1e03583e10839 0x12c258fcb1f0975 0x2f664c88bd78c16) (w 0x9ca367c3010d9d 0xb8c0318bdb8432 0x9ac017827097bb 0x8fc1ce832897bf)))) (q (q (q (w 0x9ac06182e897c3 0x2f8e06d885085d3 0xcb25f2c2fd0639 0xfaa5f3c0470092) (w 0x115625784ad08aa 0x3a5f4c4f50c5d 0xf9c5ec851f0a1e 0x190c19284c697b3)) (q (w 0x2fb6280862e97d7 0x2fbe106821d0791 0x12645f7860f0639 0x1de41b287ba97e3) (w 0x2fd6181811097e7 0x2fde0238049065d 0x9a25fcc5e50c79 0xdb43194bfb8062))) (q (q (w 0xcb40cc832897fb 0xf3c1e888ac97ff 0x300e56c8bae9803 0x5f2602c54d13b9) (w 0x131a603c359028e 0x2452604c49d021a 0xe4c1944c0b86d2 0x9ba1c9c2ff047e)) (q (w 0x2a203bc0c300ee 0xfe21c4c38908ba 0x2f9c47743f98096 0xe26306838888bb) (w 0xc8e3078323098d 0x2d32477c3cd0811 0x16ac5d84b4d8b52 0x1bba5d8c60d0486))))) (q (q (q (q (w 0x266a606c3010606 0x2ec4482499b8b5a 0xe22482c2430b56 0x24142d182e705be) (w 0xb9e2d5824307ee 0x29c21c4c5bb16f1 0xbfc19449058432 0x2d325d8c38114e3)) (q (w 0x2d9c25d4c0f8486 0x11840b6815296cf 0xa141468349019a 0x2c01b802f0516) (w 0x5c36d428580fe 0x15b2145c8750032 0x62146c3d1040a 0x18ba608c5090a26))) (q (q (w 0x3c45864c138b76 0x1022586c311061e 0xf742574c1588f2 0x1d60628074982f) (w 0xa2a60cc21d0639 0x1942145c875001e 0xe9c1d6837b0372 0x21c0a386da9837)) (q (w 0x30761ac817f02f2 0xff21fdc04b07f5 0x12c23643fd8096 0x1ede3db8a9488db) (w 0xf6a336c0430cd9 0x16b45ea43db8ab2 0x2d1e2d68b46952b 0x1ec2482c2e31209)))) (q (q (q (w 0xbbc50447b1860e 0x307e1668b8697ab 0x24ba4e7c5a9139d 0x266c1f4492f89a6) (w 0x246e5f3891a87d3 0x2c5a4cdc6f91509 0xf0459a4a858ee6 0x2bce1b28af2962f)) (q (w 0x2d9a09fc3bd027d 0x10ec4bf4b358c2e 0x25fe01f8b2e8877 0x2a62597c467174d) (w 0xd945b94a9988c6 0x2dce2338b7a96cf 0x174a5bdc3bd1801 0x2b1433045d3806a))) (q (q (w 0x100624784008cc3 0x2e32479cacb11e5 0x12545954b8d85ae 0x22be00988ae9657) (w 0x17922e9c3e50ba5 0x1b40964ba78146 0x308628686309803 0x308e1ee84d91211)) (q (w 0x52c2794c2592de 0x30a60a5817c984f 0x288a615c3590691 0x288e182855d0416) (w 0x30b610882230e49 0x150a390c7210375 0x197435b4c2f89a2 0x7fc0fc864c9863)))))) (q (q (q (q (q (w 0x7d415e83a09867 0x300a15ecbff0652 0x2e7e18b830f173e 0x18ba61ac4f711e1) (w 0x30e62e48c3789fa 0x30ee335867901fd 0x40a3b7c2010edd 0x52c1a44103893a)) (q (w 0x30fe043829e987b 0x206a594c2251651 0xf9c40d4c41806a 0x31161c383469887) (w 0x311e324868d046d 0x15bc0fd82cd07a2 0x16455282571306 0x52c42689609893))) (q (q (w 0xdc447f496186b2 0x313607888469897 0x313e286851d0fdd 0x11ea628c2f90635) (w 0x17dc314447b80ae 0x2d665ac863298a7 0x31561ec851f0955 0x6262bc35912f1)) (q (w 0x173c00c4c598a3e 0x31762e8801898b7 0x4c00689610031 0x3186045801898bf) (w 0x344b08359144a 0x25846304c638026 0x5ea630c013001a 0x344b0835918b2)))) (q (q (q (w 0xb4c3ce4c598026 0x84c2e786be98cb 0x319e16987868d7f 0x31a61098c5b0539) (w 0xde4635ca9b105d 0xeac3f24c6d8f4a 0xde463683970f12 0x247463189df033a)) (q (w 0xd641dc49df8026 0x31ae63587a498c7 0x1e24636ca9b0fc9 0x31be1bc8c6b072e) (w 0x318e63789db18c5 0x318a230c51f08c1 0x277c62c81970026 0xadc5124c6398c2))) (q (q (w 0x277c62c819718c6 0xade63083590026 0x4c51282e312b5 0xd6415b897892b7) (w 0x277e11e8a22856f 0x1fea62cc51f02fd 0x2e12631c89f107e 0x148c00c49819302)) (q (w 0x18dc009800d12c2 0xd6413d8c6306b2 0x31c61bc897898df 0x318e1ac827b18c5) (w 0x318a0bdc45b02f5 0x4c4b08c6f18ba 0xde46364c5d801a 0x2862636c34718c7))))) (q (q (q (q (w 0x542508c6f860a 0x4c0068961056e 0x2f141c1897898e7 0x5fa1c1c3590026) (w 0x20dc1c180190536 0x4c006896106b2 0x169214dcc6104f6 0x20fc63983f712fa)) (q (w 0x9ec182855d048e 0x25f458a438386b2 0x318463483830b66 0x277c009800d12c2) (w 0xc1413d8359107e 0x31b44ef87890707 0xd6413d829b0706 0x20fc3d2429b860a))) (q (q (w 0xc140fa82c1049a 0x7dc5a4424d84f6 0x9363cf87a1049a 0xb061ac8c6312f1) (w 0x289414a81ed0499 0xb043c441ed84f6 0xa740a1817a849b 0x2474126820b12b6)) (q (w 0x31a41608c5703da 0x344b0827b18c2 0x317c62e83590026 0xa540f482c6801b) (w 0xd646308013106e 0x73c1dc417b84f6 0x31142f1817b070a 0x9ec182800d106e)))) (q (q (q (w 0x5ea006c3590026 0x20fc2f18c6b0702 0x9ec006884312b6 0xd64638835918c2) (w 0x17ba0bdc29b001b 0xe4c05441ed88f2 0x18ec43a424d97fe 0x85c190429b88de)) (q (w 0xb1e10c8c3e8583 0xfaa1c1c109098d 0x12b42bc8037082a 0x6e432a43858962) (w 0x15e61648bb888df 0x9622f1c2251419 0x40419648378466 0x21d60d689ee9087))) (q (q (w 0x8a44adc4990791 0xdc431c4961842a 0x2be057823692fb 0xeba512cc4d062d) (w 0x79434d4b158396 0xaac34d4bb981de 0x171c281862e8557 0x30fe1b58acc978b)) (q (w 0x30da622c0350531 0x13dc53e4c378b8e 0x31361f884b694fb 0x60c31584e91719) (w 0x194a62bc339074e 0xcd262ec0e701de 0x6e43714c5f83ca 0x2d605a85f298c3))))))))) (q (q (q (q (q (q (q (q (w 0x3052474c37111d1 0xd6c3194c6387e2 0x31ae1ad863898d3 0xfdc636c4cb11ad) (w 0x31ce17f832c98e3 0x1484286851d0ee9 0x147c287887098eb 0x1eea63bc87f0f02)) (q (w 0x31ee4428c798b9a 0x27ba63ec5f71339 0x80418949ef8356 0x1e2a640c5fb18ff) (w 0x25b42b44c83917e 0x273c1f48076990b 0x321e2d480778ab2 0xa2a4d2c9cf1349))) (q (q (w 0x2b1a644cb590a22 0x292c00b800f0e2e 0xf942594c8b8536 0x323e1008b98991b) (w 0x5d40bf84ef02ad 0x3226644863489df 0x2a2452c29b1149 0xa6c4b940a98536)) (q (w 0x251e14d894692e7 0x712461c29b1185 0xa6c48d41c58536 0x252614d89489237) (w 0x28ea4a5c29b1295 0xa6c48e4a3b8536 0x6614d8018923b 0x22ba54bc29b152d)))) (q (q (q (w 0xa6c4ed48af8536 0x5e14d801693b7 0x2632007c29b001d 0xa6c1c5498d8536) (w 0x2bce14d8af28717 0x24525b3c29b16cd 0xa6c5ec49158536 0xc2614d830897b3)) (q (w 0x241a605c29b1815 0xa6c4cc49078536 0xade14d82b69333 0x316a608c29b1821) (w 0xa6c5204c5b8536 0xb9e14d82e69483 0x5ea006c29b0019 0xa6c126417b8536))) (q (q (w 0xa6e33083a8849b 0x2dc2648c5bb0af9 0x13942964c93831a 0x129c2c04c958a7a) (w 0x3b44de4c978c16 0x1baa64cc85d0efe 0x17dc5dd4c9b8032 0x327e28e8820993b)) (q (w 0x1ddc481c3711205 0x28ea650c87f0f72 0x12c31f863b174e 0x328e4ce887a974f) (w 0x3242652c0db0691 0xa9c5ce4c9183ee 0x32a66498b9c994f 0x48a655c3030dd9))))) (q (q (q (q (w 0x324c1d44cad8312 0x18d428887ce995f 0x32ce1b88cb196b2 0x32d643c851b0eed) (w 0xe2a65bc5fb1181 0x234c3fa438b96ce 0x11c02584c296cf 0x222c4c289ba8987)) (q (w 0x2a2a4c2c8810c2a 0x48c07a84c507de 0x222c4c2886100b2 0x20bc44981b70c2a) (w 0x222c2658880930b 0x6245ce4cb98c2a 0x2c241d482cb03f2 0x48c59983ad061e))) (q (q (w 0x261465c886100b2 0x1ce42fd8893036e 0x26164178873109e 0x32e630a8b2b1115) (w 0x132465c8c9d113d 0x261430a888b092a 0x25ba4c2c7a51102 0x15842d3855918f6)) (q (w 0x32ee46088849973 0x184c30a88871972 0x125460b4cb98bf6 0x31c465c4cbd8996) (w 0x1484076877e997f 0x32f444a84ad1902 0x12542658613197e 0x132c25f4cb99972)))) (q (q (q (w 0x24fc636879a997f 0x1eca49fccb90c2a 0x18e447f85bb146e 0x2f5450a876a98db) (w 0xc0c3ff86f707ce 0x125430882ff0602 0x185456f88250fca 0x1dea65cc559022a)) (q (w 0x6c1f389ef142a 0x125430883010606 0x21643fa888300b2 0x18542ac8cb9104e) (w 0xdc44b649ef822a 0x1dac624852112db 0x320456d80ed01ce 0x8043868819154a))) (q (q (w 0x27bc56f8829103a 0x31945524c49927e 0x223441388590402 0x27be49f89ef1892) (w 0x184c4158adf111d 0x13d425849ef93de 0x1b5c1f389f29893 0x156430883010606)) (q (w 0x12543c486130f42 0x266a4f9c6150f36 0xb3c073818d03fa 0xc441d4830f18c2) (w 0x2dc40db85fb075a 0x27cc3cf81b71666 0x1e343ce8793036e 0x25ba49fc93f13de)))))) (q (q (q (q (q (w 0x17dc2d3855911aa 0x27be17f86109337 0xc0c36083e70961 0x1b024f9c7eb0602) (w 0x2d8403a4cb98032 0x132c1fb841f0832 0x1d624a83dd0b4e 0x39c6198b8b1391)) (q (w 0x22fc18784fd09ee 0x12544f787ff1256 0x20ac41287e50ab2 0x207c40c870d105a) (w 0x185430985fb15be 0xc3c0fc8a7e8833 0x39c0c18b09157e 0x27bc407831101de))) (q (q (w 0x1fd44418559092a 0x17ec20c8827111e 0x1854309893f0bee 0x33061ef84b28833) (w 0x2244661c99d1119 0x106449f85f715be 0x20b46478828998b 0x24fc2fc8419198a)) (q (w 0x13f427b8b8c8833 0x1e2c1d681830c56 0x17dc2fd855913de 0x6dc37c878f0f2a) (w 0x1e2430987a10f1a 0x331630a879b092a 0x2e7e5cf8bcb1805 0x1e74662899d0f3d)))) (q (q (q (w 0x17dc49f84190f46 0x24fe1188b928833 0x208c20c8adf0f31 0x106620c88790832) (w 0x18fc5c9c3791535 0x2ba4c2c985198b 0x331e12c8041055e 0x1dac28b83270819)) (q (w 0x207402c89af01da 0x13041f783f701ea 0x20ac24a84c911ae 0xc9e30a88250c26) (w 0x208a4abc2ff12ad 0xc9e20c8985064e 0x32724c2cc7d1109 0x2cac3d18cc9892a))) (q (q (w 0x106430a879b0992 0xc9e1938799064e 0x160a20cc51f1919 0x23fa646c3e30b9e) (w 0x14341454ccb8a42 0x333e31a8b59199b 0x16443a894d0f05 0x224c4dd8c7110c2)) (q (w 0x323a43ac6151116 0x13d45094c8f8bf2 0x1b6c668c92b07ce 0xbfc1818301102e) (w 0x22642ac80750c22 0x4544dd87fd191e 0x227c30a888b092a 0x19b243ac32710ea))))) (q (q (q (q (w 0x15602a89bd034e 0xf5c27a84490c4d 0x15407784b1137b 0xfd41e686b30d5a) (w 0x11e45618a8b0822 0x16430a86130bee 0x21d643a888099a7 0xf9c66acc770961)) (q (w 0x184418183010e4a 0x226c4448559092a 0x184c0ac894d0ff6 0x265c3ba4cd78c2a) (w 0x25bc18985cb01da 0x15644ca85a703ee 0x289a66cc3dd0bf6 0x125426580ed035a))) (q (q (w 0x184c66c88870efe 0x32f44414a278c2a 0x215a513c615144e 0x1d8a66cc77916be) (w 0x18c42e6831101da 0x27bc4024cdb8bf6 0x3b44df8bd50fd6 0x326266ec5590eea)) (q (w 0x143466e877f035a 0x336424a8cdb0a3a 0x18c264cc6150c26 0x289c64c4cd98b96) (w 0x1e02513c32716ce 0x17ec66b8a271412 0x3202513c875064e 0x1de44428c9981da)))) (q (q (q (w 0xc9c4a68c710c2a 0x336e46987f899af 0x335e193861319ae 0x216a66eccb70ef9) (w 0x33740768c81137e 0x26fe193894d19ae 0x1dec44680ed18fd 0xc9c2fd894d137e)) (q (w 0x15b41e68cd4937f 0x185444484950bf2 0x31fe0ac88970402 0x31fc64080ed0f01) (w 0x21d451389bf112e 0x2b0c02a8a8a937f 0x201424a89ee80ab 0x15645f805510ae))) (q (q (w 0x1acc25986ad1379 0x2a2c20883f5079a 0x215c26f805908f2 0x2012359c1150bee) (w 0x18444f789f314a6 0x3bc359849519a6 0x158430a861300aa 0x1fac24a8cd280ab)) (q (w 0x15644cd80551492 0x327202ac9bf0ac2 0x1254669885d0996 0x18543098055110e) (w 0xf1202ac9bf0ac2 0x1c5c359c0170032 0x6a4dec3e707c6 0xc0c180880f19a2))))))) (q (q (q (q (q (q (w 0x125403a861113de 0x223c44187f50ab2 0x1854309811500aa 0x31c44424055937e) (w 0x216a03acc8f0c2a 0x221424a807519a6 0x26fc02a8615191e 0x1d4647889480eb)) (q (w 0x330c02a89bf0c26 0x15602a89bf0bee 0x11442bf802f0839 0xf243e783e107b6) (w 0x169c2ac849b093a 0x1d64d3804907ee 0x21d402a8ae1064d 0x11461e2857e80ab))) (q (q (w 0x5c00780190035 0x3c00b8c9a8f9f 0x26fe4698a4890eb 0x12ba4f9c51919b1) (w 0xc0436d8a2787ce 0x125426486110606 0x222c4dd85590ffa 0x2b0e02a88810c2a)) (q (w 0x150c59c85130611 0xe341c3838f1186 0x125426484c30c7e 0xe3452487f10613) (w 0x154561830b0c7e 0x74c2a444c3864e 0x3b42598783089a 0x222c264828b1902)))) (q (q (q (w 0x11c420745498c2a 0xfdc43080590a82 0x13242a4898f07de 0x152630a888b1376) (w 0x152428b8c990f05 0x15419388991102 0x152631f84c38986 0x230c2a184c90fe1)) (q (w 0xe341c78a490e0e 0xc9c02a84c30a92 0x5c1e388d68a93 0x144c2648c11001e) (w 0x29243f885091187 0x130c2a4863f071a 0xc9a02ac32700aa 0x15602a87a515ee))) (q (q (w 0x2992193c3f50811 0x152630884c38606 0x185444584951322 0x1ff412185a9169a) (w 0x29964dd855900aa 0x2202561c49d0c21 0x3b45034a6594ca 0x3332503c5fb0622)) (q (w 0x27b431a4ae18a3a 0x26ec6388861140e 0x20bc0db86151116 0x315257bc89f1126) (w 0x2bda62ac4950996 0x299444c85f7133a 0x24543c14a659102 0x2ec440b8a0717aa))))) (q (q (q (q (w 0x1ff402a8a650486 0x2262503c73b1376 0x281c44f8c87133a 0xb9c4e581150bee) (w 0x90c30a888b0e76 0x1ff453280551376 0x64405d81de940f 0x22ca0c8c17902fa)) (q (w 0x143c00b4a6583ee 0x2a25d8c51f15ef 0x172c43a4c7f847e 0x15641ee896f132e) (w 0x323e1e689969903 0x16ec2e8856910ea 0x22143dd83710c72 0x3b43bc85211902))) (q (q (w 0x1542fc85ab145e 0x320630a8613110e 0x321264cc5bb0ad1 0x284c3bc8371079a) (w 0xc4427a80ed0f76 0x215c5a689cd110a 0x90c0db8c8107f2 0x292444188871112)) (q (w 0x15408a85f90bf6 0x31da640c6150c26 0x130c5a64c8598ea 0xbfc1984c9b8486) (w 0x111c2044cc3872e 0x26f46428a12999b 0x326c5178af501da 0x16a42ac89a71322)))) (q (q (q (w 0x2bd602a8243022a 0x254451780ed1909 0x132c1fb85ab0b46 0x15a2668c0550486) (w 0x2dc429d885b0bda 0x27344654cd38bf2 0x14b407f84e50246 0x63433586d50cf2)) (q (w 0x2b3c30a82d719a6 0x14b615381b7158a 0x45450986d5879a 0x1dc2465c05504a2) (w 0x13d4290853d08f2 0x32a2465c1b71196 0x225c42f82d703fa 0xa9c0db8ac51096))) (q (q (w 0xea41878acf1196 0xeb407780ed01ce 0x17ec57a8cd10622 0x14b41d448cb836e) (w 0x14b61b888ff079a 0x39c3d48a130ece 0xeb427a80ef01da 0x31c43f589cd0622)) (q (w 0x17ec0db88cb0ff6 0x232e02a8251022a 0x152257ac51d0f9d 0x16a42ac8b4d17b2) (w 0x25b43de45498486 0xf342a4888d0ad2 0x3b43bd8521142a 0x1fd44488c710622)))))) (q (q (q (q (q (w 0x4542fc85fb1196 0x1dfa2a4c49500aa 0xc4407688cb92be 0x25b630985fb0996) (w 0x1f043bf852d1425 0x3bc07680e709ea 0x217451789cd075a 0x226c44781b712da)) (q (w 0x94408a8c810a92 0x1842296c61300aa 0x16a42ac89911936 0x11e435b83268a93) (w 0x7f41e6881d0ca6 0x257c18784b10996 0x3b4073876b0a42 0x20642fd831101de))) (q (q (w 0x152441488270e1a 0x18544128495105a 0x154309882b0fca 0xfe45a6452d8a5a) (w 0x2674442477f9336 0x90c3bfc77f0f83 0x185402a85f71492 0x12542a4496d8a5a)) (q (w 0x12c2640c055142b 0xea431584f50daa 0xc441d680ef01ce 0x17dc2fd81b71902) (w 0x154638849504a2 0x26742a4888c8dab 0x125429685f70daa 0x2e3236ac05512da)))) (q (q (q (w 0xeb427e84f7195e 0x266c3f5896d939a 0x1fb40db899d0fee 0x1b543fa87050fce) (w 0x217236ac52d0bee 0x267444a8cbd12da 0x21b442487330bee 0x6dc30a8613110e)) (q (w 0x14b430986d5111e 0x1cce2eb893c8dab 0x12542a48c7d1051 0x1b5441588250fca) (w 0x15430986150a5a 0x14b44df8a068a5b 0x168c5ef84c28dab 0x14b2424c60d0486))) (q (q (w 0x1d9a42eca0711a6 0x21743fd894d1412 0x2cc242ec52d0bf6 0x13d4134881b0062) (w 0x2904187862b03ee 0xcbc1948047021e 0x17dc2fd8243071a 0x3244314410f80aa)) (q (w 0x21b62fb85fb061e 0x1fda4a6c5a90ab2 0x43c4a6896d933a 0x281c02a85f710ba) (w 0x221a087c6d50a5a 0x14b236ac6130c2a 0x43c3098a0719b6 0x32c45198776821f))))) (q (q (q (q (w 0x3b43bb8371021e 0x43c2fd87b90622 0x217608787f08a5b 0x328a0f6c5d703d9) (w 0x2da41364887934e 0x1ee41d6821b0592 0x16a45a683ef08f2 0x3bc0738b9f10f6)) (q (w 0x1c8c4438855145e 0x21fc43b88631072 0x90c2968823036e 0x185408780550bee) (w 0x184c087887d10ba 0x281c469810f10f2 0x2cac087c10f0fe2 0x14b644086151116))) (q (q (w 0x1eea42ec5d10f75 0xc44076877906e2 0x17ec59585150c6a 0x21da443c615021e) (w 0x2a4c2d14a078c2a 0x133e26785ab07ee 0x4e43dc837102f1 0x32d43bb833903a2)) (q (w 0x23ec405831101da 0x43c29785f70bf6 0xe7c1cb839d110e 0x221e296863f06f2) (w 0x18542fb877f1111 0x3b447587808eff 0x17ec18884950992 0x132424a8c9d021e)))) (q (q (q (w 0x154121810f0efe 0x11b42d0477f910e 0x31f443d45a18b4a 0x28262f683ac91d7) (w 0xf3420684090236 0x314c0fb85bb0b06 0x17ec42a8311061e 0x2d341f780550b52)) (q (w 0x21fc47580550486 0x90c0878a07099e 0x221c3bf882300aa 0x1c4c06e8610899f) (w 0x25b43bfc4951322 0x17dc11e85950b36 0x292426488d71506 0x1dc00a877e8b2b))) (q (q (w 0x16544b685a90ab2 0x2a0c3fd88d707ee 0x17dc5248b2b0992 0x133c08a810f00aa) (w 0x26ea03bc4cf0fe2 0x1dc30987f9164a 0x272c1738c8680ef 0x267444f44cf8486)) (q (w 0x222c26788990a5a 0x17dc39d87fd1376 0x185403b8055022a 0x26fc185830880ab) (w 0x1fc403b8055021e 0x15603b805511a6 0xfa203bc0670265 0x2474096410f8b52)))))))) (q (q (q (q (q (q (q (w 0x90c197832d1092 0x31f43fd430980ce 0x2d6a296c7f707d3 0x72409b459585a6) (w 0x221e0d488b48eff 0x4da037c06f0efd 0xacc61a477f80c2 0x23ae24b89bc916b)) (q (w 0x1f6110807d0071 0x25265f38a3b1291 0x16024dfc5fb061d 0x7402e4a078b9a) (w 0x13445d384c4945f 0x14842594a338212 0x2c962f085a09527 0x90c4a480a90c1a))) (q (q (w 0x2e7e1fd84c496d3 0x22ac3188c2115e9 0x5c00c86dc974f 0x7240544bdf801e) (w 0x30d616783a69843 0x257a629c0170de5 0x86c4a04c81899a 0x32461bc83a89283)) (q (w 0x1d12654c0bd02ed 0x70c0544caf91a6 0x89c2c04cb183aa 0x241c1384cbd87ce) (w 0x90c4834cd18486 0x3356082893899a7 0x236266bc66d081d 0x130c19648d98212)))) (q (q (q (w 0x4240984cdb969a 0x185444587fd19bb 0x220266fc0550ebe 0x1d7c66f8ce1899a) (w 0x337e30a888b00aa 0xc26121830919b5 0x27ee66f819d13f5 0x248665882491241)) (q (w 0x222c0848cdf13f6 0x1543af873b0c2a 0x8643e249fb8ffa 0xc0436d806704d2) (w 0x28c44e5832d123a 0x337c4fd87a50486 0x1d7c39d888b0212 0x27ee30a80550ffa))) (q (q (w 0x1cf464e895f0eb9 0x12543ab82d313a6 0x1d4c02a86150eaa 0x32743ae4cdb80aa) (w 0x1d5424a8cdb1656 0x1d243a980550c2a 0x24fc1944cdb80aa 0x22cc3a3839705fe)) (q (w 0x1543a2874913f6 0x274c3bc493f94ae 0x295e30a83dd1526 0x14843dd837118d9) (w 0x220c52b89d30ef2 0x2d6a52bc2d30c2a 0x266c42b8a9b14a2 0x220c1698a571112))))) (q (q (q (q (w 0x185443b861513f6 0x257c50b87669337 0x1fea528c8d90fea 0x236424a8a51193a) (w 0x91c03a4a5199b6 0x26aa03ac92f134e 0x4bc159804d0cda 0x6a40dc8a9b16b6)) (q (w 0x215416983ad033a 0x42430a861300ea 0x266c52888790fe2 0x2364411407599b6) (w 0x1d4497c8250fca 0x2ba03accdb0c2a 0x2ba466340af8082 0x4bc0268a9b1596))) (q (q (w 0x270c0ce81a90372 0x266e084861305a6 0x1d430a85fb1975 0x2946460887a934f) (w 0x23043fb4a578bf6 0x266c65b888c9527 0x1d466d85fb1526 0x32dc414499b934e)) (q (w 0x203203ac0751336 0x185463c499b9452 0x17ec65d80751156 0x269e30a88770c2a) (w 0x30bc28c800f152d 0x131424d804b038a 0x14643f7449b8982 0x4240e28c2f0a16)))) (q (q (q (w 0x18ec2f0849b008e 0x1d466d89fb134e 0x21d42e785808937 0xc0c45849a7937a) (w 0x125c51386110602 0x7dc3dd8559134e 0x261430a8a49137e 0x222430a88770c2a)) (q (w 0x2e4c2ce48b18c2a 0x42426084c50c1e 0x13ca2cec9fb1162 0x2cec0a880191822) (w 0x1c4c35f8c6f0c22 0x12545418a27020e 0x1fc43d485590206 0x126c03a88b10b3a))) (q (q (w 0x125452b407599b6 0x14b445881090982 0x24bc66d849b00ea 0x25f203ac61519b6) (w 0x31ec3bc81038a42 0x21dc16989d30f76 0x185441288830ac2 0x41e30a85fb1976)) (q (w 0x2a6c31588b50b29 0x6a40dc85bf0b8e 0x215c24dc9c30c52 0x1d42fb887709b2) (w 0x219c39380550eaa 0x41c4448883107a 0x21da083c615104a 0x1543aa810709ae)))))) (q (q (q (q (q (w 0x1cf2083c0750c2a 0x23fc169837113a6 0x2bf42c084e10952 0xc3c0fb87410b9a) (w 0x1d402a85fb0eae 0x19b420444e18ab2 0x16542c082b3079a 0x215463085cd08f2)) (q (w 0x2a6c0c288790f72 0x7dc30a86131386 0x133426985fb061e 0x1564083807509c2) (w 0x15449f875889c3 0x1334528452d84a2 0x1d4296c5fb0a5a 0x1fc2270c4e1020e))) (q (q (w 0x3184478459d899a 0x18ac2df85c709ee 0x1d1c0c18abf0c52 0x17dc2fd849513de) (w 0x1d2c3a88559020e 0x1d743a980550de2 0x22c627080550eae 0x16545c581a91625)) (q (w 0x13f44e18a9b18c2 0x126c42a48b589ee 0x21fc43188390e46 0x133426985f710f2) (w 0x138408380751162 0x126c2ce87448937 0x14b4083807500aa 0x208224dc10700ea)))) (q (q (q (w 0x13863b585110a46 0x1d24296c4cd1045 0x41c03a80550936 0x134466287488937) (w 0x15403a81070936 0x64629407593f6 0x234c03a4107801e 0x242c3d4449b93f6)) (q (w 0x17ec24d8a9300ea 0xf9c5c084b08b3b 0x184418183010de6 0x18543aa85f7092a) (w 0x1d4c2ac80550e8a 0x1d742fb899d0eb2 0x24be02a859d1163 0x4c249fc4cd11b1))) (q (q (w 0x276a4bec109099a 0x72c58a8179028a 0x14043bc8bf3134e 0xc3c31581f709ea) (w 0xe344978bf70f76 0x267444285591106 0x17dc2fd807513f6 0x21dc30a859d1112)) (q (w 0xc44f041458c2a 0x1ee409682270c52 0x328c2fb887f0dda 0x1834181897d10fe) (w 0x4241958b751242 0x17dc1c68bf7028a 0x24bc2ce807513f6 0x29242668cc88063))))) (q (q (q (q (w 0x24bc01887fb0fe2 0x142c3f740318b3a 0x1fc459c88c2828b 0x1d1426881d90a86) (w 0x1d401880551492 0x30c402d40318936 0x1d6204841107ea 0x265c24dc51d020d)) (q (w 0xa3403a83cd0962 0x1d3c3ac847918c2 0x17e424a8c710a92 0x1d5c30a87550c26) (w 0x1d4c02a80310e7e 0x34c443407580aa 0xe9c1d4830f051a 0x290a2cec3110672))) (q (q (w 0x1d64fd805500ea 0x1bac5b489050f75 0x2fdc3678101020a 0x1e6c12189fb1462) (w 0xc223a7c6150062 0xba402589cf0202 0x15642d48b4d1282 0x299449a48878486)) (q (w 0x215a461c0730b56 0x221c44288c30b3a 0xde41cb839d101a 0x20f4441879b0e9e) (w 0x17ec412872710ce 0x27ec30a85f90bee 0x1e622cec0750062 0x42451885f9927e)))) (q (q (q (w 0x215e03a859d0062 0x167403a80310bf1 0x90c0878c9a9107 0x2d941e3410f8c1a) (w 0x221e08484cd1012 0x1eac51689051005 0x10ec03382689243 0xa415181e50592)) (q (w 0xe9c63080d303ee 0xce445988bf066e 0x17dc2fd89210306 0x28ec48287bc8bf7) (w 0x90c4fd801b0012 0xe5c1cf83790bf6 0x208c12189fb073a 0xcb43078301110e))) (q (q (w 0x220c12185fb9396 0x1d42ce810910ae 0x1fba03ac9fb11a6 0x279c210844d131e) (w 0x134c1fb80730b56 0x6c45d189cc8843 0x133424a895f0ece 0x1543a28a490fe2)) (q (w 0x1d1421087eb0fea 0x2924018878900aa 0xd9c3d4442180ea 0x18fc1c88a410772) (w 0x10843f2808f1962 0x1d1401887890e0e 0x1d603a89fb00aa 0x15430a874f0ea9))))))) (q (q (q (q (q (q (w 0xfe45a687c0811f 0x23c1cb880d1186 0x1543aa89fb0bee 0x1e6c12180751112) (w 0x1cfa210c6150062 0x108401880550bf2 0x17e64ce87588b3b 0x1d3e03a80551161)) (q (w 0x1d3c08485fb1461 0x17ee2ce82430842 0x42426785f90eb9 0x17ec1c6832f17ee) (w 0x1542fb859d0486 0x1086210807513f6 0xc43c4894d0ff5 0xfa2267c42100ea))) (q (q (w 0x1fda03ac42100ea 0x1d62108075099e 0x134426084950f31 0x15439f879b0212) (w 0x108603a80310c2a 0x12b424b885d10e9 0x1d5426b85151156 0x21dc03a861500aa)) (q (w 0x267444444cf8c2a 0xfe45a68885099e 0x23c1cb85631186 0x1d5421082430bee) (w 0x27ec03a861500aa 0x23c50a8752811f 0x1d4a267c0550842 0x15403a808f1656)))) (q (q (q (w 0x158c4ce875c8ac7 0x1542fb84cf0eb2 0x4242688a3e899f 0x1084121808f099e) (w 0x514617408f80ea 0x21b43fd414593e6 0x16a451a81c5028a 0x1e2403a87070ab2)) (q (w 0x292402a87450062 0xfa2018c08f13f6 0x1d4268849511ca 0x1fdc52480550e8a) (w 0x23c3f8808f0062 0x202460b83fa8063 0x1d6c36a84cd092a 0x184c01887f900aa))) (q (q (w 0x274c465889a80eb 0x133403a889518fa 0x1d6c36a82d310fa 0xc430987a100aa) (w 0x1d630980311056 0x20241fd80730265 0x1d443e8109099a 0x1b5402a875b0ff2)) (q (w 0x26ec46986130062 0x1d601886130ff2 0x1fe403a8a33111d 0xc436a89bb0eb6) (w 0x246a018c0550c26 0x9244a940558392 0x23e164829480eb 0x51617f810112d5))))) (q (q (q (q (w 0x1520e2c497184d 0x2f9c4b940558252 0xbc03c424985fe 0xfa60508193025a) (w 0x108623c82cf19ad 0x3222267c8bf1005 0x287c1244563940a 0x167644089f50f8a)) (q (w 0x227c40b88b51255 0x213c43987a510c2 0xd643e245f98e72 0x16762b185f90b3a) (w 0x3c00c80170795 0x147425186110e2e 0x285c3c144a38a1a 0x16762ce87a50bf3))) (q (q (w 0xfca2fdca25061d 0x36418843f388ca 0x220206ccb8501fa 0x23fa2cec59d09b2) (w 0xbcc5e446d586b6 0x1d6e61985fa8e9f 0x1e860d081af0ca1 0x19ba2cec59d1125)) (q (w 0xc4418781ff03f2 0x20ba3e0c6070922 0x241436d459d8b3a 0x19c21086c08ff3) (w 0x6740dc812d009a 0x2a341bc83a70752 0x42426989cb1462 0x10861218585096a)))) (q (q (q (w 0xc3c1d382ed1381 0x24d413881f70592 0x20ae12180730b56 0x108451881a91921) (w 0x288c3fc44218212 0xbfc0a2824d0f8a 0x9d23fcc73b0486 0xcf42a7837b0d2e)) (q (w 0x187434bc6090672 0x12e44748529113e 0x1f1424880d101a6 0x22fc01481fd0cde) (w 0x1fe440b82ef1166 0x222c5a6889918c2 0x21cc21084dd07f2 0x4544158739109e))) (q (q (w 0x1f840ac859d0486 0x215e00388108ff3 0x28c42bd812b13d1 0xb3c1648379165e) (w 0xea427f8b7118c2 0x218444c81b1075a 0x1ce442787831116 0x108441583f9169a)) (q (w 0x241437744218486 0x1fe421087e09057 0x108641788930b3a 0xbdc2cec9f10635) (w 0xc7242ec4210ff3 0x22ec3c143e987d2 0x42419583791126 0x21b642e842105ee)))))) (q (q (q (q (q (w 0x2b3243acc910655 0x18645aa487d9406 0x14f429482d10596 0x23141d6862b0c5e) (w 0x228c43e889f0a02 0x6c4439884f0e72 0x10843d2888b0f06 0x20bc449886d10ba)) (q (w 0x157460c83ca90bb 0x21b455a85a090db 0x2cdc19481090202 0xbdc5f3885d0486) (w 0x173457744218842 0x51c52380a890bb 0x10c25e487d8022 0xfc43b84883807e))) (q (q (w 0x14a40c48bbe910f 0x1364328888b10c2 0x220416882cb099a 0x1d3c3ad83ad0752) (w 0x22742b187830362 0x1ce442788730f4a 0x1c82447c4210fc2 0x223c44948958162)) (q (w 0xacc2c8488f905e 0x19ac1658233074e 0x11ec29480d90cf2 0x21841f884b70976) (w 0x222c44087c109b2 0x1ce44278873113a 0x564210811519c2 0xa6a44dc7e10f4a)))) (q (q (q (w 0x14044e9874f0eb6 0x1e9444f87830362 0x226c3f08739109e 0xa6e4178893111e) (w 0x2dca447caad166d 0x274c46283a90596 0x16743c181b11422 0xfc423d8a03113e)) (q (w 0x136418d888b10c2 0xa6c17b8881099a 0x1e9441788930e72 0xcba14dc421113a) (w 0x30822cecbf718fe 0x724096489b837a 0xf243c848ab80da 0x22c625c880c8f23))) (q (q (w 0x255453c83950151 0x6f405443959156 0x22d603388ab025a 0x230e324868d0469) (w 0x1672462c23f04d1 0x4b40ce81bd1922 0xb8c05448cb9156 0x2396105826905b6)) (q (w 0x19bc490c1e30b1d 0x34425d492f93ca 0xb4497893f8922 0x103c45988bf087e) (w 0xe540268817081a 0x1ce408a81591196 0xfc439d8873109e 0x3c42948980872b))))) (q (q (q (q (w 0x155418884b70976 0x8c42c786050c06 0x1d3c1d48379065e 0x4541ca87830362) (w 0xfc4510884f0e72 0x11243238bc2872b 0x30542ec85611706 0xb242d7847911e6)) (q (w 0x213c39c826904de 0x227443083f110e6 0x180c2c782311312 0x12ec59a85290c0e) (w 0x288407a812b097a 0x220426c886107e2 0x13644308395113a 0x3384445889d1102))) (q (q (w 0x20bc44984210536 0x191e10b87c48843 0x10843f082f7063a 0x4245cf429b8536) (w 0x183c26189c48843 0x23ce16886509197 0xe24a6cc750eed 0x112409f495387be)) (q (w 0x4c4060891a92bf 0x25f6084896b8266 0x25f409980690985 0x10860848421098a) (w 0x1282261c74f0eb5 0x62425c44a189e2 0x1d6e2868c9e898b 0x107a4c0c1010265)))) (q (q (q (w 0x261603983dd0b5a 0x90c2d489cf1269 0x183c59884ae9313 0x4c445580671236) (w 0x8ec472498f8266 0xaf41a081f4934f 0xd0611d86cf0ab6 0x8345f783c5095d)) (q (w 0x4cc18e8c19008e 0x87c4ad84549377 0x19c022831d041a 0x26044dd445580e6) (w 0x2baa22ac2f708aa 0x26fe1f089bb844e 0x205c495885d113d 0x179a006c00d0426))) (q (q (w 0x84c0fa85a504ee 0x21762ac8301048e 0x2c3a4e0c73b12e5 0x299413449c5957e) (w 0x1cec4b982db102e 0x16242f94973847e 0x19ac15080a893c3 0x4bc33c81bd0392)) (w 0x12ec29480f501b2 0x4540ac87c1096e 0x21cc39d884f0536 0x6cc8930e72)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,837725059920863261),(6,628943061641092607230935801948),(7,14631403653),(11,14631403667),(12,14631403683),(13,1008895386771816544),(24,974901),(39,184665178854596613),(42,8006711184589094887577),(45,9740061028098951421956),(46,9740205143287027277828),(47,9740205152083120300036),(55,972888030967963793),(58,8523238035801391882390),(59,972870438513459333),(60,900812294115631236),(62,69218235057809072816455813),(71,6936754987919821865009),(78,14351918195407746891782),(84,95668115996806),(87,30830486299435568262791184),(90,60476360892425),(97,1044928033423917201),(108,23203836437457586326676827143447175921907521626128),(109,117658147291287),(126,1252017190694215698),(127,1252047977422446610),(129,1139540462392418461),(131,119860458881048),(135,1040457420286353577),(136,963857191877664914),(137,64382015229984645896618120),(142,563003283292323869),(159,22972247214591635689095172),(162,7859155249146438557843),(167,8080516166485946712196),(176,118757927362696),(189,102815948365981),(193,549474892626935839),(200,554663635604325655115828756631),(226,990912328840470685),(246,131398888071241),(253,59380406231075),(277,1026919682631073957),(279,869298094726373530),(282,1324083581899038754),(283,1324114368627269666),(292,842273747243344016),(293,1035923583082487970),(294,56524034377048545159151750),(295,1035927981531652258),(319,11544125607),(321,12483649703),(322,2431064375634437656085536154981390103377748101),(325,17047437516),(326,454917443333562373),(327,8744639491584524615813),(333,76775054664260659010805878),(341,262463237929007686424283103236),(346,102266461061291),(347,959369536578281629),(349,17114194087),(350,5152291646260583634121076054982819),(352,103366241132713),(355,71333560125763489614766213),(364,193137990749621263749699731462),(371,69823399088026170202333318),(372,70124781871093701105991844),(388,574474002143932229797817794694),(401,968382783818195111),(403,12027736550504988745796),(416,5152299073900930026867167908364451),(432,106115154485405),(449,968389381894627481),(450,8597173647378755453093),(452,130305349165154),(453,7121289989798757638278),(457,102816619552937),(458,2832443754989020256973676829265660255528296501),(469,35738288988192),(477,89070240825411),(482,887298196832829572),(483,109412279795844),(484,950348591616016516),(485,1022406185653944452),(489,1459208065542299652),(490,11953940561512800755716),(491,1459221259950268420),(493,1062976521022054601),(500,495233748600561796288919838870),(501,1026932878649892996),(502,1026937276964839556),(505,30830265051100522454581254),(506,179227241136199),(508,14362935495),(509,15436677319),(510,15436792007),(512,35666890761363059643064389),(524,972894631258988677),(528,1035946675980918937),(529,139100838273117),(537,14942340130748496445506),(538,923326993851793540),(540,986377388634980484),(541,3286111874179291240596150509764612),(552,574473397570256385799292502148),(554,7969952807180618244249),(558,7896030720147173081234),(559,1031448573240443021),(560,71334482607099957166186636),(565,114912656949392),(566,128107467563177),(567,1012664271464551554390421651462),(573,436889300727308305),(575,12396644407632368042000),(579,123159329734856),(580,139100369035427),(581,123159329734800),(585,1837518131762454546),(589,9335047916675744858136),(592,963886882651070610),(593,1139532216323973298),(609,14647012061240600272902),(610,4353854987594686259231),(615,6862918458832794853396),(624,1139532214645030940),(631,56826376431345803499552908),(637,8389353501),(639,53331481591837),(661,1576312652513886238),(662,977399329525538880),(676,8523427203480563409065),(680,55531981414441),(683,14905446649199623692322),(687,126459139874978),(689,17047724189),(700,12819243073),(701,7181475876),(714,495449290224181289),(718,7010586999660775391376),(720,8781690634858845773990),(745,76170185836009530773053573),(749,59380808933417),(751,1648378493627318318),(753,125906632220845),(754,16040902830),(755,17047609518),(757,68726724927524),(764,1144000073769164841),(765,14647012061240264728582),(790,563009333827960868),(802,247607956609005874137090015236),(803,139650124816549),(804,14499438098204019703812),(805,1825580282690812405835944039596036),(806,14647012050793696116740),(807,262472305979671133941301526556),(808,14610172612439680614406),(809,15089733908562725355524),(810,15089787958356128956422),(813,3252489),(814,3350793),(815,3219725),(816,119687235224564391571881990),(817,3350797),(818,15053020601789300105250),(819,14462598659850004201478),(820,14647192232167689969698),(821,14794640053176776130566),(822,3763523139640452431888),(823,163418362088262686699541282820),(824,3252501),(825,3350805),(827,3252503),(829,3219739),(830,563003283292266521),(832,3350811),(836,3219749),(837,3252517),(839,3252519),(840,309515538076279680325013184518),(841,3350823),(842,3186987),(843,11145265866102550463273281207178409068663087955974),(845,262463237301818387918158348292),(846,68726255534148),(847,3187007),(851,3350847),(852,89070240825423),(854,3219781),(855,3252549),(857,981896882174345348),(858,3252551),(860,1076457628526428294),(861,14499618272979467206722),(862,2150187987981889633573664434176034),(863,8449626716386507464867),(864,900808995714924616),(865,15053020595190753755202),(869,94568872820868),(871,104465886945443),(873,1765463836863447070),(874,1139536614571597997),(875,756693807639068712),(877,139648849559684),(878,1026909785281298532),(879,729668911339962396),(881,4362338321),(882,869299743993495686),(885,963859390498111574),(886,116559105376388),(887,810737003167514676),(889,729666712316706840),(891,864780198695960640),(901,68726255525917),(905,100066430959748),(907,14631403655),(912,1947304454500553425822304321011718),(914,1134996176338190460),(918,959370085192925212),(921,140200283398255),(934,65893984305373307922112576),(935,3557007379),(941,1139532216055365696),(951,11419197076557505870962197447618467185180402565124),(954,119860458913820),(959,972865490711093381),(968,8117526748223073468548),(971,119860459012136),(976,119686534126683053747314694),(984,8117526761969183408260),(987,14631403692),(992,215426654481622102439601831942),(999,123159933714528),(1002,119860459110452),(1012,8412471988114417819676),(1015,14631403702),(1020,139650259132573),(1025,837758600931737658),(1028,968391031162069145),(1033,7859218299540953260168),(1037,120960574849203),(1040,119860459208768),(1045,445710706420182415197703643188),(1049,14610384315710249123869),(1051,463897153052680200),(1053,62870636635070970534658181),(1055,1148521271623344298),(1057,824256599484997779),(1059,14647012061241271173124),(1060,8560329682332482404521),(1062,986391134744920196),(1064,1148520721598988442),(1067,1026922973514604573),(1070,76775312972724185008021667),(1074,55529297059881),(1078,69823841719803699407241350),(1080,138553096503420),(1082,824256598410534944),(1086,465521978473616115633981989011),(1089,64877494984711),(1091,7379400247656378327068),(1095,69520282108335583481053334),(1098,1947304454500553425822304320954374),(1101,783714856385847430),(1104,8449599696438547857609),(1105,436899197472735261),(1106,1013405584475791494),(1107,8389492795),(1108,139104060186805),(1109,761194658957279377),(1110,2150158270771006118228631549427716),(1111,6899906537418279641241),(1112,64684394069654519379607574),(1113,3959857188),(1114,52594508859882547132285061),(1115,126459139874981),(1116,124259512238227),(1117,53330676531229),(1118,53330676531225),(1119,3959857172),(1120,55528894382121),(1121,163421989308510949497330778116),(1122,6752301060730723270792),(1123,71333523232275341860118673),(1124,121504424476780),(1125,7969961814379738636420),(1126,67627213692964),(1127,1044931881915711525),(1128,120960776315027),(1129,17114341559),(1130,15905824890),(1131,118761685950662),(1132,972895731307700377),(1133,35736879603737),(1134,1071983720276500646),(1135,124259109585043),(1136,12617949331),(1137,972895731307823254),(1138,52292277445516784579969158),(1139,2089023),(1140,139102516519069),(1141,125908377297093),(1142,125908175700131),(1143,108307264643142),(1144,2150158270771006118235229424582662),(1145,980472087565801094244515168262),(1146,115460667646115),(1147,139102986444981),(1148,959364587500781715),(1149,116559910781072),(1150,1026920232185536612),(1151,1139536614571606189),(1152,855784545655709849),(1153,139103590260893),(1154,779215655408902277),(1155,58337423101966889293914246),(1156,124809067012292),(1157,139103590424749),(1158,120960977666261),(1159,17114341563),(1160,125906699329699),(1161,103366241099939),(1162,7121289989798489202822),(1163,8560158545546373832840),(1164,100616656674966),(1165,824256599149428880),(1166,105015240040582),(1167,855784545857069206),(1168,4353895526037841027107),(1169,869295345141883030),(1170,56631627382820),(1171,8560320698775009566884),(1172,104465886789779),(1173,8389361723),(1174,118761551593619),(1175,88307492341413863055173025292430653277407886708883460),(1176,88521357598816),(1177,1139510223473844388),(1178,8560329682331811217544),(1179,16980222149),(1180,1148518522240098454),(1181,8560329707622390669481),(1182,140203705983159),(1183,531472589483319315),(1184,9335097462319832473769),(1185,103366241132707),(1186,1062977070912282820),(1187,56826413405900393277423750),(1188,9408663734191557648528),(1189,1148524020670529670),(1190,139103053250588),(1191,100617260548159),(1192,124809335472341),(1193,7859218289094720290949),(1194,842273747377660054),(1195,140200283398294),(1196,139102516633757),(1197,959382729979379844),(1198,842273747578904726),(1199,32945885226412326380421124),(1200,8449568168490229342342),(1201,77076031551403474180931720),(1202,125906229543081),(1203,846779546565206189),(1204,855786745685713050),(1205,972878136772599958),(1206,125356540403834),(1207,8707908163813708046537),(1208,6936818045462370312349),(1209,5152185178278790679647403157553205),(1210,8389361715),(1211,6936768500368374071405),(1212,855787295844180131),(1213,725165861937872960),(1214,972895729294393497),(1215,1764762774112797123438590556241924),(1216,972878135094829192),(1217,59380540940324),(1218,69218973125754597615673497),(1219,990912329042010308),(1220,8523427186985137225864),(1221,10805059646),(1222,69822587350213885338714246),(1223,534854479023448283396627939462),(1224,8560320698775009304709),(1225,124259244089522),(1226,1040457422299799716),(1227,139102919499972),(1228,797232802361991302),(1229,1148535565005275194),(1230,8389607525),(1231,23576378033472625478598662),(1232,869299193029795985),(1233,68726725320740),(1234,8523427183136846692498),(1235,55314739582016746075259014),(1236,968374537145335961),(1237,53331213467656),(1238,8560320698774203957381),(1239,328785314464317460),(1240,119859250946199),(1241,71334187369106840803901597),(1242,53198971810228306418278551),(1243,8707903660214080315556),(1244,968378385771675801),(1245,8449491586404232265861),(1246,125908712857797),(1247,8449514104402369118341),(1248,9371788263191695564944),(1249,4362412064),(1250,106179065928800743338298495913529268371462),(1251,35738288889881),(1252,14610298737421724516418),(1253,118209782268051),(1254,53332488560672),(1255,8523427179288354660498),(1256,1031427680909017261),(1257,53330676416541),(1258,1040435979809603753),(1259,71334187369105191335133341),(1260,1031430429688086701),(1261,869292046472691846),(1262,4353895526038982172710),(1263,1040434329870999715),(1264,463914746849394727),(1265,53331213451272),(1266,255045572327589054522597621764),(1268,792726454290939941),(1269,8389435484),(1270,121502545027104),(1271,124258908332215),(1274,139652809531549),(1275,4362313745),(1276,17047134372),(1278,8389435451),(1279,1013427027637207197),(1280,139102919499930),(1281,139654956818613),(1283,9335083949869669654692),(1284,59928820064288),(1285,454892702644117512),(1286,102816485318820),(1287,68727664812061),(1288,68725986779165),(1289,8265132254051312369816),(1291,53330676359197),(1292,127007687327907),(1293,680108420758126662),(1294,14351864145614343290884),(1295,8117414164280441512081),(1296,531478088451285062),(1299,1031443076219551877),(1300,17114292407),(1301,68725651185684),(1302,837765198806908986),(1303,9740479889253112872969),(1304,1040435979809530006),(1307,59380138057776),(1308,7969961814378463568008),(1309,1148522920622030982),(1310,57732960187655974944956552),(1312,869292046204256390),(1313,1148518520494489624),(1314,1044961020786016365),(1317,8154447273364238590130),(1318,130300517498972),(1319,102266796220508),(1321,14832083003),(1322,12953510023),(1324,106115691372688),(1325,531481387455619119),(1326,972895730301067417),(1327,12751929368),(1328,864793391425880128),(1329,855787295844049043),(1330,11073445941),(1331,864793387331919892),(1332,59380406329380),(1333,140203236245679),(1334,8449410519962276364451),(1335,9408695226399170773030),(1336,104466155495590),(1337,14647012061240600199174),(1338,531485236082286630),(1339,131403183644834),(1341,17114259615),(1342,20771398456974586570857357837525565446),(1343,554626153516774707917492453380),(1344,37887541377321827859103476480848560132),(1346,386269332112014665571836854288),(1347,4612122903327317114900),(1348,12752158772),(1349,436889300727308313),(1350,127005875265686),(1351,119860459159610),(1352,15905456176),(1354,1031434827398979717),(1356,262472608100405034160608231430),(1357,4362584105),(1358,2048768509300306193827614299308036),(1359,855784546460033047),(1360,1677885447),(1361,1556652),(1362,328789163828871193),(1363,16980344941),(1364,531481387657117734),(1365,109406776270916),(1367,1008892082800304153),(1368,544759510605645776477924507788),(1369,1736767),(1371,67078128689202),(1372,14610312254268725903426),(1373,103366241132677),(1374,212945635287622766310694371332),(1375,35738087710761),(1376,35738087579673),(1377,124259243802771),(1378,6510207008),(1379,801729803912790148),(1380,139100905971740),(1381,647216),(1382,12617965749),(1383,2147688455),(1384,328785315336847385),(1385,1008905833407086688),(1386,26391030841349),(1387,283744370790965268),(1388,8389484645),(1389,105564659392553),(1390,53330676416537),(1391,53330676359193),(1392,139654957080789),(1393,1148524020133961894),(1394,1765472083938951214),(1395,88859811093664354722398216),(1396,26391030816776),(1398,12617949221),(1399,1062975419295498403),(1400,980472087565787576298069237766),(1401,9408708772936878891142),(1402,9335061429124230455392),(1403,995412629328732307),(1404,564532698138107373520033136656),(1405,51987721358538431929761808),(1407,884815),(1408,6510313551),(1409,68727664771149),(1410,4501537023824492797987),(1411,328801260268757017),(1412,35736879570961),(1413,554629177676250378731163729936),(1414,973040820109912611788609961990),(1416,193138595802885435365712404486),(1419,262469585527588075253608267780),(1420,454892702174224403),(1421,100067706298500),(1422,103366240993308),(1423,4353895519990527082518),(1424,59380809375812),(1425,124259512262803),(1426,77077544414125838975705254),(1427,12282405028),(1428,1031423832416952477),(1430,8560320693277451428004),(1431,2150175607069896720337866078683142),(1432,887309743919513732),(1433,328791912003870725),(1434,495452589698629654),(1435,100617462005910),(1438,990909029500354713),(1439,102816485318825),(1440,454892702778163205),(1441,53330676531231),(1442,138550948839547),(1443,8449545644995675234437),(1444,68726389776420),(1445,120960776315059),(1446,1040457421292904614),(1447,1139536064815923381),(1448,436865108451442708),(1449,869298094726373552),(1451,2089190),(1452,16980222140),(1454,11990680904179520684036),(1455,3578997142212260896793),(1456,972894631594893445),(1457,1139531116745236690),(1459,140202766508128),(1461,990910679707459780),(1462,982954919263072627079889969158),(1463,1139510223473844393),(1464,53332622778400),(1465,240189082819596848264240037894),(1466,1040435979809480854),(1467,1031426580323385402),(1468,108309143920738),(1469,2150185509078721673959301611405318),(1470,170855673951910830314826645510),(1471,563009333827960900),(1473,463918595744276488),(1475,56630217932847),(1476,563003286043729945),(1477,1024107),(1478,2535524053240387856300673834663942),(1479,1031445275444158665),(1480,454892702644117542),(1481,12818325545),(1482,486444289657053225),(1483,65289410742128095838478472),(1484,68726255534116),(1485,106115154280476),(1486,12961311729172318836749695477174288388),(1488,14647012061240264695814),(1489,118761551708253),(1490,68726725320772),(1491,139104060350560),(1492,84122706968609),(1493,53330676359185),(1494,68726255288356),(1495,119688268377364150849486914),(1496,121510330343571),(1497,8389402715),(1498,68726725288027),(1499,8389492787),(1500,17613609714419524723985938712654659590),(1501,972894631594270842),(1502,118781573940590636859768898),(1504,29140413898787),(1505,1459221259950268425),(1506,8389238813),(1507,983043171880908645190596796422),(1509,982954919004746136508650536964),(1510,55529901039652),(1511,864791745782644800),(1512,103366241099909),(1513,1148522370128240802),(1514,32439150026777),(1515,124809335447748),(1516,8560320691625230835845),(1517,8560081978854747472005),(1518,1044930232648343685),(1519,125358956970084),(1520,1148518522240229545),(1521,77076917049169904617586839),(1522,12148048019),(1523,12282380423),(1524,14832083052),(1525,77077802619001077528715431),(1526,68726725287965),(1527,7785341243557791547526),(1528,959382731254734982),(1530,7896030720696392024215),(1531,12752183431),(1532,140203169136814),(1533,7268809891495854506117),(1534,139104060088493),(1535,100617260679327),(1536,761196308224721041),(1537,119688268377361402070417474),(1538,4353895527688249614374),(1539,8117409660680814092428),(1540,118210789040275),(1541,9334921796641772249222),(1542,824257699868868660),(1543,1040457421293019305),(1545,15905824860),(1546,53331213467716),(1547,1031443076219551945),(1549,980477830443131674390876635142),(1550,76774906955189633743585437),(1551,56630217924649),(1553,1031449123533430937),(1554,8707908163812835532953),(1556,8117553784117240504460),(1557,7010605019008093888666),(1558,9297974259800998035580),(1561,119988322805682997972582406),(1562,4362584111),(1563,8389402701),(1564,68726255525965),(1565,212949262507803467967247810566),(1566,8080529691580627828893),(1567,100617462063261),(1568,990909028023509125),(1569,1031445275242553477),(1570,71333892167156816453861509),(1571,252559716987517331320455872516),(1572,117112082825309),(1573,1139536614571483293),(1574,4353895523839958990921),(1575,139103053717686),(1576,12617998517),(1578,968391031631978653),(1579,20771662081252574172268693514380263430),(1580,7859236316688711655564),(1581,1067479020399337635),(1582,123615100264523036400721926),(1583,2287662005008273268762),(1584,6510092305),(1585,463924093772177476),(1586,1008898681950707761),(1587,810740296265924657),(1588,139104060137645),(1589,1139540462862295213),(1591,127007687401635),(1593,102816619479190),(1594,139103053717532),(1595,138553297174556),(1598,8389582949),(1600,1139528917520195737),(1601,837761893224742932),(1602,121510330073116),(1603,69823915592343439161884818),(1605,66800678661077631243796642),(1606,8560320691627646886052),(1607,139102919499845),(1609,436889300257472543),(1610,105784588312519601408966686),(1611,8707894648615906992292),(1612,130298906689604),(1616,125908309475356),(1618,64684541958910216705867927),(1619,106179065888221067641339624942728562917380),(1620,8117364617537714864273),(1621,954863738330300548),(1622,283744370790965256),(1623,140200685797400),(1624,869290396399902854),(1625,139102449410205),(1626,1139532215987470364),(1628,8043699260422309838920),(1630,8707894651364685750405),(1631,968391031967523014),(1632,990910679573143685),(1633,1148520721598955670),(1637,9335083942722307203229),(1638,418878750978547782),(1639,139654957015228),(1640,574474000815766656490729963654),(1641,69822587350213336656715910),(1642,1148518522240098457),(1644,139103590645965),(1646,972895729294246041),(1648,139652541112473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a425ec1890979 0xea426182cb0ca2 0x3643c181b1075a 0x202444583f108f6) (w 0x213c39c886107f6 0x224c44e888110e6 0x341e440d9905e 0x2cf425784f50932)) (q (w 0x1cec1ee89bf001b 0xbc41798b7c8cf3 0x804492830f062e 0x56433c89bf9132) (w 0x2204427829b022a 0x36439c889d0f8a 0x36641788930bf2 0x344015892f061d))) (q (q (w 0x1f0451589750976 0x23a4259889f09ea 0x213c14d811502b2 0x1ce443987c51102) (w 0x19e61e688931442 0x198432885310979 0xeb41d484c30596 0x11cc33c87830362)) (q (w 0xfc423d840d081e 0x224c439884f0e72 0xf74006447b905e 0x4540ac89bf0e76) (w 0x1f14440884f0536 0x1a42fc8739113a 0x364026847b10c2 0xa6c44e88d91116)))) (q (q (q (w 0x20bc44987a51102 0x18442538a1e801b 0xbfc4e083590b02 0xc3c2dd881703ee) (w 0x1a64ba862f1256 0x12cc25683e712b5 0x217444f806909ea 0x1cec2ac87c511d2)) (q (w 0xbc4179866e80d3 0xc3c18b828d01b3 0x2264100855108f7 0x45443083f900d2) (w 0x22040ac884f0e72 0x18bc44f40698536 0x309427a85210b76 0x257a253c5a7171e))) (q (q (w 0x15ac17882f30056 0x154418783170ada 0xffc25388990402 0x1ce414d88d900d2) (w 0x285c44940699102 0x129c0348782894f 0x1f843d2882f001a 0x1a65de8666801b)) (q (w 0x3444987f90bf1 0x19ba006c82f0f4a 0x163c01484a783c6 0x180c2488311061e) (w 0xe5407a84bb0c0e 0x213c39c811507e2 0x82c10c86da897b 0xeb416482690f8a))))) (q (q (q (q (w 0x584054819d047e 0x1cc0378981026e 0x108444584bd10c2 0x1f84449873b113a) (w 0x1f1225ec15908aa 0x25cc054453191d2 0x17e639d81370392 0x15744ef820b0579)) (q (w 0x17e403386db0602 0x263c08081050f8a 0x1f8439d84bd0486 0xa6c440800d08aa) (w 0x193433044bd905e 0x163c27a80f103c6 0x180c2568311061e 0x3d425d848d0c0e))) (q (q (w 0x274c4278739072a 0x6c41d483f10e9e 0x202444584550fc2 0xe5644e886107f6) (w 0xf7c3e289a70db5 0x4040ee80c90836 0x1cec099813702c2 0xe5421083fd00e6)) (q (w 0x3425e87831126 0xe56417829b1102 0xbb403389e9061d 0x1b3c19481010db6) (w 0xb241d483791462 0x6c41ca8243075a 0x20bc44984bd0f06 0x220400684550fc2)))) (q (q (q (w 0x1734634400d8536 0xe560fb856c8537 0x15ba210c0b70e41 0xd41f544bd8896) (w 0x11be0d4846e806b 0x1722fcc50d15e9 0xc1c45c467995aa 0x54e0cb81528f83)) (q (w 0xd323fcc3050c21 0x1dd20a9c34702a6 0x125c63a86390ba2 0x1064007485d86b6) (w 0xadc24b84990792 0x106610c826c856f 0x244c4708bd10ded 0x19445e385fa9173))) (q (q (w 0x125c5b145fb8cce 0x24be5f2801a91b3 0x23ca4adc1a10bf5 0x18da479c3ad0986) (w 0x148e29186378ba2 0x12ba4b9c8d91379 0x25861ee899512c2 0x26ea006c00d0ff9)) (q (w 0x29124c0c06707ce 0x111c25e498f83ee 0x269e35783d2897b 0x2082364c65d0d91) (w 0xabc2c649bb8ba2 0x83410e86f2937f 0x279e17b8b6e9383 0x87410b82fd0d95)))))) (q (q (q (q (q (w 0x244e48983210636 0x30ea4f4c3570641 0x127c00b49f1807e 0x64460380e30116) (w 0x84436b4191828e 0x1b2a36bc7850446 0x1b5c10b820d043a 0x27ce09881010daf)) (q (w 0x1b5a4fdc06d026d 0x5040714a0591c2 0x2044a340e38216 0x9e4175410b82f2) (w 0xbae02c82588283 0x28561de83c30ad1 0x2b9a21dc00f0875 0x6945784a2195d2))) (q (q (w 0x301c04580169447 0x28ce2e887ee944b 0x28d600b800f1971 0x256a51fc68f0469) (w 0xe9c1d482d7059e 0xe561ca8b2692b7 0x2252522c5cf0fa9 0x2a7c0914895807a)) (q (w 0x29260d783ac948f 0x17c42f9844308fd 0x1be4169825894a3 0xc4201ec03d0082) (w 0x1b41344a5785e6 0x25062ac894094f3 0xd2541c2f71635 0xd7c160403588b2)))) (q (q (q (w 0x1d617f80748583 0x1afa22cc5150bf1 0x75460045f98ab6 0x24ee2d4893a8d7f) (w 0x2d82549c6171809 0xbfc4b84a9789b2 0xfce02183f292e3 0x38a291c3710a45)) (q (w 0x18c03e40e38606 0x239600988e480fb 0x307245ac0091169 0x2f9c1264a9f82f6) (w 0xc262d48308849b 0x2a7243ec35910f9 0x118c21043c38786 0xaf618082bc8843))) (q (q (w 0xd021f4c19907d1 0x28414243418602 0x93617f824c850b 0xa121a0c20f0681) (w 0x28144994285886e 0x1d8a499c2f706da 0x2502502c35d06b6 0x6456349418b52)) (q (w 0x3842504a9d801e 0x7ce0f9855e81c3 0x128602180410b1d 0x642556c2290639) (w 0x30f408341919762 0x12ca55ac2ff06b2 0xf12573c497137a 0xb445244aeb806e))))) (q (q (q (q (w 0x2bd61f384b295e3 0x2bf6272848f096d 0xaf60fa827b0579 0x2e8461980e714e5) (w 0x154e2a9858a961f 0x2ca2589c1d11235 0x35c08f4b1585ee 0xd5c1aa876281af)) (q (w 0x1d941ac87a69637 0xdac3c24b1b9636 0x116431a4b298ec2 0x8042a8856c9657) (w 0x4400486f28adb 0x42e085817c9673 0x7d214ec0870539 0x94c09142398472))) (q (q (w 0x2d562e189a29677 0x24f24b4c9691545 0x186c3044a7794ee 0x2d6e10e8b269547) (w 0x2b5a5b0c1b30dc5 0x6dc5624ad7830a 0x1c5c00b8a9c96c7 0xafe15f85e496cb)) (q (w 0xc625b4c2f717cd 0x1b5c18c4b6f842e 0x2dbe17b8b6e8633 0x2fe25bec3970651) (w 0xbbc3f14b81872e 0x2a451d8a6a970b 0x2e7e300899c94d7 0xe22f2c5850bc9)))) (q (q (q (w 0x5e25dec0630432 0xcc25dfc17d0176 0x2f2a5e3c23f073a 0x78c3224bc9840a) (w 0x272430d8bae9797 0x147c28787ce97a3 0xef460a883097e7 0x26f42c04bf9877e)) (q (w 0x1ae03589529803 0x21ea4a9c1e50c99 0xd646524c078b86 0x304617f839712ae) (w 0x114260ac217164d 0x114610d8bd90796 0xd6404385d30071 0x864043806a8ba7))) (q (q (w 0x30662878c2880d7 0x6461ac83070321 0xe5c1c989d51701 0xdec61a4b8185fe) (w 0x275430685a2983b 0xe5c3f845a38486 0x2f4c4284c218c7e 0x14ae29584b890a3)) (q (w 0xf061df83c10975 0x18225e9cbbf128d 0x6146564c2581aa 0x277630a89dc984f) (w 0x30a60eb8cb10019 0x7ae0f481eb0651 0x55a617c61d18ad 0x3320abc499092e))))))) (q (q (q (q (q (q (w 0x7a4116825d04be 0xcac1968be71476 0x5dc0bf89b106d6 0xc9431f4c3185ee) (w 0x31c060841504e2 0x38c08681df09be 0x12b4258879111f2 0x22945f8821d041a)) (q (w 0xc740b581731136 0xbdc5668be116d2 0x13cc00b416b86c2 0x2da628f8b6482e7) (w 0x30d624b850f09e5 0x2da628782f716d1 0x1f0c315861d0f55 0x13dc55f8afa9877))) (q (q (w 0x1eac5608b0909fa 0x314e3a087bd0f86 0x314c62bcad90f7d 0x30ee3e187851876) (w 0x1eb24d8c9b102ed 0x8541e44c3b9876 0x229444d8c3a98a7 0x5ac11681eb073a)) (q (w 0xfac21b844d1862 0x2f9c5b48361006a 0xc6c1b5836f06ae 0x10de17b831d006e) (w 0x1254252806f0221 0x23d41cf8a3b065a 0xc7400a81eb03d2 0x32a247ac2f717ce)))) (q (q (q (w 0x30c6196827101b6 0x974066816f02e5 0x136420b84131862 0x12b41c280a90996) (w 0x2f840b58bf101c6 0xf6447a822d15d6 0xdac5f38b69086e 0xbdc18e80370636)) (q (w 0x15d446f8aea82d7 0x2f9c18e816b042a 0x8a4629416b85ee 0x24e406d817682df) (w 0x2c4c0bb40db8382 0x137c06d81570222 0x4b206dc499092a 0x36c02ac0551362))) (q (q (w 0xdac116802f0066 0x2f9c24c816f17e2 0x12cc2588497063a 0x2da418d835702d6) (w 0x27fc61d40db85ee 0xbc019805501b6 0xdbc1ab8361045a 0x2fc424b831b06d6)) (q (w 0x12c424c816f0966 0xc745f38b6902d6 0x20c5b240db85ee 0xcb422e812b00aa) (w 0x36c0f581e91476 0x12cc24a8499092e 0x2f9c1ab816b0962 0xbdc5b4831b063a))))) (q (q (q (q (w 0x20e1208b2480ab 0x36e02280670f21 0x2b140c680b9133d 0x2b3c5088b890a7a) (w 0x6dc2808add054e 0x18ac30e837e82af 0x2b14567866b0d4a 0x5ae0db8539031a)) (q (w 0x18d20b7c23b11c9 0x170c2f541738eb6 0x97607684e083d7 0x7f433785651849) (w 0x22fc5088629040a 0xc4177861d1166 0xd8617b896486af 0x2e321c2cbd70b01))) (q (q (w 0x13ec1d383a90342 0x105e2ec85528827 0x126a21bc9e90e79 0x1774210449b8a1a) (w 0x22522a9c5f10bea 0xafc31e4575830a 0x16145ab46a5868e 0x18642e0862691bf)) (q (w 0xb5416688f091eb 0xd24143834e9273 0x259645987fe850f 0xaf24d8c5cf1041) (w 0x8cc2c842bd8602 0x286c19642338bba 0x1daa4f4c60f091a 0xbbc07687ff06ba)))) (q (q (q (w 0x2e7250dc30f062e 0x23645b24b138052 0xf141e484aa964b 0x1c5c00c800f002e) (w 0x2d964dd87ac8e2f 0x8ae11581e90b41 0x2da601886150fb1 0x12cc30783d91649)) (q (w 0x2c9626a8515095a 0x1ace1ef83d90d65 0x18fa5c4cb85061d 0x2e345244bd78732) (w 0x2e2c27d8bc511e2 0x170c10085ea9863 0x42c043884c9877 0x4ca085c14b02fa))) (q (q (w 0x314e03984cd0212 0x1bda4dbc559136d 0x5ec00b874d053a 0x31b62738608853b) (w 0x18a4225864f0aca 0xbbc018892b15b2 0x16ac1374c718c3a 0xd643d64c7980e6)) (q (w 0x31fe28b882298f7 0x5e404381470ded 0x282a644c17b02fe 0x44c026802f011e) (w 0x20fc04381750286 0x143c57b874d0dee 0x31fc411800d0a3e 0xbe0bd80311912)))))) (q (q (q (q (q (w 0x73444d8bd70019 0x1eb463d870f005e 0xbe100803112ca 0x2a9412b82a5046d) (w 0x192409f868d00b2 0x170c0fd89830ade 0x2c643868819097a 0x17f43138201003a)) (q (w 0x23e10085c30ad6 0x1ec437b814717a5 0x31ec387808f097b 0x23e41187ad02f6) (w 0xd2c316891d12ed 0x5b428f850f0e9a 0x1c3c04784f502e2 0x1eb4100882318f6))) (q (q (w 0x5c62e1862c811f 0x1d240478c8909ea 0x25943d68c7b005e 0x3222017c201105a) (w 0xf8c410408f86b2 0x193c26b84b309c6 0x171c2df862b1046 0x23c3ff861d0c52)) (q (w 0x20643a4897b0f5a 0xbc4148159103e 0x1d364168c7f0a5e 0xce248ec0e714ad) (w 0x193c274833d0556 0x2e2c48e86290b8e 0xaae495861d05de 0x20643d6808f0ffe)))) (q (q (q (w 0x20b40ac870d103e 0x125c4d8858092ef 0x1f924bdc4b10c16 0xaac3ff835912ce) (w 0x564386881f1032 0x1c3c4bb88a50f5a 0x1d344168c7f0a5e 0x22961ee89fe8557)) (q (w 0x25de0fc82f1061d 0xaac0ff80ef062d 0x1822155c74d12ee 0x22b4249874d8b6e) (w 0x13343a4891d0ca6 0x206425a8495095a 0x124e018870d103e 0x45426f88eb1775))) (q (q (w 0x16dc35e48eb87ba 0x35449f860907e2 0x124c41288eb0cde 0x13dc4bd83dd103a) (w 0x7e431484f509fa 0x22fc49581f703fe 0x1ffc4b282ef0c3a 0x20b4386881f1032)) (q (w 0x124e41488270062 0x147c28789b10539 0xf9c25e429d86b2 0x1c3c14e808f12f6) (w 0x1f92047c17b06b2 0x89c37b8191028a 0x564249817b011e 0xaac01788231052))))) (q (q (q (q (w 0x187446a402f8f5a 0x147c1ec8b3c811f 0x1f9402a882e853b 0xbe411802f0f96) (w 0x2e82155cacd0fc9 0x171c61743d99792 0x124e177861d0c52 0x96c0c282af1129)) (q (w 0x2bba25ec3a704aa 0x148459e45b798b6 0x21c0bf46bd87ba 0xc0c4558948912b) (w 0x29e44a448d58202 0x2272475c3010476 0x223c195489d96ae 0x223e17b80150202))) (q (q (w 0x15ba4b2c1571175 0x25cc259497b879a 0x2cc0118ca692e7 0x4941d483ad0312) (w 0xbc418b81b7023e 0x2eac4e249ff8622 0x2bbe177833c938b 0x2bde24a84cd0959)) (q (w 0x5e258cc35316a5 0xb943724b579762 0x28e25e9c3b90766 0x2f242bd4a3989a6) (w 0x261626c898498b7 0x4a665881291245 0x23c2503c21b140d 0x27345b884f7031a)))) (q (q (q (w 0x24aa1d2c2cf074a 0x1a61be837b00d2 0x18bc27e86bb15c9 0xc52572cbb51716) (w 0xc561eb802b005a 0x182421981e70aad 0x22cc27e84f71716 0xc4177892b0c3a)) (q (w 0xb3c29485fa98f7 0x6c44e98c6116e2 0x2de65bc899698ff 0x316e3288c5b11e1) (w 0x11f623e82d50be9 0x42451c89231961 0x130c4e44a3980e6 0x322627d8b8b178a))) (q (q (w 0x17d40c282b30841 0x12f41d644218be2 0x18e03184189923 0x11c26b898b0269) (w 0x330c39d4419808a 0x27c0248047145a 0x1cee38380a7014a 0x131a4c5ca8317cd)) (q (w 0x124023832d0c1e 0x1062516c7070096 0x11c47d832f06f2 0x29c05280490e0e) (w 0x3543a64419813e 0x2eac4e28abf11e2 0xc438a871f0076 0x1d3617781830622)))))))) (q (q (q (q (q (q (q (w 0x1bec1348579065d 0x7dc22584f70e9a 0x6c45986290c56 0x4c00480110832) (w 0x1c0c39d861d008a 0x1243838047166e 0x2ea41d444198e6e 0x11602280470af3)) (q (w 0x1c5438f803b1621 0x27942da858a8e9b 0x1c6c1f88afd0c9e 0x1cc460788a5113a) (w 0x1c7c01d852f18e2 0x23ec383804b0e2a 0x185404f80a7014a 0x1cec5ea86df0896))) (q (q (w 0x12e00480110026 0x12c00d8a7d15b9 0x247445986fb01de 0xec177874d0622) (w 0x18a456087150e3e 0x2ce400880090c56 0x1cec30e87290026 0xec4c587028077)) (q (w 0x1cdc38380090832 0x2954383403b945a 0x1b6a01dc03b0e1e 0x23a437f404b91a6) (w 0xea459c81ab0dbe 0xcbc1bc88fb008a 0x29404f8049008e 0x1bdc01d8707014e)))) (q (q (q (w 0xee00980110012 0xec36d838d17ed 0x1c1c00980090022 0x460778b408013) (w 0x4e4c1802d0ad1 0x16c201dc45308d5 0x16141fd40458b0a 0x1262c285ae808f)) (q (w 0x227204fc58507f9 0x16142af40a58ab2 0xfee2c288b6814f 0x22721fec5991139) (w 0x166c44e44198b26 0x11ae2cf889c88a7 0x93a2acc5a51139 0x1614125424f8b0a))) (q (q (w 0x157e2d3889c8497 0x22722c9c5ab1139 0x90c44e45998b52 0x15762ae889c8487) (w 0x22722cbc5971139 0xfdc44e459b8bc2 0x91e123889c87ef 0x227211ec23d1139)) (q (w 0x265444e42418482 0x169650c889c8b3f 0x22721edc3db1139 0x24d444e45a7931a) (w 0x16ae5ba889c8b53 0x22722d7c9451139 0x2d3444e45b1939e 0x1bee4ef889c8bc3))))) (q (q (q (q (w 0x2272173c2e71139 0x31bc44e46ff990e 0x1c1e4d2889c8e07 0x22722d0c5a11139) (w 0x334444e43098612 0x1c5649d889c8e1f 0x22722a4c5491139 0x212444e471b9462)) (q (w 0x43e087889c8e3f 0x2272394c8dd1139 0x2a3444e473199a6 0x1d603a889c8e6f) (w 0x227239dc9891139 0x250444e474d92c2 0x2296607889c9093 0x227245bc9d51139))) (q (q (w 0x168c44e486d90da 0x2376535889c8b47 0x1a9247dcc791139 0x26dc44e46a58b0a) (w 0x8ae115889c926b 0xafa041c0831139 0x16140f942bf8b0a 0x16162c2888e83e7)) (q (w 0x3b4447cc850f21 0x27bc389489d8012 0x2449dc3c90796 0x188c376889d099e) (w 0x2454e44cf8dde 0x25065418ac6913b 0x2a3a267c009099e 0x2421a84391276)))) (q (q (q (w 0x186c0fe876e9277 0x18ac317830f0022 0x4656c891d12ea 0x2427a87910dd9) (w 0x1dbc495893a8edf 0x24ee00489408edf 0x133e3b784cf0e49 0x2d423b7c009111d)) (q (w 0xfc55e488f81da 0x11861f284609283 0x1b92054c0090151 0x244a346e58012) (w 0x1ae600486b8928b 0x28ea4a3c0091295 0x2421a494b8012 0xf2600483c8886b))) (q (q (w 0xf2a21cc0090871 0x241e243cb8012 0x1ec600487b0878b 0x21324b0c00913b5) (w 0x240a7484d8012 0x26260048ac6829f 0x2cc22d3c0090b4d 0x24579498b8012)) (q (w 0x24560048914931b 0x302a4cac00917dd 0x2448349a58012 0x26660048998920f) (w 0xb9a4dbc0091481 0x2418442e78012 0x1c3e004870e8613 0x1cc24e7c0091961)))))) (q (q (q (q (q (w 0x243c847318012 0x27560048bf08f23 0xada3a6c0090e99 0x2443642b78012) (w 0x237600488dc90db 0x2baa228c00908a1 0x2444d49db8012 0x1ace00486b29137)) (q (w 0x30a2085c0090215 0x241c549df8012 0x27960048bd28717 0x28e2094c0090251) (w 0x1c402440098012 0x54a50cc26b04d2 0x54e00a827b02f6 0x8e6182827d0471))) (q (q (w 0x9f64138b671125 0x28b647984c30f41 0x24f2518c35b1655 0x17744df4a398bca) (w 0x26fe08280a88bbb 0x90c47d48b5916a 0x1b163628a5091f7 0x224a51dca59076d)) (q (w 0x2de2520c7f51452 0x174444687cf0a9a 0x1f3e2dd87bd0b9a 0x7ce41f81f313dd) (w 0xea252ac37b1501 0x29fa535c37d0342 0xea4167815b18be 0x29ac01489f7074e)))) (q (q (q (w 0x78c0f3858c94fb 0x18f453f8a818bae 0x3a453e837906f6 0x22fc45988930052) (w 0xc44fb880f05de 0x29fe63487bc94fb 0x14843184a7d94fa 0x29ac53f880e951b)) (q (w 0x1f3c546877b14fa 0x29f651887bc8f9f 0x53414480630151 0xd241a383fd0b36) (w 0xa2620c86110c86 0x27dc5358a55061d 0x22fc4ad80e901e2 0x1cac4208869111a))) (q (q (w 0x21243de459b85de 0x1f3c53e880f0b36 0x1dec47487bc8b37 0x166e43c88910b36) (w 0x17ec1bd8a5b074d 0x1f3e2a6803114d6 0x29561778a31101d 0x203c3bd8abf1459)) (q (w 0x21a422c8c6b1896 0x22342e6872b1082 0x61452a830f0402 0x31943de8a9b075a) (w 0x21e4448859b0f3a 0x314c02388088b37 0x15741808610945b 0x152424c870694ab))))) (q (q (q (q (w 0x166c13e47078486 0xecc16f899884fb 0xd4c58c8381045e 0xe0656687f486a7) (w 0x18422cdc2f71559 0xdb45664999814a 0x9f43ed889114b7 0x22462a5861084fb)) (q (w 0x9f63de827d0fe9 0x1c3a53ec2ff16f9 0xcaa387c59300e6 0x29fe17b86bf14b2) (w 0x24be2cd821f125d 0x269a4fdc1d513f5 0x15ac5e28833005a 0x269e31485fd0ad2))) (q (q (w 0xc72546c0551125 0x271a54ec2fb041a 0x2c9c3fa4aad86f2 0x2e3255ec7bd042e) (w 0xea427d85030312 0x21a408f8a2b075a 0x1f6c076872b1082 0x9f4557877b157a)) (q (w 0xdec2e38b0a955f 0x1cac2498ac1114e 0x2e2c5b088691082 0x7945774abd84fa) (w 0xdec58984e9158f 0x2b04459892b157a 0x1cac30e88bf0926 0x9f45b088691082)))) (q (q (q (w 0xf9c5f98a12957b 0x203c0bd81910036 0x4541d187bd157a 0x2fcc2584a1390f2) (w 0xf742d6857f0c16 0x1fd255ec7bd0436 0x2af450987db162a 0x284e55788790f7a)) (q (w 0x2af61b58b6f0fe9 0x2dec34e4aeb8f7a 0x26740fe85fd0c36 0x1f6c0f5891d1716) (w 0x21a4395885915d6 0x284c4468aaf04fa 0x44223813e90b3 0x7f42fe8569123a))) (q (q (w 0x170c0f58629040a 0x4455e87da8023 0x2104395885907fe 0x2abc13e87bd10d2) (w 0x9f242cca13111a 0xc0c4214a13933a 0x85c45987da9087 0x2abe40787bd03ee)) (q (w 0x22ca141c2830531 0xaec127429998e2 0x18342ad800d1292 0xaee49a857d0c26) (w 0xe8c135827300da 0x6c15f8c44957b 0x1834181863d0b02 0x23ac3de89491296))))))) (q (q (q (q (q (q (w 0x6e1d18613001a 0x226c04088d51561 0x30c4585877b09c6 0xbbc249818306f6) (w 0x24bc05580a10fb6 0x1fd4475823f0036 0x1ef443488410e56 0x18a422585bb155e)) (q (w 0x22345c5862b09ea 0x34407861d1426 0x9f41d188590eae 0x6c3fa44938c26) (w 0x1664249826900da 0x18a42dd8aaf157a 0x203c30e8a13111a 0x6e13e88590eae))) (q (q (w 0x41419782630575 0xe8c1d387f506f2 0xb2455788590eae 0x1ef417182db0152) (w 0x16ec509888d0036 0x9f4407861d0c52 0xaee08089568037 0x124e00d8b3f0f79)) (q (w 0x3400d8b810fe9 0xc41d188590eae 0x1a9200dc4930fb6 0x5e2249c2ff072e) (w 0x1fd2352cbbf128a 0x6c4138365122a 0x51c5ab47578f7a 0xd441708b5290b3)))) (q (q (q (w 0x1fd400d88270f7a 0x574563820891ab 0x187445988bf01e2 0x57416087da82bb) (w 0x18ac27d89c90d16 0x18a42e185c70b7e 0x9443de88691082 0x203c30e801b104e)) (q (w 0x9f43ab877b11aa 0x27241588a3e8037 0x153420b8aa90b16 0x8fc4da892282bb) (w 0x1b451d42c1939e 0xb8c16d80a8882f 0xc744ce8ad28eaf 0x9f4520880f0c3a))) (q (q (w 0x32243ed87f505ee 0x21a4420872b0ef6 0x235613e801b0f3a 0x112497ca8d10f1) (w 0x16042be866907ba 0x182413a854b0d32 0x193c27484e715de 0x7dc0fc85bb0b8e)) (q (w 0x22cc5c5862b0c52 0x2674446803102b2 0xdec43c861d05de 0x235449787db1536) (w 0x2104434879d0fea 0x9f4520880f0036 0x1fd44c688928cd3 0x1dec33488270f7a))))) (q (q (q (q (w 0x21a4420872b1912 0x6e00d879d04fa 0x206c2c084f51499 0xe0213ec60d07ce) (w 0x209c00d87db06be 0x1a4200dc7bd0cd2 0xd7c18d43818402 0x19f43af466985ee)) (q (w 0xc4006801b0f06 0x13410c85d28d33 0x5ec0c88c27099e 0x205c3e287a5133e) (w 0x2e2c1698c6100d2 0x22f415386990c46 0x2b3c56283ad0592 0x20bc0db8031001a))) (q (q (w 0x1d7c440884f0036 0x1d7a0c8c031001a 0x227a006c031001a 0x27fa0c8c1910ac6) (w 0x6443c1884f01da 0x340db8acf158a 0x227a006c82f0036 0xd6c66741919876)) (q (w 0x13f429e46998f8a 0xadc256447388e6 0x1cae0a58c2a856f 0x14f429c80b9165d) (w 0x1e7602f8c268ef7 0xe945c680ef0cb6 0xeb445e89ff17a2 0x13f40db8ac5159e)))) (q (q (q (w 0x14f21d2cc6109ee 0xe9431787bd8bda 0x162a3edc1b7075a 0x21ca3fac46508d2) (w 0x180c3fa480f91be 0x2d741eb47f5896e 0x210602c840e904f 0x125426081090fd9)) (q (w 0x13d4259486990ce 0x118c266853710f3 0x312429b488d88ce 0x12dc246846708c6) (w 0x119c232888d10ce 0x7e4413488d8062 0x181c248830f0402 0x6c26b8869096e))) (q (q (w 0x1c742338465111a 0xc41e68835084a 0x103c204805310c6 0x119423188410ea2) (w 0x170c318886e80a7 0x14dc2f784f50b76 0x1c76233846908c6 0x16bc413c5bb15fd)) (q (w 0x203c38e886b0b32 0x118c47780530f2a 0x86c49a45af88ca 0x22cc2b384088e3b) (w 0x21bc28a8c6b100e 0x218c38e886b0b86 0x118c57f85bb0f6a 0x14c3ca880f08ca)))))) (q (q (q (q (q (w 0x218a029c5af0036 0x14560298853164a 0x203c1cb82ff116d 0x16a2006c515001a) (w 0x2d8c0fb875100e6 0x14c42985931166 0x207c0068807101e 0x14da006c5150036)) (q (w 0x219c43189e91746 0xc4121800d05ce 0x214c233846508c6 0x145400d880f00a6) (w 0x14dc21185ee801b 0xb9e233846908c6 0x218a006c00d0fd9 0xda4173442389b2))) (q (q (w 0x207c56281ad0ee6 0x34211875116c6 0x145400d805310a6 0x5c00786a8801b) (w 0x172c1ed43698032 0xf744cb836887b7 0x14c429880f07b6 0x16ec2a8856a8847)) (q (w 0x343ca82010c62 0x14742868368801b 0x218c211886b001a 0x108e26a801a801b) (w 0x6a0e9c1d30035 0x146c00d44d589ae 0x7460e8801a89af 0x6a0e6c1cd0035)))) (q (q (q (w 0x146400d45158a2e 0x144e289801a8a2f 0x6a242c4850035 0x14fc00d44838906) (w 0x136e26d801a8a33 0x6a268c4d10035 0x76400d44c98992 0x1426284801a83b3)) (q (w 0x6a285c50b0035 0x70400d41c7838e 0x76e0ed801a8383 0x6a0ebc1d70035) (w 0x150c00d451b8a82 0x15062a2801a8a7f 0x121a00dc5470035 0x14bc24544878a5e))) (q (q (w 0x137e29784de8917 0x77a292c52f0a49 0x14bc0ee41df8a5e 0x137629784dc83bb) (w 0x3302297c4591969 0x28c4ef454389b2 0x151e1cb88508a8b 0x230a2b3c6171899)) (q (w 0x170c4d340418082 0x145c28583688b53 0xb9c00687d311ee 0x3600687d306c6) (w 0x13642118b630ea1 0xd8e35984ae85cf 0x12b427a853708b1 0x119423184b7091a))))) (q (q (q (q (w 0x3440f82e708ce 0xd8e24a83628b5f 0xd8c43386150b5d 0x3440f82e711b2) (w 0x209c319400d90c6 0xd8e1698aa485cf 0x1f4c173836d0f69 0x36006885300a6)) (q (w 0x185c23384650fe9 0x16be16285e485cf 0x1aa629f80c90a35 0xda6289850906d1) (w 0x66416280a90d52 0x1254260863f0c76 0xfdc65f41998992 0x6660cc887287ef))) (q (q (w 0x25ba1b4c3690955 0x2be43b9c55f014a 0x26404985bb0b86 0x10ac21484250136) (w 0x214c407800d10de 0x1d32029caff00a6 0x170c57f474d8846 0x1fd6435800d10de)) (q (w 0x251c0ed80bf0035 0xa5c14f82bf0c82 0xb243da822506be 0x118c2f78acb0b76) (w 0x1fd402987d308d2 0x12341e683688037 0x1d3442984b70812 0x119c23284630036)))) (q (q (q (w 0x219c30a80530fa6 0x6e43981990fea 0x1ed43ca82e70e39 0x17bc56585bb05a6) (w 0x11a4231801b103e 0x6e0cc87f510ce 0x1643f688a50f29 0x214c1fc82e7081e)) (q (w 0x6c26a84230ea2 0x118c0cc88670fea 0x1024429401b88ca 0x119423183cd07ba) (w 0x125425b886680a7 0x14dc27a84b1091a 0x6c233846508c6 0x2c02029c7f500a6))) (q (q (w 0x2a14006886f0a02 0x1f4c43987ed00aa 0x26404980530062 0x10ac21484250136) (w 0x87c5f2400d8036 0x3600688628037 0x1842029c21f11f9 0x1474258409389e2)) (q (w 0x26e12187288133 0x229412189cb07f1 0xa5e006899e8333 0x1942173c00d1065) (w 0x344e44369801a 0x276006809c884b 0x19aa214c00d0ccd 0x3432a442b801a))))))))) (q (q (q (q (q (q (q (q (w 0x119600686c288c7 0x10ca233c00d0d75 0x343274433801a 0x13c600688f088d3) (w 0x2c5a29bc00d12fd 0x345ce4641801a 0x19460068bae8c9f 0x1a4232ac00d1719)) (q (w 0x345bd4667801a 0x1a460068c028cd7 0xb6235dc00d1835 0x3439042d9801a) (w 0x1c8600687a08d87 0x11ba34bc00d0d2d 0x341e1446f801a 0x1ca600688f28787))) (q (q (w 0x17ea3a8c00d13e1 0x3451145fb801a 0x1e86006895a8f2b 0x30ba3dac00d1159) (w 0x3420947d3801a 0x1fb60068c308827 0x24e22bac00d0ae9 0x3455c47f5801a)) (q (w 0x2be00680ae900f 0x2712407c00d13fd 0x34034481f801a 0x209e0068c9080d3) (w 0x316a419c00d18fd 0x3463d4835801a 0x21460068ae49083 0x1f3a25ec00d0979)))) (q (q (q (w 0x342d447cf801a 0x4600680108b53 0x57214cc00d0531 0x341c0415d801a) (w 0x360068bd08703 0x11aa429c101166d 0x111403d48638bae 0x22fc3eb401f803e)) (q (w 0x1ab635683d290cf 0xf4c434c6af0849 0xfde24a83f690d7 0x2282437c2f70c21) (w 0x2cf2439c4970a12 0x1a92446c3dd0a2a 0x14bc31a48938296 0x230e06080a8915b))) (q (q (w 0x10cc3da85571849 0x109453988470aaf 0x35418848d58062 0x2f242b282f30c12) (w 0x76c37248df8062 0x1b961a889e50762 0xe2a136c07104d9 0x3084440438b86ca)) (q (w 0x23c62f2863a91df 0x23ce47788a71015 0x23cc3f88a5b10fd 0x1fb41bd841291e7) (w 0xdf45a148fd94d6 0x23f461f8776925f 0x18ac22587231072 0x1fc4479880b0c3a))))) (q (q (q (q (w 0xdec3f648ef91de 0x270c54d818511fb 0x23be47788229273 0xbdc47789d9180d) (w 0x21fa477c8f30fe2 0x23cc2dd88ef17fa 0x251e17b8cd491df 0x2a2477c8ef0f71)) (q (w 0x2acc3e9495b83a2 0x20e4453892b0896 0x1c8c47787d705de 0x32cc3bb496f9016) (w 0x1c8c41c87cf12ff 0x202c3dc896f10fe 0x25fa4c6c8ef0fae 0x21fc3dc898d13ee))) (q (q (w 0x2a0431e487f92de 0xdec214864912ff 0xc4391883906f2 0xcd24c6c8ef0fae) (w 0xb3c0ad872112a6 0x56e01483a70752 0x29ac0ad89f71319 0x21fc43d8ca101d2)) (q (w 0x22cc440802912de 0xbbc39188390622 0x56e47787d71016 0xc2618481010e75) (w 0x7943ca80290c99 0x22cc45f891d0546 0xbbc19b83a70752 0x1e545e4887a866f)))) (q (q (q (w 0xea44e38ca1059e 0x20e419b861d074e 0x1f5c48e88b30e46 0x1b8c1b4473b91de) (w 0x1cea371cbc90f2a 0x32ac4a4473b91ce 0x23ac134806d00ce 0xb240fb87f10486)) (q (w 0x1ee243fc3a71166 0x41437688dd120a 0x22dc38d86cf0606 0x21fc1bc87f10486) (w 0x23bc3eb873b0ea6 0x328442086c28e77 0xda461984c301aa 0x23bc3eb87231072))) (q (q (w 0x1994304484190f6 0x18745c580d50d26 0x2c4650866f1442 0x1c8c41c884113ee) (w 0xbbc55f8867075a 0x7fc16983a706fa 0x219443d88b303f2 0x1f5c39d87990062)) (q (w 0x6cc327469391de 0xdf40ff81f90d26 0xeb455f83a71166 0x220439d879905a6) (w 0x1f5c391883902b6 0x1b6a0adc8ef1016 0xc5a349c3010606 0x2a239dc02d0056)))))) (q (q (q (q (q (w 0x38e08088ab01c6 0x27e2420c10114fd 0xfec30846478c8e 0x213c5c587da87f7) (w 0x1d5c2d882e890cf 0x43c5ff84990572 0x152404d85990e0e 0x16b4493409b8486)) (q (w 0x111c335813e821f 0xc442b4862f01d2 0x18042fe86190c36 0x7ac0fe82050c52) (w 0xba639c82b98b86 0x2b0a383ca630db5 0xb3c5c3487f85fa 0x2f345b6800c91bb))) (q (q (w 0x362f585c1061e 0x23ae03984d9026d 0x1daa16fc2df139d 0x1164468402f805e) (w 0x135429f48ef89aa 0x26cc062814092a7 0x3c2e7846113ae 0xf9c04380391832)) (q (w 0xe5c61e40c586b2 0x118624c83c88283 0x314c4c2809f0611 0xfc44f4496f80e6) (w 0x2a24c2c09b0476 0x10224c6c1d71262 0xe12221c4490886 0x43a4cfc22107ce)))) (q (q (q (w 0x132446b49a7841e 0x3446f865091af 0x18ac27e86290b82 0x26ce56b8296801b) (w 0x9a44dac2c1082d 0x4a42578880938b 0x2a40418731076e 0x1c6c4ed81050212)) (q (w 0x183430783030602 0x2684094c5a714b2 0x27241c685e69393 0x4a405182430b42) (w 0x42409649c98c1a 0x272609481d51392 0x275e1e585e70b41 0x113c24184b109b9))) (q (q (w 0x2e6444f44838c16 0x146431883090f7e 0x152c24185d5090e 0xc24121870f0b42) (w 0x20ec2f381d5026e 0x276c4eb80330432 0x75405181f70e62 0xe3419681010252)) (q (w 0x90c4e489a9116e 0x15742f3822a8067 0x26a41c680330416 0xc2412189c9116e) (w 0x275a019c1290146 0x83410e89a9071a 0xcc17b88b71082 0xce12181290146))))) (q (q (q (q (w 0x1b4133871f0b4d 0x1cc44e287310066 0x98448340338486 0x4140964129936a) (w 0x4a64db81c30252 0x1e420e1c0070ed1 0x184c58f41d5933e 0xb0210ec3f1041b)) (q (w 0xc9435f422b85be 0x4a44e283b714b2 0x26943c141298456 0x1cc26d81348457) (w 0x1b452c832e84c3 0x4b212fc12904be 0xca133c923139e 0x40413342c18092))) (q (q (w 0x4a410782c085bf 0x76426a81368583 0x4a4110804883b3 0xb04025432d8066) (w 0x122a025c2df065a 0x7644fd841b089e 0x8643dc84d90a86 0x22020ecc09f006e)) (q (w 0x82c3e242c191a6 0x204c46986db0252 0x12c00481d90582 0x2682004c0330252) (w 0x26dc0548271064a 0x2448b8267020a 0x97c09384168013 0x26094800904ca)))) (q (q (q (w 0x217a019c06717b5 0xa4c495808d0a42 0x20142c0845f09ea 0x2524126860d1036) (w 0x21841f38039017a 0x12e137804904d2 0x25245be82e30569 0x12c360830114da)) (q (w 0x2184134826f0092 0x1245ee87b28097 0xe403f87b2811b 0x2a2046c08d07ce) (w 0x1b0404680bd94f6 0x2184025823f0476 0x23610c87b28097 0x234360820b0f65))) (q (q (w 0x49e1808948811b 0x4a6033806d0d82 0x2184094808d0095 0xb6c462404b90aa) (w 0x4b40ce8874811b 0xc0c004881d0253 0x21820ecc04b0202 0xc0c0ec806d1292)) (q (w 0xc0c094404b8096 0x76603681298202 0x2a212fc5450259 0x996181895512ba) (w 0x277454985550c89 0x65c15083a084cf 0x8c40f1832f0082 0x28b447c888b04ce))))))) (q (q (q (q (q (q (w 0x2412880f11102 0x1ce40808303019e 0x8fc0714197909e 0x38e18189a9093a) (w 0x38c44584a704cd 0x22cc0cb80290f06 0x213c1328817117e 0x4040ec89490e72)) (q (w 0x45412880cf0606 0x181c5e040e38096 0x2cd425d82b10082 0x3c40cbc613163e) (w 0x12ec30384910622 0x76630983f10782 0x75c054808d0f75 0x49c3754265826e))) (q (q (w 0x992093c06700da 0x1632149c12709aa 0xad65be82310e66 0xbb430282ef101a) (w 0x324c14b42df8c26 0x274c0d888bb054e 0x252408280ab0526 0x1c9c19982ff12ae)) (q (w 0x1bac4f6899e865b 0x2214444816f0b9a 0x1f3c0d88a0f0f76 0x1c9c05580a10526) (w 0xcb44068127107a 0xcb643b830f03ee 0x49c3dd808d0179 0x12c196830f03ee)))) (q (q (q (w 0x58414940bd81c6 0x29ba149c12709aa 0xde42fe82690462 0x274c45d80bd0592) (w 0x21dc18781f70526 0xb7c07181270c26 0x4244ab815a817b 0x151a05ec0bd145a)) (q (w 0x15dc30888c701c2 0x88417f82630ae2 0x2f743dd40e187ce 0x1f45be80e104c7) (w 0x1b3c37582ff1292 0x1f644582bb072e 0x222c00480bd1049 0x2d1a070cb5b0fb2))) (q (q (w 0x384065ca950196 0x27c375807d0ef2 0xaec4a488b70d9e 0x1f644582ff072e) (w 0x1eea149c0bd0ef1 0x28f431f42df85c6 0x884033888b05be 0x229407087791156)) (q (w 0x8fc4b140e187f2 0x209405e8779116a 0x19c1fc88a50012 0x252c5ad87d90442) (w 0x1f6205ec0e11116 0x1bac00d80e181c6 0x22940048825017a 0x239414040bd87f2))))) (q (q (q (q (w 0x49c5f08bff14da 0x54180823b041e 0x2f603e888b017a 0x87c196c8b30fb1) (w 0x11c454843a183ee 0x25221dbc41d0b06 0xedc1f0898b05be 0x16b41d082730592)) (q (w 0x222c0398309013e 0x1f603e880d017a 0x107c05ec4d910ed 0x9c2184c073013e) (w 0xc24138c24305be 0x2a5c43b42df80e6 0x183c18183010dd6 0xb7e44582df1292))) (q (q (w 0xcc16d88b50525 0x20944a585a30f76 0xb7c1fc888b0012 0xc0437582f70fb2) (w 0xc0437582630606 0x1b413840338606 0x382131c88b1292 0x2f7413986eb042e)) (q (w 0x98c3dd816f05c6 0xcc4a480a100da 0x222c004882505be 0x1c9c3e7899a8067) (w 0x2214630888b107a 0x386004882500fa 0x21dc14e806f0915 0x11b420d80e10ef2)))) (q (q (q (w 0xcc03e804900e6 0xcc03e8049017a 0x7dc0b0826480df 0x12144a482ed061e) (w 0x11b444584db0836 0x1f4019804900e6 0x30543ec403380de 0x5bc37540338066)) (q (w 0x49c4a48bff120a 0x1c6a037c88b1086 0x24144a580a9020a 0x183418080830dd6) (w 0xcc121884300de 0x1f3a019c7bb1116 0x2f63e782d71492 0x20f439389e70fb2))) (q (q (w 0x1f44428009104a 0x221440689fd1112 0x2222070c24300fa 0x384249835b0d3a) (w 0x90c2a68033079a 0x1f444287bb1116 0x2f7420a804881c3 0x1de444d88b5026e)) (q (w 0x23403e824301c2 0x1eec44581270066 0x1d5c4a5890081c3 0xf140708269120a) (w 0xcc445812713b6 0x21414140e18f76 0x204c1f6408588ae 0xcb2093c00b07d6)))))) (q (q (q (q (q (w 0x49c04281f7042e 0x2524406806d05c6 0x38418182bb1086 0xcc03e888b0f76) (w 0x8ec03787ba8067 0x4ca019c0330602 0x2408480670a5a 0x134c0238c0880df)) (q (w 0xc0c4e5897d0486 0x2464004806f0dee 0xc8a037c0330212 0x183c26084d3008e) (w 0x42438d832f1372 0x42403b407d8066 0x4d203bc03309a2 0x2972042c06d03ae))) (q (q (w 0x21448d8261008e 0x1dc46589a90486 0x1de019810909a2 0x1ba070ccdd0065) (w 0x1f40ce83790752 0x15e403740e181c2 0x1be033807d06f2 0x127408489191312)) (q (w 0xca03ec0330c1e 0xf1a03ec07d0706 0x90c48c89cb00de 0x384269807d008e) (w 0x1e9a019c0330212 0x1be3f0894b120a 0x1bc42189190ddd 0xcd4300833a80df)))) (q (q (q (w 0x23c2070c2a300fb 0x1bc3f08243047e 0xf9c110803880df 0x49c60287dc824f) (w 0x1f8453d859d0176 0x4b409984d90fa2 0x185c197823100ce 0x2ee019806f0e36)) (q (w 0x1bba09ac06d04bd 0x247c05d825f9252 0x19c12f40bb80de 0x1f8212fc91f025a) (w 0x986037859d14f6 0x2a543ee854d14dd 0xcac18186ef09ba 0x97c09a8133018e))) (q (q (w 0x247c05d826100da 0x185c25a832f0462 0x1be019806f0e36 0x2ee3f0894b1511) (w 0x1bc082816f0f4d 0x1e9c41580bb00da 0x40405d8a89064a 0x5bc377406f80de)) (q (w 0x414080806d120a 0x2df45368281018f 0x24641078be11292 0x1f8442186ef0602) (w 0x21426a87d68267 0x1bbc18181011292 0x1bc3f081330476 0x4ce23386d2810b))))) (q (q (q (q (w 0x2bd424b8513001d 0x2143eb84d5144e 0x7dc4bd408580de 0x3342428048826b) (w 0x1bbc1218bdd00fe 0x1d5c0eb8101018e 0x4b403680a102de 0x1bc0eb806d010a)) (q (w 0x12a037c0bb0f4e 0x65a042c033043a 0x3d445f801d127e 0xc04197880b0dda) (w 0x22044a4894b049a 0xc401982511072 0xcbc04189be8177 0x12d44a4894b0c1a))) (q (q (w 0x2ea041c2430066 0x12c09583f1095e 0x210c307898b065e 0xcc4a4894b0106) (w 0x12e036806700e6 0x22ec3e28c3f0f05 0x64c1f4813109b6 0x41417b832b06f2)) (q (w 0xbdc4b54067928e 0x31e052886e8177 0x13c2095c3cd1249 0x2bc455f8a6b0b92) (w 0x205c56c89a309f6 0x30fc1aa88990f06 0x213c39c87c5044a 0x276c259419383ee)))) (q (q (q (w 0x274c26a88ef08b2 0x64c501889e832f 0xbdc3d2831b063a 0x75e56487808327) (w 0x166c11282150d95 0x9861b68c2c84bf 0x98e17b8b930651 0x9843e182d3032d)) (q (w 0x75c5c9832b0202 0xc6c18e81e900aa 0x5a0cbc26305ee 0x137428b42638b96) (w 0x98c318801707b6 0x21bc43f8499093e 0x161408080a50176 0x87c2cd82151276))) (q (q (w 0x1dfa05dc2f7063a 0x98e26c83df172e 0x2fea132c09309e5 0xbdc1fd4037806e) (w 0x108c59642718932 0x2f8c4ab42818b5a 0x135428a853e8507 0x188c1ba4293839a)) (q (w 0xc6c1d1819700aa 0xa7619987c505ee 0x1f12151c50d130d 0x3ec36942db91ce) (w 0x2bf425d856708ce 0x14343db42df87e2 0x2e92184c4ad0a3a 0x238418c43238b86)))))))) (q (q (q (q (q (q (q (w 0x188c0cb87c48633 0x28bc11641978f0a 0x2df411881e904ae 0x1724212865b0f8a) (w 0x1ebc3df8c571346 0x1e1427d8af103ee 0xf74496825e83d3 0xa743d58b1b03d2)) (q (w 0x11543c281970f86 0x45426c831b063a 0x7a61ff87a705ee 0x8b60d589c30f09) (w 0x1e9c12bc0550f89 0x8b43b1425f8f72 0x1ee40f4874104be 0x95c1ba422d8f5a))) (q (q (w 0x95e3d387b9159a 0x12b425785090d65 0x1f1212fc42313aa 0x259412f429d96fa) (w 0x8b456682571636 0x7a43a087a70f86 0x43a116c7ad0f72 0x2ab445b42578ab6)) (q (w 0x13d43de89d284bf 0xf3425784b10846 0x14c12f89251306 0x6ac59389d503ee) (w 0x1d0417b8acd1592 0x97e564831e80a7 0x1d8c0d588e70755 0x1d043e2878500aa)))) (q (q (q (w 0x1ee40f4822d00a6 0xe52029c7a70f5a 0x128c3df84b1079a 0x18442a583091332) (w 0x7dc1b141e985ee 0x1b5c1b08270845b 0x1d04593822d0f0a 0x1ecc0f480471012)) (q (w 0x540f8845c83d3 0x15cc258401585ee 0x11645d38015014e 0xc2200ac2f70c22) (w 0x7a408a801509be 0x94413886d6802b 0x1d040cb80bb063a 0x214a00ac2f7002a))) (q (q (w 0xbdc0cb886d0486 0x137c64c8ba6814f 0x1efc25883cd014e 0x5418489990946) (w 0xbdc308854b03d2 0x1eb43d387b900a6 0xbdc4ca831c802b 0x236c12f40a78932)) (q (w 0x8b43a087850f5a 0x29c3c281970e82 0x1ee417b87ad002a 0x5602987b30f4e) (w 0x1b5c1188adb04a9 0x1541ba82bb16fa 0x2b3418e81f70f8a 0x543d387b905ee))))) (q (q (q (q (w 0xdfc02c8c26814f 0x119c45b86a10f0a 0x18bc2ff850305be 0x1ebc30a85c30c52) (w 0x13ec2b08c5705ee 0x165a05dc33306f2 0x27bc32184bf008e 0x2ec3dd84950992)) (q (w 0x1f1402a87630f66 0xdd456640bb86f2 0xeb44e382a70176 0x1d8c4b281ab00a6) (w 0x1ee43d387c500aa 0x543e180a70e82 0x2b343d340bb8f5a 0xb446138296832f))) (q (q (w 0xeb44e382a700b2 0xdd419983610f0a 0x6ac05d87bf032e 0x1bf43e280550ec6) (w 0x1eb400a87b90f4e 0x14c3d980a70e82 0x1ebc37e8010802b 0x6cc167842880a7)) (q (w 0x1f4310813d0cf6 0x79419b83a9074e 0x39c56088b30c8a 0x1bf418880ed01de) (w 0xb6c3d582ef0f5e 0x38202ac0150f5a 0xe9c0d9864f0c96 0x271c19b86210752)))) (q (q (q (w 0xbbc18880e701de 0x7f416d807d9582 0x1ebc37e80551166 0x15600a87ab0f5a) (w 0x1d04595829306e5 0x17ea053c0150616 0xea43b180bb86f6 0x1b409b819d1136)) (q (w 0x1bf44a48be10156 0x543d687ab0f5e 0x1bf4419876281c3 0x2bea0cbc7ad0f5e) (w 0x17d41d385c506f6 0x9a434b82c90c3e 0x20c02580ab08f2 0x12e41f885270486))) (q (q (w 0x35406980d1127e 0x7dc0cb81590cde 0x1f1417783110052 0xc449787af0dfa) (w 0xcc05388b303fa 0x543d687ab0e82 0xc0454b86ca832f 0x136409480e10c1e)) (q (w 0x1f140cb87b300e6 0x1d0405387ab125e 0x2f2c13340a78f5a 0x1ecc1f880e1927e) (w 0x1bf43df896f0136 0xcc00a80310f5e 0xc4405380290f0a 0x543d582ef1166)))))) (q (q (q (q (q (w 0x26e3c280550e82 0x382053c9fd0f55 0xc441f8830f0052 0x25bc3d983f9114a) (w 0x26c3e180a70f7e 0x1543a08033096a 0x1e1401887af0dfa 0x1ee400a87ab05de)) (q (w 0x26e121829c80ab 0xbfc00a80310569 0x257a053c54d00aa 0x29a417882f30e76) (w 0x1f12070c30f179a 0x15417f809b014e 0x16c4061409b8f0a 0x16641218843049a))) (q (q (w 0x15417f829c814f 0x3d406580848253 0xaec4a489570d96 0x1efc053809f05fe) (w 0xcc25a80550136 0x1e14094823b0462 0x28e445240858f8a 0x43c11c849507f2)) (q (w 0x26e2ad820f13de 0x24f407a8bc70bc9 0xfe445283f10976 0x125408787bb0f66) (w 0x54018860b091a 0x1543dc87c505fe 0xbc45e040a78f0a 0xa84065c91d0082)))) (q (q (q (w 0xc42eb85e50b1a 0x1ebc365801d127a 0x27bc2a5809b0e82 0x1f1404287b90a92) (w 0x7600a878500aa 0x26f43db809906ed 0xd1c1a7814f028e 0x74005ca770016)) (q (w 0xbfc00a830b014e 0x1ee43e2809b072e 0x2a00ec78500aa 0x7411084cf0932) (w 0xc2c3e283970136 0x15417f8785002a 0x2e04287b90e82 0x7624a84c90959))) (q (q (w 0x162c2c782b10469 0xacc15483a68133 0x1d0402980148137 0xffc00587bf010a) (w 0x6dc50288ac80a7 0x29e16783ad0356 0x8144a080b30a6d 0x49456b83ad05e2)) (q (w 0x271c1888317023e 0x1d8c07681ab0e9e 0x19643ce410f8f5e 0x7f40d286490752) (w 0x29a45b086e3040a 0x4446614129923a 0x20fc3db827f18aa 0x1f141cb8a630282))))) (q (q (q (q (w 0x29c087835d12e2 0x543d680530f86 0x1ee43a0805505fe 0x14e00587bf010a) (w 0x43a088c4c916d5 0x1ee402a80a712b2 0x5400587bf0f5a 0x90a02ac0850e82)) (q (w 0x15a2053c23114ea 0x17f430d81fd0cd6 0x24744ce81eb0b86 0x1ecc02a87c315b2) (w 0x1d0400587bf00a6 0x2e00a86fd010a 0x61405882af052d 0x282c5c889c31536))) (q (q (w 0x5437e886515b6 0x172029c00b0f5a 0x1ac450e865d123a 0x112420383d50d56) (w 0x9542f885f303f2 0x15639d82af0566 0x100c51b84431785 0x1a0c08d81bb00ba)) (q (w 0x1abc32d84c314e6 0x1cec02a8369013a 0x270c0588a9b030a 0xfc440487ba80ab) (w 0x16d420485df07de 0x1ee42ca8a3708f2 0x1ba43a0805d0aea 0x30cc08d80e90cb6)))) (q (q (q (w 0x22fc1b4846303fe 0x2a6c0c28abf1166 0x2b6c02a89c30162 0x1eb400a800b00a6) (w 0x2bda02ac6fd0f5e 0x24fc3dc87bb0a2a 0x130c5398c330ec6 0x21601887af0dfa)) (q (w 0x264c24684bb0f75 0x1ee405282ff13de 0x1d3c324867501fa 0x164404286850376) (w 0x14c3df8595080a 0x17cc56a87ab0f5e 0xabc12a81f90566 0x61437e8055052e))) (q (q (w 0x2b6c54d89c30162 0x5400587ad0062 0x24242c040858e82 0x1ecc3dc84d907ba) (w 0x14c3df8741010a 0x16ec157825503ee 0x15414b82b30be2 0x270c05881850dfa)) (q (w 0x1eb40058adb1536 0x16432486c4810b 0x7e4042891d15be 0xabc159825515aa) (w 0x1ebc37e8055052e 0x2c454d818515b6 0x2c00a87ad1386 0xfe45c1855880ab))))))) (q (q (q (q (w 0x2bdc4a885d70f76 0x2dc28a84d50be6 0x1652042c3ff0372 0x2bc36189ab0b12) (w 0x1ee40748763010a 0x61437e82f30622 0xabc1188ae91386 0x2a6c56d805504b2)) (q (w 0x1d043d680150016 0x160c1e6840a810b 0x1142f985bb0b12 0x8dc0dc80b70aa6) (w 0x193434684290e42 0x1bf41ff80850c92 0x14c3df82510f5e 0xabc57489c3030a))) (q (q (w 0x7fc0fb8a9b04b2 0x1eb456d805504b6 0x1ee2022c0150016 0x6e40d78763111a) (w 0x304c64b40859386 0x2e3c25787c309ea 0x1ee41ee86bd09b2 0x2141b484c30ec6)) (q (w 0x1bf43a080450f66 0x61402987bf0f5e 0x2a6c12c82af1386 0x2b6c02a825b03ee) (w 0x11600a800b0f5a 0x114029cb090c9d 0x96c57482af03fe 0x2a6c0c2805504b2)))) (w 0x2b6c3d786fd1386 0x2e00a87ad0016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,837725059920863261),(4,106115154387097),(5,12886401196),(6,309521885785522507104397991942),(7,14631403653),(8,37782658429555511650361350),(9,486445391383642117),(11,14631403667),(12,14631403683),(13,125906229469331),(14,120960709206112),(15,1207009231430066185),(23,1135012663508934684),(24,974901),(25,100616656592982),(26,125357748953229),(27,887305894957990021),(29,114912388055181),(30,11274821639),(32,19948973304261590514810884),(35,13423403111),(36,128108407095399),(37,77075773269963194342907957),(39,184665178854596613),(41,10967449453085341633995995119328739332),(45,9740061028098951421956),(46,9740205143287027277828),(47,9740205152083120300036),(49,70124191570778093304029317),(51,6752323574879898247233),(52,2535563673063673692252786527436806),(53,7859218294044468945029),(55,824257699197952052),(58,842273747377504358),(59,824251650809790550),(60,900812294115631236),(62,163427732517900940668112674822),(65,9408663729242681507942),(70,6752296556031584272520),(71,15905824827),(73,124259512238235),(76,88860401637201282181955618),(77,7449616431),(79,14362927207),(82,15369789542),(83,6752269531131862171749),(84,11678236816),(90,60476360892425),(93,16782842246769651771371418773610430470),(94,255046175904996590160470843398),(97,1044928033423917201),(98,4645199219728307302081900848586885),(99,1031439775671165030),(101,19949231585700770304172036),(107,144130033160716307),(108,163424105334474099626738761732),(109,66498779152977412614144137),(112,454903148340084742),(113,495231330306088107722226016309),(126,1252017190694215698),(127,1252047977422446610),(129,1139540462392418461),(131,119860458881048),(133,8117553784117240635549),(136,990910129817288800),(137,64382015229984645896618120),(142,563003283292323869),(147,8449568145397733458053),(148,17946626644749648434348060606965424134),(149,108308808376356),(153,32040076422541273087885342),(154,108312969183333),(159,22972247214591635689095172),(162,7859155249146438557843),(167,986391133604241540),(169,8043627195683594150051),(171,4612122903329598840857),(173,14228602945),(174,2393579379407687599877118268604450),(176,118757927362696),(181,309514329666964401658307747856),(183,6752287546632903573640),(184,68726255484964),(185,1139527816599535680),(189,102815948365981),(193,549474892626935839),(200,1144052850595635241),(201,1144014922814128193),(204,8449509606301105283174),(224,88521357631584),(225,837755299376349237),(226,990912328840470685),(227,106113677910112),(230,88521223381088),(232,88521223315552),(233,106113677893728),(234,71335072956957907634897042),(235,851279845845336092),(236,31133049917337439251439638),(237,106113677795424),(238,7084274890716363227233),(239,7084274890716094791777),(245,68726255165476),(246,131398888071241),(249,77077433661589509834727527),(253,59380406231075),(262,463918595072901142),(270,463918595274227734),(277,9372085506265331343388),(279,869298094726373530),(281,531481385576554537),(282,1324083581899038754),(286,92919941062758),(288,96218610196582),(289,100616656707686),(291,100616522457190),(292,842273747243344016),(293,783718705347706983),(295,819750800901554279),(299,8449568162991865888931),(302,76472712416232191306178581),(304,6973684506513594531964),(305,64382716377393483383636101),(306,1017934476763349170),(310,70125113921492577663877265),(318,69218862292147422700216442),(320,8449568162991865888864),(321,9408803350728748122264),(322,34564086254850300066267488124841107589),(323,7010605019008362455194),(324,190835487593577634169932974801314183357422198263423078),(325,17047437516),(326,454917443333562373),(327,8744639491584524615813),(331,2324550987356571828230),(332,37782658537641903110135836),(333,139103590375597),(337,1139531116745236676),(341,105565734215744),(347,8117540287062253871261),(348,563005482315522054),(349,1148520721598849171),(350,628941851350155384352299843747),(351,16040419431),(352,14228660407),(355,71333560125763489614766213),(364,19344621101940865436352518),(367,160630891546953006664429045676600384307225),(371,1783494179163750429),(372,1143983031607271453),(373,328789163828887577),(394,11953940561512599298098),(396,103366241173544),(401,8389435460),(403,12027736550504988745796),(411,302077319260012413655057637382),(416,76775239019109756154749091),(425,1139516821147672745),(427,309515538777255958425651838982),(432,125906363785385),(433,328798509677707289),(436,1783450743219552262),(448,37782658402526766255284230),(450,8707894648066151055524),(452,130305349165154),(453,106115154419869),(457,102816619552937),(466,2535563673064669820937465579765785),(469,35738288988192),(477,89070240825411),(481,30529029805961730265759748),(482,108312768168068),(484,116009349562500),(485,124805442584708),(489,1459208065542299652),(491,1459221259950268420),(492,119989614136321549061472262),(505,3763460089245669244944),(506,179227241136199),(507,118211795820646),(508,14362935495),(510,131406874599526),(512,35666890761363059643064389),(521,37781736065329679256756230),(524,131407277744230),(528,267424065029818834691742171142),(529,119311307448416),(530,1783483732595408962),(532,1765436344710070278),(533,1805968741356404742),(537,1824016129241743426),(538,112710814679172),(539,6899897525270080618520),(540,120407396073604),(541,36225600897834802695527964326586613764),(552,574473397090681576128855122066),(553,124807925784678),(556,139103053717600),(560,117112149655684),(561,1841997538375368710),(562,1837526928123854914),(563,1769972933713297474),(564,32040076413534073833144348),(565,1071984269831225446),(567,15089873537195483340806),(569,563003284903239712),(573,2048766028281850064247838046617606),(574,59380137795601),(575,12396644407632368042000),(580,139100369035427),(589,1139532216055037976),(592,64878099054599),(593,1139532216323973298),(606,237704134358433848958984093720),(609,14647012061240600272902),(610,4353854987594686259231),(612,119311441764448),(615,89070240825369),(618,119311307055200),(619,139103053258848),(621,119310501748832),(623,977398780306587745),(624,1139532214645030940),(631,56826376431345803499552908),(632,262470491963644309505084358662),(637,8389353501),(639,53331481591837),(644,121510733455456),(645,139103053766752),(649,121510330736736),(650,121510330343520),(651,139103053652064),(653,120960776274016),(657,139101979648157),(658,9298154428527721807969),(661,866593694353625057942997024790),(663,139103052759068),(664,139654957015197),(667,215421515808933400127878594564),(671,120960775880800),(672,120960239009888),(676,8449568167940607778918),(680,55531981414441),(681,2190755281858463900940390925271046),(683,11145265872911521317956426186954280307859061260292),(686,15235047526),(687,128108474212454),(689,17047724189),(691,463922444504809545),(694,55529901039657),(701,7181475876),(713,128106594902118),(714,495449290224181289),(715,131406874861670),(716,128108473950310),(717,125906363785349),(718,7010586999660775391376),(719,1031441426146426982),(720,8781668110260619231334),(722,115460667629670),(724,563005483590893597),(725,855784545454309478),(727,16040583271),(728,8449369985366539518054),(731,8449590678241492107427),(745,5111694639100732618942580056457349),(749,59380808933417),(750,531481387455733807),(751,1648378493627318318),(752,1031433177661751398),(753,125906632220845),(754,16040444007),(757,68726724927524),(764,1031441426414936227),(765,250083837167232510801697964038),(790,563009333827960868),(795,1139531665762648237),(800,32039744327097051387052036),(802,247607956609005874137090015236),(803,17047134377),(804,14499438098204019703812),(806,14647012050793696116740),(807,1338770269389075937576639440928772),(808,14610384323408709820482),(809,15089733908562725355524),(810,309512213456488770397886726150),(813,3252489),(815,3219725),(816,119687235224564391571881990),(817,3350797),(818,15053020601789300105250),(819,37782658402526765919739910),(820,106115154485421),(822,3763523139640452431888),(823,163418362088262686699541282820),(824,3252501),(825,3350805),(827,3252503),(828,653654103178505948025053118473),(830,563003283292266521),(832,3350811),(836,3219749),(837,3252517),(839,3252519),(840,14610384323408374276162),(841,139650259116164),(842,3186987),(843,1360506087170721459910534467597883427023618054),(844,139654957015227),(845,262463237301818387918158348292),(847,3187007),(850,8117414171978432225434),(851,3350847),(852,120960775757920),(854,1769956439830863876),(855,3252549),(858,3252551),(860,131403519107230),(861,119687235102965002542497798),(865,237698391407338813264566026246),(868,2760969),(871,104465886945443),(874,1139536614571597997),(877,139648849559684),(878,1026909785281298532),(879,729668911339962396),(881,16782842246766628977134978689918976006),(882,869297544232280160),(887,810737003167514676),(889,729666712316706840),(891,864780198695960640),(893,842268249416818790),(895,69218382631766610765037670),(897,115461271609446),(899,76773800155056507379228804),(901,68726255525917),(905,100066430959748),(906,1031432078418583654),(907,990911779286196428),(910,1062975417752035430),(912,14610114065644726231046),(914,1134996176338190460),(916,1338799982066081742430052236369926),(917,8080529691030267994269),(918,959370085192925212),(923,100616253915238),(934,8449568162992670687328),(935,3557007379),(936,3173047162755119988752),(939,97318390276254),(941,1139532216055365696),(951,7859042638813111222300),(953,1062975420436652134),(954,119860458913820),(957,17614238565688953697295518918458474502),(959,972865490711093381),(968,990909026882699396),(970,14610114065644726198278),(971,119860459012136),(976,30527812208255180518694918),(984,990909028560691332),(986,262470491963644302907209203716),(992,124259512311955),(999,2089338273013732066594577149198342),(1001,309507981847180732473360662534),(1002,119860459110452),(1005,309517049934530480010655236121),(1012,8412471988114417819676),(1014,37781367125934157930405894),(1015,14631403702),(1018,262470491963644311155090112518),(1020,124258908332195),(1025,837758600931737658),(1027,1783485382601162818),(1031,29318886388635601662541830),(1033,7859218299540953260168),(1037,120960574849203),(1039,16118228248875984687684932382610309126),(1040,119860459208768),(1043,29016617963676006952960024),(1049,2048763556633270175118262045745158),(1050,16783329051835726748712216444658647046),(1051,463897153052680200),(1057,100616455266451),(1059,14647012061241271173124),(1060,1139536611417333862),(1062,120409074065540),(1064,37783027526586366589157422),(1067,1026922973514604573),(1068,7859159754945290543251),(1070,76472417353963032892637212),(1073,1044959371652358246),(1074,55529297059881),(1075,76771401668432281521684505),(1076,1463728159052103746),(1077,32039854976034099578814468),(1080,138553096503420),(1081,8449595192838920413280),(1084,118761551593565),(1086,56523702313132271911280787),(1087,124259243827347),(1089,64877494984711),(1091,7379400247656378327068),(1095,436878302859436054),(1096,14094319715),(1097,8117553784117240676509),(1098,8117414164280642871429),(1102,119860459094162),(1104,8449599696438547857609),(1105,436899197472735261),(1106,1031433178601300070),(1107,8389492795),(1108,139104060186805),(1111,6899906537418279641241),(1112,64684394069654519379607574),(1113,3959857188),(1115,855784546461098086),(1116,864794494696235072),(1117,53330676531229),(1118,53330676531225),(1119,3959857172),(1120,55528894382121),(1121,95668317438089),(1124,121504424476780),(1126,67627213692964),(1127,1044931881915711525),(1128,120960776315027),(1129,17114341559),(1130,1360489753783627899612408929181094353632804868),(1131,118211795796064),(1132,139102919524565),(1133,35736879603737),(1134,56630218072111),(1135,982961267451935292378220634118),(1136,12617949331),(1137,972895731307823254),(1139,2089023),(1140,139102516519069),(1141,959377232891216025),(1142,125908175700131),(1143,1139527813981954144),(1145,116560380665964),(1146,68726658211932),(1147,139102986444981),(1148,959364587500781715),(1149,7416415369282788204646),(1150,309504959495729198902536282118),(1151,1139536614571606189),(1153,139103590260893),(1154,779215655408902277),(1156,124809067012292),(1157,139103590424749),(1158,120960977666261),(1159,17114341563),(1160,125906699329699),(1161,12617949353),(1162,869298094457823389),(1166,3556974611),(1168,4353895526037841027107),(1170,56631627382820),(1171,8560320698775009566884),(1173,8389361723),(1175,53330676506655),(1176,88521357598816),(1177,1139511323186798632),(1178,1062975417483559014),(1179,16980222149),(1180,37781367125941305494183942),(1182,140203705983159),(1183,531472589483319315),(1185,103366241132707),(1186,6936818042712450351248),(1188,9408663734191557648528),(1189,140200551833744),(1190,139103053250588),(1191,100617260548159),(1192,124809335472341),(1193,990909026748538976),(1195,140200283398294),(1197,783714856452989024),(1200,106114751766686),(1202,563003284097572889),(1203,846779546565206189),(1204,104466155479194),(1206,125356540403834),(1207,8449568162992805453977),(1209,1139536614571835605),(1210,8389361715),(1211,3557105699),(1212,855787295844180131),(1215,9408695226399170273315),(1216,69218862265128575325905029),(1217,59380540940324),(1218,38053472055057526437713285005703831625),(1220,97867407704196),(1221,108314177724548),(1222,95668317397088),(1223,1044961020785565733),(1224,8560320698775009304709),(1225,124259244089522),(1227,139102919499972),(1228,125908175700070),(1230,8389607525),(1233,68726725320740),(1234,1139516820879122589),(1235,8449626716386238996643),(1238,8560320698774203957381),(1239,328785314464317460),(1240,8744788135112649056320),(1241,19042721688422287906308102),(1245,9335119974268373672000),(1246,125908712857797),(1247,824254399589310608),(1248,6678482553739794333720),(1249,4362412064),(1251,35738288889881),(1253,118209782268051),(1254,53332488560672),(1255,106114550341785),(1256,1031427680909017261),(1257,53330676416541),(1258,117112149811369),(1261,108312969625746),(1262,463924643527991334),(1264,463914746849394727),(1265,53331213451272),(1267,1139511323186798761),(1269,8389435484),(1271,124258908332215),(1273,65288746582763206132047912),(1274,139652809531549),(1275,4362313745),(1278,8389435451),(1280,139102919499930),(1283,9335083949869669654697),(1284,59928820064288),(1285,454892702644117512),(1286,102816485318820),(1287,68727664812061),(1288,68725986779165),(1290,7248584771),(1291,53330676359197),(1292,68915265733147416218181735),(1293,76471642491565117270163481),(1294,14351864145614343290884),(1295,8117414164280441512081),(1296,10847144908894574551048),(1298,8117549279966917795987),(1299,1031443076219551877),(1300,17114292407),(1301,68725651185684),(1304,1139527816263868512),(1305,1139541012483850413),(1306,119860459274312),(1307,59380138057776),(1313,1148518520494489624),(1314,8744788135111843749940),(1315,57430728741688039790813192),(1317,8154447273364238590130),(1319,102266796220508),(1320,12396707466273219805200),(1321,14832083003),(1322,115461003173990),(1323,3556933651),(1327,12751929368),(1328,864793391425880128),(1329,855787295844049043),(1330,11073445941),(1331,864793387331919892),(1332,59380406329380),(1333,35738087579677),(1334,8449410519962276364451),(1336,104466155495590),(1337,14647012061240600199174),(1340,6494015113553259995281),(1341,17114259615),(1342,140200283398310),(1345,12148170884),(1347,4612122903327317114900),(1349,436889300727308313),(1351,119860459159610),(1356,262472608100405034160608231430),(1357,4362584105),(1358,12148088995),(1359,9371936884178422071453),(1360,1677885447),(1361,4612217497065594961970),(1363,16980344941),(1365,109406776270916),(1370,505136966904773384462115471384),(1371,67078128689202),(1373,103366241132677),(1375,35738087710761),(1376,35738087579673),(1380,139100905971740),(1382,12617965749),(1383,2147688455),(1384,328785315336847385),(1387,34636696854548),(1388,8389484645),(1390,53330676416537),(1391,53330676359193),(1392,139654957080789),(1393,1148524020133961894),(1395,1031445275444158675),(1396,26391030816776),(1398,12617949221),(1399,549471593689333786),(1403,120960709206169),(1406,531475889428029510),(1409,68727664771149),(1410,4501537023824492797987),(1411,328801260268757017),(1414,973040820109912611788609961990),(1415,14647012061240600240134),(1421,103916398608412),(1422,103366240993308),(1424,59380809375812),(1425,124259512262803),(1427,12282405028),(1428,851279846649954332),(1429,139102516641888),(1433,328791912003870725),(1437,1807965587151371051030),(1439,102816485318825),(1442,138550948839547),(1444,68726389776420),(1445,120960776315059),(1447,1139536064815923381),(1450,8389435428),(1452,16980222140),(1455,3578997142212260896793),(1456,4362280977),(1458,1139541012483932224),(1460,14362771575),(1464,53332622778400),(1465,240189082819596848264240037894),(1467,1031426580323385402),(1471,563009333827960900),(1473,463918595744276488),(1474,102266795630643),(1476,102266795630628),(1477,1024107),(1479,1031445275444158665),(1482,486444289657053225),(1485,106115154280476),(1487,8389435443),(1488,14647012061240264695814),(1491,139104060350560),(1493,53330676359185),(1494,68726255288356),(1496,121510330343571),(1497,8389402715),(1498,68726725288027),(1499,8389492787),(1500,17613609714419524723985938712654659590),(1501,972894631594270842),(1502,7231902892548143808645),(1506,8389238813),(1508,119989614136321549866778630),(1510,55529901039652),(1511,864791745782644800),(1514,32439150026777),(1515,17114292399),(1516,8560320691625230835845),(1519,125358956970084),(1524,14832083052),(1525,77077802619001077528715431),(1526,68726725287965),(1530,7896030720696392024215),(1532,13422567491),(1534,139104060088493),(1535,100617260679327),(1536,8707894651365021622436),(1540,118210789040275),(1542,824257699868868660),(1544,77076917049169904818954392),(1546,100617462063273),(1547,1031443076219551945),(1548,8080633274372057178252),(1550,4362559535),(1551,56630217924649),(1553,1031449123533430937),(1555,34636696854536),(1561,119988322805682997972582406),(1562,120410818715802),(1563,8389402701),(1564,68726255525965),(1565,68726255165481),(1566,8080529691580627828893),(1568,990909028023509125),(1569,1031445275242553477),(1571,252559716987517331320455872516),(1573,1139536614571483293),(1575,139103053717686),(1576,12617998517),(1580,7859236316688711655564),(1582,123615100264523036400721926),(1584,6510092305),(1585,463924093772177476),(1587,810740296265924657),(1588,139104060137645),(1589,1139540462862295213),(1590,4501537032623471943730),(1593,102816619479190),(1594,139103053717532),(1595,138553297174556),(1598,8389582949),(1600,1139528917520195737),(1601,837761893224742932),(1602,121510330073116),(1605,66800678661077631243796642),(1606,8560320691627646886052),(1607,139102919499845),(1610,105784588312519601408966686),(1611,8707894648615906992292),(1623,140200685797400),(1630,8707894651364685750405),(1637,9335083942722307203229),(1638,418878750978547782),(1639,139654957015228),(1644,139103590645965),(1648,139652541112473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ac0fb84f50709 0x234c00540159166 0x130c5c584248017 0x16ec00a404589f6) (w 0x2f1402240558c52 0x21648e869a808b 0x1f1204ec30111d9 0x186c212400b8016)) (q (w 0x177a087c619015f 0x5062b48b210a9a 0x15dc2b988630bdd 0x156c3fc41978b76) (w 0x15630e80548367 0x7a62f782a905b1 0x4920f8c61d0019 0x961e9802b004a))) (q (q (w 0x21ca107c67904b1 0x2c3d442218846 0x46432084ba8017 0x466204840d08ea) (w 0x1842116c2c10fe1 0x7044ad4237909a 0x8ee26b8c4a8473 0x1cfc3b08c810f31)) (q (w 0x262126c7a30f36 0x6e421442558d1e 0x139429d41a98352 0x13ac2b3425b8a7a) (w 0x205a12fc48f0c12 0x191c3f0835317aa 0x8ac00488d30ebe 0x2f5442b422b91a6)))) (q (q (q (w 0x9c663a863484cf 0x1d9a13fc59304d9 0xd9c00542939736 0xa864a68634853b) (w 0xd1a158c3c50afd 0x31a400542b58732 0x198c23242c18b76 0x17c216cc07b05a3)) (q (w 0xd4400541418282 0xc262e18a3685b7 0x6660cc82430dfd 0x2dfa192c4fd1605) (w 0x12bc25683cd09ea 0xcd621187d6865b 0x2a19dc5290989 0x2adc034421b8436))) (q (q (w 0x22721a7c0310c3a 0x183c24c849708b6 0x2a1a8cc17171e 0x289436e42138426) (w 0xd760bd8515112a 0x17ba1b3c06f0f8d 0x11e451b82a98552 0xaa42fa43738b86)) (q (w 0x111427682d08553 0x14e429e80ad003e 0x6b4092816702c6 0xfe42d88256803f) (w 0x2b624a849908c2 0x2a0b1cb8b09e1 0x1224005416791fe 0xb4621188a084af))))) (q (q (q (q (w 0x26b21bacacd0e89 0x1cfa114c2290abe 0xff45f543779536 0x30a1c1c60b08a6) (w 0x18ec20c83771382 0x1d0c1c18ae30e92 0x1d7c4a583790062 0x184c30a8755021a)) (q (w 0x131c2cb863a8187 0x18543aa860b0186 0x1d7c31f875f0c26 0xddc4e08b268187) (w 0xde41c6874910fe 0x18543aa875f14be 0x30e06180310e86 0x1604086c2250015))) (q (q (w 0x145c08342258b76 0xdb431a83778a16 0x2ee53580ba8707 0x1cf43a389f70f42) (w 0x17341b8835b0eb2 0xddc31886350016 0xdde3a486f10e96 0x1d0c1bb8caf0ebd)) (q (w 0x2a1bbc00b0706 0x148c55a438393ce 0x1cf41b78374872b 0xe0c39f82d313a6) (w 0xdf4394436f86ee 0x1cfc1d683a90596 0xddc0d886f10e96 0x19144bf884886eb)))) (q (q (q (w 0x1d2c16b85fb0eb2 0x2c128875f0de2 0xdf407880e91166 0xea41888379054e) (w 0x30c0d88375075a 0xdbc3a182ef06ee 0x15a42fe869686eb 0x19bc1e680d501a6)) (q (w 0x1d6408381fd132e 0x40c1b88ccb0b76 0xa4630800b0a46 0x1d2c188892f1166) (w 0x1cf417783770de2 0x1d0c06183750207 0xb3c1b440c386de 0x3184497836f8d76))) (q (q (w 0x30e061875286eb 0x1b52136c1f704d9 0x1d1c3a9800b0936 0x7cc14443a18186) (w 0x190c0a780930e7e 0x1cf40838a17092e 0x126c1ca8c6b0c6e 0xd6c1a489790ea6)) (q (w 0xe5c17f83a10016 0xddc3af80c30e8e 0x2a061c75f1486 0xdb400541f39216) (w 0xb0c0f7824a8513 0x7be53e893d0506 0x103c1e880b300b5 0x1ad432d83f50812)))))) (q (q (q (q (q (w 0x92e2f785f3100e 0x11a141c0c30e89 0x125447182c3982e 0x325429d4395899a) (w 0xede2db800a8743 0x2d21e0c515056d 0x1b2410740b585aa 0x17cc2e3840508fe)) (q (w 0x160205ac0b50be2 0x142c4dd43c786a2 0xdb61b68bfd0c6a 0x2a1e8c3e70789) (w 0xcc3c643c18782 0xf1425743d58fca 0xa5614a800a87b7 0x2a1f0c67301e5))) (q (q (w 0x22462c427984f2 0xd7e1af800a8113 0x2a1b5c36b0015 0xd94005435986b2) (w 0xb96172800a86cb 0x2a10bc2170015 0x89c00542e385c6 0x88e111800a844f)) (q (w 0x2a108c2110015 0x864005420b8416 0xd561aa800a8433 0x2a1adc35b0015) (w 0xa7c00543e98b9a 0xfae2e8800a853f 0x2a1f6c5cf0015 0xb84005408b8116)))) (q (q (q (w 0xdc61b8800a85c3 0x2a13dc27b0015 0xb740054087810e 0xa46148800a85bb) (w 0x2a13bc2770015 0x204005407f80fe 0x926124800a8103 0x2a1fdc9670015)) (q (w 0x287c0054405941a 0x103e457800a8817 0x2a20ac9610015 0x17e4005428f851e) (w 0x106e482800a882f 0x2a142c2850015 0x2a7c005441d92f2 0x110e4e8800a883f))) (q (q (w 0x2a222c5e30015 0x23a4005417b82f6 0x113e481800a8893 0x2a229cc8d0015) (w 0x2174005445590fa 0x1176424800a88af 0x2a22fcc6b0015 0xa6c005446d9266)) (q (w 0x11c636a800a8537 0x2a163c2c70015 0x1144005447f9822 0x120e5de800a88a3) (w 0x2a242c5d30015 0x250c0054487982a 0xaf615e800a8913 0x2a0b7c16f0015))))) (q (q (q (q (w 0x42c005448b9362 0x1236503800a8217 0x2a247c8950015 0x18c00544918df6) (w 0x124e38a800a80c7 0x2a24dc71d0015 0x1cac005449d8eae 0xa1e143800a893f)) (q (w 0x2a0a9c1530015 0x2aec00544a79302 0x1306334800a897f 0x2a262ca310015) (w 0x314005438b8716 0xade15b800a818b 0x2a263ca250015 0x23cc005406b80d6))) (q (q (w 0x134e65e800a89a3 0x2a26bc6e50015 0x28cc00544dd8c6e 0x13b659f800a89d7) (w 0x2a11dc23b0015 0x2914005408d811a 0x986130800a8a33 0x2a1aec35d0015)) (q (w 0x224c263400b86da 0x1486111846086db 0x148e17e82230f21 0x3c267c4cf0de5) (w 0x148418f4527802e 0x143400745218912 0x206c29084b08a53 0x14e62e18b7e8a5b)))) (q (q (q (w 0xc841118a830635 0xfa42c0454386be 0xd7c3ff4545821a 0x64293454786aa) (w 0x1d7c00487a48a4f 0x16e45774559905e 0x15c617780310c12 0x43a2b9c0330fe5)) (q (w 0xf642bac6911872 0xd6461e852687b3 0xf6648e83d88aef 0x2f5440b83530ff9) (w 0x3e4072811e8af3 0x3e617e844281cb 0xc6a1dbc213076d 0xf0c32245838512))) (q (q (w 0x43418e458583ce 0x2c9c3b3431d8efa 0xb2c41b4589821a 0xa9c19d84288b17) (w 0x163e37a83ad0752 0x9a22c8cabf0851 0x90c4a4804b05c6 0x127403180a88097)) (q (w 0x13c2031c14d029e 0xc720a6cbb31756 0x18743b382f7133a 0x2c740eb83550ed2) (w 0x1f41bd864e83af 0xcc39e8ac116c2 0x1db437a84b50ece 0x22cc45f802903c2))))))) (q (q (q (q (q (q (w 0x1f41bd86e284d3 0x1f639e891d1582 0x1df43b383010096 0x1db437a83f90bc2) (w 0x22cc0fb823d03c2 0x23ec03e426984d2 0x9a42cf877d0ece 0x12443b488b303ee)) (q (w 0x1ddc3b686f50f06 0x7843b581d70eca 0x9a624b877480fb 0x105c3b383010b4a) (w 0xc063bb88650efa 0xc763bb84570e05 0x1df418e8b550f01 0x1d9418087690426))) (q (q (w 0x7dc03e876103ae 0x7d41238766863b 0x1da4182831d04f6 0x157403e87610602) (w 0x108203ec1d70eca 0xb4c54d89c3146e 0x33c36f84d30b76 0x1ddc3b686f50cde)) (q (w 0x9443f481ff03f2 0x24402b8a2083eb 0x61432481bb0d1a 0x180417986850ca2) (w 0x2e2c1888a73075a 0x1db437a87811536 0xa6c3b581d70eca 0x1f40fa88bf0ed2)))) (q (q (q (w 0x1dc405281ff03f2 0x1fa43bb82d30b3e 0x7dc0eb876504a2 0x31cc3b340578ed6) (w 0x22fc4d7876901ea 0xabc3ca41bb8462 0x39c54d89c31866 0x15c02c82590376)) (q (w 0x167c3b8876d0dea 0x9443f4877705a6 0x1dac0fb81d70eca 0x229c11b876880af) (w 0x16ec3c0877508c2 0x126c22e899108a6 0x1f43bb80a50b32 0x11e42c7824a8377))) (q (q (w 0xdcc63081a910a2 0x11a4233886b123a 0x17fc30d84470f6a 0x267456c83230c5e) (w 0xc43b686f50b86 0x1e041ad872c83eb 0x307437142378eee 0x40c48e8ac1048f)) (q (w 0x8dc3b487830096 0x1db437a81f50f02 0x1d840fb80310eee 0x6ec3be820503fa) (w 0x7dc3b581d70eca 0x7d2025c0570ec2 0x1d9a081c77d03fa 0xd6c150404b8096))))) (q (q (q (q (w 0x544500877483eb 0x14bc2588a7b07ca 0x106c041424b8eee 0xdd45e4891d0e7a) (w 0x1da436f87830496 0x1d9c12182ff0606 0x1db437a845d0efa 0x1f43b581d70eca)) (q (w 0x12c30780570ec2 0x6ec01481028107 0xbb404187810622 0x1dac0eb87650096) (w 0x12e02b876103ee 0x16ec30884d308c1 0xc3c17686010c52 0x1ddc052829b0f02))) (q (q (w 0x12c459876900fa 0x7aa02bc1d70eca 0x1df40eb87650096 0x22cc3b4823700ae) (w 0x12e0eb87650096 0x2bf423484411999 0x1f61b0876680af 0x1ddc3c08c8508e1)) (q (w 0x82400180f28107 0x2774604877881e7 0x152c067864503c6 0x1bd404e86110dbe) (w 0x11c3b885610eda 0x9a43bb83e71316 0x276128877707c6 0x12342c0808f0f01)))) (q (q (q (w 0x154642408f8436 0x1ddc047860b0962 0x272047c07d0eca 0x22cc014808f07ba) (w 0x1d940258777117e 0x1de2047c76700fa 0x11a400e84e50ace 0x28ac31484f50b8e)) (q (w 0x18043bb876d1716 0x49a04ec3110c0e 0x252403686df00fe 0xbfc3bb840f0576) (w 0x27740f187b48207 0x17f430d830f0b8e 0x15c31589750c5e 0x2743bc80ef110e))) (q (q (w 0x1bd43b8804711ae 0x2e2c30987770eda 0x1cf43ed8281123a 0x1e0c0418b8b0206) (w 0x12c3b6808f0ed2 0x86c128876b0eee 0x11e3b3807d0eca 0x1dac0238a9b0ec1)) (q (w 0x1904551846480fb 0x7fc2e38587108e 0x2ba412c86a30d4e 0xdfc25e85530be6) (w 0x24463080b70162 0x23e0c28b8b05a6 0x17f405a85350c55 0xacc15782330b16)))))) (q (q (q (q (q (w 0x23c14b8c1f0bba 0x270c0c282d30c26 0x23c08a81ee811f 0x12c3b087670ef2) (w 0xccc37a876d0ed6 0x132416188d6811f 0x152c2ee829718c2 0x614047849513de)) (q (w 0x20c03e89c30f06 0x1d9c3bb86130666 0x1dac02580470ec2 0x4241ca407d8dea) (w 0x2afc56080528107 0x14e45981ff03f2 0xfc429989e1041d 0xb4c361893f0972))) (q (q (w 0x35406886131386 0x12ea047c3690cb6 0xf1a048c613110e 0x2441ee8c2309b2) (w 0x20c06880d50ef2 0x7fc029873d0cde 0x22fc45981f703f2 0x1bd43b3807d0ed2)) (q (w 0x1d843bb804b0eda 0x1d92023c76b008e 0x23b2023c0470b12 0x2e7c188407d85f6) (w 0x1dba041c0470efa 0x5840ee816f04c6 0x221c26c807311d6 0x24741f7873d0066)))) (q (q (q (w 0x1a3c3268099019e 0xdd43b0802903fa 0x1da443288bf1166 0x1534309876d0dea) (w 0x1ddc023877d0096 0x7d43b587650ece 0x323c3ba40998f02 0x2e9c2dd83eb0ad2)) (q (w 0x15343bb87810132 0x266023877d0096 0x159c25984c90ef1 0xc3449280e1079a) (w 0x13d427284e70c12 0x1ddc37a861b0c56 0x1df4025854d0c26 0x1df204ec083008e))) (q (q (w 0x2d604c80470b86 0x15a4317844708d1 0x15343b6809d016a 0x1d9404c8ad90096) (w 0x1de204ec0470efa 0x12cc1ff84cd0122 0xf3443585ff01a2 0x4c2b486291792)) (q (w 0x1ddc3b686f50ad6 0x2b64041804b0a9a 0x382009c0470efa 0x4c312800d11be) (w 0x30e45d9857509ea 0x11c3be83d90e7a 0x2744f586f50eda 0x11c3be87650132))))) (q (q (q (q (w 0x188c564872c801b 0x1da2009c00d0eee 0x260c45381f7080a 0x1e04023877d0096) (w 0x1df42e1800d0026 0x360098781008e 0x48a009c1f70255 0x2aac0cb40478316)) (q (w 0xa4c006404b879a 0x20e4328006801b 0x24632381930ff9 0x3204cc51709b9) (w 0x13043fe409d83a6 0x32048c091105e 0x1ce402240b58476 0x34604887e1109e))) (q (q (w 0x40e06881f3113d 0xd6c52580990515 0x2afc40b82ff08e2 0x2a6c4e183790e42) (w 0x213c39c84c3142e 0x34444f80910fc2 0x29a2081c103105e 0x226410080830582)) (q (w 0x1ff4068889f0206 0x32068c0910fc2 0x34441781038716 0x11240c841098ffa) (w 0x220400680910fc2 0xf9c440412781a2 0x20411380610072 0x30cc0c283688257)))) (q (q (q (w 0x22cc55f83ad1536 0x1ce40678455102e 0x2443f082d3109e 0x2e2c03486c28323) (w 0xeb454d889f030a 0x205c2778abf06e2 0x4ac0c886db02f6 0x28c05081c90102)) (q (w 0x3442787390156 0x29b2050c2d3022a 0x207a051c24504ee 0x2a6c0c286c3011e) (w 0x1822047cabf1166 0x161c30e812b8c82 0x17cc44f85c70b7e 0x2dc11d855304b2))) (q (q (w 0x1ce40478bab0162 0x2a6c0c2800d109e 0x22fc17782d3075a 0xc445981f903fe) (w 0x4ba047c0910fc2 0x8c412c804d19c2 0x16ac047888b0662 0x45405180a9020a)) (q (w 0xb4c54d83790142 0x2443f088b303ee 0x1b6c067866e811f 0x22fc0ff81f9011e) (w 0x45442787391166 0x23e04887e10d26 0x205c1ac817b0e0d 0x3454d8379011e)))))))) (q (q (q (q (q (q (q (w 0x9440628880811f 0xf9c00a40a1844e 0x1f8445388810b76 0x23c05088170122) (w 0xeb40ce844f113e 0x226400682d30746 0x42406887fd024e 0x23e4fa8880802b)) (q (w 0xeb440b819d083d 0xb4c427873900a6 0x3404887e1011e 0x34408480150ebe) (w 0x23e076800c802b 0x4dc098806d137d 0xba414c40a1931a 0x28e04887e1109e))) (q (q (w 0x12b4071898503a9 0x18a444085bb09aa 0xfe4452862b09ea 0x1dc25a803110c2) (w 0x226430e80910fc2 0x1ff4004882f0146 0x1de00a87a5113e 0x1dc058c96f1101)) (q (w 0x1e9444f80a31132 0x28203bc7fd002a 0x145400640a38726 0x220426a80a2816f) (w 0x543d28077102e 0x1ce400840778ffa 0x4604887e1109e 0xb4430589a708c1)))) (q (q (q (w 0x16b4440851517b2 0x1d7c1ff80111132 0x543d2889f00ee 0x18a44c78316818b) (w 0xc44440860107ba 0x16b4062800d01da 0x1e941ff80111132 0x1d7c04887e1113e)) (q (w 0x3fa008c01500ee 0x126c0cf812105be 0x18a459980510b76 0x18043038677108e) (w 0x2f141888a2b084a 0x213c39c80ed09f6 0x2e2c48e88610f4a 0x2443f080310022))) (q (q (w 0x5403b875f113e 0x9240e8841e80a3 0xfc402b892b102e 0xc4427801d1116) (w 0x3428a80910fc2 0x445c588610ffa 0xfe202bc051113e 0x145402b88a5003a)) (q (w 0x4400a87a50ffa 0x1464408051001a 0x26745e483cf015d 0x14444c81eb0646) (w 0x44430891d1716 0x1ce444f80770ebe 0x4604887e1109e 0x2b5c153853701fd))))) (q (q (q (q (w 0x2d844e383ad023e 0x3b42bc882f0356 0x19d400a80110f4a 0x2443f0891d0c92) (w 0x32028c84f0e72 0x7f400880510ac6 0x2443f08899040a 0x116422f881680a3)) (q (w 0x29a444082ef0b76 0x2443f08011061e 0x125c26a84ac80af 0xd6c22c84dd0516) (w 0x14402b40778022 0x1dc44040519132 0x23415e80da80af 0x23bc0508951047e))) (q (q (w 0x2204004845909aa 0x15c40b88b303ee 0x1e943fe80510ebe 0x2443f08011002a) (w 0x22041f48ba680a3 0x2b2008c0510022 0x90c05285491322 0x662028c8a50b32)) (q (w 0x22941fc84b50066 0x543d287fd00af 0x1e9411587fc80ef 0x23c40740ad802a) (w 0x1f8442787390a62 0x336414540af8122 0x1b6c1f3899715c2 0x2bc3af80e30682)))) (q (q (q (w 0x1ff404887e1199e 0x220400880150f4a 0x1de056882f00ee 0x99c41980330ebd) (w 0x333c224835b001a 0x1e943fe884f0e72 0x2184008882f002a 0x1dc04887e11132)) (q (w 0x269400640ad9102 0xe8c1a9855904ce 0x543d287fd015a 0x1de04887e100ee) (w 0x23ac0b080ab03b9 0xa9c0398a6b0bf6 0x136400688bb13a6 0x2ac34c88168157))) (q (q (w 0x213c39c85631102 0x1ff4004882f0022 0x1f8400a87a500ee 0x2c444c40ab8122) (w 0x543d287fd0156 0x203c417407780ee 0x3b45ea881706a6 0x213c39c844f001a)) (q (w 0x1e943fe80910fc2 0x1dc3af8011002a 0x341ad82668157 0x2443f08449199e) (w 0x2ac03b875f1102 0x341b2891480ef 0x1d7c04887e10cfa 0x543fe87a50012)))))) (q (q (q (q (q (w 0x2ae03b889f0022 0x227c008801510cd 0x1f84055882f00ee 0x103c36d40ad8122) (w 0xd5c40b806b015f 0x204c44c82e9001a 0x213c39c807312de 0x1f8403b889f0022)) (q (w 0x1ff4056875f0122 0x120a058c0150f4a 0x204205877f0952 0xd6412486db0392) (w 0x7c440b840f028a 0x2c4430884f0e72 0x227c3fe80150f4a 0x2443f0801100ee))) (q (q (w 0x2ba062c0ad0ebe 0x15440b40af894e 0x38c63180af079a 0x21840628899114a) (w 0xcc05884b507f2 0x543d280ad0ebe 0x227c055882f0ffa 0x2443f0801100ee)) (q (w 0x11cc153877a80ab 0x274c45d85010c32 0x1540068a0f0362 0x1d7c01980b110c2) (w 0x1ff44278739015a 0x2ac41780150f4a 0x220403b889f0022 0x560bd800c8023)))) (q (q (q (w 0x3202ac4490019 0x734006407786ca 0x142c5b286328123 0x255c00840ab8c6a) (w 0xa2450887a2815b 0xdf447e40af9652 0x1be43c78b290f46 0x1e244f98b268163)) (q (w 0xea439f819d09aa 0x2ca43cc80b1138e 0xf12057c289015e 0xd543c5407d80fa) (w 0xd7c3c640af815e 0x142c3cb40af815e 0x3165d8836c8163 0x42067c02f0f19))) (q (q (w 0x18fc00840d18c7a 0x116426a871681b7 0x3b405b801c81c7 0x4162aa892081ff) (w 0x146a084c0ff0621 0x49e28984ab089a 0x32097c8e70021 0x144400641378a1e)) (q (w 0x156c10a8926828b 0x6460bf800c830b 0x320c9c3970021 0x14242564197987a) (w 0x14820ccc49709aa 0x420cfc4ad1696 0x187440841bb921e 0x74e24e82c6839b))))) (q (q (q (q (w 0x18743978845066d 0x19fc5b0842a83af 0x112c23441dd827a 0x77419e41ef914e) (w 0xdf4177800303ca 0x39c45f400386f6 0xc42001c0030c8a 0xc0eec2ef01de)) (q (w 0x56430e872f108a 0x2120f8c1d71166 0x774304833d03ce 0x211431584e909ce) (w 0xbbc30e80310e5e 0x75c459837b0862 0x341ac835c810b 0x2b7c1d6819d0356))) (q (q (w 0x204443d84e305a6 0x74c36e41d7810a 0xd641ae84c70382 0x13ec27a800d02f6) (w 0x18a42dd862b1766 0x20443cf861b09c6 0x21643d808503ae 0x26c15782eb14a1)) (q (w 0xf458786c70f2a 0x9441698a9b1386 0x7423f41d396c2 0xdec00887890f16) (w 0x3fc15b8c82803b 0xa5a0ebc7990992 0x45400e86f916c2 0x139427384b901f6)))) (q (q (q (w 0x13d43cc81d70f36 0x74c27d800d0c56 0x10b45d9861b0062 0x22fc5dc833c83bb) (w 0xda45d081dd05de 0x75c3cd84b901f6 0x4543cc86f9003a 0x2d8427d800d0862)) (q (w 0x139427384e909ea 0xc40e9891d0c56 0x762168bb30c36 0x82413a86950d0d) (w 0xcf41bd80ef03ca 0x10c417788b3117e 0x26740e9862b09d2 0x3ee2168bb30c36))) (q (q (w 0x1a1c04a869f06fd 0xc3c0f382090c8a 0xdfa0ebc0310c12 0x25634f8a1d012a) (w 0x1c8c44180ff0e4d 0x163419341dd8062 0x12e402f85e90bda 0x62461386b7075a)) (q (w 0x7743278653034a 0x25432b86ab07ae 0x75c30282f10196 0x24740188b6101de) (w 0x17c55089b280bf 0x13942738b61084e 0x26740e986290c56 0x3ec2168bb30c36))))))) (q (q (q (q (q (q (w 0xabc2c6849a80bf 0x16ec00e805f0136 0x21431483110c0a 0x256018861b133a) (w 0x12dc11a858d07e5 0x1e543a884110d1e 0xe9c16785e90bda 0x49409081a5012a)) (q (w 0xbc43228023005a 0xc4418b8aa10c0a 0x18ac27284e716c2 0x26740e98629123a) (w 0x10b45d9861b0062 0x2e844238b048047 0xb3c0d287950c9e 0x2d8421683a70752))) (q (q (w 0x8c0ee80ef09ce 0x186c018862b09ca 0x191418740959766 0x126c2c686050aaa) (w 0x7402f809b055e 0x8c07781dd012a 0x247431485bb03a6 0x2674042862b09ca)) (q (w 0x186c21680311766 0x15946368468803b 0x2b6431586290b92 0x11a422383228047) (w 0x8c30d85c30c5e 0xc456c8159061e 0x8e5cf8311011e 0x8c02fc3bd0645)))) (q (q (q (w 0x6dc56783d88047 0xd3a011c05f0046 0x17e217871105de 0x1142042c5ad17f1) (w 0x5ec1ac808514c6 0x270c3c7805f1002 0x6dc1bc800d16c2 0x8c42288bd02ae)) (q (w 0x123c1dd405f9072 0x2ada042c17b06b2 0x256018861d05de 0x2161ac88590109) (w 0xeb418885ed176d 0x20f40ce84090232 0x108c26480851062 0x438883bf0782))) (q (q (w 0x200421783bd000a 0x17c28a8031012a 0x1a24214405f9072 0xc5c56b82a70412) (w 0x3b446d89c7075a 0x2d8402f800d0356 0x1400087110046 0x1631d80108003)) (q (w 0x17e55f892f0299 0x21645385c90b82 0x26e18b80d9061d 0x13ec56c8c3905b1) (w 0x36613c82b48197 0x56a07dc3590019 0x4663f880111452 0x1ed20a6c8d30021))))) (q (q (q (q (w 0x3120abc0f101d2 0xd8c42f40c5860e 0x121413c88c282b7 0x12120ebc087052a) (w 0xd141a18871050a 0x31439280871832 0x36400841dd82f6 0x13720fac0a901b3)) (q (w 0x147431842098a3a 0x152107c52707d6 0x13140e142158356 0x2dc4094422b8892) (w 0x1b8c560818d0456 0xea41d68acf059e 0x24745348a150402 0x85428686310b76))) (q (q (w 0x52403584388253 0xe8425a84f309be 0x187c0f086d91532 0x22cc001864f08c6) (w 0xdc408588111582 0x3bc07688d9001a 0x211424b84e3101e 0x270c3cf8b610e5e)) (q (w 0xeb4167812907d2 0x83c28686310752 0x99a001c283042a 0xc224800d098a) (w 0x1434141863107d2 0xfb42934003841e 0x2a84059829680d7 0xa9c177812515ae)))) (q (q (q (w 0x6ac07689c70622 0x46408a80028167 0x6ac05983ac824b 0x3040ee83468167) (w 0x50c0bf81df0192 0x31dc2bb86a50116 0x20543fd835905fe 0x3408c81150746)) (q (w 0x2b0412388b28183 0x212c39a831101ce 0x32617781250046 0x39e2478bd70471) (w 0x5ec08584c70e4a 0x1454064881506b2 0x494059800d0232 0x302064c0230022))) (q (q (w 0xde416481250046 0x3060db83ad0752 0x141c094c43d0a4d 0x1b3433080b904b6) (w 0x22cc0fe8bc90c9e 0x247408a80c1125e 0x6dc1d683a9054e 0x1cd4425880f01de)) (q (w 0x22ca05cc1250046 0xa9c48e892f0dc6 0x212c0db83ad0752 0x42a060c0230e6a) (w 0x143c060881506b2 0x46401180c90172 0x8e09280b3001a 0x127c60c8c410db9)))))) (q (q (q (q (q (w 0x143c1ac817b14c6 0x3402981f08173 0x1cbc4228bb30166 0x3060928023112e) (w 0x2240be818f03ad 0xd6414f8bdf08b6 0x2b7c3cf4089810e 0x1b7404482190193)) (q (w 0xd640bd8a630172 0xde416480c11022 0x4640db88bd075a 0x49401180b3001a) (w 0x31407386dc8113 0x46428a835902f6 0x4f434086d08173 0x79419e84e90a0a))) (q (q (w 0x229c07786450896 0x22fc02988b31256 0x204430e82ef1582 0x225c044891d0172) (w 0x494011872f108a 0x8e059800d0022 0x13d428a808f1455 0x8c2118b8e80a7)) (q (w 0x28d2044c11900a6 0x8c259890d07c6 0x23e044811900a6 0x2e630584a50b01) (w 0x156c4de814f09e5 0x14c258861107ce 0x22445f880505da 0x18a42dd808f0172)))) (q (q (q (w 0xc5c0fb83110c02 0x2012047c1190046 0x75423484c71256 0x30600685bb0b8e) (w 0x304317812908d1 0x740768053022a 0x23c0e987931716 0x22400080230232)) (q (w 0x229c0bd88048183 0x1c640f087b50b8e 0x42e0f7892a81cf 0x39c06081c5100a) (w 0x3bc006801d1716 0x2474000808f01da 0x226044811900a6 0x30d4258814907a1))) (q (q (w 0x4640298023092e 0x18a42e38468811f 0x3065c5860112ea 0x3bc0e287090c89) (w 0x42c0608311061e 0x23c0f08b8b03a6 0x4011856109c6 0x3408c8053123a)) (q (w 0x12e41fa408f8166 0x18ac35a85dd0bfe 0x10942c284f10266 0x1044021847508d2) (w 0x69408d8117081a 0x2d8448e83ad074e 0xc4407781d31716 0x23c0358385079a))))) (q (q (q (q (w 0x8c08c8053022a 0x74060830f03ee 0xc400080890166 0x10c23a865481cf) (w 0x69408d840d0822 0x20344ee89348237 0x79c1e284c70f16 0x2b3c32281e103c6)) (q (w 0xf341f380e70236 0x3bc0fb806b070a 0x42c1888109061e 0x745c581d30182) (w 0x40118561022a 0x3408c8053123a 0x7604780890166 0x2e2c56f83a502d5))) (q (q (w 0x22f456e82a716c2 0x22f2000c001003a 0x175c068401d825e 0x123c06287908047) (w 0x2222029c17b06b2 0x45c2ff86210a56 0xbbc45f83370212 0x118c36c8053102a)) (q (w 0x69428a87351096 0x3409282cf033a 0x4644e383a70752 0x740188b610002) (w 0xa40794001825e 0xc4418786710d16 0x76177800106ea 0x70a029c4d50965)))) (q (q (q (w 0xdc41ad800d017a 0x23e08c88228113 0x120a01dc0bf0075 0x412e407f80fe) (w 0x2f62dd84d08167 0x54a05fc0a50451 0x19413140c1860a 0x39e1de886a818b)) (q (w 0x286a077c61f0ae1 0x185c12f40f38002 0x42e49786ba8213 0x4208bc38d0021) (w 0xe7c008411b870e 0x4a61ce8010824b 0x42099c38f0021 0xe6c008413d8722))) (q (q (w 0x461cc80108293 0x320a3c1470019 0x50c006415382d2 0x5a60b6800c8287) (w 0x320a5c14b0019 0x22c006416b8a3e 0x5b60e5800c8117 0x320bdc1c90019)) (q (w 0x21c006417f839e 0x206040800c810f 0x320c7c1bf0019 0x74400641a5837a) (w 0x6fe0e0800c837b 0x320e0c3710019 0x5e400641c386d6 0x5f60be800c82f3))))))))) (q (q (q (q (q (q (q (q (w 0x320bbc1770019 0x5640a8400d82ea 0x5560ac815482a3 0x155a0acc1590a49) (w 0x6f44a24175956e 0x17bc2eb8004838b 0x1aa40df80a88393 0x16bc06d41bf8a7e)) (q (w 0x86437b41cb800a 0x2a20e8c20b039f 0xde406841d382f6 0xf3415141d58bae) (w 0x75e2dd8b65172a 0x342011c0230bdd 0x52c1a641dd8326 0x30607d827b0182))) (q (q (w 0x64c0ee82bf068d 0x78e05b84b283bf 0x24320f2c1371219 0x86c2be41e78a12) (w 0x171c46a41ef8b76 0x11c441686291716 0x206438684f509ca 0x325c4cc41f19052)) (q (w 0x20b2107c47107d2 0x23c0f8820f1456 0x1ffc30082ed1052 0x6420f8c31105de) (w 0x3ec040821589ea 0x114328862b0122 0x8a640c870d1716 0x8a4416820f011d)))) (q (q (q (w 0x3f403a81810152 0x19d40f884b901ea 0xbbc17987ff0c92 0xc4417686010c0e) (w 0x7fc0fc882914e6 0x1c3418b81f70402 0x1d608a80311032 0x804414829b14cd)) (q (w 0x23c27a8af681fb 0x209407e882d1456 0x1d63f2831700ea 0x3f61008ae71051) (w 0x116425989371041 0x26f20f8c4d511b2 0x20a402281e303ca 0x13540f8882d1876))) (q (q (w 0xba0f8c8190e1a 0x2064386882d008a 0x83c3ad8972841f 0x13d420088248453) (w 0x117c40389091326 0x3841e687e505fe 0x15b40eb808314d2 0x130c11488290402)) (q (w 0x83c01888190e1a 0x2e3c40e41d783e2 0x2f34010882913c6 0x12cc07e83cd0136) (w 0x1c340eb8c75095a 0x83c03a81151032 0x7040b3402183e2 0x1f9203ac2011052))))) (q (q (q (q (w 0x2e42698999179e 0x80441483e9014a 0x16ec53440b983ee 0x11c422f882901fb) (w 0x22cc17687ff0946 0x83c01080b9061e 0x2dc2564021811e 0x2cc22f40b989aa)) (q (w 0x1ffc18b80ed005e 0x2ce100830f05de 0x31d403a80f30c71 0x1dcc40e8b5f005e) (w 0x1d240598829011e 0xfa441640758042 0x1d401087490cfa 0x2cc1f4802e8167))) (q (q (w 0x804534402f80ea 0x16ec01788290167 0x52c279402f80ea 0x229c28480450ffe) (w 0xfa4245882d092e 0x20a401788190e1a 0x1d604785bb0166 0x160437b87c11379)) (q (w 0x3d40fb87e50e6e 0x2ce0528121062e 0x1bdc0a381c502f1 0x2dc07d87b10182) (w 0x29426980b301da 0x2e2c332812a8167 0x20941e6841108ea 0x7fc62e80ff0b02)))) (q (q (q (w 0x187445988bf03ee 0x2942b088190e1a 0x2cc3ff82ef12ee 0x1dcc40e80590062) (w 0x1d240178075011e 0x2d441640c18042 0x2cc3ff8bd50182 0x23c3b9881d00b2)) (q (w 0x1d401780210e92 0xa341528c46805f 0x18141798a0b15a2 0x1c34187805912ee) (w 0x80401087491032 0x382010c02f1052 0x20a410080210e1a 0x2040c84021805e))) (q (q (w 0x1d601a817c805f 0x2ce09e81330151 0x6400b83c907b5 0x2d628484d5001e) (w 0x1e7a010c0210f19 0x30637c878f0bf6 0x3ce0e180b7033d 0x4e1908013095d)) (q (w 0x15a207fc43f01cd 0x2a2090c3110c0a 0x103c3928161018a 0x1cc0fb8813011a) (w 0x1cd442f80e109b2 0x4ce26688888257 0x3320b3c1470691 0x278a032c0650902)))))) (q (q (q (q (q (w 0x147429440cd80b2 0x1f2430e8338838b 0x6440bb8b1b0272 0x12b440d8335006a) (w 0x22f40ce80b71886 0x183c17689c70752 0x4bc00083a3011e 0x1f1a01ac0010fbe)) (q (w 0xd60008035181a 0x137c23c84b50741 0x4bc4e341778fa2 0xd40478c7503af) (w 0xf4c59041f18746 0x18d40eb81c08453 0x2d3a01ac03503e2 0x23c40d83e51886))) (q (q (w 0xbec17e84cf0746 0x25b20f8c115006a 0xbdc3fd87e30c3a 0xbec17e84cf1886) (w 0xbe41d1808f022a 0x18aa0f8c1f1006a 0xbdc17c87fb168a 0x7140f8803509ea)) (q (w 0x133c0f883a3011e 0x45401a82fb05fa 0x71624b87d4806b 0xd220f8c0810151) (w 0x2f7a0a1c0fb0286 0x8ae31a8b59028a 0x225c1448acd0fed 0x50e0a481428467)))) (q (q (q (w 0x6620a4c1c30641 0x40447c8155141e 0x84440886dd0c3a 0x2c9c0e183550446) (w 0x4641198067159a 0x236c3cf406785ee 0x216a0aac0670eb2 0x1e7c079842306c6)) (q (w 0xbdc18f81f70eb2 0x19c08c81550386 0x1fdc03387590192 0x85c59387f680cf) (w 0x4a4194406780ce 0x4a60c9832a8193 0x2ca0aac6b901a1 0x5343fb423385ca))) (q (q (w 0x8de0a68828846b 0xeba033c7f700ce 0x21c36e42398166 0x5ac04581908477) (w 0x91605980da8117 0x542115c1c10455 0x13cc123c53f1262 0xd6c1f58bdf092e)) (q (w 0x13544778b2b174e 0x43ac887b08b2 0x8d441480670fba 0x4bc45d42498456) (w 0x8ac11a88290492 0x1dc01780b28457 0x20a404e887b016e 0x6fc211803a805f))))) (q (q (q (q (w 0xed416e81910a82 0x27443d80b7005e 0x8ea017c82900ee 0x3ec0bc8191028e) (w 0x27608c802e8077 0x2740dfc0b712a5 0xbc00087590122 0xeba017c0670fba)) (q (w 0x8cc1d9409185c2 0x1dc04ec16d0772 0x8ee09b8bde8467 0x20a403b808b0322) (w 0x20a4059808110f6 0x5fc122424981b6 0xa52122c8290492 0x5a40a9881b13b6))) (q (q (w 0x9e406c834b060e 0x22c11d4153883a 0x3ec12281190076 0x5540a9403b802a) (w 0x5ec0d280a90022 0x43ac80fb0076 0x91403381190fba 0x318455f81628023)) (q (w 0x2ecc00e84fd0306 0x1cbc30e82ef0c56 0xbc1158897108a 0x204403387dd048a) (w 0xbfc0ef40118022 0xbe0b681be803b 0xca407a82310439 0xee17f81930252)))) (q (q (q (w 0x225c422872f0089 0x4403387dd0456 0x7345dd41558f3e 0x8ac44b860f05fe) (w 0xcac07a81d882c7 0x2f142098379116e 0x94400888450e5e 0x216c00087590066)) (q (w 0x19c11588970fba 0x1d6443d84d502c6 0x55403387dd0002 0x135c13341638fee) (w 0x4403387dd05c2 0x58c41480090eb2 0x1b720b1c7f702aa 0x2820b4c20b0432))) (q (q (w 0x204c26d8169011a 0x43ac807310f6 0x1fdc0aa80670fba 0x64c538406782c6) (w 0x1fdc033823682ab 0x2fb4504853c80cf 0x19c28088290362 0x8d411588970022)) (q (w 0x642033cc3b0023 0x58e0a180d903e2 0x5a600a81470ddd 0xc8a0d2c8c90321) (w 0x23c26a81e3079a 0x70431a41bf8022 0x2aa0e6c7a30a5e 0x209a055c82d0382))))))) (q (q (q (q (q (q (w 0x45410081d985a6 0x2ae00881bf0156 0x1f7c0f1c1c11655 0x2ac04784d501e6) (w 0x2ae0df81cd037e 0x1f2c0e18aed16a9 0xf340fb8bac837f 0x6fa0e6c52d0642)) (q (w 0x2a2033c01100ce 0x19c416415382a6 0x704595808e80cf 0x70c0e6406780ce) (w 0x6420dfcc3b0e86 0x50c0548081037a 0x6f607d80d90323 0x2dc2e188a70f92))) (q (q (w 0x7c601a8c3b039b 0x7c4105c1c30635 0x23c05b81bf006a 0x6fe00880ab00ce) (w 0x766100800103b1 0x56a0f8c3770eb9 0x67c190842303ee 0x23c05b87df0386)) (q (w 0x78c0df81d903e2 0x440558067011e 0x1bc423d80e080cf 0x80400085510e96) (w 0x41b187d082b7 0xd4057831a833f 0x7660008787037f 0x1e3405581f18e7e)))) (q (q (q (w 0x1c34022406780ce 0x2e9a055c7cb1032 0x1f2c100808f01fa 0x42055c0ab105a) (w 0x144c05a40fd93d6 0x8760c9841c816b 0x8ae3ff854718a1 0x19c2e180ab114e)) (q (w 0x2c41642358022 0x4403380ab046a 0xb4c09783a68157 0x1f9c1c040ab8156) (w 0x18ba11ac7c70e0a 0x17c211bc5030b92 0x27f43a341d583aa 0xf3427a80528477))) (q (q (w 0x14e2e183230c5e 0x2b643da815714ad 0x199c0fe820509f6 0x14c0474157846e) (w 0x2c431a40538022 0x1e8204cc0af0132 0x1e8c04c8787025e 0x1be43c7806700a6)) (q (w 0x7c400880ab0f1a 0x244a033c0ab0f1a 0x18541ea40998386 0x1ec40b386f68157) (w 0x2c600a80fb0432 0x2dc1fd82ff0321 0x229c3ff87e501f6 0x4be04780110b86))))) (q (q (q (q (w 0x2d2c064c23f0191 0xae400840a18142 0x4be09787cb0e1a 0x170c45385471171) (w 0x19c097801102cf 0x275405a84ac825f 0x13544778246816b 0x99c3a4419188b2)) (q (w 0x13145b28a010322 0x1f2c04781e3174e 0x2e097882d0016 0x4be38682b90f95) (w 0x7d20f8ca790151 0xc620fac0fb0286 0x2802122c4bf1506 0x19a071c0e30322))) (q (q (w 0x2d604784d5016a 0xc8c4f583cd10f1 0x135405b80a08323 0x2ec05188148143) (w 0x212c39a87a113ee 0x4402987fb0142 0x2d41b3808f09aa 0x6f2029c00b00ce)) (q (w 0x28605b874705fe 0xae405083330475 0x121c3a140a18de2 0x14c3ae87450142) (w 0x14e0088067011e 0x28619183bd0b51 0x44047820b0399 0x2c02980350002)))) (q (q (q (w 0x17bc08285de8147 0x1b9c2038403040e 0xb40508c270d16 0x1fb417389a30866) (w 0x170c5e2832318fa 0x13ec56c87010f9a 0x41d689c7054e 0x22c2050c2510356)) (q (w 0x10a4276818d0312 0xef42338acf0222 0x8dc1d484f5079a 0xb3c16b89eb0646) (w 0x17fc30d861d0c32 0x6ac4ce83ad0bee 0x23c03380a30142 0x28600580530022))) (q (q (w 0x1f7c051c4870ff5 0x19c02980010142 0x131407140538016 0xdda033cba707d6) (w 0x14c0f1806703ae 0x1fea005c00b011e 0x5343fd40538206 0x2d65a2899c8143)) (q (w 0xecc1d881c70d71 0x1e00387c881c7 0x45c08d80b50021 0x2c05080db0016) (w 0x76c17283b88143 0x34205ac00b0166 0xa7400580b501c6 0xcba005c0a10016)))))) (q (q (q (q (q (w 0x1e32050c32917ea 0x5ec0fa40b5841e 0x38e08c878c81a3 0xc6c315861d0a8d) (w 0x14043f2812f05ee 0x2c00880cf105a 0x44c0308712820b 0x7d4040800d028e)) (q (w 0x3607d80150286 0x44617688c10f8d 0x44411a80d10019 0x1f1c43287e2801b) (w 0x340ad87428223 0xf82006c2350222 0xac1de84650a02 0x2f345d982f312ea))) (q (q (w 0x17042e488c1062e 0x1f52015c2010bd6 0x3441a4808b0296 0x44617f81931636) (w 0x2a1c0b280270195 0x30e416584f1030e 0x13ec47a83ad1756 0x9e28081b11176)) (q (w 0x9c08880850f91 0x4401587cd0e02 0xac3a140cb8016 0x2c008800d0196) (w 0xc6a006c105011e 0x206a015c2f906aa 0x15bc31683cd09ea 0x82c29181488197)))) (q (q (q (w 0x293a088c1c30912 0xac385811109ea 0x34047800b0022 0x10e40ac87908057) (w 0xde41958101086a 0x70c11182111176 0x2c5938acd05ee 0x34015808f020a)) (q (w 0x64c0a389688227 0x564042874682b3 0x122418f8223099e 0x1d2c37880270386) (w 0x3401582f70226 0x36082800b0022 0x13d419d81330965 0x22ec16586610e52))) (q (q (w 0x211c1e681b113a6 0x23045e6809b0c0e 0x8042a880e1051a 0x2c00887df0062) (w 0x9e3ae884b0e6a 0x98445d8101129d 0xbdc5668b270386 0x343ae80270ff6)) (q (w 0x36082808f0016 0xbfc068808b0f2d 0xbfc07d819701f6 0x237c45340278326) (w 0xae30e88b30aea 0x1e2a042c6f90f1e 0x1e1c3c48085004e 0x1e3c047878702ae))))) (q (q (q (q (w 0x1e8c008873f0df2 0x1e22013c00b001a 0x3401380af159a 0x1f2c508822a801b) (w 0x3400580cf0cfa 0x153c4348024804f 0x18b42b7856b09fa 0x3fc5bf4025976a)) (q (w 0x2165da853d11ea 0x6dc16981d50755 0x9c00580110b86 0x140407e4027801a) (w 0x1645238ad08117 0x20b456f800a8137 0x1e32013c027001a 0x3401380af83b2))) (q (q (w 0x9e0688162801b 0x1f2a067c1c109c2 0xbfc06740d190ca 0x1d243f280d10ffe) (w 0x33c0e082aa819f 0x20a067c00d0022 0x1f2c047817306b6 0xbdc2c140d18022)) (q (w 0x33c00680d10fca 0x3460c98196819f 0x2a07ec0030e85 0x23c0678055142e) (w 0x31d408840cf801a 0x4066478b9481ff 0x1f2c29681350641 0x18e42dd8b650202)))) (q (q (q (w 0x4a2080c1c118ea 0xc4c07a87e505da 0x3b41008083111e 0x2bb42b541058f96) (w 0xf0c3ad86390b76 0x13c38688a301ca 0x4a072c1ad09fe 0x273440e83f70996)) (q (w 0x19b2009c495035a 0x17d4154818b05aa 0x11e45458b710246 0x20941fb881d00b2) (w 0x164576898280b3 0x4c27a86390b76 0x41414480e5104a 0x340478101035a))) (q (q (w 0x2b7c067800b0022 0x1e5a009c0cf0016 0x11b43c4405987d6 0x38e00980e2819f) (w 0x180c3c581830d2d 0x4e40a5830d0bfa 0xf3403a81210ad2 0x7944cb81fd09b2)) (q (w 0x16ec02c8a6918c2 0x31d430a87870c72 0x188c12681c101fe 0x443c6873f0df2) (w 0x22441c4828e80b3 0x125c0a780610c72 0xd241a380a91916 0xfec10e82090f2e)))))))) (q (q (q (q (q (q (w 0x6043c5835b05fe 0xb3c16b80c10176 0xea41d6878906f2 0x6c400886f90f1e) (w 0x33c3c340618016 0x34071805900c2 0x4c3c6800b0e7e 0xe2006c013015e)) (q (w 0x4e0438219006e 0x1fa01cc4790391 0x183c23081f507be 0x16600a84d9065a) (w 0x1ffc02c80391039 0x4bc2e18749114e 0x1ffa02cc08f105a 0x20b440c870d0056))) (q (q (w 0x10142808a608057 0x20b402c82170132 0x442e1803880b3 0x7a42fa40618016) (w 0x21423b81b5034e 0x18b447a802d01ce 0x1d62e18bb516fe 0x179405382e304fd)) (q (w 0xfec05885d703ea 0x1f940c981dd05fe 0x18440e807509ea 0xc433e802b01f6) (w 0x23c38682510f96 0x44416800d00b2 0x4400681670016 0x2f241b7402b905a)))) (q (q (q (w 0x2e0c2b94059925e 0xb3c2f7805b10a2 0x196c51b847918c2 0x186408784cd01ce) (w 0x13f427b83bd040a 0xc8c0f586290322 0x170c128811913d6 0x1c2c04c836680c3)) (q (w 0x7b40ee406180c2 0x13f43a2874701ce 0x229c102861b0c32 0x17ac191862913d6) (w 0x229c3a3407f8b86 0x170c3858437014f 0x18403f8743042e 0xac005800d0022))) (q (q (w 0xc3c49f805880c3 0xbbc0188c610622 0x31845b9853a80b3 0x212c39a87a100b2) (w 0x11e446e83f10362 0x49424e81f080ff 0x7dc00280db058a 0x90c0aa88151166)) (q (w 0x16440a40058fbe 0x212c39a83f10076 0x2340e9403b8ff6 0x1cc47581f702c2) (w 0xec42f80e109b2 0x1cd404c87df000a 0x205201dc7fb0066 0x1f3c04f807f0256))))) (q (q (q (q (w 0x121c3ef800518c2 0x1fec01984b50076 0x23c3ae884b0e6a 0x34005801100c2) (w 0x1c446740058056 0xe43e880250b26 0x2862019c7cd0b86 0xcc5a4824f03ee)) (q (w 0xce006800b0022 0x94121859304d9 0x77401c85e50fa2 0x7d406c849d0066) (w 0x1f2400a80fb0286 0x259410587cd114e 0xd4000800d0b86 0x2c0088005036e))) (q (q (w 0x28c00640338056 0xcc01580010fbe 0xa2445c4005800a 0x210c0e888fa8057) (w 0x8645e740338486 0xf5201cc0c9011a 0xee3a4800d04a2 0x3245ff841b0151)) (q (w 0x90c306855d0796 0x17bc3ad8aa680b3 0x11e402c85a10bae 0x90c0198843103a) (w 0x12d43a4808f0fca 0x761ad801c8067 0x9bc42181e1039d 0x124118804d02ba)))) (q (q (q (w 0xfc44ee8b83079e 0xffc23c810918c6 0x153412880ab1032 0x1bda024c7e50022) (w 0xe4054816f018a 0x136403981611026 0x1ffc1778049103a 0xcc04f87e5003a)) (q (w 0xac3e5803b096a 0x14006800b0e92 0x2b4133401d811e 0x1f2c076811f01ea) (w 0xae0d687e50706 0x1404781c102e5 0x74002800d0056 0x21c426401d8016))) (q (q (w 0xae0a5802702fa 0xac013800f0f61 0x7041388118804f 0x2622015c01d000a) (w 0x313c00b800f05fe 0x2dc411440338a1a 0x194c5b987b50d62 0x83445b4039942a)) (q (w 0xfc021870505fe 0x13fc45180410072 0x29a410281fd0e9e 0x2bdc2dd8573142a) (w 0x1c20e80330c72 0xce104837904a2 0x5e00c80170875 0x180c01f80430975)))))) (q (q (q (q (w 0x13fc2b48a15106a 0x2bdc1e685bb0ae6 0x138c28689970c72 0x3c407481fd002e) (w 0xcc45f837d1166 0xb3c1d481190412 0xc40d883ad05ae 0xefc12a403386ce)) (q (w 0x1534250808906d2 0x143400b40398062 0x1f9c05d40178a3a 0xdc4c5403b8e0a) (w 0xec45b82431036 0x3a40fe8039002e 0x22fc1be88b301e2 0xde4019835b000e))) (q (q (w 0xea416482cf05ae 0x9441b38119075a 0xa2419040178362 0x18a00bc017042e) (w 0x7740ef841907fa 0xfec1a485270126 0x1ea019c193083a 0x4ec00f816501d6)) (q (w 0x5da00fc46509f2 0xb41e982a307fe 0x2c842bd8527079a 0x197c36c801f0b7a) (w 0xda421484630d5e 0x29ac1d689f7054e 0x82401980071176 0x3f401a87cd0e02)))) (q (q (q (w 0x46400181b109fe 0xf4c23c80228067 0x16f4590857b005a 0x118c357865f003e) (w 0xde41be83690852 0x27dc1d48007059e 0x13fc019835b075a 0x3f438087cd0f8e)) (q (w 0x5c0d881190006 0x1d1401a831e8007 0xc1c182170512 0x2c008802b002e) (w 0xe00e8005001a 0x163a280010f8d 0xec41dc817f0165 0x18b429a8024800f))) (w 0x51408184ea801b 0xc03b86330c6a 0xbc00300a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362510361),(1,1867968),(2,100067638968385),(3,106115489988636),(4,106115154387097),(5,1867872),(6,2535568626033900423583627601018905),(7,14631403653),(8,1867876),(9,6494015113551380783132),(10,12550692892),(11,15301836828),(12,14631403683),(13,125906229469331),(16,864783494277496885),(17,12751568976),(18,2535568626033900383047930406502425),(19,66498779310617695505031196),(23,959372833770438684),(24,974901),(26,12013019161),(30,11274821639),(34,4611983285142604193798),(35,427859558866821128),(37,8744788123561736405065),(39,184665178854596613),(40,1031441424938508390),(42,16980287516),(43,1031434278112927846),(45,9740061028098951421956),(46,9740205143287027277828),(47,2535563673064042631638959857672198),(50,61964864639088881522802821),(51,1139527813981536285),(52,2535563673063673692252786527436806),(53,130307497607320),(55,824257699197952052),(58,2535551293664240100667616305291270),(59,12953559068),(60,900812294115631236),(62,8449554649994765680772),(64,9731940380),(65,837725059585220637),(66,309517654545153866348049465348),(67,9463439388),(69,125352714969117),(71,1736896),(72,869299194304995488),(74,68723973513269),(77,470472529852061549302212984857),(78,106115489800220),(80,7896062248093343793304),(82,15369789542),(83,837753101964115992),(84,11678236816),(89,12953575568),(90,1135012670488444981),(91,121510329843740),(92,959382179619274780),(94,15906537653),(95,1031434827734229094),(97,139100503080984),(99,1031439775671165030),(101,7859119188460293627940),(102,436889300593090585),(104,8080520683831348838428),(107,144130033160716307),(109,190),(115,3911115109379162546180),(119,481930244065239066),(121,972894629647876124),(124,125906699329683),(125,12685107228),(131,119860458881048),(133,14610258191279907536902),(134,15369412773),(139,12953575607),(141,12953575611),(142,563003283292323869),(147,972894631594926176),(155,121510733455388),(158,12953575583),(159,22972247214591635689095172),(160,13503503106245048795182),(163,102814740275228),(164,12148047900),(166,1581239),(168,837756402512576541),(169,4320623719619147641698420482244636),(180,6899893016721308942364),(181,121510330736668),(182,106113677860892),(184,68726255484964),(186,1360506088001894692133352805952626029389463556),(188,990895282853199900),(191,106113677795356),(194,8560320691627378516131),(199,106113677910044),(204,120410818682976),(207,7379508313153626996761),(210,56825417110563833764479004),(212,14462684238689358585862),(217,125908175773859),(221,1581243),(223,815243895893196825),(225,12685058076),(226,959382732798328884),(229,103),(238,15973441719),(243,120411020501088),(247,1044961022799323245),(249,16980418753),(250,102816283754524),(253,59380406231075),(264,12148056227),(265,15369281699),(266,846764700271878172),(269,15369314469),(272,1031444725486919776),(274,1031448572636602477),(275,15369281669),(278,1736897),(279,869298094726373530),(281,12953264156),(284,869298093987987600),(286,92919941062758),(288,96218610196582),(290,12617949224),(299,16980025507),(306,1017934476763349170),(307,1026922973178863641),(318,69218862292147422700216442),(323,855786745484419226),(324,16980091061),(328,11879620749),(334,16980123837),(340,7248412719),(344,70126147164337937719640196),(365,12953559227),(368,12953460905),(370,12953460881),(388,563005485268672560),(394,11953940561512599298098),(402,68727664812109),(424,1067479020265447625),(431,12953559221),(436,1783450743219552262),(475,125908712718499),(482,108312768168068),(500,16980484325),(502,15906676941),(522,12953460894),(523,125908377247907),(526,104466222637219),(532,1765436344710070278),(540,120407396073604),(545,125906699329714),(546,15369461941),(553,1044961021927202980),(558,139103590228070),(560,117112149655684),(563,1769972933713297474),(565,1071984269831225446),(567,15089873537195483340806),(574,59380137795601),(584,102815679930470),(585,125907236102246),(589,129757741391974),(608,12953510069),(617,1062975421309165701),(618,119311307055200),(623,977398780306587745),(632,262470491963644309505084358662),(639,53331481591837),(644,121510733455456),(652,1067479020399394868),(659,14631403672),(662,990909029164744885),(668,68726255484996),(673,1581237),(674,1139536614974324917),(687,128108474212454),(701,7181475876),(712,118477128664698161379540998),(714,495449290224181289),(716,128108473950310),(717,125906363785349),(718,7010586999660775391376),(719,1031441426146426982),(749,59380808933417),(751,1648378493627318318),(802,247607956609005874137090015236),(813,3252489),(822,3763523139640452431888),(830,563003283292266521),(839,3252519),(854,1769956439830863876),(855,3252549),(871,104465886945443),(887,810737003167514676),(901,68726255525917),(905,100066430959748),(907,990911779286196428),(934,8449568162992670687328),(953,1062975420436652134),(968,990909026882699396),(986,262470491963644302907209203716),(992,124259512311955),(1001,309507981847180732473360662534),(1002,119860459110452),(1015,14631403702),(1018,262470491963644311155090112518),(1025,837758600931737658),(1037,120960574849203),(1062,120409074065540),(1107,8389492795),(1108,139104060186805),(1113,3959857188),(1117,53330676531229),(1119,3959857172),(1126,67627213692964),(1128,120960776315027),(1133,35736879603737),(1136,12617949331),(1146,68726658211932),(1147,139102986444981),(1160,125906699329699),(1173,8389361723),(1180,37781367125941305494183942),(1202,563003284097572889),(1221,108314177724548),(1224,8560320698775009304709),(1228,125908175700070),(1246,125908712857797),(1249,4362412064),(1253,118209782268051),(1254,53332488560672),(1255,106114550341785),(1257,53330676416541),(1269,8389435484),(1271,124258908332215),(1275,4362313745),(1278,8389435451),(1291,53330676359197),(1296,10847144908894574551048),(1299,1031443076219551877),(1307,59380138057776),(1321,14832083003),(1322,115461003173990),(1330,11073445941),(1349,436889300727308313),(1351,119860459159610),(1357,4362584105),(1358,12148088995),(1375,35738087710761),(1391,53330676359193),(1395,1031445275444158675),(1411,328801260268757017),(1414,973040820109912611788609961990),(1424,59380809375812),(1425,124259512262803),(1427,12282405028),(1437,1807965587151371051030),(1442,138550948839547),(1460,14362771575),(1467,1031426580323385402),(1474,102266795630643),(1476,102266795630628),(1477,1024107),(1494,68726255288356),(1497,8389402715),(1498,68726725288027),(1524,14832083052),(1536,8707894651365021622436),(1561,119988322805682997972582406),(1563,8389402701),(1569,1031445275242553477),(1575,139103053717686),(1584,6510092305),(1587,810740296265924657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa00ec1bb0105 0x243fd401f845a 0x18d40a68c4e8013 0x4a015c003053a) (w 0x243ae4013809a 0xc00f802b0f46 0x1e8c17083b08013 0x24133811b05b6)) (q (w 0xac00b87df0006 0x743ef4009803e 0x7c01580170012 0x22a2004c0030022) (w 0x13046274017817a 0xc00b800311ee 0x7608b86ce802f 0x5c00184c10ff5))) (q (q (w 0xb8439f40098012 0x5e03b809d000e 0x1dc0c7817f02a5 0x1dc08d83af0236) (w 0x1c2c00b8002803f 0x5e004800b0022 0xffc07384770045 0xf3c0d187f48047)) (q (w 0x8c3e88a37139a 0x206c17281f48047 0x1d4c27a83cd003e 0x8cc3a38171175a) (w 0x80408e82011166 0x4b426c80788057 0xebc20a81950262 0x20404380b302f2)))) (q (q (q (w 0x1dc27a82150fae 0xb612889eb02da 0x2ed447a80230a71 0x80c2e187cd0e02) (w 0x1f2408d850102e2 0xac3a1802d13fa 0xc0058011002e 0x105400340178012)) (q (w 0xec2003c077027a 0x1c1d9818f082a 0x8e001800780ee 0x5c004800b0cfa) (w 0x6d415484f08057 0x2ed4012800d0af6 0x4c377400d8b86 0x3d405089cb0246))) (q (q (w 0x5fc054859d047e 0x74048819d031e 0x1dc08a87c7022e 0x5c015878705c2) (w 0x1ab459040138006 0xaa400ec4f10852 0x35a016c1b50a6a 0xacc17a833f01a6)) (q (w 0x176c2f887b5055a 0x80c016801d059a 0x11f45da81fb001a 0x170c30e8627064a) (w 0x14ec1298046801b 0x50200ec1a70bea 0x39c37080f71676 0x25c0fd84670f6a))))) (q (q (q (q (w 0x132c5b4402d8406 0x47c06a84b30c12 0xf3409f82f501ee 0x80c016854f1642) (w 0x13d400681a7004a 0x7ec30e83250c4e 0x192006c5c3176a 0x5a4172808102fe)) (q (w 0x34411781f50faa 0x1f4400687c905fe 0x1c043e687d700ee 0x137c256400d8f8e) (w 0x19b423584b50c16 0x1f3438087f50bb2 0x26a012c5d707de 0x170c0d3801d0196))) (q (q (w 0x13d447a401d88f2 0x17bc00e87f5004a 0x2a2c1e785b30552 0xffc06684790612) (w 0x1f1c08b847d001a 0x4c1288bb50fae 0x1c0400880030b86 0xac00b81150f9a)) (q (w 0x1d2006c00b0012 0x440d68501139a 0x5c38080030746 0x24005800d0056) (w 0x170c4e680848027 0x6b4009801d809e 0x2c00b800d0a02 0x8e2006c0110012)))) (q (q (q (w 0x23340d280810522 0xd7c0a4816d03ee 0x4c26087448027 0x3400180110b86) (w 0x24005808b0012 0x341af82448027 0xf9429640038006 0x6b400e400d82d6)) (q (w 0x4c00180230a02 0xe008800b0012 0xa004c137151d 0x11e4025400b8ac2) (w 0x1e1c3e8849b0926 0x1d3428c40118006 0x4e00182210ee6 0x3e4221827d0e25))) (q (q (w 0x5e0018911021a 0x200c621800d0011 0x110c22280f91222 0x89431340098006) (w 0x9f43c883c509ea 0x3e422180090c3a 0x260018911021a 0x6ec5a2835f002d)) (q (w 0x70c004400d8f8e 0xc08681488013 0x125c591807c802f 0x264424984530a4e) (w 0xc08680a50b32 0x8e0df878c803b 0x7401188db0fc9 0x343e38017022a)))))) (q (q (q (q (q (w 0x142424b8264801b 0x3600687fa802f 0xc3b984d906a1 0xc0528c00803b) (w 0x6c54e82b08047 0x2942cc8991043e 0x150c3e3401b8006 0xb4c4e98008804b)) (q (w 0x1f8a004c7e50f12 0x1f9438287891272 0x111400484d501e6 0x943a2801b014a) (w 0x1fec00187c7001a 0x3624b89ee8013 0x146424b81370961 0x6e00183dd0ee6))) (q (q (w 0x42012c14d0011 0x1d0c4b2801b15be 0x7dc60040118f96 0x1ac24d8787033e) (w 0x2940088013002e 0xc3e58743006a 0x171c2df805e8023 0x175c0ee8a370f92)) (q (w 0x1f2c3ef87010b2a 0x1bbc20b87d48027 0x184428c849909a6 0xc05282ff001a) (w 0x294c57380b88037 0x135400d87c91272 0x743e88c670026 0x4403787870e02)))) (q (q (q (w 0x2401287cb0fbe 0x160400140118006 0x6e1f680028027 0xa012c57f0005) (w 0x2ddc001402b9322 0xce20b8002805b 0xa01ac9bd0005 0x2b9c0014037944e)) (q (w 0xee1db80028073 0xa01fc59f0005 0x2c18a40418abe 0x11e05280028087) (w 0xa024c5990005 0x2c0ba404d8b36 0x2e0058644809f 0xa029c7730005))) (q (q (w 0x6cc00140599332 0x18605f800280bf 0xa02bc0570005 0x84c00140638926) (w 0x1ae269800280cb 0xa037c49b0005 0x1174001407183e6 0x1d6086800280e7)) (q (w 0xa03bc3e90005 0x89c00140798436 0x1f62a2800280f7 0xa028c0510005) (w 0x614001404b8096 0x206063800280ff 0x202001c1ef0005 0x1fc030808188c2))))) (q (q (q (q (w 0x84404040418082 0x2c9a026c04d164e 0x134008406180ea 0xd401240098012) (w 0x2e405b80388023 0xd4259402589aa 0x1bc02580628073 0xb2400f87e28097)) (q (w 0x4c2dd8a37114e 0x12c3c480cd079a 0x1d1433e804708f2 0x1fac18580050fca) (w 0x46c143403f807e 0x1f8c00f8147060e 0x19403d88b30e26 0x19f43f2803f03ee))) (q (q (w 0x241858745000a 0x4f406f8150803f 0x142442680db09e6 0xac0088497002e) (w 0x1e2200bc0470092 0x1c140038017008a 0x2418580050fca 0x6ec5c44007803e)) (q (w 0x1c00287e503ee 0x1f9c31180090616 0x238412b83c4800b 0x143fd40078512) (w 0x1ac003807c800b 0x11c3e3800780ee 0x403887e4802f 0x160028745002e)))) (q (q (q (w 0xbfc0098a650059 0x16200bc3031316 0x1c23086ef0606 0x7e023807700d6) (w 0x7c01981c514a9 0x4a00fc047000e 0xcc00c401383ee 0x184400cc49708c2)) (q (w 0x5340024017802e 0x840288004805b 0xb60048001005a 0x5a019c0510041) (w 0x5e002804700d6 0x6c083800d014d 0x1402380170b76 0x5e016875d0012))) (q (q (w 0x20c402b8b070f1d 0xb61de83bf0082 0x1f34000814d1031 0x5c3a58005005a) (w 0xb6002801f002f 0xb4000814d0065 0x600280170186 0x2002c7cd0011)) (q (w 0x1f9c0044017803a 0x37c06e819a8013 0x2cc05489cf0872 0x1b4120823d0c22) (w 0x44139826b092e 0x124015807905c2 0x1e2400ec001008e 0x8c3e08438805b))))))) (q (q (q (q (q (w 0x9a01fc04700d6 0x6c31784f50a02 0xbb418740278b76 0xfc23081f70c22) (w 0xb6c20e802700d6 0xfe00080470236 0x2e2c61b8b45009d 0x2e2418881ff03f2)) (q (w 0x1c145d9803f170a 0x8a016c02d0062 0x16ec0cc88b303ee 0x43c5861d0c52) (w 0x11404a88008047 0xbc0dd80230e0a 0x76000801d005a 0x124400887c10789))) (q (q (w 0x124015807900c6 0xd40094023808e 0x1844176884d061e 0x54013806b08c2) (w 0x4e000804701f6 0x2d40098a170f11 0x1f8a009c01d0046 0x11c0248003114e)) (q (w 0x25403487d28007 0x2e2c61b87e3002b 0xc05a870518c2 0x2400e8013170a) (w 0x1e40f380108007 0x426a80470092 0x17c01b84388023 0x1fba009c4970f82)))) (q (q (q (w 0xd401d8461024e 0x426a801300d6 0x2fa438b401d808e 0x4c00e85bb0036) (w 0x4e00084d5008e 0x1e2c00ec8010089 0x66401c8a53016e 0x135400887050026)) (q (w 0x1fec00480010006 0x3a004c14d0007 0x184400c806b0036 0x3602382ff001a) (w 0x119c2ca82b30351 0x20044028a9b1386 0xbbc00a400f8f16 0x2e2c61b8bb3001e))) (q (q (w 0x8400b8c61007a 0x1840288005001a 0x1652007c0090006 0x35402e80ef0bbe) (w 0xa43748a2101a6 0x11bc32d868f1866 0x6e455f810b1166 0x205416988bf075a)) (q (w 0x3c39a884b0f46 0x240068021022a 0x1440008061000a 0x94000400f8006) (w 0x1e2c384801c8023 0x78446887908027 0xc3c005806b09ea 0x3a407885bb0c56))))) (q (q (q (w 0x1e3c37c88bf0c52 0xbbc00084d5008e 0x57c495400b8c3a 0x2c16988bf075a) (w 0x2c342c8400b8026 0xeb407481af0342 0x205416988bf05de 0x2c39a884b0f46)) (q (w 0x3c00880050042 0xc0288061001a 0x1603880038012 0x1f1c3c48a170041) (w 0x11c003807300aa 0x154000800500ce 0x16c20840078006 0x13fc357865b0086))) (q (q (w 0x22fc23c836901e2 0x1e4c1bd837d05de 0x6c450b88bb0f16 0x27dc01e8067001a) (w 0x14c02a8001022a 0x14019807300ee 0x60018007003e 0x4047814d0fe2)) (w 0x396 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h22 h27 h28 h30 h42 h44 h52 h56 h58 h60 h63 h64 h74 h92 h111 h117 h120 h122 h123 h125 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4051,(R u1 Z7 1),(R u1 Z7 1)⟩,Z879,Z1819,(R u57 Z2925 57)⟩,⟨⟨Z287,(R (R Z4139 u42 42) u63 63),Z287,Z287⟩,(R (R Z1073 u69 69) u117 117),Z2050,Z3449⟩,⟨Z522,(R u121 Z1276 121),Z2345,Z3903⟩,⟨Z705,Z1580,(R Z2592 u122 122),Z3978⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,Z1869,(R u57 Z3124 57)⟩,⟨(R u71 Z320 71),Z1129,Z2112,Z3608⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1340 u74 74) u92 92) u122 122),Z2374,Z3920⟩,⟨Z761,Z1603,(R Z2642 u123 123),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z950,(R u37 Z1907 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨(R u71 Z365 71),(R u71 Z1172 71),(R (R Z2219 u111 111) u123 123),Z3668⟩,⟨Z626,Z1475,(R (R Z2482 u111 111) u128 128),(R Z3941 u22 22)⟩,⟨Z788,(R u37 (R u1 Z1677 1) 37),Z2758,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z178,(R Z4113 u63 63),Z178,Z178⟩,Z1002,Z1957,Z3375⟩,⟨(R u65 Z431 65),Z1219,(R Z2275 u124 124),Z3820⟩,⟨(R (R Z673 u30 30) u142 142),Z1538,Z2541,Z3960⟩,⟨Z811,Z1754,Z2850,(R Z4033 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u22 22),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z291,Z4145,Z291,Z291⟩,Z1106,(R Z2060 u120 120),Z3489⟩,⟨Z529,Z1282,Z2356,Z3907⟩,⟨(R u7 Z722 7),Z1584,Z2613,(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4073,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,(R u37 Z1879 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1139 7),Z2154,Z3613⟩,⟨Z579,(R (R Z1389 u92 92) u123 123),Z2389,Z3924⟩,⟨Z768,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2677,(R (R Z4000 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4093,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u37 Z1911 37),Z3319⟩,⟨(R u71 Z369 71),Z1182,Z2250,Z3696⟩,⟨Z632,(R Z1496 u125 125),(R Z2487 u128 128),Z3945⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),Z2770,Z4018⟩⟩,⟨⟨⟨Z182,Z4118,Z182,Z182⟩,(R Z1017 u92 92),(R u37 (R u7 Z1974 7) 37),Z3385⟩,⟨Z446,(R Z1232 u120 120),(R u37 Z2285 37),Z3825⟩,⟨Z680,Z1542,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3964⟩,⟨(R u65 Z840 65),Z1760,(R u56 Z2863 56),(R Z4037 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,Z895,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z305 7),Z4151,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1114,(R u57 Z2080 57),Z3505⟩,⟨Z541,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2365,Z3911⟩,⟨(R u71 Z736 71),Z1589,(R (R Z2619 u52 52) u179 179),Z3986⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u37 Z1885 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z339 7),(R u7 Z1148 7),(R (R Z2168 u74 74) u122 122),Z3641⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1393 u123 123),Z2437,Z3928⟩,⟨Z774,(R (R Z1654 u92 92) u128 128),(R (R Z2698 u120 120) u124 124),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z156,(R Z4102 u63 63),Z156,Z156⟩,Z970,(R u101 Z1934 101),Z3325⟩,⟨(R u1 Z389 1),Z1199,Z2256,Z3749⟩,⟨(R Z646 u69 69),Z1528,(R u57 Z2497 57),Z3949⟩,⟨Z799,Z1728,Z2799,Z4022⟩⟩,⟨⟨⟨Z186,Z4129,Z186,Z186⟩,(R Z1021 u92 92),Z2011,Z3415⟩,⟨Z457,(R u57 Z1244 57),(R u101 Z2320 101),Z3895⟩,⟨Z693,Z1546,Z2570,Z3968⟩,⟨(R u65 Z853 65),Z1773,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R (R Z4041 u27 27) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4065,(R u65 Z33 65),(R u65 Z33 65)⟩,Z902,Z1865,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z315 7),(R Z4157 u63 63),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1125,(R u121 Z2100 121),Z3521⟩,⟨Z548,(R (R Z1336 u92 92) u122 122),Z2369,Z3915⟩,⟨(R u71 Z748 71),Z1594,Z2633,(R Z3990 u42 42)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4085 u42 42),(R Z87 u74 74),(R Z87 u74 74)⟩,Z944,(R u101 Z1898 101),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z344 7),(R u71 Z1165 71),(R (R Z2193 u44 44) u171 171),Z3661⟩,⟨Z599,(R (R Z1470 u30 30) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3937 u63 63)⟩,⟨Z778,(R (R Z1658 u92 92) u128 128),(R u37 Z2719 37),(R (R Z4008 u22 22) u42 42)⟩⟩,⟨⟨⟨Z161,Z4107,Z161,Z161⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z3352⟩,⟨(R u1 Z401 1),(R Z1203 u22 22),Z2264,Z3757⟩,⟨Z652,Z1534,(R u121 Z2516 121),Z3954⟩,⟨Z803,Z1749,(R u56 Z2807 56),Z4026⟩⟩,⟨⟨⟨Z190,(R Z4133 u42 42),Z190,Z190⟩,Z1051,(R u56 Z2028 56),Z3427⟩,⟨Z497,(R u121 Z1268 121),Z2333,Z3899⟩,⟨(R Z701 u74 74),Z1553,Z2583,Z3972⟩,⟨Z866,Z1813,(R u57 Z2920 57),(R Z4045 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4052,(R u1 Z15 1),(R u1 Z15 1)⟩,Z880,Z1822,(R u57 Z2926 57)⟩,⟨⟨Z288,Z4140,Z288,Z288⟩,(R (R Z1075 u69 69) u117 117),Z2052,Z3469⟩,⟨Z523,(R u121 Z1277 121),Z2349,Z3904⟩,⟨(R u7 Z707 7),Z1581,(R Z2593 u122 122),(R Z3979 u63 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4070 u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,Z1870,Z3158⟩,⟨(R u71 Z321 71),(R u7 Z1132 7),Z2144,Z3609⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1381,Z2375,(R Z3921 u42 42)⟩,⟨Z762,Z1606,(R Z2644 u123 123),Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z952,(R u37 Z1908 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R u71 Z366 71),(R u71 Z1174 71),(R Z2220 u123 123),Z3670⟩,⟨Z628,Z1487,(R (R Z2484 u111 111) u128 128),Z3942⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),(R u56 Z2764 56),(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z179,(R Z4114 u42 42),Z179,Z179⟩,Z1003,(R u37 (R u7 Z1962 7) 37),Z3380⟩,⟨(R Z436 u74 74),Z1220,Z2276,Z3821⟩,⟨(R (R Z675 u30 30) u142 142),Z1539,Z2547,(R Z3961 u22 22)⟩,⟨(R u1 Z814 1),Z1755,(R (R Z2853 u117 117) u120 120),(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4056 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R (R Z1841 u52 52) u164 164),(R u121 Z2942 121)⟩,⟨⟨Z293,(R Z4146 u63 63),Z293,Z293⟩,Z1107,(R Z2061 u120 120),Z3491⟩,⟨Z531,Z1288,Z2358,Z3908⟩,⟨(R u7 Z723 7),Z1585,(R (R Z2615 u52 52) u179 179),Z3983⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,Z912,(R u37 Z1880 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z334,(R u7 Z1143 7),(R Z2164 u122 122),Z3632⟩,⟨Z581,(R (R Z1390 u92 92) u123 123),(R Z2406 u63 63),Z3925⟩,⟨Z770,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2683,(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4099,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u37 Z1913 37),Z3321⟩,⟨(R u71 Z370 71),Z1187,Z2251,Z3706⟩,⟨Z635,(R Z1497 u125 125),Z2488,Z3946⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),Z2796,Z4019⟩⟩,⟨⟨⟨Z183,Z4120,Z183,Z183⟩,(R Z1018 u92 92),(R u101 (R u71 Z1988 71) 101),Z3386⟩,⟨Z451,(R Z1233 u120 120),(R u37 Z2290 37),Z3854⟩,⟨Z681,Z1543,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3965⟩,⟨(R u65 Z845 65),Z1761,(R u56 Z2869 56),(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,Z897,Z1855,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z306 7),(R Z4152 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1118,(R Z2086 u42 42),Z3506⟩,⟨Z545,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2366,Z3912⟩,⟨(R u71 Z739 71),Z1590,Z2621,Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z340 7),(R u7 Z1149 7),(R (R Z2169 u74 74) u122 122),Z3644⟩,⟨(R (R Z596 u74 74) u92 92),Z1447,Z2444,Z3929⟩,⟨Z775,(R (R Z1655 u92 92) u128 128),(R (R Z2699 u120 120) u124 124),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z157,Z4103,Z157,Z157⟩,Z982,(R u101 Z1935 101),Z3327⟩,⟨(R u1 Z392 1),(R u56 Z1200 56),Z2258,Z3752⟩,⟨(R Z647 u69 69),Z1530,(R u57 Z2499 57),(R Z3951 u42 42)⟩,⟨Z800,(R Z1734 u42 42),(R (R Z2800 u117 117) u120 120),Z4023⟩⟩,⟨⟨⟨Z187,(R Z4130 u63 63),Z187,Z187⟩,(R Z1022 u92 92),Z2022,Z3420⟩,⟨(R Z462 u42 42),(R u57 Z1245 57),(R (R Z2325 u111 111) u125 125),Z3896⟩,⟨Z694,Z1547,Z2573,Z3969⟩,⟨(R u65 Z856 65),Z1788,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4066,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z903,Z1866,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z316 7),Z4160,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1126,(R u121 Z2102 121),Z3524⟩,⟨Z557,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2371,Z3916⟩,⟨(R Z754 u111 111),Z1595,Z2636,Z3991⟩⟩,⟨⟨⟨Z88,(R Z4086 u42 42),Z88,Z88⟩,Z945,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u71 Z362 71),(R u71 Z1167 71),(R (R Z2194 u44 44) u171 171),Z3663⟩,⟨Z609,(R (R Z1471 u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3938 u63 63)⟩,⟨Z780,Z1659,Z2753,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z162,Z4108,Z162,Z162⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1939 101),Z3353⟩,⟨(R u65 Z424 65),Z1209,Z2267,Z3769⟩,⟨Z653,Z1535,(R u121 Z2523 121),Z3955⟩,⟨Z804,Z1750,(R u56 Z2810 56),Z4027⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4134 u42 42),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1054,Z2029,Z3443⟩,⟨Z500,(R u121 Z1270 121),Z2339,Z3900⟩,⟨Z702,Z1555,(R Z2588 u122 122),Z3973⟩,⟨Z868,Z1814,(R u57 Z2922 57),(R Z4048 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4053,(R u1 Z17 1),(R u1 Z17 1)⟩,Z884,Z1825,(R u57 Z2927 57)⟩,⟨⟨Z289,Z4141,Z289,Z289⟩,Z1103,Z2055,Z3471⟩,⟨Z525,(R u121 Z1279 121),(R Z2351 u42 42),(R Z3905 u27 27)⟩,⟨(R u7 Z713 7),Z1582,Z2594,(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,(R u37 Z1873 37),Z3166⟩,⟨(R u71 Z327 71),(R u7 Z1135 7),Z2145,Z3610⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1384,Z2379,(R Z3922 u42 42)⟩,⟨Z764,Z1614,(R Z2646 u123 123),(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z954,(R u37 Z1909 37),Z3317⟩,⟨(R u71 Z367 71),(R u71 Z1175 71),(R (R Z2221 u111 111) u123 123),Z3690⟩,⟨Z629,Z1490,(R (R Z2485 u111 111) u128 128),(R Z3943 u27 27)⟩,⟨Z791,(R u101 (R u65 Z1692 65) 101),(R u56 Z2765 56),(R (R Z4016 u22 22) u63 63)⟩⟩,⟨⟨⟨Z180,(R Z4115 u42 42),Z180,Z180⟩,Z1008,(R u37 (R u7 Z1971 7) 37),Z3382⟩,⟨Z441,Z1222,(R u37 Z2278 37),Z3823⟩,⟨(R (R Z676 u30 30) u142 142),Z1540,Z2548,Z3962⟩,⟨(R u1 Z817 1),Z1756,(R (R Z2855 u117 117) u120 120),(R Z4035 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4057,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2943 121)⟩,⟨⟨(R Z297 u69 69),Z4147,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1109,Z2064,Z3500⟩,⟨Z535,Z1296,Z2361,Z3909⟩,⟨(R u7 Z725 7),Z1586,(R (R Z2616 u52 52) u179 179),Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R u1 Z45 1),(R u1 Z45 1)⟩,Z913,(R u37 Z1882 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z335 7),(R u7 Z1145 7),(R (R Z2166 u74 74) u122 122),Z3633⟩,⟨(R (R Z593 u74 74) u92 92),(R (R Z1391 u92 92) u123 123),(R Z2408 u63 63),Z3926⟩,⟨Z771,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2689,(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,Z968,(R u101 Z1932 101),Z3322⟩,⟨Z386,(R u56 Z1189 56),Z2253,Z3745⟩,⟨Z641,(R Z1498 u125 125),(R u57 Z2490 57),Z3947⟩,⟨Z797,Z1712,Z2797,Z4020⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,Z1019,(R u101 (R u71 Z1997 71) 101),Z3390⟩,⟨Z452,Z1235,(R u37 Z2291 37),Z3866⟩,⟨Z682,Z1544,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3966⟩,⟨(R u65 Z847 65),Z1763,(R u56 Z2875 56),(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z899,Z1858,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z311 7),Z4153,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1123,(R u121 Z2093 121),Z3517⟩,⟨Z546,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2367,Z3913⟩,⟨(R u71 Z742 71),Z1591,Z2630,Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z938 u27 27),(R u101 Z1890 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z341 7),(R u71 Z1158 71),Z2170,Z3645⟩,⟨(R Z597 u92 92),(R (R Z1468 u30 30) u157 157),Z2450,Z3935⟩,⟨Z776,(R Z1656 u128 128),(R u37 Z2703 37),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z158,(R Z4105 u42 42),Z158,Z158⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z3328⟩,⟨(R u1 Z396 1),(R u56 Z1201 56),Z2260,Z3754⟩,⟨(R Z649 u69 69),Z1531,(R u57 Z2503 57),Z3952⟩,⟨Z801,Z1735,(R (R Z2802 u117 117) u120 120),Z4024⟩⟩,⟨⟨⟨Z188,(R Z4131 u63 63),Z188,Z188⟩,(R (R Z1046 u5 5) u22 22),(R u56 Z2023 56),Z3424⟩,⟨Z493,(R u57 Z1254 57),Z2329,Z3897⟩,⟨(R Z699 u74 74),Z1550,Z2577,Z3970⟩,⟨Z859,Z1791,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,Z904,Z1867,(R u57 Z3112 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4161 u63 63),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1127,(R u121 Z2106 121),Z3545⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2372,Z3917⟩,⟨Z758,Z1597,Z2639,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,Z1905,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z363 71),(R u71 Z1169 71),(R (R Z2195 u44 44) u171 171),Z3665⟩,⟨(R Z621 u5 5),(R (R Z1472 u30 30) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3939⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),(R u56 Z2754 56),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z163,Z4109,Z163,Z163⟩,Z997,(R u101 Z1940 101),Z3359⟩,⟨(R u65 Z427 65),Z1210,(R Z2270 u124 124),Z3773⟩,⟨Z659,Z1536,(R u121 Z2529 121),Z3958⟩,⟨Z808,Z1752,(R u56 Z2813 56),Z4028⟩⟩,⟨⟨⟨Z284,(R Z4135 u42 42),Z284,Z284⟩,Z1060,(R u56 Z2031 56),Z3445⟩,⟨(R Z514 u27 27),(R u121 Z1271 121),Z2343,(R Z3901 u22 22)⟩,⟨(R Z703 u74 74),Z1556,(R Z2589 u122 122),Z3974⟩,⟨Z873,Z1817,(R u57 Z2923 57),(R (R Z4049 u27 27) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z885 u22 22),Z1831,(R u57 Z2928 57)⟩,⟨⟨Z290,Z4142,Z290,Z290⟩,Z1104,(R Z2058 u120 120),Z3488⟩,⟨Z526,(R u121 Z1280 121),(R Z2354 u42 42),(R Z3906 u27 27)⟩,⟨(R u7 Z719 7),Z1583,Z2607,Z3981⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R u1 Z40 1),(R u1 Z40 1)⟩,Z909,(R u37 Z1875 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z328 71),(R u7 Z1137 7),Z2148,Z3612⟩,⟨Z577,(R Z1388 u92 92),Z2383,Z3923⟩,⟨Z765,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2676,(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u37 Z1910 37),Z3318⟩,⟨(R u71 Z368 71),Z1177,(R (R Z2222 u111 111) u123 123),Z3691⟩,⟨Z631,(R Z1495 u125 125),(R (R Z2486 u111 111) u128 128),Z3944⟩,⟨Z794,(R u101 (R u65 Z1698 65) 101),(R u56 Z2767 56),(R Z4017 u27 27)⟩⟩,⟨⟨⟨Z181,Z4116,Z181,Z181⟩,Z1012,(R u37 (R u7 Z1973 7) 37),Z3384⟩,⟨Z443,Z1225,(R u37 Z2281 37),Z3824⟩,⟨(R (R Z678 u30 30) u142 142),Z1541,Z2560,(R Z3963 u27 27)⟩,⟨(R u1 Z821 1),Z1758,(R (R Z2856 u117 117) u120 120),(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z304 7),Z4148,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1112,(R u57 Z2076 57),Z3501⟩,⟨Z538,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2362,Z3910⟩,⟨(R u71 Z733 71),Z1588,(R (R Z2618 u52 52) u179 179),Z3985⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4078 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,Z916,(R u37 Z1883 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z337 7),(R u7 Z1146 7),(R (R Z2167 u74 74) u122 122),Z3635⟩,⟨(R Z594 u74 74),(R (R Z1392 u92 92) u123 123),Z2435,Z3927⟩,⟨Z772,(R Z1653 u92 92),(R (R Z2694 u120 120) u124 124),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z155,(R Z4101 u63 63),Z155,Z155⟩,Z969,(R u101 Z1933 101),Z3324⟩,⟨Z387,(R u56 Z1191 56),Z2254,Z3746⟩,⟨Z644,(R Z1499 u125 125),(R u57 Z2493 57),Z3948⟩,⟨Z798,Z1724,Z2798,Z4021⟩⟩,⟨⟨⟨Z185,Z4128,Z185,Z185⟩,(R Z1020 u92 92),(R u101 (R u71 Z2000 71) 101),Z3412⟩,⟨Z454,(R u57 Z1242 57),(R u101 Z2311 101),Z3868⟩,⟨Z686,Z1545,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3967⟩,⟨(R u65 Z849 65),Z1765,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4064 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,Z901,Z1859,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z314 7),Z4156,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1124,(R u121 Z2096 121),Z3519⟩,⟨Z547,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2368,Z3914⟩,⟨(R u71 Z745 71),Z1592,Z2632,Z3989⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z943 u27 27),(R u101 Z1891 101),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u7 Z343 7),(R u71 Z1163 71),(R (R Z2191 u44 44) u171 171),Z3651⟩,⟨(R (R Z598 u74 74) u92 92),(R (R Z1469 u30 30) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3936⟩,⟨Z777,(R (R Z1657 u92 92) u128 128),(R u37 Z2706 37),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z160,Z4106,Z160,Z160⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z3351⟩,⟨(R u1 Z398 1),(R u56 Z1202 56),Z2262,Z3756⟩,⟨(R Z651 u69 69),Z1532,Z2511,Z3953⟩,⟨Z802,(R Z1737 u42 42),Z2806,(R Z4025 u42 42)⟩⟩,⟨⟨⟨Z189,(R Z4132 u42 42),Z189,Z189⟩,Z1050,(R u56 Z2025 56),Z3425⟩,⟨Z494,(R u121 Z1265 121),Z2332,Z3898⟩,⟨(R Z700 u74 74),Z1552,Z2579,(R Z3971 u42 42)⟩,⟨Z864,Z1799,(R u57 Z2919 57),(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,Z905,Z1868,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z319 71),(R Z4167 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1128,(R u121 Z2109 121),Z3606⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1339 u74 74) u122 122),Z2373,Z3919⟩,⟨Z759,Z1598,(R Z2641 u123 123),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z948,(R u37 Z1906 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R u71 Z364 71),(R u71 Z1171 71),(R (R Z2217 u111 111) u123 123),Z3666⟩,⟨(R Z625 u5 5),(R Z1473 u157 157),Z2472,Z3940⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),(R u56 Z2755 56),(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z164,Z4112,Z164,Z164⟩,Z999,(R u101 Z1941 101),Z3373⟩,⟨(R u65 Z430 65),Z1213,(R Z2274 u124 124),Z3774⟩,⟨Z665,Z1537,(R Z2537 u117 117),(R Z3959 u63 63)⟩,⟨Z809,Z1753,(R Z2832 u63 63),Z4032⟩⟩,⟨⟨⟨Z285,(R Z4138 u42 42),Z285,Z285⟩,(R (R Z1072 u69 69) u117 117),Z2033,Z3446⟩,⟨(R Z519 u27 27),(R u121 Z1274 121),Z2344,(R Z3902 u22 22)⟩,⟨(R Z704 u74 74),(R (R Z1579 u27 27) u63 63),(R Z2591 u122 122),Z3975⟩,⟨Z878,Z1818,(R u57 Z2924 57),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
