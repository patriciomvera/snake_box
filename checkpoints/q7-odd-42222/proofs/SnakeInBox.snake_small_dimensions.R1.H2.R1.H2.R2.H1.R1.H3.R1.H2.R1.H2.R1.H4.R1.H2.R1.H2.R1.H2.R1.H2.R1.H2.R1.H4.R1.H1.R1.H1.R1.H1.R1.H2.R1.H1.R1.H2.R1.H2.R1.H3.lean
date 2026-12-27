import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (lf 286739) (lf 125906229436549) (lf 6241755149) (lf 3326223)) (node (lf 647199) (lf 12819243183) (lf 123709622493337) (lf 12483354682)) (node (lf 47830836387863) (lf 104465886920854) (lf 130307766132933) (lf 12081004588)) (node (lf 14966579355) (lf 12953575585) (lf 7315529777) (lf 116561655005256))) (node (node (lf 2508919334607006007301) (lf 127005338443943) (lf 14295916691) (lf 3195179)) (node (lf 5436088337) (lf 3288703017) (lf 1567320846287601692) (lf 16912539772)) (node (lf 7896026205551489900678) (lf 16980074677) (lf 131407143526599) (lf 1474627)) (node (lf 106113677910169) (lf 125908377215173) (lf 679987) (lf 138552693194836))) (node (node (lf 1237127) (lf 128104984289447) (lf 990910679573217428) (lf 3342667)) (node (lf 12013707411) (lf 3691405347) (lf 123710025162911) (lf 125354526933016)) (node (lf 972861642219094152) (lf 1564735) (lf 4501501009324950700074) (lf 15033876534)) (node (lf 11208532131) (lf 1646665) (lf 68727732019293) (lf 11208532131))) (node (node (lf 110512261111941) (lf 216197523944275980) (lf 48934106603593) (lf 3252619)) (node (lf 117110136283283) (lf 99517749035156) (lf 7181475939) (lf 138548935098396)) (node (lf 14832378013) (lf 140200686117023) (lf 59930162339885) (lf 12885549120)) (node (lf 10773096719422698307588) (lf 119310502109321) (lf 3227907) (lf 10773096719422698307588)))) (node (node (node (lf 1335429) (lf 1368103) (lf 909391) (lf 3326231)) (node (lf 1302673) (lf 16040452267) (lf 1008925627905540248) (lf 13422362631)) (node (lf 84023517438318590189256710) (lf 549473243359494186) (lf 1062977070778040516) (lf 11543273516)) (node (lf 1318945) (lf 581699) (lf 60480387940400) (lf 138551887888456))) (node (node (lf 10000375941) (lf 127005875364007) (lf 1744981) (lf 3326271)) (node (lf 11879456905) (lf 4362477609) (lf 15101304989) (lf 92369177608216)) (node (lf 396334361072549908) (lf 12953493677) (lf 1071983720075411622) (lf 14362771542)) (node (lf 123705863938201) (lf 116561655931012) (lf 1728691) (lf 138552827412566))) (node (node (lf 22541666164741) (lf 1044931881915957412) (lf 1761367) (lf 3342673)) (node (lf 1220629) (lf 12282405043) (lf 123710025212121) (lf 94568469331996)) (node (lf 1270031589472165906) (lf 35738356211759) (lf 7315742765) (lf 105565599039546)) (node (lf 12013854883) (lf 48933166964745) (lf 68727664902236) (lf 12013854883))) (node (node (lf 110512261243017) (lf 15906218155) (lf 48934106505241) (lf 10201653272)) (node (lf 117108257235077) (lf 279253416822489110) (lf 15504023779) (lf 100066832859176)) (node (lf 2214846491) (lf 140200551866527) (lf 16913375404) (lf 125357211287616)) (node (lf 99517145063587) (lf 8560262138234951729288) (lf 3293443) (lf 99517145063587)))) (node (node (node (lf 89070240841860) (lf 88858040197222780681601030) (lf 123709085524113) (lf 3178789)) (node (lf 1433759) (lf 1450033) (lf 1826971) (lf 14228185172)) (node (lf 100615985504407) (lf 12819325099) (lf 1892455) (lf 117659287601196)) (node (lf 18143888220177) (lf 55530505183301) (lf 974947) (lf 1835087))) (node (node (lf 13221666949) (lf 1384489) (lf 414379549934632980) (lf 3211591)) (node (lf 14027202705) (lf 106114751783081) (lf 123709890928797) (lf 102264782405656)) (node (lf 88520954929301) (lf 16980123821) (lf 128108474212521) (lf 16912908412)) (node (lf 123708011454617) (lf 56630687899719) (lf 974903) (lf 16913268860))) (node (node (lf 40133852274697) (lf 32438613270563) (lf 4353827965996922093590) (lf 3244383)) (node (lf 15944596496389) (lf 12550856883) (lf 1013431976714764496) (lf 105563585773596)) (node (lf 837756402579759250) (lf 11732417495893935505438) (lf 8389501029) (lf 116560715481146)) (node (lf 1351717) (lf 396360752573235208) (lf 17114710238) (lf 1351717))) (node (node (lf 24740957921293) (lf 4228259887) (lf 5973286937) (lf 11275395112)) (node (lf 117110136348821) (lf 531458844581478422) (lf 1876069) (lf 109962437656616)) (node (lf 4228112407) (lf 9371810785588751483038) (lf 7449927727) (lf 13422362691)) (node (lf 99517413531813) (lf 876623) (lf 3227913) (lf 99517413531813)))) (node (node (node (lf 4630585349) (lf 96218610196643) (lf 5704933395) (lf 3162407)) (node (lf 2214731785) (lf 3288719401) (lf 51132995575837) (lf 1835143)) (node (lf 118209782145171) (lf 12953542813) (lf 531481387455791142) (lf 17047060524)) (node (lf 10625473221738958618640) (lf 55531042021381) (lf 1007699) (lf 2080847))) (node (node (lf 188423) (lf 26391030824968) (lf 121510599237829) (lf 3195211)) (node (lf 1812127763) (lf 797232803100295312) (lf 15101321431) (lf 10201194520)) (node (lf 88520954912905) (lf 16980025501) (lf 128108407095464) (lf 12214362166)) (node (lf 1335331) (lf 127008023060679) (lf 8389615723) (lf 17047535718))) (node (node (lf 84122371432581) (lf 95669055742114) (lf 972895731106496662) (lf 3211631)) (node (lf 10182728842672787832836) (lf 12550824083) (lf 1013431976446263456) (lf 116558702215196)) (node (lf 51129237069845) (lf 106115691372719) (lf 8389500973) (lf 138550948364346)) (node (lf 24741763391493) (lf 119311039013061) (lf 140203706269886) (lf 24741763391493))) (node (node (lf 95117487743109) (lf 7449600047) (lf 123709622509769) (lf 1474695)) (node (lf 1237015) (lf 855784546461073558) (lf 55531914428452) (lf 15033761832)) (node (lf 12819112095) (lf 35738289045536) (lf 17047609518) (lf 15301640259)) (node (lf 125906229469349) (lf 7315529805) (lf 3211535) (lf 125906229469349))))) (node (node (node (node (lf 9518817198302440767492) (lf 8412526040113757855906) (lf 663631) (lf 3277077)) (node (lf 647215) (lf 16040468655) (lf 119311307448473) (lf 12885426183)) (node (lf 47832447000599) (lf 855784546461073558) (lf 130307766132901) (lf 100067101294636)) (node (lf 12819095703) (lf 12953460897) (lf 7382859856) (lf 117661166649416))) (node (node (lf 10000343173) (lf 127005875314855) (lf 1761491) (lf 3309867)) (node (lf 5436219409) (lf 35737416605713) (lf 12839492372788570325020) (lf 2080775)) (node (lf 7896026205551422750854) (lf 12550774941) (lf 1071984270166999238) (lf 13423247432)) (node (lf 123705863954585) (lf 117111478853765) (lf 549504032302579762) (lf 17047388244))) (node (node (lf 1368199) (lf 97318121808009) (lf 972894631594852500) (lf 3178833)) (node (lf 10403111059) (lf 3691405331) (lf 140202833862815) (lf 138548666662936)) (node (lf 972865490711134344) (lf 35738356244535) (lf 1941613) (lf 125356540198966)) (node (lf 12013838499) (lf 44535120453701) (lf 68727664902236) (lf 12013838499))) (node (node (lf 92919001391241) (lf 486415151055323148) (lf 5973401685) (lf 3187075)) (node (lf 99516339658901) (lf 1499191) (lf 6778806307) (lf 17046929436)) (node (lf 14832345237) (lf 105015911309487) (lf 68726792233005) (lf 116561118134336)) (node (lf 10773348921001831055364) (lf 8560262142083443769540) (lf 3252619) (lf 10773348921001831055364)))) (node (node (node (lf 1204359) (lf 30239321546787) (lf 1712209) (lf 3326235)) (node (lf 1433745) (lf 12819226791) (lf 1827037) (lf 13422878792)) (node (lf 84023517546408279781031942) (lf 549473243359494170) (lf 1062977070778040484) (lf 109962706092076)) (node (lf 18144022470681) (lf 680003) (lf 7382630448) (lf 17047289928))) (node (node (lf 11074117765) (lf 6715398561535624495238) (lf 51132995625029) (lf 3350935)) (node (lf 14026940553) (lf 3288670225) (lf 16980353237) (lf 94568200896536)) (node (lf 396330512580509704) (lf 12953493661) (lf 128108608659657) (lf 1835188)) (node (lf 123705863938193) (lf 125357748953220) (lf 15168323762) (lf 17047404630))) (node (node (lf 40133852209157) (lf 1044928033423917192) (lf 47834326425623) (lf 3244381)) (node (lf 15944596496403) (lf 12550840499) (lf 123710025212065) (lf 12080873500)) (node (lf 87421711769747) (lf 35738356211743) (lf 68726792478821) (lf 12482797626)) (node (lf 15235080355) (lf 44535120437257) (lf 8389492828) (lf 15235080355))) (node (node (lf 6198790635083801870468) (lf 15906250925) (lf 5973401625) (lf 10469212167)) (node (lf 117110136316053) (lf 531458844581576742) (lf 15369789603) (lf 102265856147496)) (node (lf 2214846487) (lf 140200551833775) (lf 1957999) (lf 126456722931776)) (node (lf 125905424130211) (lf 8560262142083443753096) (lf 3326211) (lf 125905424130211)))) (node (node (node (lf 1089541) (lf 88859811084653856798556166) (lf 14027391120) (lf 3227941)) (node (lf 95668115996806) (lf 26941189365801) (lf 122060556353690) (lf 14362001415)) (node (lf 118208171548823) (lf 855786745484361882) (lf 61029808365639) (lf 15033794604)) (node (lf 35736342732825) (lf 55531042054213) (lf 974931) (lf 15301640271))) (node (node (lf 13221798021) (lf 26391030841380) (lf 396363501956268052) (lf 3227975)) (node (lf 7674638256168252833928) (lf 106114751766697) (lf 139103322218653) (lf 105563317338136)) (node (lf 84122774184073) (lf 16980123805) (lf 128108541542600) (lf 2080948)) (node (lf 123708011454609) (lf 98530627489893313900199942) (lf 7986798679) (lf 2080992))) (node (node (lf 40134926016521) (lf 58827831877675) (lf 4353854988144777674774) (lf 3277151)) (node (lf 46731190542357) (lf 12282388643) (lf 8302034753247350751392) (lf 10469531676)) (node (lf 1286173) (lf 11732412989545260630046) (lf 7315693645) (lf 117660227125306)) (node (lf 24741763391523) (lf 396360752573218824) (lf 17114710206) (lf 24741763391523))) (node (node (lf 24740957888517) (lf 7449485359) (lf 123709622509781) (lf 11543085063)) (node (lf 117110136283269) (lf 4353710854812276670486) (lf 59930162274341) (lf 11274936360)) (node (lf 6375596055) (lf 1581121) (lf 13503516619794991923246) (lf 14227767363)) (node (lf 95119098552453) (lf 1486246156383649858) (lf 3326217) (lf 95119098552453)))) (node (node (node (lf 2483200005) (lf 100616656707747) (lf 5839151123) (lf 3227943)) (node (lf 3288473609) (lf 4362477615) (lf 68725718556701) (lf 15301640199)) (node (lf 118209782210711) (lf 16980123835) (lf 531485236082032678) (lf 12215287862)) (node (lf 10625612834976808796176) (lf 97926090784102505085681668) (lf 1007667) (lf 117661971955796))) (node (node (lf 319495) (lf 97318121824421) (lf 119311307415701) (lf 3244363)) (node (lf 3025491222364862709779) (lf 864788446912544912) (lf 17114603743) (lf 116558433779736)) (node (lf 720660063086346376) (lf 16979959965) (lf 7315742763) (lf 109963377180726)) (node (lf 2617548835) (lf 117661167575174) (lf 8389615675) (lf 17047715964))) (node (node (lf 92918464454789) (lf 102266259734699) (lf 999917878962077846) (lf 3285391)) (node (lf 99516071190675) (lf 12148170917) (lf 1013430876934635680) (lf 117658213859356)) (node (lf 51129505521685) (lf 106115691372703) (lf 7315497005) (lf 17047175226)) (node (lf 55528357437477) (lf 128107132035269) (lf 3162371) (lf 55528357437477))) (node (node (lf 94568470126724) (lf 4058562945784431853606) (lf 123709622509721) (lf 12214255623)) (node (lf 30238247673875) (lf 104465887019174) (lf 59380406452260) (lf 125355600674856)) (node (lf 14966595743) (lf 35738289045536) (lf 7449976913) (lf 16912449603)) (node (lf 125905424130181) (lf 6241755205) (lf 3244303) (lf 125905424130181))))) (node (node (node (node (lf 1106053) (lf 8412490009117514285188) (lf 647239) (lf 3211543)) (node (lf 9961593105864873607174) (lf 11745452199) (lf 123709622395033) (lf 12886007872)) (node (lf 47832446984211) (lf 1531963) (lf 128108474179749) (lf 102266124582956)) (node (lf 14966579351) (lf 106115624206496) (lf 7382859824) (lf 15034024008))) (node (node (lf 11074084997) (lf 100617059360931) (lf 14430134419) (lf 3211583)) (node (lf 11879456909) (lf 4362477613) (lf 15101305045) (lf 2080903)) (node (lf 1253401) (lf 16980074669) (lf 1071984270166999206) (lf 1474639)) (node (lf 123708011454623) (lf 125907571875973) (lf 1859795) (lf 15034138710))) (node (node (lf 1630343) (lf 128104447385737) (lf 990909030104334484) (lf 3211601)) (node (lf 12013756563) (lf 3959840803) (lf 17114587351) (lf 17046896664)) (node (lf 972865490711117960) (lf 35738356244527) (lf 7315742821) (lf 138550679928886)) (node (lf 15235063971) (lf 40136939708425) (lf 8389607532) (lf 15235063971))) (node (node (lf 110511187435657) (lf 486415151055273996) (lf 48934106603545) (lf 3219847)) (node (lf 117108525703317) (lf 34638307680295) (lf 7181492323) (lf 94569274638376)) (node (lf 8117288054694580748428) (lf 140200551866551) (lf 139104127590573) (lf 117660629778496)) (node (lf 10773348923200854310916) (lf 7969930299079227113608) (lf 3260675) (lf 10773348923200854310916)))) (node (node (node (lf 1335431) (lf 30239724216359) (lf 5436448841) (lf 3178785)) (node (lf 1302663) (lf 16040452263) (lf 1810643) (lf 1105999)) (node (lf 100615582834835) (lf 549473243359428634) (lf 1044961022799544484) (lf 11543371820)) (node (lf 35736342749213) (lf 811075) (lf 7248412720) (lf 14227767375))) (node (node (lf 13221601413) (lf 8486285992611741450374) (lf 46734814781461) (lf 3227973)) (node (lf 11879587985) (lf 4362477585) (lf 14832803997) (lf 12080840728)) (node (lf 396334361072549896) (lf 16980123829) (lf 128108608659625) (lf 15302295652)) (node (lf 106113677861009) (lf 125358554259588) (lf 974951) (lf 15302656100))) (node (node (lf 40134925950981) (lf 1044931881915957384) (lf 4353854988144777773126) (lf 3277149)) (node (lf 46730922074131) (lf 12148170915) (lf 123710025179297) (lf 100066027552796)) (node (lf 12550643867) (lf 34638576148527) (lf 59930565189677) (lf 109963645616186)) (node (lf 15235113123) (lf 396360752573235268) (lf 16980484317) (lf 15235113123))) (node (node (lf 7379382255801213173892) (lf 8707655931444491223180) (lf 5973385289) (lf 10470088732)) (node (lf 99516339626117) (lf 531458844581576726) (lf 15504007331) (lf 105564391079976)) (node (lf 4228128799) (lf 140200551833759) (lf 7449960551) (lf 138551351017536)) (node (lf 99517413499043) (lf 647245) (lf 3350935) (lf 99517413499043)))) (node (node (node (lf 1409359877) (lf 88859811120682653817520134) (lf 1728595) (lf 3309861)) (node (lf 1187857) (lf 35737416622125) (lf 1810525) (lf 14362402902)) (node (lf 118209782161559) (lf 12953542837) (lf 531485236082262086) (lf 125355869110316)) (node (lf 35736342732817) (lf 46734143692805) (lf 974899) (lf 15435874383))) (node (node (lf 1105927) (lf 22542538801160) (lf 414379549934518292) (lf 3342663)) (node (lf 1204243) (lf 97318390276241) (lf 1826911) (lf 10201096216)) (node (lf 119307280507029) (lf 12148121757) (lf 128108541542568) (lf 102266795671606)) (node (lf 7084274890716363292816) (lf 98531217785703672605851654) (lf 7986798647) (lf 138553766936676))) (node (node (lf 40134926082057) (lf 10994736881380318601250) (lf 999917878962176198) (lf 3318163)) (node (lf 46730922074117) (lf 12282388627) (lf 1013431976714764448) (lf 109961632350236)) (node (lf 18143888236565) (lf 106115691405495) (lf 7315693613) (lf 15033909306)) (node (lf 55528088969251) (lf 114912455614661) (lf 17114579134) (lf 55528088969251))) (node (node (lf 42334217805837) (lf 4228243495) (lf 119311441764553) (lf 11543830572)) (node (lf 7822122132367603810436) (lf 105015642841255) (lf 59380406698052) (lf 116559507521576)) (node (lf 6375858207) (lf 4362584112) (lf 140203773452463) (lf 14362001475)) (node (lf 125905692598437) (lf 5436448837) (lf 3326221) (lf 125905692598437)))) (node (node (node (lf 4630683653) (lf 127004935774371) (lf 14430150867) (lf 3309863)) (node (lf 5435957257) (lf 35737416605737) (lf 68725718491165) (lf 15301927012)) (node (lf 6715326495144419672198) (lf 12550840493) (lf 131407277777095) (lf 12483723322)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 811091) (lf 15034122324))) (node (node (lf 581639) (lf 92919941079177) (lf 121510330671253) (lf 3260747)) (node (lf 10134659219) (lf 1466419) (lf 15101321375) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 1135012671697289372) (lf 7449960547) (lf 116560447045686)) (node (lf 2885984291) (lf 126457260597382) (lf 8255266875) (lf 2885984291))) (node (node (lf 92919001325701) (lf 1417261) (lf 999917328870719638) (lf 3309935)) (node (lf 117108257235091) (lf 12148170901) (lf 1859683) (lf 15033663516)) (node (lf 51129505521677) (lf 140200686117047) (lf 68726792429645) (lf 12885450816)) (node (lf 55528088969221) (lf 114912455598217) (lf 3187075) (lf 55528088969221))) (node (node (lf 385041) (lf 11879702699) (lf 119311441666201) (lf 12214919222)) (node (lf 47830433718291) (lf 104465887019158) (lf 130307497681093) (lf 138549740404776)) (node (lf 10671579287) (lf 4362469408) (lf 7449976881) (lf 2080835)) (node (lf 99517413499013) (lf 5167947789) (lf 3260687) (lf 99517413499013))))) (node (node (node (node (lf 1204357) (lf 8412526040113757855876) (lf 778319) (lf 3277079)) (node (lf 1187975) (lf 12819226795) (lf 977398781112287384) (lf 1105987)) (node (lf 47832447049751) (lf 279255615845777434) (lf 130307497435301) (lf 105564659515436)) (node (lf 14966841503) (lf 565315) (lf 60480387940400) (lf 125357748158536))) (node (node (lf 13221568645) (lf 127005875298467) (lf 1728659) (lf 3277119)) (node (lf 10805715081) (lf 35737416572945) (lf 16980386013) (lf 85772107743256)) (node (lf 144128933447761928) (lf 16980074653) (lf 1044962122311188646) (lf 14228553812)) (node (lf 88521223381137) (lf 125908377182341) (lf 1859763) (lf 125358687682646))) (node (node (lf 1122313) (lf 792726454291169416) (lf 990910679573102740) (lf 3244369)) (node (lf 7748434236364146507923) (lf 3959840787) (lf 17114587295) (lf 92369446043676)) (node (lf 1269787) (lf 35738356244511) (lf 8389501035) (lf 17047142454)) (node (lf 11476983971) (lf 44535120453641) (lf 8389607516) (lf 11476983971))) (node (node (lf 110512261177481) (lf 11879686315) (lf 5973401673) (lf 10200743943)) (node (lf 99516071190661) (lf 34638307581975) (lf 6913024035) (lf 12080971816)) (node (lf 1302559) (lf 140200551866543) (lf 15906668716) (lf 15033958464)) (node (lf 95119098552483) (lf 8560226109437932765320) (lf 3285391) (lf 95119098552483)))) (node (node (node (lf 1335443) (lf 56628540153895) (lf 12396576851988690042896) (lf 3277089)) (node (lf 1433735) (lf 16040583343) (lf 1827027) (lf 14227767303)) (node (lf 118207768879251) (lf 12819325107) (lf 1062975421309026468) (lf 116559775957036)) (node (lf 35736342749209) (lf 1613893) (lf 1007735) (lf 14362001487))) (node (node (lf 11074183301) (lf 8486322024707295297670) (lf 414379549934633028) (lf 3342661)) (node (lf 14027071633) (lf 97318524526761) (lf 139103322218709) (lf 100065759117336)) (node (lf 396334361072533512) (lf 12953428125) (lf 128108608430249) (lf 15436513382)) (node (lf 123705863905425) (lf 1630279) (lf 974935) (lf 15436873830))) (node (node (lf 22541666230281) (lf 1044931881915941000) (lf 4353854988144777773078) (lf 3211615)) (node (lf 46731190509587) (lf 12148170899) (lf 123709890961617) (lf 102265050841116)) (node (lf 12550627475) (lf 34638576148511) (lf 68726792478765) (lf 12482895930)) (node (lf 8338730055520019054755) (lf 396356904081195016) (lf 16980476124) (lf 8338730055520019054755))) (node (node (lf 7379454313395251101828) (lf 1433647) (lf 5973385241) (lf 11274616839)) (node (lf 117108525670533) (lf 531454995955236886) (lf 126459139874978) (lf 11274838056)) (node (lf 6375612447) (lf 7084410014100092207262) (lf 7449960495) (lf 17047224384)) (node (lf 125906229436579) (lf 876621) (lf 3211529) (lf 125906229436579)))) (node (node (node (lf 2483101701) (lf 88859811120685952352403462) (lf 5839167571) (lf 3326245)) (node (lf 5435957261) (lf 35737416622121) (lf 68725718556749) (lf 1835015)) (node (lf 100615985488019) (lf 12953542829) (lf 531485236082262054) (lf 138550008840236)) (node (lf 35736342700049) (lf 55531042086981) (lf 1007715) (lf 16912449615))) (node (node (lf 73735) (lf 26391030841352) (lf 119311307530437) (lf 3162443)) (node (lf 1543675923) (lf 106114751733905) (lf 192420910841886) (lf 109961363914776)) (node (lf 88520954929289) (lf 16980025517) (lf 128108541313192) (lf 105565330604086)) (node (lf 8265006124671624741008) (lf 98531217821735768159698950) (lf 7986667575) (lf 17047519332))) (node (node (lf 79791760533807327459983364) (lf 102815948431523) (lf 999917878962176150) (lf 3342687)) (node (lf 46731190509573) (lf 12550824099) (lf 1013431976714698912) (lf 10469629980)) (node (lf 51129505521691) (lf 140200686117051) (lf 8389501005) (lf 125356808634426)) (node (lf 55528357404707) (lf 128106595147973) (lf 140203706269886) (lf 55528357404707))) (node (node (lf 9887797112474236461060) (lf 7449468967) (lf 119311441764505) (lf 1474567)) (node (lf 7822230220957683957892) (lf 105015642742935) (lf 59380406698020) (lf 117659019165736)) (node (lf 10805829783) (lf 4362584096) (lf 16040902830) (lf 1835075)) (node (lf 99517145063557) (lf 6241787981) (lf 3162383) (lf 99517145063557)))) (node (node (node (lf 4630814725) (lf 100617059377319) (lf 1745107) (lf 3326247)) (node (lf 3288604689) (lf 26941055115281) (lf 1567303803253391388) (lf 16912449543)) (node (lf 7895918115861830975622) (lf 12550840477) (lf 131407277777063) (lf 12886376512)) (node (lf 123705863954589) (lf 97926681115943859833552900) (lf 811059) (lf 125358553464916))) (node (node (lf 1122439) (lf 97318121824393) (lf 990910679573217476) (lf 3293515)) (node (lf 10403094675) (lf 3959873587) (lf 140202833862871) (lf 15033630744)) (node (lf 972865490711134356) (lf 1135009372759752860) (lf 8255299691) (lf 117659958689846)) (node (lf 6644080675) (lf 126458200121478) (lf 2072701) (lf 6644080675))) (node (node (lf 110511187370117) (lf 59926672416811) (lf 1777753) (lf 3342703)) (node (lf 99516339626131) (lf 12148056213) (lf 6913040483) (lf 125354795368476)) (node (lf 10805813403) (lf 140200686117039) (lf 68726792429613) (lf 109964048269376)) (node (lf 55528357404677) (lf 128107668906181) (lf 3195139) (lf 55528357404677))) (node (node (lf 647185) (lf 11879702695) (lf 123709622493385) (lf 12482723847)) (node (lf 30238650343447) (lf 100617260679318) (lf 125909316706469) (lf 17047027752)) (node (lf 12819095707) (lf 12953575601) (lf 7449747505) (lf 13422420040)) (node (lf 125906229502117) (lf 7315628109) (lf 3293455) (lf 125906229502117))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10fa3dec2a506e9 0x168417647bf8742 0x7dc00847c1889e 0x67c04947c383d2) (w 0x16ec2e2419f8356 0x1784330863a8f8b 0xdba3e3c00307e6 0x17823e4c0890116)) (q (w 0x17e22f0c0030bc6 0xc04285df0cca 0x1f2e0e284ee8bc7 0x1f36003800f0409) (w 0x10ca3e7c4270b55 0x97c1ba47d1871e 0x24a12fc3090b8a 0x18020d0c1a1035a))) (q (q (w 0x18d42f6c0850bda 0x145c2cf82ee8c03 0x126c2e347d38b6a 0x1f5e1d4850c8fab) (w 0x108422047d989d6 0x107422a47db81ba 0x1f7e23587828fbb 0x16aa3f0c20f0a2d)) (q (w 0x3cc00847e3883e 0x80400847e581c2 0x64c1be47e783de 0x5f4061811c8fd3) (w 0x13a429685248fd7 0x1fbe21085aa8fdb 0x423f8c2c905f9 0x107422c47f381c2)))) (q (q (q (w 0x1fde25884408feb 0xbec17f8183023d 0x1fee2b4850e8ff3 0xfcc2fc86650c71) (w 0xcc1d547fd810a 0x200627585aa8fff 0x200e29881f90495 0x31a402c6810021)) (q (w 0x1a4404948078842 0x202e0f887149013 0x502310c6650c41 0x172a406c48301ba) (w 0x105c219480f8936 0xeb41f4481188c6 0x205620f84409027 0x93240bc2b10125))) (q (q (w 0xbfa40cc2b1043e 0x24a40dc21b05a6 0xa06140881d82f2 0x207e10f83590601) (w 0x1432410c4df09f1 0x16ec2e348238742 0x209e1a18754904b 0x1162414c4210885)) (q (w 0x88c125482b8772 0x20be1b682fc905b 0x20c62a184950b9d 0x92a419c5650a15) (w 0x87c049483583d6 0x9340e0824e906f 0x99429d82549073 0xd9417e426184c2))))) (q (q (q (q (w 0x20f625f84d49077 0x24a41fc4bf0ba9 0x1eca420c36706d2 0x68c0bd81790baa) (w 0x68e0fc82e082f7 0xfca421c4c30ba9 0x61c24946398c72 0x211e275850a908b)) (q (w 0x6760d3819d0125 0xeea424c417089d 0x13da425c3bf0a5e 0x454415484d89be) (w 0x177431b83f2909f 0x2b414180928bbb 0x21461ae85d48c6f 0x24a429c0e90885))) (q (q (w 0x108c22a48558222 0x143242cc4b910af 0x16aa42dc1fb074e 0x14ac286485d883a) (w 0x111242fc4e90742 0x218e2558861883e 0x1712432c1fb0495 0x196c31348678aa2)) (q (w 0x2141a986278bfa 0x6b415b838490d3 0x80c004820690d7 0x81e10782348407) (w 0x21b627b85970b89 0x21be01c803b05dd 0x1f12438c52d0491 0x83c17548738ab2)))) (q (q (q (w 0x14ac29348758b6a 0xbfa43bc4e90772 0x9c1d44879822a 0x216c0fd824b0a1a) (w 0x21f62cb84f690f7 0xe94286487f8b92 0x8341a682ea9103 0xfcc2f3863c9107)) (q (w 0x8e231ec64d0bcf 0x86c17d488583b2 0x222609b8246910f 0xbf2445c52d0a15) (w 0x16b43dc488d822a 0x22461a082fa911f 0x10ca449c2a506f9 0x13da44ac4f90b3a))) (q (q (w 0x13ea44bc4df0aaa 0x45422c48998726 0x227626f84f49137 0xfca44fc19306ed) (w 0x16c43a3463b8c76 0x228e08c82fe9143 0x229615f834310e9 0xbea453c4170861)) (q (w 0x9f412d48a98446 0x17e62fc808484fb 0x1462455c55109e9 0x16dc17648ad8762) (w 0x86c3fc48af8206 0xe3c2a1850e9163 0x22761c9889c9167 0x22d607f80fb0bc5)))))) (q (q (q (q (q (w 0xfa245bc5990861 0x16a422148b980d2 0xa2c40e48bb85c2 0x124a40ec2ff05fa) (w 0x19041f948bd8956 0x8c09c806c8c83 0x13b42d54139814e 0x17c633085f0917f)) (q (w 0x18b2460c1030255 0x176c001462d8cc2 0x19c12645db8cc6 0x95e12b81ce9187) (w 0x24a462c46d1129 0x18443246818d02 0x231e20b845090cb 0x23262e38599085d))) (q (q (w 0x172a465c0630165 0x4540a148cd8ab2 0xdac1b68092919f 0x205e15b881691a3) (w 0xd661ad83590125 0x1236246848b08a9 0x4ea07bc02f01ed 0x44441b48d3821a)) (q (w 0x115a46ac2fd05f6 0x10b427c48d7821e 0x118c217442d8b3a 0x16c439f48d9882e) (w 0x118c3d2473f8b5e 0x17f632d85fc91b7 0x189e1a886270109 0x116a46ec2990556)))) (q (q (q (w 0x198c30648df8772 0x5122fbc0850bee 0x1a941ac48e180d2 0x10c17c48e386ba) (w 0x45422d42f98082 0x239e1c7842e91cb 0x13da474c49b1049 0x13ac0e748eb8b3e)) (q (w 0xa06056828091db 0x91a477c4b50bb1 0x177c00148f180b6 0x23ce08182ee8bbf) (w 0x22e22fec5fd0109 0x40c22748b98772 0x171a47bc41711eb 0x137c28b48f9916e))) (q (q (w 0x1fae02087ea91f7 0x96209cc03f0271 0x236c3ce48fd8512 0x8be021822e91b7) (w 0x8b2115c0430455 0x104090422d8086 0x476020811c8243 0x47a091c0410245)) (q (w 0xfc036411f8082 0x1ae01f806a80db 0x1762037c03f00dd 0xe408448ff86ca) (w 0x42e01c810a8213 0xeca207c403081d 0xf41da43b3807a 0xede01e83b6876b))))) (q (q (q (q (w 0xe6a02bc03700ad 0xe1c1cf439b870e 0x12de20384b6873f 0xe722b9c4090ae5) (w 0xec10a439d870e 0x84e01d8212842b 0x85a108c03b0421 0x1a440142178076)) (q (w 0x22f620f88bc9007 0x23da421c36d1085 0x118c45348f788ca 0x22d601c88b49203) (w 0xa46ec2a911b9 0x179400145eb8bd6 0xe2f480028bcb 0x2122f4c5fb0109))) (q (q (w 0x18fc1f940858bfe 0x17ee331861887e7 0x18e22efc6650bbd 0x198431945ff8cca) (w 0x184e33086128c33 0x179230dc6610c35 0x195400145e58cb6 0x21632a80848007)) (q (w 0x17ca1f9c65507e5 0x18ac2fa45f38c56 0x182631586088beb 0x185a305c62b0c15) (w 0x18ac30f46178c56 0x18a631586288c3f 0xeca2f5c62b0bd5 0xe241da43b38712)))) (q (q (q (w 0xede1c483b6876b 0xed21d9c4050765 0x10141db43b5880a 0x18ae3438010876f) (w 0x42319c0450021 0x19d400846398d16 0x195633880108c7f 0x4232dc6a50021)) (q (w 0x19b400846618d3a 0x199634a80108cc7 0x42336c6910021 0x1a14008468b8cf2) (w 0x1a7633480108d23 0x42481c6a10021 0x16dc47b49058d32 0x53e0a7801091ef))) (q (q (w 0x18ea483c5a90889 0x172c2e2849d0b72 0x242e27085a29213 0x196a486c05b0165) (w 0xc4a447c88f044e 0x1af2487c2d106ca 0x1ada488c46708e2 0x1e2a3efc9110fbe)) (q (w 0x1992488c6c508e2 0x24a489c69d08d6 0x151c3fe491580c6 0x76c11c49178536) (w 0x101430083b69233 0x82c0e98234876f 0x83414982368c03 0xa842c64293916a))))))) (q (q (q (q (q (q (w 0x24760ed884c9237 0x175248fc20b1169 0x83448f4921896a 0x1340ec8020923f) (w 0x8606b8073072a 0xdd2039c32d0e0d 0x169422a41d9853a 0x1632491c3b90a46)) (q (w 0xb3448149258816 0x24a61548374924f 0x8e2495c0490469 0x5fc422492d80aa) (w 0x24be0e285aa908b 0xed2498c4df0a31 0x15e2499c5e90c32 0x13a443b8523051a))) (q (q (w 0xa2c11649358772 0x24e60c986dc926f 0xbfc0c180bd023d 0x76c27b493b85f6) (w 0x24fe25d85d4927b 0x174a181c0f90605 0x138427b49418ad6 0xe5c2ff49438a8a)) (q (w 0x168a4a2c94309f6 0x66a4a3c38b071a 0xd141ba419b8bee 0xd1c1bb4297852e) (w 0x14ac49a4949831e 0xe2c1c38432926b 0x179c32684a09297 0x10c41fd84328943)))) (q (q (q (w 0x8cc27985848c9b 0x13ce14c827504f2 0x1b224a6c2a906f9 0x162a4a7c3370672) (w 0x1b424a8c4030812 0x4b24a9c32d0672 0x1ce24aac039006e 0x1eb24a3c947057e)) (q (w 0x1a724abc71303fe 0x8da06fc0df01da 0x128200bc233002e 0x13da076c4310c9a) (w 0xaa438344a183aa 0xd042e949598542 0x25762d8871a92b7 0x4ba4afc5af1091))) (q (q (w 0x8e24b0c04f0322 0xe3c287429f853e 0x25961fa840e92c7 0xbf24b3c1931125) (w 0x154c2ff496986ba 0xbb24a1c943128a 0x16b428a4945869e 0x25b610b823692d7)) (q (w 0x25be11c81bb046d 0x143a4b8c18f06ed 0x65c2f4497389d6 0xbac48f82ec92eb) (w 0x74c105823292ef 0x2216024888483a7 0x1f424bcc56d0a29 0x1c243fe497b8192))))) (q (q (q (q (w 0x142a4bec70d0ce6 0x12824bfc4e90a56 0x10242c144a189c6 0x21bc33d49818806) (w 0xe2c1c3842e8cf7 0x125c2ab85c290df 0xcac19486c89307 0x18f631e849e930b)) (q (w 0x8da4c3c4710f01 0xf3a4c4c299041a 0x65c1be498b80aa 0x1a8c3be87fc931b) (w 0xe640ee8894931f 0x13b411385249323 0x19ac36987fc9327 0x18ec27185e0932b))) (q (q (w 0x13a44b58794932f 0x1e56204840509ba 0x25124b5c59d0a31 0x220a4a2c2bf01fe) (w 0x138427a4883857e 0x5a60b4830a9333 0x8ca4cdc1ff0a1d 0x168a139c27704e6)) (q (w 0x18f2163c2c70832 0x20fa4cec58d07ee 0x5a41bb499f8682 0xcbc3804169868e) (w 0x268e16185a29343 0x23e24d2c4e11279 0x26a606989a78936 0x26ae2b1854f0c81)))) (q (q (q (w 0x26b621382cf0b55 0xd361a7834d0bd1 0x1fa229ec53d0b45 0xb2417049af8552) (w 0x26ce100863e9363 0x19024d0c9a10d95 0xc2c29d81490c16 0x167421741498612)) (q (w 0xa34115430989ea 0x14ee2b585148457 0x177a305c32b0d9d 0xbfa4dac2c10586) (w 0x15344d249b78592 0xbf41148854934b 0x26e61ac885585f6 0x26ee22080310755))) (q (q (w 0x22424dec1770239 0x15ec1e648918412 0xa140e38258937f 0x177c31883b2838f) (w 0xa2c14685d284b3 0x1cd42dd8744850b 0x270e1d380109383 0x1102431c3a710c5)) (q (w 0x16a422049c58956 0x27262748526938f 0x22ec16782cd1385 0x14ec2e849c385c2) (w 0x272e16688b08a77 0xea24e6c4ab0b9d 0x20fc3a949cf8062 0x1744147857693a3)))))) (q (q (q (q (q (w 0x275625d89d38baa 0xea24ebc5550b09 0x167428a49d98066 0x277620e843e93b7) (w 0x48a4efc4170899 0x14224f0c145017a 0x2f408e49d993b2 0x278e22c8455030a)) (q (w 0xf944f2c38f09e9 0x22ee07588ba93cf 0x11024f4c5970b85 0x7fc4e149eb8192) (w 0xbc12549ed81d6 0x16e42e249ef8046 0xa6c48b87fd13e3 0x27c62a389f093e7))) (q (q (w 0x13d24fac83f0ea9 0x12d429d49f78b2e 0x27e62a884fa8a77 0x8ba4fdc2a90465) (w 0xdd24fec4e909d6 0x3542ef49ff8682 0x1fda500c12b019a 0xec446347f781e2)) (q (w 0x28162d084509407 0xec422885a105dd 0x281e2da810308d2 0x178a08ec1850239) (w 0x12da2f1c20d0416 0xec42294a098c9e 0xab42ab89169417 0x1c142af8756922f)))) (q (q (q (w 0x16e42a785c4941b 0x283e1d8851a8a9f 0x21d4107859f0a2d 0x284e4fb85c49423) (w 0x26e04d809d0b19 0x50250ac3931021 0x50a50bc14502ee 0xab41be4a198222)) (q (w 0x231250ec1951437 0x43440648c58726 0x287e0888300901b 0xadc15883590126) (w 0x265e270899686b3 0x13d2510c209048d 0x1712511c4330b3a 0x170a512c5b90a96))) (q (q (w 0x83c50348b7916e 0x109c05f8492944f 0xa1c14581ce817f 0x7ac31985269453) (w 0x228a515c4e903f6 0x2a412548a385aa 0xb4c31940a98492 0x4fc0118142945b)) (q (w 0x28be03781428047 0x28c6169822705fd 0x1a420bec17d023d 0x11020e4c1c9059e) (w 0xa9438747f38fe6 0xa943884a338ec6 0x23f44874a358eca 0x7a40fb865a91fb))))) (q (q (q (q (w 0x1840fd824e921f 0x5f6061817c946f 0xf9a51cc22305fd 0x1142030c061074a) (w 0xb4c44343e792d6 0x25ae0f9824e910f 0x22c251dc2b500b6 0x9412648b185a6)) (q (w 0x7441704a3d8492 0x87c1b582fa947f 0x92405482ba9483 0x290e27785aa8577) (w 0x2916020804305fd 0x110a523c3ab0885 0x16a417049e593ca 0x1752524c4210f86))) (q (q (w 0x10c1804a4b8682 0x15dc2e94a4d8082 0x15b41298540949f 0xbfc0c182fa8a83) (w 0x294e26f88ac94a3 0x15a2458c00f1161 0x16c1274a5584d6 0xcc4380405b856e)) (q (w 0x87c1b182fa94af 0x1b4125436385a2 0x1141dd406d8152 0x1fe652287f88777) (w 0x13742ce87d10a19 0x272629689c88fa3 0x15442aa8a570e61 0xb4c16a868a94af)))) (q (q (q (w 0x2196298886494b3 0xbea478c1f311e1 0xd561aa8a5b85a2 0x272252ec3930865) (w 0x276c2284a5f8446 0x28404f858893b7 0x298632b84b68b13 0x48c0a14a638bda)) (q (w 0x1712532c08900c6 0x2ac0354a678b32 0x39c0fb82e080d7 0x137c1c984f894d3) (w 0x19041d9897894d7 0x25e620c85eb0c6a 0xefa1dec0450779 0x11442543bf808a))) (q (q (w 0x37e07180de9097 0x22824c2c9851341 0xf41db488f911e 0x257e231895e876f) (w 0x1824d0c531146d 0xad447840618a62 0x22c600688b091e3 0x213a515c52d1455)) (q (w 0x219443d484f88fa 0x2076522881c90cb 0x263a43dc6d71329 0x3c4e5498f8f32) (w 0x1f6600487d8932b 0x18ea4e5c5b313b5 0x16d450849db880e 0x178e01d85e29423)))))))) (q (q (q (q (q (q (q (w 0x3b23e0c5b70f81 0xab44f940ed880e 0x2656006899493e7 0x4ea076c94b01d9) (w 0x5342494a3780c6 0x13b40f3825694db 0x7f4481425785ae 0x12d447f4a6f83da)) (q (w 0x17de2fb819891ff 0xbec0e7828706e1 0x181c0854a7194a2 0x3c4222410b8bfa) (w 0x235e21288d694e7 0x4b22e4c55f0b91 0x11b45114a75809e 0xe9c4834a778726))) (q (q (w 0x264606a899094f3 0x1b9a53dc2a90df1 0x87412b4a7d8552 0x1916322840e84af) (w 0x164417545df8bbe 0x40c22845918b3e 0x89c17d4a7f882e 0xbc42ca82e89503)) (q (w 0xbc60b8812885d3 0xb0e16180fb05dd 0x1ff22cac0eb1385 0x83c1744a838546) (w 0x2a1e0e88232950b 0x141401983df0755 0xbfa282c4450882 0x3244d84a89821a)))) (q (q (q (w 0x2a3621080109517 0xbaa547c1ef0402 0x15642e24a91857e 0x2a562f182ee9527) (w 0x172a54bc01f0bc1 0x2a6e2ab8a99893a 0x172a136c02d04d9 0xec42264a9d8aae)) (q (w 0xdd40b489f2953f 0xc30a81e09543 0x165623b85948007 0x162a30ac5eb0c69) (w 0xd0c1ba4635813a 0x111a552c2a51547 0x163c4334aa78742 0x2aae23a87be9553))) (q (q (w 0x13a4515886500d9 0x10fc0188440955b 0x2ab62968aac955f 0x1752558ca2b10e1) (w 0x20fc3d84ab3898a 0x22fe16b88be956b 0x18f2555c41d1555 0x17142e389f10aae)) (q (w 0x47608e8454956f 0x115255cc341127d 0x2af620e8abb898a 0x124a55acab50f51) (w 0x7d42864abf818a 0x5c40964ac189d2 0x1e7425986d89587 0x10402284588967))))) (q (q (q (q (w 0x2b1e16885aa958b 0x28b241dc2d11075 0x150c27a4a2d85aa 0x88c51689c89593) (w 0x13a442d85ab1597 0x28f45164acd8a5a 0x28f62d382230a4e 0x1492567c047048d)) (q (w 0x261a292c5291096 0x2ac209498788de 0xa04017824695a3 0x2b4e02e80230282) (w 0x4ea432c52d10c9 0xbfc51e89ef0502 0x27be02e82230602 0x24a0d3c1a70289))) (q (q (w 0x1940d34ad580ca 0x29144688854834f 0xd042b588ee90ab 0x20d610d883495af) (w 0x2b6652288d111a9 0x8da56dc2270a4d 0x4c02b4add8132 0x2b862ba852495bf)) (q (w 0x2b8e1a4829b06e9 0x4fc0a281131229 0x20ce0fa8832922b 0x115a052c0a502c9) (w 0x88c1ac4ae5898a 0x20be088882e95cf 0xc02429c3a710a5 0x28b417f4ae98446)))) (q (q (q (w 0x272611189ef1392 0x239a427c423109d 0x6241be48e7892a 0x2bae1a0892893df) (w 0x169c11188651595 0x215e262885690cb 0x196a565c4ed15b5 0xa7438c81ed03fa)) (q (w 0x29b256dc1d10472 0x940374a6d883e 0x9604481790276 0xe401e88c70d25) (w 0x24ce202893295db 0x2bbe0c681950bd1 0xb82578c0f912bd 0xa741be4025804a))) (q (q (w 0x6340ca85ec95e7 0x2bd62a78af30c82 0x2bde06d80e70d21 0x114a56ac03f15a9) (w 0x1b5257cc039007a 0x2642fb4afb8762 0x24de49b89b695fb 0x20de52688370601)) (q (w 0xb82526c44f0ea5 0x39c3324aff81ce 0x7dc3324b0181b6 0xa542fb4b0383d2) (w 0x27e1bb8375013e 0x2c160f481f71209 0x91c15782b50125 0x6ec28c4b0783ce)))))) (q (q (q (q (q (w 0x2c262a885ca8377 0x226e2d48a2d1135 0x50409f80a71039 0x1c5a585c115145b) (w 0xc943804b0d863a 0x114c1d88780961f 0x2c4e01f81409623 0x2c561d0853107d1)) (q (w 0x88c2968a2b1059 0x2c464248b10962f 0x2c6606d810d0281 0x29a402081e90021) (w 0x2c6e075814105c2 0x7a40fc8a8d148d 0x17401f80eb05c2 0x2c6458d4a8d80d2))) (q (q (w 0x196a58cc2c9151a 0xcc2214b1d821a 0x7bc32a4a47948e 0xe4c3854b1f8402) (w 0x2842fb4b218e2a 0x148c0e0822a8143 0x18541da422b8a4e 0x185601683aa8a47)) (q (w 0xba2591c1d9129d 0xbaa592c0390076 0x5c02b4b2784ee 0x204c01983e89653) (w 0x2cae10788fa9027 0xcee19c833b0e01 0x116a3e7c2d90f9d 0x10640844b2d8226)))) (q (q (q (w 0xb5c2d54b2f882e 0x69c50b80929663 0x26ec4ee4b3381c6 0x2a365468b1a9377) (w 0x271258dc52d0a19 0x36c17049c5883e 0x2cde4828b35859e 0xdf259cc5a705c1)) (q (w 0x39c32d4b3b8546 0x2a3c2214b3d81b6 0xe6a547c3a110be 0x153c5414b3f8c5a) (w 0x17ce2f986489507 0x115a5a0c9b512ed 0x42a5a1c4250232 0x7bc423410b8072))) (q (q (w 0x2d160cb85f8908f 0x1b940fe81ed0ca9 0x7a40fb863e83fb 0x2c320fec1fd03e2) (w 0xcdc3824b0d8642 0x2c7a5a3cb0d0eb2 0xc7c3634b1f83f2 0x118454f4b498dd6)) (q (w 0xe3428a4461882e 0x125c2ff4b4b8712 0x4fc08681fc969b 0x12641cb842e969f) (w 0x2d4e0f4890296a3 0x2d562768a690021 0x31a5abc2a513ad 0x8da063c1170296))))) (q (q (q (q (w 0xe3427a411780aa 0x25bc4b6414b870e 0x25be0c7897492db 0x25d602b85f3081d) (w 0x1b6a5a2c18f1689 0x170a5acc711066a 0x2bf25adc4970aba 0xc743644afd806e)) (q (w 0x231a5afc31f16bb 0x36c4814b6181f2 0x34c0944b6381ce 0x26d41764b658326) (w 0x2da60ca837c96cf 0x2dae020811b0125 0x16142c583f9081d 0x2db6154823687f3))) (q (q (w 0xde01b803b0cde 0x91a01dc321161d 0x13a44194b0f80c6 0x28de0d68a369067) (w 0x2b02540c2d31501 0x16cc5294ac18a5a 0x24ce01e893294a7 0x2c6a230c5b308c1)) (q (w 0xb540634b1b89d2 0x22e623e88b8818f 0x1502583c00d160d 0x14b44e445418b7a) (w 0x2b4e0028ad29393 0x2c424cbc38d132d 0x100c0504b118b66 0x29c61698a708143)))) (q (q (q (w 0x25e2012c1830049 0x14bc45c45938b26 0x25e62da8b2a9173 0x2a0a2a0c5490a81) (w 0x105c2c94a83852a 0x1c8c08a88de8b27 0x20ca46fc7290e5e 0x95413148338a5a)) (q (w 0x1d61f7855b00ea 0x13ba1f7c0a10b19 0x1ef44a741cd839a 0x187e30f865e8ab7) (w 0x8ca595c1f716a5 0x80417048919122 0xffc0a44b5381ce 0x3cc070869c96df))) (q (q (w 0x2dce169868a96e3 0x2da25bac0330021 0x2abc3f94b77854e 0x40c50288ae8fe7) (w 0x2de62728514940b 0x2dee07980e11209 0x22ba3f5c7eb0925 0xc8c3804b7d857e)) (q (w 0x1b925bfcb5f0d96 0x22325c0c6c7066a 0xc7c36d4b838592 0x157c2e24b858ea6) (w 0x2c002869c970f 0x28540ad88d88d3b 0xee43944b898726 0x2764285472f8e5e))))))) (q (q (q (q (q (q (w 0x55c0aa843093b3 0x2e2e4cb84f882ab 0x1dd254ec4971539 0x20fc3494b8d907e) (w 0x27ca5c7c6a30d2e 0x15742e54b91953a 0x2d7c23789a89727 0x172a4d4c37d054a)) (q (w 0x20fc36e4b958ac6 0xc1418f8b850dc6 0x1ddc5c6877c970b 0x193c1c485fe971b) (w 0x23dc08184b7118e 0x16125cbc4650696 0x12442ea4b9984f2 0x124617d81c70626))) (q (q (w 0x2e342a78b4d0b95 0x2d365c78b450ab2 0x2e5a5c6c653096d 0x2d342db854f153a) (w 0x2d364d483410692 0xc4a5c2c3411709 0x1fc417d817d038e 0x2e14224831f0d9a)) (q (w 0xd04092825d169a 0x2d7c4d481930596 0x2e523f8c9a90326 0x1a4c3fe49a9892e) (w 0x123c2d546938eea 0x2e162d789de969b 0x1b5c069849b114d 0x20fc3c78465063e)))) (q (q (q (w 0xd043f887910f32 0x229e0fb89b08fe3 0x26364f9898d0ff9 0x19fc5c7ca9d13e2) (w 0x2e5e3f8874b0e9e 0x5c40ba895f13a1 0x1c124e8c7f10682 0x1b3c2c28559066a)) (q (w 0xbf25cdc37d0326 0x9c45cd4b9d81f2 0x1fc44e88b9704f2 0x25f24e8c7f10eaa) (w 0x151c4bec87b066a 0x171424b82ad054a 0xdf42dd88e90b8e 0x2a742ac897c8a8f))) (q (q (w 0x64c0cb85c513e2 0xd141a385bb0a8e 0x1a8c5c7454793a2 0xd141a3877d0f32) (w 0x151e3f885470eb6 0x2632349c78f0d25 0x5d44af47f18b72 0x5b4178497d82e2)) (q (w 0x263655c872a85e3 0x151c39949d18a8e 0x824529454793a2 0x20fc19087a893a3) (w 0x2aca5c7c5470682 0x2e3e5c787a50682 0x1d4a5cbc94d0df1 0x27d61a08b8f13ea))))) (q (q (q (q (w 0x27d4394883f0e55 0xd0455a49f58682 0x20fc3a04ab58a8e 0x2e6e0ed8232971f) (w 0x7dc17080c90251 0x221c07c81190022 0x2e5c16482f905fa 0xbe61a08b8f107e)) (q (w 0xd0c17c83391271 0x20fc3958341107e 0xbe655a89f50682 0x64c1be83371469) (w 0xbe439483390db6 0xbe62378373156a 0x40c490c92112bd 0x27d62a383410e8a))) (q (q (w 0x2e7255ac3b10f11 0xc7c3ac4b8f8592 0x286e0cb8a1a972f 0x1a7c5cb834514c5) (w 0x286c2a386e10f2e 0x25f45c78b6512be 0x151c1a0873113ea 0x2d3217cc2f908ca)) (q (w 0xa242bb44658396 0x209e41387408513 0xa944bec3370e25 0xce449f893906fa) (w 0xbe617c898d0682 0x1c6249fc3430e89 0x1b8c0c983371126 0x151c4c6c7bb0672)))) (q (q (q (w 0xbe617c873305f2 0xddc1ba818f1721 0xdd44a48b908a8f 0x13ac4b149f585f2) (w 0x298e1648a4492c7 0x1b4c33586d70a8d 0x2e3e3de870496cb 0x1c24386867313e9)) (q (w 0xc7c17c8b8f0f7a 0x27d617c8b65066a 0xcd438b82f90f79 0xbea4fac9f50dc2) (w 0xbe42a34b6586ca 0x27d439286770e42 0x131e26385d48a8f 0x151e4fa85470e61))) (q (q (w 0xe4c53b88310869 0x151c17c855a9063 0x27d60bc836e8ab7 0xcea502c5b71409) (w 0x1b2c2a382f90f7a 0xbe41bb45478ab6 0x15d42e942f98326 0x151a2adc09311a2)) (q (w 0x212c1f242f985f2 0x166c43343eb87d6 0x15de28885768a8f 0x1d6a3e8c7d10a31) (w 0x108c5724b8f863e 0x9940de82549723 0x17143f8840104c6 0x9562a785590b96)))))) (q (q (q (q (q (w 0x23f2200c0af0369 0x245c2e247f182fa 0x20f6239883c91fb 0xd941b188a9149d) (w 0x188412a436385a2 0x63c3de8349168a 0x28cc12ac87306fa 0x1a3c3c683730e7a)) (q (w 0xbe43d0870f0ee6 0x293e1b28ab28e7b 0x1d442dd8a930e1d 0x1cf417c87a1149e) (w 0x174c3f88750949f 0x17141a085bb05fa 0xb244ca85590f7a 0x293c39e870f024a))) (q (q (w 0xbe439382f90f42 0x13440bb84008e7b 0x12fc20e8457107a 0x1fdc252840188e6) (w 0x67a3f8c473083a 0x100441f85d1051e 0x15642e58495107a 0x11cc25f841d158a)) (q (w 0x20f2200c12506e6 0xddc36481890962 0x1006200899f113e 0x11ac2fe8b8d089d) (w 0x299c36d86d70206 0x19ac2a7887b0ac6 0xd2414a83748ac7 0x166425b844e8daf)))) (q (q (q (w 0x1fdc4d585c48fef 0x20f62fe85ed0ca6 0x16ec15f834304bd 0xafc1a188ae84bf) (w 0x1b2418f8705107f 0xa9412a487b8326 0x9563a5867f0e9e 0x95436b831f0ac5)) (q (w 0x65c0c7819304be 0xc7c4e085c484ab 0x64c12a86cd0ab2 0x23f212ac73f1126) (w 0xd2c2fe86530fee 0x1c24339837d06ee 0x286c43d8ae30e1a 0x1c0c388810308d6))) (q (q (w 0x1cf4200873f04aa 0xe241c5845084ab 0x1014203845284bf 0x1b5c33b8563907a) (w 0x1ca4081846b04be 0x1c6c449818f032e 0x100412a87010e7e 0xd0c5cb418f8e7a)) (q (w 0x11fc55a821284ab 0x12d44b784d50c36 0xba43e082950582 0x9541ba8a05115e) (w 0x6240c986e10962 0x40c34f87971126 0x4943f887a908d6 0x1d1438b873d06e6))))) (q (q (q (q (w 0x63e0c78731031e 0xdf43aa831f1271 0x63c38982a510e6 0x2cea12ac18f0e56) (w 0xd2c4b84197832e 0x63c12a87b0852b 0x9560b68ac2831f 0x22b2160c2c905f5)) (q (w 0x6bc3d942e98b5e 0x7040e182fa8803 0x3ac24081448e7b 0x1f062dd8aa08e9f) (w 0x9343f8c2231485 0x122405680a707be 0x201c0638119036e 0x7a422084450022))) (q (q (w 0x6740cf8a4903ee 0x298c170815f02c2 0x3c419582c91482 0x7bc1008632815b) (w 0x16ec506411990be 0x1c520afc5c70b96 0x73a0b0ca250a9e 0x1ffc170419d84b6)) (q (w 0x47a0cfc0f10592 0xbfc20e8437034e 0x704497836d11a2 0x3c4170800f0e7a) (w 0x2920d3c2c9148a 0x1fc417f824d02fa 0x24c23a848307c2 0x292406384410a0a)))) (q (q (q (w 0x8145ba8a41015a 0x2914256819f034e 0xb241708033066a 0x1fbc5ba403381e2) (w 0xb8401981ef09fe 0x21841648a4501e2 0x2e1a019c0f1095a 0x88457040a58b76)) (q (w 0x1c1c0ed86ec815b 0x10458940c78ed2 0x69e2af886c833f 0x1ac20c7c231031d) (w 0x48c51b41b7814a 0x2c1a014c0070052 0xa845cd436d8436 0x1134083893287c3))) (q (q (w 0xb7c38f4437889e 0x68e16481a288eb 0xdd41bb818d13e5 0x13fe2b68b788913) (w 0x191a282c31f0d4d 0xa643fe46338c5a 0xc7c36846478556 0x272c56b84528fdf)) (q (w 0xc4a229c103140a 0x251454a426784ce 0x280431847f1857e 0x5d449983b5009e) (w 0x22bc105820f041a 0x105c22888f705de 0x16ec2d147f78206 0x201e19a87068fff))))))))) (q (q (q (q (q (q (q (q (w 0x8da41ec105118d 0x22b6029887b8556 0x158413283fd09f5 0x23f6196876e87fb) (w 0x1bb43b5891d0ed1 0x24be152858c8ed7 0x80e10181c10a49 0x26f2499c5af0e51)) (q (w 0x2da249cc131017a 0x27c454d87fd13e6 0x25bc1a5848892df 0x4224b8cae31536) (w 0x42617782eb02e2 0x143a4cfc023145d 0x26f61d382011672 0x43e212810f08b1))) (q (q (w 0x272e14c82ab0bf9 0xeb202dc1fb00b5 0x13143d9402d805a 0x1316211845510b2) (w 0x92a42cc4e91115 0x2e12445c0690a5e 0x83c0854a0188c6 0xec4229410b876e)) (q (w 0x3f429144538b5a 0x69a07ec44f089a 0x9d457e41a783b6 0xdd4119823902da) (w 0xa4e30082928a47 0x15644f8899d0b95 0x2e40ab8b6e8c03 0x5a41bb85c50b8e)))) (q (q (q (w 0xafc2d882ed0616 0x2b6205cc5bb0686 0x55e169821b161e 0x3c086893705f9) (w 0x27543d749378592 0x36c46947af8f72 0x39c1d683e48f73 0x26762af8a1291a7)) (q (w 0x2212502c19114e9 0x156448d48858542 0x286e07589c4941b 0x23b2517c6d715e9) (w 0x11dc2204a438412 0x11f44674a45883a 0x293e034824e919f 0x10e621c843d0289))) (q (q (w 0x454467881f0341 0xd2c0504a6380d2 0x148e291837c94cf 0x241230fc61f0ae5) (w 0x10400587f508e6 0x29d6022800d000a 0x19e254ac1a90275 0x10c33e8041136e)) (q (w 0x1fd63fa89128cfb 0x3400580051209 0x116c25f86a49227 0x19b423186950d32) (w 0x3400280410016 0x25c234cc45f008a 0x1a36343868d006a 0x1a6433c80eb033d))))) (q (q (q (q (w 0x10400587f508be 0x117c022800d000a 0x7c27a40458d32 0x154103419f909a) (w 0x91c16f813a840f 0x76414881890ce2 0x20141a18aa306ee 0x2c19b83210cea)) (q (w 0xfc00680050082 0x1a82021c67d0086 0xbe433480430d1a 0x37c54a40438cfa) (w 0xbe433480430cc6 0x3400280410016 0x198a020c913007e 0xcac40286a111d2))) (q (q (w 0x1043428315065a 0x10600680050016 0x2340208a751011 0x1d3a021c087011e) (w 0x2ae445740df8362 0x10440480df0d3a 0x244c043808f011a 0x19f415f800d007e)) (q (w 0x19d2338c0430d2a 0x1664346c3291526 0x40c02285b1089e 0x10440480df0d3a) (w 0x244c043808f011a 0x1a5433e800d007e 0x19c432d46998086 0x1600680050016)))) (q (q (q (w 0x195a005c15b0259 0x9d425b83510c52 0x166c45782ef02ea 0x40c2d880050d1a) (w 0x10440480df0d3a 0x244c043808f011a 0x1a5433e800d007e 0x1634286990086)) (q (w 0x1a14002832d0d41 0x1b5c0cb8562800b 0x1a8418e82950cea 0x40c41f86810642) (w 0x23c0468687006a 0x140218695010e 0x1633e85b1008a 0x3ac48984811029))) (q (q (w 0x10440480050cd2 0x1294043808f011a 0x23402088091226 0x1633c8087011e) (w 0xef2006c5110a6d 0x144429940358a22 0x1062888534807f 0x1eba021c511077d)) (q (w 0x1444277404589d2 0x23628887ca810f 0x1eba047c5270f5d 0x144411740df8a52) (w 0x65e288822c82b7 0x1eba116c52b0f5d 0x14b43d7422f8a5e 0xd4628e87ae852b)))))) (q (q (q (q (q (w 0x1eba111c2230f5d 0x14843d743bd89da 0x13a62ba87ae877f 0x1eba276c51f0f5d) (w 0x89c3d743b98772 0x87610e87ae844f 0x1eba110c2210f5d 0x20ac3d742298452)) (q (w 0x147643b87ae89df 0x1eba28fc8710f5d 0x24d43d7452190be 0x14a64c987ae8a4f) (w 0x1eba295c97f0f5d 0x20b43d7452d9372 0x14ce28889d28a5f 0x1eba29aca2b0f5d))) (q (q (w 0x2ab43d7425784ae 0x158e45f87ae8a6f 0x1eba2bacab10f5d 0x14943d746299502) (w 0x195e4e487ae8a4b 0x1eba334c8b90f5d 0x2b043d746719596 0x19e656687ae8ceb)) (q (w 0x1eba33ecae90f5d 0x21943d74681947a 0x1a1e3f687ae8d0b 0x1eba346c84f0f5d) (w 0x2b9c3d7469590aa 0x1a7651887ae8d33 0x1eba115c22b0f5d 0x2c6c3d746a1962e)))) (q (q (q (w 0x1d3e54787ae8d4b 0x1eba3e5c8330f5d 0x22a43d747ed94be 0x201651c87ae8feb) (w 0x1eba404cb550f5d 0x156c3d7482b9246 0x46608c87ae8ab7 0x1daa416c88b0f5d)) (q (w 0x21643d7476b8a22 0x80e10187ae9067 0xa22056c0ad0f5d 0x14440e642898a22) (w 0x1ebe2888936839b 0x42288c51113a9 0x47422c4011800a 0x154149812a823b))) (q (q (w 0x76c44c429392c2 0x24e002809288b3 0x235231bc0050c6d 0x14420484f800a) (w 0x215600288d09083 0x53a140c0050501 0x144e1414f800a 0x14b6002852c90b3)) (q (w 0x1f0a42fc00513d9 0x141ac47c3800a 0x205e002881686b3 0x1f922cac0050b29) (w 0x1432b47e5800a 0x219600289148caf 0x1a620d0c0050341 0x145244699800a))))) (q (q (q (q (w 0x21de0028b3290e3 0x20223a7c0050e9d 0x143f94809800a 0x156e002855a8fe7) (w 0x1f9a445c00516e9 0x1453147e7800a 0xade15b88ca800b 0x2832454c0eb1489)) (q (w 0x238c1c248b98816 0xd1c0c68376917f 0xef416985aa91a3 0x4ac0c888b491ab) (w 0x6840a14191825e 0x19e421085749227 0xcb439545758446 0x259c36e49158f62))) (q (q (w 0xa6c1a4837a9247 0x1ec419c872a926b 0x248e35f8923126f 0x227a4bfc9150ece) (w 0x25fc4be4993904e 0x1d024bfc7b10e56 0x1d9c16489b9954a 0x1c4c1908755122a)) (q (w 0x270e39587b1066e 0x1c4c19089b90ea9 0x1ec448a8767066e 0x15bc13d49c98e56) (w 0x17f41d8821504a6 0x194c3c2861b0bfe 0x12dc1f286510c9e 0x2044326818d071e)))) (q (q (q (w 0x105c4af88c706f2 0x1e9446d884b0b5e 0x45409a82910162 0x18c054834101f2) (w 0x221c40d8157012a 0x2724171821b15b2 0x24143ce81b90f66 0xb8453480c901d6)) (q (w 0x1ddc3c88b351386 0x24543b382310d2e 0xc843aa89370dba 0x1ec44bf83370e26) (w 0xa941bd42158e56 0xd0409d818904f7 0x1ecc56c82fd00c6 0x1c4c48a8767021a))) (q (q (w 0x2c1416f87b1066e 0x1cac10a897f05b6 0xcdc3aa87131372 0x1ec448a87670642) (w 0xc843d842158e56 0xde655287550e56 0x7621bdc4771615 0x76c23bc29d1122)) (q (w 0x1cac16482150df2 0x8ca2b7c3790e82 0x123c29946518412 0x1e161648b528a67) (w 0x76429983410c51 0x1be448284eb0b56 0x1afc3c282c9042a 0x15bc3d6879d05f2))))))) (q (q (q (q (q (q (w 0x74423b45338e56 0x1cac1648533166a 0xbe435f82150df2 0xde43a044778f3a) (w 0x22943a0437988ee 0x11de3aa86f90f5e 0x11dc299c0450b55 0x1eb410a82cf0842)) (q (w 0x8561bc872b0ade 0x26f41d385cd120d 0x1cac3d882cd120a 0x1e9643187b088ef) (w 0x11dc48281ef05c1 0x1cac07587a5042a 0x248c2b787ad06f2 0x1ecc3d8872b0642))) (q (q (w 0x43e1dc810e842b 0x25f21bccaa30ea9 0x8563d8872b042a 0x1ec410a832d0ecd) (w 0x3843a742158e56 0x15ac2c241198232 0x15be088899e88ef 0x172a3d2c4eb0021)) (q (w 0x238c17e47b1892a 0x219a431c2c9146e 0xd9424848918b76 0x8542dd87b30eaa) (w 0x852248c72b0592 0x8542ac84910b8a 0x7e459b44918e26 0xcac39548db8f0a)))) (q (q (q (w 0x12441bc8740922b 0x1d9c18f8713053a 0xde639586f9122a 0x28bc48ac49d1729) (w 0x8543c887770d2e 0x12443a086f90e26 0x16ec18a87548923 0x1c4c2ac82150b8a)) (q (w 0x12443b38923842a 0xde639583790dba 0x165c17081d109ed 0x8542dd87550596) (w 0x124639582150b8a 0x22023ffc2bf0ffd 0x21cc3aa49378a62 0x8540fc82e10596))) (q (q (w 0xde639583790e26 0xde43d6855f0921 0x1c4a1bcc713042a 0x38c36e849b119a) (w 0xde410a80eb0f3a 0x248c39543798e56 0x12444b387668923 0xde638983790d7e)) (q (w 0x2cfa248c227039d 0x2a6c484801f0936 0x165c27a84f70b96 0xc7c3aa49238b8a) (w 0x25fe2e285bb12fb 0x267e15082f90c01 0xde436e897f0429 0x85439587130ab2))))) (q (q (q (q (w 0x1c4e5bd82e086f3 0x34c4bfc49b116d 0x18cc20749b988de 0x1b721fac3f50736) (w 0xd041bb46339326 0x26f618e83789327 0x221c4e1c341113d 0x18cc16487131393)) (q (w 0x1b7417c879d137a 0x18ce395837903e2 0x18cc1bc83350e55 0x1c4e19a83788c67) (w 0x2a224dec8670429 0x7c439549d385aa 0xa140ad49d586f2 0x169c27587b315b2))) (q (q (w 0x18c0adc8330a16 0x2a424f6c249049e 0x28ae3aa8741104e 0x143c482828904d9) (w 0x21542d382d50ba6 0x1ecc0ab837915b2 0x55c46d872a84db 0x1eb44ea82091456)) (q (w 0x1ecc3aa85bb137a 0x16b410a86330d7e 0x209c15f87c08513 0x91c031826d0e82) (w 0x1a5c4f682950512 0x150c4ea87910eee 0x1eb42e385c507fe 0x1afc3aa85bb137a)))) (q (q (q (w 0x56a136c2150c66 0xd0408883010482 0x1d5455183750e82 0xa444ea86330d7e) (w 0xde415a82af0126 0x150c4de87ad04da 0x8543aa85bb0b8a 0x906086883a82b7)) (q (w 0x1b744b883630e81 0x56c3c887770d2e 0x56c19187b3042a 0xca4395415b86f2) (w 0x56c3b3837904db 0x87c444881e82b7 0x18c45f42898342 0xad415780928647))) (q (q (w 0x1c4c47486dc855f 0xd8e39582150f3a 0x18ce1bc831d0e55 0x25f21b1c3630eaa) (w 0x1cac4b886dd1546 0x8543c887770d2e 0x255a34bc15b14f6 0x97407582e110ce)) (q (w 0x18cc3aa85bb06f2 0x1a5c3a082c9042a 0x26bc35f469786c6 0x1be436e872b0d2e) (w 0x10a455b415b82b6 0x56c1b185bb02a6 0x18cc3aa87770f22 0xebc047415b842a)))))) (q (q (q (q (q (w 0xd8e2a8887e842b 0xde40ad826d0ecd 0x1014204851482b7 0xde62338a9e84db) (w 0x1e62319c84302b5 0x9b2288c15b0a22 0x20ca136c44d0b3a 0xee4047444d83ea)) (q (w 0x129e253815a8d2f 0x56a23fc47f02b5 0x12040ad44af895e 0x1326264815a8903) (w 0x56a0d5c1ab02b5 0x12c40ad41a98352 0x12fe25f815a8963 0x56a25dc4bb02b5))) (q (q (w 0x130c0ad44bd897a 0x1306260815a8987 0x56a265c4cb02b5 0x133c0ad44118822) (w 0x1216242815a899f 0x56a23cc47902b5 0x11cc0ad447b88f6 0x1336266815a88e7)) (q (w 0x56a0d8c1b102b5 0x12a40ad44a5894a 0x12e625c815a8953 0x56a0d2c1a502b5) (w 0x6bc0ad41b38366 0x136e26d815a835f 0x56a268c4d102b5 0x135c0ad44d589aa)))) (q (q (q (w 0x134e269815a89af 0x12ca0adc4d902b5 0x12b453644b3895e 0xade0d682b6895b) (w 0x2a7a087c47d021d 0x16cc1bc44d98b66 0x42e202810a86f3 0xc2a229c46908a5)) (q (w 0x9c45cc430b8b76 0x10de2db84368d7f 0x136a36ec5511245 0x280237cc4850362) (w 0x2392389c407080a 0xa944a8472b897e 0xcb43b083370e1a 0x12fc34947418e4a))) (q (q (w 0x101c202826c8eab 0xa3c2bb426d8b66 0x135405784d0880f 0xa3c04984a5015f) (w 0x115c2ea85d10306 0x1d9e3cc8473083a 0x1aa3bbc4a5087d 0xf8c0fc820101d6)) (q (w 0xe84290874f07d2 0x2602035c47f0232 0x1d043cb81198aa2 0xca438643e38f26) (w 0x102420185830ab2 0x1d3e39287410f2e 0x1dfa035c22d00d5 0x142c136853108ce))))) (q (q (q (q (w 0x1c3437981ff089a 0x25442a185590552 0x1d3c3b087950b06 0x1e3c39284090806) (w 0x1d043cb876707c6 0xf8e20e89ba84db 0x10fa226c7550f31 0x160a21fc48b091e)) (q (w 0x100c3ca83cd1166 0x1ae2204c409080a 0x119c23886930b2a 0x20403f81f90812) (w 0x122e1f883ed0106 0x1fc20484670899 0xfc41f680830102 0x7fc506870c889b))) (q (q (w 0x100c24586f3089a 0x113639287410f2e 0x1dfc23f83a1087d 0x1e4a136c26d089a) (w 0x1e5c13681198232 0x7e459a426d8e82 0x9b4389878c887f 0xee423c8856889b)) (q (w 0x2041f6844d0d26 0x1e641f8807f0106 0x11b40fc840880ff 0x1dfc392826d0f1a) (w 0x150c4cd408180fe 0x28344c0838f0e1a 0x1e5c2028403079a 0x9b43c6846d0e82)))) (q (q (q (w 0x1dfc04086f30e4a 0x115203fc04500fe 0x1fc08c408188f2 0x1fe28887410f2e) (w 0x20e20881b302b5 0x258a08cc1f91015 0x126c4bf84350a86 0x163404b807684db)) (q (w 0xe5415281e304ca 0x166418a84330da2 0x156443985c50d9e 0x2a7432086170bea) (w 0x1de03f89f11296 0x105425f847b08a9 0xe3c408843316b2 0x1b8c2e2854312e6))) (q (q (w 0x1dc5af86cf0b76 0x8c407a88f90936 0xd40dc800f09e2 0x7e421487d7052a) (w 0x32400483c109d6 0x201c17c86aa80ef 0x1c1a04bc0e3066a 0xf920f1c6ab05f2)) (q (w 0x62426d42658822 0xfc6111868687db 0x1fb411188a30775 0x101603f88688807) (w 0x2372204c07f1169 0x1fc484444d80fe 0x123e03f89168917 0x18ea288c07f0bd1)))))))) (q (q (q (q (q (q (q (w 0x1fc48f459580fe 0x21603f80848bd3 0x17f22fac07f0bf1 0x1fc2f645f980fe) (w 0x17f603f86408bdb 0x179a2ffc07f0bfd 0x1fc2ee45e780fe 0xfce03f83f28bbb)) (q (w 0x18f231dc07f1285 0x1fc3fe463d80fe 0x1a4e03f89768c83 0xd320cdc07f0335) (w 0x1fc313434d80fe 0x52603f81488c4f 0x27ca2f1c07f0bc5 0x1fc2c946b980fe))) (q (q (w 0x17de03f85f68b27 0x265a379c07f15dd 0x1fc57a470d80fe 0x27e03f809e8e27) (w 0x2a0a392c07f1681 0x1fc57e474180fe 0x1d5603f8b8a8e9f 0x26aa3b0c07f0f8d)) (q (w 0x1fc244476780fe 0x1dfe03f896e8913 0x191a3c6c07f0fe1 0x1fc4e5464780fe) (w 0x148e03f85228f1f 0x2e2300c07f0c01 0x1fc14940b980fe 0x1e4603f89708527)))) (q (q (q (w 0x1b720c8c07f0321 0x1fc4cf46dd80fe 0x1e4e08689b680ff 0x1dfa04cc0990335) (w 0x15642c2860104f2 0x1652300c37d02da 0x16aa3cac39b0c5a 0x12943df47978592)) (q (w 0x36c4474799883e 0x21e408a8b0b0046 0x4fa3cec8a10592 0x11ec3ce47ad81d6) (w 0x1e762d787330f56 0x20722b7c0890add 0x1eac0d782c9022a 0x1e762d7879d0e66))) (q (q (w 0xda42ec818104cd 0x157c4264181855e 0x6940d9809284cf 0xc743e287508f67) (w 0x1f1e19b87a08f83 0xd1424447c18f82 0x1dcc2ab88d10efe 0xc743a887c10d1e)) (q (w 0x2532244c3350db2 0x1fc626b87c18312 0x5b43fec3450efd 0x14aa403c94d1252) (w 0x12243b1480b83fe 0xfd2244c7c70652 0x163404d80190796 0x76c150823909f6))))) (q (q (q (q (w 0x82405447c78aaa 0xf0c1e08931007e 0x16340e881df07ea 0x2542aa884d09ea) (w 0xbca054c4df0b5a 0x51407c82df1442 0xd041c0837f0286 0xdfe469814485e7)) (q (w 0x5121e1c2c9105d 0x125426b43f58352 0x12ec23b85d0904f 0x28cc25385cf0a86) (w 0x11de3d18489065a 0x1c3c18a88730ea1 0xcb43d047518912 0x4cc41b47518ea2))) (q (q (w 0x91c0458091050e 0xdd2143c27d04b6 0x11dc3d0882f8c02 0x1c3c3a887631466) (w 0x11de34787730912 0x1a82244c3b10a29 0x1c9a32bc657021a 0x434431468f88ee)) (q (w 0x2a9438c46a181b6 0x1d46196876f066e 0x1dce190875b0e8e 0x169c166885b0cb5) (w 0x10fc0fc80eb05c2 0x1f6403488349087 0x1dcc42bc7850cb6 0x1dce21f81f91086)))) (q (q (q (w 0x1d1c10d8287039d 0x1c643b782a51546 0xc8419b832d0eb6 0xb8407180770f76) (w 0x11b40fc82cd09d6 0x1b8a03bc5310f16 0x1c642e383350936 0x1d443dd88730b76)) (q (w 0x2bfc3a382cb0eb6 0x7e403b865b0f0a 0x1e443b74077887e 0xcd419482878dc6) (w 0x210e3a3877d0d46 0x218e42188730e31 0x1d6c18f8315050d 0x1d1c3be86a310c6))) (q (q (w 0x1dce03b8772850f 0x1dcc3dd8857050d 0x10fc0fc842900ee 0x3ac240885880ef) (w 0x7e403b87a3050f 0x1dc44887b680ef 0x3ac17082cb0eb6 0x1dcc3a887ba8ee7)) (q (w 0xb2c3ad89b10e8e 0x291a3a8c0eb05c2 0x12943ed47738902 0x1dcc3a8890f0906) (w 0x1dc3a880eb10e2 0x1dce16682e08ea3 0x10b442bc1d70ec1 0x10bc21a841901ae)))))) (q (q (q (q (q (w 0xcd44ce871890b3 0xe4c464849b0dc6 0x1e8c23680770f6e 0x12642fe48638ea2) (w 0x6c067842f0bd6 0x13ec4cc859d09c6 0xe4c27a8a770bd7 0x1b8c2aa886988da)) (q (w 0x1eec19b83390e32 0x1edc3be86a310c6 0x218e3a887a300ee 0x125424d85cf0f75) (w 0x22262a187510f46 0x215e2b0854d10ad 0x1c6419b88430f75 0x11f40a0811510ae))) (q (q (w 0x32421680d70f56 0x10bc21a84170832 0x1e8c3be86a31112 0x1a403b87b70ea2) (w 0x157c19c87ba885b 0x1dc3db83350e32 0x11f421686e288fb 0x13d42f58a22885b)) (q (w 0x1d443d1877d0d46 0x1e2c21680770f6e 0x2a8c3ad447d90c6 0x1dbc18f82910e8e) (w 0x8bc195824f0a5e 0x13d427d84df03a2 0x1b8c03480770f6e 0x218c3c5842d08fa)))) (q (q (q (w 0x11f6200881c885b 0x218c2f5c4850f15 0x233c08a847c9087 0x6e420c876088fb) (w 0x1a8c0648b3d0862 0x2c243db44198efa 0xb24427488f80ee 0x2a9413d87470682)) (q (w 0xc843ad83370e32 0x6c43b7888f0f76 0x1a40a281890802 0x9ee431878b1086) (w 0x13843d585930cd1 0x106448084310372 0x1a8c13d80c9167a 0x1edc1cc83970efa))) (q (q (w 0xe3c3a887a300ee 0x9ee431878b085a 0xfaa1fac0e307e9 0x1d1c20582c908fa) (w 0x1d6c1528aa50b1a 0x1dbc19b83210e32 0x126c44487bb065a 0x210c1fa86e304f6)) (q (w 0x1d443d1842d071e 0x9ee431878b00d2 0x117c1fa880f0dc5 0x218c3c5806904f6) (w 0x1edc2a887510f46 0x27bc0a2407780ee 0x9ec22f82a500d2 0xcdc38c88630f16))))) (q (q (q (q (w 0x1dc3dd832d0ede 0x11f455187468803 0x1c64152840105ba 0xc843b7875b066e) (w 0x1eac03b87bb065a 0x9ec3a887a308c6 0x1de431878b00d2 0x9ee205857b13cd)) (q (w 0xe4c28a89bf1139 0x22da200c3b109be 0xcb43dd44198aa2 0x1dc4b386c4885b) (w 0xc7c18e86e30e32 0x1d6c3be80b88863 0x227a2bdc7470862 0x1d1c03b86c50686))) (q (q (w 0xce437184310eb6 0x10c63b7857b0f76 0x15ee3be86a30f21 0x16ec1948a930e31) (w 0x10c418a85938eb6 0x172a216c431085a 0x164c3b744318abe 0x1dbc47e87bb062a)) (q (w 0x3c44e486e28b27 0x26c407980e10022 0x1dc36282f90f46 0x1b8a3a8c42d0b26) (w 0x1f143ad831f113e 0xb2442687f50682 0x1dc3628593085a 0x7c438c855f03a2)))) (q (q (q (w 0x26343a881f90f6e 0x1de2c980770d8a 0x10b6222847f0755 0x1c00780e10fe6) (w 0xabc29a82ba8b27 0x1a1452884210506 0x19e41f882950aea 0x13c43d42bb8446)) (q (w 0x14d60ee892a87e3 0x1a8c2fa86270e49 0x10743d145758efa 0x117c237891109de) (w 0x62c2f14679824a 0x6442f480cb025a 0xcdc38c41918416 0x1e2c02a82370542))) (q (q (w 0x1eac03b86ff0a4e 0x7c1db83ce8417 0x12400b82350532 0x107423987768a4f) (w 0xf3c1c783950f46 0x3fc293820d0216 0x3e433c804901f6 0x161a024c1030f56)) (q (w 0x12e422e410b8ae6 0xf4c1c7850d0b4a 0x7543db85170afe 0x81c273805503a2) (w 0x24443be82990812 0x3401a820f024a 0x1e2c51387ab0462 0x5b42ba400d81f2))))))) (q (q (q (q (q (q (w 0x1df4161878d150a 0x4ac096801b041e 0x145c27285fc841b 0x7c1e9840d0afe) (w 0x83407f800d0bda 0x45c1f882990552 0x1df4351820f040e 0x1e2c02a81251222)) (q (w 0x34024878a801b 0xe7c21585a28093 0x10342c085bb0b86 0x82c1e783d10f76) (w 0x6fc0ea87b70aea 0x18bc20489b5046a 0xedc2f685f50092 0x1a8c14c82ab0552))) (q (q (w 0x15409289110efa 0x228400687330f16 0x363a3810301fe 0x4aa024c22306a9) (w 0x142a04cc1290132 0x7ec49b41d5808a 0x83624187be8417 0x1d22158c2b10341)) (q (w 0xc543f743558c16 0x1414358435586aa 0x106c082844e873f 0xf4624288e0876f) (w 0x10ae24084af0fb5 0x1a5a22ec55916b9 0x42293c3bd043a 0x13422bac4210746)))) (q (q (q (w 0x836240820d0826 0x56a2bfc41109b5 0x178e0d785a58822 0x12fc2f188551565) (w 0x210414789f48c17 0x6bc049462f90aa 0x2bc31784d48cf3 0x18be23d8ab30ba2)) (q (w 0x24a392c4210021 0x1e623a8c1af02f6 0x11cc55e477788fe 0x1e6612e85668f1b) (w 0xc8a3dfc4b908ad 0x1fbe12387db8512 0x1a64421c1b10709 0x15e243dc8e310c7))) (q (q (w 0x88c292886306ba 0x218e2d3887b0116 0x45409d802f0021 0x6b416a82d310c6) (w 0x154427b486390f6 0x21cc38a48898f76 0x12444487b50eae 0x159c26785cf0cae)) (q (w 0x195c111852509ba 0x24342bc81ad028a 0x44017802b03e6 0x6b404581d10d32) (w 0xd7417f810d10f6 0x88c43188790fea 0xef42bc82028057 0x21e41ae802b03ce))))) (q (q (q (q (w 0x195c11188630fea 0x1f0a015c87b0116 0x14b2015c02b0d42 0xac03182450d02) (w 0x88c34c87ef0d32 0x1f6c11f83588057 0x6b616487328093 0xd6c0d684c7102d)) (q (w 0x121401f41ad902e 0xa2417a83848407 0x6b602481ad048e 0x119c1d885ad07cd) (w 0x91650c8816847f 0x6b456c835d10d5 0x916122838485eb 0x24a144c2b10511))) (q (q (w 0xac608882f710d6 0xac2263c3590fdd 0x50a158c4c7043e 0x145a296c069090a) (w 0x15c44c745178b2e 0x13fc28d864d02e6 0x105c2d9823f09b2 0x17b453045678762)) (q (w 0x136428d81730ae2 0xf9e1d885b307ce 0x32410485670f15 0x117c17e88e3012a) (w 0xbd4263813b0286 0x14b4024802b035a 0x12043d182890562 0xa2417a82b10286)))) (q (q (q (w 0x11ec3d541ad8092 0xac4024814305ea 0xc02024c1ad0512 0x12411e806311c6) (w 0xa260f5803e835b 0x4ea158c8e30489 0x244a17ac81f0342 0xfc01544c7903e)) (q (w 0x43406e82f48acf 0x1240f585668af3 0x1a060fd803e8acf 0x4234cc02b0092) (w 0x159e2bc86990ace 0xb5408689690f45 0xac144866c8af3 0x159c2bc86810092))) (q (q (w 0xf42144c0490056 0x1e8a2b3c02f0362 0x19b420881c315b2 0x14b4242810d07ca) (w 0x142b380430362 0xeb401580490512 0x12414485310ace 0x10e621c84da8387)) (q (w 0x159e24183db0362 0xf940d884110561 0xac00280430906 0x1614481c30ace) (w 0x24c12682f710d5 0x131c50c81c3902e 0xa2624088190342 0x20e2158c35b143d)))))) (q (q (q (q (q (w 0xd6602481c106b2 0xbc17a81110385 0x70e00288190092 0x19b22b3c23b0709) (w 0xd6414481c30af2 0x6842b34005800a 0x1cca0e1c049043e 0xd7402482f505be)) (q (w 0xbdc1c241c38386 0x87c11d81a10386 0x7ec10141a18092 0x93401580490022) (w 0x70e0d082b1102e 0x205c12682030055 0x1240f581a10562 0x80c4e981c28407))) (q (q (w 0x280c31c41c38342 0x93401585ad0a62 0x3e40d082b1102e 0x118c024802f021a) (w 0x104445f4203800a 0x1984535863907ca 0x74444586650406 0x6841588817000a)) (q (w 0x131c086802b0086 0x70c0d88145005e 0x58c2bf402f8092 0x6c40a2824511c6) (w 0x10a401781e901ee 0x514263810d000a 0xfc02481c30362 0x124015802f03d6)))) (q (q (q (w 0x6841588817049a 0x45423d84c6800b 0x4dc1914005800a 0x1240028243035a) (w 0xae10f8092800b 0x25aa017c1af0275 0x7a4125404980ba 0x7dc39140f78436)) (q (w 0x1e1c44b870a826f 0x4dc31c81eb03ce 0xb4c56c413783a2 0x174031863902c7) (w 0x6b607388a68343 0x9f447641c38e46 0x92c5b282b5007e 0xb4c10d815715b2))) (q (q (w 0x68409b81c30c72 0x36c01741378f16 0x1e2c56c810d0e46 0x1e2a0d0c13705aa) (w 0xb540d0806315b2 0x58c3324137826e 0x1caa0b1c05d00c6 0x6b439441a188f6)) (q (w 0xd944438665035b 0x1820e1c7ab0482 0x1ca2030c9a10162 0x6b60d68665087e) (w 0x29444768b0704b5 0x86c0f581631482 0x1eac0d6800f05a6 0x12141f441ad8386))))) (q (q (q (q (w 0x1ca20e1c0690086 0x20b40f3c9d31606 0x1ca20e1c1c30446 0x79c29741f78592) (w 0x1eac56c80630446 0x80e073872883cf 0x514240889d0f35 0x80e2aa8203035e)) (q (w 0x2b6403180f70e51 0x36c394423b8f56 0x19940d7810d0276 0x1c4403187830406) (w 0x8ec3d58ad90f4e 0x1ca20f3c1e7035a 0x79c15a824f03e2 0x70c0fb8ad900c6))) (q (q (w 0x6bc0a141c38f56 0x2b640d783d083cf 0xdb458082c90f56 0xfc03487290786) (w 0x80e0e181ad0f56 0x2944478836d0cc9 0x1eac4e9816315b2 0x24c088867c8477)) (q (w 0x2b433288f110aa 0x274c11d85a705a6 0x2b63d582030446 0x1494101c56b16ad) (w 0x90c40487288487 0x88c4e9824583ee 0x1c443b281ad0f4e 0xf92144c005015a)))) (q (q (q (w 0x2c0c12380b1090a 0x1a44258ad90e52 0x70c0d68289007e 0x9ea158c7ab13a6) (w 0x137c47d858d090a 0x1a40fb82b10412 0x155414485ad007e 0x140568711146a)) (q (w 0x6b43d381c31096 0x1ea419b8728815b 0x6b43d387531122 0xc9445587a88387) (w 0x137c056838f0386 0x6b43d387110446 0xabc42a8a1e8387 0x440e1824711e2))) (q (q (w 0x2b43d581631116 0x20341d641c38e22 0x2b6403180070756 0x6b43d581c305aa) (w 0x155427a41c3815a 0x137c0e1838f04f7 0x2b40d687a70446 0xa040fb82fa8513)) (q (w 0x92c12383df028a 0x4401881631116 0x2b43d5828913a6 0x222c12581ad007e) (w 0xa244e98163015a 0xa244e982450f56 0x1e9c00287650386 0xef41214031835a)))))))))) (q (q (q (q (q (w 0x1e9c00287650387 0x86c11d8711035a 0xdfa0fbc03105a6 0x4c409a80eb07b6) (w 0x3dc0f489b1007e 0x58c021881b0e52 0x1eac0568031001e 0x19e2018c1ad03ee)) (q (w 0x2b65698179043e 0x8c26081af106d 0x16a423d889b08ae 0x58e0188115111a) (w 0x58c08a80ad0045 0x79a056c03108f6 0xd447241ad80c6 0x2074049852d030e))) (q (q (w 0x21e410f8223035a 0x45423d80ad1136 0xc32018c1630062 0x1fb2056c3070b36) (w 0x11241dd87231406 0xac12541638b5e 0x10c34581fb00c2 0x1a42988657106a)) (q (w 0x3e4018844902c6 0x1a2a015c111021a 0x43403188f106da 0x21542ec41878222) (w 0x23b40c3825a83ef 0x7ac5208ad916ca 0x274c34582d31036 0x105c1f3423b8e66)))) (q (q (q (w 0x117c24087230e4e 0x2540d781ad0a5a 0x1a2c16a810d15b2 0x8ec104821b0446) (w 0x8ee33b80310e66 0x15dc39984c303ed 0x92c10f86570112 0x90e11d805d03f6)) (q (w 0x32439383b10fa1 0x4ec22f84810e46 0x24c0d781ad00c2 0x92c104821f0486) (w 0x16cc224804303f6 0xc411d805d0cae 0x7ee2ff8a0880c3 0x215441b42438c9a))) (q (q (w 0x90c064813b035e 0x1ccc23084ff02e6 0x1c84393841702c6 0x17432b83b10b66) (w 0x1c8c01884670476 0x5020b1c0610a62 0x90a122c48101d2 0x4ec064846109fe)) (q (w 0x58c20b816702f6 0xec423382450e4e 0x1c8403085310e46 0x8ec02e86570b66) (w 0x118c01540618062 0x214a015c0610062 0xac3938481083e 0x16a4427402b8476))))) (q (q (q (q (w 0x132c0fb873280c3 0xa0431b8061155e 0x6bc049821f048e 0x1862408a17028a) (w 0x18444584a5088d 0x12040a0810d0012 0x58e56c873280c3 0x1840fbc68b05a6)) (q (w 0x5040a2810d035e 0x274c5b940618902 0x174399821f1482 0x5ec09f414180c2) (w 0x18c0a080930222 0x58a030c48100c2 0x37434582d300c6 0x50a0a0c06101d2))) (q (q (w 0xb4c24081ad103a 0x18407480dd0d16 0x3740fb41638282 0x70a0fbc06101d2) (w 0xac39680310892 0x4441b687010436 0x3a406e868b02c6 0x2a20e1c14100c2)) (q (w 0x10a4396824d0522 0x4441b687010436 0x3a406e868b02c6 0x70c0fb814100c2) (w 0x104401f40a98056 0xfc21c83e481bb 0x2a406e80430902 0x58c09881f70386)))) (q (q (q (w 0xc422480610282 0x10441f540618056 0xe3c1c98723090a 0x225c38040a980c6) (w 0xa0c12381d103e6 0x174049855b043e 0x174c2ea868b0986 0x2b6442a82d505a6)) (q (w 0x3a601587330e5a 0x137c2b582230a49 0x112427a8b5709ba 0x1c9c07480a90aaa) (w 0x1124015872d00c2 0x2ca054c7010062 0x88c51d807901ba 0x6bc08681870d16))) (w 0x18c044836d055e 0xf3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163421384845592134983488684036),(2,106115154387097),(5,28110772063615235758661640),(6,628933992962789452862047068183),(8,10872832132),(11,26391030841349),(16,3136275280045185146885),(17,972865490711134341),(18,495233748600561796288919838868),(20,4340913555048982131126227610738821),(21,1031424932062765209),(22,125358554259597),(23,689133216293068936),(24,100616656592982),(25,1148535015250239645),(26,13423403111),(27,11274821639),(29,16980074540),(31,128108407095399),(32,128108406833255),(33,14362927207),(34,15369789542),(36,8560081978854747611269),(43,9740205143287027277828),(45,8560320680630114459781),(48,7859137233099466940481),(53,1031441426146566246),(54,70125076996477583451422852),(55,900812294115631236),(57,1139510223070298156),(58,737835537376152736075700518941),(59,17047134377),(60,564555972911987856828718571665),(63,37781367125933608912781337),(64,999917328870744262),(65,999917878022512785),(66,1823983139865886726),(67,125359560605799),(70,125359560630375),(71,1044959371652808806),(73,11678236816),(75,7084364962158684577836),(76,1785010515350129382309738221568006),(77,7247896585),(79,19647332167681341858709510),(80,24482445096286304323436550),(82,68726255214637),(84,6752319073479965220929),(86,34088820228122),(87,122060556402833),(92,562986241667588151),(95,122060555853971),(99,8412580083309285474341),(111,1071980969417031782),(116,824257699197952144),(118,307041169782271833354883268628),(123,8560113508450185797768),(126,1315882817539224526187935760129796420176756740),(132,688330328327437770552456183826),(133,110620697468896131712155694),(135,968384431072108646),(139,328789163828887577),(140,815244452360388652),(142,65289927305006456155340946),(143,963857191877664914),(144,963870386419859607),(145,963870386419851410),(155,7379521881134630494280),(156,109961968525449),(164,20272937906553600628922716093518413842),(165,7248584771),(167,102815210102916),(170,3247009808023399145499),(171,77075773301490041740353689),(173,122060287901856),(175,1026922981165604956),(176,125355869315179),(180,549474892626935839),(189,10805829785),(190,117658147291287),(192,77077802492882694366929065),(199,77078318979195461024882713),(200,119790360402781995772444074232451812098052),(203,783718705347706983),(205,19344510362924130330869766),(206,559605119375428575655932231843),(207,486445391383642117),(208,1148536115768516761),(209,1031424932129874068),(210,12953329823),(211,68726255099945),(212,10805813401),(213,10805813393),(214,972870438513459345),(215,10805780625),(216,12953329817),(217,12953329809),(219,6862873411289568616472),(221,4353895526037841027107),(227,11544125607),(228,7084364974254520827968),(230,125359560679527),(233,247724370804678691),(234,1062977070777532518),(236,35738289020969),(241,864785696656367660),(243,972861642219069576),(253,477433792404406302),(254,815242252061605928),(257,131398418047021),(259,3800358072196287201305),(261,1031448572972048517),(262,69219194518215277396828304),(264,10846928735012546469922),(265,10847144907794660253730),(266,1044959369504800839),(267,10847144912193109418018),(270,92919941062758),(272,96218610196582),(273,100616656707686),(275,100616522457190),(276,100617059360870),(277,70126036357782601903415398),(278,128108474212454),(279,128106594902118),(287,463918595274227734),(288,1148520721598849171),(289,262472003563726273747127353364),(298,396351403905458184),(299,842268249416818790),(300,212947450041573385342862540804),(303,531473140380360726),(304,737829794609565677363315097612),(306,7969898772232433442952),(307,563006585048506404),(310,567026109965509932066913099796),(313,61026049794084),(317,55531914428461),(318,102266461061291),(322,17114194087),(323,1031441424804249753),(329,14622988732959850749964353413442600964),(330,128108473950310),(331,35738087710761),(335,202684525636100104),(343,97318390276254),(347,7674714822310257369228),(349,8449568158045003128934),(352,104465887043750),(353,531454995149824019),(355,4501537032622934810643),(372,463924643527991334),(376,396351403905458196),(377,35893070864194038476836061860214530098),(380,5704785945),(385,855784546461073431),(388,3984951634067068723268),(389,562984042241605658),(413,16979828780),(422,14610105065593773359110),(424,131407277514854),(426,99510097756188),(433,68726255484964),(438,6752287546632903573640),(444,463922444504809545),(445,7933059319032997683348),(461,11953868503918762827780),(462,11953940561512800755716),(463,815235099330314264),(473,179226167279687),(474,179227241021511),(475,4353854988144777551891),(476,118210990497894),(477,14362935495),(478,15235047526),(479,131406874861670),(481,1148518522441425049),(488,905316444572688532),(496,55528357437478),(497,8412706208291262996680),(502,120960776273953),(503,267409557292726604991842942982),(504,22542538711057),(505,222658218786882),(506,972877035851686024),(508,1513269952768245776),(510,454905896783683620),(512,35667112162822691536674889),(513,8449509606301105283174),(514,19042721724462630468452358),(515,16040583271),(516,163424709612943488351884935172),(519,1513254010118275088),(520,14027399313),(524,4612140932573193478164),(533,139102516355219),(534,68916889262824526382792836),(536,68726255484973),(539,2069038538899434169059723526389776),(543,1031423831812808851),(550,2324550989006577582086),(553,9408303396187145691161),(556,3984951630217771065385),(558,6899897520870222831644),(560,463922444504834121),(562,122607493243043),(569,14564384981),(570,105564190449728),(571,14228562004),(572,14564384969),(573,14564384921),(574,76774722550804790063079560),(575,14564368585),(576,14564368537),(578,14564270233),(580,4353927053985891147849),(581,1783494179163750429),(582,121510532145350),(583,37782953550438543214755846),(584,68311061118291729234288742),(592,59380406231075),(594,1810645),(595,2072797),(596,1810589),(598,122060086403229),(599,16980353237),(600,14832803997),(601,139103052660764),(603,23488880670),(604,1827031),(605,2089183),(606,1826975),(607,17114587351),(608,14967038111),(610,14497276102),(612,14967087321),(613,14967087265),(614,14967054497),(615,14832836817),(616,122060556402896),(617,999920078052524192),(618,122060556402848),(619,122060556337312),(620,3800452665933491224649),(621,120960776274080),(628,140203772993638),(630,131407277252710),(631,7969961829224621981798),(633,454901499743821865),(642,842272646321373208),(648,1783450743219552262),(651,554007632735428646),(654,1031442525658071142),(655,8449401512213265809510),(656,1031441426146426982),(657,2398292924906760011800),(659,8560257634633377931366),(660,1071984266945257574),(661,1062975419631042662),(662,905316444572688534),(665,125908175700070),(666,454886104903131141),(667,69218382631766610765037670),(669,9408370958979327320134),(670,4501537039771236974642),(672,481941791554625581),(675,8389435443),(679,8389484589),(689,115461271609446),(695,65289373781070560779034777),(697,1648378493627318318),(698,959382732597141666),(701,1143983029191368733),(703,990910678767501457),(708,60480387555345),(712,54429986775078),(713,8412706206641659748499),(714,217710416461890),(722,999917878022242449),(740,563017030409355309),(749,14351864145614343290884),(750,213862125764674),(751,1643063366544856558554850835611652),(752,14647012050793696116740),(753,999917878022185105),(754,14794586003383372529668),(755,220459195531330),(756,163424709428498565612926271492),(757,139652540604488),(758,1841997538375368710),(760,3252489),(761,2760969),(762,1765436344710070278),(763,13903864545800483934175238),(764,1805968741356404742),(765,3186983),(766,224307486228546),(767,216061149020226),(768,309510399698819962280727650310),(772,3350807),(773,9408812373322373718169),(777,3252517),(778,125357748953229),(779,3350821),(780,3252551),(781,3252519),(783,1328622920084013102),(784,3219755),(787,19345137664821423367127046),(788,104465886896230),(789,89070240825411),(790,3252549),(791,9408839397669856608409),(793,17114259615),(794,60476360892425),(795,131403519107230),(796,900808995714924616),(797,1769970184598601764),(798,3911128624576359579676),(799,774708206148550700),(800,32039338422149743168847878),(802,1765455589251022864),(803,32039338422151393174601734),(806,396363501956341780),(808,91812442480676),(810,756693807639068712),(811,8449433037409784758374),(813,139648849559684),(816,1026909785281298532),(817,729668911339962396),(820,7933005282983690838118),(824,1044943977483362406),(826,1031432078418583654),(829,100063477383175),(834,1031424931995656294),(835,1071982616738316390),(837,98966919331972),(838,968384433085423718),(839,1736788),(840,864780198695960640),(841,2393487760056462351299445629517828),(842,9408663734190483832934),(843,8560307181928007909478),(846,100616253915238),(850,1031432078150107238),(860,37781736065329678384349190),(863,7248273455),(875,35737819275309),(878,563005483590893597),(889,14610114065644726231046),(892,990906280721260697),(902,3726688201035088969732),(905,2535489387292104488356479324364806),(914,117112149655684),(919,905332938588864598),(926,104465886912675),(927,14362787959),(928,309507981847180725325595394054),(935,1697249090063535636489),(936,11678261401),(938,30528181156633157591678980),(944,32039338422143145293692932),(947,1837537374759305261),(949,68915856024422285364953133),(953,99516809502868),(955,15369674953),(959,37781367125934157930405894),(962,1031424932129742981),(966,140202162692294),(967,1805970391362158598),(968,4611983291740613484550),(969,824258248752439443),(970,32039633615105215064195076),(971,124258908299445),(972,15906668589),(974,139650258903159),(978,125909316288644),(982,7969952806079697199254),(983,6752323574879495544935),(984,14832083052),(985,12953436321),(988,6752323570481449033864),(990,4362584109),(991,118761685926038),(992,10805059625),(993,99517145063570),(994,8389492795),(995,55530974715945),(996,864796144299327633),(997,1139536611417333862),(998,1026915284316102803),(999,15168135315),(1001,495452587550883862),(1002,68727664713757),(1003,70126147164364328548991108),(1004,8560320691077555454115),(1006,999917878962200774),(1007,117661167190105),(1008,4353927053985890885673),(1009,15168348338),(1010,117110136389781),(1011,125906229436562),(1012,35737349365785),(1013,8191345276105998401687),(1014,1031433178601300070),(1016,999920077514481705),(1017,8117540287063797440674),(1018,855784546461098086),(1019,160627900459416695916788569122126245863430),(1020,7896030720147173081234),(1021,9298190461722250543268),(1022,309504959495729198902536282118),(1023,4612217497064990793783),(1024,125908175700131),(1025,8449514108801221181593),(1026,824256599686299750),(1027,37781367125941305494183942),(1028,68613218786218541195608166),(1029,8707894637618642919526),(1031,68726725189661),(1032,47834460618772),(1033,574473094970082794893888233608),(1034,120960776315028),(1035,106114751733918),(1037,100616656674966),(1038,824256599149428880),(1039,869295345141883030),(1040,56631627382820),(1041,8560320698775009566884),(1042,8389361723),(1043,122059750637661),(1044,972894630654935187),(1045,71939646556238516089069670),(1046,7416352317238737576038),(1047,37782031213234857670189062),(1048,9334507413243614011412),(1049,1062975417483559014),(1053,140200283398294),(1054,35666558697448435058401299),(1055,391848905669009433),(1056,140200551866512),(1057,106115624206489),(1058,120960373481631),(1059,1062977070777671843),(1060,4353854988144777797654),(1062,59380540940324),(1063,7010587004609315938448),(1064,140202632290487),(1065,8449581680390569140357),(1066,140200551833744),(1067,269901456376331069369736019972),(1068,144296506944124279746712028237870504583174),(1069,8560320698775009304709),(1070,124259244089522),(1071,8449581680388623147161),(1072,120960574849172),(1074,65289927142860925175013524),(1075,8389607525),(1076,32644723754743981976821766),(1078,68726725320740),(1079,50583441154115),(1080,959382731254734996),(1081,8389091373),(1082,463904850171019305),(1083,65289410665554807276904584),(1084,968374537145335961),(1086,67627213692964),(1087,563009333827960868),(1088,8560320698774203957381),(1089,531457195314110505),(1090,24741763293189),(1091,104465886945443),(1093,108312969625746),(1096,8389435451),(1097,4362444832),(1098,3726638666390345908244),(1100,486444290798067748),(1102,486445391383535689),(1103,35738288889881),(1106,463906499706937385),(1107,824258248953725061),(1108,990910129817165977),(1109,68726255534148),(1110,40134926188561),(1111,391847256133091353),(1112,963870936913961112),(1116,114907354079273),(1117,7969952814327443783833),(1118,139103120826522),(1120,3247018800378709966856),(1121,8560194570494699421841),(1122,454910296507842580),(1123,4353827965997123420182),(1124,563000536862466116),(1125,62870636635070971071570060),(1126,8389361709),(1128,35738087579677),(1130,115461003173990),(1131,999917878961709203),(1132,50583374045252),(1135,549710666189287095060753203272),(1137,106115691372688),(1139,995403825450491986),(1140,68725181472797),(1141,59380406312996),(1142,8449410519962276364451),(1143,140203706007647),(1145,4353823444802960932889),(1146,35666780062882019517325337),(1147,423386199433338905),(1149,531485236082286630),(1151,1148548759414038623),(1152,50583374045204),(1153,1134996176338190460),(1155,990909029164671124),(1157,4501537037571811065906),(1162,68724644487197),(1164,454889953663721480),(1165,59378996977705),(1166,486445391383207977),(1168,1148522364423282710),(1170,14026637360),(1171,9297974263098257735804),(1172,4362584105),(1174,328789163828871193),(1175,59378997141549),(1177,14362771575),(1178,35737819275296),(1180,100066363891861),(1181,7896030720147173081237),(1182,486444291670253609),(1183,9297978736455878959163),(1184,17114316911),(1186,531457195313979417),(1187,819722210310119483),(1188,35738087579673),(1190,4362412064),(1191,139100367978524),(1193,139100368142364),(1194,48380659310599),(1196,105564659392553),(1197,17114710079),(1198,12215287927),(1199,51682885672982),(1200,3246811620502199762961),(1201,1062975417148006469),(1202,1513254009849815056),(1203,35737148039193),(1206,88859811120687052333850632),(1209,1062975419295498403),(1210,24483552076567813023670276),(1212,495452590638030889),(1213,887291046114533458),(1217,68727664713805),(1218,12952371228),(1219,116561655046169),(1220,30239724216328),(1221,3246955758233149841433),(1223,9371423412789482602512),(1224,3726638666388533878789),(1225,12818325536),(1226,7896030721796641939608),(1230,68726255288365),(1233,4501537032622733451283),(1234,58830650449961),(1235,562998337637425172),(1236,68725181620269),(1238,15168086163),(1239,35736879603737),(1240,100617461989524),(1241,69217681669002059599462444),(1242,14499438109751106387972),(1243,100617462005910),(1244,563009332753702937),(1248,1135009372893569078),(1249,105007722766361),(1250,139102718173332),(1251,990910679572963476),(1254,16980476117),(1255,116561655931029),(1256,752157769398411337),(1257,100616455266451),(1259,60479917916205),(1260,8707908163813708038344),(1261,1783483732930953282),(1262,990910679707459780),(1263,4353854988144777797702),(1264,534854781217969167059612000392),(1265,65289927305006456155340949),(1266,65289853518002668559966306),(1268,68726725304412),(1269,990910679573217301),(1272,1024107),(1274,7084410014100092207265),(1275,67627213692996),(1276,68726255288356),(1277,35736879677476),(1278,1031449121452834983),(1279,12818325552),(1280,51682885673030),(1282,3246811620502199779345),(1283,3800421132487614578713),(1284,26307452958),(1285,35667112131297494144983062),(1286,68724845813801),(1287,4353927053985152835622),(1288,495452588020785193),(1289,68726725320772),(1290,454911396825079828),(1292,7969817686545936883848),(1293,1139529467276206233),(1294,4362313745),(1296,792726454156722215),(1298,8389484645),(1299,3800421132487614603289),(1300,8338788606713825362083),(1302,7969817696441138856084),(1311,99517748903973),(1312,1148518522240229545),(1313,8449410519962142138407),(1317,17114579007),(1318,529894556218609826057891037206),(1319,8560194570494699405465),(1320,100617260679327),(1321,463926292795432998),(1322,16913375409),(1323,106114952568933),(1324,100617395003524),(1325,104466155495590),(1326,3726638666391285735444),(1330,534854781218009700555769921681),(1331,1643036129143503411737708472762374),(1332,815249400431583365),(1333,463926292661215268),(1335,9297974259800998035580),(1336,628941851350168900648740094115),(1337,8117526774614708363421),(1339,486444290798067732),(1340,8449599694786998206597),(1342,98967321321521),(1343,35666558697448435058401305),(1346,463904850170945558),(1347,90712930852902),(1349,100617461989397),(1350,65289853387414776134705298),(1355,119988433544692036161126406),(1356,68726725124125),(1357,8389238813),(1358,8389304397),(1361,35738087776304),(1362,35738087776301),(1363,8449599696438547783828),(1364,8389582949),(1365,1031445275377049801),(1367,990910679573217413),(1369,17114521790),(1373,1148536666665402566),(1375,999920077649633427),(1379,124258908332215),(1380,130298906689604),(1383,792726454291169289),(1384,14027391113),(1386,905319193217540233),(1388,9408663734191557648528),(1389,76773468010057842678898696),(1390,216195324652560401),(1391,9740479889253112872969),(1393,4362526767),(1394,1148536666665402518),(1397,12818325545),(1398,963835197349601287),(1400,83019436843093),(1401,35737148137504),(1403,7084364964907732607040),(1404,531476438982516743),(1405,7379400247656378327068),(1407,815249400096039045),(1411,6383334649110935617672),(1412,8389435484),(1413,7969961814379671527572),(1414,102816484917292),(1416,64080447601127274652033046),(1418,69218973125754597615673480),(1420,7969952807180618244249),(1422,9371770237246971764868),(1423,1031423831544315944),(1424,8412616112100734443564),(1425,9334867688567876165660),(1426,4161200135),(1427,4353931535042644164655),(1428,653654103178505948025053118473),(1429,9297974257601974780028),(1430,8191327264457341788313),(1431,10256772556582583205911),(1432,124258908332195),(1434,99516809420947),(1438,1144013822027309205),(1441,999917878961954963),(1443,99514124288044),(1444,815243895423434780),(1445,64878568857667),(1446,15168430258),(1447,4381453615153120744519576616009768),(1448,3726638666391285768221),(1451,60479918055469),(1453,563017030409297997),(1455,102816484261916),(1456,5571448183400665096262),(1457,9297974253752878801020),(1458,1148520721599053990),(1459,973056536625236998775969464324),(1461,968374536876777616),(1462,35736879677448),(1464,7859128216003466666008),(1467,35736879603729),(1470,391847256401567769),(1471,12549718044),(1472,815243894483910684),(1473,968378385771700377),(1476,3726634162791054057501),(1479,139650124718138),(1480,140202229817494),(1481,68726255485005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e409d80c914b9 0x1cb422f84850e46 0x1840188727082e 0x2a40d780630056) (w 0x1e40d6406181d2 0xac07480a900c2 0x18608680108057 0x1ba03cc0891039)) (q (w 0x1e409d813f090a 0x224164800701b6 0x11c5b640078222 0x90a03cc4850286) (w 0xec420b89df09ca 0x4ec3d580c905d2 0x15bc037846d08f6 0x65c00480790f16))) (q (q (w 0x4440b380890122 0x1e740bc86ff0efa 0x121401240098412 0x1a7432d8b3d0046) (w 0x1c08882c90012 0x4444db83c302f2 0x1e08882c905fa 0x5e40128485027d)) (q (w 0x1c3d180eb05fa 0x1e1e181110592 0x1a72004c2c91459 0x196c09a82ff13a2) (w 0xb2459a8aff05c2 0x24c023802e8047 0xbfc1048229046a 0x5bc0ba8376804b)))) (q (q (q (w 0x257c2ff864f096e 0xffc270802501f2 0x1eac20b842f09f2 0x1df4164847b1132) (w 0x11b444a80c914d6 0x1b8a012c39303a2 0x13843b080cf07ea 0x11c02683ff09c6)) (q (w 0x226456d842f09f2 0x243d5810d082e 0x225406480251616 0x1a8c164846d0726) (w 0x18c2012c1d10efa 0xbe3be83b50c76 0x2459e81c1136d 0xbc2788040809b))) (q (q (w 0x2b6c1d780471026 0x4543d58463118e 0x1e7402680f9021a 0x1e2c0e884f10852) (w 0x121400386ff004a 0x1bfc00380250f16 0x11ec01187aa804b 0x32417040238bd6)) (q (w 0x1eea017c2c91022 0x10d437183210936 0xa2c06480e306e2 0x1eac5c188791616) (w 0xdcc2368393005e 0xa2c56a404d8592 0xb245c1887908fa 0x24c56a81e680f3))))) (q (q (q (q (w 0x2d82054c2f70516 0x6bc1328143075e 0xfa206ec09315aa 0x89432d805f0082) (w 0x231c1d782fb0452 0x1e7416480f9021a 0x37457582fd08c6 0x1eac231802f071e)) (q (w 0x1e74026878b00f2 0x9401184f10592 0x1e4a011c0070dfe 0x196c14e82330412) (w 0x7440ff81ef0e32 0x15b44c740258f0a 0x161450e829711a2 0x150c3ad8719053a))) (q (q (w 0x1eec2878321066e 0x10cc1fd849b071e 0x118c17080c91202 0xc44538402f882e) (w 0xb24113862911da 0x9b43dd404189d6 0x1e2c1b8846d0642 0x1eac5c180791452)) (q (w 0x13ac3718041005e 0xb8432d80c901c6 0x1edc3c28025166a 0x1c16483730046) (w 0x12044e240238dfe 0xb840e882670f76 0x111a012c0eb0592 0x120425783bb07ae)))) (q (q (q (w 0xdc4147852901be 0x7141bd83730642 0x7b438c802505f6 0xb840e081ef0f6e) (w 0x1eea012c2c901d6 0x1edc38c8025034e 0x3ac17081ef03da 0x2c7418040258592)) (q (w 0x8cc3db82090f0a 0xa740ec8341034e 0x23442ae8640805f 0x28944368b77052e) (w 0xc743db86e30eb6 0xbc38c81ff066a 0xbe0e8877d0d46 0x10ac257888b088d))) (q (q (w 0xbc3dd80418902 0x1e8c07582e1004a 0x1c16486ff0046 0xcf43288b648047) (w 0xb840e8803306e6 0xa7412e82c901d6 0xb2407582e10082 0x51405584da804b)) (q (w 0x6bc017c481095e 0x1cf45b28855067a 0xdcc12e80250382 0xb2407582e10066) (w 0x1364a786e0804b 0x1e140ff81ef0c7d 0xdf40c4802e80bf 0x29ba017c7170552)))))) (q (q (q (q (q (w 0x21540178079866e 0x3ac17082fb13a6 0x1c5a017c2c9004a 0xbf408680790082) (w 0x3ac17081c115d6 0x9601780250592 0xbe0e8820913f5 0xbc03ccaeb05f5)) (q (w 0x129c26b402f8592 0x109c3cb40e98976 0x7bc00887af008a 0xb2417081f90f0a) (w 0x4c61de819c8223 0x230a09fc1af0289 0x5061ad88e3102e 0x1084164808d0b55))) (q (q (w 0x58e298824e811b 0x9401985bf0679 0x59e182871906e6 0x13642ff81011411) (w 0x40623483b108a2 0x12bc46a87f30e01 0x3244d386c882df 0x25e08c89b1012e)) (q (w 0x1c5c0bcc5511425 0x1c5c23680970726 0x4343a8813a812f 0x23b20c3c1fd05be) (w 0x3dc098803f04b6 0x61c59a863f0436 0x16fc5348063161a 0x1c6404b8a4115b2)))) (q (q (q (w 0x1c2c0f182c90462 0x2d3449287f0812f 0x25cc27585430552 0x10cc24a838f1642) (w 0x1c2c23684171202 0x2cd431f82e10192 0xd40d040f795fe 0x3dc38881150d3a)) (q (w 0xb2457f8b350c7e 0x1c6404b86e503c6 0x25c372802f0e0e 0x21da017c7010e0e) (w 0x24843884097890a 0xb2417e80f91706 0xcf207bc71903c6 0xdac56a8365012e))) (q (q (w 0x78c38c83c301ee 0x1d4420880e8812f 0x1c6407b836b10aa 0x2a204bc09703c6) (w 0x25c01740a9890a 0x9438c402f8e02 0x812012c6e50b7e 0x8240e0823515be)) (q (w 0x16542f8871916ca 0x1c540b0886d0aba 0x1b945bb81d10e12 0xe84414805e812f) (w 0x59c3828b7f012e 0x2c6437280250e2e 0x494075848305c2 0x17e1e087010592))))) (q (q (q (q (w 0x25e0c9894d0dc9 0x1c0407bc0330e31 0x1b220b3c02f0e1e 0x17c3558167012e) (w 0x25e383802f0e1e 0xbc38780f70679 0x129422040f78e02 0x11fc0c3c87102cf)) (q (w 0x86c5b28718832f 0x65c07980e10022 0x1c04164809701ee 0xbea04bc02f0e1e) (w 0x64c10d82c91326 0x3cc00886ab129e 0x8bc29340f781c2 0x6764e187f4832f))) (q (q (w 0x20841c7847f0885 0x21c40e88119033a 0xb244a780f71362 0x7bc4d940f78d56) (w 0xce44d786c8833b 0x1c3c35580f70dca 0xbc387805f012e 0x111a02fc7070e02)) (q (w 0x12bc23f87f30aea 0x3de16487e2812f 0x2aea0b7c47302dd 0x5be0b7803508e6) (w 0xb2400781cb0ff1 0x21c27e8444835f 0x12bc4e681af0fca 0x5bc09282c90b56)))) (q (q (q (w 0x8c404681fc810f 0x3ac012811105c2 0x9616480870d56 0x11141c78ac91399) (w 0x14cc3f284ab0e2a 0x16ac26e802511aa 0x1c3c02f87190592 0x963838701005e)) (q (w 0x3ac043c8b10fc9 0x108416487c305c2 0x107c012408d883a 0x8ca012c02f0e1e) (w 0x2d940fe820912b2 0x1c64019833d0482 0xb2407582e103a2 0x94380802f0e1e))) (q (q (w 0xd4c02a825482df 0x17fc3fa86250dca 0x172c2cc849d0202 0x1c242d785510b8a) (w 0x58423882c905c6 0x406182834109e2 0x176422a8035077d 0x107423984bf158e)) (q (w 0x1b2438581010e22 0xcf41a087190066 0x17c1be889f04e2 0x1c6401986c90326) (w 0x1aac017870f0e02 0x1c1c012871702de 0xa9c12a84048203 0x1f920d7c27100aa))))))) (q (q (q (q (q (q (w 0x227a0e0c1a3110e 0x704372837d035e 0x1c5419e830506ca 0xcc36481930202) (w 0x1c0417186730e32 0x1c1c012802f0e1e 0x1c2c0b786ab08e2 0x12ec2ea402580be)) (q (w 0x146413b8210805f 0x11cc4ee40338a2a 0x82447d822280bf 0x5be25d88508203) (w 0x8bc0a04025804a 0x9438c41418446 0x3744bd8144804b 0x105c242808b00ca))) (q (q (w 0x6be08c883281bb 0x1b220e0c5b10fc1 0xc54195870511d2 0x5a424785c48387) (w 0x71615f85bb1546 0x1c243398b7f0e0a 0x1e4438380250e06 0x1c2433981c30e0e)) (q (w 0x8d20e1c0250e06 0x165200ac0150036 0xfbc1be41cb8b72 0x70e0e1870083cf) (w 0x1c020f6c4a509a9 0x2bc10641f381d6 0x12941f1841d0972 0x119c23887110d56)))) (q (q (q (w 0x11020fbc3c108be 0x7ce0f9841f0902 0x943818a4b115d 0x13ac2d582bd040b) (w 0x812106c1f30d56 0x8340a78705057e 0x1c4420f84bb0926 0x7cc355881508e6)) (q (w 0x53e1d380250e06 0x1c4425a81031415 0xd431f89e3017e 0xf042d8804509d6) (w 0x1c0c0f986ab03ee 0x1c02102c41f004a 0x16ac060863f059a 0xe9c0a7843b040a))) (q (q (w 0x1fac22b40c1883e 0x53e20f84730972 0x1fea060c0c10e31 0x13ac5984205808a) (w 0x18fc2298562841b 0x7cc35580e101e6 0x1c4438080250e06 0x1c6420f844500be)) (q (w 0x96c52142118182 0x81404882cd140e 0x3cc0ce81510c7e 0x12ec22280bf0926) (w 0x84402f8711083e 0x9438181f30d56 0x3c443040918182 0x29ca048c0c10122))))) (q (q (q (q (w 0x227c38886c9083a 0xcb43838343115e 0x3040f986ab0122 0x1c0c1088705057e) (w 0x24638c8701004a 0x1ca060c47307c5 0x6760128703107e 0x1c040ce80c10e21)) (q (w 0x7cc35580910782 0x67601d87048183 0x5d425b40c18182 0x193c08188af089e) (w 0xe4402f85ff0e22 0x165c2cc84f5071e 0x1c240b085c50b36 0x16c4048871503ee))) (q (q (w 0x9438181f30d56 0x10220b0c0c10e2e 0x642025c04b00a2 0x220c177819b01a2) (w 0x4b409582bf128a 0x1c542a8816080a3 0x24606087170122 0x1c0a060c38f1041)) (q (w 0x2a320b0c0251546 0x3ac2158481138e 0xd0c4a7889f0d56 0xaa437280250e06) (w 0x104a0c8c70102c2 0x257c07c852d035a 0x135425a84bf0e22 0xd0c1bb818909b6)))) (q (q (q (w 0xaa437280250e06 0x64438781e302c2 0x2b44074419b86e6 0x150c4348119048e) (w 0x1c04104894f0b9e 0x12140c4870b05d6 0x1c3c0f1819b06ee 0x19cc15486e50322)) (q (w 0xafc1b985b10e12 0xa4401287030686 0x466253871902c2 0x1c5a0b0c06902c5) (w 0x9438181190172 0x58e0ce81198e12 0xbb20c8cb29046d 0xd24593419b8696))) (q (q (w 0x6b629f853c833b 0x12ec25681c30e1d 0x19cc3c886c90e32 0x1c1401287030e12) (w 0x960b187170232 0x110208cc5e31081 0x19020b1c41d08e6 0x9403941e3831a)) (q (w 0x69418a815080e7 0x164c26a849301e2 0x107c25d84a5102a 0x11fc01287070eee) (w 0x242012c7190e02 0x96012870b094a 0x1c3c03981c30e2d 0x1efa012c701004a)))))) (q (q (q (q (q (w 0x1112039c41d08e6 0x1b2048c4750a0e 0x289c50386ed0412 0x11cc24087650d66) (w 0x23a036c8150ebe 0xeec38f85ab0392 0x140427e806d08e6 0x107c2228815074e)) (q (w 0xb74400869080db 0x24403680e101e6 0x1ddc38f85cd083e 0x21bc42c406d939a) (w 0x23e2b0854d0726 0x1d62048c39f0d59 0x41c28840e19546 0x137c13d41c38bc2))) (q (q (w 0xdcc4a986ca8393 0x7de198802483e7 0x1752108c6190a21 0x102c26d41198232) (w 0x8a63cc85ce844b 0xc5c012423b894e 0x90e17c86ac8483 0x139c20442458e4e)) (q (w 0x83c2da87e10fa6 0x93620584d68497 0x99e06684970e19 0x16cc1d8853b08c1) (w 0x15ac4ad859084db 0x9de2da851b0a32 0x9ee20182230a6d 0xa060d5841109a5)))) (q (q (q (w 0x1c72141c8410bb1 0xa0414182899122 0x1cb426f85150ad6 0xebc39884b11556) (w 0xa062d684bf0fba 0x1c8455586dd0e59 0x1c8c14086cb0e62 0x12fc3ee872f094a)) (q (w 0x1ca4238872308be 0x1ccc237872708d6 0xa0e1ea84d08503 0x12bc4ee84bf0fba) (w 0x1c8c14087330517 0x11bc23887290e4e 0x262140c45f08d6 0x126c3b080cd05e2))) (q (q (w 0x162204cc99116b6 0xd2c2ec86410ad6 0xdf42a78a9d0682 0xa942ac86d706ea) (w 0xa943c881e6819b 0x1ef41a586d70ab2 0x494390871f0cee 0x76414e860083cf)) (q (w 0xbe40c786e7054f 0x19dc39981e70d5a 0xb8c12e85bf0e42 0x11fc122418f8e3e) (w 0xbe405041e7890a 0xdd4417858d0696 0x156415287911126 0x2a642fe42458dae))))) (q (q (q (q (w 0x153c04f85ed0ece 0x1fd204fc3750546 0x16b428b42a38d0a 0xad627285408563) (w 0x92174c5590b09 0x25942c342f183ea 0xa642b88643022e 0x128427a84090bb6)) (q (w 0x137c07d80390aa2 0xbd6107853507e2 0xbde35e82f90f35 0x92183c2f90d81) (w 0x9742b4430d9016 0x14c40fa8a4e8623 0xc5e015871a83eb 0x92191c4bf0c5d))) (q (q (w 0x8b44404325866e 0x7fc01243538402 0x150c2ac850f03ff 0x11440b981fa86b3) (w 0xdc63cc89cc86b7 0x1ab20a0c1410545 0x1ef435942a3866e 0xa8c01286ad065a)) (q (w 0xa8e362802f0682 0x275a1bdc5551235 0xa84012437f8542 0x1ac447486a6873f) (w 0x19221d5c3150656 0x9c41d6c40f0bda 0x160c2c283f70146 0xf041d0835913d2)))) (q (q (q (w 0x1b12051c4dd0cce 0x1adc1d886bd0f1a 0xebc1d586bb0146 0x21d4177851b02e2) (w 0x25e436081c10b3e 0x83c2d882a30d86 0x2bcc3a782368147 0x941ff829d0e26)) (q (w 0xd2418e85c70b8a 0x70450885970696 0x1ad410781c50d62 0x28e05186b30cce) (w 0x28c1d0c2a30d85 0x5c12c40a38d5a 0xa641084259822e 0xf412c83b301fe))) (q (q (w 0x70428d87d309ce 0xfc42d882c31696 0x10343204211841e 0xa64125801f07a6) (w 0x11c402a8117040e 0x84401c80ff09ca 0x1f4c5a581c107e2 0xe6051820f0b62)) (q (w 0xe410781030fa5 0xe7c2c240398146 0x1442051c5430aca 0x120450d40ff8be2) (w 0xf1c07f8190840f 0xaa42c58237013a 0x1d8a07fc03d0692 0x64108c8110eee)))))))) (q (q (q (q (q (q (q (w 0x11341a685e1002a 0x2742ef424b8556 0x16142c580170aae 0x842125c75f0496) (w 0xd342f08015003e 0x8d411b82ab089a 0x283c082875f0496 0x2d2c4bc87650ed2)) (q (w 0x3fc01e81c109ce 0x16c428d87d302e2 0x83c01c81251422 0xd044218038802b) (w 0x8dc5088291002a 0x217c3944015841e 0x10cc012879b0902 0xf241e383c5141a))) (q (q (w 0x8d615586348423 0xf1c20785f30321 0x8d42c2858b0aae 0x103c1fb89e88497) (w 0x155c32342598b02 0x13945a582590b06 0xa642f686490382 0xf401c81250496)) (q (w 0x1f4c0b882350a36 0x966508820f0b62 0x1e9c08480b70421 0x1e3c30382590762) (w 0xf40b880150496 0x146c3e9859f0b3a 0x16c450889790382 0x5601c8125041e)))) (q (q (q (w 0x5419883290e61 0x1c7a01ec2a1004a 0xf405bc76d066e 0x5415482a1004a) (w 0x6442f983f8807b 0x146c11a858b078e 0x49410785b1007a 0x210c05b403d8072)) (q (w 0xa4450883410072 0x8dc15082a9004a 0x5600a820f007a 0xf60a180bd0289) (w 0x28441a580ff0a35 0x50c07c87d2816f 0xe141488237008e 0x11ec1078a110682))) (q (q (w 0x3fe01c81b1002a 0x2da0e0c3430edd 0xe4092820f0b62 0x2e4205bc0ff0ede) (w 0x2acc1a08a8501f2 0xe400a847b016e 0x1b8c1958732802b 0x23a415f88750382)) (q (w 0x2de28982768073 0x3fe59786090bf9 0x260c07f80b70b45 0x49410782ef0ada) (w 0xd3c2dd89470072 0x5415f82e310ea 0x40c36d40398b62 0x175c25f832f0d4e))))) (q (q (q (q (w 0x1b141f8898e816f 0x3fe00a856d041e 0x2dc36883350e3d 0x260c439802501fe) (w 0x542b588e90072 0x83c1778883114a 0xafc43a834f0682 0x2b9201cc5b10b76)) (q (w 0x1d8c3b2841d08e6 0x2dc54d864081ff 0x3e408183f101fe 0x2a9a07fc873004a) (w 0x1adc0dc847f16e2 0x22b435681050ec2 0x1af43608495002e 0x219c2e386470c82))) (q (q (w 0x2dc2eb8a9b097e 0x9407f86b30d76 0x15ac107856d10e6 0x19ec44188a50b76) (w 0xbbc43a834f0682 0x16ec4a3820f057e 0x45c3c540b785c6 0xbd43db8aab001a)) (q (w 0x1eac10782e30962 0x2a6c4c7400d8206 0x3437189f107e2 0x5405b86c50f46) (w 0xd3c10782ef1106 0x16ec4a382bf10ea 0x3601c85b105c6 0xf74055802700dd)))) (q (q (q (w 0x39426d8447027a 0x1b2a013c4810962 0x6c424080270f5a 0x6a4013406f8d1e) (w 0x8c403787630da2 0x9e15f82ef01f2 0x42428c844b0b45 0x185c0f28001037e)) (q (w 0x17f411980170c0a 0x21cc54d857d0bfe 0x9c43385c513e2 0x251c01c800d024a) (w 0xbbc45280150b76 0xafc2d882e3041e 0xd044a080148003 0x1cca006c2bf10ea))) (q (q (w 0x340e087bb065a 0x600082bf10ea 0xfa006c2810d59 0x5e123824900d2) (w 0xb82013c41302b5 0x290201cc1f90596 0x104c26b403f8592 0x2de239845680df)) (q (w 0x202207fc4a70645 0x34c48041098b4e 0x4f623d84d4822f 0x61e0758481030d) (w 0xa7a0dfc3350049 0xca4012404f809e 0x7c60f8802483cb 0x92108c31d0049)))))) (q (q (q (q (q (w 0x97419f42358aca 0x92e12e833c8493 0xae212cc25d04b5 0xacc012425b84ba) (w 0x9ae135802484ef 0x1ea134c2690049 0x97413e407b84ba 0xa6612e895884fb)) (q (w 0x920e3c25d038d 0x1f2c012429f960e 0x31e12e80c68557 0x57a159c36d0049) (w 0x9743e6415f84ba 0x95e12b80248573 0x9217ac6750049 0x60401242af855e))) (q (q (w 0x81612e82048303 0x92098c25d0261 0x7d401240498092 0x7d615c8b34804b) (w 0x225212ec3070ed1 0x1e7a06ac39901aa 0x7943a4425d84ba 0x7444d842b98422)) (q (w 0x1adc17c8780860f 0x1b0c17c87a0863b 0x66e083819a8647 0x1d42194c2bf0d25) (w 0x1f141aa432f851e 0x79419ac5590663 0x7cc3708373066f 0x21cc0f2433d8d96)))) (q (q (q (w 0xd3e5af86ca867f 0xd0c36d8b830d99 0x168c0a484170682 0x1a9c2d686d302d2) (w 0x52619e86d105f2 0x10cc59a89630cc5 0x1b7c06c81ff0f0a 0x1d842f2854b0c06)) (q (w 0x125c2a186d30cd6 0x4206cc6cb0d4e 0x1b7c0ff8b3512e6 0x5a6009838f0732) (w 0x208436f81ff05c1 0x5a421980c90036 0xb1415f86cd01b2 0xb1c0a482bd0b42))) (q (q (w 0x125c2a182f90d4e 0x17041a786cf0d96 0x6e19e86d10b5a 0xe3c3668a8b0865) (w 0x1b7c0ff8359038a 0x6c26e859d09be 0xd3c36786cb0da6 0x1564335833d0da2)) (q (w 0x16ec22e86ce8037 0x6e365801b0b8e 0x12fc23681190da9 0x118c36d86e308be) (w 0x1b4417c86a70036 0x2a443c40d9867a 0xb2401880071706 0x2a40e286cc8153))))) (q (q (q (q (w 0x1b5406c86cf0d96 0x6c231846d0db6 0xbe435386d30cd6 0x5a00dc33d0da2) (w 0x1b1c0fe81811006 0x1454104820f0ad6 0x235c1d980cd0a32 0x165c0e584bf0c32)) (q (w 0x172c2e286e3092e 0x11ec2d686d30cd6 0x1f1436782cb0782 0x1a9c22480a90d9a) (w 0xcf4368801b05f2 0x9145af40a98d96 0x1f1436786d30cd6 0x33619e86d10036))) (q (q (w 0x33436681a10dc5 0xbe435380a9006a 0x2a6365833d0da2 0x5cc24b85b903f5) (w 0x118446385cb0b8a 0x16b436986d515f6 0x23fa066c4630036 0x3e4158895f0ad6)) (q (w 0x1b3c5b2883b0412 0x1b8c00d87c50b8a 0x2a436d86cb0592 0xaa456e894c81b3) (w 0x54107819d0bea 0x1ae41be40158b5a 0x54363852d0312 0x17fc0fd895f01f2)))) (q (q (q (w 0x125c2cd85b90336 0x1b3406685cb0b8a 0x19ac05486db01b2 0xbe435385ad0da6) (w 0x5600d833d0da2 0x286400dc0dd0125 0x33625a8af08153 0x215414285d50602)) (q (w 0x118c31980dd0036 0x3761b5802e81b3 0x104413288e709b5 0x1f0406e809315aa) (w 0x1b6c0218463082e 0xbe435384850c16 0xcf436886e30c66 0x36425a8b108087))) (q (q (w 0x2c407c813502b6 0x7a40ab881b1362 0x1d4403187b90022 0xc401f8ad908c6) (w 0xb242d6842914d2 0xcf436882f90d4e 0x324076403f8d9a 0x9b436f84e50222)) (q (w 0x1b6c20b83790802 0x1b5401a846d0342 0x1b2c01f86c70086 0xbe435385ad0d9a) (w 0xcf436886e3002a 0x10e19086e0807f 0xddc156816b0bed 0xd0c15f8aa305da))))))) (q (q (q (q (q (q (w 0xc8436740b18cd6 0x16b43658ae30162 0xfc00a86e105f2 0x190200ac33d0da2) (w 0x16f4485403f8696 0x18a41a08b228163 0x74457f8b350cc6 0x1e206ec2c912a6)) (q (w 0xa7406e82330412 0xb2400a85bf009a 0x1b2c4a982f90d4e 0x198c0f4813080f3) (w 0x20141118a69021a 0x1a5404580790d8e 0x16fc02680150592 0x254c37182f90d4e))) (q (q (w 0x2a9436640798d96 0x16fc02686cf00f2 0x10a03cc6cb12a6 0x10e36580790b7e) (w 0x176073805d0289 0x1e60cb810f0021 0x21cc36783150d95 0x1622045c0430dc2)) (q (w 0x19740cc807d0ae6 0x179c1f9816d0c1e 0x2a744f8837506fa 0x1b4206ec559054a) (w 0x5436980dd0116 0xd52045c0430dc2 0x1b84439808b05f2 0x794045c6cb0086)))) (q (q (q (w 0xd1c2f640ed8d96 0x1b1c04a8929052e 0x1b7c0d782c90d2a 0x219c2a186cd0bfa) (w 0x1f1405c898313e2 0x54369866b0b76 0x22c36580430dc2 0x3b436882f90d4e)) (q (w 0x541a786ce802b 0x9200ac6e30116 0xc440ea402584ee 0x22e0fc82950087) (w 0x147c0e282230d99 0x22c108826b0d9e 0x1b44369866b0b7e 0x3b60fc829503aa))) (q (q (w 0x1b3c15d8aa30d99 0x1b840268321054a 0x1b4400a86d901da 0xb244ff87f481db) (w 0xa943678aa30d9a 0x1b44370804d0642 0x466152882e821f 0x5436886d30cd6)) (q (w 0x1f143674131821e 0x43c2a881310422 0x1b82076c0ed0dbe 0x1b4c3358321054e) (w 0x1f9451f410f802a 0xbec10482270466 0x76436683410592 0xa7400a86d9154a))))) (q (q (q (q (w 0x1b1c368810f0d9e 0x10ec3f9410f81da 0x143c20f822705c2 0x1b7c17d804503fe) (w 0xb2449488670682 0x171c2a186cd092a 0x1b3c2dd87c50172 0x1b1c087804d0422)) (q (w 0x1b6436886d301da 0x14c4b640ed802a 0xfec31e410f80fa 0x52620f85328263) (w 0x1b8a076c0ed0d95 0x150c2c6840b01d2 0x3a44e686d881d3 0x54335882f0dc2))) (q (q (w 0xa941be81890da6 0x71402640e98da2 0x8440d186cf0d9a 0x3a436886d30cd6) (w 0x26c4366404d8d96 0x1b1c10886cf0002 0x1b2c0ff80ed009a 0x107c563400181d2)) (q (w 0x3a61668800809b 0x5436c87e5083e 0x1b2a000c0010d96 0x22443674157929e) (w 0x1b2c0ab86e10422 0xd20abc0010dbe 0x5a63c684730516 0x26c422381d10181)))) (q (q (q (w 0x155436f40c181d6 0xb820b5c1570002 0x30616480c1010e 0x18b4325854f0945) (w 0x5ce1fd839b0f2a 0xcc29f841b1345 0x2bec244861b0bc2 0x127c1e086db0c96)) (q (w 0xfec0b9805f0c7a 0x13d40cf81d7071e 0x1b4c335891d09ee 0x137c2d680150db2) (w 0x55c00086df01da 0x24ea019c16b092a 0x30416489b10902 0x1a9c24088ba82e7))) (q (q (w 0x7440b986cd08a6 0x247427b86cb0d8e 0x7241c784df02d6 0x1b6c529820902ae) (w 0x1b641e080350f1a 0x436f80ed002a 0x1b3441f86a682e7 0x111c06086cf01d6)) (q (w 0x7441c7847f0642 0x13d436a86cb0d8e 0x5cc36d891d09ee 0x1b84259816902d6) (w 0x1b4400a86d90862 0x436f80ed09be 0x6371803302ae 0x41b983370d95)))))) (q (q (q (q (q (w 0xce2398b42802b 0x5437081f30001 0x1ea45be87588003 0x187c10b40158d86) (w 0xf8413989a50942 0x2d1a060c55503b6 0x2076c2a91546 0xce40004157837e)) (q (w 0x5ae195876e82d3 0x76c2af849b10fd 0x606195800082e7 0x1dbc19c89670001) (w 0x66e3628325065a 0xc943ad81c103b1 0x8c3a386ff0642 0x66c03b832d0ede))) (q (q (w 0x67619d80008337 0x1dbc17c82a7037d 0x1df435186c50656 0x1dc37f819b0f76) (w 0x8c0b5419f8002 0x67e0cf800100ee 0x1eec3be80b9171d 0x67c3a380010336)) (q (w 0x1eea0b5c00102d6 0xc543ad819b10e6 0x15ec3b7419f83ca 0x5ac0cd87bb033e) (w 0x8c4d786c48337 0x67c3b7819b0e8e 0x8e03b86ff02d6 0x76203bc2a90a45)))) (q (q (q (w 0x12c4000416b8682 0x67e19380008337 0x2a624280690151 0x24bc449840b07d9) (w 0x1e41d286688343 0x8e0118732835f 0x2992072c0e50001 0x201ec063007a)) (q (w 0x63404f41a98352 0x27e36b8377113e 0xc920dfcb1f05c1 0x126c3aa86fd10ae) (w 0x10bc06b80cf0932 0x1bbc1c98a1510d2 0x21a20e0c4170cde 0x126c466408f811e))) (q (q (w 0x79437e800103d3 0x7ce376832d0656 0x7a40fec8731691 0x118c0e086f0842f) (w 0x36c23286548383 0x4443c285d505f6 0xdd437483410592 0x70437d82a5154a)) (q (w 0x7cc01182f90d52 0xce400083210dd6 0x1ba2088c2170dfa 0x224c552818901b2) (w 0x16bc17c86a90046 0xc8437581f30222 0x1baa06cc2170dfa 0x84437e811191d2))))) (q (q (q (q (w 0x36606c83251702 0x126c46682110221 0x1aa41b980ff0dfa 0x8c06c86f705f2) (w 0x21cc37e40d983e6 0x45c08b490672 0x1ff206cc0d901ff 0x1bbc07f86fd068e)) (q (w 0x2d3c4d841118cde 0x7043c886e88383 0x1aa40c480eb0902 0x92c088889f06ee) (w 0x1bd433786ef0dfa 0xdcc07f815301b2 0x259c3544111860a 0x44455283248383))) (q (q (w 0x1bd424081c083e7 0x44419280ff01b2 0x1040e486708383 0xeec1c786fb0a72) (w 0x22a422381bf1362 0x259c35480eb0856 0x10616484af0782 0x6fe1ba83410e79)) (q (w 0x1aa407589b1012e 0x10437882a512ce 0xc940f986e90382 0x36437a80ff0222) (w 0x25e07480108083 0xd2c1be89150e81 0x1bbc08c409f813e 0x1bf410880d90cde)))) (q (q (q (w 0x10602086eb0642 0x1bf418a833f0dd5 0x10602086ed065a 0x1cc206cc0f10001) (w 0x8a074c71b031e 0x12ec011402f805e 0x3fe2ea802281e3 0x1bd2088c31d0ebd)) (q (w 0x21920c7c6ed05f2 0x215a0e0c75108f6 0x11b404741f383be 0x24e40b18120811f) (w 0x8740e7412182ee 0x944129876082ef 0x4f625c813c842f 0x1cc2122c3230ed9))) (q (q (w 0x139c0dd42518512 0x94e3c680228377 0x2abc31c84b90065 0x1f7c4c3841d08be) (w 0xd446a426d824a 0x107413680230f1a 0x9b609287df130e 0x107425f87eb016d)) (q (w 0x49413687df130e 0x2de4c384a50046 0x1982136c4a90001 0x7bc4114277821a) (w 0x45434e428589d6 0x1214032813e822b 0x4fe1b2802280cb 0x3ac20f848102cd))))))))) (q (q (q (q (q (q (q (q (w 0x1e4403f80a082cf 0xdd436b834b141a 0xa7434d877915e6 0xc8439640a18f6a) (w 0x2a943ab40a18142 0x294415740a18142 0xa5e18f80008517 0xbaa153c79116fd)) (q (w 0x5bc01142b18686 0x46c260845682df 0xaee47780228237 0xb1617c84a50d1d) (w 0xc43f684490775 0x6341cb83ac858f 0x224c44e84f50b1a 0xbae26f8555054a))) (q (q (w 0x1c7415f80b10c81 0xec0008a1d16a2 0x1fa40cf40b18676 0xa94551871d0603) (w 0x2da18ec2a30e3e 0xb243fa40b788e2 0x3ce07988a6863f 0xeda191c4850bc5)) (q (w 0x7e40b043278b6e 0xcae022835282c3 0xa2158c2bf0561 0xb1c13d4029800a) (w 0xcde5928b6684f7 0x20c219cc5b30801 0x16dc3fb433b88da 0x3f657c80fc867b)))) (q (q (q (w 0x8a00dc7510035 0xd5c011434786ba 0xd4e2748022869f 0x8a1abc36b0045) (w 0xd84011435d86be 0xd861b4802286bf 0x8a1b2c3670045 0x174c01143678bae)) (q (w 0x8e2e8802286d3 0x20a6c14d0001 0xccc00040e381c6 0xc6618c80008667) (w 0x2077c0ef0001 0x59400041ab8356 0x5460a981508003 0x3d203dc15300f5))) (q (q (w 0x54c12440f582a6 0x6d60a981b482cb 0x3fa0a9c1530495 0x2ca124c023080e) (w 0x12e41dd40b38822 0x4fc1b3424b81be 0xdb623488c086d7 0x28821cfc7650192)) (q (w 0x66c22343a58522 0x4fc1b443ab81ca 0xece2528814875b 0x142a124c0f10491) (w 0xbc62a1855905e2 0x1204072819b0881 0xede2a388ae81cb 0xef63b4839302f1))))) (q (q (q (q (w 0x54a1dfc34701fd 0x1143cb43c3827e 0xd7c1ae8092878f 0x440f7877286bb) (w 0x11cc08e40f581ea 0x1ed422c8788823b 0x11b435b43c98dfa 0x34c53b43d3930e)) (q (w 0xf5636187b50f12 0xec41c8835b06f1 0x16642dc85af08ce 0xde625c802286b7) (w 0x1da21c8c417085d 0x273a050c7430142 0x6e402543d7887a 0x3243f2812f0252))) (q (q (w 0x10fc19589028097 0x148411e8b14825f 0x10941058010847b 0x1cc418a875887b7) (w 0x3e41eec2ef057e 0x82411e84ef048a 0x8741ed83b90b62 0x88c3a281af008a)) (q (w 0x9120d7c7b508f2 0x8f62d8842907ba 0x4be10e812f0e61 0xf7629081f90e61) (w 0x1b0c081823d0f42 0x1d140d787a9025e 0x1bf43c482090446 0x854463412f8f6a)))) (q (q (q (w 0x9140a087450206 0x1b0c23583dd0f42 0x14c434b87a90b5e 0x50602286fd0f12) (w 0x4bc0a088030e61 0x4be37e87890f6a 0x1744818a55108d 0x10fc29884850ea2)) (q (w 0x142a0a0c16104fe 0x200c13f89fd0622 0x94298816103f2 0xd4c12d4025800a) (w 0x24620b0c369070a 0xd441bc41af80aa 0x1db210ac3c10776 0x5600a87590686))) (q (q (w 0x2dfc0a3830b0e39 0xe3c30a8001133a 0x2abc483872d03ce 0x3bc0c4819b14f2) (w 0x16a415e889f06ee 0x1cb2000c2f90d1e 0x12540778a7904a2 0x1cc438e85bb0b8e)) (q (w 0x19dc390877f0d1e 0x1c740008949068a 0x532000c2f90e62 0x129407884930f22) (w 0x1c8417c868f0b52 0xb4438d87310cee 0xb5c34540018002 0x1c840e2414785b2)))))) (q (q (q (q (q (w 0x296438d414d8cee 0x40a3871d029a 0x8f601d80018e62 0x411e82a50601) (w 0x273453c8798847b 0xb54169801101de 0xa9438d87e9095e 0x417c868f154a)) (q (w 0xba077c23d0e3a 0x96e44f823d8682 0x600080ef033a 0x29e42e787990649) (w 0x4417c868f0fca 0x3be00082cd059e 0x9fe3ac8aa50e89 0x9fc43981790ead))) (q (q (w 0x241c1c78a790592 0xb3416780110fca 0x416582f90d1e 0x7143a1427f81de) (w 0x224434d82d38ef2 0x443f28a790592 0xbe434782cd059e 0x64c0ab42d78002)) (q (w 0x18442fd821285b3 0x138c00181e10586 0x24d445589f909be 0x19fc16c838f0026) (w 0x241c39a85b10e96 0xb243f28a790eae 0xb3416780110596 0xe17c868f0002)))) (q (q (q (w 0x40c1d7811d0ea5 0xc02a812d079e 0xb2c16b874d0e6a 0x16a4557845f0592) (w 0xe8c13f82d9071e 0x4941678011120e 0xb3417c868f0fca 0x11cc3d440038002)) (q (w 0x1d643a28343115e 0xb2c15e80ef0006 0x442d48aaf0592 0xb3417c868f059e) (w 0xb4c3da40018002 0x616280008007 0x3fa009c93f0eb1 0xb3c49340ef8972))) (q (q (w 0x91c1488374823b 0x86c44381330682 0xc9c54b41339036 0x194c31184b704c2) (w 0xd242fc80850a22 0xdd40c6819502ba 0x24044088aa306fa 0x11ec25e8b2c810b)) (q (w 0x1ea423d84c482bb 0x11b414a8035010a 0x1dec34f87890fae 0xa9448181b90f42) (w 0x50440140858f4a 0x4cc3a280c9010a 0x36c59580e71206 0x1e22042c0eb01c6))))) (q (q (q (q (w 0x155410e8a77105a 0x2b8c04287b505d6 0x1d14152837d032a 0x240c064869f0266) (w 0x36c59587a101ce 0x1d12042c0e301d6 0x4ce2d785b10062 0x13520a0c55514ed)) (q (w 0xa5425c8035091a 0x5043da87a50fae 0x36c59580e70192 0x11ec042876d0362) (w 0x50607587a10f12 0x24c208807b056d 0x9440b80170432 0x6c429681970226))) (q (q (w 0x39c48180e30282 0x2143b680db1656 0x48c0c284d4802f 0x6c400284850a5a) (w 0xec441e8760804b 0x1d643eb8295056a 0xe543da83150f4a 0xfec0128789142a)) (q (w 0x105c4808433092a 0x1a7c00b87a908c6 0x3ac3d080c90ef6 0x2cac07389030372) (w 0x1db4002874501b6 0xda200bc133010a 0xc943da40258682 0x1a3c3ea8156810b)))) (q (q (q (w 0x21410887570b76 0x1bea089c16701b7 0x55c08986c1135e 0xbfc07c81268227) (w 0x64c1458247008e 0x3ac3f286c10436 0xc16489b10192 0x16fc34d82110eae)) (q (w 0x44c0f880db010a 0x71c17d400382ae 0x36e1ab82fa810b 0xc43982970ead) (w 0x44c0b487b48227 0x49e09f82fc8227 0x120422381bf1115 0xa7405089b103ea))) (q (q (w 0xdcc07581870df6 0x3fa075c4a50006 0x224c00141418682 0x44c07586c10326) (w 0x61609f831e81d7 0xd0417e888704ed 0xb240018a690f7a 0x6e61b980eb04ba)) (q (w 0xd0417e80cd01fd 0xc0dc86fb03b2 0x33607582c90d1e 0xc45c1816b0df5) (w 0x97400180cd0f4e 0x1d0a066c37301d6 0x33600180cd154a 0x33606683210ead))))))) (q (q (q (q (q (q (w 0x16e40c689a903f5 0x1e9c4af85c706fa 0x4fc0938b8301f2 0xc3bc829d0142) (w 0x1ed424d837304ba 0x44c075868f019a 0x1943c340a18596 0x198410480e7047e)) (q (w 0x221c17d80f9021a 0x49c01887f5109e 0x28437d82cb027e 0x1961b980eb04ba) (w 0x1ed403287910e85 0x1a6c3bc8113019a 0x3343da849b02be 0xc08980eb0d1e))) (q (q (w 0xc5419f87568007 0x23ca032c0030ed2 0x12f407f40a18b62 0x19419687b4819b) (w 0x1352001c0030ed2 0x39e242806581e2 0x3ae25381b10279 0x124c26a817b02a1)) (q (w 0x10ac01d841f01e2 0x1cb201dc4af0902 0xd2c1f740038006 0xe1406688168227) (w 0x1d4209ec347019b 0x4fc52d415f86a6 0xefc25c811e82d7 0x87c40f82fb05aa)))) (q (q (q (w 0xd1c00281a50f66 0x9b426a411f827a 0x6e61da89de834b 0x6fe14783610125) (w 0x1c7a072c41f01c9 0x8941bd41c782ae 0xd8c3af8495090a 0x7d600181a9077a)) (q (w 0x12041d5838f09f5 0x157c06381f50d1e 0x71e00186ed038e 0x16bc49984b911bd) (w 0x8663e2871c83eb 0xc10ecb7f0511 0xe3c0bc422582ae 0x148a11fc4810756))) (q (q (w 0x1b9a12ec1db053a 0x89412e82618082 0x71e0018125038e 0x25d212ec3931339) (w 0xe6411c858d0136 0x26e15484fb072e 0x674136c1570e61 0x15541e44277838e)) (q (w 0xf0404d427f8006 0x15540ed812504fe 0x71c3b687c70006 0x1c7a04dc00304ee) (w 0x3c4011427f82d2 0xa2e5ab82898ad6 0x9dc04d800304fe 0x1bf40b486e68137))))) (q (q (q (q (w 0x3f204dc1c70136 0x71e2d7884d0942 0x1c7213bc1570d59 0x89413642b596fe) (w 0x17a404c42bd833a 0x8cc13989a50d26 0x26442d8804f03a6 0x11bc43e88eb0182)) (q (w 0xba42af884d06c6 0xa64027c7c703b6 0xc15e875d0d06 0x1db204cc09b0d66) (w 0xa04cc09904fe 0x69c1d082f90f8e 0x26404d8003057a 0xcbc07f409984c2))) (q (q (w 0x26e25c837909aa 0xd8c47480c70571 0x26424d80030e3e 0x31e38f81670d1e) (w 0x126c069846f0831 0x8ce3e282b8834f 0x1acc0d3871f0f8e 0xc04c80c70aa2)) (q (w 0x135405781b4818f 0x1f404e810a836b 0x18ec2f7865900ae 0x8e44d284fb0032) (w 0x15540ed8899123a 0x11ec253809a8033 0x1d74092801880af 0x161a03ec3250532)))) (q (q (q (w 0x3044b0863b0c8a 0x23ac48e8899067a 0x34c44a83970aaa 0x6d204dc46f03b6) (w 0x3fc22d84a70306 0x1d9425c83b908f2 0x226448e875f0136 0x1d74341807d0546)) (q (w 0xc942aa829903b6 0x1f4103868e80fb 0x3f431689da8137 0xff4250859d0736) (w 0x221449e89a509f6 0x1dac2d7846b035e 0x15540ed875d0eca 0xa0c1f1409d8006))) (q (q (w 0x12e4129847300be 0x12bc04d82a3013a 0xc9414c807d0d1e 0x26438f80c70eda) (w 0x27dc2e4407d8006 0x135204dc55f0726 0xa3c3a8809d894e 0xc4a060c02301fe)) (q (w 0xdd2042c13f010a 0x1f453e80c7847a 0x16b40fa895c81fb 0x60e24d8b088217) (w 0x6d6001868f0132 0x1d4404984a70afd 0x1e220fac48506a6 0xc943d44207864a)))))) (q (q (q (q (q (w 0xc103894d1712 0x644107843684e7 0x1bcc07f85f1096a 0x1a7c154874515c6) (w 0x257a107c1950682 0x6c07c828d0576 0xb2400382fd05f6 0xdd41be8341041e)) (q (w 0x1ea42d7841708c6 0xc9415483c105f2 0x940ec400784e6 0xc0038b570ad6) (w 0x12e44ff80fe800f 0x2640da82a9000e 0x1e07e868f00fa 0x6e17c81830741))) (q (q (w 0x264001868f000e 0x13cc0f1400780fa 0x253401b8a9b0e42 0x28945bb81791252) (w 0x1f404c8003004b 0x3f624e8b92806f 0xde0038167006d 0x27342a182890b09)) (q (w 0xdc00382a90e62 0xde003816700fa 0x9601289af0741 0x8420dac8910d61) (w 0x10a44d781b50f8e 0xdc00180250006 0x1e04c807d000e 0xe8403e89af0131)))) (q (q (q (w 0x1e1308037000e 0x960d480e307a1 0x36a01bc23f0005 0x1544119407d843e) (w 0x1c7a04cc71f0006 0x26604c876d064a 0xef43af80250e3d 0x126c04786dc81b7)) (q (w 0x1d74341800301b6 0x1db2047c0070132 0x26404780db8476 0x126c04d408f8d1e) (w 0x1740ae86368137 0x1e41dc882b049e 0x12e40348485045e 0xde40df80fe80bb))) (q (q (w 0x11b419c40798972 0x61e0c3800682bb 0x99a047c71f011e 0x29dc18484f503be) (w 0xe4c237855f1132 0xcec0698168837f 0x1a0c0df876d0e3e 0x77e0d585a4837f)) (q (w 0x77c03c87c50e91 0x170a0efc4b908f2 0x166c0d58411104e 0xd941b088af0126) (w 0x1d2425a80ff0682 0x1d942af87c511ee 0x1d7c3b6855f03be 0x1acc39b868f037e))))) (q (q (q (q (w 0x5a40018099011e 0xc844fa84d48357 0xde407f828f094e 0x8a20efc4b908f2) (w 0x77c3b28901092a 0x34c04c81bf0ebe 0x77e001808f0d66 0x1db436e81ab0e3d)) (q (w 0x1acc34781bf0eba 0x6fe0018099011e 0x6fc38f81df0355 0xcc438f41ab8d1e) (w 0xc04c876d0abe 0x6fc0b4831c837f 0x77e04787370132 0xd6c05086bf0425))) (q (q (w 0x75c30d8765076e 0x21f40e5849500be 0x3f42e5838f0b36 0x1d7436e817910ce) (w 0x8c4001876d0abe 0x1cdc3598099000e 0xdc40ef81ab011e 0x6fa050c1ab0132)) (q (w 0x5f409341ab84fe 0x69c3594085810a 0x23c0d5868f01b6 0x54a06dc0030132) (w 0x26438f82c9010a 0x2160d580a1011e 0x1a440a9813f110d 0x12e4019871f01e6)))) (q (q (q (w 0x28404c8007010a 0x36c1b880db0356 0x55c10e40338132 0xfc1bb40858306) (w 0x2d444348b890a8a 0x2b8c50e8463082e 0x2a8c1d282b0807f 0x1a4108808f8eb2)) (q (w 0x1cc40f8803f040e 0x1d14136877b0d3e 0x21639f80850f52 0x60c04cc1570055) (w 0x1d4405480308143 0x1d540de80ac8153 0x5643b087590682 0x2c3418f80cf01ae))) (q (q (w 0xce450a842f0a8a 0x2a4103839310d2 0x2d4401582c900fa 0xc423185af082e) (w 0x28404c877b0d3e 0x9da042c68f010a 0xe84357879105f2 0x1a3c17c86670d6a)) (q (w 0x404181895e8133 0xeb407f856b096a 0x1f14358813f05a2 0x2642d782f90aa2) (w 0xbe404283a105ee 0x125458440858d1e 0x11ec40781a909aa 0x21434785510972)))))))) (q (q (q (q (q (q (w 0x2860d481a48133 0x2b8c1bb818d0be9 0x15142a985ff143a 0xc43a2877b10d2) (w 0x23a056c69f0892 0x1e24034832300f2 0x1cc40f88141015a 0x4cc25c847b0142)) (q (w 0x26422480310e8a 0x1c01980850d1e 0x6c0ab40798006 0xcc34780030486) (w 0x2784296401b80f2 0x299a03cc069090a 0x1ef41be892f0692 0xf4412e873b0d12))) (q (q (w 0x3a40c181a901c6 0x2162af82f9054a 0x16ec09b81850e99 0x16bc23188670152) (w 0xac164807d0062 0x1c001808504ba 0xa5c3ac40858066 0x1a7c2aa8aa510d2)) (q (w 0x624449408f8ef6 0x5c047878907a2 0x37a047c74501d2 0x88c4e981090406) (w 0xf041c983bb0392 0x26405487888133 0x23c01582c900fa 0x21409987a908c6)))) (q (q (q (w 0x23e0018033000e 0x224c3de88690225 0x9bc17c8555054a 0x1a7c07480170382) (w 0x112401887450ef6 0x2b8c50e82ea8133 0x3a4595802500ba 0x1a7c3a280990f12)) (q (w 0x11ec01888d7010a 0xc04784490972 0x6c3478033000e 0xe8414b81b6804b) (w 0xe8435681e905f2 0xbe4001801b004a 0x27200dc0330d1e 0x3c401181f502f6))) (q (q (w 0x3c426b4025890a 0x17619287288063 0x2162df82070e45 0xe240a585810799) (w 0xe4c5c4803f06fa 0xb4465403f88c6 0x1d44049841104ca 0x2c2016c069090a)) (q (w 0xebc083802d04de 0x12f4500895f055e 0xfc0428417096a 0xa8c02e846315da) (w 0xcc347800705f2 0x304390801b0006 0x2bb401f8085090a 0xa8c001805d08c6))))) (q (q (q (q (w 0xcc34782f90036 0x6c39f819d064a 0xb4192871a805b 0xbe415180570036) (w 0xb600d80330d1e 0xa8c01683250055 0x6c019868f05f2 0x6e00d823b000e)) (q (w 0xb639483210ea5 0x1e4201bc0370035 0xcc01b87210cee 0x61c00d40378e62) (w 0xfc01b8316807f 0x6d201bc033000e 0xc35687910a0a 0xdc36186670d6a))) (q (q (w 0x2ac0ad403f8066 0x2dac14f80670272 0x265452884b908e6 0x1f43f2821b1036) (w 0x1ab40f882c91362 0xc052809080af 0x219c183887c80bb 0xc7a042c8b10fca)) (q (w 0x21412980350786 0x6c02b855f00ba 0x1c35686c30006 0xd601b803f0d5e) (w 0x1760cd80d90881 0x221c26e87e513c9 0x1740a9813f0b56 0xb24046803508fe)))) (q (q (q (w 0x1abc02b855f0d5a 0xc01b86c3007e 0xad201ac01b000e 0x1e4201bc157029a) (w 0xdc0c989550e42 0x8443a58790807f 0x227c4aa8343007e 0xfe05b80370326)) (q (w 0x15e0bc83870db9 0xde01f83c1006e 0xc2af814b0231 0x52c098899c807f) (w 0x2162af84310a9e 0x17142cd867b007d 0x157c2d882e30852 0x6c0198003006e))) (q (q (w 0x8440094037806a 0x55c0c9837705c6 0xcc01a80370e62 0x58c14b80148027) (w 0x1cc4092819b01b2 0x259c00d8035006e 0x4e01980350026 0xc00d84290109)) (q (w 0x6ec2b94015844a 0xf2c1e281e10b06 0x15c12a86130cba 0x122c43683f3003e) (w 0x2a6c0bc8aa90efe 0x289433b87210aa2 0x341be889f04e2 0x361188193024a)))))) (q (q (q (w 0x8440ba81711499 0x17fc4aa805f0bea 0xddc24a838f070e 0xab4584817901fa) (w 0x16642dd85b90536 0x64c433837d0b1e 0x7c2388056803f 0xde04389b0803f)) (q (w 0x64c449801f0019 0xc00d8007002a 0x172006c033006a 0x3cc0cd80d9085a) (w 0x29c0ad4015811a 0x2dac3f282b30156 0x12e403984730236 0x4940f880371362))) (q (q (w 0x7e000807d011a 0x73400880c30625 0x49c2d5831f110e 0x5400f8153027e) (w 0x1cc43a280f3011a 0xd40008013001a 0x1e00d8033000e 0xa8a006c28b0339)) (q (w 0x682009c03b04b6 0xa8a00ac4af0902 0x34009801512ce 0x6c00389cd0a86) (w 0xba003c0030066 0x48426a400d869e 0x9c4b900e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12013019161),(1,1867876),(2,106115154387097),(3,1867968),(4,7969817698090406297748),(5,28110772063615235758661640),(6,1581243),(8,10872832132),(9,8117540288163510403224),(11,76169005118268780529549357),(12,30528513189025883990859800),(16,3136275280045185146885),(17,1949918),(18,139101711048806),(19,999917877955133584),(20,529896673720650313291829190789),(21,824257699197952065),(22,139102582915130),(23,190),(24,14765654176),(28,1031427131153129620),(30,65289890285401574774874257),(32,12148080680),(33,9298203974168252039213),(34,15369789542),(36,8560081976654650449964),(37,35394366872844376837007343770887520281),(38,124259109658807),(39,2535551284294031872889276116180998),(40,1315863757073892121223485022751799902476500998),(45,8560320680630114459781),(48,824247802519543940),(50,14765719712),(53,1031441426146566246),(54,9335083942722574745655),(55,999920076978389136),(57,14430150806),(58,737835537376152736075700518941),(59,292756518183600152),(60,64684947760248343739220121),(61,77524428496925),(63,37781367125933608912781337),(64,999917328870744262),(65,999917878022512785),(69,9298190436981426405421),(75,1031439775536660612),(77,4612140928723895820317),(79,309504959495693162409070141446),(81,1139541013221457961),(87,122060556402833),(89,7416383839136319111304),(91,13422501913),(92,562986241667588151),(95,122060555853971),(99,532528),(102,106115624149152),(106,3726638666388198334469),(108,117110136283164),(110,309515840565989007611914321944),(112,9297996750854388375600),(113,99516071190556),(114,14295441436),(115,120959769247897),(116,1135012671428919341),(117,139102650900633),(118,6678279836774470877225),(119,1761470),(120,223),(122,69218825407659878338560029),(123,124259109626037),(127,1818814),(133,972876485827158088),(135,88859811206258743922991121),(136,954873085051469896),(138,968374536138596454),(139,414379000178384921),(142,1135006623913246844),(143,12953510057),(145,963870386419851410),(147,102816619577494),(151,9297717515585212448808),(158,106115154387104),(163,102816418259076),(164,125908377026662),(167,990910129817174168),(168,837756402512576541),(169,1135012671696248861),(170,3247009808023399145499),(171,12147064860),(173,122060287901856),(174,463926292795531337),(175,131402445299814),(176,58337681315846575302164525),(178,1135009372758712349),(179,14295670937),(180,16980025372),(181,12550856870),(183,1581239),(185,4612140928722016739357),(187,68310876614821645363994726),(189,10805829785),(192,12953493532),(199,954868685393428505),(200,79791760641907464358526992),(203,968384432145981542),(207,16980074524),(209,1031424932129874068),(212,10805780508),(214,531485786106380338),(215,3726571092053426774041),(216,12953329817),(217,12953329809),(220,807172572689305748580954972232),(225,14456693229382109350876470473903882244),(226,4611983291740882132998),(227,1204377730417103726726403315268128734603059204),(229,1783494180170465346),(233,247724370804678691),(234,1062977070777532518),(236,35738289020969),(242,12953493548),(243,119310501969985),(246,122060287942816),(249,32946955124063851241422854),(251,16980123692),(253,477433792404406302),(254,6678478028142752890908),(255,125906229436460),(258,9298190445227428069421),(261,1031448572972048517),(262,125908175773859),(264,12550840364),(266,128106460135497),(267,188186835424319929487716302852),(268,102266662002796),(272,96218610196582),(273,100616656707686),(275,100616522457190),(276,139103523536941),(277,70126036357782601903415398),(278,128108474212454),(282,139104127590444),(286,63),(287,959350841658875932),(288,12953542700),(289,98966247743553),(290,1135023667216056444),(292,103),(293,8781668115210501931110),(294,122060555944017),(296,138550948823141),(297,14430150854),(299,842266049990410284),(300,102266259726381),(303,531473140380360726),(304,1376296),(308,15906201644),(309,15906250796),(317,1031434278112927846),(318,102266461052973),(320,12080324633),(322,8560320691627378516131),(323,1031441424804249753),(329,14622988732959850749964353413442600964),(330,128108473950310),(331,12550840348),(332,105556404969513),(337,16979787800),(339,56521894050275654531121158),(341,1139536611148349484),(346,98959939174428),(347,7674714822310257369228),(352,104465887043750),(355,8449509606301105332326),(372,68726859104301),(376,8560320698772056154221),(377,35893070864194038476836061860214530098),(378,1031432078149599276),(380,5704785945),(390,8707894637618642337836),(392,16913375277),(396,12953542684),(404,2393487760056609947770033442783236),(405,1031434827734229094),(409,16980123676),(410,815220256326131740),(411,118781315506010375827144708),(415,106115019808827),(419,12953575607),(422,14610105065593773359110),(423,12953575611),(425,16040452198),(426,99510097756188),(428,8449626707039047622765),(430,12953575568),(431,12953575583),(433,68726255484964),(435,15973728446),(436,1949886),(437,130856783405239),(438,3210062261836507676680),(447,60479917891625),(456,414379550068875332),(462,11953940561512800755716),(463,529896370750942791783518773256),(464,10201563160),(473,14497259668),(476,118210990497894),(479,14899749047),(483,1031439775671165030),(489,954873082366599253),(490,623990695950931937216267198493),(491,121509458256021),(493,69219342069648768820912290),(505,222658218786882),(508,1513269952768245776),(514,19042721724462630468452358),(520,14027399313),(533,139102516355219),(539,2069038538899434169059723526389776),(556,3984951630217771065385),(569,14564384981),(571,14228562004),(572,14564384969),(573,14564384921),(576,14564368537),(584,68311061118291729234288742),(594,1810645),(595,2072797),(599,16980353237),(604,1827031),(606,1826975),(612,14967087321),(613,14967087265),(614,14967054497),(615,14832836817),(616,122060556402896),(618,122060556402848),(619,122060556337312),(621,120960776274080),(630,131407277252710),(654,1031442525658071142),(656,1031441426146426982),(661,1062975419631042662),(665,125908175700070),(679,8389484589),(697,1648378493627318318),(714,217710416461890),(750,213862125764674),(752,14647012050793696116740),(758,1841997538375368710),(760,3252489),(762,1765436344710070278),(766,224307486228546),(780,3252551),(784,3219755),(787,19345137664821423367127046),(788,104465886896230),(789,89070240825411),(790,3252549),(796,900808995714924616),(806,396363501956341780),(811,8449433037409784758374),(835,1071982616738316390),(838,968384433085423718),(839,1736788),(841,2393487760056462351299445629517828),(846,100616253915238),(850,1031432078150107238),(889,14610114065644726231046),(892,990906280721260697),(914,117112149655684),(936,11678261401),(944,32039338422143145293692932),(955,15369674953),(962,1031424932129742981),(968,4611983291740613484550),(969,824258248752439443),(984,14832083052),(985,12953436321),(994,8389492795),(995,55530974715945),(996,864796144299327633),(999,15168135315),(1004,8560320691077555454115),(1009,15168348338),(1011,125906229436562),(1012,35737349365785),(1023,4612217497064990793783),(1027,37781367125941305494183942),(1031,68726725189661),(1032,47834460618772),(1035,106114751733918),(1042,8389361723),(1049,1062975417483559014),(1058,120960373481631),(1060,4353854988144777797654),(1062,59380540940324),(1065,8449581680390569140357),(1069,8560320698775009304709),(1070,124259244089522),(1075,8389607525),(1076,32644723754743981976821766),(1081,8389091373),(1089,531457195314110505),(1090,24741763293189),(1096,8389435451),(1100,486444290798067748),(1111,391847256133091353),(1116,114907354079273),(1118,139103120826522),(1122,454910296507842580),(1124,563000536862466116),(1126,8389361709),(1132,50583374045252),(1140,68725181472797),(1146,35666780062882019517325337),(1152,50583374045204),(1153,1134996176338190460),(1172,4362584105),(1174,328789163828871193),(1175,59378997141549),(1178,35737819275296),(1181,7896030720147173081237),(1190,4362412064),(1198,12215287927),(1203,35737148039193),(1218,12952371228),(1220,30239724216328),(1221,3246955758233149841433),(1235,562998337637425172),(1238,15168086163),(1239,35736879603737),(1240,100617461989524),(1242,14499438109751106387972),(1244,563009332753702937),(1248,1135009372893569078),(1254,16980476117),(1260,8707908163813708038344),(1269,990910679573217301),(1272,1024107),(1274,7084410014100092207265),(1282,3246811620502199779345),(1294,4362313745),(1311,99517748903973),(1323,106114952568933),(1342,98967321321521),(1343,35666558697448435058401305),(1347,90712930852902),(1357,8389238813),(1358,8389304397),(1362,35738087776301),(1375,999920077649633427),(1383,792726454291169289),(1393,4362526767),(1397,12818325545),(1401,35737148137504),(1403,7084364964907732607040),(1434,99516809420947),(1446,15168430258),(1457,9297974253752878801020),(1470,391847256401567769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x40c1b684690015 0x11cc25280128017 0x561ae81608027 0x1c7200dc4110df1) (w 0x7e2a887c50482 0x1204019c0f103d9 0x1c00f8002806b 0x1ea200fc00703ca)) (q (w 0x794398403781de 0xfe003801f0077 0x15e2af81810431 0xd8c24a88b90df1) (w 0x1a3c22c872303b6 0x8fc001855f000e 0x17600380030302 0x1c02e81810d59))) (q (q (w 0x1254032405d807e 0x1740b987c680bf 0x1baa02ec003007e 0x17437383151122) (w 0x39a02ec0070006 0x643d040658362 0xc01f82a10ef6 0x6c401a805d0dfa)) (q (w 0x6602e83a1000e 0xd622f8083016d 0x1baa02ec4790105 0x19fc027407d8f8a) (w 0xa841b9834f0e96 0x15ac1b4855f0f8a 0x7c001800706fe 0x1e8200fc2610032)))) (q (q (q (w 0x77406a80f900e6 0x22bc3d4869305da 0x1d6404a8035057e 0x1dec1a0834f06ba) (w 0x1a01ac0ff0b62 0x71a027c01f0076 0x22140d784f70b3a 0x11ac0ed82a10aaa)) (q (w 0x1dec25a84b90f52 0x6400f86fd0006 0xd43a2404f809e 0x7c02783bf0dfa) (w 0x6600380030032 0xecc05f81510925 0x261200fc4a5083e 0x120401e403580ae))) (q (q (w 0x21cc358404f8366 0x157c4078477009e 0x2704457875280af 0x15c433859b0b76) (w 0xd4001405782ca 0x94201ac007069e 0x2ba041c00303ca 0xd3c04140858f62)) (q (w 0x15c0014083800e 0x26e404d86b680af 0x11ec23c847308ee 0x640b28057010a) (w 0xd741a3834f0682 0xc2af80f1000e 0xd601780350106 0x1cc202bc1810e61))))) (q (q (q (q (w 0xa403d4083806a 0x13b41274029856e 0x8c44c81d1048e 0x3c43d4855502ba) (w 0x1e402787890f42 0x1ea445783a100c6 0x1d6415f81b30682 0xd7c40b8745069e)) (q (w 0xbca027c35d03ca 0x1d142d8806308f6 0xf540f988c480c7 0x1dec34f80030f12) (w 0x17436187a101a6 0xbb407c80fb00e6 0x13c25c80630d86 0xafc02b808303ca))) (q (q (w 0xd041a7835d0eb2 0x6401a87450b62 0x332027c003000e 0x10544f540638362) (w 0x212422781290f42 0xe140c484cb099a 0x11ac25a84bd102e 0x45c25287a080e7)) (q (w 0x161c20584d7092a 0x15ac1c282910aaa 0x16c4081807306ce 0x744567812c80f3) (w 0xd4c1468555109a 0x1e40c487b30706 0x11ac081807306ce 0x18c36180370b62)))) (q (q (q (w 0x1d14027803f00ae 0xc0038019006a 0x660038019023e 0xd638d8b7d0e51) (w 0x21a439140378e3a 0x1a3c390867714ae 0xccc15184a70036 0x2ac0a1401b865a)) (q (w 0x12bc21584db0246 0x3ac151801b0902 0x2214194401b8546 0x6c37387210e36) (w 0xd741c0809512ba 0x7dc1a0834706be 0x1c18d832d0e3a 0x6e01780030032))) (q (q (w 0x6c401e84cf0051 0xccc0fb8229000a 0x6c1ae835f0546 0xa8c07580070032) (w 0x6c40668019000e 0x1c00d80190546 0x21a402e8722800b 0x12e439086770d1e)) (q (w 0xcb41a0835d006e 0x7dc2aa831b0666 0x4f40028003019a 0xe00380190036) (w 0xc6c38e83410069 0x6c09e814f065a 0xc0028125095e 0x1c06680070032)))))) (q (q (q (q (q (w 0xe0401740038036 0x17d2001c0070006 0x1a4a002c627066e 0x48c09d4007910a) (w 0x6e08281c28033 0xa014c4f10005 0xc6438e40358eee 0x12d420a88f4806f)) (q (w 0x3bc07f85ab0e52 0x1f1438e834f028e 0x257414a885b05e2 0x11438d86e70502) (w 0x22c001403d8006 0xfc006807c807f 0xf601e81e50ab2 0xc6438e88731309))) (q (q (w 0x4e0928012809f 0x4b4068818b0009 0x40c1b68a0500a2 0x4c394400580aa) (w 0x1c8c02a8989000a 0xa044ae804f006a 0x161b986770e36 0xc02282cb10b9)) (q (w 0x1d8406582928027 0x74c54d867f0e9a 0xa8443988850a9e 0x3403580b703ca) (w 0xcfc39a404f8006 0x140c0800d009e 0xc442874005807a 0x43f1403d874e)))) (q (q (q (w 0x13e00180450e3e 0x1460ab803f03f9 0xa5c03f88730e91 0x25a028c15700a2) (w 0xa5442d841f135a 0x94a02bc003008a 0x2c0ea8765042a 0x16ec2e285c70a86)) (q (w 0x1cdc3af874900aa 0x26bc005c0030a42 0x7fc02b80410422 0x64c04f40578006) (w 0xfc37686e90cde 0x4c1cf82e080bb 0x1d7c02a800b0596 0x2e001873700d6))) (q (q (w 0x2c0e882991259 0x2e001806b0ebe 0x174005829d0fd1 0x14027805100ae) (w 0x107c08e85aa800b 0x4e02180028017 0x472021c1490005 0xc0228043007a)) (q (w 0xf4100800a807b 0xc39880450076 0x24d402582e08017 0x14840c980b70f12) (w 0x43a281ff02ae 0x28fa01dc0030eda 0x1e244b3892d01b2 0xfc37e829d00d6))))) (q (q (q (q (w 0x2c3b680010076 0x1600180050e62 0x51c38e805f1049 0x6c402185a910a6) (w 0x1c72005c0030902 0x1c7c07481c5054e 0x19dc356871b0016 0xb2c3f1400b800a)) (q (w 0x1f1400686b08077 0x16aa006c1e50ab2 0x8040f7872505b6 0x14022800d050e) (w 0x1ac2006c0030016 0x1acc022803b0172 0x340b386af0006 0x1b0a005c00b000a))) (q (q (w 0x14005873102ce 0x522005c16f000b 0xc38f86ad0002 0xc022804c801b) (w 0x1c7440380e48077 0xac37386770076 0x2c38f8731001a 0x7e4001400b800a)) (q (w 0xae2878002801b 0xe7201dc5090005 0x7bc001403d8052 0x10e1008002807f) (w 0xa025c1eb0005 0x1434001404d8a06 0x14642d8002809f 0xa02bc7d90005)))) (q (q (q (w 0x2764001405d90a6 0x16e02d800280bf 0xa031c1a30005 0x1a9400140738fce) (w 0x1f628e800280f3 0xa03fc5210005 0x14ac0014083845a 0x1160228002810b)) (q (w 0xa043c8330005 0xa54001408b8d0e 0x23e3c28002811b 0xa035c06b0005) (w 0x195c00140918416 0x25e18680028127 0xa036c06d0005 0x81400140998a66))) (q (q (w 0x27610680028137 0xa04fc32b0005 0xbd400140a184f6 0x29e1ac8002814b) (w 0xa01cc0390005 0x7fc00140a98556 0x2c611a8002815b 0xa051c0a30005)) (q (w 0xb1c00140bf850a 0x30e07a80028183 0x4ba065c3c70005 0xf6c00140298052) (w 0x27c39280ca8007 0x3da05fc083017e 0x16002800b008a 0x12005c311010d))))))) (q (q (q (q (q (q (w 0x1f3c31540cd8b7e 0x1bbc046825700a2 0x1ffc3a583cf00aa 0x11403f8771016e) (w 0xe341c3838b0712 0x2b439040518b62 0x33439c86b500a2 0x262c00586ee80a3)) (q (w 0x16fc03f8771016e 0x33435a83870712 0x262c377400b80a2 0x343b88051816e) (w 0x1ad4005872100d6 0x2e0668389070e 0xcca035c06d0e6d 0x5fc062871f02a2))) (q (q (w 0x3fc45e8001061e 0x1aa000c0f10fc6 0x4196816912ce 0xa8c4e680b1008a) (w 0x40c12f406b800a 0xd40a780b70eea 0x1ad439c85b1095e 0x2e005806b0ef6)) (q (w 0x2fc3b880a100a1 0x2c39083870712 0x2002c0050d6a 0x14151804501ee) (w 0x17400840018016 0x1620f87cf013a 0x6a2005c2210115 0x3c4002817b003e)))) (q (q (q (w 0x402284810066 0xee411580848003 0x21a002c0450106 0xd4c005401f801a) (w 0xce04180128017 0x262002c3110009 0x2e415a40358846 0x3a438d87210e62)) (q (w 0xc04040518e3e 0xe02284b90772 0x26143988873006d 0x176121871e806f) (w 0xdc028406b8d1e 0x1c744668240806f 0x4393849b11d2 0x1443c8871e80a3))) (q (q (w 0x1c6c39086770e62 0x4c0f24037806e 0x1ac2009c08d001a 0x14614b835505f2) (w 0x11404f89ad0021 0x126c46681e480db 0x1fe00084770302 0x1a3c0ab887300a1)) (q (w 0x30a028c001006e 0x404f806d001e 0x23241c780a6801f 0x11400783d30b96) (w 0x3e000868f0936 0x372028c03700a2 0x4943e287490e96 0x1fc0ab85590d1e))))) (q (q (q (q (w 0xa5c000803700a2 0x19fc3c84051806e 0x1b647487490e96 0x126c03689c10b8d) (w 0x144000868f0422 0x126c466803700fe 0x146000868f00a2 0xf041d4826b0091)) (q (w 0x4c0528029048a 0x4118808d003e 0xa60f28036803f 0x1bf401480ed0ed9) (w 0x14401b8745003e 0x5c01c80e0803f 0x4c3b68245054a 0x29fa009c7450002))) (q (q (w 0x1411587a9075e 0x11bc02280830066 0x43d087450b62 0x60406982930f12) (w 0x1e843bd846f110a 0x1d1400986fd0002 0xe3c188803a802f 0x1ea424a84630722)) (q (w 0x114041800500ca 0x1b0c00980010f42 0xf5c04d4005802e 0x56c26a80ab028a) (w 0x9e25c847b004e 0x5404480590031 0x5659a82e1023a 0xd040e7827d0709)))) (q (q (q (w 0x11417782ed0412 0x1c410b82628033 0x150c00c801b020a 0x2044326838f0056) (w 0x540648b6305ba 0x11401387a9082e 0x11b415f877b0d3e 0x1d6444181810042)) (q (w 0x5c36181b1062a 0x16c4002878903a6 0x1bf415087450f42 0xbb200ac0010026) (w 0x4ec2f080f9069a 0x240c0238053016a 0xfc02182df0472 0x840e9801503a2))) (q (q (w 0x1d6415f80050f12 0x1b0c0d88181062a 0x1e843bd869f002e 0x1bf400082a10b62) (w 0x15ca002c7450026 0x6441fc82e5035a 0xf2c49740158b62 0xb9c2fe82370a92)) (q (w 0x26d406780bb0866 0x11b401081550bc2 0x192432f8075002a 0x17d42f685f10c42) (w 0x2874571818d0de6 0x105414b8af303b2 0x74c3ac82cb0b56 0x143b682f9154a)))))) (q (q (q (q (q (w 0x7c00986fd0542 0x1e8434f877b0e8a 0x4022803700a2 0x4e0258056800b) (w 0x2ca001c1970005 0x56048807b00ce 0x442138abf0131 0x4c25380f100b6)) (q (w 0xd7c1ae8817002a 0x23400587b3005e 0xccc0fb8001008a 0x104425380308027) (w 0x14017835d0366 0x6c0758728802b 0xd041ae82ed012a 0xafc33b8721005e))) (q (q (w 0x1c7400986e71106 0x1c01083a103a6 0x1c8c38e82a1057e 0x439387210dce) (w 0xccc0fb895d0b7e 0xd7404a83410026 0x5418d871b005e 0x12d421b4007800a)) (q (w 0xd041a4819501fe 0x105c231837506fa 0x1a3c38f802d054a 0x67c18280a90002) (w 0x31a001c0030782 0x2a40018737054a 0x3c4126892e8007 0x1c7c02e8751094e)))) (q (q (q (w 0x114001805f0a86 0x23405480010d1e 0x12c03c40038016 0x104c04883d90022) (w 0x211426b84d5084e 0x1f244fa84bd094e 0x2c001802f06de 0x8f44944003808a)) (q (w 0xc009c6e70e3e 0x5da001c005000e 0x1e0068045059a 0x3fc3e489f500dd) (w 0x4404f84a701e2 0xc8412c8007135a 0xcb402280a90016 0x28a003c0050006))) (q (q (w 0x3c42e780230ad6 0x8a005c6ed094e 0x129c07884d502be 0x3fc5758040801b) (w 0x1c005801581e2 0xe0028003065a 0x162a18559012d 0x1aa2003c16f0005)) (q (w 0x1c035400b831e 0x1a404940178002 0x18640dc40198182 0x2a740b6859503f6) (w 0x118c1be837513e2 0x79c346810b0e52 0x6453e87210782 0x187408781988037))))) (q (q (q (q (w 0x5b42ee83f30c1a 0xdd44a689f1153a 0xb8c00d8723003f 0x29f43738721024a) (w 0x1a3c398871f0032 0xc00b80070002 0xf431681ca8037 0x24042ab85c7003a)) (q (w 0x1a3439485cb11b2 0x8da00ec7210782 0x9e413a858b0796 0x6540c685bb080a) (w 0xdf449488c90b8e 0x29f400e872308da 0x1cc438f86e70936 0x434782e30cee))) (q (q (w 0x5c003801b0032 0x1f449d401b8006 0xb2411180a100c6 0x8619a8156803b) (w 0x16ec35880dd0421 0x8417c86b50b8a 0x604122868f000a 0xdaa002c0010036)) (q (w 0x15ac3a482090496 0xa641748873046e 0x114359815700aa 0x74000800b0222) (w 0x1ad400f40278006 0x44401382f90552 0x1a3c122800b000a 0xb8c000801d0302)))) (q (q (q (w 0x82002c01b0006 0x64020812500ee 0x1407189b103a2 0xbf2005c01b0006) (w 0x1db4481810d15d6 0x604020803f0016 0x6404780e31362 0xc00d82c9000a)) (q (w 0x2e00d800f000b 0x2f41508a871361 0xbf40f2809f1206 0xd1c17d82270412) (w 0x154095400f8592 0xbf407c800f0f12 0x1bf41a3846f01a6 0x2c3d082450d86))) (q (q (w 0x6c1648001003a 0x182005c0050006 0xd1c16082fd044e 0x42007c08f0592) (w 0x25c59a82690922 0x23c1648045015a 0x43409381528023 0x2334008401f8592)) (q (w 0x46000868f0936 0x8600089a70d1d 0x118c31c81150f05 0x2cd4064802108da) (w 0x1a3c04780ad1362 0x126c00888cd0002 0x54a008c0010d1e 0x7c481822702d6)))))))) (q (q (q (w 0x2bac314401f811e 0x7c05689b116c6 0x3c02080110eda 0x6c002800b0032) (w 0x1c00940058006 0x1e00180170032 0x12005c0190039 0x1ca007c00702d2)) (q (w 0x10ca008c04f135a 0x1a3c151846f01a6 0x43403940138002 0x4a004c9b10012) (w 0x3c008838f004a 0x32c20a80450106 0x3e0018007000a 0x121c26880af0825))) (q (q (w 0x3c1648035169a 0x11400380010006 0x32009c005094e 0x26c457b869d026a) (w 0x1324011400d865a 0x1e4c00485cf09da 0x2603982df009a 0x4400480150019)) (w 0x3c009808f0752 0x11400280070016 0x12480030002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h48 h52 h56 h58 h60 h63 h64 h92 h94 h109 h120 h122 h123 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z910,(R u37 Z1914 37),Z3390⟩,⟨(R u7 Z315 7),(R u71 Z1163 71),Z2262,Z3908⟩,⟨Z500,(R (R Z1392 u92 92) u123 123),Z2579,(R Z3999 u26 26)⟩,⟨(R u71 Z746 71),(R u94 Z1635 94),(R u56 Z2875 56),Z4105⟩⟩,⟨⟨(R Z61 u130 130),Z950,(R u121 Z2100 121),Z3519⟩,⟨(R u7 Z343 7),(R u56 Z1195 56),(R (R Z2353 u45 45) u48 48),Z3936⟩,⟨Z544,(R u94 Z1533 94),Z2632,(R Z4020 u26 26)⟩,⟨Z790,Z1752,(R u57 Z2928 57),Z4138⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1003,(R Z2166 u122 122),Z3670⟩,⟨(R u65 Z421 65),(R u57 Z1250 57),Z2415,Z3954⟩,⟨(R Z596 u92 92),Z1553,(R Z2722 u181 181),(R Z4043 u48 48)⟩,⟨(R u65 Z840 65),Z1818,Z3166,(R u65 Z840 65)⟩⟩,⟨⟨Z183,(R (R Z1097 u30 30) u150 150),Z2225,Z3854⟩,⟨Z476,(R (R Z1338 u92 92) u122 122),(R u57 Z2493 57),Z3978⟩,⟨(R u94 Z694 94),Z1589,Z2772,Z4068⟩,⟨(R Z885 u26 26),Z1859,Z3321,(R Z885 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z917,(R u37 (R u7 Z1974 7) 37),Z3430⟩,⟨(R u71 Z320 71),(R u71 Z1171 71),(R Z2274 u124 124),Z3915⟩,⟨Z515,(R (R Z1469 u30 30) u157 157),(R Z2588 u122 122),Z4003⟩,⟨Z758,(R u37 (R u1 Z1672 1) 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4112⟩⟩,⟨⟨(R u65 Z66 65),Z961,Z2117,Z3612⟩,⟨(R u71 Z366 71),(R u56 Z1200 56),(R u109 Z2359 109),Z3940⟩,⟨(R (R Z569 u28 28) u140 140),(R u94 Z1537 94),(R Z2646 u123 123),(R Z4026 u26 26)⟩,⟨Z797,(R (R Z1760 u97 97) u102 102),(R u121 Z2944 121),Z4145⟩⟩,⟨⟨Z155,(R Z1018 u92 92),Z2170,Z3696⟩,⟨Z440,(R u121 Z1265 121),Z2462,Z3961⟩,⟨(R (R Z621 u5 5) u45 45),Z1558,(R u56 Z2757 56),Z4050⟩,⟨(R u65 Z851 65),Z1827,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u65 Z851 65)⟩⟩,⟨⟨Z187,(R u94 Z1111 94),Z2232,Z3896⟩,⟨Z481,(R (R Z1362 u28 28) u155 155),(R u121 Z2516 121),Z3982⟩,⟨(R u7 Z707 7),Z1595,(R (R (R Z2803 u102 102) u117 117) u120 120),Z4073⟩,⟨Z892,Z1868,Z3325,Z892⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z938,Z2055,Z3488⟩,⟨(R u71 Z330 71),Z1182,(R u109 (R u101 Z2317 101) 109),Z3922⟩,⟨Z525,(R u94 Z1475 94),Z2594,Z4009⟩,⟨Z769,Z1724,(R u57 Z2920 57),(R Z4118 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),Z970,(R (R Z2140 u58 58) u170 170),Z3644⟩,⟨(R u71 Z370 71),Z1213,Z2368,Z3944⟩,⟨Z573,(R u94 Z1541 94),Z2689,(R Z4032 u26 26)⟩,⟨Z803,Z1773,(R u60 (R u57 Z3003 57) 60),(R Z4151 u48 48)⟩⟩,⟨⟨Z159,Z1028,(R Z2194 u171 171),Z3753⟩,⟨Z451,(R u121 Z1274 121),(R Z2482 u128 128),Z3965⟩,⟨(R Z646 u69 69),(R Z1577 u63 63),(R u56 Z2764 56),Z4056⟩,⟨Z864,(R (R Z1843 u52 52) u164 164),(R (R (R Z3258 u123 123) u125 125) u128 128),Z864⟩⟩,⟨⟨Z261,(R u7 Z1137 7),(R u60 Z2243 60),Z3900⟩,⟨Z485,(R (R Z1366 u28 28) u155 155),Z2541,Z3987⟩,⟨(R u7 Z722 7),Z1603,(R u56 Z2813 56),Z4079⟩,⟨Z901,(R u37 Z1880 37),Z3353,Z901⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z944,(R u57 Z2074 57),Z3498⟩,⟨(R u7 Z339 7),(R u56 Z1189 56),Z2347,(R Z3926 u48 48)⟩,⟨Z535,(R u94 Z1529 94),(R (R Z2618 u52 52) u179 179),(R Z4016 u63 63)⟩,⟨(R Z780 u48 48),Z1732,(R u57 Z2924 57),(R Z4130 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z996 u28 28) u52 52) u148 148),Z2154,Z3663⟩,⟨(R u1 Z398 1),(R Z1231 u120 120),(R u109 Z2409 109),Z3949⟩,⟨Z583,(R u94 Z1545 94),(R (R Z2699 u120 120) u124 124),Z4036⟩,⟨Z811,Z1799,(R u57 Z3110 57),(R Z4161 u63 63)⟩⟩,⟨⟨Z178,(R (R Z1072 u69 69) u117 117),(R Z2220 u123 123),Z3820⟩,⟨(R Z461 u26 26),(R u121 Z1280 121),(R Z2486 u128 128),Z3971⟩,⟨Z659,Z1584,(R u56 Z2768 56),Z4063⟩,⟨Z876,Z1855,(R (R Z3263 u123 123) u125 125),Z876⟩⟩,⟨⟨Z285,(R u7 Z1149 7),Z2254,(R Z3904 u26 26)⟩,⟨Z493,(R Z1388 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3992 u48 48)⟩,⟨(R u71 Z739 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2856 u103 103) u117 117) u120 120),Z4091⟩,⟨Z905,(R u37 Z1908 37),Z3384,Z905⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z912,(R u37 (R u7 Z1962 7) 37),Z3417⟩,⟨(R u7 Z316 7),(R u71 Z1165 71),Z2264,Z3909⟩,⟨Z503,(R Z1393 u123 123),Z2580,Z4000⟩,⟨(R u71 Z748 71),(R u94 Z1646 94),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4106⟩⟩,⟨⟨(R u65 Z63 65),Z952,(R u121 (R u109 Z2102 109) 121),Z3524⟩,⟨(R u7 Z344 7),Z1196,(R Z2354 u45 45),(R Z3937 u63 63)⟩,⟨Z545,(R u94 Z1534 94),(R Z2641 u123 123),(R Z4022 u26 26)⟩,⟨Z791,Z1753,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4139 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1008,(R Z2167 u122 122),Z3689⟩,⟨(R u65 Z424 65),(R u57 Z1251 57),Z2418,Z3958⟩,⟨(R Z597 u92 92),Z1554,Z2753,Z4044⟩,⟨(R u65 Z845 65),Z1819,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z845 65)⟩⟩,⟨⟨Z184,(R (R Z1100 u30 30) u150 150),(R u60 Z2226 60),Z3866⟩,⟨Z478,Z1341,(R u57 Z2497 57),(R Z3979 u63 63)⟩,⟨(R u94 Z697 94),Z1590,Z2773,Z4070⟩,⟨(R Z888 u26 26),Z1865,Z3322,(R Z888 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z919,Z2011,Z3449⟩,⟨(R u71 Z321 71),(R u71 Z1172 71),(R u109 (R u101 Z2304 101) 109),Z3916⟩,⟨Z519,(R (R Z1470 u30 30) u157 157),(R Z2589 u122 122),Z4005⟩,⟨Z759,(R u37 (R u1 Z1677 1) 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4113 u63 63)⟩⟩,⟨⟨(R u65 Z67 65),Z964,Z2122,Z3613⟩,⟨(R u71 Z367 71),(R u56 Z1201 56),(R u109 Z2361 109),Z3941⟩,⟨(R (R Z570 u28 28) u140 140),(R u94 Z1538 94),Z2676,(R (R Z4027 u26 26) u48 48)⟩,⟨Z799,(R (R Z1761 u97 97) u102 102),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4146 u63 63)⟩⟩,⟨⟨Z156,(R Z1020 u92 92),Z2185,Z3745⟩,⟨Z441,(R u121 Z1268 121),Z2465,(R Z3962 u26 26)⟩,⟨Z626,Z1559,Z2758,Z4051⟩,⟨(R u65 Z853 65),Z1831,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u65 Z853 65)⟩⟩,⟨⟨Z188,(R u94 Z1117 94),(R u60 Z2233 60),Z3897⟩,⟨Z482,(R (R Z1363 u28 28) u155 155),(R u121 Z2523 121),Z3983⟩,⟨(R u7 Z710 7),Z1597,Z2806,Z4074⟩,⟨Z894,Z1870,Z3327,Z894⟩⟩⟩,⟨⟨⟨Z35,Z940,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3491⟩,⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z1183,(R (R u109 Z2325 109) u125 125),Z3923⟩,⟨Z526,(R Z1499 u125 125),Z2606,(R Z4010 u48 48)⟩,⟨Z770,Z1726,(R u57 Z2921 57),Z4120⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R Z2141 u58 58) u170 170),Z3645⟩,⟨Z386,Z1219,Z2371,Z3945⟩,⟨Z574,(R u94 Z1542 94),(R (R Z2694 u120 120) u124 124),(R (R Z4033 u26 26) u63 63)⟩,⟨Z804,Z1787,(R u57 Z3013 57),(R (R Z4152 u48 48) u63 63)⟩⟩,⟨⟨Z160,Z1032,(R Z2195 u171 171),Z3754⟩,⟨Z453,(R u121 Z1276 121),Z2483,Z3966⟩,⟨Z652,(R Z1579 u63 63),(R u56 Z2765 56),Z4057⟩,⟨Z865,(R (R Z1844 u52 52) u164 164),(R (R (R Z3259 u123 123) u125 125) u128 128),Z865⟩⟩,⟨⟨Z264,(R u7 Z1139 7),Z2250,Z3901⟩,⟨Z486,(R Z1367 u155 155),Z2560,Z3988⟩,⟨(R u7 Z723 7),Z1606,(R Z2832 u63 63),Z4085⟩,⟨Z902,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3359,Z902⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z945,(R u57 Z2080 57),Z3501⟩,⟨(R u7 Z340 7),(R u56 Z1191 56),Z2348,Z3927⟩,⟨Z538,(R u94 Z1530 94),(R (R Z2619 u52 52) u179 179),(R Z4017 u26 26)⟩,⟨(R Z782 u48 48),Z1734,(R u57 Z2925 57),Z4132⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z997,Z2158,Z3665⟩,⟨(R Z410 u137 137),(R Z1232 u120 120),(R u109 Z2411 109),Z3951⟩,⟨(R Z593 u92 92),(R u94 Z1546 94),(R u37 Z2710 37),Z4038⟩,⟨(R u1 Z814 1),(R (R Z1813 u97 97) u103 103),(R u57 Z3112 57),(R Z4167 u63 63)⟩⟩,⟨⟨Z179,(R (R Z1073 u69 69) u117 117),(R Z2221 u123 123),Z3823⟩,⟨Z469,(R u94 Z1319 94),(R Z2487 u128 128),Z3972⟩,⟨Z665,Z1585,(R u56 Z2769 56),(R Z4064 u63 63)⟩,⟨Z877,Z1856,Z3317,Z877⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z1151 u151 151),Z2256,Z3905⟩,⟨Z496,(R (R Z1389 u92 92) u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3993⟩,⟨(R u71 Z740 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2862 56),Z4099⟩,⟨Z906,(R u37 Z1910 37),Z3385,Z906⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z913,(R u37 (R u7 Z1971 7) 37),Z3424⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1167 71),Z2267,Z3910⟩,⟨Z509,Z1447,Z2583,Z4001⟩,⟨(R u71 Z749 71),(R (R Z1657 u92 92) u128 128),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4107 u48 48)⟩⟩,⟨⟨(R u65 Z64 65),Z954,(R u121 Z2106 121),Z3608⟩,⟨(R u71 Z363 71),(R u56 Z1197 56),(R u109 Z2356 109),(R Z3938 u63 63)⟩,⟨Z546,(R u94 Z1535 94),(R Z2642 u123 123),(R Z4023 u26 26)⟩,⟨Z794,Z1754,(R u121 Z2942 121),(R Z4140 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1012,(R Z2168 u122 122),Z3690⟩,⟨(R u65 Z430 65),(R u57 Z1253 57),(R u109 Z2420 109),(R Z3959 u63 63)⟩,⟨(R Z598 u92 92),Z1555,(R u56 Z2754 56),Z4048⟩,⟨(R u65 Z847 65),Z1822,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u65 Z847 65)⟩⟩,⟨⟨Z185,(R (R Z1102 u30 30) u150 150),Z2227,Z3868⟩,⟨Z479,Z1352,(R u57 Z2499 57),Z3980⟩,⟨Z700,Z1592,Z2797,Z4071⟩,⟨(R Z889 u26 26),Z1866,Z3323,(R Z889 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z922,(R u56 Z2023 56),Z3469⟩,⟨(R u71 Z327 71),(R u71 Z1174 71),(R u109 (R u101 Z2307 101) 109),Z3919⟩,⟨Z522,(R (R Z1471 u30 30) u157 157),(R Z2591 u122 122),Z4006⟩,⟨Z761,(R u37 (R u1 Z1678 1) 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u65 Z68 65),Z966,Z2126,Z3635⟩,⟨(R u71 Z368 71),(R u56 Z1202 56),(R u109 Z2362 109),(R Z3942 u26 26)⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1539 94),Z2677,(R Z4028 u26 26)⟩,⟨Z801,(R (R Z1763 u97 97) u102 102),(R u60 (R u57 Z3001 57) 60),(R Z4147 u48 48)⟩⟩,⟨⟨Z157,(R Z1021 u92 92),(R Z2191 u171 171),Z3746⟩,⟨Z444,(R u121 Z1270 121),Z2468,Z3963⟩,⟨(R u109 Z635 109),Z1564,Z2760,Z4053⟩,⟨(R u65 Z856 65),(R (R Z1839 u52 52) u164 164),(R u94 Z3204 94),(R u65 Z856 65)⟩⟩,⟨⟨Z189,Z1125,(R u60 Z2237 60),Z3898⟩,⟨Z483,(R (R Z1364 u28 28) u155 155),(R u121 Z2529 121),Z3984⟩,⟨(R u7 Z713 7),Z1598,(R u56 Z2807 56),Z4077⟩,⟨Z895,(R u37 Z1873 37),Z3328,Z895⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z941,Z2064,Z3495⟩,⟨Z334,Z1184,Z2329,Z3924⟩,⟨Z529,(R u94 Z1527 94),(R (R Z2615 u52 52) u179 179),Z4011⟩,⟨Z772,Z1727,(R u57 Z2922 57),Z4122⟩⟩,⟨⟨Z88,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R Z2143 u58 58) u170 170),Z3651⟩,⟨Z387,Z1220,Z2382,Z3946⟩,⟨Z576,(R u94 Z1543 94),(R (R Z2695 u120 120) u124 124),Z4034⟩,⟨Z805,Z1788,(R u57 Z3014 57),Z4156⟩⟩,⟨⟨Z161,(R Z1049 u5 5),(R Z2217 u123 123),Z3756⟩,⟨Z455,(R u121 Z1277 121),(R Z2484 u128 128),Z3968⟩,⟨Z653,Z1580,(R u56 Z2766 56),(R Z4058 u48 48)⟩,⟨Z868,Z1845,(R (R (R Z3260 u123 123) u125 125) u128 128),Z868⟩⟩,⟨⟨Z267,(R u7 Z1146 7),Z2251,Z3902⟩,⟨Z488,Z1378,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3990⟩,⟨(R u7 Z725 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2850,Z4087⟩,⟨Z903,(R u37 Z1906 37),Z3380,Z903⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z947,(R u121 Z2093 121),Z3505⟩,⟨(R u7 Z341 7),Z1193,Z2349,Z3928⟩,⟨Z540,(R u94 Z1531 94),Z2626,(R Z4018 u26 26)⟩,⟨Z785,Z1735,(R u57 Z2926 57),(R Z4133 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z999,Z2161,Z3666⟩,⟨(R u65 Z415 65),Z1235,(R u109 Z2412 109),Z3952⟩,⟨Z594,(R u94 Z1550 94),(R u37 Z2712 37),Z4041⟩,⟨(R u1 Z817 1),(R (R Z1814 u97 97) u103 103),(R u57 Z3123 57),(R u1 Z817 1)⟩⟩,⟨⟨Z181,Z1076,(R Z2222 u123 123),Z3824⟩,⟨Z470,(R u94 Z1320 94),Z2488,(R Z3973 u48 48)⟩,⟨Z667,Z1586,Z2770,Z4065⟩,⟨Z880,Z1857,Z3318,Z880⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1158 71),Z2258,Z3906⟩,⟨Z497,(R (R Z1390 u92 92) u123 123),Z2573,Z3997⟩,⟨(R u71 Z742 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u56 Z2863 56),(R Z4101 u63 63)⟩,⟨Z907,(R u37 Z1912 37),Z3386,Z907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z916,(R u37 (R u7 Z1973 7) 37),Z3427⟩,⟨(R u71 Z319 71),(R u71 Z1169 71),(R Z2273 u124 124),Z3913⟩,⟨Z512,(R (R Z1468 u30 30) u157 157),Z2586,Z4002⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1666 1) 37),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4108⟩⟩,⟨⟨(R u65 Z65 65),Z958,(R u121 (R u109 Z2109 109) 121),Z3610⟩,⟨(R u71 Z365 71),Z1199,(R u109 Z2358 109),Z3939⟩,⟨(R (R Z567 u28 28) u140 140),(R u94 Z1536 94),(R Z2644 u123 123),(R Z4025 u26 26)⟩,⟨Z795,Z1758,(R u121 Z2943 121),Z4141⟩⟩,⟨⟨Z141,(R Z1017 u92 92),(R Z2169 u122 122),Z3691⟩,⟨Z436,(R u57 Z1254 57),(R u109 Z2424 109),Z3960⟩,⟨Z599,Z1556,(R u56 Z2755 56),(R Z4049 u63 63)⟩,⟨(R u65 Z849 65),Z1825,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u65 Z849 65)⟩⟩,⟨⟨Z186,(R u94 Z1104 94),(R u60 Z2231 60),Z3895⟩,⟨Z480,Z1358,(R u57 Z2503 57),(R Z3981 u26 26)⟩,⟨Z705,Z1594,(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z4072 u48 48)⟩,⟨Z891,Z1867,Z3324,Z891⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z926,(R Z2033 u48 48),Z3472⟩,⟨(R u71 Z328 71),(R u71 Z1175 71),(R u109 (R u101 Z2313 101) 109),Z3921⟩,⟨Z523,(R u94 Z1474 94),(R Z2592 u122 122),Z4008⟩,⟨Z764,Z1712,(R u57 Z2919 57),Z4116⟩⟩,⟨⟨(R u65 Z69 65),Z969,(R (R Z2138 u58 58) u170 170),Z3641⟩,⟨(R u71 Z369 71),Z1209,Z2367,Z3943⟩,⟨(R (R Z572 u28 28) u140 140),(R u94 Z1540 94),Z2683,(R Z4029 u26 26)⟩,⟨Z802,Z1765,(R u60 (R u57 Z3002 57) 60),(R Z4148 u48 48)⟩⟩,⟨⟨Z158,(R Z1022 u92 92),(R Z2193 u171 171),Z3752⟩,⟨Z447,(R u121 Z1271 121),Z2472,Z3964⟩,⟨(R u109 Z644 109),Z1565,Z2762,Z4054⟩,⟨Z859,(R (R Z1842 u52 52) u164 164),(R (R (R Z3205 u122 122) u125 125) u128 128),Z859⟩⟩,⟨⟨Z190,Z1129,(R u60 Z2239 60),Z3899⟩,⟨Z484,(R (R Z1365 u28 28) u155 155),(R (R Z2537 u97 97) u117 117),Z3985⟩,⟨(R u7 Z714 7),Z1600,(R u56 Z2810 56),(R Z4078 u63 63)⟩,⟨Z899,(R u37 Z1876 37),Z3352,Z899⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z943,(R u57 Z2067 57),Z3496⟩,⟨(R u7 Z338 7),Z1187,Z2346,(R Z3925 u48 48)⟩,⟨Z531,(R u94 Z1528 94),(R (R Z2616 u52 52) u179 179),Z4015⟩,⟨Z775,Z1729,(R u57 Z2923 57),Z4128⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z995 u28 28) u52 52) u148 148),Z2145,Z3661⟩,⟨(R u1 Z389 1),Z1225,(R (R (R Z2406 u45 45) u48 48) u63 63),Z3948⟩,⟨Z577,(R u94 Z1544 94),(R (R Z2698 u120 120) u124 124),Z4035⟩,⟨Z809,Z1791,(R u57 Z3015 57),(R Z4157 u63 63)⟩⟩,⟨⟨Z163,Z1054,(R Z2219 u123 123),Z3757⟩,⟨Z458,(R u121 Z1279 121),(R Z2485 u128 128),Z3969⟩,⟨Z656,Z1583,(R u56 Z2767 56),Z4059⟩,⟨Z871,Z1847,(R (R Z3262 u123 123) u128 128),Z871⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1148 7),Z2253,(R Z3903 u26 26)⟩,⟨Z491,Z1384,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3991⟩,⟨(R u71 Z736 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z4089 u48 48)⟩,⟨Z904,(R u37 Z1907 37),Z3382,Z904⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z948,(R u121 (R u109 Z2096 109) 121),Z3506⟩,⟨(R u7 Z342 7),Z1194,(R (R Z2351 u45 45) u48 48),Z3935⟩,⟨Z541,(R u94 Z1532 94),Z2627,(R Z4019 u26 26)⟩,⟨Z788,Z1737,(R u57 Z2927 57),Z4134⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1002,(R Z2164 u122 122),Z3668⟩,⟨(R u65 Z418 65),(R u57 Z1248 57),Z2414,(R Z3953 u48 48)⟩,⟨(R Z595 u92 92),(R u94 Z1551 94),(R u37 Z2714 37),Z4042⟩,⟨(R u1 Z821 1),(R (R Z1817 u97 97) u103 103),Z3158,(R u1 Z821 1)⟩⟩,⟨⟨Z182,Z1080,Z2223,Z3825⟩,⟨Z472,(R u94 Z1331 94),(R u57 Z2490 57),Z3974⟩,⟨(R u94 Z681 94),Z1588,Z2771,Z4067⟩,⟨Z883,Z1858,Z3319,Z883⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1161 71),Z2260,Z3907⟩,⟨Z499,(R (R Z1391 u92 92) u123 123),Z2577,(R Z3998 u63 63)⟩,⟨(R u71 Z745 71),(R u94 Z1634 94),(R u56 Z2869 56),Z4103⟩,⟨Z908,(R u37 Z1913 37),Z3388,Z908⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
