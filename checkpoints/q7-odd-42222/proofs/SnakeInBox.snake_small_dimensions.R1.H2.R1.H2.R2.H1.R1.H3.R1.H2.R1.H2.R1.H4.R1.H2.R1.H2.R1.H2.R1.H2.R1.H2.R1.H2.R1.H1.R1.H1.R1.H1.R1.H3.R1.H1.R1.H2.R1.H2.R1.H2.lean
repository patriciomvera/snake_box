import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 125358687682646) (lf 286727) (lf 286727)) (lf 792726454291169416) (lf 62128917192721) (lf 3293449)) (node (lf 10805715085) (lf 91880723694654925561987088) (lf 9150593986187708924056) (lf 3277151)) (node (lf 972861642219094152) (lf 483381) (lf 1062977070778040484) (lf 2080924)) (node (lf 106113677861009) (lf 1630279) (lf 62129856946225) (lf 12482895930))) (node (node (node (lf 581639) (lf 17047535718) (lf 581639) (lf 581639)) (lf 7315234853) (lf 1744981) (lf 3178785)) (node (lf 46732801122323) (lf 3691405347) (lf 123709890977949) (lf 11543085063)) (node (lf 121506572230805) (lf 106115691405487) (lf 1044962122311188646) (lf 17047027752)) (node (lf 29140078370853) (lf 43985364631560) (lf 811091) (lf 123158187999296))) (node (node (lf 110512261177481) (lf 4228259887) (lf 52232641372183) (lf 3195197)) (node (lf 30238247673875) (lf 99517749035156) (lf 1843297) (lf 100065759117336)) (node (lf 4228112407) (lf 1581121) (lf 7315742819) (lf 100067638165556)) (node (lf 15369412773) (lf 1794255) (lf 2040040) (lf 13893173320))) (node (node (lf 647199) (lf 16040583343) (lf 123709622509721) (lf 3342663)) (node (lf 1253401) (lf 4228341803) (lf 6778806307) (lf 11544002604)) (node (lf 53330676293657) (lf 811075) (lf 7315693645) (lf 105565330604086)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 17114710206) (lf 15435874383)))) (node (node (node (node (lf 1351817) (lf 17047404630) (lf 1351817) (lf 1351817)) (lf 1044931881915957384) (lf 123709085524113) (lf 3244303)) (node (lf 11879587985) (lf 106114751783081) (lf 14832853147) (lf 3162479)) (node (lf 50031738740763) (lf 532525) (lf 1062977070777794724) (lf 102265856147496)) (node (lf 8264866511433774596240) (lf 98531217821735768159698950) (lf 62129789829168) (lf 123157785346106))) (node (node (lf 40134926016521) (lf 95119232770189) (lf 51132995510293) (lf 3178789)) (node (lf 10537345173) (lf 12282405043) (lf 123709890863261) (lf 12885426183)) (node (lf 121506572181645) (lf 106115691372703) (lf 128108608659625) (lf 105564659515436)) (node (lf 10773132750418941878306) (lf 128107668971721) (lf 1859795) (lf 136352327729216))) (node (node (lf 11611021453) (lf 7449468967) (lf 531476438915268630) (lf 3211583)) (node (lf 47832446984211) (lf 279253416822489110) (lf 53332622934096) (lf 109961363914776)) (node (lf 10805829783) (lf 4362477601) (lf 7181459499) (lf 109963242962996)) (node (lf 30239321546787) (lf 6241787981) (lf 16712007896) (lf 125357748158536))) (node (node (lf 1433745) (lf 35737416622121) (lf 123709622493385) (lf 3260747)) (node (lf 18143619751945) (lf 105015911276699) (lf 15504023779) (lf 12886179904)) (node (lf 88521357631641) (lf 55531042054213) (lf 15906668748) (lf 13893025846)) (node (lf 1384489) (lf 778319) (lf 3195139) (lf 16643981391)))) (node (node (node (node (lf 1613965) (lf 136354475212896) (lf 1613965) (lf 1613965)) (lf 10994520702001000833058) (lf 6107603027) (lf 3277077)) (node (lf 1543675923) (lf 106114751733905) (lf 6510321755) (lf 3309935)) (node (lf 120407194837147) (lf 35738356244535) (lf 495452590436827174) (lf 11274936360)) (node (lf 6644097059) (lf 126458200178887) (lf 62129655382064) (lf 136351925076026))) (node (node (lf 9740205152083120300038) (lf 130304007577741) (lf 50583239688212) (lf 3227943)) (node (lf 14295441557) (lf 1482805) (lf 995415378645057692) (lf 15033171975)) (node (lf 990878240020267148) (lf 105015911309487) (lf 136904835899593) (lf 13892943916)) (node (lf 11611218085) (lf 647245) (lf 8121147495) (lf 14227767363))) (node (node (lf 13758603405) (lf 11879702695) (lf 118761685827734) (lf 3178821)) (node (lf 100615985504407) (lf 531458844581478422) (lf 123709823844560) (lf 117657945423896)) (node (lf 12819095703) (lf 12953567408) (lf 7584194667) (lf 117659824472116)) (node (lf 30239724199971) (lf 14027432133) (lf 8255283293) (lf 17047289928))) (node (node (lf 1187857) (lf 26941055115281) (lf 119311307448473) (lf 3211601)) (node (lf 17593863929864) (lf 104466155454634) (lf 59930162274341) (lf 1695900)) (node (lf 123705863954585) (lf 11953940565911115702338) (lf 62129856929839) (lf 125356540198966)) (node (lf 26391030841380) (lf 1958095) (lf 3260675) (lf 117661971955796)))) (node (node (node (node (lf 882795696851353736) (lf 136354743648356) (lf 882795696851353736) (lf 882795696851353736)) (lf 12483674283) (lf 102157552558725185994768402) (lf 3277079)) (node (lf 3025491222364862709779) (lf 3691421747) (lf 6510321741) (lf 3219847)) (node (lf 88521223397525) (lf 34638576148511) (lf 131407277777095) (lf 123156577386536)) (node (lf 24741763391523) (lf 44535120453641) (lf 974899) (lf 12885549120))) (node (node (lf 13490135177) (lf 1062944631225090188) (lf 990909030104334484) (lf 3309867)) (node (lf 117110136348821) (lf 99517816152213) (lf 53332690001951) (lf 10470227992)) (node (lf 2214846487) (lf 140200551866527) (lf 1117020816129425608) (lf 125355869110316)) (node (lf 15369314469) (lf 876635) (lf 7986798647) (lf 917571))) (node (node (lf 385041) (lf 12819226795) (lf 136903762043093) (lf 3162439)) (node (lf 100066162573463) (lf 100617260679318) (lf 1013430876934635680) (lf 10201464856)) (node (lf 53328528793625) (lf 12953452704) (lf 62129722662989) (lf 12080513076)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 8188166236) (lf 14362992726))) (node (node (lf 3288604689) (lf 35737416572945) (lf 136904298930329) (lf 3342675)) (node (lf 119307280507017) (lf 4362559541) (lf 59380406452260) (lf 15302099044)) (node (lf 123705863938201) (lf 15369576645) (lf 140203773452463) (lf 17047142454)) (node (lf 26391030824968) (lf 62128917192781) (lf 3350935) (lf 14227996756))))) (node (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (lf 1044931881915957412) (lf 101553310987325458780586000) (lf 3326217)) (node (lf 14026940557) (lf 91882494649641645491191824) (lf 6376104027) (lf 3318163)) (node (lf 972865490711134344) (lf 483373) (lf 8707908163813707907236) (lf 94569274638376)) (node (lf 123705863905425) (lf 56630687899719) (lf 62129856716849) (lf 13893058618))) (node (node (node (lf 1122313) (lf 16643981424) (lf 1122313) (lf 1122313)) (lf 97318390292645) (lf 51132995625029) (lf 3211553)) (node (lf 46732801155093) (lf 3691405331) (lf 121510733455517) (lf 12080021511)) (node (lf 121506572230797) (lf 106115691405471) (lf 1071983720075411622) (lf 98967589650476)) (node (lf 55528357437477) (lf 43985364615176) (lf 811059) (lf 125357211287616))) (node (node (lf 110512261243017) (lf 7449485359) (lf 531476438915366982) (lf 3309885)) (node (lf 30238650343447) (lf 12148048020) (lf 53332690051105) (lf 102264782405656)) (node (lf 6375596055) (lf 4362592305) (lf 7449960547) (lf 102266661453876)) (node (lf 1026919682631073957) (lf 14631420108) (lf 2040024) (lf 116561655005256))) (node (node (lf 647215) (lf 1450033) (lf 136903762043081) (lf 3162443)) (node (lf 18143619768341) (lf 4228341787) (lf 7181492323) (lf 12080873524)) (node (lf 53330676293649) (lf 1613893) (lf 7315693613) (lf 12214362166)) (node (lf 100067236446375) (lf 1695823) (lf 17114710206) (lf 15436734566)))) (node (node (node (node (lf 1613961) (lf 125359358771296) (lf 1613961) (lf 1613961)) (lf 1044931881915941000) (lf 941365585509941392) (lf 3260687)) (node (lf 14027071633) (lf 106114751766697) (lf 120960977617050) (lf 3211631)) (node (lf 1270046982769172498) (lf 434221) (lf 1892455) (lf 105564391079976)) (node (lf 2617548835) (lf 127008023060679) (lf 508967238280806448) (lf 125356808634426))) (node (node (lf 40134926082057) (lf 130303739125925) (lf 50583239802948) (lf 3227941)) (node (lf 99516339658901) (lf 12550840499) (lf 121510330736797) (lf 1695751)) (node (lf 720662262378037388) (lf 140200686117047) (lf 136904835915977) (lf 11543273516)) (node (lf 10773348923201055662114) (lf 7969930299079227113608) (lf 1859763) (lf 17047224384))) (node (node (lf 95118293082253) (lf 7449600047) (lf 118761685926086) (lf 3277119)) (node (lf 47832447049751) (lf 531458844581576742) (lf 53332622934048) (lf 10201194520)) (node (lf 12819112095) (lf 35738289045536) (lf 4501501009324950700074) (lf 12080242740)) (node (lf 56627600613411) (lf 6241755205) (lf 1007723) (lf 126457259802696))) (node (node (lf 1433759) (lf 62125695688745) (lf 136904298930389) (lf 3293515)) (node (lf 17593863946260) (lf 105015911211163) (lf 1876069) (lf 1278019)) (node (lf 106113677910173) (lf 55531042086981) (lf 15906668716) (lf 116560447045686)) (node (lf 22542605918217) (lf 909391) (lf 3219847) (lf 16644694136)))) (node (node (node (node (lf 1351829) (lf 17047486560) (lf 1351829) (lf 1351829)) (lf 10994736874783114616866) (lf 5704933395) (lf 3326229)) (node (lf 3422724115) (lf 797232803100295312) (lf 6241869909) (lf 3342703)) (node (lf 120409073885339) (lf 35738356211759) (lf 531481387455791142) (lf 13892911144)) (node (lf 6644129827) (lf 1646665) (lf 1007735) (lf 17047175226))) (node (node (lf 10268844169) (lf 792728653582860428) (lf 990910679573217476) (lf 3326247)) (node (lf 117110136316053) (lf 3557187621) (lf 1008927826794610844) (lf 15301640199)) (node (lf 990879889489035404) (lf 105015911309471) (lf 136904835899561) (lf 116559775957036)) (node (lf 125905692598437) (lf 745551) (lf 8121147479) (lf 14362001475))) (node (node (lf 112711552966797) (lf 12819243183) (lf 118211594469526) (lf 3195205)) (node (lf 118208171548823) (lf 855784546461073558) (lf 123709823844512) (lf 123155503644696)) (node (lf 855771900802187414) (lf 12953567392) (lf 7315742821) (lf 123157382692916)) (node (lf 56628540137507) (lf 14832771277) (lf 1007725) (lf 14227767375))) (node (node (lf 2214731785) (lf 62125695672361) (lf 136903762026649) (lf 3244369)) (node (lf 88520954929301) (lf 104466155454618) (lf 59380406698052) (lf 14228357204)) (node (lf 123708011454623) (lf 125907840344261) (lf 62129856897071) (lf 126456051843126)) (node (lf 216195324652584968) (lf 1712209) (lf 3285391) (lf 123159530176596)))) (node (node (node (node (lf 73735) (lf 17047519332) (lf 73735) (lf 73735)) (lf 1417261) (lf 14430150867) (lf 3195163)) (node (lf 1220629) (lf 3959857203) (lf 6241820749) (lf 10200743943)) (node (lf 88521223397517) (lf 11732417495893935505438) (lf 131407277777063) (lf 125355600674856)) (node (lf 29139809902627) (lf 44535120437257) (lf 1007715) (lf 13893107776))) (node (node (lf 13490266249) (lf 1062946280693858444) (lf 990910679573102740) (lf 3178801)) (node (lf 14295670933) (lf 12148162724) (lf 12913153249393756454942) (lf 92369177608216)) (node (lf 4228128799) (lf 140200551833775) (lf 1049465172316979368) (lf 11543642156)) (node (lf 12148121765) (lf 12175328519692063703106) (lf 7986667575) (lf 16643981379))) (node (node (lf 647185) (lf 16040452267) (lf 119311441764505) (lf 3211591)) (node (lf 117658348617879) (lf 104465886920854) (lf 1859683) (lf 136349643374616)) (node (lf 53330676293663) (lf 565315) (lf 62129722662957) (lf 136351522422836)) (node (lf 100617059377319) (lf 15906480325) (lf 2089198) (lf 15033172047))) (node (node (lf 5436088337) (lf 62126769446953) (lf 136903761928345) (lf 3277149)) (node (lf 720660063086346376) (lf 4362559533) (lf 130307497681093) (lf 15436316774)) (node (lf 106113677893777) (lf 14295867589) (lf 131407076245678) (lf 105565599039546)) (node (lf 92919941079177) (lf 62128917192777) (lf 3178761) (lf 136353669906516))))) (node (node (node (node (node (lf 1161964990027153414) (lf 14362214486) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8560081976655523119240) (lf 101553901283135817486237712) (lf 3162383)) (node (lf 10805715081) (lf 97318524526761) (lf 4501428942933745877018) (lf 3244397)) (node (lf 972865490711117960) (lf 4362510381) (lf 1044961022799544484) (lf 98967321215016)) (node (lf 123708011454617) (lf 98530627489893313900199942) (lf 62129722499121) (lf 116560715481146))) (node (node (node (lf 22541666230281) (lf 2080880) (lf 22541666230281) (lf 22541666230281)) (lf 97318390292621) (lf 51132995624981) (lf 3244321)) (node (lf 1243022086067363858) (lf 3959840803) (lf 123709890928845) (lf 12214255623)) (node (lf 121506840682645) (lf 140200686117051) (lf 136904835916005) (lf 100067101294636)) (node (lf 55528894308389) (lf 110514274869385) (lf 679987) (lf 126456722931776))) (node (node (lf 1155085) (lf 3154468903) (lf 531476438915366934) (lf 3326269)) (node (lf 47830836387863) (lf 1499191) (lf 53332689952801) (lf 105563317338136)) (node (lf 6375858207) (lf 4362592289) (lf 8255299691) (lf 105565196386356)) (node (lf 1368103) (lf 1679437) (lf 16712007896) (lf 117661166649416))) (node (node (lf 9961593105864873607174) (lf 26941189365801) (lf 119311441666201) (lf 3195211)) (node (lf 13745439023113) (lf 3959840811) (lf 6913024035) (lf 12215091254)) (node (lf 10625612834976808763408) (lf 46734412161093) (lf 110016382146554406048989228) (lf 109963377180726)) (node (lf 126455515512999) (lf 663631) (lf 3162371) (lf 917583)))) (node (node (node (node (lf 1220749) (lf 126458870415456) (lf 1220749) (lf 1220749)) (lf 32438747488291) (lf 1728595) (lf 3293455)) (node (lf 14027202705) (lf 97318390276241) (lf 1810525) (lf 3244399)) (node (lf 1270064574955216914) (lf 1423172670513905708) (lf 531485236082262086) (lf 11274838056)) (node (lf 3422855203) (lf 117661570236615) (lf 508967238280806448) (lf 126456320278586))) (node (node (lf 9740061028098951421958) (lf 130303739125901) (lf 50583239802900) (lf 3309861)) (node (lf 117108525703317) (lf 12550856883) (lf 1008927827197329612) (lf 14227767303)) (node (lf 990879889489084564) (lf 140200686117039) (lf 136904835915945) (lf 109962706092076)) (node (lf 10773348927599370608674) (lf 8560262138234951729288) (lf 1728691) (lf 13422362691))) (node (node (lf 112711552868493) (lf 4058562945784431853606) (lf 118761685926038) (lf 3309887)) (node (lf 84023517438318590189256710) (lf 531458844581576726) (lf 53332622835744) (lf 13892780056)) (node (lf 10671579287) (lf 106115691323553) (lf 1941613) (lf 13893009460)) (node (lf 30239724216359) (lf 7315497029) (lf 1007707) (lf 13422690376))) (node (node (lf 1695903) (lf 62126769446959) (lf 123709622493337) (lf 3342667)) (node (lf 13745371906056) (lf 102816351084699) (lf 59930162520133) (lf 13423050824)) (node (lf 123705863954589) (lf 11953868503918762827842) (lf 1957999) (lf 117659958689846)) (node (lf 26940786663433) (lf 1712335) (lf 3227907) (lf 2080847)))) (node (node (node (node (lf 1613973) (lf 126459138850916) (lf 1613973) (lf 1613973)) (lf 102816082665643) (lf 6107619411) (lf 3211543)) (node (lf 5570207763) (lf 864788446912512144) (lf 53332555767885) (lf 3252619)) (node (lf 119857371906203) (lf 35738356211743) (lf 531485236082032678) (lf 116559507521576)) (node (lf 3615787041520735256611) (lf 44535120453701) (lf 974947) (lf 12885450816))) (node (node (lf 11342585993) (lf 1062946280693907620) (lf 990910679573217428) (lf 3195179)) (node (lf 12147990677) (lf 3557072917) (lf 53332690034775) (lf 917511)) (node (lf 1302559) (lf 140200551866551) (lf 128108474212521) (lf 117659287601196)) (node (lf 12148088997) (lf 876623) (lf 8121147447) (lf 15033172035))) (node (node (lf 139271) (lf 16040468655) (lf 123709622509781) (lf 3227973)) (node (lf 118209782161559) (lf 104465887019174) (lf 123709823778976) (lf 125354526933016)) (node (lf 1318945) (lf 106115624206496) (lf 59930565189677) (lf 125356405981236)) (node (lf 56628540203047) (lf 15906513101) (lf 1007709) (lf 14228774996))) (node (node (lf 3288473609) (lf 62126769446957) (lf 136904298930377) (lf 3342673)) (node (lf 88520954929289) (lf 104466155389082) (lf 59380406698020) (lf 14362574934)) (node (lf 88521223381137) (lf 125908377215173) (lf 13503521126143398363182) (lf 12214730806)) (node (lf 22542538801160) (lf 53331750395977) (lf 3293443) (lf 125358553464916)))) (node (node (node (node (lf 188423) (lf 15435956326) (lf 188423) (lf 188423)) (lf 3288703013) (lf 14698586323) (lf 3244315)) (node (lf 29138736029715) (lf 3557187603) (lf 12839366271999406669900) (lf 1277959)) (node (lf 121506840682651) (lf 11732417495893667069982) (lf 1071984270166999238) (lf 11275206696)) (node (lf 55528088969251) (lf 43985364631620) (lf 1007699) (lf 116561118134336))) (node (node (lf 92919001391241) (lf 1433647) (lf 1761367) (lf 3211569)) (node (lf 1237015) (lf 12148162708) (lf 12913153249393488019486) (lf 94568200896536)) (node (lf 6375612447) (lf 140200551833759) (lf 1117020816129196200) (lf 136350985551916)) (node (lf 125906229502117) (lf 1695949) (lf 2039929) (lf 2080835))) (node (node (lf 253959) (lf 12819226791) (lf 123709622509769) (lf 3227975)) (node (lf 963870386419859607) (lf 855784546461073558) (lf 6913040483) (lf 17046896664)) (node (lf 35736342700049) (lf 581699) (lf 7584194637) (lf 17047126068)) (node (lf 127005338443943) (lf 15906611405) (lf 17114710206) (lf 15301640271))) (node (node (lf 5436219409) (lf 62125695639569) (lf 8265118743802991411352) (lf 3211615)) (node (lf 7969714099905612644488) (lf 532539) (lf 130307766132933) (lf 1278064)) (node (lf 123705863938193) (lf 15369609413) (lf 139654017433774) (lf 12482797626)) (node (lf 97318121808009) (lf 53331750363153) (lf 3211529) (lf 17047388244))))) (node (node (node (node (node (lf 1220745) (lf 136353804124246) (lf 1220745) (lf 1220745)) (lf 1044928033423917192) (lf 123709085556881) (lf 3211535)) (node (lf 11879456905) (lf 106114751783085) (lf 14832853203) (lf 3309933)) (node (lf 1269787) (lf 532533) (lf 1062975421309026468) (lf 100066832859176)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 62129789829200) (lf 117660227125306))) (node (node (node (lf 40133852274697) (lf 17047683192) (lf 40133852274697) (lf 40133852274697)) (lf 130304007577771) (lf 46734814781461) (lf 3326241)) (node (lf 1243039680132456466) (lf 3959840787) (lf 123709890928797) (lf 12482723847)) (node (lf 121506840682637) (lf 106115691372719) (lf 128108608659657) (lf 102266124582956)) (node (lf 55528894341157) (lf 128107668906183) (lf 549504032302579762) (lf 12885819456))) (node (node (lf 10537279629) (lf 4228243495) (lf 531472590289027094) (lf 3162431)) (node (lf 47832447000599) (lf 34638307581975) (lf 53332555735073) (lf 10201096216)) (node (lf 10805829787) (lf 35738356162593) (lf 7449960491) (lf 12080144436)) (node (lf 25841275035683) (lf 5436448837) (lf 16712007896) (lf 123158724870216))) (node (node (lf 1302673) (lf 62125695688749) (lf 136903762043033) (lf 3244363)) (node (lf 18143619768329) (lf 4501284809600976371738) (lf 7181459491) (lf 12483526714)) (node (lf 10625756967207516225552) (lf 55530505183301) (lf 130307497500845) (lf 12214460470)) (node (lf 126456052433063) (lf 647239) (lf 3187075) (lf 1695856)))) (node (node (node (node (lf 1351821) (lf 15033303136) (lf 1351821) (lf 1351821)) (lf 58827831861283) (lf 5839167571) (lf 3326223)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 53332555817045) (lf 3285391)) (node (lf 102815008792731) (lf 1564735) (lf 531485236082262054) (lf 109962437656616)) (node (lf 6644080675) (lf 126457663258823) (lf 62129789599792) (lf 12483166266))) (node (node (lf 9740205143287027277830) (lf 97318390243469) (lf 46734747664404) (lf 3211559)) (node (lf 12147957909) (lf 102266796671155) (lf 1008927827197329564) (lf 14362001415)) (node (lf 990879889489084556) (lf 140200686117023) (lf 128108608430249) (lf 11543371820)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 15168323762) (lf 1695811))) (node (node (lf 11611119757) (lf 11879702699) (lf 972895731106496662) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 531454995955236886) (lf 53332488618016) (lf 116558433779736)) (node (lf 12819095707) (lf 106115624206496) (lf 62129722712165) (lf 116560312827956)) (node (lf 56628540153895) (lf 7315628109) (lf 1007675) (lf 136352864600136))) (node (node (lf 113261375897744) (lf 35737416605737) (lf 136903762026697) (lf 3178833)) (node (lf 17593863946248) (lf 855786745484361882) (lf 55531981545509) (lf 1278031)) (node (lf 106113677910169) (lf 11953940561512800755778) (lf 62129856929895) (lf 123157516910646)) (node (lf 26940786647049) (lf 1695943) (lf 3252619) (lf 2080975)))) (node (node (node (node (lf 1613989) (lf 15301738596) (lf 1613989) (lf 1613989)) (lf 11678351531) (lf 5839151123) (lf 3227927)) (node (lf 1812127763) (lf 1466419) (lf 6510321749) (lf 3187075)) (node (lf 119859250970779) (lf 34638576148527) (lf 128108608643239) (lf 117659019165736)) (node (lf 1351717) (lf 40136939708425) (lf 974931) (lf 109964048269376))) (node (node (lf 11342651529) (lf 1062946280693907596) (lf 972894631594852500) (lf 3244331)) (node (lf 14295474325) (lf 29140413874196) (lf 53332690034719) (lf 2080775)) (node (lf 2214846491) (lf 140200551866543) (lf 136904835670185) (lf 123156845821996)) (node (lf 125906229469349) (lf 876611) (lf 7986798679) (lf 15301640259))) (node (node (lf 253969) (lf 11745452199) (lf 119311441764553) (lf 3342661)) (node (lf 118209782210711) (lf 104465887019158) (lf 123709555343520) (lf 126454038577176)) (node (lf 35736342749209) (lf 106115624206496) (lf 7584194661) (lf 126455917625396)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 893021) (lf 14362001487))) (node (node (lf 5435957257) (lf 62125695672337) (lf 123709622395033) (lf 3227987)) (node (lf 119307817394327) (lf 102816283967642) (lf 55531914428452) (lf 15033663584)) (node (lf 106113677893785) (lf 14295834821) (lf 13503516619794991923246) (lf 136351656640566)) (node (lf 26391030841352) (lf 62127843418185) (lf 3326211) (lf 126458065109076)))) (node (node (node (node (lf 319495) (lf 136354877866086) (lf 319495) (lf 319495)) (lf 7315267629) (lf 14698602707) (lf 3277083)) (node (lf 46730922074131) (lf 3959873587) (lf 123709890978005) (lf 11274616839)) (node (lf 86322065875085) (lf 106115691405495) (lf 1071984270166999206) (lf 136350717116456)) (node (lf 55528357404707) (lf 40136872591368) (lf 1007667) (lf 117660629778496))) (node (node (lf 110511187435657) (lf 3288719399) (lf 52232641470535) (lf 3309873)) (node (lf 17044108140563) (lf 99517749035156) (lf 12913148743045081579550) (lf 98966247473176)) (node (lf 2080595991) (lf 7084410014100092207262) (lf 1117020815994978472) (lf 17047060524)) (node (lf 15369347237) (lf 1794253) (lf 16712007896) (lf 13422420040))) (node (node (lf 385055) (lf 16040452263) (lf 136904298930391) (lf 3260743)) (node (lf 117659959279767) (lf 1531963) (lf 7181475939) (lf 11275567144)) (node (lf 53328528744465) (lf 680003) (lf 7584194605) (lf 102266795671606)) (node (lf 127005875314855) (lf 14832738445) (lf 2089150) (lf 15302516836))) (node (node (lf 2951695242168969035784) (lf 62126769446929) (lf 9150593986187843141784) (lf 3244383)) (node (lf 972865490711134356) (lf 3959857197) (lf 1062977070778040516) (lf 16644276344)) (node (lf 123708011454621) (lf 15369674949) (lf 62129856946257) (lf 109963645616186)) (node (lf 128104447385737) (lf 62127843385361) (lf 3227913) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb32414c3750865 0x143a415c4450b4a 0x111a416c1d50ae6 0x10aa417c5bb018e) (w 0x1e2c3c2883186d2 0x5fc1aa48338efe 0x5f40b6806e906b 0x20e61758236906f)) (q (w 0x20ee30286970c75 0xeec2f686950ccd 0x20fe1b5883d800a 0xcfa420c09b0581) (w 0xb3219fc06700d2 0x17bc2f64843817a 0x1a6430345ef800a 0x211600280650bd2))) (q (q (w 0x8da423c4730b85 0x26c15e48498432 0x21361b1842e9097 0x213e0b9818700dd) (w 0x183e03285f90c1d 0x2cc16148518cc2 0x2156025823a90a7 0x16e428785a3059d)) (q (w 0x216605c82c090af 0xc430286970bf5 0x65c105485b80ca 0x217e19585de90bb) (w 0xf0a430c41b0895 0x143a431c4a90942 0x106c2264865839e 0x13a4294851e90cf)))) (q (q (q (w 0x21ae15482d690d3 0x1702436c4730b89 0xc3c2ef486f8a4a 0xb640a880da90e3) (w 0x1a64332487385aa 0x1941dd88758c0e 0x21e622c85c290ef 0x16fa43dc5ab0a09)) (q (w 0x11ec2e4487d8a4a 0x172629b85c890ff 0x18d2440c1af0e71 0x14d410246358d32) (w 0xa2c3d348838366 0x1a6430d48858e76 0x221e207842e8c37 0x177a444c41d0869))) (q (q (w 0xa24037488b864a 0x223e19382da911b 0xc8c037489183b6 0x224e14c82ca8647) (w 0xada44ac32b0bb9 0xce43d548978532 0x226e1c5844e9133 0x204a32fc68f0cbd)) (q (w 0x77c103489d8bbe 0x22862748504913f 0x1ba451c25900dd 0xc7c16b48a583b6) (w 0x22a624b84ce914f 0x22ae196832f00dd 0xbe439348ad86a6 0x85417a48af860a))))) (q (q (q (q (w 0x16a421a48b180de 0xb4e19882d29167 0x228a45ac33505ad 0x51c17982f70296) (w 0x22de14483509147 0x19b2191c3210645 0x8ca2fcc3bb0bf2 0xccc16b48b9850a)) (q (w 0x43c03748bb855a 0x47c45c806e917b 0xcd43d5411f821e 0xcdc19c806e9173) (w 0x23062a482e6917f 0x5c60b8814b1139 0x170244ec3090e6d 0xcc417848c38a6e))) (q (q (w 0x231e33283ba918b 0x13fa464c38b08a5 0x85445e48cb86ea 0x231610a88c4917b) (w 0x2336087833305e5 0x1e82467c8c500de 0x2062468c17702f2 0x1112469c75b034a)) (q (w 0x1cc1a548d5881e 0x14bc1c648d780ea 0x10042c848d98722 0x237634c85e891b7) (w 0x226a46fc4dd09e9 0x198c1dd48e181aa 0x1a5c32845e78bce 0x198e1dd836f0cc6)))) (q (q (q (w 0x16742e685cb0856 0x95403748e38bb2 0x2c421b48e58112 0x23a6068806e91cf) (w 0x1412475c41f0895 0x16ba476c1b906fe 0x149c28248ef8836 0x1ba478c4e906ea)) (q (w 0x1a3c32548f38112 0x6340d648f58c16 0xaac15d418d8532 0x604148835691ef) (w 0x23ee1ee83c291f3 0x23f6156831f05e5 0x7c247fc1cf03e9 0x7c1674901839e))) (q (q (w 0x73c1654903803a 0x149c29049058b72 0xb62483c4e90716 0xfec1d0490981aa) (w 0x81c00585049217 0x166c27a490d8372 0x24461bc8504921f 0xb2a489c02b01d9)) (q (w 0x19448ac1cd062e 0x142f485eb0c0e 0xa7c06080c30b6a 0x245e029823a8bd7) (w 0x17ce1dd85f30cd1 0x3d410046698cf6 0x2466051842e8cf7 0xb5a48dc5290a01)))))) (q (q (q (q (q (w 0x16c4410491d81aa 0x248601580f0923f 0x170a491c3630861 0xda4218492588ce) (w 0x24a61b48886924f 0x24ae27b85a1085d 0x24b626e855b09e9 0x13e2497c16101d5)) (q (w 0x1374279493186d2 0x24d633383ba9267 0x133a49bc5b50ef1 0xfec1d1493987f6) (w 0x24f60de82c09277 0x10b249fc1b70575 0x942f54941881e 0xb522f5c0f101d6))) (q (q (w 0x1a5c302494383be 0x170a4a2c0650cde 0x14ac2df494788f6 0x252e05c82bc9293) (w 0x1924a6c0b30579 0x20ec03246078c0e 0xa1c037483b8502 0x144a4a8c28f129f)) (q (w 0x16ec16649538706 0x7140fb4955818e 0x256622f85c292af 0x10b24adc0bd08a5) (w 0x141a4aec2b70b4a 0x24ca4afc3630a9a 0x304422493386d2 0x18840b349618186)))) (q (q (q (w 0x194302869712c7 0x259e2ce842c92cb 0x20f24b4c4970859 0x20f24b5c4e309ca) (w 0x144c28681d30ade 0x10c1d6496d92d6 0x25c61b4842e92df 0xadc01181970401)) (q (w 0x28c078497381e2 0xafc2d6843692eb 0x25e618387aa92ef 0x25ee25584a30785) (w 0x25ea4bec2fd0f25 0xc2c39f497f8fde 0x260e1fe83a09303 0x170a4c2c299059d))) (q (q (w 0x11d42e1498788de 0x262e0d281f89313 0xeea4c6c2ab0581 0x77c16d466d8cda) (w 0x10ec20d847e931f 0x21d403249918872 0x176415a890e90eb 0x265624b89691327)) (q (w 0x3b22ffc6950bfd 0xf1c47149978182 0x266624b859107f6 0x1d824cdc0c701d9) (w 0xc3c165499d818e 0x268634a8654933f 0x268e34b85e50009 0x269602581750265))))) (q (q (q (q (w 0x269e20a84b50885 0x11324d4c3691255 0xcd42ef49ab817a 0x26be2af87a6935b) (w 0x12be25983bf095d 0x12ce0ee85790a3d 0x205a4d8c3fb0b21 0x111a4d9c5630abe)) (q (w 0x167421549b5881e 0x26e61808708936f 0x177a4ddc03d011d 0x26fe20489bd9156) (w 0x135a4e0c0d50205 0xcf403749c38812 0x16b416c49c58676 0xa4444649c7889a))) (q (q (w 0x272643186de911b 0x272e0d381a10e35 0x1ba4dfc9bf09ad 0x1ba4e6c329064e) (w 0x61425749cf82a2 0x34445249d182ee 0x140a452c2d705aa 0x2282281c1b309d2)) (q (w 0xad421648a18366 0x17642cd859d09ea 0x267a4e9c54d091a 0x15b410285e1038a) (w 0x1b142c382630086 0x10ac05183c71332 0x12843d0842d11c6 0x17642ce86e90f56)))) (q (q (q (w 0x14d40d987a70786 0x15341ee89d30f46 0x1e643ca8393091a 0x16d418587290f36) (w 0xde4284499f8532 0x109c27b49d38366 0x13b42d349d58b42 0x265421585d309db)) (q (w 0x17624cac2b513aa 0x10b427889d78b3a 0xa644ca88970862 0x274c3d149958b6a) (w 0xc2c39487a1132a 0x1ba24cfc48d133e 0x267c4e9c79b10c6 0x274c3d0499f8ec2))) (q (q (w 0x14d43d1899513b3 0x267e3b0848d133e 0x17dc1b7864f0cad 0x104c2ec8005079a) (w 0x66c218842d0b3a 0x274c3d08995112e 0x1e543548393091a 0x7d413e802e93b7)) (q (w 0x142b281c903e2 0x1a542fe85e50d0a 0x194432a86990d2e 0x169c1b785410ca6) (w 0x4022a0c427079a 0xb3c0fa80bd0046 0x73c48387a48bcb 0x1e7c23285e5038a))))))) (q (q (q (q (q (q (w 0x174c2a0842b081e 0xe4c185848d056a 0xa642da87950d52 0x28c36280a10136) (w 0x4aa2f2c7a313b6 0x133c0aa8655809e 0x12b42158489078e 0x238c2ec83c50b3a)) (q (w 0x123421087a10bca 0x1ca43cc87950726 0x276c374809b0616 0xf16374879b10c6) (w 0xf144ca88630f41 0xf163cd848d0dd2 0x1c2a2f2c40f0855 0xf163b0899f078a))) (q (q (w 0x2502342c0bd059d 0x173c3c7499f8146 0x26fe22e89be93b7 0xd524eec8630dcd) (w 0xc3c1aa49df864a 0xf7c02584b093c3 0xc8c3c949e3811e 0x16cc2da876c93cb)) (q (w 0xef41e084ac93cf 0x27ae24482f293d3 0x8da32ac4890ca9 0x12b41ef812b117a) (w 0x27b64f484af0caa 0x12b24f7c2991209 0x12bc32a89ed07ba 0x27c6192873e93db)))) (q (q (q (w 0x17624f9c1a50e71 0x167411d89f58a9a 0x4a44ae842d032e 0x22c2094c48d0136) (w 0x27a44f6811d02d6 0x153411d48b1895e 0x27de0bd834e93db 0x4ac2108129095d)) (q (w 0x23c1e984ad0912 0x2744147803f0096 0x27924fcc421095e 0x27a44fdc8ab0602) (w 0x163a4fec9f90842 0x1e324ffc40104fa 0xc043af4a01920e 0x182e347860a9407))) (q (q (w 0x23d618d88f500c9 0xd52502c26b04fa 0x10844fe8a0793a2 0x2a40954a09878a) (w 0x282e08782f5044a 0x28415a85d30a81 0xa642f289411332 0x4840a94541932a)) (q (w 0x1e1c23280d301fa 0x1df435387810a82 0x280c3c787090f12 0x12bc1c9806f1416) (w 0x98c070842113d2 0x1e22069c48d0602 0x1bc50589998602 0x73c5008786941b))))) (q (q (q (q (w 0x7dc2a0878b038a 0x1df435387811316 0xc04501878f0e12 0x34c011806f1416) (w 0x12bc1c9848d141a 0x98c070842113d2 0x1506505806e81a7 0xa1c06985b51406)) (q (w 0x27f44fc8a090516 0x27444f484af0616 0x281a069c421078a 0x27c41a949f98842) (w 0x274406983010e4e 0x34e210830b078a 0x12b41ee88391091 0x12c094812b0912))) (q (q (w 0x12bc034817b051e 0x22ac3c948498842 0x27ea4fec30113e3 0x280621089e91092) (w 0x1084257828f13ed 0x281e2f386509407 0x238a504ca0106a5 0x25741fc819713da)) (q (w 0x1e044ca80a31152 0x1e3c3af87890efa 0xc0421088b10d86 0x280c1c98a01091a) (w 0x49409381551402 0x253c21084af1412 0x28045018a0902d6 0x253e21089e9095e)))) (q (q (q (w 0x198a4f6c0a30859 0x176427885510aba 0x10b4218859d0822 0x1cec35e80a3112e) (w 0x253c395872f0e4a 0xf141c9848d01a6 0x27444e140d38616 0x2f407f466388ee)) (q (w 0x270e1f684d6929f 0x27444e188ab13c9 0xc04210866308ee 0xef41e084b08cc7) (w 0xc943f78322877b 0x12c61c584508783 0x27ea4f2c3010f25 0x1b9a4fdc421077a))) (q (q (w 0x198c4fc4a038602 0x282618089dc8cc7 0x10844e889c30646 0x27442a04a0d88ee) (w 0xa1c1478a0d0842 0x241c3f145418cc6 0x2f416781c5039e 0x163a506c3ef08a2)) (q (w 0x2822507c3f30ada 0x274423b89c30a82 0x177c38045418842 0x198c147854113f6) (w 0x24dc3b489be8a83 0x218a331c5b513ce 0x15062a086e10e62 0x1f7a4dfc5350a11)))))) (q (q (q (q (q (w 0x225c3ec81a5141a 0x1b3438980a3133e 0x5fc1ac499f8532 0x11744a087d89387) (w 0x218c366899f0146 0x267e4e1848d0516 0x267c4e1c76910c5 0x155c4df86f8933f)) (q (w 0x16741b185d90a9a 0x25742168431032e 0x27ee35c86fd0146 0x17dc2a8855d0bf1) (w 0x104c20880050bb2 0x2574216819b0b3a 0x1bac37786df0146 0x27ec35c86fd0d3a))) (q (q (w 0x267e246899f0bf3 0x16d4331817f0dc9 0x1cc443185f88cc7 0x34c2a08663133e) (w 0x34e185848d078a 0x8ea1e2c1b30a11 0x17e62578541809e 0x12bc1ee86550959)) (q (w 0x198c0df85f88cc7 0x198e21084af0252 0xa3403788991415 0x1a5c3104899850a) (w 0x188603281650c0a 0xb2c14a81cd00e2 0x1e64354830f04a6 0x17843d5499f8e16)))) (q (q (q (w 0x163c2b68899133e 0x4f43d1866304c6 0x24e44ca84c902aa 0x27a407087a707f6) (w 0x1dec14c8421095e 0x1e8424685b50602 0x17e621085f88cc7 0x57c1dd882d10e9)) (q (w 0x24e42a887a502b2 0x1e5435488850a52 0x258243ac5b50f32 0x25d40fb815f039a) (w 0x1c2c01589130336 0x14242fc826310ea 0xd8c1b285d90a9a 0x65c2ce85a10822))) (q (q (w 0x225c4b484310f46 0x198c36280a3124e 0x1e643b087970f42 0xc2c24686a90f2a) (w 0x212419145f981a6 0x22c2331c42113d2 0x12bc094866313ee 0xd4a094c5f90842)) (q (w 0xa1c037866382d6 0x12bc0948a01051e 0x4a62fc842113d2 0x10844f4884913e1) (w 0x212618081290bf2 0xe5626483950885 0x17e44e8884906a9 0x27f41aa48758842))))) (q (q (q (q (w 0x153411d804b024e 0x10b40cb859d0bb2 0x21d436180a312ba 0x108425785f913d2) (w 0x49e094848d0602 0x212418085e10f25 0x1e241fd858f0ada 0xc04094877f0f1e)) (q (w 0x49e093826301a6 0x4960bd81251161 0x27e2094c4890255 0xc043938729064a) (w 0x15b42f144af8616 0x1cec1fd858f0bf3 0x260419284af04c6 0x1cdc18087270e5a))) (q (q (w 0x112a257c30b0e52 0x242a424c529071e 0x2f439d844f0702 0x2124381802b1226) (w 0x176439a854d0a12 0x10342ce840f06c6 0x225c4b48431032e 0x12bc24086bd0146)) (q (w 0x1cdc39689950e72 0x10844f481270e4a 0x34c185848d0b7a 0x218a227c9d3024f) (w 0x10844e889df0fde 0x1bc1918a0a895f 0xa3c143842113a2 0x12be44584af0fde)))) (q (q (q (w 0x66c20984111079 0x1c02424c95d085a 0x12be25788759116 0x12bc44cc78313b9) (w 0x113e180844f024e 0x1dfa257c7c110c5 0x270c37247c18602 0x1f9c4b687e29163)) (q (w 0x3b438983970a52 0x1ebc1f185b51226 0x256c1b487df06ca 0x1f643ef854d0a12) (w 0x10441b183690bb2 0x10342ce840f0826 0x25742168431032e 0x218c1f786cd0146))) (q (q (w 0xa642da848d1206 0x4e418d44af895e 0x74c4ba80ed0596 0x20b44b68005072e) (w 0x1a6437d85ed0c92 0x199c33285290d2a 0x154442483bb1392 0x10841de82990b6a)) (q (w 0x168437786eb0d3a 0xd9421684110826 0xda437c854d0a12 0x25740cb843106c6) (w 0x176437e848d0146 0x1bb4051842d0b3a 0x49c25783010d72 0x22c4246844f01a6)))))))) (q (q (q (q (q (q (q (w 0xc942f040d3824e 0x1cc44318126877b 0x34c370830b01a6 0x244f140d38616) (w 0x21c00c41278476 0xf641e981270446 0x4740908123095a 0xbcc46789eb11f6)) (q (w 0xab44f4833505e2 0x48e21080d30f56 0x1dea093c2ad119d 0x48e091844f8602) (w 0x108418f812506a9 0x12be0d28816824b 0x27922f6c0a312b9 0xc043c746658656))) (q (q (w 0x1b3618086c28ccf 0x17642ae85511091 0x1c24389c9690b3a 0xc043be86a70f02) (w 0xd42366c6cd0146 0x48c06981250cca 0x1aec0d286d4824b 0x1f662ab85d88ccb)) (q (w 0x27a403789cd0cc5 0x49414782870842 0x412091c0d30246 0x1e6c43141258086) (w 0xcac41246638246 0xc7c19587928fc7 0x1ba424c8350602 0x1fbc4e648638f06)))) (q (q (q (w 0xa3c1a988b18656 0x1b72424c17f1092 0x212433148fb8bbe 0x1ba4091c0d30246) (w 0xf741ef82368cc7 0x212643a8a0287bf 0x1cfa091c1230cc6 0x154439d466390be)) (q (w 0x48c331872892b7 0x1eaa069c30b01a6 0x14c1e14123917e 0x25b609681330226) (w 0x267e09782eb0465 0x270e4cf804b0245 0x225a4e4c1750245 0x26944cf809b032e))) (q (q (w 0x1e6c06981230096 0x1d84227879b1392 0x53c027812e8247 0x159c1e149c98296) (w 0x69411c87a313a3 0xbac44b819713a7 0x4bc385809b0226 0x12c044828d134a)) (q (w 0x94c3cd89c900de 0x48c3b080d3089e 0x25b604d896c8247 0x8ca4eec0a91349) (w 0x13c45ec12f117a 0x277606989dc93bf 0x277c0cb896d056d 0xa643cd80d313ba))))) (q (q (q (q (w 0x6fc4ca87a292db 0x85417a811b0466 0x5d40b4849700de 0x113c3cd896d11a2) (w 0x2776054813292db 0x153411c49df81a6 0xfe43d188e3037e 0x1e9c45489951272)) (q (w 0x5a424b806f049e 0x277c0aa88d10112 0x25b402787990f2a 0x48e3b081230f36) (w 0x34c44b81971385 0x238e36280a30f36 0x7140f589730e15 0x16d41658975112e))) (q (q (w 0x238c0aa80a30532 0x274a471c30f0d8a 0x44c17588970026 0xa34099812f0e16) (w 0x2724037804b0112 0x1e6c06988e304a6 0x23a471c6c50146 0x44c1e1800707aa)) (q (w 0x22f645e8133025e 0x125c4b6c9d712d1 0x85441b87a112e7 0x15340278233117a) (w 0x34c44b81970a82 0x25d636280a30f36 0x694385828d023d 0x1e6c11389d10f46)))) (q (q (q (w 0x2341f0411f8226 0x8e410a806f0786 0x4c00a8897023e 0x4cc097810f0226) (w 0x694385411f8f36 0x1bc4e882850f46 0x89c17a81470226 0x1e8a4cac0890f36)) (q (w 0xd8c3ec8797137e 0x133c218859d07f6 0xa543d0849712d2 0x265411c8215106e) (w 0x28c44b81970f4e 0x2240aa879b009e 0x238c4ba804f023e 0x113c36280a301a6))) (q (q (w 0x47e37487610246 0x47a091c04f13b9 0x34c09148b99172 0x5d446748e38dd2) (w 0x47c37482ad0f36 0x4ca471c44f11c6 0x12c4cf89758026 0x113c198833300de)) (q (w 0x265608f879b01a6 0x22f62a0804f1179 0x8a41e1811305dd 0xab445e897500a6) (w 0x34c3748995089e 0x113a114c11f0f36 0x21446742ef9172 0x4641e183db0032)))))) (q (q (q (q (q (w 0x150402782f30226 0x8a43cd85ed032e 0x1b1437482ef055a 0x233a042c11f11c6) (w 0x21424b87a102fa 0x8a408f879b055a 0xbc2042c44f0dd2 0x49c04683e1044e)) (q (w 0xf0c09982ad002a 0x214027812f0226 0x47c177879b01a6 0x1dea114c6e9089e) (w 0x47c3cd8301024e 0x1ba404282290112 0x47e24b895c810b 0x1762042c3590109))) (q (q (w 0xd41004229892e 0x113e10c823285df 0x18522f4c5e90009 0x19245cc00511ba) (w 0xe2c4b7460b8c16 0x103c0638444917b 0x23761c5851c919f 0x143a471c32b06ad)) (q (w 0x283c26a496f89ba 0x125c36649958bc2 0x265645589948d9b 0x15f24cfc25b042d) (w 0xfc42bd457d87e2 0xfb61f6840a8af7 0x178a205c3f111c9 0x7406645e3866a)))) (q (q (q (w 0x33e00e80ce819b 0x100a25ec3e90979 0x841c2440387ca 0xe1e0108386870b) (w 0xb21c4c0210711 0x6c017402d8036 0xc600d8030805f 0xdc21b6c35b06d9)) (q (w 0xfa425d437186b6 0x12fe1f484be8977 0xdba2bbc3eb0aed 0xf94202436f86b6) (w 0x10661af8418880b 0x7620ebc01f03ad 0xfac2ba41d9803e 0x231615688c48aeb))) (q (q (w 0x20b2281c5290a05 0xab416b482d8b72 0x26fe19e85de91cb 0x228a42dc01b10b5) (w 0xd844b5406d80da 0x258600e89609147 0x124b5c27b1409 0x17c400245f78bee)) (q (w 0x162fa80048be3 0x1922fac60900c9 0x183403246058c0a 0xeee33583ba80cb) (w 0x1062304c6790831 0x1a5c32c44198cee 0x191e34b86468c1b 0x181232cc6970d11))))) (q (q (q (q (w 0x1a6432046058d2e 0x194e34c86528c83 0x231a2f4c6990bd1 0x1a5432e466b8d32) (w 0x185e34a86168cbb 0x18c2315c6950c55 0x1a5420c46318d2a 0x17c634785f08833)) (q (w 0x12300c6830c01 0x1a0c03240058d06 0xeee34183ba80cb 0x184a301c64f0c05) (w 0x193c31346138c9e 0x18ce32786328c4f 0x17da322c64f0c89 0xd741c245f78c9e))) (q (q (w 0xe1e1ae8386870b 0xe121c4c35d0711 0xf9c1c3438587ce 0xe261f38388870f) (w 0xe321c7c3ef071d 0xfbc1c8438d87de 0xfbe1f788d88723 0xf0a327c5bb119d)) (q (w 0x15840d546778f36 0x268c2f78629126a 0x19e63ea83c28357 0x1be2341c2990599) (w 0x10e2344c6df034a 0x116c06f468f8b5a 0xbd234ac10501f6 0x1a5e191806f021e)))) (q (q (q (w 0x1a5a34cc4e10b4d 0x23a34bc287051e 0xcd4178479b806a 0x44c47e48c7855a) (w 0x5c2b4823a919f 0xa2c1ab48d986fe 0x254406888e49387 0x1ba4e4c31f069e)) (q (w 0xb3a4e8c28d050a 0x21da4a7c1c5129e 0x8ca4e9c26d0aa2 0x53406f49d78096) (w 0xa4e033829293bb 0xe224efc2fb0dcd 0x7d2428c3e710a2 0x16424f1c1c90332))) (q (q (w 0x68c48049e984e6 0x27c60e4896093d7 0x25524fbc0c70f3d 0x7344f849f990e2) (w 0x27ee015890a93e3 0x133a4fec9f10595 0xfec49083a30852 0xe042284a018056)) (q (w 0x28261fc8876940b 0x24ea505c02501e1 0x118c2df4a0d8056 0x156c4984a0f8a56) (w 0x284e0d282b69423 0x7e250ac4130859 0x57c0784a178056 0x4341734a19804a))))))) (q (q (q (q (q (q (w 0xa3c4564a1b8426 0x28c15b48ad86b2 0x287e26e8512943b 0xe1a510c5b9039e) (w 0xe72511c5f50cba 0xfcc26a4a258702 0x28a62b68588944f 0x15ea515c36909ed)) (q (w 0x28be2ee8a2d84aa 0x1474290825f0af9 0x28ce15482ba9463 0x28d627485250a01) (w 0xf0a51bc3fb0b1d 0x58437b4a398ed2 0x28f60d184f49477 0x177251fc74d0785))) (q (q (w 0x6c0764a419452 0x6844f94a43803a 0xb7605e82dc93e7 0xca44a84a45838a) (w 0x1ff2523c35906a6 0x17e2524c30f0bbe 0x123c2164a4b861e 0x137c27a448f8822)) (q (w 0x11d44a4454f8a9e 0x293e1318358949b 0xb0a528c32b06a5 0xdac3354a538376) (w 0x10ba52ac54f09f2 0x169a52bc5a709de 0xa940ce84e113aa 0x9f4200807e93ab)))) (q (q (q (w 0xd842d3407f804a 0xf2c1b74a5986be 0x17a4209842d085e 0x296e30286070ca2) (w 0x103c20988b9019d 0x1fe0af807e9173 0x297613c815d0695 0x7c252fc65106dd)) (q (w 0xd6c2174a6184c6 0xf2c2174a6386be 0x63c0f84a65885a 0x9242c74a67838e) (w 0x9ac01583fb03ee 0xf941f484cc94d3 0xa9434c836e94d7 0x19b42f385f70ca2))) (q (q (w 0x230646085a68d33 0x15da536c27b0695 0xf1c2184a6f8d22 0xfac2c74a718792) (w 0x12dc2654a7387ca 0x29de15482bc94eb 0x29e600e801b01dd 0x1d8a53dc4e50a25)) (q (w 0x7d252cca59053e 0x151c1734a7d8056 0x1cdc0de880a94ff 0x181c2b889349503) (w 0x3c2541c5e90bde 0x13d2542c02502ba 0x3940fb4a87833a 0x2a260e482a1059e))))) (q (q (q (q (w 0x2a2e139827b0e51 0x1642546c5b50e81 0x16cc46a4a27944e 0x2a4622e84d2951f) (w 0x7e2549c7e70785 0x217c3b54a9584e2 0x25164a28402952f 0xaa454cc32b05ad)) (q (w 0xaa419582d49537 0x2a7e3458576953b 0x2a8604f80bf01d5 0x153c52a85590cd5) (w 0x295618c82cc8ab3 0x7da551c5b10a19 0x15c42c44a45948a 0x7e40c581f6954b))) (q (q (w 0x2aa60278018954f 0x6f4555c0b50585 0x2abe0cb82c2955b 0x6b24fec9fd0599) (w 0x7240f84ab18c52 0x2ad62f78ab38332 0x17d41318a890bdd 0x27f4187831706aa)) (q (w 0x15bc2864ab7853e 0x16d442f87069573 0x1edc35988769577 0x26c42647b78fba) (w 0x290c5318876909b 0x13a42938500957b 0x2fc2b88604957f 0x19c433785ef0cd6)))) (q (q (q (w 0x16442c484030ce6 0x21dc5508698817f 0x153c27c85950b42 0x2fc13581ef09ea) (w 0x248407580f1004a 0x188c2b8866a9583 0x262561c16712ca 0x19cc2f782a70826)) (q (w 0x175c4918506958b 0x2b142014ac78a9a 0x2b0c09c81371226 0x2b162c8858900f6) (w 0x2b02543c4e1150d 0x2b065438a7914c6 0xd84564c4df1079 0x2b0404f842909e6))) (q (q (w 0x161a560ca8714f2 0x2b04565c3e507d6 0x176424b84930936 0x100a560c5cf0aae) (w 0xdbc2184acd8cde 0x1a62568c921159f 0x168c2ca85a10132 0x7bc27a854f09f2)) (q (w 0x4e409b891301da 0x2b14135827d12ca 0x2b4e5438a4314c6 0x29fa56ac9030d49) (w 0x100c21785870b4a 0x268c328866f06de 0x296c5508141027e 0x248453c80bf04d6)))))) (q (q (q (q (q (w 0x2fe078802501d6 0x4fe0a0813f05cd 0x16440f781ed0329 0x4fc302866f0806) (w 0x139c107854b0ae2 0x248453c80bf054a 0x2fe078802501d6 0x16841c285130aed)) (q (w 0x221c13581ed0b2e 0xdbc2c38591085e 0x196c33886510806 0xeec33585e70d22) (w 0x3c40128921017e 0x1dbc5488764817f 0x1c922b8c5b513ce 0xa5c14f82c1037a))) (q (q (w 0x123c5038ad094ff 0x2afc3b94a0794c6 0x1c943b2850d037a 0x16842078a89070a) (w 0x19441b7842b0b2e 0x19ac2f385f70cb6 0x2b5e04f84eb0cda 0x1dcc3b289070ed9)) (q (w 0x299c28881e3062e 0x8f40e3820d049a 0x18344d18605070a 0x12d4215836f0ca2) (w 0x13ac56b8411096e 0xd6c215424d813e 0x29dc12644b786be 0x15fc2c28a070136)))) (q (q (q (w 0x132c5358a010802 0x29e427583031152 0x12dc2a8855d0a9a 0x13c099424d8bae) (w 0x15fe39286e50a23 0x9ac13e814110ed 0x72454482cb059e 0x19b42fb857f0b6a)) (q (w 0x3940fa460d8136 0x181c109813e9403 0x6b450b826b04fa 0x268c2f486370c52) (w 0x29a452f413f8bde 0x1322109c8770bce 0x84a31bc3e507d2 0x12dc5218431091e))) (q (q (w 0x9ac55342138c6e 0x215a52fc9a30c0a 0x21442bf85810396 0x13242f484b5154e) (w 0x29a41fd890b0c0e 0x10ac52f865106de 0x18dc25b860d0822 0x13ac109809f0136)) (q (w 0x1a942da89028397 0x38c53b8a7f0396 0x1544109809b01d2 0x5640af85d90aba) (w 0x13ac18185cf092e 0xaa40e082ba8397 0x4ec09b82e68b03 0x2b0c2a382a5026f))))) (q (q (q (q (w 0x2b2c5218589158a 0x240e03d85908a8f 0x4fc1b74a5f84fa 0x9413e80ed154e) (w 0x29ae2ae85d8827f 0x4dc4b14a898936 0x183427385491346 0x297c24984250b4e)) (q (w 0x173c52c8a890bb2 0x26c53f8ad5013e 0x56410941378606 0x84e31b8a19140e) (w 0x8be161822f069d 0x2b042ec849315a5 0x2a243cc87a30aae 0x2b0405f45498b9e))) (q (q (w 0x124c5658a631512 0x13ca05fc5cf0bb2 0x1aa43d18a871592 0x2d437b49638f2a) (w 0xc6418b8876940f 0x1daa561c02513fa 0x3ac2f580bd1536 0x2a6e3e987b10d5a)) (q (w 0x131c43b826b0b21 0x19a424e4ac582b2 0xc5c3078608893b 0x30c27389fd0b4e) (w 0x3ac54d80c1018e 0x16d43e987b10d5a 0xb3a1dcc3b9053e 0x3c2304c0ed03da)))) (q (q (q (w 0x12642488ac3158a 0x173c2ec829f1432 0x7340fb46698b6a 0xac1cf4a9b84d6) (w 0x56406180ee9587 0x2b261318588958b 0x8be02589cd045d 0x2b5e35887b510ed)) (q (w 0x2b6635b87bd10ed 0x258c56dc1bd0585 0x1e6404d809f0852 0x2b76208842a92c7) (w 0x2b7e37e85110e75 0x2b8638085110e7d 0x24d420884ed0855 0x16d414f89d50bde))) (q (q (w 0x1cec099822f0eea 0x12dc3f386b50dfa 0x8bc09944ed8136 0x1fbc380873f0fcf) (w 0xeec3434ae3926e 0x18fc14145658aca 0x13b63f284ec8d0f 0x1d12572c29f1209)) (q (w 0x2a9a573c2fd0602 0x2a9a574c02504fa 0x1942f4863f0506 0x2d4288463f8c0e) (w 0x2bb605a82c095d7 0x22e2577c1bd0575 0x244c490842f0272 0x2ab437348b986d2))))))))) (q (q (q (q (q (q (q (q (w 0x2bc63bd83090e4e 0x7da579caeb0dcd 0x2ab42a44af5858e 0x124c4b184970dd2) (w 0x176424d83030e52 0xbf43d385cf05fa 0x1ca455686e88a93 0xbf42ab855f0f46)) (q (w 0x2bde3f28abc92c7 0x2be634e86eb10ed 0x2bee49a84e10bdd 0x136c2748aa30fc1) (w 0x6523f0c3eb07ce 0x17bc0cac1c7041a 0x16942d0841309e2 0x71e25b842d0862))) (q (q (w 0xa940ce84e10329 0x12dc0e3809f0bde 0x13c403c81f8832b 0x71e012843101e2) (w 0x15244b182fd0f4d 0x2b4c21484f28a93 0x124c24b8ac109be 0x2b2c2e785d90936)) (q (w 0x297c527854692c7 0x124c24b8341017e 0xedc2e785d90936 0xb9c2da831c8a8f) (w 0xa94273820f0b4e 0x186c2f4864d021a 0x2a8e1db860700ca 0xe7c3f38571026d)))) (q (q (q (w 0x1a743508a790d66 0xd04010801b0d56 0x26c56584970606 0x4de2e785d90852) (w 0x27f2552c26b1549 0x2bf62da8ac18632 0x1b9418785b513f9 0x25442c0835514fe)) (q (w 0x4d428886f10df2 0x29fc57e87248de3 0x2a8c37887390b02 0x2ac2551c3b70682) (w 0x2a9c0fc8ab19346 0x2a8c57ec02504fa 0x27c2128137154a 0xedc4b185470136))) (q (q (w 0x124c18183410562 0x151e56585cf0bb2 0x16c44b1c5a10a25 0xdbc2bb81ed085e) (w 0xe1420185870b22 0x4e4547891301da 0x19440b3805f027a 0x196c31186710d16)) (q (w 0x19ac2f38ad314be 0x124c24b8a63017e 0x2b2c2e785d90936 0x2a3e55784f8817f) (w 0x2a8e52c85b50ec5 0x1ede43b87b70b02 0xa9439c85810c19 0x26c33685f70de2))))) (q (q (q (q (w 0x1bac3f38aa295a7 0xb9a3d7c7af0e56 0x9ac10685890496 0x187c5698877021a) (w 0x19b42fb82a50be6 0x19b42fb8ae91596 0x10a454781370f5e 0x151c05f809b013e)) (q (w 0x124c18183411596 0x2fe2e785d90936 0x1dd409bca511049 0x15c42d3829f0a8f) (w 0x108c1b48a8f826e 0x152a551c4df09e6 0x83c1c285130aea 0x296c44381c909ce))) (q (q (w 0x1a4c1b785470ae2 0x183c49086610cae 0xedc1da834112ca 0x1dd2107c1371486) (w 0xa7c56044e78b6a 0x24822bac3b7076a 0x2952443c9130272 0x151c52ac29f0186)) (q (w 0x2ba618b89fc94b7 0x2bfe1db83b5053e 0x151c48ac29f1229 0x4dc2738a5b041e) (w 0x139e09b84e6841f 0x30404b831d1181 0x191c4d182a70826 0x25e1db81ad0c52)))) (q (q (q (w 0x1f3440289071039 0xd041588096863b 0x1e427381f9154e 0x15c01280ed01e2) (w 0x2a8c107805780b2 0x137c27940979486 0xede04d8ade841f 0x22e45474097812e)) (q (w 0x290c2ca85970b6a 0x18c574464794c6 0x151c57b88b9853e 0x191c547ca6314b6) (w 0x104c52b81f89547 0x3c42f78079054e 0x2a8c02d8025126a 0x298c5218a870c8e))) (q (q (w 0x139e2738a8e8c8f 0x1e455381ad03f1 0x941dd80f10c5a 0x298c32384e700b6) (w 0x2b0443b44e78562 0x139a323c8b9053e 0x126c05f8097076e 0x176418184970926)) (q (w 0x221c1b740978b9e 0x188c3288ad102ce 0x2fe218866b0bce 0x1f841dbc1bd0a0d) (w 0x4fa273c72f0fba 0x139c2f380bf0ca2 0x1694208841306c6 0x175c109842d0862)))))) (q (q (q (q (q (w 0xac42e78a4314c6 0x155c2a8854d0682 0x15c205fc55d0abe 0x2b8c1c48a511586) (w 0x299a09fc5b30b62 0xa943db85a704d6 0x1ebc49a85ef15a6 0x6b40fa42138136)) (q (w 0x6c000c01f0002 0x72e0e5824c910f 0x16d404d86f1156d 0x4cc3b8804500fe) (w 0x1be43ef86b30fce 0x155c31b81cb0e72 0x26c2af87af013e 0x1a9430640458b9e))) (q (q (w 0x16642da8ae314a2 0x4109407f8136 0xac4213836f0056 0x179c32883bb0c5a) (w 0x27c04d87af00fe 0x92c201858e8003 0x83407782e70056 0x59c08680cf04d6)) (q (w 0x2b4c2f786470f6e 0x188c30a89350682 0x17cc30f866b0ce2 0x221c04d87af00fe) (w 0x42f2842b0b4a 0x27c15883bb0c5a 0x141a000c09b0f5e 0x1c943b981bd09d2)))) (q (q (q (w 0x16c45718a510ee2 0x293c50b407f8b6a 0x18a432881ad06de 0xb9a067c2b11346) (w 0x194418786050212 0x98c135836f06aa 0x63c0fa81f10056 0xa942d381910326)) (q (w 0x29fc56a40cf819e 0x1a7435086b30fce 0xd8c03f80cf0d56 0x27c00084110856) (w 0x2bf2000c09b0f5e 0x22ac570407f80aa 0x4cc131804b06aa 0xf8c3778a730e5e))) (q (q (w 0x175c022807f0002 0x2fc04d809f0f5e 0x15442ab855f0aba 0x62a682b10b9e) (w 0x26a421185710d31 0x298c001819d1256 0x17bc01289968007 0x4dc0018aa30a8e)) (q (w 0x1f945318a43126a 0x154c2e784970926 0x2af2001c0970ac2 0x290c49a819514b6) (w 0x10442cb81c714c6 0x18c57b4045885a 0x71c208804500c2 0x15842a98003085a))))) (q (q (q (q (w 0x59c53c4003812e 0x27542f7805500ba 0x24d432d8623027e 0x1ebc04f83410cd6) (w 0x124c21487e50136 0x15842a985cf092e 0x90c0f840458ac6 0x11427640558492)) (q (w 0x154c2b08003013e 0xe04b85cf0ac6 0xa9c022c4130b4d 0x2fe2eb809680bb) (w 0xdba067c0b50dc9 0x18fc307802b0cae 0x15fa084c57515fe 0x290c084413f819e))) (q (q (w 0x159409b813f00ae 0x104c1b183cd09ce 0x10c418185970822 0x290c53180bf085a) (w 0x25c2a683410b9e 0xc0c56f40038006 0x25c00080030136 0xbf43ce40018a92)) (q (w 0x26c28840038002 0x131c1dc87fc80af 0x230204bca190b22 0x182c20c861f021a) (w 0x304063830f0bea 0x98c30483550186 0x28643348aa5012e 0x1f4c3d886ad0922)))) (q (q (q (w 0x1dac14f85b50bb2 0x173c1818733148e 0x297c07840978faa 0xc3c4fe40bf804a) (w 0x2fc513826306aa 0x1f4c3d880970fe6 0x291c3b585b5053e 0x15c3ea83030e66)) (q (w 0x15e18187330de6 0x1f4c3d88a4913f9 0x30403f4097853e 0xac404b802501da) (w 0x1dac2da85570f62 0x1f542af8733148e 0x4409986f280ff 0x26c16085ab0a0e))) (q (q (w 0x1fd439981bd00fe 0x15c2a685570abe 0x600080030ff2 0x1ae2001c2fd0d89) (w 0x15e18186bd15d6 0x1fe09c81430995 0x1d72000c00100ad 0xd4c1ac828f1156)) (q (w 0xc043a683030e46 0x1e2a000c00115ce 0x1e2202bc55715e2 0xfcc2ec849709aa) (w 0x1dec13d80978b22 0x17da05fc0010f0a 0x2b6c336878b150e 0x10ac04d809f078e))))))) (q (q (q (q (q (q (w 0x17542e585cd085a 0x15c2c880bf0b3a 0x1e043be86a704f6 0xc2439386c30f0a) (w 0x43c780010ef6 0x2fe543883e80af 0x25e2af8273012d 0x1e3a084c4df1479)) (q (w 0x1e145798727012e 0x2ad41e38934812f 0x1c9c3c782730b22 0x27c528875f15e6) (w 0x174c216842b0f26 0x16742ea85cb0b9a 0x1df43538057012e 0x436187850f02))) (q (q (w 0x25e209842e80af 0x1e4a086c28f10a9 0x1e3c3668789132a 0x1c9c0428263051e) (w 0xc1c3bd87830616 0x43c280570e86 0x15e3ed8ad68003 0x4de18c83170be9)) (q (w 0x4fe3a4852b0ead 0xaa451980130579 0x6462ab822882cf 0x22a20c9c5430b4d) (w 0xafa0cac40102be 0x70416141c78552 0x83604d89688397 0x84e27985a10855)))) (q (q (q (w 0x117c2df424d86d2 0x97e12f81e2854b 0x28f2153c5210a3a 0x6ec55542e78ac6) (w 0x1d0c39386e70773 0x7da1f1c3070612 0x166c2794419839e 0x6462ab819106d2)) (q (w 0xb0c2d580150a0d 0x17f2213caef037a 0x17a2263c36d0ca6 0x2402273c2a10546) (w 0x20f2276c1a304e6 0x4222a1c415082e 0x78447441098aaa 0x151e4e682d505ae))) (q (q (w 0x10d22a4c49f09a5 0x52406c4555802a 0x15c60d284f68acb 0x6942b885a3056d) (w 0x15d615688a68ae3 0x21822bfc1af11ed 0x95c10b45d388b2 0x17a432d83848c13)) (q (w 0x1dec0b38ae68c1b 0xf8e17e83e28c8f 0x19a618382fd0e85 0x17c40a086190199) (w 0x10d22f8c2cf0596 0x13a429046198b5a 0x1ace3c183c28d57 0x2582366c5330b81))))) (q (q (q (q (w 0x11ac2e146f1905a 0x103c21088328e9b 0x15c605185708f5f 0x15ea3dbc26f13d5) (w 0x1f562ef85db04c2 0x244a2b8c3690ae1 0x217c3c947df818e 0x20fe14883588fcf)) (q (w 0xcb42bd485582f6 0xe72443c5df0bb6 0x14ea453c3fb0706 0x2bc161453b8a16) (w 0x22e623789489153 0x1702460c55b0b11 0x165c4fe48e98a5a 0x1004504492b8b4a))) (q (q (w 0x10dc0058100932b 0x168428641018162 0x275620d84329353 0x1e2a4f5c40f0885) (w 0xaea504c743034a 0xfec2664a27835e 0x293e4a883509493 0x295e528832b02d6)) (q (w 0x17623f3c7e70ef5 0xe0c1d04a5b8b36 0x172623185c894bf 0x155c39384270f15) (w 0x113a213c54d0abe 0x25a2227c1b1009e 0x299e2078a638146 0x152a53cc3630871)))) (q (q (q (w 0xf8c3f342118422 0x29fe52d84f28fcf 0x13ac21084971065 0x273452748338726) (w 0x1eba527c17b02d6 0x12d443b47af892e 0xa42648a8f8972 0xe0c1fd890b0ae6)) (q (w 0x144c28a84e30f1e 0x16ec353877d0f02 0xe0c3f3875f039e 0x125c21583650f12) (w 0x1e242398785081e 0xe72551c5c308f2 0x13a41534ab786d2 0x103c4194abd8a4a))) (q (q (w 0x11e423987890f0a 0x1e3455e85c30f16 0x1f9c21e838d1546 0x1e1a551c1e90726) (w 0x2a8e3618aa3124a 0x1e1c3c487af0f09 0x1b34233847908e6 0x2a8c38483930b86)) (q (w 0x251c3bf47af8d86 0x3ba3d7c6c30f5e 0x27c2f44aa395ea 0x26d2568c0ed1583) (w 0x67441e4ad38706 0x16942234ad78aa6 0x177a56fc2cf15b7 0x36622880d902a2)))))) (q (q (q (q (q (w 0x16e4063838315bd 0x28c213874295c3 0x166c3d789690bb2 0x1e143c484970b42) (w 0x2b843c3845908be 0x1f9c3af87af039e 0xaf2213c77f0b86 0xa5c14c8743016a)) (q (w 0x2aaa571c7e70ebe 0x6543784ae98382 0x1d0c50e819b059e 0x1e2c3738ae315d2) (w 0x117c3c287890322 0x1e0421385c308b2 0x2b843c385b90efa 0x1d7c3d781cf0efe))) (q (q (w 0x10b2213c78f0fce 0x1d0c16782971096 0x103c24b80c714ce 0x118c3c487850f0e) (w 0x109c2e1847508de 0x1f9c3af85b9039e 0x14ac23e44278f5e 0x38421085c10b86)) (q (w 0x1ebc21e84270f1a 0xac42580ec95c7 0x1e343d788b90efe 0xa643a18297084e) (w 0x2b8c3c287e70ebe 0x1f9c3af87af018e 0xda4425842e95c7 0x1dfc3c5846b0f0a)))) (q (q (q (w 0x2b8c526886f0b86 0x169414b84270f1a 0x1f9c3af82990e86 0x1dfc41987849097) (w 0x21bc50788790f16 0x212c3c389590f12 0x20ce213878d0b4a 0x14943c781910f15)) (q (w 0x1e142e084270f1a 0x283c3bf85c308b2 0x109c3c689590f12 0x123453c484b8f0e) (w 0x7340e48844941f 0x29e60af80ee949b 0x2b8e063802b01dd 0xfec2c8896b12a9))) (q (q (w 0x1e2c2ab8ae302b2 0x1e3c295877f0a4a 0x212c2e084270f1a 0x1a9c3f3875f1066) (w 0x2592571c7af0f02 0x2bc616780ef039a 0xe8c1b4874d0f09 0x14ac3bf87af0056)) (q (w 0x1e342e085250f16 0x2bce5718789084e 0x31c077813b12a9 0x2bcc1ff8af115eb) (w 0x20cc1f186a70f02 0x1f9c3af80c70b76 0x14ac3bf802b0f1e 0x212c213878d0b82))))) (q (q (q (q (w 0x3ba213cae30f5e 0x15744e947af82b2 0x55407747e784fe 0x212e0da82c29067) (w 0x215437349d38136 0x1e0c1a887931156 0x26f2571c4270e12 0x2b8c3c98af18522)) (q (w 0x109e21387090f06 0x109e21383e30ef5 0x1c19681e70401 0xa2c0d782c306a2) (w 0x168c287478391d2 0x110a571c905039e 0x1cc266496392c6 0x1dc2c84af380ee))) (q (q (w 0xa644fc4af780ea 0x1b9c0db8aaa95fb 0x237257fc30b0e86 0x97e274890704be) (w 0x2c060bd816b00dd 0x812581c1a509f1 0xcb42ee4b05838a 0x19441b64b078af2)) (q (w 0x12d41ca4b099346 0x2c2e06882da872b 0xa4414489cd00de 0x2bee26f8afa961b) (w 0x13ca587c5a309e9 0xada588c42f0b42 0xa760d2829d013a 0x1762589c32b06a1)))) (q (q (q (w 0xfc42ed496792ce 0x23ce0a388f2962b 0x81e1018087040d 0x2c5e07f80070205) (w 0x2c6605684710875 0x237a58dc14d01b5 0xc7c1a84b1d8aae 0x2c8642f8700963f)) (q (w 0x212a337c66f0809 0x23dc1f14b23816a 0xc041818722964b 0x2dc2d48438964f) (w 0x6c41054b2991da 0x822595c28d006a 0x2ca2596c2030012 0x177a4bdc37f12f6))) (q (q (w 0x11c0954b29938a 0xd441968b00965f 0x2d437c4b3186b2 0x2cd618386c49667) (w 0xd9c41e4b378d7e 0xff61fe83a29673 0x2c0259dc4dd12a5 0x2cf61a883530512)) (q (w 0x112a496c1a71259 0xcc416a4b3f8b5a 0x28c25a0c2ad03b6 0x14a43554a3189d2) (w 0x2cf442a89cc8d57 0x114c1d3844c939b 0xbbe0d882ee9687 0x2d1618f82ad05a9)))))))) (q (q (q (q (q (q (q (w 0x111a5a3c1df0d55 0x47408a49a99352 0x8ac179808f07c2 0x12400b80090446) (w 0x2b860e78ae0822b 0xafa5a4c375086d 0x137451542bf836a 0x2d3613d81f09697)) (q (w 0x198433683851571 0x2ae620884130bee 0x1e425a7c7ef0785 0x1fac1e14791884e) (w 0x1cc639883c28fd7 0x2142036c06700d9 0xf8c32348518042 0xbbe14682ee8c8f))) (q (q (w 0x2bfa12fc52704bd 0x11944704aff8606 0x2be63778af891c3 0x150a56cc7ed15b1) (w 0xd6c584454386be 0x26a62db89a89613 0x24aa571c5b915c5 0x7c526492b86be)) (q (w 0x20ae2dd882a949b 0x2652547c3e9151d 0xd6c59c499587ca 0x236600888d89673) (w 0xe524decb151379 0xfac5414395882a 0x1a661ad86989507 0x236258ac0271305)))) (q (q (q (w 0x9453c48d986f6 0x2d46034857a94f3 0x122a27fc5a909fd 0x44c098448b8226) (w 0x16e40e782ce96a7 0x28f25abc29916ab 0x66c2f74b5989ba 0x94c04389ce96b7)) (q (w 0x4ca043c35906a6 0xbca4e7c17b008e 0x8541194b5d8226 0x12ac2518a3896bf) (w 0x2d8e1b48b1096c3 0xb0a5b2c37f0d1d 0x45c0954b67819e 0x102a5b4c34d065e))) (q (q (w 0x102e2ee835302d6 0xd345b481290265 0x1da43bc8b310816 0x2d9c00782ab0572) (w 0xae619082f48253 0xaf21a6c32505e1 0x2aba094c129019e 0x259c27a840b8136)) (q (w 0x2d9e24b876994b6 0xada5b4c09f1429 0xaac15e4b6b961e 0x260e014898296db) (w 0x2dbe233847b0719 0x2dc61bb80b7086d 0x13e25b9c3070eb9 0xc1c3ac4b758aae))))) (q (q (q (q (w 0x2de6183870496ef 0x4862198121086d 0x1c145bdc3070e15 0x2dfe18386be96fb) (w 0xa644aa4b8182c2 0x2e1618387a09707 0x1c125c0cb810695 0x1d4a5c3c75904f6)) (q (w 0x2dcc3d54b89860e 0x20642ab88229717 0x1c742578758971b 0x2e3e1838760895f) (w 0x100a566c5e71599 0xb2a5c8c5e90ce2 0x20425c9c5a30b2a 0x1e725cac753010a))) (q (q (w 0x26c4b34b9781a6 0xb442cc82c89733 0xb2407381f68593 0x2e6e05582c285a3) (w 0x161a5cec14101d5 0xc8c59e4b9f87f6 0x176c3f7432390aa 0x16a422943f187e2)) (q (w 0xa8c06082ce8fdf 0x2e8604882ce967b 0x29da5d1c1a503e9 0x6bc1614ba58172) (w 0x6c4006823a974f 0x2eae0d885409753 0x183a5d6c1cf0591 0x6f44c64baf82c6)))) (q (q (q (w 0x2ece155894a9763 0x24d25dac5ff005d 0x6945b54bb796b6 0x2eee0bb834e9773) (w 0x110a5deca4d059d 0x18b40d44bbf8706 0x155c4994005800a 0x2f0614580848c5b)) (q (w 0x19825e1c1b51151 0x1dc2c74bc58bee 0x2476156891c978f 0x21825e4c3691231) (w 0x13325e5c38b08ae 0x3ba5e6c4cb0792 0xdd421d41ed83da 0x1f342b887f8979f))) (q (q (w 0x15c44004bd1902e 0x28725e9c7c50fe2 0x122a50ec1a50b32 0x284a5eac4a1083e) (w 0x155c27a45998b32 0x2f5e0d285951427 0x18fa414c4571051 0x18fe53c80ef02b2)) (q (w 0x1c543878bc90e35 0x13a4486471b8b2e 0x15562aa84329793 0x10ea5e4c5291791) (w 0xfc41e14bd986c6 0x2f6e18386e88787 0x2f760df837d0a11 0x2f7e05b837b0875)))))) (q (q (q (q (q (w 0x1ca25eec56717b9 0x2f8e1838be18616 0x14c11983df12e9 0x1dc450e876a87bf) (w 0x122408b49758e0e 0x1e4208bc12b0266 0x1e7a5f2c3011116 0x1bea5f3c7610b76)) (q (w 0x1e925f4c6e50b72 0x2f9a5f5c7610b72 0x125c4184be7860e 0xfc441b48318b2e) (w 0x1be1f8806e906f 0x213a093c3f1024d 0xfc4452484f87e2 0x22ae1f888aa914b))) (q (q (w 0x271245fc3f1117d 0xfc44e449c587e2 0x1a5e1f886969393 0x25424e8c3f113a1) (w 0xfc4523495187e2 0x8be1f8822e948f 0x22b22a3c3f10a8d 0xfc458048ad87e2)) (q (w 0x295e1f88a569603 0x293a578c3f115e1 0xfc44e64a4f87e2 0x25ee1f8897a939b) (w 0x2c32594c3f11651 0xfc44794b0d87e2 0x2cc61f88b3091e7 0x21a446c3f11119)))) (q (q (q (w 0xfc4191408787e2 0xfc620d88288647 0x20a62678483097d 0x272e4e589f30e05) (w 0x200a3b6c5b70ed9 0x1db24f9c7730b76 0x16ec400476d8b72 0x16ec3e24bed8ee2)) (q (w 0x123421d4bef8eca 0x1e7c2db87a497e3 0x1db63b689f297e7 0x1fde3fb85b70fe1) (w 0xcd416b8b1b05e5 0x2fd62db880893e7 0x79458d851711dd 0x231447282f305aa))) (q (q (w 0x1e7439482ad066a 0x145e183830b0c8e 0x2fc2472cbf51041 0x2fc604d88ef86c6) (w 0x17725fbc14101dd 0xcd416a851b8a36 0x2fe617c8791055a 0x176c5fdc56d146d)) (q (w 0x20325ffc27b17fb 0x2fd2600c80b1266 0x300e409882108be 0xc2c3c881270e59) (w 0x26fc04481890602 0x2fbc1958a5106a2 0x170c2de80e108b2 0x6263e883070f2e))))) (q (q (q (q (w 0x206a602c1a509e9 0x14b4390882517ae 0x145a603c86f0b82 0x2f9a28bc5c110be) (w 0xc043c885171116 0x116421080e1180e 0x16f42e0852d0b86 0x206c2b887fc8a2f)) (q (w 0x30143fa4c098e42 0x298c3fa85570b2a 0x145c38d859717a2 0x1704295886f0a5a) (w 0x170c237818897a3 0x165c4f687f68313 0x1ff423189ed892e 0x30165e885c30fa2))) (q (q (w 0x1d943768a570e59 0x1e5c3e585b90616 0x118c4f687f694af 0xc1c2e18c0514ae) (w 0x626260818917a2 0x1de43fbca4f148d 0x20844c085b90e02 0x2f945f949ed8f56)) (q (w 0x177412d81e4949f 0xab419a88c705aa 0xd42323cbeb0c8e 0xc043c88325145e) (w 0xc1c4f686470b7a 0x1e7431687a48c8f 0x2fa2316c7a70f46 0x217c18087910646)))) (q (q (q (w 0x293c43c86cd0c5a 0x6244f686470b7a 0x30220c4cbd1060e 0x18b640987d10e9a) (w 0x191e4078bd71015 0x1d363ce8a1d0f45 0x16ec3a6885f12e9 0xc1c28b871b17a6)) (q (w 0x14b4437852b0c5a 0x1fca28bc1890b82 0x1c6440587c70ae2 0x14ac28b895910f2) (w 0x6242e0852d10de 0x18b642f876c8a2f 0x145c601830717e6 0x1dba38dc5c30312))) (q (q (w 0x20342dc874d90be 0x300c38d89590f42 0x170c18381890a2e 0x1fc42dd876a8313) (w 0x1c6e50e87fc8a2f 0x1ba4f6c4091651 0x115c2254a1d96a2 0x293e17c8708945f)) (q (w 0x295e25184ab0fd5 0x624594c3070f51 0x2f4615685ae96a3 0x2f4e20d845716e1) (w 0x2f44573cae70ef5 0x1e7c3b084e90836 0x16c415883070f4a 0x2fa65a885b50b66))))))) (q (q (q (q (q (q (w 0x13d45f5c5570f4d 0x2fa418387a3034a 0x1e725bdcb7b0b2a 0x2fa62cb830714c6) (w 0x16644054b7b96f6 0x2dee5bd8b849807 0xe7a602c5b31009 0x26c37484a717b2)) (q (w 0x2f43cb802b1226 0x218422683810716 0x16c43d2841b08aa 0x13425ecc5b30f3e) (w 0x16d43b0845d13da 0x1e7406985b30f3e 0xab445a49ed97b2 0x2f4180877b116b))) (q (q (w 0x1e5c2da87611226 0x2f643ce80a313da 0x2d445bd8979060e 0x177c19a8a4e93db) (w 0x25e42da87070e16 0x231a4f6cb5113da 0x1e4439e822b8456 0x149c180830b1196)) (q (w 0x13d2527c4e911e2 0x234e40c88d3171a 0x209c1588595149e 0x1ddc2db881f0312) (w 0x293e0c488070b76 0x1fac5bdc4ab17bd 0xc0437f8791119e 0x11fc40385bb0eee)))) (q (q (q (w 0x27b452780e10312 0x10dc05b86fe949f 0xac42ca88d306ea 0x1fec20d84570312) (w 0x295c4c84bd98312 0x38437f837f016e 0x6243fd8a4f17b2 0x26442ca88d29323)) (q (w 0x25a2469c1890562 0x293e05189918b2e 0x234e0c4881111a6 0x2f662d782ad13c9) (w 0x24dc5eb881b09d2 0x16cc404841b123e 0xb725efc82511a6 0x56442842dd855a))) (q (q (w 0x1762604ca191242 0x302e1b8848d079a 0x194c604809b0872 0xe8c1c483630cb6) (w 0x164c1fd8a6913f6 0x303601585b30b62 0x1dca5efcbdf0ff9 0x8ac39a4c0f90be)) (q (w 0xc0418588cb0f0e 0x2f4c478852713ce 0x27ea115c4e90b66 0x2f42534ca691812) (w 0x29a43e2877f0836 0x194c6054a698602 0xe241b1865b0876 0xac1fd89fb0746))))) (q (q (q (q (w 0x3842c987c508fe 0x30345e887c08b27 0x29a404d85930836 0x13ac2d985b10312) (w 0x1d9420d8c0c8b27 0x13a4115859313ce 0x234c2758bdf0b6a 0xc0447e878c8457)) (q (w 0x1f2c1ba84570242 0x1dcc401841b181a 0x16cc2d889ed0456 0x48646984eb0b6a) (w 0x16bc3ba82ad0ccd 0x16cc27488050836 0x48440e88d30b6a 0x2662090c8d30b62))) (q (q (w 0x1dbc274841b17a2 0x16c4090880d0ffe 0x48646985b50b66 0x106c2748bd11405) (w 0x16c437a86fb0dca 0x234c09085b50b66 0x16cc5e588008243 0x1f22115c8d317ae)) (q (w 0x200420d822b181a 0x234c09085b317ae 0x1e3c16e863e8457 0x7d418081c5047e) (w 0x1664015809d03f2 0x1f943dc87cd0616 0xcac40b84af0d6a 0x1dd44f683410562)))) (q (q (q (w 0x16d41158c051796 0x8ae469812117be 0x8ac40a8bd71039 0x191c09088d30b62) (w 0x16d454b41218242 0x2f7c469812113da 0x165c4b488128243 0x293c090422b8146)) (q (w 0x43c4a88b9485bb 0xc2c47e8737095f 0x23742bc8b010002 0x1ffc3b784e90a4e) (w 0x38415882dd101a 0x16d42d985b10312 0x8ac1a080d30842 0x8ae4f688d30242))) (q (q (w 0x248447e8155095d 0xc0418587890e6e 0xac44c8876f0f8e 0x28c2da83410312) (w 0x27b446981210456 0x28c16e8c028457 0x1bda115c22b0242 0x165c090822b14c6)) (q (w 0x8ae42f89e68243 0xb762dd885f0eed 0x13a449b841b17b1 0x209c2d98809123e) (w 0xa3c09344af8312 0xc044c083550f26 0x4844f6893702fe 0x22c9c189104e)))))) (q (q (q (q (w 0x1c040bf8593063e 0x38425787fd01a6 0x24dc09089ed0682 0xf0a257c189104e) (w 0x15262a48593894a 0x177c196884f09a6 0xc043c8463f88aa 0x12ba333c3250c8f)) (q (w 0x1daa3c6c9ed17ca 0x177c19589e70c7e 0x12ba3e0c5b50c7f 0x213c00047c58bbe) (w 0x10843e28325065a 0x48425780e10f82 0x18fa3e0c78d13da 0x12bc1a087c101a6))) (q (q (w 0x1e342da89ed0242 0xf440bf84d8895f 0x166404d843b0e02 0x16cc4048455169e) (w 0xe822ccc189104e 0x1f4401584d107e6 0x166447583810716 0x16cc404891f08aa)) (q (w 0x206a2ccc189104e 0x1c0231fc4af0e36 0x206c31f8599094e 0x1666257812113da) (w 0x15c43fd463f8bbe 0x134c54884550f9e 0x1ddc42785bb100e 0x25d238dc1891032)))) (q (q (q (w 0x279c42784d308aa 0xcac196871b0b6a 0x4842cc84af0c7e 0x127c2c944af93da) (w 0x34c2ef832b0ed6 0x16642578be50b6a 0x4864f683410242 0x1c7c3908abb13d9)) (q (w 0x273a090c1890242 0x1c02257c0b70956 0x24dc0908979139a 0x23b22c9c189104e) (w 0x178a2ccc52909d2 0xc042c3877b0ada 0x1d843d3855707f6 0x16643d187a10b6a))) (q (q (w 0x1e943cf8bcb0f2e 0x2d442d885b3060e 0x201a31fc5930242 0x164c115818905ba) (w 0x295c099422b8c7e 0x13c11982151602 0x1cf414580b70362 0xc0418586ff0f22)) (q (w 0xb7631f81890242 0x13d238dc1df1659 0x5542ab80eb056a 0xc041a7878f0f16) (w 0x35c5e4888d0b2a 0xcac16d8b45017a 0x6bc12103be 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216952384430357291049),(1,105563317297176),(2,163423802844818829280737902598),(22,1188972293469110281),(23,1188989885655154697),(24,1188989886728896521),(34,4501537032622934736915),(42,61026049794084),(43,554629177676250378731163729936),(46,4501537032622934810643),(50,14942214005766452543494),(54,102816283893919),(55,11678236816),(63,53332488216599),(66,53199119357135653729468469),(67,106113610735753),(75,46733807747091),(95,147019596829535791219935556793256380612614),(102,10256777031044749778962),(103,100067706052662),(105,995362043807137845),(107,631419243434595932069882667033),(108,9408812373322172383384),(128,972894631594500246),(132,58830650449961),(134,8707732492637753811089),(138,296760788041313190440128925168626721603729),(139,6862909458232288379020),(143,436895896656183316),(144,92366963122201),(145,990887036516016281),(146,7969898756287098986644),(147,842273747243344016),(148,869294795788623926),(155,119686534117683002794442758),(159,9187527986383426224180),(179,1499317),(184,88521357598816),(196,136897184047129),(198,10773348929249107869733),(200,508962289740324937),(201,4501537039771236974642),(202,508960089911271441),(213,148380726074083323129025679046132698857478),(227,100617461989524),(229,15369412756),(235,10847144907794660253730),(236,10847144912193109418018),(246,1807965588250882678806),(259,1044928033423917201),(262,81920126525522),(263,59380809375812),(264,49516217569339215357416406451875053602),(265,486444291267928132),(276,67077457846357),(277,8265105232448111157273),(279,477900170198904720785665065101),(294,486444291267928137),(303,8523427204579471048872),(329,797232803100295327),(334,454892702174224403),(338,136904768757975),(339,8560329705973257519272),(348,869297544165146778),(351,99517749076116),(356,34088551759894),(360,18740379562070184911183897),(361,6899906540167461388438),(366,8265100677721193095193),(371,55531914240041),(375,95119098560657),(398,8449356444876615106632),(401,106115422822557),(415,864796144299327633),(422,1148524020402372778),(438,1459212463857270853),(439,1459221259950293061),(440,1459221260487196741),(450,179226167279687),(451,179227241021511),(452,179227241136199),(454,14362935495),(455,15436677319),(456,15436792007),(458,35666890761363059643064389),(475,8707894651363544965293),(476,12148121757),(477,14942340130748496445506),(478,140203706032315),(480,106115691405456),(481,1786060),(482,8707908163811694452905),(495,7563957798874498990237),(497,1523777),(502,114912656949392),(503,128107467563177),(504,1031445275377049801),(510,436889300592893960),(513,12396644407632368042000),(514,12396716465226405969936),(517,12147007509),(524,463901001410486280),(531,16711630906),(551,6862981524623493243037),(581,990912328639144093),(583,53332421550100),(590,262472305979671137239970709570),(599,959379433525059729),(600,1040450275608436886),(601,9408884439714182324393),(603,6174711875),(605,1576312652513886238),(606,1576312652513853470),(607,1576312102422495262),(611,1193500085842411589),(627,1769950941131726854),(630,4169428086949006385193),(639,1062977070777917636),(641,8707903660212067082409),(648,990887036516016276),(651,963886880704618580),(653,1148546013587816615),(669,1049464070926041191),(672,1062946280693858461),(673,32039744327098153717481478),(675,8523265057399155925136),(676,1013431426690490528),(679,62129588445220),(682,120960776315090),(684,973055026759360682935169073188),(690,100066363900055),(696,3726625148993387438105),(698,106115422937238),(699,1648378493627318318),(701,16040902830),(702,17047609518),(703,102816485318825),(704,15369429173),(713,139645963116569),(716,127008962683049),(740,136903627710633),(745,136903627808966),(753,140203705983159),(754,50583374045252),(755,14352044320389790793794),(756,1769950939722170374),(757,164709626901478246635922850823946759208966),(758,414377898519330841),(759,1787965338231652358),(760,19607857388478132929523073890685960198),(761,14794766178158820032578),(762,14610172612439680614406),(763,1842008533760098310),(764,17114316911),(767,3252489),(768,3318025),(769,3350793),(770,14351918195407746891782),(771,14462598659850004201478),(772,11544125607),(773,14794640053176776130566),(774,25994561772653001140486150),(775,15089787958356128956422),(777,3350805),(779,3252503),(780,990910679572963476),(781,3219739),(784,193137990638882247014325813254),(787,3350817),(789,3252517),(790,1148544363179548791),(792,3252519),(793,3350823),(794,3219755),(795,6510313551),(799,8265100717303611695129),(800,3219773),(802,3350845),(803,12483231797),(807,423386199433338905),(809,3219781),(810,8154447264016510460052),(812,3187055),(814,3252551),(815,3285319),(817,106115154411564),(818,8412471985915394564120),(819,1148524020670332981),(820,12483723329),(821,14499618272979467206722),(822,15053020595190753755202),(823,14315177848892199338000),(827,119860459208768),(828,119860996178004),(829,53198971810228306418278551),(833,531458844581601302),(834,680108418610380838),(835,122105640140007374858846224),(836,1026913084486623269),(839,990909029164671124),(842,64382015229984645896634504),(843,7121285482900595490973),(844,1360506088001651258648640794274103314287312902),(853,1040457421292904614),(857,119860459159610),(870,16711983273),(888,18777434771310937015454894845019217936),(905,18777313062000150696963521275142242310),(909,1044962119425327273),(920,119860459044908),(934,1148541063234584630),(948,815210912960708693),(950,126458199982199),(961,77078208348276113032978601),(968,12483231802),(973,7674638261117061832844),(983,436866207963070472),(987,3800484178484351311913),(1002,2089190),(1004,67077793423452),(1007,3210062261837581459476),(1008,125909316083791),(1009,106115691372656),(1011,2292182183344911901483935348277254),(1013,136354073247864),(1015,124808999780502),(1019,106115154419869),(1044,105784588312519601408966686),(1045,423386197889835030),(1046,508963389318815791),(1047,391858252256043033),(1048,535983887504547913),(1049,88512363937800),(1050,1013416031782568093),(1051,123706736386205),(1052,71333670855769177309012108),(1053,1582186420220897410657437207363590),(1054,262470492037476332791580999686),(1055,106114214789265),(1056,99517749035029),(1057,680108419080183858),(1058,193138595101796557928137883654),(1059,16711852185),(1060,12953288757),(1061,12148088980),(1062,108311895253074),(1064,3763523139640452431888),(1065,117110136406169),(1066,106114214764689),(1067,495452587550883862),(1068,959366238378950813),(1069,23576710020819458187198473),(1070,1044931881915711525),(1071,17114341559),(1072,118761685950662),(1073,837765198806908986),(1074,4353927053985890885673),(1075,118761685950614),(1076,1071983720276500646),(1077,104465887043734),(1078,136904768659609),(1079,16711999717),(1080,2089023),(1081,963870937517965464),(1082,12953542812),(1083,2150158270771006118235229424582662),(1084,16711868629),(1085,1044961020786139300),(1086,136904701681880),(1087,136904768561305),(1088,8412530542063915925548),(1089,69218419556783805007446152),(1090,797230050293841964),(1091,17114644673),(1092,990912329042010260),(1093,17114341563),(1094,106114751733918),(1095,869295345141858454),(1096,869295345141883030),(1097,531458844581601318),(1098,140203706032311),(1099,30240126828564),(1100,123709890707514),(1101,8523368657784919367830),(1102,123156845822017),(1103,8560329682331811217544),(1104,8560329707622390669481),(1105,31133492715770148257153030),(1106,7010587004609315938448),(1107,4169428084752130842692),(1108,12148048025),(1109,140200686117008),(1110,140200685969568),(1111,102266124640309),(1112,106115691372688),(1113,1022438076189417620),(1114,140200283398294),(1115,106115624198313),(1116,136904701550793),(1117,102816619421846),(1118,574474001664461016664517189785),(1119,140200551866512),(1120,508967237810782253),(1121,16711753897),(1122,102816619552941),(1123,140200283398314),(1124,1040449725517078678),(1125,8707908163813708046537),(1126,842273747578904733),(1127,986394433817075869),(1128,725165861937872960),(1130,531476438915391510),(1131,35738288791561),(1132,117111210246317),(1133,508966138030718993),(1134,8781695141208057897161),(1135,59380540940324),(1136,8523364151435908800665),(1137,1148524020133920928),(1138,139653413519479),(1139,972894631594852505),(1140,16711999657),(1141,120411020517574),(1142,1044961022799683753),(1143,972894627433259077),(1144,1040457422299799716),(1145,97318457319579),(1146,193137991266184144307630505990),(1147,12550840484),(1148,869299193029795985),(1149,12751929368),(1150,106115422937242),(1151,463901000940683272),(1152,463901001410486308),(1153,508966134742261777),(1154,463904850171019305),(1155,1040457422434017446),(1156,968374537145335961),(1157,508960089106333704),(1158,1044961022799323302),(1159,67627213692964),(1160,1044961022799585444),(1161,328785314464317460),(1162,531457195314110505),(1163,8707786537483153735837),(1164,382851052867067929),(1165,8707903660214080315556),(1166,968378386040152217),(1167,139653412757623),(1168,328785314934104084),(1169,108308070047764),(1170,16711868569),(1171,454914145604149268),(1172,454911396825079828),(1173,25088088728332470283608080),(1174,508963389520125997),(1175,436884899660742676),(1176,486444290798067748),(1177,486445391383535689),(1178,14610298737421724516418),(1179,139650191532151),(1180,508960090381426720),(1181,508960089106317320),(1182,1031423832416952468),(1183,125906229543081),(1184,50583374045204),(1185,1040435979809603753),(1186,1947311891813782304172406491709446),(1187,16711753881),(1188,136904701575369),(1189,117110136520861),(1190,117110136520857),(1191,534840575527900425226289602610),(1192,106114751766686),(1193,4353895526038982172710),(1194,391847256133091353),(1195,91812442480648),(1196,16711950551),(1197,94565315731500),(1198,414377898519330836),(1199,1031448570488528965),(1200,193138595433891996649931333648),(1201,4353895523839958892582),(1202,237708063957665923211175526406),(1203,59379802611732),(1204,53332018872340),(1205,279798025256529416402686427142),(1206,486442092244672532),(1207,531485236082286630),(1208,454910297112125460),(1209,59380138156052),(1211,7969952814327443783828),(1212,17047224373),(1213,1044961021926908061),(1214,17047175233),(1215,139652809531549),(1216,17047060533),(1217,436889300727308305),(1218,531454996156563478),(1219,16711852233),(1220,16711950537),(1221,454892702644117512),(1222,102816485245076),(1223,1040435979809530006),(1225,486444291267665941),(1226,2292174757820739162940200003551238),(1227,247711724743057416),(1229,391843405828882440),(1230,7084369427269700231191),(1231,16040427691),(1232,3252549),(1233,1751936541212688390),(1234,8117346601489669456017),(1235,531478088451285062),(1236,495452589698629654),(1237,118761685925911),(1238,17114292407),(1239,105560431657005),(1240,508966138030923824),(1241,15301713965),(1242,531472590490353686),(1243,67626139820100),(1244,102265856106536),(1245,62870636635070971071570060),(1246,17114341520),(1247,17114259615),(1248,7969961814378463568008),(1249,869299193298362528),(1250,140200551833744),(1251,972895729294295190),(1252,7121285486199130292377),(1253,1026915284315185189),(1256,97318390276254),(1257,12148088853),(1258,990910679707459780),(1259,6494033130150792765585),(1260,121508920557632),(1261,12483256432),(1262,117659959255191),(1263,102265050898477),(1264,106114684551231),(1265,247722721268752392),(1266,17047175221),(1267,117659958976631),(1268,508966136889843753),(1269,531476438915391558),(1271,463904850171043881),(1272,193138595433869481400573550608),(1273,9408803350728748187800),(1274,15905800284),(1275,7896071189864206508055),(1276,1148465737426681881),(1277,4169401049959085973529),(1278,2393517471826589296980651329921040),(1279,508967237542289425),(1280,1512804170622910521365),(1281,12483526709),(1282,118761685434439),(1283,123157450236000),(1284,8412553066102185599013),(1285,184665178586120209),(1286,4169401049958951755801),(1287,959382179283705925),(1288,4169419070954866581540),(1289,62129185767460),(1290,50583239294995),(1291,328789163828871193),(1292,436871705521192977),(1293,27223612566436468823339093578082444752581474631698),(1294,131407075983518),(1295,531481387657117734),(1296,463926291654434857),(1297,252563344724350988826827685894),(1298,109406776270916),(1299,99517749108905),(1300,131399223705648),(1301,454917444139032612),(1302,16040902833),(1303,968391031967523014),(1304,1144041864204951750),(1305,12282405028),(1306,1121526065091354788),(1307,508967237542551600),(1308,119860459126838),(1309,1008892082800304153),(1310,486444291670253609),(1311,119860459110452),(1312,1148522366168301616),(1313,1677885447),(1314,57430728741692988197101576),(1315,106115154419872),(1316,508960090515644448),(1317,17113669695),(1318,193138595433869481400909053968),(1320,140200686051488),(1321,12148121748),(1322,531457195313979417),(1324,819722210310119483),(1325,7248568412),(1326,292768063391211537),(1327,463918595744276488),(1328,97309530832932),(1329,436895898602479641),(1330,46734747738132),(1331,436896998315434009),(1333,67077793349709),(1334,508942496181854240),(1335,1819515279467397166),(1336,46734680629268),(1337,7583948848),(1338,436899747496984607),(1339,12282405012),(1340,436871705521209361),(1341,531481385576480803),(1342,328785315336847385),(1343,59380406648900),(1344,8264956587270854148140),(1345,18777597010780121137247816918388310022),(1346,292756517445337105),(1347,59380406231075),(1348,67077793292365),(1349,864785694038827049),(1350,819754096349077556),(1351,2150175607069896720337866078683142),(1353,14631403632),(1354,202684525636100104),(1356,1148524020133937302),(1357,508936997617082376),(1358,1148524020133961894),(1359,1765472083938951214),(1360,382823562593116179),(1361,19042611016973841802141704),(1362,508966138701799465),(1363,26391030816776),(1364,7231902889800170111112),(1365,12148048029),(1366,125906229502109),(1367,12147916837),(1368,247607957051759258753852129286),(1369,247724370804678691),(1370,982944340497973625283214983174),(1371,454910296977907782),(1372,10779834707631745960832385384529364299173582880774),(1374,9187519006128649715880),(1375,1062976521022021796),(1376,118780098020886115820675078),(1377,328801260268757017),(1378,436879402505281544),(1379,8449626689442029412372),(1380,97314363261036),(1381,7584186447),(1382,2150173129678439523142843855552528),(1383,97926681151977605124653076),(1384,973046562987099060803037364230),(1385,4353895519991534002198),(1386,100063477383175),(1387,18112780188792231516080483941178556422),(1388,76770700660638330011238416),(1389,531472589483565078),(1390,50583642480708),(1391,4353823453049633685526),(1392,3800421132487614603289),(1393,495452588020785193),(1394,463904850439495721),(1395,105565599989824),(1396,15369412765),(1397,990891435434967197),(1398,99517749035165),(1399,125906229543085),(1400,140200686002345),(1401,53332622319625),(1402,3209981194294838632456),(1403,62129654865929),(1404,47152018080079915230937104),(1405,250093812170447533426222448646),(1406,1148465737426706457),(1407,125906565013549),(1408,106114550341789),(1409,486444289657053225),(1410,8560081976655388672039),(1411,140203236270255),(1412,25390246441303525124358150),(1413,855784545655709849),(1414,7121267468501817540761),(1415,59380406312996),(1416,486444290798026772),(1417,140200686051504),(1418,436889300727177233),(1419,118757994471574),(1420,8117526769666905841817),(1421,117658147291287),(1422,62129320009764),(1423,106115422937264),(1424,12953510044),(1425,12148088989),(1426,12148047937),(1427,12081004603),(1428,136352327729205),(1429,127554960040081),(1430,127555161366694),(1431,720662262378037393),(1432,140200685994141),(1433,125356473491556),(1434,105563317248024),(1435,105565197107224),(1436,2150185509078721673959301611405318),(1437,4353895527688249614374),(1438,531454995149824019),(1439,118761685827763),(1440,102816619552937),(1441,1049456924771819670),(1442,106115422937254),(1443,1040457421293019305),(1444,8449581680390569533588),(1445,463926292661215268),(1446,508942494772543524),(1447,17047437516),(1448,864757107139190809),(1449,8117553783565471350924),(1450,463901001544704022),(1451,463901001746030614),(1452,486445391383207977),(1453,119988322805682997972582406),(1454,986392784549593245),(1455,6899875013320668119180),(1456,995412627852337206),(1457,486444290798067732),(1458,1031445275242553492),(1459,815210912960749653),(1460,50583239335955),(1461,486444288650280980),(1462,12550840468),(1463,136903761911961),(1464,972894631594893469),(1465,17047126081),(1466,62129185521700),(1467,12080513089),(1468,98967321321512),(1469,118761551667357),(1470,105565197238312),(1471,98966247579672),(1472,6641512467009475428400),(1473,391847256133115929),(1474,123158187999285),(1475,810740296265924657),(1476,123157382692929),(1477,17047224500),(1478,136354743648365),(1479,105565330522165),(1480,1947311891209171793384306588647430),(1481,54429986775078),(1483,8154415749261861322805),(1484,81920864780373),(1485,99516809453721),(1486,283744370790965268),(1487,508967238280945737),(1488,4353679326865300561939),(1489,454892702174330888),(1490,117110270763165),(1491,99517413531796),(1492,1062946280693899413),(1493,1062946280693899421),(1494,463904850170945558),(1495,1012664271464551554390421651462),(1496,1031427131153162388),(1497,117110539198621),(1498,1787968636095430665),(1499,17614096554156082120614530692296097798),(1500,486444288650321940),(1501,869299193499590809),(1502,19607695129201303716173190912400310288),(1503,4353895523839958990921),(1504,477897147441575258203233976373),(1505,12148088985),(1506,1472713364315717638),(1507,508967234253758473),(1508,127008962322598),(1510,53332622811168),(1511,8449599696438547783828),(1512,124258908332215),(1513,118211795820701),(1514,1013430327111540893),(1515,535990484842487849),(1517,12886179893),(1518,127558718431405),(1520,105564659515445),(1521,12886310965),(1523,963875885588340789),(1524,7822284243808756867097),(1525,105560431960128),(1526,1026938374999433316),(1527,963880283634851912),(1528,972894623742074901),(1529,1035945574925262912),(1530,139652338999399),(1531,283744370790965256),(1532,77077618223603085828694069),(1533,1076422439858675760),(1534,1148480033896603696),(1535,9408348437680977616937),(1536,69521647352004485703180361),(1539,1144051210052886581),(1543,1148544361769517110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8545b08b010265 0xa2c0d8804f0466 0xc2c3af8725016e 0x35c3c6c6e50602) (w 0x8ac31f85930242 0x303a06bc2dd0b6a 0x16c42c9863f0b6a 0x281206bc0d705ba)) (q (w 0x113c39e422b817a 0x22343c882ff0dfe 0x2c1c2ef832f064a 0x624090859316a2) (w 0xc1c42f87a885bb 0xb7440f85b90eee 0x1e7216ec5930312 0x35c5f4444f860e))) (q (q (w 0x1dde1838ae68c7f 0x2e123e0c56d173d 0xc043c2463f8c7e 0x1f2e18087868f8b) (w 0x165c42f8a630ed5 0x18fc2da80d70b26 0x16d42c9874d05ba 0x1b9a06bc63f05ba)) (q (w 0x1d36374863f85f2 0x26b43bbc2b10eed 0x16d459447ff92f2 0x6260c487ff171e) (w 0xfbe29183ef0a3d 0x1b94192828b1069 0xc04185875f0e4a 0xb742da812110be)))) (q (q (q (w 0x35e0c480d70b26 0xe3a090c9a5024d 0x165451541899686 0x14b429b838e85bb) (w 0x35422885c70b27 0x14a4486445188ce 0x171e06b8b348b2b 0x1ba3ffc27b146d)) (q (w 0x2fe44bc4801807e 0x155c37c48038b82 0x1e8c5eb87a6901b 0x170429288030e16) (w 0x205649285c69007 0x205440ec30717e5 0x271445248039006 0x2076474881c902b))) (q (q (w 0x200c40e84510b8d 0x200e2bc83ee88a3 0x1b52228c4511651 0x35c437866505ba) (w 0x116423186cf0d92 0x16ec36b86d10b86 0x207606b86c10b72 0x207e38385bb0e2d)) (q (w 0x2f9a41ac1a505b9 0x2076228881d124a 0x207232ac6550915 0x16ec368481d91d2) (w 0x5d4037484f8d82 0x1b042dc86d691a7 0x20743b689250daf 0x2aa2228c45101ae))))) (q (q (q (q (w 0x1144594476d8152 0x207606a857488a3 0x1dc43b288310ed5 0x301c42f884e8ecb) (w 0xb74364477181ae 0x1704296852b0cca 0x1b543b888790d9e 0x145a16ec86f01ae)) (q (w 0x2fb45f7881f106a 0x1704474852b10be 0xb74603884710de 0x239216ec2dd124a) (w 0x217c28bc6dd124a 0x14b606b82dd0dae 0x119c06b862d0a2d 0x11442e182dd0a5a))) (q (q (w 0x6040b7806e85bb 0x145e0df850688cf 0xb74413452d86fe 0x22341ac462d8bbe) (w 0x209c333862c8ccb 0x2c3216ec2dd08a2 0xdfc473445183be 0x199e06a88668c5b)) (q (w 0x3544bc857513c9 0x1b742d98809126e 0x223a2bac2dd01ae 0x1b0a36bc46703c2) (w 0xc1c3cf477185f2 0x24e240fc2dd0b66 0x45400c483582aa 0xf0c4d283d307b2)))) (q (q (q (w 0x44c019804f0152 0x231c1798127021e 0x2f6c5c78335055a 0x16d42e3877717c6) (w 0x1dc2427c57505ba 0x213a3b8c5df066a 0x223e2ba886790be 0x1b3a472c0150a09)) (q (w 0x2c044a88085095e 0x23141e1810f024e 0x1ae435e88cf11fa 0xd04180830b0d86) (w 0x213c2da86c1095f 0x2722467c0d705ba 0xc2c37a873502ee 0x116c33348e78f96))) (q (q (w 0xd8c28d85048ccf 0x7c40cb82b5085e 0x20742cb86670f8a 0x98c16d81c50b56) (w 0x35416b86d7069e 0x233c2d9832b11ce 0x146e427857505ba 0x199e06a845b162d)) (q (w 0x69415a89691015 0x7142cb851b03e2 0x1f141a7826305b6 0x35440e86d70cce) (w 0x213c2ba832b11ce 0x146e46782dd0b66 0x4cc0698b610ed5 0x1c940bb80a9009e)))))) (q (q (q (q (q (w 0xd042da830b0dca 0x233c28d82dd109e 0x34c2a4876a8a37 0x1b04230818509a6) (w 0xb742da80d713ce 0x223c427851b0682 0x16ac0ef85948a37 0x35422d81008a93)) (q (w 0x1c9c17788628203 0xcd419e830505f2 0xbbe0ef85750676 0xebc1e888eb1471) (w 0xe2c021852f117a 0xcbc332433b88ca 0x2d143e5433d8bbe 0x16cc38b81df103e))) (q (q (w 0x26e21d7c51b05ba 0x1aec183870b103a 0xf461d7851b01ae 0x1e8c3cb88310f39) (w 0x238408082ef0f42 0x263c16c85ad0a92 0x77c1d785c701aa 0x354257410187a2)) (q (w 0x77c080832b05b6 0x15d416e80d707a2 0x16d45c78101875e 0x270c39242d985ba) (w 0xc943af42ef8616 0x12cc233830105de 0x1c1c16c852909d2 0x40406b86c10a36)))) (q (q (q (w 0xbbe16e85b50aea 0xb643b7878d0ec9 0x146c383833b05de 0x4044f380d70d82) (w 0x15d2080c2dd0b6a 0x35c36280d70ee2 0x271a16cc57510be 0xebc16c80d508c2)) (q (w 0xb6608083d103be 0xbbe16e85b5171e 0x135c1e9883f07d9 0xcec177818509a6) (w 0x279c360870708c2 0x35c28d810105b2 0x247a06bc2dd0b6a 0x16c42da877310ce))) (q (q (w 0xaea06bc2dd01ae 0x12ac51f41018026 0x78416942d98946 0xb762928a3085a7) (w 0x52e0a5800901f5 0x22bc3a182fb0e45 0xcee0e281f085df 0xebe18383090e45)) (q (w 0x7401089b50d5d 0x12be1f38a2287a3 0x792259c0af14ed 0x53c095425784ae) (w 0x84224414f822e 0x12e4224451b803a 0x15d60b4812a8a93 0x234a2cac62502c9))))) (q (q (q (q (w 0x5d407d45c782d2 0x5a40374625807a 0xdc054862501f6 0x6c40ed82008ccb) (w 0x199601b8665050a 0xbe4371466785de 0x105c04884468daf 0x1dc603e84cc8ecb)) (q (w 0x15d23b9c4dd05cd 0x106c3164575821e 0x14a40dc889e8c5b 0x1db60df876c8f1b) (w 0x70416047c586f2 0x1ce41b4872c8f97 0x78e11e81e2903b 0xb2c16680c91499))) (q (q (w 0x1dc603c8770903f 0xe1a1e7c3cf09f1 0x7c1644831978a 0xaac577484f803a) (w 0x219e0ad8bae90c7 0xaac447c0af0579 0x1f1601c87c4913f 0xb32457c2490595)) (q (w 0x22f614b85ad1356 0x25ba1d6c0170759 0x8ac42b48cf839e 0x2db2115c1cf0a2a) (w 0xe3455e48d38156 0x21fe295887e91c3 0x62473c0af14a5 0x28450a40398072)))) (q (q (q (w 0x243617e872691d7 0x247e20e8b7b0785 0x2d7a4b1c38312c5 0x28404b4975850a) (w 0xd2c03e84ce812f 0x62c0eb40a182c6 0x26460d78b9a83af 0x22724cccb6d07c5)) (q (w 0x2ac37b49ab974e 0x196c1c349ab9356 0x7044bb49b9936a 0x704478497786ea) (w 0x271605781ca9387 0x26624e3c5571049 0x2ac38049c98166 0x1eac4bc875d1332))) (q (q (w 0xf3e1e583ce939b 0xd6c3d889190d8d 0x248c284491986be 0x12541fc84ce9247) (w 0x273e3018674892b 0x29c41cd84050062 0x10c426780f100ee 0x123c5b48bb6880b)) (q (w 0x191433649e58146 0x27b61548a2693cf 0xd2a502c4e713f9 0x2d436f4a1584fe) (w 0x118e23185c29447 0x1bfa080c1011331 0x7b41644a27816a 0x28ae0ae860683db))))))) (q (q (q (q (q (q (w 0x23da518c3db0031 0x6ec3814a39832e 0x157c37e4a4f836a 0x298e0da86de94af) (w 0x1432534c1b50e3d 0x2302548c35d06c2 0x33c4c64a9784ea 0x2aa60dd898c819f)) (q (w 0x2516012802b1289 0x7da55dc0b51551 0x29c44a24abd8056 0x4ba4a2c01b01d2) (w 0xd842794ae7906e 0x288c4c64b0d86b6 0xcc0474a23949e 0x28ae0ab8a2a962f))) (q (q (w 0x17625a1c567147d 0x22a25a8c49b0ac2 0x15fc3704b61949e 0x2f44da4b7b91a6) (w 0xa16142806e970b 0x7da5cac4e70599 0x6c00f869f04f6 0x13cc2c283a28037)) (q (w 0x2db234fc4e106d2 0xab41694b9f816a 0x224e06b889285a7 0x2282341c0d70d05) (w 0x16dc59d48a18a52 0x233615688cc9677 0x2612257c021095d 0x7a4000498581ae)))) (q (q (q (w 0x52e0a8814a8003 0x1eba57dc36115f5 0x16dc4b147af818a 0x19e033811492c7) (w 0x2ae208ac5bb103d 0x16e4467481f8b2e 0x28560b18a14919f 0x19a115c5b90455)) (q (w 0x103c40f4067877e 0x207e2088484877f 0xb0a55cc74d0dc5 0x2ede0558baf949e) (w 0x12c25e2c8e50581 0x4c4eb4bcb88ba 0x158427949d785d6 0x18ce319869297af))) (q (q (w 0x2f66010801f0a25 0xc243618bb10d79 0x6bc5554bdf85fa 0x247c253855497cb) (w 0x25525f4c46b17cf 0x143256dc0c715b6 0x29140764bed89c6 0x2fbe1558858948b)) (q (w 0x1bd43728ae10df5 0x300e14f895497f3 0x21aa602c2750e39 0x21cc035825d01b6) (w 0x19bc26640db8552 0x74c4b0425d979a 0x19be16582cd03aa 0x2b72435c02f03f1))))) (q (q (q (q (w 0x139c2d34add8926 0x1d5c1c58750979b 0x1b9c53188f6980f 0x298c055884a94c7) (w 0x302605a86b894c7 0x2cde1a08b3717be 0x24325efc2fd0e11 0x964573490d8612)) (q (w 0x16b45ae82f7009e 0x2b5c27942f78226 0x13de56e8afb09ee 0x207a56bc5110e45) (w 0xbc240fc5cd0926 0x21da573c5dd133e 0x1f2a357c7b30d5e 0x2aec3804c0b816a))) (q (q (w 0x2aee18488710e7e 0x1e424f5c5b313d5 0x21c44be4c0d85fa 0x117c06c4abb9576) (w 0x1abe3eb86ae81b3 0x1c1f08227011d 0x12a42038511002a 0x12c5ae8837147e)) (q (w 0x1b8c15688c5024e 0x89e33483af118e 0x245a5cec13b1739 0xd44e881b11462) (w 0xf543cd49178096 0x13602689d11756 0xd0455d88711715 0x2aee0d181f09463)))) (q (q (q (w 0x15ea5c5c4110859 0x38c5224c0f84b6 0x10042674c1181ce 0x13408c89169827) (w 0x245e05a8a76809b 0xcdc2ed85191439 0x177c15280d90672 0x36e06d81e481b3)) (q (w 0x114a0f2c5bb15b5 0x142c2bd41898312 0x28760dd82ba854b 0x624ccca271331) (w 0x40201ac0350362 0x12344b341018556 0xbf4080879095b7 0x305648785d88203))) (q (q (w 0x305e24b81611271 0x1d4c60b85c90e91 0x1d6433480e101b2 0x122a06ccb79060e) (w 0x28fa17bc4a105ee 0x1352245c53317ba 0x8ec2b483d50952 0x6c40278975106e)) (q (w 0x306645f85de8b93 0xbdc24585c9051a 0x122c60b87528917 0x1b8c1d786690e92) (w 0xe1a245c3070eb2 0x2e5432d860703aa 0x193c25c81e50592 0xe4c4c48753142a)))))) (q (q (q (q (q (w 0x1d4406385bb0916 0x1a8c5188b7901b2 0x1d043ac87470e96 0x27c4b840d9860e) (w 0x5744708a4d0eaa 0x3bc0fb875702ae 0x103c063802b15c2 0x25644c487510e92)) (q (w 0x9ec3a087470e96 0x2e043a941d583d2 0x38406c827b03aa 0x36618387591462) (w 0x28fc0268b871701 0x89c5ae82f30ea6 0xab419a8127119a 0xc1c3ad86e301b2))) (q (q (w 0x19a41d78a3101c2 0x46401a404d8202 0x2eac1ea83db0f36 0x43c027806f051a) (w 0x2d741798215147e 0x4fc2e040d985e2 0x1bf451d8a6c8203 0x4c4040812c827f)) (q (w 0x1e6c2038a3e8103 0x54a0eac04f051a 0x43c14b85b51086 0x49c03780d90e82) (w 0x25d441b81d5117e 0x28aa0a9c04f0362 0x19b43ac8a6d154a 0x29942fb84930bae)))) (q (q (q (w 0x281415182a1085a 0x16d454289fd1256 0x1d2c3518a310e82 0xcd411341d58e8e) (w 0x75604d81d4844f 0x20dc51f84a90a21 0x12a41e1448b842a 0xbc419b88370a22)) (q (w 0x13411381d50916 0x29744fe829705ee 0x2de411387410b6a 0x1d2c51882f702a6) (w 0x1345cf83af0e8e 0x259c2c2840482a7 0x15a20eac497099e 0x2cac5d584fd07b6))) (q (q (w 0x2e040ea809b006a 0x38445f828d0096 0x7a40b083af1462 0x2cb41d38480844f) (w 0x2f413188bd08a6 0xb345c08751038a 0x1d042da89550596 0x36414b85ad055a)) (q (w 0x28c421080e1044e 0x1d4c02683af0b7a 0x1d62113cb9f02a6 0x5841138b7914da) (w 0x28c45cf81530ea6 0x29744fe4153860e 0x1458742279462 0x29b43c742f78542))))) (q (q (q (q (w 0xf6e17e8a31074f 0x28c45f283a70e11 0x54c17e8669121a 0x55444c8000874f) (w 0x1c2421080e1074e 0x134334890d17ca 0xf6a1d3c2fd02a6 0x1c241d3878902c2)) (q (w 0x19a448682fd17ca 0x2f2c376415382a6 0x1bec2948204874f 0xb2c33786f9038a) (w 0x1bac42d84e716c6 0x181c01181e90b6a 0x207c3f3869d0dde 0x1a0430f84bd0216))) (q (q (w 0x31c37e826d0c16 0x3ac46b80c30182 0x1bbc34e86eb01e2 0x28c41a582630982) (w 0x1a7c1d343db809a 0x2f407289610df6 0x2554166866f0dea 0x9fc136855705ee)) (q (w 0x27c5d886f90dfa 0x28c41a583db0136 0x1bbc34e86eb05be 0x6bc0f4804d0b6a) (w 0x9fe37183090dc2 0x1be427485291789 0x207c0c586fb0ab2 0x42c165866f097a)))) (q (q (q (w 0x258430d84e70d02 0x1bac5188a2b0c16 0x6bc26086ef0d3a 0x5740ab83090dc2) (w 0x2a0a1d3c0c70182 0x29c424982cb0542 0x16242c889670492 0x13a441686fa87b7)) (q (w 0xf6c4068ac709b6 0x1a743758a31074e 0x55c18486e1035e 0x16d4060834902ba) (w 0x152a1d3c6e3009a 0x2e545418a2b048a 0x10b424985d7107a 0x169415182a11512))) (q (q (w 0xb24166859f0b46 0xb7c51886fd074e 0xaac377869d0dd6 0x55c02685b50dc6) (w 0x576372827f02ba 0x1be437e855705ed 0x27c0718bb1059a 0x7a413f815d0136)) (q (w 0x1b8c34e86eb1462 0x1b942da83090dc2 0x25840f6415d809a 0x7b652e834b04d2) (w 0x55c1a48a4d05a1 0x89c15182a103da 0x1bac51886df14ba 0x7b637285b50dde)))))))) (q (q (q (q (q (q (q (w 0xd2c0ea809b1319 0x6bc0ae8a3b0dee 0x1b8c51881ed03d2 0x13602683090dc2) (w 0x175c2ab855d159d 0x28ac4a286530b22 0x2afa0aec15704f6 0x15b42bd85890a9a)) (q (w 0x2b320eac1bd0bc6 0x2a942c8849b0926 0x75437c855712ce 0x291448986ed02ba) (w 0x2974377869d0dd6 0x1bf4536827b1822 0x1b842bf86df1462 0x57615583350612))) (q (q (w 0x155c30382490b11 0x7dc55386f91582 0x57404d80e91762 0x1bf4536827b02ae) (w 0x1bbc34e86eb0982 0x15fc36f8a5d118a 0x4fc51883090dc2 0x1b84026857f0dbe)) (q (w 0x2f6c51883090dc6 0x1b9a026c1530682 0x1360a9804d05fa 0x3a615182a10bdd) (w 0x4fe37083050dc5 0x54e36f89ed0dc1 0x1c2206cc0d90e09 0x1c020abc72713da)))) (q (q (q (w 0x1344be804d173e 0xeba026c04d16e6 0xc24381415d9646 0x128c398415d82ba) (w 0x128c1e141d58956 0xc2437041ed8956 0x164c2e9415d82ba 0x80a113c4590b7e)) (q (w 0x1d6a103c207050a 0x2c92122c999060e 0x9a6026874f035e 0x9a213fc2ad13e5) (w 0x1c540ae8341089e 0x23cc1194269809a 0x13c4ba813105da 0xb6406c85110362))) (q (q (w 0x31c49740d9816e 0x1d4c5f486e2850b 0x1d041138751050a 0xf8c122815d0afe) (w 0xb64040422784d2 0x6c4119408185d6 0x22fc146804b0102 0x5742bf86e301b2)) (q (w 0x206113809b04d2 0x89c04089d30cd1 0x3034070827e8103 0x914134808110f2) (w 0x13c46c80188103 0x89e2518b5281b3 0x1a3c099806d00dd 0x25d41bd84ab006a))))) (q (q (q (q (w 0x89c1e181b1009e 0x9a40ae80b7009e 0x1ddc040834117b6 0x288a040c0810682) (w 0x2de4040815d0436 0x1112040cc0d0102 0x4ec5fb415d8906 0xa1615482d484d3)) (q (w 0x2732168c5b312a5 0x50c34142d988ce 0xbae1a286208287 0x1ca417bc3030ef5) (w 0x9bc60243a7921a 0xf8e007813287b7 0x200a202c31115c9 0x68c385445383ba))) (q (q (w 0x169a241c7a30e52 0x3ac05380950126 0x122e1398aba814f 0xdb432886590aed) (w 0x1ff402686dc8ad3 0x1e8c2418a108af7 0x1ca4474886f0f4e 0xaa406d88728aff)) (q (w 0xf1629983c481b7 0xc3c19a89ef0ec1 0x2c0410a82b88b27 0x22ac023814e8573) (w 0x15bc5f64047864a 0x16fe5f786b8829f 0x1f522e4c41b0aa9 0x268433945d38a16)))) (q (q (q (w 0x172c2a985d88bc7 0x294c2bf87d48aa7 0x251c05787ab0f2e 0x9f413588768aff) (w 0x15fc423879c8c37 0x1946533879e8aff 0x194e14f8a551779 0xe1c0128ad10cb5)) (q (w 0x73c0e68145095e 0x193c16789550392 0xe1e063840f088e 0x196644980c30635) (w 0x7da337c5670ced 0x2f9c5ed467384fa 0x75e0f581d68d3f 0x15920f5ca030dc5))) (q (q (w 0xcdc2ef456581e6 0xb2c0a080cc8df7 0x2ce45eb40cd859e 0x150e20b84150a86) (w 0xd641a881810781 0x1f9e4c188448eaf 0x200e135827d0c15 0x1e72406c4e91235)) (q (w 0x19da40fc0d3094e 0x1e74421c4ab0946 0x2116054851101a6 0x21142e386fb1399) (w 0x1bee3bb830b0e52 0x28c2f685d716d5 0x11544fb81d88bdb 0x7d4077823f0f42)))))) (q (q (q (q (q (w 0xac50b84910876 0x2c2457d83630c5e 0x13d446f84f90bd2 0x1e541e78beb150e) (w 0x1e7414e86a90f32 0x166c2ec81a50bda 0x5540d28beb09ea 0x17b43ce80b71086)) (q (w 0x2fac60a462f834a 0x2dc3178511091a 0x1bec36285ed0f3a 0x18be0d2830b0e52) (w 0x2344091c12317c5 0x1bee40f84c10d8a 0x1ca4422c0b70a21 0x19bc28348998f3a))) (q (q (w 0x22f621c85a9083a 0xac462899d01dd 0x11a422a87970f3e 0x55441b87770d3e) (w 0x207c18587291132 0xe1a34fc79d0df6 0x1e7c13f87610532 0x38406b86a90f2a)) (q (w 0x19bc0df850884ff 0xe4c3d5827f17aa 0x177a13fc3010ef6 0x149c3d287ab0b26) (w 0x1dec185872904fe 0x1a7c31787a30602 0x18bc3d183790df6 0xde600a851084ff)))) (q (q (q (w 0xf8410a84070529 0x19bc33b82390476 0x13c0df812f0226 0x24840aa8be306f2) (w 0xc043bd827f0f2e 0x207c37d869f0146 0x8e631787a303d2 0x2dc421837f1179)) (q (w 0xf8213fc7a3037e 0x44c337867706fa 0x133c1f9804f0262 0x1e9a1bcc51102aa) (w 0x2d6c1e689350aa2 0x47c24789670862 0x125c47583790136 0x9fc3ce877701a6))) (q (q (w 0x1e8c35487990f2a 0x2f8411c87a10c5e 0x92c06487e6823f 0x168c2728b93059e) (w 0x258c16885150972 0x8e62d981cf0706 0x16b408f894b0e89 0x305450784f884ff)) (q (w 0x86c3d184830ac6 0x1d140f480b90396 0x1ca213fc27f023e 0x1d1405c827f14a6) (w 0x1f40fc427f823e 0xb460af8025099e 0x1e8a1bccbb50d19 0x1d143d38557155a))))) (q (q (q (q (w 0xaac3e5437d823e 0x123e05583a707c3 0xdf61be89af0e51 0x1e8a284c2ab1815) (w 0x2da42158509017e 0x173c2e585cd0ef6 0x1e5436282290b3a 0x47c3a286a90f32)) (q (w 0xdf413f879d092e 0xdac4f3830c817f 0x172c2e6842b05ce 0xb7c1148a5b0b3a) (w 0xdf408f87990f2a 0x142613f879d092e 0x164e3bd85cf0451 0xdf413f879d0a12))) (q (q (w 0x9fc2c9879c8a13 0x2ec4247427f86fa 0x2ac28487a304fe 0x2fe08f8745017e) (w 0x47e3d589ad0ec1 0x4ba13fc55709e5 0x1f54410437d8572 0x14261b184f8891f)) (q (w 0xd641a983291119 0x18be05d82c28b27 0x2142337c2ab127d 0x16ac4724677847e) (w 0xd3234fc2c30576 0x157c4f446fb8556 0x173424885d88f4b 0x1a4e30186928fab)))) (q (q (q (w 0x10d2113c00f044d 0x8da3f3c41b08b6 0x2c0415c82150236 0xd4c14783c0903f) (w 0x46415c482186b2 0x119623289c08233 0x1c4a105c0430415 0x3dc4484713892e)) (q (w 0x155c4b340f788ce 0x6c44ba4837892e 0x155c4c988369087 0x21444fd4837892e) (w 0x226652a8a19122a 0x562d580150a2d 0x354232889108cd 0x18cc2bb44658086))) (q (q (w 0x30c0ac80ea8a2f 0x22f62ab85868c67 0xb3c12381cf095d 0x12be06385b512aa) (w 0x285c47f867703e9 0xac47f46778056 0x7c403a81f4919b 0x235e2cf822880eb)) (q (w 0x2e2a1ebc3d707d9 0x21bc24743ed8926 0x14f6285853c90df 0x14e21c7c50b071d) (w 0x142c1c845398a16 0x13a6274848e8723 0x123a28ec51d091d 0x147c24745218a42))))))) (q (q (q (q (q (q (w 0x148e291848e8a3f 0x123a0f3c50b03cd 0x14ac24745278a4e 0x14be297848e8a57) (w 0x123a294c529091d 0x146424745258a4a 0x77e0ef848e8a33 0x123a2bcc579091d)) (q (w 0x774247438b8716 0x7860f0848e83bb 0x123a43ec87d091d 0x241c247489b9136) (w 0x2396478848e91b3 0x123a281c503091d 0x2afc24748f1946a 0x151e2a3848e920f))) (q (q (w 0x123a153c2a7091d 0x22e424748e991d2 0x97e12f848e9173 0x221a46ec8dd091d) (w 0x2c1c24748878a16 0x1aae355848e9237 0x123a464c8c9091d 0x12c4247492b9792)) (q (w 0x95e28582568963 0x123a1f7c3ef091d 0x166424748a19142 0x24be4c7848e8b33) (w 0x300238dc71b091d 0x21a4247493f8a16 0x25162858bf290d3 0x123a228c451091d)))) (q (q (q (w 0xb7424742d385a6 0x2386470848e85bb 0x123a3c6c78d091d 0x2d1c24749539386) (w 0x250e4a1848e92b3 0x2fe24a4c949091d 0x142c0c449638a16 0x36e28580da8313)) (q (w 0x123a406c80d091d 0x114c247487f90fe 0x123e2858c0e88a7 0x1622285c50b1459) (w 0x19c037497d84e6 0x8ec41c821505da 0x43c08e895107be 0x4761e983dd009e))) (q (q (w 0x141241cc38514f5 0x24c24c4c4e90a4a 0x222c3d3498d8346 0x254406c498f8f1e) (w 0xdfc00b800b0ad6 0x10429c40d9816e 0x2092101c2030402 0x8740fb456b931e)) (q (w 0x5bc4a8499383ea 0x1ba0b7c8210eae 0xd4c12881490112 0xd044428b3084a3) (w 0x221650382c28eaf 0x1e9204bc09715f5 0x854037499987e6 0x88410e8588933b))))) (q (q (q (q (w 0x26be4588356935b 0x119c0c083271149 0xa2447943278b5a 0x2c7c18f88fd06a6) (w 0x23ce0da862e914b 0x284244dc4571135 0x7a404048fd8346 0xc0c52987368103)) (q (w 0xb0c0cb81f89383 0x273605d82bc9387 0x270421349d38552 0x270650382bd0556) (w 0xd442ee8223133d 0x1bee47b83250df6 0x70444248f78f22 0x43c1be499f9016))) (q (q (w 0x279e34b8951044a 0x5ec09989d706f9 0x275e37b83c10096 0xb724f9c30b0e6d) (w 0x148216ec87d16de 0xc0c3c4487d838a 0xd3c127821693ef 0xaac19288d1069a)) (q (w 0x22743c486f70f42 0x27cc3a987370606 0x14d4488434d9026 0x27cc1608752913b) (w 0x234415589f691a3 0x27cc3a98737140e 0x704487880a91a3 0x156454f49f7832e)))) (q (q (q (w 0x162424980550212 0x1ed41398b590bb2 0x23444fb81970fb6 0x1d4c40787370abe) (w 0x70440549f793e6 0xc8c38c89f7141f 0x1e8418187890dee 0x1cdc1a686d3009a)) (q (w 0x27de46889f30ea6 0xf1c1b685e30805 0x178c5ba8a0e8bc7 0x27dc0fc87a5004a) (w 0x65c39b8273142e 0xd34369871911a2 0x6d440789f30ea6 0x6d64f9875311a2))) (q (q (w 0x2ad40fb80250be9 0x2fbc17e8788869b 0x1343f983070ea6 0x6bc5c447378dee) (w 0x1b4a39bc1b50e6e 0x1cde5c487371356 0x23460da8a07174d 0x23444d5c3010ea5)) (q (w 0xae408d884291a3 0x1e241ac81b51602 0x1cdc3d0828b11a2 0xc941a84737836a) (w 0x1cde39b86f69087 0x119c0ed867b1121 0x234601e89ae8cf7 0x2c04246822f0265)))))) (q (q (q (q (q (w 0x155c37b8a070bb2 0x2bbc142880b03c2 0x203c2e782a90656 0x8be0da82fd0f42) (w 0x17ac04f842909ed 0x1764246800102aa 0x2a2416f8557150e 0x1ac4369899f0b9e)) (q (w 0x8bc3b787db0f6a 0x20443f987370e32 0x6d4473880f1382 0xb942b7854a845f) (w 0xefc24985a70d32 0x2a1c2ec805d09e6 0x13ac2ab84dd127e 0x16c43ed87b50d62))) (q (q (w 0x1fcc39b87191512 0x15a02ec5cf101e 0x169c2b784251416 0xb3c06088a30a1e) (w 0xa7c48a8a5502aa 0x1dbc3698001039e 0x1f6c35885811736 0x173c54485b105be)) (q (w 0x203c39b87190dee 0x204402e8a811016 0x12340da821b1382 0x15a172c7f30926) (w 0x1c6401280e507da 0x12f424240578e6e 0x200c30d86810822 0xb8c063805703ee)))) (q (q (q (w 0x29542a882cb059e 0x17640e7829f122a 0x2e6c172876f0da6 0x1744058a810b02) (w 0x8bc2d88a890dee 0x1ed435889c11022 0x1c640da821b0fb6 0x173c40787f30e6e)) (q (w 0xd4202bc8131356 0x5ac58089510642 0x88c34b405d9042 0x2c044a88b5e845f) (w 0x1a5c11942e382d6 0x1e24445881285cb 0x2ec45c443bf80ae 0x15c3c486f70152))) (q (q (w 0x1e8402686d3036a 0xe2212c7f3077e 0xd8c1b487c7009e 0x166c27a84f3032e) (w 0x1b4c0da80a90bb2 0x1fcc1df87a1009a 0x1094405880f0aae 0xaac3a940398dee)) (q (w 0x1bc10a82f1060e 0x269445f804f0aea 0xe424686f70152 0x15c3c48813036a) (w 0xefc3d0804d0da6 0x6ec5f740398fe6 0x1d4c37b82fd0f12 0x15e01c81b5060e))))) (q (q (q (q (w 0x7b637b81ed0071 0x36410a868f05e1 0x21140b58b01103e 0x279c4eb80d993ce) (w 0x1bdc3c480b703da 0x1e8401c81b50602 0x2ec554403980ae 0x141c24689f480af)) (q (w 0x7b62d5837f0d1e 0x6ec01c88850ea5 0xe60da80390ea6 0x6d61fa8499099d) (w 0x14321dfc91f0aa9 0x1fb21fac3e707d6 0x16841fa44258ba6 0xac1d043f58886))) (q (q (w 0x14361f383e5097b 0x15561f383e5156d 0x1f722f5c0c70891 0xf9429987e5117a) (w 0x125c264453387d6 0x15543ee46998072 0xf9423c86988aab 0x11d401c469987d2)) (q (w 0x1f9413d8a7288eb 0xc043c0888b0f32 0x125c31b46b18fda 0xf9445e87e48c6f) (w 0x6cc40646d387d6 0x1bdc2ab87dc8def 0x29cc2a682750e5e 0x1ac438884251596)))) (q (q (q (w 0x222c3c042758fca 0x9d43cc87ed0602 0x1ac61c5852084eb 0xe2234c4690071) (w 0x11ac01c417f82fe 0x117e22f803888d7 0xe223cc4790071 0x5f401c446d88da)) (q (w 0x5e60bc803882fb 0xe2253c4a70071 0x129401c44a98952 0x10262048038894b) (w 0xe2203c4070071 0x117401c447788ee 0x1186230803888bb 0xe222ac4550071))) (q (q (w 0x127c01c4185830a 0x12862508038893f 0xe20b9c1730071 0x61c01c416d82da) (w 0x60e0c18038830f 0xe226cc4d90071 0x134c01c44d189a2 0x135626a803889a7)) (q (w 0x11f201cc4d70071 0x130423f447d8982 0x12b626084ac88ff 0x7aa240c4c10901) (w 0x1a416c41eb85be 0x13060f48bb685b3 0x2efa26bc1e914c5 0xd045e047198b6e))))))))) (q (q (q (q (q (q (q (q (w 0xbae09d82ea8e6f 0x1d4e23b818509b1 0x27aa3b7c52b0b81 0xfd23c0c3e907ce) (w 0xfd62db83e907ce 0x170a2dbc4790b85 0x984152478988be 0x134c04584d08f43)) (q (w 0x129424f83c28117 0x1bc045c08b093f 0x177c2ed815104c2 0x98622a841b089a) (w 0x1fb2252c38b145d 0x127c219426184c2 0xfac1f288bc8867 0x149c27488ca89a3))) (q (q (w 0x1f1e23585c28f6b 0xe2369c6d30fb9 0x178445581870106 0x6f411a823b091e) (w 0x15342af82630e5e 0xfac1f2858714e6 0x1b4c13a874b0fca 0x10341b18432846b)) (q (w 0x254c3df8443073a 0xfa41f383e5046a 0x1f5c2d982750e96 0x98436987c70fd2) (w 0xfd437b42358fda 0x157c13d872f0e22 0x1e642c38a730a9a 0x1f5c1f583e5046a)))) (q (q (q (w 0x8d63f282610da6 0xac3b389590e21 0xfd422483a1018e 0x11a436587bf071a) (w 0x1fa42d9823508da 0x9843eb86d30f8e 0x8d61f483e707ca 0x1f841ce895f0b0d)) (q (w 0x9861f583e707ca 0xd8c1ba839d0f7d 0x1f5a1fac3e707ca 0x10e4206841b0886) (w 0x132424686ef0172 0x8d41f483e707ca 0x9d43a5423587ea 0x13443ee4235846a))) (q (q (w 0x2be211ac7e5046a 0x16d43a58767174a 0x18402d823501ae 0xed41d983b100c6) (w 0x8d44c387e8846b 0x8d442387e887d3 0x14cc25e871087eb 0x8d43f483e707ca)) (q (w 0xfd436583e90f7e 0x8d611a87e90b82 0x143436586990b85 0x15521f4c2350fa6) (w 0xfd611a87d30d9a 0x10ce2e085310da5 0x1c4421983e90f7d 0xfa621987bf07ea))))) (q (q (q (q (w 0x9861f482610fd1 0x1f4c1f487810fd1 0xdcc1e143e9846a 0x153422584ff083e) (w 0x1f9431b858708ba 0x1f4c29383eb07ca 0xfa4357838b046a 0x18c03083b10766)) (q (w 0x1f9202dc3b500b6 0x9d43a581b704c2 0xeda030c05b0f7e 0x2b2c1b1872f0a9a) (w 0xf9c1f2839d0f4a 0x1c443f282750e96 0x13a402d87bf00c2 0xe202dc4250da6))) (q (q (w 0x1ba030c409030e 0x99c2c7406382e6 0x6dc44042358ae6 0x1af4026872884c3) (w 0x9d617e86c284cf 0xdce2108adb0001 0xa4a1c5c4090755 0x16c42d429380d6)) (q (w 0xec602d89608757 0x25aa1d9c05b1145 0x16c0d543b580b6 0xede02d85f48357) (w 0x27c21f2c05b1269 0x16c30243e780b6 0x19602d806487d3 0x182a1f5c05b0c0d)))) (q (q (q (w 0x16c30743f580b6 0x10ce02d866c884b 0x17ca221c05b0cd5 0x16c2f3448f80b6) (w 0xeee02d83ba897b 0x1272268c05b0ab1 0x16c43b449d80b6 0x143602d89fc89ff)) (q (w 0x4da299c05b12c9 0x16c378413780b6 0x156602d88f48aab 0x2ce22d9c05b1499) (w 0x16c41d45e780b6 0x17d602d86208be7 0x452302c05b10cd 0x16c57d411580b6))) (q (q (w 0x182e02d89e48c0f 0x20f2307c05b1409 0x16c27b462180b6 0x18de02d865289ef) (w 0x186a175c05b05d5 0x16c2a1461b80b6 0x8e602d82388a87 0x25a329c05b0e25)) (q (w 0x16c1a6409780b6 0xd36039853280b7 0xeda335c56d0a39 0x131c018466d8bde) (w 0xdb44d083e4898f 0x129620d84a486db 0x3fa32fc65f0d01 0x129c58c46998166)))))) (q (q (q (q (q (w 0x10410246af86ea 0x1b2e0bf8354840b 0x278c13282710761 0x1b4e0e7802b157a) (w 0x1e12377c56311bd 0x1c465cf86f185fa 0xd04388844f0e9d 0x1c462ab8c14889f)) (q (w 0x1c4e0b9818700dd 0x176a397c2ab1439 0x1cbc378474b854a 0x2cc40b589508de3) (w 0x1ff4378879d115a 0x246c03746f18de6 0x1e0a397c18702e6 0x25441a8476793da))) (q (q (w 0xd423c0c32b137e 0x5cc0c389511156 0x2bdc1cd85e28f07 0x9cc0fc84f90b22) (w 0x22321cdc55b0346 0x5ce1a8835302e6 0x22ac446818706b1 0xfe42b445e3865e)) (q (w 0x15408484f907f6 0x156c1cd85910b12 0x15a627682730346 0x13523ccc3c105e1) (w 0xc243ce47bf891a 0x1e1444587fc8fa7 0x1f4c37887330606 0x1ba378c6f10e66)))) (q (q (q (w 0x210407647d382fa 0x155c52d827e8faf 0x1f762ab8b108fb7 0x1ff23f0cb230e01) (w 0x1fa625187e581a6 0x1fa45a784ab0fc9 0x4ac1be80b50eba 0x9433947e58f56)) (q (w 0x1494274851e8ce7 0x7c413588248fd3 0x155c4b647ed839a 0x12a23f9c4970146) (w 0x1ef435b8b4f0c16 0x200e4bf87fd091a 0x1b7200ac01516b9 0xadc00a88030152))) (q (q (w 0x95c5a287790532 0x15443ae881b11e2 0x26c05a85570aba 0x20943f2812b104e) (w 0x1c84112816b021e 0x279c34b89510782 0x1534117828f0516 0x207c1aa40158682)) (q (w 0x4745a7422f845e 0x4c095411d8226 0xae411783c10096 0x544b3422f823a) (w 0x4ac04d8541091a 0xf042a082f5044a 0x25fc3fe822f021a 0x2e6200ac11d0572))))) (q (q (q (q (w 0x15344bf87fd091a 0x2d3c2438655002a 0x47415c801507ba 0x3643f987fc802b) (w 0x6fc412875d1036 0x1b7419082e30376 0xae40bf8b010236 0x36600a851102ee)) (q (w 0x8541ea808f00dd 0x4c1ef80070476 0x1e029812f021e 0x2d3c089804f06f9) (w 0x279c06c8119000e 0xdac3104007802a 0x2a1c2ec859b09e6 0x156430740158aa6))) (q (q (w 0x3663de86b707d6 0xb2c06081c90bd1 0x20e2086c4e7172a 0x30c1db83b10cba) (w 0x15dc2c54119818e 0xd8c3f78504823b 0x206c28785830746 0x13940158197033a)) (q (w 0x1ef413583b1119a 0x16f429e838f039e 0x1f44570880903d2 0x4ec06c422f817a) (w 0x1ef459e8637175a 0x9ec11780ef039e 0x73c55e867304d6 0x169a117c7d10056)))) (q (q (q (w 0x173c2ec83710846 0xe7c1d083f70b0a 0x7d40c7819d01b2 0xfac32b83b109ce) (w 0x9f413d8851084a 0xac3de86b704d6 0x30c49b822f0fa2 0x1c0206cc779018e)) (q (w 0xc044c08793000e 0x7d60398558831f 0x2ada117c1df1689 0x2c9c3c842578706) (w 0xd4c4558325051e 0x4a437242b986b2 0x18ba171c7410253 0xd3407643218376))) (q (q (w 0x9e420c434d81d6 0x7dc4c9828286fb 0x132c03d84c88507 0xf7e0dc889c87ab) (w 0x1c52144c28908cd 0xfde38486df1766 0x1ba220cc5bf0d9d 0x17d426540bf817e)) (q (w 0x279c3c7448787aa 0x492287c6fd0e76 0x1a3c576412588ee 0x150605c800f0022) (w 0x134a2c1c3010d7d 0x2f44c2458588da 0x12c635884b1038a 0xe22c5c7a10bbd))))))) (q (q (q (q (q (q (w 0x5c403740398812 0x16fe4a781718306 0x1cea307c45510c1 0xdc10081b105fe) (w 0x11440ef82a90eb2 0x250a01bc22f0f1e 0x234201bc0370fc6 0x1c02317c2010cf6)) (q (w 0x1bc22984511776 0x16ac49780d101aa 0x23e4229c5471162 0x151c195857c8a8f) (w 0x114c03481df07de 0x4c07d45478b56 0x6042a380d50c6f 0xc0c39c418188a6))) (q (q (w 0x8bc01b8a130f16 0x77c1f784db0f1a 0x1a40cb81b10afa 0x24244a1832b08a6) (w 0x1c6a01bc1df0302 0x18bc228803703fe 0x19ea01bc1df08a2 0xb6a0c0c5930512)) (q (w 0x6040fd803d1162 0x2244233863703f7 0x1fea144c181045f 0x6e421b88191696) (w 0x6040cb8037002e 0x164c14480f3064e 0x238c40440f38b86 0x3dc14480d1111a)))) (q (q (q (w 0x2b4c3fe42db81e6 0x2fd423980bd05b6 0x3dc01b888d11c6 0x3ce14480d101e6) (w 0x14e459681c51675 0x3444468393006e 0x6040dc8819100e 0x8ba079c0f30512)) (q (w 0x3ce0c080f301aa 0x8be448846701f5 0x22345dd832b104d 0x1f3c021822f01a2) (w 0x1bfc05486ff01e6 0x11ec1c883ac8513 0xdc02184650a6e 0x2c4c3e842db8302))) (q (q (w 0x223414482db01e6 0x604009822f01a2 0x7ec07c85c481e7 0xa24079818103fe) (w 0x3e61948b0a81e7 0x76e0ed84670b25 0x14e20ffc00f0f35 0x26bc0dc81ff0752)) (q (w 0x3cc01b85bd0302 0x76c07c888d0412 0x5dc590403781ee 0x6040098037020a) (w 0x7ec07a88d08027 0x4e0c0801303fa 0x1d4437a89910e69 0xf0a01bc2f905f6))))) (q (q (q (q (w 0x2d7409080f387ba 0x6c437a823b0152 0xcd439a89d10092 0x22d406882ad102a) (w 0x4c3cf80370f0e 0x227c3a840d19012 0xdc3c380d1060a 0x1ba01bc0130f3e)) (q (w 0x2d0445d80a90c4a 0x86c26b82ef027e 0x2a438040d181aa 0xf445a82d901f6) (w 0x24741998b4100de 0x199431f403d81aa 0x35401e874305de 0x1f8445a8156807b))) (q (q (w 0x3540f480d1007a 0x7a42608152807b 0x34433386d681a3 0x35401e82df05f6) (w 0x1d343328728807b 0x35400982df05fe 0x22d43d540d1807a 0x4c3a280d10ef6)) (q (w 0xdc5e1803d01aa 0xde0cb85088027 0x1cfa01ec0a90de5 0xe045c240d191ce) (w 0x20040c1838b0206 0xbfc3c840d580de 0x3de22a85c881eb 0xd5a07cc18706ad)))) (q (q (q (w 0x1cfa031c0f900c6 0x23bc2ec40f98102 0x1af4423873c8207 0x11ec2e1873c827f) (w 0x4fc39981910e5a 0x4fe39e86bd0e76 0x1cfa0a9c5c10e79 0x1ce40a985250ba6)) (q (w 0x1cf209fc73d027e 0x4fe35e813f0b6e 0x38413387c70e65 0x23820abc73d027e) (w 0x7a421e839315c2 0x60e13189c28303 0x26c370817f06b2 0x76e391840f085e))) (q (q (w 0x7ee39189170dc1 0x4fc015857103b5 0x207422f873502ae 0x11d4396846b0e66) (w 0x23a20edc7390e7a 0x1ccc23a872d1266 0x76c381873d08d6 0x76e39d87390aae)) (q (w 0x1c920fec73d0d9a 0x1c0c0ffcae10cc6 0x1cb40ed886f03fa 0x4fc22f84750e6a) (w 0x1cf42e1873d02ae 0x1ccc4c3872c82af 0x2ffc09f873d009a 0x4fc07c873f0e06)))))) (q (q (q (q (q (w 0x21bc39e40f982ae 0x21e40ff873483b7 0x4fc07c87290e7a 0x1f542f341db83b6) (w 0xa745438b030a9e 0x1ce44e581fd8aae 0x1c8c0f481570d42 0x154430541ff827e)) (q (w 0x1a841b2895d12ce 0x1ccc24b80a30e56 0x55c39181ff03b6 0x28c24b8431027e) (w 0x1c8c0ff81db0e66 0xd4a0edc13f02ae 0x1cfc37080b9008e 0x1ccc0ab893902aa))) (q (q (w 0x11e07c872903b6 0x252c55580170d1d 0x11c24686e10172 0x72a023c1db0e66) (w 0x24ec0ab41ff8136 0x1b82104c13f0056 0x2074117c1cb016a 0x76c1048393008e)) (q (w 0x2bc459886e0808f 0x1ca402387030e7e 0x14dc0a9404781f2 0x76e023872d0e7a) (w 0x1bec5aa829f0e4d 0x1c9409f80c70e7e 0x1c8c0a9852b03f6 0x55c09f873d0fe6)))) (q (q (q (w 0x11c39680f90e52 0x3e639a81db0e06 0x1cf407c89870e65 0x1cf207cc0470e5a) (w 0x3e4023872d08c6 0x1ce4298815281f3 0x11c396873d01f2 0x2742d940478e76)) (q (w 0x4fe255873081f3 0x54e39184b304cd 0x1c8c0a989d30e65 0x55e2ab873a82a7) (w 0x77a0edc45513a9 0x54a0fdc1c512de 0x17ca0a9c85f17c6 0x54c39f420980fa))) (q (q (w 0x946128835082a7 0xfc06a884d0209 0xfe207847700d2 0x2032144c55d0e75) (w 0x65c49142d984c2 0xb6439188970bae 0x1c9439c854d0a52 0x19644c242db82a6)) (q (w 0x168441681ab03a6 0xc042eb8b69085a 0x193402686a1112e 0xb6c39582890776) (w 0x54c39287030aae 0x2aac37042ef8e76 0x155c177872304c2 0x286a177c7030e76))))) (q (q (q (q (w 0xd3455380c1058e 0x13fc0ca80250ce6 0x173c52a89150c36 0x18e402686a1053e) (w 0x1cac247861f0776 0x11c0a987250b6a 0x3844458266858f 0x1cfc14482c70e4e)) (q (w 0x256c1f6873b05de 0x11615180448513 0x1b82163c5b510c9 0x98613082ef9736) (w 0x23ac06681d30355 0xa6444b85d71282 0xf9430b82610e46 0x1a840f482db07da))) (q (q (w 0x54c39285b50e56 0x11c2ab82890d7a 0x6ae39d855d0aa2 0x225c2eb88eb16b5) (w 0xb6e0e082ee84c3 0xfb41f282610e46 0x157439c81ab0e06 0x1af439d85570aa2)) (q (w 0x1c9439586a10512 0x14439841ab82a6 0x146099812d0226 0xc0439381790152) (w 0x1b8424682db0e46 0x9860d58967092e 0xa262a781971735 0x3fc08380bd0131)))) (q (q (q (w 0xf9431080e9025a 0x1c8c23b80ab0512 0x2ee4543872d0846 0x98439c8b630fba) (w 0xfb439586a102f2 0x1b8424b849b091a 0x54c392870312ce 0x222c39f40998356)) (q (w 0x41e03c890281d3 0x99c0bf80e906e5 0x259c24b86e10132 0x26602387030356) (w 0x1cea074c26303ed 0x2dec1d740998132 0x2641338729074e 0x1624104858684c3))) (q (q (w 0x22ac42a86e08413 0x264130873f02e6 0x13da04cc1ab12e6 0x137427985d1008a) (w 0xa8c5d040458936 0x9865eb84f68357 0x26421481571829 0x99c5ba873a84cf)) (q (w 0x1684209826084cf 0x172c2e683e484c3 0x26c55782668513 0x7fc04c42678132) (w 0x169a04cc2670e72 0x222c39441ff8baa 0x1c8c1808727060e 0x1b8204cc73f0132)))))))) (q (q (q (q (q (q (q (w 0xb6e3f38267815a 0x13cc10784dd0aed 0x13ec335858685df 0x179a17cc54d09fa) (w 0x11b422389a70192 0x53c1b1843b0a86 0x2cec1c1827f03a6 0x32c2a442ff89ba)) (q (w 0x7bc01685fb07d2 0x161c12183a115ee 0xbac166402d87f6 0x292422287710b4a) (w 0x54c39285b50d42 0x172c5e641ef808e 0xbae25c8a8f07d6 0x175439182990b4d))) (q (q (w 0xbac03c84cf0586 0x16d439586a1087e 0xbae02381530e4a 0x7bc1a480cb0be9) (w 0xb41758a490ee2 0x90c35084f5032e 0x16d41fd85871362 0x155c02381530e4a)) (q (w 0xeec348402d86ce 0xb426f85770197 0x26c412187d506ce 0x155c1fd85870e56) (w 0x83c24c80ca805b 0x32e2ab87db05de 0x1f542c38243005a 0x38439583fb1362)))) (q (q (q (w 0x1cec13382ff0aae 0x11c2da82db0e6a 0xb635081530e4a 0x148c29f81dd0b7d) (w 0x1c942da85bd0a3a 0x11b4459804702a6 0x15e40b884d883df 0x15b42c383f30e7e)) (q (w 0xd8c13f85a303de 0xbfc016846d0876 0x1cd435087390aae 0x99c1c982db071a) (w 0x54c39285b50e76 0x5dc028402d808e 0x2c9c5f187270dc2 0x99c34787cb0e46))) (q (q (w 0xb6016837f005a 0x65c0e088970e45 0x1c92028c1530e4a 0x1f2a0b8c15315fa) (w 0x7be2d687230172 0x7bc39a81710e7d 0x7be05b843882e3 0xdfc01686bd02e2)) (q (w 0x5c420d81ee82e3 0x1f2a0b8c6e106fe 0x134a0f7c0b90d1e 0x1b845f1845502fe) (w 0x98c52042678e46 0x2e0c187873f0d96 0x2f8c37082670e6a 0x1ce4391873b0aae))))) (q (q (q (q (w 0x1c9401686bd02e2 0x51425d426782a6 0x167c2ce8955088a 0x12742ec42db818e) (w 0x16d4221867d05b6 0x10540ae85d885b7 0xe5c3eb415d8b9a 0xbae2d38447052e)) (q (w 0x26c0c589130009 0x169420b8439059e 0xb6c2e582eb081a 0x76c39a80c702ba) (w 0x13cc0cb836306ce 0x108439586a109ea 0x1af42da81710e72 0x54c3928047005a))) (q (q (w 0xeda002c2670562 0xe8c01381d70c62 0x91c1e483cf0796 0xb3c222814505b6) (w 0x16d4063895502ba 0x62c07b87348317 0x168426e84df14b6 0x1cac35080050b46)) (q (w 0x1af40b887390842 0x54c3928047005a 0x160b8873902ae 0x1c0c4e581fd0e75) (w 0x10ca07bc7390d42 0x55e2a985d90ac2 0x1c9a0c5c15914e9 0xa7c39181d79766)))) (q (q (q (w 0x1b840a987250532 0x99e5d9872283b7 0x1c9c37080990e66 0x161c12185f285b7) (w 0x155c1fd89b105d7 0xb6c07b81e90e76 0x5640af84eb0d42 0x75401642db82c2)) (q (w 0x1cb217fc4710e5a 0x2b4016843b06ee 0x1432016c2ff03aa 0xd3c18783c100e2) (w 0x285c07b826302fe 0x264399802d0d7a 0x1c9c14c85b50e56 0x11c0a987250602))) (q (q (w 0xb0207bc1e91396 0x2e4253861907c6 0x5fc04c873308d2 0x130c05342ff8e46) (w 0x112430881570b42 0xfd421289a7105e 0x70453c8739095e 0x1c8c39586a1149e)) (q (w 0xb3418b8a550b9e 0x11c2da80c7053e 0x1cd41c981530e4a 0x11a401686bd08ae) (w 0x1c8c05c82c30e66 0x1ccc39181d70e66 0x155c0818b74814f 0x99c39385cf0e76)))))) (q (q (q (q (q (w 0x2e44bb8739032e 0x181a081c7330e46 0x57460a84f50796 0x6e439c855716ea) (w 0x54c39285b50d42 0x2b9a0abc197008e 0x55c0e183750d1e 0x2e0c18782b10e7e)) (q (w 0x1af41808727018e 0x89c09f81530e4a 0x4fe18087270e76 0x1cd20abc41b16e1) (w 0x26c04e813f17a6 0x29c081413f8d7a 0x4fe0168421027e 0x7da0aec2df1219))) (q (q (w 0x58c60941b9805e 0x1fc18a82cc8387 0x89e2b68ac883af 0x64a133c313115d) (w 0x2ecc1d741938a8a 0x1ccc0ae87270dc2 0x115421a415d8132 0x222c39343158836)) (q (w 0xc9e38984d2862f 0x16b41bb80bb086d 0x108408188588653 0x462081c7230652) (w 0x92c0ce82cf00ea 0x196c08685e909ce 0x233c5108b3d070a 0x412086c5b5039e)))) (q (q (q (w 0x22aa194c477030a 0x18622e85df00c2 0x26f20abc1570dc1 0x264399433380e2) (w 0x1b820abc15706e7 0x574394830105fe 0x55c22b837285ff 0x1ca417f831682af)) (q (w 0x25ea17fc73f02ba 0x1b8404c87330a6a 0x239409f8050862f 0x31c18b870316ae) (w 0x1c8c370802d0d7a 0x55c39a80990e66 0x181a028c1530e4a 0x27460a84f50932))) (q (q (w 0x7d4076409d856a 0x1f5404e863301d6 0x91c02887390aae 0x1af45c180c7130a) (w 0x2c9c370873b005a 0x1ccc0ae86a10e46 0x1cd40a987250132 0x40a028c2ff02ae)) (q (w 0x26439986e1014e 0x2eba028c0510562 0x115422640a783d2 0x16cc14140eb8836) (w 0x1cac35083e90c76 0x304028872d0056 0x1b840ae802d0d7a 0x2fba060c1530e4a))))) (q (q (q (q (w 0x7343938a7d032e 0x54c39285b5122a 0x1af4028872d008e 0x2e40538703005a) (w 0x141439c41038dc2 0xec442c819d0b56 0x19dc29e8363032e 0xfec4fd88990746)) (q (w 0xfac320830d0182 0x1a8450c80ed018e 0x11c2da85bd0e56 0x54c3928ac50206) (w 0x2e405387030056 0x1af4028872d0e46 0x306370815d005a 0x13fc54180950325))) (q (q (w 0x1f542c38a8704fa 0x1ce42ab83671362 0x1a841fd83a3045e 0x2b1408181db0e56) (w 0x1c0c01686bd0056 0x16d437080b9014e 0x1ccc02381530e4a 0x1cec028872d0132)) (q (w 0x26439987230182 0x129c2a08132808f 0x1c8c05c804702fe 0x57439480990e66) (w 0x129c00240478dc2 0x14439680990e66 0x9c2f940058dc2 0x274121863301e2)))) (q (q (q (w 0xb6c4d887d50b0e 0x1a8439c80f70aae 0x574394802d0d7a 0x1c9402383010dc2) (w 0xfec04c873302a6 0x16028872d000a 0x1cb404c81710e65 0x1439d402d80a2)) (q (w 0x1b840ea802c800b 0x1604c8733000a 0xd52016c08309a9 0x2d643824047844e) (w 0x20e13b88da80a3 0xfaa04ac16d0fa5 0x1b4204cc15b02c6 0x13fa04ec6cf08aa))) (q (q (w 0x1c642248415018a 0x1ec07740a78706 0x812013c0270742 0x221c380407b8a5e) (w 0x230c37640c191d2 0x119c19688b681ef 0x1f5400a4103867a 0xeda00ac49716d2)) (q (w 0xcdc178413f8cba 0x162c2ed875c82a7 0xbbc2c441578eba 0x1d240ab894882b7) (w 0x5761f984d882af 0x58e3ac8b8717f9 0x1d220b8c04d0d7d 0x170c235846f02c6))))))) (q (q (q (q (q (w 0x1d1402680810e9e 0x73c55e41638b7a 0x64e0b188950e82 0xac0c989570fd1) (w 0x1d020c9c75917f6 0x155c4d8419d90be 0x64c3aa875903ab 0x1b340ea87548327)) (q (w 0x64e3ac81930e0a 0xec20eac88702c5 0x16e4432885709ca 0x98c59841db839e) (w 0x64e0b186e30326 0x4060c981d50201 0xb1436681810e09 0x27c24d86068327))) (q (q (w 0x10ac56e827f03ab 0x1d541b4840f1252 0x1d3c3ac86a30326 0x1d4423a874908d6) (w 0x58c0ce810108be 0x22b400241018b86 0x1d2423d815682c7 0x21bc0c8875482af)) (q (w 0x170c23984790e9e 0x1afc0ab87590ba6 0x98421541018202 0x1d720c9c36902af) (w 0x77c49541018202 0x7d65238004833b 0xd32113c49914d5 0x124c310809f173a)))) (q (q (q (w 0x2944a0422f96a2 0xd8c2468a7e814b 0x28fa130c437086a 0xc243a2427796ba) (w 0x4f409c882a84ff 0xa0e0c283568273 0x162216dc9950b0d 0x157c00242ef8abe)) (q (w 0xc5e18083b485ff 0xec413585730b11 0x73c3398557150e 0xd5e02686d4867b) (w 0x2d245e7841d01e5 0xdce5b6879081e7 0xe2e0638ac11371 0x1e3a1c8c3090009))) (q (q (w 0xdc41ce43a19116 0x153440f808486e3 0xe76069822913ce 0x6ce29a81b30415) (w 0x161a105c2cd0e81 0x2d42166c5910486 0x24421d4c36b136e 0xa1d6c1c10a4e)) (q (w 0x1b7419a86c30656 0x6f4002400391f6 0x15342af8507037b 0x5ce2f181728777) (w 0x27a2102c1970409 0x9cc46043cb8ab6 0xf8e13e85f487bb 0x10b41c981ab0c19))))) (q (q (q (w 0x1b1c3678481092e 0x87c0f844138d36 0x153429680050442 0x87e26d86d514b6) (w 0x1ae405c837f0871 0x104c20d821f091a 0x1b542de843d0456 0x145427285a1119e)) (q (w 0x87e2da82c7039e 0x7be24681ef0d71 0x153429682ff0db1 0xdd426d81ef14b6) (w 0xf542f7859483df 0x7bc36784970996 0x8e406484410d92 0x1a6c363821f0da2))) (q (w 0x139446786d50682 0x73c16781410a2a 0x16d416385a3120a 0xdbc1e68a5a83df) (w 0x10ac0d585f70cae 0x168434d86c7085a 0x10fc3930b6a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,12282167320),(2,1409068),(3,1144020420774961309),(9,100616656592982),(10,267425577441638601319487053830),(13,92366560567303),(19,328801257382920209),(22,990879888683671648),(23,1188989885655154697),(24,1188989886728896521),(26,7231902892548345176204),(27,108312969183333),(28,972888031169224800),(30,116558501421140),(31,4077160518904772308452596349853781),(34,19608202276108683844590449956812562438),(35,8818412966425591160940),(38,5704785945),(40,54407860475112470654386221),(42,61026049794084),(43,117110539198637),(45,89843684283268340711779820202187607392262),(46,106115422855325),(48,1148536115969925216),(49,869299193499730016),(50,1823983139865886726),(51,4219248810406530769808042983989393),(54,102816283893919),(55,11678236816),(58,22542538801169),(61,60755016450748669288915046),(63,53332488216599),(64,1148510821765619737),(65,508966138030694417),(66,53199119357135653729468469),(67,106113610735753),(69,118761551175776),(74,95668317429856),(75,250093812170479058623748546566),(76,14462684238689358585862),(78,8006571527915635900440),(80,436899745752399889),(82,83419276146178875927494674),(83,1315888263552598450917190089326914755518136326),(95,864757655418699817),(96,136902151053468),(101,279808000296669449622571728942),(102,688330328327437770552456183826),(103,842273198024458294),(104,139650124685356),(105,995362043807137845),(106,35893233135848152057040551067469406293),(107,974901),(108,42207045798738557773887285792612753431),(109,7896030721796574740583),(116,97309530832904),(117,118211795402848),(121,8744788134014546944148),(122,102262634881069),(123,136900540334152),(124,1338775223265111558375518056390672),(128,16711581748),(129,140200685936793),(131,62129654997009),(132,58830650449961),(134,20106662774525911197120692839405264902),(138,215421516399323799823862448144),(139,6862909458232288379020),(140,160630392457625601719109683250648192253958),(142,906206264896276632062570922030),(143,105565666148406),(144,66497819985342022083092628),(145,8117432171532125413429),(146,7416352313939464454240),(147,842273747243344016),(148,106115087376438),(155,14610105065593773359110),(156,391847256132952095),(159,1472702368930988038),(161,427876053152079903),(165,860278249208619156),(167,531486885618180166),(169,1148520721263485098),(171,30528771529022305370185734),(173,110620881945343517501292590),(174,990910676015513681),(177,140200685862956),(179,1499317),(182,88521357631584),(183,106115422855321),(184,810731501515186228),(185,140200685936736),(188,88521223381088),(190,88521223315552),(191,106113677893728),(192,616563357282299010553739550745),(193,815248849265565704),(194,106113677860960),(195,106113677795424),(196,1049456924771401831),(197,436899747496976409),(198,10773348929249107869733),(199,17047232565),(200,508962289740324937),(201,30528771529025054149255174),(202,508960089911271441),(206,125906363687014),(213,531454995149791251),(217,8449514106052710572185),(218,53331481927712),(220,79791760641907464358526992),(222,125906229436460),(225,508960090381361169),(227,100617461989524),(229,15369412756),(234,250093812281182046009059090438),(235,35666890761348763844231199),(236,10847144912193109418018),(237,272377940917856678179741310992),(238,96218610196582),(239,100616656707686),(240,100617059360870),(241,100066833784879),(242,391851654649405465),(243,100067236438119),(245,12080873531),(246,8449568150896902307962),(247,32071296890819702393697646191340494872),(250,106115154313260),(253,6752269531131862171749),(254,2292162378419718993724410754703366),(255,531478638341275698),(257,614087174751281763766183796839),(258,70125113921492577663721509),(259,8560068465856641007774),(260,2292184664664640061592714541776902),(261,55012766151791007267962902),(262,81920126525522),(263,59380809375812),(264,49516217569339215357416406451875053602),(265,486444291267928132),(271,273612280790773618000156173269726277156888),(275,67077793390669),(276,67077457846357),(277,7969961774242463146025),(279,91300921848903153523201797063718094306549955198894086),(282,508963388110790701),(284,2454426607009606097556889946890246),(290,16643981377),(294,486444291267928137),(296,106115624132759),(299,3800484190580992770121),(302,117269937010192386619605008),(303,8449577170191993077862),(304,7969952822021810126949),(307,4353931536691911606319),(308,34636696854536),(314,102264782463000),(315,61662227405366195851075636),(319,105565196288045),(321,869299193499557984),(322,104465887043750),(324,217711557312578),(329,97318323159199),(334,454892702174224403),(338,16040444007),(339,8560307172580884021350),(348,1148524019932463224),(351,99517749076116),(355,4464607518428148195369),(356,34088551759894),(358,62129655382063),(360,3579082704007775592465),(361,842273747377504358),(364,71335072781293328414834732),(365,18777576772945426987448546528529203206),(366,1144051209918947430),(369,106115086336052),(370,58337570657905630082474124),(371,55531914240041),(373,18777536138788881991925838679640244230),(375,62129789337645),(379,105565599039533),(380,71637304312773573274812496),(394,990910129816895584),(395,34154478932584282626179078),(398,8449356444876615106632),(400,14295670957),(401,106115422822557),(403,990910678230745184),(404,7416460396481895006304),(409,17114341393),(413,91812442480676),(414,279805582444890589532508069911),(415,864796144299327633),(422,237703832053142423362898919430),(427,1026904284635766849),(438,32039855012065095822385218),(439,1459221259950293061),(440,97926681115946059326627910),(441,99515735408698),(444,1652860647274315785),(446,3800322043399268081672),(450,179226167279687),(451,19607877717934596599143690807701348358),(452,179227241136199),(453,160630226608409319519566150775684569669638),(454,14362935495),(455,13423403111),(456,1409089),(458,35666890761363059643064389),(461,4169419077002918731817),(462,32071418637281686728885615647519146037),(464,140200685469754),(467,12886425772),(468,55531511914573),(469,2656538334189280428041),(470,1031448572972146790),(471,12081004609),(472,19949305372673765667954704),(473,3800475185030400983046),(474,34154478955102280763031558),(475,1783450743219552262),(476,12148121757),(477,8449626707039047524461),(478,140203706032315),(479,120960776315037),(480,106115691405456),(481,1786060),(482,9187541524126652276905),(485,508962288599146537),(487,55531578957860),(488,117655663714311),(491,114912388055181),(493,92363339210797),(494,508967237810757673),(495,125909249630377),(496,125906632220820),(497,2292070756348705861980943829630982),(498,1783483732595408962),(499,19949305350158516310171664),(500,1751925545827958790),(501,1765436344710070278),(502,6107602964),(503,8781668110260619231334),(504,1031445275377049801),(506,1805968741356404742),(507,815243897168412712),(510,436889300592893960),(513,12396644407632368042000),(514,463906499706937385),(515,114912723607648),(516,114912455172192),(517,12147007509),(524,6899897525270081077272),(530,1841997538375368710),(531,16711630906),(537,1837526928123854914),(545,1769972933713297474),(551,116558769324097),(554,119311441764448),(558,119311441666144),(560,119311441272928),(561,16711868617),(563,106114550341785),(564,119311307448416),(565,136903762026592),(566,119311307055200),(570,136903761928288),(571,119310501748832),(572,136903761535072),(574,8006850814871858249825),(575,9150562459340244189281),(576,9150562458240732561505),(577,8412580083309285474341),(579,240188780772613882345525805062),(581,508962286250303526),(583,1806001730732261442),(586,508960089911697440),(591,14832803936),(592,121510732996704),(594,118211795820646),(595,121510330343520),(596,121509793472608),(598,995415378645057633),(600,574472490507186498371739639861),(601,12282405017),(603,6174711875),(606,1751958535203815490),(607,1576312102422495262),(611,25390246441303525526994953),(616,118781131196211020866011172),(617,120960775880800),(618,120960239009888),(627,1769950941131726854),(628,15369789542),(630,4169428086949006385193),(635,250089580413525006664733966342),(639,262470491963644309505084358662),(641,8707894634869326946406),(645,16040468583),(646,292173798835017376867608109072),(647,8117436684474580942892),(648,990887036516016276),(651,1328622920084013102),(652,131407277514854),(653,64877494984711),(654,1071984269831225446),(655,1071984269830963302),(656,1044959371652808806),(658,136904835899494),(659,128108474212454),(660,128108473950310),(661,136904835670118),(662,1062975421309165741),(663,128106594902118),(665,29016581061176261829853190),(668,1117020815994978407),(669,1049464070926041191),(670,1117020814115668071),(679,62129588445220),(681,7181475932),(682,2292167330481849344735485936984080),(684,19345137664821423367127046),(690,100066363891861),(692,4169419070403902808105),(693,7516717114),(696,3726625148993387438105),(698,6899798442230055862412),(699,1648378493627318318),(700,140203772993638),(701,139652205051969),(703,1121501872479477824),(704,15369429173),(705,98966247530520),(706,990909026748538976),(716,125908376952934),(729,19949305350158516645675024),(731,16711360608),(739,95668317429913),(754,50583374045252),(756,1769950939722170374),(757,4353854987593880887321),(758,454910295165665305),(759,1787965338231652358),(760,19607857388478132929523073890685960198),(761,158471136067117589551607054342),(762,19344510362924130062434310),(763,1842008533760098310),(764,17114316911),(767,3252489),(768,3318025),(769,3350793),(770,15089873537195483340806),(772,11544125607),(774,25994561772653001140486150),(775,118211795796064),(777,3350805),(780,990910679572963476),(781,2292174755704602402217194485432326),(784,32039854976030798694727686),(787,3350817),(789,3252517),(790,1031443076353794201),(793,436879402505281556),(794,3219755),(802,3350845),(803,12483231797),(807,423386199433338905),(808,64684615336002862709121049),(809,279803768465865356130528690182),(814,3252551),(815,2875719),(820,12483723329),(822,19948973277235043874504710),(823,125906632220841),(825,508929300431577105),(828,119860996178004),(833,34088551882774),(834,680108418610380838),(835,122105640140007374858846224),(836,1026913084486623269),(839,990909029164671124),(841,3006729),(842,64382015229984645896634504),(844,7969952806079697199254),(847,127558718234788),(853,1031433177661751398),(855,8449568162991060492384),(857,119860459159610),(870,16711983273),(873,255037713424214244062587461655),(887,56631627194404),(888,14228562004),(891,1062975417752035430),(893,140200686084277),(904,62129185718308),(905,106114550341728),(919,1148524018656919648),(923,58337054131051667261136949),(933,17114185831),(937,8117504251668567629920),(939,9408708765239223386156),(946,531472589483319315),(947,9408960980014106779817),(948,815210912960708693),(950,8449491586404232405128),(951,16711753830),(953,56631627194409),(955,12886425653),(960,140200686051501),(961,1148524019462709344),(964,16711868512),(966,1031424931324297318),(968,12483231802),(972,869297544366473360),(976,16040583271),(978,62127776047145),(983,436896994691325960),(986,1062975420436652134),(987,3800484178484351311913),(991,114359947493469),(992,1076422440597069897),(994,1031434827197554841),(995,16711852128),(997,125906229543060),(1002,7248552027),(1004,67077793423452),(1005,62129185718340),(1006,508962288934879252),(1007,3210062261837581459476),(1008,17047134377),(1013,136354073247864),(1014,1143944545076322340),(1019,106115154419869),(1023,4169459609948582846505),(1030,1062975417483559014),(1040,106115422855328),(1044,105784588312519601408966686),(1046,508963389318815791),(1047,391858252256043033),(1048,30830265051111517839310854),(1049,88512363937800),(1050,725141668923932745),(1051,508962289740324917),(1055,106114214789265),(1057,140200686084272),(1059,16711852185),(1060,12953288757),(1061,12148088980),(1063,4161200135),(1064,3763523139640452431888),(1065,117110136406169),(1067,495452587550883862),(1070,1044931881915711525),(1071,17114341559),(1073,125906632220845),(1076,1071982616738316390),(1077,79791760641907464224309264),(1078,136904768659609),(1079,16711983206),(1080,2089023),(1081,963870937517965464),(1082,12953542812),(1084,16711868629),(1085,1044961020786139300),(1086,1044959371652284455),(1087,136902687793254),(1089,69218419556783805007446152),(1091,17114341479),(1092,990912329042010260),(1093,17114341563),(1094,106114751733918),(1095,12148162713),(1097,34088551882790),(1099,30240126828564),(1101,7933059333877948137574),(1104,1031432078418583654),(1106,106115422937257),(1107,4169428084752130842692),(1108,12148048025),(1109,140200686117008),(1110,140200685969568),(1114,140200283398294),(1116,136903493492838),(1118,62129789771856),(1119,140200551866512),(1122,102816619552941),(1123,140200283398314),(1124,968389382095683686),(1126,3800358072196287201305),(1127,495452590638030889),(1129,102816485187737),(1130,531476438915391510),(1131,59380138156083),(1132,1031442525658071142),(1134,8781695138458540515430),(1135,59380540940324),(1138,1031441426146426982),(1139,12148121753),(1140,16711491686),(1141,50583239565331),(1142,1044961022799683753),(1145,14295670953),(1147,1148524019999244346),(1150,4169419070954866581545),(1151,463901000940683272),(1152,463901001410486308),(1154,463904850171019305),(1155,1062975419631042662),(1157,508960089106333704),(1159,67627213692964),(1161,328785314464317460),(1162,531457195314110505),(1164,116558433640501),(1168,328785314934104084),(1170,16711868569),(1171,454914145604149268),(1174,508963389520125997),(1176,486444290798067748),(1179,139650191532151),(1180,508960090381426720),(1182,1031423832416952468),(1184,50583374045204),(1186,963875881360351296),(1187,16711753881),(1190,117110136520857),(1192,106114751766686),(1193,1031441426146566246),(1194,391847256133091353),(1196,1031433178601300070),(1198,414377898519330836),(1201,64684246666843662741479449),(1203,59379802611732),(1204,53332018872340),(1207,531485236082286630),(1208,454910297112125460),(1210,6899870508621260685452),(1212,17047224373),(1214,508967238280519721),(1215,139652809531549),(1217,436889300727308305),(1218,30240126844950),(1220,1121522214451314790),(1221,454892702644117512),(1222,3984951630217771065385),(1223,140195249258554),(1225,24741763399688),(1226,2292174757820739162940200003551238),(1227,247711724743057416),(1228,114906548772905),(1229,391843405828882440),(1230,842268249550995600),(1232,3252549),(1233,1751936541212688390),(1235,531478088451285062),(1236,495452589698629654),(1238,62129789313061),(1240,508966138030923824),(1241,15301713965),(1242,531472590490353686),(1243,67626139820100),(1245,62870636635070971071570060),(1250,15369412761),(1251,17046544485),(1252,117110136315969),(1253,1026915284315185189),(1254,14295670962),(1255,2760969),(1256,97318390276254),(1257,14295687349),(1260,121508920557632),(1261,12483256432),(1262,117659959255191),(1263,102265050898477),(1264,106114684551231),(1265,247722721268752392),(1271,463904850171043881),(1276,1148465737426681881),(1277,4169401049959085973529),(1279,508967237542289425),(1280,1512804170622910521365),(1281,12483526709),(1284,8412553066102185599013),(1286,4169401049958951755801),(1288,4169419070954866581540),(1295,531481387657117734),(1298,109406776270916),(1299,136351589769336),(1300,131399223705648),(1305,12282405028),(1307,508967237542551600),(1308,12550840357),(1310,486444291670253609),(1311,119860459110452),(1313,1677885447),(1317,17113669695),(1320,140200686051488),(1322,531457195313979417),(1323,10469875757),(1324,819722210310119483),(1325,7248568412),(1327,463918595744276488),(1328,97309530832932),(1331,436896998315434009),(1332,1116992224464142376),(1334,508942496181854240),(1335,1819515279467397166),(1339,12282405012),(1340,436871705521209361),(1342,328785315336847385),(1343,59380406648900),(1345,18777597010780121137247816918388310022),(1347,59380406231075),(1348,67077793292365),(1349,864785694038827049),(1350,819754096349077556),(1351,2150175607069896720337866078683142),(1352,64878568857667),(1353,14631403632),(1354,202684525636100104),(1355,508967237810921517),(1356,1148524020133937302),(1357,508936997617082376),(1358,1148524020133961894),(1360,382823562593116179),(1361,19042611016973841802141704),(1367,12147916837),(1368,247607957051759258753852129286),(1369,247724370804678691),(1372,105565599989916),(1374,328789163828887577),(1376,118780098020886115820675078),(1377,328801260268757017),(1378,436879402505281544),(1386,100063477383175),(1387,66497561627333402022019116),(1388,76770700660638330011238416),(1390,6107603012),(1391,4353823453049633685526),(1392,3800421132487614603289),(1393,495452588020785193),(1396,15369412765),(1397,990891435434967197),(1399,125906229543085),(1401,53332622319625),(1402,3209981194294838632456),(1403,62129654865929),(1404,47152018080079915230937104),(1407,125906565013549),(1409,486444289657053225),(1410,8560081976655388672039),(1412,25390246441303525124358150),(1414,7248584771),(1415,59380406312996),(1416,486444290798026772),(1418,436889300727177233),(1419,7674638256168789745804),(1421,117658147291287),(1422,62129320009764),(1425,12148088989),(1428,136352327729205),(1431,720662262378037393),(1432,140200685994141),(1433,125356473491556),(1434,105563317248024),(1435,125904282460184),(1438,531454995149824019),(1439,118761685827763),(1441,8744788135111843749940),(1442,106115422937254),(1446,508942494772543524),(1453,119988322805682997972582406),(1454,986392784549593245),(1456,99516070330408),(1457,486444290798067732),(1458,1031445275242553492),(1459,815210912960749653),(1460,50583239335955),(1462,12550840468),(1466,62129185521700),(1467,12080513089),(1468,98967321321512),(1470,105565197238312),(1471,98966247579672),(1475,810740296265924657),(1478,136354743648365),(1479,105565330522165),(1480,1947311891209171793384306588647430),(1481,54429986775078),(1482,118781315506010375827144710),(1483,8154415749261861322805),(1485,99516809453721),(1486,34636696854548),(1489,454892702174330888),(1492,1062946280693899413),(1494,463904850170945558),(1495,99515734786088),(1496,1031427131153162388),(1500,486444288650321940),(1501,869299193499590809),(1505,12148088985),(1507,508967234253758473),(1512,124258908332215),(1516,64878099054599),(1517,12886179893),(1518,127558718431405),(1519,102265856204840),(1521,12886310965),(1528,972894623742074901),(1537,391847256401567769),(1539,7416487432919978786868),(1540,99516004081688),(1546,59380406648868),(1548,17114292368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c1c280c90c41 0x87c249849b0886 0xb3c34d86c70726 0x13fa10fc5b50b46) (w 0x7dc0d6824104e2 0x244217839711fe 0x12f430a8629019a 0x504249849b0886)) (q (w 0x16d448281cf059e 0x6ac2f842218706 0x73c1c18221085a 0x87c36441ab8b6a) (w 0xac434d86c70356 0x73c27184e50b42 0x109433a41ab8b46 0xf2403e82410806))) (q (q (w 0xeec52d85870b12 0x1a6c1c983750db2 0x274115421f89b6 0x87c36483830da2) (w 0x5040f781ab0d9e 0x168c48282cf0a2a 0x16d446786d5058e 0x28e4361409d839e)) (q (w 0x1b640e78405169a 0x1ae204ec09d0d8a 0xc2c361800500ba 0x27435f8b350b06) (w 0x2a8c12083b080bb 0x183204ec0e501c6 0x233c40b40e3957a 0x2414438881a81cb)))) (q (q (q (w 0x6ae46782c70b46 0x4fa0edc26b03b5 0x38c1c280c304d6 0x145442b84e50042) (w 0x16d459e8a91058e 0x2af209fc1cf0ce6 0x16d409f8a9103b6 0x1a1a09fc1cf0ce6)) (q (w 0xad40d641db80ca 0x1e449089a30c52 0x76c1a3892083df 0x233436981ef013a) (w 0x183412080c3003a 0x13940e7801d01c6 0x2a44163851515c6 0x73c2da8b3d10ae))) (q (q (w 0x17409f81ab09d6 0x73c063885681c7 0xfa202ec05d01c6 0x6b4037862900e2) (w 0x140f88215021e 0xd0c17982f10df2 0xc1c3aa82ab0612 0x7417e83130f16)) (q (w 0x13940e788570282 0x233c571830f058e 0x2eec0cb8a6081c7 0x1d5437c813f9736) (w 0x6ae3d1830f039e 0x192c0d583010635 0x50400e805d07ea 0x233c57181cf10ae))))) (q (q (q (q (w 0x28dc3e441ab81c6 0x1fd407e881708e2 0x272c37c839d0152 0x1fd20d6c7a303d2) (w 0x253404d81ef92d2 0x6b43aa82ab0586 0x7dc3c581970046 0x90448a846703e2)) (q (w 0x6b63d185b5047a 0xb0c04d80b303dd 0x15d44ce82e483df 0x1e2c37c80a9009e) (w 0x7bc3aa83011396 0x6ac0388075032e 0x2f402e81e9035a 0x16842cd81cf10ae))) (q (q (w 0x38c3d18ae3058e 0x9040ed40e3919e 0x15aa0d5c1f100ea 0x4fc3ac41ad85be) (w 0x6b43c783010dfa 0x6b618781cf0f4e 0xecc08584910909 0x33418082270882)) (q (w 0x2d6c2f4861d0c2a 0x1454548805d01c2 0x215c0a0801d0b6a 0x166c2d18ae3039e) (w 0x33616384e50b42 0x100433086030371 0x42e51b858f070a 0x38406680c9062e)))) (q (q (q (w 0x742da851500ba 0x2b8c0e788570282 0x161c2a68500819b 0xe141c983fb0a7a) (w 0x90413e84250cc2 0x42e0f485bd0216 0x7be120827d0cd9 0x7bc0f880cd1561)) (q (w 0x3840d6810b0192 0x14544678a9100ba 0x215c0a0801d0b6a 0x139426d8ae3039e) (w 0x140df80e3058e 0x116c31640cd81c6 0x22a43a889690e9e 0x38c16385a100ba))) (q (q (w 0x24406681a1032e 0x3842f881cf10ae 0x742da8a9100ba 0x13942d181cf10ae) (w 0x2bcc01740e3858e 0x32422085e90bfa 0x17407080e30472 0x742da85151522)) (q (w 0x264c16384e510ae 0x1562071c1cf019a 0x215c0a0801d0606 0x7c41208075019a) (w 0x33657181cf01c6 0xe12071c8290999 0x1dc01480e30cbe 0xd0c0fb402986fa)))))) (q (q (q (q (q (w 0x198407183850732 0xa41fa84250d02 0x50400e81cf068a 0x215c2da85150626) (w 0xa657180cd039e 0x7dc2f78af3076d 0xd1c1f4825c8217 0x1104085827b04f2)) (q (w 0xc4c01482390192 0x740a084e5019a 0x2a44163851515c6 0xa60e785b510ae) (w 0x1d3a066c5ff076d 0xe0c28a410b8de2 0xd5414383268343 0xc2c00289ef061e))) (q (q (w 0x6b618387a701a6 0x1bf20f7c5671525 0x205c01487cd0d5e 0x16d40e781a1119e) (w 0x6b43fc421f80ba 0x11dc3d38185043e 0xa402e87cd060e 0x20142da81cf0342)) (q (w 0x87e05586fc835b 0x168c16780bd01fe 0x1f343ac8477058e 0x6142da81cf0342) (w 0x20140d6805d0052 0x1410f8bb08443 0x1e9c17e878f0612 0x8840d6805d0eb2)))) (q (q (q (w 0x3340dc40e581ca 0x163c0fb80770732 0x336010831304f6 0x9f41da85ef026d) (w 0x157403b8b90826f 0x6b609b85890b1e 0x3240d6813703ed 0x2a44014879f0342)) (q (w 0x33401082c709ca 0x16d428a88570282 0x17407080e515c6 0xa0c02e4021839e) (w 0x98c010830f0052 0x3260e781f715c6 0x2f1a066c4a7077d 0x273c0dc413784fa))) (q (q (w 0x163c2ae83990806 0x278209bc1370b12 0xa409b8263030a 0x16d428a805d01c2) (w 0x840648ae3039e 0xa4c031402181ca 0x8aa031c06b065e 0x174014802108c2)) (q (w 0xa618887aa8043 0x1c0409f83010eb9 0xc3c0e7802900bb 0xc3c2f0829f120a) (w 0x842b6829f120a 0xc3c2fc882480d7 0x169c272809c8193 0x19cc56c841107da))))) (q (q (q (q (w 0x15bc0e785b50dba 0x32454485e10042 0x2454010856d00d6 0xc6418781cf059e) (w 0x173c52c829f120a 0x2412035c5b5058a 0x1f4204ec29f1496 0x206c1f880d9157a)) (q (w 0xb142538825067a 0x1c040638809039e 0x8404e86dd0ffa 0x296414f81cf059e) (w 0x1ac2da82c50b9e 0x10ec00580fc813b 0x2e23684a7015a 0x11b400586990dc5))) (q (q (w 0x2a064c10b030a 0x3243ce86e902f2 0xa7c16780bd0602 0x73c202806b013a) (w 0x17e4010400b8b6a 0x1ae14f8905061e 0x2761ae83610a25 0x17d4039807903ed)) (q (w 0x2741fd811880e7 0x462064c1cf0ce6 0x39c0fb80d90726 0xfd434080c901c6) (w 0x2b5448a88250ce6 0x2744828319058a 0x16d414f82cf018e 0x2c0e7806b0dba)))) (q (q (q (w 0x73c187805c813b 0xa7c4828029013a 0x63c4bc402980d6 0x1ae0b7800480bb) (w 0x50a04ec2330009 0x92c44940c9828a 0x85400240d98492 0x3f65bb87a681cb)) (q (w 0x135209bc7370009 0x1d5a016c02d07ae 0xc8c3c7413f8606 0x2c8c3ac413f827e) (w 0x209409f87a7060e 0xa8c418413f8dfa 0x31c1c389b50542 0x50e14f898e8283))) (q (q (w 0x154c310818b0b65 0xc7440b8a790752 0x1ad416781c50392 0x2da409f871d0f72) (w 0x6ac286416f892e 0x26cc27882d10b66 0x205c1d4801509ee 0x1c7402687b90d6a)) (q (w 0x125c5b485b5027e 0x1840b780c304be 0xe4c0a088050286 0x4fc38e87b90d6a) (w 0x1343d385b5058a 0x103410687ca8283 0x76a0a1cb3f0896 0xb3c12083b10332))))))) (q (q (q (q (q (q (w 0x141c2a688d70a1a 0x16cc53e81f7032e 0xe041cf8b1506c6 0x64c40b84e90286) (w 0x125c2408ac516d2 0x3842de87b90d6a 0x1f34015804d0b6a 0x4fc38e87f90282)) (q (w 0x5be14f83a08287 0x9a41aa85b301d1 0x1ee4199850d061e 0x4fc38e802b0b6a) (w 0x3a602687a702de 0x3a204fc09f132d 0x1343d3814302fe 0x5043e6802b013e))) (q (q (w 0x1fe409f871d0dfa 0x1e9c0b789f881d3 0x1fe40748805009a 0x205c4d9898c81d3) (w 0x20920a0c13f0e3a 0x9a41db40e981d2 0x2eb413882650bde 0xac3698abd13c6)) (q (w 0x51418d4143839e 0xa7c28983850c9e 0x192432d804d0b46 0x9c402d416f8496) (w 0x5bc16780c30762 0x73c59e85e90496 0x31c1c2405b8332 0x16c5c982c90a26)))) (q (q (q (w 0x2cf40cc85e90cb6 0x139c0b7405b839e 0x4645d6816f859e 0x50c02d807500aa) (w 0x16d40e78b3d0042 0x1d60e7816e80b7 0x26c5d880290f1d 0x940fb807901e2)) (q (w 0x31c0868119102e 0x73c010824b00ea 0x1c7402d80050b6a 0x1d635a87b9027e) (w 0xa8428980c70c19 0x1d44828b930592 0x1c742da81cf167a 0x1d635a87b9027e))) (q (q (w 0x1160c983690089 0x26c1b1887b1279 0x1e403e89210746 0x9a45d640798056) (w 0x205c03c81db0186 0x14f40cb8243008a 0xe4c01588cd157a 0x8402d800500ea)) (q (w 0x1ad42da80e9039e 0x4fc38e85bd0f72 0x1bf2010c7f9009a 0x11615482bd016a) (w 0x1dd203ac7f70009 0x1c4a010c021008a 0x94454e404583c2 0x2a5203cc32b1532))))) (q (q (q (q (w 0x239c002407d804a 0x125c3b489b30187 0x1b644e288170db2 0x4360c28a5081d3) (w 0x178208cc9c50db1 0xfc06a88ab0af2 0x18423b8363100a 0x68c3b987cd09f2)) (q (w 0x142da81411366 0x43445680630eea 0x4fc38e8817030a 0x1b640748119104a) (w 0x12842548a92807f 0x1437e817915d6 0x1b6401f87a70612 0x863fc802101d2))) (q (q (w 0x26c37e81831661 0x60440b8369085e 0x1b643e6840f0056 0x1e2423c8475100a) (w 0x1dd409f871d0b86 0x1342db86d8807f 0x20940b3803f0f4e 0xfe01088230ff2)) (q (w 0x13436c88e70721 0x1bf2030c7a70ff2 0xc0c47b40638772 0x840308063000a) (w 0xa3c0024061904a 0x3560d7800480c7 0x12074c28d0009 0x6ec002410d837e)))) (q (q (q (w 0x5060d880048233 0x120a1c23b0009 0x14c002416f8ace 0x60e11b800480a7) (w 0x120c5c21b042d 0x13c002418f8516 0x64e1128004809f 0x120ccc2230009)) (q (w 0x8b400241a18462 0x12602480048357 0x12025c04b0009 0x49c00241ad9106) (w 0x6be4628004824f 0x12042c0850009 0x86c54541b192a2 0x6fe57780048377))) (q (q (w 0x120e7c21b0c11 0x1444002406780ce 0x7de5ee800483b7 0x12106cba90009) (w 0x2ec40024215927a 0x4860908004842f 0x1210fc21b17c5 0x86c1d742218eda)) (q (w 0x8963e280048447 0x12115c8630009 0x25d40024207840e 0xd601a8004845b) (w 0xe9a118c21b0905 0xf14002421b8436 0x8de41080048467 0x1211cc5030009)))))) (q (q (q (q (q (w 0x1bdc002423b9142 0x9764e880048487 0x1202bc0570009 0xc8400242658a5a) (w 0x9e63b3800484e3 0x12141c7810009 0x1e0c0024007800e 0xa2e5a18004850f)) (q (w 0x120d9c1b30009 0x2d4374400583de 0x170c23c857a83df 0x464161428d8f8e) (w 0x6044b8881a851f 0x21ca0c0c40f0ef2 0xaa40fa80db008a 0x1b74147809b0302))) (q (q (w 0x1e243fe84791012 0x1c843e887c70b86 0x11614687e10f56 0x11602284750b85) (w 0x36e022828702c5 0x2720c0c3570f45 0x2720fac25904a6 0x7d42ee825504b6)) (q (w 0xa5428588e883eb 0x176c19f8219013a 0x7d41558a330bbe 0xaec16180db001a) (w 0xb02006c119008a 0x36e34780458232 0x1fd20fac0d10af5 0x12cc3bc41818302)))) (q (q (q (w 0x134604828e84a7 0x95606182710de2 0x1ba212cc5570029 0x95614780b504aa) (w 0x26c13889270de1 0x2d4376425b851e 0x96e231828f04b6 0x9e612a82790fc1)) (q (w 0x14aa146c0b50e01 0x11f414685c1110e 0xa3c00680e10b86 0x96a149c25504e2) (w 0x3413886f1092e 0x14c4599425b8526 0x6fc2d681888527 0xa4c23e85650a76))) (q (q (w 0x9e412d81630506 0x9542e1828f0b82 0x3600680e104e2 0xa3c00685251665) (w 0xa3c146825b0b82 0xa3c057828f1812 0x2be09f871c801b 0x62638b8a670d75)) (q (w 0x6fe364804d0f85 0xc04181800d0201 0x1c8457087d084ab 0x5fc099425b8ef2) (w 0xc2c0358a0284f3 0x2042db86b880d7 0x30437485bd0e02 0x249412b86f48507))))) (q (q (q (q (w 0x1bcc07b86fd07f6 0x16f438080810d72 0x1be406086e90506 0x211c35c40f78d9a) (w 0x1ba407b87010102 0x20647485bd0182 0xadc5818bf10bb1 0x3de4458a028183)) (q (w 0x9f41c487af0b65 0x1984015898b1216 0x95e14e81c90bee 0x20436f885f12c5) (w 0x55415c42838d72 0x21e437980a301e2 0x14c4376802b0506 0xac42de87010b82))) (q (q (w 0x20436f86b910de 0x1ac5ed428397b6 0x1882141c28300d7 0x2e8a146c5510aba) (w 0x1f1c43c896304ae 0x1a7401585710de6 0x1b7c35c86fd0dd6 0x1bb212bc6e50102)) (q (w 0x1be403582570ede 0x98c421406b8506 0x1b940358a031202 0xa0c5ed87010d12) (w 0x1c0442f80810dbe 0x1bec373406b97b6 0x1c0418483030dd2 0x1ae0358101001a)))) (q (q (q (w 0xd4a040c85f0dc9 0x58c18186e7064a 0xa1c11b4257830a 0x1a74005805b0dce) (w 0x1bfc12b86b90dd6 0x5cc36f400b80d6 0x1bf2005c0810016 0x1b9c11586f904b2)) (q (w 0x1bac34e802900b6 0x1c0400588490dc6 0x832014c06b0dfe 0x212c04d89670a9a) (w 0x125c42486e3031e 0xa436f87010016 0x19bc3b486f880b7 0x16c52b83030dce))) (q (q (w 0x212437180290dbe 0xa6380800b092e 0xa437282a900f1 0xa638088490dc6) (w 0x212402dc0c30dc5 0x2db2014c0290d72 0x173c4b386e70136 0x125c42486e30452)) (q (w 0xa452b87010016 0xc3432284328017 0x1e660c87008053 0x1c0403c80690e95) (w 0x277c0618ab880d3 0x1ba402686b900d2 0x194537400b8016 0x21444fd85f480cb)))))))) (q (q (q (q (q (q (q (w 0x20603f85b280f3 0x28c5dc85d712b9 0xb9c2b18a5a82e7 0x8ae44586e6841b) (w 0x3de18380f70dd1 0x8de2e585510451 0x2d8a07bc0f70e01 0x8aa12bc9310816)) (q (w 0x1c0418486e90606 0x2b741fe8af88457 0x16d452a89150056 0x1b7c37683630d72) (w 0x241c28380c30dca 0x13a42c081bd05b2 0x15342ab85510df2 0x3dc371800b0452))) (q (q (w 0x1bf42e78a890456 0x58a035c06b0dfe 0x1b9c035800b0e5e 0x58a005c22b1116) (w 0x16c35c406b830a 0x8ac00586e9009a 0x6ca005c70101ee 0x106c44d405b831e)) (q (w 0x58e05d8b6c81ef 0x1ba44ef800b0de6 0x6ce00586f304e2 0x1ba40d983070dc5) (w 0x9c40f541b390ea 0x2c37981b30dce 0x289417c400b8456 0x90444941b386c6)))) (q (q (q (w 0x36606c8589047e 0x424543851703b1 0x156c0d1848b00aa 0x9cc46f858903b3) (w 0x100a0f5c1a30ab6 0x98c2c881f315ee 0xd3c3388825038a 0x5fc221831f168a)) (q (w 0x124c00583690f26 0x13e418184970936 0x68c2b18109041a 0x1d400541f38f7a) (w 0x160440d407583e6 0x53407d407580ea 0x3c004812b022e 0x234c0bb80ab1736))) (q (q (w 0x14ac3e8400f8016 0x209c12a8372822f 0x64458e8116829b 0x2e43fe88250b82) (w 0x2ba440d81a3029a 0x343f087210016 0x23f43e84117904e 0x170c3e384750ffa)) (q (w 0x343f08721104a 0x96a0a6c117104e 0x21bc404847502ce 0x206c3f087890b86) (w 0x45e4138117029a 0xbec21388d300d1 0x3c2bf800d05ba 0x1a641381170dba))))) (q (q (q (q (w 0x1f444238a110ff9 0x68c08b86dd104a 0x209c00680691036 0x21fa0a6c7e10e42) (w 0x1a440d814d0f6e 0x1b74007857f04a6 0x1c84413800d022e 0x15a4412400f8fc2)) (q (w 0x15c3c940698e42 0x15a40f5411785fa 0x1c842108825022e 0xde42bb41178fc2) (w 0x1342ad8a9715ee 0x7e40e688250212 0x1de41c981f11202 0x1ff402686dd0966))) (q (q (w 0x1c8413781a3022e 0x7d20a6c81b0fc2 0x45e0a6881b022e 0x173c0a6c7d91049) (w 0x123438080070f26 0x1d44e987fc82cf 0x36a03ac7e10e42 0x2ee0b380bb06ee)) (q (w 0x40f9c17f0015 0x7d600787e10e42 0x540fa80070015 0x1adc36e88250aae) (w 0x1ff43f087210f7a 0x59c05d80d1000f 0x21c07f40158f56 0x5fc05584770652)))) (q (q (q (w 0x14341d8822e810f 0x1b7403e87ed029a 0x1ef435b8229010e 0x4243bc89370f56) (w 0x166c2d181a3150e 0x3c00a8563147a 0x1a2007c7e10e42 0x1de400780698fc2)) (q (w 0x3e08b881b002a 0x3c16281eb1049 0x45c00a87e10e42 0x7aa007c00b1036) (w 0x1f84390882500d2 0x26c4bf80da802b 0x1b741d889130016 0x1d406883630ef2))) (q (q (w 0x161c166827d0196 0xfec4d887d50796 0x2a1c00787d10f7a 0x1c8440d88250aae) (w 0x129c38040698fc2 0x2e4005407581b6 0x541b18075010f 0x1c0205cc81b0842)) (q (w 0x21c03a801104f2 0x5405c87db091a 0x1a441284211036 0x1a62b1898c802b) (w 0x12340cb8b9b000d 0xda412684f90016 0x3c3e887fd1036 0x543fe8069138e)))))) (q (q (q (q (q (w 0x1c8400787d11036 0x125c0ab40078fc2 0xda43ed8824802b 0x1a640d800f0fa2) (w 0x2c055817903b5 0x1b7400a8069091a 0x3c3e8804d06d2 0x1c3d586b70612)) (q (w 0x1ef43f087211036 0x3c4e687fc801f 0x1eac17e87930556 0x2ba40054007800e) (w 0x157c4d84007800e 0x1743ae400f84e6 0x15dc4ff4007800e 0x261200ac68d076e))) (q (q (w 0x66c0e488971402 0x1a61d580ec80bb 0x2a03ac45d0961 0x3345ed40ad815a) (w 0xbd40a880de8173 0x93c03740bb93ba 0x3360bc800a8197 0x32068c8b5000d)) (q (w 0x1c37d87910606 0xc2438540ed8b7a 0x2dd2076c00d01da 0x8b207fc363032e) (w 0x2fc38541178282 0x1e9c0c88796829b 0x35c5464151860e 0x5360a687a882af)))) (q (q (q (w 0x59e00381751831 0x2720bccc19000d 0x1a04ec25d0282 0x177c003417f8bba) (w 0x22fc1748b2e8337 0x76e00787a68393 0x6ee13781bb0f4d 0x59c00381c90bbd)) (q (w 0x76c3cb41678152 0x76e5cb87448393 0x1d120c5c24f0315 0x4043ad41eb8616) (w 0x8360df879683eb 0x8ae385804d0e29 0x5242b2831501b9 0x1fc4063876a81bb))) (q (q (w 0x7860f0851e8293 0x1a116c871000d 0x128c005423f8af2 0x93601080fc8483) (w 0x2a127c3030f21 0xcd400341338266 0x1ae035800684a7 0x11212acb5d0015)) (q (w 0xbec3c542598c32 0x9be1de800684b7 0x1a13cc88b000d 0x113c00541038206) (w 0xa0e2ed800684fb 0x9320a9c0e502a5 0x66400c4287932a 0x231c1ec8033162e))))) (q (q (q (q (w 0x1bc003874115ae 0xa1c11e83130b8e 0xfcc0a280530aea 0x2d7426784cb147e) (w 0x1a8c1a0830f068a 0x13435f80a902ce 0x9b4126419984fa 0x2c0cc83410696)) (q (w 0x12dc3348309060e 0x21aa136c27d092e 0x2de400c83fb032e 0x12b407483d9049a) (w 0x1bc0898033162e 0xfcc02785750256 0x2b5c24b80a10682 0x19a418480a90b8e))) (q (q (w 0x9f402683070d7e 0x82a050c3490016 0x29419a80930122 0x1c25f85df1282) (w 0x284264804d092e 0x17f402f823d04da 0x184c0cc84430cfa 0x9f424b84b70866)) (q (w 0x19a4184800b060e 0x171c58b806e8123 0xfcc131800702a6 0x59c30284cf0696) (w 0x13c2ba8091009e 0x125c25b84330332 0x19a418480a90d46 0x9f402683070d7e)))) (q (q (q (w 0x15744d840918016 0x1d240da824d0692 0x1afc1848341044a 0xea43aa800b009a) (w 0x24e183827d092e 0x172c11485510499 0x54c019806e8143 0x155c00387550442)) (q (w 0x2b743ea8363049a 0x24c2ba80a10122 0x1afc0b380a9009e 0x19a418483070016) (w 0x24613e804d0682 0x9dc00c83d300cd 0xcd4090804b0066 0x2c46382ad024e))) (q (q (w 0x26c1b186690612 0xc00389690856 0x2442cb80d702ae 0xe13e804d092e) (w 0x7400f89850d49 0x7642f80068033 0xb5a00fca690585 0x12e154828504a2)) (q (w 0x19e33481670015 0x1bc048c153000d 0x2860b783c28127 0x1624090c56d02fd) (w 0x9f40508264824f 0x25400540a1809a 0x256421e838c812b 0x9f43ce40138026))))))) (q (q (q (q (q (q (w 0x59e0068a2682a7 0xeb201ac0490069 0xd6c1b6419989d2 0x48e0918bda8417) (w 0x4e2110c49b0751 0x213c5ca41398276 0x8962dd83868277 0xe2a128ca430699)) (q (w 0x146c053426d8b76 0x3060d280c0814f 0x1a03cc0790a65 0xc9400342778656) (w 0xa1e1968006850b 0x1a149c32f000d 0xcdc00342958672 0x46e08d800a800f))) (q (q (w 0x2a087c10f0015 0x44c00541118222 0xa7e255800a8227 0x2a029c0530015) (w 0x5dc00540ab8156 0x5d60ba800a82ef 0x2a0bdc17b0015 0x2dc00540b5816a)) (q (w 0x2a6054800a816f 0x2a027c04f0015 0x5a4005416b82d6 0xa8e250800a82d3) (w 0x2a15ac4a90015 0x5b4005417d82fa 0x4b6096800a82db 0x2a098c1310015)))) (q (q (q (w 0x4ac005412f825e 0x4ae2b682828017 0x1e840cd42b98b0e 0x1dbc3cb42838506) (w 0x7043d1855b1262 0xa0c00687a7032e 0x1e8a15dc0b50586 0x102404742c790de)) (q (w 0x13c08b806f02fa 0xee087825d0076 0x1042048049011d 0x45e14188e8811f) (w 0xec43418b9d04a1 0xa6408f877a84a3 0xadc15d87450536 0x45c38580a3034a))) (q (q (w 0x48a08bc2bb0e8a 0xaec3a280cd13b2 0x1d1208fc1170d8a 0x251c08f82bb02a2) (w 0x5fa08bc1170d8a 0xb1a08fc56d061e 0x161a08bc283022e 0x89c54741218242)) (q (w 0x11ac3ca86a9029e 0x1e5c1c187a7128a 0x54c22c879f08de 0x111c224859d022e) (w 0x1e7c1c18b15128a 0x1b14237879708b2 0x45c0a9846b08e6 0x53c2b989a8829f))))) (q (q (q (q (w 0x11bc3cb83830f4e 0x45c0a984590f3e 0xb342a68232829f 0x27ec1b1870b046a) (w 0xfec23986c5114e 0x1e5c1c187a708d6 0x54c22c879f08de 0x15cc45e87a3022e)) (q (w 0x1e5c3d3846b07f6 0x54608b815308de 0xe0c58a8a8f014d 0x13cc2c383670ade) (w 0x29e1fd84dd0aae 0xdc2119c25302fd 0x10940738657036a 0x5440538b1514be))) (q (q (w 0x1e54354814f018a 0x11ac1fd84730d8a 0x1e5c1c187a7128a 0x54c22c879f08de) (w 0x23a438540a7822e 0x39e05388e8818b 0xdfc4c481c90219 0x45c0a9846f08d6)) (q (w 0x39e073870b014e 0x11ac35481a503f9 0x1e5c3d380e70f46 0x54c23986c508de) (w 0x72400640e7822e 0x11bc2de80e703ea 0x31408b815308d6 0x110a053c5c3014e)))) (q (q (q (w 0x74c31e86350422 0x35c06c896f0502 0x161c200858909ba 0x89c3ea83010616) (w 0x90444440c58aae 0x45e2b6820881cf 0x2fe05380bf0f51 0x53e097819305e9)) (q (w 0x4ba0a8c4a50f3d 0x95c3a241938092 0x88456e84f3012e 0x1e8c1b485570d52) (w 0x3ec23080de836b 0xa1c03740df820a 0x7cc1ac41058526 0x74e026827c8393))) (q (q (w 0x7f6043849f04b1 0x4ca108c3c70415 0x5fa11ac04f0152 0x2a8c5364257847e) (w 0x1d243828b870056 0x51c1768377013a 0x4cc098868f02aa 0x13c0268153016e)) (q (w 0x19a415687410446 0x51e183834101fa 0x966120829f0785 0xd040268153028e) (w 0x1341388152828f 0x1d7a0a3c1470682 0xc240a3427d85fa 0xa06181875e828f)))))) (q (q (q (q (q (w 0xa1e3a085eb0d7d 0xbca14dc04900dd 0x21c0c042b7821e 0xa5415b42bb8156) (w 0xd040618180856f 0x15c17e878a8303 0xaac12d41818302 0xaec15e41818302)) (q (w 0xb520c0c1810682 0x73e12982f1039e 0x96e14283030f15 0x61e0828187107d) (w 0x96e0c0825b0f45 0x12a15dc17b00dd 0x5ac0d8404b84ee 0x6043d1835106a6))) (q (q (w 0x18c0bd8358858f 0x6043d182c7020a 0x1b40658798858f 0x224181878b0556) (w 0x1e8c12d835106a6 0xb3a036c2c70302 0x4ca044c5b5018e 0x242065c29f00a6)) (q (w 0x2a3c03c41818556 0x24e41b284c902be 0x89212dca0d07f6 0xb1e05182990fbe) (w 0xb260f981b106b1 0xbd204ec2190139 0x64c09783c10356 0xc1c3aa41938226)))) (q (q (q (w 0x9e43d141ab80da 0xc043aa41ab8356 0x1b60d5878b00da 0x53a0d5c49f0b09) (w 0x13c005414f821e 0x7cc14283528017 0xa8c15a83c28433 0x2ca418380a6859b)) (q (w 0x16dc18487a885a3 0xb4616881f50186 0x694388848d0245 0x1c2c066806d0f4e) (w 0x17342e7802885ab 0x29fc2ec855306d6 0xb5e02781328053 0x30c3a242d9891a))) (q (q (w 0x5741e542d585aa 0x1c443cb848d08ee 0x1b406687a7036a 0x1d1453b876085bb) (w 0x2b43d3830b0ad2 0xb5411882dd02a6 0x4ca118c06d0e16 0xa6e15b80910536)) (q (w 0x26c2468a0900ce 0x1f74109893105fa 0x155c183874906d2 0xadc03742d580da) (w 0xb6438841818302 0x1b416a80ab155e 0x12340ae859085ab 0x5762ab827b0e22))))) (q (q (q (q (w 0xb6615182b5147d 0x33416b8231060e 0x572172c0a905bb 0x11dc17280ab155e) (w 0x8c4066824d05aa 0x576168806d0842 0x25c25e86290351 0x13e4279820f09c2)) (q (w 0x2d845bc409786d2 0xb720aec23102ba 0x54c23681fd015a 0x576118830902ba) (w 0x7d20d4c0a70f51 0x1b6c006820f860e 0xda118c1a9009a 0x3416180db171a))) (q (q (w 0x8c40a9849f010e 0x5740d4820f00da 0x14fc43e8a7c806f 0x11542348b09071a) (w 0x54c26d85a30182 0x2dd454384f5079e 0x237c2ea829d02e6 0x155c2de81a50e22)) (q (w 0x8f41f540c180da 0x3c4550806f004a 0x40aa816d02fa 0x1884322830d05be) (w 0x153c26884290866 0x2a1c110842116ea 0x155c0148493091a 0x65c0f782c2804b)))) (q (q (q (w 0x1b143ca86a9004a 0x3fc16140258e8a 0x127c07fc08701b6 0x3043a2802502a6) (w 0x1aa403680370f4e 0x4ca012c15d0d8a 0x1240be82cd016a 0xbf436182ab0302)) (q (w 0xde02683070d7e 0xc1c36c80ff0d7d 0x5f405b81328183 0x3fe15b806f0092) (w 0x127c17e87430122 0x51c4e68147060e 0x54c24f80c102db 0x1b40ae8025006e))) (q (q (w 0x6a401bc309004b 0x14341f3822e8183 0x2acc0f880550212 0x2c3c0ec85b500fa) (w 0x158c46f8711121e 0xe6c03ec1a305de 0x1e5435481bb0f4e 0x1b1403680c1004a)) (q (w 0xaf2012c03702ba 0x8ac01bc087028e 0x1aec060c3070e0a 0x96012870b02ba) (w 0xbc02c80770239 0x1622017c5fd0d16 0xc1c0804077823e 0x334054812c8203))))))))) (q (q (q (q (q (q (q (q (w 0x35c15981fe8153 0x259c58884ef0846 0x2a436280a30bda 0x76c180877b0076) (w 0x6a42ab81530e8a 0x33405581248077 0xec05a884a8153 0x9403681b50f2e)) (q (w 0x126c04b403b82a6 0x25e1b4821315ba 0x1e9a08ec2ab0301 0x334091403b8076) (w 0xec092c49f023f 0x9a408b817e82bb 0xc3c0f482010046 0x4d41ff8558822f))) (q (q (w 0x45c131825d0b22 0x255404481c50282 0x6bc15680fe822f 0x146410340ff893e) (w 0x7140a0817f026a 0x1a0c4c2830f0ab2 0xe041c780bd004e 0x1d84354860f01d6)) (q (w 0x9e1c9877b01fe 0x1aa401381170f3d 0x1d8406c82990352 0x2e2013c77b01fe) (w 0xc04013879708d2 0x1e9c36287450aae 0x1d14036802502ba 0x8b44aa40278076)))) (q (q (q (w 0x1b143cf8761052e 0x11b422a81c70582 0x35401d81fd010e 0x1e9a013c025004e) (w 0x2a40f5403b836a 0x94013803b0f2e 0x3340d5403b82a6 0x13ca01dc03b0153)) (q (w 0x2b745b1821303aa 0x3fe35483690ac6 0xbda01cc17d0071 0xe622e803902f2) (w 0x5f420487bf0bb1 0xa544aa806f0b3e 0x1dec0cd830f000e 0xe43cf85630606))) (q (q (w 0x1d840a980ff0f2e 0x1b4013803b0d8a 0x67c2e68620800f 0x2da460a85530bb2) (w 0xafa01cc2210ac6 0xee043821b0556 0x1c012830b0e8a 0x73c10d4007804e)) (q (w 0x9c18587450552 0x10244dd4007800e 0x24412e806f0092 0x1d2403380cd056e) (w 0xc1c3518743012e 0x155c0f48b0d05fa 0x3fe06a88a8804f 0x4fa049c2b70125))))) (q (q (q (q (w 0x9e0a980ff004e 0x4740be80e9011d 0x25c35f86c3037e 0x7a42ab830705fa) (w 0x4fc026869b0d8e 0x94003802702a6 0xc24003402780da 0xc1c0034027804e)) (q (w 0x25e0548026811f 0x354210841904e9 0x9404780a98d7e 0xc240038097004e) (w 0xc240b64025800e 0x1e0038025004e 0x1b6a012c2790c8d 0xb22006c00d0186))) (q (q (w 0x9e0cd80070526 0x1612012c02503e9 0x23e24f800703e6 0xd4c0a5800901bd) (w 0x260f980ab0586 0x9c0038279049d 0x10e42d482a6812f 0x30e29f838d0022)) (q (w 0x186421d80170581 0x374269401788d2 0x49a06ec45501d6 0x1d0a06fc35504c6) (w 0xc2c16280090606 0x1b0a075c007050a 0x1c14280eb0606 0x12344cc875281d7)))) (q (q (q (w 0x1d243ac81a30e22 0x1c185810b131a 0x24047806d0ac6 0xba047c007058a) (w 0x124c26881f90212 0x1b640d185630e22 0x26341aa82631202 0x7cc0d185630d9e)) (q (w 0x2404061402f8d8e 0xc540998263002e 0xc2c35f808706aa 0x3ac047802f093e) (w 0xb142de800703e6 0x1b401381a3012e 0x241858704802f 0xb1400380170d76))) (q (q (w 0x1ac0034009804e 0x5fc2ab8a28802f 0xd52017c2630db2 0x1b0413b802f03e6) (w 0x24003806d002e 0xa1413b8280802f 0xbe00b8009000e 0xbc003818506a5)) (q (w 0xc2c02586be805f 0x24003802f0d82 0x843ac4009802e 0x1d7c03e8568802f) (w 0xa1413b877d0d4e 0x5fc18182730682 0x22a017c3dd0ada 0x1d64402802108aa)))))) (q (q (q (q (q (w 0x2c3c3ba830b12aa 0x9dc08281a30ac6 0x1b40cd802f061e 0x9c0048097000e) (w 0xc0c13c87088013 0x61c0138009000e 0x1c2a003c19b000e 0x4040534009817e)) (q (w 0x9c183814c804f 0xc0fa4027800e 0x9e00380270e8a 0x264265814514d9) (w 0x17fc0dc824909fe 0x70c2c482890886 0x12dc2a982290faa 0x6442ab82210036))) (q (q (w 0x240a9827b092e 0x1aec1848b60805f 0x1c0138009005e 0x9e013806100da) (w 0x7d2017c009000d 0x24a035c307001a 0xcc34a407d82ea 0x2b418482b70126)) (q (w 0x2dfc033830900fa 0x44c51f40338cd2 0x94c03e82f30196 0x88c33480ad055a) (w 0x9c0198b7f060e 0x27240134033805e 0x9d2045c033005e 0xbc013808b02c6)))) (q (q (q (w 0xdc0fa40278066 0xce0268153060e 0x13d424c84df06d9 0xde3ea8c1509f2) (w 0x133c2a9821114fd 0x1dc536408b8faa 0x4c203bc16104f6 0x1dc5bb408f8226)) (q (w 0x1dc2ab8b7680ef 0x1c0a3806d139a 0x9c017804d02a6 0xbc060870a805f) (w 0x1f414d4027804e 0x1de1298254805f 0x19203ec0b5051d 0x1da43a2406584ce))) (q (q (w 0x4fc24b8557106e 0x2661fd82b8812f 0x16b404983770069 0xd6056847104c2) (w 0x1dec01a80990f2d 0x1d142ab86c50602 0xd609f809702a6 0x54c01a80d510a5)) (q (w 0xa201ac6c5012e 0x1b441b85570f2a 0x9c0a9813f092e 0x155c04c4029800e) (w 0x29e003806d012f 0x57c0ac82eb0b21 0x154c105808b07f2 0x2fe2ab87d514fe))))) (q (q (q (q (w 0x81c2b681350411 0xc3c0e2814102fe 0x1aa40f489550112 0x1d8429781510352) (w 0x172c2b780c48183 0x30426e84f30416 0x1e543b0829901b2 0x12643cb85570faa)) (q (w 0x1aa42108745017e 0x3a403d40bf83d2 0x15b404982a503f6 0x8cc15681af0282) (w 0x1ddc0538797017e 0xd4014874501ae 0x23cc003806d004e 0x9c09f80270052))) (q (q (w 0x2b430c802e8053 0xd60358028805f 0xa035c2410fd5 0x28fa03dc15316ce) (w 0x1d0c017829f0482 0x3fc3a482fd08e2 0xc1c2ab807b012e 0x1ee2ab807a812f)) (q (w 0x25c03d83070151 0x1c013806d006a 0xd6013813f0052 0xdc297804110b9) (w 0x1d1c2ab80990e92 0x79c0cb82028083 0x1c0368041163a 0x812020c5bd004e)))) (q (q (q (w 0x1d2401b81df0a5e 0x1041198099054a 0xadc049809104ba 0x27343a382fd0e86) (w 0xc1c01385570066 0xd40268153028e 0x4fc014800700da 0x13c0474029804e)) (q (w 0x1fc25c88d48067 0x10605a82c2806b 0x13e0b481110259 0xf0a03dc41f1191) (w 0x482019c0ad0066 0x2f0c3a2407f87f6 0x2f0c13f408f8616 0xa4013808f060a))) (q (q (w 0xe624b8038811f 0x1e54354806d02a6 0x1b1418587450076 0x23c0038029004e) (w 0x1d02013c0290612 0x1a4c0184029860e 0x1a201dc4c702b6 0xc456240698c66)) (q (w 0x1a456085fd07d6 0x9a018c82d0aaa 0x69c37740698206 0x142047c06d0eb2) (w 0x1b4047855b125a 0x15b4137405180d2 0x23e18183f680d3 0x246454819711bd))))))) (q (q (q (q (q (q (w 0x1b204bc0ed0e3d 0x1b42ad80510122 0x1460368773015e 0x9c0fa827901e9) (w 0x13740c880308123 0x3bc24c84c68063 0x4ec1f5408b8116 0x2c1450f40998ab2)) (q (w 0x8c1c983970a72 0x564562888d0116 0x15540188099026a 0x16f40138341105a) (w 0x137427980070b62 0x1d04045c0af00da 0x1c140578083114a 0x65c0d1819f0e86))) (q (q (w 0x1afc2b186ef0606 0x24418586a30e8e 0x144013800700da 0x170c237853a814f) (w 0x412054c8230b82 0x2d61a8835902f6 0x2fe082816b06a5 0x30605a8291111a)) (q (w 0x2a40304097812e 0x12c27681288153 0x29c04b81e90152 0x1b3a04bc06d004e) (w 0x2a635d8b6711e6 0x2f64018808b07ed 0x16c40548b0d09ba 0xc60368007015e)))) (q (q (q (w 0xb8c04388a50f09 0x22e15882c316ce 0xc40458b6707ed 0xc0c0cb819f0106) (w 0x29c057855b0dde 0x25c036802700a2 0xc60368773000e 0xc0c3a1828501bd)) (q (w 0xaea028c56302ee 0x98c1aa808b82d6 0x9bc12b856d05de 0x26b401b4097850a) (w 0x158c01b40a78ac6 0xec56240378072 0x16441fc83b10132 0x92459e8a828077))) (q (q (w 0x16441fc803b00be 0x29c01b819f043a 0x158c04187d50606 0x1d040ab807f0072) (w 0xc0c3a18285114a 0x1a8c1a080510d7e 0x1d6438285630e8e 0x244185806d004e)) (q (w 0x15a40ec4037800e 0x158c388849712fa 0xdc3ac80398346 0xc2c018800700da) (w 0x31c07b8750806f 0x304013403b817a 0x158c5b3808e80a3 0xdc003806d00a2))))) (q (q (q (q (w 0x208c423806080a3 0x98c0fc405f806e 0x22e43e6802b016a 0x17c36c882300c2) (w 0x68c01b8031004e 0x1e3a02fc06d00a2 0x17c01081630606 0x1c0288039006e)) (q (w 0x6c2003c03100da 0x8605a8063017e 0x202003c007004e 0x414449868300e2) (w 0x119c0234027861e 0xc6142825704de 0x2eba01bc11b05e9 0xdec06d4039810e))) (q (q (w 0x7a023c087053e 0x39417a401f944e 0x2c6c17a405180de 0x17e07282d30662) (w 0x94457b810701e1 0x53c0d8406181b2 0x39401b818280c7 0x5ec0d883c100de)) (q (w 0x13ac003403782d6 0x1be1fb870480db 0x90c11d83fb0365 0x1c600387050e92) (w 0x206043837f01b5 0x1c1403883750475 0x23b201cc0070072 0xe4181806f0a52)))) (q (q (q (w 0xe600384e90842 0x1d443a1830f1805 0xb8c040827906a6 0x38424f80dd03e6) (w 0x9e43a1406f800e 0x23cc04b87088103 0xe403783030102 0xb842a54039815e)) (q (w 0x147c11384330ada 0x16742d08559084a 0x111c25c8247038a 0x301c14381e515be) (w 0xa9c53c87d50702 0x1ed4293803b0a9a 0x1a8c07081e909d2 0xee00381570e82))) (q (q (w 0x19740af867f01c5 0x992037c38910a2 0x26c07380818516 0x1bc21e899b08fe) (w 0x27ec1fd8ac51536 0xec3a4800f0056 0x1c3a080e109d2 0x1d0c18180208077)) (q (w 0xd043ac803b0432 0x6f40f682148077 0x1c10b89db000e 0xc0c1f0878e8107) (w 0x20e00380870106 0x149c0cb833b0a3d 0x1dfc00384e911ca 0x3c4be856d16da)))))) (q (q (q (q (q (w 0x9c42af82730606 0xb2041c0870106 0x21c0f9813312a6 0xec0418007093e) (w 0x11c035402d8072 0x1c043821516ca 0xe45b6824e8073 0xb601681f5010e)) (q (w 0x51c2d7841d0141 0x1c274874504fe 0xee5b6821a8073 0xb401c808704e2) (w 0xe62cc8006805b 0x1ed423880b101e5 0x10740404047800e 0x1ae00384e90b5e))) (q (q (w 0x1c056824116c9 0x2b40bb80cb147e 0xc43a1406b80d6 0x1ac3ac855f0606) (w 0x7a403880fc8063 0x3f409587fe80d7 0x1d243a2806b0e0a 0xba023c27f008e)) (q (w 0x11b417e8743093e 0xc43a2827f008e 0x1b0a017c02d0d7e 0xc6138830304f2) (w 0x11e05981cb000d 0xc6017802d0062 0xc24362805704e9 0x2f7c385406b8d8a)))) (q (q (q (w 0x20e138802e80e3 0x1ac04180b30075 0xb6016802f0062 0xb2017c41d17a1) (w 0xbc0404031803a 0x1d14334800709d2 0x1d14184802d0062 0x6dc00340318062)) (q (w 0x1ae28080068077 0xdba040c16f000d 0x704003408380da 0x23e2828006810f) (w 0x632048c1ad000d 0x2bfc003406d80da 0x2860fb80068133 0x1a053c217000d))) (q (q (w 0x149400340a9966e 0x2c646c8006815f 0x1a05ac25f000d 0x149c00340bf91ca) (w 0x30e35580068183 0x1a062c69f000d 0x203400340d589d2 0x366434800681af)) (q (w 0x1a06dc529000d 0xf7c00340dd90de 0x38e3c6800681bf 0x1a072c28b000d) (w 0x67400340e78332 0x3ae11d800681d3 0x1a076c3bb000d 0x9940034005800a))))) (q (q (q (q (w 0x3ce121800681e3 0x1a07ac239000d 0x434003405b80b6 0x3f60d9800681ef) (w 0x1a009c013000d 0x9143d4400796ca 0xb44e9803081ff 0x3f4047402d81ba)) (q (w 0xc2c010403181ae 0x2207ec02d01af 0xb4004c3070072 0x31c41940fd81fa) (w 0x115405b879f05ae 0x1e5c385802b0172 0xe459a849f060e 0xb407e8021017e))) (q (q (w 0x1d8205fc02d0616 0xc2c15880290042 0xc2c07b802d017e 0x9640034029805a) (w 0x1ecc20d85af016e 0xd7c1ae80d5105e 0x1e01487630d8e 0x1afc3a48a0d0eb1)) (q (w 0x35401840298e0a 0x2fe1fd803181b6 0x17c04a80b705ad 0x2e43bb849f08aa) (w 0x74003405f800e 0xe40a6805e816f 0xe60168307016e 0xb401c80b7043d)))) (q (q (q (w 0x17e00e8b288073 0x1eb40748ac30e19 0x2de1ad835d01ce 0x1d1c183801d0f29) (w 0xe43638007016e 0x4640e3400781ba 0x1d1c01640398166 0x2de00384b30167)) (q (w 0x16d43be85cf14b1 0x2cc3dd876300ae 0x9041e1402d805a 0x2b40bb80cb0066) (w 0xabc2d74033800e 0x32c06a86b3083a 0xcc00380ad02ee 0x24019c2b10602))) (q (q (w 0x1c0198125005a 0x11c0594009805a 0x26004830b000e 0x22016c1dd01b1) (w 0x2041e14033803a 0x1ddc06a802f01e2 0x2400380390166 0x2dc004402f8066)) (q (w 0x21b2004c02f0616 0x1e0038009015e 0x1d62004c0110285 0x1afc3a4870513f6) (w 0x5ac1e08050805f 0xce089819302f6 0x5040c7800901e9 0x1ec0e286848013)))))))) (q (q (q (q (q (q (w 0x1a43c240398162 0x1f0c1fd83010b0e 0x153404086790072 0x4fc14c80070012) (w 0x17cc2c640398616 0x3d40af84c50a9a 0x15b457a80ef0bd6 0xfbc0118381074a)) (q (w 0x71412380910186 0x4fc4aa8149059e 0xd0406a805b0d9e 0x1c3f886ad03d2) (w 0x1f0409f4023831e 0xe34004851d0a9a 0x1c06a80230f86 0x55c01c830b01b6))) (q (q (w 0x8e003874f0532 0x8a403d859f0d09 0x714079854d01ca 0x2fc09f40398162) (w 0xe60a080390e92 0x8fc023c08b026d 0x14606d80d511ba 0x5dc05189390d91)) (q (w 0x125c09b896702aa 0x144004854d027e 0x37a004c1570072 0x157c03f403981aa) (w 0xc0c3a18285027e 0xe418580518e92 0x268404140098012 0x17941b180ea80af)))) (q (q (q (w 0xb202dc751092e 0x11c02d402d847e 0x744167405b805a 0x2554063826d0ab2) (w 0x62c05d4069832a 0x5dc021834f01f6 0x8a42cf80690d7e 0xa1404d813f0abe)) (q (w 0xe4c04c8941006a 0x1443a884970606 0x55c1e883410e8e 0x8c004805b0616) (w 0x1d0418580468013 0x1c01680090ed6 0xe5c54d825a8013 0x1d3c014802f0d7e))) (q (q (w 0x1c143518747000e 0x1ca011c7490eb2 0x1c1435181c503c6 0x139c12582ca8053) (w 0x7341358623146e 0xbe4c1807902ca 0x189c00a805902c9 0xbc1c486610cba)) (q (w 0x4f401180e1005f 0x24e41fd82370992 0xd0421e80b50e92 0x125c351874702ae) (w 0x1d64003874f0e0a 0x9b415082248047 0x123c30880a4808f 0xa44d38765092a))))) (q (q (q (q (w 0x35428e851f0702 0x11c0608157006a 0x1a8c38289410726 0xa6003874f0e8e) (w 0xc340dc86010c85 0x1640e6891504d6 0xb6c2ae808280a3 0x121c00a84b51342)) (q (w 0x8dc014856d00a2 0xe4c0238157006a 0x1a8c38284971282 0x1794003874f0e8e) (w 0x56003874f092e 0x154125806d0229 0x18ac51b857700b2 0x110c1f2861b0d16))) (q (q (w 0x543a4839506ca 0x8dc3a885e5006a 0x55c1a087590046 0x1c1424b86a30e8e) (w 0x10aa00ac0070e9e 0xfe42ce83e500ae 0x8dc3d282290faa 0x543ac855f001e)) (q (w 0x1d3c3a38705092e 0x105c2d94015800e 0xe042f5882f0192 0x22453c81c50a42) (w 0x1ec414c80d50292 0x8d2011c0070fe2 0x284256402982ee 0xf400540358912)))) (q (q (q (w 0x1b3c0bb8029006a 0x1c5418580b50046 0x55c00a80c1000e 0x2a6c037400b8012) (w 0xfec01589fb158a 0xc2c24682348047 0x172c2a885d88053 0x24e4264813d005e)) (q (w 0x8c36781770052 0xfec35687b10682 0x3e2011c0070ff2 0x22457a899b14f2) (w 0x1ec414c802b0292 0x9ac1f1402f887a 0xa140bf856d146e 0xc0449c87850272))) (q (q (w 0xbc36781770052 0x1fe400587c30046 0x55c1a086ad0e2a 0x2e0038009002a) (w 0x21401b80330009 0xd04069878f0a1e 0x8e0318084800b 0x2d40c4802982ee)) (q (w 0xd040698709050a 0xd8c07b808e805f 0xce06a86d10bca 0x18c029804f0d65) (w 0x5dc04281330362 0x28c01380b50066 0x30401786530136 0x14475834101a6)))))) (q (q (q (q (q (w 0x125c18080190616 0x24e40aa8022805f 0x125c384870f050a 0x1dfa011c34101a6) (w 0xd0406986c90052 0x24e40aa82d68067 0x26c05180270066 0x1401780230ca6)) (q (w 0x23ac25b83010616 0x2c24b80d30032 0x1600480150682 0x28c14280290d81) (w 0x1dd418086530ebe 0x1d0438380d30616 0x143b586a50ec6 0x161a080070012))) (q (q (w 0x153424b89b70451 0x26047806b06c6 0x14005c0870081 0x36c0a08008800b) (w 0x54c06a814d0616 0x1400380030e8a 0x36c01d80c48013 0x13405440158012)) (q (w 0x1ffa013c1530047 0x70c0eb877f00ca 0xa5c24b82fd046e 0x2ac053804500e2) (w 0x39c00d85b5004e 0x1c004824d02a6 0x6e00a8005029a 0x46400d80cf04f9)))) (q (q (q (w 0x54002814d0012 0xf6c09582ee8013 0x140a68007049a 0x94002c009002a) (w 0x140f4801f0013 0x6e0b380a6802b 0x8a407683630745 0x173c1fd802b01aa)) (q (w 0x39c3e7801b0f22 0x1c3fd800d1046 0x22006c0050e3e 0x3c411401b81ce) (w 0x24006801b0f9e 0x3fc00280150e3e 0x68407a4005800a 0x974087812f0022))) (q (q (w 0x12404e4009810a 0x2541a98293020a 0x360028279005a 0x3600682790131) (w 0x22007c1710e89 0x254183801183b6 0x1c0a9800f005a 0x1c0a9800f0eee)) (q (w 0x1400ac00f043e 0x6e003800d02a6 0x1244dd83f30061 0x19c15b809304ba) (w 0x50417e8743049a 0x2543a2827f0e92 0x54a00fc007005a 0x25418380070022))))) (q (q (w 0x7c3bb801f005a 0x3400d801f043e 0x1d0a006c0050072 0x8400b8303012e) (w 0xb6411a4011800e 0x9fc0078017819a 0x14003874f0022 0x1e7a00dc0d70023)) (q (w 0x24641838b35058e 0x76c091401f82a6 0x7c06683070043 0x30400380d500ea) (w 0x7e5be8019171e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,954862085170012225),(2,136351656493153),(3,1744998),(4,36557563113153164143038570109835059244),(5,181),(6,9150404814659507920998),(7,864790094702878772),(8,9150404814656286539828),(9,900820542130692198),(10,475423382983152794458613612629),(11,810732052009091116),(12,12214247431),(13,9150454355355658821734),(14,1581239),(15,4077239754321837718242386357518389),(16,524944611737891265354192650293),(17,10201243713),(28,13490266214),(31,116560380166240),(37,12953510069),(38,5704785945),(46,247727119315263513),(47,136351723749429),(48,18777536178403568265419683745281286164),(59,120409074098354),(62,1482796),(74,11678261344),(79,382836206574133256),(80,15570935852),(88,118210990227558),(96,15638012006),(102,10805780576),(104,12550856854),(106,1859686),(110,2039910),(113,100616656453734),(116,12282306662),(127,16644571256),(130,12953575568),(143,990897481406218293),(166,1116998271979233344),(169,14228652116),(205,190),(221,105556404969513),(228,12953452640),(233,14227611673),(237,8154415749265821212736),(239,100616656707686),(240,8781695138456392818790),(249,12953329760),(250,12080578612),(262,954873085051469896),(273,12080128045),(277,954868685393428505),(281,15973441719),(287,16040452198),(294,116561118437488),(321,103),(326,34156176199681595496611846),(337,14832853088),(346,14832738400),(375,62129789337645),(481,1786060),(502,6107602964),(515,114912723607648),(601,12282405017),(618,120960239009888),(808,64684615336002862709121049),(955,12886425653),(1013,136354073247864),(1050,725141668923932745),(1095,12148162713),(1161,328785314464317460),(1168,328785314934104084),(1434,105563317248024),(1470,105565197238312),(1479,105565330522165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x1841f6809f0519 0x96051802b00ba 0x1e5c012811f0d89 0x1c0a9879503b6) (w 0x645be8b8f060e 0x6c00f8007049a 0x2c002800d0022 0x3615a87ea8017)) (q (w 0x66c08284070fd5 0x1426a80050016 0x41404681c88023 0x7cc151819b09aa) (w 0x640f980108033 0x1400c800d000a 0x1600580ff0016 0x8fc0f0400b803a))) (q (q (w 0x2c4328400d81aa 0xc0a686c503be 0x1c0a9800f000a 0x8ac35d40118016) (w 0x1dc05083c28033 0xc2c0ed8001055a 0x1c0a9800f0032 0x4404a8039060e)) (q (w 0x3c00280c1001a 0x36003800b02a6 0x1ddc00488350499 0x125c0a681db0616) (w 0x8340a9800f0006 0x26003800b001a 0x46003801502a5 0x55400080bd01a1)))) (q (q (q (w 0x28c49081db1226 0x2cd40a9800f03a6 0x83400480110032 0x54c0078005001a) (w 0x38a000c0070016 0x5a004c0130086 0x1d1411180070006 0xe001814c801b)) (q (w 0x33418380070041 0x1c005800d0006 0x600280010012 0x1c0a980230299) (w 0x1400080e90096 0x15b4119877a8007 0x1f40dd82ef0606 0x3a40038019007e))) (q (q (w 0x54c0018023000a 0x400280070096 0x600280010966 0x14000805f03e9) (w 0x13444786da8007 0x43fd800b0f52 0x1400182a9000e 0x28301ba)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h28 h30 h44 h52 h58 h62 h63 h64 h66 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4141,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1017 u92 92),Z2031,Z3357⟩,⟨(R u71 Z362 71),Z1203,Z2275,Z3754⟩,⟨(R Z596 u92 92),(R u62 (R u30 Z1507 30) 62),(R Z2589 u122 122),(R (R Z3979 u14 14) u63 63)⟩,⟨Z801,Z1765,Z2863,Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4161 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u30 Z1094 30),Z2117,Z3469⟩,⟨Z450,(R u57 Z1250 57),Z2359,Z3901⟩,⟨Z685,Z1581,(R Z2644 u123 123),(R Z3998 u63 63)⟩,⟨Z875,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2926 57),Z4072⟩⟩,⟨⟨Z186,(R u7 Z1137 7),Z2188,Z3599⟩,⟨Z496,(R (R Z1339 u94 94) u122 122),Z2435,Z3943⟩,⟨(R u7 Z722 7),Z1606,(R u37 Z2706 37),Z4017⟩,⟨(R u66 Z910 66),(R u101 Z1895 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4104⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1175 71),Z2256,Z3651⟩,⟨Z546,(R u30 Z1449 30),(R u57 Z2497 57),(R Z3961 u14 14)⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R u62 Z2770 62),Z4035⟩,⟨Z961,Z1957,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4146 u63 63),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R Z1021 u92 92),Z2055,Z3385⟩,⟨(R u71 Z368 71),Z1213,(R u101 Z2311 101),Z3818⟩,⟨Z615,(R u62 (R u30 Z1515 30) 62),(R Z2593 u122 122),Z3983⟩,⟨Z806,Z1791,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4058⟩⟩,⟨⟨Z160,Z1108,Z2135,Z3488⟩,⟨(R u66 Z477 66),(R u121 Z1265 121),Z2370,Z3909⟩,⟨Z696,Z1585,Z2677,Z4002⟩,⟨(R Z885 u2 2),Z1861,(R u121 Z2942 121),Z4076⟩⟩,⟨⟨(R u66 Z285 66),(R u7 Z1148 7),(R (R Z2195 u44 44) u171 171),Z3608⟩,⟨Z509,(R (R Z1362 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3948⟩,⟨(R u71 Z736 71),(R u30 Z1620 30),(R u37 Z2719 37),Z4022⟩,⟨Z919,(R u37 Z1907 37),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4108⟩⟩,⟨⟨(R u71 Z321 71),Z1187,Z2260,Z3666⟩,⟨Z557,Z1485,(R u121 Z2516 121),(R Z3965 u14 14)⟩,⟨Z785,Z1726,(R (R (R Z2800 u117 117) u120 120) u126 126),Z4040⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z3319,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4150,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R Z1044 u5 5),(R u57 Z2070 57),Z3417⟩,⟨(R u1 Z389 1),Z1225,(R u62 Z2332 62),Z3824⟩,⟨Z629,Z1554,(R (R Z2617 u52 52) u179 179),Z3988⟩,⟨(R u1 Z827 1),(R (R Z1817 u67 67) u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4062⟩⟩,⟨⟨(R Z164 u2 2),Z1118,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3501⟩,⟨(R u66 Z481 66),Z1288,(R Z2380 u126 126),Z3925⟩,⟨(R Z703 u94 94),Z1590,Z2687,Z4007⟩,⟨(R u66 Z902 66),(R u37 Z1873 37),(R u57 Z3001 57),Z4085⟩⟩,⟨⟨(R u66 Z291 66),(R u71 Z1161 71),(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z525,(R (R Z1366 u28 28) u155 155),(R (R Z2482 u111 111) u128 128),Z3952⟩,⟨(R u71 Z748 71),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u62 Z2755 62),Z4026⟩,⟨Z928,(R u101 Z1932 101),(R u62 Z3166 62),(R Z4113 u63 63)⟩⟩,⟨⟨Z334,Z1194,Z2264,Z3690⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1495 u94 94) u125 125),Z2560,(R Z3970 u14 14)⟩,⟨Z791,(R Z1737 u2 2),Z2810,Z4044⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z3323,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4155,(R u66 Z87 66),(R u66 Z87 66)⟩,(R (R (R Z1075 u69 69) u81 81) u117 117),Z2086,Z3427⟩,⟨(R Z410 u137 137),(R u57 Z1239 57),(R u62 Z2343 62),Z3868⟩,⟨Z679,Z1565,Z2626,Z3992⟩,⟨Z865,Z1825,(R u57 Z2922 57),Z4068⟩⟩,⟨⟨(R u66 Z182 66),(R Z1127 u94 94),(R Z2168 u122 122),Z3524⟩,⟨Z485,Z1322,Z2389,(R Z3939 u14 14)⟩,⟨(R u7 Z710 7),Z1595,(R Z2694 u120 120),Z4011⟩,⟨(R u66 Z906 66),(R u37 Z1885 37),(R u57 Z3014 57),(R Z4095 u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1169 71),Z2252,Z3642⟩,⟨(R (R Z540 u67 67) u73 73),(R (R Z1391 u92 92) u123 123),(R Z2487 u128 128),(R Z3956 u120 120)⟩,⟨Z765,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2765,(R Z4030 u120 120)⟩,⟨Z943,(R u101 Z1936 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4117⟩⟩,⟨⟨(R u7 Z342 7),Z1199,Z2268,Z3706⟩,⟨Z581,(R u30 Z1501 30),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3974 u14 14)⟩,⟨Z797,(R u66 Z1754 66),Z2850,(R Z4049 u63 63)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2025,Z3328,(R Z4136 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1018 u92 92),Z2033,Z3359⟩,⟨(R u71 Z364 71),Z1206,(R u37 Z2278 37),Z3756⟩,⟨(R Z597 u92 92),(R u62 (R u30 Z1509 30) 62),Z2590,Z3980⟩,⟨Z802,Z1773,Z2869,Z4055⟩⟩,⟨⟨⟨Z141,(R Z4162 u120 120),Z141,Z141⟩,Z1103,Z2122,Z3470⟩,⟨Z456,(R u57 Z1251 57),Z2362,Z3903⟩,⟨Z687,Z1582,(R Z2646 u123 123),Z3999⟩,⟨Z877,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2927 57),Z4073⟩⟩,⟨⟨Z187,(R u7 Z1139 7),(R (R Z2191 u44 44) u171 171),Z3603⟩,⟨Z499,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2439,Z3944⟩,⟨(R u7 Z723 7),(R u30 Z1608 30),(R u37 Z2712 37),Z4018⟩,⟨(R Z912 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4105⟩⟩,⟨⟨(R u7 Z316 7),Z1182,Z2257,Z3661⟩,⟨Z547,(R u30 Z1450 30),(R u57 Z2499 57),(R Z3962 u14 14)⟩,⟨Z778,Z1712,(R u62 Z2771 62),Z4036⟩,⟨(R (R Z964 u67 67) u81 81),Z1958,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4147,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R Z1022 u92 92),(R Z2060 u120 120),Z3386⟩,⟨(R u71 Z369 71),Z1219,(R (R Z2325 u111 111) u125 125),Z3820⟩,⟨(R (R Z620 u5 5) u14 14),(R u62 (R u30 Z1518 30) 62),Z2594,Z3984⟩,⟨(R u1 Z814 1),Z1799,(R (R Z2882 u52 52) u184 184),Z4059⟩⟩,⟨⟨Z161,Z1109,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3491⟩,⟨Z478,(R u121 Z1268 121),Z2373,Z3918⟩,⟨(R Z699 u94 94),Z1586,Z2681,Z4003⟩,⟨(R Z887 u2 2),Z1866,(R u121 Z2943 121),(R Z4078 u63 63)⟩⟩,⟨⟨Z287,(R u7 Z1149 7),(R (R Z2217 u111 111) u123 123),Z3610⟩,⟨Z512,(R (R Z1363 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3949⟩,⟨(R u71 Z739 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2722 u181 181),Z4023⟩,⟨Z921,(R u37 Z1910 37),(R u62 (R u57 Z3110 57) 62),Z4109⟩⟩,⟨⟨(R u71 Z330 71),Z1189,Z2261,Z3668⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1487,Z2541,(R Z3966 u14 14)⟩,⟨Z787,Z1729,(R (R (R Z2801 u117 117) u120 120) u126 126),Z4041⟩,⟨Z973,(R u37 (R u7 Z1974 7) 37),Z3320,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z4152 u63 63),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R Z1046 u5 5),(R u57 Z2074 57),Z3420⟩,⟨(R u1 Z395 1),(R Z1231 u120 120),(R u62 Z2335 62),Z3825⟩,⟨Z635,Z1558,(R (R Z2618 u52 52) u179 179),Z3989⟩,⟨(R u1 Z830 1),Z1818,(R u57 Z2919 57),(R Z4064 u63 63)⟩⟩,⟨⟨(R u66 Z178 66),(R Z1123 u94 94),(R Z2164 u122 122),Z3506⟩,⟨Z482,(R u30 Z1293 30),(R Z2381 u126 126),Z3927⟩,⟨(R Z704 u94 94),Z1591,Z2688,Z4008⟩,⟨Z903,(R u37 Z1879 37),(R u57 Z3002 57),Z4087⟩⟩,⟨⟨Z293,(R u71 Z1163 71),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨Z526,(R Z1388 u92 92),(R (R Z2484 u111 111) u128 128),Z3953⟩,⟨(R Z754 u111 111),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u62 Z2758 62),Z4027⟩,⟨Z932,(R u101 Z1933 101),(R u62 (R u30 Z3167 30) 62),Z4114⟩⟩,⟨⟨(R u7 Z339 7),Z1195,Z2265,Z3691⟩,⟨Z573,(R (R Z1496 u94 94) u125 125),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3971 u14 14)⟩,⟨Z794,Z1750,Z2813,Z4045⟩,⟨(R (R Z993 u52 52) u148 148),Z2011,Z3324,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4157 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R u121 Z2093 121),Z3443⟩,⟨Z440,(R u57 Z1242 57),(R u62 Z2346 62),Z3895⟩,⟨Z680,(R Z1577 u63 63),Z2627,Z3993⟩,⟨Z866,Z1831,(R u57 Z2923 57),Z4069⟩⟩,⟨⟨(R u66 Z183 66),(R Z1128 u94 94),(R Z2169 u122 122),Z3545⟩,⟨(R u66 Z486 66),(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2406 u63 63),Z3940⟩,⟨(R u7 Z713 7),Z1597,(R Z2696 u120 120),(R Z4013 u120 120)⟩,⟨(R u66 Z907 66),(R u37 (R Z1888 u5 5) 37),(R u57 Z3015 57),Z4097⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1171 71),Z2253,Z3644⟩,⟨(R (R Z541 u67 67) u73 73),(R (R Z1392 u92 92) u123 123),Z2488,Z3957⟩,⟨Z768,(R u37 (R u1 Z1666 1) 37),Z2766,Z4031⟩,⟨Z948,(R u101 Z1937 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4118⟩⟩,⟨⟨(R u7 Z343 7),Z1200,Z2269,Z3746⟩,⟨(R Z593 u92 92),(R u30 Z1502 30),Z2573,(R Z3975 u14 14)⟩,⟨Z798,(R u66 Z1756 66),(R (R Z2855 u117 117) u120 120),Z4050⟩,⟨Z999,Z2028,Z3351,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4143 u120 120),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1019,Z2034,Z3382⟩,⟨(R u71 Z365 71),Z1209,(R Z2299 u173 173),Z3813⟩,⟨(R Z598 u92 92),(R u30 Z1511 30),(R Z2591 u122 122),Z3981⟩,⟨Z803,Z1787,Z2875,Z4056⟩⟩,⟨⟨⟨Z158,(R (R Z4164 u63 63) u120 120),Z158,Z158⟩,Z1105,Z2124,Z3471⟩,⟨(R (R Z461 u2 2) u14 14),(R u57 Z1253 57),Z2366,Z3905⟩,⟨Z691,Z1583,Z2675,Z4000⟩,⟨Z879,Z1848,(R u57 Z2928 57),Z4074⟩⟩,⟨⟨Z247,(R u7 Z1141 7),(R (R Z2193 u44 44) u171 171),Z3604⟩,⟨Z500,Z1341,Z2444,Z3945⟩,⟨(R u7 Z725 7),(R u30 Z1609 30),(R u37 Z2714 37),Z4019⟩,⟨Z917,Z1905,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4106⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1183,Z2258,Z3663⟩,⟨Z548,(R u30 Z1452 30),(R u57 Z2503 57),(R Z3963 u14 14)⟩,⟨(R Z779 u14 14),Z1723,Z2776,Z4038⟩,⟨(R (R Z966 u67 67) u81 81),(R u37 (R u7 Z1962 7) 37),Z3317,(R Z4124 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4148,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,Z1034,Z2064,Z3388⟩,⟨(R u71 Z370 71),Z1220,Z2329,Z3821⟩,⟨(R (R Z621 u5 5) u14 14),(R u30 (R Z1521 u14 14) 30),(R (R Z2615 u52 52) u179 179),Z3985⟩,⟨(R u1 Z819 1),(R (R Z1813 u67 67) u97 97),(R (R Z2883 u64 64) u184 184),Z4060⟩⟩,⟨⟨(R Z162 u2 2),Z1112,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3495⟩,⟨Z479,(R u121 Z1274 121),(R Z2376 u126 126),Z3921⟩,⟨(R Z701 u94 94),Z1588,Z2682,Z4005⟩,⟨(R Z889 u2 2),Z1868,(R u121 Z2944 121),Z4079⟩⟩,⟨⟨Z289,(R Z1151 u151 151),(R (R Z2219 u111 111) u123 123),Z3611⟩,⟨Z515,(R (R Z1364 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3950⟩,⟨(R u71 Z742 71),Z1640,Z2753,Z4024⟩,⟨Z922,(R u37 Z1911 37),(R u62 (R u57 Z3111 57) 62),(R Z4110 u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z1191,Z2262,Z3670⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1490,Z2547,(R Z3968 u14 14)⟩,⟨Z788,(R Z1734 u2 2),Z2806,Z4042⟩,⟨Z976,(R u101 (R u71 Z1988 71) 101),Z3321,(R Z4130 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4153,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,Z1051,(R u57 Z2076 57),Z3424⟩,⟨(R u1 Z396 1),(R Z1233 u120 120),Z2340,Z3854⟩,⟨(R (R Z647 u69 69) u73 73),Z1559,(R (R Z2619 u52 52) u179 179),Z3990⟩,⟨(R Z833 u145 145),Z1819,(R u57 Z2920 57),Z4065⟩⟩,⟨⟨(R u66 Z179 66),(R Z1124 u94 94),(R Z2166 u122 122),Z3519⟩,⟨(R u66 Z483 66),(R u30 Z1305 30),Z2383,(R Z3931 u120 120)⟩,⟨Z705,Z1592,Z2689,Z4009⟩,⟨(R u66 Z904 66),(R u37 Z1880 37),(R u57 Z3003 57),Z4089⟩⟩,⟨⟨(R u7 Z303 7),(R u71 Z1165 71),Z2250,Z3635⟩,⟨Z529,(R (R Z1389 u92 92) u123 123),(R (R Z2485 u111 111) u128 128),Z3954⟩,⟨Z758,(R (R Z1656 u94 94) u128 128),Z2760,Z4028⟩,⟨Z935,(R u101 Z1934 101),(R u62 (R u30 Z3168 30) 62),Z4115⟩⟩,⟨⟨(R u7 Z340 7),Z1197,Z2266,Z3696⟩,⟨Z577,(R (R Z1497 u94 94) u125 125),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3972 u14 14)⟩,⟨Z795,Z1752,(R Z2831 u63 63),(R Z4046 u120 120)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2022,Z3325,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4158 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u30 Z1087 30),(R u121 Z2096 121),Z3445⟩,⟨Z443,(R u57 Z1245 57),(R Z2351 u14 14),(R Z3897 u14 14)⟩,⟨Z682,(R Z1578 u63 63),(R Z2641 u123 123),(R Z3995 u120 120)⟩,⟨Z868,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2924 57),Z4070⟩⟩,⟨⟨Z184,Z1129,Z2170,Z3546⟩,⟨Z493,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2407 u63 63),Z3941⟩,⟨(R u7 Z714 7),Z1598,(R Z2698 u120 120),Z4014⟩,⟨Z908,(R u101 Z1889 101),Z3052,(R Z4101 u63 63)⟩⟩,⟨⟨(R u7 Z311 7),(R u71 Z1172 71),Z2254,Z3645⟩,⟨(R Z544 u67 67),(R Z1393 u123 123),(R u57 Z2490 57),(R Z3959 u63 63)⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),(R u62 Z2767 62),(R Z4033 u63 63)⟩,⟨Z950,(R u101 Z1939 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4120⟩⟩,⟨⟨(R u7 Z344 7),Z1201,Z2271,Z3752⟩,⟨Z594,(R u62 (R u30 Z1504 30) 62),Z2579,(R (R Z3976 u14 14) u120 120)⟩,⟨Z799,(R u66 Z1757 66),(R (R Z2856 u117 117) u120 120),Z4051⟩,⟨Z1008,Z2029,Z3352,(R Z4139 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4144,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R Z1020 u92 92),Z2052,Z3384⟩,⟨(R u71 Z366 71),Z1210,(R u101 Z2307 101),Z3816⟩,⟨Z599,(R u62 (R u30 Z1513 30) 62),(R Z2592 u122 122),Z3982⟩,⟨Z804,Z1788,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4057⟩⟩,⟨⟨⟨Z159,(R Z4166 u63 63),Z159,Z159⟩,Z1106,Z2126,Z3475⟩,⟨(R (R Z465 u2 2) u14 14),(R u57 Z1254 57),Z2368,Z3907⟩,⟨Z693,Z1584,Z2676,Z4001⟩,⟨Z882,Z1852,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4075 u120 120)⟩⟩,⟨⟨(R u66 Z284 66),(R u7 Z1146 7),(R (R Z2194 u44 44) u171 171),Z3606⟩,⟨Z503,Z1358,Z2450,Z3946⟩,⟨(R u71 Z733 71),Z1614,(R u37 Z2716 37),Z4020⟩,⟨Z918,(R u37 Z1906 37),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4107⟩⟩,⟨⟨(R u71 Z320 71),Z1186,Z2259,Z3665⟩,⟨Z551,(R Z1473 u157 157),(R u57 Z2506 57),(R Z3964 u14 14)⟩,⟨(R Z782 u14 14),Z1724,Z2798,Z4039⟩,⟨(R (R Z969 u67 67) u81 81),(R u37 (R u7 Z1971 7) 37),Z3318,(R Z4125 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z4149 u120 120),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,Z1041,(R u57 Z2067 57),Z3390⟩,⟨Z386,Z1222,Z2330,Z3823⟩,⟨Z628,Z1553,(R (R Z2616 u52 52) u179 179),Z3987⟩,⟨(R u1 Z821 1),(R (R Z1814 u67 67) u97 97),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4061 u120 120)⟩⟩,⟨⟨(R Z163 u2 2),Z1114,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3500⟩,⟨(R u66 Z480 66),(R (R Z1282 u73 73) u81 81),(R Z2378 u126 126),Z3923⟩,⟨(R Z702 u94 94),Z1589,Z2683,Z4006⟩,⟨Z901,Z1869,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4082⟩⟩,⟨⟨(R u66 Z290 66),(R u71 Z1158 71),(R Z2220 u123 123),Z3613⟩,⟨Z519,(R (R Z1365 u28 28) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3951⟩,⟨(R u71 Z745 71),(R (R Z1653 u92 92) u94 94),Z2754,Z4025⟩,⟨Z926,(R u37 Z1913 37),(R u62 (R u57 Z3112 57) 62),Z4111⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1193,Z2263,Z3689⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1494 u94 94),Z2551,(R Z3969 u14 14)⟩,⟨Z790,(R Z1735 u2 2),Z2807,Z4043⟩,⟨Z982,(R u101 (R u71 Z1997 71) 101),Z3322,(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4154 u120 120),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R (R (R Z1072 u69 69) u81 81) u117 117),(R u57 Z2080 57),Z3425⟩,⟨(R u1 Z398 1),Z1235,(R u62 Z2341 62),Z3866⟩,⟨(R (R Z651 u69 69) u73 73),Z1564,Z2624,Z3991⟩,⟨Z864,Z1822,(R u57 Z2921 57),Z4067⟩⟩,⟨⟨(R u66 Z181 66),(R Z1126 u94 94),(R Z2167 u122 122),Z3521⟩,⟨(R u66 Z484 66),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2386,(R Z3937 u63 63)⟩,⟨(R u7 Z707 7),Z1594,Z2693,Z4010⟩,⟨Z905,(R u37 Z1883 37),(R u57 Z3013 57),Z4091⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1167 71),Z2251,Z3641⟩,⟨Z538,(R (R Z1390 u92 92) u123 123),(R (R Z2486 u111 111) u128 128),Z3955⟩,⟨Z764,(R (R Z1657 u92 92) u128 128),(R u62 Z2764 62),Z4029⟩,⟨Z940,(R u101 Z1935 101),(R u62 (R u30 Z3178 30) 62),Z4116⟩⟩,⟨⟨(R u7 Z341 7),Z1198,Z2267,Z3701⟩,⟨Z579,(R (R Z1498 u94 94) u125 125),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3973 u14 14)⟩,⟨Z796,(R u66 Z1753 66),(R Z2832 u63 63),Z4047⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2023,Z3327,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4159,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u30 Z1091 30),(R u121 Z2102 121),Z3446⟩,⟨Z444,(R u57 Z1248 57),Z2356,Z3899⟩,⟨Z683,Z1580,(R Z2642 u123 123),Z3996⟩,⟨Z871,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2925 57),Z4071⟩⟩,⟨⟨Z185,(R u7 Z1135 7),Z2181,Z3550⟩,⟨Z494,(R (R Z1338 u92 92) u122 122),(R Z2408 u63 63),Z3942⟩,⟨(R u7 Z716 7),Z1600,(R Z2699 u120 120),(R Z4016 u63 63)⟩,⟨(R u66 Z909 66),(R u101 Z1891 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4103⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1174 71),Z2255,Z3647⟩,⟨(R (R Z545 u67 67) u73 73),Z1447,(R u57 Z2493 57),(R Z3960 u14 14)⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),(R u62 Z2768 62),Z4034⟩,⟨Z952,(R u101 Z1940 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4121⟩⟩,⟨⟨(R Z360 u136 136),Z1202,Z2274,Z3753⟩,⟨(R Z595 u92 92),(R u30 Z1505 30),(R Z2588 u122 122),(R Z3977 u14 14)⟩,⟨Z800,(R u66 Z1758 66),Z2862,Z4053⟩,⟨Z1012,Z2030,Z3353,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
