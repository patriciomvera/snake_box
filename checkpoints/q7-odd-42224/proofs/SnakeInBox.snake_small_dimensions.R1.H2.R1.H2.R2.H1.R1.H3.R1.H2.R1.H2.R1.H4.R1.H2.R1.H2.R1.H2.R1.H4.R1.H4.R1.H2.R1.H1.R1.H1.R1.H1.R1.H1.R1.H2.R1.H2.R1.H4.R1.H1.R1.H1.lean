import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2072467 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 140200686117051) (lf 3514795) (lf 141839281831940)) (node (lf 10330573011789929414664) (lf 990910679573217476) (lf 3424615) (lf 10330573011789929414664)) (node (lf 8338730055520019054755) (lf 140202833862871) (lf 116560447045686) (lf 8338730055520019054755)) (node (lf 106114751783081) (lf 1007735) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 95118293049477) (lf 106115691389105) (lf 3408169) (lf 95118293049477)) (node (lf 88521223397525) (lf 999917328870719638) (lf 3441021) (lf 88521223397525)) (node (lf 127005338427555) (lf 8302034753247350751392) (lf 117660629778496) (lf 127005338427555)) (node (lf 11437512784544503578662) (lf 8523800679) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 10403094675) (lf 181426532859980) (lf 3375425) (lf 10403094675)) (node (lf 10671579287) (lf 14564368537) (lf 92369446043676) (lf 10671579287)) (node (lf 102816082665643) (lf 1044962122311188646) (lf 126458870415456) (lf 102816082665643)) (node (lf 12953526441) (lf 16980599019) (lf 12953526441) (lf 12953526441))) (node (node (lf 117108525703317) (lf 6510223377) (lf 3424597) (lf 117108525703317)) (node (lf 123708011454623) (lf 139103053766813) (lf 123156577386536) (lf 123708011454623)) (node (lf 12819243183) (lf 8389501005) (lf 12819243183) (lf 12819243183)) (node (lf 483357) (lf 69826438225983) (lf 483357) (lf 483357)))) (node (node (node (lf 10000343173) (lf 140200686117039) (lf 3244303) (lf 10000343173)) (node (lf 6789122479188201341064) (lf 990910679573102740) (lf 3408241) (lf 6789122479188201341064)) (node (lf 3020234789) (lf 140202699612319) (lf 126456051843126) (lf 3020234789)) (node (lf 106114751733905) (lf 1007699) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1433745) (lf 106115624272048) (lf 3522857) (lf 1433745)) (node (lf 720662262378037388) (lf 6510288983) (lf 3441023) (lf 720662262378037388)) (node (lf 1035923583082487970) (lf 15772475619) (lf 138551351017536) (lf 1035923583082487970)) (node (lf 105015777091735) (lf 7986798647) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 1677893651) (lf 15705260236) (lf 3522881) (lf 1677893651)) (node (lf 14966579351) (lf 14832853203) (lf 105563585773596) (lf 14966579351)) (node (lf 1053937981860438178) (lf 860263) (lf 2080894) (lf 1053937981860438178)) (node (lf 105015911276715) (lf 17114816699) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 30238247673875) (lf 6107603027) (lf 3359063) (lf 30238247673875)) (node (lf 106113677893777) (lf 123709890863261) (lf 100067101294636) (lf 106113677893777)) (node (lf 16040452267) (lf 1957999) (lf 16040452267) (lf 16040452267)) (node (lf 1024065) (lf 14093884496544365527102) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1122313) (lf 140200551866551) (lf 3375385) (lf 1122313)) (node (lf 7969822190145161560200) (lf 103367511405016791359471638) (lf 3506545) (lf 7969822190145161560200)) (node (lf 1368103) (lf 1144036915530088606) (lf 116560715481146) (lf 1368103)) (node (lf 12550856883) (lf 679987) (lf 12550856883) (lf 12550856883))) (node (node (lf 10805715085) (lf 5704884293) (lf 3473717) (lf 10805715085)) (node (lf 1302559) (lf 53332287332377) (lf 102264782405656) (lf 1302559)) (node (lf 10920688686960707141640) (lf 108203214782563847118798918) (lf 126458065109076) (lf 10920688686960707141640)) (node (lf 855784546461073558) (lf 1900728) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 46731190542357) (lf 14027432077) (lf 3424585) (lf 46731190542357)) (node (lf 53328528777241) (lf 1810525) (lf 1277980) (lf 53328528777241)) (node (lf 130304007577765) (lf 15638249640) (lf 130304007577765) (lf 130304007577765)) (node (lf 855786745484361882) (lf 1711436586065690716) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 100615985504407) (lf 14295916691) (lf 3539287) (lf 100615985504407)) (node (lf 123708011454609) (lf 139103053717661) (lf 117659287601196) (lf 123708011454609)) (node (lf 8781505959783715651750) (lf 140203773452463) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1564735) (lf 140204511576254) (lf 1564735) (lf 1564735)))) (node (node (node (lf 92919001391241) (lf 140200551833759) (lf 3490073) (lf 92919001391241)) (node (lf 120409073868947) (lf 999917878962176198) (lf 3187075) (lf 120409073868947)) (node (lf 10847144907794660253730) (lf 12986944728738600517664) (lf 126456320278586) (lf 10847144907794660253730)) (node (lf 303125) (lf 1859795) (lf 303125) (lf 303125))) (node (node (lf 11879587985) (lf 6912925767) (lf 3424567) (lf 11879587985)) (node (lf 6375596055) (lf 14564384981) (lf 1245208) (lf 6375596055)) (node (lf 128104984289447) (lf 131407277777063) (lf 126458199326806) (lf 128104984289447)) (node (lf 101717107875993) (lf 2056315) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 5704491029) (lf 15906611405) (lf 3195211) (lf 5704491029)) (node (lf 87046201075363972919820304) (lf 68725718556749) (lf 94569274638376) (lf 87046201075363972919820304)) (node (lf 1062944631225090188) (lf 16040943787) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1126002723126591642) (lf 16980476124) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 963857191877664914) (lf 12544200349672429617172) (lf 3440993) (lf 963857191877664914)) (node (lf 11476967587) (lf 1826911) (lf 138550008840236) (lf 11476967587)) (node (lf 4362477609) (lf 1657385143260479568) (lf 4362477609) (lf 4362477609)) (node (lf 69823216672815) (lf 3252619) (lf 69823216672815) (lf 69823216672815))))) (node (node (node (node (lf 1335429) (lf 106115691372719) (lf 3547567) (lf 1335429)) (node (lf 10330573015638421454856) (lf 990910679573217428) (lf 3457383) (lf 10330573015638421454856)) (node (lf 1351717) (lf 123710025162911) (lf 117659958689846) (lf 1351717)) (node (lf 106114751766697) (lf 974931) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 112711552966797) (lf 106115691389089) (lf 3424553) (lf 112711552966797)) (node (lf 88521223397517) (lf 1777753) (lf 3539325) (lf 88521223397517)) (node (lf 127005875298467) (lf 1013431976714764448) (lf 123158187999296) (lf 127005875298467)) (node (lf 11437512784544503578646) (lf 8523800663) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 10403111059) (lf 1794253) (lf 3440961) (lf 10403111059)) (node (lf 12819095707) (lf 15101272217) (lf 94568469331996) (lf 12819095707)) (node (lf 102815948431523) (lf 1071984270166769830) (lf 138553498501216) (lf 102815948431523)) (node (lf 12953526425) (lf 16980599003) (lf 12953526425) (lf 12953526425))) (node (node (lf 117108525670533) (lf 15034097868) (lf 3473749) (lf 117108525670533)) (node (lf 88521223381137) (lf 139103322218709) (lf 1376296) (lf 88521223381137)) (node (lf 16040468655) (lf 139104127639725) (lf 16040468655) (lf 16040468655)) (node (lf 1024059) (lf 14093884496544902529118) (lf 1024059) (lf 1024059)))) (node (node (node (lf 11074183301) (lf 140200686117023) (lf 3293455) (lf 11074183301)) (node (lf 7969714099905612644488) (lf 1761367) (lf 3441009) (lf 7969714099905612644488)) (node (lf 2751766533) (lf 140202699579551) (lf 138550679928886) (lf 2751766533)) (node (lf 797232803100295312) (lf 1007667) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 11678236816) (lf 106115624272032) (lf 3375413) (lf 11678236816)) (node (lf 990879889489084564) (lf 53332287348761) (lf 85772107743256) (lf 990879889489084564)) (node (lf 1035927981531652258) (lf 15504007331) (lf 139650862661696) (lf 1035927981531652258)) (node (lf 855785096552530086) (lf 7986667575) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 46730922074131) (lf 7315497029) (lf 3547567) (lf 46730922074131)) (node (lf 14966841503) (lf 16846135515) (lf 116558702215196) (lf 14966841503)) (node (lf 1417261) (lf 7047274537) (lf 138553901154406) (lf 1417261)) (node (lf 105015911276699) (lf 16846250171) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 30238650343447) (lf 5704933395) (lf 3424599) (lf 30238650343447)) (node (lf 123705863938193) (lf 139103322218653) (lf 102266124582956) (lf 123705863938193)) (node (lf 12819226791) (lf 8523735143) (lf 12819226791) (lf 12819226791)) (node (lf 368669) (lf 14093884494345342271550) (lf 368669) (lf 368669)))) (node (node (node (lf 22541666230281) (lf 140200551866543) (lf 3408153) (lf 22541666230281)) (node (lf 102815008792731) (lf 103367511432038939215052822) (lf 3539313) (lf 102815008792731)) (node (lf 30239321546787) (lf 1843297) (lf 117660227125306) (lf 30239321546787)) (node (lf 12282388643) (lf 2056419) (lf 12282388643) (lf 12282388643))) (node (node (lf 14026940557) (lf 5704818693) (lf 3506485) (lf 14026940557)) (node (lf 2214846487) (lf 5973385241) (lf 105563317338136) (lf 2214846487)) (node (lf 10920940888539839889416) (lf 108203214755541699262988326) (lf 139652204838996) (lf 10920940888539839889416)) (node (lf 106115288719529) (lf 1769656) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1677893637) (lf 14832738501) (lf 3457353) (lf 1677893637)) (node (lf 53328528744465) (lf 53332555817045) (lf 126454307012636) (lf 53328528744465)) (node (lf 130303739076749) (lf 1925227) (lf 130303739076749) (lf 130303739076749)) (node (lf 1126004372998078634) (lf 16980590828) (lf 1126004372998078634) (lf 1126004372998078634))) (node (node (lf 118209782161559) (lf 14698602707) (lf 3318163) (lf 118209782161559)) (node (lf 8265006124671624741008) (lf 139103053652125) (lf 123156845821996) (lf 8265006124671624741008)) (node (lf 1450033) (lf 139654017663206) (lf 1450033) (lf 1450033)) (node (lf 69823350956087) (lf 140203706269886) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 83572548509828) (lf 9371810785588483047582) (lf 3522841) (lf 83572548509828)) (node (lf 981871590655615122) (lf 999917878962176150) (lf 3219847) (lf 981871590655615122)) (node (lf 96218610196643) (lf 12986944728738332016672) (lf 138550948364346) (lf 96218610196643)) (node (lf 169328146415636) (lf 1859763) (lf 169328146415636) (lf 169328146415636))) (node (node (lf 14027202705) (lf 179227241136199) (lf 3473719) (lf 14027202705)) (node (lf 10805829783) (lf 15101272279) (lf 126454038577176) (lf 10805829783)) (node (lf 6789194545579406164104) (lf 128108608413863) (lf 138552827412566) (lf 6789194545579406164104)) (node (lf 12416639145) (lf 8523849851) (lf 12416639145) (lf 12416639145))) (node (node (lf 86321931657363) (lf 14832738445) (lf 3244363) (lf 86321931657363)) (node (lf 106113677910173) (lf 139103322218715) (lf 102265856147496) (lf 106113677910173)) (node (lf 1062946280693858444) (lf 9224444023324234498218) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9224227823600260169882) (lf 2089087) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 963870386419851410) (lf 121510599237843) (lf 3490145) (lf 963870386419851410)) (node (lf 15235063971) (lf 69825498701915) (lf 139649520484396) (lf 15235063971)) (node (lf 3288670225) (lf 1657385143260282928) (lf 3288670225) (lf 3288670225)) (node (lf 106115691405495) (lf 3350935) (lf 106115691405495) (lf 106115691405495))))) (node (node (node (node (lf 1335443) (lf 106115691372703) (lf 3162383) (lf 1335443)) (node (lf 10330573015638421438472) (lf 972894631594852500) (lf 3506535) (lf 10330573015638421438472)) (node (lf 2751766563) (lf 140202833862815) (lf 123157516910646) (lf 2751766563)) (node (lf 97318390276241) (lf 974899) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 148437157003280) (lf 106115288670369) (lf 3457321) (lf 148437157003280)) (node (lf 121506840682651) (lf 53332287348821) (lf 3359103) (lf 121506840682651)) (node (lf 127005875364007) (lf 1013431976446263456) (lf 1572928) (lf 127005875364007)) (node (lf 11437512780695877238806) (lf 8523800631) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 12013723795) (lf 1925325) (lf 3473729) (lf 12013723795)) (node (lf 14966579355) (lf 1008925627905638552) (lf 100066027552796) (lf 14966579355)) (node (lf 129205167038635) (lf 1071983720075411622) (lf 1884262) (lf 129205167038635)) (node (lf 12416524441) (lf 16980598971) (lf 12416524441) (lf 12416524441))) (node (node (lf 954846693886673028) (lf 14027423888) (lf 3490133) (lf 954846693886673028)) (node (lf 106113677893785) (lf 123709890928797) (lf 138549740404776) (lf 106113677893785)) (node (lf 11745452199) (lf 139104127393965) (lf 11745452199) (lf 11745452199)) (node (lf 532525) (lf 14093884496544902529086) (lf 532525) (lf 532525)))) (node (node (node (lf 13221666949) (lf 105015911309487) (lf 3326223) (lf 13221666949)) (node (lf 7969822190145161576596) (lf 103367511432038939215151174) (lf 3457393) (lf 7969822190145161576596)) (node (lf 95119098552483) (lf 1008928926708973726) (lf 139650191573046) (lf 95119098552483)) (node (lf 450611) (lf 811091) (lf 450611) (lf 450611))) (node (node (lf 1187857) (lf 106115624206496) (lf 3391797) (lf 1187857)) (node (lf 990879889489084556) (lf 5973401625) (lf 94568200896536) (lf 990879889489084556)) (node (lf 1384489) (lf 15772442787) (lf 123159530176596) (lf 1384489)) (node (lf 855785096552530070) (lf 15638143161) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 5704425491) (lf 14832771277) (lf 3342663) (lf 5704425491)) (node (lf 1318945) (lf 14832853147) (lf 117658213859356) (lf 1318945)) (node (lf 7315267629) (lf 860201) (lf 139653412798566) (lf 7315267629)) (node (lf 105015911211163) (lf 16846119099) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 47832447000599) (lf 14430150867) (lf 3473751) (lf 47832447000599)) (node (lf 123708011454621) (lf 139103053717709) (lf 105564659515436) (lf 123708011454621)) (node (lf 16040452263) (lf 8523735087) (lf 16040452263) (lf 16040452263)) (node (lf 1024045) (lf 140204511707358) (lf 1024045) (lf 1024045)))) (node (node (node (lf 2751602697) (lf 140200551866527) (lf 3424537) (lf 2751602697)) (node (lf 102814874558611) (lf 122610110881991) (lf 3252619) (lf 102814874558611)) (node (lf 30239724216359) (lf 53332689952801) (lf 123157785346106) (lf 30239724216359)) (node (lf 12550824099) (lf 2056403) (lf 12550824099) (lf 12550824099))) (node (node (lf 10805715081) (lf 13691822212) (lf 3522869) (lf 10805715081)) (node (lf 4228128799) (lf 6510288921) (lf 117657945423896) (lf 4228128799)) (node (lf 10920940892388331929608) (lf 128108608643239) (lf 123159664394326) (lf 10920940892388331929608)) (node (lf 106115288719513) (lf 15571026104) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 46730922074117) (lf 15906480325) (lf 3490121) (lf 46730922074117)) (node (lf 53330676293657) (lf 68725987057749) (lf 138548935098396) (lf 53330676293657)) (node (lf 792728653582860428) (lf 16040960235) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1126004372998078618) (lf 16980590812) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 118209782210711) (lf 1744981) (lf 3375457) (lf 118209782210711)) (node (lf 2617548835) (lf 9298167940976811344076) (lf 1409068) (lf 2617548835)) (node (lf 3288719401) (lf 131407344877742) (lf 3288719401) (lf 3288719401)) (node (lf 69823350956079) (lf 3195139) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 92369178402948) (lf 1581121) (lf 3178785) (lf 92369178402948)) (node (lf 981886983952621714) (lf 972895731106496662) (lf 3391869) (lf 981886983952621714)) (node (lf 100616656707747) (lf 12986944727638820388896) (lf 139650460008506) (lf 100616656707747)) (node (lf 34638307581975) (lf 1728691) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 7674638256168252833928) (lf 1753287) (lf 3506487) (lf 7674638256168252833928)) (node (lf 12819112095) (lf 14564384921) (lf 138548666662936) (lf 12819112095)) (node (lf 8560081976655523119240) (lf 1071984270166999238) (lf 139652339056726) (lf 8560081976655523119240)) (node (lf 12416639129) (lf 8523833435) (lf 12416639129) (lf 12416639129))) (node (node (lf 117108525670547) (lf 15906480269) (lf 3375445) (lf 117108525670547)) (node (lf 123705863954589) (lf 139103053766869) (lf 105564391079976) (lf 123705863954589)) (node (lf 4228243495) (lf 1941613) (lf 4228243495) (lf 4228243495)) (node (lf 532539) (lf 69826975227999) (lf 532539) (lf 532539))) (node (node (lf 1253401) (lf 121510330785941) (lf 3514795) (lf 1253401)) (node (lf 11476983971) (lf 69825498701911) (lf 102266795671606) (lf 11476983971)) (node (lf 97318524526761) (lf 1657385142991847472) (lf 97318524526761) (lf 97318524526761)) (node (lf 106115691405487) (lf 3449251) (lf 106115691405487) (lf 106115691405487))))) (node (node (node (node (lf 10872832132) (lf 140200686117047) (lf 3211535) (lf 10872832132)) (node (lf 101715094446217) (lf 990909030104334484) (lf 3375473) (lf 101715094446217)) (node (lf 3020202019) (lf 140202699612375) (lf 1490998) (lf 3020202019)) (node (lf 106114751766673) (lf 1007715) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1302673) (lf 869299194036617376) (lf 3506473) (lf 1302673)) (node (lf 121506572230805) (lf 48934106603545) (lf 3383707) (lf 121506572230805)) (node (lf 819750800968704162) (lf 1013430876934635680) (lf 126456722931776) (lf 819750800968704162)) (node (lf 105015777091751) (lf 7986798679) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 1220629) (lf 1925339) (lf 3506497) (lf 1220629)) (node (lf 12819095703) (lf 14967087323) (lf 102265050841116) (lf 12819095703)) (node (lf 129205167022243) (lf 1908841) (lf 2064508) (lf 129205167022243)) (node (lf 864792845495894168) (lf 17114816731) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 1237015) (lf 5839167571) (lf 3539285) (lf 1237015)) (node (lf 123705863938201) (lf 139103322218701) (lf 139649252048936) (lf 123705863938201)) (node (lf 12819226795) (lf 130307833036972) (lf 12819226795) (lf 12819226795)) (node (lf 532509) (lf 14093884496544902398014) (lf 532509) (lf 532509)))) (node (node (node (lf 13221798021) (lf 105015911309471) (lf 3227927) (lf 13221798021)) (node (lf 7969822190145161576584) (lf 103367511432038939215151126) (lf 3482023) (lf 7969822190145161576584)) (node (lf 95119098552453) (lf 1144037465621479582) (lf 105565599039546) (lf 95119098552453)) (node (lf 483379) (lf 811059) (lf 483379) (lf 483379))) (node (node (lf 2214731785) (lf 106115221553312) (lf 3424565) (lf 2214731785)) (node (lf 990879889489035404) (lf 6510288981) (lf 100065759117336) (lf 990879889489035404)) (node (lf 22542605918217) (lf 1892455) (lf 1736788) (lf 22542605918217)) (node (lf 828762948696850582) (lf 1900760) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1946361877) (lf 15906513101) (lf 3408201) (lf 1946361877)) (node (lf 53328528793625) (lf 14967070875) (lf 123155772080156) (lf 53328528793625)) (node (lf 130303739125925) (lf 15638257833) (lf 139654889193596) (lf 130303739125925)) (node (lf 138001528610971) (lf 2072701) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 10256777044239291965458) (lf 14698586323) (lf 3490135) (lf 10256777044239291965458)) (node (lf 106113677861009) (lf 121510330736797) (lf 116559775957036) (lf 106113677861009)) (node (lf 16040583343) (lf 140203773485287) (lf 16040583343) (lf 16040583343)) (node (lf 1024029) (lf 140204511707326) (lf 1024029) (lf 1024029)))) (node (node (node (lf 2751668233) (lf 140200551833775) (lf 3473689) (lf 2751668233)) (node (lf 120409073885339) (lf 122610110881943) (lf 3449251) (lf 120409073885339)) (node (lf 56628540153895) (lf 12986944728738600517712) (lf 1523770) (lf 56628540153895)) (node (lf 12550824083) (lf 2056371) (lf 12550824083) (lf 12550824083))) (node (node (lf 11879456905) (lf 1630279) (lf 3359031) (lf 11879456905)) (node (lf 4228112407) (lf 123709622509781) (lf 123155503644696) (lf 4228112407)) (node (lf 10920940892388331913224) (lf 131407277777095) (lf 1753174) (lf 10920940892388331913224)) (node (lf 12953526455) (lf 15571026104) (lf 12953526455) (lf 12953526455))) (node (node (lf 5704458261) (lf 13758931085) (lf 3539273) (lf 5704458261)) (node (lf 87045020344130017658339344) (lf 53332555767837) (lf 139648446742556) (lf 87045020344130017658339344)) (node (lf 1062946280693907596) (lf 15906726059) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1126004372998013082) (lf 139105000063196) (lf 1126004372998013082) (lf 1126004372998013082))) (node (node (lf 819742003801809042) (lf 12544200349672429731860) (lf 3408225) (lf 819742003801809042)) (node (lf 11208532131) (lf 8265136760400524181660) (lf 126455380754476) (lf 11208532131)) (node (lf 3288703017) (lf 139654017663150) (lf 3288703017) (lf 3288703017)) (node (lf 69823350956063) (lf 3227907) (lf 69823350956063) (lf 69823350956063)))) (node (node (node (lf 95118293082253) (lf 1441187619047604256) (lf 3309863) (lf 95118293082253)) (node (lf 1286173) (lf 999917878962077846) (lf 3416479) (lf 1286173)) (node (lf 127004935774371) (lf 123710025179297) (lf 116561118134336) (lf 127004935774371)) (node (lf 65425170161703) (lf 137454121795762) (lf 65425170161703) (lf 65425170161703))) (node (node (lf 10134659219) (lf 12101532535098593296392) (lf 3522871) (lf 10134659219)) (node (lf 14966595743) (lf 15101272277) (lf 139648178307096) (lf 14966595743)) (node (lf 8560118009301034107016) (lf 1071984270166999206) (lf 1835104) (lf 8560118009301034107016)) (node (lf 106115288604825) (lf 17114833147) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 86321931657349) (lf 794705) (lf 3391829) (lf 86321931657349)) (node (lf 106113677910169) (lf 121510733455517) (lf 117659019165736) (lf 106113677910169)) (node (lf 11879702695) (lf 8389501035) (lf 11879702695) (lf 11879702695)) (node (lf 483373) (lf 69826975096895) (lf 483373) (lf 483373))) (node (node (lf 10330573015638421454868) (lf 121510599237781) (lf 3539297) (lf 10330573015638421454868)) (node (lf 15235113123) (lf 69825498701855) (lf 105565330604086) (lf 15235113123)) (node (lf 106114751783085) (lf 1657384043480219696) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115691405471) (lf 3482023) (lf 106115691405471) (lf 106115691405471))))))
set_option maxRecDepth 524288 in
private def p2072467 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20218ac1b70b39092e22c831683af0a9c2de41a3836e081c11541a1836e080c115415b8562169205cc18702b502ce05980b90631033e059808080d7033c03580828227068408981a2831f05cc1164131849609e206cc1d701b1010602084e509b60f641ea83c10786077c2ec84d8808304c4020850b0a360b4c0db81df031e13e2169c1dd0a5109a613482d304ed09761be831507d1010602085e70a2101060988040840b06dc0c7c22f045608142c940418bba01040bb84f480830e4c02b856d0bba0f9c203819b09fa063c1ec83d50a1e13ac1e083c3036e07ac1b3822b098e097410280af008202b2203c43107fe17a21f3c10909e901d603a829c83eb07d40fb840887cb00fc03c407580ea0c3c14c43938bc612c219fc3e308d60a32150c3a30ae104ce1d0836b07c904c60988546822b015c0cd843107fe005c2538057033610cc218841908aa0ffc1588013002e0d342ca81330b22033c08a823a8263179428884b10bba13ac0c680570212066c219843108320ffc15085dd09d605dc09882b30bad04c60ce801702610a862ee84eb0212063402b819b0866115420c842b094a0fd422b858d0a32166c28983a5034606840338111002e0acc2ca83d507260e541dc83e707ca0be41b482a10b5a0cfc11b8515068e0c5411f42ff85f60bfc20340138026034c04245e9802e0d3409b45e78bba077c27745e58bba077c27a426b84d609da22bc51d07a910a6214845686db0e9408a836d034215641f245e38bba077c256456d8bba15b22d3c40b082d154606882d70562169c2a845e1802e16422efc017056a16422eec3d507b20f042edc3c30bb30d941244113822a044c0004233846609e22ebc0170101169e12f84150b4d0fee211848a84770fec11d45d586de0cf22e9c0c1008601ea0bec01f02a904761ca828280e306140be40198322043408e81af035601c4106802b0032061409d41b583f606d4113859300e215e22e4c1430b92092220ec197083a09222e8c5cf04b6055c12b82868b9f096412a8286841f024c10781d0892f064410884958792074a247c17f030e12362b0802b0126074204cc2cd079a026423ec19503b111ce1ce828688bf06340d14099879a001c04c819703b1026604c800688970ad422f402588e60092207c495081d10a6225842888a3125c228446f88fa11ba22ac47d08a9120e247848c88a7123c241440b891e114a012c40b00491026204802488bf0d3422f457f832215fa2a8c2af0aa115e60c881ac82cb06442bc412b82ca04aa1acc16906b11736043803c8abf00e42af45cb8286074a2e4c3cb03a5171e03a81ac8b8b0e5c1f842cb85960b1c1f8425b84b2096c0ab4499832210761e5814503a510161e5835507dd075e0eb802481af009406b81d7880a126420e41d183ae0e5c0e845c3831a16322e0c2cb059a07522dfc201045915ae2b5802b02fe08b22dec26704ed080e1028203005516ee08484e28b73062424d4217842e086401545b784ce0a421acc359029116d6086814302a916ce0a181008b63007c07180ae80d301a4040458986560e7a164c39507aa0f4c164858884e70a7414f8273061d16be0c182288b5b0aec14d45ab83d214aa2d4c18d0349169e23c831c8b4b0b5413b45a3871209da000c06b00d200022d0c18d0335167e0cd839104ed167615d83b28b3701b41d581a28b27061c0bf802a8adf0ad422d4437857e0eca20dc2b50b25105624b84148807100c20d409d838610da020c04101391096011815887ff0ffc2124423892e108a2a8c0510b25116e12f831c8483116c120445f81aa05e400b8137010a10942478416889b113422f451d877e0f041e2851d0aa215ba2ccc1c30b2f0af41d9459381a2164a2cac2b30b27005c042455183c2077c26b84fb0aa20d941ec441988fa10622c8c34d04be08fa2c7c073035d16361d481170341129e08b834b026511a625384688b1706440fd81d48b1309642c3c35704911616038802a8b0700e40b1802a87d70d541bb816f02d2074a062c0c5059e0c3a1f4c3eb07020fa22c0c38507160f9a230c49708c115fe2bc802b0126083c0ea4579828215e22bec1c3076515ee1b583788af308340e944fd89fa077c274421584260854015457786020fc22bac14303b115ce1e283c90a9d15860fe85608ae30bf41f3417d82fa00aa2b7c3c10786092209ec4d509ae04f4261456d83ca0774275456b8412082c015456983f606b22b3c1e9097915960f281e909f10bb60cb8195000d04f61df82ec823704340be811b0279158e10383ee8ac307fc015455f82c202f4015449b830200aa22cc3e3094a11d2203c0250482101c24d845885db0f4c1ea836305d9127e17883d4888f111c23dc47d08f5127624e849f08ed1576136829c8ab7155c2444481892e120221fc403087d129625384a48ab312a421cc497087111ae254849708d509be137839e886b100c21a446584da0a62226c49f08251036200843282b7007c0ad43fb889a00941fd840c825703f409543fd87fa1282200c40108c9155e24f849c8aab06f421bc2c107650fe622083f5894e10da000c001004a0fd424d840687ef00041fc83f68893100c22442ed85ba0bb4124442f893e117a216c00104820fdc24a845a87fb0ff421740eb893e10b206ec0eb01ba00aa2a9c0ed0459154617082f30491) (ReplayFast.packedGroup 6 0x123c0b981f10952040401480fa8203110c21181e909ca143c25e40f38036054c2af811b018605840158185039e050c247817303e2083c254819500060bb40a880f3092e048c1a88425076213ac0d3820d02020d2c02383990ab1048e0ca832b024605ba106c1af0052110c20a81e909ca023c25e41af83d2150a079c35d0036054c2af811b0186058401581850286123c0b981f1041e12a40798047041a06bc07d420d8a460834290420f84da0ae403c41af80521114241825f035e0dfa106c2a904be06bc1bf84930892100c24a80290966146427f40298052087a0d7c34d09c5046e0a1800305da02b403a82ef049103ce1ae81430036123c0b0855f02e6054c0f884a9032a000c17680af01520b4417781cf01860924015832d030a0e7c0e3826d04f60ed41a3842501e603ee2a181e90a4503ce154825f06fe121c24883f508f60c7401484b309fe02f60c6859a805303542b3401b82a607c425481950286000c176801b068e046c00e815702aa0d7407b80fb06a205f412482ef04aa02f41278029004e00f4066839101e607641cf816f014209b41088289047a0d141b4820d0a6a137c290825f035d083615180cd092a083425b85050a4601b41d5817907f1083612f83790926100c0d784b309fe01b404141af82f20dea079c195072a0f2403c828704360ae41d683e5035d02f62b0821502de073c05680bd01e505be1cf83eb02dd05f61e58355073e05be1a2826d0479054e0a1800305da0654011801f0492158410a832d00ea0f2c061857f0436059c0b7815306b5046e0a1800305da065408685b502fa008c124832d00ea059c107401b8286000c176820d021a16d40be80230036092408d8075041f030c015420d8952050c23e8497041e07ec106802b02fa03dc07d83af057208f41a0842509f2150c2a7855b82d6152a212c4250a7513e60f484eb8a4614ac0b5852688fb000c00e81430762071c111847c8953000c17683c505e20f5c253c365093b0d8c124449589ca07a426e448583d2149a23ec561003e00f40ab824f04c511c61e5839e884b07a4290425783d21492129c161091e086a03cc4710286000c176807904a60a0417780a700ea0922129c143032a000c11a825504a6095c212815701f6157c05681cf073d11c60a1800305da136c10c81d1078a0bbc0118093050209540ab859308db1494225c1e90a8d0486272844b097903f607b80fd024205f42464465877e11561e9825907a90bb604b83cd05da15d2229c0ad003e15aa13bc05704ed10fe025826a885305ec0ba82fe858f080424a41db872202840fe81d0828f051c03a40ff885e155c21f40c5885e167a03ac3cb08f900fe0c8826d0aba119403a80c5079a09bc16381db01fe00fa041c0170105105e15f845687ef042c08283f6880f0654195810d0b650cc61e3833087c70ad420b434b865a0f8a08ac18d022908fe1a5823e8663091c19841b98756121201fc399007d00660dc8018843306542e440bb843202ea133c2b104cd0fb60f484ea87c70654203438d86521752094c0fd025108fe2538429047d0e261b183d281a301b415580d08523045c1a58290870f0d8c1ec433f83f606440d54041879e01040fd822a835b07ec1e281ac8407080c2e3802a807f0a04141800d007e001a0d6c1910b16010c0d64285845208ac0c0839082d70d241b5816a844f0a541f64079850a0a0c12982348087010c03c40c1844e05c41c8408f81aa021203cc0c100f100260468009011d0ade0f78454851b0e241f1416b84720e8c15482fd051a0e1c1c6833e80f709b415b82e300f5021600b82b50109059e0b3816b020110fe2d183d088770dc410483ee872303a406d802a871f081c11582290176160a198c2c705960cc41f6433385720ed218cc26d05720a0a156c0ed045d0a461d4806d055a08e418c829107220e340d2843b06650c661d4847108da10fc22981a5071e0cca14cc2b105aa0c62064c26d057211942ae829901920a0c163830e83630eec1e8855b0af502fe2b183f3078e0c3205dc0bb017e06c2240c205087303a406d8203087111be0dd845e852f0fc414b81ac84cf099c02b85a4887b097c1a4857a88630f4424e831687ff10c41ff850e836317140d641938326048c0d844398b2608a214cc29d0532032414fc03f00ed09ce21e843908de12a42404137884610540428199026d032e14f829d04e60e7406585c686f7087c27c837a893709b414043bd877a0f8a242c06d0556166c1c8828e89030a3c1c482a0852708dc149445f869e0ec21fcc21f07f2117a223c3ed07de0be40f8831b088e087a19ec25f069a0df216ec3c305ba0f52198c20906e90a361988485090211bc254828d07120cf20d0c1c10312068410180db093608a20c4c0e9031208ba2b4c3c107a515662e782488a370b84124451980da175a28ac2bf075d105e06a8179002e097c1a68085082e1054241844308f20df410f83e10635144e136839e81a3034403f45118ab204ca287c1790bd113f61ce828289f3120c22244eb83c6143a232c2b908c9136e0ca85ca898f065c04a81d488b3097c18d4457836e0eca22ac1e70a5111360c885688877114c21d407b85020a0c0068234808b011403d4125835606b40928584880f051c08043e9882a11e219ec3a305fa0f8a0b6c341067a05b40934393889a)) (q (ReplayFast.packedGroup 6 0x1bc03d85170492078417084d080f70804038c2cb049101be0068548809f00340db804f00c314ac1df846507aa0f4c030824906c60d5c276849700cf077c28b406185960b84108808f0991013e1e7800d03ca077428b8573009e13ec1ea845507a6084424b82cb0b0d013e00681dd0a2e011c1088548808f077428b8191079e15cc26d83cf03ca079c0ee85170ae6074c02385c1009e01841ac83ef09f5018624c8248809f119417984d6808f0f3c2b983d4801b0e9428383a10a8a11bc00684e2807f0e1402b804907060acc13b4013869e138a006c3a10a8a0e942838013001a011c292812107b6105c0db8333007e0102006c3a50746011c009807d009e019c00680610572115c28582e30a09018628184170a6900361d283a300ce018418c826d05720a04006823504aa115c1ec850a80cf1484294852304da0ae4171807b0501013e03e83db074a004c13a8313056a019c03880b301ba03240378237009e106c2d385e081bb004c03e806700e202cc15c8456807f0ae406e81fb067600fa059c01307460e9403e85030a7606dc17881ad099a023e0f0851680e3018415c83190936003411a825507b2151a030c3a3074a140c29d81b7035a145c0f081df099a12042784013802614ba020c1e30a2d004e00983a30a6e019c1d28507062a14fa009c05700ce04b41d2807d070a01c40cd83e70a0e06dc1a6855109a201842a3801305a210e4020401384be005c158805707460e841c18277011e1174233846308c21294201840b090611e400985950b220c5c059823b07be0f740ba825c80e30ac402b8067074a0e0c21984190802056c13b82d100ae04b403e85470b2a141c066807080cf011c292406185aa078c00b808f0a2e019c2264049881a066a023c1e90a8e03f4024853f074601f402381e709a204cc1f3838700c2176c1ec4133870a0ffc0cd4123857614fa090c3a30a6d01ee03d825507b1047e15d82eb03ce133208dc543057614ea07ec0fd0a8e0bac080410d83ce134a080c1e709a103f6024853e811f0e0c02b82b3072609da024c2b50091020e29c83190a61011e0238019063214da024c04903320f8a037c50b0a020bc426240498a1e020c02480d502f2109c211841908f6110c10f83df063609840374083870a066c2198419011d01be0fb80d507460e940fa840f00de020a07dc2fd04e503de0c881d2818303740fd83b1027208a205bc25f06920b540d840918a22170a043c3f7048101d6066822a80e306dc0204065878a0f52030c2eb07a900ee0c485610509000e0798002803702dc03f40198a5e015c25c40038286006424b803b048a02441b9825703f6000a00cc03b048a02440a18071032a018424782c70b6a055412d810306e6000c0f8856101d202bc023850709c615140c6819b003610aa001c14300e2123c0aa80f70076055c127825b0032000c00280c102e212341c8803d015e021c032403b80e2050c00182ed049201d4049803b09c603ec292800305da050c10c81f101220654163801103f6141c2a285490b860eec288401b894a0fd42e1801b0a1903ee0f4809081e70044030c2570121004600c80710286000c1768005091e03cc00881fb036a0864032825b015d004607d8195028601c400180190122123c0aa801100c203cc081815706ba001415681c300ca02bc168810d0b42141a07dc1430032123c008852f00ae03ec25c4061858e018207dc1c3055900460a18195058e0244008806187761522008c0f30032000c002814300e2123c1768091079e03ec057806502ae0044127822d045e17342b0401181e60064001814300e2123c176809100c2055c1ae80fd0656092410c83550ac20044131803c802300441a2823709c614fc080844f0b220abc297410d87fa0f42080c55707a20b5429740fb84b60bd2079c143091e01c400c809101da03941c881fd09b60ee429f81550206055c1ae84b90a5e038e02b82d505620f4425184a1086a11842cf409180060bb404884a70a8d03760db833e8123151c045c3c507a501e60de858e80e3000c176802302a60862030c11f080d00ee03885b480530f1424f40198286065400c82bf00f20e641ca81d303b2054c0618029021a16d40c28167005500a600182ed0286065400c82bf00f20e540e9815307320b941078061007600a2030c2e5057e084c10883b301ba02bc0308201038d00ee0ca814303a6076406183110116157c0b08321007600aa045c143032a055c0aa80f702dd00a61a8851480370eec0994019841e12a40ca814300060bb400d8061058201e41cc839503a607640a980c3003200a40ab8155020603dc2aa85d30122085410085b101c60bbc0458249002205f422585230a4213fc26e85270552097c11c823e81230b040b78351075d00a6061855f02c200ac01b808b012206a42e9401982a6050c2da8019030a0854129401b80060bb400d821909b6083c0a181d100860e5404980f307920ee4254852501f604040d7802903d2153a014c02903e607a428540298052110425282a103d214ea080c193035e07a42a7855b0a7503ee254801b09b6050c0e8839500060bb410c809301e6149401181730ba216d40aa8047020603ec0f4812081f705e427040f38b261744050822c8037050c00d848f0a4a054c0a180f302b2040c00d855f0236030c0b0802b030a) (ReplayFast.packedGroup 6 0x2cc03880c901e6039c004403f807a00e401d801d0586013c0598071019207a41d180e7000614ec0398009811a002402d8006807b00e401d803d0039004e2cb8012807b013c05983a1074606440a48425057a01cc03c83b70676032a00ec00b003900ee0058039037a007201cc03b076600e415e8537074601ac2954039801600e201dc00b037a00e625981e703ca077425584ad007a12c200ec5670965004e0b283a1074614e2006c4bf074212ea005c013001600342ce853e801b00340058549008e0ecc03e801d058a14dc1d585250a0e081c0d1831f071e0fca00ec00b002610dc29f401380260c4c023800b001a00fc00e804300720c4c021852500de05f40f181ef0a2e00ec05c4039801a002c023801d00c201bc0058047001a0074030817d03c6145c100822b045200e41e483ef02c6062c1ba824501b901be10381a3045200e405f83970356057c1014061826602cc0ac81910422125c0d583ef02d204a2021c17300f6078c0f7851702e20f2410083f107de08a4115816301b60dd4123830c803b14ac2a7854d003a07bc1d484d70902143201fc00d008e004c021803f0a3a0f5422a83130326152419882f7034205b2021c061026500fe023800b0766003403e82b901aa05cc0b881e10a2e06b4041401380160ec41a78047001a010c2a4801309c60e0c29780570a8e056c29281e308ce145c201820100ea0212009c00b0762004c006851d07aa0b441e9845500160ec41a7804307660a8c1c1852f00ae09dc01f846700ee100c1b1841b0a361342021c00b0762011c1a7831307660ae4086827500fa01bc05d81e303de07b428b83c9008604e40b38109040208ac06e83f101b6090c186404383c6145c1e483b1008602fe1c78562817714a407e820703460e3c05d80be821b003403e80d50a4a054426881ad011d035628e849e808f011c10e800b07660ec400681e901aa153c08d828b00f6061409c40d5801a002c02381e903ca079c0ee85170ae603541d983d308aa0f541688137007e04f422f853f023e0bac1d3810c827b01dc01484d0826f14b417584ca81ab10dc09e849f0a85011e00583b3062601f40bc82c500de04dc10e81e903ba056428b804702fa06441088296808f0874037815902f2002c09b80d507660a8c006838307aa0b44023815304ed011e0ee851703ca05d42778211008d05e6037800b026e0ecc15c81e702f205c20c9c00b06a20ec20bcc21d03d2056424f853b074e052209bc00b07660ec41a7806f043a0a8c1a3815909c6097c06a8179002e111c09b83690313122c19e4185843a07740ac8517032208440d5833907dd05960c2854c80870f3c0f481ed0166056428f84ed0322084424b81650af207540d5812900860cd42894185874e14f20bec54b0752142a0bac501075214c20b6c5450752141a041c08302d905ce29083a70a4d05c626683a709a505be29b83a70a89020e1d4808282db14241d5853880f701ec29d4083874e140a03dc3a70a9501de2dd83e709b1002e00581bb038201dc0ac8083019201ec0ac846507aa05b427f84ed075207ac29384c9069e0b841d7824906de089c1c6416d87aa11940f281e709d2130c1d482e109ee09241a7836f071a089c1d7407b82ce079403d416789d20eac2784159877e0f2405940838016070403b808308d9054e230847908b50526242854a827303f40f4807a810711941ea83d306c6146c041413389fe0ea429340b9898a0ea4269408389a2079c292407b89fe0eac290407780160704006852b009e01ae0f281e703ba13ec26b8517007b0f141ea845507a600a6170849c8017003403e802900f6071c005801d0a8e078c0f781ed0a2e13a426183c904020ea41d584c707de0fc427b84f106de0dc41858077007a01ac0a482c702a60cdc14a83ae80d70f240ca8588807b13c418084f309b213a413684ef07ce045200ec4fb03da153a005c0290016145c008c1e30a8d002e00583c900dd002e03e807b038e00a4006813300d6080411182210a9e14340f785610752135c00f854d0022007409c81cd015a02a412c800b01710076003801d012a00f412680ac80d704cc03e807b038e00a403783f105f2151c0f7808302121304262828b0aee0c2c1d484cf09a610ec15a8017069a164c015822d005a033422c847f08f2100c228813700d617840ba823a810701f404181c682a70e6c1ce816d075a0a72041c4c707e20fbc26d8007010605041c885bf0b260c2c0a8c507075614da041c02304860e040e8848f02aa055c12d813903b6024c2a9810306ba0e4418683710516141c1d4854101c6020a09cc02302aa096c00580ae826701f403d81c70052003406e812d8402152206ec06f07e20374167830705960c240e8814101fa07bc084839108a5042626283ab099903f628583ab0a7503761f780dd03de03f4262824907520dbc26940fd883a136c003824900420514202848f02ad0376285824907520dbc2a540c98aca14a40f684ec8167145c1f682d280f700a40db846c80e30adc26a81e90991013e2d5854e8053003428e83d505a201ec014851703be078426c84c3093e13bc1f3803e805301ec006807d009e071c28e83d308aa0f540148201080a01c2014c00d0a3a0f5416884e709f604240f584d7005200fc299407b801a01f402781c70a3a0f4c22a83d506c6))) (q (q (ReplayFast.packedGroup 6 0x8b40868069020203f403f811701260e6c0e8801301f608f4027811f00ed004e0438123017a030406480b904c90036096811d045a02ec080400b8026022c00d806b001612e400681c100fa019c0f5801d00ca0f1409082d1013e09241a98355076200a41b58027068e0352013c2b100ae00242438489094a10bc01d80dd004e09e401f8107017d00a6096811a803700340e0808b01f203bc12483c300520f54047803101ee03b404c400b801a070403e809b0b3214dc0b5800b001b138c00685990972006c033801d0b7607ac0bb806500ae0b4404f82b1005d006e00685990972022c08780ef04920f0c16e803d005214bc2a884e2801b022c29b800d00ce007403581eb00ca0f1413a82d1024209241ab8039008a141c01b84b90032006c0eb403783860394037822b02c203c401b808900be016c0538147000d0036045810f01de09241e182dd07aa00f4014852f059a0784006851708ce162c201850700a2001425c408b8ad2049c12480cb0116023a093c3c307a504660928023015d0086010800681bf035c08c80de80530f4c1ea84550051045e04981d481bf039c0e940cb82420f6205bc01f015901b604981d080a71294234800900da0bf41558053051e0da4146405388d20fd403682fd008e014c065404385aa015c18b843108ee0d841af842f008600ea00ac25f055e0b5408b80b706d60eec02c836106be092c17f842901be0052067c2b3002e033c2ca40a981521342056c0ad09a102ae05584d0813f027c26840b98172134206dc0db09a1007e00f84d08043008426840a7814e134202fc05f09a1018e03184d08143028426840e981d21342072c0e509a1016e02d84d080bb0174268402380461342092c2ef09a1048617984d0812f025c26840a5814a1342049c09309a1028e05184d0812b025426840d187b6034208fc3db06ed04761f8854882370fbc2a440bb8176152208cc2130a910446185854881af0f242a4407b81ae0362029c19f00a5018627e806080ab065403d401b854e006a001c195000500fe1598054806700cc01f409b838a026a063c0fb03a1002e0058548815f02bc26840c385be134205fc231085900160e18004807b043c01e80bf07a901162e981d903a2031c022409d813a149205ac1c1018500760f5801d09a102ce05984d0810f021c268403d816a00f2079c1010459035e11d85df01ad030e07980c2809f14dc02784b8810b15bc1f48084821f0f0408740e181c213d2035c14b00d500760a5801c807b00f427a40c3818613d2018c03109e9001600284f480f701ec27a4003800613d2087c38909e9009601284f4821b136c27a4109840a13d2080c59309e9007e00f84f481fb05fc27a40fb828a13d207cc36309e903de0a784f48043008427a40f5828613d2079c18309e903c60a5818a8047008c27a40ef86ca13d2076c10f09e901a60c384f48097012c03440e7828213d2071c15509e902fe05f824881c308940ab40df87f60cf2005c1bf01be002c10481810451037e115822f041616e206ec2fb0779007629782f1003a13d2041c2d9026101c6038847080c30a0c08e828904e201840e940798562006c133407586be010a039c3f70811014e088819d052601d201ac10b00a61682018c025078a060c04185af0ac200c401a8155027604fc16481c900f201cc1cf404985620b5402b80e3071601242d140cb801216a2060c0c1017a032a061c0250452030c2b0406181f2018204dc09b0765035612f836b087a05341be40478756011a00ac34d00290346189830e81970c9429f40c9864614fa062c3270a7d030e078853e8183038429f40bf85b614fa05ec3030a7d02ee182853e81730ba429f40b585ce14fa059c2e50a7d027e175853e81370b0c29f408d857e14fa043c0ed0a7d01ee03d826f0005020e0d980c0803b01940334005804a01bc06f8592800700140a18003003901fe0af812680fb117c2a2407b8656151203cc32f025501de1a2854480eb0d0c2a24073866a1512038c3290a8900fe1288264807307ec07b402f807600fa012c22f0456061c2b0401b80da015c0c6800908ba119c1fa8469086a100c05e81a50b6e066c040807f0036057401780250472107c01c406f845e08a40778560807304bc01c4015802a05ec09a405580aa08ca028c05101a101ae121824706cd006e05a801a808f01b415582fd01f6166c02381b880c3003c003400d854a003202cc1f906d9013e1488506809b0874009404788d61602021c2b100ae09a421f8086807f10842f4403d86ca0f5a01dc0eb018900e607a8118803b074c00e81d8804f0134135401d8186026a009c5250202149404f844b03ba145c1e283d508aa0f4c0f28028801b0b5c02c85bc801703bc06f802a80130024027802700160af40b7400b8016009c01d803f036e01bc00e80130019009e01e81c30b2e010c01e8047009e054416181c3040e02fc1cb83c7007206ac0138339061a0fca027c57d0079011e01e81c30761010e0058043008e0af425c4047801600741d940438242152200ec1c3036e007201fc4af075212ea004c525001205640f481e703ca151c23283d307aa00a6268802909e900f600584b8807712d41d384ba8073085c0924009801215241d28506803b12fc1d284ae801300f401c803b003a0b0c01f852b07420e8c293852100e6) (ReplayFast.packedGroup 4 0x3a406d8561020200ac11480e703a2028c07080e306ba040c0244001801a14bc29280050972007400c800b0a8e042401285070382138c010822d031e040405880010776063402c807905620b54004801504be021402180d300f60f8422881888003141c25c800b0a8e0eec0c684e300b201e415882d5002e021408a80d30216041400d80010101008628384b90016151c1dd818d09c6016403c82b103e21584016801b002e033c08a804b00e50076292800b0a8e01040058547001a14bc16a80d7025a00a408e82f9000a12e400c82b1003a033406d8583053208a423b81c1085e03fc01d84e3010601d200ec0050972035c096811d0016151c084822d0a0e040403c81110a6d004e009805d00c6001a001c5610006073c05b4013815602bc04a80208007007c05b80af012e02540318003000d003600680118a2e002c008400d809a1494011800b0a8e021c006801d0166023406283bb0212141c05a84e3002600cc0f880af012201740318055000d008e04383cd0796092401180b9015a073c04980f2803b149404381090a0e063405a84e30016151c00683bb00b2149404380250386006429784b90212141c05a84e3002607c42b0802d0036033c06c859480370634004841108260fd407580350225004e043800d004a070c08480b509c6)) (q (ReplayFast.packedGroup 3 0x1584073822903a2029405180a101c6018415181b706320eb4283853705fa05ac22c805308e9000e0088525000a07fc003800d0002000c06180d103e2002425c80250212070428384e3001e011c13e827f053e0a6c29b40058a4a08b4002810101ea01b2007c525000204640058547000e0eec00681f10006158404880470186007c29b8249015209b40e58070800f002c2a380070081002604e8000800f000429280d7025a043400280e901b6040401580e701be07440cb80a5014602840038473001e038a002c0010a4a08b400980c3024a04041248093018d000600585470082002c2a3800d0a5e149400284b90002) (ReplayFast.packedGroup 1 0x1001607bc2a340018016151c0f6804d0022149400180e901b600ac08080e5097203340038001001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2072467 : (runProg 5 (evenMask 217) (s2072467,get4 s2072467 0) p2072467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h50 h56 h58 h64 h90 h100 h114 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have good : Claims4 f s2072467 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1583,Z3337,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z570 u28 28),(R Z2164 u122 122),Z3787,(R Z570 u28 28)⟩,⟨Z859,Z2414,Z4041,Z859⟩,⟨Z1213,(R u57 Z2919 57),Z1213,Z1213⟩⟩,⟨⟨Z290,Z1637,Z3509,Z290⟩,⟨Z679,(R Z2222 u123 123),Z3876,Z679⟩,⟨Z956,Z2483,Z4071,Z956⟩,⟨(R Z1363 u28 28),(R u57 Z3010 57),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u65 Z418 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3614,(R u65 Z418 65)⟩,⟨(R u71 Z742 71),(R u124 Z2265 124),Z3960,(R u71 Z742 71)⟩,⟨Z1051,(R Z2644 u123 123),Z4148,Z1051⟩,⟨(R u124 Z1438 124),(R u121 Z3136 121),(R u124 Z1438 124),(R u124 Z1438 124)⟩⟩,⟨⟨Z479,(R u56 Z2031 56),Z3710,Z479⟩,⟨Z794,Z2365,Z3992,Z794⟩,⟨(R u71 Z1163 71),(R u56 Z2767 56),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u30 (R u26 Z1506 26) 30),Z3231,(R u30 (R u26 Z1506 26) 30),(R u30 (R u26 Z1506 26) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1588,Z3385,(R u65 Z63 65)⟩,⟨Z593,(R Z2169 u122 122),Z3827,Z593⟩,⟨(R u26 Z875 26),Z2424,Z4045,(R u26 Z875 26)⟩,⟨Z1225,(R u57 Z2924 57),Z1225,Z1225⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1654 u94 94) u128 128),Z3515,(R u71 Z321 71)⟩,⟨(R Z699 u94 94),(R u36 Z2228 36),Z3883,(R Z699 u94 94)⟩,⟨(R Z966 u67 67),(R u121 Z2525 121),Z4077,(R Z966 u67 67)⟩,⟨Z1373,(R u57 Z3014 57),Z1373,Z1373⟩⟩,⟨⟨(R u26 Z443 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3619,(R u26 Z443 26)⟩,⟨(R u71 Z749 71),(R u101 Z2307 101),Z3965,(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),(R u56 (R u36 Z2653 36) 56),(R (R Z4157 u50 50) u114 114),(R Z1072 u69 69)⟩,⟨Z1484,(R u121 Z3144 121),Z1484,Z1484⟩⟩,⟨⟨Z496,(R u57 Z2070 57),Z3716,Z496⟩,⟨Z798,Z2370,Z4000,Z798⟩,⟨(R u71 Z1171 71),Z2806,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u30 (R u26 Z1513 26) 30),(R Z3235 u64 64),(R u30 (R u26 Z1513 26) 30),(R u30 (R u26 Z1513 26) 30)⟩⟩⟩,⟨⟨⟨Z141,Z1592,Z3432,Z141⟩,⟨Z598,Z2194,Z3831,Z598⟩,⟨Z917,(R Z2434 u103 103),Z4056,Z917⟩,⟨(R u121 Z1274 121),(R u57 Z2928 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z362 71),(R u36 Z1723 36),Z3568,(R u71 Z362 71)⟩,⟨Z705,Z2236,Z3944,Z705⟩,⟨(R Z991 u28 28),Z2615,Z4135,(R Z991 u28 28)⟩,⟨(R Z1393 u123 123),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨Z453,(R u101 Z1935 101),Z3654,Z453⟩,⟨Z771,Z2329,(R (R Z3974 u50 50) u114 114),Z771⟩,⟨Z1115,(R (R (R Z2696 u100 100) u114 114) u120 120),Z1115,Z1115⟩,⟨(R Z1494 u94 94),(R (R Z3179 u58 58) u64 64),(R Z1494 u94 94),(R Z1494 u94 94)⟩⟩,⟨⟨Z525,(R u121 Z2100 121),Z3724,Z525⟩,⟨Z804,Z2374,Z4009,Z804⟩,⟨Z1177,Z2850,Z1177,Z1177⟩,⟨Z1553,(R (R Z3260 u123 123) u128 128),Z1553,Z1553⟩⟩⟩,⟨⟨⟨Z184,Z1598,Z3437,Z184⟩,⟨Z644,(R Z2217 u123 123),Z3866,Z644⟩,⟨(R Z940 u3 3),(R Z2458 u64 64),Z4060,(R Z940 u3 3)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R u121 Z2942 121),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩⟩,⟨⟨(R u71 Z368 71),(R u36 Z1773 36),Z3575,(R u71 Z368 71)⟩,⟨(R u7 Z723 7),(R u124 Z2252 124),(R (R Z3954 u50 50) u114 114),(R u7 Z723 7)⟩,⟨Z1003,Z2627,Z4142,Z1003⟩,⟨Z1428,Z3105,Z1428,Z1428⟩⟩,⟨⟨(R u26 Z459 26),(R u101 Z1939 101),Z3663,(R u26 Z459 26)⟩,⟨Z782,Z2346,Z3980,Z782⟩,⟨(R Z1127 u94 94),(R u101 Z2742 101),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1498 u94 94),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z1498 u94 94),(R Z1498 u94 94)⟩⟩,⟨⟨(R Z541 u67 67),(R Z2143 u58 58),Z3760,(R Z541 u67 67)⟩,⟨(R u65 Z843 65),Z2382,Z4015,(R u65 Z843 65)⟩,⟨(R u56 Z1200 56),(R (R u56 Z2880 56) u64 64),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1571,Z3322,Z1571,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1584,Z3339,(R u65 Z22 65)⟩,⟨(R Z571 u28 28),(R Z2166 u122 122),Z3789,(R Z571 u28 28)⟩,⟨Z864,Z2415,Z4042,Z864⟩,⟨Z1219,(R u57 Z2921 57),Z1219,Z1219⟩⟩,⟨⟨Z293,Z1638,Z3510,Z293⟩,⟨Z680,Z2223,Z3879,Z680⟩,⟨Z958,(R Z2484 u128 128),Z4072,Z958⟩,⟨(R Z1364 u28 28),(R u57 Z3011 57),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1891 101),Z3616,(R u65 Z424 65)⟩,⟨(R u71 Z745 71),(R u124 Z2268 124),Z3961,(R u71 Z745 71)⟩,⟨Z1054,(R Z2645 u123 123),Z4151,Z1054⟩,⟨(R u124 Z1439 124),(R u121 Z3137 121),(R u124 Z1439 124),(R u124 Z1439 124)⟩⟩,⟨⟨Z484,(R (R (R Z2058 u100 100) u103 103) u120 120),Z3712,Z484⟩,⟨Z795,Z2367,(R (R Z3993 u50 50) u114 114),Z795⟩,⟨(R u71 Z1165 71),Z2788,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u30 (R u26 Z1507 26) 30),(R Z3232 u64 64),(R u30 (R u26 Z1507 26) 30),(R u30 (R u26 Z1507 26) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1589,Z3388,(R u65 Z69 65)⟩,⟨Z594,Z2170,Z3828,Z594⟩,⟨(R u26 Z878 26),Z2427,Z4048,(R u26 Z878 26)⟩,⟨(R Z1231 u120 120),(R u57 Z2925 57),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1655 u94 94) u128 128),Z3563,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z701 u94 94),Z2230,Z3939,(R Z701 u94 94)⟩,⟨(R Z969 u67 67),(R u121 Z2529 121),Z4078,(R Z969 u67 67)⟩,⟨(R Z1389 u123 123),(R u57 Z3015 57),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨Z444,(R u37 Z1911 37),Z3620,Z444⟩,⟨(R u71 Z751 71),(R u101 Z2310 101),Z3971,(R u71 Z751 71)⟩,⟨Z1076,(R u36 Z2657 36),Z4160,Z1076⟩,⟨Z1485,(R u121 Z3149 121),Z1485,Z1485⟩⟩,⟨⟨Z499,(R u57 Z2074 57),Z3719,Z499⟩,⟨Z799,Z2371,Z4001,Z799⟩,⟨(R u71 Z1172 71),(R u56 Z2811 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u30 (R u26 Z1517 26) 30),(R Z3236 u64 64),(R u30 (R u26 Z1517 26) 30),(R u30 (R u26 Z1517 26) 30)⟩⟩⟩,⟨⟨⟨Z158,Z1594,Z3433,Z158⟩,⟨Z628,Z2195,Z3832,Z628⟩,⟨Z919,Z2435,Z4057,Z919⟩,⟨(R u121 Z1276 121),(R u121 Z2939 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z364 71),(R u36 Z1727 36),Z3569,(R u71 Z364 71)⟩,⟨(R u7 Z710 7),(R u36 Z2238 36),Z3945,(R u7 Z710 7)⟩,⟨(R Z994 u28 28),Z2618,Z4139,(R Z994 u28 28)⟩,⟨Z1425,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1425,Z1425⟩⟩,⟨⟨(R u26 Z454 26),(R u101 Z1936 101),Z3656,(R u26 Z454 26)⟩,⟨Z776,Z2330,Z3975,Z776⟩,⟨Z1121,Z2700,Z1121,Z1121⟩,⟨(R Z1495 u94 94),(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z1495 u94 94),(R Z1495 u94 94)⟩⟩,⟨⟨Z529,(R u121 Z2102 121),Z3756,Z529⟩,⟨Z809,Z2375,Z4010,Z809⟩,⟨Z1182,(R (R Z2853 u103 103) u120 120),Z1182,Z1182⟩,⟨Z1560,(R (R Z3262 u123 123) u128 128),Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z1604,Z3439,(R (R Z189 u67 67) u100 100)⟩,⟨(R Z647 u69 69),(R Z2219 u123 123),Z3868,(R Z647 u69 69)⟩,⟨Z944,(R Z2460 u64 64),Z4063,Z944⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R u121 Z2943 121),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3577,(R u71 Z370 71)⟩,⟨(R u71 Z736 71),(R u124 Z2255 124),Z3955,(R u71 Z736 71)⟩,⟨Z1017,Z2630,Z4145,Z1017⟩,⟨(R u124 Z1429 124),(R u57 Z3106 57),(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨Z467,(R u101 Z1940 101),Z3665,Z467⟩,⟨Z787,Z2358,Z3983,Z787⟩,⟨(R Z1128 u94 94),Z2748,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1499,Z3211,Z1499,Z1499⟩⟩,⟨⟨(R Z545 u67 67),Z2144,Z3762,(R Z545 u67 67)⟩,⟨(R u65 Z847 65),Z2385,Z4016,(R u65 Z847 65)⟩,⟨(R u56 Z1201 56),(R (R u56 Z2883 56) u64 64),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z1580,Z3328,Z1580,Z1580⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1585,Z3382,(R u65 Z31 65)⟩,⟨(R Z572 u28 28),(R Z2167 u122 122),Z3791,(R Z572 u28 28)⟩,⟨(R u26 Z866 26),Z2418,Z4043,(R u26 Z866 26)⟩,⟨Z1220,(R u57 Z2922 57),Z1220,Z1220⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1649,Z3512,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z682,Z2224,Z3880,Z682⟩,⟨Z961,(R Z2486 u128 128),(R (R Z4073 u50 50) u114 114),Z961⟩,⟨(R Z1365 u28 28),(R u57 Z3012 57),(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u65 Z427 65),(R u101 Z1892 101),Z3617,(R u65 Z427 65)⟩,⟨(R u71 Z746 71),(R Z2271 u100 100),Z3963,(R u71 Z746 71)⟩,⟨Z1058,(R Z2646 u123 123),(R (R Z4153 u50 50) u114 114),Z1058⟩,⟨(R u124 Z1440 124),(R u121 Z3138 121),(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3713,(R Z490 u90 90)⟩,⟨Z796,Z2368,Z3997,Z796⟩,⟨(R u71 Z1167 71),Z2799,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u30 (R u26 Z1511 26) 30),(R Z3233 u64 64),(R u30 (R u26 Z1511 26) 30),(R u30 (R u26 Z1511 26) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1590,Z3390,(R u65 Z70 65)⟩,⟨Z595,Z2191,Z3829,Z595⟩,⟨Z891,(R Z2430 u103 103),Z4049,Z891⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z2926 57),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨Z334,(R (R Z1656 u94 94) u128 128),Z3564,Z334⟩,⟨(R Z702 u94 94),(R u36 Z2232 36),Z3941,(R Z702 u94 94)⟩,⟨Z970,(R u121 Z2532 121),Z4133,Z970⟩,⟨(R Z1390 u123 123),(R u124 Z3098 124),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨(R u26 Z450 26),(R u101 Z1933 101),Z3651,(R u26 Z450 26)⟩,⟨Z758,(R u101 Z2311 101),Z3972,Z758⟩,⟨(R u30 Z1091 30),(R u56 (R u36 Z2666 36) 56),Z4161,(R u30 Z1091 30)⟩,⟨Z1487,(R u121 Z3150 121),Z1487,Z1487⟩⟩,⟨⟨Z503,(R u121 Z2093 121),Z3721,Z503⟩,⟨Z800,Z2372,Z4002,Z800⟩,⟨(R u71 Z1174 71),(R u56 Z2815 56),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u30 (R u26 Z1518 26) 30),(R (R Z3258 u123 123) u128 128),(R u30 (R u26 Z1518 26) 30),(R u30 (R u26 Z1518 26) 30)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z1595,Z3434,(R u36 Z160 36)⟩,⟨Z631,Z2201,Z3854,Z631⟩,⟨Z922,Z2444,Z4058,Z922⟩,⟨(R u121 Z1279 121),(R u121 Z2940 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1761 u97 97) u100 100) u114 114),Z3570,(R u71 Z365 71)⟩,⟨(R u7 Z713 7),(R u36 Z2241 36),Z3952,(R u7 Z713 7)⟩,⟨(R Z995 u28 28),Z2624,Z4140,(R Z995 u28 28)⟩,⟨Z1426,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1426,Z1426⟩⟩,⟨⟨Z455,(R u101 Z1937 101),Z3658,Z455⟩,⟨Z777,Z2341,Z3978,Z777⟩,⟨(R Z1123 u94 94),(R u101 Z2729 101),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1496 u94 94),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩,⟨⟨Z538,Z2117,Z3758,Z538⟩,⟨(R u1 Z814 1),Z2376,(R (R Z4011 u50 50) u114 114),(R u1 Z814 1)⟩,⟨(R u56 Z1189 56),(R (R Z2855 u103 103) u120 120),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1562,Z3319,Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z1606,Z3469,(R (R Z191 u67 67) u100 100)⟩,⟨(R Z651 u69 69),(R Z2220 u123 123),Z3874,(R Z651 u69 69)⟩,⟨Z945,(R Z2461 u64 64),Z4064,Z945⟩,⟨Z1358,(R u121 Z2944 121),Z1358,Z1358⟩⟩,⟨⟨Z386,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3578,Z386⟩,⟨(R u71 Z739 71),(R u124 Z2259 124),Z3958,(R u71 Z739 71)⟩,⟨Z1019,(R Z2641 u123 123),Z4146,Z1019⟩,⟨(R u124 Z1430 124),(R u57 Z3117 57),(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨Z473,(R u101 Z1941 101),Z3707,Z473⟩,⟨Z788,Z2361,Z3984,Z788⟩,⟨(R u7 Z1146 7),Z2753,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u30 (R u26 Z1501 26) 30),Z3228,(R u30 (R u26 Z1501 26) 30),(R u30 (R u26 Z1501 26) 30)⟩⟩,⟨⟨Z546,Z2150,Z3763,Z546⟩,⟨(R u65 Z849 65),Z2388,Z4034,(R u65 Z849 65)⟩,⟨Z1209,(R (R u56 Z2884 56) u64 64),Z1209,Z1209⟩,⟨Z1581,Z3333,Z1581,Z1581⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1586,Z3384,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z586,(R Z2168 u122 122),Z3826,Z586⟩,⟨(R u26 Z869 26),Z2420,(R (R Z4044 u50 50) u114 114),(R u26 Z869 26)⟩,⟨Z1222,(R u57 Z2923 57),Z1222,Z1222⟩⟩,⟨⟨(R u71 Z320 71),(R Z1653 u94 94),Z3514,(R u71 Z320 71)⟩,⟨Z685,Z2227,Z3881,Z685⟩,⟨(R Z964 u67 67),(R Z2487 u128 128),Z4074,(R Z964 u67 67)⟩,⟨Z1372,(R u57 Z3013 57),Z1372,Z1372⟩⟩,⟨⟨Z440,(R u101 Z1901 101),Z3618,Z440⟩,⟨(R u71 Z748 71),(R u101 Z2304 101),Z3964,(R u71 Z748 71)⟩,⟨Z1067,Z2647,(R (R Z4156 u50 50) u114 114),Z1067⟩,⟨(R Z1441 u90 90),(R u121 Z3143 121),(R Z1441 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨Z493,(R u57 Z2067 57),Z3715,Z493⟩,⟨Z797,Z2369,Z3998,Z797⟩,⟨(R u71 Z1169 71),(R (R Z2802 u114 114) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u30 (R u26 Z1512 26) 30),(R Z3234 u64 64),(R u30 (R u26 Z1512 26) 30),(R u30 (R u26 Z1512 26) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1591,Z3425,(R u65 Z71 65)⟩,⟨Z597,Z2193,Z3830,Z597⟩,⟨Z902,(R Z2432 u103 103),Z4050,Z902⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u57 Z2927 57),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1658 u94 94) u128 128),Z3566,(R u7 Z339 7)⟩,⟨(R Z704 u94 94),(R u36 Z2234 36),Z3943,(R Z704 u94 94)⟩,⟨Z973,Z2594,(R (R Z4134 u50 50) u114 114),Z973⟩,⟨(R Z1391 u123 123),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u26 Z452 26),(R u101 Z1934 101),Z3653,(R u26 Z452 26)⟩,⟨Z765,(R u101 Z2317 101),Z3973,Z765⟩,⟨Z1109,(R u124 Z2682 124),Z4167,Z1109⟩,⟨Z1489,Z3158,Z1489,Z1489⟩⟩,⟨⟨(R Z519 u3 3),(R u121 Z2096 121),Z3722,(R Z519 u3 3)⟩,⟨Z801,Z2373,Z4008,Z801⟩,⟨(R u71 Z1175 71),Z2843,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u30 (R u26 Z1519 26) 30),(R (R Z3259 u123 123) u128 128),(R u30 (R u26 Z1519 26) 30),(R u30 (R u26 Z1519 26) 30)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z1597,Z3436,(R u36 Z161 36)⟩,⟨Z635,Z2203,Z3861,Z635⟩,⟨Z926,(R Z2456 u64 64),(R (R Z4059 u50 50) u114 114),Z926⟩,⟨(R u121 Z1280 121),(R u121 Z2941 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z366 71),Z1765,Z3572,(R u71 Z366 71)⟩,⟨(R u7 Z722 7),Z2250,Z3953,(R u7 Z722 7)⟩,⟨(R Z996 u28 28),Z2626,(R (R Z4141 u50 50) u114 114),(R Z996 u28 28)⟩,⟨(R u124 Z1427 124),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u124 Z1427 124),(R u124 Z1427 124)⟩⟩,⟨⟨(R u26 Z456 26),(R u101 Z1938 101),Z3660,(R u26 Z456 26)⟩,⟨Z779,Z2342,Z3979,Z779⟩,⟨(R Z1126 u94 94),(R u101 Z2736 101),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1497 u94 94),(R (R Z3209 u94 94) u122 122),(R Z1497 u94 94),(R Z1497 u94 94)⟩⟩,⟨⟨(R Z540 u67 67),(R Z2140 u58 58),Z3759,(R Z540 u67 67)⟩,⟨(R u65 Z840 65),Z2377,Z4012,(R u65 Z840 65)⟩,⟨(R u56 Z1195 56),(R (R Z2856 u103 103) u120 120),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1563,Z3321,Z1563,Z1563⟩⟩⟩,⟨⟨⟨Z287,(R (R Z1631 u28 28) u64 64),Z3505,Z287⟩,⟨Z652,(R Z2221 u123 123),Z3875,Z652⟩,⟨Z947,Z2468,Z4070,Z947⟩,⟨Z1359,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1359,Z1359⟩⟩,⟨⟨(R u65 Z415 65),(R u36 Z1843 36),Z3579,(R u65 Z415 65)⟩,⟨(R u71 Z740 71),(R u124 Z2261 124),Z3959,(R u71 Z740 71)⟩,⟨Z1022,(R Z2642 u123 123),(R (R Z4147 u50 50) u114 114),Z1022⟩,⟨Z1437,(R u121 Z3132 121),Z1437,Z1437⟩⟩,⟨⟨Z477,(R u56 (R u36 Z2028 36) 56),Z3708,Z477⟩,⟨Z790,Z2362,Z3991,Z790⟩,⟨(R u71 Z1161 71),(R u56 Z2755 56),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u30 (R u26 Z1505 26) 30),Z3230,(R u30 (R u26 Z1505 26) 30),(R u30 (R u26 Z1505 26) 30)⟩⟩,⟨⟨(R Z569 u28 28),Z2156,Z3764,(R Z569 u28 28)⟩,⟨(R u65 Z856 65),Z2392,Z4035,(R u65 Z856 65)⟩,⟨Z1210,(R (R u56 Z2885 56) u64 64),Z1210,Z1210⟩,⟨Z1582,Z3335,Z1582,Z1582⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2072467 ok2072467)
