import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047142526) (lf 57349) (lf 57349)) (lf 87046200935750735069642768) (lf 1925339) (lf 2056371)) (node (lf 112711552966797) (lf 3020251171) (lf 121510330785989) (lf 141304358772929)) (node (lf 46732801187861) (lf 434227) (lf 68725718491165) (lf 3342667)) (node (lf 6107127827) (lf 1144019320927797406) (lf 1941669) (lf 10201096216))) (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 123708011454617) (lf 15906480269) (lf 8389615723)) (node (lf 1695919) (lf 486415151055323148) (lf 122609976631447) (lf 3227913)) (node (lf 99516339626117) (lf 3557064724) (lf 139103053717709) (lf 3178861)) (node (lf 121506572230797) (lf 869299194036617376) (lf 15906726059) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 15033172040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 801734203301724323) (lf 5436416017) (lf 8389607532)) (node (lf 11879587985) (lf 4228243499) (lf 1794139) (lf 3195163)) (node (lf 118208171548823) (lf 9076653868811560468630) (lf 105785658223678075989245982) (lf 11543830572)) (node (lf 6375596059) (lf 46734143692805) (lf 139104127639725) (lf 11543371820))) (node (node (node (lf 4899151881) (lf 117661971955796) (lf 4899151881) (lf 4899151881)) (lf 12148056197) (lf 14698586323) (lf 572024230804963390)) (node (lf 12013756563) (lf 401455) (lf 1810525) (lf 3244331)) (node (lf 101715094462613) (lf 4362592303) (lf 436900847076114464) (lf 14228185172)) (node (lf 35736342749213) (lf 40136872591368) (lf 7382859856) (lf 117659824472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885549120) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954589) (lf 6241787981) (lf 8523817079)) (node (lf 253969) (lf 96218878664867) (lf 119311307415701) (lf 141304291655872)) (node (lf 86321931657363) (lf 417811) (lf 123709890978005) (lf 3342675)) (node (lf 120407060603027) (lf 4362584096) (lf 1958087) (lf 13892780056))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 2885984291) (lf 647239) (lf 8523833435)) (node (lf 3288473609) (lf 130304007577741) (lf 9076798002144061571222) (lf 3162383)) (node (lf 6641530511650192507012) (lf 101167217918116) (lf 9298167940976811344076) (lf 3285391)) (node (lf 720662262378037388) (lf 9445602264933327044768) (lf 1126030764565946538) (lf 116558702215196))) (node (node (node (lf 319495) (lf 14227767375) (lf 319495) (lf 319495)) (lf 29140078338083) (lf 123159329751244) (lf 141304224768221)) (node (lf 1204243) (lf 7449600047) (lf 6376087579) (lf 3178785)) (node (lf 118209782210711) (lf 106115288703129) (lf 140202833862815) (lf 1491079)) (node (lf 10805829787) (lf 117111747289221) (lf 139104127393965) (lf 123156845821996))) (node (node (node (lf 83572548509830) (lf 139652204838996) (lf 83572548509830) (lf 83572548509830)) (lf 1324083581831888902) (lf 14698569875) (lf 141304358985951)) (node (lf 29138736029715) (lf 401453) (lf 68725718605909) (lf 3350935)) (node (lf 119309428072601) (lf 69823350956063) (lf 123710025179297) (lf 15033491552)) (node (lf 53330676293663) (lf 876621) (lf 7248412720) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 7315628109) (lf 2089207)) (node (lf 1187975) (lf 128654538801323) (lf 972894631594852500) (lf 3195139)) (node (lf 117108525670547) (lf 12282388643) (lf 121510733455517) (lf 3211615)) (node (lf 18143888236565) (lf 106115691389089) (lf 135255903748262) (lf 10201530392))) (node (node (node (lf 10000343173) (lf 1597560) (lf 10000343173) (lf 10000343173)) (lf 6644129827) (lf 1695943) (lf 17114833147)) (node (lf 2951695242168969035784) (lf 8707655931444491223180) (lf 123709622509781) (lf 3293455)) (node (lf 17044108140563) (lf 101167217803412) (lf 69825498701915) (lf 3252619)) (node (lf 990878240020267148) (lf 581699) (lf 68726792478765) (lf 138548935098396))) (node (node (node (lf 1368199) (lf 15033172047) (lf 1368199) (lf 1368199)) (lf 29140078338053) (lf 5839167571) (lf 140754468946156)) (node (lf 3422740499) (lf 11745452199) (lf 16846135515) (lf 3178789)) (node (lf 1253401) (lf 105565532881048) (lf 9371954918371161129118) (lf 1105987)) (node (lf 10671579287) (lf 1630279) (lf 7449960495) (lf 12215287860))) (node (node (node (lf 9887797112474236461060) (lf 139652339056726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 819750800901554310) (lf 46734814781461) (lf 9445881521099734106334)) (node (lf 46732801122323) (lf 532529) (lf 68725987057749) (lf 3211591)) (node (lf 7969822186296669536392) (lf 106115691372719) (lf 8302034753247350751392) (lf 16912539772)) (node (lf 35736342732817) (lf 1695949) (lf 1007699) (lf 1491016)))) (node (node (node (node (lf 1597587) (lf 589891) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 15906480325) (lf 2023607)) (node (lf 1302663) (lf 59926403964965) (lf 531476438915366982) (lf 3293443)) (node (lf 117108525703317) (lf 3557179428) (lf 123709890928797) (lf 3195235)) (node (lf 51129505521685) (lf 106115288670369) (lf 7449960547) (lf 98966515908636))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (lf 12013838499) (lf 5436448841) (lf 17114816731)) (node (lf 14026940557) (lf 1433647) (lf 123159866687700) (lf 3162391)) (node (lf 10256777031044682629126) (lf 9076653869361651925158) (lf 69825364451415) (lf 10201653272)) (node (lf 2214846487) (lf 1630403) (lf 68726792233005) (lf 105564659515436))) (node (node (node (lf 40133852209157) (lf 16912449615) (lf 40133852209157) (lf 40133852209157)) (lf 12148056227) (lf 5839151123) (lf 2089087)) (node (lf 14161191059) (lf 16040583343) (lf 14967070875) (lf 3211559)) (node (lf 13745371906056) (lf 67074370387994) (lf 53332689952801) (lf 1695751)) (node (lf 14966579351) (lf 44535120453701) (lf 17114718383) (lf 12080185396))) (node (node (node (lf 112710479126669) (lf 16912449656) (lf 112710479126669) (lf 112710479126669)) (lf 2550431752) (lf 46734747664404) (lf 9445881518900173848766)) (node (lf 46730922074117) (lf 106114751766673) (lf 68725987057693) (lf 3195211)) (node (lf 2080612379) (lf 140200686117023) (lf 9445746396616225063072) (lf 94568200896536)) (node (lf 53328528744465) (lf 1794255) (lf 2056439) (lf 14362787926))))) (node (node (node (node (node (lf 155653) (lf 12885450816) (lf 155653) (lf 155653)) (lf 87046201075363972919820304) (lf 1053962173398220994) (lf 1728691)) (node (lf 918820095555379332) (lf 7181017131) (lf 121510330785941) (lf 141304224555201)) (node (lf 46732801122309) (lf 3557187619) (lf 105180088500219139439820828) (lf 3178833)) (node (lf 10404368998033204142098) (lf 1581121) (lf 1613989) (lf 13087473688))) (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 8707854109071898083468) (lf 8389615707)) (node (lf 927837191354318982) (lf 486415151055273996) (lf 118211661586583) (lf 3178765)) (node (lf 117108525670533) (lf 101716973740197) (lf 121510330736797) (lf 3195245)) (node (lf 88521223348365) (lf 1153027620231119024) (lf 16846282987) (lf 10469572636))) (node (node (node (lf 1105927) (lf 983112) (lf 1105927) (lf 1105927)) (lf 1351717) (lf 6510223377) (lf 8389607516)) (node (lf 14027071633) (lf 7449468971) (lf 6376104027) (lf 3244315)) (node (lf 118209782161559) (lf 106115288719541) (lf 123710025195735) (lf 12080021511)) (node (lf 4228112407) (lf 11953832472922519257092) (lf 16980484301) (lf 13892943916))) (node (node (node (lf 79791760533807327459983364) (lf 123159530176596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 810742502000967812) (lf 14295916691) (lf 572024230268092478)) (node (lf 14161240211) (lf 4362477615) (lf 53332555817045) (lf 3309867)) (node (lf 119307280507029) (lf 4362592287) (lf 53332622835744) (lf 14362001415)) (node (lf 53328528793629) (lf 43985364631560) (lf 7382859824) (lf 123157382692916)))) (node (node (node (node (lf 1106053) (lf 13893107776) (lf 1106053) (lf 1106053)) (lf 106113677910169) (lf 7315529805) (lf 8121147479)) (node (lf 385041) (lf 129204361732267) (lf 121510330671253) (lf 141304157438144)) (node (lf 99516071190675) (lf 12282405043) (lf 139103322218715) (lf 3178845)) (node (lf 86871888846994) (lf 35738289045536) (lf 1958055) (lf 116558433779736))) (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 6644080675) (lf 778319) (lf 1040507)) (node (lf 5435957257) (lf 130303739076749) (lf 9076770979996205891734) (lf 3211535)) (node (lf 7822122132367603810436) (lf 101167217918100) (lf 8265136760400524181660) (lf 3309935)) (node (lf 8117288054694580748428) (lf 1153027619828400288) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 581639) (lf 14228774996) (lf 581639) (lf 581639)) (lf 3557138469) (lf 114912791199888) (lf 139105067180253)) (node (lf 1543675923) (lf 11879702699) (lf 4501428942933745877018) (lf 3211553)) (node (lf 6715326495144419672198) (lf 105565532897460) (lf 140202699612375) (lf 12885426183)) (node (lf 10805829783) (lf 13758931077) (lf 1135037413930401964) (lf 11543707692))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 100617059360931) (lf 8043744303020015894674) (lf 141304358985919)) (node (lf 46730922074131) (lf 4362477613) (lf 51133398294557) (lf 3178821)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 141302345474265) (lf 983047)) (node (lf 18143888220177) (lf 745539) (lf 1007735) (lf 12886392896)))) (node (node (node (node (lf 1204359) (lf 12885884992) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 14027432133) (lf 17114783959)) (node (lf 1302673) (lf 128654538793122) (lf 990909030104334484) (lf 3227907)) (node (lf 117110136283283) (lf 12282388627) (lf 139103053766813) (lf 3277151)) (node (lf 18143888236557) (lf 141300197744825) (lf 1925227) (lf 138548666662936))) (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 3615787041520735256611) (lf 1827023) (lf 16980599019)) (node (lf 9731940489) (lf 1062946280693907596) (lf 119311441764505) (lf 3326223)) (node (lf 47830433718291) (lf 105015777091751) (lf 69825498701911) (lf 3187075)) (node (lf 990879889489035404) (lf 680003) (lf 8389501005) (lf 139648446742556))) (node (node (node (lf 1630343) (lf 15034081376) (lf 1630343) (lf 1630343)) (lf 10773132750418740527108) (lf 6107603027) (lf 140754468946140)) (node (lf 3025491222364862709779) (lf 12819226795) (lf 14832853147) (lf 3227941)) (node (lf 18143619768329) (lf 34088216248346) (lf 9371950412022486253726) (lf 1597575)) (node (lf 12819095707) (lf 12027628456416746422278) (lf 8523735087) (lf 105565196386356))) (node (node (node (lf 9887797121270329483268) (lf 15033368672) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288637449) (lf 51132995510293) (lf 9445881521099734106302)) (node (lf 29139004497941) (lf 401425) (lf 53332555767837) (lf 3227975)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 9445746397716005191840) (lf 17046683655)) (node (lf 53328528777233) (lf 1679555) (lf 1007667) (lf 1491023)))) (node (node (node (node (lf 1597603) (lf 1597512) (lf 1597603) (lf 1597603)) (lf 123708011454621) (lf 13758931085) (lf 16577650871)) (node (lf 1433735) (lf 216197523944275980) (lf 531476438915366934) (lf 3326211)) (node (lf 99516071190661) (lf 3557179412) (lf 139103322218701) (lf 3228003)) (node (lf 414348759850500116) (lf 141300197695665) (lf 7449960491) (lf 12215091228))) (node (node (node (lf 13221601413) (lf 647240) (lf 13221601413) (lf 13221601413)) (lf 11476983971) (lf 6510223437) (lf 1144052860663447770)) (node (lf 10805715081) (lf 3288719403) (lf 119311374647448) (lf 3211543)) (node (lf 100615582834835) (lf 9076653869361651925142) (lf 69825364418591) (lf 10469212167)) (node (lf 4228128799) (lf 1728707) (lf 13429788191944845393964) (lf 11543273516))) (node (node (node (lf 4899020805) (lf 16913129596) (lf 4899020805) (lf 4899020805)) (lf 99517413499013) (lf 6107586579) (lf 69827243663423)) (node (lf 10403111059) (lf 1450033) (lf 14698569883) (lf 3227943)) (node (lf 17593863946248) (lf 67073565081626) (lf 53332555735073) (lf 1105999)) (node (lf 14966841503) (lf 40136939708425) (lf 1144045712696787118) (lf 12080242740))) (node (node (node (lf 112711552868493) (lf 17046683768) (lf 112711552868493) (lf 112711552868493)) (lf 3221536776) (lf 50583239688212) (lf 9408965512754617893054)) (node (lf 46732801155093) (lf 97318457409680) (lf 68725718556749) (lf 3244363)) (node (lf 1946378259) (lf 140200551833775) (lf 7181459491) (lf 98966247473176)) (node (lf 53330676293657) (lf 1925327) (lf 2023635) (lf 15033876576))))) (node (node (node (node (node (lf 286727) (lf 13087801408) (lf 286727) (lf 286727)) (lf 88521357631641) (lf 1679437) (lf 137455463973042)) (node (lf 918828891648401540) (lf 7181000739) (lf 121510599237829) (lf 141304291885280)) (node (lf 83417800140907063963435012) (lf 3557187603) (lf 105181121531399715726917660) (lf 3244369)) (node (lf 87421711769747) (lf 35738356162593) (lf 15906414757) (lf 10201137176))) (node (node (node (lf 1409392645) (lf 14228676692) (lf 1409392645) (lf 1409392645)) (lf 1335331) (lf 1695823) (lf 1024123)) (node (lf 1187857) (lf 95119232770189) (lf 9076798002144061571270) (lf 3195149)) (node (lf 117110136348821) (lf 99517816152213) (lf 139103053717661) (lf 3244397)) (node (lf 121506840682645) (lf 1153027620231119008) (lf 16040943787) (lf 10469629980))) (node (node (node (lf 73735) (lf 16912449608) (lf 73735) (lf 73735)) (lf 3020202019) (lf 101553310987325458780586000) (lf 8389492828)) (node (lf 14027202705) (lf 4228243495) (lf 6241869907) (lf 3277083)) (node (lf 100615985488019) (lf 101717107974297) (lf 140202833862875) (lf 12080701492)) (node (lf 6375596055) (lf 11953868503918561476612) (lf 16980484269) (lf 116559775957036))) (node (node (node (lf 84122371432581) (lf 14228062292) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 14698602707) (lf 572022031244836926)) (node (lf 7748434236364146507923) (lf 4362477613) (lf 68725987057755) (lf 3326251)) (node (lf 119307817394327) (lf 8523358271) (lf 53332488618016) (lf 14362402902)) (node (lf 35736342749209) (lf 43985364615176) (lf 60480387940400) (lf 12080578612)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 6241755205) (lf 8523800663)) (node (lf 647199) (lf 129204227498147) (lf 990910679573217476) (lf 3162371)) (node (lf 117108257235091) (lf 12148170915) (lf 123709890977949) (lf 3195229)) (node (lf 119857371898002) (lf 4362469408) (lf 1630375) (lf 117657945423896))) (node (node (node (lf 2508919334607006007301) (lf 15033983072) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 2886000675) (lf 909391) (lf 1007723)) (node (lf 3288604689) (lf 792728653582860428) (lf 9076798002144061472918) (lf 3244303)) (node (lf 7822230218758660702340) (lf 828761849185206420) (lf 1826911) (lf 3342703)) (node (lf 990879889489084564) (lf 1597507) (lf 8389501035) (lf 123155772080156))) (node (node (node (lf 1122439) (lf 14362001487) (lf 1122439) (lf 1122439)) (lf 3020201989) (lf 123159329751184) (lf 141304224653533)) (node (lf 1812111379) (lf 11879702695) (lf 14967087323) (lf 3244321)) (node (lf 7895918115861830975622) (lf 101717040857240) (lf 140202699579551) (lf 12886007872)) (node (lf 12819112095) (lf 14295801989) (lf 1957999) (lf 138550008840236))) (node (node (node (lf 24740957888517) (lf 14362280022) (lf 24740957888517) (lf 24740957888517)) (lf 12282290339) (lf 1744981) (lf 141304358887615)) (node (lf 29139004465171) (lf 3288702993) (lf 68725718605853) (lf 3195205)) (node (lf 7969714099905612644488) (lf 8523341855) (lf 141302345441441) (lf 1106040)) (node (lf 35736342732825) (lf 876635) (lf 974931) (lf 1491011)))) (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 15906513101) (lf 17114783927)) (node (lf 1433745) (lf 1417261) (lf 990910679573102740) (lf 3252619)) (node (lf 86321931657349) (lf 819754100241744018) (lf 123709890928845) (lf 3318163)) (node (lf 51129505521691) (lf 141300197744817) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 11208532131) (lf 1958095) (lf 16980599003)) (node (lf 10805715085) (lf 1062944631225090188) (lf 123709622509721) (lf 3178773)) (node (lf 47830836387863) (lf 105015642742935) (lf 53332690001951) (lf 3219847)) (node (lf 1302559) (lf 811075) (lf 8389500973) (lf 98967589650476))) (node (node (node (lf 1122313) (lf 983119) (lf 1122313) (lf 1122313)) (lf 99517413499043) (lf 5704933395) (lf 139105000063196)) (node (lf 10134659219) (lf 16040452267) (lf 14967070931) (lf 3309861)) (node (lf 18143619751945) (lf 67074370453546) (lf 1843297) (lf 589831)) (node (lf 14966579355) (lf 12027664488512300269574) (lf 13503584176538449985582) (lf 12080144436))) (node (node (node (lf 86321394720901) (lf 138553498501216) (lf 86321394720901) (lf 86321394720901)) (lf 3221536804) (lf 50583239802948) (lf 9445881521099733975230)) (node (lf 46731190542357) (lf 4362477585) (lf 68725987057741) (lf 3342663)) (node (lf 7969822190145161560200) (lf 140200686117047) (lf 9445746397716005126304) (lf 17046757502)) (node (lf 53330676293661) (lf 1794253) (lf 679987) (lf 1695926)))) (node (node (node (node (lf 873787397950718084) (lf 1695811) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677861009) (lf 15906611405) (lf 2056315)) (node (lf 1433759) (lf 486415151055323172) (lf 531472590289027094) (lf 3350935)) (node (lf 117108257235077) (lf 29140413874196) (lf 123709890863261) (lf 3309923)) (node (lf 414348759850500108) (lf 141300197695649) (lf 7181459499) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 14227767368) (lf 11074183301) (lf 11074183301)) (lf 12013854883) (lf 6510223433) (lf 2072701)) (node (lf 11879456905) (lf 4228259887) (lf 123159866687640) (lf 3277079)) (node (lf 118207768879251) (lf 9076626847213796245654) (lf 105784551419033653416149022) (lf 10470088732)) (node (lf 6375612447) (lf 1613893) (lf 16980484331) (lf 13087637548))) (node (node (node (lf 1677860873) (lf 17046683727) (lf 1677860873) (lf 1677860873)) (lf 12148121765) (lf 102157552558725185994768402) (lf 572024230805094494)) (node (lf 12013723795) (lf 3288719405) (lf 16846119067) (lf 3309863)) (node (lf 17593863929864) (lf 549473242755448858) (lf 53332622934096) (lf 1695879)) (node (lf 1318945) (lf 44535120437257) (lf 7449976913) (lf 13893009460))) (node (node (node (lf 95118293049477) (lf 139654889193596) (lf 95118293049477) (lf 95118293049477)) (lf 3221520392) (lf 121510599237843) (lf 141304359002337)) (node (lf 29139004465157) (lf 105564995960976) (lf 51132995575837) (lf 3260747)) (node (lf 6107144219) (lf 140200551833759) (lf 1594332548849745954) (lf 12215058456)) (node (lf 53330676293649) (lf 1794243) (lf 2023603) (lf 1491064))))) (node (node (node (node (node (lf 286739) (lf 12885491776) (lf 286739) (lf 286739)) (lf 106113677910173) (lf 5436448837) (lf 2023543)) (node (lf 139271) (lf 10994736874783114616866) (lf 121510599237781) (lf 141304291885248)) (node (lf 83418980732527781374738436) (lf 417827) (lf 105181121517887267174711324) (lf 3342673)) (node (lf 120407194837147) (lf 4362584112) (lf 15839297700) (lf 10201194520))) (node (node (node (lf 2483200005) (lf 14362001475) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 663631) (lf 8523833451)) (node (lf 2214731785) (lf 97318390243469) (lf 8191327264458147414166) (lf 3244301)) (node (lf 117110136283269) (lf 101716973625493) (lf 139103053652125) (lf 3309933)) (node (lf 121506572181645) (lf 1153027620231053472) (lf 16846250155) (lf 13892812828))) (node (node (node (lf 188423) (lf 17046683720) (lf 188423) (lf 188423)) (lf 3557072931) (lf 123709085556881) (lf 141304224768237)) (node (lf 7674638256168252833928) (lf 7449468967) (lf 6241869851) (lf 3326235)) (node (lf 118209782145171) (lf 106115288719513) (lf 140202833862871) (lf 1490951)) (node (lf 6375858207) (lf 14295867589) (lf 15906480301) (lf 117659287601196))) (node (node (node (lf 79174032212100) (lf 138552693194836) (lf 79174032212100) (lf 79174032212100)) (lf 3154436131) (lf 14430134419) (lf 141304358985967)) (node (lf 1220629) (lf 3288702993) (lf 53332555816989) (lf 3309887)) (node (lf 119309428007061) (lf 69823350956079) (lf 141302345490649) (lf 15033171975)) (node (lf 53328528793625) (lf 745549) (lf 7382630448) (lf 138550545711156)))) (node (node (node (node (lf 1335429) (lf 117660629778496) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 7315497029) (lf 1684415537923154006)) (node (lf 9961593105864873607174) (lf 95669055742114) (lf 990910679573217428) (lf 3187075)) (node (lf 99516339626131) (lf 12148170899) (lf 139103053766869) (lf 3277149)) (node (lf 1286173) (lf 106115691389105) (lf 16040648871) (lf 123155503644696))) (node (node (node (lf 9463472261) (lf 983107) (lf 9463472261) (lf 9463472261)) (lf 6644097059) (lf 1712335) (lf 1007707)) (node (lf 5436088337) (lf 1062946280693907620) (lf 9076798001593970114710) (lf 3260687)) (node (lf 1237015) (lf 99517749035156) (lf 53332690034775) (lf 3211639)) (node (lf 990879889489084556) (lf 565315) (lf 7315742765) (lf 10469965852))) (node (node (node (lf 1237127) (lf 14362992726) (lf 1237127) (lf 1237127)) (lf 3557072901) (lf 1728595) (lf 1153060609606910172)) (node (lf 5570207763) (lf 16040468655) (lf 14832853203) (lf 3326241)) (node (lf 7896026205551422750854) (lf 105565532897432) (lf 8265145767599913156766) (lf 1597447)) (node (lf 14966595743) (lf 954875284410613892) (lf 8523735147) (lf 139649520484396))) (node (node (node (lf 42334217805837) (lf 138552827412566) (lf 42334217805837) (lf 42334217805837)) (lf 12282355879) (lf 51132995624981) (lf 140204578693311)) (node (lf 46731190509587) (lf 4362477585) (lf 53332555767885) (lf 3227973)) (node (lf 7969822190145161576596) (lf 11732696719620923834398) (lf 9445746397716005191888) (lf 16912449543)) (node (lf 53328528777241) (lf 12175328519692063703106) (lf 974899) (lf 1597622)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 14832738501) (lf 2023639)) (node (lf 1695889) (lf 26941055131685) (lf 1761367) (lf 3285391)) (node (lf 99516339658901) (lf 1482805) (lf 139103322218709) (lf 3342687)) (node (lf 15944730714125) (lf 141300197744801) (lf 7315742819) (lf 94568469331996))) (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (lf 11476967587) (lf 1712209) (lf 17114816747)) (node (lf 11879456909) (lf 1062946280693858444) (lf 123709622493337) (lf 3277077)) (node (lf 10256524826167014998022) (lf 7010591510958326464662) (lf 69825498701855) (lf 10200743943)) (node (lf 2214846491) (lf 1614019) (lf 7315497005) (lf 12215222316))) (node (node (node (lf 1677795333) (lf 1695864) (lf 1677795333) (lf 1677795333)) (lf 11611185315) (lf 6107619411) (lf 140754468831452)) (node (lf 10403094675) (lf 12819226791) (lf 16846151899) (lf 3326245)) (node (lf 17593863946260) (lf 67074370453530) (lf 53332690051105) (lf 1105992)) (node (lf 12819095703) (lf 963883583311200390) (lf 17114718443) (lf 13087703092))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 26390829498376) (lf 50583239802900) (lf 9445881521099197104318)) (node (lf 29138736029701) (lf 106114751783085) (lf 53332555702301) (lf 3162443)) (node (lf 1269787) (lf 140200686117039) (lf 9445746397715736690848) (lf 85772107743256)) (node (lf 35736342700049) (lf 1925325) (lf 549504032302579762) (lf 14228570196)))) (node (node (node (node (lf 1409359877) (lf 1597519) (lf 1409359877) (lf 1409359877)) (lf 123705863905425) (lf 14832738445) (lf 8523849851)) (node (lf 1695903) (lf 3984712917445207425036) (lf 119311441649815) (lf 3178761)) (node (lf 117110136316053) (lf 29140413874196) (lf 139103322218653) (lf 3342691)) (node (lf 88521223397525) (lf 141300197630113) (lf 16040960235) (lf 10469531676))) (node (node (node (lf 13221666949) (lf 14362001480) (lf 13221666949) (lf 13221666949)) (lf 12013887651) (lf 53331750363153) (lf 68727664902236)) (node (lf 14026940553) (lf 7449485359) (lf 123159866671256) (lf 3326231)) (node (lf 100615985504407) (lf 9076653869361651826838) (lf 105785658228184424664121374) (lf 11543085063)) (node (lf 2080595991) (lf 46734412161093) (lf 15906726061) (lf 11543314476))) (node (node (node (lf 4899086345) (lf 17047347326) (lf 4899086345) (lf 4899086345)) (lf 11611185285) (lf 14430150867) (lf 572024230805094462)) (node (lf 14161207443) (lf 4362477615) (lf 9224371956933029675162) (lf 3326247)) (node (lf 88520954929301) (lf 1564735) (lf 53332622934048) (lf 14227767303)) (node (lf 18144022470681) (lf 43985364631620) (lf 7449976881) (lf 116560312827956))) (node (node (lf 112710479093893) (lf 1400875) (lf 119311307530389) (lf 141304359002305)) (node (lf 46731190509573) (lf 1466419) (lf 68725718556701) (lf 3293515)) (node (lf 6107160603) (lf 1144019871287591070) (lf 1941701) (lf 105563317338136)) (node (lf 87045020344130017658339344) (lf 1925315) (lf 2056403) (lf 16912924796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159243fc2eb070d 0x100a440c43b09ee 0x72441c5130a4e 0x86c1d343ff87fe) (w 0x221e3128640910b 0x1bea444c5170c9d 0x241f786930e62 0x2236073832e9117)) (q (w 0x223e285851b0805 0x224628785210805 0xc62449c465095d 0x1a5434948958602) (w 0x1aaa34ac0090d27 0x2404786910e6a 0x22660fd8388912f 0xadc15982370525))) (q (q (w 0x2276180831a9137 0x28a44fc3bd08f1 0xc62450c20f0446 0x1a7435948a38496) (w 0x229637a86b3811e 0xcba453c077056d 0x87c05148a9824a 0x22b627f86429157)) (q (w 0x22be0868463091d 0x1292458c5ab0c81 0x149432a48b388be 0x22de189801c916b) (w 0x22e612c82610039 0x157a45dc1ed0719 0x185c30248bd8a66 0x23062318604917f)))) (q (q (q (w 0x161a461c17706ad 0x7d42af48c5879a 0x196434448c789e6 0xcaa464c5550706) (w 0x12aa465c30f0226 0x18c432848cd88be 0x23462928652919f 0x532469c519091d)) (q (w 0x75e19c833d03ae 0xfbc35587350df1 0x1ccc35c48d5811e 0x19f440846b98dd6) (w 0x236623180e491af 0x236e3b0884b0145 0x1952412c8250039 0x171432848dd8c02))) (q (q (w 0x2386085832a91bf 0x1cd436048e3861e 0x2396279847a8d83 0x22e2473c6130951) (w 0x23a6194832b0216 0x2242475c45108f1 0x23b632886570c66 0xca2477c461091d)) (q (w 0xdc419b48f1861a 0x23d60e680a291e7 0xdc419fc5fd067d 0x185433945fd91e6) (w 0x163c33d48f386ea 0x23e62f8864291ef 0x193a47dc6250c85 0xdf419d48fd8c62))))) (q (q (q (q (w 0x95419448ff8c2a 0x240e12a832e9203 0x24161bb83790145 0x241e31986350805) (w 0x1c02484c5330cc1 0x117c247469d8d3a 0x243608c890b8a4a 0x19d245bc311116d)) (q (w 0x19f4487c5470c26 0x244e2ce835c9223 0xfba48ac6150675 0x19fc46746f98df2) (w 0x245e2708492919f 0x12a248cc5f30c85 0x854408491b889e 0x17cc330491d8426))) (q (q (w 0x18ac1aa491f8bde 0x19942f586629243 0x19962fa84788cc7 0x248e1f080ab07bd) (w 0x1542492c4510935 0xc7a493c1d509b2 0x187c320431f8602 0xbd422185e89253)) (q (w 0x24b639a86909257 0x1a3e34786f707dd 0xf0c37b87330dd5 0x30416780a28def) (w 0x24c608e8490925f 0x28a499c4610919 0x11842494935827e 0x97c12b801c926f)))) (q (q (q (w 0x1a3439986b49273 0x28a083c009020e 0x3ec19046b58182 0x24de28789369277) (w 0x223a49ec5b5110d 0x223e32b86510c66 0xf8a49fc1430679 0x8344554941887a)) (q (w 0x250e18088a29157 0x17344a2c3d10b21 0x20024a3c5e707be 0x7b43ca8949868a) (w 0x1840ac494b871a 0x253e0e8818c929b 0x39c3ca894d108d 0xa4a4a8c161025e))) (q (q (w 0xada4a9c2d10476 0x17d446149558102 0xef420d8479035e 0xfbc34b86fc92af) (w 0x9f237ec70f0d2f 0xf1c2c34959849a 0x2576073831a92b7 0x25863f4895f8602)) (q (w 0x195c4b1c4210365 0x7741c649658426 0x17240d987cf05d6 0x217c44189070842) (w 0x259e31888390c66 0x195a4b4c8a30f9d 0x220c4b2881712ce 0x40407d87b30f2a)))))) (q (q (q (q (q (w 0x241c319889d01ce 0x2596318883910be 0x90c4b5c41b0b0d 0x8544b6c3190366) (w 0x1a2418d80fb0f2a 0x84c4b6496f8706 0x25b618d80fb0f2a 0x205a4b8c2db0741)) (q (w 0x25b6180896f12da 0xad40bb827f06b5 0x25ce04081b112df 0x20e442f896d120d) (w 0x259432486470c62 0x25d607d831c92db 0x25de12183bd0b0d 0x6ba4bcc31d11d6))) (q (q (w 0x39c4bc497b80f2 0x2594323830112da 0x25b6080831a92cb 0x18c418089650f66) (w 0x25e6080889c92cb 0x25f631887e90f66 0x113404a80c51135 0x39c1cf81b2818b)) (q (w 0xef42c18479056e 0x1f3c04080c50846 0x11e2062c85f1286 0x2040d9442381f6) (w 0x259c4b98968889b 0x225418d824301ce 0x220c18089070c3a 0x18c441c863310be)))) (q (q (q (w 0x4f40c681ac92cf 0x12bc25f816302ca 0x17fc2fc8551094a 0x12fa4b4c6350c62) (w 0x17e425284af0282 0x90c18e49738bfe 0x25840d6497f81ce 0x25a41038973124e)) (q (w 0x18cc44186570d06 0x2586318883910be 0x31412184710639 0xf441ef83bd0b0e) (w 0x1a0c43b843d12c2 0xc0423689070cae 0x18cc4418967102e 0x2594438883910be))) (q (q (w 0x18c442387e912fa 0x20e442f89070b86 0x84c0d940c58c62 0x5724b0c08108e3) (w 0xef423d496580c2 0x25a60f7896492cf 0xcea4b9c35f0671 0x36c4a7497d8286)) (q (w 0x26060fd8156929f 0x12aa4c1c26504e9 0x2541bf49858286 0x7b41c449878126) (w 0x262e37d83ee9313 0x22324c6c1470679 0x1592446c0c50c02 0x1804474498f887a))))) (q (q (q (q (w 0x39c4b4879491d3 0x20e4300832b11d2 0x3d44b449918eea 0x205c172894a9327) (w 0x26444c987950692 0x1ecc2c3825d0f9e 0x223c441841710ee 0x170c06286330cae)) (q (w 0x18c441c885f120e 0x223e172838c9107 0x1844a5c2e504f9 0x90c12e87950f9e) (w 0x20e4300832911d2 0x255c3d949918eea 0xd040ee81ed06be 0xcbc446895102ba))) (q (q (w 0x9ec12182650b0e 0x187430085f904fa 0x20e442f89070b86 0x220c4c8834f0c92) (w 0x1e540308383018a 0x25ac15b488d8c62 0xb6c17287cf04ba 0x255e12e832e92a3)) (q (w 0x26444a889491119 0x217c48385c3018a 0x1e52446c6311072 0xef41a483e500c2) (w 0x252630085870652 0x1843ca834911d1 0x9743e782e904fa 0x21dc21e89490486)))) (q (q (q (w 0x1dd444688170d06 0x217c48385c3018a 0x31644186311072 0xd0c19e80d50655) (w 0x223622884769107 0x31631880c5108d 0xad2474c1f50719 0x7540c649498102)) (q (w 0x15e4209848c92a3 0x12340b384929323 0x17fc4c841678bfe 0x26561e384929323) (w 0x23b24cbc11f0655 0x31443489070b86 0x23b6318885f1072 0x22e2355c6ab011d))) (q (q (w 0x22743f448b98226 0x161c24980e71172 0x241c3ba85ff078e 0x20e406288691122) (w 0x191c318885f0c66 0xbdc051464791da 0x99413d489185f2 0x241e2fa84769173)) (q (w 0x16ac2c34999863a 0x11ec31f83bd1337 0x267e21e83e4933b 0x17c423b49a180c2) (w 0x22e602a88b89347 0x5724d2c4f108ed 0x180c24849a781f6 0xcec16b88f49353))))))) (q (q (q (q (q (q (w 0x10fc1f148f5867a 0x26b628784de9357 0xfba4d7c5ab0ca9 0x3cc0ae47018e02) (w 0x26ce27c86429363 0x117c25e49b58c4a 0x14944dbc493092a 0x241e483831a9373)) (q (w 0x107c04149bb8202 0x12b42328550883f 0x184430249bd8956 0x1a8639886a0937f) (w 0x22377c7310ddd 0x6ca346c7330d1a 0x19824e0c0770422 0x246418d49c38c3e))) (q (q (w 0x271e30f8642938b 0xc624e4c5ef0635 0x10f42f449199232 0x2736228849c9397) (w 0x273e32185f108e9 0x19de33c85f90ced 0x28a33cc5b50c89 0xc824e8c37b06fa)) (q (w 0xdc405149d38496 0x4f425449d586e6 0x2766228847493af 0x241405182f7074d) (w 0x277630587f893b7 0x20024efc41d0a51 0x16ac31f49e18c12 0x110c17985e693c7)))) (q (q (q (w 0x1abe39486ae93cb 0xfba394c05502d9 0x17ec25646f78dee 0x10bc2bb44a7894e) (w 0x17342f344ad8866 0x175c33949e7886e 0x254049838093d3 0x1aa439986c88703)) (q (w 0x27b604781ff13d7 0x16424f7c4e111f5 0x185c2c849f18b9a 0x15741ec849893e7) (w 0x27ae4f5808e87b3 0x16424fac3d11281 0x14e446a49f78bf2 0x185c25445398a76))) (q (q (w 0x8f611e86048a77 0xc6a4fcc0fb1331 0x27f618089fb81f6 0x18fa4ffc58f095d) (w 0x50c2534a018c3e 0x1dd430a83409407 0x19d2502c04f00a2 0x19d2268c4d1099a)) (q (w 0x52419d4a078c02 0x1a743724a098c36 0x1b0a34ec28707de 0x1a4e0c180090d26) (w 0x1b0e2e385bf0805 0x902505c4f111f5 0xef423a4a0d851a 0x1a6c374871e941f))))) (q (q (q (q (w 0xd6a508c0090afa 0x20143614a138306 0x13fc4dd46c39016 0x39c46181aa942b) (w 0xd7c03b83010636 0x8a42ce8a10942f 0x11bc49085f70632 0x1d2c18d810301e2)) (q (w 0x182431283011006 0x27bc50b89d1102e 0x18943f5874d1016 0x222a50bc8fb06be) (w 0x190418c822b0b2e 0x286631283010bee 0x17fc47bc8f70681 0x151c47384a70c06))) (q (q (w 0x205c4078143096a 0x286e30386090c16 0x40c078846f1431 0x13ec27483010636) (w 0x2024401874b1433 0x1fac50b8a1b11f6 0x1e7250bca0b1022 0x285e50b8a1b942a)) (q (w 0x285c505891d1435 0x3ec27f89c4942f 0x28760a3833a9437 0x285c50fc9fd0efd) (w 0x182450c89c6942f 0x25be4b781ae9433 0x1fea510c4f11331 0x230c0d64a239416)))) (q (q (q (w 0x189444e80e71187 0x28964f7835f0602 0x19ea513c4f10c7d 0x28ae2ae8a298a5a) (w 0x72516c5ab110d 0xa2c14484030312 0x28c614682ae945f 0x614201801d1272)) (q (w 0x1cc438d4939830e 0x1bee1f7857d0df6 0x17a42e782f311a9 0x28bc0514a338bc2) (w 0xed42fb49399272 0x1fb450c8800945f 0x288c34087470fe6 0x288e50b8a25074e))) (q (q (w 0x22dc512c6190c09 0x6341fe84dd09b6 0x27040d78109022a 0xe841b989d500ee) (w 0x285c4f78a23068e 0xdd450c885e916f 0x20743fa83470742 0x285c45b84250eb2)) (q (w 0x288e14982ac916f 0x2251ac9fd0ef9 0x22dc51a46918d22 0xef44cd8a26946b) (w 0x13c44d2847b0be2 0x13c407d878e946f 0x28e645b88fb113a 0x3c01e84011445)))))) (q (q (q (q (q (w 0x6cc06b812d031a 0xdcc4ea8077035e 0x27f43ca4a2386e2 0xc0c12786949477) (w 0x1f449c4a3d860a 0x1e0c4aa82af00ee 0x16ac12181b3035a 0x190418c80e701f6)) (q (w 0x28ec30f8301113a 0x288c51c83a70d02 0xc5c23689ef116e 0x1e2249cca35142e) (w 0x22de45b893913fa 0x24e62f385cd0cf5 0x24b6004892d0d75 0x1972357c6af011d))) (q (q (w 0xd1c3bb4a238b2a 0x227434083a901f6 0x1e6c3d987ad06ea 0x1e9447d8a1909e2) (w 0x28d650a873b0f3e 0x28e634085470ae5 0x28d251dc9a30c85 0x15d245bca17116e)) (q (w 0x1a042a4867713ce 0x10cc49349e7920a 0xf5e1dc83d6924f 0x154a2a7c4330a9d) (w 0x10d42ed45538866 0x11ae1dd846a8bb7 0x9c22a8c4330aa1 0x13c0a5427180a2)))) (q (q (q (w 0x53e027814e8297 0x11220a6c04f0299 0x10bc2254449885e 0x1a602680688897) (w 0xf3a033c04d00cd 0xc3448043cf876e 0x24be21a892e9203 0x111209cc0470271)) (q (w 0x12c1e94445884e 0xf5602583d487a7 0xf12031c04500c5 0x10ac29f43c5875e) (w 0x14f6215853c8a7f 0x17522a0c42b0a81 0xebc1e145d5885a 0x15f61da857c8787))) (q (q (w 0x4da22ec3b308b9 0x1241344137808e 0x240e186890284d3 0x26424d6c4611359) (w 0x167c2ed49918a2a 0x1a6c004466d8cda 0x2634c80088d37 0x23a34cc6ad011d)) (q (w 0x1ac404746a98d52 0xfbe37f83ee811f 0x15f222ec70908b9 0x1c7c2be46ad8e32) (w 0x1bfe38d857c8d63 0x183a2bec71d0af9 0x1ccc354460f8e5e 0x1a9639a86a48d53))))) (q (q (q (q (w 0x1c32376c7350dd9 0x1cd439147098e6a 0x1a4639a86908e1b 0x1ab237cc7350df1) (w 0x1cc437946ad8e6a 0x1b4e39886d28de7 0x1bfa36dc7310db5 0x1c5400446ff8e62)) (q (w 0x23e38a808e8013 0x1afa1f7c71507dd 0x1ba436346bf8dd2 0x1b3e37486ce8d8f) (w 0x1b7a36bc6e90dad 0x1ba437246df8dd2 0x1a6e374869a8dcb 0x721dbc3b70039))) (q (q (w 0xeec00e43f387e6 0xeb61d6801c8777 0x721dcc3b90039 0x1d3c00e43fd87fa) (w 0x1c5640f801c8dd3 0x7238cc8210039 0x1ef400e471b9036 0x1c7e41c801c8e3b)) (q (w 0x72391c7a10039 0x1f5c00e472f9052 0x1cce402801c8e63 0x7239ac7ef0039) (w 0x1e0c00e474f9062 0x1e8641a801c8f07 0x100a00ec82d0039 0x4420140198032)))) (q (q (q (w 0x6e00d84028023 0xf4a201c7530805 0xec41ea43d38762 0xf4e21483d287ab) (w 0x1c621eac42907a9 0x10c41eb47198eba 0xb6616c866c87af 0xee21d6c7510759)) (q (w 0x10c37443b980a6 0x1ba63ad87148cdb 0x26b2201c75d0805 0x1d5c38d47158c6a) (w 0x1c763a0871c8e37 0x1c8a38fc7750e3d 0x1d9439747238e7a 0x1cf63b088248e5f))) (q (q (w 0x1cca398c7450e61 0x1d2439a47338e9a 0x1d063b6874e8e6b 0x1e823a7c7390f05) (w 0x1da400e47538ee2 0x1d7600c8732803b 0x1cf23c1c3b70925 0x180c24947a18032)) (q (w 0x1f5e2ff84908f7b 0x1fbe18183050d29 0x2352402c5d70b51 0x225a40dc2e30b5a) (w 0x207e41588510ece 0xf52410c5ff091d 0x17a2412c429114a 0x643a0482985d2)))))))) (q (q (q (q (q (q (q (w 0x934016482d8036 0x3fc03683c100b6 0x16e00d87a0805b 0x246a036c0611281) (w 0x6439147a18a5a 0x643a748318036 0x172441648358036 0x194c32b86330c6a)) (q (w 0x22962d585e89073 0x246e00c801b0e39 0x18cc31a85c90021 0xa1a4d6c6530cae) (w 0xeea50bc0090dc6 0x14c23284670036 0x235251ac4a70952 0x43c1954a3f8876))) (q (q (w 0x17042d44a41861e 0x48408787409487 0x291e1788386948b 0x202c4d6801b0eb9) (w 0x18d432b85c90b82 0x443994a498ca6 0x1cc2525c01b0032 0x293600d80190022)) (q (w 0x9f2527c45508ed 0x4448d4a5185e6 0x18cc31a85c31237 0x250c3e186570ca6) (w 0x29564c9884294a7 0x57252bc06104f9 0x296e02e8a5983f2 0x2352058c4430161)))) (q (q (q (w 0x20e252ec5310a6e 0x20b241cc857135a 0x26b62e1882d8022 0x194c32b86330c6a) (w 0x19fc3294a5f90ae 0x99413c4a61818a 0x1a6437983d294c7 0x2426306890894cb)) (q (w 0x1c02533c5cf0df1 0x29ae2718a6989de 0x2422536c30b0651 0x13cc23b4a6f8c56) (w 0x6439a4a7181ea 0x29ce3fa801b0022 0x29d60fd81ed0f59 0xcf4073812f02b1))) (q (q (w 0x9ec1218265065a 0x293253bc30b04fa 0xd944844a4d8fba 0x16f45264a798c56) (w 0xda434c4a7b8b86 0x14dc09c436986ce 0x29fe1258a5694fb 0x2a06023804502b1)) (q (w 0x292a418c0111061 0x4bc1a04a4b9016 0xdcc4484a8384ca 0x19ca542c3ab074a) (w 0x2622543c35f0b9a 0x4402d4a8986ca 0x6340d7812a80b7 0xa4c17e80170126))))) (q (q (q (q (w 0x106c15a82b70596 0x18d42c3882d007e 0x171419786550c66 0x21ca545c85704ba) (w 0xd940fd887b0cfa 0x1952546c87f071a 0x1f2a547c6330b7a 0xe0c1858a8b151a)) (q (w 0xbf2545c2f10f22 0x2a4604e8a8d8126 0xca2545ca8b0ff9 0x2a561a18a9384ba) (w 0x9645224a978616 0x2a6e06c86049533 0xf41858a990256 0xc2c194832b0c32))) (q (q (w 0x27544a7897a9533 0x291411a8339067a 0xd0c185876d10ae 0x210c030827692f7) (w 0x4ac06a833d04ca 0x18cc31a882d12f6 0x1f2c1748a990bf2 0xca4121803d152e)) (q (w 0x2a2c40983430656 0x1ff418588570f22 0x2916178838c92f7 0x19824bdc97b14bd) (w 0xe4c1a04a5f86da 0x138c23b4393867a 0x27f43f24a8b88a6 0xe1a54cc8650f22)))) (q (q (q (w 0x25ec54c4a9d86ca 0x2a661af865e92f7 0xe3254fc2db0755 0x2a8e1788aa183f6) (w 0x27c24bdc97b10f1 0x13bc1e14aa584ca 0x115423b8479154f 0x2aae2aa84be9553)) (q (w 0x4bc19e858d095d 0x17e440384bb129a 0x171432a86010bfe 0x1a0c2b383510f72) (w 0x2ab607d8943097e 0x18ac1b585d30cbd 0x178c21d8a66955f 0x16dc37c4a678bd2))) (q (q (w 0x2ac61748a670b5e 0x2ab43e98683097d 0x18ac29b8a5e955b 0x1af455481389567) (w 0x15c35586af0dda 0x2aa60ab815d14b6 0x2c602e82f30161 0x155c37c85cf0cb9)) (q (w 0x1a4422a847709de 0x28ba55aca8b0d56 0x10ac32e4a2f8766 0x9a413d4ab7885a) (w 0x2aee4f582029573 0x6f60dd81bd0cc1 0x11dc23c840d0785 0x1bac3488455157b)))))) (q (q (q (q (q (w 0x297a55fc6a90d56 0x4e252fc62b038a 0x24b62288455125a 0x197425485330fc1) (w 0x6bc2e78927129e 0x293420280810df2 0x19542ff85f90c6a 0x1f5455b8659151e)) (q (w 0x2aa2560c5c50fc6 0x264c0f784f3111a 0x2ac43da8ac10f32 0x2adc5458a5b0d56) (w 0x2acc3ea87430c56 0x2b0e3048aaf0fc6 0x2b16183822906b5 0x114c27185310995))) (q (q (w 0x2ac456087b4958f 0x5dc56387d5156e 0x18ac3f180e7035a 0x1aac0fc80b09583) (w 0x1e640d9806b1582 0x2abc56180e701ea 0x1f4c34187e31566 0x2adc55689fd0e86)) (q (w 0x2c64bd86090c56 0x1964556c5550d11 0x114c26184769583 0x223420688ea9587) (w 0x2b2637c87130a7a 0x2abc2e786ab0d5e 0x1d0c32f8ab71192 0x198456189fd0faa)))) (q (q (q (w 0x2326304862b06ca 0x2b2e0f281c502ad 0x2b3617781f70715 0x18ac3308acb1191) (w 0x23263048365159a 0x9fc52686331485 0xc1c398835d0312 0x1aaa521c177044a)) (q (w 0x18ac55b8acb955e 0xbc41c54acf8e86 0x1a4456781e515a3 0x6b4040807d1486) (w 0x39c07580f90366 0x1e643da8acd1192 0x17344fe87430faa 0xd944c4887f0cbe))) (q (q (w 0x25ec304862b0162 0x232644e87d08163 0x18ac0de8a5f02ad 0x1fac34187fa9487) (w 0x232407d87d0959f 0x4cc1ea40b18162 0x1844a6843d07c6 0x1a6455f86910de6)) (q (w 0x23265178a810d56 0x1f3c569c5c50ca9 0x2b5e56987b895ab 0x2b664a18ad50cfe) (w 0x2b6e3f4867f0fa5 0xd841c34ad995b2 0x4e40ac4add85be 0xc570c05715bf))))) (q (q (q (q (w 0x1abc37586bd0786 0xe22571ca810d52 0x1f8a572c1e506c6 0x2ba633e8ae79546) (w 0x31456c889d0fd2 0x1fa45748ada95b3 0x2c60588ad901f6 0x8b41d082db04e9)) (q (w 0x60c1ab835b06be 0x288c37c4ad9800e 0x156c2ab83af1466 0x2adc23b847909de) (w 0xd0c3f84a239516 0x15c55a8ac515b2 0x1af409c894d02b2 0x11540c184510d5e))) (q (q (w 0x288c1d985f50d82 0x2adc5578a8b0d56 0x18245408a430c56 0x2a9c4754ab583de) (w 0x1aa43758aa9111a 0x57402b89651502 0xecc1d78478954f 0x2a9c55a86889553)) (q (w 0x18ac55b86590aaa 0x2b6e3048aaf1486 0xa041ad81930535 0x90c12e87c905d2) (w 0x15c13482788327 0x3240c9869115d3 0xca4121803d0256 0x18ac18583430656)))) (q (q (q (w 0x64e0c78aaf1552 0x2b3a575c25d0f91 0x2baa0c9c6830326 0x15c194827d05d2) (w 0x2b3c348802b0686 0x17d4183830908f2 0x2aa4341819305fe 0x13f42ce86f88327)) (q (w 0x11dc2fb835b09d6 0x5ee554845502f6 0x17dc27e857b0df1 0x201a576caa908ee) (w 0x2bb42288139129a 0x132a577c609156e 0x114c0be84eb1586 0x1be42ce835a95e3))) (q (q (w 0x17dc27e819515e7 0x56409c8451111a 0x5ec577869100ae 0x2aa455b8af11486) (w 0x5ee304862b1502 0x11e4348802b15d1 0x17d41838309032b 0x2aa4101819302f6)) (q (w 0x1b7435486c90d56 0x2abc35786bd011e 0x290c3158ab71502 0x186c435417b8c12) (w 0x8d4348833d0266 0x2bb2099c12f044a 0x1a443d6845115e2 0x74064810f0272))))))) (q (q (q (q (q (q (w 0xca4195803d0266 0xc2c55486830686 0x1abc35e86ab100e 0xc243484133959e) (w 0x57402b8133060e 0x2b6c0bd815712ca 0x18ac55b8aaf0d56 0x18245548a431502)) (q (w 0x2aa40038abe8267 0x64e34d8a6882f7 0x17dc13486ad0db1 0x9a2356c22708aa) (w 0x10442dd4a698db2 0x1a44015824d08f6 0x18ac3568a690e1a 0x1b62356c2271552))) (q (q (w 0x9a4015870d8d22 0x1ab42fa830908f2 0x179c13e8595044e 0x2aa454085e904f6) (w 0x57405780ad0116 0x4cc356c60900ba 0x1abc2aa8ac88267 0x2abc2e786890d56)) (q (w 0x18243158ab70cb2 0x11dc20685049593 0x1c4c29e845111d6 0x2b0c35486af0e16) (w 0x11dc20684788e17 0x2b345618ac8881b 0xe0c1b286610cbe 0x2a045218aa90266)))) (q (q (q (w 0x2322099c6090c56 0x232600380030612 0x17dc206818315e5 0x1b045458aa914e2) (w 0x10ec277855c9593 0x60c1b7835c959b 0x264c1e188e486df 0x2aa4348828506de)) (q (w 0x2b843608a811516 0x11442a08acd0df2 0xdbe5548a8b1592 0xdbc2fa83070329) (w 0x1aa43758aa91192 0x1aac04786e70dba 0x2a0435786bd0e26 0xdbe20686f8832b))) (q (q (w 0x1aac0ca85f10c5a 0x6565408a8b1552 0x1b9e42e867f1011 0x2b262f3843d0785) (w 0x1bec2cc85970bc5 0x1c18485f715b7 0x8ac13a4ae185c2 0xac13e4ae984ce)) (q (w 0x2ba456d4aed80ae 0x17445644adb85c2 0x1a54346898b0dd6 0x2bb456d85f7060e) (w 0x2aa423c840d15c2 0x2b261708a811516 0xf0c47281831589 0x99c13d827500c2))))) (q (q (q (q (w 0x1b1c5458aa90d36 0x2aa4380868f0dd6 0x26bc2f14adb9516 0x2b6a574c5d115c3) (w 0x150456f8acd00ae 0x2a2c564845108aa 0x1c4435d82e11502 0x9ec16385e69593)) (q (w 0xb840308adb887a 0x2bbe37583c295bf 0x11e42068aed0ded 0x2a2c5548ac90be2) (w 0x11ea564cadf05c2 0x10ec27785e9081e 0xb845748ac90df2 0x2aa406286e7032a))) (q (q (w 0x115409c4ac99516 0x1af455e8af388a2 0x2af635486af0dd6 0x2bd6213842b0ac5) (w 0x25944c08a811579 0x7ec57a815d00ae 0xb7c1b0838a957b 0x2af656481fb157a)) (q (w 0x2bba489c9130bed 0x244c1838ac98d1a 0x244e55484790dee 0x244e48985f506ad) (w 0x17c431686f708f1 0x157c2778aa91226 0x71409881bf00ae 0x25940ab815d0386)))) (q (q (q (w 0x2a0455e808d03ce 0x2b7c1e1408d9516 0x1be434786ab0dd6 0x4c65408a8b1552) (w 0x2094375806d0785 0x2ba2489ca810d52 0x314098891305c2 0xf041708ae28263)) (q (w 0x11e4305813115da 0x4c604685ed081a 0x2bd21e0c3bb0c09 0xd5a489c6e703f6) (w 0x55c0dfc1c3037e 0x17bc2f5813103ce 0x17a2046c913011a 0x195438185ab088a))) (q (q (w 0x259456883610d52 0x1a5a098ca8105e2 0x141438786af0ba2 0x23c39585d48a0b) (w 0xbc42828ae08e1f 0x9ec11382689227 0x1b74577806114ae 0x2bb41b086a9011e)) (q (w 0x1845644abd85e2 0xd7413d83070612 0x178c38782c3058e 0x131c55e86550b56) (w 0x2bb448983ed0c5e 0x2aa4062847708f2 0x253255ec1ed05e2 0x1abc57786bd15e6)))))) (q (q (q (q (q (w 0xbc45768a810d52 0xd74363818295c3 0x178c2e882c30e02 0x2b841b086550b56) (w 0x114c22a891308f6 0x7b455e85f50be2 0xbc455480c50262 0x8b413a41319502)) (q (w 0x1024203847a9227 0x16ac55ec5e9080f 0xbc406281310caa 0x109c21685e68263) (w 0xbc4572813115c3 0x235e46b88168263 0x2ba633f868310ed 0x234574813111ad))) (q (q (w 0x4c60fb815c811b 0x17452d8ae911ae 0x2c44bd8133011a 0xcc4185834e811b) (w 0xa8c3dc4133865e 0x6cc121806b0556 0x2bbe2d5879d0266 0x2bce18583430655)) (q (w 0x1f438f830f065d 0x175257ac9030556 0x19fc4234af78e5a 0x10f4062865515de) (w 0x19542d580e70bd2 0x2bbe06280f51546 0x4cc3dc82ab0365 0x2bd40d94af98f3a)))) (q (q (q (w 0x2be433f87b30f9e 0x2bd41748aee95eb 0x39c0628aa30caa 0x138c2af4aef81ea) (w 0x9fc1cd82ae95eb 0xd6c56c825d0b8a 0x2b1c5628ab10f6e 0x1b043488177060e)) (q (w 0x1d1c3cd86ab035a 0x1fb45578ab71566 0x64a562c62b15e6 0x159411385310b9e) (w 0x9f413d85630bce 0x1740fc82f30886 0x2bcc3f68ac5010e 0x2adc32c85550d12))) (q (q (w 0x9e20c9c6090c56 0x18d43ae4ac580c2 0x195448180810c66 0x2be43dc81b30072) (w 0x1d763ce880b0266 0x3d4073819315dd 0x17520c9c0f901d6 0x1c0c395844507d2)) (q (w 0xb1c02286a9011e 0x295c13e8275084e 0x16ac12185e90bc6 0x1eca56cc6550266) (w 0x212577c7ad0cfa 0xaac2108039014a 0x6cc32a813315b2 0x235c1788ae515de))))) (q (q (q (q (w 0x9f256cc0c515d2 0x2b441218aef82aa 0xe0c1b282f10266 0x295c4034af981ce) (w 0x2bf6099824315f7 0x2bf2567caf3159d 0x2be4567875d05d2 0xd9443f475d81ce)) (q (w 0x9f40aa838a959f 0x64c3ae8ad895ff 0x2c404680e701ea 0xd8c0bd408d92f6) (w 0x11dc2ad8ad106c2 0x10f4495800308aa 0x2b42058c2f10bd2 0x2c20bdc36303d2))) (q (q (w 0x2c63c38737135e 0x1a5435585d11315 0x4843a741938d22 0x8b414f475d821e) (w 0x1ac15582750ef2 0x1d7409981b30486 0x9ea116c2250b56 0x9a214fc2750042)) (q (w 0xb1c568c6990db6 0x178c21d8193053e 0x16ac116892b0bd2 0x2a2c3bd80b10caa) (w 0x1e1c39b8781113a 0xbc4474877702f6 0xa8c3bc40b18efe 0x16ac121806b0556)))) (q (q (q (w 0x1ae32a81330366 0x91c34881fd0d55 0x3c40818add071a 0x39c035877b112a) (w 0x5ec47487770162 0x19f43bf878f05e2 0x1e043ca80c50cfe 0x291a035c7870e6e)) (q (w 0x8b603580b186ca 0xaae12a89550035 0x1d72495c1f50711 0xd0c579832904b2) (w 0x1aaa56cc77d0616 0x2c062f48a670886 0x2b663bf8ad90eed 0x2c0e132824304e9))) (q (q (w 0x1df41a183390652 0x7cc2b24b0586be 0x173c2ee8a5d160f 0x17e458286610cbe) (w 0x16ac20786550c02 0x1e1c39b87811602 0x2c165598aaf0c56 0x974584c5c50b0d)) (q (w 0xef458282e90ef2 0x2a2c56c88e509e6 0x1dfc341878f0c12 0x1aac2e789e495b3) (w 0x13bc348869b0e02 0xef423c847b08aa 0x91c12785c50b0e 0x250c18e87790486))))))))) (q (q (q (q (q (q (q (q (w 0x2a2c56c877b0602 0x2abc3c387370f02 0x1a0c3c786091566 0x1df2035c06b0efe) (w 0x2796073877f15e6 0x1e2431986351069 0x1f40408ad3106b 0x4043bc87770366)) (q (w 0x39c4f2877b1286 0x25ec046822d00d6 0x23602e813080d7 0x55a098c24314ad) (w 0xd0c194422d8386 0xbc43dc49e58616 0xdd41a64ad985d2 0x194a582c3ab074e))) (q (q (w 0x17145294b0b818a 0x29243dc4a538fa6 0x2a9c55881fb156a 0x1ab43558aa91516) (w 0x2a04521862b156e 0x2aea558c609155e 0x173c4b286f915e2 0x17a42f18407088a)) (q (w 0x1c1c3558aa90c56 0x2b62383ca810d66 0x11441b74a499492 0x197c561853d0b9e) (w 0xdbe5548ab70cc2 0x1c1c16d83a71491 0xd7c1b286570b56 0x1c5c3558ab106de)))) (q (q (q (w 0x2a0455786ad0d66 0x18243158ab71486 0x23240c183569563 0x17d454581ef0d82) (w 0x1ab43558aa71446 0x18ac5408aaf156e 0x294a0c1c6091486 0x16ac53382db074e)) (q (w 0x7ec0c1835f0cae 0x1aac5548a8b154e 0x290c3158ab70d5a 0x60e3048aaf1502) (w 0x294c38382db074d 0xd7c1b286570b56 0x1c5c558818306de 0x2a0452186ab0d66))) (q (q (w 0x18ac55b8aaf0d5a 0x292457e41838c12 0x29cc4b1879a9193 0x18cc31a88c915e6) (w 0x39c329865715f2 0x18cc31a8a4c9193 0x195c0d984210ca6 0x3ec07a88c90f32)) (q (w 0x60e585818301ce 0x572464c60b1249 0x25ea0f5c05d03d6 0x20d20c1c06b0306) (w 0x18d431987890022 0x195c32985c3106b 0x218a035c06b0306 0x19fc33e880d1546))))) (q (q (q (q (w 0x16e425805a8307 0x218c5578ab31601 0x1304567880d0d06 0x170c3e2805b05d2) (w 0x1d7c2d58a8f0b8a 0x21a430488491046 0xbf415549638306 0x63439e809d0126)) (q (w 0x6cc0d7810f0242 0x288e02d884b0102 0xd9451189890f51 0xe6c15b4a498706) (w 0x9742c383290836 0x16c3008a49101a 0x292632a86330c6a 0x20f2529cacf10d1))) (q (q (w 0x20f2533c3bd1342 0x299c2c3824314ae 0x294c406868310c6 0x21a452487c505d2) (w 0x1f124b1c18312c6 0x1ea2524c9430b8a 0x113607380f3089a 0xc741218a670b0d)) (q (w 0x18cc31a805b089a 0x203434188630caa 0x1f141808a490162 0x258c3ef88691286) (w 0x170c02d41838306 0x195c32986330c6a 0x258e079831a889b 0x1132524c52d0cc1)))) (q (q (q (w 0x25ec035878b0306 0x4400c875280d7 0x64a0c1c85b0036 0x17a42038505149e) (w 0xb1c38741938bc6 0xc240c080d2889b 0xe2c57f869502a6 0x1c0c354836104ce)) (q (w 0x11342f384450e0a 0x9d413e805700ba 0xfb41f382f114ae 0xb2c546818c81a7) (w 0x2044aa8949035e 0x161c2d581928303 0x113c23c83bd15da 0x64e26086390c0a))) (q (q (w 0x227a0c0c5c70301 0x16fc3028587089e 0x64c0c081830c6e 0xc34194834f0c2a) (w 0x2340c0c753044a 0x4cc0738121021e 0x155445d87b104ba 0xbc4572868b0d0e)) (q (w 0x2164419876f0706 0x64e035879310ce 0xc2c1a183750675 0xd0c1ba833884cf) (w 0xe2e30a83098616 0xfb60738af30ffd 0x184c133444d9486 0x4bc09a886f0ffe)))))) (q (q (q (q (q (w 0x4d41f68156826b 0xd0c3ff413583ce 0x14161af83a104cf 0x4d6340813510e9) (w 0x4d443e86090899 0x2b8c412806c826b 0x17b4305840d08f2 0x21120caca5b032a)) (q (w 0x21643b7819515be 0x1d4a226c659032b 0xc3c18681b300fa 0x39c07a832f0f62) (w 0x1a0422688748e1f 0xe6c536444d902a 0x1c4c1b785050ffe 0x1ab42aa86af0d56))) (q (q (w 0x1a14304862b155e 0x974387844d10fa 0x205442c876f026a 0x1ac3c988670326) (w 0x934038419392f6 0x1c6141829d0542 0xa8617483e90b5e 0x9ea1f4c5b71579)) (q (w 0xf0c030894d1506 0x114c0698479049a 0xd7c55183e90e02 0x2b3c37586b310fe) (w 0x2b9435486a30542 0x22ec1c681f715ba 0x90c13e42a185d2 0xa8407381550266)))) (q (q (q (w 0xe343ff86150616 0x20cc3b783830d0e 0x1416174879310b2 0x2aec57689650785) (w 0x1c042298af108f2 0x1acc38386eb0b5e 0x2abc35685550d52 0x21f434286090c56)) (q (w 0x216417483e9089a 0x20541f6876f1066 0x1f342828815026a 0x1ac3c988670326) (w 0x27f43f3413592f6 0x1e4c43381350327 0x1c2c330413580d6 0x11363048a4287d3))) (q (q (w 0x141613e822704f5 0xa82351c07d0081 0x1dbc3ff86150616 0x27f43f388591066) (w 0x48408781808543 0xa843e6825d0266 0x20cc3b7887d1546 0x27f43f3838310b2)) (q (w 0xbc445d87b115ca 0xfa20c0c793011a 0x18ac55783651546 0x1dbc04681810c12) (w 0xbc445d8ae510b2 0x55444741818f26 0x90c12e827d0f9a 0xbc41c187930266))))) (q (q (q (q (w 0x27f43f3818101ce 0x7dc34c41818f26 0x1ac0c088668543 0xd0c1d2418192f6) (w 0x1c1e4a187e687d3 0x1ffa387c9e713b5 0x1c3c17c83a706ea 0xe924edc77110b6)) (q (w 0xdd41f449e784ce 0x2054529c7ff07d3 0x250c4ed87cc94cf 0x65443a8a670fce) (w 0x219c3c9881510fa 0x20541338a9e832b 0x20540ca82db160a 0x2244582419590fa))) (q (q (w 0x294c3f389430f9a 0x1dc442d8195036a 0x1f9a0cac81510fa 0x21f40ca80fb14a6) (w 0x65640a879310ce 0x1ab440a8ab5154d 0x6d63048aaf10b2 0x6d41b7835f13cd)) (q (w 0x1c4c355862b102a 0x182455786ad0d5e 0x94a0dac8590ede 0xfb440a42678da2) (w 0x21120c9c193036a 0x6f40ad81b580c2 0x1824315819314be 0x64e3c98867032a)))) (q (q (q (w 0x64a0cac05712b1 0x4d44bd806b0302 0x4d61ba890e80d7 0x4cc2c380e7113d) (w 0x2a0455488d48303 0x1a6436982528327 0x9ec13e8049044e 0x2b840c980f902aa)) (q (w 0x16d42d985ad09d2 0x7dc56e86410c86 0xbc43128ae5071a 0x904132829e844f) (w 0xffc112828d04a6 0xcbc511810f0242 0x130426280d304ba 0x1b4c37c87c50616))) (q (q (w 0x16d42d985ad0fee 0x190c34c86ab0b56 0x1ea40fb8add0c82 0x189457288bb071a) (w 0x208c3af82f10706 0xc5c11388490ec2 0x1a1c2aa865901a7 0xdbe31e83830d16)) (q (w 0xfb6213842d0bc1 0xf0a356c7030889 0x1a0440046d395da 0xecc1d78474913f) (w 0x2adc340885c92b3 0xc3c39a497b90a2 0x9740d9832f00fa 0x8944edc7b70f36))))))) (q (q (q (q (q (q (w 0x279e07387010d36 0x288e213842b0ab9 0x96438e810f0f2d 0x2bcc194826104ba) (w 0x1fea529c3430616 0xb8455d844d113e 0x1a043fd489f9502 0x6e44a64a6793c2)) (q (w 0x1b4e44f82030da6 0x13ec541c5b30c7d 0xcc415383a0951b 0x1414534827a854f) (w 0x292a54fc05d05e6 0x181404086370c72 0x113c2fa861512de 0xc341948181069e))) (q (q (w 0x43c090873312df 0x1a1c3ce825d0266 0x48400e4aa78f72 0x1cd2558c7ad021e) (w 0x1e6c0878ab58242 0x11540df8138957b 0xf0c23c88eb0bea 0x1c0434786bf0dd6)) (q (w 0x20ec0dfc0571552 0x2b0e4b2815702ba 0x1b4c1e182f314ad 0x1c22a825308f2) (w 0x1b4e179889e800f 0x294c1128abd13b5 0x2a04003869a913f 0x1e36b86cf1552)))) (q (q (q (w 0x56447581b90271 0x1c001805715da 0xc5c52986d3113e 0x1a3c37587010d7e) (w 0x2b0c52987f31552 0x1d1c4f34003954e 0x294c53387ed12f6 0xc07580f9154e)) (q (w 0x16b427f84f109d2 0x190432185ab0b6a 0xe312863d151a 0x140a003c3751229) (w 0x173c32f45038dfa 0x1bf603083e08da7 0x1dc1a189d5054d 0x16d452987f6854f))) (q (q (w 0x1aca44fc6250c82 0x182455781eb089a 0x1c04431868110d2 0x1d7c44f84ed09f2) (w 0x16cc32188491046 0x227e31286410b5a 0xadc2c3803b0e79 0xcbc1cd830f061a)) (q (w 0x97444f80e70662 0x19042d585b50f8a 0x18941b78003101a 0x7dc1c6400380d6) (w 0x4ca44fc2ef06df 0x1bdc475497b84ba 0x57433080570a7a 0x64c101836b12ca))))) (q (q (q (q (w 0x1c04367844d0c12 0x161a0c9c6f90e22 0xa9c0d9444d84ba 0x217c3d987cf054f) (w 0x14f630489e10eea 0x1b3e4fe82270fa5 0x197c1ae85df1225 0xbcc28246f7860e)) (q (w 0x1bdc1b686b300ba 0x28c14582af0486 0x6240c280191122 0x1d0c34d82250e62) (w 0x1f743a287db0faa 0x1bde0bb8aaf0b56 0x2abc37c8a9f0325 0x20437b41938c12))) (q (q (w 0x6cc0d6807700fa 0x64c07380eb01f2 0x1a043f486f78c12 0x1ed43cc87e30e02) (w 0x16b427f84f109d2 0x190c3ea87db0b6a 0x1b3c1c189fd0c82 0x1a42388c625151a)) (q (w 0x276e3558913848e 0x299e31285ad0c81 0x1aac07480f71225 0x2b9444f889d0632) (w 0x203454fc30115ba 0xd5c1608286954f 0x1b8c4c584c706b6 0x91c20880090d2a)))) (q (q (q (w 0x23ec32080e901ee 0x18944a1889d0632 0x21243ef8a670602 0x1c44004c75f1046) (w 0x28a001c06b0006 0x23ac144878d0292 0x99401583410482 0x9f4282827b04a6)) (q (w 0x29405380e70eba 0x1aac099830b0c2a 0xd7c1b1825d0efa 0xe341c387790dae) (w 0x16d434387010df2 0x1ce431e85ad05e2 0x1e243c387370f02 0x19042088add062e))) (q (q (w 0x190c27f877709d2 0x1c02015c77f0c4a 0x1044274869b0b5a 0x19040788103048e) (w 0x1dec44e889511f6 0x1e04312802b0daf 0x11ea015c7870e6e 0x294c3be471181ce)) (q (w 0x190432185b509fe 0x9841984abd8c4a 0x2b8e54987789587 0x1e5255ecabd0055) (w 0x13c43c78a190d02 0xac55e877b11f6 0x1e2c3c087370f0e 0x2352001c06b0006)))))) (q (q (q (q (q (w 0xd9c1c3402b8592 0x13c44e3436785be 0x2af6443806a9433 0x64c399896f102d) (w 0x4cc073810f0242 0x13fc27884e90f3a 0x16cc2d685ab0c4a 0x1ee412e88031012)) (q (w 0x190c18b82270b6a 0x115450941938c4a 0x12456842278bea 0x9d4132833892df) (w 0x55c4b281be9427 0x64c55e41bf82ba 0xc3439a419380d6 0x294c1978abd861e))) (q (q (w 0x2be60d9807d04ba 0x2be457eca530f35 0x9f4346826695f3 0x99e02e82f30a0a) (w 0x1fb24f3ca5313cd 0x1d443dd879f054e 0x6e44b24aff903a 0x80c1e18b05929a)) (q (w 0x1a3c0df86cb0dd6 0x1fca586caa90df2 0x6e40ac47f394a6 0x6fc58680570406) (w 0x15e55486f90d96 0x6ec0dbc1b706ad 0x1b2c23c82030bea 0x2aa437c81bf00ae)))) (q (q (q (w 0x6fe01d83ce80af 0x94c1138aed08f1 0xbcc282827d050e 0x1b14045808900ba) (w 0x1a5c02b86e30daa 0x13c427487f307de 0xe0c18b862509fe 0x2aa42d985b50b5a)) (q (w 0x279a02bc6250c86 0x9e2044c0e715fe 0x114024800504a6 0xc5c1f786d50112) (w 0x1fcc0738aff000b 0x3ac2d985ad09d2 0x15c2da80f501f2 0x3e407580048113))) (q (q (w 0x1607380f515fe 0x14f41f4844d0f6d 0xd0c57c87b68407 0xf0c52b82db0756) (w 0x1a3436886eb04a6 0x5fc1ae4253862e 0xe9c375835f0d52 0x18416d82e10786)) (q (w 0x8c4115827904ea 0x94c18385f7045e 0x1cfc153874682ff 0x5fc3ac80430e76) (w 0x114c23a83bd0406 0x2bfc07c80eb000a 0x99a002c0e701ea 0x1fcc0024087810e))))) (q (q (q (q (w 0x3e457f8089010e 0x15c07380f501d6 0x18942d685b50b66 0x22b2002c5ab062e) (w 0xafc13a40578c4a 0x144434087858e 0x1603580030326 0xbc45518a9d01a5)) (q (w 0x484087873c8113 0x1ac044880c81a7 0xd0c5424089800a 0x16d43e287f702ff) (w 0x224443884b0ec2 0x16001806b000a 0x6042828287044d 0x1b1c37286b3014e))) (q (q (w 0x1c043bc836304ba 0x16b42da838d070e 0x1cdc3c0862505e2 0x16ac3bf8add0f0e) (w 0xd8c0db83888113 0x15c04486408303 0x189432184fb09d2 0xbe438740898f16)) (q (w 0x7142af419385b6 0x5fc3be41b78372 0x189432085b50ef2 0x1404487890e72) (w 0x1f7a002c06b0006 0x1d7c4118849154e 0x64c44240898d9e 0xe0c37b417f86ea)))) (q (q (q (w 0x1ed43ed87d50e02 0xbe448241938f32 0x5fc1a683a50756 0x16d43da81930fd2) (w 0x1f743a286410b5a 0x13ec27480570f32 0x189432184f10fc6 0xc002808913fa)) (q (w 0x14035800900d6 0x1cdc3c386d68007 0x14001878b0f02 0x270a001c06b0c4a) (w 0xbe445340058a5a 0x22627f8a3a8013 0x271a0bfc4f10c85 0x5f4563419389fe))) (q (q (w 0x11a41878604838b 0x8be17888ba8407 0x1e6a129c10f065d 0x290438e4267956a) (w 0x98438e42a78f2e 0xc3c186825d058f 0x190229ec32b0662 0x13a432146978b6a)) (q (w 0x1834299865c8d8b 0x1b3e2a388b28d8f 0x1b461888313076d 0x1b5622b84591115) (w 0x1b5e18583450679 0xce419d826f1269 0x2082371c34713aa 0x123a372c7d7082e)))))))) (q (q (q (q (q (q (q (w 0x12dc30185190232 0x1c3e13289728def 0x4aa3b0c24f13b5 0x18943ff47d7807a) (w 0x66c01280728fe7 0x1952012c4c9033a 0x123a039c4930b0a 0x97c1ff419b8c06)) (q (w 0xbc452b419d84ae 0x229e0f78156910b 0x241621e81f50ac9 0x194a49ac2e914ad) (w 0x276e31a89738a1e 0x25a24f3c43d0bcd 0x110c51f4a3b81e6 0x2a76314865c947f))) (q (q (w 0x5c2553c50f091d 0x2ad608e8491006a 0x1232563c62911a9 0x114424c4aed88be) (w 0x2b1e3138ac695f3 0x26f430181db1411 0x158a4dec4a70956 0x22441d14a09887a)) (q (w 0x1864136834095ff 0x281c19d4b0d8622 0x2c3e2708642940f 0x2722588c0cb026d) (w 0x28f418d4b1381f6 0x173c46a4a3d8642 0x18843204b158ba6 0x206e171881b11aa)))) (q (q (q (w 0x85c10389d515fd 0x72c0e78a0695ff 0x1fbc074831a940f 0x2c5e35586990d22) (w 0xc8418c80f70fdd 0x39c270848e9633 0x14d429788d49637 0x2c760ee816a8a5f)) (q (w 0x2c7e17781fd0719 0x190420884e51315 0x188c3214b218c86 0x1a42592c4e51647) (w 0x190a07cc0eb01f2 0x1be258dc31b1636 0x2692593c4e509ea 0x190247cc4f111f2))) (q (q (w 0x158a310c6210b62 0x24ba055c0ab014e 0x18541d283a3140e 0x81c051492f86ea) (w 0x2ca62f8849a940f 0xc6a503c217140d 0x3b434a4b2b81da 0x2cbe27989ba965b)) (q (w 0x2cc62ec83770ce5 0x1572371c6190dc5 0x1902599c4e70a62 0x13b45914b358be6) (w 0x2c8e3088b3089db 0x2cc627c80f31389 0x50c30d84b31199 0x2ce62ff8492966f))))) (q (q (q (q (w 0x157a59dc43d0ab9 0x18fa59ec4e70a62 0x40444649a39346 0x100c18a83c0967f) (w 0x1eda18ac0190022 0x35c26f4b418496 0x6c18a446988d2 0x13c3098892862b)) (q (w 0x224e1fe872f0772 0x2386187834911c1 0x25aa478c25911e1 0x1714467496b8842) (w 0xb4c16b82409687 0x7260e486b485a7 0xb5e42b85bd1359 0x20c219bc33f066d))) (q (q (w 0xc4c4c6433f8f4e 0x1e9e30f89b28d6b 0x20c608080f30f15 0x5ca4c6c3110771) (w 0x5ca018c16f0062 0x9b419e49ad80ce 0xdcc2a84b458622 0x151431c8674968f)) (q (w 0x3dc02c815c9693 0x2d360e8814c9697 0x1fe08a807f0355 0xd5411482bb112d) (w 0xcea15dc1fd070a 0x10cc3384145828a 0x5140514b4f886a 0x2d46187871e828b)))) (q (q (q (w 0x51618989d50289 0x123c2468113076d 0xf0c35c813696a7 0x11d40db810301e2) (w 0x36c5a646b988ee 0x2d362da892881b7 0xcf25aac2430659 0x153a5abc04f00a2)) (q (w 0x76e339867103b6 0xf925acc03f079d 0x10fc2b14b5b887e 0x10fc0fe856496bb) (w 0x119c0a384ae96bf 0x2d8e293865696c3 0x75a1ebc05307ad 0xef41ef41d796ae))) (q (q (w 0x2d9e2de865096cb 0x1cc24dcc1231371 0x1cc25b4c1230222 0xada5b5c3110626) (w 0xc4c3a04b6d8b8a 0x2dc608887ae96df 0x2dce432845f10d9 0x1c7a209c4130895)) (q (w 0x2dd642f801b0032 0x5bc0b880bb00cd 0x91c177889696ef 0x244a44bc0fd01da) (w 0x2de618d831901fa 0x19425bdc43d07bd 0x7c0834b7d8b82 0x2e06270847496ff)))))) (q (q (q (q (q (w 0x2dd642f801116e9 0xe341b081fd0d31 0x9fc1594b83870e 0x6860bb81a106ba) (w 0x20b2159c2571461 0x1f0c48d435d90ae 0x201631b8804905b 0x1d7246bcae911ad)) (q (w 0x494069475d822e 0x246e30d8b6081a7 0x209235ac61b0d69 0xc3c12948258096) (w 0x261630d898484a7 0x712159c5bf0565 0xc044b141c58c5e 0x2ba631186c49463))) (q (q (w 0x24b247acb5711e9 0xecc36a492d808e 0x51600981448dab 0x2bc252ec42b14b9) (w 0x10ac29c4af18c5e 0x14be215852e8a73 0x2c5251fc427147d 0x17c41134b15885a)) (q (w 0x1c2e215870a844f 0x2afa519c3ed1465 0xbd440d4abf9552 0x24b61d9892c9037) (w 0x802113c453044d 0x12d42b949eb93d6 0xd1c19d4b618a8e 0x93c1238694970b)))) (q (q (q (w 0x2e2627288d4970f 0x4e25c5c4f50c89 0x275a09cc6af0d7a 0x1fc24ebc54708ce) (w 0xb2432e4b8d80c2 0x9641974b8f8cc2 0xc6414c86409723 0x22a25c9c30106b6)) (q (w 0x1a545904b9584ba 0x2e661e687bc972f 0x99a5cdc2890559 0x2e761988329061a) (w 0x2e745cfc2611579 0x2c2a5cec18f1482 0x23c41334b0b8a3e 0x63c5208b9d0656))) (q (q (w 0x2e763488a6884cf 0x15725d0c39d0005 0x18a4298865d0bba 0x3ae0758a4e8bbb) (w 0x19525d1c0fb08ed 0x1fba5d2c5c50c6a 0x2d40424ba781fa 0x26aa042c1ad0362)) (q (w 0x17ac32040b580be 0x237646e832e9357 0x1076328841d0ca5 0x11225d4c5c70035) (w 0x170400d4415882a 0x16fc5d444498b92 0x2eae30f89089753 0x256e12b85c712b5))))) (q (q (q (q (w 0x2eb612b8ba90569 0x1ab25d7c3d50169 0x3ec3c846ad8d1e 0xb3e16785da9763) (w 0x9b458681610671 0xb3417e41618c32 0x9ea5d9c2ad0482 0x19fc5a7415382a6)) (q (w 0x14945d1884a969f 0x147c2ba4bb589c2 0x6a5dbc6830436 0xcfa5dcc5270a26) (w 0x884109885309f2 0x2eee1fc83fb07e2 0x1c62596cb2d1315 0x8842564bbd807a))) (q (q (w 0x2efe08b8af2895b 0x1f5e4f287d715e5 0x27da5e0c12515e5 0x16424fbc431086a) (w 0x50c2574bc384ca 0x2f1e0fe86b2978b 0x213a5e4c2e51541 0x95c38c4bcb9236)) (q (w 0x3ec4c04bcd84be 0x25f630d897c9303 0x2f3e18583450655 0xcb25e8c13b0679) (w 0x26c25e9c30b068a 0x7740354bd583de 0x8ee11d827097af 0xeea138c1170661)))) (q (q (q (w 0x13844e34bd988c6 0x2f765c3898a97b7 0x19ea5efc36510bd 0x10d43188be18c2a) (w 0x3c418d4be38866 0xd7c5f18bde97cb 0x2f8e34488de97bf 0xe1a5f3c117179d)) (q (w 0x216c3fa82f117be 0x2e9e5d3832097bf 0x157a5f4c11f179d 0x84c1d04beb83de) (w 0x296c34c4bed868e 0x27e407d8bef970e 0x14945da884b08aa 0x214c5598ad309c2))) (q (q (w 0x250c19f87c3176e 0x10bc21983f11462 0x1d6421283f907f6 0x2f7c405885b103a) (w 0x2ed642b8609155e 0x29045f8c2590e31 0x2794579803d0686 0xcea5f9cbdf1016)) (q (w 0x22040978b151532 0x2acc0f78b3d02ae 0x2a66315881d0eb2 0x212c095888d1795) (w 0x1a0c32984e10a2e 0xcfc0f58a9910a6 0x2bcc073803d17e6 0x1f74185834313ca))))))) (q (q (q (q (q (q (w 0x10cc1f88151176a 0x182421883f907f6 0x2f7c4058b4f10be 0x1f72095c85710b6) (w 0x11dc0738101179e 0x212c42784e108a2 0x88425b84b50aea 0x10bc2198683095a)) (q (w 0x12b65ef880b10b6 0x14cc22181f30ac5 0x213c5578ab30d56 0x212c1238b370d22) (w 0x40407680fd0632 0x39c5e787dd0602 0x20743ac8431084a 0x2fc207ec8570c12))) (q (q (w 0x27944708bcf007a 0x214c07e889d0fba 0x202c5a7885f095a 0x4ac3c4885b17be) (w 0x2f9c44e87dc81fb 0x6a401780669533 0x50c0c6816b167b 0x27c04b84331236)) (q (w 0x1ae25dac43107f2 0x232422889d907b2 0x29aa35cc6090a66 0x232458886b90d7e) (w 0x14cc40e8425159a 0x1ae642b86c70b9e 0x149432a82a90365 0xd7c1d086b91096)))) (q (q (q (w 0x1f0c5da884f14de 0x2acc54c894301ce 0x84c4298be70fba 0xd1c07e833f176e) (w 0x1824315812b0f12 0x10cc1f88b4f10be 0x215c1fc83fb085e 0x3f65ef880b10b6)) (q (w 0xfc45db84ad067d 0xfe41fd842f0866 0x3f630c80fc8257 0x226a154c5c50569) (w 0x9d40d882db0c96 0x1f41548243007a 0xfe404f818d0e32 0xaa61fd80a10526))) (q (q (w 0x212c29284bd091d 0x4bc06a88c9095b 0x14cc537835f0676 0x214c154891b109e) (w 0x250c19f87c3176e 0x10bc21983f11462 0x202c21883f907f6 0x17e42ff860117be)) (q (w 0x216c318885f0f12 0x27dc136826510ae 0x2a4c3e146b981fa 0x2794121827505d2) (w 0x27dc13286b90fba 0x3f43008bdf1016 0x10945f7831c8d73 0x12b235fc81d0eb2))))) (q (q (q (q (w 0x246c35f80e701f6 0x17fc21884330192 0xaa2256c8530f12 0x17e421884351786) (w 0xfe41fd8a31067e 0x1afe4a187c307e2 0x12b435f826d13ed 0xcfc5db88531566)) (q (w 0xd0c3ee8a310602 0xfc43c48aaf0d72 0xfe41fd842f0866 0x217c3048bdf1016) (w 0x215c42d80fd0c62 0x10c42198bc4885f 0x2f7c095880a8863 0x2ef2095c42f10b6))) (q (q (w 0x12b64f28bcf046a 0x157419f81991139 0x9b451f82a90ac6 0x250c22b85cf0f86) (w 0x12b43ee849b0d8e 0xce4097813b04ca 0xd7c1b5836d0676 0x4ac429853314de)) (q (w 0x10bc1a38431109e 0x1874318885f0c12 0x3f430085ff0bf2 0x1d641fc83fb07e2) (w 0x202c42d8857103a 0x13844dd40fd97be 0xaa61a489968257 0x181207ec0fd0fe9)))) (q (q (q (w 0x8a450b442f889e 0xd6c18c8a6701ee 0x1d641808b93113a 0x10c607e8625103a) (w 0x10c41ad82c106ad 0x1f0c4ab87dd0602 0x3f431286410b6a 0x63406480e101ae)) (q (w 0x1e240bb83f9013e 0x115e033816a8863 0x8a4160c2c1142d 0xd5c5338319004e) (w 0xc045c9889d06b6 0x3f4312881d0eb2 0x217c1a28914895b 0xe1c1af83650fea))) (q (q (w 0x1f74470880b05e2 0x253c06480e1095a 0x5dc1fc809f031a 0x1404322409f8862) (w 0x221c07e44318b66 0x43c04182b48d73 0xfc4187895704ba 0x2f72041c00d012e)) (q (w 0xc042568319098e 0x189432180830fba 0x109405083fb0526 0x32400b881d0eb2) (w 0x1f0c2d985ab14ce 0x20e07e86b90b6a 0x161a256c26117e1 0x12b44f246b9879e)))))) (q (q (w 0x13b459644ad8106 0x3f440e8759084a 0x214c0748b968d7f 0x6b45dd821b0f12) (w 0x93c27086bf067e 0xc6447d80e7048e 0x19042d985ad113a 0x10941fc83fb07e2)) (w 0x27c07e881d0eb2 0x189425687dd0602 0x9f81fa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,990908476992716921),(2,1004372544281559102),(3,9408708773487305965718),(4,8707732492637753811089),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1008895386771816544),(18,5435921010194763396725743418581008),(21,18445188599786478742658567536663199750),(22,382846103521042437),(24,7969822190145161576581),(43,8389304349),(45,1053962173800874068),(49,9740205143287027277828),(51,9664798852),(52,10201727113),(53,990908476992716924),(54,53331213467673),(56,663568506002038954070471049232),(57,76473782453571180180054164),(63,66498483964537087903080581),(65,1695891),(66,66498447125092136012382340),(67,7449468964),(68,68725181227028),(70,35735805788177),(71,14942214005766452543494),(79,13893116087),(85,53332622319625),(88,1040449),(90,53331213467665),(98,139105066270805),(105,815240603533221972),(109,117658147291287),(117,50583239335955),(124,118780098020886115820675078),(126,1695868),(131,1703885825068828578298268649308164),(149,121501739556893),(152,90714608631833),(153,864790645264547988),(154,77380661420837475383255223),(155,1252017190694215698),(156,212949262507803467967247810566),(162,609128766129389224053181669520),(165,819742003801809042),(166,963857191877664914),(167,963870386419851410),(169,216193675049508887),(176,7010587004608913285269),(179,9261256434031359631513),(189,6510092319),(191,68727664812117),(192,67074571780127),(193,1135035763589218428),(201,69827377668125),(202,26391299170309),(205,990910679572963476),(206,1058441031262027910),(208,4787195889158277701776605744447538),(218,138546786803721),(219,53332488216599),(222,572024230804463647),(223,116561924366477),(226,572010485097603101),(228,7600855791170697257094),(235,609131183648982553635815882898),(237,633902378359595186578265948374),(245,15944596488209),(257,1126035161471164563),(275,10404346509173064974364),(278,283744370790965268),(279,4362313753),(285,100067236470951),(286,1126035160867070115),(297,99516809453715),(307,101167285051549),(308,161631296610338),(312,828761848245624985),(335,3221536773),(336,980472087565787576298069237766),(339,55617266198335830102474780),(340,959372835650158745),(341,4787228088294237820824163638861981),(345,129204428841123),(349,11145031676969329415303920540315828957373249142788),(352,2150098845114467901217068145491972),(355,6678496064539347533868),(359,139654017663153),(361,860285397108031651),(363,139104127500408),(364,141303285129407),(388,9408947469215358951590),(394,619044377214654561622032826548),(399,3557064724),(411,855785096552431766),(415,1053962173263609884),(430,128657491853432),(435,8523358255),(436,119688341966159519812812806),(439,35737349333009),(448,139650796011665),(453,1148524020133961894),(457,77682560577619534917451926),(470,89070240825411),(475,887298196832829572),(476,109412279795844),(477,950348591616016516),(480,75566940325728392431321220),(481,1459208065542299652),(482,1459212463857246212),(487,116561924366468),(489,21878079559),(490,21878194247),(491,1753287),(492,292183169190877664491053064261),(500,9445881489759424389280),(502,884815),(503,14942340130748496445506),(505,923326993851793540),(510,986377388634980484),(511,1058434982672908420),(513,128657491853447),(515,46734680629268),(518,46734747738132),(521,14027366544),(522,15906635985),(526,140754468946125),(527,995381289220677764),(529,382851052867067929),(535,137455463710803),(536,8389238813),(546,12396644407632368042000),(548,9335119974269313196195),(549,14027423888),(550,129755526897837),(555,55616491349509745386061956),(558,15052948535398095282194),(564,9224371956933029175443),(565,981902380739747986),(568,8117436673482216865932),(595,999917878962077846),(616,9445881518899032973502),(630,8389353501),(641,2150173130585465956269840052797468),(642,3221512200),(663,2150175607069896720337866078683142),(668,2576128491667288936085706539925510),(669,999917878962176150),(670,101167217672236),(671,12913288357932669026334),(672,12913288357382577635358),(679,1008928926708973726),(680,1144037465621479582),(681,1144036915530088606),(702,222108463161378),(746,1648386740300103726),(749,139654017663150),(750,4686004479408149856347),(766,7121271975400382447766),(775,1765480331215822934),(784,8389484589),(803,16980598910),(817,69826371108926),(818,46733808001044),(822,89070240825351),(827,1153061708313116862),(828,8389361709),(838,14351864145614343290884),(839,14352044320389790793794),(840,14499438098204019703812),(841,1825580282690812405835944039596036),(842,14647012050793696116740),(843,8389607469),(844,14610172612439680614406),(845,15089733908562725355524),(846,2150158270771006118235230364327970),(848,3252489),(849,59243748473242993550229637),(850,3219725),(852,14351918195407746891782),(853,14462598659850004201478),(854,2150173129678439523142843855552528),(855,14794640053176776130566),(856,224307486416930),(857,15089787958356128956422),(858,968375087236694163),(860,1062966073983533188),(864,3219739),(865,1067472971340554304),(866,68727664762965),(867,572024230268117079),(871,77078097811945552831226054),(872,887309743919513732),(873,572024230805069886),(874,262469585527588075253608267780),(875,9076622342513851834518),(877,3252519),(879,3350823),(881,62266800977622452996800646),(882,1130522268021661844),(883,1157564200911495232),(884,89070240825423),(886,3219781),(887,3252549),(889,3252551),(891,1013427026160492697),(892,14499618272979467206722),(893,32040187080481120138575906),(894,40136872591385),(895,218260172464162),(896,15053020595190753755202),(899,138550545711149),(900,3219805),(901,20604981281222445425494349635869868038),(902,10883876259756947587076),(903,9076626847213795401767),(904,81919790981188),(906,1139532766214004890),(908,113810326306948),(909,89070240825416),(910,774708206148550700),(911,1144003375592931454),(913,729668911339962396),(916,7969714099905612644361),(919,963859390498111574),(920,810737003167514676),(921,864780198695960640),(922,100066430959748),(926,954852191243370580),(928,89070240825464),(935,729666712316706840),(937,1134996176338190460),(942,815240603533221912),(944,1582191373189980340262470223527942),(961,544758000333823975430472908932),(976,9076770979992178516051),(979,69827377766429),(990,990909029164671124),(1003,64080189707046046227693714),(1015,14647012061241271173124),(1017,16912924795),(1026,140203572158634),(1037,2535524053240387856300673834663942),(1039,554626153516774707917492453380),(1040,1130524467246309524),(1042,387348603703902224),(1044,7248412717),(1046,1053962173263740972),(1048,954846687443263509),(1050,1139548708125474840),(1052,1153060607593128056),(1087,4362584109),(1088,53331481591837),(1089,74356059173770395689205907),(1090,40136536784921),(1091,1024108),(1092,9445872513899808170197),(1093,2150158270771006118228631549427716),(1094,50583374045204),(1095,4362444832),(1096,7600927850414807957638),(1097,77077212341178725563400278),(1098,434212),(1099,106179065928785886849085719176339137929222),(1100,53330676531225),(1101,8707917141872414662796),(1102,434196),(1103,4362280977),(1104,8301962680807086891142),(1105,3557179437),(1106,15905456176),(1107,436865108451442708),(1108,959366238378950813),(1109,8301962670360853946502),(1110,68727664713757),(1111,990910679572750483),(1112,15905824890),(1113,9076798002144061595846),(1114,1139548160517644445),(1115,3570132465858263811203232050970677),(1116,11208302640),(1117,35737349365785),(1118,572010485164728352),(1119,137453383598258),(1120,1126035161068486803),(1121,66496823744054705210769458),(1122,129756667609221),(1123,436900846606229533),(1124,544987237797502998),(1125,117110337872019),(1126,9076770979996407218326),(1127,140204713017537),(1128,1153060609606721693),(1129,8302007727800892760212),(1130,2150158270771006118235229424582662),(1131,1157564200911634496),(1132,7859114700806403817619),(1133,954858789118541908),(1134,9335115471767519658132),(1135,140754468946093),(1136,106115020038291),(1137,101167217713299),(1138,436895897662758932),(1139,9408839395470833500310),(1140,53330676416541),(1141,47834460618772),(1142,140754468954238),(1143,990912329042010260),(1144,12349513891),(1145,9445881521099196866743),(1146,609128765797343324377130909840),(1147,5172633493307947805233211659141270),(1148,68725986992148),(1149,1024092),(1150,1153061709319864540),(1151,9408668240540568117398),(1152,101167217877155),(1153,99517413482644),(1154,436899746289295389),(1155,50583239565332),(1156,572024229395619902),(1157,9335025397028340605076),(1158,9335025397028340605081),(1159,9445881521098324631742),(1160,9408979025751650787518),(1161,118779396986066168499453956),(1163,959382182505381981),(1164,68725651185700),(1165,999917328065290387),(1166,725165861937872960),(1167,69825297104947),(1168,69823149522986),(1169,40136872591377),(1170,531476438915391510),(1171,139653010940059),(1172,8523849836),(1173,53330676531229),(1174,3136320309993406652420),(1175,77380661371280285215678598),(1176,7969952822025031721093),(1177,990912329042010308),(1178,40135194607641),(1179,1139531116543770772),(1180,77078245480477031538491440),(1181,46732801245209),(1182,1024045),(1183,74356870835014338048475289),(1184,53331213467656),(1185,434221),(1186,135255903486023),(1187,9076545725788607512624),(1188,8707786535833684967581),(1189,35737148096520),(1190,40133852315668),(1191,14631002263),(1192,122610177499282),(1193,15704875175),(1194,8707786537483153735837),(1195,99517749108884),(1196,6174711875),(1197,117111747092643),(1198,9999654962),(1199,1220661),(1200,66498484113164671900655764),(1201,29140413816857),(1202,40134322102292),(1203,108308070047764),(1204,436889297975713812),(1205,13758660749),(1206,46732801359901),(1207,2877899262524307783696),(1208,869299194036486193),(1209,1153060609606770901),(1210,382835108740366361),(1211,15838257189),(1212,5704687645),(1213,864790645868527764),(1214,7932955736791659724953),(1215,90719708946482),(1216,3579051192005664382998),(1217,11207573540),(1218,7969961829224420925593),(1219,139650863194257),(1220,35738288889881),(1221,14610298737421724516418),(1222,896316943174353028),(1223,53332488560672),(1224,77380513734289947086135456),(1225,436895897998303257),(1226,990909030104408212),(1227,959367887847833753),(1228,414377898519330836),(1229,13154680941),(1230,6051095073206538248212),(1231,53331213451272),(1232,53331213451289),(1233,563009333223923732),(1234,563003285440184340),(1235,382835107532316680),(1236,972894630655189140),(1237,8389582956),(1238,65288783381669163635441796),(1239,139104999932013),(1240,238708374383042568),(1241,68727664812061),(1242,8389402653),(1243,8265132254051043573908),(1244,76472823191344800486064261),(1245,50583239565341),(1246,42207978893596004802757520400305283222),(1247,140204511477938),(1248,8117346601489669456017),(1249,572025880072405054),(1250,68725651185684),(1251,8523849820),(1252,7986389012),(1253,59380138057776),(1254,531472590490353686),(1255,68725651447876),(1256,9408767324130752200838),(1257,3557138452),(1258,7600927858112060326022),(1259,77078097811945552830734483),(1260,50583374045252),(1261,140754468692181),(1262,117659958976631),(1263,9298226489421435977940),(1264,139650191532151),(1265,130300517498972),(1266,106115154485412),(1267,60479649685552),(1268,9445881521099734081726),(1269,1947304454500553425822304321011718),(1270,1582186419313723367543556622385158),(1271,1810557),(1272,135253219131503),(1273,130856313733286),(1274,109407917121544),(1275,16846020774),(1276,414377898519330841),(1277,46732801359897),(1278,5704687641),(1279,74357756449884256280567958),(1280,69827377856604),(1281,8191327264457341984921),(1282,855784546460819582),(1283,7600927848764735201414),(1284,53332622778400),(1285,8389402709),(1286,8670771450496058425507),(1287,108308070047826),(1288,32040186972370535933067268),(1289,74355948497810652569927716),(1290,68725181423645),(1291,2150098839976533167854894152990724),(1292,69827377766485),(1293,562996686222499865),(1294,74356870862036485904154771),(1295,864774697043623989),(1296,4612122914324044087316),(1297,6510313551),(1298,137453047832754),(1299,563017030879158357),(1300,9408965512754617630815),(1301,631424986976139899958501015632),(1302,1941629),(1303,67078128689202),(1304,3557007385),(1305,2576133441916030548671487734431750),(1306,4990052185540049432698621602742404),(1307,738659064875753492),(1308,77077323026176458893041824),(1309,436889299586359321),(1310,1787965339506737158),(1311,262472608100405034160608231430),(1312,101167217746067),(1313,572022025942671380),(1314,532512),(1315,532542),(1316,1004372544080232510),(1317,1053962173263904832),(1318,1053962173263806516),(1319,50583239294995),(1320,2416058376),(1321,869295345543512092),(1322,540485287302897689),(1323,40135395934233),(1324,436862909092601864),(1325,53327991832593),(1326,2576128492272046993798200480104454),(1327,69826907463703),(1328,9408979009256828158037),(1329,11207475208),(1330,23576710133412747406344198),(1331,1024107),(1332,215507366371362),(1333,123314344747336099095494722),(1334,101167352160420),(1335,69825498636350),(1336,436895898602283033),(1337,128657491853494),(1338,1008892082800304153),(1339,74355727132377060191969288),(1340,69825498636353),(1341,1139541012483833908),(1342,84025030373112846296997906),(1343,328791913077776409),(1344,1677885447),(1345,68727664771149),(1346,633887566915096829551097151622),(1347,9445881521099733065791),(1348,69823350677529),(1349,53332421550100),(1350,68727664713805),(1351,16980467932),(1352,12886352031),(1353,101167217918125),(1354,869295345544609965),(1355,106115154485421),(1357,1126035158719438995),(1358,572022031244836955),(1359,2877989348811781382150),(1360,53330676416537),(1361,6510092313),(1362,135253218680871),(1363,9335038908376978964628),(1364,5704802324),(1365,119311239938145),(1366,141304291393633),(1367,8523792431),(1368,8264956585624875040796),(1369,69826908004383),(1370,65289853518022462789566597),(1371,69827176611919),(1372,1324084681813278728),(1373,1947304459941199242945950717706246),(1374,100067706298500),(1375,14124629661441085538430061719322673156),(1376,141300130111585),(1377,101167217672325),(1378,40134724845593),(1379,2576170576490284032236265043787782),(1380,188188649182078803550041849860),(1381,118479416326696020343914502),(1382,53332622876749),(1383,8523358253),(1384,23575750758599129364037638),(1385,139104999932077),(1386,9372085537603895410732),(1387,9335178522163040223276),(1388,12886310961),(1389,436889299250962440),(1390,532527),(1391,53331213279257),(1392,647216),(1393,6789217068524404834328),(1394,4362330137),(1395,1008905276939993113),(1396,8389353557),(1397,1008905833407053868),(1398,990910679707459780),(1399,216192575537881109),(1400,50033483554836),(1401,106115154485396),(1402,436900847009046560),(1403,1837537924649664558),(1404,531476438915391558),(1405,864726316048744473),(1406,869294244354162716),(1407,5192806948168473227682587933384838),(1408,21103685173510305193048165337413173254),(1409,11208532016),(1410,40134254993428),(1411,436899746758762513),(1412,139101375668388),(1413,9445872500150610411605),(1414,104465886896278),(1415,14832083066),(1416,1252017190694215701),(1417,65426646540313),(1418,314470320990737138909272211462),(1419,12961311729172318836749695477174288388),(1420,14647012061240264695814),(1421,65289853517990025115377714),(1422,6789090952341407989793),(1423,6510092305),(1424,119688268377364150849486914),(1425,1153061709118185647),(1426,8389402715),(1427,118781573940590636859768898),(1428,554007631661555734),(1429,29140413816851),(1431,53332018634781),(1432,563003283292266521),(1433,572010485097562141),(1434,8389492787),(1435,968391031162069145),(1436,1130524467044843668),(1437,53332622934089),(1438,5903665253400882315401),(1439,414379000178581533),(1440,100067101286437),(1441,140204712665261),(1442,1107986675685154966),(1443,76775054691296551097589943),(1444,9445881518899301408958),(1445,328791912003870725),(1446,8523849773),(1448,9371761239394169684094),(1449,544758907139085341769740632196),(1450,828761849185075237),(1451,1107986675685277831),(1452,116561924366485),(1453,436889300592893960),(1454,436900845800652817),(1455,436899746289295377),(1456,77380661308244735919653017),(1457,1153060608667132061),(1458,108307264643142),(1459,140754468946155),(1460,7859123712404174839860),(1461,824257699868868660),(1462,1139507474359156876),(1463,824257148972204152),(1464,959348644112171036),(1465,116006530498644),(1466,1144042962843959422),(1467,7969822186296669536388),(1468,118779396986073316063330310),(1469,53331213467716),(1470,1153060609606901933),(1471,1703885825068828578298268649332742),(1472,121501739794500),(1473,119687235161515096233197574),(1474,74356059205296692592320662),(1475,14647012061240331747334),(1476,170158797699037393845380075860786378047494),(1477,68726725288013),(1478,12214018057),(1479,572024230804963375),(1480,99517749026964),(1482,959366238379024541),(1484,990909028023566469),(1485,6494042138999314997388),(1486,19948973299755241034530820),(1487,100067706298533),(1488,77681601432501592968593529),(1489,414377900465627161),(1490,139102986657965),(1491,119988322805688495463702534),(1492,1067472972280078499),(1493,572025878663061566),(1494,8043708252779768471692),(1495,1468226810608689169),(1496,684613119762669589),(1497,475422778667898028170589372556),(1500,9335106465119698444445),(1503,869295345544437913),(1504,959372835784401053),(1505,135255903748135),(1507,1012664271464551554390421651462),(1508,53330676391961),(1510,113811064660114),(1511,100617461899412),(1512,74355727132375418844422291),(1513,824258248618221716),(1514,436878302859436040),(1515,990908476455616545),(1516,959382729979379844),(1517,14832099453),(1518,2150158270771006118239078185058310),(1520,9408965508355497377975),(1521,9372085537604164386989),(1522,46732801359891),(1523,100617461932185),(1524,117110270763161),(1525,436900847075696665),(1526,7121298996998213705881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373542,get4 s2373542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c1b28be110bd 0xbc42198435070e 0xac21f8c09f1016 0x9b438c82930076) (w 0x1f0c5e6858713ee 0x20c32085ab0b6a 0x2841c182fd0c4a 0xfc407e83fb012e)) (q (w 0x20c04f880a8107 0x25e1cd853c8107 0x1912041c0830fe9 0x16cc5c5409f8b66) (w 0x190c263881a8143 0x3f61ab83870302 0xac607480f70d35 0xe221f8c443160d))) (q (q (w 0x1a2446843f986ca 0x143c290833e87f7 0x14440c144258a4a 0x10ce43387b10a46) (w 0x10d62af84090ac5 0x21943d7852510f1 0x123c01f86d08887 0x10042878432895b)) (q (w 0x1c664fd88648d7f 0x26c23acc3c706b9 0x39c247478983da 0x21923e1c5ef0636) (w 0x2df23eec6091626 0x146c285835d0c66 0x17bc18e47f59072 0xec4b583ce9017)))) (q (q (q (w 0x212e2708654903b 0x1eba427c1ef02b9 0xba413e485392c6 0x124c4bf858690af) (w 0x2a3c31a835d078e 0x216e2f785c515a6 0x1f2c42bc24b10ad 0x2dcc421806110b6)) (q (w 0x182430687dd08da 0x18cc31a835c90b7 0x216c4b1844290bf 0x1f7423685ef10f2) (w 0xe5c19d485b8c12 0x2dc43a04915873a 0x39c12b825f109e 0xf92427c4930b0e))) (q (q (w 0x16ac427897f877a 0x10f434b87cb1356 0x210c030885b0bd6 0x1f74306846d16e6) (w 0x12c43e149ab8c12 0x2dcc43689ab10e6 0x18243ee860d08da 0x138447d885a8f87)) (q (w 0x135c30247c38f86 0x123401f848e89af 0x1fd63fa87ca8fbb 0x39c07988d30f5d) (w 0x26ae1de849490b7 0x6324d8c9270951 0x27de0d481b309a6 0x28a460c6d11181))))) (q (q (q (q (w 0x20c45040a38106 0x22ae04188aa9143 0x274247ac08311e9 0x20c4ea49d18106) (w 0x6e041801a93ab 0x224251ac0831469 0x20c00c48918106 0x4604180108033)) (q (w 0xaaa542c0831509 0x20c37142ab8106 0x281e0418a068dc7 0x2bfa4dec0831379) (w 0x20c0a24a998106 0xc560418314828b 0x2eb20e4c0830391 0x20c5d44aff8106))) (q (q (w 0x11260418448960f 0x161a041c0831771 0x17bc58d4b2d8902 0x14845254b4f8bd6) (w 0x1f1431888de96e3 0x92c4a54b7d90ce 0x2e2e1af8a289297 0x16a5c9c1c302b5)) (q (w 0x147c3d94b978a26 0x23b44684ba990ee 0x13c0288336975b 0x2ede49788f2976b) (w 0xb7c12381c3162d 0xe3418c889f0712 0x211c030815b1696 0x1dcc2f7887703f6)))) (q (q (q (w 0x1f0c40b885d106e 0x191c36886049697 0x181c28b8aed0fba 0x12c422f89e10eea) (w 0x1f0c43d860b10e2 0x2ee45a7887c9773 0x182c438845f0962 0x2d2e3e18b4b10f6)) (q (w 0x2d2c5dcc9fb10d1 0xd725a5c7c30bde 0x2a8c4394bbb88c2 0x1efa5e2c813177b) (w 0x195456985ab1396 0x28c44dc879c9797 0xc441898733079a 0x203c3f5845f0c0a))) (q (q (w 0x182c31886071546 0x1eb25e6c151178a 0x741e687891372 0x117c30283110626) (w 0x21043fd886b00c2 0x18c43038bcd1022 0x2d2c0a88bc50c16 0xc6c07384928f13)) (q (w 0x161a5e2c4e11373 0x2f7e2d58bcd8486 0x27125b7c31116dd 0x48c24949c581ce) (w 0xc44189871b079a 0x1c6a5f0c7f10f46 0x299c4c54bef8036 0x13d427280e9170e)))))) (q (q (q (q (q (w 0x205447d889d0632 0x2a8c40488030e96 0x91c40f4bf18bde 0x60444f8add0632) (w 0x204418d80f701d2 0x1e242f585ef17e2 0x2fc6097815a8f13 0x2e8c12584e115ad)) (q (w 0x3ec2f685ef063a 0x269440a4ad78c62 0x2a8c40680fb15ae 0x2b5e3c48b4b0bda) (w 0x1e2456b8b1310c5 0x171445187ca8f13 0x19f431885ef1112 0x2d2c38cc5ef0e32))) (q (q (w 0x17ac4584ad78f12 0x2dcc258885a97e7 0x75a42dc86510da 0x2d5c23183bb04da) (w 0x125c3fe8b6f0c0a 0x161c1e689c910b6 0x9f412181510c0e 0x219442182f100c2)) (q (w 0x18dc31c875883af 0x90c5f981d70b0e 0xbc4421806104fa 0x54418b835110ca) (w 0x2b5c43c87891696 0x2b420ebcb131026 0x1d6613d8049058a 0xc640dd8155048e)))) (q (q (q (w 0x291c1c6831b113e 0x216e2f782f115c2 0x18c4568c5170ca5 0x26ac1f04ad78cfa) (w 0x39c079879d0a32 0x4bc4038061129a 0x12c445988e707a2 0x203c2a3860708be)) (q (w 0x2c4c40648b38c16 0x1e245a5885b1166 0x117c5a741d783ae 0x1074287835c8f13) (w 0x18c447985d70ca6 0x21ec0eb87fd0cfe 0xf1c5dd485b8f86 0xd72459c9b7091e))) (q (q (w 0x22ce45985110a46 0xa945b78b2d0c09 0x7540d481ad00fa 0x201433d854f039e) (w 0x22cc20085bf0bae 0x1ebc3e589c901ce 0x17ac3038bd50d2e 0x1f0c43d87fd06ea)) (q (w 0x21cc0308151097a 0x39c4e448059086 0x18e41ae86e51167 0x20143e1887b0c6e) (w 0x216c43c8151097a 0x2f543d746e583ae 0x21ec33f863111a2 0x171c42748058f86))))) (q (q (q (q (w 0x25fc3de484f878e 0x10f44e480e710b7 0x181c22f860500c2 0x201443c85eb161e) (w 0x2194372884300c2 0x213a4bfc87303ae 0x1a5c3d787cb0a46 0x18dc31c835d17aa)) (q (w 0x1f0c43d85eb12fe 0x184402887908be 0x21cc43286e51086 0x2b4a372cb1303ae) (w 0x1f3c3d988058a4a 0x213e3e189431462 0xf3409184e1136d 0xc4438f897f91f6))) (q (q (w 0x278430386050626 0x182c438845f02a2 0x213c43e8b310f66 0x213e3e186e510ee) (w 0x296c4b281e71049 0x1384207863e9357 0x3dc24989b7878a 0x1bc437689ab01ce)) (q (w 0x1b41f283d5077a 0x182c2f5843d15be 0x117c42389c980c2 0x21f4434860b10e2) (w 0x21a442786470f86 0x213e37287c310ee 0x28aa5a5c67f11a1 0x124c27084330bae)))) (q (q (q (w 0x1d4c21e83cd0246 0x181442283130622 0x1ffc437837508be 0x181c0c78b4b10ea) (w 0x175c4794a2b8c16 0x28c419f879b1777 0x19fc32985210a1e 0x23f62e188fc97e7)) (q (w 0x2fcc0eb4bf58a42 0x2fcc4b187b097e7 0x1b940eb85ef1456 0x26ac0364a2b909e) (w 0x1bb44db49ab95be 0xf541de86f1092a 0x18421e806d07ca 0x5442f5883f097a))) (q (q (w 0x18144f78be0936f 0x3dc4db845f1392 0x182c303889d01ce 0x1b94515818f136f) (w 0x6400d83b69393 0x2b7e1e683c70806 0xc4c188897f0039 0x21ac3fd845f0c0a)) (q (w 0x182c0a886071392 0x26da4bfca2b0dca 0x28c43d649b79662 0x28ac372897f136e) (w 0x175c2a5805a92ff 0x19fc4798675083a 0x27bc00149b786ea 0x103c27a863e9393))))))) (q (q (q (q (q (q (w 0xf5437886ed078a 0x26ac03683e501ee 0x219c41e8061087a 0x21842f58607136e) (w 0x218c0eb87f70c16 0x25fe42786e512fe 0x1d4c4ad89430f99 0x10cc24981230222)) (q (w 0x26ae56f818f0306 0x227447d80e7122d 0x26de56f89178bfe 0x26aa515c6370c72) (w 0x2b7c31885ff122e 0x213c4bf86370c72 0x1ec40da8bd49357 0x26ac3188a2b10ea))) (q (q (w 0x25520dac84f12fe 0x90c10385ab1122 0xc644e486410f8a 0x28142f585ef1286) (w 0x16c59883750f52 0x6d443187f710ce 0x180431886370c72 0x1f0c0a8884f12fe)) (q (w 0x24d20dac6e503ae 0x2c4c0da46e58496 0x4400d801c836b 0x1c6443c484f8032) (w 0x2bb238cc7c310f6 0x117c2588605095a 0x215c3e744ad8a2e 0x191c423806111be)))) (q (q (q (w 0x215e3e1887d0d06 0x4400c801b0e5d 0xdd42de8b4912ff 0x21844ee8bf51112) (w 0x26ae340860b0c0e 0x2b5c48783750fed 0x21ba4d5c6811356 0x182c4d587ff026a)) (q (w 0x145424641358d02 0x21bc0c18adf0962 0x18c431b863910ce 0x4d630581350bfe) (w 0x25fa47ec51b11f9 0xdd44798b490bae 0x1a04305860713ba 0x215c4fd81349357))) (q (q (w 0x264209ac5ef0e32 0x4d40eb47198962 0x13844e24135836a 0x1c7c1e687dd0922) (w 0x12c430283130622 0x21c44f0860708be 0x2ee43e1887b0c16 0x6d409a87c30bde)) (q (w 0x215e2f789628fbb 0x12c42ff88b311a5 0x1f0c43d860b10e2 0x215e3e188570f66) (w 0x1f7442b8b1310d1 0x28a3eec1b50f86 0x12342238603140a 0x6ca42bc5150af2))))) (q (q (q (q (w 0x11fc50280a300f2 0x48c5b7447f8c06 0x215c23f86050926 0x2b7c42985150436) (w 0x19d42eb854906ba 0x1f0c2f788f31646 0x1ff41ba8b4910ca 0x124a429c6810c0e)) (q (w 0xd7456f851512be 0x2d2442985ff0c6e 0x1a0430387fd06ea 0x374302485390ca) (w 0x243c1ba83790296 0x12c42a388e70d02 0x1f744fe885281bb 0x2282429c1d7036a))) (q (q (w 0x123442b8603140a 0x124c23f87aa90af 0x15a444e80e701e6 0x15242ec83c710ae) (w 0x19cc4ee89ab10c2 0x1f0c303890f0cea 0x37223fc60b0d02 0xdd44ee87f708be)) (q (w 0x2c4c0a8860708fe 0x75c0da87dd10a6 0x11fe450800281bb 0x27bc06e45698e92) (w 0x2b7c4dc40dd826a 0x215c589886090af 0x18e431b85ff0bde 0x214c30587dd01ba)))) (q (q (q (w 0x2bb242bc13513de 0x11fa469c4b115be 0x1a042a386770bb2 0x17642b48a0511a6) (w 0x214c3e1815111a6 0x37431c86370c02 0x1a0442b85470cee 0x27bc0eb81b50fba)) (q (w 0x27bc2ba447f826a 0x29cc05188a1088e 0xdd41bc83770e92 0x18dc31c847f0cde) (w 0x75c3ee868101ba 0x2eea06ec135036a 0xf541ef41358c6e 0x75e189898c836b))) (q (q (w 0x2dd223fc4670c09 0x18122b4c5210a1e 0x109421947c396de 0x148442747dd88da) (w 0x215e31b860490a7 0xd72469c5bd0b0d 0x29ca479c5130a4e 0x2eda4c6c5130a4e)) (q (w 0x16424c8c67f0c62 0x19f433849ab8bae 0x152c33a49c58c62 0x123c08c87ae9627) (w 0x2b7a5dcc4e109f2 0x12b457686330c6a 0x17bc18c44ad8a2e 0x204c058887a9777)))))) (q (q (q (q (q (w 0x2fce17889e697c3 0x28a15dc1e90575 0xce419d826f027e 0x5d25fbcb5713a2) (w 0xb245c44bf980ca 0x9c07889129713 0x244e2f7831b0632 0xd741e0826d1355)) (q (w 0x2dbc302846108c6 0x2fee3b683cd078e 0x16fc1ae85091265 0x2b7a499c5870b8e) (w 0x2fee5fd86370c72 0x17ac5338a8d1315 0x3c45c38ae917fb 0x2e045694bff8636))) (q (q (w 0x161c1de8bfb10ca 0x90c12587cb0b8a 0xf5c34586311776 0x2f842f686070aaa) (w 0x92c49987ca9703 0xf5c5dd8bfb0486 0x3743c88607096e 0x2ffc5dd493390e6)) (q (w 0x21e4499886517ff 0x17bc5c088730cfa 0x1dac417885517c2 0x90c58487ca9267) (w 0xf5c5fd8bbb1146 0x19025c0c5ef0c0e 0xf5c5fd8bbb17be 0x17ac3038b8110f2)))) (q (q (q (w 0x92c46f87ca9703 0x21e25efc6311776 0x2e044328bdf02fe 0x250c3fa4c018bd6) (w 0x2ffa3facc0110e6 0x1dac41788550bde 0x2e0443287f510f2 0x1f0a3facbe11266)) (q (w 0x1f0e4328b73079a 0x1f2c2e285871226 0x18c45dd82430496 0x183c3b5882f0c0e) (w 0x12cc5dc49338cb2 0x125c278886516e6 0x2ee62aa868a9703 0x12d4254891316e5))) (q (q (w 0x24cc5dc88730a8e 0x50c3b5882f0c0e 0x125c30780dd0f22 0x24ce5f086590fea) (w 0x1814248811d16dd 0x21945b987c30966 0x181c48987c3892e 0x125c307876b105e)) (q (w 0x3743c886310cb2 0x17ac5c086428c1f 0x15da5c0c0dd0f22 0x175c455835d088e) (w 0x243c338837b13a2 0x12d425485ff08ca 0x21e45c088730a8e 0x2f8430389330c1e))))) (q (q (q (q (w 0x1e443fa81430eda 0x17345f9457781ba 0x1fd62f5817e8c1f 0x2ff2499c0190e9d) (w 0x1a8a274c64309d2 0x23cc3d746a3822a 0x2f862ca85d491e7 0x28a2bbc5770ff9)) (q (w 0xc45fec21d0416 0xcec19b8b6f04de 0x15425ffc3470eda 0x1d0423384a909ae) (w 0xc45b7833d04da 0x50c5ff8373072e 0x1ff41a3860d10da 0x15dc06e879110f6))) (q (q (w 0xbc0b54c018c0e 0x13cc3d781150366 0x39c0b5402f89c2 0x17b41f2847900aa) (w 0xd1c017855c9807 0x183443681430aee 0x2ff406e87910ffa 0x9bc2c684af0a5a)) (q (w 0xcec19b860316de 0x15dc1a3876d0c0e 0x1ff4306886d0286 0x21cc06e879110f6) (w 0xfc01e8586805f 0xeec16b806502d6 0x30163b6846508ce 0x181425786350aa1)))) (q (q (q (w 0xcf42c6826d180a 0x10542c34c058286 0xfc01b803d018e 0x30145b7806502d6) (w 0xdcc4ea8397072a 0x1db4303843d005e 0x1ff40a18577068e 0x210c259886510e6)) (q (w 0x21ec306886d1802 0xde34280dd0f22 0x42443280570f5d 0xcf41368741021a) (w 0x5bc018887916de 0xdc25a82210d06 0x1ff443683470286 0x15dc303887b0c1a))) (q (q (w 0x1a5a01bc0dd0f22 0x4341dc403f8bd6 0xf3412f858680cb 0x1e441a387fc818f) (w 0x14a220ac57701ba 0x22441d04c01882e 0x4fc3b6803f0f96 0x181c2bb837517fe)) (q (w 0x301606e87910ffa 0x180c5b783cd0921 0x2ffc10e815f17ee 0x1e443038c0506ea) (w 0x105433f887901ba 0x57e01b85770ffa 0x5ac5b780330b0d 0x190409f88ff0b56)))))))) (q (q (q (q (q (q (q (w 0xe843b685eb1122 0xcea47fc7fd06ea 0x30160b1811d16de 0x3743c888ff0aed) (w 0xcda01fc03f0f96 0x82c0b280a304de 0x301401f820b843a 0xdd40af83d717f6)) (q (w 0x1e443b686070ffa 0xdc33f887901ba 0xfe43284150aee 0x21e43408b8110e5) (w 0x57e2bb80370cfe 0x23fe31c854b0cf5 0x21e43fa815f007d 0xdc34088730cfe))) (q (q (w 0x12b45a340378aee 0x12cc31a8bff0952 0x1db44328b730f86 0xeaa01fc86d0286) (w 0x5cc4ea815f817a 0x50c1a3876d17fe 0x1ff4017803e8f87 0x21cc21e86070aee)) (q (w 0x18344368843096a 0xbe06e879110f6 0x2a143e5824b1015 0xdc3fe83470eda) (w 0xfe06e87910aee 0xfc073815f02d5 0xd1c3b6802f13aa 0x183443687c30286)))) (q (q (q (w 0x1e4401b887b0ffa 0xbe303857701ba 0x8744ea820b17fd 0xbc01fc3470eda) (w 0x18343fe886d0286 0x1e442bb860710f6 0xdc5ef402f81ba 0x1bc151402f805e)) (q (w 0x28a0afc5b700df 0xea433a80bd0a9a 0x119c2c689848547 0x2dbc19e826d0e82) (w 0x21b40a1803f0062 0x1e443fe83470c1a 0xfe303857701ba 0x12d44328a0b10e5))) (q (q (w 0x1834436803f0966 0xbc43c80dd0f22 0x1db631b89e8807f 0x124424784d115bd) (w 0x1f0e31c8b1289a3 0x1ff401b83750749 0x15dc01f887b082a 0xfe073831e806f)) (q (w 0x8843d789b510e5 0xbc43c80370426 0xbe06e87910aee 0x4043e78ba915a5) (w 0x191c434831b1146 0x1a243438555095a 0x1dd44f085ef0c0e 0xbc304860b10e2))))) (q (q (q (q (w 0x228c46f87ce806f 0xbc30485ef11da 0x12b61e68930882b 0x16341a0857783ae) (w 0x1a1e0a1845f166e 0xc6c0788b8709d1 0x2eec343886909d3 0x181c01b841510fa)) (q (w 0x20dc3b985eb0bde 0x1e54305887110ba 0xbc4f0860901ba 0x18243238650806f) (w 0x1fd443e4415805e 0x16ac20a802f0c12 0x1a2443b843d0bd2 0x12cc25a8869108e))) (q (q (w 0x182c43882f1006e 0x182440b80dd0f2a 0x291c40b4037805e 0xdc1af802f0c12) (w 0xd1c459816e806f 0x182c43880370286 0x278430480dd0f2a 0xc4c23f4415805e)) (q (w 0x161c12b825f0e3e 0x21f2343c0c50b8a 0xef43e786871416 0x181c21e8c031286) (w 0x182c43889e10286 0x182443b80dd0f2a 0x21a442384b5005e 0xdc1a384150966)))) (q (q (q (w 0x1e54305887113c2 0x1056017860901ba 0xd1c5fe826f0bf9 0x50c20a80370bfb) (w 0x1e543ba860b10e2 0xbc4f0860901ba 0x2d3c4858792806f 0x23a418d877701ce)) (q (w 0x117c3c785ef05e2 0x374017860b0f1a 0x2c7c48986aa882b 0x17ac2f7818115ba) (w 0x1cdc3c087871017 0x1e3c20a878b01ba 0x16fc2c3441581ba 0x2b5c5a787929167))) (q (q (w 0x1e3422f8037082a 0x1e2c01780dd0c16 0xf8a485c0dd0efe 0xf5410080af00be) (w 0x24c60dd86f10d96 0x291452389131062 0x1e042f787850636 0x374017860b0e6e)) (q (w 0x242c23684150aaa 0x1f1a20ac0dd0efe 0x2f2a485c7ab100a 0x2eec3d5824b0a4a) (w 0x21ac01b863111d2 0x278601782f10c16 0x291c2ff8a8713cd 0x21bc345883f169e)))))) (q (q (q (q (q (w 0xdc43582f113c2 0x2184303802f0c16 0x1924f0c02f0c16 0x19a433784d1161a) (w 0x12a40eb86050c6e 0x117c2568143166e 0x134617888e880cb 0x1943fd890d0f36)) (q (w 0x1ffa334c607006e 0x19422f8669169e 0x19a620a8607006e 0xb2402a88251281) (w 0x7f452389e702da 0xe3407381dd03d2 0x17bc41e82f10636 0xbc3fb81430c16))) (q (q (w 0x10544f0866910c6 0x1fac032880c8cd3 0x182c3038669101e 0x19620a8037005e) (w 0x209c42687631015 0x203c435802f0c16 0x1d62334c02f0c16 0x291c337cae10a0a)) (q (w 0x7f4073816d00aa 0x291418d81dd03d2 0x1d660a185ef05e2 0x141413d82c514d1) (w 0x5b402a8a471226 0x291418d81dd01ce 0x20ac3b385ef05e2 0x19a420a81430eb2)))) (q (q (q (w 0x1384507475980ca 0x2d042e28ad30b0e 0x17bc31883190486 0x1ffa4a0c0370bda) (w 0x1d643fd89410fea 0x2b642f4475980ca 0x27d24a0c5ab0b8a 0x14b40b684a700aa)) (q (w 0x263c2ae80e703ba 0x250432a84e108ee 0x1fac0a185ed087a 0xdc20a88070c62) (w 0x19433487591022 0x17b40bf88148bdb 0x17ac03287591022 0x92c46f87c680cb))) (q (q (w 0x18c4017860b1776 0x17b603280370cfa 0x2d8428d80111469 0x129c23280531156) (w 0x1d662a3867d11ce 0x2d84285851b14e5 0x1d6402781431156 0x151c33885d70bb2)) (q (w 0x181c318867d0bda 0x17b60328415006e 0x161c1e688c10e5d 0x26ac2df805104da) (w 0x25fc2e385869183 0xc4c44949e195be 0x118425686050622 0x224e46089e10a8a))))) (q (q (q (q (w 0x224c31b863913c1 0x2eec121824b0f8e 0x277401b860707ae 0x2eea449c02f0c16) (w 0x21343b184e989d2 0x17bc4498861104e 0x21bc017860b0bd6 0x19ea449c02f0c16)) (q (w 0x291a1bdc5d906f6 0x17fc47b89e986be 0x50c47384a70c06 0x181c01b88930a8e) (w 0x18dc31c801a93eb 0x11cc1ea83e0941f 0x1a6c32180550dea 0x85407380f102ea))) (q (q (w 0x1fdc4b6879b0636 0x93c12387f10f12 0x1fb41a587ff1776 0x17ac2f789f50e8e) (w 0x194449860b062e 0x11ce01784150bda 0x151c4e285d70eb1 0x39c05c81aa8bdb)) (q (w 0x25b418d85710f3a 0x6342f6881513de 0x2034455837d13a2 0x1194029837b11ee) (w 0x129c30185ff08be 0x151c4eb814311ce 0x194239880f0fd6 0x182c2f78607082a)))) (q (q (q (w 0x242a032c02f006e 0x2eec178824b11d2 0x21ac318866910c2 0xdc017860b101e) (w 0x190c5c48bf28173 0x7f42d685b3148e 0xdee522864103d2 0x21343b185eb107e)) (q (w 0x2e4437886b104e 0x2e6017860b101e 0x40452389131261 0x218441f8a450636) (w 0x209c05c8555096e 0x17bc407878d0ec6 0x194017860b01ba 0x12fc2428ad28173))) (q (q (w 0x90c3bc85c50b0e 0x3742f783191146 0x105601b863100ca 0xb241de882507bd) (w 0x10f45f984738b0e 0x1f1441e8b1f0b8a 0xb1413d44bf90c6 0x1a4434f86ab00c6)) (q (w 0x17b63aa88190d1a 0x10f45f9894108e5 0xbc45708b1f0bda 0x8041de892288e7) (w 0x1bc4365858707aa 0x1f2442089130b8a 0x3c4239882b0ece 0x291c0dd84bf0202))))))) (q (q (q (q (q (q (w 0xc6c30580dd148a 0x91c12782431146 0x12cc01785ef0632 0x105605c8065082a) (w 0x16cc2728b1f11a9 0x2b7432086430b5a 0x1e1c2f585ef0302 0x1e4c06e87370f02)) (q (w 0x11ce20a80dd0f1e 0x2fcc53381e90055 0xae5228a47163e 0x20f225fc4e509ea) (w 0x2124411875f06f6 0xdee2f5886310ce 0x2b84419876f1015 0x12cc1bd82f10fea))) (q (q (w 0x19420a84730172 0x1d9c27488748bdb 0xdec2f688511056 0x17ac2f784730966) (w 0xdee20a80b900ca 0x17141ea8b650b0d 0x90c3dc86f1087a 0x17bc18c88a31226)) (q (w 0x20443a588030c16 0x1dfc40384b3101a 0xdec05c806501ba 0x1fd440a4415805e) (w 0x2044259880d082a 0x19406e837b0efe 0x27a4487437b8172 0x1e4a20ac6310cfa)))) (q (q (q (w 0x1dfc3c5841509d2 0x12c43c387810e6e 0x19405c837b096a 0xdc06e85eb0bde) (w 0xd1c5da8bb680cb 0x3744ee878d06ea 0x19fc318802f0c16 0x24ca05cc03700ca)) (q (w 0x10741bdc0110036 0x1df41ba81350f86 0x19fc31880dd0c0e 0x105605c803700ca) (w 0xdd41a38bb51321 0x13a64ae816a88e7 0xd1c5da8bfd0546 0x17bc30383750286))) (q (q (w 0x19433f86311646 0x237c5a042a3806e 0x19433f85ef0632 0x105415180370c62) (w 0x2c3c24940b98172 0xc6c3a780e7079a 0x117c30283130622 0x1e342f585ef0c0e)) (q (w 0x374017877d0c16 0x10560bf878a8547 0x1e4c3c785eb0546 0xda151c0dd0172) (w 0x1e3c2f584151456 0x3743c982a301ba 0x61c44842a38172 0x27841098bed035a))))) (q (q (q (q (w 0x138427c88c10f56 0x1f1c18c86430486 0xf5c18d80e70d2e 0xa8c1a38bb50c0e) (w 0x19401b886b06ea 0x2e443785eb0bde 0x21820c3c02f0c16 0x21ac2f5818702fe)) (q (w 0xbc30580b910de 0x25b403f87aa830f 0xbc30585ef13de 0x21841e4891680ff) (w 0x87413683f300fe 0xce44bf813b129e 0x18dc31c8b850dc6 0x181c43781870c02))) (q (q (w 0x2ed405c802f0c16 0x1941ba82a3068e 0x25c413d407f806e 0xc6c073816b00aa) (w 0xcdc2fe82650bde 0xd1c5da807f0286 0xa8c032803706ea 0x2774259878880ff)) (q (w 0x1ffc3fa87f7005e 0x2e4151807f0ff6 0x228438c89c880ff 0x19dc30085d9140a) (w 0x1e4c1bd8547121e 0x1a0409a83750f1a 0xd1c11083a4830f 0x1a043038b49030e)))) (q (q (q (w 0x1824305807f0172 0xdc1ba80dd005e 0x27bc51c418780ca 0x1df43ff84b50442) (w 0x1fc01780dd13ba 0x61c05c8065006e 0xde290837a805f 0xee2032c0cd0575)) (q (w 0x50c2598b37156a 0x44c09383c080ff 0x51c4d880e48173 0x23d206ec31308ce) (w 0xd941ab41878422 0xaea151c62b0602 0x11f430242bb81e2 0x10560fa888e8793))) (q (q (w 0x1cf223ec3651255 0x61a2f6c109022a 0x9b436b418782ca 0x42c08d8163003a) (w 0x46c3a045ef8c32 0xcc03346698216 0x73604981cd02d6 0x2cf2334c6690655)) (q (w 0x9bc1bf809303a6 0x61c19e833b02d6 0x93c44a41d38c32 0x1b2e30c8b448d3f) (w 0x250238cc551095d 0x3143448651087a 0x188c1df802a8eb3 0x21f40bf84f1139e)))))) (q (q (q (q (q (w 0x20dc42e88470eb2 0xaea015c0b10ee6 0x225444e8387049e 0xc04315836507f2) (w 0x17b608c85ec8577 0xd5c1c3824f00c9 0xd941fc8895113a 0x1d7c032c3010c56)) (q (w 0x59a3acc8491046 0x1494319863515be 0x253c0d6478987f6 0x180431a818703a6) (w 0x14943c483fb0c32 0x61e01587590232 0x1f7c2598a790fc1 0x61e015818703a7))) (q (q (w 0x61c43486891759 0x29e443741878056 0xfe42ab89c28f13 0x12cc3c489c706ca) (w 0x12fc47d47898eb2 0x20dc42e884710fa 0x1fa225fc7890ee6 0xac0c384bf03a6)) (q (w 0x61e34486528057 0x1e7c39d87a50575 0x1eaa0e9cb2f0f66 0x1d64259847d14f2) (w 0x23a41b188968577 0x24ac44a8add113a 0x20dc42e87b3097f 0x74e0e982bb0ee6)))) (q (q (q (w 0x74c3f4847d0f31 0x2e9c18c402b8056 0x12c4e6876283a7 0x10a453242bb808e) (w 0x1a262998af888fb 0x2c4409b80d10635 0xe1c05689ea81a3 0x18ac1b283f90302)) (q (w 0x21440a8818f0602 0x4de43b83670ece 0x74a3acc3051655 0x7c434c41d3970e) (w 0xbbc1b441e183c2 0xda60f0838d0712 0x4dc3d6875903a6 0x2144415876706ce))) (q (q (w 0xae01587e310ee 0x2b402f8bc304f5 0x1bd45d78698826f 0x91c5c3869b155e) (w 0xc6c18c80f10206 0x12e424b83011566 0x11b43a588031012 0xac40888170fa6)) (q (w 0x2e1a3b1c02b100e 0xc6c18c849b0196 0x7fc2f985f10d9a 0x279a0ffc08b171e) (w 0x2b409b87898b9a 0x7fe0ff89ec826f 0x7fc0dc8b290379 0x1d2c4018809026e))))) (q (q (q (q (w 0xfec40a41378a66 0x7fe40b861d0c3e 0xc641278247020d 0xfee2fa84590636) (w 0x2e3c30f86290a0d 0x1aec35e87090d5e 0x7fc48440d181a2 0xfec24d80d10386)) (q (w 0x157c21a8563087e 0x203c4038533026e 0x1d8c40684b307ae 0x202430c8151031e) (w 0x205c3e9874b1006 0x2c42068c02b1022 0xc6c5bc849b0d76 0x4de3ac85f30be2))) (q (q (w 0x1a620ffc1f316b9 0x1d640e98137171e 0x201c29981ff1566 0x2cbc40684b3101e) (w 0x205c40880d10f3a 0x1f4c40488030e96 0x2cfa015c1510056 0x2f9c01540d189e6)) (q (w 0xfee1308732826f 0x46c21ac92b0e45 0x734196443f8216 0xd14185833b06fe) (w 0xd7c21f8bce839b 0xc2c30c833b0d96 0x58c5e7443f868a 0xac09b843f08b3)))) (q (q (q (w 0x10fe29988c8826f 0x2f3a283c25b0039 0x4de09b802b0bde 0x734085811b0e65) (w 0x50c36b86cb04de 0x29ba0e6c3450c32 0xc2c30c833b06be 0x203c22c85ef868a)) (q (w 0x204440b802b039a 0x9641fd402b826e 0x7362938b74826f 0x27ac1b280ad070d) (w 0xc041fc8add0302 0x29c4f540ad8c56 0xfee21f87c686cb 0x15740de80af13d9))) (q (q (w 0x213a22ccb8f0abe 0x39c19546bd8a26 0x2f9c3d984f308ee 0x2c72384c3450616) (w 0xeec3c1476381ce 0x180c0eb89848f07 0x1e9611a83c083af 0x1a623e1c53115e9)) (q (w 0x286440a42ef85de 0x9f40ee87288feb 0x1ca6172824b111e 0xc0c182804516fd) (w 0x92c451827d0642 0x20840c3480b85ca 0x14cc24d41878a4a 0x5bc05d88f4904f))))))))) (q (q (q (q (q (q (q (q (w 0x186c0a1817182e2 0xda61b38368909b 0xda40e9c75903a5 0x11441ec89d886d3) (w 0x63426d84a887b3 0x6cc0d88205124e 0xd7c586873300fa 0x54422c866109c2)) (q (w 0x63c315874b1012 0x186401580dd0286 0x12a42ff8be28eb3 0x42458687329127) (w 0x19843ac835f022a 0xac0a188930a5a 0x9ea3acc62b0c32 0x235413282f30156))) (q (q (w 0x13bc27185990b22 0x2e3c2fb83d10b9a 0x114424c86c708b2 0x63c3ac880f0a66) (w 0x1d2c401880902a2 0xc0431587f50c32 0x20344a187b91566 0x25e43ce40ab8fa6)) (q (w 0x2c43e9880d0156 0x61e08c81868157 0x10f434c805f07c9 0x161c40383bd155e) (w 0x74c18c82430b8a 0x200c40481870f3a 0x1ee455983010e96 0x9fc12044599286)))) (q (q (q (w 0x1b44399835b04da 0x41c1e680c9019a 0x13841218247092a 0x23ec18c80e7004e) (w 0x116440a87a7113a 0x2ac236862b0602 0x200c01581510fa6 0x2ae058874d0e96)) (q (w 0x1b2c085811b0771 0x18640a1884d137a 0x17ba22cc3450616 0x1144299849b025e) (w 0x1d662878b708bdf 0x203c2f789971019 0x2ac185834508b2 0x2b2055c02b0162))) (q (q (w 0x20ac428815106d2 0x2ac3f188110ece 0x2b3c48087c8815b 0x2f3c085811b003a) (w 0x2ac40880ad068a 0x2b63d0855e8157 0x3722f7c25f0d45 0x31456a40dd8212)) (q (w 0x1a8e27084f110fa 0xef40ee80ad08e9 0x2b608a85ef02da 0xdfc073820502d9) (w 0x2c3412b82d3113a 0x1a8c05681d70e3e 0x2b60a186190f9e 0xfe125803f0e51))))) (q (q (q (q (w 0xd434388fb10f9 0x19c4c38b0c83af 0x1a8c05681d70e3e 0x186440b803f0f9e) (w 0x186443b80dd0286 0xa2414685da807f 0x9b412b82410b22 0x263a056c6190622)) (q (w 0x1c7c09d816d03ba 0x39c1de85ef015a 0x1f3c351888d13b2 0x1ecc42383d71286) (w 0x1d8206ec871165e 0x3c444a81d795ba 0x2d7c1ec84770a6a 0x1dcc40b84510d46))) (q (q (w 0x211c4a5883710ba 0x37402a8871102e 0xac59787b3007e 0x1c2201fc0ab10ee) (w 0x1fa422c887108a2 0x2ac43b802b007e 0x123a01fc0ab10d2 0x12a41028551099a)) (q (w 0x18640a1845f02da 0xf345ec40dd8232 0x23ec2708495091e 0x1f3c0c380ad10fa) (w 0x1dd441b81511016 0x4640c7881708da 0xc0c1828106815b 0xfc1eb80ac830f)))) (q (q (q (w 0x374056c02b0156 0x21da06ec03f0056 0x27bc24a42d389a2 0xf4443e83e1077a) (w 0x46459b890d108e 0x1ecc06e8055015a 0x205c01f802b05a6 0xae05587e90156)) (q (w 0xaa055cb270d55 0xcba015c03f17d2 0x98439a403f826e 0x1042698c00815b) (w 0x37603e81b30352 0x4de058802b0fd5 0xcc2169c0af13d5 0x2b7c24943d9973e))) (q (q (w 0x15462ff863508b3 0x96405645ef951e 0x1a1e0f48bc6815b 0x18a351c50f10a5) (w 0x1d0214fc27b053e 0x2c22384c25904c2 0x293a394c47b077a 0x2b1c32f474181e2)) (q (w 0x2a3c4164761962a 0x11842c98ade8f43 0x20cc30f8a2e8f4f 0x202e2998b3a8feb) (w 0x2ac452085070661 0x10ac33145078f5a 0x11845534853885a 0x225e471801c9127)))))) (q (q (q (q (q (w 0x42e187810b0659 0xbbe1c681d305dd 0xae09b802b1001 0x1c7c09bc11b1585) (w 0x260439b48a191e2 0x1e02455c0470ebe 0xecc1d788230846 0x158c3448a7c8767)) (q (w 0x1bac1e183dd07b6 0x8c348868d0d76 0x17d418183050846 0xf6e3f783188047) (w 0xecc4558a2300c9 0x1e1c03243dd8056 0x8c4c044238056 0x108c0fd89a713f6))) (q (q (w 0x2124032402389de 0x22ac1d983dd0046 0x27f443140238056 0x8e01580230f1e) (w 0x2afa032c30517c9 0x3ec02e8061048e 0x144c1bd40218042 0x10ec2b243dd8a4e)) (q (w 0x170c32a442389de 0x1a3650f880c8beb 0x2f72011c0230056 0x1aee07d8a8b01d6) (w 0x141a324c64900d5 0x98419745079202 0x17d629385f48dd7 0x12a23c3c6190681)))) (q (q (q (w 0x4e2424c467028e 0xa3415a4047808e 0x69c28980830892 0x4e60ee80028107) (w 0x280a455c1f70d55 0xf4424e48c1896a 0x18413d449d8b22 0x23d62828ab891cf)) (q (w 0x2fba150c1e50541 0x20b2485c0190022 0x794455490d8b86 0x171c2df8a4c83cb) (w 0x243e30d893e9157 0xa1b2c04506c9 0x141407c491389c2 0x7b407a8156922f))) (q (q (w 0x7c60f8838c9247 0x52405142f585ea 0x102c2224149809e 0x9ea205c5e30bce) (w 0x126022804905e2 0x1952222c3050635 0x17d43d0492794f6 0x46c47887228f43)) (q (w 0x2f9c1a28bcf11c6 0x24ce1858abc9263 0x1afa11dc2d10475 0x18444d542d188da) (w 0x1db6308876c8d7f 0x23f247fc61311fd 0x145c35148fd8cfa 0x212630d88488d47))))) (q (q (q (q (w 0x58249fc5131749 0x12c23e41618622 0x25061a288e288fb 0x1a224a5c61917ed) (w 0xd14536460d8c1a 0x82e1a3820a8d13 0xb4a03fc45f00fd 0x185447b42d3884e)) (q (w 0x86022802091ef 0x1d8224ec60b0939 0x18c45a5476190a6 0x25b612b8b0890a7) (w 0x25c6008801b0781 0x17344c0c3d70b21 0x50c3c949878cbe 0x1c3c13a49ab90de))) (q (q (w 0x46c130832c8e1f 0x49c089874e9363 0x271601a8174937b 0x2fe24e4c265128d) (w 0x2b7c24649d1823a 0xeec4ad801a93af 0x118456f8495023a 0xf3408e849493bb)) (q (w 0x27d6093872293c3 0x2c645c380e91479 0x49c089801c943f 0x16e42d887009447) (w 0x28d61858b949457 0x17fc319863513ad 0x28e601d81b293af 0x5e429b891f06ad)))) (q (q (q (w 0xcc13141798c56 0x4c005874e923f 0x299609d873c949f 0x1a543f782490631) (w 0x946128832094d3 0x6fa386c70d11e9 0x7744b241bf8836 0x27e27d809e8837)) (q (w 0xf02375c1210dd5 0x1843d14a6d8242 0x29f64c7884694df 0x1a5e31286970f95) (w 0x39c04686c511a9 0x20bc2d985ad12ae 0x1a5c32088550ed6 0xd843fe830b0c4a))) (q (q (w 0xdbc46a408d86c6 0x27c5748a671036 0x1a5e489864286df 0x774312846d02a2) (w 0x77434b46c5948a 0x236362808c8d2f 0xc362c1dd1489 0x222a489c64309c2)) (q (w 0x71c4644a8795d2 0xd8c1b741c38386 0x1f543a187db06c2 0x6ec116408d811a) (w 0x2364fe808c838f 0x21e2116caa310d5 0x245c4a6436f811a 0x3ac205804700c2))))))) (q (q (q (q (q (q (w 0x1aa4381806b09c2 0x7740fb838503ca 0x1dbc2368151148a 0x19ec2e6883310b2) (w 0x21bc30988750a8e 0xd84551835f011a 0x147443a404786c6 0x7ec03586a98f62)) (q (w 0x60c52281dd03da 0x54402386390c6e 0x25c2023c08d08da 0x2a8c3fd47038032) (w 0x2c40628911122f 0x89c0aa847692e3 0x65434882810a0a 0x29b2075c0eb0d82))) (q (q (w 0x9744ab82530106 0x1ac27080eb0f92 0x20ac3b3885103ca 0x7b40fd838514ea) (w 0xc2c5028a4503ba 0x234236815112e2 0x2444309836306c2 0x2b9c1af80b1018a)) (q (w 0x11c062835f1222 0x19f458540eb8162 0x1eaa0f2c0b1045a 0x11c07581e5045e) (w 0x3ae04687fe808f 0x99417881531489 0xc2c0a9c12f0682 0x17dc118835a83cb)))) (q (q (q (w 0xc1c29f862f0992 0x1acc38580f90e2e 0x23405883610d56 0x20cc42c876f044f) (w 0x2324551889f011a 0x18540e181e51246 0x1f9c1b7860b01d6 0x11c228808d06be)) (q (w 0x19442cf898c81d7 0x100c38141e58ca6 0x23f43b6835c845b 0x2a8443986151692) (w 0xd763fe835f05e2 0x2ef21b7c4e100d5 0x1e6a1aec35d0cfa 0xe160588b0b045e))) (q (q (w 0x1fec0f288c70f35 0x19cc29680b1018a 0x2c4062835f0cea 0x29120f2c3850c22) (w 0x19f448b438594ea 0x167c11641e583ca 0xc2c1af81528993 0x2a8c215822682a7)) (q (w 0x54c46489cd0762 0x63c0e182bb113e 0xd743058451092e 0x19420a9c1e50c2a) (w 0x2d24339841d0992 0x2c430a80c50cfa 0x7940a983850616 0x29ec327415386be))))) (q (q (q (q (w 0x2d2428f867d018a 0x1e620e1c6150cfa 0x2c41af81c3045e 0x11c07581530fa2) (w 0x11c075815315ce 0x3ae03087be808f 0x1f620a9c12f1619 0x28a20e1c5e9087a)) (q (w 0x13cc44641e58b9a 0x27f4023422781ea 0x2c2c11787b2808f 0x11c058808d10fa) (w 0xaec55188768577 0x195215dc0b1008e 0x21f4062822f1752 0x2ab402380b1011a))) (q (q (w 0xd7615d8383008e 0x11b40a88bd71489 0x21f415d835d0c9a 0x11e02380b1011a) (w 0x23632a84e11119 0x268a023c047148d 0x253442242bb89c2 0x2c1c2c3435d825e)) (q (w 0xa9e09082a68857 0x1326090810f0e3d 0x29a229fc4b10d9d 0x140a2cfc31b01d2) (w 0x1fbc2cf46c18812 0x262c3118b208b3f 0x1c0e56f85868d9f 0x1a4e11484c70d25)))) (q (q (q (w 0x8b2385c3131439 0x33c2fb471788c2 0x23f60dd8b929193 0x244618583430671) (w 0x87e10f8bfd0055 0x8e611a82390671 0x234207ec62501f9 0x63248bc6310cfa)) (q (w 0x1812491c46308c2 0x149434549718c72 0x1c724c6c5190cea 0x1814231803f10fe) (w 0xd7c51a86eb04b2 0x22a430a8bc1131a 0x14642a781250616 0xb9441649cd8a22))) (q (q (w 0xdec0fd838d146a 0x2f0431b884f1496 0x4945e785230a22 0xe43d24a1d8a32) (w 0x7640d488d90682 0xdf44c681cf03aa 0x2f0450e89cd0132 0xc2c45481250c2a)) (q (w 0x18dc32187dc8073 0x1814270818f0c3a 0xc2c30a803908be 0x75630e86428073) (w 0xf020ecc2590775 0xc2c2ff84630dd6 0x25c456f47a58c2a 0x1e9446cc49310ae)))))) (q (q (q (q (q (w 0xe430a830b024a 0x1c741af887e8f4b 0x4c0058a050e9a 0x28d418586590f4a) (w 0xb5414847a59782 0xf5c12086bf0b22 0x236422f861504da 0x49451a87a504b2)) (q (w 0xb5601c86150616 0x17d4547871700e5 0xc2c31888a9024a 0x76201cc0390c2a) (w 0x1ef419541d984c2 0x19522c1c583024a 0x160c19846bf8c62 0x18845904583824a))) (q (q (w 0x198c15e8ac68c43 0x964399465d8cba 0xc7a38bc03d0226 0x1c5c3e980e70486) (w 0x194c31a84488e2f 0x16fc00c44498cae 0xb0c32f47a58b8e 0x29fa1b5c36b06aa)) (q (w 0x8a4c6c7b915b2 0x8e01788ed0c62 0x198201bc50f006d 0x7061b683570382) (w 0x26f2476c1bb06c9 0xc2c42649cd91e2 0xbcc17088d4940b 0x28a612e8270943b)))) (q (q (q (w 0x29a652088f10e65 0x29b609183cd0929 0x9ea53fc24b04e9 0x8b2550c05f05e6) (w 0xeec2464aa78bf6 0x6c0088019076e 0xbac2f444038806 0xbc30587e0956b)) (q (w 0x235440d81f09573 0x7c653384ed0862 0x166c11480cd142d 0x9c49083570cbe) (w 0xc44d6422986d6 0xdd409d8b848b37 0x248627c86789037 0xbc180862b0bed))) (q (q (w 0x136626c8950935b 0x916122824d1115 0xc62126ca0b1029 0x2a1a4a8c5b5166a) (w 0x162c2d44a8780ca 0xd6c525827f141a 0x29b441083c70e66 0x125406480cd0982)) (q (w 0x41c28184b70dee 0x190c0738a87101a 0x16ac2d985ad113a 0x1ee418086250c82) (w 0x90c125824f048e 0x2024401877f112a 0x27bc2aa818f0e96 0x3a4222427f902a))))) (q (q (q (q (w 0xd6c1608356888b 0x19042d98503098e 0x18941808a67088a 0x202440182c191f6) (w 0x1bde40a818f0e96 0x161a4a8c24b12a1 0x29b624984610d86 0x20542aa89510ded)) (q (w 0x91c44a46f784fe 0x2af434f86f6957b 0x1ee213fc27f13fa 0x17da34fc81512a2) (w 0x222c22e86f78b2e 0x12cc3bf84450d36 0x200c24b845f091e 0x11b4017874b1012))) (q (q (w 0x222c3d38b1a88bb 0x1e9e0a88445097a 0x33c2fb85970df5 0x29b422e87a7020e) (w 0x39c27084f509ca 0x90c12782470c82 0xc04312889d11f6 0x1d2c4048803112a)) (q (w 0x11b4408802f102a 0x934406445d831e 0x9fc408845d049b 0xf34399427f8d3e) (w 0x281222ec30f061a 0x49425987eb068a 0x12422cbc27f0fa6 0x215a22ec12508ba)))) (q (q (q (w 0x1444525845d0c22 0x1f4c092848f0a46 0x18444b8445d84fe 0x49429189948d3f) (w 0x175c34581da8df7 0x76e3088a4b0c6e 0xc340b48a390e65 0x1a7c2498583061e)) (q (w 0x117437d81db0a22 0x165c407860b0056 0x9fc3e981250aaa 0x180c092803e8057) (w 0xac13f87d308c6 0xfe16a88168057 0x5a647e87eb1386 0x5a43f58609007d))) (q (q (w 0xb544948816807f 0x4cc1308a69069e 0x23520b4c125102a 0x271c52e84e5007e) (w 0xb741a782d5102e 0x98452b8a6905ce 0x202440181330486 0x16e42d880610e96)) (q (w 0xac3bf812502d2 0x201c40a827f0fa6 0xfc4bd87b8807f 0x9fc3e981250056) (w 0xa41e1402b849a 0x5a63128a26807f 0x9f40dd82c506c9 0x2aea0edc38704ea)))))))) (q (q (q (q (q (q (w 0x174c21c8b1515e2 0x178c2f480af0372 0x6e6023815d02b2 0x17a4311855b0d81) (w 0x16d453386410c8a 0xf3449b8010849b 0x11bc37b427f951e 0x190c208802f150e)) (q (w 0x5e2173c89d0602 0x1a0c568417986da 0x117631e864886cb 0x652198c1270661) (w 0x16d4414446f85d2 0x188c272863e8b07 0x188e1de88d28b2f 0x9420ebcb1f03ad))) (q (q (w 0x946310859f01ee 0x123a2cfc30106b5 0x279a310c45f0966 0x2b7c59c464985c2) (w 0x1a2e547893f15a6 0xd8c1b080ab11f5 0xfbc115857c8157 0x13d42728a670bee)) (q (w 0xc0447d8625112a 0x19742f3469f805e 0x158c0ff81e3162a 0x2ccc405853309ee) (w 0xd8c0eb41ff887a 0xc0452380650632 0x1b0631582288cbb 0x4fc0b588b9066d)))) (q (q (q (w 0xd1c1d082db1122 0xdd433f86748df7 0x262a3d3c6150c62 0x13b4533843103a6) (w 0x6ec16482d28863 0xe32404c5e30bd2 0x91c173482983b6 0x22e631288950c82)) (q (w 0x1dd206bc0d709b1 0x27c432f4005800a 0xb5421a801c91fb 0xdfc02388db0a7e) (w 0x293c1af83430e66 0x24cc36b834116ae 0x54005804f0026 0x264048805300a2))) (q (q (w 0x282221ac7490136 0x190c27081ad03ba 0x2cc418d872301ce 0x743ab852d09b2) (w 0x117c2588a4f095e 0x13c00988cd166e 0x1d2402980150016 0x10d43a283010c4a)) (q (w 0x10d44fe87448a7f 0x4c005853f0e7a 0x142574757802a 0xcdc301835f06ea) (w 0x1d5c39c8347067a 0x1d240298051009e 0x1621a8745005e 0x5fc3b485471181))))) (q (q (q (q (w 0x11c39c80b10e3e 0x14fc39e80050e66 0x14c00a800b0026 0x163b886250e92) (w 0x5fe18d81031171 0xc043a8875b0086 0x2b741778722886b 0x5b40ee82150302)) (q (w 0x13c009831b01ce 0x1d6c02180150016 0x1894180804d0ea2 0x1d1421a88db096e) (w 0x1443a4804f0dae 0x24404d80990ee2 0x235406786f6886b 0x10c58f81d715ba))) (q (q (w 0xc6c01787510eb6 0x104427283010302 0x7444a86410c86 0x540058013086a) (w 0x13c36b87450c4a 0x10d63b880510e92 0x13c1c487631139 0x10c54f453f809a)) (q (w 0x5452787510eb6 0xb544c487228def 0x24cc1a0835f06fe 0x11c46d86f70e8a) (w 0x4c1c18435149e 0x14400a800b009e 0x1d2404d80990122 0x24cc1a18b5686ff)))) (q (q (q (w 0x1c8a21ac7490016 0x39c07984e11186 0x1dd4527831b138e 0xd7c1c88375068e) (w 0x13c009834116ae 0x1d2402880150016 0x10d43a283010c4a 0xe463b8837f0e9a)) (q (w 0x91c25e85550581 0x236c44a89431636 0xc6c07980f701f6 0x10c00a8347149e) (w 0x26404887510eb6 0xc0431287490136 0x1a4c44a46f78c06 0x3a41aa83570382))) (q (q (w 0xc6c4e380f301ee 0x1d440218015149e 0xd5e180802f0c4a 0x5ac48482210ed1) (w 0x134027831b01ce 0x8845d5801c8d27 0x1d5e00a800b0026 0xc7c32082990d39)) (q (w 0xd541b582310b3a 0x18943a8875b135a 0x190c27d8301005e 0x12dc39e845115d2) (w 0x5cc0738bab0ed2 0x4c1ab875702d6 0x13400a800b009e 0xdd43ba87650c4a)))))) (q (q (q (q (w 0xe4437b833706be 0x143a48051009e 0xdfc3a684350e8a 0xd7c49540058ee2) (w 0x24cc01c83410e46 0x1d24028804f06a2 0x4c38f8733000a 0x1c7214cc0150016)) (q (w 0x1d1218fc94311be 0x11c39c86d70cba 0x1d443ad8043009e 0x1c72021c74900a2) (w 0x23a41258723100a 0x1b5c3a283010632 0x14402782f10532 0x10c46d86310e92))) (q (q (w 0x2c39980050e3e 0x26c04c80150026 0xd7c4c440438122 0x24cc01c83410e46) (w 0x1440278a4f06a2 0x1c7c00287330e92 0xe600a800b0026 0xc0445185c50e39)) (q (w 0x222401c86d70e8a 0x18c43a48051009e 0x1402187690cfa 0x5400580130e3e) (w 0x2c009831e8073 0x1ce436b8745002a 0x19f401c873d008e 0x14402780430ed2)))) (q (q (q (w 0x1c7c31887330e92 0x1400a800b0026 0x11c29f87388073 0x13c028833706be) (w 0x10e3a4830b0e8a 0x7ec39189170ed1 0x14fc1c48a4f03da 0xd7c3a2804311b6)) (q (w 0xe419e83370616 0x244028804f0e3e 0x143a4809b0132 0x54009800b0e66) (w 0x2c00987330162 0x27ec5274039802a 0x1cf2021c015068e 0x54009800b13f6))) (q (w 0xe421a87450602 0x5ac10987228123 0x1ce418d80e70202 0x1cf4021804d0122) (w 0xc0400a80130016 0x13c01c84350e8a 0x918e92 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,990908476992716921),(2,16913449095),(3,9408708773487305965718),(4,8707732492637753811089),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,210473382687559189740807987209),(17,77380587638364230215270453),(18,5435921010194763396725743418581008),(21,9298023790597852897344),(22,382846103521042437),(23,974901),(24,7969822190145161576581),(27,9335106465120168116248),(28,16510353543),(31,1459208065542299669),(33,58337496915946084762034226),(35,5704785945),(36,532487),(43,8389304349),(45,1053962173800874068),(49,9740205143287027277828),(50,5704687635),(51,9664798852),(52,10201727113),(53,990908476992716924),(54,53331213467673),(55,3984843523483869937693),(56,663568506002038954070471049232),(57,76473782453571180180054164),(63,64987621946024666032447634),(65,76472712330718781350584469),(66,66498447125092136012382340),(67,7449468964),(68,68725181227028),(70,9335178530952086986772),(71,14942214005766452543494),(72,16510517383),(75,9482495748132473831468),(79,8389304397),(80,8389402701),(81,95668115996806),(85,2535563673064116418615254964109318),(86,100067706183826),(88,1040449),(90,53331213467665),(92,619044376439724661944037318790),(98,139105066270805),(99,129756667682949),(104,436896998315434013),(105,815240603533221972),(107,14966546581),(109,117658147291287),(110,41875225651914936720597174290861850757),(117,94560952983561),(124,118780098020886115820675078),(126,309508586679029926511235186694),(131,1703885825068828578298268649308164),(133,828761848245592211),(149,121501739556893),(152,90714608631833),(153,864790645264547988),(154,1153061708111552695),(155,101167217713285),(156,990908476455591969),(162,74356059178275094559613072),(164,968374536876777616),(165,819742003801809042),(166,963857191877664914),(167,963870386419851410),(169,104465886896151),(175,346803562606788637),(176,855784545454334101),(179,9261256434031359631513),(180,68726725288021),(184,609131788111892360949530804372),(188,69825498177565),(189,6510092319),(191,37782068160766750709137414),(192,67074571780127),(193,1135035763589218428),(195,1703885830812074789711195846787076),(201,69827377668125),(202,26391299170309),(205,990910679572963476),(206,1058441031262027910),(208,4787195889158277701776605744447538),(218,1468220762892083268),(219,53332488216599),(220,1416244338041664562279746614888995842934505478),(222,572024230804463647),(223,14228693133),(224,572024230804602911),(225,810707313064575024),(226,572010485097603101),(227,34636696854548),(228,797232802361991302),(230,76776124651994073097543806),(233,1787965339506810886),(234,16845348956),(235,1967586870150014889527854491648006),(236,950359038251647110),(237,237708063994568420207318237208),(240,119686534126683053747314694),(242,9408965512751395758175),(245,15944596488209),(248,309508586310090530989908664326),(255,2576158202832694704030667593981958),(257,1126035161471164563),(261,65591347013090629934850182),(271,76773209737630265895862390),(275,436896998315237401),(276,21103969179230983821134514217275269126),(278,9224480051020600803506),(279,4362313753),(284,9076653869361651818659),(285,12215214247),(286,1126035160867070115),(290,2150158270771006118234680138547206),(294,309510400141546315402845626396),(296,2535603287145373550777453458432006),(297,99516809453715),(307,101167285051549),(308,161631296610338),(312,828761848245624985),(319,9335043410326734405765),(335,9740205156482643329040),(336,119686534126683053747281926),(337,69823350874138),(339,455616644696767133950415306780),(340,959372835650158745),(341,584378428746742609997659922589),(344,123615100264523036400721926),(345,129204428841123),(349,995364244374069268),(352,1393927257295537733830758899919524803521855492),(355,6678496064539347533868),(359,139654017663153),(360,995415928467324956),(361,237708969987889299084955287558),(362,1148535015250239645),(363,139104127500408),(364,141303285129407),(371,20771662158007577133782759892945256452),(375,1582191376817016094056886644744198),(378,4362313745),(388,9408947469215358951590),(394,75566940577960761782354100),(408,959367887847719045),(411,855785096552431766),(415,1053962173263609884),(430,1134990127546966036),(434,1139548159779446977),(435,8523358255),(436,38386272762113288078336006),(437,572024230804602927),(439,954851092134330461),(445,1053962173263577112),(448,139650796011665),(450,123155771826201),(453,1148524020133961894),(457,77682560577619534917451926),(470,89070240825411),(473,116558433640501),(475,887298196832829572),(476,109412279795844),(477,950348591616016516),(480,75566940325728392431321220),(481,1459208065542299652),(482,1459212463857246212),(484,9224480043873708187826),(487,116561924366468),(489,21878079559),(490,21878194247),(491,1753287),(492,828762399142469780),(493,14647012061240264540164),(494,9335106465116410019864),(500,9445881489759424389280),(502,884815),(503,14942340130748496445506),(504,53332488200209),(505,923326993851793540),(508,8523358240),(509,529890325310404170320494034966),(510,986377388634980484),(511,1058434982672908420),(513,8634067138275356352716),(515,46734680629268),(517,12396707466273219805200),(518,46734747738132),(521,14027366544),(522,53330676391965),(525,88515585187860),(526,140754468946125),(527,995381289220677764),(529,53332018831392),(530,1139539363417989148),(533,981892482517467299),(535,137455463710803),(536,4612037335485763526662),(537,9298212976966775767068),(538,135252883710087),(543,4686017983609291055126),(545,995363695423553564),(546,3556974611),(548,1153060607593128099),(549,14027423888),(550,129755526897837),(555,55616491349509745386061956),(556,8634067138275155001492),(558,9482766002595371942040),(564,9224371956933029175443),(565,981902380739747986),(567,3020103685),(568,8117436673482216865932),(569,1148557006153900185),(574,324298208920715280),(575,1126035161202704531),(590,74357719304142844427124758),(595,999917878962077846),(598,972894631594500229),(607,29319329115003569268039686),(612,9371761230047985442942),(616,6510092317),(619,1108008118578200754),(620,14966546578),(628,55616491349509744580010034),(630,8389353501),(641,2150173130585465956269840052797468),(642,3221512200),(643,8264970106870728228892),(663,2150175607069896720337866078683142),(668,2576128491667288936085706539925510),(669,999917878962176150),(670,101167217672236),(672,12913288357382577635358),(679,1008928926708973726),(680,9335183033461129257108),(681,1144036915530088606),(692,9372085528807870210174),(699,65289853518030711140278425),(702,222108463161378),(705,8389263405),(715,68726725288027),(717,7969822190145161576592),(719,67073766408218),(746,1648386740300103726),(749,139654017663150),(750,4686004479408149856347),(758,729669461565677652),(759,1139548709199716500),(762,139104999809181),(766,7121267459704650645638),(774,572010484829167686),(775,131398149677121),(784,990910129816936596),(785,139103992840261),(803,16980598910),(804,60479649685551),(814,29319587423464347291525126),(817,69826371108926),(818,46733808001044),(820,6789217068525076815992),(822,89070240825351),(823,283753166816804872),(827,1153061708313116862),(828,8389361709),(835,123616244075262640916799494),(836,100617461989529),(837,9335043410324654104724),(838,954868684319883317),(839,14352044320389790793794),(840,14499438098204019703812),(841,32071357740528625294923191186960588850),(842,14647012050793696116740),(843,7822104103123875209249),(844,14610172612439680614406),(845,15089733908562725355524),(847,4612122912676454613045),(848,3252489),(849,1139539363417989216),(850,3219725),(852,9298154421375527026716),(853,14462598659850004201478),(854,2150173129678439523142843855552528),(855,14794640053176776130566),(856,224307486416930),(857,15089787958356128956422),(858,968375087236694163),(860,1062966073983533188),(861,144295842330118957532919670712743296704518),(862,76473192175779617627676768),(863,140204713017564),(864,2576158193462597138696871581229062),(865,1067472971340554304),(866,1318977),(867,572024230268117079),(869,101167352012950),(871,119688268305301607734149186),(872,887309743919513732),(873,572024230805069886),(874,262469585527588075253608267780),(875,9076622342513851834518),(877,3252519),(879,3350823),(881,7121267469050499432582),(882,40135731552281),(883,1157564200911495232),(884,89070240825423),(885,99517748977797),(886,3219781),(887,3252549),(889,3252551),(892,14499618272979467206722),(893,477902285892876022681290571910),(894,40136872591385),(895,218260172464162),(896,15053020595190753755202),(897,1062978169551364260),(899,138550545711149),(900,99516876472440),(901,9076766462650938220691),(902,163422593992759158901531787268),(903,74355727132375411931349028),(904,81919790981188),(906,1139532766214004890),(907,959372284820365376),(908,5152341173534742342002605238239382),(909,89070240825416),(910,774708206148550700),(911,1144003375592931454),(913,729668911339962396),(916,9334831714198696402964),(919,963859390498111574),(920,810737003167514676),(921,864780198695960640),(922,100066430959748),(926,954852191243370580),(928,50583239565331),(935,729666712316706840),(937,1134996176338190460),(940,9335106465120168443968),(942,815240603533221912),(944,21103887980270949476648556491102617606),(950,140754603040958),(961,66498779121444518171295876),(963,855784546461073558),(964,131398149677104),(976,76473782453573926408921132),(978,130306759041171),(979,1148557008100139191),(990,990909029164671124),(993,572010485097603104),(1003,64080189707046046227693714),(1006,1053963823134769180),(1015,14647012061241271173124),(1017,16912924795),(1018,1134976933005123634),(1028,267424065029818834691742171142),(1029,572010485164728393),(1037,77078097667812220329992339),(1038,116561454334093),(1039,554626153516774707917492453380),(1040,1130524467246309524),(1042,387348603703902224),(1043,4686004472810408919062),(1044,29017097655586965357297688),(1046,1053962173263740972),(1048,954846687443263509),(1050,1139548708125474840),(1052,1153060607593128056),(1060,999917878961954963),(1061,139105000063069),(1062,65289927187904619238072468),(1063,1053965472738410592),(1065,1148557007496159389),(1067,1148553160681996466),(1069,66498779198005707406909448),(1071,139105066909816),(1087,4362584109),(1088,53331481591837),(1089,74356059173770395689205907),(1090,40136536784921),(1091,1024108),(1093,2150158270771006118228631549427716),(1094,50583374045204),(1095,4362444832),(1096,869292046472691846),(1097,1139531116745236628),(1098,434212),(1099,67706635115478962163187808),(1100,53330676531225),(1101,8707917141872414662796),(1102,434196),(1103,4362280977),(1104,9371774751291959558270),(1105,3557179437),(1106,15905456176),(1107,436865108451442708),(1108,959366238378950813),(1109,1067472970535247924),(1110,68727664713757),(1111,990910679572750483),(1112,15905824890),(1113,129205771018404),(1114,1139548160517644445),(1115,3570132465858263811203232050970677),(1117,35737349365785),(1118,572010485164728352),(1119,137453383598258),(1122,129756667609221),(1123,436900846606229533),(1124,4501537032620585689107),(1125,117110337872019),(1127,140204713017537),(1128,1153060609606721693),(1129,139103993102500),(1130,2150158270771006118235229424582662),(1131,1157564200911634496),(1132,77078097789425905091100820),(1134,9335115471767519658132),(1135,140754468946093),(1136,106115020038291),(1137,101167217713299),(1138,436895897662758932),(1139,40135395950617),(1140,53330676416541),(1141,47834460618772),(1142,237708063920772435063622270985),(1143,990912329042010260),(1144,12349513891),(1145,1139539363417227292),(1146,161631430885384),(1147,631424986090520544040747155606),(1148,68725986992148),(1149,1024092),(1150,74356243564620248546983998),(1151,1148548761561784510),(1152,101167217877155),(1153,99517413482644),(1154,436899746289295389),(1155,50583239565332),(1156,572024229395619902),(1157,128657491853384),(1158,9335119983066211516460),(1159,7932928714643804045465),(1160,9076667383459068944550),(1161,7822104103123875209281),(1162,77682560577619534917410966),(1164,68725651185700),(1165,999917328065290387),(1166,725165861937872960),(1167,810742502000967817),(1168,68725986664477),(1169,117112149622939),(1170,531476438915391510),(1171,9335178522164786004020),(1172,8523849836),(1174,3136320309993406652420),(1175,77380661371280285215678598),(1176,100617461899292),(1177,12148170884),(1178,40135194607641),(1179,1139531116543770772),(1180,77078245480477031538491440),(1181,46732801245209),(1182,1024045),(1183,139102919172253),(1184,100617461899411),(1185,434221),(1186,135255903486023),(1187,9076545725788607512624),(1188,8707786535833684967581),(1189,9408668240540568068240),(1190,40133852315668),(1191,14631002263),(1192,8389042221),(1193,15704875175),(1194,8707786537483153735837),(1195,99517749108884),(1196,6174711875),(1197,117111747092643),(1198,9999654962),(1199,1220661),(1200,66498484113164671900655764),(1201,29140413816857),(1202,40134322102292),(1203,108308070047764),(1204,436889297975713812),(1205,13758660749),(1206,139101375668387),(1207,2877899262524307783696),(1209,1153060609606770901),(1210,382835108740366361),(1211,15838257189),(1212,5704687645),(1213,864790645868527764),(1214,7932955736791659724953),(1215,1053962173935091798),(1216,135255903879334),(1217,11207573540),(1218,7969961829224420925593),(1219,74356833860430607252635710),(1220,35738288889881),(1221,14610298737421724516418),(1222,7084324383576845361177),(1223,53332488560672),(1224,9408978994412817670278),(1225,436895897998303257),(1227,959367887847833753),(1228,414377898519330836),(1229,13154680941),(1230,6051095073206538248212),(1231,53331213451272),(1232,53331213451289),(1233,563009333223923732),(1234,563003285440184340),(1235,382835107532316680),(1236,972894630655189140),(1237,9297983254902872915992),(1238,69825565704245),(1239,139104999932013),(1240,828761849185116293),(1241,68727664812061),(1242,8389402653),(1243,9261319487176062246965),(1244,8117526774614707314738),(1245,50583239565341),(1246,7859128216003466666008),(1247,140204511477938),(1248,8117346601489669456017),(1249,572025880072405054),(1250,65289263105105319632732293),(1251,8523849820),(1252,9076158412372027244583),(1253,59380138057776),(1254,7859141737247709241368),(1255,68725651447876),(1256,65289853400915678338359429),(1257,3557138452),(1258,869299743725060230),(1259,1139548709199741141),(1260,50583374045252),(1261,140754468692181),(1262,4746628606161629969044627518537862),(1263,9298226489421435977940),(1264,990910679572750469),(1265,130300517498972),(1266,106115154485412),(1267,60479649685552),(1268,1564737),(1269,1947304454500553425822304321011718),(1270,1582186419313723367543556622385158),(1271,1810557),(1273,130856313733286),(1274,64381978345502597952192540),(1275,5903669758649777143948),(1276,414377898519330841),(1277,46732801359897),(1278,5704687641),(1279,74357756449884256280567958),(1280,69827377856604),(1281,8191327264457341984921),(1283,869290396399935622),(1284,53332622778400),(1285,8389402709),(1286,8670771450496058425507),(1287,140204578537635),(1288,32040186972370535933067268),(1289,74355948497810652569927716),(1290,68725181423645),(1291,2150098839976533167854894152990724),(1292,69827377766485),(1293,562996686222499865),(1294,262470492037476332792587730950),(1295,1787965339506778118),(1296,4612122914324044087316),(1297,8265100711259184210016),(1298,137453047832754),(1299,563017030879158357),(1300,828761848849604761),(1301,123315045777652445849600045),(1302,1941629),(1303,67078128689202),(1304,3557007385),(1305,2576133441916030548671487734431750),(1306,959367338091978909),(1307,738659064875753492),(1309,436889299586359321),(1310,1787965339506737158),(1311,262472608100405034160608231430),(1312,101167217746067),(1313,572022025942671380),(1314,532512),(1315,532542),(1316,1004372544080232510),(1317,1053962173263904832),(1318,1053962173263806516),(1319,89070643503128),(1320,2416058376),(1321,869295345543512092),(1322,540485287302897689),(1323,40135395934233),(1324,436862909092601864),(1325,53327991832593),(1326,2576128492272046993798200480104454),(1327,69826907463703),(1328,9408979009256828158037),(1329,11207475208),(1330,64079820677573586363383892),(1331,1024107),(1333,123314344747336099095494722),(1335,85763786219529),(1336,436895898602283033),(1337,128657491853494),(1338,1008892082800304153),(1339,74355727132377060191969288),(1340,69825498636353),(1341,1139541012483833908),(1342,1143983581094969376),(1343,29140279730214),(1344,1677885447),(1345,68727664771149),(1346,77378373727311667429376134),(1348,69823350677529),(1349,53332421550100),(1350,68727664713805),(1351,16980467932),(1352,12886352031),(1353,101167217918125),(1354,869295345544609965),(1355,106115154485421),(1356,633883637574137179581516587142),(1357,1126035158719438995),(1358,572022031244836955),(1360,4899258385),(1361,6510092313),(1362,135253218680871),(1363,9224425999028509573298),(1364,5704802324),(1365,119311239938145),(1366,141304291393633),(1367,8523792431),(1368,8264956585624875040796),(1369,69826908004383),(1370,59378997141549),(1371,69827176611919),(1372,117659824758903),(1373,1947304459941199242945950717706246),(1374,434211),(1376,141300130111585),(1377,101167217672325),(1378,40134724845593),(1380,188188649182078803550041849860),(1381,118479416326696020343914502),(1382,53332622876749),(1383,8523358253),(1385,139104999932077),(1388,12886310961),(1389,436889299250962440),(1390,532527),(1391,128657491927237),(1392,647216),(1393,6789217068524404834328),(1394,4362330137),(1396,8389353557),(1397,1008905833407053868),(1398,990910679707459780),(1399,216192575537881109),(1401,106115154485396),(1403,1837537924649664558),(1405,864726316048744473),(1406,869294244354162716),(1407,981879837932413068),(1408,21103685173510305193048165337413173254),(1409,11208532016),(1410,40134254993428),(1414,104465886896278),(1415,14832083066),(1418,314470320990737138909272211462),(1419,12961311729172318836749695477174288388),(1421,65289853517990025115377714),(1423,6510092305),(1424,119688268377364150849486914),(1425,1153061709118185647),(1426,8389402715),(1430,1062971022390223012),(1431,53332018634781),(1432,563003283292266521),(1435,968391031162069145),(1437,53332622934089),(1440,100067101286437),(1441,140204712665261),(1446,8523849773),(1448,9371761239394169684094),(1449,544758907139085341769740632196),(1450,828761849185075237),(1452,116561924366485),(1453,436889300592893960),(1457,1153060608667132061),(1459,140754468946155),(1460,7859123712404174839860),(1461,824257699868868660),(1462,1139507474359156876),(1463,100617327509624),(1466,1144042962843959422),(1467,7969822186296669536388),(1468,118779396986073316063330310),(1469,53331213467716),(1470,9445881500200824635436),(1473,119687235161515096233197574),(1474,74356059205296692592320662),(1475,14647012061240331747334),(1477,9408965512754616852543),(1478,12214018057),(1479,572024230804963375),(1480,99517749026964),(1483,76473192162263870943240276),(1484,990909028023566469),(1485,6494042138999314997388),(1486,19948973299755241034530820),(1488,77681601432501592968593529),(1489,414377900465627161),(1495,1468226810608689169),(1496,684613119762669589),(1497,475422778667898028170589372556),(1498,104465954168967),(1500,141304157175905),(1503,869295345544437913),(1504,959372835784401053),(1506,7859258839080397873202),(1508,53330676391961),(1510,15839297573),(1511,100617461899412),(1512,74355727132375418844422291),(1513,824258248618221716),(1514,436878302859436040),(1515,990908476455616545),(1517,14832099453),(1520,1648386740300128302),(1523,100617461932185),(1524,117110270763161),(1525,436900847075696665),(1526,7121298996998213705881),(1528,83015275585544),(1529,60479649685569),(1530,1153061709319676109),(1534,869290396399902854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce459b86930ec9 0x4c468872312c6 0x1d1402980150016 0xcdc1af833d0c02) (w 0x164204cc04f00a2 0x121c32a809b85b2 0x134027816b02e6 0x22d2026c05300a2)) (q (w 0x293c4b187230136 0x180404c8397009a 0x13c009833d066e 0x14c02880150016) (w 0x1a2c38e404d8e8a 0x4c18d80e71286 0x149418080150016 0xd1c52789630e46))) (q (q (w 0x2c0098091009a 0xc040028749002a 0x18ac01c84350e8a 0x214c021873c809b) (w 0x1421a87450602 0x4c38f8375176a 0x13401c80150016 0x258c39140058e92)) (q (w 0x2ed41a38a4f000a 0xc04026871f06ea 0x4c01c84350e8a 0x18643a480150016) (w 0x32c24d40058e92 0x4e12e88b28017 0x94200ac5db0b21 0x12d438c40398c3e)))) (q (q (q (w 0x10e30d89850286 0x39c07987dd0f05 0x178a026c00507fe 0x13444e404f85d2) (w 0x18f439980470e7a 0x185439a404d8e62 0x12dc351840280a3 0x24cc09640538aaa)) (q (w 0x4944ae87308123 0x266c320409985fe 0xd943a9809b8c4a 0x24404c8129064a) (w 0x2460028601076e 0x1cc204cc9330251 0x39c04c81250636 0x1ccc023873d05fe))) (q (q (w 0x1e0a048c0910e9e 0x2a243518723024a 0xf04318871f14f2 0xe0c1ff804d1266) (w 0x26600280470e7a 0x39c094cbcd0641 0x16ac4e384e10f06 0x11c39e83b71252)) (q (w 0x18438d412d800a 0x34c39181ed02ba 0x271c270878301ce 0x4b439880470e7a) (w 0x1c8a096c753000a 0x94602380d31512 0x9443c18a890849 0x11c39e804d07fe))))) (q (q (q (q (w 0x4b60028383025a 0xf0204cc0510131 0x26439786131266 0x141c1804d0c62) (w 0x257c3c1404d8e3e 0x1427080470e7a 0x27bc3c1409991f6 0x94600280470e7a)) (q (w 0x1c744a98327055d 0x16ac51583410676 0x1acc31286410e6a 0x2a4097809100a2) (w 0xb6c15e835f038e 0xe240ae8157003a 0x7b44da84ed071a 0x94407380d30e46))) (q (q (w 0x1ba433683ad07fe 0x264398804702a2 0x146002812d0e3e 0x1443a9812d0099) (w 0x1f742f68782809b 0x1423683ff0e46 0x19b41d684be80a3 0x7431e80510dd2)) (q (w 0xffc026874f00a6 0x24600283fd07e6 0x1cd449986150781 0x263c38d4099800a) (w 0x1cc408f878309c2 0x18f402881f50122 0x1343a78053003a 0x141fe83f307fe)))) (q (q (q (w 0x14e4f2873480a3 0x229a048c0b10e66 0x6f42af40a981e6 0x14051412d8a6e) (w 0x6f600289d48147 0xfca0e3c005116d 0x141dd4251800a 0xaf600283fe8533)) (q (w 0xeda16cc00507f9 0x14448431f800a 0xd460028a84864b 0x1b8a1abc0050781) (w 0x140ce4365800a 0xdfe00286d0833b 0x24ba1c8c005140d 0x1454c43b7800a))) (q (q (w 0xf060028b528777 0x2e20e4c0050391 0x1410540b9800a 0xfce00285fc8417) (w 0x26421fec00517f9 0x143c143ff800a 0x10d600289dc884b 0x87a0ecc00503b1)) (q (w 0x1437d421f800a 0x121e30f88b0800b 0x28a25fc45f117d 0xe9416681cb0182) (w 0xbbc0e981e08397 0x91c476870c89f7 0x3c45238add071a 0x25e444e88950206)))))) (q (q (q (q (q (w 0x1d9c415885105e2 0xcda29fc863008e 0xba453f45ed827e 0x24741af80048bfb) (w 0x4043c782290f5a 0x20ac44e80e701f6 0x18ac180802f0ece 0x1fec40889430f92)) (q (w 0x19340d081a88453 0xe540de89c100ee 0x1eb448e800506be 0x39c07d81010f1e) (w 0x1f243fd8229063a 0x235c180862b1286 0x218c43a853f1022 0xeee1dd83508343))) (q (q (w 0x14fe2fa86bd0ca5 0x1f245a1822910ed 0x218c43a88950496 0xb2c0e442298706) (w 0x1eb45b3853e8393 0x8c431889d0202 0x8e43a81a10452 0xc14053801f103d)) (q (w 0x9f416281bb0606 0x223c45185fd0642 0x2b4a0d0c24b10fe 0x13ea114c6a30aa2) (w 0x18cc45a87ad15ba 0xc6c07385c50452 0x291c1c681bb0602 0x1f243b3882b10a2)))) (q (q (q (w 0x8c43a82f10342 0x18d412187028343 0x1542114c6a30caa 0xc04114831d01ce) (w 0xd92114c6a30caa 0x234c3fd80a506fe 0x1e3c1218699118a 0x28c444a81c103a6)) (q (w 0x1eb4180862b155e 0x21dc1148633116a 0x20ac42885c5119e 0x1812114c02f0ece) (w 0x14fe30c84fb8622 0x204443a82290045 0x250c3e440238342 0x295c42040238046))) (q (q (w 0x46c44b41a18f1e 0x223a114c0230fc6 0x11c431455194ea 0x1f8c5f382d50f1e) (w 0x1c3c43f464d8046 0xc2c4d8468b85ca 0x23c400e4693868a 0x11c3c78693068a)) (q (w 0x1a7601187e310c6 0x1a7408582430d15 0x1f8c1858615068a 0x218c023878f0046) (w 0x118c4df410b8ff6 0x1f8c43a8631061e 0x1fea345c10b0046 0x18140ec832d068a))))) (q (q (q (q (w 0x1a7601187e3023e 0x1f8c34e830b0ff5 0x21d431886110046 0x1e3a085c10b0d16) (w 0x1fec326810b0aa2 0x42c56788768217 0x2f3c48082288217 0x1fec01187e3068a)) (q (w 0x25ea2a8c10b0f92 0x1f8c08587c90706 0x572085c5510046 0x42c073812514ea) (w 0x1e3c023806110c6 0x8c3f188410aa2 0x288c1a188f08217 0x42c40880230fc6))) (q (q (w 0x16f4351415d8ff6 0x1fea2a8c6530ca2 0x8c3f1815d15e6 0x2e820aec10b1022) (w 0xba40d0464d8692 0xcac4788aeb0452 0x195c32683290486 0x204432a860102ba)) (q (w 0x21d401187e30216 0x21d453088768d17 0x574431810b1022 0x21d42e1868a8d3b) (w 0x18d432686528d17 0x741148ac28d47 0x1f8c1a488e111e2 0x1840dc42298046)))) (q (q (q (w 0x6e63b3882b10a2 0x7ac0dc84070d59 0x17a4415885101ea 0x720dcc5e30b9e) (w 0x23c45208ab11586 0x1e3c0dc87ad0d46 0x16ac3e482e90452 0x130431a865515a6)) (q (w 0x42c4088a8f109e 0x218c43a80230fc6 0x6e6345869d02ba 0x8a608582291021) (w 0x63c203c7d70ff5 0x1f8c08588110a0e 0x1a2e114815d0046 0x8c3f183430ff5))) (q (q (w 0x1f24345810b1022 0x8c57587e28d17 0xcbc07387288d3b 0x1f24345830f0d3a) (w 0x138443a80230fc6 0x1a2e0ae88630372 0xd0c4f28b030d69 0x3d4446886b0ff6)) (q (w 0x138408588110f5a 0x1e3c0ae88630372 0x1f8c34582e90452 0x90c0d041b98046) (w 0xc3c0dc810f065e 0xba411480230fc6 0x23c455841a18d16 0x63c3fd834315e6))))))) (q (q (q (q (q (q (w 0x8c3f1810b1022 0x1f8c11481a1080e 0x57408588110046 0xc3c00e402390e6) (w 0x4fc2cd401d861a 0x1f2449e80228217 0x1844136830882bb 0xc2c1a1832c8343)) (q (w 0x8a627f89a28373 0x2e6a184c31317a1 0x5fa203c3910346 0x28a40ae417f8602) (w 0x166e023878f068a 0x1fec2cd80570f59 0x5722cdc02310c6 0xe6420345078a0e))) (q (q (w 0xc270899c8733 0x18940738ab10732 0x218c02b85070f5a 0xe660ae802310e6) (w 0xd426989df0b0d 0x18f406e80030352 0x3760ae807d0046 0x3741c8839d1645)) (q (w 0xe644ab8601003a 0x204414a8aeb0a0e 0x15c3d6815d0b36 0x376011887310c6) (w 0x3741a48aeb04e1 0x166c40880570f5a 0x8c431815d052a 0x20ac3b3817e81bb)))) (q (q (q (w 0x1f8c011886310a2 0x294c3fd40dd81ba 0x1d9c0bf81930fc6 0x57414a88511056) (w 0x21dc05888110046 0xf6a06ec86301ba 0x9c651e8b870206 0xd1408f8aeb0659)) (q (w 0x1fec185815d052a 0xe143c7439981ba 0x1eb421887e30732 0x8c428882b0ece) (w 0x37451a815c870b 0xa1c37f86e08733 0x131c262859f0bee 0x190412385b30a06))) (q (q (w 0xa5444a8a670c86 0xbc0c7846d02ba 0xd8406e86250602 0xe141cc87e3148e) (w 0x8c41588510ff6 0x32c24d886a850f 0x41c310845b0986 0xb0427085030f1e)) (q (w 0x16cc2d684310c86 0x39c01382470c82 0x20ac3b3889d112a 0x11b40ae829510a2) (w 0x3740118625005e 0x9544f287fa8583 0xa1c408815d1446 0xa1e16087e301ba))))) (q (q (q (q (w 0x1ef42c384e113c5 0xcbc00e8385879a 0x1f8c06e82870c4a 0x1f8c57580230582) (w 0x760ae82950582 0x109c2c385ab0bc9 0x22541218273085a 0x10a41f183df077a)) (q (w 0x1a0c00e4023884e 0x57610d801c81bb 0x7210dc6810039 0x145c00e42738cfa) (w 0xb0625b801c850f 0x721ccc56b0039 0x147c00e43db8ace 0x86610c801c87c7))) (q (q (w 0x7210ac2150039 0x146c00e44078a32 0x116e28e801c885b 0x7225bc5150039) (w 0x151400e44d38a8e 0x14562a4801c8a0f 0x72223c4470039 0x15b400e44b5896a)) (q (w 0x12c6258801c8a2f 0x72110c2210039 0x142c00e45098a12 0x1436286801c8a17) (w 0x7228cc5430039 0x83400e420f841e 0x826104801c841b 0x72111c2230039)))) (q (q (q (w 0x15bc00e451b8af2 0x147e2b9801c8a3b 0x722a1c5750039 0x15542a7401d8ae2) (w 0x12f62aa84bc8a8b 0x14aa294c5550a51 0x155425c452b8aaa 0x151e2aa86848973)) (q (w 0x70210fc095043d 0x18ac1b541c18c56 0x15262698a0286d7 0x21522a7c2f115c1) (w 0x15563158ab70c12 0x18c432885ab07d9 0x1b9a2b3c55510ba 0x153e2aa85670a9e))) (q (q (w 0x14722aac42d0cad 0x5ca061c51f0186 0x8840b741738442 0x1f042d5844c8acf) (w 0xf7c2c183ed077a 0x153c42c8429084e 0x8e41d80230fb6 0xfb63bc80470f71)) (q (w 0x68c0d380030f21 0x1d3c12a846d056e 0x45c0238121021e 0x109e14480a2834f) (w 0xb6c31286970719 0x45c2368791034e 0x20c35f41a7808e 0x69c3c9442984aa)))))) (q (q (q (q (q (w 0x1d3c05887950852 0x11c08b8121021e 0x20c56941a7945a 0x9540d387930c62) (w 0x11c058874f0f2a 0x45c1f6810f0242 0x2a440608426834f 0xad403b82fc884f)) (q (w 0x10a6506828d059a 0x25ac4a48427035d 0xacc155444d8036 0x10a40c6844c8a9f) (w 0xc3412a854f1522 0x10a420b801a889b 0x9542c3854f089a 0x43c0908733061a))) (q (q (w 0xac409444d8b56 0xfd423686b88a9f 0x1ccc12a85ab089a 0xad2226c10f0242) (w 0x109e0d182b7084e 0x136e26d84dd0c09 0x2eca26ac4d509ad 0x82410c80a30512)) (q (w 0xc40941a38346 0x269428681a30413 0x11b4228893f102a 0xc3412a811701ce) (w 0x86608781210e66 0x82628681170411 0x20e041863d00d5 0x45c23682090a9e)))) (q (q (q (w 0x43c090873304aa 0x137c2a58aac8413 0x11942a784490c6a 0x8240d1819f034a) (w 0xc3412a8219101e 0x67e08781210e66 0x1ccc12a86c3084d 0x67e0cf810f0242)) (q (w 0x68e23682bb0005 0x204548818d035d 0x204a0d2c01b0556 0x67c04188150346) (w 0x45c073846d089a 0x43c090873304aa 0x20e08b83ed034e 0x18cc31a85c31215))) (q (q (w 0x68e1218894833f 0x2b7c0cf82098b0e 0x161a10cc6330c6a 0x39c12184930c96) (w 0x2b7c2ff889d0632 0x95618086330c6a 0x170c155c0b11495 0x4429084928577)) (q (w 0x18d431985ff007a 0x86610c87d88893 0x18d456f858704b2 0x862226c19f0c66) (w 0x6429084930226 0x161c224844d0e36 0x18d456f85ff033e 0x24d441a419f8c66))))) (q (q (q (q (w 0x293412e82a9105a 0x6c058873304aa 0x67c32386010032 0x18d456f84490486) (w 0x2a243bd42198c66 0x9445b4810d0f32 0x191c56787b512da 0x2b7c2ff84930892)) (q (w 0x86429086330c6a 0x124c38b8243112a 0x18cc31a8adf0bfe 0x942226c2190a42) (w 0x1f4226bc2590226 0x1dec0b381630d96 0x25b43da82e914ae 0x9544eb8243033e))) (q (q (w 0x17fc290849309ae 0x18d456f84490432 0x25a43bd41638c66 0x9445b4810d0f32) (w 0x113412a80dd02c6 0x124c26b80e7033e 0x18d456f84490bfe 0x86429086570c66)) (q (w 0x14c53d41638b02 0x440588a4b04aa 0x161c2e180190036 0x18d43198adf02c6) (w 0x4404840538c8e 0x18d431980190036 0x180419440918c8e 0x59e1a287ea82c7)))) (q (q (q (w 0x59c3bf841b08b9 0x195c32680b1100e 0x161c20b80e702c6 0x191c02980910b86) (w 0x161c20b88dc82c7 0x2460b180910b86 0x6ca0b1c0b10c8d 0x25544a481b10392)) (q (w 0xc6c07381010f3a 0x161c20b89430f72 0x20342e1896b0602 0x18cc0b18a4b0fa6) (w 0x59e02980910c6a 0xf5c180814109d1 0x254c033806b0b22 0xbe41cf839b059e))) (q (q (w 0x195c15b82b5064a 0x18c431985f90c7a 0x105c4b5816700a6 0x67e2e185870796) (w 0xb3425c849f0b21 0x19c17d817502d6 0x12e44be8b408393 0x1ac0e480bd02ea)) (q (w 0xe7c1cd8395059e 0x243c2c68042817b 0x10c4a187c68087 0xe841af83811212) (w 0xd1c5a041c98126 0x72618c806b0392 0x8663d489fb0eed 0x72410f83911062)))))))) (q (q (q (q (q (q (q (w 0xcec5a041c9812a 0x20c410c81b1129e 0xd945a0421981ce 0xe741cb8219043f) (w 0x86410f806a8433 0x37418c80bd0392 0x17fc300863d0cae 0x18d4319861d0bf2)) (q (w 0x14c32386090c62 0xf2c20b896b02ce 0x39c0cf85c30b0e 0x6cc4a78914817b) (w 0x2f20cfcb630362 0x20b205ec89d0602 0xc7c2c385c51286 0x2f400c801b0022))) (q (q (w 0x272205ec6350c66 0x25320d8c5fd05d2 0x4bc0a1877b01ea 0x7fc06e86568393) (w 0x293420b87430faa 0x8c3ec86350c66 0x8640cf87988433 0x17e430088eb01ce)) (q (w 0x18cc5268417077a 0x67e3ef86090c6a 0xf7c1f2805f1049 0x8665578ab3087a) (w 0x18425584b50ef5 0x17fc1ef83e507a2 0xdb4524421f8bf2 0x9561e88825095e)))) (q (q (q (w 0x1dec1a384b502e5 0x9541f0805500c2 0x1e640e4821f0882 0x1f8410c80dd16c6) (w 0x18742fc85ff033e 0xef431a8633149a 0x18243ec87df155e 0x25ac0b386470fa2)) (q (w 0x18cc5268a7b0b0e 0x14c04880bd0c6a 0x2f605888128123 0x11720b3c0910c8e) (w 0x161c20b8657073a 0xca41a482d710be 0x14c31a860102ce 0x59e04887e50122))) (q (q (w 0x11e4228802f0431 0x1e4423887ae82e7 0x5cc07380fb0202 0x204c432865701ba) (w 0x59c02986470162 0x210c20b83bd12d6 0x217c31a82d70b0e 0x77428d40918122)) (q (w 0x5ce2c0809082cf 0x1f140cfc2431269 0x1cf4470878b04ba 0x244029826104b2) (w 0xcf20e4c053107a 0x1efc06a82e91306 0x18041a18af30e36 0x98412187f10bf2))))) (q (q (q (q (w 0x87e048825d04b2 0x1f2c47089350f21 0x24412e82430e12 0x18044414255843e) (w 0xdc400a42cf8bf2 0x5616789110772 0x18cc2fc827704ca 0x96413082430c62)) (q (w 0x17e400a42778122 0x11442068538802b 0x23843c643819552 0x14b425783810e5e) (w 0xcd432f86610b9e 0xe0657980e706be 0xe9439781ff01b9 0x1d3c39183fd12fa))) (q (q (w 0x16341c0833b01aa 0x2abc554801504de 0x114030805f0eba 0xd0c57980e704ee) (w 0x18742fc85ff0c02 0x96413086310c66 0x95432386090122 0x5601181c9043e)) (q (w 0x2b447089350ef9 0x24412182e9002a 0xb3c3db4015843e 0x1de4030827904ca) (w 0x90c00a871d11c2 0x24412e825904c2 0x3742aa4015843e 0x7260d18090808b)))) (q (q (q (w 0x5e006801704c5 0xd7c3e883470671 0x1df4293896083ff 0x4044a1879b0f6e) (w 0x90c18e80e701f6 0x14c04887f70602 0x18cc53980150fa2 0x2254526421f8c6a)) (q (w 0x24412186350c66 0x4240c64255802a 0x24c10b806b035e 0x223402187e084ef) (w 0x9940ff404389e6 0xa142bd83550466 0xdac35588d50d22 0x7fe01187430faa))) (q (q (w 0x7fc18386911595 0x24c02180ef01fe 0x1dec1a38365014a 0x17fc3008993038a) (w 0x18c431a861d0bf2 0x1d0c3ea80910486 0x182402987df1566 0x6ca021c0230c8e)) (q (w 0xd94109807904ee 0x7745f8891480f3 0x1e43bd845d00c2 0x10c3cc852716c6) (w 0x1140e487e50fb2 0x18f410f8255080a 0x5cc31a85f90c02 0x219200ac053002a)))))) (q (q (q (q (q (w 0x8c34c40439762 0x14e011898a808b 0x1aaa03cc023011d 0x8c357408f8046) (w 0x5ce01186b281ff 0x1be20e2c0230e01 0x8c34741c98046 0x87e01183ee83ff)) (q (w 0x2352119c0230a05 0x8c55d42558046 0xa160118b0084ef 0x2c5a167c0230da9) (w 0x8c59043078046 0xe060118a6a86ab 0x27aa1cac0231705 0x8c0f043978046))) (q (q (w 0xf7e01189ec83c3 0xda21f7c0230d0d 0x8c17743698046 0x86011802085df) (w 0xa82206c0230d75 0x8c44542a18046 0x3f601180fc8837 0x7c2122c0230489)) (q (w 0x8c47641f18046 0x11360118a1c8893 0x75a22ec02312dd 0x8c05541d78046) (w 0x11c601188288157 0xe2126c0230499 0x8c17340398046 0x1376011869e85cf)))) (q (q (q (w 0x19720edc02303b5 0x8c0bf44e98046 0x10c6011843082ff 0x1f4a011c0230d9d) (w 0x146e1218503912a 0x153e403819f0121 0x1fac2aac13b0dad 0x1dfc56c827504ca)) (q (w 0x146c12e87b90a9e 0x94404882430bf2 0x18cc31a86470556 0x140a0b1c163002a) (w 0x24412182610162 0x1f4a155c647002a 0x95c05887b91286 0x54155816304b2))) (q (q (w 0x1fda00ac0910c8e 0x20f2048c7df17ce 0x2443c581fb131e 0x27bc43384e107c6) (w 0x58e44e87de8123 0x178c12682c903e1 0x9361c681bb0b6a 0xaae1de842f08e9)) (q (w 0x1eda217c6ef00a5 0x24d43dc4503926a 0x90c1a185028a37 0x140e191832712ae) (w 0x90c28188850a35 0xc8e191832712ae 0x5454785f50031 0x140e1858a24864f))))) (q (q (q (q (w 0x244228dc0f313a5 0x24c085454f84de 0x15ae285805a8217 0x87c20d857d1191) (w 0x14c51e87ef0adb 0x18642aa456f805e 0x194c20e856a8aab 0x28a2b5c63104e6)) (q (w 0x219a107c20f0446 0x1942111c8870b8a 0x88e1118571802a 0x88e111888710cd) (w 0x161a252c4d30949 0x1b142a14573903a 0x6ec1b081f08a87 0x208c2baca45148e))) (q (q (w 0x6922bcc7a90ebe 0x10a4213809107ea 0x161c15b80d3079e 0x15cc375895704a6) (w 0xc5c406857904ba 0x1fdc18582230b56 0x2463fb830b152a 0x16ac048857110cd)) (q (w 0x9944a240918446 0x88e216864e834b 0x34a129c265121d 0x1cf2069caf311e2) (w 0x109e47888e3026e 0x19442d589cb1079 0x2443e282e9002a 0x15e617489ca8853)))) (q (q (q (w 0xd0c069457b8b6a 0x219c2bd883c81a7 0x10a604887c50852 0x16f402d850b0ca5) (w 0x194a2bec0150ae2 0x10b42be4581802a 0x219a2bec4290b02 0x2443e2857d169a)) (q (w 0x88e2e182228afb 0x15ae2b885bd0ad5 0x246048893d0f89 0x21a4048856b10cd) (w 0x109a048c4290afa 0x16d42f144278692 0x2df426e83968853 0x1145c381d3019e))) (q (q (w 0x2443ef875f1046 0x15c635885f68ad7 0x189453380cf0dbe 0x29c5be810711ea) (w 0x1d7c411856b05ea 0x228c56e8163071a 0xbc41c383630602 0xbc44a8247049e)) (q (w 0xc1a0b1c0910fbe 0x93c123816303ee 0x2b741c3889506c6 0x2c443482f1071a) (w 0x2443ef875f1046 0xc44189871e82c7 0x15ae143864e83ef 0x15f608a81090e3d))))))) (q (q (q (q (q (q (w 0x7322cdc56915a5 0x240c5a841cd8a26 0x15a4009848b12ae 0x542e288c50caa) (w 0x2b0c38f401384ba 0x13264788a410992 0x1e6a23fc30f08fd 0xcc2133c7d104ce)) (q (w 0x2404465872304b6 0x157c057855c8663 0x1796093827e8ad3 0x12642b48b3b08f9) (w 0x1bcc029447d8a66 0x17dc2cc83d30c97 0xae015879c8b33 0x193637582590e9d))) (q (q (w 0x7222ccc65b0b31 0xf4c36386f10c4e 0x7c13e45998b32 0x1cec3cf817e8caf) (w 0xb0414388ae8cb7 0x142c2de833e8cbb 0x198620e86510ca6 0x19f644a817b03ad)) (q (w 0x1292340c4630531 0x1296258845f0c26 0x22bc3108347029d 0x24c05f817502da) (w 0x5d20a7c4950826 0x17b20b6c2210582 0x12d42a4437386e6 0xa8c0c8889c8827)))) (q (q (q (w 0x2c43f442a387f2 0xd4c2f9835887f3 0xd14185817086a7 0x9d4132855482e3) (w 0x1f3c38f82e506b3 0x1a4c121825d04b2 0x96438e45498d12 0x157a2aac69304ba)) (q (w 0x194a012c4e7004a 0x136c26f45ed84e6 0x1a160e080448d07 0x15722b3c2c10acd) (w 0x79621e89e703ca 0x1ed43cb82a715e5 0x1a1e2de890c854f 0x188a344c0a50379))) (q (q (w 0x2664345c47b0486 0x1a5e09587c48d1f 0x1a6607d868b13f1 0x10f45578ab31465) (w 0x1bbc39383c30b76 0x1eec39f8053043e 0x4b41ef43c3805e 0x18a43e18b8f0ad2)) (q (w 0xefc3df469d8a62 0xc4448f43c38786 0x186c0a1860502d6 0x276423a87c7089e) (w 0x84c2c988d30786 0x1a3c08180e7068e 0x1de423987cf0d3a 0xbc27083e30d32))))) (q (q (q (q (w 0x149c41686330e7e 0x27bc3e687970a26 0xdfa1e1c7b50706 0x50c302816b006a) (w 0x11d43e3844f0c36 0x18cc1e183bd13b2 0x1a3c07383470426 0x149c41686990ef2)) (q (w 0x27bc3e687970a26 0x1f1434b87b509c2 0x238c2aa43c38f6a 0x11ce1a2830b0652) (w 0x265a1f6c7b507da 0x2c43dc4555868a 0xb1e12c82c68d1f 0x1a5e3438b2d0ca9))) (q (q (w 0x1ed41f68be90f89 0xd041218a628d33 0xd7c073812f0266 0x1844c4896502b6) (w 0x7b430a87bf0616 0x1f143da82d50f2e 0x1a643bc87b907da 0xe1a1f6c68f0f9e)) (q (w 0x2bb2347c2c9057e 0x2f844e546998962 0x1cb4031844917e6 0x2e1c0aa80ed0d42) (w 0x22740228173049e 0x291c0dd8add112a 0xfb456c8a45014e 0x2c439f87bb0f72)))) (q (q (q (w 0x17ec2c841558f72 0x188424785cd07ae 0x2bc20382c10bce 0x1e5c132845d03fa) (w 0xc6c3e280e701da 0x29140dd830500ca 0x55413d82c50a0a 0x1ee41f68a4715b2)) (q (w 0x1eec39f8b9d0ef2 0x291c13d82c50a0a 0x2b640aa827d049e 0xc1a057c3ed0f72) (w 0x93c0578449913e 0x9ec13e8505058a 0x291452381bb02aa 0x1ee456c87bb0e7e))) (q (q (w 0x299c02940af87da 0x8220aac4ed03a6 0xfb631286410b56 0x19fc5fa469f95be) (w 0xfd4057869f0f9a 0x236234fc7c507ee 0x2c6c1e6848506fe 0x189418d80e707da)) (q (w 0x118418086150f9a 0x1a8c33f89728d47 0x1a8e057882d0c72 0x2bc1ba867f0ed9) (w 0x4d426e821a8d57 0xf341bf8605089e 0x18dc35587cd07da 0x185405787bb0d46)))))) (q (q (q (q (q (w 0x285a09ac69f0f8a 0xb042cf8779088a 0x16cc2b784e5098e 0x2c6c533824f048e) (w 0x2abc44a88fb110e 0x1eec39f87cd0602 0x5430e85ff005e 0x131e06e855087db)) (q (w 0x23c1348aa10f7d 0x91c36c836b0382 0x1cfc18d80ed16f2 0x1f3c180802f0f76) (w 0x9a6189860481db 0x3b449b81230f2d 0x1c741e685870d0e 0x225412184fb04d2))) (q (q (w 0x3b63e783ed0c32 0x90c07684610d2d 0x4d43e783ed112a 0x1843bc40ed8f8a) (w 0xcc13c816d0f7e 0x28b42c38243007a 0x4bc38e83cd104e 0xce419d826504da)) (q (w 0x118c22780af005e 0xce25f87c70c0a 0x161c12180eb04f1 0x9b4516871d079a) (w 0x1ac2075c46304ca 0x225444e822b0562 0x2742ed8593135a 0xd04097814d093a)))) (q (q (q (w 0xcc1a3877901d6 0x12fc22784630f8e 0x1f2c3dd873f0c0a 0x1f3c1f687cf015e) (w 0xf345e288fa8067 0x180c18983110e3a 0xca04ec7cd05fe 0x1f343e2809d0c32)) (q (w 0x2272019c13501da 0x1cfc04ec8950d82 0x3ae180802f0f76 0x4d401987cf06be) (w 0x279446582c68067 0x1ed405787c50686 0x279405740338066 0x221c12382e681db))) (q (q (w 0x189418d8103112a 0xc0401987bb0e7e 0x50c1fd41358f6a 0x53601987cb025e) (w 0x130432a85ab0509 0x3745598aaf0f42 0x2fb410982db074a 0x1f3c01787bb0e7e)) (q (w 0x269a115c0af07fe 0x11b4001802103ba 0x1f3c06e8ab3155e 0x1de407d831d07fe) (w 0xcc18080af005e 0xb341c842e78f96 0x2bc17383a3074a 0x4bc5eb815685cf))))) (q (q (q (q (w 0x1de407d82e7066e 0xcc23683c30456 0x2bc09a87cd0f6a 0x8ae4bc8796826b) (w 0x4d63da8033026a 0x1e5a0e5c1cb0745 0xe4410787790152 0x2bc097826f07fa)) (q (w 0x2dc0e880a28153 0x227407381b3035a 0xb34019846d0786 0x1ed419d80a90742) (w 0x18042fc8339015e 0xcc11580ed026a 0x1ed2054c0ed0f6a 0x1f3c1af80eb13ca))) (q (q (w 0x2a605780a906ea 0x1c7205bc0150c09 0x1ed201ec03d01aa 0x1de206ac243112a) (w 0xc5c23982a71326 0x1efc054803301aa 0xcf411a80d5815e 0x352076c6190152)) (q (w 0xca076c0ed0622 0x21c047422b9276 0x2acc3bc894d01f2 0x354112814d0cbe) (w 0xd7c0de80a50c56 0xcc05787bb0e7e 0x18243df80a90486 0x21e076812f0f96)))) (q (q (q (w 0x8ac38e82610f69 0x5343e387790e16 0x1f2c1218033087e 0x21c11c80ed025e) (w 0xb1a043c6190152 0x1854057830b1036 0x35448c87b481ab 0x2a4121803309e2)) (q (w 0x1f3206ac0870f9e 0x2bc06a80ed87fe 0x3b206ac0870f9e 0x90c01980fb1442) (w 0x2bc04387cf0152 0x14f206ac0d50ef2 0x1ed41858007007a 0xdd430a823901aa))) (q (q (w 0x2a405780870f9e 0x18540e58910807b 0xc2c003803d0436 0xe92003c0af06ea) (w 0x2bc10d83750442 0x286c3cb4087807a 0xffc1d287cd02ba 0x1c3da80870ef2)) (q (w 0xcc05783750436 0xb6c52b4007807a 0x1e5c07a8964810f 0xf405781dd02ba) (w 0xe8206ac0330f7e 0x90c05780d5010e 0x284a043c7bf0152 0xe8430085f905b6))))))))) (q (q (q (q (q (q (q (q (w 0x8840548243026a 0x2bc0438779007a 0x2a44a082c681ab 0x21c3bc80d501db) (w 0x1f342ef8a00810f 0x138416d83ab01ba 0x90c236800314ae 0xf41b8820f0152)) (q (w 0xcc3df865f0ef2 0x21c1af80af0c56 0x1f2c00387cf0c12 0x3742c0403d81da) (w 0xf407587b48153 0x21c1af80070f9e 0xd1c4fe8778800f 0x1c05783430f6a))) (q (q (w 0x161a003c7b70066 0x22942c340338b96 0x14ea043c43d007b 0x1642057c45f0966) (w 0xf8c2f640d58b4a 0x3b6285858081d7 0x3e622f84b1091d 0x4d61a4811f0a79)) (q (w 0x12f20a6c1ef131d 0x1494054422b88be 0x125428b81b28153 0x4ca11ac4190842) (w 0x118444980730582 0x149409282351496 0x17a211ac8d1116a 0xa5c18382398882)))) (q (q (q (w 0xc6c2cf80270492 0xc040e08aaf0632 0x1dfc26f81770c56 0x200c3a582c107b6) (w 0x12320bbc4610c12 0x292c23081770afe 0x22d42d58525000e 0x205c40982350fa6)) (q (w 0x17d400a88d101d6 0x14940548a8f002a 0x22d42d585788153 0xc9c00d829881d7) (w 0x9fc54789370926 0x8ac24a41778a4a 0xc3421241c18926 0x2b7c2c281891152))) (q (q (w 0x4942f28177010a 0x22d42928a8f0bea 0x54075422b802a 0x2d9a054c0a9000e) (w 0x17d45cb80eb8c66 0x2eba11ac0150b02 0x2cec0298a5d0de6 0x195427085dd1016)) (q (w 0x173c2e985ab0b6e 0x182417489e70bd2 0x19fc06e8869087a 0x1d7c4328015046a) (w 0x1c054880d1046 0x1fc211ac83d0153 0x11840c484250a7e 0x5dc13f8adf010a))))) (q (q (q (q (w 0x2a3c2fa87d912be 0x149405480150456 0x3541204085846a 0xf3415e83d704da) (w 0x11840ec858715be 0xc2c2fd845f08c6 0x5de0f9804481ab 0x8d600a83e315a5)) (q (w 0x23a124c4e308e9 0x158a13fc1e903fa 0x14c454e42978986 0xa5e14b85648533) (w 0xa9e1d7842f0789 0x1e62163c98f107d 0x11c3bd42cd96d2 0xc9e1a8800685cf))) (q (q (w 0xcde5c78569011d 0x165a19ec4f51505 0x12621a8c4e50bba 0x198c2f985f10b32) (w 0xdae29986c70532 0xf0e0c183e3067d 0xf0e1e1842d0d51 0x94612882d90a51)) (q (w 0x263a1e2c26f0145 0x5446f43db83f6 0x1e34023886087db 0x106601f847487f7) (w 0x6c00880190771 0x95e12b80068843 0xf0a217c93f000d 0xec5b6443f8a1a)))) (q (q (q (w 0x178201dc25f0b0e 0x195215fc5e9057e 0x3ac01b4473850e 0x2b4c00340378b02) (w 0x127626182328933 0xaea258c901000d 0x18c43c942bb8b7a 0x13ee318847e89bb)) (q (w 0x1dfc18589e90f0d 0x1dec30487950716 0x69c4ab438b805e 0x22b42148777000e) (w 0x86c3c9877f05e2 0x2c3c2a141a784e6 0x1dfc1a183b68a2f 0xdec0a484470a2e))) (q (q (w 0x18c431c84af0f26 0x1e2c0d386750bfe 0x1e342f58607094a 0xbc3bd830b0c16) (w 0x1e542eb85d90b9a 0x2c3c06141a78c12 0x111e3338604876f 0x111c33a83b709b9)) (q (w 0xd042518149093e 0x17ac30381a70b1e 0x1dec185860b0f1a 0x18243ca85d9005e) (w 0x1e4c2c18ae2834f 0x2fcc3bf87a70686 0x1e542e681a7087a 0x1dec18587850c12)))))) (q (q (q (q (q (w 0x96c4f241a7805e 0x684003870b0e9e 0x181c5dc893d0686 0x182c3c686090f2a) (w 0xede3c9802f0ef6 0x1a62223c46d1225 0x111c3c584b7078e 0x1e4c1db821b0efe)) (q (w 0x23fc318863706f6 0x181c0d3867b0cee 0x1e3430487950bd6 0x27a43bf41a78c16) (w 0x18243ca81a706ea 0x231c3758776834f 0x1dfc1a183fe876f 0xe2c136874f076e))) (q (q (w 0x12fc281878b0942 0xc2c303863109f6 0x134c296802f0ef6 0x1e54305878d034e) (w 0x974003438b8c12 0x16ac2da858704bb 0x15721ffc3bd076f 0x1572223c43d09e2)) (q (w 0x1e2c16a877709f2 0x10f41c58793088e 0x1e140d3852d09a6 0x18243ca802f0ef6) (w 0xdea0d3c60b0f1a 0x1604075850b085a 0x111e2e280068717 0x112a11cc2ed0471)))) (q (q (q (w 0x1dfa061c51d0186 0x3743ca82ed8162 0x6f41d1444b84e6 0xe2e225838a893f) (w 0xaac06f864d11a5 0xa7c132834110ae 0x1ac27083dd03ca 0x2c7c1ca81dd0d42)) (q (w 0x18c431e8737148a 0xd8c1af82f10616 0x1e5416a878b148e 0x23a41c587770162) (w 0xbba14fc38b05e2 0xe341c482df06c6 0xe2c0fa87370f02 0x1a155c29f0ef6))) (q (q (w 0x18c456982d59286 0x1ddc29280b10f2a 0xaae14f877b0556 0x5ec1ca82e30089) (w 0x3c433e42df963e 0x1e04155878b0636 0x1dec180838b0e6e 0x138424c429f853e)) (q (w 0x263c0e981768557 0x2b4c45a84e10eee 0x2abc4a180070b8a 0xd0c0bbc77b1566) (w 0x540d387370f02 0x273457942e38716 0x19fc3ca82e302ee 0x1cdc3c08015006e))))) (q (q (q (q (w 0xa7c3bf838b034e 0x1a0413440378f0a 0x159417983de82ef 0x2abc5598a3f0bce) (w 0x1e043bb83dd0b26 0x5456984e10e6e 0x1dfc5a187950532 0x4044cc42698716)) (q (w 0xf7c0538a508533 0x174c5598a3f0aca 0xa6434e82690b9e 0x1e542708a970ef6) (w 0x1cdc3c08b4315a6 0x540d3838b0efe 0xa7c01b878b05aa 0x98454d874e834f))) (q (q (w 0x2794579834311e2 0x540d3877b0616 0x6d20d3c29f0efe 0x1e141de880b087a) (w 0x1d0434886f10b0e 0x2d0c569879509c2 0x92c12380070b8a 0x279400a877b049e)) (q (w 0x1cdc3c081a70486 0xdc3c5829f0efe 0x1df401bc7910716 0x9a61748006834f) (w 0x108a14cc30d1721 0x9a42f1429f87be 0x1a134c5ab0b8a 0x23843a942d58856)))) (q (q (q (w 0xbbe31386d285c7 0xe260ff87210b75 0x92459d86ed007d 0x182409683371516) (w 0x114c298862907ce 0x4b618f8490807f 0x1a124c2ad000d 0x12d428f42ad87da)) (q (w 0xf765498006866f 0x1a17cc2f9000d 0x96c003425f84be 0xade15b800684b7) (w 0x1a157c2af000d 0x171c00343ed8b92 0x1ee03d80068847 0x1a040c081000d))) (q (q (w 0x226c00342b5856a 0xa4614a82908857 0xbea147c295051d 0xa5413142fb852a) (w 0x1f603e800684c7 0x1a225c5bf000d 0xa3400344918b82 0xbde17b8006851b)) (q (w 0x1a144c289000d 0xa2c00342a5854a 0x1de03b80068517 0x1a250c903000d) (w 0x20e400341c7838e 0xc961928006894b 0x1a26ec29515b1 0x67400340098012))))))) (q (q (q (q (q (q (w 0x13ee57f8006833b 0x1a28bc95b000d 0x255c00342b38566 0x10d621a80068a3b) (w 0x1a294ca35000d 0x1e940034531941a 0x159614a898c8a87 0x1a2c0c6c3000d)) (q (w 0xa5400b4005800a 0xeee1dd8006802f 0x1a009c013000d 0x166c00340c7818e) (w 0xcc619880068b07 0x1a115c2950455 0x2db40034235846a 0xce14a80328b0b))) (q (q (w 0x212054c2950151 0x22ac0034085852a 0x1e01d8006852b 0xee02b80830f39) (w 0x26f2041c25b0d01 0x1343a7425b823e 0x165e00c80110b1f 0x20e2508083065d)) (q (w 0x9742ccc4470b0d 0x115407784768b37 0x115614685a881df 0x167a2cbc01b0b2d) (w 0xc0401785f70b3a 0x1e14023883c8b3b 0x1e4c02388668b4b 0x170634084928b7f)))) (q (q (q (w 0x49c08984b10e3d 0xc3c089851c8b8b 0xb5612b82d48b8f 0xff41b882f70745) (w 0xf0a1b8c347064e 0x5821fec50b01d6 0x238c08d809913d2 0x1ddc3cd8345179e)) (q (w 0x26605887b3008e 0x14ac1e189e90ed9 0x11b405887b3099a 0x46c4f486748237) (w 0x184431e8653083a 0x46e00a80b10f66 0x1cec04c84e90f31 0x1ecc08d82730f3e))) (q (q (w 0x9a204cc0150162 0x1334338811b8b9a 0x18c4308846d0a56 0x19fc31e83fd0cfe) (w 0x19fc4678653083a 0x3640ec41618c62 0x544f28af30a06 0x161c12f87228787)) (q (w 0x1eac1de846705aa 0x113c267847d08ea 0xff627087af0c12 0xef43d189d90431) (w 0xc4c391825f0b0e 0x13841fe853f0c0a 0x1e644a18499088e 0x2abc55980150786))))) (q (q (q (q (w 0x18643d787b30c12 0x19820b0c1610f36 0x1e740b080dd002a 0x1b41ef40998132) (w 0x7f422e4161904a 0x196c3d8421983d2 0x24f43d843df8132 0x2bf43cc43fd8132)) (q (w 0x5ca1fec3fd07be 0x2945238add06c6 0x7141a2830b1296 0x2a345748a670f36) (w 0x1ec43cf873b0c4a 0x1ddc1ef87990132 0x1ecc1fe879d008e 0x2c41fe879c8133))) (q (q (w 0xb9412640998132 0x2e45aa41c590fe 0xce4132826d04ea 0xd7c30c830b0c62) (w 0x21fc3cd87b10f66 0x1e7c39d81c5159e 0x2e617280990f52 0x44c093804d1379)) (q (w 0x2e43ce404d823e 0x2c9458f82548173 0x1ea405c8330849b 0x29bc47a40b98132) (w 0xd143bb82a10db6 0x1cec5228add0f36 0x182455743df85e2 0x1e741ef80b887fb)))) (q (q (q (w 0x14c4230833e8173 0x283c1368311137e 0x145c05887b30f36 0x90c04c87a91286) (w 0x1e7405c8799112a 0x29144e5880887bf 0x16ac1788a4708fb 0x41c0648723018e)) (q (w 0x2643d4879f0e76 0x23d22e4c24f048e 0x22722e5c08b00be 0x1e643d183df0b92) (w 0xa821efc79d0172 0x291c5228b87058a 0x18413d889d01d2 0x1e8c3cf873b07be))) (q (q (w 0x1e7405c879905e2 0x172630c879a87bf 0x2e43cc83df1129 0x174e44a879887bf) (w 0x2e43cc83df0496 0x124c13084d68173 0xcfc2d584e10b0e 0x18dc320864315be)) (q (w 0x1ea42ff861d0c72 0x2b94224433f8132 0x2254127824715ba 0x1ea408989f487bf) (w 0xc3430244498132 0xba44e587a289af 0x9742e945dd8b6a 0x15b22e9c5dd0486)))))) (q (q (q (q (q (w 0x2af4013833d0b5a 0x22544438301164a 0x1e7c39d889d0c4a 0x1841de899e8bbf) (w 0xcc41a487770b0e 0x1ea405c85df0f32 0x174c3d185dd0132 0x2bca198c6251162)) (q (w 0x1ecc3cd81a10892 0x2e401786090f32 0x32c50841a18f5e 0xb3c26185f70936) (w 0x1eac53382470466 0x9c20884e101f2 0x221c47d830101ce 0x1cec312889d112a))) (q (q (w 0xcc404c87a90f3e 0xfa43cd44c38342 0x86c19f8b23041e 0xcc405c84c30f32) (w 0x2bf405c41a18342 0xcc64f2879a841f 0xcfe05c844904b2 0x83c19f819f065d)) (q (w 0x2e415487a30eee 0x83e30080990f52 0x83c19fc4c30f31 0x1c8c1308384841f) (w 0x1ea4186830f0892 0x76419843e98132 0xcfc1f4860508c6 0x2643d480b9041e)))) (q (q (q (w 0x6843d9861f0b92 0x1814189879a8343 0x1c8c34080150b92 0x1f7406382b3041f) (w 0x1ea422380150932 0xcc60d087b10132 0x107c107828d09f5 0xb44063833105f2)) (q (w 0x1ea422384990fba 0x1ec400a80b90132 0x23c422440998342 0x2e605c834315e6) (w 0x2620d0c0dd0ad5 0x2e43cd40999286 0xdaa04cc0990f32 0x5420e40b9962a))) (q (q (w 0x39c1148448841f 0x16d44788af30992 0x21f41a1830b07ba 0x21a42e28af28453) (w 0x262146c3430452 0x7bc53e433182ba 0x7345ba80990a16 0x194c10780eb09c2)) (q (w 0x7b4447420f802a 0xfa61158099067f 0x4a107c20f0f29 0x205c023886907d2) (w 0x165415343e98f2a 0x279c4cf84e70bd2 0x211c030898f087a 0x2640ca81ef1102))))) (q (q (q (q (w 0x21a4009822b05d2 0x83c3ca83e901ba 0x234c0e6806a8027 0xef4264839d0646) (w 0x1844c9899f0132 0x1e541f480dd0c7a 0x211c009846d041e 0xd2447088a08027)) (q (w 0x8d404c406b8026 0x205c2a48800832b 0x34a009c01300d6 0x14a2035c0130452) (w 0x205c0238869038a 0x1dcc3ca880100d6 0x264009887d106e 0x15245df881680d7))) (q (q (w 0x1ae400806b0132 0x4c43e893d0519 0x8bc3ca40139002 0x4c40b88010a92) (w 0x1dcc218401380d6 0x1ae00987e9106e 0x111c40b80150341 0x21a42f482e905e2)) (q (w 0x13f427b84110812 0xba4125806e81a7 0x3740d082ad0b56 0x92c0af406f802a) (w 0x1a04512415f85d2 0x542f385cd08aa 0x111c06381f70876 0x186c29a8870841f)))) (q (q (q (w 0x1a040f186050ac2 0xb8417982b3008a 0x31c0fb820f05b6 0x74c037843b0b06) (w 0x5406988370ee6 0x4c3f4815f088e 0x21a2037c06b10fa 0x21f4069806f1376)) (q (w 0x1be00987e900d6 0xb2420584390bcd 0xbd41788a4503c2 0x1bc40b84d1148e) (w 0x20dc3b981d30e0a 0x782037c0130fd2 0x34e0e98a4515ba 0x4c3f488370ee6))) (q (q (w 0x4c4a187e882bf 0x1264095886883c3 0x1fa42c981e10b06 0x1ac43e80150026) (w 0x18bc161859e8257 0x11417085e302fa 0x1dcc1f8802503c6 0x138435380130fd2)) (q (w 0x16ec156849901ba 0x1ac43e80150e4a 0x1dcc0e9812b00a6 0x1bc41b80130fd2) (w 0x9600987e91286 0x2004012815f102d 0x1a6c2628570804b 0x23ec2d9824700a6)))))))) (q (q (q (q (q (q (w 0x18944438895143e 0x111407b8a670602 0x227401788370ee6 0x72035c0130fd2) (w 0x23bc0338553017e 0xb042038495006a 0x159c0cd884d027e 0x39c0b684070582)) (q (w 0xd1c00987e9113a 0x1dcc0bf40678426 0x1be00987e9106e 0x19c4a885470775) (w 0x1e541a3806f10d2 0x1fa404c863d00d6 0x191c24c40678026 0x1ae2368525010a))) (q (q (w 0x25d401082ab036d 0x269c0ae80c50602 0x1fa407d81dd02ae 0x250c1c882b90026) (w 0x4c3f4806b10d2 0x205c033887d0132 0x25d2037c801004a 0xc0427081cd0d16)) (q (w 0x1e5407d806f0006 0x4c3f4806b10d2 0x21ec40b806710fa 0x1be40080250132) (w 0x6f41de87110009 0x111c109800911a6 0x9e412984b88013 0x4ec0b5816f00aa)))) (q (q (q (w 0x95c0ce81f70afa 0x734004824304be 0xd1c062849909c2 0xdc446b88690426) (w 0x1bc4a1881700d6 0x1fa440b806710fa 0x9404c88010026 0x2e1c0dd80448013)) (q (w 0x225456e838d148e 0xbc441b87730192 0x1dc4fb80130fd2 0x26405280930422) (w 0x9ac144824080ab 0x1ae16785f680cf 0x19c051813f1619 0x90c523835f00aa))) (q (q (w 0x15600987e9112a 0x75c0bf823510f9 0x15438f80c9020e 0x225444e824f048e) (w 0x54404c88370ee6 0xe3452381bb03ee 0x15617880130fd2 0x21a42d583cd0411)) (q (w 0x20dc3b9817f110e 0x8d2037c0130fd2 0x152042c2ad155a 0x5fc434811900de) (w 0x20dc3b9808510fa 0x26400987e90706 0x24012880103c2 0x20dc3b983de804b))))) (q (q (q (q (w 0x943ca80130fd2 0x101c04c40098012 0x9621b81668027 0x26202ac0150931) (w 0x85404c406f8232 0x2fe09d8b76810b 0x262062c6110011 0x2c43f54119824a)) (q (w 0x4ae2de85a8824b 0x204a09fc02f0fa1 0x180c256415d8056 0x59e2bd87d882bf) (w 0x10fa0b6c43d1089 0x27bc40a417d831e 0x179c214816c839b 0xc7c121859882db))) (q (q (w 0x7861fd880e83af 0x201a0fbc1631019 0x10b4525420f8b4a 0xb0420142158a16) (w 0x250c3e84229850e 0xa04141841a8457 0x3d407987de84a7 0x9e628c833684d7)) (q (w 0x3e2140c5bf1029 0xa0e07380f30026 0x26a2144c37f0c09 0x27440ba8365006a) (w 0xd920bac11d068e 0x57e0ba821d02be 0x15ac2e185bd0451 0xaae2888098851b)))) (q (q (q (w 0x140a0bec17d0131 0x262159c4610c6a 0x4f45bb42b98a26 0x8ee11d85a8859f) (w 0x135407284891091 0xbd60a3845f09b6 0xd9219bcbc10131 0x9943c3437196de)) (q (w 0xe7647886688723 0x2621ddc25d17a5 0xbbc29c41b38366 0x14aa177c0a51386) (w 0x3041fb840113ee 0x2a4416582fd0526 0x142424740c1856e 0x20a165c4610582))) (q (q (w 0xfa041c48f0336 0x2a404c403f89c6 0x8ca054c0f301f6 0x22119c8870822) (w 0x239c20542fd89a6 0x1c14150868f058a 0x291c5228049143e 0xfac592889f05e2)) (q (w 0x18941808a2e8543 0x155c24e42c5805e 0x2b740bd824c87d3 0xc840c38318849b) (w 0x9543528070830f 0x7a458f8add04fe 0xe445504071871a 0xf7c0d58397129e)))))) (q (q (q (q (q (w 0x6ec1b0808108b6 0x3f4073809903ba 0xc0444e8431071a 0x7a6178840512a2) (w 0xce419d826d14c9 0x244c13fc3450d26 0x1d7c3fb81e90fbe 0x187430086111046)) (q (w 0x219c31b863900b6 0x240fb866b002a 0x20f41c188650162 0xe0c00a81f71772) (w 0x18444f4867283d3 0x7de0f480b10012 0x13841c38b8b0ab9 0x16ac0fb8bb90d7e))) (q (q (w 0xe0c21e82f11396 0x7a405880090c22 0x1fda0fbc83d0c1e 0x1e2c05880090826) (w 0x1fdc185827e8723 0x24523835f0c22 0x2c083427f8162 0x23ec44e85b307d2)) (q (w 0x1844302844f110e 0xe444308abd14ce 0x10c4238824f148a 0x7dc178875f1046) (w 0x1f7c058800903d2 0x126a005c78b04fe 0x33c06585b307d2 0xc6c083888711f6)))) (q (q (q (w 0x11c4127800b05fe 0x9fc3ef8431157a 0x1d7c3c5839110c2 0x291453382f11046) (w 0x227c337400b83ee 0x291c0dd82f100c2 0x9fc55c40cb948a 0x32c3c583910016)) (q (w 0x2e41e81f710ca 0x219c065c27302c5 0x2c400481f70016 0x2c406580088017) (w 0x128c4f488f68197 0xf5c269830b0a06 0x7a40fb87f70016 0x24e2083c0b10012))) (q (q (w 0x2b741ef835f05a6 0x19042d980fd0302 0x1f7c1808431071a 0x32c4338625020e) (w 0xbc400583d709a6 0x1844411875f03ee 0x2e0f480b10012 0x98c46940cb9416)) (q (w 0x58e48287d8820f 0xe04038c5af00e1 0x5cc47484e309de 0x2c7c175838706c2) (w 0x1c412a418182f6 0xd844748b1f02f6 0x2a2a038c2eb070e 0x1bbc03884530832))))) (q (q (q (w 0x17a2038c18105be 0x79403885b70876 0xe1c30a835f0302 0x1f541fc82eb0fa2) (w 0x32c3f380150e86 0x103c4ec40718016 0x2b3421d85410bd2 0x2c427783e705e2)) (q (w 0x5ec56e80ff0e26 0x6063a1800b163e 0x132c01480cd0209 0x114c3178a8b08ea) (w 0x10bc2fa8a4c820b 0x1f5408282550b26 0x2643a180ff0d6e 0x179c2ca85e881ff))) (q (q (w 0x24e2082c55b0702 0x41407f852d0ab2 0x23a41af87d10c2a 0x6041788a45148e) (w 0x5ec58f8add02e6 0x1d0c3ea804707f2 0x2c06587e7002a 0x2c274807180e2)) (w 0x3fe06588330ede 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,990908476992716921),(2,58337681383400570317078572),(3,1139540459909062700),(4,2080894),(5,14227767361),(8,128657491853445),(9,121510329843740),(10,2072827),(11,98967120666669),(12,128657491853459),(13,128657491853475),(14,8191345279406278180960),(16,25691629228868609012604937),(17,14610384314612012646466),(18,9445723876411010850849),(21,9298023770805032714268),(22,382846103521042437),(23,974901),(24,7969822190145161576581),(25,9298212967625759424557),(27,1139545957937119256),(28,314474552489315164001224826886),(29,58035117733961952903299116),(30,107763146031152),(31,4686017983609559490566),(33,954846691939754005),(34,1783450743219552262),(35,5704785945),(36,532487),(38,959366237305086017),(39,7382859821),(40,9335011857087903858753),(41,1783483732595408962),(42,16980344876),(43,8389304349),(45,1053962173800874068),(49,9740205143287027277828),(50,5704687635),(51,6752310067929642459180),(52,10201727113),(53,20273120522526108180050030025536225284),(54,53331213467673),(55,117108257234972),(56,954862083559137332),(57,76473782453571180180054164),(59,86321394720812),(60,1823983139865886726),(61,112709673787436),(62,86321126219820),(63,64987621946024666032447634),(64,112710479093804),(65,8117540287061851013164),(66,88520954478620),(67,882795693428252720),(68,68725181227028),(70,9335178530952086986772),(71,1765436344710070278),(72,140751716917332),(75,9482495748132473831468),(76,1277980),(77,13154680957),(78,314472435725414691432003108870),(79,8389304397),(80,8389402701),(81,11678236816),(84,76467251603519573124653077),(85,309517049934530480011326128134),(86,100067706183826),(87,999917329071677590),(88,1040449),(90,53331213467665),(91,139104731414706),(92,172883050476391154006743837314690073100294),(94,12885942392),(95,65288783485251954930770052),(96,2631788778267408174672153503613708022634520620),(97,9445732885817342918752),(98,2023550),(99,129756667355180),(101,116556621946945),(104,436896998315434013),(105,297273313091362822),(106,1062966624209264821),(107,14966546581),(109,117658147291287),(110,141304224292960),(117,17181941995),(118,140754468692064),(119,50583239368723),(124,990910129816895584),(126,37781736065329679256928262),(127,1135023666410299457),(131,76473228943144432673259565),(133,7969822202790015131801),(140,117110136283164),(141,16980500717),(146,12886392959),(148,129755525849108),(149,1139548160652042410),(150,65289853518010367826083972),(152,90714608631833),(153,864790645264547988),(154,959372835649953836),(155,101167217713285),(156,990908476455591969),(159,12215287927),(162,74356059178275094559613072),(164,968374536876777616),(165,819742003801809042),(166,436899746289000473),(167,544758907139080844767048966292),(169,104465886896151),(170,4612028328286508785670),(174,1135012665723715612),(175,7969952812678310469765),(176,16118633916876609248643564335112781830),(177,6641264766281190899741),(179,810716658913411117),(180,68726725288021),(182,1134967585746845741),(184,74356907723997784650727572),(186,65289853441460719838240901),(187,75566940483365925335228548),(188,69825498177565),(189,6510092319),(190,1053963817161850908),(191,562996687095111686),(193,1135035763589218428),(195,207993875831484544359006781444),(201,69827377668125),(202,139094663725084),(205,990910679572963476),(206,129203690422316),(207,90714608607257),(208,9335178530960543588448),(209,1351733),(210,135255902707751),(211,139104730939416),(216,9076158412372027285549),(217,990879888884989980),(218,1468220762892083268),(219,53332488216599),(220,869295345544495252),(222,106115691372688),(223,14228693133),(224,8117526766915173908577),(225,810707313064575024),(226,4612064357084333187078),(227,435803255473469442647319289900),(228,1769972933713297474),(229,9445602264933326971031),(230,138553297731648),(233,1787965339506810886),(234,16845348956),(235,9334782164709874696229),(236,116010624786578),(237,29016617963673257972563992),(240,963886881375977558),(245,15944596488209),(248,37781367125934157930405894),(255,1751958535203815490),(257,1126035161471164563),(260,15839297589),(261,8006756227183914786969),(262,88521357598816),(263,116561118691400),(266,9335106465118758371392),(268,3578961109566817058849),(269,141304358510688),(271,1824016129241743426),(272,106113677860960),(273,1153060609606656096),(275,436896998315237401),(276,76473192148753621816909920),(277,12215287853),(278,9224480051020600803506),(279,4362313753),(281,309517049897758602799151071260),(282,139098757791788),(284,59378527215633),(285,9224444023324234137767),(286,1126035160867070115),(290,262470491963644308955798323206),(292,792727003912568876),(294,37782843009591737861021702),(296,76170481051454408871673953),(297,222852179097114030789762269188),(298,262470491963644309505084358662),(299,11074297900),(301,959366237305085976),(302,12148056108),(303,11074052140),(307,101167283994652),(308,16980484206),(309,954862078995406869),(312,14647097636781151109126),(313,141304359002208),(315,237703832053155936910962720774),(316,77379370009135226016702560),(320,1135023667216056444),(321,7933059271195852218389),(322,2576133444032019622832671102844934),(323,139103053717600),(324,9224480037825051811972),(325,129204361715756),(326,77380587633857332119806048),(327,95668988559405),(328,128654538793005),(330,1067472970534256684),(331,53332421509152),(332,12148039828),(335,16118613644370525911242670688392314886),(336,562999985562886169),(337,69823350874141),(338,94019318292524),(339,3911115113777477492740),(340,959372835650158745),(341,121510733455388),(342,17181941804),(343,1062946280492531756),(344,123615100264523036400721926),(345,1139531116543664309),(346,1062942981554798636),(347,1062946280089681964),(348,139103053766684),(349,1139541012483932287),(350,129203489095812),(351,7248412719),(352,119311307055200),(354,8389156917),(355,963823652745953312),(357,986405426651365472),(358,7859123712403637174300),(359,65289927187888124550340740),(360,995415928467324956),(362,119859922100268),(363,139104127500408),(364,120407396073604),(367,217709812391942),(369,76169447894174693158060156),(371,810731501515186228),(374,105563317854232),(375,24094833599141940301624823239116439558),(378,609132695950090322927599108243),(379,106114751782956),(380,106114751537196),(381,97318457180205),(382,122609975935072),(387,1338770269389075937576639440928772),(388,9076626847212990832787),(394,75566940577960761782354100),(399,108312768168068),(401,833265447939416089),(402,106114751643692),(403,9445602261634724921388),(408,106113677393948),(411,959372835784400924),(414,68727664812109),(415,35737148039193),(424,572025880072429659),(425,4161093658),(426,14610384323408709820482),(427,9224480020230516654212),(428,6752323566632754872356),(430,1134990127546966036),(434,869295345343078544),(435,8523358255),(436,4685770268035317473286),(437,314472437348885814598844350530),(439,954851092134330461),(440,7121267455306000007288),(441,7121271975399778410649),(445,1053962173263577112),(447,108314177724548),(450,64381904567529103248302202),(452,37480722275692616723480620),(453,139098422247448),(457,77682560577619534917451926),(458,14610258191279169191942),(460,141302077005920),(462,828761849185116280),(470,89070240825411),(473,116558433640501),(475,107764287250541),(476,109412279795844),(477,824258247879983148),(480,66498890031626628634001540),(481,139101174423733),(482,100616522416272),(484,9224480043873708187826),(487,116561924366468),(489,21878079559),(490,21878194247),(491,1753287),(492,828762399142469780),(493,436899746289295385),(494,101167217917996),(495,297273313091330054),(497,139103053258848),(502,139104127393836),(503,15089873537195483340806),(504,53332488200209),(505,869295344202227862),(510,8523817007),(511,99514191814725),(518,17614238565688349234385713802290339846),(522,53330676391965),(525,262470491963644302907209203716),(526,140754468946125),(528,128657491853511),(529,15906480172),(530,8117526748223207784580),(531,954869236022583380),(533,8707917141872414392364),(536,562986240862035974),(537,9298212976966775767068),(538,579422437275589595829300772908),(545,995363695423553564),(547,16980484140),(549,15906725932),(550,32039854976030799701458950),(554,9224444023324233981996),(555,55616491349509745386061956),(556,8634067138275155001492),(557,121509793472608),(558,207187025617731600),(564,9224371956933029175443),(565,981902380739747986),(567,3020103685),(568,3542067622518708207640),(569,1139548160517644384),(574,267417113780210589109573582854),(575,1126035161202729107),(579,15905841277),(584,139104127639596),(588,139104999931948),(591,9445602261634725052560),(592,99516742271020),(594,1153060607592693804),(595,999917878962077846),(598,972894631594500229),(600,101167217795116),(602,119311441272928),(603,121510330736736),(604,119311374647393),(606,119311374155873),(607,137453383622834),(611,1139548158973976672),(616,6510092317),(618,135254897287346),(619,1126035160867184803),(620,14966546578),(622,12885303341),(628,3579051192556225732614),(630,8389353501),(641,137453047832757),(642,3221512200),(643,140202699612256),(644,121510733455456),(645,139103053766752),(646,121510732996704),(650,140202699120736),(651,117111747010604),(653,29140078272537),(654,99517748903980),(655,9445732885817342558304),(661,8154442781860312612961),(663,2150175607069896720337866078683142),(664,8670771446647633502252),(668,2576128491667288936085706539925510),(669,999917878962176150),(670,101167217672236),(671,137453047832739),(673,130306758828076),(674,1004422578033639521),(675,141304291885153),(679,9076667383459068944559),(680,1153060609606721632),(682,959367338092019865),(690,7083878522265195094041),(691,64382421166437909583265888),(692,53332622934033),(693,9445872513899808071776),(694,166077403320514067845426341063090956713988),(695,2474716442137467436034918300303364),(697,129756600500365),(698,562986241667342342),(699,65289853518030711140278425),(700,59380138057773),(701,68725986893869),(704,1067472971339661356),(706,1139507473754980396),(711,729666712316706881),(715,1053962173263577153),(717,139101375733804),(718,549497983914647578),(736,8117526766915844997252),(739,117110136266796),(741,161633108623377),(746,1648386740300103726),(749,139654017663150),(759,1139548709199716500),(766,3557138470),(774,572010484829167686),(784,990910129816936596),(785,139103992840261),(803,16980598910),(804,60479649685551),(805,1472735358306844738),(811,26390695157765),(814,1139527813981954144),(818,46733808001044),(822,89070240825351),(827,1153061708313116862),(828,8389361709),(832,117112149655684),(833,75566940523918666772398258),(834,119688342146295257429573638),(836,106115691372561),(838,954868684319883317),(840,14499438098204019703812),(841,100617461899397),(842,14647012050793696116740),(844,990910129817288800),(845,15089733908562725355524),(846,21103887997606946652363135228766781446),(848,3252489),(856,224307486416930),(869,101167352012950),(877,3252519),(882,40135731552281),(889,3252551),(894,40136872591385),(899,138550545711149),(900,99516876472440),(906,1139532766214004890),(920,810737003167514676),(921,864780198695960640),(922,100066430959748),(926,954852191243370580),(928,50583239565331),(937,1134996176338190460),(940,9335106465120168443968),(944,21103887980270949476648556491102617606),(950,140754603040958),(963,855784546461073558),(964,131398149677104),(990,990909029164671124),(1017,16912924795),(1018,1134976933005123634),(1029,572010485164728393),(1040,1130524467246309524),(1042,387348603703902224),(1043,4686004472810408919062),(1061,139105000063069),(1069,66498779198005707406909448),(1087,4362584109),(1088,53331481591837),(1090,40136536784921),(1091,1024108),(1094,50583374045204),(1095,4362444832),(1097,1139531116745236628),(1098,434212),(1100,53330676531225),(1102,434196),(1105,3557179437),(1110,68727664713757),(1111,990910679572750483),(1112,15905824890),(1117,35737349365785),(1118,572010485164728352),(1129,139103993102500),(1136,106115020038291),(1137,101167217713299),(1138,436895897662758932),(1143,990912329042010260),(1144,12349513891),(1145,1139539363417227292),(1146,161631430885384),(1148,68725986992148),(1149,1024092),(1150,74356243564620248546983998),(1155,50583239565332),(1157,128657491853384),(1160,9076667383459068944550),(1162,77682560577619534917410966),(1165,999917328065290387),(1168,68725986664477),(1169,117112149622939),(1170,531476438915391510),(1171,9335178522164786004020),(1172,8523849836),(1174,3136320309993406652420),(1176,100617461899292),(1177,12148170884),(1178,40135194607641),(1179,1139531116543770772),(1182,1024045),(1184,100617461899411),(1185,434221),(1186,135255903486023),(1187,9076545725788607512624),(1190,40133852315668),(1192,8389042221),(1196,6174711875),(1199,1220661),(1202,40134322102292),(1203,108308070047764),(1205,13758660749),(1210,382835108740366361),(1211,15838257189),(1212,5704687645),(1215,1053962173935091798),(1216,135255903879334),(1219,74356833860430607252635710),(1220,35738288889881),(1223,53332488560672),(1228,414377898519330836),(1231,53331213451272),(1232,53331213451289),(1235,382835107532316680),(1237,9297983254902872915992),(1239,139104999932013),(1241,68727664812061),(1242,8389402653),(1243,9261319487176062246965),(1244,8117526774614707314738),(1250,65289263105105319632732293),(1251,8523849820),(1253,59380138057776),(1255,68725651447876),(1257,3557138452),(1260,50583374045252),(1261,140754468692181),(1264,990910679572750469),(1266,106115154485412),(1267,60479649685552),(1271,1810557),(1273,130856313733286),(1276,414377898519330841),(1278,5704687641),(1279,74357756449884256280567958),(1284,53332622778400),(1285,8389402709),(1288,32040186972370535933067268),(1290,68725181423645),(1292,69827377766485),(1299,563017030879158357),(1302,1941629),(1303,67078128689202),(1304,3557007385),(1307,738659064875753492),(1309,436889299586359321),(1310,1787965339506737158),(1313,572022025942671380),(1314,532512),(1315,532542),(1317,1053962173263904832),(1318,1053962173263806516),(1322,540485287302897689),(1323,40135395934233),(1324,436862909092601864),(1325,53327991832593),(1327,69826907463703),(1331,1024107),(1336,436895898602283033),(1337,128657491853494),(1339,74355727132377060191969288),(1341,1139541012483833908),(1344,1677885447),(1350,68727664713805),(1351,16980467932),(1352,12886352031),(1361,6510092313),(1362,135253218680871),(1363,9224425999028509573298),(1365,119311239938145),(1367,8523792431),(1369,69826908004383),(1370,59378997141549),(1372,117659824758903),(1374,434211),(1376,141300130111585),(1378,40134724845593),(1380,188188649182078803550041849860),(1382,53332622876749),(1389,436889299250962440),(1390,532527),(1391,128657491927237),(1394,4362330137),(1396,8389353557),(1398,990910679707459780),(1399,216192575537881109),(1401,106115154485396),(1403,1837537924649664558),(1405,864726316048744473),(1410,40134254993428),(1414,104465886896278),(1418,314470320990737138909272211462),(1421,65289853517990025115377714),(1423,6510092305),(1426,8389402715),(1430,1062971022390223012),(1431,53332018634781),(1432,563003283292266521),(1435,968391031162069145),(1437,53332622934089),(1446,8523849773),(1452,116561924366485),(1453,436889300592893960),(1461,824257699868868660),(1463,100617327509624),(1467,7969822186296669536388),(1469,53331213467716),(1474,74356059205296692592320662),(1475,14647012061240331747334),(1478,12214018057),(1484,990909028023566469),(1486,19948973299755241034530820),(1489,414377900465627161),(1508,53330676391961),(1510,15839297573),(1513,824258248618221716),(1514,436878302859436040),(1517,14832099453),(1524,117110270763161),(1525,436900847075696665),(1529,60479649685569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373542 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d044ac827105bd 0x1c400584e10092 0x1c44a180150932 0xbc04e407181fe) (w 0x18d4329409d8602 0x72c19d40ff81ba 0x4161a1830b1222 0xe2a0b9c2730011)) (q (w 0x606005804700e2 0x72e004835f0ed9 0x796211844b0b2d 0x23ea0f4c5070011) (w 0xb141508a670466 0x7de5518a31008e 0x1240fb883307bd 0x274c1258aee83ef))) (q (q (w 0x291404c81f7046a 0x7de55182f1045e 0x2c0a881e5018d 0x43405f4233808e) (w 0x8d6005880c817f 0x3fa131c34706e5 0x18cc09540ff8a16 0x9c634083c08257)) (q (w 0x19a139c4270469 0x54493406784ae 0xa86305882684ff 0x1ca146c0150519) (w 0x118c21a40738bde 0xb7e0fb856485a7 0x2842003c447000d 0x18b42ce4373876a)))) (q (q (q (w 0x2fe00680be8703 0xe5217ac31305e9 0x58413b417b82f6 0xe4630a800882c3) (w 0x221cac6130011 0x18e400443978c6e 0xf0633f8008876b 0x221bac3750011)) (q (w 0x153400443df8bb2 0xfa62a5800887cf 0x221bec37d0011 0xde4004437786ee) (w 0xfae2eb800886f3 0x2210dc21b0011 0x19dc00443f98a2a 0x100e339800887f7))) (q (q (w 0x22203c6750011 0x19ec00444098ce2 0x102e32c85da8013 0x151a208c6590c75) (w 0x62404c44138cb2 0x6160c280988313 0x26220cc5270131 0x20404c441f8a46)) (q (w 0x45e08b80988103 0x262087c10f0131 0x42404c41118222 0x109e29280988213) (w 0x262109c2130131 0x85c04c42118422 0x4860908098842f 0x262091c1230131))))) (q (q (q (q (w 0x1d404c4115822a 0x1f603e809880eb 0x26203bc0770131 0x81404c4207840e) (w 0x10a62868098840b 0x262216c45b0131 0x6b404c43e387c6 0x6ae0d58098835b)) (q (w 0x2620d7c1af0131 0x63c0c540998352 0x63e0c7852a8317 0x1cca0d4ca2f0ad9) (w 0x292a217c1150212 0x43c39944358572 0xbf41eb44378242 0x10ee1f584090b22))) (q (q (w 0x266221fc5cd07f5 0x10d2206c0fb081a 0x14b420444358832 0x53421344458b9a) (w 0xa452c444989c2 0x166153825500b2 0x1252229c5a1056d 0x23ba22dc06f0026)) (q (w 0x142447744998556 0x127603786208937 0x2b7a251c24b00a9 0x125444984c3951e) (w 0x39c14382c1098b 0x162c29844c9913a 0x1604399819d08aa 0x66c41089e115be)))) (q (q (q (w 0x4c22d8499115e 0x132440a89510862 0x39c401874b0582 0x10c4015419b913a) (w 0x204c401874b102a 0xb2416183528933 0x64402282e113ce 0x201c4c783f103c6)) (q (w 0x227407384c509c2 0x200c3a581d30932 0x267c40344c58336 0x128c1de8187003e) (w 0x1d2c2628427092a 0x227407381511006 0x13160cd849908da 0x7e014801f133d))) (q (q (w 0x111c2c3848500a9 0x131444a82430496 0x6d2014c19b0932 0x201c1de843d13b2) (w 0x15422384e10b0e 0x1bd444a82430496 0x1d2c24c8abd0d36 0x8d407881031006)) (q (w 0x2252081c89d0052 0x5fc40a83e30946 0xa411a81010206 0xa6401874b113a) (w 0xb040378013091d 0x109c00a86548207 0x201c51d802b0337 0x5442541b59026)))))) (q (q (q (q (q (w 0x3ec409802b120e 0xa43bf81b5046a 0x12142798906890b 0x1dfc0da823501f6) (w 0x146c22341b58052 0xa43bf8b31102a 0x92c57d4485836a 0x1214015844709ba)) (q (w 0x6d4014877f1026 0xa416f877e836b 0x221c40a4485900e 0x128e2d58485088e) (w 0x1aa262c0290d19 0xf9421c8a670d62 0xa0c2c3880f077a 0x2274121824f0562))) (q (q (w 0x200c3a58625112a 0x1840178301157a 0x6d425184c5100e 0x2052035c0290efe) (w 0x1214518806b032a 0xa60da80290efe 0x6ba035c6650639 0x9bc14741af80ee)) (q (w 0x1e603c872a836b 0x101a141c10d126d 0x292a147c39106ea 0x133c29d42b18b2e) (w 0x28a210c42107ae 0x10221bbc37906ee 0x4a17ec2fd072a 0x11c00541ed83da)))) (q (q (q (w 0xe562458b588017 0x20e08c80130105 0x76a204c01508e5 0x109c32941db86d2) (w 0x128e0848752890b 0x2ba262c5d10c91 0x2be3c9886f1356 0x29402f885b06c9)) (q (w 0x126402984c5008a 0x20cc3b781d3148a 0x1f9c440843d052e 0x263c279886709c2) (w 0x2bc29a895f108a 0x158c279852d10ce 0x1e4c422843d131e 0x6441a940af8fce))) (q (q (w 0x179c16482c3113a 0x7cc0e9804505c2 0x20cc3b780af03c6 0x2be3f38845087a) (w 0xd1c34988f105c5 0x128a0f1c7070323 0xd920f9c16f0062 0xc4c0b581b30166)) (q (w 0x2ce1f983470212 0xa5e03e81150365 0x7cc1cc80b30ea6 0xfcc1a386cb064e) (w 0xdd410d83a88167 0x3440af886683e7 0xfcc110820b1356 0x1f9c0de81510426))))) (q (q (q (q (w 0xc4418987530616 0x84c00240d186ca 0xea41ef82fa8417 0x228c10542c38806) (w 0x1f9c17f81bd022a 0xc4418987530616 0xbfc18d411586ca 0xc2c3f388670202)) (q (w 0x2bc160420b86ca 0x544068820b02ea 0xc4418987530616 0xe82057c11506ca) (w 0xd1c057821d05f2 0xe5c56f40d186ea 0xe5c11d8590822b 0x2e62105c0c507d6))) (q (q (w 0x262444c81230026 0x8761c18047046a 0x138411dc1231731 0x8d43f386250c86) (w 0xd843a187d503e2 0x7dc3f3821d15ca 0x1f420f8c383008e 0x7c60fb81f116d6)) (q (w 0xc4c188823b00a1 0x2f243e888bb050e 0xe0c023823505d6 0x152028c1f703e2) (w 0x11c11a821d884e 0x8bc1c1805103e2 0x8d40268b9880a3 0xc3c2c78383008e)))) (q (q (q (w 0x7c60288151061a 0x11c11a81fb03d9 0x114c12441ed8706 0x14244da87fe83f7) (w 0xf34119859b0556 0xc3c2c781f10616 0x8d40288151061a 0x223a028c383008e)) (q (w 0x14602881f103da 0x23c2db85af0391 0x5e41fe83f1050a 0x31c0bb819c82f3) (w 0xf34144417784ae 0xe4420141ed8902 0x118452641f186ea 0x85c192849e8467))) (q (q (w 0x41211dc327040e 0x6ca082c3750722 0x582040c41f0102 0xefc2ae81f90a5e) (w 0x5864d0843d131e 0xfca0fcc1e9051d 0xa7c3b0416582ca 0xe0c1af81bd014a)) (q (w 0x7741b787408493 0x8402289a70d2a 0x54452d824f048e 0x2b22010c0fb08da) (w 0x1ac181830509de 0x11607d897513f2 0x1ae28f820d0315 0xeac1d283790649))))))) (q (q (q (q (q (q (w 0xa7e533841a8513 0xb8e06283970875 0x163a175c2f108e1 0xe2c3c942fb8242) (w 0xd4e1eb820a864f 0xd860fb88850fb1 0x1aa1d4c3e30ca5 0x1ae14382c10cba)) (q (w 0x1c521f8c5cd0011 0x124411481e900d6 0x191c0b9856b07da 0x8a61a3823a80d7) (w 0x8ee06283770585 0x8841a383750749 0xfe421f42c38436 0xfb616d83250bc6))) (q (q (w 0xa221f9c1e91499 0xa2610d82210692 0x3141cb83eb0805 0xfe4300828e8837) (w 0xcc41d3443b86ca 0xfb610d83ec874f 0x126c234818b09bd 0x10fe1da850908c2)) (q (w 0x1dc0d780d70365 0x6be20e831481af 0x6ae24989230355 0x114e08084f31331) (w 0xda17dc10f05f5 0x11142f043918722 0x28a222c43d1412 0x2492102c211040a)))) (q (q (q (w 0x124a0dbc1b70a6a 0x84649b87bd154e 0x11a63be81f70fa1 0xe920cbc19706b5) (w 0x48415e435b8782 0x85c1bb42bd821e 0xe921d1c3a30756 0xd6a1d5c377040e)) (q (w 0x191c242435b86ea 0x16a240c3c108e3 0x1bc3ef44858572 0x124627084f10366) (w 0xe8419281d108ad 0x1f40378377035a 0x13c424887df00ee 0xc920e8c21309c2))) (q (q (w 0xe8e1d182f90756 0x1cca1d5c4190909 0x48c3a9404d809a 0xa1c25241238222) (w 0x43409d856688af 0x1e1c0c283c4890b 0x21e406e8456878b 0x7ac521825488af)) (q (w 0x194c15c81ae8923 0xc14078831c835f 0x1f441a4826681e3 0x17417988f4860b) (w 0xdea02ec6d9011e 0x28a047c41f0556 0x81c10b81bd0a9e 0x1b2c03f42078c32))))) (q (q (q (q (w 0xd1c2598143017e 0x14741c2873480ff 0x2fe14c825d0b8e 0xc7c27083b70c7d) (w 0x14743128385084a 0x85e14c825d0b8e 0xdee49e82f38232 0x12421c2c39505a9)) (q (w 0x16cc2d68aaf09da 0x2fc3a380e71252 0x126e30f8609169a 0x39c1f2802512c9) (w 0x138405f83bd0912 0x24f444388fb076e 0x86c3f88b8d0fe6 0x1f441bd89b50936))) (q (q (w 0x2fe1ef8290804b 0x4ca012c0250ff9 0xaa148c25d0232 0x544148402b9792) (w 0x1faa1efc93d06f7 0x943e883df045e 0x17340d2827a804b 0x21140b6806100da)) (q (w 0x1184341416d85d2 0x6961da81e90a12 0x72012c0250ffd 0x6b445784d9029e) (w 0x884160806f0026 0x53e4f7848e803b 0xf7e1da83971499 0x82c171c58d05c5)))) (q (q (q (w 0x1df2244c58715be 0x12cc1674135826a 0x945a68134859f 0xc340d241358fa2) (w 0x86c10b848904b6 0xbcc44389b50b56 0x4d449e80c504ba 0xbca09ac7d1004a)) (q (w 0x1d1c2ba4217936a 0x85c16080830fd6 0x1f4401281350efa 0x2b7c2bf820a804b) (w 0x9649e80248107 0x4d62c3820b15bd 0x1782012c0250ffd 0x2abc02c85cf0b5a))) (q (q (w 0x1f644d0843d1566 0x1d0c2368351067a 0x1f94304861f0ef6 0x109418983c480b3) (w 0x1f403b81bd161a 0xcc40d681b301b6 0x297c0ad40db81f2 0x12440e4819900ba)) (q (w 0x221c27685010b5a 0xd0202ecaaf11f6 0x9b413b812f0d12 0x25944a68a430622) (w 0x17406d80e7059a 0x1f640308aaf13de 0xe0c3a1861900b2 0x24f43f286090ef6)))))) (q (q (q (q (q (w 0xf7c0bb858680b3 0xaac20f8295149a 0xb340a9894c82b7 0xef40ad81c101ce) (w 0x18644da87d91342 0xed40fc41538ef6 0x31c2e0415b8436 0x7264f788870b56)) (q (w 0x295c0ef85ad0899 0x90c4b2888709da 0x10142c380e7059a 0x2b7c28b81c9052a) (w 0x106c3ec815b149a 0x1dec3a181530436 0x16649e805906ea 0x189420989b30451))) (q (q (w 0x14c4205859082a7 0xc440e4c26d00ce 0x5d41eb873104ae 0x54c1608221090a) (w 0x1fc1a387e70c32 0x14b41f889e683bf 0xe842ae83df05b6 0x1bc10981d10102)) (q (w 0xc92040c43d136a 0xb0411081f30216 0x77c1ba87d90102 0x2061a387e70c32) (w 0x9b419c835f130d 0x12140ba87310622 0x187c0b382c10442 0x1fc55c83470c32)))) (q (q (q (w 0xba40e141758fca 0x5d40b382c28387 0x1f9c01280590102 0x20605887d280b3) (w 0x59e3e98aa30ef5 0x2b7c1f083eb1289 0x9ec2c38265077a 0xbc41b080610486)) (q (w 0x59c0d287d903ca 0x1dec02886190102 0x1d0c23681c50fa6 0x16b412641678fa6) (w 0x1f9c3a189cb0b66 0xfac22a41758fa6 0x22bc4f082d30e62 0x1bc08185ab1042))) (q (q (w 0xb042ba888713de 0x2043ec82f102ea 0x1f4c3f381670e86 0x1f4c0e2802500b2) (w 0x11b43a187e700b2 0xd0c5a683dc80b3 0x24841ee41678616 0xf720bac3430616)) (q (w 0x1641a1830b127a 0x18453b41d1804a 0x77c154879283bf 0xf7430c82e9108a) (w 0x1640e8830b0686 0x18402e41d1804a 0x1824117874b100e 0x13202ec2ed017a))))) (q (q (q (q (w 0x1741bd404d8226 0xc2c2aa893d05da 0xac4211858680bb 0x354302411395be) (w 0x44c22581df872e 0x9741bd89b5034a 0xaa0fcc30b0c32 0x454249402b936a)) (q (w 0x24c0d541158a06 0xf3402080690176 0x28c1fc80088083 0xfac2c8826f0666) (w 0x1044b580750066 0x17fc07c83d7065a 0x69408c8013022a 0x7641e6830b0c32))) (q (q (w 0x4c08a84630d02 0xc2c30c81a50232 0x106185832e8067 0xac2034c1270099) (w 0x140c08a8397096e 0x69402082610d02 0xc2c30c81f90056 0x15d4148404180d2)) (q (w 0x10439b877f038a 0xf6a020c05d08da 0x77c089406989f2 0x1a40d2807583ca) (w 0xc2c30c825d06f6 0x15ec45d803280d3 0x1e4442182f100d2 0x10602e80411026)))) (q (q (q (w 0x1a61da84610a05 0xa6205dc5310225 0x2fc4c040f98232 0x6c56f84b70d32) (w 0x96412080690c32 0x260205fc30b04da 0x2fc1cb83eb097e 0x9b405d86190056)) (q (w 0xae185806904b2 0xac39b81c50efd 0x96413680bb08da 0x3e2015c30b00d2) (w 0xac4098791045e 0xc2c2aa805d0082 0x10605888148057 0xcba02ec11f17a5))) (q (q (w 0xc2c03a40bb8232 0x17612e805d04ba 0xcfc0b680f90065 0x104034805d0f26) (w 0xac2aa8619102a 0x9402c830b03a2 0x299c5c38022804b 0x187c19e8747112a)) (q (w 0x28c14582ae8047 0x61403b8adf064a 0xcc40d681b30312 0x32408880230026) (w 0x26c1e6857f063e 0x14040aa4023804a 0xc1a015c747138e 0xdb41f280f70882)))))))) (q (q (q (q (q (q (q (w 0x2e3444e809d07fa 0x161c1de877d0fe2 0x8c4588747044a 0x8e012861f0056) (w 0x1ff401181a30049 0xae5a680238ffe 0x1e4c019c6e51089 0x8e01280230056)) (q (w 0xd542b7801f1479 0x7e19e8a67157a 0xbc1a887470c3e 0x72015c0250fe2) (w 0x9401587470862 0x572011c7ff0046 0x1faa015c8151662 0x9401182ed03ee))) (q (q (w 0x176058802880b3 0xd4a011c0250046 0x123c56f857f08be 0x26a034c9ef092a) (w 0x1fc43be89a1077a 0xe8a03ac0250346 0x1d1c218821b069a 0x254418b84690fd6)) (q (w 0x18f403a8023004a 0xec437e881880eb 0x2fe3c0809b875e 0x26843ec407580ea) (w 0x122c25040c98ef6 0x542e38655063e 0x26843f840f7888e 0x111c2c383bd0efa)))) (q (q (q (w 0x3e6223801508e6 0x1540308bd5084d 0x9743be87d10fe2 0x111c00a847301f2) (w 0xef4174808681f3 0x1fc2043c0c90fb2 0x4561258113926a 0x268417483bd0079)) (q (w 0x4663f8803d887a 0x49e3be805901f2 0x90c07c81130ef9 0x1f42089c059024e) (w 0x45607c838b022a 0x2ee028833f0175 0x1faa093c015098d 0x49c07c838b0176))) (q (q (w 0x3e602c8113022a 0x984340804d00e5 0x45409380f904b2 0x13602c8113050e) (w 0x166a02cc0750ffd 0x1ce22380c701ee 0xf0415640758fa2 0x201c224805481ef)) (q (w 0x3e603a81f701ee 0x21e3ec819f010d 0x1114485411381f2 0x10744ed85ab03de) (w 0xf04328847101d6 0xf44034115802a 0x201a05dc0bb022a 0xba405b8a5700a2))))) (q (q (q (q (w 0x90c12c82610d02 0x31408981150176 0x120440340bb81f2 0x274c0fb80f30152) (w 0x2ee3be80f90176 0x54079c1730aa1 0x5405d80f281f3 0x1363f6804d00b2)) (q (w 0xaba02cc37f0411 0x640c285a7064a 0x4440a382f501ca 0x2ee2c383c708be) (w 0x2254533824f0add 0xf4419e8b7b0eaa 0x6c20584c113e6 0x894033826d0a62))) (q (q (w 0xef41e380bb063e 0x2cc430f86190b0e 0x68c0638059097e 0xc7a033c04d004a) (w 0x68c30c85870392 0x53a072c0590177 0xf5c07284630222 0x1340638067097a)) (q (w 0x19e51680251662 0x1a0430285a30865 0x99418981c10b22 0x95c56287530246) (w 0xef41e885870486 0x11b406389a100da 0x396422804d0c32 0x48c25e826d13e5)))) (q (q (q (w 0xf440e0848d0b9a 0x1b423083bd0bc2 0x10cc0c189a1087a 0x3942d584230896) (w 0x11b403388451476 0x1bf2033c04d004a 0x16c42dc8b25054e 0x24a402580010eaa)) (q (w 0x11b403380330072 0x940fb802b004a 0xbc1a8801e8003 0x1e4c3c2861f0e6e) (w 0x36a000c0250002 0x28c4009c01312be 0x7dc000804d0052 0x2d34019402b804a))) (q (q (w 0x4a015c0250056 0x254417687370862 0x134000802b0f26 0xc4c05b4001804a) (w 0x186434087310027 0xae22380c700e6 0x95c29882330a7d 0xac28b831104da)) (q (w 0x242a015c073002a 0x7b451d858702ee 0x542878521084e 0xac30c8055088e) (w 0xce00a844708e6 0x3241de8bcd1269 0x186401b83c30fb2 0x5406a85028073)))))) (q (q (q (q (q (w 0x12c5e487d28097 0x186401b80330072 0x2acc1424067809a 0x29ec17484c1155e) (w 0x3562d586090e86 0x35418582b30459 0x5403385c30b7a 0x430c80370066)) (q (w 0x1443e94067809a 0xac423082b3016e 0x170c2de812700a3 0x186401b80670812) (w 0xcc4a1804d0002 0x1340008619006e 0x66c270814c8067 0x18f4223805508ae))) (q (q (w 0x19c05489d280cf 0x2f41e188430fca 0x401b80330162 0x605f804d0c32) (w 0x9b412b85310035 0x118434085170037 0xe5c1da89b68067 0x186402c80330c0a)) (q (w 0xe5c2194067818e 0x1a0418984930c0a 0x28ec12b87530246 0x21144d083bd0b0e) (w 0x186423680c700ce 0x14fc09181c080cf 0x11841da82d1077a 0x21140c18a3b1342)))) (q (q (q (w 0x16ac211844b110e 0x19e026800100ce 0x2a60128adf0411 0x19b421883ed074d) (w 0x108c2a180110306 0x2b7c16a80a90b56 0x19c0ad821b0836 0x94000804d06ea)) (q (w 0x19e01281f70052 0x19e03389430049 0xed44af808f08b1 0xcc3028431072e) (w 0x13430c80c700b2 0x9451687370002 0x1e4c4a880670f26 0x19e05f802500ce))) (q (q (w 0xba42e689e70fb1 0x541e183c103e2 0x2f34442408f8056 0x1f6406487d3077a) (w 0x19c1c8808f0096 0x142054c04d0002 0x23c05485c30b7a 0x403383910c32)) (q (w 0x16f41164051809a 0x14407c408f8b86 0x2faa028c00100ce 0x540cd864f09c2) (w 0x2a42d5804e8153 0x100c20385cd0a5a 0x18641ba83c101ee 0x40338391002a))))) (q (q (q (q (w 0x542a8404f809a 0x13c0fb80290782 0xe4402881f70052 0x6026800100ce) (w 0xeb2011c7ed0045 0x6e412c89b3090a 0x47c19b86930c3e 0xd1c01287d51066)) (q (w 0x121405d404d8002 0x1341a3805902a6 0x403f83d7018e 0x1344a184870046) (w 0x74c342404f8046 0x104c00e40518602 0x18241fe80510452 0x2bc05288330ede))) (q (q (w 0x8c0268001009e 0x76011804d1286 0x7600e804f10f1 0x92026c11f0775) (w 0x2c424c404f8faa 0x4011804d009e 0xa8c0814067803a 0x16ac06380590066)) (q (w 0x7403380291252 0x4011804d009e 0xeb2020c01d0082 0x2f4c121825906b2) (w 0x200c08f869305ca 0x1660008025009e 0xd9c13a821903b5 0xb94451838d0606)))) (q (q (q (w 0x2d343b788330496 0x7402080590052 0x7600081510046 0x6a2011c7ed0049) (w 0x91c53380a10c4a 0xc0444a831b049e 0x960178747164a 0xb2c44a82430911)) (q (w 0xc6c32080e70b56 0xbe18080010c4a 0x1060f485090a3d 0x96012821b005d) (w 0xbe16280ab01f9 0x1d1c58f8a670142 0x7401283010932 0xb2c03440258046))) (q (q (w 0xb04180831b01ce 0x8c00e8001004a 0x2fa402740238ffe 0x12012c0230002) (w 0x40b289b500de 0x180c019405986ea 0x57c18086251636 0x74012800100b2)) (q (w 0x7400080d10046 0x250c01240598046 0x41618059004b 0xba02cc023003a) (w 0x12453380a10602 0x1340278029163e 0xbe02c80230002 0x18c1c085d517e5))))))) (q (q (q (q (q (q (w 0x1cb447a80cd019e 0x1a8436d8b87004e 0x2b740bd889507de 0xbc444e838d03fa) (w 0x544017876f1066 0x13c02c801d0052 0x760118001009a 0x40c1e6837f0065)) (q (w 0xbe00082c108b6 0x22741c6819911f5 0x20cc069403385e2 0x13c01480330ede) (w 0x4026801d005e 0x7601280590046 0x1443f8805f16b5 0x90c2c383bd07fa))) (q (q (w 0x6843f68747112a 0x4fc223819b002a 0x1ff403a807301ee 0x2b041564023803a) (w 0x542398023003a 0xa2012c01d088e 0x8743e8802f89a2 0x8c012806b00e6)) (q (w 0x8e00e821d0002 0x5dc4bf880b1215 0x143c29081ed0b0e 0x1fc02a81a109c2) (w 0x186400a800101ee 0x9600e84470046 0x9401482a30439 0xce011801d0056)))) (q (q (q (w 0x401984d100d5 0xac0128029043a 0xf62011c01d0046 0x8ac08f82a90692) (w 0x1942012c0230002 0x5456089db0576 0x62a015c025003a 0xda2019c4a90282)) (q (w 0x20401487470fda 0xac00084610206 0xaec239404d804a 0x9400a804d009f) (w 0x9c2026c01d0056 0x2784026811f0532 0x401582870582 0xcc38a402b803a))) (q (q (w 0x143c1f4849d115e 0x2bb2019c45f0966 0x434167404d8986 0x82c11f834b0772) (w 0xc542de83eb0b52 0x12fc012804d0a42 0x12cc22f84ad002a 0x7401580c50066)) (q (w 0x135c09640338002 0x12b4019811f08fe 0x5400084b308be 0xce01580c5003a) (w 0x1642026c11d1731 0xa0c16c823d0236 0x2dc02686550afe 0x5400084610a1e))))) (q (q (q (q (w 0x7401983d7018a 0xc6c13f40518056 0xbfc041849301ce 0xcc1eb80c5016e) (w 0x166028802b003a 0x195454785c30459 0x1643018063802a 0x144015801d018a)) (q (w 0x19e2de820a80b3 0x14402c8521062a 0x31400e801507ae 0xb62028c0330056) (w 0x80c05b84d71732 0x47c00a84610a1e 0x170c09a40598002 0x124c108846303b2))) (q (q (w 0x16456f811f002a 0x1660008067018a 0x16421384150eb1 0xcc02883d700ce) (w 0xac0128023003a 0x83421f8084804b 0x5cc146804103d2 0x401580250582)) (q (w 0x13416c4025803a 0x143c29f80b70626 0x186400a800108c2 0x18c56f87bc8057) (w 0x540474033951e 0x14615087e08083 0x9430c802b00c5 0xc7c4dc4059803a)))) (q (q (q (w 0xc44189804d0e62 0x402c82ff0c06 0x2254028404d804a 0x120c1218b77025e) (w 0x1040af844f165a 0x186402683c9016e 0xd1c00e80150056 0x146000802500fe)) (q (w 0x1f6202cc8a30e61 0x90c18c87e11016 0xc4c02c801111a6 0x1fc02882ff0622) (w 0x148427080230002 0xac30c804d03da 0x146012801d002a 0x1a63e98bf30fb1))) (q (q (w 0x134028802f084d 0x58c3e9402f803a 0x13842138051005e 0x8ea017c01d009a) (w 0xa3c2a281cf0126 0x41a3807f0782 0x740158023002a 0xfbc2d78af6809b)) (q (w 0x291c52282c9156a 0x1d0c3ec8069087a 0x1bc01940518fa6 0x7d430c802b0002) (w 0x14401482e5071a 0x8c017804d003a 0x15dc25f4033804a 0x459b84b308be)))))) (q (q (q (q (q (w 0x164411b81b480a3 0x8b459683eb0b52 0x186401180b70082 0x7429080150056) (w 0x16a40da859080d3 0x16400885bd07d6 0x1a417f83110626 0xbc01983d70a42)) (q (w 0x14401586190046 0x8e00e8015004a 0x186418580410095 0x5ca017c01d0056) (w 0x8c14680dd009e 0x4012802b005e 0x1952011c01d002a 0x54012802b05ae))) (q (q (w 0x1572017c023003a 0x21b4299802f09c2 0x210c00a8051087a 0xce011801d004a) (w 0x204c2688443005d 0x11b431e8033009a 0xbe0118025003a 0xa340d080bd02e5)) (q (w 0x9401582d7005e 0x400e80150046 0x3c17b82928003 0x6fc1e782b7056a) (w 0x42c3840107ea 0x450c87f6801f 0x5040b5401d8ffe 0x9600087f68047)))) (q (q (q (w 0xefc15f84c50711 0x1b44d08b05104a 0x125c3f8843d0dca 0xae07d8a5b0fda) (w 0xfc015808d0ff1 0x1d1c3be87d101f6 0x7401280150c7a 0xe7c01183248057)) (q (w 0xe542c280350736 0x161c0df8417079e 0x5432886550002 0xbe152812a8047) (w 0x12bc07085890132 0x6c40114033816e 0x10f430b8587077a 0x119c09e8032806b))) (q (q (w 0x2c52019c617033a 0x179c4a3805f081e 0xba4132827d0bd2 0x14dc07380330bfa) (w 0x2cec4cc8a730a5a 0x195427082b90832 0xd412184530426 0x5430b87f1087a)) (q (w 0xce3a387ed007e 0x202c0db85690171 0x14cc566865509c2 0x1f4401f80330ff2) (w 0x5401587470fda 0xae304801d004a 0xce22380870ef5 0xd622385ab0385))))) (q (q (q (q (w 0xd601a8943088d 0xdac1e985cf0c95 0x7401a802a8097 0xe5404b85848057) (w 0x9742cd8573082e 0x5432a86510002 0x2b408c4035888e 0xf2026c61708fe)) (q (w 0x99c566804b0646 0x1fe411385330c1a 0x1fb43be803f009a 0x5430487f70e8e) (w 0xac01a8001062e 0xd2409b401d803a 0x23844788735006b 0x494015801d0692))) (q (q (w 0x208c312801e803b 0x23ec27280010ebe 0x282c3ff401f907a 0x12e00087f70057) (w 0xf0400a80eb035d 0x13e1258452809b 0x1fdc3e88b2f0099 0x7406280010096)) (q (w 0xf2c20d80108097 0x3c18f839b071e 0x16ac1db8573056e 0x5a4007c25d0002) (w 0x14f428e8299061e 0x15ec12e8a3701ce 0x43fb87ff0fe2 0x242a026c04b003a)))) (q (q (q (w 0xb1a028c2b90af2 0x108425581ef044e 0xd40a581a71556 0x135c20382d906f2) (w 0x63c10184cf099a 0x10742d584e100a2 0x244328865301d6 0x13400a80f70782)) (q (w 0x7406280010096 0x1c401487d2806b 0x25dc472404b8002 0x12e01a804a809b) (w 0xd4000802b0469 0x128400680c08057 0x105c1ca83cf056a 0x9742cd80550ae6))) (q (q (w 0x1e2028c001088e 0xd8c56e85d5163e 0x2fcc4e585af10fe 0x1d1c3f582e50fe2) (w 0x12c01a801d00a2 0x1dac0bf401d8056 0x21e40008865105e 0xf3c083402b8fca)) (q (w 0x185c23280b6806b 0x166267818e8097 0x1f4a00ec01d0ff9 0x5fc3ff405f85ce) (w 0x1f4401287470fda 0xc941bb83a6804b 0xcc410d83f901ae 0x1ae084873080d3))))))))) (q (q (q (q (q (q (q (w 0xcc410d80690a3d 0x1be4f7817c80db 0x1ce00080570fbd 0x1d7c21840758fce) (w 0x450a80799046 0x4cc478843680ff 0x2f6c0014081869e 0xc14043c0010107)) (q (w 0x7409283170662 0x15c3fb408d804a 0x8d2046c08d0002 0x24e000808f80ae) (w 0x1472046c08d0ffd 0x18fa04bc30f021e 0x3c00184e10c4a 0x86c1d183310002))) (q (q (w 0x10b41c2400f812e 0x3c25080030852 0x3e49e80010662 0x410d80570121) (w 0xbec040400f801e 0xd3c12e84b10266 0x94046800f127a 0xffc4e74081803a)) (q (w 0x8d427f86450143 0x23400780810002 0x19e2007c025003a 0x24f4144408189fe) (w 0x4454881fa814b 0x264214842d031a 0x24cc042807d052e 0x45c12e80970a3a)))) (q (q (q (w 0x23400780a5127a 0x2940498025003a 0x74012808d001e 0x374156400f8ffe) (w 0x37400a83a8804b 0x21600a822280fb 0xd7c203841b07e5 0x23606287d3148e)) (q (w 0x3fc04280eb14e5 0x74007812501ba 0x5cc17180668127 0x29cc0b980ec80cf) (w 0x24c0b9808500ce 0x3e3fe801d001e 0xa7a00ec9430fc9 0x9c12380e909ea))) (q (q (w 0xc0418c831b138e 0x1d7c43387df0f16 0x9e4338b251046 0x2acc18e83fd0041) (w 0x1f9c3c980fb0602 0x8650c876f1066 0x18240108001004d 0x404187e68043)) (q (w 0xdbc5d140278662 0x2c140ac8067925a 0x1844ba824f048e 0xc9c42280fb0602) (w 0xcc4013808710ce 0xbb2013c0210002 0x9c11a87d313fa 0x1f7a013c0010162))))) (q (q (q (q (w 0x20e0c9800100f2 0x20c3f38a31064d 0xa010c0270042 0xcc40008a4d085a) (w 0x5841708ada804f 0x79c3128a270b5a 0x1d0c3ea8383131e 0x43ef84f100c2)) (q (w 0x86c20d80268107 0x1dec3ec808302b6 0x400f402786ea 0xd0200fca0b004e) (w 0x52430085ff13fe 0x1a425d828f07f6 0xe9c17b82f900da 0x3c1ba86190002))) (q (q (w 0x106c03789510436 0xdd4013801f0436 0x1ca00fc00f0042 0x19a00fc01f00fe) (w 0xc0418e824f048e 0x2c14433879301f6 0x25940ee806102b2 0x443380fb108a)) (q (w 0x7e00f87930fce 0x4e2010c07102b9 0x2c07d8965039a 0x5fa013c23500be) (w 0x83c1d980270e6e 0x7c11a805f0502 0x39c002401f8002 0x27418d835f000b)))) (q (q (q (w 0x104c2bd8228804f 0x1f643f3801f001e 0xc4035816e80bf 0x19e0a184b50d96) (w 0xc443988399052d 0xc941b281450216 0xd1c30c82f705f2 0x6f2034c2290426)) (q (w 0x1a41d0835f05de 0x2a343a187d507fa 0x187c00087df0c12 0xd1c10980670fc2) (w 0x3c3f3805f127a 0x104c114405f803e 0x17c00f800f1286 0x1d7c180802680cf))) (q (q (w 0x19b40bf40279046 0x51417f83110fea 0xa5c17b82f906ca 0x401389ef038e) (w 0x84c1a383830c32 0x23f2013c9510c12 0x18ac1eb835f066a 0x2cc17c81430742)) (q (w 0x19c01380af03c6 0xd1c30c860900be 0x9e00f8213001e 0x12e41f3858b0011) (w 0xd94131810b0c02 0x41d082f9064a 0xdd410983470c32 0x282c3f3405f801e)))))) (q (q (q (q (q (w 0x78a033c0010fbe 0x9c033805f12a2 0xe9202fc01f001e 0x9c1ba805f0436) (w 0x3c00f83470426 0x1f7c0c987e6804f 0x22b403c405f8002 0x19e02f861f0002)) (q (w 0x17c033897910cd 0xc9202fc0270002 0x8840f982f90876 0x1e408088f90436) (w 0x1d44a883470002 0x34402782c280cf 0x17c03a806710ce 0x7c000800f004e))) (q (q (w 0x1b742e58200804f 0x6ec0ff821f0d92 0x29145338ae9013e 0x5443ec804f870e) (w 0x406582f10faa 0x411a87e70fa6 0x124162817e80bf 0x22c05388f48093)) (q (w 0x1a4436686d90402 0x291c03281bb170e 0xbac1c6824f048e 0x1243b7883305e2) (w 0x54402f80210052 0x7c0008027046a 0x8d402b87e6803f 0x8d400f89790002)))) (q (q (q (w 0xd5a00fc001004e 0x48415e82d90822 0xd0c19588f1021e 0x4ca010c30b0c32) (w 0x411a825d0076 0x841408027927a 0x7c00780010162 0x86007801f1262)) (q (w 0x43c10d82510005 0x2bcc08288f104c2 0x41a1820713ca 0x13c405081688007) (w 0xc0008281046a 0xa6007801f0042 0x11c1788781009d 0xa04014820f004e))) (q (q (w 0x3c0008003046a 0x7c4988021003e 0xba453b4003801e 0x59c3c9884500c2) (w 0xc2c30c834307ba 0x8d40c982808043 0x242010c0010042 0xf740ba821b0102)) (q (w 0x8418580010686 0x7c0018001011e 0xd7419d4027801e 0x1e4c1a1837501ea) (w 0x8401388670502 0x7c18586190002 0x9ca010c003001e 0xa60c980278002))))) (q (q (q (q (w 0x9b409d81d506ad 0xa41ba8911170a 0x1864013819109fe 0x8d2013c6930616) (w 0x2f4c07380010112 0x8d427f867904ba 0x1d4a013c001004e 0x1a4c1a2894111e2)) (q (w 0x7c0018021004e 0x97c3114003801e 0x20f439e805b1342 0x1cc40eb89f8803f) (w 0x32407d847a8043 0x97c00888d3077a 0xba008c01f0042 0xe4c48a80990b16))) (q (q (w 0x234c06f80e301b2 0xc4c00c83cf016e 0xab430c8001001a 0x3602a84190572) (w 0x3400883110035 0x15427082b90832 0x1f430c80370002 0x1f7c372883c8023)) (q (w 0xc0c16e8b9c8033 0x1144ba8a57158a 0x3ec1258a8101e2 0x7e01980388037) (w 0x26c00f846f0035 0x1f430c80370032 0xc00780110002 0x180c2c683928023)))) (q (q (q (w 0x14b4163853b094e 0x55c097855f117a 0x1540f78aab09c2 0xdc07b8025055a) (w 0xc00780010c32 0x9ec282845c8037 0xba40308b0507fa 0x9ac28d81eb0fb2)) (q (w 0x13cc00c401f8002 0x28c4526401997d6 0x14b400c815b010a 0xdd41e0841b051e) (w 0x44135801b003e 0xc01b8001002a 0x1032008c00f0c32 0x138421a83bf0b26))) (q (q (w 0x111c0ca86551342 0x8d43a58803002a 0x410782df0002 0x3c30c8003006e) (w 0xdc00887d31462 0xc00786190302 0x195c0c340118002 0x1f7c12582e90642)) (q (w 0x660a888230ebe 0x202c0ce80230fc1 0x138422387d9149a 0x8c430401b80aa) (w 0x20f41d5880b033a 0x1384223807d0002 0x2d644e2401f80aa 0x8c2c384b9079e))))))) (q (q (q (q (q (q (w 0x111c00783470002 0x92400289988043 0x19b45578ab30d3a 0x84121825704be) (w 0x106400d801f12b2 0x15400684e10572 0x182403e838302a2 0xc1a3821306b6)) (q (w 0xf52002c00f0022 0x138405a86f31016 0x16dc4d7825500a6 0x2acc2f385e90b9e) (w 0xba401f843d155e 0x543ea87430fb2 0x1400c89430c12 0x403e821306b6))) (q (q (w 0xc0078011068e 0x13cc01f8178800b 0x246c2c683088033 0x1b2c12f852d0e62) (w 0x1f840a180230aba 0x18643ec843d1016 0x3dc2238025068e 0x8a00dc05509c2)) (q (w 0xc0443083190486 0x111c000883d1016 0x154270802501ee 0x11ec1de8128803f) (w 0x138400d801f0202 0x7c200dc44700aa 0xba400c83c10f12 0x1f7c3ea87430fb2)))) (q (q (q (w 0x249200cc943002a 0x2c543f0853914be 0x9a411c82790b9e 0x13ac32785ab14f6) (w 0x1f5400a84e109fa 0xd200fcaaf0e86 0x50c25a86cb0062 0x91414e40258002)) (q (w 0x13042e7843904a6 0x16ac53d82690bd2 0x9e17487430faa 0xdcc11881970535) (w 0x11ac05b82ff0bee 0xef42c38243002e 0x1f84228888d08ea 0x142c5268593004a))) (q (q (w 0x7c07780270c9e 0x1864304862b005a 0xba43a18085002a 0x5e00087df0fb2) (w 0x7c41f5815b1499 0x8841a38015002e 0x6c00c80dd010a 0x1400d89430002)) (q (w 0x1600780110006 0x2640c680e30025 0x241be80a300ee 0x201c21e855d0a5a) (w 0x1154145842f040a 0x10d415c83eb0b52 0x194432a8ac109c2 0x5430c819500e2))))) (q (q (q (q (w 0x4002800f0022 0x2932004c003088e 0x193c2858a470396 0x1c40588173010a) (w 0x111c00080150fa6 0x40402684528027 0xab200bc001046a 0x4c00b805d02e6)) (q (w 0x1400184470012 0x16ac23e887e8013 0xf8c05881730c9e 0x1f4c3ec807105ca) (w 0xc4a180150e86 0x1400881510002 0x21404640098012 0x1f4c03880b102e6))) (q (q (w 0x244bc80150002 0xc0008005046a 0x5c409d81d8800b 0x4c401e400997a6) (w 0x2a92008c05109ba 0x12c134827b07ae 0x654031865509ba 0x83c030801107c6)) (q (w 0xc2c30c8931006e 0x4600083c3002a 0x4e11a8a71006d 0x5e19488e303b1) (w 0x240ec847f0971 0x113c008801317a6 0x141e180150a06 0x400786190006)))) (q (q (q (w 0x2407384768013 0x54281844f09e6 0x4400083c3046a 0x260078003000a) (w 0x90c58a82690b0d 0x7ac23b893509d6 0xef41df859b160a 0x30a009c0f508f2)) (q (w 0x10402584d50976 0x5cc042830b0c9e 0x2c401874b0026 0x4430c8037041e) (w 0x8d400a8503089e 0x14000800f0786 0x78200cc0090006 0x85444683eb05fa))) (q (q (w 0x4c0b9801909c2 0x2c07a88030e96 0x8d430c8037041e 0x54281844f0786) (w 0xc00480010022 0x5a004c00f000a 0xc2c2818009068a 0x3c0018015000a)) (q (w 0x234a002c02b0007 0x3c006819d12ce 0x23cc000886509c2 0x10c002800300aa) (w 0x295400080030fca 0xc00088650f22 0x340ce80208013 0x3c10988f30832)))))) (q (q (q (w 0x42a005c0550006 0xe7c19280230972 0x111c000800704be 0x1e0078347055a) (w 0x1641fb807b0855 0xdc405b809505f2 0x24005800716de 0x3c30c800100aa)) (q (w 0x1e00284470006 0x2194417876b09d1 0x1f9400388130002 0x25e40ca40078006) (w 0xc3f28865000e 0x72002c0050002 0x1c22002c0050006 0x1e4f28af3021e))) (q (q (w 0xd0c003808107b9 0x14185800110ca 0x1e0018879001e 0x11c3c883450739) (w 0x219400380099026 0x1418580010006 0xf0c0044007801e 0x2194002830b000e)) (w 0x800f0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h29 h30 h44 h56 h58 h64 h84 h93 h94 h100 h116 h120 h122 h124 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4049 u27 27),(R u1 Z3 1),(R u1 Z3 1)⟩,Z780,(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨Z293,(R u29 Z1028 29),Z2148,Z3300⟩,⟨Z459,(R u57 (R u29 Z1242 29) 57),Z2349,Z3670⟩,⟨(R u29 Z618 29),(R Z1605 u93 93),(R u116 (R u114 Z2580 114) 116),Z3946⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,Z803,(R u101 Z1941 101),(R u57 Z3110 57)⟩,⟨(R u71 Z332 71),(R (R Z1100 u30 30) u150 150),Z2209,Z3353⟩,⟨Z483,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2372,Z3810⟩,⟨Z687,(R Z1653 u94 94),(R u101 Z2736 101),Z3967⟩⟩,⟨⟨⟨Z87,(R Z4107 u100 100),Z87,Z87⟩,(R Z859 u113 113),(R u56 Z2030 56),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R u7 Z1143 7),Z2276,Z3443⟩,⟨Z526,Z1393,Z2408,Z3902⟩,⟨(R u7 Z720 7),Z1727,Z2788,Z4006⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4132,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u114 Z910 114),(R u121 Z2096 121),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u65 Z430 65),(R u56 (R u20 Z1189 20) 56),Z2329,Z3521⟩,⟨Z575,(R u29 Z1555 29),(R (R Z2459 u64 64) u176 176),Z3922⟩,⟨Z761,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4068,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z788,(R u37 Z1907 37),(R u57 Z3000 57)⟩,⟨(R u7 Z304 7),Z1050,Z2158,(R (R Z3315 u120 120) u124 124)⟩,⟨Z467,(R u57 (R u29 Z1254 29) 57),Z2356,Z3706⟩,⟨Z632,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u116 (R u115 Z2626 115) 116),Z3950⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z817 1),(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57)⟩,⟨(R u7 Z340 7),Z1118,Z2219,Z3382⟩,⟨Z487,(R (R Z1336 u94 94) u122 122),Z2376,Z3823⟩,⟨(R Z699 u94 94),Z1657,(R Z2748 u113 113),Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z869,(R (R Z2058 u100 100) u120 120),Z3187⟩,⟨Z387,(R u7 Z1149 7),(R u37 Z2291 37),Z3469⟩,⟨Z538,Z1432,Z2418,(R Z3906 u27 27)⟩,⟨(R u71 Z733 71),Z1756,Z2799,Z4010⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4139,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R (R Z943 u27 27) u51 51),(R u121 Z2109 121),Z3240⟩,⟨Z443,(R u56 (R u20 Z1195 20) 56),Z2335,Z3613⟩,⟨Z591,Z1563,Z2468,Z3926⟩,⟨Z768,(R u37 Z1876 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,Z795,(R u37 Z1913 37),(R u121 (R u115 Z3036 115) 121)⟩,⟨(R u71 Z319 71),(R (R Z1073 u69 69) u93 93),(R Z2167 u122 122),Z3319⟩,⟨Z473,(R u121 Z1276 121),Z2362,Z3752⟩,⟨Z653,Z1638,(R u115 (R Z2646 u113 113) 115),(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4098 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z830 1),(R u101 (R u71 Z1997 71) 101),(R u121 Z3132 121)⟩,⟨(R Z360 u136 136),Z1125,Z2250,Z3388⟩,⟨Z494,(R (R Z1340 u94 94) u122 122),Z2385,Z3854⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1672 1) 37),Z2762,Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4118,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z881,(R u57 Z2067 57),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u1 Z401 1),(R u71 Z1167 71),(R u101 Z2310 101),Z3488⟩,⟨Z546,(R (R Z1446 u84 84) u124 124),Z2432,Z3913⟩,⟨(R u71 Z742 71),Z1765,(R u56 Z2810 56),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4146,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z964 u84 84),Z2126,Z3258⟩,⟨Z450,(R u56 (R u20 Z1200 20) 56),Z2341,Z3644⟩,⟨Z596,Z1584,Z2483,Z3936⟩,⟨Z772,(R u101 Z1889 101),(R u57 Z2924 57),(R (R Z4038 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4079 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z799,(R u101 Z1937 101),(R u121 (R u115 Z3040 115) 121)⟩,⟨(R u71 Z327 71),Z1083,(R (R Z2191 u44 44) u171 171),Z3325⟩,⟨Z479,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2368,Z3767⟩,⟨Z665,Z1649,(R u37 Z2712 37),Z3962⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z845 65),(R u56 Z2023 56),(R u121 Z3143 121)⟩,⟨(R u71 Z364 71),Z1129,(R (R Z2270 u100 100) u124 124),Z3422⟩,⟨(R Z519 u27 27),Z1389,Z2394,Z3896⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),Z2773,Z4002⟩⟩,⟨⟨⟨Z156,Z4128,Z156,Z156⟩,(R u114 Z899 114),(R u57 Z2080 57),Z3211⟩,⟨(R u65 Z422 65),(R u71 Z1175 71),(R u101 Z2317 101),Z3500⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R u29 Z1471 29) u30 30) u157 157),Z2444,Z3918⟩,⟨(R u71 Z749 71),Z1819,(R u115 Z2850 115),(R Z4022 u100 100)⟩⟩,⟨⟨⟨Z288,(R Z4165 u124 124),Z288,Z288⟩,(R (R (R (R u20 Z994 20) u28 28) u52 52) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3262⟩,⟨Z455,Z1222,Z2345,Z3663⟩,⟨(R u29 Z602 29),Z1589,Z2487,Z3941⟩,⟨Z776,(R u101 Z1895 101),(R u121 Z2935 121),(R Z4042 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4065,(R u1 Z5 1),(R u1 Z5 1)⟩,Z782,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨(R Z295 u69 69),(R u29 Z1032 29),Z2150,Z3306⟩,⟨Z460,(R u57 Z1244 57),Z2351,Z3689⟩,⟨(R Z621 u5 5),Z1606,(R u116 (R u114 Z2583 114) 116),Z3947⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,Z804,Z1957,(R u57 Z3111 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1102 u30 30) u150 150),Z2211,Z3372⟩,⟨Z484,Z1316,Z2373,Z3811⟩,⟨Z689,(R Z1654 u94 94),(R u101 Z2740 101),(R Z3968 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4111 u100 100) u124 124),Z88,Z88⟩,Z864,(R u56 Z2031 56),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z369 71),(R u7 Z1145 7),(R u37 Z2278 37),Z3445⟩,⟨Z529,Z1421,Z2409,Z3903⟩,⟨(R u7 Z722 7),(R Z1735 u50 50),(R u114 Z2796 114),Z4007⟩⟩,⟨⟨⟨Z163,Z4133,Z163,Z163⟩,(R Z911 u84 84),(R u121 Z2100 121),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u65 Z431 65),(R u56 Z1191 56),Z2330,Z3524⟩,⟨Z576,(R u29 Z1556 29),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3923⟩,⟨Z762,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,Z790,(R u37 Z1908 37),(R u57 Z3002 57)⟩,⟨(R u7 Z305 7),Z1053,Z2161,(R (R Z3316 u120 120) u124 124)⟩,⟨Z469,(R u121 Z1265 121),Z2358,Z3742⟩,⟨(R (R Z646 u69 69) u93 93),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u116 (R u115 Z2627 115) 116),Z3951⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z821 1),(R u37 (R u7 Z1973 7) 37),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u7 Z341 7),Z1121,Z2220,Z3384⟩,⟨Z488,(R (R Z1337 u94 94) u122 122),Z2377,Z3824⟩,⟨Z700,(R Z1658 u94 94),Z2753,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u20 Z875 20),(R (R Z2060 u100 100) u120 120),Z3192⟩,⟨(R u1 Z389 1),(R u71 Z1158 71),(R Z2299 u173 173),Z3470⟩,⟨Z540,(R (R Z1442 u84 84) u124 124),Z2420,Z3909⟩,⟨(R u71 Z736 71),(R u114 Z1757 114),(R Z2803 u120 120),(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z247,Z4140,Z247,Z247⟩,Z954,Z2112,Z3241⟩,⟨Z444,(R u56 Z1197 56),Z2336,Z3632⟩,⟨Z593,(R u29 Z1568 29),Z2473,(R Z3933 u124 124)⟩,⟨Z769,(R u37 Z1882 37),(R u57 Z2919 57),(R Z4035 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,(R u101 Z1932 101),(R u121 Z3037 121)⟩,⟨(R u71 Z320 71),(R (R Z1075 u69 69) u93 93),(R Z2168 u122 122),Z3321⟩,⟨Z476,(R u121 Z1277 121),Z2365,Z3754⟩,⟨Z654,Z1639,Z2700,Z3958⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z833 u145 145),(R u101 (R u71 Z1999 71) 101),(R u121 Z3136 121)⟩,⟨(R u71 Z361 71),(R Z1126 u94 94),Z2253,Z3390⟩,⟨Z497,Z1372,Z2388,Z3866⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1677 1) 37),(R u56 Z2767 56),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z889 u50 50),(R u57 Z2070 57),(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z410 u137 137),(R u71 Z1169 71),(R u101 Z2311 101),Z3491⟩,⟨Z551,(R (R (R u29 Z1468 29) u30 30) u157 157),Z2434,Z3914⟩,⟨(R u71 Z745 71),(R Z1788 u51 51),(R u56 Z2815 56),Z4019⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4150 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u20 Z982 20),Z2135,Z3259⟩,⟨Z452,(R u56 (R u20 Z1201 20) 56),Z2342,Z3645⟩,⟨Z597,Z1585,Z2484,Z3937⟩,⟨Z773,(R u101 Z1890 101),(R u57 Z2925 57),(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4080 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z800,(R u101 Z1938 101),(R u121 Z3041 121)⟩,⟨(R u71 Z328 71),(R (R Z1097 u30 30) u150 150),(R (R Z2193 u44 44) u171 171),Z3327⟩,⟨Z480,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2369,Z3769⟩,⟨(R (R Z675 u30 30) u142 142),Z1650,(R u37 Z2716 37),(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4103 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z849 65),(R u56 Z2025 56),(R Z3155 u93 93)⟩,⟨(R u71 Z365 71),(R u7 Z1132 7),(R (R Z2273 u100 100) u124 124),Z3424⟩,⟨Z522,Z1390,Z2401,Z3897⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),(R Z2778 u50 50),Z4003⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4129,(R u20 Z157 20),(R u20 Z157 20)⟩,Z907,(R u57 Z2083 57),Z3226⟩,⟨(R u65 Z424 65),Z1182,(R u101 Z2320 101),Z3501⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R u29 Z1472 29) u30 30) u157 157),Z2450,Z3919⟩,⟨(R u71 Z751 71),Z1822,(R Z2856 u120 120),Z4023⟩⟩,⟨⟨⟨Z289,(R Z4166 u124 124),Z289,Z289⟩,(R (R (R (R u20 Z995 20) u28 28) u52 52) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3263⟩,⟨Z456,(R (R Z1231 u84 84) u120 120),Z2346,Z3665⟩,⟨(R u29 Z605 29),Z1597,(R u57 Z2506 57),Z3942⟩,⟨Z777,(R u101 Z1896 101),(R u121 Z2937 121),(R Z4043 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4066,(R u1 Z10 1),(R u1 Z10 1)⟩,Z785,Z1905,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨(R Z296 u69 69),(R u29 Z1041 29),Z2154,(R (R Z3311 u120 120) u124 124)⟩,⟨Z461,(R u57 Z1245 57),Z2353,Z3691⟩,⟨Z626,Z1614,(R u114 Z2586 114),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4086,(R u1 Z40 1),(R u1 Z40 1)⟩,Z811,Z1958,(R u57 (R u29 Z3112 29) 57)⟩,⟨Z334,Z1108,Z2217,Z3373⟩,⟨Z485,Z1322,Z2374,Z3813⟩,⟨Z691,(R Z1655 u94 94),(R u101 Z2742 101),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4112 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u20 Z865 20),Z2033,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),(R u7 Z1146 7),(R u37 Z2281 37),Z3446⟩,⟨Z531,Z1423,Z2411,Z3904⟩,⟨(R u7 Z723 7),(R Z1737 u50 50),(R u114 Z2797 114),Z4008⟩⟩,⟨⟨⟨Z178,(R Z4137 u124 124),Z178,Z178⟩,Z917,(R u121 Z2102 121),(R (R Z3236 u64 64) u191 191)⟩,⟨Z436,(R u20 Z1193 20),Z2332,Z3525⟩,⟨Z579,(R u29 Z1557 29),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3924⟩,⟨Z764,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R u56 (R Z2882 u52 52) 56) u184 184),(R Z4031 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,(R u37 Z1910 37),(R u57 Z3011 57)⟩,⟨(R u7 Z315 7),Z1056,(R Z2164 u122 122),Z3317⟩,⟨Z470,(R u121 Z1270 121),Z2359,Z3743⟩,⟨(R (R Z651 u69 69) u93 93),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u116 (R u115 Z2630 115) 116),Z3952⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4090,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u1 Z823 1),(R u37 (R u7 Z1974 7) 37),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u7 Z342 7),(R Z1123 u94 94),Z2221,Z3385⟩,⟨Z490,(R Z1338 u122 122),Z2382,Z3825⟩,⟨(R Z701 u94 94),Z1659,(R u56 Z2755 56),Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u20 Z876 20),(R (R Z2062 u100 100) u120 120),Z3198⟩,⟨(R u1 Z392 1),(R u71 Z1161 71),(R u101 Z2304 101),Z3471⟩,⟨Z541,(R (R Z1444 u84 84) u124 124),Z2427,Z3910⟩,⟨(R u71 Z739 71),(R u114 Z1758 114),Z2806,Z4015⟩⟩,⟨⟨⟨Z264,(R Z4144 u124 124),Z264,Z264⟩,(R u115 Z958 115),Z2117,Z3246⟩,⟨Z446,(R u56 Z1198 56),Z2339,Z3633⟩,⟨Z594,(R u29 Z1569 29),Z2480,(R Z3934 u124 124)⟩,⟨Z770,(R u37 Z1885 37),(R u57 Z2921 57),(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,(R u101 Z1934 101),(R u121 Z3038 121)⟩,⟨(R u71 Z321 71),Z1076,(R Z2169 u122 122),Z3322⟩,⟨Z477,(R Z1282 u93 93),Z2366,Z3756⟩,⟨Z656,Z1641,(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z840 65),(R u101 (R u71 Z2000 71) 101),(R u121 Z3137 121)⟩,⟨(R u71 Z362 71),(R Z1127 u94 94),Z2256,Z3412⟩,⟨Z500,Z1384,Z2389,Z3868⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),(R u56 Z2768 56),Z3999⟩⟩,⟨⟨⟨Z141,(R Z4126 u124 124),Z141,Z141⟩,Z895,(R u57 Z2074 57),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u65 Z415 65),(R u71 Z1171 71),(R u101 Z2313 101),Z3495⟩,⟨Z557,(R (R (R u29 Z1469 29) u30 30) u157 157),Z2435,(R Z3915 u100 100)⟩,⟨(R u71 Z746 71),(R Z1791 u51 51),(R Z2832 u51 51),Z4020⟩⟩,⟨⟨⟨Z284,Z4151,Z284,Z284⟩,(R (R (R (R u20 Z992 20) u28 28) u52 52) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3260⟩,⟨Z453,(R u56 Z1202 56),Z2343,Z3651⟩,⟨Z598,Z1586,Z2485,Z3938⟩,⟨Z774,(R u101 Z1891 101),(R u57 Z2928 57),(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4082,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z801,(R u101 Z1939 101),Z3105⟩,⟨(R u71 Z330 71),(R (R Z1098 u30 30) u150 150),(R (R Z2194 u44 44) u171 171),Z3328⟩,⟨Z481,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2370,Z3773⟩,⟨(R (R Z676 u30 30) u142 142),Z1651,(R u37 Z2719 37),Z3965⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4105 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z851 65),(R u56 Z2028 56),Z3158⟩,⟨(R u71 Z366 71),(R u7 Z1137 7),(R (R Z2274 u100 100) u124 124),Z3427⟩,⟨Z523,Z1391,Z2404,Z3898⟩,⟨(R u7 Z714 7),Z1712,(R u114 Z2784 114),Z4004⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4130,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u114 Z908 114),Z2086,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z427 65),(R u20 Z1183 20),(R u101 Z2322 101),Z3505⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R u29 Z1473 29) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3920⟩,⟨Z758,Z1831,(R u56 Z2862 56),Z4024⟩⟩,⟨⟨⟨Z290,Z4167,Z290,Z290⟩,(R (R (R (R u20 Z996 20) u28 28) u52 52) u148 148),Z2144,Z3293⟩,⟨Z457,(R (R Z1233 u84 84) u120 120),Z2347,Z3666⟩,⟨(R u29 Z609 29),Z1598,(R (R Z2511 u50 50) u51 51),(R Z3943 u27 27)⟩,⟨Z778,(R u101 Z1898 101),(R u121 Z2938 121),(R (R Z4047 u27 27) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4067 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,Z787,(R u37 Z1906 37),Z2999⟩,⟨(R u7 Z303 7),(R Z1046 u5 5),Z2156,(R (R Z3312 u120 120) u124 124)⟩,⟨Z462,(R u57 (R u29 Z1253 29) 57),Z2354,Z3696⟩,⟨Z629,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3949⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4087,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57)⟩,⟨(R u7 Z339 7),Z1114,Z2218,Z3375⟩,⟨Z486,Z1328,Z2375,Z3816⟩,⟨Z696,(R Z1656 u94 94),(R u101 Z2746 101),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4113 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u20 Z866 20),Z2052,Z3186⟩,⟨Z386,(R u7 Z1148 7),(R u37 Z2285 37),Z3449⟩,⟨Z535,Z1426,Z2414,(R Z3905 u27 27)⟩,⟨(R u7 Z725 7),(R u114 Z1755 114),(R u114 Z2798 114),Z4009⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4138,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u20 Z918 20),(R u121 Z2106 121),Z3239⟩,⟨Z440,(R u20 Z1194 20),Z2333,Z3611⟩,⟨Z588,Z1562,Z2467,Z3925⟩,⟨Z765,(R u37 Z1875 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R u65 Z22 65),(R u65 Z22 65)⟩,Z794,(R u37 Z1911 37),(R (R Z3024 u27 27) u51 51)⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R Z1070 u69 69) u93 93),(R Z2166 u122 122),Z3318⟩,⟨Z472,(R u121 Z1271 121),Z2361,Z3746⟩,⟨Z652,Z1637,(R u115 Z2639 115),Z3953⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4097 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z827 1),(R u101 (R u71 Z1988 71) 101),(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u7 Z343 7),(R Z1124 u94 94),Z2222,Z3386⟩,⟨Z493,(R (R Z1339 u94 94) u122 122),Z2383,Z3852⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1666 1) 37),(R u56 Z2757 56),(R Z3977 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4117,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u20 Z878 20),Z2064,(R Z3205 u122 122)⟩,⟨(R u1 Z396 1),(R u71 Z1165 71),(R u101 Z2307 101),Z3475⟩,⟨Z545,(R (R Z1445 u84 84) u124 124),Z2430,Z3912⟩,⟨(R u71 Z740 71),(R Z1760 u100 100),(R u56 Z2808 56),Z4016⟩⟩,⟨⟨⟨Z267,Z4145,Z267,Z267⟩,(R u115 Z961 115),Z2124,Z3253⟩,⟨Z447,(R u20 Z1199 20),Z2340,Z3635⟩,⟨Z595,(R Z1578 u27 27),Z2482,Z3935⟩,⟨Z771,(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57),(R Z4037 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,(R u101 Z1936 101),(R u121 (R u115 Z3039 115) 121)⟩,⟨(R u71 Z322 71),Z1077,Z2170,Z3324⟩,⟨Z478,Z1288,Z2367,Z3757⟩,⟨Z657,Z1642,(R u37 Z2706 37),Z3961⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4101,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z843 65),Z2011,(R u121 Z3142 121)⟩,⟨(R u71 Z363 71),(R Z1128 u94 94),Z2262,Z3417⟩,⟨(R Z514 u27 27),Z1388,Z2392,Z3895⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1692 65) 101),(R u56 Z2769 56),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4127 u124 124),(R u20 Z155 20),(R u20 Z155 20)⟩,(R u114 Z897 114),(R u57 Z2076 57),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u65 Z418 65),(R u71 Z1172 71),(R u101 Z2316 101),Z3496⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R u29 Z1470 29) u30 30) u157 157),Z2439,(R Z3916 u100 100)⟩,⟨(R u71 Z748 71),(R Z1813 u100 100),(R u115 Z2843 115),Z4021⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,(R (R (R u20 Z993 20) u52 52) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3261⟩,⟨Z454,Z1210,Z2344,Z3661⟩,⟨Z599,Z1588,Z2486,Z3939⟩,⟨Z775,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z802,(R u101 Z1940 101),(R u57 Z3106 57)⟩,⟨(R u71 Z331 71),(R Z1099 u150 150),Z2205,Z3351⟩,⟨Z482,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2371,Z3774⟩,⟨Z679,Z1652,(R u101 Z2729 101),Z3966⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4106 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z854 65),Z2029,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),(R u7 Z1139 7),(R (R Z2275 u100 100) u124 124),Z3430⟩,⟨Z525,Z1392,Z2406,Z3901⟩,⟨(R u7 Z716 7),Z1723,(R u114 Z2786 114),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4131,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u114 Z909 114),(R u121 Z2093 121),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z428 65),(R u20 Z1187 20),Z2325,Z3506⟩,⟨Z573,Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3921⟩,⟨Z759,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2863 56),Z4025⟩⟩,⟨⟨Z291,Z1023,Z2147,Z3294⟩,⟨Z458,Z1235,Z2348,Z3668⟩,⟨(R u29 Z615 29),(R Z1603 u93 93),(R u116 (R u114 Z2579 114) 116),Z3945⟩,⟨Z779,(R u101 Z1899 101),(R u121 Z2940 121),(R Z4048 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
