import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2445492 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 10625756950164884619280) (lf 94905178124558541550665770) (lf 69825364418591)) (node (node (lf 11678236816) (lf 3506485) (lf 11678236816) (lf 11678236816)) (lf 8412526037914533249156) (lf 6778560517) (lf 59930162274341)) (node (node (lf 117108257235077) (lf 3408225) (lf 117108257235077) (lf 117108257235077)) (lf 96218878664867) (lf 5839167571) (lf 15906726117)) (node (node (lf 102814874558611) (lf 117659019165736) (lf 102814874558611) (lf 102814874558611)) (lf 11879686313) (lf 119311374647448) (lf 7986798679))) (node (node (node (lf 10000375941) (lf 3490067) (lf 10000375941) (lf 10000375941)) (lf 2885984291) (lf 68723570860085) (lf 1843297)) (node (node (lf 11879456905) (lf 3211583) (lf 11879456905) (lf 11879456905)) (lf 100617059377319) (lf 5436399685) (lf 65427854647335)) (node (node (lf 47832446984211) (lf 3424615) (lf 47832446984211) (lf 47832446984211)) (lf 59926672416811) (lf 12544200349672429731860) (lf 9298226494919463764140)) (node (node (lf 85837127663781805736280084) (lf 139652339056726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3959840803) (lf 16846151899) (lf 17114816747))) (node (node (node (lf 2751668233) (lf 3326235) (lf 2751668233) (lf 2751668233)) (lf 55528088969251) (lf 69823216672799) (lf 123710025212121)) (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (lf 31338833174537) (lf 1925339) (lf 7047274597)) (node (node (lf 963870386419859607) (lf 3252619) (lf 963870386419859607) (lf 963870386419859607)) (lf 8707655931444491223180) (lf 1761367) (lf 16040960209)) (node (lf 2214846491) (lf 11363464594523139899412) (lf 68725987057693) (lf 16980590828))) (node (node (node (lf 42334217805837) (lf 3424553) (lf 42334217805837) (lf 42334217805837)) (lf 125905424130211) (lf 140200551866543) (lf 6778806307)) (node (node (lf 46730922074117) (lf 3490133) (lf 46730922074117) (lf 46730922074117)) (lf 128104447402149) (lf 13758931085) (lf 15906726115)) (node (node (lf 88520954912905) (lf 3506559) (lf 88520954912905) (lf 88520954912905)) (lf 16040452267) (lf 1777753) (lf 1007699)) (node (lf 12819095707) (lf 93696104730989123407855638) (lf 139103322218653) (lf 140203706269886)))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (lf 15100813471) (lf 105015911276699) (lf 123710025195735)) (node (node (lf 3288473613) (lf 3424567) (lf 3288473613) (lf 3288473613)) (lf 56627600613411) (lf 11953940565911115702276) (lf 13134568224772871192612)) (node (node (lf 117110136348821) (lf 3539297) (lf 117110136348821) (lf 117110136348821)) (lf 129204227498147) (lf 5839151123) (lf 130307900350637)) (node (node (lf 120409073901723) (lf 1409068) (lf 120409073901723) (lf 120409073901723)) (lf 11879653521) (lf 6376104027) (lf 8523849851))) (node (node (node (lf 13221666949) (lf 3277079) (lf 13221666949) (lf 13221666949)) (lf 87650737709102135901454371) (lf 33538661785629) (lf 70925010329681)) (node (node (lf 14027202705) (lf 3547567) (lf 14027202705) (lf 14027202705)) (lf 127005338427555) (lf 7047159877) (lf 108203214782563847118569510)) (node (node (lf 10256777044239291965458) (lf 3309933) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 59927477723173) (lf 121510599237843) (lf 1648378493627318318)) (node (node (lf 88521223397517) (lf 139653412798566) (lf 88521223397517) (lf 88521223397517)) (lf 12148170915) (lf 9224371956933029675162) (lf 16846119099))) (node (node (node (lf 92919001391241) (lf 3522845) (lf 92919001391241) (lf 92919001391241)) (lf 29140078370853) (lf 12819325111) (lf 123709890961617)) (node (node (lf 7748434236364146507923) (lf 3440973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26940786647049) (lf 6241787981) (lf 15638257893)) (node (node (lf 31337759301653) (lf 3375485) (lf 31337759301653) (lf 31337759301653)) (lf 3288719399) (lf 103367511405016791359471638) (lf 15906513073)) (node (lf 2080595991) (lf 12148162708) (lf 105180088500219139439820828) (lf 70927023792191))) (node (node (node (lf 95117487743109) (lf 3309867) (lf 95117487743109) (lf 95117487743109)) (lf 99517413531813) (lf 12752126112) (lf 15504023779)) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 16040943787)) (node (node (lf 972861642219094152) (lf 3277185) (lf 972861642219094152) (lf 972861642219094152)) (lf 8781505959783715651750) (lf 6510288983) (lf 679987)) (node (lf 14966841503) (lf 105015642841255) (lf 139103053652125) (lf 3187075)))) (node (node (node (node (lf 2483200005) (lf 3211535) (lf 2483200005) (lf 2483200005)) (lf 15100813469) (lf 855786745484361882) (lf 123710025162911)) (node (node (lf 5436088337) (lf 3359035) (lf 5436088337) (lf 5436088337)) (lf 56628540137507) (lf 125908377182341) (lf 130307497435301)) (node (node (lf 7822230218758660702340) (lf 3375461) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 129205167055019) (lf 14295916691) (lf 15906676909)) (node (node (lf 981886983952621714) (lf 1490998) (lf 981886983952621714) (lf 981886983952621714)) (lf 1466419) (lf 8255168603) (lf 8523833435))) (node (node (node (lf 22541129293829) (lf 3424537) (lf 22541129293829) (lf 22541129293829)) (lf 15235063971) (lf 11658617006051033448476) (lf 53332555735073)) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (lf 1035923583082487970) (lf 12101532530699875680264) (lf 131407143526567)) (node (node (lf 100615985504407) (lf 3309935) (lf 100615985504407) (lf 100615985504407)) (lf 90673421238059478307651596) (lf 121510599237781) (lf 16040943791)) (node (lf 121506572230797) (lf 12282388627) (lf 53332555816989) (lf 70926889492573))) (node (node (node (lf 92369178460297) (lf 3277089) (lf 92369178460297) (lf 92369178460297)) (lf 55528894308389) (lf 12819292335) (lf 1013431976714764496)) (node (node (lf 46730922074131) (lf 3195219) (lf 46730922074131) (lf 46730922074131)) (lf 89462576903014139050622984) (lf 7315628109) (lf 128108541542568)) (node (node (lf 84628054144109948558278664) (lf 3473789) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 4228243495) (lf 122610110881943) (lf 130857723101360)) (node (lf 6375596055) (lf 1499191) (lf 139103053766869) (lf 115457138711704186634616894))) (node (node (node (lf 112711552966797) (lf 3457325) (lf 112711552966797) (lf 112711552966797)) (lf 125906229469349) (lf 12752126112) (lf 15504007331)) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (lf 1400875) (lf 6510223377) (lf 68726792478821)) (node (node (lf 17044376608787) (lf 117657945423896) (lf 17044376608787) (lf 17044376608787)) (lf 1369121227842879504) (lf 53332287332377) (lf 2056371)) (node (lf 53328528793629) (lf 100617260679318) (lf 9298154428528259072156) (lf 3260675)))) (node (node (node (node (lf 9463472261) (lf 3326223) (lf 9463472261) (lf 9463472261)) (lf 15100813457) (lf 1126002723126591642) (lf 1144037465621479638)) (node (node (lf 10805715085) (lf 3522875) (lf 10805715085) (lf 10805715085)) (lf 10847144912193109418018) (lf 6912925767) (lf 1062975421309026468)) (node (node (lf 47830433718291) (lf 3506533) (lf 47830433718291) (lf 47830433718291)) (lf 1053944578930204834) (lf 1744981) (lf 139104127590605)) (node (node (lf 51129237069837) (lf 1736788) (lf 51129237069837) (lf 51129237069837)) (lf 3557187603) (lf 14832853203) (lf 17114833147))) (node (node (node (lf 2751537157) (lf 3195163) (lf 2751537157) (lf 2751537157)) (lf 8338730055520019054755) (lf 69823216705591) (lf 106389051217826615441096736)) (node (node (lf 82814444134824463330082835) (lf 3490121) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31338833174565) (lf 876635) (lf 1044962122311188646)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 97318390292621) (lf 990910679573217428) (lf 140203773485287)) (node (lf 990879889489084564) (lf 1482805) (lf 68725987057749) (lf 14020102025499227422780))) (node (node (node (lf 24740957921293) (lf 3309863) (lf 24740957921293) (lf 24740957921293)) (lf 55528357404677) (lf 17114325151) (lf 1013430876934635680)) (node (node (lf 15944596496389) (lf 3375445) (lf 15944596496389) (lf 15944596496389)) (lf 89464347826477860678582280) (lf 14832771277) (lf 7449960491)) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819243183) (lf 999917878962176150) (lf 974947)) (node (lf 10805829783) (lf 34638307581975) (lf 139103322218709) (lf 140203773386943))) (node (node (node (lf 148437157003280) (lf 3375413) (lf 148437157003280) (lf 148437157003280)) (lf 125905692565637) (lf 6778626117) (lf 59930162520133)) (node (node (lf 86321931657349) (lf 3277151) (lf 86321931657349) (lf 86321931657349)) (lf 58826892337187) (lf 14027432081) (lf 68726792429613)) (node (node (lf 10404368998033204142098) (lf 102265050841116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11879702697) (lf 119311441764505) (lf 137454121795762)) (node (lf 53328528777233) (lf 31339772813337) (lf 69825498701911) (lf 3350935))))) (node (node (node (node (node (lf 141839281831940) (lf 3490053) (lf 141839281831940) (lf 141839281831940)) (lf 10805829789) (lf 94905178124558541550665754) (lf 12913153249393756520478)) (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (lf 8412526040113556504708) (lf 55531042086981) (lf 13134568226422340206660)) (node (node (lf 117110136316053) (lf 3440993) (lf 117110136316053) (lf 117110136316053)) (lf 102816082665643) (lf 6107603027) (lf 16980484331)) (node (node (lf 120407060603027) (lf 1376296) (lf 120407060603027) (lf 120407060603027)) (lf 11879686289) (lf 123159866687640) (lf 7986798647))) (node (node (node (lf 11074117765) (lf 3522835) (lf 11074117765) (lf 11074117765)) (lf 2886000675) (lf 33539064438813) (lf 53332690051153)) (node (node (lf 14026940553) (lf 3277119) (lf 14026940553) (lf 14026940553)) (lf 127005338443943) (lf 7047012421) (lf 108203214782563847118798918)) (node (node (lf 47832447049751) (lf 3457383) (lf 47832447049751) (lf 47832447049751)) (lf 59926403964965) (lf 12544182333624451366932) (lf 1957999)) (node (node (lf 85837127663781805736280076) (lf 1835104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 3959840787) (lf 14967070875) (lf 17114816731))) (node (node (node (lf 84122371432581) (lf 3375389) (lf 84122371432581) (lf 84122371432581)) (lf 29140078338083) (lf 11732412989545260630046) (lf 123710025212113)) (node (node (lf 10403111059) (lf 3260747) (lf 10403111059) (lf 10403111059)) (lf 57728185999399) (lf 15705260236) (lf 57731273498665)) (node (node (lf 963870386419851410) (lf 3449251) (lf 963870386419851410) (lf 963870386419851410)) (lf 1062946280693907596) (lf 52232641470487) (lf 16040960177)) (node (lf 2214846487) (lf 11363464596172608667668) (lf 68725718556749) (lf 16980590812))) (node (node (node (lf 9887797112474236461060) (lf 3457321) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 99517413499043) (lf 140200551833775) (lf 7181492323)) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (lf 128104447402121) (lf 15906611405) (lf 16846266603)) (node (node (lf 720660063086346376) (lf 3539327) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819226791) (lf 53332287348821) (lf 1007667)) (node (lf 14966579355) (lf 93696104703966975552176150) (lf 139103053717709) (lf 1148555359906676926)))) (node (node (node (node (lf 10872832132) (lf 3178765) (lf 10872832132) (lf 10872832132)) (lf 10805813401) (lf 105015911211163) (lf 140202833862875)) (node (node (lf 2214731785) (lf 3473719) (lf 2214731785) (lf 2214731785)) (lf 30239724216359) (lf 125908377247941) (lf 13134568226422339960868)) (node (node (lf 117110136283269) (lf 3228003) (lf 117110136283269) (lf 117110136283269)) (lf 129205167038635) (lf 12470404365078758055954) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 100067638165556) (lf 120409073868947) (lf 120409073868947)) (lf 1450153) (lf 6241869907) (lf 8389615723))) (node (node (node (lf 13221798021) (lf 3326231) (lf 13221798021) (lf 13221798021)) (lf 11208532131) (lf 68723570810925) (lf 53332689952801)) (node (node (lf 7674638256168252833928) (lf 3178821) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127005875298467) (lf 7046995977) (lf 108203214782563297027211302)) (node (node (lf 87421443301523) (lf 3211631) (lf 87421443301523) (lf 87421443301523)) (lf 59926403915789) (lf 119311307530437) (lf 1648386740300103726)) (node (node (lf 121506840682651) (lf 2064508) (lf 121506840682651) (lf 121506840682651)) (lf 12148170899) (lf 1810525) (lf 9372081034554964132026))) (node (node (node (lf 83572548509828) (lf 3359007) (lf 83572548509828) (lf 83572548509828)) (lf 24741763391493) (lf 12819325103) (lf 123709890961569)) (node (node (lf 1220629) (lf 3457357) (lf 1220629) (lf 1220629)) (lf 57728185999397) (lf 7315529805) (lf 128108608659625)) (node (node (lf 31338296188951) (lf 3391869) (lf 31338296188951) (lf 31338296188951)) (lf 7449485359) (lf 103367511432038939215052822) (lf 130857723298000)) (node (lf 4228112411) (lf 99517749035156) (lf 123709890978005) (lf 70927023595583))) (node (node (node (lf 95118293082253) (lf 3326251) (lf 95118293082253) (lf 95118293082253)) (lf 95119098552453) (lf 1556656) (lf 15772459235)) (node (node (lf 46732801122309) (lf 3473751) (lf 46732801122309) (lf 46732801122309)) (lf 1044928033423917192) (lf 1712209) (lf 16846250155)) (node (node (lf 972865490711134344) (lf 92369177608216) (lf 972865490711134344) (lf 972865490711134344)) (lf 1450033) (lf 53332287348761) (lf 13651140118577370775602)) (node (lf 8191210140627843104918) (lf 105015642742935) (lf 9298167940976811344076) (lf 3195139)))) (node (node (node (node (lf 4630683653) (lf 3244303) (lf 4630683653) (lf 4630683653)) (lf 10805780625) (lf 1126004372998078634) (lf 140202833862815)) (node (node (lf 5436219409) (lf 3391803) (lf 5436219409) (lf 5436219409)) (lf 56628540203047) (lf 116561924366468) (lf 1062977070778040516)) (node (node (lf 1237015) (lf 3391845) (lf 1237015) (lf 1237015)) (lf 837765199746654370) (lf 14698602707) (lf 16980484301)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 3691421747) (lf 6376087579) (lf 8523833403))) (node (node (node (lf 1140924421) (lf 3490073) (lf 1140924421) (lf 1140924421)) (lf 11476983971) (lf 1564735) (lf 70925010313249)) (node (node (lf 1812127763) (lf 3375433) (lf 1812127763) (lf 1812127763)) (lf 1035927981128999074) (lf 12101532535097922191368) (lf 131407143297191)) (node (node (lf 118208171548823) (lf 3342703) (lf 118208171548823) (lf 118208171548823)) (lf 90673421238057828838834188) (lf 119311307415701) (lf 17114718439)) (node (lf 121506840682637) (lf 12550824099) (lf 68725718605909) (lf 68726792364093))) (node (node (node (lf 1155085) (lf 3359011) (lf 1155085) (lf 1155085)) (lf 55528088969221) (lf 12819292319) (lf 1013431976714764448)) (node (node (lf 29139004465171) (lf 3227987) (lf 29139004465171) (lf 29139004465171)) (lf 89464347826477860678582308) (lf 7315496973) (lf 1925227)) (node (node (lf 84628054252200188107210772) (lf 3506557) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7449600047) (lf 119311441649815) (lf 130857454665904)) (node (lf 6375858207) (lf 34638441930791) (lf 121510733455517) (lf 115457101795695841518534718))) (node (node (node (lf 918820095555379332) (lf 3522861) (lf 918820095555379332) (lf 918820095555379332)) (lf 125905424130181) (lf 1441952) (lf 15772442787)) (node (node (lf 99516339626131) (lf 3277149) (lf 99516339626131) (lf 99516339626131)) (lf 32438747504683) (lf 1513262256791060496) (lf 59930565189677)) (node (node (lf 32437673631771) (lf 1245208) (lf 32437673631771) (lf 32437673631771)) (lf 97318524526761) (lf 5973385241) (lf 1859795)) (node (lf 53328528793625) (lf 104465886920854) (lf 1826911) (lf 3285391)))) (node (node (node (node (lf 10000343173) (lf 3490065) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 9224227823600260169882) (lf 1008928926708973726)) (node (node (lf 11879456909) (lf 3195197) (lf 11879456909) (lf 11879456909)) (lf 96218610196643) (lf 179227241136199) (lf 1062977070777794724)) (node (node (lf 30238650343447) (lf 3539301) (lf 30238650343447) (lf 30238650343447)) (lf 1053944579064422562) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 51129505521685) (lf 138552693194836) (lf 51129505521685) (lf 51129505521685)) (lf 3959873587) (lf 16846135515) (lf 16980599019))) (node (node (node (lf 22541666230281) (lf 3244315) (lf 22541666230281) (lf 22541666230281)) (lf 1351717) (lf 69823216705583) (lf 106390194929471084095537184)) (node (node (lf 10134659219) (lf 3539273) (lf 10134659219) (lf 10134659219)) (lf 22542605918217) (lf 181426532859980) (lf 1071984270166769830)) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (lf 130303739125925) (lf 972894631594852500) (lf 140203773452463)) (node (lf 990879889489084556) (lf 11363464596172608782372) (lf 53332555767837) (lf 14020088513050138345532))) (node (node (node (lf 42334217707533) (lf 3326247) (lf 42334217707533) (lf 42334217707533)) (lf 55528894275589) (lf 105015911309487) (lf 1859683)) (node (node (lf 29139004497941) (lf 3391829) (lf 29139004497941) (lf 29139004497941)) (lf 89464347826477860678565896) (lf 15906513101) (lf 7181459499)) (node (node (lf 88520954929301) (lf 3408255) (lf 88520954929301) (lf 88520954929301)) (lf 16040468655) (lf 972895731106496662) (lf 974931)) (node (lf 12819112095) (lf 65424633159703) (lf 123709890928797) (lf 140204511707358))) (node (node (node (lf 1302673) (lf 3391797) (lf 1302673) (lf 1302673)) (lf 125906229436549) (lf 5167947781) (lf 59930162520101)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 58827831877675) (lf 15101206673) (lf 59930162339885)) (node (node (lf 10404369013426501156891) (lf 1277980) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1450159) (lf 123709622509721) (lf 8523800679)) (node (lf 53328528744465) (lf 31339772715033) (lf 53332690001951) (lf 3391749))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 10805829785) (lf 94905178115550791936065562) (lf 12913288357932669026334)) (node (node (lf 1140957193) (lf 3359031) (lf 1140957193) (lf 1140957193)) (lf 1368103) (lf 55530505150469) (lf 13134568226422340206628)) (node (node (lf 99516339626117) (lf 3490145) (lf 99516339626117) (lf 99516339626117)) (lf 129204361732267) (lf 5704933395) (lf 15906726061)) (node (node (lf 120409073885339) (lf 138549740404776) (lf 120409073885339) (lf 120409073885339)) (lf 1450157) (lf 123159866671256) (lf 7986667575))) (node (node (node (lf 13221601413) (lf 3211543) (lf 13221601413) (lf 13221601413)) (lf 6644097059) (lf 68723570860077) (lf 70925010329693)) (node (node (lf 11879587985) (lf 3309887) (lf 11879587985) (lf 11879587985)) (lf 127005875314855) (lf 4765294601) (lf 108203214782563847118798886)) (node (node (lf 10256632915856673923090) (lf 3506535) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 59926672416805) (lf 12544200348022960848916) (lf 69826438324327)) (node (node (lf 85837127663781805736230924) (lf 1867876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12282405043) (lf 14698569883) (lf 17114816699))) (node (node (node (lf 92918464454789) (lf 3391773) (lf 92918464454789) (lf 92918464454789)) (lf 55528357404707) (lf 11732696719070832476190) (lf 123710025212065)) (node (node (lf 12013723795) (lf 3293515) (lf 12013723795) (lf 12013723795)) (lf 57727112241161) (lf 1679437) (lf 7047274537)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 1062946280693858444) (lf 103367511432038939215151174) (lf 15906709713)) (node (lf 4228128799) (lf 99517816152213) (lf 68725718556701) (lf 16980476124))) (node (node (node (lf 9887797121270329483268) (lf 3506473) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125905692565667) (lf 140200551833759) (lf 6913024035)) (node (node (lf 29139004465157) (lf 3359063) (lf 29139004465157) (lf 29139004465157)) (lf 792726454291169416) (lf 14832738445) (lf 15906726059)) (node (node (lf 7969714099905612644488) (lf 3211649) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16040452263) (lf 5973401685) (lf 811091)) (node (lf 12819095703) (lf 93696104730989123407757334) (lf 121510330736797) (lf 70927023841377)))) (node (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (lf 10805813393) (lf 102816351084699) (lf 123710025195679)) (node (node (lf 3288473609) (lf 3506487) (lf 3288473609) (lf 3288473609)) (lf 56628003282983) (lf 117111747289221) (lf 130307766132901)) (node (node (lf 6641530511650192507012) (lf 3260771) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 102816082649251) (lf 14430150867) (lf 16980484325)) (node (node (lf 981871590655615122) (lf 1474612) (lf 981871590655615122) (lf 981871590655615122)) (lf 11879653521) (lf 6241869851) (lf 8389615707))) (node (node (node (lf 7231862348606289805445) (lf 3375385) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11476967587) (lf 68723570810909) (lf 70925010329633)) (node (node (lf 1204243) (lf 3211591) (lf 1204243) (lf 1204243)) (lf 127005875364007) (lf 12101532535098593296452) (lf 128108608643239)) (node (node (lf 100615582834835) (lf 3244399) (lf 100615582834835) (lf 100615582834835)) (lf 90671650296583557193433100) (lf 121510330785941) (lf 16040943847)) (node (node (lf 86322065875085) (lf 2080894) (lf 86322065875085) (lf 86322065875085)) (lf 12550856883) (lf 53332555817045) (lf 2072701))) (node (node (node (lf 92368641532036) (lf 3522847) (lf 92368641532036) (lf 92368641532036)) (lf 55528357437477) (lf 12819325087) (lf 123709890896033)) (node (node (lf 15944596496403) (lf 3178833) (lf 15944596496403) (lf 15944596496403)) (lf 57728186064937) (lf 6241755205) (lf 15638257833)) (node (node (lf 31338296188949) (lf 3416479) (lf 31338296188949) (lf 31338296188949)) (lf 3154468903) (lf 119311441748119) (lf 130857723297968)) (node (lf 6375596059) (lf 99517749035156) (lf 139103322218715) (lf 115457138711704186634747998))) (node (node (node (lf 112710479126669) (lf 3375405) (lf 112710479126669) (lf 112710479126669)) (lf 125905692598437) (lf 1556640) (lf 15369789603)) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (lf 1044931881915957384) (lf 6510223437) (lf 9224444023324234498218)) (node (node (lf 972865490711117960) (lf 102264782405656) (lf 972865490711117960) (lf 972865490711117960)) (lf 26941189365801) (lf 5973401625) (lf 2056419)) (node (lf 1318945) (lf 104465887019174) (lf 8265136760400524181660) (lf 3227907)))) (node (node (node (node (lf 4630814725) (lf 3260687) (lf 4630814725) (lf 4630814725)) (lf 123705863905425) (lf 1126004372998078618) (lf 140202699612375)) (node (node (lf 82209907429036952849055752) (lf 3440955) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10846928735012546469922) (lf 125358017388676) (lf 1062977070778040484)) (node (node (lf 17044108140563) (lf 3424613) (lf 17044108140563) (lf 17044108140563)) (lf 1053937981860438178) (lf 14430134419) (lf 16980484269)) (node (node (lf 18143888236565) (lf 117660227125306) (lf 18143888236565) (lf 18143888236565)) (lf 3959857203) (lf 104576584825608357357961242) (lf 8255266875))) (node (node (node (lf 22541666164741) (lf 3522841) (lf 22541666164741) (lf 22541666164741)) (lf 12013854883) (lf 34638576148527) (lf 70925010214945)) (node (node (lf 5570224147) (lf 3408201) (lf 5570224147) (lf 5570224147)) (lf 1035927981531652258) (lf 12101532535098593296392) (lf 1071984270166999238)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 90673421238059478307602444) (lf 121510330671253) (lf 16040911023)) (node (lf 720662262378037388) (lf 12550824083) (lf 68725718605853) (lf 14020102025499227553884))) (node (node (node (lf 15944059559941) (lf 3211559) (lf 15944059559941) (lf 15944059559941)) (lf 29140078338053) (lf 17114325175) (lf 1013431976714698912)) (node (node (lf 46731190509587) (lf 3277139) (lf 46731190509587) (lf 46731190509587)) (lf 89464347790445215167578120) (lf 100344827939109294114897932) (lf 7449976939)) (node (node (lf 84628054252196339615170568) (lf 3539325) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11879702699) (lf 122609976533143) (lf 129757943038128)) (node (lf 86441664369572614550798358) (lf 31339772698647) (lf 139103053766813) (lf 140204578824415))) (node (node (node (lf 918828891648401540) (lf 3309873) (lf 918828891648401540) (lf 918828891648401540)) (lf 99517413499013) (lf 1613893) (lf 1876069)) (node (node (lf 117108525670547) (lf 3211615) (lf 117108525670547) (lf 117108525670547)) (lf 58827026571307) (lf 15101206733) (lf 68726792478765)) (node (node (lf 32437539397651) (lf 138548666662936) (lf 32437539397651) (lf 32437539397651)) (lf 11879702701) (lf 6510288921) (lf 1859763)) (node (lf 18143888220177) (lf 855784546461073558) (lf 53332690034775) (lf 3293443)))) (node (node (node (node (lf 11074084997) (lf 3358995) (lf 11074084997) (lf 11074084997)) (lf 1335331) (lf 33539064504365) (lf 1144037465621479582)) (node (node (lf 14026940557) (lf 3244349) (lf 14026940557) (lf 14026940557)) (lf 100616656707747) (lf 1753287) (lf 1892455)) (node (node (lf 47830836387863) (lf 3359079) (lf 47830836387863) (lf 47830836387863)) (lf 1417261) (lf 46734814781461) (lf 130307497500845)) (node (node (lf 51129505521677) (lf 126458199326806) (lf 51129505521677) (lf 51129505521677)) (lf 3691405347) (lf 14832853147) (lf 16980599003))) (node (node (node (lf 1677860873) (lf 3277083) (lf 1677860873) (lf 1677860873)) (lf 24741763391523) (lf 69823216705567) (lf 106390194929471083827036192)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 57727112241189) (lf 1794253) (lf 1071983720075411622)) (node (node (lf 819742003801809042) (lf 3506547) (lf 819742003801809042) (lf 819742003801809042)) (lf 792728653582860428) (lf 990909030104334484) (lf 1144045712696983726)) (node (lf 990878240020267148) (lf 11363464596172608782356) (lf 68725987057741) (lf 14020102025498287898684))) (node (node (node (lf 24740957888517) (lf 3375401) (lf 24740957888517) (lf 24740957888517)) (lf 95119098552483) (lf 105015911309471) (lf 6913040483)) (node (node (lf 46731190542357) (lf 3424597) (lf 46731190542357) (lf 46731190542357)) (lf 97318121824421) (lf 14832738501) (lf 109412288176133265261609002)) (node (node (lf 88520954929289) (lf 3441023) (lf 88520954929289) (lf 88520954929289)) (lf 11745452199) (lf 999917878962077846) (lf 974899)) (node (lf 14966595743) (lf 93694038668630720082395158) (lf 139103322218701) (lf 140204511707326))) (node (node (node (lf 1433745) (lf 3424565) (lf 1433745) (lf 1433745)) (lf 6641602578041397330052) (lf 6778691653) (lf 55531981545509)) (node (node (lf 117108525703317) (lf 3342687) (lf 117108525703317) (lf 117108525703317)) (lf 10994736874783114616866) (lf 123159329734800) (lf 68726792233005)) (node (node (lf 102815008792731) (lf 94569274638376) (lf 102815008792731) (lf 102815008792731)) (lf 11879686313) (lf 123709622493337) (lf 8523800663)) (node (lf 10625473221738958618640) (lf 31339638497305) (lf 69825498701855) (lf 3449251))))) (node (node (node (node (node (lf 1335429) (lf 3522821) (lf 1335429) (lf 1335429)) (lf 123705863954585) (lf 94905178124557991190806554) (lf 12913288357382577635358)) (node (node (lf 2214731789) (lf 3408183) (lf 2214731789) (lf 2214731789)) (lf 30239321546787) (lf 55531042021381) (lf 13134550210374361710628)) (node (node (lf 117108525670533) (lf 3514795) (lf 117108525670533) (lf 117108525670533)) (lf 102815948431523) (lf 6107619411) (lf 139104127639781)) (node (node (lf 120407194820755) (lf 116559775957036) (lf 120407194820755) (lf 120407194820755)) (lf 11879686289) (lf 1794139) (lf 2056315))) (node (node (node (lf 11074183301) (lf 3227927) (lf 11074183301) (lf 11074183301)) (lf 6644129827) (lf 68723570860061) (lf 53332690051105)) (node (node (lf 14027071633) (lf 3350935) (lf 14027071633) (lf 14027071633)) (lf 100617059360931) (lf 7047094341) (lf 108203214755541699262988326)) (node (node (lf 10256777031044749778962) (lf 3359083) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 59927477755949) (lf 12544200349672429617172) (lf 69826438291503)) (node (node (lf 88521223397525) (lf 1884262) (lf 88521223397525) (lf 88521223397525)) (lf 12550840499) (lf 16846119067) (lf 16846250171))) (node (node (node (lf 92919001325701) (lf 3490077) (lf 92919001325701) (lf 92919001325701)) (lf 55528894275619) (lf 11732696719070564040734) (lf 123710025113761)) (node (node (lf 14161207443) (lf 3342667) (lf 14161207443) (lf 14161207443)) (lf 31339370061861) (lf 5436448837) (lf 7047258153)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 1433647) (lf 103367511432038939215151126) (lf 15906709681)) (node (lf 6375612447) (lf 12148162724) (lf 68725718491165) (lf 2089087))) (node (node (node (lf 86321394720901) (lf 3522857) (lf 86321394720901) (lf 86321394720901)) (lf 125906229436579) (lf 9371806279240076607646) (lf 13060772241828668530722)) (node (node (lf 46731190509573) (lf 3408215) (lf 46731190509573) (lf 46731190509573)) (lf 1044931881915957412) (lf 15906480269) (lf 16846282987)) (node (node (lf 972865490711134356) (lf 3244417) (lf 972865490711134356) (lf 972865490711134356)) (lf 16040583343) (lf 48934106603545) (lf 811059)) (node (lf 14966579351) (lf 93696104730988573316399126) (lf 139103053717661) (lf 211114890608736)))) (node (node (node (node (lf 872488965) (lf 3162383) (lf 872488965) (lf 872488965)) (lf 123705863938193) (lf 138001260044443) (lf 140202833862871)) (node (node (lf 3288604689) (lf 3522871) (lf 3288604689) (lf 3288604689)) (lf 56628540153895) (lf 125907840311429) (lf 128108474179749)) (node (node (lf 7822122132367603810436) (lf 3342691) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 129204361715875) (lf 14698586323) (lf 15906676941)) (node (node (lf 981886983952629915) (lf 102266795671606) (lf 981886983952629915) (lf 981886983952629915)) (lf 1450129) (lf 6376087635) (lf 8389615675))) (node (node (node (lf 1122313) (lf 3408153) (lf 1122313) (lf 1122313)) (lf 12013838499) (lf 68723570745373) (lf 70925010313305)) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (lf 819750800968704162) (lf 12101460473105837752328) (lf 128108608413863)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (lf 90673421238059478307651620) (lf 121510599237829) (lf 17114718443)) (node (lf 121506572230805) (lf 12282388643) (lf 68725987057755) (lf 70926889607261))) (node (node (node (lf 92369178402948) (lf 3178785) (lf 92369178402948) (lf 92369178402948)) (lf 29139809902597) (lf 17114325179) (lf 123709622460577)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (lf 57728185999369) (lf 7315497029) (lf 15638241449)) (node (node (lf 84626873552489231146975240) (lf 3441021) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 7449468971) (lf 122610110881991) (lf 1071986469257216176)) (node (lf 4228112407) (lf 12148048020) (lf 123709890977949) (lf 115457138711704186634747966))) (node (node (node (lf 95118293049477) (lf 3440941) (lf 95118293049477) (lf 95118293049477)) (lf 99517145063557) (lf 12752126112) (lf 15772475619)) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (lf 1044931881915941000) (lf 53331750395921) (lf 1941613)) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (lf 26941055115281) (lf 6510288981) (lf 2056403)) (node (lf 18144022470681) (lf 104465887019158) (lf 9298167940976811278492) (lf 3252619)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3293455) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15100813465) (lf 1126004372998013082) (lf 140202699579551)) (node (node (lf 9731940489) (lf 3506491) (lf 9731940489) (lf 9731940489)) (lf 10847144907794660253730) (lf 1630279) (lf 1044961022799544484)) (node (node (lf 30238247673875) (lf 3457381) (lf 30238247673875) (lf 30238247673875)) (lf 1053944579064430763) (lf 14698569875) (lf 15906480301)) (node (node (lf 15944730714125) (lf 1523770) (lf 15944730714125) (lf 15944730714125)) (lf 3557187619) (lf 14967087323) (lf 8255135803))) (node (node (node (lf 1677795333) (lf 3162395) (lf 1677795333) (lf 1677795333)) (lf 15235080355) (lf 34638576148511) (lf 106390194929471084095537232)) (node (node (lf 5570256915) (lf 3457353) (lf 5570256915) (lf 5570256915)) (lf 1384489) (lf 12101532535098593280008) (lf 1071984270166999206)) (node (node (lf 100615985488019) (lf 3359091) (lf 100615985488019) (lf 100615985488019)) (lf 97318390292645) (lf 990910679573217476) (lf 17114718383)) (node (lf 8117288054694580748428) (lf 6863008549520194945170) (lf 53332555767885) (lf 14020102025499227553852))) (node (node (node (lf 24740152582149) (lf 3227943) (lf 24740152582149) (lf 24740152582149)) (lf 55528894341157) (lf 17114325167) (lf 1013431976446263456)) (node (node (lf 46732801122323) (lf 3342675) (lf 46732801122323) (lf 46732801122323)) (lf 89464347826474012186542088) (lf 14027432133) (lf 7315742763)) (node (node (lf 84628054252200188107210760) (lf 3359103) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11879702695) (lf 999917878962176198) (lf 1007735)) (node (lf 10805829787) (lf 30239992635415) (lf 123709890928845) (lf 140204578693311))) (node (node (node (lf 918828892453707908) (lf 3326257) (lf 918828892453707908) (lf 918828892453707908)) (lf 125906229502117) (lf 5704884293) (lf 57731139264581)) (node (node (lf 117110136283283) (lf 3244383) (lf 117110136283283) (lf 117110136283283)) (lf 32438613270563) (lf 123709085556881) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 92369446043676) (lf 50031738724379) (lf 50031738724379)) (lf 11879702697) (lf 123709622509781) (lf 1728691)) (node (lf 53328528777241) (lf 31339772813353) (lf 69825498701915) (lf 3326211)))) (node (node (node (node (lf 13221568645) (lf 3391763) (lf 13221568645) (lf 13221568645)) (lf 2617548835) (lf 33539064504349) (lf 1144036915530088606)) (node (node (lf 10805715081) (lf 3277117) (lf 10805715081) (lf 10805715081)) (lf 127004935774371) (lf 1884359) (lf 61029942616103)) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (lf 26941055131685) (lf 12544200349672429731908) (lf 139104127393965)) (node (node (lf 85835946946058649289785356) (lf 1753174) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 3691405331) (lf 14967070931) (lf 16980598971))) (node (node (node (lf 2751602697) (lf 3293467) (lf 2751602697) (lf 2751602697)) (lf 29139809902627) (lf 69823216672815) (lf 106390194929469984315408416)) (node (node (lf 12013707411) (lf 3195211) (lf 12013707411) (lf 12013707411)) (lf 57727649128487) (lf 1925325) (lf 1908841)) (node (node (lf 963857191877664914) (lf 3539315) (lf 963857191877664914) (lf 963857191877664914)) (lf 1062946280693907620) (lf 990910679573102740) (lf 16040960233)) (node (lf 990879889489035404) (lf 11363446580124630417428) (lf 53332555702301) (lf 139105000063196))) (node (node (node (lf 42333143932933) (lf 3408169) (lf 42333143932933) (lf 42333143932933)) (lf 99517145063587) (lf 140200551866551) (lf 7181475939)) (node (node (lf 29138736029701) (lf 3473749) (lf 29138736029701) (lf 29138736029701)) (lf 92919941079177) (lf 15906480325) (lf 16040960235)) (node (node (lf 119307817394327) (lf 3473791) (lf 119307817394327) (lf 119307817394327)) (lf 12819226795) (lf 999917328870719638) (lf 1007715)) (node (lf 10671579287) (lf 93696104730989123407855654) (lf 123709890863261) (lf 140204511576254))) (node (node (node (lf 1433759) (lf 3473717) (lf 1433759) (lf 1433759)) (lf 8412490009117514285188) (lf 5704818693) (lf 59930430971973)) (node (node (lf 99516071190661) (lf 3375457) (lf 99516071190661) (lf 99516071190661)) (lf 10994736881380318601250) (lf 1728595) (lf 13429720636300764741676)) (node (node (lf 120407194837147) (lf 100066832859176) (lf 120407194837147) (lf 120407194837147)) (lf 97318390276241) (lf 123159866687700) (lf 8523800631)) (node (lf 10625756950164884652048) (lf 1531963) (lf 69825364451415) (lf 3457285))))))
set_option maxRecDepth 524288 in
private def p2445492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c843424b7382b22dc643d83bc96df0e4c1f14b6d89e212d252cc3f107de0d8c52c4b6b8a2a0322555cb5b15561ee25b4c42114e12d9e3bb83cc96cb0f2c5b1c7770a752d863b187670f762d7e48b868496bb198c33289bc96b716e42904b598ec214825abc39315c12d5608d811710192d4e1288b5187260efa4edc42113b52c7e23e8b1e969f0efc52bc7690a41218e52b8862969b1eec5a5caab0a4118d641788b502b218d425a4b49853a28825a3c11f0f0a0f82586c4990d4d29be1c18375010129760fb863e922f29bc48b48358aea2c32419ca5d106520c64a188309013202441a4811902201e25a2c87b02b12d0e26b8754968315e429b4b3f82060f2259ec43308e12cee08483c896731dbc32c84d70a6d2cde0f18190900320044314b35854a0fb24e7c771001202ec4e783f106c60fba599c4db09b21f12430c94310c12cc613883c6965f09dc1e64b2d89c21a62595c79913592ca63648694964f03745864b2582720fc2460c8c109752c8e17884009643244c42f4b1f8cba1a0a58ec1350ab52c6e313815295fb030c57e4b1981d22c5e2dd8b12962b1a1c3b28522962715bc5894a4988fa2922589c47d0a4d2c4609a83ee961b07dc5864b0f8ae62c3602081589617082c0df4b098d961a52583c0e30a452c16219836b08d12c0e1c5875482bb05741724b01853a0fb2479c48b0d31230e47987f389761fcc4614aff851610d41ef431b86ba08cc18d4afd83be064257dc90710651ff643e887f0ffa20044a7891715f31eec3af868495ef10741ca89ec959319a43658ac895eb0bac34a869709be007c24949f9840e27e2579c13507e12bc63c1828f07bd2bbe36582e695db1a143af87b695d71b0c14782d295d30a3c36282d695cf2a4c3e084dd15292b9607183c291cb25644724ae3875a112420a4ae188560eea56fc0bd0b3a063256ec213071211c2451c815125e228a56dc1dd15b302940404ad7891614da56ac27309221a5a569c73313621ad43ed860f09392b463998753117a116430987e0959f1cb433786b4959b04c40404acb84760eea4ffc9ff11212b26130869492af255c4ac8878958f27444a44ac58e0219ac3494ac3820214ea560c76d0fb929d63cc8a74917b0e3c1bd808086b702941ad80808fd31fa445e84ba957f251c3f54abd8f121eda55dc39508420f044ee87b69573250c4a74a938f8a1f0c381871315252ade2808546956b1e4c2004ab38eba1d8c3e84ab18d0e2abe4e283ba955b263412889a49557253c46ec94311b92aa63bf843907c12a9e3b187b8954b116c040817d08ba105222dc30308b52a8e1c582ee95430d8c1764a9f8cda1a52423c8bf0975116e22d8412900b20144234a9d8c1e1f7a54dc3070831298e2258a62953317e43e84a9783ae105420c8a7f83b629fa17fc32d066a1b5c17f4a958f362a4e3ce84c2952328544a44a8f88ae11640404a8d85da08ac1774a8b88920fba544c2a101012a1e4fe8522950b0c1c19f437986f20bb2541c9fd07812a061da83b3001529fe1af808094fb19a43494a7b84c60f3253cc263078d21164a6884494ef137c26e87be94eb1ccc3ee4a738f121be43db4a718f1e1ee2537c93512a129b61be826905dd29ae14e83af07e129a622a87dc94cf0efc532c9c50d0d298e226808094c3245c49a88de94bf0a8422883f294bb241c4a94a5b86b229660ed808094af200443f484990122122438c93510e129561bb8080922725344894a5385de0bb4115828294a3097c1e34a4f8a1e14e2526c7fd1205292e3cd89be949314042914a47885a17143dd4a45904a20e64a38838948703dc51b4a41875603bc1e44a3f86fa09a41724a3d8e361f0251dc3a7083128e61d383c6946f144406449159286245251ac1030a7d28ce1c5874c9463285447f4a2f89ba1f12516c3ab079128ae3ba86969453274442e4a2783c60632512c4390fa1221644289591059288e03c84bb1022251c45f4a2187da0fc40f2813e8a571dcc2958696943f179c3e14a1d8f321f02482c9071209286e31d894b929625344804a198a1a156a50bc3ab01ee0f22490c9431241223e404888e942b25644ab4a138cd21b2c35b4a1183be030c09e4a0f8bf218ea506c95d1113250c4444a0b92ba250c4744a09851e1a92441c8091105281e2868556940b055443dc87b129a20ba501c6ef0f6d280622a87de926f1dac3dc893713ff25644a449fd91c222024fdc0f10a2214e24fcc215010127de49b876a93eb04241e649f380d60d1240cc8b10ff301e43fc881893e3170431d49ef82de07aa4f6c249077527ae21589e984ae0eea4f3c2330569279610482190101278e38882770d290e361c6804905d9278612883ba93bf0e543dd83bd13bb26ec4a748e1900a23824edc395077927661a28343045a0c6a4ebc94d1295275628b877893a71e0c32e824d051e1a143528911123b256448e49d192b222124e7c00b0562273605d83f093970014004827e939306940d0805d02ea05cc406c00300f21fac4a3881080cb06940d0806502ea20343f7c0030fdb1fbc3f649c78d0a271643f89c3926a245a4e0c393077926fe2e885e30985236e4a688da937b000c25d87ed128223024ddc7fd10f926e63c787b6936f13ec1c68752936b253443d49b384d20f1a205c40b068526c63d087a3098526be36682a505d9) (ReplayFast.packedGroup 6 0x2ec09f4c698ae203742dd852098cf1e4c54c4c65874a0f1a631c4750d0d31863e68c5f9416151262ec47d0d0d316e2d685b7118d316627884ed18a12a663be8a989637047c280857110f222044728afb11c2229c58d852098af1b1c23e8b1498ab07840f485a898a730bc4c44c518bee17f45114c4f807607ec0ac4c4d85ee19941144c4b806a0b5a624c72313a5311e2828117102d31161b780590669310e1fd8b2698831c4c2614c3f8a0a148261ec10501e6002a61dc0e3077930e61d580f3079130463638c10986f1b64001c003186b21a417e4c33816605e45228126986310e43bf839b07f62aa461383de985f1f0c3e2879b0f3a1c7c2614c2d81ce017423f803904961fd2613c28b184d30ae0208c2298530bcc4064c27850e2d52612c6ef0f89308e0aa88851551308623f8526982f0a1c11e82d69033206424d4beb8dde1a125eec6970d2a137c249409580b213c404a4abb849a0b6a4acc77f07bd25360ef80c30285251e3b78538928b11242348a6f026230824a1c3071802130a4a0c3b517d6130a49fc39311da0ef449ec9b5110d24ee3d485a8927319ac3bc4935830a1ea45714397872e0e643f7492f89c6137c29e48d58f52235420a492786ea0e0c48649238bee17e446387f310421fdc33089f6921b298c040817d0821242e1d98418920f1dbc29d48fb82da058c2bc814291e31ddc29e48ed87260f8246bc39307bd23560c5800a91a70d0c468c705098522be3c78aba914f1e1460b47f7914e1fda43bc8a710ed21ae453886a90b7229c42d4841914e2102415c8a7105512ee47d84ba80f323ec03c400391f6000a41fc8fb107d212e497884a8fe324bc3f846679282199a285c9410a15215e4a08856904f250441348a9928222ba40fc947103d211e4a388468fd7251c3f5489b928e226a403c945100d20de4a2883683ab22a40ea40b9915202e200bc8a9002d219e454886690e722a443948539286214a426c94d1099203e4a6880e8feb25343fa4893929a224a409c9071025025648380948ff7241c3fd48cb920e23b245cc9071171207649a881c8fff24d43ff48c9926a248a45bc935116d1b764ac86dc8b2b25642ca422992b208a240dc9591035205e4ac88168ed724f43b548c5927e1daa429c93b0ed5213649c876a8dbb249c36e46679216199a425c90d0ccd165647885948a17234c285482391ae142a410c8d50a15207e468850a89ab232426a481d9196135225dc8c5097508a6429822883ab21340ea481b9096075205cc8230171205e40e80b89027208405c480f903e02e204ac81b012901e640b8078900f203c03c4803902601e200bc807002d1ffe3ff80168ff7200c00b47f58ff6005a001c7f500051fc63f880028fef1fdc00149c9884627225ecc56917b118d62ba863497332e645ee4aa5875a2a92593c56f164d274e36189d2982f159c60b4b398bae2ce2610c3ad07dd2e661c28bc888b70eb422d4a7b875229ea554c39b155129e61d48a7893cf0d744f34adf86c22e620d7c1af15bd307e32e86a4983b2d643dc4c1b88aa11c260cc60f0ca5305e280811f0a8d205640a8078982b049c55fc003157e20925d0c5c51741265608f89948fd71fac0014c13808a0b92608c47d0965303e14782d6981b0c2419f48999152226252dc40310f222464ac8890814b029452d4c0b8cda08e2604c7670d09301e09c83ee980b1d9c1df49f792b227da487c0030cce1fdc453890e98070c1c2094c018f4e104a5ffc12b0a2e03225fec30904712fee07587ed82f2000c3f6883a917f12ec39488bf128e24aa5fcc5590ee61ada5fbc5f30aad2fd609d83ee97e71dc43ef4bf194ae0ef25f7c4e309ca0d0a5a5cb4b0f712fb61d68beb8f4e0c2c2094be98e5e1f725f3c4d909c61d425f2c7110d352f8e1c784fb0ea12f765ee8bc897c308d43bc4979885a10844bc45ff8c0217fc5114bdf9782147a5eec7a5089e0dec45e817d082210541d98b990fb92f6e399874c97af2f5c03c4bd98c6e12842a241fd80f207f45ebc80f128a213a5eac71104da1a6a5e9c7390fb92e8621680e91741228e3c487b8888b11144518078902b24bc40a4ac18f6a08ec3778344882f1ccc5608b888823105c3b8841097a30e4c5784bcf8b3a2f3c0da806f15012f3e2cd859d08292f3638b875097971e243e84bc9889e11ba5e3c1ed08dd17c60c985f0978b1cbc38287509787218c1694bc18eca14743434bbf825e15625dec5010a412eee00f869695130fbc1f6813115112ee615083ec90fb1e2443e4bb783ca02025dac5990b2e155a5d9c45308a20202569cb610ffa0eea568c6c90cd22b4427a8ad297630e4c4f64baf87122952232c46308ca02025d6c3ad08292eae3dc8ba98ec2147a5d3c5010a912e96151873b0d6d2e8e3ae875b17092e8643e83bc973f19a45c44ab9871611c243ec87d15721ee25cec1130be615625cdc6690cd61cf25ccc6e906292e5e12e830706792e561838238972706040dc4b91872a10841e045f58a0e17d42a24b8f8f121f943e84b8d823e05525c5c11702a92e2639986b4949b12b42a288e5116523a631d8a4d11d12e1e1be846a82c3027c00d816100952e161de8b8393fa14825c0c53d0a7e14342c14b7f8f1e2df62e087b896f7036c5b948c7918e12ea5bcc3bd10f6053a5bbc3a707992dd632e86c315d6)) (q (ReplayFast.packedGroup 6 0x4f26eec3850e221a4c34a875504f2135c2494ddb93a224741f186a70226125c2ad4dd989fa1d526a6c783023e15b424c8dd90a921da43b283e31a9a1a9a6ecc78311de23ac44788c907c61d9c3534d9187f636426ebc4ff1a01105e399841717121aec3388dd586c60aba6e9c3e31ba31da42a44a318fa228c431d4dcf8de209044de4dcd819605626e5c0d101c21faa6e4c0cd0fdd36f669b83e298ef1a0c63b84ac8beb1e342fa8dbd0f71371e334866d056937162d78dc38f1a1ee26e0c7b90f6e13442d788c09b7f10cc5e34dbd93ae239a6ddc8c911bd34ce2f98d329b73037c1cb4db79022200c3f58397019e0ef2604cc0907752fce0ec81dd17e536961068203176636925c1c0e3170625544a7888311ba2fc25c1c0e3154e1ee461d8761170536d623e8c849b672a1c1e14aab8a0216e45554a1b94361ee24a5c94b0f7136c600d802705d527c60fb89f09a1f343c25b4daf95222af26d6c7b5129618da5f9cbf307dd36ae1d782ab07e936a61c082e69aef35dc2a54da7918a27dc44188d912920f0429286810f753696537846a9b27156c2ab81e7017604f26c7c88d1112232c4ae8d929017363c3494063900e202c0314da38aa61ae26d0c50d0a6d367e080853b1b3b007c0b44d9b8f221f326ccc11f0ad62d1c3b485469b2f1d943444c7d81c631f26cac0db106931e61288c789b27151c3b08a989b231da43ad8cc29b1f00ac2494d8d89321a8a6c5c39313c1249643d883492431a8c4928921119625742a287611a55341e4fe8b1294ab362c6838bb3040629542354d8b841a36261c48472910b0f8c44281549b0f12642a24d8591b6239a6c1c0e3127d36063418a6194c2147a642c0e3190935fe1d48267078d35f628687789af707dc0a94d798e1a1f04573cae70eda1a4a6bbc8cb124934ce69987da9aeb1e6c3e04d7384ca09e40054d7187962d946b5c3ab075235aa6b7c6690d7135b63bb85389ad712440054d6990a6253a6b3c3e307be1fc40e78829024d35962b8839301c60fe45ad8d6393fa0ef26b0c36306ca1f726afc47d0d8e2c4c530868a9ab30d746ac4d5d84b60efa601c3b31805356e1da8181082934565a38d15114d356611983149aaf09a451c4d55804e043a6a9c3a507d92a2e1d68a8a990b0ff41288c850ece1d9454383be990b09446424d5183b204f26a7c28f15e21aa46a6c8c91115352e29c8d49805212526a3c235055d35162e5860b0ca5350e48384dd128d350601a80d902b134fe3b187ce959b2ecc1f683ef055a2b32678c6f319e134f62838509137934ee09a8a189a730ebc1d8800a9a6f0e741cf87ea979b1cdc30789e50cad0e1e1c384f9179923a62b888e9114d34a61fd8d289a6b20c44814d338e461a8a698c9ed049221fc4008ae89a5f0e142374d2d9a421be44e189510f6d34ae3be85f90f99325e2b785b90f72253c48a88dd129211f43638b131a3a345c28f86f70de21da43ad85051782231c64b82530fed34a602086c50f060a3c5748c1707c60b641258d2786de2d52682c4211a0a34964ee8b689a470e142394d218df231c268fc365055d347623e86c71a371a0c3b2851e9a33100c059840108061b5c0bc8841118d345e28185b319ee1ee268ac8cb1119344e2b885b919f21ed2688c3a50795343e45b88de9a1b0eac1d4800a9a17159c5de4d0982e607bc0d04d07976611b2682c3fd195d340e46e89150d161a0c11d8765079e032c2914d018ae22d6a67fc437086a200a67ec51719f70eac3bc4c9982ee326267cc94f11ba149a67bc94f11ba147a67ac66913c527ce1c189f299e714142914cf18cbe31c2677c5f3179533b6398875099d7070c0e8863a925724ac3944ce9869224a2673c1c302a9339632f868295ff0e6c57f4cb98736046c65c4ce38eca1a9a670c72f0f421f6a66fc8c10cc21fba66ec67105561ada65dc277078d2c5648988db090e094c58a4875902201e43f5887506e232ea66dc12902ad336621c87ce880f10e4203492980f221d41b846ff8dfe12ec4944cd7907205e266ac4050802072c0bc4cd38a06147a668c1f30236055a461c46917ea29ba2e4c8c30b91333e22a83ee999b07242014ccb808212d2655c661195533262898778998f00f40ac4c8f88e6323c2364cc582f2100a661c3df184e0f82660c60f0ca932fe3368698997b00d412982da99770b6c10f82d8997310dc1f04cb7874a11541f64cb58be61f423dfc70d0f7d32ce1b782da996300ec0fa81588137026c2394caf872a30ea656c441087e2042655c2410d0932a62d6863a994f0e941e444c98992131c2934ca5899e149a651c847194314842668522993f140c4fb4c9d91ea180a64dc5030b12148264cc5030b5a17dc2ca4abf957e04a20e3c1c5038e1f425ebcbd703fd321e3c985fd190d325e1208661178227da64ac7230d6d324e4af88c90d45324613a83ce991f114c45e4c8d850a307a645c65f0d09322628185ad0a41321e21e87d0990b1a1c48d8919110623841df8769160d320e0ba840499030cd4197806305f61fa44054c7f88e611b42298a6e98fb2b9443d8b0e98f7232443f4c798cba1b0c3424c7381ba16ec6398b2698ef244c45a4c7592361a1a639c82f11b62c4a383c7190e0e130a638c24d0d0931be1d282db05b208ec14283cb07e2032c636c11302a931ae1f683f103ca) (ReplayFast.packedGroup 6 0x1dc47284efd892223c277dc75309b61d3277cc5b91dbd3bde0c281ba9deb16e42934ef3872a39ba778c26707993bbe3e883530f993bb60fd803b02ad3bae03c89309dd31e9c225831108253b9e239846d071e2a3a772c6f908fa346a5f4c7a117d1388646d89d71c413b8e35f874c969f236c5a74ee1871611ca76fc42b0df2095c76d490b8f4e242a76ec7010d293b6e3c78b9113ba1eea76cc7a9030a1052600c6e518013b5e38187c0976f0ea41e4435988e611b41ac80a1176d2efe28a8bbe9dab205441481289da71bdc2de87bc9da31714280856516953b3e127823f0fdd3b36307857b0ca52e561d9867104ba2e5255dc6c715753b2e361865d0f060a3c5a98c7b0d4d32561428c949d9306140de4ec786161c1439686ec9d8b16ec07485010ac62e12761c18512753b063b986929d7f01240b14d3187ee34c26c1c3f91b05362e1fb8d8a988f03446234ebd8b721f943c487b91292158c47285010efa17e44a788dd0a3e254c4828bd899870fec6614d31872634c20b4c78102d139a63608e689b331e146cc4def8f0637ba6a7c7831a9d39363c98e4c9557158c5554df58d9237d263ec3fd18f902560fc809492870ecc4a14e1d87fa38725bfc42716fd37961fc8de496a70fdc5a94d178f1a345a64cc797193131361d08c4c988f0e7c62349cf800a273a606c7091819062e3d4818a9d370dfc74d4b1f8d822c7a723c77f1c8d2ca63348b28952f01ec54b4e979d2e260a700c70d1c0130361328c0c9d7708cc15848c5968e223c462486390c60eea565c9b5159536ee32e85010932159423e86a71b76148a0b4c5650932140432e86c108fa1a1c488891911ca22e447085490966148c089802f019605a275cc30b08313ade38587c09af7047c2b58d7a9d6b245c3dd4ead87f60a3c7564eb3807e00e44064eb18902096c3434eaf82ce05a404f804c9d5b1b146a64b718ada2dc40a94d3b933214344cf44e98cba1b04342433b80d20014015801d066e0cec20a80ab09d206ac0c648d588961064116831486bf15842ba85690ade25cc4cf8d3b1331062e0c583b50012001426088d506be1062754c4211d523aae22489969d5310ac2348ea786fa2622752c0f512f53a8e1528d6e98270e246094ea1813e11ca74fc10700153a7622483ad07d93a6e1358c129d333994173825d001535be3658d6e9d2f0ff44c64987985e261a717c06906892fd65d98bf501010bae717804b05d5343e687851e9d2b17a43e24e938eee155a022c389008a0bba748c98d07f22642747c3f907fa25fa6d8c007003636c401482ef0d2e0d5c33482b49d1b037458b4e8b8ce20a7c35b4e499c92256a5a4c00916911b7617d86dc8a8b23942a24e898be628c2743c5150272157a742c02b11e12c36360865d16193a0e70d8dc09457006c00f8a2b07953a0627884b69cff11e424089bc9cfb0fc40f283ec9cf71e243f287cc9cf31524465876a9cef14042e280dd169939d600f82e49ce7232c48c4e7186ee11aa68dc7bb129e237448a8d1a9cdf10ac12b83c097132e24399849d0a9e1f6a033c067036939b637787c09cd316e47348b1e96cf14445b38e6b84be09bc0054bab91b6275c5d54e69922e1ef2733c53b0a72137424a44638542118c1f64e6585ce00741764b49875e2d22731c26b05dd2c061d78b009cc31dcc29e41498ad61f940a44e5b854a0fc2719ce5b1695077e2b883951c65030e06181de9c67038c2dc8e329cbf09cc1774e5989be1d520a4c77d029129461d48a50829317e40a44ab78872319a0a6c0dd0b8a2d2a0a5c5ab0f8505262808149029a052c72c8b5a829315ac2dc863b11fe240447288db156e05246854e5d9bee11a272dc7691c6738cc1e04e599b0a2ada72bc5391cab03dc005435f86be0c52729c44908d5394622b87370fb9393e3bf8cad102217f43e84e4d8efa047c21c8e47141a2a62722c3b1176639140404e4b81022a3c23881dd0fbd20ce41981509c93275c5394e47873610e41f34e45826e0fba0efc1df027d390e06f803702b1390630587a30fbd38fe337872d0d7938f6229861c9c770ebc15583f09c7301340b54e3782ce006c0b54e358d5e127a719c881137623844a78c1c9c6317146854db58ae61b1c6da4e2f85ce0284175496f81d2036c4b74e2d8b82286a5bec78916f92c961d88b2498c309cc130800a924312643be85690bf224843af876518c1296e1ca878f14b62b8238cc719098538ae0eb8ad89c531c4c38184c29c4f01042ba815899931e8c6644b2d89ce2cb2712c4230805388e3828c0c9c432d643da4e1f88aa11aa70ec2510732033c1df4e1b8f161bc43db4e198a461d9434145b18b6217dc31d4cdf8cbe337a70bc38906ee2ecc0408e1582620fca709c1350af22862708cb5f14e5370e2da8dc29c1f16ac3e24e0d8e5e29a2705c73b08ae1f72704c8571005381e1a583490d49381606983bc9c07091c3f74e018d9229f26ffc2510d1533d63648cf49bef08346fb4dfd87160b9a6fdc72d0cde1ada6fcc12b02c537de10180809beb19a4388826d0d2937ce27084929be3082c2394bf388aa11b42358bf306b52e7e3648b9e99c7338c2a24def95e20a3c3b386a49bdb1d7c3dd4deb8ec21eea6f4c3810e99379e3c586f50f6d37962b3811f0726038c5028c3a9bc710cc2354de185160a1c4064ddf83ce))) (q (q (ReplayFast.packedGroup 6 0x2de44418867117213c457082db05ae12cc1a4849b06e221dc4584c258d8e01041fe87590eba0efc440887f15f620044e18c4f02aa056416d82d71a42070c67445a18b421de243dc03507722ab438d851907fa1d744d58a931e9a176406d89a310f620d25bcc75d1236246444188b9077e12dc0658475170124963ac875d0a6e249429c4a678eba21f643e83ba940b19bc3d38ec6924b032c23a8a66806b1c6c1fe877b0eae269c5028997124a108401a85ab0d922de443f89bb1002253c5b487bb0fca1bbc4d18b290bae172c11d84c3008237ec39682851eba1d325bcc75d15ee0eec4c4823b1ea100d65028997124a10843be871b0a3234ec3bf8991133e1dec4d383fd028a0ee43ae8041006a268c2bb8da10a7212440658f5b03da084410c8b79021a044c1d889e517660ab41fa40358ef6269c364871b0aea24943f28621008228144cb84210ef6269c33483fd028a1d7401a83850e22309434a81ed16e6032c06d897b041a376201ac575124a1f940208a05132e10843bd89a70cd21c6c1fe82b70efa0ee43ab875d131209245708881137622e44a78b691bce1edc2de85af1b821bbc46388a90d261a5424d8475092209f4257821d0c622dcc01a80cf0fed309621086750eae1d7418e87110d261a54248823b04ca002c1dd8879137622444a78b6916fe1edc2de85af12f61bfc07a86d7037205bc2024925940a265c38d851907fa1d744d58c250bb23d344d180db083e24941de4c258ef6269c38d8e010f7e2cb62458a94940b1dec4d386690efa1c6c28c8d3b0efe26444cf8449075a1de43cf87a70f5226ac261848b140a138c3648692940b122c33483fd0eba14dc29e85610aee032c4d18041154a25ec08380f5001623cc6d58989022609245028ae0954b1d7421681f716e52916142887f10020b5a3e4cda307e11c6e1fe875b0eba266407187c913562a944d185710e36262412483bf1102238478385ab15251c6e52289990f9226ac3bd89a70772309411d8aad0cd21c6c34c8345004a2cb42494c2593321f244d58aa5134615c407183fd0eb61d741df888111c23c1c2d58c2e960f36d44cc4aa58f9226ac5838aa513112c1e07183fd0eba2c1a522c9990f9226ac07183fd0eba29144d18aa513122c1e12483bf0f9226ac3bd89a70eb622044708db5134a15cc58384751c012a9661785dd0b9a130c3cd8eb6948b26645228997154a2b061c28988954b15c41b587c91356038c3bd89a707fa1d6c124841d15ee2e8c440887f0b5616dc2dd85ad15f623844388c4f160e11d45528e0113492a962438c25190129164cc85710f9226ac071877f13220ff43ad875d08920eb45228bed1802262412483bf110223847078f06948b1dfc4c889990f9226ac07183fd0eb629144bd8c6911c6202441a4a4588920eb43cf841315c605f45378d591d391f261fe87c9084210b4215899712f626241c2877f132229142248bed126a130c03880e30eb61d5c3ae84db134634043f288e311ba220c4a78ac1077d136e2248bed126a130c03889430422177c0df81bb017a002c013801b09b529162248bed126a130c03889430b5616e44d18211037e06ec05e817d0016009c00d8a6f09b70cf41a2840f09b602ac55247c981c61dfc4c8877d0ef6269c1fe875b0eae1d7461d8879110221fc4488afb11c220047ac87c9008236d42b98b0f02aa26945d18b0703da070c08985b30b8a11d44bd8f5f148a100c4cb8449075a34bc23783f51ab20d5c1c7890c948b02cc0bc8a4502513d7e36487010e5a37ec34d874d050a08ec7aec36b05a13d6e36486530cb2184430484f509861c0439688bd0e993d667ac8db513493d663bd89a70cd21d741fe8c3b1376253c55e86ef0eb622044708573160e11d43498f578d92269a431c75d10c60b6a7aac5391ea700a469c4f518e222ca27a7c83d02f100d61fe875d006a037c0ac887b90f60efa7a6c99912f6179c4d54f4b88fa2c1a7a4c3a51661363e2fc8d8e9e8f04f42af4f45819e037c3fb4f2f8af23cba7a1c5b917053d0608f8d8291ab235420a4f0b9e160f0a704ce09053108ce11982ae96f707dc5bd4f3f84920f0a79ec53d0d1e00ac24a4f3b851e0f724acc39b12b13ce60848ca69aab31946aa8ca69e6f17e454c8dbf0c753cd6089855e9e6709441fb82d697a30fdc5e84f31815e0f8a797c1031ae13cb636782711bf92ec61fb8bb09e570e7c08b83e29e53224c4434f2784a22abc63c4f25839e054a1f2c8e110c90f761f2875d07b93c8e43f89bb1386253c5764f2185560fb254dc3f71321250e0038a9b060e249c4a188d29e3f21ec0a949759b6a25d25cecb9d0fa13c763cf87c09e37035c3f54f1381c625ca4a1c007153601c47898942972b0a7c5ca4f1986860cf4377823b0d09242e18380071536242c4a1841100e205f453788d291e7099438e88f29e2b1e2454c490b9e2a3c4c052890b03c229ba485c307000e2a6c0dd890b0bca130a78bc393168d3c567898307000e2a6c4694f1380d6298a469c3430e2e234a788c7c109c61f0a5b6c03f16d93c3e0dc81bd013201d24acc43912b12a9e4da89d7154e0ef2786c3a707913c2e07283969e1321ec1e14a9b830a1ea45408a9a9e0f038c2904b1581c22c52782c0d1187d3c0e3f5885505313c0622584109bb32e04347848b1bb134162dc8d049dff) (ReplayFast.packedGroup 6 0x1b2c1c5873317b63bec3ed87010c2a130a0d9c02d054a11541f687710365218e7ad87d7805a05144cf878513220a9422a83ed07e61dc41d8813f03ce1f7a3eac7a1127118d64e2868889ef128434b44db9a721de2062c5150ef100b64c1802d0c6a03147ad84f70b560ee43ab875d134a2ab426d8455089e2a3c4c889970f0610844d383bb1376253c3dd86ef0e662f8a26dc5ab1c82136c4cf860f153a1f843d287a1132e130c21085d709b226640718ba30ac22f3227bc02d1eb6031427b845508ae26944c889e50f0a267c60c8577160d13de0168f5b1c82031431a83b9134a2ab426d899f0c1e2a743f087a109862c1c3b7860f0aee218c43a873b13c9136e3c2899109ee036c4bd82110eb2010436384db1236348438dcd2f1311136e3ae888310ce27ac1dd82db13120dac26d44f78f0a26443c089a71c821d643ae83bf10fe1ccc0d989c30fc21e8430984c3117a13d477d87510d7e2faa062c02d1eb618d43ad875d018a038c38d87a50f421e8c4cb84c308421f543eb8457151e279427b86550cae16ac2b08b848fab18d40168f5b018a038c38d87a5132e276c4408afb0ede1f544d38781133e183c43a8561093e0104636855e90eb127c2ab47d5805a3d6c3ea860f0e661f823eac635005a3d6c06280e30e361e944cb89db110223843d087a3098614640a2899f0f0a159c68589910c6216ac4bd82110b021db432986590c261f5427b849d10ea1af238dc0c501c61d5c3ae8a1d086611542278457151e26444cb89e50f061e1421089db134e267c43c88810c1e224447087db08061ce40b78a1f0b561c6a50fc60f198213dc26185130b51287606280e30a32051454e8e410fbe1f744cf86130f02159c4d386311c161ce44bd89e50102130c2ef84f70b021962062c145133228744cf8d3b0aee03143d087a3098612842eb8da0818b15dc3078559153a115422c8457027a27940628c191a8a24e42eb84c2943b1e0456889a680db01b40df46318eb61d743184875855a020231ac02d0c6a3d6a431c577167118d631a89ab134a3d7458346a18bb214342bb87791eaa368231ac035135a26ac7ae89990ae6038c01a89ad0f320142318c5c5085a2e12250c48b09850f6e2d58b6883671ccc534402d806a1d6c3ae89ad134600b40718571029601046da89a500a226ac2dc8d01154a2e14471897b084220244cb8b0f03da2e620a5c75b0eba1e643d289ab132e16e42108b8480a3052c3e18a1d147a1c1c4c485d5085225ea016c9a3006a26b40a283b90eb21d744cc80410aea287c4d5802d134a2ab43638c250196037c06d80cf12f601443d287a10f46265c26184210bca0eec5c08c6310fd014601a89ad143e26ac3ac875d1ca201441dd8863110221fc1b58afb1002270c16b8d210d0e1a141428349131211d4377887502260f6c4c8845514d20fd4697872f075a06cc4784051884210ac4cb8989089e37dc697402d934626646a180410aea287c4d58035135a05143ae802d0eda1e943d087a3132e130c210870f09162dec34c869312f608ec35f86c90bca0eec4d38b81137626d475086a10196253c2508b730c6a18c45b4402d806a26b44d18575143e26ac2868145005a2dec4bd8051134e1e0c4c8845514d21f7c39786150986122c2f28b81020e03d469c800b121719b43bc40519ca219a439986c90ef21adc5348d46805b10b4210842b12f6265c4c4844f1216356c0058491020e09e40378b81005a17942e9805109861c244f94a1f806a26b43cc8a1f143a3d944bd870b16f610a44c44f678f321f0c50e85d10e0d350e4d18035135a05141dc899f0f021e142b589a713223d9c4d58583093a1ccc5cf8a69134a2ab43d087a3184a130c0658d429ecf00d44d6878513221e044d3879914d21ce47b2c7c31e2217442614f638e1a1f02791cf23077506ce0d989d89ec30aac5104f5f8bba17342614f5d8f3217643e146a18d8a1d741dd888110fe22e440086a109653d6e01a89ac97e72fcc5344b7b8eba2dea0a5c14b174536966d28c7e9eb317547a8c70b098526a60e78156934326844d44f4d8cd209b434b4f4b82260a1421983f293431e044d04f0784560aba763c7990fb53a86362875d0776220443f88b9100212d4350c6a105ad377e39986b69bb315cc7a54c639386318a6d1c113143135266ef85568c0f18fc2c4860699d31bac11c4c81929e280a5bcc9c707752bbe0da81bf0b3a064253bc071067a2fbc01381be94cf1c7413c848f0d3524966308aee9163108474e8996806b1dfc4c8877b134e00d44c182a5028a1b341c589af1cca3a84025487b8a6e00a429c48778a6e14e453b8d488e371d6c2b98f0686e3028c05482ec806b1df438d899f006a15dc43b89a2806b0dc42d5887b006a26941dc8aad0efa1c6c28c8d3b0efe26444cf877b134e0ff43ae86c7008221dc4d185d70bb6172c261897b0e5a10b41dd88630ffa21fc1b586ef0df220043a88be313120b5c32182850ab204ec5d98081060a0da243bc3710b5621ec01a89a507722ab43bf89910e360ff43f28575184a299c06d8421085625ec4cb89890ba617942248bed098521d6776815703e621d226dc42d084225ec26d899686e300d44d2871b0ef61df44cf85191a761b1c020887b07722ab41fe81450eb21d7449285610aee268c61280cb0a7a11d4343891b1232)) (q (ReplayFast.packedGroup 6 0x3d8226dc1810191026e09a85791b3e002a021c0290d2d00b62488ac2803300b44b9801910ea269c3bd8783135a264422a813507de0fcc3b883af0fbe3584158861715ba020200cc02d12e60ee400c89ab008626b426d82130416085c1028ba3151e25ec39d8e0b00a21f8421687710ede1e8c261861b159a026c45e89a51df62f9c35f86cd13062a6c5568a1f08ea11f45a0899889b7010c1becee71359026e45e809a86b30a9470b409b8e661b24583874d1df62cb2028c7a117a5010e00c89ab005a25cc3ad87570eba1dfc3be8991133e04d45c48beb132e108402885610af215ec4cc89a30fca16e45b48b4b1292032c4488163013610cc5d98403008605bc69c83f105562dac005409b97d611b2028c02d12e61dfc4c8877d133e04d45f58ba502d638dc5d980a1014634e41f882ab0016145458e86b30d5e1d4a00cc02d12e60ee400c87991c162e8c02889a509b626443c2899f06fa0d642b0847d0aaa11642278a8f0bb2032c0748c2512f604bc04d8aee8bb31d6c29188e311062d4c2ec4359805a25cc00c87991c162e8c2aa845906b217664c18baf08e5153644088e116310d66016897300321e647058ba300a2269426d89910f0a0ee41be8555151e15343ae8a9b155a17641df80cb06b205b22ecc87f13861a822a6c02d0a9a25ca2aac02d12e600643cc8e0b174611b21bec99f0f32266469d857910ee1ce433787dd0fb61de42278a8f0bb204bc2aa83b7046a0df22ecc5790f32382c5d1854d8bb205aa028c66900321e6401689730772136c4c88785133e2a1c028812f18c62e042a8854d0aa61f7c3ed8779089e1ce41db82351ade26740748cc192f617a43e14c6386b201425c0c4db13221e144cf802d12e60144097813302da032c4ce86cb175e2a3417789f9804e002a4ceca87005a25cc00c89910f0a267c4fc89a30f3233da028c4db150e00b44b9801913221e144cf86690f32382c697856118c611645478c2500a20fdc4c186cb00922ebc5c082ed151a1f64359899d0abd318e4c88785133e1e64016897308e21f7c631861702c62ebc0658cc1130534be26d8a87005a25cc00c89910f0a267c4fc89a30f32382c0b581670196318c547804919ef260c2b78cc195360142631c4710fbe028430b8080950f00647b3899889b706cc00cc02d12e61d6c3ae89ad0efe1df44c8899f026a2e244cb8beb18fe136c4c489a5083a095c63185610af615e44d1899908fa00645d98c25150e0f02631c257005a25cc3bf89910efa267c5c48997083a04d45f587590eba2e940b58e3702ce10cc5d9802f009234e4065898307e20f04142887910fe1b1c448880113861a1455a832105a92fae1098bb317d62e9226dc02d12e626b43be877f1322136c28c870d1c021b24594802b1a72124c56684f9071e1d52612c0cb02c61766050847289b719a44cf8135133234ec26d85790f3a2e942ac85d91c793066216897a96bf2d7c3db4bf38f4618543f14beb842608140af8081055a0fca5f1cd391e42002a5e6c49104f21a624cec5130a2a002c383804302c600a401386988033269401689730efe26443be899f026a0ee41f783f31a720a944c18aad0d422464470899d163200645e4c20b12f500662d585bb12f603e40df801902c52e961f783f31a720ab471b8ba3842608140404b998a762e5600f8e66971304d45454b818fb6153c35a49f98c1e3b1c39c873b13f23d7c7664b7b8d9a37a2468c9890e2e234259cc70f165b1c042614b078f4618543ed4ad18bd225ea43bc7990a1a26fc43b4ab19a7614ea552c71d0e12130a4bec16702da04cc024808092ef25dc7ac897c953b03e4076800a94eb1d2c054c0a90e99136e2a089991a76136c2bc87790a76040469c49e58a8216e44cc8d3b0af2279226dc9991a76124426d4a6985561ae2232c465151128f649c84a0943f1d643ae8ab0943b010c0b6499d8eb611f42b7851e8d431d644ce45d98bb21a845968da093cb16ac2e08539136f03f44bd49a193ae228a4cec6c718b922c667b88a28faf26843bd877d133900d645881b3135500b601683b91d2200d44d684551d2e118e1c5846a829734e4603800a805b052c0168035135a1f5c43a89a70c1e1e0c4c884550fbe1dc42318bf513ca0e2460d47d7829600d44d6802d0fae183c3668733136e2a3c3f049f3893a1af2318c0f51d3d0df639c866f0d7906ce3cc8bf2829706cc7ad89a31332038c2b8814b06fa269c3c18bf313210df67ad81b31332038c4d1857102960df45d185ab0b721f0c4d5437d9eb606cc4cc80e3134615c40a5802d0eb61d744f989ab0c623404210842b12f6238c4cb89891106113c5ca8d5b06fa0efc005823b00de0cf41818df7179127ce7ad81b31332038c4d18a1d134a1d6c3ae8dd911c6220c1df823b04ae262453a844f151e265c20f897b0e2a27ca2f4c5d50bd2130a50ec0e30ae2052c016875b0eba1b2c3348ba500a226ac31885b912f62e146fb84210856265c4c4837d179106ce0d98f5b005a269c3c1899113630e2c70f48b1885a3aa4458897b054237da43ac99f0f02269a431c2a51cca34e20d9c8631eb621d401681b307720e2c36687331df626c4366873307163bec28687dd0fb6113c30a84c30cde37ec3bc8b89053e0edc00280bf1ccd21d601686cb10ea1e843d184a109861c3c53e4875805a) (ReplayFast.packedGroup 6 0xf8a7f1ccdf0d0d3f861d082f715693f7e14d82389fab1e9c7ea4dcf99a6337c3438dcf0d053ae63d38eb89eeb13847ba480b90161a524d0c5ab13413da612a83c28f9b3da43e64fdd8fde0e5c1218ae099a716cc6694c9d908e32744fc4fdb87be0f84149829116a93f663b38688941f15ac5074fd7874e285c7c083c69417047c2b585f914153e3604481a49b332df406d8f8c95671e4c0b985fd15663892505cd8f168e282c6cc48cd874a23327eac6e508313f4e06d8b449fa30ed40054b45968a0f0a72ac10b1ca93f3e2d78fcc89a32af44518de709a217227e6c6fd0dea231a7e5c7a712713f262d985031695233650b86a0900f201c46684f281870eb406183ee9f8f1c3c3494fc58f521de27e1c7a9094137462fc8ce2903f180c40f88f49703047c5c04c958efe32525c0c9d111ca3742061c0c317013f0606d893e81eb03d429c4fbf820e06fa5ceca1513a21e4c5ce8aa89caf37a429f4dd19ba22d1a677c87b1cad03d643d80f500152fe63c4801910f226d450a8cef17f130f61e783c7075230f2708c6f91c213b763358edc9a8703c46a14fbd9f7a27ec0054fbd8922040429f46c98cd21b2459486930bb23eee015800a9f731dbc3d387a9094214da773c0391dcd3ede6c5893d17a128760808a1c9c8317942e98e409f6b1b0c32e8687122e1ee27d9c27b07953ec637b86829f5f30e43504fad879a010e0218bdc9f57070c0e3876307c13e6e54e8f9a9f5319a40628d769f4f28544e881cd03922acc1f04fa5831635da7c4c98312e63aa44c64bf98efe2fe219dc4bd067539461708e5084b3036412c475d8b8a1d7278dc0eb1e3526763f2899c94c31b04530495f8efe257a60fc783183d2d062b18b40867701ec19d4da78032369a462c785118939461528f8884b3120412c45f58b5e17d2671c78119c52fae3ad8bea933b10b44ce495f88723942042c78112bd003e042800e955710b45554d2f8f0234ba543c1e5150d026e286809a9b6309cc6d84a5b884a296a0efc42103bd24fe00c893e9ac70e646b14c1f8d86307a5bec7e516f915561d7855492ef138c4bb4f418f0a3d026ddc7811b753b6e2108eda9b0700646c14f7b8f023dea586c78116193d363658f4c9e2b1f9478a4ebf84263afa479c66d11e523b600c88ec91af006446b4de989c237a2119c35d04653e8e3b285249f430e641de4f9f82de10527cec13b01013e6e0df806f00153e662e186f70f69292638a8f1c909f15944e089fd149120de0bc8837109d3e5e1c98c3a9f2b15945244f93830a06da7c8c5ff0a8d356e13a8b769ab320bc0aa4b81875a0fb45c084110f4e356c6ac4c6f906221846374f8f80820b627c6c9dd07853e2e3b286a49c8339043d384c29f130a8416e8c758ea61d54381873c84b3017412c8037002e31d27c3c01b05c93e16580814a9f0701240b64f8184ea098c0054f7f94ae0f227bec6c513053dee28085651b0d36ee3608dba9ef302f420d4e6b9cd6260a64ac9d1142a256464a87ce953f099c54f4f778736265a7bac02509253dce61e897a9d8f2624763897a9417282c5594bbd84f22ef27b8c7110ea93dbe28a81390ab13b1e4a18c3c86c311f476387b480c72fbc2728be706c22762007c00f00c53db61d3841295df1b1c5774f6b86a21a927b4c7230e9d3d9e3cf87c29ec30e5c28589f69ebf094412486fe9ebb0a1401782e89eb714144fb4f5989ba06f2561c7bf158638027aac4830a4d2d3e4da8b4e9c7b0e6471e4f218f2217dc3e84f0b899a13443454e058ede1ea43d38e049ac7035c6b18cf29dcf00fc6f040ef875603bc1e549eb93d627745394ecd8fee208a359c3cb04e21aca6a5cd4b1b413b1e4a7891511ba365c28f4297843e0a5a761c0eb090e3b0c4fe85269c7b035c71e4ec381d6357275dc2fb18b13aa65288a571d430f3c1e483ab1cd533ce06b8cf292bf25844af88c91196338e2b486c50932338a733c4131cce106274fc729117e24cc27787f88ba317442504bf9910e256c47688d70f9e044c142872317f130fe06b8c3e9ccf07840c64c9181fe3242728c79312b228343e849d5876a2752720c3b503023ae42614e3d8a0a2e1260fc28f183d34fe147895886970d241a58d3f07bd2a161318a849b67094c6d94e179aee0f3226dc0ed09b5382e07489c09c0b128429e4de9804a125226dc3b5025e136a68fc6b90d6a08ac68f4c25811e30926d9c4870d0d367e14588be9aef09ec133800a89b7145426d4d619cce00ac29d4d5b86063aea6a3c8b50965351612b83c29a8704040054b798ec61d7c5bc4d2f961a15a424c8d769a330bc411c4cf7839e151a596cb2d07323812553c5c1154d32d632e86c31a4132a610e82fc98c717e42a34c25812618f25f8c5f71951215639286a4852b1fac42a829497d713fc3b08cb50abd2f4e3928c5094c3197423e8a610d0d2aae0748ec50ec62aaa5dec71114de0d125d2c9b511b62fc25c0c3ad08260fb45b5c35d1d752d062dd80e917792cb67678f0b07752b0e26e8ac2960f18742af4aef88fa244c46d8bdf16252b0e700870d092600ac5944a8780f6076c0b18a69803a013252bc0ef01fe002a50fc25108fa36ca4fcceef117e1f324cec7891c5921de2878ec28ebb2e840748a568eaf333468c46b3879609bc73346a194a20f244fc83c68bb319c453445558012)))) (q (q (q (ReplayFast.packedGroup 6 0x27ce4f989a696d71a745b54925924a269a3e4c7c9134d281650289a69adf35bc4d34e3f9c7e269a67accf5134d37d66fa89a6882f105c4d34a7d94fa269a6d5cdab134d37ee6fd89a696532ca44d34e019c02269a5cfcb9f134d2b3656689a697b72f6c4d34cdd99ba269a4e7c69d139d2b2656489a685530aa44d342ad855a269a151c2a3134d1abe35789a6853f0a7c4d342ab8556269a39ac735134d1cee39d89a68e731ce44d3472d8e5a269a338c671134d0a9615289a68d9b1b344d346cb8d96269a368c69d0da1279e34e89e685631a7415842b58d3a0ad235ec6bd134d1aee35d89a68d6f1adc4d346b98d72269a35ac6b5134d1cce39989a68d631ac44d346ad8d5a269a337c66f134d19a633489a68e7b1a7439e42b38d3a0aca24fc69d093d26be4d789a6a0bf1c043a5505d87161b3c3aa4feb8b663faa82dc41f1c15066e0cd8156872f1fbc1cb4c0f8082303a6aec0df1ab922760fd863e872f2274218435188560e5a05ec0bd06a141660f28e36a0af324c236838914c5415637c87fd16c227b2829c3670e792e9621685c5174928063cc8a0084430eec3c9822094e314bc29a816c8913022c25a40158b7229c2009c489002600541e0415f9746057c52f50519c0623020d3c1a71e01413e239846d0706298a7e4c78d1f9141361ca842107750d5677f820d1bee298c1aa4eff88da390423949eb885627aa720c38f14c536662168d989b7339040dc4add9b720f0a232c38b18362b745d18eff08c9397e0238e5e9fe30a747f84f698a1a15e429c4f61872a10126e0c0191ec10e5e6e0839701be3da2825c57500823f4a521c3ab148541263c685af0f69411e00e80aa944b1e4c5124e9f8e5224cc2fb85fd1d3e22fc2de863f03f61fe2631c11f18c53f5608d81ef02a523562b28ee480870f3c1e38775008506be1d38f0d147211340d78fd511a941160fa81a4a0870e9c598435586f611aa137c26f02160f3a19bc5bb14b90c5619b835506294046239846d08a62eba805c8dd20213f3e126900a9f7f15bc7724ab3887a2aca4ffc40313fe1eda7d0c06f1f7d2cde3dc8fcf0f6d2be648989d715f1024e0fd803b0c7e024c16d4b09819e3e8242cc66916110d462d18b36852f047c07183930032236447189d111ca220c4048f1707c62e9c1df815502a63c941a8808b00f2126442c8296a08300641ca879313ed3b5e1398044966b1b344318b349d6b3ad465a4e399526292e5258ed6992711cc235821314c5317e64987d30eca317a614c79308062ad40b98175185138de71b8e38a07f084c2394e498fca392478a503da0063ad637c8eb4a0772ad44cb4ecb87ee3b2a81ccf15085a256c81bc9d716f940d60818166a06714242838d3d1cfe3ec2649cc930fa5151612b842914ca0f0423c848110f234f42a24fc187c60f7c0e78126844340340088ab508061f3c36c82210162000a10fd00d002210e45548959156a1f3c057821f186d1ace1d580f70d6535460ad80bb1aa1289e51384109e4706342084b799d22047c7e042bb850a235a14bc2bb052d2d7e7918b790ece2d7a354c28d0d5140c621c8b9c99b31e4c66c502f822613fc2ad502d8f1e27da4f5c7e513d540ae01e81fb02ad40a621589eaa04f036c6bd50258a9e1272112c7e50449408e11d83ce984303846104f8f8d8a3e3a759c4990d8a0a3c1c98019077621e443f89d1123a200457883e30d4e2ba4220843f0242199475950119206283a765cb5310fe270c40086c704a219747658ae9094a1a1a680c6f9163d299653283c091d3092480842258b721dfc3c485f90a02282c08f88e9114e110421f81fb11de239c408888f11b634040708224a04307dc4ce4fc38f4e3f0a44dc89b0861407e3c586f10f69307646d89d7183940763d38778a03717e42a54bc384920e4c1fb828f17862b8268cc39b1132223c1ef8401050a346280cc94300e201ac0378a6300162a0476c8940a02f10f420181cd0fa10d8637c8360a02b0e5412b841d0775404e185892706853c066fb83031e01398673086989e8715c47a1501180822d12807c5970f85403621d8401069e1f3a805c1f70b82108c37c878f0f7625544248873188a2724804c2f306da0cba6bac7031ae9401e25e84c10e4140161c98ba09b83379c6e050038d8e3482800c0f716ed3dc63678f70980f0e946034fff83b204fa7fec9170d150646288850f03213fee13886cf05dd07460e888ec9dd7094416d49a9838a26a2395ceeb0e553fe6387875496e3047c5b84ec98ba63b227fbc78f132d3de61da8f789feb0ec46034f518e3e3d4278fcf1f13813d9675b8f649f8f12847e34ff396d227744ed4ff184c20b9a76bced71ec90e5e1cb83bd019e3f727f7c6f91fcb095c2744faf9fca2702701c25b1c053d5641781569c6303747184def834a134c3dd4d1593a224746f74b81931a260c4bd83a51f5d16de2db8f54931f0e4c1ca898e918b1e145c042278f0a1e3c2b38501023e0e6c1f08d15118a221c44988db0802089c2014ca38d12121c3f648f589861c163828988844f164c0e686db044e181447a8dcb19453fb61ca8b849fd7140c290423d847a0a246264fe98b760682792c1c51e4936167ca8d851ef508966e58d37044a21327f3c0e31f2e159c7f2c11f1e3d2a965528988944f168c5134fb3820a3eca112c759044a) (ReplayFast.packedGroup 6 0x2d0483849cf939e26324c7c3f107de1144158406d939e26343838a95215a263c517868d188208ec3cc879d0f3e1dbc3b8876d132e26641ca856f00da3a544bd841f0b760f044408afb11c236545a0852712e6267c23a8af3217e38d4349406d8f361dc406580e301d225cc4bd8acd041617a4036498f952a273c4c68707145e1a34620823b16561e7c3c38a9b131e42b44cb8999132241c421c856f083e41dc07485bb1d8a21e4440893f1c7a27444488afb11c225642018d950a4e0a1c0b9847f182942fe5888453160d0ac611582b0a17b184432a50bb89ea1962650c005001209f2517ca2f152930b675182a5164a1272517c9830d9e1c1c3b68a2f0d2517fe2808ca10bfd2b9e10c8bb2939f42ec5738c4104ee099c138823b165635dc4c18989148225cc4e7899107f630b46078f56985b29044b983fb0f3e265c21c839b0ee20f244328afb10ba224442f857301963dcc6588c2d1fb5273e65389cf1ead42ee346899895cf2b9c383c79d0e0d31063ce879b18821e743cd876d0d321f1426e84c2932b0fbc0968be292db22f4238471992b20f8c4ca896c8d1b1e743cd876d09421a3438386988d1b2a542f1868d0f361e742508718a173064c086468d8d1a1f12838ce9512f51c663cd876d0e321a4a2d0d071191d167e2cf85a08b4b16942d38778a16f183c2bd8556a16b082404050b388b2184c3f050b184e203ba857c21702cd352e2868d4a99c3183c67050ad8bba1f1282acb2b0f811946328865903ba0864825c081117a1cd43a94e9f8fca3a7a759c3f71d653f6e211907c973b1e0c7ed42258efe2e720a4c14904490a5e1fc829696f30ee45bc4fd387fa3f4a21dc781087540ae1249054a02f0ff482549ff8f1e27fa806c79320193ebe3c990169f570fe47d74f1f87f23c7a0e2c1c51f552e162168b84981f1b146074fc7897a3f1a505c78514153e9e3bf8fa69b1f1df46c74d878f02361a6cac3fd1b29409e1fc9026a0371df480d4fe78aea40aa7cbc3f91fcd33663bf8cd8944b1dfc5124f1787f23c5a5eac3f91f2d21de2e9887693471b3c5ea46218ef626b22bfc6210afd161631085848437188410d45ef8c4217ba2f6c6210bd917ae31085ea8b0718842c144fd8c4213f230ec6210c39186e310861a8c33188430c46578cae268a32ac6551345194e32989a28ca319444d146598cb2268a10ac2151345086610c89a2840f081c4d142098412268a304c6091345173e2e789a28b9b17344d145cb8b96268a325c64b1345085e10b89a28aef15dc4d1457b8af6268a326c64d1345192632489a28c9f193c4d144fb89f6268a323c6471345191632289a28c87190c4d146118c22268a309c6131345183630689a28c17182c4d1460f8c1e268a27ac4f51345175e2eb89a28bbf177c4d145dd8bba268a2edc5db1345083e10789a28bc317844d146418c82268a2bec57d1345084610889a2921b01fc03d890ca1570e2c64950a984da2162853c56b214d31ee6c58c7b183d429e08f854a93d310a44f4508d87220e543bc87a9132d41be27685bd0c7d325621c8c94a0a3414437f4fd384a210b47e94d19887234626adc10b1ab5249e493833c86ff2d84846437386fe0dcc040415d97460a840ae8a5e935f41bc4d74db9830236e2852c89113a20e6c1ef8401050a0bc41b4421f872a10843c7801916d23fcc43e894913a2224450a821ea147040c1e5419f80a6067a850cb2508a20ac284fc9d711b610bc2e28b589bfb097c14f86cd1bf942761d4825f079540b61cd902c9f07084c7c1435786ae3c1a84dc213159942663b883eea12f0c440404b8581d217145c250958cda002a849cf570cd2377a848c1311c6d423e21089b8a11b1ff41e04deb885e1be423e86c70d16246448a88e1129e37ac292508b9f7614ea844c3fb1a7d421e1aa8996a10b1714772452b8a2235dc29550838a660f2a838d0712103081445e4d5598ca329c0139081139609fc6aa815b1c7542067ab8d78a0ff1ccc3ed4e2b8f3e394c2248ae308da0ddc7154e759f7639d283ecfe1081941ee3bb8ba3042611445445079893e384a83bc395083e0eea83ac49d0d7141ce5318414a0e3323c2358451174541be59a8049176541b65d9847088cb11542324d458852351215dc433057541ae20f83c099e733cc0758cdea0d3009c0864c5f82063da221dc79308761c9c62f5067885a2df27efc4491ca62b66236835703b22b6279fd04f19260814537430d87660c347ef4e6780120c1c4a18e66985317e48104b1d94c6020454b846894ef0d5c157440d884630a2205c4291e7d0cee26c84e300de05f40d58a6f14ee0d142058303081e103419d8080838f17f40e3863a960f2c7409a857b160d419606d9063885a27026a4cd490ab50d463c48350a0c31cdc22b87e0a0a71714074842d169e0f0444089bb11c2253c5accb590f752d3e3b187691699269e5748b4f10bd1a7634e905290b321644d34b35966a269a6efcddf134d030e34e80c2992b32544d34acf959e269a5fccbf9134d31d634e8c749f533ea44d346c98d92269a745ce8b134d396e72d89a69d473a8c4d34ac39586269a68fcd1f134d38ee71d89a686b30d644d345558aaa269a43ac69d10e9284e50989a690c7218c4d34b7b96f6269a3ebc69d0fad014602889a697c72f8c4d34f4d9e9a269a2ecc5d9134d)) (q (ReplayFast.packedGroup 6 0x1b340e08da90702263400c91011d32218c1738b35132e2c9461683f1086611544cf8c6b093a269406389ad0d761e4c39187070bf2160c3e98d6112b626642b188db1f2907064c186cd054a07041d28e5b1cfa2ebc1738e6b0176329a0e0c98913061b34152887512e6263400c81c122020e2c4cb886305da0b9c7328b35072a00bc025843308aa020c4d685ff083a08ec2868b250e0e31840058575134a08c42ec8cdd0f92125c391862d0782032c6b0462d8f2621e44408891142a22e455a87d305e60bec6288c5908f212ba2ffcb49093a3a8c14141c1931a006436682a512e626642b191010716265c43182ed05ce399459a841d072a15cc1f8802f0476012c219845502260f0404189ad10f222043c98891142a2bec4708403080205440e082f305f61fe447e89330e521f3c3e985ff193618b430148b7968203a4541487581fa260a42dc73313e51f5e03d8a588a8b216c46344ad8e461ada232c17702e6288a1ccc0f1146d0d660238e62852b1e24719425d88a638520b5c4790df631da0afc2170afa05b20aec39520d503f60ae823b06b2127c07e9079026a2e2452f901114d6265c5d1816b02c615842bd80cb004e266452b8a9d1a72002c7c2898d12f6333c5dc80c11d0e10cc2298019072a107c2dd89ad01062c1c2f983c10f26161c43c88811122285447084030fa6149c0b987250e4e11dc51140fd82ba08ec1ac83d1056e442c089812d02622ebc07e856102be267c43a8e6b0932263463089a50cba1b040b489990afa1194005821d04ba262460d89ad0bf2406c69788e711d6244c45b88c90d0a3ac425686a30de61c9c69e8a5521560a544bd89970732034c0ba880e88cb151423289ac8a8b05741358989001a03f41ac823b2216044c2b08875133e04b463089a502d226642be82b71cd6263424c815f02622ebc80d88ef11322954855847112f6265c2198bb3072a020c7ed416989322e9c739815b8cba1b0462e40fd8a8a03f41098bb32216056c83d812d02ba08ec1ac899f15122c0469c8fbb04e614ec0b489a48a8b057400e8049176634e4544416982d2266207ec70702da442c0988baf18360d643eb815d004e032c8858131175e04b4089849f04760f4415b899f06be39ac00589ad0932263410e825d04c22a342fc901b1312269435f8d8511ce23ac32e8d2f1332244c46480fd0d0a3ac4351897b0daa1c9c2a283990529442e52f8ba3202205ac3838a5f174640440b1857f14d6350a808c15d05be01245d983f282bb4044885815ca23b256c5f5511b9a862662730c5c5183926be69c8acc86b30d644d744cb84e6124473044ad899e132c2564207842a081c04051198a22002a88bc9d117a11a7e14286bf0e461a7c8765115897a13d432a81e90c3d444e6208654a2230dbc5eb510f8cd21ad2886c37b0d9a0a8c173463ba20a07f431d510b86ee2e8a884c1b9004206ea882d1050c75441e3348694a20b024431b5103842e11c2383c38b21aa11aa0a9c1530e0e0552877c6f921dd2c861fd824d196a2c846075101854a3a7287fc4f5092543f610c820901021cd41518a12818b0eac0624db381b232c23afd01f19561ed43af86831b66120c4de4e2f870638ba87dc7fd1b1506ae0d58f00a1f32a0483950f78156020287ac887198543ce1fe90f188563d0a625c253189543be12b8b5ea1db19a435b4b6f80322dba875c77707563522874c2851bf5439e3819054a1cb10cc5e850e3800a03dc24a853c97732ecc5dc8bf486f30a8c1bc403180620b6a2c9c4390f260e6c00187ef080e2ad441d8593083e05e2870c69309ae1d2a86fc5ab0ca943765318412a1b31a543a68365173541fe305907e9bf301346fc4bdba1b22f6a86dc65b0d7943663998efb0ea61c8427d8a8f00a1435e10486110cad26e621289b8952f020c5ce43158b9a16145da41d7874e11ac2368baf152e075c3d384111472294418a50d59766086480850d391223f6a868c17502ee26f2867c49d0d6936a613482a50d9a36a2866c47321970d1419f809914fd43260b08472a18f29bc3a850c58412086404047bf80da1efa57ac66904e21b2c57a50c389f6195a7b1c06d1ec5349e1478041181e3e3c60b824b06da349a860c07d09f942fe2198cc2a15b08442374f978fca3e5a848c8bd040a11b24e2c9c51fdd41b627d864f20d928a6147839b07f6303c51483de93bf1e3c4ef505f8422173c32a4f5f802208fc7af86d71ec210040e580b10fd9412e5d787529fbf10b47d54f97885a170443e4f13a09e11ac10c8a629e1f3a747ef8a8a925b24b43944ac380da2b0a762c6690e5a3b7456287010f4e1bb45028ca1045a3eea74ac07b21212e563c78eb496cb040c6b0816d172a2d926f2c5a30c39310610c8209209513de76e84f6982b05d406681a096370e943bc4b0b8e5a417a517c219071e11ba4e7cfc70986060c2e98f0e931f00641ca83bd10f2274465c8b1b168e3e5c6f284350e0f022c5eb468d8a021594290406d952a28bc3468707188208ec3cf90ad139e01b474a8997133225cc4bd841f03ee31f22b1cf13133101b64e78b2b00da28bc620823b0f361e7c2b18a9b132e264469f8887136a2d4457b9077019626244bd80710bd22c2a2b1c9cf0e0e42b4595806d0ef628bc15b8c410d1a1dc44c78113026a26644cf85010ac617e42a388e711b6) (ReplayFast.packedGroup 6 0x22de2e08a5c90eb1444286814290471d9481947d78a1a15dc29c479982363e9c2fe81d48f23407c3da86f7118d1e3633683b30ef11e2e3348f570d2d1c1e50885588d431e2c3c688c08d3b1d942828fb11b9d192e1cf8f30872f0e741cb4621873e3d6a2f1c5c319490fce23683f308d5132656c846a87e7082445e43f18a1a3fd484543ed89f619521f5c3af12150f6e83090c50ca90e063d08e0c866f15dc6d041fd8bee1e445f88eef220a071c0fe43158cde4072172cfbb11e10b861478b6e854b15f48574199884a1e3c3428911123624544488873129e101419981990f750a7605a811f0a1508c602e805903670e6c83e40459306285c5288e6b1caa0f3a01ac9830e0e06cc4c18035018e01144cf82851e9226944668ca71332032c6dd404585ca06cc1d28983006a0a842ff80c7177201144d58c6505c20f6c239404585ca26b418a89970f2606cc1d289831772020c0638621077200d414e828510ea25cc3f28045047609a41388e6b131226940568c07046229cc32e86f9086625244a78a15189a24546438b8f0f9e1a242fb87270e4a200c51184850fdd01163f283a517720e0415289990b72228c4a48a15008a002c7c28433171e17cc24f8e86808b0a943f285b91146254c482894f11ba252450a891d112215c43c98083008a0f3c35f80cb1ee62d2c4f883370ed21d94264900d17a61a9218ac1b3074a260c2248c070d410b962ff8e1e854b109c7b983ce836717fc70f898310ea031c2ff8035036626644c682a1135a0a9436782e502d20fac1f683151f0a2ee43ba8ad487db1efc63a85e309f90fae0b486cf135a3b5c7c2831508e20f6e0538c74862b26ac4b9899f07b639744bd42e5935a25cc0d982a5093e1b3c4cc898d053a114c1f483eb1766112434e8ed7132e15d40058511062a26ac17285830abe17cc6f290211d4a0322172ca1905ca267a18ac06d0f7e24e44df42e5935a17e421980191356208c1ed8421171e25ec4ad89a101e90a964c689a5133238e44d589ad0e0e1f943c4865d003211ac7298a5508660fac4cb897912f640e41ca8b7d0b82267c24f8949126e28545f542838aee28620efc4211d5611a20d9c9b1036626ac4b9898d01c61c1c2b8846b135a1f942dc878908660fac2248997093e108475e8b4b183a44744cf41b38a322634150897303662624141816908aa077a141c0e31c56265c0d98989050629544bd841f072a0a841528c1b14021e6472580a7013e1d541778e290476185445b899e854b038c7158997036626241418a5512f6146415081df18ea11c4053808103b20a944d2870d21b231841d887d6854b16ec12b8d0702b90a0e1ca86bf0d9e269432e847d07e5077e4d68e2b132e29544bd841f08662ecc04182a5134a1b3c3df870d18ea29d426c8b9b101506ce5c3871518fe06cc5d990cb014e39420b4c933216a11c201ac9830bfe21d40638169050626644c68563006a0fb44b981df0892265c1ca8bb307e2269452a865d0d8211f44bd83f3083e26245328c7f0e2a08ec86541df931a11244cb839508aa2ecc4d584210ae6077c4d2865d0d8211f4532823b062a0b9a0efc6cf0d3a208c173823b03bd00d60b48283131a21d42b18999130617fc063897307220eb469c89971cca1afc2b982e5176600d436786bf134a197423e83f3131230bc4d58315862a16e438343f3883a095c53242e5875a265c69c839114b23a6c60989a5131208ec32e847d083a299201ac5ab12e626642b1857307620ebc69c8e751cca0eb44cb83910eea0fcc089803513561e3c210831518c20b9434c802f0dde1eec4aa8809178e054218ac4210f1e1afc4d2865d1dbe11f46d38d1b14ca140c28286f10dee414201ac3f30ac6127c69c8e650d7e0ec43bb8391133211c40ec8fff0c96161418a85570c3a00d452a821b14b2304c4d2823b0cba11f4532464b8c96191424f855685070a0c4754a59876234e46308c129267086423848eb9c7226aa1f8c6cf0e1a0dc43aa42a581b60e5432e82570d820f0412c90d310f10a0e0b4898d130617fc063887505060a942198bb308aa112486a898907e2170449943f193123a6c041899708420e544d6878900321f945b48949112228547d7840118ce40343e786d9133e01e459288691952002a152c283131226344b983f302263a744cb842107da1dc43bb8d3904d60b94017801b003e0a9429d856107e2160c2a888eb0fbf1f7c4d648eb91d624ce6d2897a91d7036c31643f18c9611c21edc56b18510a0e74e8283134a0fc44cf898d132e11ac2198bb308aa26b441186cf0d3a0b9c7f885831e2a40e4630895b12f614444eb83db01e9208e4d687e50d3b1b3c27d87530eaa1b7c34e43f1964a318436782e6850726342158519003225cc32e86f905063a744cb83950f1e0fc4488891b122a22444fb8883129e3bcc3dd80db01be033c2c58dc1104620ec7a282f719a90fc67f2898c8507263433a842b063a150438382830866115472489ac85070fcc2388fff000a002414182e5013e012a0b4c98302d223344cc416990ea25cc4c18c651cd62c944cf856704e2269411d80c7196e18841d283f1022605a2431c5f30cad1f263398ce90ef118b60fb883316f917fe1c589828703395468842a59a7223c40138f868463108c5c041c1910221fc47089c31c31031e4c182a510ea))) (q (q (ReplayFast.packedGroup 6 0xcd4523805305fd134e0028d77004e008c4c6839315c226ec4a78a4712f608447c941cd8cd2172c28781cd09221a5c013853c839b172c3d484bd150235f424e83550d7601dc39a87430e82431432c86550afa183402790f683130c743d48669039a26341c98ae1085621fc4dd8871129e0cbc3dd82f10b5629f4883802b1502133c27d90ff14c635f420d849d03121aec39a8080899f31043aa86550c1a22f217fcef712f50b1618e8997135a1e242c386750efe1afc3778fcd0dea1bf443588c10cce07344c6839315c210ac43c887f13ee21c417f87a9097a19a453e9107101600ac5408d7d133e0d5469e805d12f507367d29106802f124c63f89ad0d3e1e241938587051e19a416282bf057a0b0c35f8287073610e40e6894912aa2744448888310e62aa48268113131a278c4c48425080605bc0598961066a1bbc7e68a7d220e1fdc23a8d77002e0eac28b80cb0191073663f89ad08720e6c249869f0f120c9c2c3828f0cd219d43bf82c5057a0b0c35f828705160a140e689d11122285455488771312278c3888385131a1d34210904d0e462ad4201887f0fa602cc0e485430f761b5c37f82fd0b26133c26988690ffe20fc07281788a8728543c489890e220e143a687230fa617cc39a90c50cd2278c4c685870cea16ac329886d0db641042a1899f0aee3772436c1c901661e2417e886d10d2171c41f817890ef27445548789084a21da436ca15118222fc3f986670fa623e482085430c05073663f89ad08720e6c249869f0f120c9c25e828f0cd20afc15e82c30d7e0a14416886d10f241344c689e31312109443b8aa9110e2224449895d080605bc0e68961066a1bbc54f91071aee145c40585cb19dd258621c823112c2193e108897a839b31fc4d6869f0f120e6c21c828f0cd21afc4f18989084a100c0b78ab505f6124c1938587097a1dfc15f82bd05860a1c14581cd066a25843278c40839b15843c486690d7e1bbc7e686fd220e210445f8d770fa602b40e681790fee1fe44058db30afa25ca4b0c43900a608c44bd85cf037521de25e8669022621dc4cf85130c121adc2ac87350aee431440586ef0e82437c3dd48778cd2150483a449398fe26b434f8789064e161c26084bd051e19a416282bf057a0b0c35f828b0fca21dc4f18989137e265c212896112f6124c64a89490f7a16ac2dc8a551331124e4bd86690d7e278c3778a9f14fa441c7b9802b1aee273c249496188720e6c3f287890efe17045558fcd0dea1bf445f87cf12c625844478899012a2aa471281c90ff12aae21284390f7a25244aa889110e608c419a49bf831635dc51c48778cd21afc142898d07263e5c4bd89bf10ee2b848268b511312265c06590191d9121de2c3877f10f228545338877132d299e4dd894f10f222444e883930fca1e2421c842116d2423c55485bd0ead21de43b85f3095a39ea4dfc98d07261f9425e86690d7e26642dc887d08562624388880a8d3f0c9c26084bd051e19a435f89ab0f7e1c344df880a864f1afc147828519520a3c1618c7f135a32dc4cc8ccf0fca1afc59c832702923af44b984db131a2aac210842b12f6265c4c4820b140a250c2618a9d14ce01c40da81810015136e54f8a4114fa3eec883432796720a3c16182bd18fe26b465b8999199e16e43f287890f5a19a43bf86bf050a0f444cf869f0ade1adc6fd87350986136c4f18a9f131229f48838adf1f7614540628a410f5625cc2c28327142a39ec3e785f308661564508841089b726642dc87e5131a0e4c7cb887d12f61084215899713120e1453389430016136c2b1858516a239742198bf8999f1afc6bc89aa996f0a3c1428cb70d7e2ce466784c309ea31043348a7d09ba195432c90250d71333e33484bf101532de35f828f050a32a659c8a7d1bf61282652c27b1a1909961328988993741344ee908e98ff0a3c142909318a131d66bf8a4114ae31ae6bb83ce98cf34948264c5d9ee63c32628c6c7134930f64f18988985b19c40054c29a04e036c7844c1d8f06376a136c26d13110dc63a98efb09fa0dc403e80a318372a3415a4c138a5a0f2a2fdc5fb19ed12260488488980f0e6c21c8ab497cb3bbc882881095b32f944c443278082217446c894918421ed43dc86ef0dea1bf4193832914fa0b4423a828715b12fc663f8988941b1e4c21c8d3f141a1f4a5f5c5b90f692f4e3bf8441195a37846de4bb98d8e15cc23e88db12262c545dc4bc780821b1c2b9847d1a1e12dc45a88db12262c5434e4bb98d3a147a4a5c94b0c6d2e9e5b6881097371e0424c88e5123a34cc7bd4b8186d60b6a5a4c56d0a8d1d7e2dc88db1226275c78290490ebd2d063f287890ade16e4126836086bb2d045d184571ce10c4e56f831306ba1ada5a0c46d08e611645d74a658a1a299259dc2b700692cd606d8d448b23239428389f70b22361a583c7ef0246200a2c7c577140d162e2c7858b0c6d2c062fb8d9a8b5b16b428f4ad98a3e2a262828503137929ae1a98f6a818f031c4c84a658aee40c252fc4230f2638947f090d0815302a427e4a5d8f26346252cc671055627ca52acb3b187a34340848e8494330ee474b897294030ee425cce9112e5072e1ca84b905f61e547b0840103961fb24d8c57512e524ce29e89330a7d268601a899092f3095c34549398f263252499c50d0b0523360f984410f31) (ReplayFast.packedGroup 6 0x244c46d8b151716373a741c4490e3539f632c8655117a18442c04e758cb2195430485809ce702ac5d94e7182162f343ba8b2e81ef0eac07b8b2e90db0e54847878f16d221b48264e6789ea3fe2731c8bd215939762bb85cb1a95396e21c8fb69ca71f94879483982f220e44084e5187262642725c7e5085a3d0a4fec0e30b8a10b429389fd17a939263fc8fcc9c830a345eb4cf399e64102674c5b90aea1f9400a894f11ba3c144a9890512922854448878901ba053467487692019376684186968c6b1be423e80e304ae38cc6ec87690eca18d47374e3384ae1be447188df1106270c7ec8e6e931f038c1fc898e9c5f298c10c8efe8a8710bc2a14e2d86c611c270cc24903ee10a480b46a19d063b4c3504ded8dee120c2e18ded0d11363623e856f1c310d862dc856f06c1324e6c68e41192538ae37c90529c473d9c0d78f1c9c3f01ec82c4d8d88da42046494d3d869e1caa553c0db154d306e3628d8c8dab19743618499161a1a8c14486d51a790bb660d82ec9c3303a412d467381b63f7a158cb6b05620d02184c67306121bb270ac6cf1db9383628280d50a4137d68058d0a9af723c453d853c9a6b07dc5078d351af5339613a8263223129ee53d83cd04ea4462669c47d008215cc42f886511b6244c5dc8b1515f6334c6558ce50b862e2c4de4c2387f6047c6114da78f36369a6f2d1190a7526261318fba89bf137c271853681df272c0774385870a26220d3c1a7131117362e68988831306244c4431d863a3e921acc35913110c4e18e831280c7018c4c44ddda18e26226edcf1313112f365e689889b8338bc4c44bdb863a2f6a6ded0cb131136ee79f8988992332444c44d5b9ab626226dcce6713110dce1b9898899430c746504db3a15226226aac31d1aa936a67a68988835f0c740d74da79d6e2622502ca05131133d667a898896f72dec4c44da5a09e262219dc33b1311367680989889b370c7480349cb863a272a5fdcbfb131136167b889889ae73d944c44d679ea22622524ca491311268e4d189889aaf3f5c4c44d339d722622697cf9b131134967c08988977b2ef44c44d239bea26224a1c94313112cbe597898891a7234c4c44c0d981a262268ccf191311300e601898891e723cc4c4418b863a062a687ce23131126ce4d9898899f337744c44cf79ae6262265dccbb1311230e4618988928325044c44a6f94de26225f7cbef131125164a28988972f2e5c4c44adf863a2b7a5e7cbcf13112f165e2898897db2fb44c4445b88b6262253dca7b131129b65368988947f28fc4c44a53863a294a035c06b131101a60348988860b0c144c443018602262219cc33913110dd61ba898880ef0c7403b430b86162622184c30913111c2e38589888e131c244c44721863a1c82037c06f13110c1e183898884ff0c7413f427d863a09f203ac31d00e90c5e18e831693b327644c44341868226221a1c343131101c603889888e3b1c744c4471f8e3e262218cc31d06310cfe19f8988868b0d144c447178e2e262238ac715131109ae135898884c7098c4c4427584ea262213cc279131109a6134898887070e0c4c44ce98fca010445b862d09e23b5266ac3fb18e52f7e2dc88db12262f7c77a4ccf807632ca65bc28f0082303c6938f8f182e092c79d836f06da1fbc4d48802992b3bb46f08c7f97a60f725c5c0d117152a16542898898af10cc54b8a62985f15ec3294bfd99f21eea5fdc67317f927be08989ee970f26241c590cd170d096e3c785c50a4e238c46e8883129e096c0ae40b9874605d40668509017223bc2a44ba981ae2fea55acd571311096e12d867b148d096e46e894f11b2091c12d80190f1e0e5452389f70de21bdc5444aab808234c253cc1f7202d0c3e48d88e301d2315a14dc67305360c3c11c4a5580fe08144be49fb8af227ea181c303131127ee28689fb10f6002a51dc24704b6000a0e8c1d303a10cf619e898893c73674757464b8726192c11f83ba939f085c4dfcd231311192e1c983bb1382093c325463d92ba1f4a303c6070c79192e3258d6692c30ea4778492786c611aa1c2c71f070a018c617416b89da05aa47ccbb308d521de1cd89f68e07182432945dd95260b0c38185dd152a1f02436c5bd1ebd21ae7ab88518e1e43821c3c387131109de13b89888f7f275c46d848317523e62388c82b1f991bfe53c898884031c444c441ab902a214410041a7928606ac1068df71e02069c18181810352249c7dd88f10a7a1dbc86e41d58af6085c2868b64838b28544e885fd088233ac7d381c503a9174670087bf0ba22b0a36dcf0d132d1a7e15e85928ccf255c3e94017802e31422e6c9430c623e846dc800a8b27413410f85af14cd150e3c487e503ee17e42b58e2c89a71e241cd8439084a2aa4794840289272a4c4d543278e5a130a162c7890df21eea161c5cd0bba130a15ec3931f2d06263d482110b9e06140dd910900d643e200bc69f064e0a3c63f82bf057a0b0c143828b050a0adc2498017132e06240e6c989070a3c4a0c4c9970f5226b43c486bf063a0b140c481cd09a616ac2e7859d12f610bc3dd8955110621cc5ab832f131a0bc451d44d39332134c2a18a391319150e1c98ae10a8626ec108894f148e25ea269c189063a134c7d2898d04fa150c1168c41218a1d043a4844b06d1150e1c98ae1085621fc4dd8871129e)) (q (ReplayFast.packedGroup 6 0x1de42cf89970016166c743899f22261f94695895b13ae26e252ec50f056e2644157877f046a1de42cf87a90b36265c212870d14ba258c66c87e522251c364c88a9b07f6263485189728ba31afc36289ab0bba380438685d109162b3639680a916152a3e1338e54943f040c2be8d70940732dc594842b140525c60978eae8a2f145c2d280c9025a04e44b84a1d8d2e0f2c23a80cb1de91c3e3878e6709ea29f445e8c4109ba42f22eac5d512f526264c48ce50a7527be1d68fc4938f174c4bd49c584ea3a8400d8021063728fc753831b067925b60808a1d02da2b3400f8b629283184404048f588562ec2383c6090e0e16a242dc5d715ad089621c8224909f0c0c862846c8ffb032c06d8a950fad12c6004813f1b550bf6200840305fa05dc75b4311885a1084843897a80a3094421985dd13561cb402889ad0f1212c45318997209a0f6c43c831113a243a446b44b189f60e3c3a843db88423bfc82643118d7e1cb4337825107261b4c00c82f10dda1e9c4cb8421209a21e4440887f13a2224445c880111ae23b457f8403050a0a1c0e480b30d7a3b9c24b82db06d61d4427584b109022eec00142a195821d342618311132e11c456084fb0cea4314323830507b60da44c882a10da20ab2188cac10e3638bc4a090ad0622082479143db87262b042ee89ab00a226b43c4842108720f6c43c83bd0e36084410b897b01b625ca1edc3930032274444890a511da100c86289ef01010e06560864708e10146859805109ea13ec0408a8f20c2182c5f484c280a342cc45e87c70bba26ac3a887530dde1afc028843308aa113c4c8899708420f6c1c084c50e2e095c8778b5714b61f9c43f87fd0b1a25944e18cb3108d0e061c088f487b717744d584210c16417c1ed897b0b56172c4ef863581d226621c0c5dd13561084377867504ae1c848778b5714b61b4c3f3887f0ffa16344b289c31e16211a028d0b3117a1d4c35f87510dde17744d587e10c1618d4261838100a22f144c8865d04ae271c5ab4635a16622f43a88753220625cc35f86ef0f8e17744d584c50e2e10ac12b90ef0fce259c4b2825b10fe1ff44e18cb3108e16d4292c64f12d9096e2158b090786037c7ee420b84ae27145ab4189935a362c43c89d117d210cc46b8fb7050a19bc42d40678a32096c43c81890196158c074897b0416173c292865509f618d44cb87a900ce06148394635a02a273a292c5cf0b4606e21aac609185d062646c887908fa17744d589db1f2a265c4cf835512e618d42b98527031217144bd43558a2618242ee89ab13b6265c2bd8559026a26441c989c11cde062460c425b88fa17744d589d11ac625cc1aa85ab0b9e16642cb897b01d2149442789ad1b76265c12d85610aca267c2ac8113026a2aa44c8484f86aa358c4b985990b36380c24f86c10cba42dc5cd899e8a4b03a437c82571a8a38cc43f85251386365a1aacd6312e623946798997042e213c1aa897a909f17744d5842d01d238ac2f98609133e14047bd8565109e287c0634e2b8caa194c27d856114c638ac38d4cf3872a17744d584211ac625cc6799015077a2b040748df19be225ea679cd6312e6085c1dc867519e62ab44c18ef787163c02679c9bb129e21fc4e1888111c217744d5842108fa161c6f6815b1c0626b477b86530c12267c2808f950aca33ca77bc47d0ac215ec4cf850119e63e52701c7a320fd358e44889d108fa161c00c85dd135618d40718db50ae600d44c8839313fa25ec10881890e36173c4cb843308421e3c4ed8cb90806235c2008d6310fe05bc0bc8223037620ec3f780531c0600dc3ff45238382220443f88e11386148c3444d518e6a1d3218cc2ad06320da23fdc7550ea21b4439a432387fa3bda0ecc2f705f626f20a0c1d91aa21f5c0a0403388fa1e4c19186fb14be119407380330ff533b6862864d19d93c0610b84729dff21e44488c069def00d47484cb38cbe1bcc342446588023894179846480cf0ed41d9806700152eee7738cb31bc10dde1bb846880cf082c07c846d00ce298a247c775003a2eea204c7750d26123c40540678812019a4c5c0190efe262a779c7350eea0a8c36686b68f2304244bd44078f120e6c21c84071e4205e4420879093eb27d44bd4ef194c6104200ac42500293b7e0968eae9daf22f48814e498f1e22544a7840108061eec179817702e63922769c0cb01f62c5c4bd4ec9a0fe26b26aaca491aaa323a291c7650cee148a715c2571c5524b6777892c9a8b03a46a24eb99106057275bc4bb10d13aae75384729d4710ac124887c981713b451140f592f6446407a464b929225544e888830c952f7e3268752952b176c4bd4301854e0c04605437f885a1714074837e8d3b244c46d85b917be147c129869c9493292454a44ad850a12b2717d0c50e3536762bb8f6e9a6738bc1f94d2f85fa3d821c1ccbf060e0ecc7e190dd07060cfa485c3a912151a8670186a0996f08045944bcf81fe011c0b64b93886605a2060c66900da31946538b1b018235da54ec1f31445250e02083fb171632da19dc42b084225cc4cb820b12862e4c54e8bcf001601bc0da81850676130c3828d9c979f0ed40c08d33036a01ac0388a63179e130a5c9c943153a2e4c6974945928a0eb484d489b913632b254ac7150f821e6c1c28a949d3743043a74e99849a1be42178af89d0b) (ReplayFast.packedGroup 6 0xbec1d18c828bd316e43c784250cea31447df4553917a0e3c6fc40a981521d2a28dc77714f5136e76c897a881b26b470188d0880f01ec4d684fb1bba1d54368873287cb3784169432d8dfe295c6488d0d079106fe0df897a863b2a6c4c142cf9afe3dfa116c41d0aa505364c689ab029a3552108c5bb0b7205344bd420593ae236c449843907361dfc2b8879301ba0384068897b040a213428d814d0fca2e3c6438cd9203e101c1a78e9e829b05344d542058eca198432f86770fee316c28f400f801e31420dcc6f30db905366ba85e9152504363f28f42801f003c4c8810d13321b144d686bf1af226ac0dc8205131a35fc653814d14ae01044b942059af226ac4cc82050b4225ca102c6690ae6038c67c8c8f085607b447441b98d7e003c08686c5135a0b3c6bc89ab1322266415b814d131a168450c414d8f12264467a8c651afe329c2e88d7701963dcc52b80bb0ade1f942dd842f12e62a2c0a68e611da218b44cb875b120233ac674400f8d8a043435f83d1002e003c54d83fb131a25cc52081b8801f35e44d5800f135a0cb421789990b8a1e2433482050dde2ce43dd894912aa274444189591762265c4c683a7063a3eb2102c9ad001e084445e836b1af226ac19689990b8a064c33482b7165229f4405823b08ea00ac26e84d707ca25cc26d8205131a09f465083930dd63e5c1168997081a195488a8a2687cb01042b980dd05a20f9429342118cd229f45a1880a801f0f444bd8211001e0cb63348cf884232a6c4c68c39037335dc021400f92f626b46bc89ab0f1219a44cc800f131a0cb44cb84390736256421288871126275c201816f0e1e08440dc810501e635dc5ee41b98372177c2e78b3910151c3e3f28014865b19a41d38fad1f6635dc18e80f303022ce453e880b1be63d62007c9991af226ac1c9842b17621bac43c887f1376265c4e8880110e2253c5b788d7039e10cc21f800f0b7234ca007c249085625ec3c4887d0f761f9437e90ad1cc60dac48682d105e2003c196440d8cd21c3c40542cb873610e43c4877f002e223c44c887312b20f9c1188e2507f60b2c1668177016605cc19a8711024d03563c48e2502ee3f8407380d5081a1fdc7e68c44926b256449e905a8e1328e45208d768dd7256449e8af68c6306e44bd45d38316265a2e8cc8f15ce0fca19dc145067630622e6c98d1d2e2cd22c9cf3912f50f163f282b7131a3a5c5568d9912f6174c0d389351936265a05fc22f0c6202fc1e290688aa70fdc6c5893d12b1133e2e087e50bf215ac1fd811f1a6a282c4f880d9019a110447f890913a2202464a41a792f61f944c8898d155a2a6c2c985cd034e265a1ccc709179904364d68c510ba21e2435f82b70d8a19a4086910714fa08ec23a84910aa6263426787e50dd61c8c39684a10a1e42345858d3913de16944cb8af304ca002c5b1899f1a56258c441904d143204b41cc4af3931a08ec15b8ca104fa1b241158497093a2e6c5798a18973710843f28019209a21f443c8881137627944488a151172253c4b989b1201a39ec6f3804118b212ba585cc510d7e1b140868a7d056e154c375872d0942161c39a84cf131a441c11d86690ba226b44c88a9b1a3e0af424e897b0ba637dc2e68b0b16ae35f45338fc3132d173615e897b0fca164c2e689968dd7133c53e848b0922441c33486b50d6e12741158a8f001609f469c8ac11afa1d3c27e809d16c6128437588d296c704e428685a50b3e03242998f6e899f29f424891070cd204dc3a68ac104fa08ac35b413794fa124488386690e6a1cb486284a10a1e172c26784fb0102183432985770a66127468f8d390d9204dc2d280c88aa7314435f86c5021a441c33482b704ce35dc72a8553159a172c3eb84cf093a13ec35a87350102061c5218ad7826e347a566ca7d220e19a42508ca90e5a1d3435a88bd06ae12743088d9c8aa7314435f86c5021a29f42458553159a12822a9cc510d8a1afc086910704ce395453e8491223234346bb86690aa62c6c2d2859b148614e409681390b05154e35f8c510d8a19a4086910704ce395453e8491223234346bb82b70ef2169468f859b148612742a98538951f0d5c74d8f0694bb08cc3764833884a265a2ecc669219d04262878d7d0b3e166c62f897313620104084410d98a22ce428782010dde1b1433489ad0ba21afc2ec849d15ae1de42cf87a90b36265c2128a5d0d2e12440868c5f12e6010445787e513623764084c5390ab2032c084811312f617040fb88330f7922be88985770e8233bc32986b705524312086c201084a2ce428786ef0f120adc4c68249115e1f942bb87d70ab2194c05d821704220432457c395140622bc4aa80cb11063da450c83ba94bb265c37789ad04761a4429e833701962a3c52e4ad798a21b1433485d1135a1afc15b83910ee22b5c5858697045e2d8c67e8d7696c7143c4c6827d0856009c29e853b0b56172c2bc87e5143221f2585c39118a217444d684911a7234345408991131a262c4cb801708722a6c2158bb1127a0f7a56bc23b04921a5c6b5898c8bb32ce428786ef0cd226b415b86b50d721d0c3a085d904761a4468f822b13de265c56b83e908d52b5e28787790b3e166c29e91130196395452ec7e5115e26322ecc6690d6a1d0439a87230d722ce428782010dde26b43c486970922297469c89ef0bb2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0a0d7c14d070a1e744c68983006a29243e187c107162d4c239816108d6076c1bc81af08cd05361c2879d158617743d682b718a207044cc856f09260c3c07380dd131a26940a68973149211f44c88c9307d209346818997112a21bc2118439188a06ca249c7ad0baa124a187c5dd133216ec2ee89a5149209341f48d5e838317740e087870c6a26642b789a51b6a0c3c59989728c6b070431a87878baa1f120e0c6ef0e2a070406589a51332158c23e80e9179237fc2ea891b0b4218c44418a9b030a2bdc4cb41c18dde17744d2899908fa15bc6da81c10f0e25ca5a9c38b194e3c3423983c908d63bcc0ed8466870b35d41c24b3391061e1e5a984c58b4226421c2c385098626641dc8ac30bba1eb4262871316663c4470790711e3a1dc43c389a5132e2c0c0a689831322308466a8972984326942ee83c91da6236447188df112221244e18c2096071b345814c218196292421189a5077217740a285a114ae3e244c8821d18a233c41cd8439092a07e42324385931a266456189a5098611f42ee871320e22c6407488e311be220c4e18c21070a2a4c5608b3309ca1d541a286bf0d9a08ec3438767077e36ec50c4c218bba1c4c8388b1911c6220c074825702ba351460dc99719260c8c4b94c198a1a15dc3078558981f01ac0dd433983760ce420840a99eae02a2557c251155e37fa22fc46108be0aba5f9c25121f52fa624c856d09650a4e1498bd6949f271c5274be58f4a117c3ee4bdb936e2a5429f4419860e22bc0c28418971b15b45c64bc58b563a6454a4bbb93a223946e944df8a1a137c6a54ba98ab6079c30e4ba58ae601046738b0e973f19bc39c87db0d7a183c24e4b9b8f4a1f7a4d6c1e50ab125ee21f815288bb11740be81ea841f083c2e786548f8f1c146ee421b8e6e1f720c9c193043517b60c985ec8bdf064c2f7410f8326043a03bc19300ed01ce0c98072831b064c0c6418f8326063a0dac1b512f506ee0dd897a836f06dc4bd41bd837a25ea107c20f12f517862f0897a8bbf177c4bd45cf8b9e25ea101c20312f501ae035897a80df01bc4bd40f981f225ea083c10712f50416082897a841b08344bd45e78bce25ea076c0ed12f503ce079897a81f703ec4bd407180e225ea2f2c5e512f506160c2897a835b06b44bd41b1836225ea0bfc17f12f505f60be897a835306a44bd4183830625ea0c0c18112f5119e3e384668f571f1c3d5461d8f8e187230cc7c70c311cf63e3873c8c3f1f1c30f47e38fc626b23edc7db13591f763ee89ac8fc31f844d646138c2626b239cc7391359118623089ac88b311644d6445788ae26b230ac6151359185e30b89ac8e771cec4d6444f889e26b222ac45513591cde39b89ac8e5f1cbc4d647338e6626b23ecc7d91359117e22f89ac8f471e8c4d647a18f4226b23d2c7a51359250e2b9894288cb108c2324425884a39224d3c3fb19a517660e38be485930fdc2ec42c7858e0b220e2c77f038906ce21181b28eb70fdc4d346d58eb61b523ccc1f30f31066637c81988463108c1184a658efe29925b1c6c51a4d28ee1d88b628a2f0ec428b478181d22ea22c8c25714750d2e21f834a897f1e042c84063897e018a5bcc42f21091c663bf871896ef0f445bc45db800a176a553c42d154d28363bd8a0c96870fe461440b9823202e2187c251061d1efe2e187be93bf10844ef4a298f0628a259acf571d892c2e215902a95e7159c73b42978ace0a5a577c56f15dd1e561fc9064846b16ec11a41b98f2a06e256bc78118350e0e1328382959b076c70f486b8cd221aa2d6c5030b5928263c18a08958b1ddc70b4a8b8a22438a53ec42b21dd29ee1fd8c0e946b03a45d246b38a221aca4eac7a913a91c3e1fe870e857f09a415f42e187ee0b82180c26506010e1625f8384915f0ecc6dc43798d9a0de2052c0a51b79192e2b98c2087330e2c6c243578cd60e62191c3b906450b7616e83568c1715f451a45db81e23b7a2ecc0190c950d3e1a78c368a6b171c6f744c98c1626b209dc13b0c22156224ac1a1034a01748684417874a354c26483ee804b260c23a8a27092a001c085801f005600942488c510a6a105c62087530caa02ac39a872d010218342614535934a17744d585ab0bb6172c4bd84c30e5a1d3437788d1049a2f6c217868b135a245c162441789d634444c8898319de1f5c2b0857d133e12744b9811f082e01041fd89ad096e22cc4e88aa916ee265a24aca27092a19a453d8e550a6614d454f8b390ca21d042ec8609115d29ee51384951a1a0f2c6bb86690d221d343aa8acd0e6a13ec2e580810fae061c24e8ad70191289e27a8e5894170bbc1e5801f1a1924f673583ce921b2d8457c90f48fab095c2158b5713ba0b121f4c6ef0df21f044d54221942a22441ca8421003208844ed423581ba07dc0d240bf845e146488d80be801f003c35f82b70d8a19a46ef8733173e0dcc24e850d046a130c59c84f7158a1f546708a8f092234e211accc917e608d41f48dd486e712fc7e3426b80f60dcc034826b06890d064f3834091d30234740483987161b341ac474b839230ca164c23b059237341e647119ad21eda307c60f13590d761ae89ac8e1f036c20546eba01a20e420146dd931a264474889c087430e6c11890451fb50afe753833c8453093433082f7074232ac11482bf065d19de4018a230fde) (ReplayFast.packedGroup 6 0x26ac3c48983134a16fc6288ee48217035431a8753003e01fc334810b0f162f7401480071a2229dc35b410b81aa18d43a988bd00fe09ec41984e30bba042c2e78b38821719a42f8825f0b3633f200fc07f01aa138c2ee838b05361d4c2f8864d098226fc29887210d660bbc3c5801f10e901fe1f086e300fe0eac37085110ef101fe0af83e10dc21b8c38080d509c601fc09e86b7093a15dc286822d0016042c5cc8d61154629dc169413d80fe057c1f086e50dc21c14371870101aa08dc37785ab0bba1afc3a387450d9a1abc24e8b9f0aee07542868d7d21ae264409e8559074e0ea43bf864500160034085853b173237a4055808106d210cc4d58973130626942df8bc5049a243442f8cce80ff057c1f086e10e0a1b8c3808acf1c7e1afc3a387450d9a08cc03f82af1e0e124a03fc28500fe0d8c881813d05062a5411b85ab0bba2644294877907220e9c38c88871356260c74c89a48a53172c03f861f046e14a432b81ed0a3217744d58973130634ec4d2811f0ada2f140208f5482bf0f8437086e301aa0e9458d8d7d0a5a144452c83cb00160074011815f093a288456782ad0e8e1d1486286419ce605a21f0c4e30743172c26142e391b6275c5ac425f821e258400540d58ba2264427186df0986172c4cc85cf0b32165c2ee825f0e421d0c39f82370b560b8c4b980d50a621aca171c6ef0bba26ac2178d33132e1e3c3dd894913a20e6c3a18af3133e0b8c39b873302d21e0c21983e1093e3cd2171c6ef0bba26ac217878f01ba1eec4a788dd12aa21244a488910872192c1d0425f924e0d9c1f9423784be1cfc3a186410bba138c36f82e30a620b9c1b2879d0986166c2e586b10e660ad40038237124e2f743904927a18a26fa358c6df09861cfc3a185dd0a620b9c1b282ef0e821cf46208dfd0d6226fc390878b19fa007c00542e38f3a0b8a12fc79d04be0b8e59984b884bf1774271864104be14c41718927139e1c8436786b3943e397c85886b2924f0e2c32046b3a12a2f72298c2710e4209a2171c25f15061e7432084e30bba09bc862892706c6118a137c38b0bba11c44df87210d9e09c4796887506c6001c15a425f8f3a190427185dd09821b8c370826f166612e41c5829b0be2097c2988529213a33ec005429b8c9e11ca12fc6410f3a2ccc1c584b904de1b94370870509c62a54359807700160ea412f887504720a6c3a282e302d24314055865703d202025a9c45908ae0202599cef70c812b0e4d589a5131a0b1448b8fee84df2b0c3a384c10f3a190427185dd08e6193c10b85f104de12e2566c16d02c615ec0a14ac3800e2a0c3ce864107161d4c732864d1c5a0ad2541c641150618d63a4863495071b341c5875293eb1b343ed87dd0c8607a482548d58a463b2426148758ea60bbc27d804a8f3b2cec32041e7842e138c2ee851f07e611cc45e874908b2079c2be857b11aa17c20f3c2170cae165c0f390350be119064c185dd13ea138c10b84c507a20fdc4c6832d0a3e03542cb8641167217c481a80ef03ce1e160ea81428a3f085c1f984730f3a22f206ac3d1042e138c2ee80d5167217c42be81030cae40d40b68749173211c4566887481ab17744d58c93132e1e3c19685bf042e260c37785ab0b36172c6cd89990f7625244aa894f13a221cc46e80d50cae1d143a0874909f611c471b8acd0226020422b83631c8e0a3c87640d5912217744d58587073615842bd8e0d133e1e14280868d205a147c073847508ee2d74764878b087208ec06a4a3f88aa1f7a4fac97313c7260c1fd85d11321249e79687211d42058451f48d587e634cc4cc85dd03b611cc4df87471b361e1c419cd7f07e6076c239838b1482010c0058027150d1e7607d8a87079d1e1e37786ad9356265c21386ac8acf267c2b389728e2701f403d8467145d1ab64d5899f12e61e2457942d38ea608cc16985970b321ab432684fb0c9211c4531836308ce0abc0f286710ab2433a356c2d30b321ab43a9470d9356265c4cf89730fca3932356c22d21820aba169c2d3124e0aba169c753014e0ea411582d30c6b193423942dd934a260c5e3897285a717bc4fa85ea8467029c399823305a62f9c3a985230fba1f6c22b85970c863c1c15784930bd50b4e39988bd14ee116433887e10d6a185c24e42338e660a1405386bf1eae08cc5f38ac1117a0b7453b845907521f743f087a50c2616fc1b585ab135626944cb89830bd21be4126899915f21c3442f82d2846708cc291c7a30f42130a119c6ad1eae1afc3998233014e1f743ed844f08ae165c78382af09861bb438284930a4616fe41989aa8a47165c2f5860f133216ac4d589a5132e267c3c788d489270ea4609822c814f029c3998b2b0fb6403c053873316561f7422c88bd08ae020424984c3014e439a20ec997083a263227ccdb512e5124e38984f90ea1061e261818717fd0dee1bd8d50845b19c45f04095934a260c4cb8991045a263201fc03f06de02521f4c6fb0b7e018423c881c814f38e405343858a32267c69d8579026a278c29d43798872224450a900d180e3f8466c82fb035f1fac495414d871637c2053c385029a06bc25e8ac30bba26944c180c707160c3c58184fd014e11ca187c393071617744cc856f08fa1c540e0830f1be2158a187c71504ae1bbc291839316a20f0420e8c1a8383095c0748b170852)) (q (ReplayFast.packedGroup 6 0x25cc12686f9085e085c62885eb132e1e3c3dd8233929e245423e868a844f17144c189a5131a2ab421680e9046636d41134233934a1be4628837e844f25cc10b8ac1044e145c4c84227934a362c440887f11c2270c4e441918f4a08ca0c4c9a50c9e20cc1138a9503121e4420b8a870c6206fc4c189ab132225cc6f48b210a7a1dbc292852d08b206420c4c227106626944c68257130626ac37c818904ba25cc50c8c51008229f43f3896710ae096c43f880113860b5c55d8cb519560d2414c425d952a193c2054189934a1be44c6842b1306095c00c864f07ee23d443c887f13762744400894f031224344cb89b915fe32e43f3896918a2333c40a418987ee2a544b9857d17b6196432984d70c1e13240c484c2844f089c12e8417132109761138833134a26344c189ab1332264427c8999130611544d286f90032314423e8dff12221c7412e891d139d089e419864f07a22a0c4cc8983150e089c4b945258f4a113c1d385250829089e1fd89a513561be41268c51008211f45908573134e1a2c16d891906d622e423784b70866113c39984eb132e16fc38c82270c1e267a543c64f01f60f3c14d846d13962a1c0508acc950720cc4d2898d0726260c4d5899907ee10ac37c8a77934a314423e8aae9067193c41949938d66264a534cb5308d92966196897294570a444de4a1f8e661b343a94215842a430a4fac73316f5273e3918c8d0e650e862eb83a093932694628847d1f461a1a3e3c72f0c26190c3e344618f422e7a10dc7a508c2086a4e0ce9508923b5a493c42d0b8a15cc5c1490d8c9e17ae227846c80d301ac0df81b5030a06042f58bef00d20c1c00548f9841a080c5318a6f08d5226e5e4883388e611b422c8a6e867305f419c47d9952a102e2be89b708151f363098a6e88330ecc20c479d841a41ca3cbcadb08d50a5e22787dc81c7038c14b478b905e365214bc2971a151e1e27283448e8f132451f47458f3e388a1bacbf115ce0dd23a1c8bd207d1cfe24e8d1e85cb0ea417240a1814229a2171c2e30cb10df65e4837c8e3b1f843098ed68e33195400f8750828f1c0416c8de1028e31fa16ccde106960b62380cc4f16b630c444d8d9086970d2c494452582fa1492294c3a70a510fce3c88a9507e635ea371c7a50fb91b862f28071037d1b7e839817d0101105e22a84168d672fc4101820d14de23e2270c20d01010dd6235846d06ea431210cc2191b1106f627081bc8a531e9423085288d6305f420a46af86860cfc011807288bb04c422e462b89d618ac3e6465788aa1f72322cb530c6b148c29643e989da0fa22f8c9bd21a21e5c7124599886a33fc6e489c88b1f183c3ef45678e721e8452e86bc89c71ad406a849c80d301a427184d9208e0d12298c2790e3a3702296c7330fb9145e22a8470831f145c0c780c88a530c0c20944938092298a242ca950aee193c72b81be88172f6c1f9cde9037d0f860c0863085c7007c32b87510b2e187c3ec425d84ba3b5a169c01f0e9906ce21c81b3090a1192137c6cd1bf508de21c8464840f26ec48a8c0881ab183c3ed40c784ae2b4a033c60f0b1d007e06a898d018e019c59c89a509c6130c46885dd135616ac00f865d046e265c2df878f207a081a11bc3a7089e3002103c0d5131a019c27185dd13060e2c14d80450be1035606385dd1356019c59c89a509c6130c36f86e311a208dc37785ab0856095c56986c10d8e27d44c140c78bba26ac0338b39134a234411b86ef0b5601fc4c6842b04ae1f545618ad30d8e031a033c23701aa09bc03f89a500ce263206ac59b0b2e035451f899081ab17744d585cb1332173c2cc859b0b2e08dc37785ab040e267c3ed87df01aa10cc4c6842d01d2382c49f88811376044c470894f0ab215845ac42078b36165c3ed85cb133214042a085cf0b2e17744d582370e82035439b898d07262e142b08657040e159a137c5dd135608dc37785ab04022ce42cb859b0b96173c4cc826f131a035403f87da84df10bc07489df132e079c4dd894f0f761e24119c44f0fbd079e4e0840b134104f64cc80e912e6097c5a78c3b170a26ec3b0894f148d042e6ed899680cf172c033899880ff01fc77b81e680ff007c2d585dd00fe26642e58a95008a26ac3c48b39134a234432e842f207901fe00f877b01aa08dc37785ab0bba097c03f8201021604f44d58b3912e6260c3c485cf008210bc06e82e3169a1eec5798887123e20bc42f87650a0a253c4a18155174a32c44c88ed51c0e31ba09ec38b0d9e09c47fd8a2b10e9042e03f8701003e1afc362801f01aa138c4c1803507162f7c137407f803e01fc36089a480ff097c00f82370dde16ac2ee89ab12e626943c4865d163e11f46c089111232346c3b489d111c2192c29385d101ba26442e788d1164216fc4c18c5703ad007e27185dd00fe007c3a3810b09c6130c03f8999003e3d5c2ee84e30e42273c12f85ab046e1b3435f85970b32173c09e89ab0466125c4b98983134a157c06e8bb90082044c6ac425f8ae625ca119c9ab12e6260c4d28bb908fa01046a3413d803e3d5c2ee84e30e42273c09e807f133234cc3c3415f92e6260c4cb80dd185504f6271813d0986166c764413d803e1d1c03f84e30bba042e26085f10535007e00f807f133203542d585dd1a6618d43a98c4115820e3c45e810b07e62d4c0f486570ac2) (ReplayFast.packedGroup 6 0x13a41f482450651165e4d2805d07aa25cc26689ab1342260c1c586bf0cba1e0c21785c10df21e3c3dd8949205a274438c899903ee25544248c15129e245440489510d82096427483e90d06091423a87f10a6e1cac3918be70986161c2cb882104b61f8239dc39b19fe2e72395c6c1123a22441cd87830cba06e435286a30be212941ec81568a6f13fc29b853d0b06032c2a081a102ee208238ec57500b91c6621786f90f1e085235fc46b08e608345a944cd934a0d4c5958417099a1f0437787c31c5226442cb89d30e461f6a266c98306a62cac25f83d512e6105c02e89a51c720e2c4cc847308d62d4c04f84cd0d7e08d22f5c105001512561c5862886a70f5402e89a5131a17ac3618353092a0adc4d58a190b822c2a37dc35b132d125615b89ab14321be42158f2707220e544cb87a50c52086c1c786de86a717ac4c683d500ba269438c842916561b0c15b8257003219744b98a190e1e07dc06d8879110221fc4e8891d100a20044e18ccf19e231c437786fb06a6264422a86570e461a941448495132e2eb471c816f1fd2266224ac9730e1e220440280db03ee10a4707849486a73edc63d82e106a6073c3954719965612fa2f5c983134a0f542f5820a86b71e9422782970fbe11b423581dd06b5082e4c689a1135600d425c820a8ce326344d089ab006a12e45ab46298f4a113c10d846f0fbe0774270460b8ac626642b885b916b117ae4d2805d07aa263412b8b3b0a53263471c8991061e13542b189991c1e341a26ac98d134212e42b18b50897f1f0454985d51c510f561ea909108d5101e71c89988383095c2dd81c10ed2101a258c4230b822e521eac4590e862d4a195c11309610ca63ee84330be108d632e8e8d08fa238c46f88491386056c341832b065208d20b5c91d161a2394448865d093205ac1cd84bf07aa0f4c2a4854b0ec21424314840118ee12040ec433188fa16ec32e8b1f1b02244448d8919122a1d842818505112221cc4708b1701ce13540ec8405080214940cb817314d6091419888e90ced135603084ed09a9149619981970809145e0f281db02c5133655082ec89630a141f340f98ce21de2076c0f901da002a206c7c112ee1f0a19ec0730679101e2b78a6087e31dcc28689f287df1cec3ee405d8bba01721d1c997133e26344c88999083a263a1d0c99f131a26440718998831b06340048ade83933a9c0cc419b89f60b8a05ec06b181e02f40df405d80ba066c0e487e086330a7c72a421581ba17142b9847d17f90726236846b04120d6a02ec05d0c262ebc235819b96a6086402e41998c9e11ba0c4c6430ea1023622c88bd011905a612686f907262d5c5858a7d085621e443f87af132e2abc4e888911386100c2668aff11da33c40e4858d144504fe3d087390fb903be2eb90ba811b085c22c8b5309f6085430782e280bb26940c48169130626ac046824d0df210bc07781450336264418c8f0f132e1e3c09f865d196a1b0c75a8d2d1222246c2da85c7047a21cc3f3896712ca211c17d819906660e8c02e87ee827f0e9422a83ef1aa60aac72a8d1113960e8409f86130e661f821d0c57707e10c660c4816913560234077819b132211540a289a50df2260c4c685cd10fe270c63c87330a5a2f943f087a10c26183c51788bd09620c64040419b885e26944c183fb06fe066c32e8783196a0a3c36189111236274443383e318961d8c69b8d2d12ca1f9a150c7a51ed9096e219844f1eee2d1a0cdc14507a203544cf83fb085e269437c824d18a21274020822705ae0a1439986bd0cb61db480182971fee066a113c04107f6217c4328e9915f604c2077c08d135605a40c4897301de264410b814388aa11b2077c9730afa085c4d28983049a0f44113898d206a040c0778c5102da00bc12d885f02860b5415083a1051e0e021d0c2170afa40d403d878487032d4c29642a1820615f43d083a1128d050e10b836b08e211645a981430c1e085212dc6f9049a244c5e2868b08ea182a113c9a50df2260c126839307ee2b8443f89c318a2089a046c9ab130605a40c489a5011a096c4c88455082e26345568e97085a036c1e18879123a0e043778ac10542269432e89830da2127c3a680670e462b5c4cf43819306264420b8aad131a10b474b80db078621fc4e18455134a31e420682a1958214b439987a30ea213d4150425b811a05a44c1825b15821ccc206838086ff044c08f8c19133d096e24f8ead00ce267a06ac57704b6175c2e584c30f421ce406a419b87a2051448d89151012253c3dd85ab0262267c2bb825a8263047c5c6856d033502364b98217011a264422a851714de184c0989099147d02360c489ab14b22634216801913062ab44d283f71b1621e443f89d1123a20041bf86ef080e19741478fb70d860b845758a6b1e66073c0468928880f2b0439983818ea2101c5a983810fc10dfe4c18a59131a26942168d8b10fe270c1fb8c79044e103456087331dc5096e3078c190282194a113c251085a2d7c5f986850fce16d42e3865f108e25920b4c189134a260c4d589990b8a089c12d80dd02d209346f541698312260c4d58999044e096c0a285c5134a0dfc4cb85250dde2b0416e840709d62d4c3fd81688a4b1e3c2138999028a17143dd894f11ba24544cc840b84be34721bfc44f0a52431423787cd1735096e2e289a514b2))) (q (q (ReplayFast.packedGroup 6 0xc6c1a9899908d607dc2e0841713220fec56087ad0866113c22c8b5308ae265c04184270f1e019428d80f90e66098c37788d10f761e8c4a487db13a2185412d899e84c70e1c53a8ddd013a0d144ec83d31e7903e61cd8af1110e222c44988c90802100c60f86d902e634f2032c0830196395410e83a904c6343c0328733070e130c3d1850f01f101961cd878f084e0fec1478af1110e222c42289d7100214d4625806486a70c6c04c826b03ba105c4c883fb00ba31cc4d242978f4618543ef409980b2077404c898284d7016452c81dc843711f434e41dd931a0a5c18d80a5085a01744d2805903ba094453c41dd806a0c8c06d842d03ee17044c189910dba21e444089bb15f620144a790270342267c0b78353132e1e942278c030e36086c20a87df03ba0ed430a808100162344135435381b607dc21685c1034200643c78c1513be05dc29a86ef0de227d43f9865d205a363441041a983521042194c10700150c6e02c82e595821afa15dc73706d10a5e1ea8972834736ec4cb40e38e6e1d32052c0e3034626aa04cc2691d4e118c239844f16a6029404c809f057e1b9418d41a3852e2cac02c841700ba26946b98a590346264466a8998852f01646d3898304d226cc51c89c51a1909be7ae8b6e82d719bc39c86b681c7038c4d58059165635ca071c9ab04de01640b5805d134a2634071899909f22692071c2970576038c4cc42bb965611545f88a3f07de1e5a071c5bb131a2cac172897f12d6415474780e31ace260430a82bb0fbd0b9625c89911d4e16ec4c6896f165625cc1d082e504760aec09f87df0c2a359c26187870f890b962a68b50852f260c4cc8b3b130616ec14b42bb889e265c2a6905a852f3a9c4b9871515260e842948585093e08ec5da834509ca17b2137c16b00ba26944c6826f1332094459580e90b7639b46af426f86ba260a0e9c433152e2d4a0dccea71be105ae02c89a5131a05ac0dc899b113625d20dcc0591656415438f870b0f86175426141a39b4e33020b5c059034605ac4c241a3965610340b5cea70d7d03162f284c281472f2407d83c91e1a0f3c1d4827f003a008c0b181bf036a167457e4059934a06e437c87ad018a25cc051824d02d6017439981d7132e16fc3c7829700b217040fb87bb16c225244aa894f112221244398915182a31141148c711f9e1d9406c85250fde0bcc40181730806068c0e980610b2a337a02cc0c512e606e40b5873303ae265c4d2805d00b2028c1378999052e1e3c3d685bf0df21e4420b899107360aec4a787bb0792285c1e785ab05c90aee02083fb049a21844448915199e0b5c3458c71050a11d4240865b0d7a0fc424e853b0a9e1f843ac90be852f3144051426f8e66075c2f48996837305ac05389aa818b06e44d589a50df2028c126805902d60174399837d192610bc2e08c51132e3a645b0878f11ce1eec4a48955129e25444488873122a31146788cab18e21a2c3ac876508ea17a44cc810307d2120423290d10866101429687e105e6241c2f985610af216544cf85fb0ced028e02c8983037205ac02e87330d9a0e2c3a68efb0ea6366c29187210c8a028c3ed866f00f60bbc30d80c51cd5096610184e083af1e9414b416981d2357a02cc16900b20adc4c681b91356075c1ea8a1883af01742e089a50df210a462880c682d3269402e816b131a01640dc81691356096415b8a1912e61be480a89bb129e26e4215878f0f7618bc31985bd0b5e21fc4e1888115f6389c8018e43019e337a0b4c6fb131a06e44d58059134a01740b585e9133226dc1ca83ff08561be45e482b70e6605a43b6876f0f461e8426185e5125e3da429e849d08ea135c2468c510d7a1d442a9800b155e0aac54d416982d61ccc4d280190cae14b41c08a9b132210cc0418c5102d101664c681b903ae26940b5805d1356268402c8259932e1e94122c44f0a5901661c985c10df210a412b878f1db61eec07280d3129225544a88891109221cc29282f705f61fbc1f485f121a233fc0fc80590345075e4c181b9134a263412b80351342091433884b910f227440eb4245979209644cc89b7048909665e48259092a265a12cc9ab00ba269477c80cb048b05ac02e86cd0e660e2c50f8efb0e9a11c427e85231b36116475f8f830fb6154430d41d782d61b34399838b1df61d34291872104de0aec29641b982d6029a080c005020223ea0b5c4cd06a60f5402e89a512e626ac37c816b196a244448d8867037212c44cb844f1e1e264462486e283732744361824d082e26443c183fb051e2dd46678f2b18960dac3148997047a1fbc39d416b86a6260c0b58997089e075a0b5c9a500ba19741ea8973099a26ac4c189a107161afc38c8999065210bc2e081f70df21e3c3dd8955109230543c18949205a253c48a89510e3a1b0412c84e907d21a0c12284750fe214dc0dc872317ce05ac1e9c4c10bdd05ae4d289ab085e170437c878f0f7625240fb895510923054360865d04b225441f4894f122a13a412281b90e461fc44a989050f0640b439084c30ea2161c275882102d622da0dcc91d11220e6c3c1865d03721a941e985f0865301741ea897306521e842ba85968653269402e83d512e613344d589a113060e2c35f865d085e170437c878f0f7625240fb8955109230544a78915112225441cd871d0b2e1b4c39786c104b2) (ReplayFast.packedGroup 6 0x35f418a853d0f5203120d7c77f18c5065e4cc85610ad62ac20c9c94907f61f944aa88cd10ce285444889d10efe1e243d689970b7e0e6c21c89ff12b22aa479080b3002e333c375417d87f6269412680590fca1e2437c8cb513a62dd4488891b122a1c9c392836f119a253c3fc87b5209216f44634101818e0164080809482e31dfc4cb85bf07360de2063c06100b202543f28789134a1be44c1804513322fac4a78915018e37f40b4cf73145a24f2063c045133234044d2409988e611ac1068a62812b00cc4b9805900c226944d580a7080e025404c86c3046902664d58095130600d41c5847308d61d140ed846700fa064a04aca93097e1e6c568403380b201844d28095006626ac37c8789085e1f942e087b91292253c4a988e5122a241404c89a113220adc1268c511a5a1a2c3ac876502fa266408183850bf22f6204cc095006626ac21780590fca26942e087890f72253c48a895510e6252444886f900c202641268c51188a1a2c5b08cb3018e266408186db00b206cc4d240c7885e01643f289a50b821e243dc894f122a1be4628824d0d1632cc5b0895510e631144a48891090608dc649899681330184051806100b2260c01989ab012a10bc3f289a50f1202646fe8a5720460d8204cc9a50df20264051c0451331026602c87e51cd22692019c095028a016403083b9134a3e240538407049a324c2d0865d0ef61b0c10889971322108c1cd84390ade056c57789111232247c45a889114120cc460382310e4a00ca04ac0611d52028a030c05901321e244d286f9131a0254214825703ba0adc063806112e628642e6887910fe26ec4e8880110e2270c4a78c450f7616d42e38c51008232ac678897905ae2aec73f88c106da215c511829903de11040e8811b02e2206a030c059131a025404c81dd00c2031c3c489a5042e16844c88393038226642be8c5100b21e244d286f90852095c00c83f711ea2fcc103887910fe16ac2da85c710de25744e889c30ca6311467885f3108e32b446b8d9f0fa501864d286f90852095c2e0806118a22d82030c059018e26948338955110623d44c8816913321c3c4b9894f122a21cc4a485c10fca0adc3c486f90852095c00c89e91cde032c07280d3070a285402c89a50bf234ac7778061059a32ac67881ae80c3285419783350db201840cb89f90a0e16520b4c5c1134a1be412b8168818f0adc02c8789134a1be42148cb51d6a031c48d85c10b8a265c44189990e1e23d44b98991042e15f44e041dd80b202643c489a50df21eb404a898d04ae260c4d08035072607044cc81dd04b625cc33884b910f2220443f8f970faa40a44728afb10e2270c2d585b50b8e098c3b2825d0d09098e36684290032016414e865104c613d486282a306f637ec390429d803215842bb899f16ee047c135c7cb0a8d098e07786530be6352c4cf811f1691097606d83930852095c00c89f70d1212ac2548fd5168a05540fa819d053a200c19982f51181096e0ee898d012a02644d0839313063bdc02c89a50f1207044cc86f90852095c00c87e520ce17044a48955129e25444a98a15110624544828e6f0196039406983e9041638443888689094e12a46d681c70b1618fc2fc81ed03f2267c28588030af20d1c4be420b942a01644d2865f0cc2337c49187ef125a2c020eec9a5012a02644c187ad04163bdc4c680590f5a10a42e08ac283831be40748a4713ba39ba04cc099022b101c4d540c7934a095c63c80c71d72246a063c0d301ca0e5402c87930852269412b8c791222246c448823d10e614943f78c4505e63f6c21e8802814b016472d89a4813326ac4d285dd131a02540e080a6812b02944c68095134a026415b899903ba193c628825d12e62864020825b07a2098c0638767072a400c4cb891b0892219c0cc836b1575031e21586f9018e010412b8aaf13da120423c887910fe20044e18ccf05ae2aec8018cf119560db43b285c91c123c0c2c68115019e205a131c42b0df232d4793891b072a219c4cb8abb08920dac0cc425b92e6010415b898d143210ac37c82570032264472888f5155e21e443f848113a220046678abb160a330a0eec9a5056e01643f281dd14321b1c53e41dd934a10ac02c87e514e6255444188f5098902964c68095013202944c8817d0c9e323a0bec05902032d044d240a58856269437c83f7072629da04ac9ab080e26ac2ee8095132226ac04c82b7131a269405385a10d8625cc50c8571190a120c24380a5134a19744c68059132e107457b83951e4e21e4379823d1512410204ac9ab01320f4402c82b7014e0a3c052809481f311bc20a817d1179026604c864f1dc2260a04cc98d013226ac21580590f1226841c98983071600d44d2825700321f944f58a73097225244aa894f1792224450a8883122a39bc07c89991fde1b340ee89971572113453180490202294a0eec439180e3ebc66c900d08063c8417d8729016205e441f893081f301643f2878906c2269204cc98d1342260c1c58035134a095c2ee80a71be238e432e8973097226642b184d50ae221e4440887f11c2270c2db8c89013202963cf84be813322444e8898d0726269412b801900b2265c20e879308722aa420187570c423f8465c8ca280bb1e4402e4065938e168c318405d879e285c692405980b2077456089a500ba0294135809918a2)) (q (ReplayFast.packedGroup 6 0xa6a062c6cd003a15dc0628e5d11a2130c3968b7a817326341c989731d2201643bf801d07161e244d285190cba1b0424f8101133e02e43ca842d01b621e4440887f13a222444fb880513863ac4087899718ae2ae442781ed082234640b7819e821f10e455489590806045c14881771d9904064d286c10cba0e4c02c877f0f1200742b6811f0932353473c8291018e07242198f17118a222c43c89111192357435187251045031e21686731b7e2dda05cc50d0aee02e2062c5d709ea194205ccd93090902565da8ba90aad018e4c180591332018c4b980a1134205244cf85710efe16e400e8ea70fca1e2405c86cd012a26347508dfd14da3dcc00d81f7021e145405d858502c2156459e8e88812b018c4b98999134a0c8c23e80a1133216e44d2806312e615c44d083931d8601643f2801d043e1e245d0856307721dfc01a8d131dea1bc437b88d911c6220c46684d5048e19ec64f8094817301644cc806312e602844d08149133e00d400e89a50cba127c2c280b9131a09a487583c6817326944cc847d00b226843bf80a10b72018c4b980350fca1e2400e83b90ac60e4c5898d1311b2238c37886f70c4227dc441850320a21352050c0a11355026604c89968143007452440639306016403187e50f120074196898d003226944cc89a10b720e4c050856f08fa0cec41c86cd1d7a228c5d58d171162267c4a4894f116a24044ad84ff0a0a224446e81c716322c4c5e480cb157210cc5c787cf0be61c8c745800b025e058c75f855f005e298c24b8997095e13c437540a1803a0cb44c689a1072616e402c87e50f1200644d2865d067615bc23e8e69114624dc68b86f10dee253c282891520a2056a031c983134226ac00e8ea7065a26344d2830f152642ac03181b908c63aac1098a7f0d5d01866c783e6809b0bd417c880c80673c944bd4023930629440b4401d80b203143c489a50df20284217801d0b561eec48b8192803b00cc05c80c5009a028403080c7133204044c18c5102f6267c0be8991074a05142aa8e551a22272c51082ad218a0a1413f8023003a3eec02089a5049a14fc29e84ff0232246c43382d506d641b43204119818a013405080610066031c4cc80b90202260c628817b133e05f44c881450aaa3954688827f001a3c3c4cb89a50df201643c4842f049a065c2b6877d200633c4655876721a2064c2da8cdf019a0464409880f112e254c4738a5f04d629ca0c9c9a500c200cc0638999017204044c180c520061d9c6288cf1009a02840bd899f02fa26441d281450aaa395468889cb14420ab4142827f001a3c3c4cb86f900b21e24217824d032e01043dd8e991292217c44882d514be0dac5c9417d934a1be402c8789085e09340cb856d0efa01041fd8227023e064c55d8ccf02fa1d9432f836d1f21065e2e384791ffa1eea0c9c3fb008210bc801903d12362024098417d91de239c404813115f105ee0308033018e266405c8101130631444d2824d018a0284217804d00b21e2437c85770a1a05b42d585cb0bae2f1481e87bb16c2130c443865f129225544a7889110e62454622868b08ea11e4240853b1caa0ea418a89971862297c4c884330556354a0b6c57709be352c85d84f50412431445e87fa820301641c586cd1bfa3954080816d00fe1924581416d9caa2d9c29e8a2714162a2c7dd410196ce14ec6b08a0a81730314050842f018e2664019804d00b21e244d2865d0ef61b0408089830da22c840208cb51d6a264448889190b5616d4787891d1172265c11e816d133e15b424c8be915ae02e43928e7e82db15dc28683371a9604ec45e8a26820301840638999056e0112050c061018e2664019804d018a01642e8864f152a1e444c880450fae06fc31883fb133e37a40b7811f11e214f4269876f0a1e265c07c8a63089a0282063c04d00b203143c489a50df2031c2178214818f269401980c500b21e2402681450a32097c080847d0df2174432780c713c626444c1824d18a2010434589a71576305c488891b1232333c1b688e5101222e425b8c1109d605b42a088a70b02218a0b6c49b103222b46e58ba482031be43608b1f16f2244448d85d1018e274440488671322250c4c140c787160a6a050c61f07d90136019806112e6085c0638101133215f4081903502da07545b287770796028400e9103009a07940cd410180660184063851f018a260c62889a5049a1eb464985bf00b21be42e282330589031e0198ef6818b00cc057c5dd1355028e3c98876812b1fcc4de883d02f6311a019c03312e6016403089a5012a1e24062842f0b82028c75a80c7133202bc4c88101132e3a7478682ab1ca904064d280590fca10bc539895510e61be41268c45129e24544248949142a22442e081f704522acc60a8fcf01b21fac8048810815f00cc4b98095018a028c06385c1134a01643c4842f049a1f94539894f122a25544048951129207dc37c83fb0efe31445b08cb30d1601044d8883507d212040ab8a1b015e248a063c5c1134a016421787e514e6253c48a88dd0df2102a051c061014601644d28095018a10bc01989730f121be410a40c580b202543f289a50df200cc4b98061018e04044cc8791194e26440be80c513721b6a062c9990f22269412680590df225244a788e5122a064c1d38c511a421a2c32d876508ea065c0d7899f1a76) (ReplayFast.packedGroup 6 0x3bb43b583d705ad029606880e100fe018c1fd80590efe01442b885b90fca1e244d2801d0146258c4ad895d111e219c34e86790d021474049885318620e5a051c0d101c201643bf80510ae2018c2dc87e50f1226940e380a30cc209041ce8089109a244c5e040a381a203844d286f70de201442b885b900b21f943c48dcb137a17dc2ec408990be221c1fd80590efe014400e809306960f9203fc06307f601643bf80510ae216e43f28789134a00743af8beb110e20bc42f890112b6253c0e388dd1e0a0224070807f028e13bc44e408980a201643f2878917d6253c46e806307f615c400e89a51a26121c380407f80c6269402880590fca1e245f5894f122a32ac2b885b911ba3c143af895b0efe24040e3894910be20bc44383fb003a03846e781470fe21474049889f0cfa028c218405380a6018e28c806300a1014e00e832d131a014c2168421179236944cb405380a201643f28789192e2692028c05100fe2662028c01d02d202940288059003a1e2408089a1130600d475384b901123a8413480cb020a06bc2e28997084e1eec4a489551122212460382f1057e0cfc02984e70042069403981ed00fa01ec2338468820b04040528051006a008c25c4101814a25cc028801d07f60dd44c840a580a2007410b832d131a2fc4755831c80a300740828051042e3692028c01d02020144359899080a3007402c8101020a0cb44cb81c3155a26341ca8793042e269421c81b31356108482683db014a21e443f89bb05e2274444889c3129e2aa46f68ac108de07543dd86ef0eae01441a18587023107564d28997003a0414196898d036626ac210805903862ab482689bb129e21fc4e18ded10f227445548891087204041ca87930b66074453b41b3803a06cc080c01d020a265c10b810117e22642080c01d020a0cb44c68101015d070e00e8105042e070a080c9a501d2416c2e2887913be224437886f70201073619c8a6e820b04144c8801d06e9065e6928c64820b0414327801d1b4a065a0dfc1bf0c6201c40378181030a130c0cf800a832f00740ea88d1003e07340cb807f020a193c12f8e7509d6076a0eac1050c9e0074560846f039a0adc1e8819704be076c27587510eaa075436885df0b9e0c9a0eac07f00b239d432a81d503d2187a0edc9730082269423e8c51056e0b7425b85c3117622d44048e8483ab016400e8ac10caa1fec308846683a31ecc3ab41cd820a193c00e81c39d56260a0d9c5e118a506be00e8983035e2ad44c641af92e6269412f847d13f9041600e81cd134a265c08281af09f226320d7c997032e109c02c8793134a007452c8215003a296406e8059132e065c21385c5020a269437786f10dee17444c8877f035e20b4421885d036622544448aff155225640e08017050e097c65e8cb116a906ce00e8a59084e01642e88991035e23642e280dd12222b0460382f1067e08ec4e441af8736016421c877f0f2600744e8889115fe256414382fc832f00740b4c9ab1b4e0b0c6294105934a02bc2e28105131a03a44ed89df10f21bc437b889102022682082c42700b21e4c4d2801d14b2260c10a8089803a1bbc0444101872a107c02c8793003a10e449a8c07069a06ca05cc275020a0f32044c269170d01fe03f82170fb201fc2d089a50172007403f81690afa02244c682171322040443c889113a20e4c54d80ef00b21e242168019155a31440be81970b56172c56984c30de206bc4cb843907b6256457f81b384460bf20d7c71b21ca28120cbc9a5020221e450a889113a20e4c02c8789085a006400e86530cb217cc27d816d132e10e41ed895915fe1f4c11186d905f905f637b819682db298c38d4101885a362a044c103148226241e7407f80b206bc3c480b9056e146400e8089131a29640be80c513222b040d989970e26109c0ca899f1a7615dc0b685cb0bae01fc26186af19da0c142378467020226b20cac43907360fec020856d023e308c5a38887111a224c57d8403032a055a0d9c01d0112355c4c640c5994e1bfc72a40bd976613ec05e865481130224327801d137d02264d280b904a2314402c81af0f120074216897307fa036c02083c310f2220443f89bb1122285440288011386253c77582d7050a0d2404483d11d3a265c062856d0382171c2da81b30cba13a41448eb10de2434425d8c351ec106ce2da85c7072a10b44d28251003206cc3d886851956197c2a282988383342449481f51f1906ce02c8789134a2bb470d8dc31f5e1bdc64e40c581b610b44d2825107fa0f0c4408afb003a32c47e98155038624a2044c0b9134a31440d7842d12e601041fe80db04a20f0c43f88011dd60b5c1a4836b1376253c4e18881100a21e444889d1003201643c4801d13220e4c76582870366265c21c8cb9018a24a40fa80890a6a069417e87b1191506ce00e8dda835f00740b440c5942a274420f87930032146421c895914ca336478b80c5050a127439190da833f1e9c457419b87c60f741cf8bd283270484583417d803a193c1f9415d82ba05d42c8417b81e204b415241699356292c62941619d4a0ca20adc419172e1ea43d3811980e2130a087cd6d1ea6368205cc9831dee02e2080c01d00b207a4321846706ce3772062c891142a27dc7d784030fa205d40bb881e817302bc4d08035008a26344b9838b017203144cf856d018e)))) (q (q (q (ReplayFast.packedGroup 6 0xd3c11183e6811300746dd40558ad23cda022c0531322015408a801d14b2016402283fb000201443f28089132e34fc5638b7e81130074022828f14b20fec028800103ee0e9c2ba8089105a217453d82c71f1d022600e8d5b00b2000402889a5008a0a3c56087e50f121b0c32e877f14b20fec4e8891d142a3cac5048727011208ec129824120021fac0058e4f150a0c1c04187170679022602083fb0112219416b40559322014c08a8059003a296402283fb00a200040fb87e50b8201544cb842716fe25244aa89d111222854404884912b2301c66c8835182a0a1c06c834e80ab007452c8059008a014400084cf133e17043f283fb03ee356c628857500820264800823b00aa20b442e88ff1a82055c16b8093184d026600e8ac1074e356c0058c2d150a35f43d488d080ab285402c801d000201442e089a514b22b0402085750fca1e243bf83fb03ee014c044895310ca246480f87b505ae0b6c37786f705160a1c542800b015a026434380550ece20bc6a0820a8133014402c89a5090239fc3f5892b1601015650a89d1000201442e080590fca1e244d2877f07f607dc029801d0d0e1d9c10580d91a821fd441880551206071c1a54089942a010402885750002170402c87e50f1226943bf83fb03ee014c57d8905106a3504668906f0b6227c406680891226275c7f1901f1cfe0e74491407f8a120492037c0fd0af204d42ed8e3b013500ee01c84b28003029400e809900020f444c94001813201bc028801d00b226943f28101023201fc0628001131a0ff41288c67132e01fc15b8145003a030c377803a818711241d680a31186030a000c9a50202007404c80c5131a094403783fd02321b0c02880590fca00045af8421132e00ee00e80c500a201641e288d1016d000600e8099018a263402885bd0b5e269408081190d8601643bd865d0fca1e2403786ef0de21ecc000899715821124051846880032694460810510fe2004440890510f2285444884bb10d21fcc12883fd00a6014400e8059190e0e54806904114460004410803b0bf20b6c2b58c248233014c4cc81190202014402c87e5134a0264037801d018a26341fe825118ce265c00e80c500a201640a386ef078a23420a3c01d016f11245f680a3016e2b040b08307082206b41a1411980a201bc03f8575134a040400e8099018a2634128806f07fa051c02885bd0b5e01643f2878907a204645af8421132e0eb4224815b0cbe1a1448d880910ce010416d82d706920a141fa81131dda055c0f9892882b7269412883fd003201643f988c7118220a4454815b13f2258c4ad8883122632ac3428f451809056e1fe805100b226942fc85fd0c46189c24d8041096a22ec44188091c3a336a08cc0510b7a16bc4d280590de21ecc08c88c1020a17e431188a91102126c45c8cca828f31440804119803201442de85af00b21f943c489a50de21ecc46089f912ae041612883fd15ba2782080c0350131034611d806b068902664d5899100a201643f289a5003a01bc03f8099008a26341fc898301a22b040ad816111f2038656081bf016e1c14185834300d606c477840d1932e10e4210869f043e16bc53382211612252435040b7837e1b844e384c2813326ac03f801d013201744c640a3840608345378a6301020c0c0d4834281332694128806f07fa014402c87e5003a264434f899711f23692000c001016e34ba037c099014a25cc03f801d14b226ac4c880a300a201643f2898d003a2f244db86e1056e0fdc55681a70d3e271c560899709862344185819f067e234c0378280814b02942f3801d18a50296029801d130e369c56840a38372260a03fc99900a7014c050406387920f3c1d58d2480a7018c02880590fca1e244d28c97003a028c029897300a201643f2807f01ba16e40fb8df5133e10b4213898d132e11247fa81968147014c4b9805100fe26940318cd5132101fe03f8099803a1aca03fc0510b7201643c487e500fe1ee44aa888312922744031805312e626441fd8bd5131a026400b80d0813301442dc80590f1226943f287b912aa25242b88953120a018c1fd81c50efe253c46e8f05101228544e889d701322d2c62785270ed2121c6618089087e2f4c1208b54813301442dc80590f1226943f287b912aa220c5ea898d129215c44a9890500c60fec0e2877f129e23747828a1513ae032c07080a30112346c11d867d0a3a1c441c883ca80ff0074359805100a625cc2b880630b7201643f289a513220fec188807f002e029408c8098814b014402989730ae2264403183fb062201fc08089a50d86005c02c85b90fca1e2400e8099110e223446d89d7120a041204cc01d158201644ac809880ff018c1fd80590efe01442b885b90fca00744d2807f014a086c0208bc709e2221c417885f028d05a61d28bb317ea0a9c6a9414799a22e2c1a58cbd05b1046644388db1c4219fc29340d1803a01644ac80d11d8e265a080c063002e01442dc80590fca1e244d2801d12c6256c44788db13ae1efc4ac8100820b1efc102810197d6407c218867f113e16b43f940d180b2256436d40a580c60fec028857100b200744d2896312b6202444788db162a1c0203fc07f00c60fec02c877f00a215c43f28789134a007407080d1014a23fc4848901120a274450a880910ce233446d869d028e19e4340851d0076) (ReplayFast.packedGroup 6 0x6400581610306062c4cb843906fa1f9432787d7036e267c03a809d168e083c3a988890be61c8c31e437d84ba1e24133836906f324e44a442c58f520b12044c00d13560c74132825d04ce04540be8fbb04b6014c11d8a010fca264434f82bd132e3a9405180e0801b00344d5402584ce2c9483a400d801a263401283a501110096006898d074a2cfc01240019b8e00021bad09500010dce2988000815302a4000436994060002167c2cf00010d9e652800086c30dcc000435d90b600021abc35700010d4e247800086971c240004137826e00021a4c40900010d1e77e8000867b2874000400f801e000219cc38300010cc682e8000865338540004327a086000218eccb700010c6e738800081ef03dc00043199c2e0002060c0c10001007600e890e862f399c000431592160002180c301000109e613c800084db09b4000430f965e0002182cb3900010c0e67b800084ef09dc00042f998ea000217acdb300010bce5e6800085d721ac000426584ca000216eccbb00010b66654800085ab36a400042cd98c20002163c3eb00010b163c6800085872b14000406d80da000215fc85100010a967b18000853b43f40004299a21e0002144c4f700010a06265800084ff42c4000427b966a000213acaf5000109ce295800084e3397c000426b94260002134c8590001099e33480008087010c000426395920002009c01d002509866b7800084bb3d5c000425b9a46000212bcb290001094e364800084a33814000424d9f860002123cffb000109061cc8000847328f40004237997e000211ac9a3000108ce7e580008463202c00042299dba0002113cfbd0001088e7d4800084433eb4000421b9f72000210acbbd0001084e6bb800084232a7c000420d97ba0002016c02d0001082e2508000840f3cb400042059e5e0002101cc0d00010806479800083d33b0400041e59afe00020f1cdb10001077667c800083b7007442541d595b200020e2cb310001070e56a800083671a5c00041b184c200020d7c273000106b613d80008353099c00041a7891600020d2c6910001067e3478000832f1244000417d8d2600020aec6950001056e34c8000828f1a6c000412d8cda0002092c66b0001046661e8000822b080400041098d9e0002082c271000100960008f570cd20dcc2c983a519763d244b981050a82150c012849d1a222b3c35a8d7709861cd42e5859f1c8a13ec889410580023d5c1d28cbb0cd2146469d810504ce0aac66e82390f9228e439a8316820b3954653410183c6187206cc0010cd23d5c1b98201093a2f343648d39159e03c40968a370b4a130a066c7a30e8d031628789ee801b2634006897302060282061c57912e102962e0899708720e6c2df877f0fca1e244a48951112228541188c07080633648068a251e420bec0ba88bf18b205c437e847b103902860008a4118d5026e00086691eae08043998cb706e62a3c35b4099800215e44db8bc914aa059c4be8baf025e0a8c4924093800219a434c91070942159c71a8460801b00344d54089800219a47ab873306e6148c35a8d7d093901660008f571db9011600086691eae0dcc56788d4801b01144c6800d056e0142006c001001a01640448d7f1ca900960008e5504ce19a47ab84f716521a5c2e5850f0a6600943a48650811300043c48991056e2584044842f012600042e5850f0fae14f44cf8491032a174c005409380023d5c6548b3906f60aba044c00112c203dc597800b1ce23bf42e58aa480b300044c88669099e1f944cf80591caa099c1d48f5719ea2ca427b8697085e1bbc299810880b300044c887e50b8207dc3bf878907f6003c15b81450cd201044d8807d085e3d5c02c8997087224e4518882d1086217447f89490bee350460a8c1720de1ef437a89bc80fb33d4000400d856e0144000805d0f2226441fd800d152a193c3eb8631133e05bc08f84d3132e0e9c0c08e16801b00043f2879112c226441fd800f056e05143348f5719ea01642df8997127220b442e88ff008226c46688c17001a2254449888912b625642568cd8801b000421c839b19ea1f943c48c0708060bec179800d1112257466c8e9f14490036000816f1eae256455482850226045c6548a430b0e002c00687ec80b300047ab866906e633d41d383cd1aee062c65484c316721cb4547405380023d5c1008ac1026e1d32028c0010cd23d5c1b987330c8a148c35b86b50fb601f4783849d0c2a13da022c001028a19a44c689830d962b541388d0d07960c64175401d8cea0006029899900a6045404489a5003a016402280c5131a00d41288019000201443c487e50b8210b48338fb51292253c4a988e5123a24544828c790dee024c4b9849f0902384c4cf85f90daa2f62049c9a504a20004028805907fa3662044c053022a007402c8045018a263400089a5006a09440448973128a265c20f839500a2419c4aa88830782034c07280cb129e24544a48a150fca1e4c15b801900a631440be820b0d0a4104378892313f2141c1c24089808a269400e8059018a263401a82510002014c02883fd1b320452022c0531332264402c8045131a262c0508393134a0164000805300a200743c487e5085a419c4a4895513a2224450a88830f2a25cc0448997087240346038ab719b2289420186d91a76267c2f9817502ba15e42ac80e50226)) (q (ReplayFast.packedGroup 6 0x15e42868d7d045a0c4c1db80f1177e14ec30a82890986069437640338f4a003c133873304ba1ad435b80450066143c162809908be40943f1404584ce1ad40e18e8b008a1272037c02b00de096c007857d04ce085c02988d105e6024c04b8265033e350c6f2406f805601ba04cc50f13aa0b14016800a80df096c04d40538992172c32940459fa235f2019c26704ba0d8404c402b8066003c03789ab001a0ee4029842b005615f40bd821712da26bc5f1807b008900ae3f28789001e01bc4cf80fd04ce097424e86b500561c8c3778daf1a55014e019800f00de0362022c4fb071e0b8a015c2571942094a007c0a7005601141e8800d135626844b9800f00a602fc04f805388aa097404e87a30a59003e015804508aa25cc1e889a107fa003c13380a9019a234409f82f30986082c69c85d70402056c02080530ef214f4005823b0f4a032c05d8997172229141fa40a980561ccc08a82eb0151014e287911904020aac1328bfb098500ae053804507a200344d589a112e6014c015809f017f092400783fd04ce007c12e83050a1e01048468ae110fe200416b82850d6e1ae43a0849d0aee194204fc3d113420adc1dc826704ba04dc04f825680570f444d0842b07fa099c3f2802b0dde2af44aa888315ee265c062830480570f444d083fd0aea01041e889a10492003c15b83b904ce097412b817d194211d4015800b04a60aac24b849d05b212cc286908d1176220c5704053808a00344b989ab00a6045405f40d58b56166c2f28c6709861e9c4cb40bf87a2268402085750fca003c1fe801904ce097418e817d047611d46cc80b7132e10841ca904d10f2220443f8891142a22e44008c87201a3a0449482da813f05f466e8ca11f75026613d84c280a30ec4286805102723a1c08080c88113065c083893280a3002c4e38ea5147624ca022c8eb0f5a014401980d5093a0112028c991001a0e4c50080330772099c044823b0132032c01380bf077e220457d809f00a209f488c86cd0ef20d8429140518362014204fc97304da09944c18d9502c1026611d897304ce0264215809f1686267c12e83610e66027429180ad8c2a1f6a04fc26700a21b340e181b10116027613383610e660c14054409984da0142044c973001a2804019826700a21b3413481b30dde069c291809d013202240b0409d81b617044ef8245132d026613482670d9a070c39983051d16022a04bc26d04ce23440be820b0f421ce452e816a811744643d189c7149e002c2c181830c2a16a2044c7331d1500ce01989aa80b3087c0d140338f1200cc00680190772099c12e836113220e4c04b87e50116016454d823b1306096c1c582cd036210ac05680f10a2202245be894912aa254c50a8883120a0f040728171013227542f740998b821f943c480191ed2089c29e899f0ac206942fc899d0c5618da044c25d04ce2f2404c89c7060a0b64044817c813302644cf85f917920b3428880f10716096c133825d038626441b0853d034a027c16c84c305be1cb40b1874f129a13f404e81b6813f2f24078804d0306265c0db8439144a01d44b18ebf071a223c195409784ba099c10b809700a63bdc39f80970afa0974133850d005a09f4117822b1afa0b642cd835480a7096c02940978afa097413382570512007c11386590ca60d5427d87410c1a127404082a90d75022e00683930f1200643f2805904760af44db8bc9011610ac5ab887d10f226ec4f285bd0b5e28544a7899f1bce17e44fc408b857a1f9434f80e1132d016618e836912aa220c47a80591305022616f8a7080b30e2c133825d03860d8402c828903660b9c177910d0a1e0a7c0248ba300160204078812b030e059c3b8852f18aa2ae2019c0331355019612e86510ca613ec4a0404d8a1e0614032893a806702240068a0107721e242158097047626444b98b57110221fc4dd8afb10e2253c01982bd013e1bbc0d28305003e1eec19b85870a1e171c4cf853d16ee15b40988673004e42e421f8441011600dc0ce80ad14460134199409f84ba08ec5ab887f1002093412e837b218a099c0be8a3316060e2c39684fb041602042e5860d0ca615842bb80c7133d00ce11d899116ae21fc400888115f621e44e88393013e1f9454a820f034a0c1419b850f133e14f408f856d168e032c019420f84ba08ec107824d930604dc007804117021d32107c25d04ce05f40cb864f152a0d841318a3316060b340b0872d09f6082c03a8183036d027e215823b13222d5c4dd894f04ba21e450a83930032099c28c887d157a379c37786fd02fa027c32784d10b0e16241bd82d917963c1c2198ab8813f065c4dd894f10f228543c4801904ce371453389f9132e17e4126899f150235f204bc089001a10ac3c48a01132225cc04b87951376253c5be87951376253c43f880111022bec43c89d101b610ac133825d04ae007c37787bb013e260c007824900820b5c5c68285133e1adc2bb87410ca1027e12b801f04ce0974144838b053a027c4cf85770e05027e08f826f0261025e0068089140226444b9842b04ae1bbc04b8983001e23d4124804110fe26ec400894f05b62af41b587e50535025e133825d0366065c14489c704ae25cc1c5820f1d160a7c3a082e90096027c04b82ff132e0df43f2865122264094130420f84ce09740d981970512271c1b083930f12) (ReplayFast.packedGroup 6 0x2afc0a8405998ca329c0798212803b029c00e89ab131a01bc00185a10856000c01a8249056e00344cc83d112e6158c50c8573008231f45728879110221fc4488afb11c220044388ba502aa3fac089825d00b21e2403e803300d20b44219844900ca265c37e83950ead01f62158ae5110223842e290531c6238f47e6882b025101a60018035001a00cc168828507ea019469c86ef069101961978335069a021c5eb403386da444200ec003006a26344d5806f001a26642dc856f0856092400c806512e60f543c487e51146007414a894912a610cc2248bb301d2035c4488a15120a3c844cb8083038e0e54375401d800600cc00689990ade16e4215803504921f9414a80cb01d22f24001800d13323af412e899f026a00745884065800600d400689991ca6008a02fc83703fd005e327801517da234426185df00e206ec0e68017037d00c622483ad08b62b8c35886df030229bc03483730221009e22480f8803b0d4c0b14017868a009c0c08110802b0eb422484da8007005403e80150bba000c00b8031003a005410b800d04ce09741828257046208440d68213062e295c2a9401d897a00344cc89ab000600c401d85c513220d2c4cb8439065a16fc00a82170f121dfc133825d04621bbc00f87bb06aa25244a7899f1122237428085651fc2301c706868d205a0bec073801c807703ec050403180be12f4006899912e615cc0188997002e260c4c883fb000626ac3c4801504ce097408c82310b7e1bbc03285c501ba1ab40ca909f02be1eec3048513110e20bc45a811312aa157c58782cb092e00ea032c0150006099c25e800d04ba08c400f81190062005c3278e750e261d243a0846f0d6e12f41b182af000e025a018c03100bf0054006826704ba0c14118817d06f613d418b84dd218a39f2018c003074e0034133825d023208840c58212802f0264001c9ab131a0274048809f132e260c0528991087210841fb83930f1200344cc80650b8a03a4705893513be21e443f89bb05160a1c00b88911002301c20186d702ea05dc01882fd000611dc02f8039049e1ffa018c249084a1bf4190803103b10196182825d002a003413380650bbe08c2032c01504ba0c141bd89830f1226443bf8065093a0a64391872d098613d418b9113158217cc33388f4814b264421c842107ee0e4c3c4877f001a26644b98563195e360c7a088791102046c08b89d111222bec45c88e115fe256420180170ae62c3c7f5803b093620644568cb119ad00ee2b9803b091230c2032d0c50af60192048c98d013e26444cb8421097a260c1fb800d1332099c12e80910152171407480a513bd02a600a82171322265c21c858707ee00344cc877f0b9e0d544cf850100de23d4124887907b6296c4e8902d05ee0bec55481db024604847a7406f84ba01ba048c9910872260c1fb800d133200544b98563195e3d046c188791102267c089811b022e274457d88b90c12144c2af895904be125c7738017161e00ec25a8091186102963778230813f0054699409d802a0e2c14e847280db01b42f087c281370eac079830e812703cc1f0407d84ba0162022c115008901be006826703b900ee23f803a80b30164133873301250166133873309c5010e2258376802b029c00a8023801a099c399825d0d6a0afc24e852304621f6c30a8304802b01640118983001a26644d585b913221f9403e806f133e005421788a312aa2024052834b188625ca00ac991130601f4006825d002a0fec02189731482084a037c9ab1d7a05242df834b12e5005612e87e5001a2664133806f132e0de400a406f874e0034133825d044206a410982231ee6062c0c087a7060a130c0be84dd03790166011898313562644133898d07ee016403788f510f22744399825d013a0a1446b84330a5a024e15f852280df026c02cc023130626444c683f7072600344cc89ab0b721f940378ea3132226ac3f2802313060fdc00689990b720162037c991131a26ac3f2802313060fdc00689990f1240142dc89730ac6341487983a1132e1614006825d022a2b04051804508d208ec2198bf916a1008e0068999135616e413382b70d9a027c193810500de008c0d9899701261bbc23a878f084e25cc3dd857101ba253c46e8ef4813f027c36682670e660e2c3a683050d6a1e8c056849c813f26444c683930d9a00344cc89ab04ce027c74884b90152419c074842d12aa253c44188dd078208ec2b78ef508ea06ca054c9ab001a26642dc87e5037210ac4518949142a00644a989051d7a15bc0fe889113a21e244cf8bc907260064366838b157209c421987cf0e4609ac745828501da002c1f3812f0e963afc2018a63132d027e4d587890fca2634366800d133216e44c88267200a027c215810d114625cc4a48bc91272415c4cb409f932226344d587890fca00344cc90050b720bd437787b5129e06e446e89730ac615c477a847505a90276133873304ba1ada04dc73304ba0454560874c81331b340e28a511d420eac0f1800a812f01d4040817f0375024e006827504fe0a8c14f8ba300162f3c07f8271008e15fc5d7813302c501be0828268808b0754015cf7506890036053802b001a1154133825d06c218d2019cd391329003e10b821914d10036037802b001a0ee4007800d077200ac019400f801e099c399825d06c21ad435b8523093a))) (q (q (ReplayFast.packedGroup 6 0x265c074875d193200745a58ef50572093c11f876508ee21544de40318a3201144c8806f130500560018ac1022a00442b789ab0b721f944c6851912e6158c1918e4b1fe6265c00980a300a211241d6801517da130c0388031068a0d0c207827904ca2dac0da89cd00150146001897313060104051898d0a32158c4c884690eb60344531404780062e2456080fd179211a45d9845108a601ac4ec82b1042a080c592800a808b000c084838b04da08d408a82e71eea0d02009c38b0089004620389990006015402383d10ef6127c00881451c26263402889ab1342267c3c487e508563df41af84990bf224842fa87270e4a01d442388a10026265c0349039133a07c4221401380061e243f285f900ea248439287270ef610ac24c85f50026018203ac6fd0b7a13b46d6401380060e5449087250e4e17e424c877b108e1fa441288ab00ea21e4459801316da12cc51182c1010a321a03ac0030bf212643bd889111ca28547d78d8700fe406a030c003072a092421587e50ef62bdc6338879110216f44488a151172211c7d78ba680a3000c24f8e13131a1dec4d5899f0f121f947be835f093217e449087270e4a01442e0842d133a252c2fa81f903e2302a028c003022a2b043c4849f1c26267c5e4804903be11a44cb843317660e5478a806b12c60d0c44c8b228023011c1e8898d002201444b98e191341014600180551432011c1e8877b135625cc4d087890fca10ac2ba80411efa01d406580cf01be01442c1899f093217e449085f50e4e1c9403085ab1296286c27684f11539018600184990a7224cc03b84ff08ea087452684ed137901461e889a1049210ac3f2850d00a216ac2f289c701aa21f401183910ef10146286897307a226843c487e50aea010403a80cb00a2018416340758006092421583c3168a21fc4dd81fb03e620044a782d7166e0a343fc4061800609244b980410aea10ac3f2877b1266094423a8997072a2bdc6338879110226ec2d785bd1122285445c894f201a3ebc7408de7144501460b080608023000c02a8047131a28641e889ab12e626843f28f7d00222a9c3c5401180060f444d08973008215d44d587e50f12045456080b7132e10840288583133e12642fc843b00ea01dc2d58b691fe6319c4a58a1b12aa004411f84f103e6220c6db4077811203d203ac003025a0994100820302b6130c23a8a4f17d2032c45d888313b50146001849f00ea058403085e5138e014426140758a1a0454560812d075e0ce413282c704060c041a287ab04b201ac2d3859f176602047ce81ea80a3008c1ab805100150186001850d093e0224499800b034e34e402881391d0e008c2d180c880ab2cec023c4070006011c02a814500c226ac4c68991130610b4833828f12920b24472891d1ba101860018055008e26ac4c689991322260c1fb828f00c2000c1fb83930fca10ac1248eb300ea21f2030c3930fca01244cb8421043e018403ac9e5133d0156023807500aa266203ac4b9135625cc03b898c80ab000c25c89ab12e626344c88983008201542158d3080ab000c14787e50092265c21090890872087c4af80a9110e22343138a671126275c57d886d1c4d012608a80a3067205840704047808e2662022c26d02120112023c003013e0e2c023898d093e26ac4c887890fca419c2e0894912a628544828055133e34ec2bc8049132e2fdc5124049800615e424f80950af20e2c08489fb043604b40d883b3151a0c340248b1c808f027c0dc8bc9136e37c42368baf0712145c0f080470c6206d42f2807480c3000c21c80a90fca1e243bd8569153201844b1895b1132275c4518abd0b7a074204fc4b9131a027c4d5897300ef036c03b409f821212e44c682b71ca2012c4d589910f121f9421580a1014a029c04f8996814f10ac4b984390152299c05380988153000c3f2877b1e422a446e240a7819e037c21c842b0fca1e2453383511fba25244aa883b11221e6466240a58b5617944e3887d098608ec19440a1856e032c0b08099025a06c44dd8c8102b9027e04489331502069c04f84c306523ba4166825907c1027e12881850f3a0132025c0030716045411a826d068a065c19f806b13ce012c174409d800642840a5409b86ca1cf204cc973006a1b7204bc00307360a3c3c1878f0b821f944518439129225544e88891142a08f464c88731c8e2acc201900d02ea049c412882910561fac40a8fcd04963112048c3a70f4a113c2098adf0dc5021e1d3844f0f4a06440eb82a1082a0a5c30b818c80ef419c4aa888320c6264200bc449002d01be00185b9051e05143f2878906763af416487b880d30f545e48b890892005430c846908ba22f2032c8bd01c60202027c0030f060fec147894912aa27444048eed033500a604d8775025a02e400540258a220b0a011c125098500762168294801b0eac07983c88007000c00e80c1001a000c00e83a5059d003600e8003074a0b7402c8023006a0adc12e800d035a084c0278025055a431472284fb071e02ac18b8076801b0074001800d04ce344410680290365008e4d58023003a000c1d282dd00b210bc00689990ade16e401a83d104ce1f945be8ebd04ba25244aa894f133e224450a880911ba383419e81a9035a084c0a58515027210cc2248453132e2acc7f0806512e6295c0c740658ade03740fb80410c96) (ReplayFast.packedGroup 6 0x10ac1248b4515ca220443f8afb10022e9401982da802f002408a8ac10096005c2288453176613ec0358ddd06861ba44ec4013800600d402083fd0d8a004c4cf84990ada007c2158249004e2d141e1888110fe2bec45c880102aa122416b811d1c81009e00182490ada126454a864f00820ff40658027132e2bdc43c888110fe08f445c88011e8a2fa425a8ccf119e131c2794027875a0944013401f952a193c02580490179004e0018a950c9e127c2bb850d066e1f5c503810f0cb203bc09d81610c1213ec04088bd054e130c18287c90e62067c3a64011801202bc0018009131a26444b9801113063ab44cf801f00820e4c25c80130622082469883bd14de21e46f19116803f25cc3fe85628027000c4b98011130601044c8898d062234c44df4011800626344c88393097225cc00c8009093e004c0f6864f0f2a036c2168879110200444e8891d15f6267c00f8031006e266412f89fd170a05647218f1f00861d9425584a5173a0f6435340378aee05042ae40318c12191c1828330803f007c32683308027000c3c4898d13220e4c25c897300261e5406d842d10f222044dd89d115f623844a78037133e00c44cc825f13fa291c7f58fd5008611d423f8477046a2e7437a843f144500c60018009021212e44c8849f0062265c5548113050500de00188e501b6006424c811f0ada2ddc5c68bbb0a923f54021843f006e0a44284880c806300242bb803114c613ec198801f0cb100c600180090aee0e2c18b849f0062007c2e582d30662130c32187a70dd23a4c2ae8a11083500c628685770fae196410d865310f642e427d87070c223de484b84c280270adc1c58789131a26441c984b912e600640048013085600f44cc856304be2f5443c888110fe274444888e110e23fac026899708722aa40188cb908063f8408b817900be1fb44208057011e09547e68334809b000c5ea888115f621e44e88393033210cc5318c571b06235c0418e4302360a4a01ec003002610ac0848019007a267c24c811f0ada01344cb843909a62aa449f80b1110e223406f889311963f842a4854b0a0e18043f6404d952a0e2c0cc843314c624fc27d80cb06620134182405b8c1e15ec2ab876f0b1d0156001843316a6074c1ef80830526390a028c0091219012e5608198808f0454084824104da13ec5a980650c261f7c3b6815c808b000c56081150212090400980fd04da0d6418b84fb05ce01cc1a0404383ea331a01ec5770a1a2a5443d865301ea182409681b10511004e12084fb021206e40e48bb3002500c6001898d13420e4c01a84b912e6026478f8b7310f2045c01e803713a21cec5ce87ef07b2090c626401187262dc2004c2a500220f54004401580060e4c08a8ac108de10cc5a98bd100d6221c5658344801326ac4c6801112e626c41918009006a11540208015085a170406d81f71b2a2dcc4178391072a21144cb81a10f4a3e7a00ac00312e6002401a80410d8a0f444c68323136226ac008801508560d6c1248997209a0e543c78879110221fc4dd889115f620044a78ccf05b60db401887f900f22294223840105f60c843dd85bd0b5e231a018c1f3135233340ab401580220b92004c003131a25cc19189b1002226ac24f89910726002421685c101b607dc3ca8fab1e3e2dcc43c8881133e044c020803713a224144c181d302120e2c14b83050e9a0cc439784eb098618e426b85f303d2157a004c003132225cc4d5898d00220b9421580091556260a004c0031356263400882e5085626441c98973064626c4084838b092a265c3c78015001221e444089bb13a2239457d88e1129e010c01889990b0a158c1d1860b008a16e471e8d650c963fac2f186f509fe1d945158c1c8087000c1c98973064626c400c86ef00861eec0e986331c850116001898d085626444d88973093e26642c285630746359477a84ff095631b42ad404380061bbc18287bb052e18944cf8499214d00c61c5874d06621cbc01882cd036206bc752808b0986082c26c89328063051c0ae801d032e04b40b0808a8013000c08489ab131a0044172842b132225cc191849f17aa2d5c36e89990476032c194801d0a1e271c52780890b06022c14b8615001211647a3401d860a082c0a340158f1e04244c6842b12e60c8c4d890f11332028400a89bb129e1edc3dc86ef0b561d3414089330e5e082c045812d0362057200ac0030f1e2634215899100322d5c36e8b0904aa090c7a28fdd11fa2cdc4a4895512a62744404890519721cec27881fb1fce047c30340138096004a008c2a5000600442b789ab0b721f943c4898d0ef6005421588a31d7a25244aa894f12a2254c4cf8891142a220c46e8905038e30fc0188145003a2e2401a899704920e5411e900d172203a40758f1b03fa072c31d87f7102226f462c8fcd08ee016c40e401d800616e43f2842b11462554441856f0062253c46e8c3f12a624144a48a15123a22443c4877b132223d44c181090716010c074801d1f922d2c77a823b04aa090c3b2847705ce26f414287250d56128c352404380060e4c0a2877b038e07f4021899708723f8420187810fda09541e0404380062f24021846909260bb2018c97306462e0a00ac003002215bc4d585b90fca1e244c6877b022a005419d88a31d7a25244a7899f123a237461f803101fa2e2402380351efa)) (q (ReplayFast.packedGroup 6 0x5bc45e840508de0bc415d8258800f1e441e687751a1a0d1c0cb89c70021000600180050012260c0828109040e0e2c1b88737056a000400d80070419006e0018009040e00141c583710e6e0ad40828329003a1e8c2878314802f000c020888b111a200457d8b6302ad00561c58009048e00248648ea0800b004c00482f900090046182815a800b001400887ad132225cc00a8d330045001600c80110012260c08281090652081c1c58247002e21d4002801b06a60c6200bc09b0005004600b80290022264400f842f028a0adc3f280090696265c015802d012e2662016c99f001214640818d3b0af2081401680c3042500ae001828f0bf2021455b4029801200ec008c0030022170400b87e5005210bc4c88973051e0fec2ba802b14f63e3c5b1824b064a013c3de402ba06e217a014c0030022005c3f28009093e09dc52c8991099e0454560899f067e0d1401485851eea43ac0ad830f0ee6364a014c00914b20fec13b80f7063614341ba8d0d0016056c18783070a66032c4cb8835044a20b2008c009002e1eb44c8801112e6079462e8022804f000c3628887105e217c4a1402380060fec14789970b7e422421c8887111628a44498801180e0c7c7c74021800600243c883fb051e1b146a6899f0a1a01041d383cd0476084c574818b030221945218afb0226055c0f680930bca08cc2614011801209dc014805d022a2b0400840178032005a00fc32d0011006617c8008802f003400a8983132225cc00181f7136217043f287890f5a1dec004849f064e04241038285132e1c3421c8a310be6005c72381130aba1614139855e802f000c0fb877b0fca1e242e0843914620e6c2178887111a2224449890512ba301c8068ebb116d00560048277022a2b0437f82dd00c60d141d5802100150036004800d03ca084c2f583ce80270a944d540118056056a007c003093217e4472891d142a338c2a58f4b1531002600480110026085c0a18013002226340048003002a264400c849f001e260c7be85dd15360a3c4d5842d003e26640338017133e23d45e18d31093221e41b7836d0072274448e82e10d4e19940c9401f800610b407485c51c1621e444089d111c22f44346843300b6267a00bc115042e15f4046805301de148c261872f0fc20c243e38226802b000c03689ab1322085c24f800f13063df41888a9b051e00545d88249178634c443c836f06da00e44e882e117a210cc0e7844500b631340c9899e8027000c4b98011131a00242ee83231356007c01a8013002e1b1402080db085a266412f89270b8a28d43f38e3d105e217c4b38969174a32c47678815051a0b5a00fc98d001217744d58973064600444c8801f0856008c06d879511022384013899904be249c4fe85c51fd61f9c23b813d12ca1bd442340278006263400485dd13561e5443c89d10022127c033837f133e0b842b685ff018d008e4c680090bba26ac00f842b13220e4c4b98323002200643278051132e008c4cc825f07462f5430788791102274457d8cb900aa163c29184f50bbe1952011c003002201444cb898d001217744d5801f085626444b98323093e019c1bf899f1d5a12642b68023013224fc4408437086a2bec0a94023930604244b9837f0bba26ac4c6832301be033c0118879129219c47ee823b0486259c1148f450fce007484785871f99008e001801913a223945dd8cb90a92152c14885070c0a3d1447e401f800626444c680090bba26ac4b983230022006424f804705ca2b044c1831101b61e546ed8ead051e21e4440887f132e267c4e888051002019c57f8f8f133217140e04011802216840018009131a004400f89910726085c0a280190bba26ac3c4842d00463bdc4c18f7d15360a3c5e188f5049234c41b7836d10f222044dd8eb3005e00e44e88805129e267c0cd8bd10af6044c2208165100606ac3fc80cb104e14d47e080b3016a06844fb85b50cc6231a011c003003e17744d5842d13220e4c10b8045022a2b044c18f7d1536008c4cb871b02da10cc225844d09f62f446ee88870e7a26d418583bb04760cfa011c003085a1e241c98d3f0872221c4da889320c62cb483b8c070806039406988f7047e0d3c0b98177141a353c24c8602803f007c011814d1305008e001806d135626443628bc311ea0dac43c89d117a210cc0cc401f800601b44d589910726085c02281151582012c4c1831108662a6c5e88887136a224c1dd823b068a0cfc03582f102da40ea008c009015e000c4b98011006a01044c683fd0d8a0f44004801301b610b400b899904be28d44178ba502aa007c12481e700fa22044708fea803f000c02083fd01b628d4417815903da010c0aa8ba5123e10b42e28e3d07a20064741801f132e3b547f68727051a3e2a00bc003131a004c216897301b600d402083fd093e323c0f680170492079c5a288810ac215b457d899f1b46053a00bc0030012082445e81ed131a25cc06d803500820ff424f8017133e15b45b983950215005e2bb850d140e0a0c1ae86090272130c0118016803f000c2b68499085a036c02083fd003204545608e83132e0e544ed8b7310f222040f781f5123a22e45f484b509d6131c3a888070e461aa200bc609060a14341ab83031a7242e40ad82390fae1b9c0c44013800625cc01a8041131a0ff43628009002626642b1825f002e) (q (ReplayFast.packedGroup 4 0x1c0018009000225cc02c83a505ba10bc2e087e50f1215d41e889a10082127c0068d110196002c4cc85850009003600083d113420adc00481a9035a0274109400b80061434000857507a22684020800900b20e9416e849f01963954096816900f6002c089855f0b3e1872005c42f0c59001e4cf8a0f001e23fa002cb4b205e18b2000c0191322004c0018973001a00140008783093e00544c18f7d051e0fec0208ead133e019c3078999032203742b985c5132e0e6c44281130abe13fc3b785210fb6163c46c872308663452000c0130006002c003899900020a3c4b986c507f63ab45938585133e20b441788db18d213fc3b487651839002e0018009000e26643c18001051e001424f897307f63ab42c2899f21d60b9401388db00162edc1e6823b042629ec28a885d0ab6274408983e301223dda005c0cb1bae364a003c003000e25cc0fb85750f0600041fd8ead0b8214640028009133e34ec0058017010e265c1cd8aff15e234a442e885f10ca08f44228afb007e35042cc400b8006002424f8277022a03dc18d8d491a1a002c1878533046d001e00089730aea000c1fd8ead056e00243c88bb70566009414787ad0f06001424f805d133e00844cb85bf07361e3c003823b06ce084c53d8a2910ba10cc4e8889107c6044c2af8a370c2e) (ReplayFast.packedGroup 1 0xc2e880008007000c00084170011000e00c801300060024000805912e607dc2ba83d113421dec3c487e50b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445492 : (runProg 6 (evenMask 217) (s2445492,get4 s2445492 0) p2445492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h56 h58 h60 h92 h94 h100 h120 h122 h123 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2445492 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z783 u32 32),Z1469,Z2401⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3569,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z914,(R u36 Z1728 36),Z2560⟩,⟨⟨Z481,Z3759,Z481,Z481⟩,Z1050,(R u57 Z2067 57),(R u120 Z2780 120)⟩,⟨⟨Z631,Z3991,Z631,Z631⟩,(R u120 Z1221 120),(R (R Z2273 u100 100) u124 124),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3408,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z817 1),Z1507,Z2435⟩,⟨⟨(R u71 Z366 71),Z3608,(R u71 Z366 71),(R u71 Z366 71)⟩,Z948,(R u36 Z1819 36),Z2614⟩,⟨⟨Z509,Z3787,Z509,Z509⟩,Z1080,(R Z2140 u58 58),Z2804⟩,⟨⟨Z675,Z4146,Z675,Z675⟩,(R u57 Z1253 57),(R u101 Z2316 101),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3449,(R u36 Z161 36),(R u36 Z161 36)⟩,Z868,Z1572,Z2462⟩,⟨⟨(R u65 Z422 65),Z3665,(R u65 Z422 65),(R u65 Z422 65)⟩,Z978,(R u101 Z1901 101),(R u36 Z2650 36)⟩,⟨⟨(R Z544 u67 67),Z3854,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1125,Z2170,(R u120 Z2888 120)⟩,⟨(R u7 Z707 7),(R Z1313 u58 58),Z2345,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨Z267,Z3510,Z267,Z267⟩,Z894,Z1594,(R u57 Z2497 57)⟩,⟨⟨Z455,Z3713,Z455,Z455⟩,Z1000,(R u101 Z1938 101),(R u101 Z2732 101)⟩,⟨⟨Z583,Z3885,Z583,Z583⟩,(R u71 Z1171 71),Z2223,(R u57 Z2924 57)⟩,⟨(R u71 Z745 71),Z1364,Z2371,(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z794 96),Z1485,Z2409⟩,⟨⟨(R u7 Z337 7),Z3575,(R u7 Z337 7),(R u7 Z337 7)⟩,Z921,(R Z1737 u33 33),(R Z2566 u58 58)⟩,⟨⟨Z485,Z3764,Z485,Z485⟩,Z1056,(R u57 Z2080 57),Z2786⟩,⟨⟨Z641,(R (R Z4014 u60 60) u124 124),Z641,Z641⟩,(R u96 Z1225 96),(R u37 Z2278 37),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R u65 Z70 65),(R u65 Z70 65)⟩,Z833,Z1517,Z2443⟩,⟨⟨(R u71 Z370 71),Z3620,(R u71 Z370 71),(R u71 Z370 71)⟩,Z956,(R u36 Z1832 36),Z2619⟩,⟨⟨(R Z519 u3 3),Z3816,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1094,Z2144,(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z680,Z4161,Z680,Z680⟩,(R u121 Z1270 121),Z2325,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z184,Z3458,Z184,Z184⟩,Z875,(R u96 Z1580 96),Z2472⟩,⟨⟨Z436,Z3674,Z436,Z436⟩,Z982,(R u37 Z1907 37),(R u120 Z2674 120)⟩,⟨⟨Z549,Z3873,Z549,Z549⟩,(R u7 Z1135 7),Z2194,(R u120 Z2901 120)⟩,⟨(R u7 Z716 7),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2351,Z3218⟩⟩,⟨⟨⟨Z285,Z3524,Z285,Z285⟩,Z901,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u121 Z2516 121)⟩,⟨⟨Z459,Z3719,Z459,Z459⟩,Z1019,Z1957,(R u101 Z2742 101)⟩,⟨⟨(R Z596 u92 92),Z3890,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1177,(R u36 Z2228 36),(R u57 Z2928 57)⟩,⟨(R u71 Z751 71),Z1378,Z2375,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3384,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z800 96),(R Z1494 u94 94),Z2415⟩,⟨⟨(R u7 Z343 7),Z3589,(R u7 Z343 7),(R u7 Z343 7)⟩,Z932,Z1758,Z2586⟩,⟨⟨Z490,Z3775,Z490,Z490⟩,Z1064,(R u121 Z2100 121),(R u120 Z2792 120)⟩,⟨⟨(R Z651 u69 69),(R (R Z4047 u60 60) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1235,(R u37 Z2290 37),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z153,Z3434,Z153,Z153⟩,(R u65 Z847 65),(R Z1521 u32 32),Z2450⟩,⟨⟨(R u1 Z392 1),Z3651,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z966 u67 67),(R u36 Z1841 36),Z2633⟩,⟨⟨Z525,Z3824,Z525,Z525⟩,Z1100,Z2156,(R u120 Z2836 120)⟩,⟨Z687,(R u121 Z1277 121),Z2333,Z3172⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3472,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,Z879,(R u96 Z1584 96),(R Z2482 u128 128)⟩,⟨⟨Z444,Z3699,Z444,Z444⟩,Z991,(R u37 Z1913 37),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z568,Z3877,Z568,Z568⟩,(R u7 Z1146 7),Z2203,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u7 Z723 7),Z1341,Z2361,Z3234⟩⟩,⟨⟨⟨Z293,Z3531,Z293,Z293⟩,Z905,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u121 Z2529 121)⟩,⟨⟨Z470,Z3733,Z470,Z470⟩,Z1023,(R u36 Z2029 36),Z2758⟩,⟨⟨Z600,Z3952,Z600,Z600⟩,(R (R Z1206 u32 32) u56 56),Z2236,(R u121 Z2941 121)⟩,⟨Z762,(R (R Z1391 u92 92) u123 123),Z2380,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3390,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z804 96),(R Z1498 u94 94),(R Z2429 u103 103)⟩,⟨⟨(R u71 Z362 71),Z3596,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z943 u3 3),(R u36 Z1773 36),(R Z2592 u122 122)⟩,⟨⟨Z497,Z3782,Z497,Z497⟩,(R Z1074 u69 69),Z2117,Z2796⟩,⟨⟨Z661,(R (R Z4137 u60 60) u124 124),Z661,Z661⟩,(R u57 Z1245 57),(R u101 Z2307 101),(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3443,(R u36 Z157 36),(R u36 Z157 36)⟩,Z859,Z1566,Z2457⟩,⟨⟨Z410,Z3658,Z410,Z410⟩,Z972,(R u37 Z1885 37),(R Z2644 u123 123)⟩,⟨⟨Z535,Z3835,Z535,Z535⟩,Z1105,(R Z2166 u122 122),Z2843⟩,⟨(R Z701 u94 94),Z1288,Z2341,(R Z3181 u58 58)⟩⟩,⟨⟨⟨Z261,Z3505,Z261,Z261⟩,Z883,(R u96 Z1589 96),(R Z2487 u128 128)⟩,⟨⟨Z451,Z3707,Z451,Z451⟩,Z995,(R u101 Z1933 101),(R u37 Z2716 37)⟩,⟨⟨Z572,Z3881,Z572,Z572⟩,(R u71 Z1163 71),(R Z2219 u123 123),(R u57 Z2920 57)⟩,⟨(R u71 Z736 71),Z1358,Z2367,Z3257⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3563,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z909,(R u36 Z1724 36),Z2547⟩,⟨⟨Z477,Z3754,Z477,Z477⟩,Z1030,(R u120 Z2053 120),Z2771⟩,⟨⟨(R Z621 u5 5),Z3964,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u120 Z1215 120),Z2253,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z773,Z1397,Z2388,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3336,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u96 Z787 96),Z1470,(R Z2404 u39 39)⟩,⟨⟨Z334,Z3570,Z334,Z334⟩,Z915,Z1729,(R Z2562 u58 58)⟩,⟨⟨Z482,Z3760,Z482,Z482⟩,Z1051,(R u57 Z2070 57),(R u120 Z2781 120)⟩,⟨⟨Z632,(R (R Z3996 u60 60) u124 124),Z632,Z632⟩,(R u96 Z1222 96),(R (R Z2274 u100 100) u124 124),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3410,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z823 1),Z1508,Z2437⟩,⟨⟨(R u71 Z367 71),Z3610,(R u71 Z367 71),(R u71 Z367 71)⟩,Z950,(R u36 Z1821 36),Z2615⟩,⟨⟨Z512,Z3789,Z512,Z512⟩,Z1083,(R Z2141 u58 58),Z2806⟩,⟨⟨Z676,(R (R Z4150 u60 60) u124 124),Z676,Z676⟩,(R u57 Z1254 57),(R u101 Z2317 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z178,Z3451,Z178,Z178⟩,Z869,(R Z1574 u32 32),Z2463⟩,⟨⟨(R u65 Z424 65),Z3666,(R u65 Z424 65),(R u65 Z424 65)⟩,Z979,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2651⟩,⟨⟨(R Z545 u67 67),Z3861,(R Z545 u67 67),(R Z545 u67 67)⟩,(R Z1126 u94 94),Z2183,(R u120 Z2889 120)⟩,⟨(R u7 Z710 7),(R Z1314 u58 58),Z2346,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3512,(R Z269 u5 5),(R Z269 u5 5)⟩,Z895,Z1597,(R u57 Z2499 57)⟩,⟨⟨Z456,Z3715,Z456,Z456⟩,Z1006,(R u101 Z1939 101),(R u101 Z2734 101)⟩,⟨⟨(R Z593 u92 92),Z3886,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u71 Z1172 71),Z2224,(R u57 Z2925 57)⟩,⟨(R u71 Z746 71),Z1365,Z2372,(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3372,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u96 Z796 96),Z1487,Z2411⟩,⟨⟨(R u7 Z339 7),Z3577,(R u7 Z339 7),(R u7 Z339 7)⟩,Z922,Z1755,(R Z2567 u58 58)⟩,⟨⟨Z486,Z3769,Z486,Z486⟩,Z1058,(R Z2086 u33 33),Z2788⟩,⟨⟨Z644,Z4017,Z644,Z644⟩,(R u120 (R u96 Z1226 96) 120),(R u37 Z2281 37),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z840 65),Z1518,Z2444⟩,⟨⟨Z386,Z3632,Z386,Z386⟩,Z958,(R u36 Z1834 36),Z2620⟩,⟨⟨Z520,Z3820,Z520,Z520⟩,Z1095,Z2145,(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z682,(R (R Z4165 u60 60) u124 124),Z682,Z682⟩,(R u121 Z1271 121),Z2329,Z3155⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3460,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z876,(R u96 Z1581 96),Z2474⟩,⟨⟨Z440,Z3675,Z440,Z440⟩,Z985,(R u37 Z1908 37),Z2677⟩,⟨⟨Z552,Z3874,Z552,Z552⟩,(R u7 Z1139 7),Z2195,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u7 Z719 7),(R (R Z1338 u92 92) u122 122),Z2356,Z3221⟩⟩,⟨⟨⟨Z287,Z3525,Z287,Z287⟩,Z902,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R u121 Z2519 121)⟩,⟨⟨Z460,Z3721,Z460,Z460⟩,(R Z1020 u92 92),Z2011,(R u101 Z2746 101)⟩,⟨⟨(R Z597 u92 92),Z3940,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1182,Z2230,(R (R u57 Z2929 57) u58 58)⟩,⟨Z754,Z1384,Z2376,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3385,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u96 Z801 96),(R Z1495 u94 94),Z2418⟩,⟨⟨(R u7 Z344 7),Z3591,(R u7 Z344 7),(R u7 Z344 7)⟩,Z935,(R (R Z1760 u97 97) u100 100),(R Z2588 u122 122)⟩,⟨⟨Z493,Z3776,Z493,Z493⟩,(R Z1070 u69 69),(R u121 Z2102 121),(R u120 Z2793 120)⟩,⟨⟨Z652,Z4048,Z652,Z652⟩,(R u57 Z1239 57),(R u37 Z2291 37),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3437,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u65 Z849 65),Z1553,Z2451⟩,⟨⟨(R u1 Z398 1),Z3652,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z967 u67 67),(R u36 Z1842 36),Z2639⟩,⟨⟨Z526,Z3825,Z526,Z526⟩,Z1101,Z2158,(R u120 Z2837 120)⟩,⟨Z693,(R u121 Z1279 121),Z2335,Z3178⟩⟩,⟨⟨⟨Z247,Z3477,Z247,Z247⟩,Z880,(R u96 Z1585 96),(R Z2484 u128 128)⟩,⟨⟨Z446,Z3701,Z446,Z446⟩,Z992,(R u37 Z1915 37),Z2700⟩,⟨⟨Z569,Z3878,Z569,Z569⟩,(R u7 Z1149 7),Z2205,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u7 Z725 7),Z1346,Z2362,Z3237⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3534,(R Z295 u69 69),(R Z295 u69 69)⟩,Z906,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R u121 Z2532 121)⟩,⟨⟨Z472,Z3746,Z472,Z472⟩,Z1025,(R (R Z2035 u39 39) u56 56),Z2760⟩,⟨⟨Z602,(R (R Z3957 u60 60) u124 124),Z602,Z602⟩,Z1209,(R u36 Z2238 36),(R u121 Z2942 121)⟩,⟨Z765,(R (R Z1392 u92 92) u123 123),Z2382,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3397,(R u65 Z63 65),(R u65 Z63 65)⟩,Z806,Z1499,(R Z2430 u103 103)⟩,⟨⟨(R u71 Z363 71),Z3599,(R u71 Z363 71),(R u71 Z363 71)⟩,Z944,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2593 u122 122)⟩,⟨⟨Z499,Z3783,Z499,Z499⟩,(R Z1075 u69 69),Z2124,Z2797⟩,⟨⟨Z665,Z4138,Z665,Z665⟩,(R u57 Z1248 57),(R u101 Z2310 101),(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z158,Z3445,Z158,Z158⟩,Z864,Z1568,Z2458⟩,⟨⟨(R u65 Z415 65),Z3660,(R u65 Z415 65),(R u65 Z415 65)⟩,Z973,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2645 u123 123)⟩,⟨⟨Z538,Z3837,Z538,Z538⟩,Z1109,(R Z2167 u122 122),Z2850⟩,⟨(R Z702 u94 94),(R Z1310 u58 58),Z2342,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z263,Z3506,Z263,Z263⟩,Z884,Z1590,Z2488⟩,⟨⟨Z452,Z3708,Z452,Z452⟩,Z996,(R u101 Z1934 101),(R u37 Z2719 37)⟩,⟨⟨Z573,Z3882,Z573,Z573⟩,(R u71 Z1165 71),(R Z2220 u123 123),(R u57 Z2921 57)⟩,⟨(R u71 Z739 71),Z1361,Z2368,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3564,(R u71 Z320 71),(R u71 Z320 71)⟩,Z910,(R u36 Z1725 36),Z2548⟩,⟨⟨Z478,Z3756,Z478,Z478⟩,Z1032,(R u120 Z2057 120),Z2772⟩,⟨⟨(R Z623 u5 5),(R (R Z3977 u60 60) u124 124),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u120 (R u96 Z1217 96) 120),Z2256,(R u57 Z3010 57)⟩,⟨Z776,Z1402,Z2389,Z3330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z790 96),Z1472,(R Z2406 u39 39)⟩,⟨⟨(R u7 Z335 7),Z3572,(R u7 Z335 7),(R u7 Z335 7)⟩,Z917,Z1731,(R Z2563 u58 58)⟩,⟨⟨Z483,Z3762,Z483,Z483⟩,Z1053,(R u57 Z2074 57),(R u120 Z2783 120)⟩,⟨⟨Z635,Z3997,Z635,Z635⟩,(R u120 (R u96 Z1223 96) 120),(R (R Z2275 u100 100) u124 124),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3424,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z827 1),Z1509,Z2438⟩,⟨⟨(R u71 Z368 71),Z3611,(R u71 Z368 71),(R u71 Z368 71)⟩,Z952,(R u36 Z1822 36),Z2616⟩,⟨⟨(R Z514 u3 3),Z3791,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1089,(R Z2142 u58 58),Z2817⟩,⟨⟨Z678,(R (R Z4155 u60 60) u124 124),Z678,Z678⟩,(R u121 Z1265 121),(R u101 Z2320 101),(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z179,Z3452,Z179,Z179⟩,Z871,(R Z1577 u32 32),Z2465⟩,⟨⟨(R u65 Z427 65),Z3668,(R u65 Z427 65),(R u65 Z427 65)⟩,Z980,Z1905,(R u36 Z2657 36)⟩,⟨⟨Z546,Z3866,Z546,Z546⟩,(R Z1128 u94 94),Z2191,(R u120 Z2897 120)⟩,⟨(R u7 Z713 7),Z1322,Z2348,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3514,(R Z270 u5 5),(R Z270 u5 5)⟩,Z897,Z1598,(R u57 Z2503 57)⟩,⟨⟨Z457,Z3716,Z457,Z457⟩,(R Z1017 u92 92),(R u101 Z1940 101),(R u101 Z2736 101)⟩,⟨⟨Z594,Z3888,Z594,Z594⟩,(R u71 Z1174 71),(R u36 Z2225 36),(R u57 Z2926 57)⟩,⟨(R u71 Z748 71),Z1366,Z2373,Z3267⟩⟩⟩,⟨⟨⟨⟨Z35,Z3375,Z35,Z35⟩,(R u96 Z798 96),Z1490,Z2412⟩,⟨⟨(R u7 Z340 7),Z3578,(R u7 Z340 7),(R u7 Z340 7)⟩,Z924,Z1756,Z2580⟩,⟨⟨Z487,Z3771,Z487,Z487⟩,Z1060,(R u121 Z2093 121),(R u120 Z2790 120)⟩,⟨⟨(R Z647 u69 69),(R (R Z4031 u60 60) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u120 Z1227 120),(R u37 Z2285 37),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z87,Z3432,Z87,Z87⟩,(R u65 Z843 65),Z1519,Z2445⟩,⟨⟨Z387,Z3644,Z387,Z387⟩,Z961,(R u36 Z1839 36),Z2624⟩,⟨⟨Z522,Z3821,Z522,Z522⟩,Z1097,Z2150,(R u120 Z2833 120)⟩,⟨⟨Z683,(R (R Z4166 u60 60) u124 124),Z683,Z683⟩,(R u121 Z1274 121),Z2330,Z3158⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3467,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z877,(R u96 Z1582 96),Z2476⟩,⟨⟨Z441,Z3689,Z441,Z441⟩,Z988,(R u37 Z1910 37),(R u120 Z2680 120)⟩,⟨⟨Z558,Z3875,Z558,Z558⟩,(R u7 Z1141 7),Z2200,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u7 Z720 7),(R (R Z1339 u94 94) u122 122),Z2358,Z3232⟩⟩,⟨⟨⟨Z288,Z3527,Z288,Z288⟩,Z903,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R u121 Z2523 121)⟩,⟨⟨Z467,Z3722,Z467,Z467⟩,(R Z1021 u92 92),(R u36 Z2022 36),Z2748⟩,⟨⟨(R Z598 u92 92),Z3944,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1183,(R u36 Z2232 36),(R u121 Z2939 121)⟩,⟨Z758,(R (R Z1389 u92 92) u123 123),Z2377,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3386,(R u1 Z45 1),(R u1 Z45 1)⟩,Z802,(R Z1496 u94 94),Z2420⟩,⟨⟨Z360,Z3593,Z360,Z360⟩,(R Z938 u3 3),(R (R Z1761 u97 97) u100 100),(R Z2589 u122 122)⟩,⟨⟨Z494,Z3778,Z494,Z494⟩,(R Z1072 u69 69),(R u121 Z2106 121),(R u120 Z2794 120)⟩,⟨⟨Z653,Z4057,Z653,Z653⟩,(R u57 Z1242 57),Z2299,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z155,Z3439,Z155,Z155⟩,(R u65 Z851 65),Z1564,Z2455⟩,⟨⟨(R u1 Z402 1),Z3653,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z969 u67 67),(R u36 Z1843 36),(R Z2641 u123 123)⟩,⟨⟨Z529,Z3830,Z529,Z529⟩,Z1102,Z2161,(R u120 Z2839 120)⟩,⟨(R Z699 u94 94),(R u121 Z1280 121),Z2339,(R Z3179 u58 58)⟩⟩,⟨⟨⟨Z258,Z3500,Z258,Z258⟩,Z881,(R u96 Z1586 96),(R Z2485 u128 128)⟩,⟨⟨Z447,Z3703,Z447,Z447⟩,Z993,Z1931,(R u37 Z2703 37)⟩,⟨⟨Z570,Z3879,Z570,Z570⟩,(R u71 Z1158 71),Z2214,(R (R u120 Z2911 120) u128 128)⟩,⟨Z728,Z1349,Z2365,Z3251⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3550,(R Z296 u69 69),(R Z296 u69 69)⟩,Z907,Z1712,Z2541⟩,⟨⟨Z473,Z3752,Z473,Z473⟩,Z1027,(R u120 Z2051 120),Z2762⟩,⟨⟨Z605,Z3958,Z605,Z605⟩,(R u96 Z1210 96),(R u36 Z2241 36),(R u121 Z2943 121)⟩,⟨Z769,(R Z1393 u123 123),Z2383,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3401,(R u65 Z64 65),(R u65 Z64 65)⟩,Z811,Z1505,(R Z2432 u103 103)⟩,⟨⟨(R u71 Z364 71),Z3601,(R u71 Z364 71),(R u71 Z364 71)⟩,Z945,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2594⟩,⟨⟨Z500,Z3784,Z500,Z500⟩,Z1076,Z2126,Z2798⟩,⟨⟨Z667,Z4142,Z667,Z667⟩,(R u57 Z1250 57),(R u101 Z2311 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3446,(R u36 Z159 36),(R u36 Z159 36)⟩,Z865,Z1569,Z2460⟩,⟨⟨(R u65 Z418 65),Z3661,(R u65 Z418 65),(R u65 Z418 65)⟩,Z974,(R u101 Z1891 101),(R Z2646 u123 123)⟩,⟨⟨(R Z540 u67 67),Z3840,(R Z540 u67 67),(R Z540 u67 67)⟩,(R Z1123 u94 94),(R Z2168 u122 122),(R Z2858 u103 103)⟩,⟨(R Z703 u94 94),(R Z1311 u58 58),Z2343,(R Z3184 u58 58)⟩⟩,⟨⟨⟨Z264,Z3508,Z264,Z264⟩,Z891,Z1591,(R u57 Z2490 57)⟩,⟨⟨Z453,Z3710,Z453,Z453⟩,Z997,(R u101 Z1936 101),Z2722⟩,⟨⟨Z577,Z3883,Z577,Z577⟩,(R u71 Z1167 71),(R Z2221 u123 123),(R u57 Z2922 57)⟩,⟨(R u71 Z740 71),Z1362,Z2369,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3566,(R u71 Z321 71),(R u71 Z321 71)⟩,Z911,(R u36 Z1726 36),Z2551⟩,⟨⟨Z479,Z3757,Z479,Z479⟩,(R Z1046 u5 5),(R (R Z2059 u100 100) u103 103),Z2773⟩,⟨⟨Z628,Z3980,Z628,Z628⟩,(R u96 Z1219 96),Z2262,(R u57 Z3011 57)⟩,⟨(R Z779 u32 32),Z1408,Z2392,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3338,(R u65 Z22 65),(R u65 Z22 65)⟩,Z791,Z1473,(R Z2408 u39 39)⟩,⟨⟨(R u7 Z336 7),Z3574,(R u7 Z336 7),(R u7 Z336 7)⟩,Z919,Z1732,(R Z2565 u58 58)⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,Z1054,(R u57 Z2076 57),Z2784⟩,⟨⟨Z638,Z4008,Z638,Z638⟩,(R u120 Z1224 120),Z2276,Z3105⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3425,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z830 1),Z1510,Z2439⟩,⟨⟨(R u71 Z369 71),Z3613,(R u71 Z369 71),(R u71 Z369 71)⟩,Z954,(R u36 Z1830 36),Z2618⟩,⟨⟨(R Z515 u3 3),Z3801,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1091,(R Z2143 u58 58),Z2824⟩,⟨⟨Z679,(R (R Z4159 u60 60) u124 124),Z679,Z679⟩,(R u121 Z1268 121),(R u101 Z2322 101),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z181,Z3456,Z181,Z181⟩,Z873,(R Z1578 u32 32),Z2470⟩,⟨⟨(R u65 Z428 65),Z3670,(R u65 Z428 65),(R u65 Z428 65)⟩,Z981,(R u37 Z1906 37),(R u36 Z2663 36)⟩,⟨⟨Z548,Z3868,Z548,Z548⟩,Z1129,Z2193,(R u120 Z2898 120)⟩,⟨(R u7 Z714 7),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2349,Z3211⟩⟩,⟨⟨⟨Z284,Z3515,Z284,Z284⟩,Z899,Z1605,(R Z2511 u33 33)⟩,⟨⟨Z458,Z3718,Z458,Z458⟩,(R Z1018 u92 92),(R u101 Z1941 101),(R u101 Z2740 101)⟩,⟨⟨(R Z595 u92 92),Z3889,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u71 Z1175 71),Z2227,(R u57 Z2927 57)⟩,⟨(R u71 Z749 71),Z1367,Z2374,(R (R (R Z3289 u32 32) u56 56) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3382,(R u1 Z36 1),(R u1 Z36 1)⟩,Z799,Z1493,Z2414⟩,⟨⟨(R u7 Z342 7),Z3579,(R u7 Z342 7),(R u7 Z342 7)⟩,Z926,Z1757,Z2583⟩,⟨⟨Z488,Z3774,Z488,Z488⟩,Z1062,(R u121 Z2096 121),(R u120 Z2791 120)⟩,⟨⟨(R Z649 u69 69),Z4034,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u120 (R u96 Z1228 96) 120),(R u37 Z2287 37),(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z141,Z3433,Z141,Z141⟩,(R u65 Z845 65),Z1520,Z2447⟩,⟨⟨(R u1 Z389 1),Z3645,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z964 u67 67),(R u36 Z1840 36),Z2630⟩,⟨⟨Z523,Z3823,Z523,Z523⟩,Z1098,Z2154,(R u120 Z2834 120)⟩,⟨Z685,(R u121 Z1276 121),Z2332,Z3161⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3469,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z878,(R u96 Z1583 96),Z2479⟩,⟨⟨Z443,Z3696,Z443,Z443⟩,Z990,(R u37 Z1911 37),(R u120 Z2686 120)⟩,⟨⟨Z567,Z3876,Z567,Z567⟩,(R u7 Z1145 7),Z2201,(R u120 Z2908 120)⟩,⟨(R u7 Z722 7),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2359,Z3233⟩⟩,⟨⟨⟨Z290,Z3530,Z290,Z290⟩,Z904,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u121 Z2525 121)⟩,⟨⟨Z469,Z3724,Z469,Z469⟩,(R Z1022 u92 92),Z2026,Z2753⟩,⟨⟨Z599,Z3951,Z599,Z599⟩,Z1194,(R u36 Z2234 36),(R u121 Z2940 121)⟩,⟨Z759,(R (R Z1390 u92 92) u123 123),Z2379,Z3322⟩⟩⟩,⟨⟨⟨⟨Z61,Z3388,Z61,Z61⟩,(R u96 Z803 96),(R Z1497 u94 94),Z2427⟩,⟨⟨(R u71 Z361 71),Z3595,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z940 u3 3),Z1765,(R Z2591 u122 122)⟩,⟨⟨Z496,Z3780,Z496,Z496⟩,(R Z1073 u69 69),(R u121 Z2109 121),(R u120 Z2795 120)⟩,⟨⟨Z657,(R (R Z4062 u60 60) u124 124),Z657,Z657⟩,(R u57 Z1244 57),(R u101 Z2304 101),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3441,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u65 Z853 65),Z1565,Z2456⟩,⟨⟨(R u1 Z405 1),Z3656,(R u1 Z405 1),(R u1 Z405 1)⟩,Z970,(R u36 Z1844 36),(R Z2642 u123 123)⟩,⟨⟨Z531,Z3833,Z531,Z531⟩,Z1103,(R Z2164 u122 122),(R u120 Z2841 120)⟩,⟨Z700,Z1282,Z2340,(R Z3180 u58 58)⟩⟩,⟨⟨⟨Z259,Z3501,Z259,Z259⟩,Z882,(R u96 Z1588 96),(R Z2486 u128 128)⟩,⟨⟨Z450,Z3706,Z450,Z450⟩,Z994,(R u101 Z1932 101),(R u37 Z2710 37)⟩,⟨⟨Z571,Z3880,Z571,Z571⟩,(R u71 Z1161 71),(R Z2217 u123 123),(R u57 Z2919 57)⟩,⟨(R u71 Z733 71),Z1355,Z2366,Z3253⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3551,(R Z298 u69 69),(R Z298 u69 69)⟩,Z908,(R u36 Z1723 36),Z2544⟩,⟨⟨Z476,Z3753,Z476,Z476⟩,Z1028,Z2052,Z2770⟩,⟨⟨Z609,Z3960,Z609,Z609⟩,(R u96 Z1213 96),Z2250,(R u121 Z2944 121)⟩,⟨Z771,Z1396,Z2385,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3403,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z814 1),Z1506,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z365 71),Z3602,(R u71 Z365 71),(R u71 Z365 71)⟩,Z947,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2601⟩,⟨⟨Z503,Z3786,Z503,Z503⟩,Z1077,(R Z2138 u58 58),Z2799⟩,⟨⟨Z673,(R (R Z4144 u60 60) u124 124),Z673,Z673⟩,(R u57 Z1251 57),(R u101 Z2313 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3447,(R u36 Z160 36),(R u36 Z160 36)⟩,Z866,Z1571,Z2461⟩,⟨⟨(R u65 Z421 65),Z3663,(R u65 Z421 65),(R u65 Z421 65)⟩,Z977,(R u101 Z1892 101),Z2647⟩,⟨⟨(R Z541 u67 67),Z3841,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1124 u94 94),(R Z2169 u122 122),(R u120 Z2886 120)⟩,⟨(R Z704 u94 94),(R Z1312 u58 58),Z2344,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z265,Z3509,Z265,Z265⟩,Z892,Z1592,(R u57 Z2493 57)⟩,⟨⟨Z454,Z3712,Z454,Z454⟩,Z999,(R u101 Z1937 101),(R u101 Z2729 101)⟩,⟨⟨Z579,Z3884,Z579,Z579⟩,(R u71 Z1169 71),(R Z2222 u123 123),(R u57 Z2923 57)⟩,⟨(R u71 Z742 71),Z1363,Z2370,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3568,(R u71 Z330 71),(R u71 Z330 71)⟩,Z913,(R u36 Z1727 36),Z2553⟩,⟨⟨Z480,Z3758,Z480,Z480⟩,(R Z1049 u5 5),Z2064,(R Z2776 u56 56)⟩,⟨⟨Z629,Z3982,Z629,Z629⟩,Z1220,(R (R Z2270 u100 100) u124 124),(R u57 Z3012 57)⟩,⟨(R Z782 u32 32),Z1447,Z2394,Z3334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445492 ok2445492)
