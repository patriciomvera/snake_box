import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 10469629980) (lf 548869) (lf 548869)) (lf 3288719399) (lf 14430150867) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465886920854) (lf 16846119067) (lf 3326217)) (node (lf 88520954912905) (lf 1441187618644951072) (lf 141302345441441) (lf 3457357)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 15772442795) (lf 3441021))) (node (node (node (lf 1237127) (lf 14227767340) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 121510599237829) (lf 16846119099)) (node (node (lf 10182728842672787832836) (lf 126457259802696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 9224218816401005428890) (lf 123709890978005) (lf 3408153)) (node (lf 120409073885339) (lf 581699) (lf 7315726405) (lf 3211615)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 16108069098) (lf 12214919222))) (node (node (node (lf 9887797112474236461060) (lf 126456051843126) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3691405347) (lf 122609976533143) (lf 140204578824415)) (node (node (lf 47832447000599) (lf 123159530176596) (lf 47832447000599) (lf 47832447000599)) (lf 34638576148511) (lf 69825498701855) (lf 3522861)) (node (lf 6936696433977169445004) (lf 116561924366530) (lf 1071984270166999238) (lf 3359079)) (node (lf 2886000675) (lf 14832738445) (lf 140203907735783) (lf 14362402902))) (node (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 34638441930791) (lf 1008925627905638600) (lf 141303352131776)) (node (lf 7896026205551422750854) (lf 105015911309487) (lf 1843297) (lf 3440961)) (node (lf 10805829787) (lf 12101532526851584983048) (lf 132506789404873) (lf 3391859)) (node (lf 127555161342088) (lf 62128917192721) (lf 13577312605488510992432) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 14430134419) (lf 1859763)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 4362543129) (lf 6510321755) (lf 3244303)) (node (lf 972861642219094152) (lf 141300197744817) (lf 9445746397716005126304) (lf 3342673)) (node (lf 53330676293661) (lf 876623) (lf 893035) (lf 3359103))) (node (node (node (lf 40133852209157) (lf 16107044908) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605713) (lf 972894631594852500) (lf 3113052)) (node (node (lf 117108257235091) (lf 14228774996) (lf 117108257235091) (lf 117108257235091)) (lf 12953559197) (lf 123709890928797) (lf 3244315)) (node (lf 981886983952621714) (lf 1630403) (lf 195720318304324) (lf 3342687)) (node (lf 123705863938201) (lf 7315529805) (lf 62129856929895) (lf 12886007872))) (node (node (node (lf 647185) (lf 12482797626) (lf 647185) (lf 647185)) (lf 1499315) (lf 999917878962077846) (lf 1153061709118554334)) (node (node (lf 84023517546408279781031942) (lf 123159664394326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216672815) (lf 105785658228184424664121374) (lf 3424567)) (node (lf 8117414155484147122316) (lf 98531217785703672605851654) (lf 1071983720075411622) (lf 3391851)) (node (lf 56628540203047) (lf 647239) (lf 140203773485231) (lf 15436144742))) (node (node (node (lf 3288604689) (lf 116561118134336) (lf 3288604689) (lf 3288604689)) (lf 34638307581975) (lf 6376104027) (lf 3252619)) (node (lf 31338296188951) (lf 140200551833775) (lf 1585320401457250336) (lf 3227975)) (node (lf 10671579287) (lf 119310502125765) (lf 131957033582792) (lf 3375481)) (node (lf 58826892337187) (lf 132506252353741) (lf 132507191877809) (lf 117657945423896)))) (node (node (node (node (lf 4630683653) (lf 12214255660) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 51132995625029) (lf 25233784888)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 1414164371814629402) (lf 53332555767837) (lf 3195157)) (node (lf 32437673631771) (lf 141300197630113) (lf 843875) (lf 3490133)) (node (lf 87045020344130017658339344) (lf 1679555) (lf 7584194637) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 12214362166) (lf 110511187435657) (lf 110511187435657)) (lf 12953460911) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 117108525703317) (lf 15034081376) (lf 117108525703317) (lf 117108525703317)) (lf 35738356244527) (lf 1008927827197264028) (lf 3522845)) (node (lf 10478164982626875818004) (lf 46734412161093) (lf 61029808365639) (lf 3490145)) (node (lf 106113677861009) (lf 100344827939109294114897932) (lf 69826572574767) (lf 13422362631))) (node (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388627) (lf 119311441764505) (lf 1148555359906676926)) (node (node (lf 100615985504407) (lf 126458870415456) (lf 100615985504407) (lf 100615985504407)) (lf 106115691405487) (lf 140202833862871) (lf 3359035)) (node (lf 2214846487) (lf 8486430125394151096454) (lf 7047274569) (lf 3309935)) (node (lf 15503646887) (lf 1695943) (lf 9372022478413690945710) (lf 17046757502))) (node (node (node (lf 10805715085) (lf 131954281152576) (lf 10805715085) (lf 10805715085)) (lf 11437260579666835849238) (lf 12765570287955625000986) (lf 3350935)) (node (lf 10330428900450345598996) (lf 9371806279240076607646) (lf 123710025179297) (lf 3457353)) (node (lf 14966579351) (lf 119310502125705) (lf 7449960491) (lf 3473785)) (node (lf 15704998059) (lf 132505178546321) (lf 8892402629997261095088) (lf 139648178307096)))) (node (node (node (node (lf 188423) (lf 1597484) (lf 188423) (lf 188423)) (lf 16040452267) (lf 1531274456545771588) (lf 17114816747)) (node (node (lf 15944596496389) (lf 13893173320) (lf 15944596496389) (lf 15944596496389)) (lf 7010609527555859234970) (lf 6241820749) (lf 3227927)) (node (lf 10404369013426501148690) (lf 1153027620231053472) (lf 15772475619) (lf 3490135)) (node (lf 88521357631641) (lf 1925327) (lf 893005) (lf 10470088732))) (node (node (node (lf 1155085) (lf 13893025846) (lf 1155085) (lf 1155085)) (lf 16174817457) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 1237015) (lf 16107823216) (lf 1237015) (lf 1237015)) (lf 35738356211743) (lf 69825498701915) (lf 3227943)) (node (lf 121508719730843) (lf 5704884293) (lf 13208337187768711561254) (lf 3424613)) (node (lf 7084274890716363292816) (lf 14832738501) (lf 110621361574202983892762670) (lf 1695879))) (node (node (node (lf 1433735) (lf 126456320278586) (lf 1433735) (lf 1433735)) (lf 12617924756) (lf 123709622493385) (lf 141303419248833)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (lf 106115691372703) (lf 140202699579551) (lf 3211583)) (node (lf 6375596059) (lf 57729796874311) (lf 925801) (lf 3441009)) (node (lf 1368201) (lf 62128917192781) (lf 62129856946225) (lf 102264782405656))) (node (node (node (lf 14026940553) (lf 1695811) (lf 14026940553) (lf 14026940553)) (lf 855784546461073558) (lf 14967070931) (lf 3522821)) (node (lf 88520954929301) (lf 1441187619047669808) (lf 141302345474265) (lf 3244363)) (node (lf 35736342749213) (lf 8560262142083443769540) (lf 16846266603) (lf 3219847)) (node (lf 1351139264859291660) (lf 6107603027) (lf 811091) (lf 105563585773596))))) (node (node (node (node (node (lf 548883) (lf 13892812828) (lf 548883) (lf 548883)) (lf 4228259887) (lf 14698586323) (lf 2056403)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3178765)) (node (lf 119307817394313) (lf 106115691421873) (lf 9445746397716005191888) (lf 3490125)) (node (lf 53328528777241) (lf 8560262142083443753096) (lf 1941613) (lf 3473789))) (node (node (node (lf 1368199) (lf 14362001452) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 121510330671253) (lf 1144052309766652090)) (node (node (lf 10182981044251920580612) (lf 131954818023496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 9224227823600260169882) (lf 123709890977949) (lf 3490073)) (node (lf 102815008776339) (lf 680003) (lf 1603340847951921220) (lf 3277151)) (node (lf 123708011454623) (lf 1679437) (lf 15906717900) (lf 12482723847))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 3691405331) (lf 999917878962176198) (lf 140204578824383)) (node (node (lf 47832446984211) (lf 126458065109076) (lf 47832446984211) (lf 47832446984211)) (lf 69823216705591) (lf 69825364451415) (lf 3178801)) (node (lf 8117288054694580748428) (lf 1630279) (lf 1071984270166999206) (lf 3408231)) (node (lf 3422904355) (lf 15906480269) (lf 132507192058031) (lf 15033171975))) (node (node (node (lf 2214731785) (lf 109964048269376) (lf 2214731785) (lf 2214731785)) (lf 34638441930775) (lf 977398781112287384) (lf 3187075)) (node (lf 1253401) (lf 140200551866551) (lf 53332690051105) (lf 3522881)) (node (lf 10805829783) (lf 12101532530700077023240) (lf 16175145191) (lf 3424627)) (node (lf 1400875) (lf 101553310987325458780586000) (lf 13577312605488510795824) (lf 10201194520)))) (node (node (node (node (lf 13020315782) (lf 126454307012636) (lf 13020315782) (lf 13020315782)) (lf 7449600047) (lf 14698569875) (lf 1728691)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 1405158271937331224) (lf 6241869909) (lf 3260687)) (node (lf 972865490711134344) (lf 141300197744801) (lf 9445746397715736690848) (lf 3375445)) (node (lf 35736342700049) (lf 876635) (lf 7315742765) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 17046683692) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446957) (lf 990909030104334484) (lf 25502253148)) (node (node (lf 10537312403) (lf 14362001487) (lf 10537312403) (lf 10537312403)) (lf 105565801365660) (lf 123709890863261) (lf 3277083)) (node (lf 1286173) (lf 1728707) (lf 195720318353476) (lf 3375457)) (node (lf 106113677893777) (lf 6241755205) (lf 69826572574827) (lf 1597447))) (node (node (node (lf 385055) (lf 13087752250) (lf 385055) (lf 385055)) (lf 1532083) (lf 999917328870719638) (lf 1153061709118554302)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 69823216672799) (lf 123710025195735) (lf 3522871)) (node (lf 8117414157133615890572) (lf 98531217821735768159698950) (lf 1908841) (lf 3211631)) (node (lf 10847144907794593103878) (lf 778319) (lf 140203773452463) (lf 16107044871))) (node (node (node (lf 5436088337) (lf 117660629778496) (lf 5436088337) (lf 5436088337)) (lf 11437260579666835947558) (lf 6241869907) (lf 3260675)) (node (lf 31337759301641) (lf 140200551833759) (lf 1585320401323032608) (lf 3293511)) (node (lf 12819095707) (lf 110514274869385) (lf 7449976939) (lf 3408249)) (node (lf 58827831877675) (lf 132505178579089) (lf 132507057660081) (lf 123155503644696)))) (node (node (node (node (lf 9592613174099549683717) (lf 12482723884) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 16040468655) (lf 51132995624981) (lf 3080248)) (node (node (lf 15944596496403) (lf 17046683715) (lf 15944596496403) (lf 15944596496403)) (lf 1414164371814563866) (lf 6510321741) (lf 3277077)) (node (lf 32437539397651) (lf 869299194305052832) (lf 876643) (lf 3359063)) (node (lf 87046200935750735069642768) (lf 1794253) (lf 7584194605) (lf 10200743943))) (node (node (node (lf 13490069641) (lf 13087719478) (lf 13490069641) (lf 13490069641)) (lf 16174686383) (lf 1540282755446358086) (lf 210015244632158)) (node (node (lf 14295441557) (lf 15435874383) (lf 14295441557) (lf 14295441557)) (lf 35738356244511) (lf 995415378645057692) (lf 3178785)) (node (lf 10478164982626875768844) (lf 5167980613) (lf 61029808136231) (lf 3514795)) (node (lf 123705863905425) (lf 14027432133) (lf 69826438291503) (lf 13422878792))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (lf 12550824083) (lf 123709622509769) (lf 141304358904033)) (node (node (lf 118209782161559) (lf 131956428636256) (lf 118209782161559) (lf 118209782161559)) (lf 106115691405471) (lf 123710025162911) (lf 3391803)) (node (lf 4228128799) (lf 8486466157489704943750) (lf 7584161895) (lf 3342703)) (node (lf 127005875364007) (lf 1827023) (lf 1974385) (lf 85772107743256))) (node (node (node (lf 11879456909) (lf 139650862661696) (lf 11879456909) (lf 11879456909)) (lf 11437260579116744491030) (lf 14967087323) (lf 3416479)) (node (lf 10330428896601853558792) (lf 1581121) (lf 123710025113761) (lf 3490121)) (node (lf 14966841503) (lf 119311039013061) (lf 13355938164705535475754) (lf 3506553)) (node (lf 59926672416811) (lf 132506252353681) (lf 9445818464107209818288) (lf 10469343260)))) (node (node (node (node (lf 319495) (lf 13422362668) (lf 319495) (lf 319495)) (lf 12819226791) (lf 1531274456545771540) (lf 17114816731)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (lf 9224227824150620029098) (lf 6241820701) (lf 3277079)) (node (lf 87421711769747) (lf 1153027620096835744) (lf 128658297348290) (lf 3359067)) (node (lf 106113677910173) (lf 1794243) (lf 892973) (lf 360455))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 16174686353) (lf 122610110881991) (lf 141304358887647)) (node (node (lf 30238247673875) (lf 17046683727) (lf 30238247673875) (lf 30238247673875)) (lf 69823350956087) (lf 53332690034719) (lf 3326247)) (node (lf 121508719763613) (lf 5704818693) (lf 131407143526599) (lf 3457381)) (node (lf 8264866511433774596240) (lf 15906480325) (lf 132507192090855) (lf 14227767303))) (node (node (node (lf 1433759) (lf 131953878499386) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 123709622493337) (lf 141304291786976)) (node (node (lf 6715326495144419672198) (lf 139654083887216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200686117047) (lf 8265145767599913156766) (lf 3277119)) (node (lf 4228112407) (lf 57729796874309) (lf 7584161865) (lf 3457393)) (node (lf 1908903) (lf 53331750395921) (lf 62129722695729) (lf 105563317338136))) (node (node (node (lf 11879587985) (lf 1597519) (lf 11879587985) (lf 11879587985)) (lf 104465887019174) (lf 16846151899) (lf 3547567)) (node (lf 119307280507029) (lf 1441187619047669792) (lf 123709890896033) (lf 3260747)) (node (lf 35736342749209) (lf 7969930299079227113608) (lf 16040943843) (lf 3375485)) (node (lf 1351139265060642828) (lf 5704933395) (lf 811059) (lf 10469531676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558702215196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 14295916691) (lf 2056371)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 4362543159) (lf 1810525) (lf 3162383)) (node (lf 720660063086346376) (lf 106115691421857) (lf 8302034753247350751392) (lf 3178833)) (node (lf 35736342732817) (lf 647245) (lf 7584194667) (lf 3506557))) (node (node (node (lf 1630343) (lf 15033172012) (lf 1630343) (lf 1630343)) (lf 35737416622125) (lf 990910679573217476) (lf 25502253148)) (node (node (lf 86321931657363) (lf 139651399532616) (lf 86321931657363) (lf 86321931657363)) (lf 12953559227) (lf 121510733455517) (lf 3522841)) (node (lf 120409073868947) (lf 811075) (lf 195720318353506) (lf 3293535)) (node (lf 88521223381137) (lf 5436448837) (lf 16108069068) (lf 12483354682))) (node (node (node (lf 13691388045) (lf 139650191573046) (lf 13691388045) (lf 13691388045)) (lf 3959840803) (lf 999917878962176150) (lf 140204578693311)) (node (node (lf 84022336846697872777953286) (lf 131955623329876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705583) (lf 69825364418591) (lf 3359031)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 1044962122311188646) (lf 3424615)) (node (lf 1368103) (lf 1695823) (lf 140203907735727) (lf 15033491552))) (node (node (node (lf 3288473609) (lf 12885549120) (lf 3288473609) (lf 3288473609)) (lf 31339772698647) (lf 1008925627905540248) (lf 3195139)) (node (lf 18143619768341) (lf 140200551866543) (lf 1585320401457348688) (lf 3547567)) (node (lf 12819112095) (lf 12101532530700077006856) (lf 15638257865) (lf 3506547)) (node (lf 32438747504683) (lf 101553901283135817486237712) (lf 13577312605488242360368) (lf 13892780056)))) (node (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (lf 11879702699) (lf 8043744303020015894674) (lf 137454121795762)) (node (node (lf 14161207443) (lf 15436636262) (lf 14161207443) (lf 14161207443)) (lf 1531963) (lf 6241869853) (lf 3293455)) (node (lf 972865490711117960) (lf 106115557105825) (lf 9445746396616225063072) (lf 3391829)) (node (lf 53330676293657) (lf 12175328519692063703106) (lf 7315742765) (lf 3408255))) (node (node (node (lf 9740205138888510980100) (lf 102266795671606) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62126769446929) (lf 990910679573102740) (lf 25502253148)) (node (node (lf 14295408787) (lf 14362992726) (lf 14295408787) (lf 14295408787)) (lf 1564735) (lf 121510330736797) (lf 3326235)) (node (lf 51129237069845) (lf 1859779) (lf 1892455) (lf 3408225)) (node (lf 123705863938193) (lf 7315497029) (lf 69826572574823) (lf 1105987))) (node (node (node (lf 647199) (lf 109963645616186) (lf 647199) (lf 647199)) (lf 1466515) (lf 123709622509781) (lf 1153061709118423230)) (node (node (lf 100615582834835) (lf 131955757547606) (lf 100615582834835) (lf 100615582834835)) (lf 96114251522628260181950494) (lf 140202833862875) (lf 3178809)) (node (lf 1302559) (lf 127008023060679) (lf 7584161895) (lf 3244399)) (node (lf 12282355879) (lf 909391) (lf 8855513644349823500462) (lf 16107233392))) (node (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 11437260579666835947542) (lf 6241869851) (lf 3285391)) (node (lf 31338296188949) (lf 7084410014100092207262) (lf 123710025212113) (lf 3342663)) (node (lf 14966579355) (lf 119311039013063) (lf 7315742763) (lf 3424633)) (node (lf 10994736874783114616866) (lf 132506252353737) (lf 9445818464107210014928) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 12885426220) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 46734814781461) (lf 25233784888)) (node (node (lf 46730922074131) (lf 17047249022) (lf 46730922074131) (lf 46730922074131)) (lf 1414162721943142426) (lf 53332555702301) (lf 3326229)) (node (lf 50031738724379) (lf 1153027620231151792) (lf 811043) (lf 3408215)) (node (lf 87046201075363972919820304) (lf 1925325) (lf 7584194637) (lf 10201653272))) (node (node (node (lf 13490135177) (lf 109963377180726) (lf 13490135177) (lf 13490135177)) (lf 132504104607919) (lf 1540282755446358038) (lf 210015244632126)) (node (node (lf 14295474325) (lf 15436734566) (lf 14295474325) (lf 14295474325)) (lf 69823350956091) (lf 1826911) (lf 3277089)) (node (lf 103914654638235) (lf 5704851525) (lf 13208364209916567371846) (lf 3375461)) (node (lf 123708011454617) (lf 14832771277) (lf 110620845065368920025317422) (lf 1695751))) (node (node (node (lf 1433745) (lf 117660227125306) (lf 1433745) (lf 1433745)) (lf 1548467) (lf 123709622509721) (lf 141304358904001)) (node (node (lf 100615985488019) (lf 139653010145376) (lf 100615985488019) (lf 100615985488019)) (lf 140200686117051) (lf 140202833862815) (lf 3440955)) (node (lf 6375612447) (lf 1646665) (lf 62129454243913) (lf 3375473)) (node (lf 1035927981531652230) (lf 1958095) (lf 62129856946281) (lf 10200907800))) (node (node (node (lf 14026940557) (lf 13422362691) (lf 14026940557) (lf 14026940557)) (lf 105015642841255) (lf 14832853203) (lf 3449251)) (node (lf 10330428900450345598984) (lf 35738356228145) (lf 141302345490593) (lf 3162443)) (node (lf 1318945) (lf 128107668906181) (lf 16040960235) (lf 3539321)) (node (lf 59926672416781) (lf 1728595) (lf 9445818464106941382832) (lf 100066027552796)))) (node (node (node (node (lf 581639) (lf 647212) (lf 581639) (lf 581639)) (lf 16040452263) (lf 1531270608053633044) (lf 17114816699)) (node (node (lf 46730922074117) (lf 117661166649416) (lf 46730922074117) (lf 46730922074117)) (lf 9224227824150620029082) (lf 6241755165) (lf 3293463)) (node (lf 102814874558611) (lf 1597507) (lf 7047241797) (lf 3277149)) (node (lf 123705863954589) (lf 1925315) (lf 7315497005) (lf 1105964))) (node (node (node (lf 24740957888517) (lf 117659958689846) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607889) (lf 122610110881943) (lf 141304358887615)) (node (node (lf 30238650343447) (lf 17047347326) (lf 30238650343447) (lf 30238650343447)) (lf 69823350956079) (lf 69825498701911) (lf 3260715)) (node (lf 121506572181645) (lf 117111747322053) (lf 131407143526567) (lf 3506533)) (node (lf 8265006124671624773776) (lf 13758931085) (lf 140203907735787) (lf 14228185172))) (node (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 34638441930803) (lf 119311307448473) (lf 141304291786944)) (node (lf 7895918115861830975622) (lf 140200686117039) (lf 9371954918371161129118) (lf 3350935)) (node (lf 6375596055) (lf 44535120437257) (lf 860233) (lf 3482023)) (node (lf 11879637129) (lf 62128917192777) (lf 62129722499121) (lf 10201096216))) (node (node (node (lf 14027071633) (lf 1695939) (lf 14027071633) (lf 14027071633)) (lf 104465887019158) (lf 14967070875) (lf 3383707)) (node (lf 119307817394327) (lf 1441187619047604256) (lf 141302345474209) (lf 3293515)) (node (lf 53330676293663) (lf 8560226109437932765320) (lf 16846282987) (lf 3391869)) (node (lf 1433647) (lf 6107619411) (lf 679987) (lf 13087506460))))) (node (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 7449468971) (lf 14698602707) (lf 1859795)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 3825655833) (lf 53332555817045) (lf 3211535)) (node (lf 972865490711134356) (lf 141300197744829) (lf 9445746397716005191840) (lf 3260753)) (node (lf 53328528777233) (lf 745551) (lf 7584194667) (lf 3539325))) (node (node (node (lf 1122313) (lf 15435874348) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 990910679573217428) (lf 3113068)) (node (node (lf 10268876947) (lf 14227767375) (lf 10268876947) (lf 10268876947)) (lf 12685107357) (lf 123709890928845) (lf 3195163)) (node (lf 981886983952629915) (lf 1614019) (lf 195720049868868) (lf 3318163)) (node (lf 106113677893785) (lf 6241787981) (lf 1957999) (lf 12885426183))) (node (node (node (lf 13691486349) (lf 105565599039546) (lf 13691486349) (lf 13691486349)) (lf 3959840787) (lf 972895731106496662) (lf 140203773386943)) (node (node (lf 84023517438318590189256710) (lf 139652204838996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705567) (lf 105784551419033653416149022) (lf 3408183)) (node (lf 8117414157133615939724) (lf 98530627489893313900199942) (lf 1071984270166769830) (lf 3506535)) (node (lf 56628540137507) (lf 663631) (lf 140203773485287) (lf 15435874311))) (node (node (node (lf 5435957257) (lf 13893107776) (lf 5435957257) (lf 5435957257)) (lf 34638307680279) (lf 1008925627771322520) (lf 3227907)) (node (lf 31337759301653) (lf 140200551866527) (lf 1585320401457348640) (lf 3211591)) (node (lf 14966595743) (lf 114912455614661) (lf 16175145161) (lf 3252619)) (node (lf 32438613270563) (lf 132505178579145) (lf 13577312604388730732592) (lf 116558433779736)))) (node (node (node (node (lf 4630618117) (lf 139648446742556) (lf 4630618117) (lf 4630618117)) (lf 11879702695) (lf 1744981) (lf 3080296)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1414164371814629418) (lf 6510321749) (lf 3326223)) (node (lf 1269787) (lf 141300197728417) (lf 1859683) (lf 3424597)) (node (lf 53330676293649) (lf 1695949) (lf 925805) (lf 3441023))) (node (node (node (lf 10268844169) (lf 105565330604086) (lf 10268844169) (lf 10268844169)) (lf 11216124826914795126800) (lf 1761367) (lf 2089087)) (node (node (lf 10537345173) (lf 15033172047) (lf 10537345173) (lf 10537345173)) (lf 35738356244535) (lf 1008927827197329612) (lf 3440925)) (node (lf 18143888187405) (lf 1613893) (lf 61029942616135) (lf 3440993)) (node (lf 123708011454621) (lf 7315628109) (lf 62129856897071) (lf 1597575))) (node (node (node (lf 647215) (lf 12482895930) (lf 647215) (lf 647215)) (lf 12550856883) (lf 119311441764553) (lf 1153061708313116862)) (node (node (lf 118207768879251) (lf 139652339056726) (lf 118207768879251) (lf 118207768879251)) (lf 106115691405495) (lf 123710025195679) (lf 3309881)) (node (lf 2214846491) (lf 7896134315035445444742) (lf 860263) (lf 3285391)) (node (lf 15503581351) (lf 1712335) (lf 9372026984762365821102) (lf 17046683655))) (node (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 11437233557518980268054) (lf 6107586587) (lf 3318163)) (node (lf 10330320810210796666888) (lf 9371810785588751483038) (lf 123710025212065) (lf 3375433)) (node (lf 12819095703) (lf 128107668906183) (lf 7449960547) (lf 3449251)) (node (lf 15704899755) (lf 123709085524113) (lf 9445818464107210014896) (lf 131951596797976)))) (node (node (node (node (lf 73735) (lf 548908) (lf 73735) (lf 73735)) (lf 12819226795) (lf 51132995510293) (lf 25233784888)) (node (node (lf 46731190509587) (lf 13422420040) (lf 46731190509587) (lf 46731190509587)) (lf 138001528627387) (lf 6510321693) (lf 3211543)) (node (lf 10404368998033204142098) (lf 1153027620231151776) (lf 7181492323) (lf 3424599)) (node (lf 87046201075363972919787536) (lf 1794255) (lf 7584194605) (lf 10469212167))) (node (node (node (lf 900803498022609030) (lf 12214460470) (lf 900803498022609030) (lf 900803498022609030)) (lf 12953460881) (lf 1540278906820018198) (lf 210015244501054)) (node (node (lf 954848893111279762) (lf 16107044943) (lf 954848893111279762) (lf 954848893111279762)) (lf 35738356211759) (lf 53332690034775) (lf 3211559)) (node (lf 103914386186381) (lf 4899512325) (lf 13208364209916567371814) (lf 3391845)) (node (lf 123708011454609) (lf 15906513101) (lf 110621361578709332567638062) (lf 1105999))) (node (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 1548437) (lf 119311441666201) (lf 141304358772929)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 106115691372719) (lf 140202699612375) (lf 3522875)) (node (lf 2080595991) (lf 44535120453701) (lf 7047274569) (lf 3408241)) (node (lf 1450151) (lf 1712209) (lf 62129856946257) (lf 100065759117336))) (node (node (node (lf 10805715081) (lf 13423370312) (lf 10805715081) (lf 10805715081)) (lf 105015642742935) (lf 14832853147) (lf 3514795)) (node (lf 10330428900450345582600) (lf 35738356228129) (lf 123709890961617) (lf 3195211)) (node (lf 18144022470681) (lf 119310502109321) (lf 15906726115) (lf 3187075)) (node (lf 1351139265060642858) (lf 5839167571) (lf 9445818463007429755056) (lf 102265050841116)))) (node (node (node (node (lf 1122439) (lf 1695788) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 1531274456545656852) (lf 16846250171)) (node (node (lf 46731190509573) (lf 123158724870216) (lf 46731190509573) (lf 46731190509573)) (lf 9224227824150619963546) (lf 105180088500219139439820828) (lf 3375385)) (node (lf 120407060603027) (lf 565315) (lf 7315677253) (lf 3342685)) (node (lf 106113677910169) (lf 1925339) (lf 7315497005) (lf 12214255623))) (node (node (node (lf 42334217805837) (lf 123157516910646) (lf 42334217805837) (lf 42334217805837)) (lf 3959873587) (lf 119311441649815) (lf 141304358756543)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 69823350956063) (lf 53332690001951) (lf 3457325)) (node (lf 121508719730829) (lf 112163609419970) (lf 131407143297191) (lf 3539301)) (node (lf 8265006124671624741008) (lf 15906611405) (lf 132507192090799) (lf 14362001415))) (node (node (node (lf 927837191354318982) (lf 12885450816) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772796951) (lf 123709622395033) (lf 141304291655872)) (node (lf 7896026205551489900678) (lf 140200686117023) (lf 9371950412022486253726) (lf 3408193)) (node (lf 6375858207) (lf 12101532530700077023300) (lf 7584161865) (lf 3359091)) (node (lf 1450121) (lf 53331750363153) (lf 13577312605488510992464) (lf 13087473688))) (node (node (node (lf 14027202705) (lf 14227767363) (lf 14027202705) (lf 14027202705)) (lf 100617260679318) (lf 14698569883) (lf 3178761)) (node (lf 119307280507017) (lf 11806208975238511067168) (lf 123709622460577) (lf 3342667)) (node (lf 18143888220177) (lf 8560262138234951729288) (lf 16040943787) (lf 3416479)) (node (lf 3288719403) (lf 5839151123) (lf 203416228479026) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27543be4a618ab2297e2c788f494bb298403b8175004e1fc43e88895006e253c52f80f714ba03d2532c36b0851297605c80770fe21f4444a88bd14ba211406088cf14ce29a412c8a65054a002c40781bb0812026c229808f118e049c250842694d31f4403b88bd112a02e43f88a5d108a03044678a670372299612c813514c9299e0b08a65801610240474a5d80ee29740e6827e94bf1f4444a894f00ee1fc445e8287051221144398a5f02c6017c16b8a63839a09ea39dc73b090a1d743c1862a94bf01dc52f4a6180ee05d401387f10fa2225445e809101ee03bc4a78287051202e4422887314bf268c52ec05f02ca09e60ec827894b729544f5c9eb0c5129663e88077006d295e01a837e94ab123c20d4a53817a02ec489497d866a25f2528c62b149f27ac20d4a4d9056292e2cd862a94931f4444a800a948f03041364a45868a14e2521c9ad0a45290631289ad935a1cea4d0c9a10d451a962c786268cf719ec35246878d0e014251fc289045628d251ec0b304b128ee05a825882db05b40944a3980a21c143bb8684946f243417e4a3583121b8a519c60f11de241a386c3f70c2a25fc20d46738e1a19cc3b586149463035c13f49898a96185a37cc6f907191cde0c082fa8e1b1c3439b8988945f0fdc20c497d8a22148a3afc51107ee10744be870b0f161d7a516c0d3088d28ae19a855b0a5528860458a209453124451349899312149a513c335083d2896156827a9447034c13e471d8aae185237dc71d0cdb0e3433686fa944305a40944a1f8c2e03c43b987330d452876124827e926f068449b4a1b81a609fa50cc637142f273c31447138f161c4a50ac1b1046e0c62509c051059a1a2c3a786da942315642c78a0f8c1e283647886269417059c03d805e941316ec28c8540940f034402f4a0582ea0bea3fec2bb05f11e663fe8799001524f649e86d0940708cc02f4a018b8207442a149ff8c02192a4fec55d0ffd27ee2b385f6846b08f411a805e93f30fc402f46f580f6084c02f46638cc61bd41c649f78b5a12f431c49f586a615941a749f382da11f426e49f187ee10d24f7c5c5046617d24f6c21d042607824f5c7810e1f1dbc38749e9858609b24f3c34d0895279637b838c93c7092412c49e1850a26ca419c8330015277e17282e700bd2776268864c85a7180c22242d185a20b4a4edc4bd0c6d270e0b0829d054205944e149d985c609f24ebc1cd05c209e23efc0ab04b11e563ca87df0015275633989d38ed6184a4e8c3ed08be14324e7c7890ef5273616e82df00bd272e24784ea9393073402f49c7846607824e2c45f0352042a4e1c21700bd27063ac86758cea1db430749bf85d609f24dec737137719cc3b5860e9373187415149b7869a111a4dac59b0c4d246648c853893670c044d8c6e1135f19d43b686128dc71b8c18046bf83f61afc31349ad8eba1e0a4d5c5110a9e149a4d4c2db0c95269e00589a5864e0ca41bf42d385a6017a4d1c1cd05ae0a024d0c7330f09267e108899d82ca017a4cdc231039a0782358c67b0d611afe3c1875d0d7d23be4778736933308c402f49978efe1cda4cac6730e5a13aa34ec403084d19be337869c93270e041bf83b3068126461fb841c92030fb432c85f68dc71b8c4808610931f0d342a2498d8922107a353c7790d4d262e0568976931317e420e4987849a029c12c498592fe107a4c1c815047220a24c0c45d015204224bfc90b0ed52206440800a92fb0fdc2ff497b87da0e024bcc3ed0a1925de202808e8e731dbc39c497590961e9400546bd8d561d3c35e49738cea1c3c20f497181661174084496f847217d24b6c7890e5525ae161863692d301441c686870ef21bda43bc39f09611ece3d988770015259e254842692cb248418047318e661cc24b1c4e712c31df43bf872c92bf10042234757923e1d5a3aac7890ea9257612680ad04b11d163b787448d9719ec365495b8ffe256624889578312139a3c4c78b0f112556124827c92a71dbc3b649518e821da24a7c24d001525360b4808b01b5252e25e84e69293094400546c98ede1b224a3c24903a209ec2a285470a32087c2e749458f1e1c5e3b78716928712ac25183a08cfb184c3b4876b0cfa1db24a0c401088524fe2ff86290ebe24f63c5877a927702a420284269273126c31449378366017a388c2db0e2124d61e0804692671d7c2ff49318472067c18c492f80a200b434287770cfd1a3e24286248ce30144338868e925b125c273492b834606dc02f49018cf61dd233ec67d0ce619d4368877d0dc20a3c31381f305f11c4616f823900be00bc48046778cee1c42494c18d1249249e49082fa924b0bec491c62912431b7c48fc77f0ef924761f9850892371b143b449198e6a1d063c587408d8b1e2c362491785f624563b6876f0dc1244e00280510cca1de43434669800a199e334866692231d7439d490f880e112a486c67b0dc5242e3bf870c9213014c02a82ec920f14442924905800a0e3433387670df1240e2d1839f096524060ea81e091ff0fcc11d85f491fb166c288854f11f7184447cc76b11ef19cc39b852491eb189c479c61111e31df4477c77f0ed523b603488eb80a208bc34287770d8523a60d6819d00bd239e2a781d1114123962b181d103c1238e19a8418873b0e7400548e1818210da46fc5590a9e235a46ec5591085) (ReplayFast.packedGroup 6 0x2b5613d827f02de2a7604480dc950f06340c0880894fb20e4004875c8d3f1c4c34f4a5393b620f2515c50f13eb0cbc29349458c6625142194213842617324f2c5ab0dc9275e2d68634937319ac37483489227144429c46bd80121d220f6c1170d7a07b2448c593145522363a787df849a1f7a444c3d912d1051e0a58147015604a2442c0090e4922061a685410c0e110a43ec7890c6921ee004897490c300243cc4833896a139a40cc4b50c991f060f289128f7b08ac2f345c78b8e15023dcc169011603823dbc603084d1ebe44388af0f86244a3d6c3f30ca614323d5c2270b0e25a23c5c3f30ca617da3bfc7690eea1dac3c4890d123e18dc17d82f90c52055423484c700d21de63388728824702a40668123020a275c017805e8eef1884241476f849e0b8c4dc476780620fc40404765877e0eec21547638c421d8c14e412384a610140658123011d1d8e092839a8ec30c9c215471185ba1c4202ec05700b9002e3e6800a8e9f1f143a7475d8f4220ca3a4c7a90e911d6e3de88808e671f0439947278f921c9a392c79d0e491c661e889f487431ee41d046dd8f6e1c6200ac0150db90ca60128328863b1eb418e435387a20d4a1a7c3d1069d0d461e883508e371ee438d434b87920d2a1a4c3c906910d1e1e4834686970c841a5434986420d221a3c321068d0e863d783a0801300241d0400b9122002a3a7c88900151d26430800a8e6722140054727911a002a392c81900151c6e43e800a8e3321ec00546dd8f56002a1cdc39b00150ca6194800a863b0c74005432b8656002a1c8c39100150c9e193800a865b0cb400546bb8dba1aea356c6dd0d591a5636e86948d031b74340438d8e4e0e32028c72700a11c1e39387248dd71c9c37540058e9e0012381c74f0e0d1ae63b386b88d331d9c34c46e98ece1ba2372c77913c919963bc86648d231de434846798eee19e2009c6e500251b0637286c08d1b1dbc34646898efe1a222b9c77f0ae51b4e3bf86d28d0b1ccc34247018e661c62379c7330de50ec63ae83b08dfb1d743ad46f18eba1bc2238c78b08e117fe3b285fe8d1b1d8c2ff46898ec217fa2b9c7490ae511c638d847087631c041d846858e060ec21c6c6fd0719014634680508cf31a14028466b8d120142009c67900250016335800492872a1c4a149c38032294a4d2c65915391bde1e686f680bb01744e14993934a264a497c017125d29e62b38a7893a306d44e8484b90a2212a483c54f120d27d619489f493af093c4eb49e9847e27a2473c55d11cd031600c80c48397006c0e545b7879a16da1f2c3c707c916d61e685b48b730f342dc44c78796131a264c3cb099100b600b802c869700741a54349803a0d221a3c01d068d0f8e1e383e28193006406440c78032031a37ac3d50de9282e1e98a0a806f007c01b40dd80420372070c02101c1036e01080da81bf008406f45cd87aa17320eac02303a913761e984dc881b0cac206433f864e0cfa2e7c3d50b9d146e196851a89bf0f4c26f44db87a6136a1a9c32906a50d3e194834e8ba30f542e8435186520d4210cc21914f927ce1e989f2929b00844a64ad385b6195418c4ad189a2141a567c34d0a812b361fb80c10869295e1a68a568d171a2c02849d18cb22742565c1cf0441199633280049593123c5614ac78ee2244429546d78dca1b5a368c78b0da1267e03d899e958b18042a14ac393aa1892560c0d704f92afe2ab860e926713441f684530a0517a62f4864e8d531e2c4994667822e001433386a88def0e342da86f70ef21d2a55ec45f07da141255dc7890ed124d649a8a889573036413e4ab78c0a193255ac02100460a0a559ca4f0c512ac6069844894ff214453f4aaf806a0432556ca6b0c212aae1da83bf0be5154e2a9860e95530d344374aa78aba1852552c4c5098625a2551ca9b08312a8632a85c10bdd1ace359805086af13941ab8432832301440c886b38d0a1ddc3594a938b8e192a4ffc0b9020d1a2e3a7868a853f17044ff899485330a7c3028298951f215c42e84bd10a9250e5478a9286830c9c1a0484b9096250c3fb4a9f8ac217042fa44b3825612ca54ec4ef036e24ac4e685c50c9d0b4e268845305a6193254dc5f9082a149a54cc0cf08892a5e1fb841a93770f541e885468efb26ec3be49c984fa09ec06889c8952b03340824a938bea17dc1df8575074111d623a847308852a4616c82d700bd2a3e193832906f1266611b89988afb193c32683d50c0a15f413d81d10b992a3617482eb00bd2a2e3898768951300bc0404a8787aa0f3c2fa4a8586862a0e1fb843695030f742f345cb839e172c2a14a7f8f4a017a53ec57f03dd29ee08e814494f308ec53bc03303c129d61fe84b7086529ce2ac860e94e300d40f0476d8eda1dbc3ac4a6f8c1e29ae3b6876f14bb1e0431249958b8215024a4c4470892101c26e47d1932a1df20b2c16502c6297446a8a6b10e625240cc880f0fa2296624b894f8c2622563b6876f0f0218a23e8c7d1112a0a14422894f04f925264a48a5894d7252403b87d114d529b624b862894d7067c01b4a5d929201dc3e881a1006d252601a89488dff1bfc1c6494992922972534c0b5084d297652e86a38d461ccc3b98612929305940b18a69108a09e453488450fa222544a44a69850e00d43f84a678802113c213499d84fe09f410d899c93ab)) (q (ReplayFast.packedGroup 6 0x39a618c2190ca12dde153825881db026c61140e98fea1f7c3ae40e787ee039c07680e916ee2952617c2f712c5039e24784e70e561cb4389890b13e2039c54b4c2d8be20df4615c3bb068130a62d38546980f2084603878c982b0aa44f149118b1e244460a4b7796ee27c2613c427084a02b41934c258e721e044da4c238936294210bc21703dd308600f802303c1307e1fb809b0936307a604c4bd18112f0638787811781307e2cd8a50983b0b7460dc5c50c95306648f8c18982b163c60a4c19936a1f5260bc4c10c6d105631287810e7214a420a893e982b14442a6852484c309844eb4b7d96fa139a609c4bd0e261e244f8826313b53046248896c981f247c49c4c0d934203ba605c5750ba1302624b818312c5301e48f89b4980b16b43bd8741180509ce11f82c304e5300e288854d0a6d05a60b480dc816302c422e842c9803133430d864c8eaf16b431387570ef60bd443e4bff89362a5a5fec49712c528c61288a3097f7180457c4861830612f44964803900621825bdc345097a2dec2fc894497f30a1430982bb16812fde2b2834d0a8d2b8e30d8ae281b70e84004832b06521ccc268844b0886115406d497988b225e25fac5890c4d23ee20e85f90a4517ee2fd88fa97e70f742724b318a262cc25f8c23704622a4402f8bef81a20a025f6c0cd13012fae069845112bd2fa6246862897cf03440854be5821a058c0844be38d7219aa5f0c1d104f52f6e0d58bda97bf16ec28c8ace97bb16ec28c854297b7066c02f4bd98cb20fb42fa49f9953e2f444fc4bd7834e0c6a5eac4d10ca619225e9c76b123e2f143ba890d112a12242498baa97a3170432481730c952f3e2f9864f07e6135402f4bcd84720c625e5c3d70be92f262b385f4978f00cc1be47d18fa218b2361c9cf0c6908be15b82b90ce219e436186290912124c5d186ff045e2f162c68626978706341804bc1891e18a23d5c22d0b2a1eaa5dfc72109912ef624484930dc92e962428ba4977709344ba4bb9891e139a5dbc5fd086d25b631b896d09cd259e05a8966976b025404e866497671e245ab4bb18c5a17e45214baf891218a25d6c2ad02ea0c4a5d5c2f906022db415b818f12d12ea605c827e956f058c0b38ab694bb1c3c52e4ba7857a0afc4b44ba5865e10aa2c3c5870c4d2e8e3d58626974316c42d5896894b70fdc2478a5a92c7258c3144b9f8f1218da5cec18312592e6e48885249733247c3164b7d96fa1cb25cbc08501892e5631382bb124d2e4e142861086f70dec1978522956f2adc13e4b9187720d024a4c449088e2524305817315711a0e06b8974808319e43418040971f0fdc2194b8d880210925c5c5f90a692e2628c860c9113094419443e187c222225c3c5f90a512e1639a851117071d0429a4b818f12276a5bfc5930bc12df6485841a96f714d43a2878f16ad2de60d5823706352dde48587148d3f10d434f80f096eb109c1dc833e96e70e4c19f4b718c16109a5b7c45d08511a36346878096db0ae40be82fa949f026c24d8a4f12712dae115859705fa24843134b69843608743254215842a07ba5b3c253023a0a72501c23b14052d96124827a944b07145124b6382c6036a5b0c3ed0705281e19f842483a72a4413d827d03a6281a5afc3fd07fe24125aec241048619925adc4d1128125964b2862c96b30aa43fb47558c661d542ef47578c4e1d5c2f0491192221e0c3134b57897a18ca4b9c09b093625cc49c4b558a4617e420c46ad8522021c14782910ada045c35686fe96a70fe42458b51968e18a25a7c7f313971f7c3924961927225841ee8183139524a624789288817102c126860c969b247c3144471822a11c25a5c49b129d25ce4b98780969328343094b478f021c3c20c4b45891e253a595c8af16552d0e40580ab0e4d2d0655d863682a305440ae84e6829f0acc0a782fa967f1d2c2da4b3d81561d6a59dc2450a2a1a220a7c14f05212ce610286f6966f144c29142c1847e02f41604b358bf214e2599c5bd0c321922598c6f90a2a19a2589c7970ff625a2582c4d116252b9e3728b0515ce25a2597c2c30c692cb63e5888f12d12cae3e1888712d12ca60c583008df71bec24f4b2785521fca592c15705212c8e40480ab0e9d2c8624c85950c492c7e1e383cb09c92c76126875c96370c8c18f841896330f1c1e685de962f2b6c57a8968962b20743cd881712d1245648a82f89627114c2834ae3880e18322c8c17b05f50b06160826c8b0b161457185910dc92c461248a3985b609f21f1c5e10bce082451c83e2961f12d431b4b0d831a0bea585c3e90a112c2645c800900152c1e05c827c960b0b2c164868687b3179c1ec83e10d0d2c0e05587949603279411f883095ff121c27340178032005c07a4afd8976139a2f2c3c7079a179257dc3a7074a107a57cc32b065a183257bc3c7079613a21d6c3ad083d2bd6191831f08392bce0bd82b305f52bc639084c695df05ec0ae80f095db0fe4234841a88e30fe424384b908e1054e0a981550c6d0656359819495d70f341e5863293cb0c8c19286a887b3179c2f083d913c92ba61628ae78b6218d2572c41d06761992571c5850a560ce43724ae18b4e150a56fc2b513ad16162c285130a492b7615a87368d7b219c35e4adb8032005c0794ad9857a0afc335466387ca198c382473f8e7e149a56bc2b513b5) (q (ReplayFast.packedGroup 6 0x27361c58a0280130e2c00441238716048a4e4c38b1521267e1c5899e93770e2c54649a58716277a4cec38b1399251e1c589a4926f0e2c4e4492b8716267211ac38b046923a61c58936917b0e2c49542d187160b42388c38b0e2122e61c5894680bf0e2c02f48b5871623a21e7c48f079d01e603c807f03c122c6185827c8eef128c2038776874f139c1d384e8915b093c13f48a9850a0abc17c4899849e288a0c7c18f045a0c0243cc287148d0e2e508838a90cf31445ba48398f02207e4a98a728fcb0a1447a47b58da2243448f829105f2053c314846d15cd1c7e2ac8b928e370d14219449f8b2a11ae24e862c87ab069c18943d3897a27c21e8c3f7097a2df21e7c3350b1e0f1652e8418873311a431443978e260e3e05c84388717329c45c83cf07aa2afc2f8838f0fca0e2c1448cca87170e3c3f283d5079e329c45c8abf0be20e2c4588ccb044606344d9438b871e1f941ea83cf194e22e455f85ed0be2088c43c87b5078a19643298867117a207c3098cc9129e26cc3b487750ed606040c5817b0e261e24486891f05f2189c5e282bd0b3e25a4338848b0e3e1d4c27088a9093e330c22c838b08d611a445688990c6610cc1a285b4871f0f541e78ca711722afc2f685f117a619643298867117a0e3c22d845508be22b444c88a907aa0f3c65388b90be2088c40f8399050a20e41cb8cc111690e6643c87b5078a184c4a789b30ed21dd43b587730932122c3c4890d123e1bcc0a982f90ffa2f1415e883912d2018c0358397116a0d142ab8362872f07444dd438f90ce088c1e883d3071e22b422480d310720a14664438f90ce088c1cb8399071e33241428839199a200c38d809101662da4454471b83be0424066871a999b06a405781df021933261e783d3129e26cc24281750a092f4e1ea83cf194e22e455f85f1199220e45e98ccb8472219a5e9c81f1162088c43c87b5078a0a145e98612999309240eb871b198f033413f4cc584961aca661c3d107a611344a04cc18b3626d43c08739054132fe0c78670997b10ac2138375067d32ee478860e957f22e42b18567116a2afc3b5891f136a207a65cc3351355325e11f8c96996f10c429c4cb5816a30525d6c4bd13b62eb42734cb3815e3052658c335158e185248cc511068a24644be4caf845208ba656c22912d132ae1448ca9830226ca653c399071e168a652c6e5044a08a43434a338a9e28ca651c76b132e241a4ddc56313752afe55f889899431b4c36342e198ca0b8402f4c9f85f2248649089b4993b0fdc4704c9b8c3e18742e74c9991de26aa529ca53107d05262c7852a80e305140a480710089325e161826a992b092c12c4877872a21da649c3f5083532463028bde876f17d41db85ee991f0d4422548f191e226d2646c54f0c1d322e2478a6e99130cd447d4c87891e107a642c2390625320e0d786590635320631b820b0c650146028875098ff0c6c18b823d1399319e2cd8c57866a315a54ccb670eb91a6e2048a9881931a2c34d80c896ef1664249862c96d3126c1fb8ab28c472be41ce839b0c451ace0578b7683271acc0c9428396d20a0a570c1c515c12e8e379835e8eef04843bb466b805e04121f1c01b07c5048e0038122824b001c09245a58c3a186430d885086af123c314877b0f122d5c38983f7097a10cc3c0870f08321e14398835713b6082c4f8815b079a006427384e500d619ac3748349074a19e438285ad07c916862d083950b492b9e1168ba28bcb2bac57343e38bca0f8a5e7c653179d307618f8c6697430f345d043e1878e0f82552c3cb15492d7e1918b5e965b22dc5964b1390022c4a4cecc4d1339059603b8164956f0bac55b41258c4204924bec55112f92f7e32a8c1c80bb014c02e4b3d8ac22f7a581c0b5167922160578b028b8f14642e3487b903e2212428c85110f52eee1258bba8e33009438c4353804a0d4a1a8c02506a12d8622f8b608ec70aa43b140e197ca03820b2c165037931f63388729099131ee45e800914911d8e3ef8a48854314442a88524842f07bc1504125824a094c1cf8763042e0a8263bc34517171c4c3a08b8b086d3086167824f04f5263e2b281d1069a263c2a28237046231da1b7c44b06de11124c7c1d10aca263c30481d10aca308263cc2ad13b531de3048c74869f00941a74c7595222ae402f42e1849e0734170827a96f70c5418b823117b515562aa85ad16f531ce1618c71936a273c4ed49138aa2244a637c51b0c192c3e587844a98db102406b844a87bf0f7c0c784ea948b15442888a4498d7166c3ea4c6984ca14e2633c333066e2412632c27f02de09ea631c173089531862fb8c0b0be9317e2cd8b9a98bb1874171864a8bff10dc38085fe98b70fdc07640eb81d610e239ec7010e79316601080230501315e31587810e1e1ce45aa4c55932a17041a7843b0c91314e251848298a3101419547d1892e06243e84c4f923e1a3a520c429084e0cbc2428a410a452dd65ba8428989b0084011827e9897060c24b87d098930734174827a988f02b40054c45923e26d44144c43880a02242154b35966a10da620c1d104fd30fe2cb862682d3022c0b44c21984209ec0f08033152130f615e85b30c6930ee1dd85f696fb06242488b7c9873123c25e87810e5e1e3c31284e50bae2d5a61bc95d149130d6154888c98671f7c39940e7897a) (ReplayFast.packedGroup 6 0x230444f88c90a9e0d1419a860f06c21bc63788770973f00d45cf45ad8492028c5bd8c110b5a074402c8c6519ba30b42b28329117130b65bd874f049207446328cdd164a0d3c45c854b16f61ccc67d8c258ed2183a608c0b3021200841958327085116b660880a316f6318c1a98ccf0e9e30942d688c311ae30b453945ad84920d5c46285530b5a1da2667c5671325318e1948948985b254c61c4c2596f61cca608c0a316f61d3c051835112922dec5cfc7330e4e15543d94b7b814e0334084498193020ca2062c557068a03125b4c4e7144b043c30749f78ace2da24a8c9510c1d22b64a885388aab153c1a284bd018b031430740598042008c02b805918b222b417740c5818a1da21c7c5550f650316389838f018916b62d687410f12300c51289f696d30fc41c0494981a62522592c24901a62b7c4a48b0f814e0ca256fc0d30212041c03b892a911301b4274469587ae13aa2c5c60b111228b207ec0a71491028e05180fd01ff033452440fd8146235407f88d910e603f42c5845d118e00d434a8b25101d2a3e2a5895b8efa18a22c5c8cf11aa22ec44988a50aae0d1441585110c1e1da43b587130e82265c53a8a450a6a149c48382090666164c2c586e512b31d2c2db40fd91b223542288457118e0d4445285570c1e1dcc39880fd101e256425a8c6d1491255e1ab8868922714442a8833511c7309429346cf819a1d3a051c0a301fe2344337c8250333153c65d40fb85f60be40348225032503163c48b7a8147028c06280cd0e91031605180ff10de03ec43584bd0332340422e886907ee00d425e825b01c604140ba88e30ff21244273872b0e5a1cbc58787131216254c4f8841b0c26056c04b828b018a19bc36748e3806a1a520ccc86b10c6155c1a28d0f0c1e1da43a08913038a2da431b40fb81fe21bc124845108ae09f4434835110c60ab407e85570ff2183c24887690ed61e2448589f311c5028e07f80a30042034c06680fb0332117439983570eb5066623087331682304425e860f12ae043e3988772814703fc4ad80a308ba043c46583571185043e01a845d01fe256c1a98199097a22fc0878a8f056a318c34a88070312124464682b50ed21dd43b98789121a1cc456f863505fa13ac46685a704460f5c616410f88ba22fc0878807164b124431486b38f02254c6464199806a11740cc8c8c8d2b09240578b25020906663b487730f121cc435981990d2a33dc56b895910a5066605781a5020a066431b82ad199d1ace3b987310ed6247c087869506ae29b44024695917e2564403410f84921aca051c95b049203fc0718461081e02cc5a08c111a262e7c1e584b9097a220c44e88230e66201c041840512ee0624087860f0eea1dac358899713560a841978333066e162c21586ff090a1a5405181309a2732ec4134b9f81fe2d045cf860e9a2307145224b9f8ed209245cf82ad04f933d619789aa982309243598cf50c1d2d062a7855d1141256e12480ff08a2115c626827d06a203f44ad84b5089631b4195495b855a256c461889b0aae2d024adc95b1822202a4adc6370f221e3c39889530c1e155c4ad40fd849202bc07e4b7b8e261d0421985f90c6e2dec29c4d0f8aae19d24abc7610f3212144ab476186561d820d2c02f034a041266fc19919bd34364f88d0b9516184a631c54b0c1e1da43c4856718c612f45478adf1199333e62c8ccf0501318e2a58b419682183a587c72b0e5e1c4c3c48953086618e4297860e93e70fd458740fd81a6313413e827f01fa27cc10d8105005e0cac631805e8ceb19d43c74c1183123042271c4e305f534261908323110612f421943d387a6208a683c019003a10e2682cabb0c2530a600f8c2881ff092462681d1143a09ec63280d3019a03fc66e832d0a92087c1ce85ce9a070cb410f85489a03029c3a44cff897a2ff60c48bfc9797088c5e54cf58ed21dac3c4891f136a33d267dc78919f533f62ae886299f712f40e889db0c660ab42d3827b0c1215224dcc3c9137133e600c801d15061efa67bc80715ae1fda67ac82315ae204a551c78915ad289e19a899712162a8c5134cf383a2158c2a2860904fe319407f8cdc99e3320437b863281fb03f45924cef823a0502592c1a5125527ce20480d7011e27cc63646ad964a1ab2676c0ad15f133ae08e808e99d30fc454f49bf81a226fa548c1d115212a4e30c8a9299cf18745b3419f8362067c02f407380e6050a672c61b09ae1922671c1cf00bd338615b822705f1337e0d2805e99bb2734472407f8bda01fc2f74cdb989a26ec49b4cd9855a169c25a864e985300c402f4b398ad62ce2562c34318511c662e08563158915262a487190a85332e2508cca99af158c2e08546958b2b145ea4cd58c120744444854499a715642ae88a299a318642de8650999f073402f4ccd88121832665c4a7089a002419489409993101c2414cc388a6142a660c0090e65329e1d08009064d31fe004872698eb17045ea49d9849e27625f8c5c10ac217b25edc56113292f4e30e824f0c1900960108025088d2f3e2e2805e97270d442214b7d916a141a5bdc1c516d30ab4140438b8b82150a170c38b05c1263e1c5898e93330e2c4cc4abf871631fa548c38b17e12a361c58b7a81b70e2c06d4a5d871631d24fcc38b13f125261c5894894070e2c5e749df87162f6a0e9c38b03a5)))) (q (q (ReplayFast.packedGroup 6 0x2e431785d30d461f842b288b906860d343f48a830e261da453946a38abe183c3b589970a53163c237c3350a550bd651887948387153c3078c190ed503fe2458628816f14a417a82bb008202dc23780ff0f3e20dc418875d0106029c4da859b0f0e1afc360803903ee070c3fa82a7035233ba0e1c2bf057a126c01e803f00762b64334851503d2070c4b483f9127d11be05b86a313c6261c057846f0f311a8e05b82b5055a1a8c02047298b3626b448346a384ae092413e80cd0d461e6415389748d47126c314878112a6183c13d86a303a2117c5a046a398b224dc01781b3021911be24d86290f021c3c12482ad0122029c54b827d01a61cca05bc52905760ad4156840f0fb21f5c12580b7054e1f4c24d86290f021ce42cd86a2823311bc1fd8118816f0ad43ec82bb0fae0ab405b46a3920e2f843f640b792aa278c0448885016d14a615d87d510220ab40fac955019a1c92064c9870e4901060648825124218bc17980c903ea00443f58ca50d46249415388570256209444387c3115e0be45798225045219c4394874f010626d42cd877b0f0e1e043c486c10e7218dc31a804116a62e1c29484c7093215bc55240418f8622bc19d83390f5e01040f381f88d470ab415a82bb10ae20fc12582a710122a1c24d809b0c521e1c33d86a2911b2a1c17d41f583ea032431782f300221fac652888d1249329614487ea83eb032415682bb03ea20fa5e5c289175723c43094b6b83161a1a570c6c50f12325c570863483eb25544f180890e9d032631782f303e9006600c80c8910b0a9c44289e285fb102406b844483eb00445a281f5055a0aec14487d706ae09243f4827d01ae1e520fac2891756197c008848f050a0d5c31487d70fd21dec3c387810f0a1e2448689530e6218d430785a70a960bf40c487d303ea0a9c12b82490f2a102451880d7011e073413e811b05dd07d612481f504b10bf65b582fd09d62f2c3f74bab851200443ea4b81939e1892591cd0f0c492bee1248b2304b11a8e58380f08d0302ac00543d1849a1c921aec6a3002d07d60488795110a1f4c0c483d10fd228c40e887ed0a9e183c3ba876b121a1ac44cb82fd026607d44834067883e13ac07b806715f60d741f2802d0d021c225b6cbc5195924964048a87093624921f5c3eb0be129361fc83fb022d23561fb86a887570eac5c0415d96da32945d5401182ba23544398011108a22ec44987cf050a293424984890c261dd43b5890d123e2fd45d58ccf105529360ae88730022211414286130ed6247c5264ccf844a31a61428b6d178a32b45d54c2d8b3620aa608c9871491294e5298a8297fb08a44f04a538dce0d220aec01102ba21b45298c11119220fc15d82851a0a18dc31a84c509860a1415d8613129e1dd43b5890d123e1ff417d862700d208141d7856b1655294e0ae886d002220fc460828505761f0c45780e30c262d2c3b487750f12243431a87fd05f601a4102815303251d0e126874e8bff0d142a885110d1217fc3a18c688d27144435444e3930e1d3a0aec01102ba138c41787a901663144608886b0d26109c24284bd0166258c0ba8cce8d2711744318c2d13b60b0c4238cc519f61fe2271c15d0022304427180b30f4220f45298c51097a11742138bbd090a1a4a529c83d106a12f45fe87f5198a03fc6168a52982302cc22884010852109c67583b9182204ec25884731a313046200842912ba345a433c0b310ce30442028b749a331a6c68a4d17804a0c9a68ac867182133f6142891699d702cc667c867021930b667b878e980f0cfc5c6415d82ba21a400884e310752aa660389da89c70a14271861282bb00440ae848f06ae18a4435878112a6183c67e8457155105766678ceb091e0d5c0ae883d185a1a4a687c781170f1ce43878b87083130b625a8c2c99f733ec5364d03850a2d2a67dc78119ef254c6174ccf999e33ae1428b44999f20442cd8357191620f42ae845710691ef62ad859307ba1ef2554c0350a96264c2a78aa8997f01b42754c93930e1d6a631c9870e91289e2ae860f144e1daa617c55d0c1d18e61e683cb0c7130b634d875c922f245c3094bf3897a2fca022c3bd00892fe60c482fa977b184c50cc76b123e26d440843db87c216d437b875307b619c2271c2bb0eea24344a784e317f11a4e6178a1882fb014c02240a382fa32fa00dc019003609c2050c25301450016002869301412e061d7852a964b01ac0c9488980d222224ffc5a7038a151a348c61317021da21b0c3351035059608e8b670c06023a0aecb45107503fe15d82b51059028e2048cea8023028c4a48010810b2f143148bbd0d0d00461b088c706c221cc46a80a3049200444078189092203fc01a8165114a02142ab860f0ed21dac3b9871312161cc427384b5164a233c1fb834508362a0c04889fe81ff0d840518c2c8023092412d80e3025602bc56f88cf091e30b401a88a50022021646c81d101fe2872008c3f70aae0d1430787690ed61c4c48584370866106c20c815d010a00445cb80a10d221a5a616cb7b14912e7e11589b2964b034c56f84450122324a4a4c86716f630422d6cb7b0e910d8612480a30b5a007c017886706c22c940e88937143a31940668d0300bd219e01a801f0166219a1b0c5ad005e09240518361014e0334495810686c3028c2d6803506a225240138b9f11a2) (q (ReplayFast.packedGroup 6 0x5c475806501ea02e43f980b70e4918e61448b4a82cb09140f3828e81f700cc04040b781560592025c0591042016448187bb114e1f9c05b8c9709c226d43bd87870f021e2448689530c6e18e40aa804b01f5240e02c87e7016e325c0958821136a1dec3c387810f1224344a986370c6a12d42d384170c722e0c64f82fb07da159c01a822302ea2d842f88abd0776240a31cc285107630bc44d845f006a2dec3ad44179422231202cc417016e016464b8b4b09c2016430987690eea1b143c4890d003618e431b8635194a0be220bc41700b22ef239fc0a70015105e39f8416994b08140aa488594621eca39fc0590c261dac48f873f049226d44428725019a310205bc0b7192f18bc179801100821f9a20bc73f082d2bc657586e515e233c205bc0b705762eac4088bab1042092415a82ad0faa1cfc64b8c9b97c2216264bc0c9169631625c1c89b1227166c44cc55d11e9093e42a82a7100d03161248a22816f0aec15a82ad016e1f9c429883b1132093c5f088bf11861444488854f118a244c44d8345018a183c3188b830ed10726135826d0392071c4e14c81867a329a635c607184d316615387f2988b1f7c3ad4b398c4e18a41d7846916713066256842a8dff167c2c686fe97f7122c1fc8ab2976f02b43a745178a2e14d2592c24f1649291e06086c50e26291a5d3caa50c65291e5db8a4696db25743cc4b3184962c961538a3a963b259c4064aef8e8234424ffc0c10d8a21f44ff82709227117c01a889917c2244a576c78919012b1601a8b74938b02b43ca49a1815e24860538798910b271456244178492046c52b87930fc61f743f68be1055a105c309473f8e7e0bcc02080950a5a18bc44283531342153c08d86110ed6265c48f8cb91241268622f856713411cfe08d854f18d623d235dc23f0d8a1b443c48c97051e18d410485710e7e16d435d8752957f1664291415782ae021c00c4a5f9602212228dc5810a35295e2e980948e7f08fc39f8c9682b3056431b415585f60be4034815493ef08945b640138132004a4d0c035134126e62ae8cb085c3093c17048ed8aca23b2009c33700250f6e1e683da934325244c94919878e2c92192c32516610b8662682e084a7154448c416584a60592476c45714ad1dfe32a8abe81ab094406a401d803a26e233ac03313ed19ae0d8866a8cbb0ef419f45b184922c7206cc02101b2017a0c2c1850601105e3b487890c6a1dac48f8775121a046c02084e1082e0be4102877e882f18a424584990236184c3b487750f12243431b863505f20bec262820516da23b204ac09502360bfe3098c450ed5025608d865d0c261dd43b587690f12297c31b891f164218d42d585b1121a0bfc4bd86bf15de156408d86130eea19ec3b5890b0ed21e245758637123e2c8431a85ab0b62243417f8aed013a02544cb86c512f6105c00d85b10b1e19d4556848b1341105e418879f0b1e2ab424584171662148a577c725104e1e6c40b81d1154a28c44114aed95de2bb458b42ff831608b417f4a5f94be19725b5c9b303162e9a52fc11b0c261dac48f8b21187e1da43c48aeb057e0af44a7848b11bb184c3b5891f0b0e1e6c40b8b1515ce062c4d9465d8cba156408d86110ed21e2431a86110eea243446e88f48d7f08ac64f465d8c5e0bcc32e82ad056a0aec15e82bf16d6046c02084e10c261da43ba876b0e261e24486891f15d630fc35f894f0c4e12145fd8a5f0abe17542ed8633060212d40ba81930a0e018460c87d908be213260cc24f0faa24de62c893697f71e4c67c88990f45297e08d8a5e96d7046c5a5402d805a03d25a9c4990b32189250cc5770a3526862d58ba10dca02f435b89a104d926b60bd8b6a928b22ac1fb83c9079a0f2c4a249a184e209040e548e384121bda014c181013600a449c415582aa064a46ec5d905f11cfe14786b38382072a33ac31f064a148a014c9a101e1004e01e802900261cfa08dc28900b1035606a811b011d016602c8675081a0a1435948918b86017a359c8dd11c6158c0208a1915b2117c01a889116c20d3419786b307ee2d4c4d687f496a706a4057810c9433157450c860e91bb174c46e860f0ed6247c35fcc3f102119d602c86750d7e2c3e142884092270d4c44848e3850a210a35fc91315b2010435f8285006a210c2b385110a9e2d84408832f11c5244e142891310212b6614288348d670a1441e467580b2103614287d6838708ac5bf4059838602dc020862f081e0bcc12486b30cea221456281d100b209ec13f8c65019a2fec2a4821f05de017c0178cdd08192b16179862f00822214450835308be00d44488a3791be235c307876b123e30fc41349d7946e1dd2206c5cf19360e7c206860c8ceb0d54179862f008222141a78249138a074402c827f019a2fec2a485450b4e152c33a8634938b157468949ad89362d1c49c497b93ae2aec2a949558e4a002c2c98906924b261c3d948858492115456f8b0f0492115456f8a2d00b2029c19546b383861afc442852d00821acc49c892108be00d45bd800b11220d4c06989c50f3124864da881a9123159c4bd48858aae183c3b5899719711d5e31387810e7225f235fc54d0b1e1d5a17ac5590c1e1dac4cb88908387092405b81c30fda074413f80b90d7e1fbc2b182f50fd21f544da877b0e261e245418ac50c691afe12481d104fe) (ReplayFast.packedGroup 6 0x27da355c55d0c2a23bc644469f90ae0abc41f4215842a09ea320c0c11a190e861d08640845b062c11689b28cff0fe420d464180122be22edcce70eb90d76673874e85672f842e642b18f8606341ae429b8b821942016c3cb0d0500664558b828007030434f400192060a6c000885d05620acc144801880030a245308001005a0ac41598002805b2ef4000c28900020a6c2ed802d10b61f2c44788b705620acc16983a30c261dd43b5890d123e03fc594882885a7186430d8b08805b0004156802d0053194c3028ab50512186430d840f05e6038c13e8c490c2602e43b58029123e18a431384850b06190416983e907da200c2318b7c85a7194c32782d30a12140c55b81b90dea118c2b3878a8c83135432089cd140500b63298605156a0a24268864f0b8200b405c802901b3194c268864f0b8a170401680d907e6035c30c861b0722200c16985dd890a253a010c5a50ca61344010864f0bba1fda2edc29b0bb6216c15788428bb70a2400086190c360a6c15685db05620acc1578a7d106e20c43cf83a30c261dd43b5890d123e03fc64f45e18c32186c53e865309a2008432787f50bbb170401480b90059176e3298289105a169430987690ed61c4c48f89390fee008442a8acd096a1e9418f40218ca61344327831f0b820084016431f87d212ac169c64f0a12171445a420b916a12ac48e402d89a2180c1698c8e80030a6c48182890002217415882b30033184c481889311761f3c3ba876b121a247c07f862909322ca44154001855a2c0410582b105660004001c7030eea1dac486891f01fe18a42478499115e221c3e18b2910490006000818b0bc20a2453088b70f96223c33886130ed6247c07f86270dfe20a2000c2891366178414480010c261da43b58713123e33e4314849914c203fc45b8b068003178414484d10ca2169c38187750ed619ec48f80ff0c52189c24c801700020f1c02483890d5500063b986f30ed6247c3ba867b085e096c1448b53045a30c42ed85dd0cf20c840008003063e19fc00c835f00592d4e07f8b07911e27dc41447038512184a2f0c249156a0a2420780e30ca62f3c4ee864d0c96300425a85bd0c261da43ba876b0e26243448f8cf9127218a431384850b061a0c2f0830102ea1eb42318703160e201a381c17507e6092455a8289160e014c660804301f51a0e1e48b8f115517861f98653044617dc030840f0bc206b43fd8b528bc31eb42b3846284172c0412d829b0f46213c1058857031a0a2434182030bc2057c3818bb88d07063414489b28bc3123c0c682891206284c5a686df0e5a32fc5e1420b96020ab414d8683192e082c1018249156a326c2f0885a960f2c1c68645e18512156430b87710dfa178264dc2890ca62f3c4ee864d0c96300402983f310aa12d42e085bd19560bdc42c885113661fdc1a2804302ea03ec426468396020a2414d82ad02b6057c686885504921a0c13e4c978536213c3d18b0104920ab44818ab504b6284c0308bcf192e216a2f0c58f0bc10a0e32684b509aa343402f80b90505325e424884f0f460924618855319352f3e329864d0c9613545e74b0185122c0464b82af168a20fa64bcb01177b0a2414d8b4510ad2c061448c970c261da43ba876b0e26243448f8cf9177a0ac415982af01fe18a458088370932327e4088b2985122f144fb8b2912d12ef664b82890c261da4389829b055a20b442a8bbd159a12d4329864c992f0a2415689dd0ca62ef41578c7d94c2210a618c2890eea1dac486891f01fe161c590896915ce2ca25dec29b10b620b415b82b90512184c3b5891f1092213c3d1881301fe161c590822b12d2062c4f040fb939a03ea14dc29b055a0a2436d89af915e26260c68af70e0726bc39746db920622ec1e483cb05120bdc455861d07120e1c1c2804f009a01241e683c713ba194c355c8b7162a178e11585970bc626bc3ac42f79a162e3a14ec95313110a6e4818bbd1056092c15689030d5606045de86db18b20a7407182f7053610bc0b4870313b21fd2381c6db18b22d9c392429b83020634481824b0db6316414d88250e06208a17bcbbd0d560bdc0c6818b02f60ab448182b70c261da43b58713123e03fc46e842f159a33e463e48dd831a05ec309876b123e03fc48188dd15792ef635582f717552e0e44187bf12d12dae24c8af48e07134461846db8c3a20aa10cc61d0c96086414d46ab85121b6a2bfc7030d5508562bf821496c312645a64af58b3e18b236dcbab0db5295e329864a9247221c449888314ae223a36dc28d16c20a2436d820313651b6e144802902b6126c4818af50db6248c18046db8936026c16686db169a1a8400b80f700ca1a2a57ac28901360ae457a4b5381fe2fd45a9896896c331645a74af593c2184c3ba876b0cf6242c48f801701ee2bd407f806511d62c845734abd9056209441488230c3a295e32989dc91bb2c8446e49038512184c3ba890d14ae240c14486130ed21e2457582b50f4621244a7848b09322af415f82890c261dac48f8bc513ee2daa55ec903056a204a481c2890c261dd4486890314af0bec0bd82f900d21da43c4876b123e253c313863509161264102856b136a2c52481cbcb0512184c15e82bf0ed6247c481818b129e122c24c8bf51629240e31c8c590512184c3b4878915d60af415f82ad0eea19ec4868a570602))) (q (ReplayFast.packedGroup 6 0x1bd4415424f88f2137a113c4671725087602f89a51835086604d8bfe803718e400d420b87e227ea0f6c55d0ce50536477897c823f0cbc2a5837c822f112c1b7835081cb000448b401b8512006a06dc653126500a632983ed09a2330a010c5bd0741006e00d8029004103665da8ae48053000408f82a7000200a421786130ed21dd43b586d10e26243433d890b123e33e417d82f901fe05ec0c580d90c52126401680db102e039415888eb03fe0a3c1498247048a199a072c09d0676264206dc42f005a062c0bd80ff19f22f1411289f7162e0c840728a8281b3212442786f5102500a60148bab0087298441440298dbe00a45d5882480530c7c329802905d60a744dd84d10c8e0fcc1d188ff139a22742b185f31196160c3ab40298ca60924071804300522f8452b864d04fa16f426a80dd011a31ba021c653063e03644ee4021800200843fa87fb0f2e20043098cfd03da1dd43b5817b0fee243448f878b18b1008636f80011206008421786130ed21dd43b58713121a247c67c82fb05f203fc0bd818b02990086153811701b6008402141178dbe20fc0f688568043194c01040db8002036c0f685e281b7204c35f885a80431344000802101b6186c30c8643022e1e8453e856d0416160c0ba8147924e189a08bc0010c2607b43ba85a5121a281410540db8042134417980db17aa07b42de85c50f420bb445a816b0416101c53e40438f7e22ac41e8117049d00864ee85e103da008200dc01b0dbe010c57d80010c261dd448682fb031605ec17c842f0ed21c4c67c876b123e2af410c8653028d08663b5891f01fe0acc46e85871642089c58a4147863e00043098775121a0be417d817b085e1da43898cf90ed6247c4858147053a26ec25a86471a1a0bdc34180e506421bd44c883a306c1051e21780e3005210bc18f82490506014c10c40438dbe2bec0008043023f1fec3cb88010c261dd43b5890d123e0bec17c817b156d010e021865300020acc35f89ca808700040a38c33043a0b8c17482eb05661afc18f89bb116a047c021861b0c3221ea18fc2491899047e268864905c60ba41758249137622d4021831f0742101c571811f06590c7e124857b0c1a102439240438726010a159c68113c508764ee861909a2193c12482b30492087413d4147828e0c7c14ec249189a0ba44dd88b5123a1214251885d0c8618a43c0829d11fd0c7e2688c32828f092455a8c01028e193c18f864d0b7a036466041479802092455a84d109aa051c014864b179e16f40d680431981086612489e3153a09f20a3c2490431010e2558043028d0e8e2b388fe8037006c21780011206184c3b487750ed61c4c486891f19f20bec17c80ff02f6062c0c6814d829a20c441b86f510210536217871319f21b140608a47159a09c41e484c904021de200dc14d0036000449481ed107e194c63e42b180021dd43b5890d123e0be457987a4822f08fc00086130ed21dd43b586c50da22434485826d04d60b0417d82f90176039410089ad0d4e0a4408b8a4d08da106a0a6c01b000224a40a6883f110e22bc158414d8036053430d86190746190c32281ed0f421fd453e89d50c4e160c63e856d84160fa44cf85f28747053430c861b074620f43d087f514fa134418f8c7c874707b400d414d80360a3400082f3074607b441e88310f3e20dc3d087f509a2192410f82ed116a05340b786130eea1dac486891f05f218a43d2848510862c1463a85bd04160d444878a7c880f101c62941ed847e000430987690eea1dac36286d1121a247c160826d04d60a4414782f901fe189c05d8201038215b40f981ec874700044ee88ab110620f4158c613047e1da43b586c50da2247c13680ff0c4e18a41d786ac8037000400d861d0b4a24a442a88490f46213c3fb83a310ae184c26887750ed6243448f82fb05f203fc0ba817b15ce216c329820a8037006c06dc00105e6215442487a3109e184c36f87750ed6215c486891f05f60be40ba817b0f4a216c3298bd501b6277410f816b121229fa06dc4d10c921fdc2de820b10963324428401b8db6006c06d8001056226bc36f88870c261dd43b5890d123e0bec17c817b15311b7e000892881b7194c00080db0bc7210c35f881081b7194c00086130eea1dac486891f05f60be407f817b0316280a00dc2e505ce000400d87a1134a036c491883e81b720f43fa87a1116a134432480db0b4e210c408822b0b2e178c17c83d70dbe313c284401b8002184c3b487750ed61b14486891f00360bec17c817b0eee2af63fd8801156f1bd43f947778002184c3ba890d05f20bec0c6817b0ed21b1400d876b123e1ddc4d7888715331bd4412477780021dd448682f905f605ec3b486c500361dac48f87771156220c37a88228eef1dac48f80ff00021dd448682f905f6062c0bd8175049613443bb885d140723744148b2119c2161c58a48dd81fe08ac5b58bc5044a2cb242ec6490b7a0e84105c4ab1615036e45a891d0946082c2de80da8db7217400087f5100e1e5c400861319fa1dd43b5817b03160634543890d123e277432982f90db6203411388dc90bb217454c4923831a245a42ec001120626c417d82f902f6062c0c686130ed21dac362891f00361b6c40b8abd103a1e9659080ff15cd1b6e48182250456248c5b580ff178a2cac36d8b288f170be437acb6b01fe) (q (ReplayFast.packedGroup 6 0x9240038c4d18a1001e12484a5095a008409c813f00121864003842100ad04fe09c854f0e4d04e62a5818f00120e8430083290ab226541694057816a10a40e08139095a12942548cb504922dd46268057064e00244bb8c490c32035c02f860d06a6021433a813e804312144ad4007838204e42548cb5049202d406a8977000e035c0428020827f19842bd8648804312942548020800f0bac12480b5000e10144dd842b085204fc0f980d712ee04e44f141f3816a278c12484a9016a04e44bb80cd08c904fe05a8405085612b4252800904921864306857b095210a40038cb500ee113c26d86490cc20fc40e0813f01f5070605a89e28043194432684ad0042198202bc05701aa0c9a0dfcc990c25063e30c8b8880ef02d465a824913c6312418f81350276337c45a8c51084e10ac3b0897701aa035c0df846500f601dc1ba833d03c209dc0e8808501ca04a466880088253186c24140e58cc215f2042c4db08f60e7c63740838492050c510827d04fe31344dd81d703b20202021c405080604a201fc6110ed21dd43da876a804b184447a87690eea1b44486828f029e0be40ff81f311d5005e0d9819f00210036021846b001a20440428653053a210c200844d0456259c65487f4801b010c00680171046184c3b5891f0eea24343b487130182063c1918653105208b467085870c4e18a42ca83991629005e006804308d60a4c329829c801b11ac200804305e600343cd8817103a005c33088250ba6063430989b30eea1dac3b9890d0cf6247c3988b0d0bc20ab4157822f0172204c444861d096a1114225844f0105005e2008653089a20a43098775121a0c8c670801712ce1fca00bc6130ed6247c2c3822d103a205c3cd818117d226cc1d18b14801b11ac02182f3007e198401f86130eea1dac486891f001a2c3444682fb016a05d42e6863910ad003601f82ad001a0634543835d0d3d003615782ad0c261dac48f8bc50eea243419182b30cf6190c2e9803f080218bc07189b3002e088c180861d049618340288025089e07042ae8083001a253421e82a30ca216042e281ee810710ec14d8350801b0abc30987750cf6005c180890d05661dcc39887690e82100422584b50c76135c26c800d173a020c57b840681071fec05a80a106390036157801706021874200824b0c1a143c3e2800d0b4a158c2e3854719da0e840e7876501c9003629b8269038e03d4078800d0f5e020c3a741c1913e21d444b840680a30f3402885b6804b184c3b5891f004900fe329844d0802134422280b90c261dac48f8967007e060461f880c807f184c3ba890d06460acc3b5891f0d8219ec3b486c50c86005c5cf80f501e2223c45b8b1d001a024c343867117d22d743328b290dfe09bc0e0803f03f1010e02183211022021641f89231362184c5e182250452063441b879f10621dac3b9891f0e6215b4042882c8adb0ab441b879f0c5e0a34509815f125a1fd415385da8643010c2b6818f8c261dac48f8775121a0a4c190879b102e2074412818f16190c8630987750cf62434149879b103a208c41280c1031a1782149c6130eea2434191876b123e1da438982b30c860c84149432385721642190c6130ee61cc43ba867b0ed21c4c0c68af7002e101c190832311c2220a149c8870f86232406082928c87062c5fe456d808615b432186130eea243433982af0c8a199c0c688568ce72c3435f88d28ccf0ab4322818d150e0d76153835c8c8b184c3b5891f0eea19ec5cf801713c2223c45b8caf11a515b6021856c804b1004012861d049618342cd862d090a31aa2b6c46b0ada190e412881d102e1e6c30987730e621dac48f8775121a2c345e182ad055e08bc40988890c3a20622b6c6130ed6247c2b68175031a2a1c2e68857016a18e6153874f023a166c34781448adb184c3ba890d0cf6005c17d82ad055e15b418045a591a2222c45984068adb187432585bd0b8210041258c6e8603215c424884f080d0a4e2b683c9079610e2021c46b052618e4021829d86020a742368842853b062c0bd81810b9a190c30987690eea1dac389890d123e0acc598829c86030c045cf88428603184c3b487750ed61c4c486891f05660c0417d822b04520ae43e5888f116e1694466464388da216a31cc5d317561e6c40e88111046030430987690eea1b14486867b0bc205d40c087f30952178c409823f055e21e22f1c0b5054e29ec39245e181ea278417d8065056e0ae447545cd847e0abc33e45a5818215b633886290c4e1bfc1ccc3fd08d210d2159c2b7044a0be214ecbc5053a167c313429d900e2c4c06083fd073210d2149c2f301c615b422684d108021114012829312ce169414e8ccb0c322774324890902de087c02f429d889a134420084450566140c0b1829c8b4b134430e824b13ba192430682e50af614ec2e6456d889a13442008445004a0a4c5998ccb0566036c281816306a20fcc6718718810b2bcc042446d8c261dac48f8c3e88d700045d58820880f06344f0861304521dd43b5890d123e08bc58643eb92ba1c921d1c7ab08d50dbe1288ac08567113456842b183a2335a14ec07d0371063e5e1818f045d085e172821683cf07ac0f38c1c852711345ad4283847e21e2072c3eb00bd006e30a891b10f10006144801b1206224c45d87cf0002184c07287750ed605ec486891f05f2) (ReplayFast.packedGroup 6 0x1dac15688b311161f2416a82dd133a21644ef8061047e0b0459d877f0d1209b44e188d70606147c10083e2822f0a1c30a876b12161da436282ad11161f24386841b083e232c1fa85fd07f20ce419a826d04d6228405c81c506ea236416f899d13322de4019863f022e07821bac76b123e1da43c48ac30c6a0c842c788e28623190c04d849b00722104143806706221f242a588df0aba08e4450837511a219645ec831b043e22f21bacac90c2614844c2431191e624e2033c7c906ea019c1888a8d101618ec46189990346234424886390fda209c11c88d70b2600e4420828711be2ab2033c6390fda18ec461837502ea00e442087c90b02277c45e880b11a2026c2488827050e184c3ba876b0ee619ec485891f0e62107c19d832300cd160618a863906ea209c39387df00b601543f68039108206ec32c88df050e120e2cd88f486eb18ec1ba4395850e23d21bac8c306260dd424d823911ae237c413877d06450dd640587df0e4d0c0e46b88df0b1e322a169c33b0cd10836143861283df08340f7408d86360c5c16c899880831c3c1ba40398b221e044a9860f0f0a1cc4387877b0f12152c01c88cb00821f2439388df168208e416987ed060602340568b430432230a181c0391196010456988d906060ab44ed863511a2169c5ec430380822b4c46c803911960c4c18c82a90cb2202c43088d0811b1f2402082d30fda08e4413859b0072232c181805500b6268c0468c15101606ec10c8bd91202230c2df87650b450c0e01c88cb00821f2445e89df11a2202c5ce8c4b043212d425e83d71186236420282db0caa19342fb87650b0d0b4e06680a7006a268c0cf81048117166c413403981161fb416988c3008222cc44587c90f8e00e44f18c15054a202c42c882709360c0c15689c900c218a452789730ef617f43688165067610f201ccb430122022c16988c3008209243e482570e4e0dbc06b8a31055a0b6416d89c905ae26640ed81d909060c6c01c88d10cb2237c113c49b12b500e646c840902561fb446184e10922060c4b684b5044e0bf4636836d010200e402383c302660e5435785d112a617c453988d6890722c40db807d11a2039463088de86070dbc39342d385a611344688041196a202c24b808b0fda060c227835112c612d4636872685a716042008041196a09243e489e30852109c1dc804705a6035c19342d384fa257c4e48303060a0d441b3836b0101022e124808b118611440598ade8117022c22a88d108ae010424188d90f92092451189c9055a034c659880b091e0d44536877b0f021e2438789f308360244335408b84922b7c0538726808321bc04588c300021fb4169804111a209243e48c4919b623a401787270b4b029c54a408b81160b4e169886f0512146e2d2861285a7236402088d110de1fb4169804a80b3000402c42d388b62522020c86f1116138428d862f0082004446187ed0512184c04282d310162c9442c4581815a1c9a28dc8d910de146c3f6800111860214003880a8a3719144378249092e336c017808b104e1c9c461859b019a2dec31687d1143a1e041eb81db170e29bc1978b410b020df2045c0070e4e257420282ab13b22f4c045851b0edd191640580af0bc21c9a321c6390fd918ee4ae87268c73261c39345e1819a09440d28cda8bb7053c3ba45d9850a184a0a7c2af047e0a1448686cb0dae22a417d826b051e053c100806917c61aca2e6c291127a189a2d2c76b123e16464da88268b0f186c30c8c7e8b03115c1a9457d8b2e23d22bdc62915da1dea2b6c58f0ab6148a1b9c2870aae0d141b94517974a14aa26cc03501a626045f544d7978a2dac07f86f882db11f40b643bd877a0d02256c56319aa2f8224fc409019e111a241c2db018911ee24b8322887f0c6c18a81b105a110f6148828f0222044c3e043ff87fe0ff45af8c1d157d10ee137826b02b6031a203c0ad16e9081e670849f030a0ae410341858b0e2fa424f896915ce061207cc0f901122d8a201c1bf104d0e8e11586170eda179a1d0c49b0c4a1e1404d8677083d0e662e08c5c86ef10ec1a743758e5e252a1b9c0c10e26291c5c58cd908710d7615387f88647165c31543218b121892077c49b13d6026c24d841f03062d3439684eb065e086443583d70ed61a84309860f050e152c1ad882f10c609240778c410a9e21ba077c0b901de009c1c1843f06f90c06581880485f30fc42fa42d3856a0a72163c61f0c190b160568724853b1da43ba876b0f12243448f86370c6a0be431385d916710a6e2008c26852712f421c422f849231045f0816f03a2159445c854714f22242116c2a9016a052a0acc2c702b20a4210bc5a90a2d081e5f482f905f605e457341498ab205220f9c27b14f226ea0e0c5590c2105f6162828f040e18d209fcc7910d504de1c9839f0b4504a60568748823b032c053810481cb125c4ad40e18ac62802042c497112a1c0a041c61d16ce047410b4077936a2052039c5631329015e0708108808720fc142886c800f02d41248007189a010c628842a808702d41248259189a001c65a8043067a0c9c624807718a203542138cbd00be113c22e837708b20dcc02b81d103ae0214040813712ee04a413b800919a2039202bc27f03c205a40394043816a092412c82a7000e197419f8393076601dc0414021828a052c0be8042800f))))) (q (q (q (ReplayFast.packedGroup 6 0x17a39ec34515061cf44be474f8fbe002a107c7130e822cd20b1c317041e058c03d805e8e4f261c005408d92ba002a00fc01f0119045e00f811681b3007c06c4017803e005a14dc01f05351c6600f8cde845f007c11741f3803e07ca21fc01f087d087600f821c81f7007c07d4711803e31aa386c01f18a1199e00f86668e07007c3b04645803e19120cfc01f033d18ee00f863a8deb007c67645cb803e172a36fc01f1331188e00f86228db7007c3bf46d7803e309a2e0c01f0b811b2e00f8a5c8b77007c2dd41d3803e074a35fc01f13991aee00f8af8864f007c193432d803e0cb21cdc01f07351ade00f89a6873b007c1ce432b803e0caa1c8c01f07211ace00f89c88d5f007c4cf46a7803e26ea350c01f13491a7e00f899c846b007c11a452d803e282a168c01f05a1017e00f805e863b125c56140bf8982054c2734065889e110a00ac2890c26007c00a873300021d6c296874f010a1e6405a85dd0ec1005600f876b123e1dd433d890d00021d6c36e8015063a253c3138485075e1d840488b030f3206046558be901e203dc17d8203017e0194594818511d5156e2b383f1178d122e29381d1091514b600f832b089a177461343cf8b8a0b743274399891e156c19a858f17620f3a0bbc52d02ed036e29680da842714b410940278732009a039c073004d04e609c8026895b12b4013422f845e009a070c0e1004d063e0c78026880714b4201438b8716009a158c2b1004d1a5657080268d0f2824013468193fe009a33fc881004d19f62968a188cef3104013467397c2009a333ccf3004d191654880268c8733a4013463b99ba009a31cca93004d17ee5f880268bd32f6c01345d191da009a2a4c549004d172e4c780268b8f279c01345c397ee009a2e0cc55004d16ee4fc80268b232b3c013429f853e009a2c3cb3d004d16065ee80268ad32f4401341d383a6009a2b2caa1004d158e2e380268ac32b2c01345478b96009a2a2ca9f004d150e4db8026839f073c013453f8a7e009a1a6c34d004d15062e180268a7b16ec013453b8a76009a0e8c1d1004d149e2b180268a37159401345198ac2009a0eac52d03a914562a380268973150c013448b8a8a009a210c541004d104629688de87f3170401343e38a7a009a1c9c519004d0d4e296835286eb14b42e843518a5a15a2192c52d06a10c7e4728026840f122c33f401f803e081c142831f0c25007e3d4801f063f1dac48f86270b361e72188c58f14dd007e00f860e847b25fc61740238ed6242c4cb84190bf2149a00fc023003e152c0f0823904790c0e3b5891f14d90b061438b44852b163c2ef424f816601c211ec5590f99081e18f87a08403157c30741e7857224620bbc21f0ba1048621084230219045e18b831b047a0b4206dc3f100aa159c2fa8c0b0415036611c865515a628540cf8c9119b501c62008451084d00e61c9812100e1009e013886f00722c3c28d40bd8ed6247c3ba890d040d02ee49d8d14813b09344c5408b89121892033c0bd02ee03c2014c2871691009e51b808b11a2009c3f68067104e0aa440587c90176236406c802908b6230c11c849b114219640da8319013a1f2438840298f92019c15480270fda022c4688659036a00a426a8235063226741f989350f59036632c81b508be274401484d5046a0c644ce86470ece2aac02340bb811623440338827054a216401c8841058626d43bd87810f12254c11c8635185e169c450856717b1028624d8c66813b152c633408b80ce0aa440580270fda209c15288590072210453687850e621dec3c486d1092e174c11f88b311161f243e3895b0a96022c46c82c3182e0a3c31b817d0c6a07ac25c85b507b61d4c27581870ce1022e11c87110caa24c450a831900be05d434a89ee804f019c154880b007221041438a59004e2342014c6590a160fcc4ce85e90631009e01c8841050e174c03382a510b2209c3e4802701262364014808a81270b0c35d877b136900a6014894701b5022e48988a0804f019c413859b0cb200e44208287054a216411f82a910160d4c46580c118b6230c045802711422a9c3b487750d8a19ec43c80f1055a05d45e6402788b20fb431387870f0219ec4a980f30c2a009c2a583808117232c2cd8c5b11860a1c11f88b30f921f1c048808b1142024c04cc4851585024e1f684590cb225e43db84270a0622f40d18bdf049d022e04c80930b36157455387690ed61b444cb891f0c561274246812d064a0a540f3852280cf019c31d88c280cf00e44208643050e0c44405806711be08e464188d101162b22033c6430072210414380670c2a1dac4858997014202742098411011623ea04ec48b09320a1c30a876b12161da436282ad1166222c3e380d90d1209b428a85130176241419d809d0839036614386150ed21b143c4876b1216123c2458117055a222c3e38241048608fc06c88590d6e0b5446c86350412072a08bc287055a222c3e3827104d602f405d80c1048208fc06c88590e420b54263863711b1028601c88410c860a1c30a876b132e1da436283111016019c156811701222a6c100827104d602e4060823f0bf6232c42c859b01421c92100c2870c2a1dac4858419022e027448f87690f120ab444587c70402236456186350642163c28f82090b6a1a245ae874a84030cd419c82870c2a1dc437e87690d8a) (q (ReplayFast.packedGroup 6 0x225c1f6804d0a7a17d435f84d5009d01361bb83ed08b200641b585f50d7e08cc267804d19020e0a1b5c37707da116400c8541009a0e0c640847308f21b5a026c459003200cc1b5805f009a059c3da84a70a190dde1f68459003219d41bc8381067a07742a0853d00be133c3da41dd8bea077428a40eb87da1164265834d0b0e32041bc4031803200c4268804f91762bac3c6891f136a2072018c04f116e00641e583c9115600c422d845906ee1f8c0758896806322ac0188551112d0e163888072809306d40834031809e22dc00c83ed006221943e3861100921da445d874109aa0d8c35f854486c7144434a4031809e22dc00c83cd07920d8c28885350e8e1d14380878f15d622ec26a8235070a1f8c05981b5021a0c64018869e870b0f2c1e48439017203041c24363809e22dc00c851906c61f8c1c387690c2a0a1c3d18836870f0f2c1e487130f1210e457580b9018222ec1c2cb11106d0d8e1f680b3036a041c2868171094208d44a1404f879a0f1c2c789c10bbd01362398479084901265758abb0c21006600c8049112e153c28886950e821da461740498032153c28886950e8a1e3c57588bb103e0d8c3b083ed0a06004425087b50b7a193c3578bc88033207c1b18761003214641f685030022121425087b5128614f435785ed0c9e160c45d8b8115d5006644b8363103e1d841c48387070a013c02680490dde0064603881f06c61d8424284a10f6a2ccc45d8a1715d51d861f484a70a051bbe1b1855d0aa330bc1e583c9078e1da43b987130de610cc1af83f510310d8e40f83cb0792113422d845911561f8c44b834f01d703ac61787690e261e2421c8aeb018222ec158883681d715741e583c9078e1d842a886ef0ed21d1c1b18aa70e0203aa40cc32f1031207e45b87298b1e15643944819885202b436e47558eaa165c40e480b869a0192404c50700fa140a3f6c4d116651fae14487e28f8f0a1414487c68f9b14442a785228ec30f2c1e487608f930fb42fb46f1914e0f241e3855d066a0d7c378860e8f8f20dc4a487e28f8b103c02c47c3849a1b723e0c45d08b21f8c3c5c28913111ca658c881f0eb1129602f82350a8217d201cc4a5007103ee02980fa8cc3159c394465b88ae1e2a1e7c655079d005e02a801689c3138432d465f89c2197a230c4e108c1119e2708466837713840dd41bd89c206f2258c4e1096112be27084ae88cb1384232450b89c2198226ec4e109b9136e27084da8023142c00845058a0a0042284c5090021141e28380108a07140c008450d8a1a00420d9c1b3002106de0db8010833b067400841a1834200420d1c1a30021132e26580108947128c00844fd89fa0042250c4a1002106d60da801089e313c4008444d889a0042280c5010021115622a801088a7114c008445f88be004227dc4fb002113de27b801089ff13fc00843f387e60042279c4f300210fbe1f7801087db0fb400844ef89de0042276c4ed0021134e269801089eb13d400844d589aa0042267c4cf00211336266801089a3134400843e987d20042253c4a7002112ae25580108ca7194c00844a9895200420d4c1a9002106b60d680108cb3196400844f989f2004222dc45b0021195e32b8010835f06bc008445988b20042087c613021e2c7a3dac0090db91eb607088368efb123c58f45518a22154434a47618e261d0421985f90d291c6e38d8a8b0e391d0e1e583c90c1e2a2c219418d831a2bda394c23914e11a561e483cd0a690db6161869486cf0db41b38428836319540d8426b8ec20c7a0f1c6d10d8a08fc135828f038a078c11046cf819a2762335c251198d004641280110fd619ac5e5886c8cdf186c30645bb8caa16ea335cc3510121b3c460849b104a00443f5866b0b3618b43c0873912a62e1c48383350cdd1b3e412859b176e189c3c0873912a61c3433580110fd6241c394832f085612143678a6e8e53241c33580110fd614ac367c55d0cdf227c30987a3050e20fa335c82511a6190e2cb88390c4d138e1548a3a802320942cd801080871c3421340118c4e004402184e30ef9158611f86a889c7152c2a7855d0ab2227c46980350caa08e40f08643039e1a7c498805e808719ac0218b4883631b6c18a81b10d3d10fe152843e802300442b088090552138a2b0c8250ac21ea444f45618cde00d4367812b0cd620fc008851b0e5202cc386845d0e86109c086825910ee0c140cf830d054a07c44f685608e532324460849b07ee256c5598b5101221d0c12c82a510ae08fc28e893e8d9f1b3c314878112a61ca43d687b50f6f00d422b834d0f1634544c947b5985e227a3d7c45110cd1eb63678a8e8e53209436787290c511b3e242849b049e2302335c2490cd61b3c13f466b904a06640e842798492268c335819f0d6609e408247ab849219da3d4c8f1185d1e96158863b006a0d3a3d1c1d114f21acc25643b587720ed41c147a187f2192a3cec3b70b451e2e1a6849e8eff114456f477987f219223bbc22b13ae183a138c0c105120aec30987690d8a291c43e82710686169c0e285330edf149c28a4543889e150a092c12505e11106220810a887b059421e47678d6624da26cc19f0215084626c832517d501fe1fc85270c9619242f7807f02e61a8410886a705d91d86256802f0d651d5e359831881b30b6c06c430986122fbc36f475381a2) (ReplayFast.packedGroup 6 0x21141878873050a20ac5248c1101661c3444987cf006a25c422e80cb127610a40868485065e05d409d8017101e06f425084fb09fa1b2c05e822311b606fc2938942861f3044059870d0552203c21f88a5006a02cc3868c110552203c21f88a508ba10a4524893b077225c4065810d0dbe06d40cf830f0962039450881370a96236c4f685ee887f0d542ae8b7501ca116a13cc285136222a206ac0a7019a09e2052c0cd014a069406a805e882f157c1884299835a017a0f7c55705310136229804c839706a408641b18b0623d2043c41703de208404388690dca2eaa063c7790ad2136a043c8211756208420b81ef0dd61f9c293823904d610fc41d8853010e231c1fc81b10aca0edc2d185770af22ccc2b186390a8e1a7c18285bb005e1704220834e810f08fc2cd85d3058626d42e6877b0d8a1b443c4817d02ca0a3c4b58b2f02b207ac2d385b50bea1d3434c86b9039609cc04380c70f5212f433146eb850e20ec3d187a911351b9614482850fce012c41d88c70dbb0924356867701a61e92365c59b12c91abe0d184d3002101361f684d1005a0f3c026801081b708ec06d46ad849226fa34ac56713dd1a2e2b3823912850a6625a84d103122da20f7c54f1976208202ec24b062a0c5c36f805d02c2187c0f78298817b0a1405e4683854a0b5433746798aa6164c651446b851211aa338c2df0d3e1b7c0db831a803f1acc0db801e8cdf0c5418b81a30dbd19b62a083f905dd198e1f6889a8a4b0ffc2ec44458a4a143c222463f834606dc02f40bd817a1c7a31ec289124517a664987e687030fb41c045db87e600422c3c3f309fe1d5a012c23f0c220abc3ba890d11520bec03480248b0b23cc53645518ace1f222a2c4d10c99135e2fb863d0be1133e26a8647094b1afc2fa448188fa137223fc659036e068c25240eb8dd61d42032c401069a019428c80ea88ef0aa43ef44458492183221ec4b5032b1004405407180e224ec02b406380c6065200cc0190879053e00c814e817b006405e43ff8032176a1f3c01907fd0f6600c84d6879b00643314025803200920c2c019030900fe00c803e8797006437f41c9803207220abc01902ad055600c815487930064475415d803205721e3c01918d1028e00c80a2832300640c841938032064a1cbc01918390e3600c86ac871700641ec4195803206521c4c01912d10e1e00c86fa86f300642c2437780320e321b5c0190cd90da600c86e486cf0064338436380321a2a14fc0190cf10a5600c86f8845f0064497418d92f620a209cc6050ecd046e23f84810c19043e3ea8001102901fe2a7804f891e256a00cc139003101360d1805e80631b2c35981cd16c900b61f781b7002100660268019114e0f2c1e68031112e1ca445b802d0a320d0461583b30bf617dc45d86330f221cc44a2877d069a114c0ef8992805b00c444b804d0032229c28c804f07ce0fb41f8877d0e561c4c3c4802d15d60d342c388bb00e60a7c2d186010d3e01fa027c031112e14640268019114e0f2c02786830e2e1e3c57588bb0a8a075c35f838b0c0215a2027c031112e1464026834d0ba202c41be87e3009e077414383f9045e20da058c34d08a60de2027c019114e123c087404d809e013440f404f8062225c00c88a7091e1df4087872b0e261e240168aeb1176013c432878b050a1f8c41b80c501a6115c31f844505fa0caa027c019114e1df4395878915d622ec32a881e809b006445386530cb222ec432811b1a0a2baa018c6f100330f241e38019112e157430780310ee60cbc5d14019809a182400c80b111560a540c68741009e0e4c36e8c8106c61f8c3c5838710c9063600c804d0c12181c1e583c70e560634272436380320f2c1e4845d015224ec2428477163e25dc1cb872a852b006405888ab009a18243038601031a1bd458f84290e561f0422e8865070e1f8a058c04d0c12181c300844f01621bd421440b1809a1ca445b80b10273153c4a8804e8163113c0588710809b013440f40b1869a161c23a8c80809b013400c83cb079a02c42ae854f112e0cf43e1870d031a2c7c39587890c6622ec3378138831b00642428497100202d427184270f822192058c04d065e00641e583cd07920f1c30787690ee61d043c486f30e62013c319835f09ca22ec44b8485092e0fe428c85e9100216441b480b51156109c1fa8742809b1ca445b804d112e1574018404d831a1f8c026845d016222ec00c8b1f0e561d0402785190bd200d41c180b30e1a0d9a0c6c729116e06342a78030831b02c445d83cb079214641fc859111560a543b487730e261cc40c68438852b184c14387ac831b00641e58b9d100203040038836816300641e583cd0c661e443c7873112a602c43f18b9d0c260634400828710ca32d441b40b18032013458f404f8a9e0d8a026c019090a125c0588800806300641e583c9078e183c3b487730e261cc42728485092e200405a842b07ea100421988aa80330f2c1e683c7003200c432b8659117622dc2ac87548063006401888bb0ca622dc2ac8865009a1f1c3088019006222ec32988b70ee21bf41e683c70b1e15642ef404d803200c445d8653116e21941e683c708b611643f188970512157c30887710dfa0a52018c86515d61e3c4a9803108b61fac309403195d61e3c4a987c70c25006600c80310a9615642ae854f116e))) (q (ReplayFast.packedGroup 6 0xfbc008416d8a12141c1f68462828b1164022c3ed0a19008625481af045a011425481af016a051432c842b080a05b401083e90a11054e3f981530fa6064e1438baa82a703ac0a9828512421fe40c98805036a099c13187fe84cf117c55742638fe630bc2cd83350aba2b1a0c9c1b508b602cc3868587080e1e620a9c6130ed6247c3b487890da21b1407187fb01d618a431383af02a61fe40da86a5101a19640c982c3047e27a44b584c30719064e3fc87f706ba045a0a9c6130eea24343b487890f2e1fec15d829d0ffa33f431a85b302a601a40c9425d85760a72078c3ed0bd903ae2b184bd01d60fdc078825d04c627c438a87130ed2183c485848f0b3a1a22078c4bd01d603c417b4191850e1902075c0eb0ac60b0c15d826703220a1c060820d01e21da4389829284cf0d7413387f7100a092c51e4267998a0e2c42941918fce1f6459887d281e312f430987690f1218cc2b1871304ce10bc68487730e621dac48f86c501e20d6403584930912064421886890a6215bc1a486e905290646137853306921b9c1b4856b0c4d03ae24b80eb0c261da43c484bd0c66158c16584bd01d6184c3b487131a0e0b243b9873100d60a7c38284e7030613942178d090ed603c415d835914ea06441f283a915850d6625e871304ce1d0436282c905960074219852f0a6616ea075c2870ac6098c12e80f105920b2c15d84bd092e0d64395872d0e5e1c4c3c4891f12a610e431986250c1e15ac2ea852f069203ac2da4359892e12f403584e506b21c4c3c489e51a0e10d421c8633053e0ff400e8705032214bc1f2860f075229aa1acc77b0c5103c667d856305860aec1ae83c106b215740788b6d10090d662b182c305760d741ac838b977628ea1acc3c10ac60e2c1ac82c305760d741568c850472069c1f086130ee61cc45d6848f18890f8614383570fcd0f062b182bb0ff2158c16182bb108e2cc44ab43598716158c16182bb06ba0ab425e862f0f221e3c380873112a6184c307826313e210e41ac84e902ea321432f8847010e2cc43fc438b8ac60b0c15d835d055a0e2c1e0855f0c1e2ecc3b443c18c5e1384438805d10b50e2e2b182c30716216c31784e10716158c15d887105860d74156805c8717157c2c085ab0c1e1da43b987710e261e2439886fd07150d761e082a506b90f065ac8846871712f4683842f1a12157c2b182c90596122424985e50782163c1c543a7811a2312035c06b09cd06462d58ba107c20e9c27284950321099e2fe8267086916ee2dd826e88671e2438984bd0bf214c421945bb996e1a22298c53116ad158e2b183f70d2212f44ed8c130f1a1e4438587690e02183c4f8825f0d12123c1fb859d8a3a10622c3c03508ba04322c0c55f144a2fca2b1c56315521a44142858118e220522c0c95d097a18dc3c6891f14da189c2cd8b268ac71a4414389db0f1a247c3ad879501661c94381859b0d1d14d6059879480d701ac272447b8cb206d418c43c1897a22221dcc45b1291007e11c801f0cb20c52078c60f0ee61cc43b4878912a60bcc645848f1872166c4c18bac803f196400f406381e2018c079437583a2308203ac24d199901be03a806f06f90a861f681a908be14320bbc55d12b500a629f85f0802f20ac2cd80170fe200a41448b48805321cc3b18873101e0ee41e088db0052233c0bb88a51056157405088c7080211342038a4880530f0446d83b90cb220ac2cd8177114a08e401480170fe2316c4638c371492095c2028b750aba0dd415081370eca31ec19f857908561cec22243758cb2161a150c5f70be6149c2d38345170a0a820bbc659047200a412485670f460fb42a885f50aea05dc53183748783190c41543b987720dec41543b991b629b43c08953077230bc45243b980521e8c2a780e486f720e423d429b889a0a6a014c82b0b36005c42280290fe1072e1f681bf89421a2a0a0c0b5024b12a402140fd87ae175c1bd40178772229401a81bf118e0504387890b0f021dac00b845f08ae183c53986130a96153c46d85470aee2114415828510e6067c07e81050b3605bc3dc8125101d05be248862a802f005c30741418772229401a81bf118e05040b781cb101e126c1e041cb815e072a1e0c3b9114a050400b83c0895f159c1f6838282df0ee44528141002e05ba0a0c3b9114a117c0a0816e878330b4537416f837e231c6168c8a82830ee4452845708be14d41978035037e231c2a585590a9e148446d85470aee21142b1880f015e1c6408287b9024a21cc1428ac8824b1c6405781bf055208e40a28141062629241e0816f024a12ba2b1c1bf118e115c46783f708be00d42488a9701220c7431682850ef621cc389819f1492041408e80b900be10dc1a1855a8a6b0ee445281bf118e14d42b18017806a152c2a7855911b615dc07e8be5021a005c02f4577839e271a2b1c45f08ae123c51788ce8a8f09240e88c650c7514d6616846f937a14aa1dcc3b9185d11062ae846e87731dac4cb81bf118e157419a882b0b3614aa187c52703a21602104c24914350146104805084ab242c4cb8b54837f20ac5248c1104aa02cc44981bf01aa25243bf80cd10e6116c22e88cf0cee22942a78511068a30bc3b4876b0ee21c4c3a089970dfa29d45228535120e1ef4104859d0ad60da44ac41bf905621141878873050a06fc48988a4837f) (q (ReplayFast.packedGroup 6 0xa24124894f090a0fac30987730de61dac48f87750cf6243440b879b004e316415682bf057a06040c286731366155c1e4802b00da03dc1b28091065e1c34215402785121cdc59887f2800f20540ed87d5051201f4410882b000e1fcc042818103ae206c2ae86170dc61dd448687370406009c15583ea804f0ab441580070fe6206c30e80271046100422684d117a6194422183250a75009e2ae86170ed6247c5f48bf50ed223d4146855d1056096c40b85990b1e0da441486d90e96194c16685b7004e056c63b41db902a075c40d807d104202cc4f181db1056001c15586cf0e49076e410824901661dfc41189e3102e1574617895b0ed21dac3c48997123e0eac5fa81d918b2204c15a8ad70c6e130c1c341d981661c3421f41d7902a01f441083b90faa0a241f581d718b2021412b824908b21c34213842909420cbc64084030105075e03e882107d620541dc87d510260aac003882b0e1a0ad431e84a908b229a2064c6530a8901f640a840f021e032402c882b0d5a075c17486a71852076413b8725014e2dec082845700fa07440ed83530a9e0df4307832f19310766087866b0e49075e0fa810e8193043c2078249102a014c21787c51056312466d802f01921c9412b8b7b019a11840d0810481070e4c16340398072063c041887b064e30620e9c4050e4905ae3868b7482c32c9c5a7404981a21f5201ec45b0091006601e803b047e006209ec6590c7e0c6209cc6b306160fc407d4135980a1a92091c447089211e426e411b83063034536410985b21acc36f8a76820307cc1a740a38ace028a07ec34317522a0a040c1b3005e020408683e1027a1432069c60b126d03161b48bbe814700d422f8380811f0454088838880a7014c06980fd08ae023c19287aa811f014c06280a304a228c40e680a7011d028e062805301a60404225817301fa114406c875b0736028c26e87990d4e040e05781a48147014c07e845701a6028c05487aa8147036424880a300a603f4228805901a6040422582490cee07bc00b410180a6182c30184090d7503f602980fd145a127c19540fd80a6040c07e8adf02022dec19441038b16014a07ec0c500a6034c0858035005e162c50d81cd03a203f402f40d9818a014c06984550b16286c0e681d101b224ac02f829301fb05cc1928ab081b300bc0d9810a818b031402940a38146014a052c3431159028e06980d1049219dc50e827d1a02073456f8457064a1d24047cadf08aa034c20480a5011e31b40b5847d09022764093405381fa014c335832680a703f419380fd01b2094466d802f02060ecc1dd8061019a09f40e88353038a208c068886b03b6075c26b8053119a153411585930146154a081c33f17da0d0207ec10303b6048a051c3550a22220c3df87690ed61dcc3b88741132e1cc437e8c030a72148c2f385a90b5e0d1c07e83a50dce1bb422e845f06d20d9c05188bf090e2bf2081c1030212014e09a80d919b6014c4118139119a1afc0178733019a1b3c5bd80a704fa178408281b300fa118426b89770cfa046c0934139805e2274068886b02721ccc0d985a48273154c3b687bc82130944399410381b2040c1248cda8207040c46680d110d6042409ac1d1024719ac399410980c200d41aa88830f7e0d4c288854d06fe0df422e845f07ae01e42a988bf038a1da43b587730e82265c39885370a7216bc1a386e70dda0de41b380a3097613a2081c0d90492336c0f9855b06a6074206cc0d110d6233c0718823009625242cd89b508ba28443c0834f119a1ce4483866681ab00bc02f40a98f66094406888630a9e038c054802f19b62294025821112922274081845b0c1e048c3b48aa3109902a63d9825101a2218c2a780e30152012c4528cdb113603341928b7b014e04142f0860f02ea06cc3ff877308c21244398883318d902a62a787b3019a094406880a912ee0414084816108b6257409a81bd034a04143ff80e50365034606881df050200bc35980d3019a02e40ec821300be00d40e98733073a1ecc2ab83450c1e1da45c585a7044230840f840d181aa034406c81d30a9e26f44aa8cb90cc21eca068c0d9081e074c0e681d70272033406880d304ee0c9c02f8353041e09bc488800a841f04e40e980d306a6033419380b903b607141bf8733041e1eca137c27508f504e6137813884eb156c230426f84ea0b3c16d80d50c4504e618981cd033e075c16540d981b204e41a8421385b22fba09cc35908b60e341c581d304220e7439983c1047208dc0eb8213001604e418489a904dd0f061c681e1038a0e2c0e982110e661ecc10780b901660c4a1acc38d0716074c108899b033e0d645f380b90dbe07843d98733038a083a1c6c38b08ba1ada06cc0d9071a0ee622e8948871b03642b388c503a629cc3b58997120e164c41040d981b20d4606a875a81b3074c1c5838d149203641a8438d8716074c1928beb071a1ccc1e083b887c324d428643c18aaa074a028c345185e083c3b4805117150e3e0da845b02190e3644d87b307170334054831286b3268c26c43139346067c08242cb84ae0c4a140c1d9005e1acc1404293806a117c085426f871e2922107c3450aae083c612426b88e6136a0e9c64504d607440e98055049219cc06a8a1b05b60e7419685cf0a91074e12481d2834306cc0d0805e84c71a4c3b4422d8366) (ReplayFast.packedGroup 6 0x247c5408205011603ac19980c70a2616e406dc3770ea1031e2c7855f1735030e2888a45068a15b40e38217065e0cdc21683e708b610dc53a80c3072d02062918b370a2216e2039c24f10460d54003881100e620ac075807e80e702cc2ae824f06aa0204307876b132e01cc288870d13ea10aa039c0b3069e036c03986010c0e031c5b9842a81b70d3c00388110ba61e6c32a8815050a0094409824b0c3a183c3b589970166036c2158a2b0c19036e303807281030d5403fc45b10cd01be2ae84170b1e15b41ee8489166e14441af82950dd20d2a026c4a110f50126268865316660fe43b08ce510f500b60038811089a116c41183730fa9000e0018007102200b440a82850c261dac48f8939102a1fcc4e5876b123e001c408879b18b2204c11f83ff0c52104c131402d82c2000c04d87d509360bcc49c895b0ef61c4c0244003800e20440168003091e2e6438a876b0c26183c10682850faa012640a854b081e15642ae854f1052206c01a85770e4a067c053811d020a017c05c80cf07e203ec41183bd150a01ba018c6df03be0472001c003142220a2001c40f000620ac0188059102900c6001882b005a001c408881704721964018831906360ab41528b270c4e2fec607881309361dec3c0878d047e2cbc4b58a5112b61b4438785a707ee152c1478159083e17d42b884c707da1c8440d833106d100c60038811036a06bc3ea87f3050e126c5614003800e2044018882307ee012402681750c7e06d41e787d5096a0a1c001404d809208e4018882307ee194c016831b18462c9a024c0311046194c01680071022205408782850c261dac5cc890b090a126c4c887f305420d82018c653005a001c40884d10062205408782850c2611543b58b99090a126c28381a90fe500c632987ed09a2001c4088239009a0f3c31f8031050e0c643ea869f08aa0fcc0404031903608e401886150e3a152c1fc8ce5076e21ea018c81b005a1dac48586aa805b163c2c48031081e00b400388110092184c3b5890b040e205c00f804b102a1e6c14a81230d321da436288290faa160c4c1807f01ee19840758a55038a0fec21d407f80fe0126414802d0faa160c0038811050a20544c180490cb206d407b831b10362c9c052c49b02ed01260038811006200b43ea88170f3603ac4118bc1040e007c6438a55052a0cbc19a833b0a3e0fec3748521103619a41a3860f0ba2071c456403180622f04018848f105620a401687d5102e1e6c103801f190e295454b8295065e0cd419d85210a3e0fec41186e91036183c33483470ed21d0402485390ba101260038811038a071c1fc85c280631e6c40b8007102220ac0248031040e007c14a812306d61c8c4148653005a1f5405288130c3a036c40a86130ed21dac362891f12721fcc09c80b902b6040c350415b8ca615143d088230a22235209cc82b000e204413682ad057215142648d0d1045048e2fe824104860b4c20e40db836a0a9436d40a58092160c03f8007102208fc41486530f360fb42fd854f0a22009430a88150ed2013435483f7104501fe40d836103d901264148653005a1f542c1800710220a1440a89830d0606d407b831910261a7c11f83f30bee02041b0852708aa1d7c41140319216274a016c0e3021e001c40882870002160c309876b1216163c4148983005a196407b8361083e126c3f98b27035e0c6a016c0070582204200fc4990759001e016881b0aba012403f802d103600c4003860f0ed6265c00f8529105101260038049005a00c40038b2706c225ca03fc02d103600c4003807f10560b6c1248b65147202940b18655073220a2052c00700fe20ac16d81ef0faa00b440d8031164e2584414823902b612b203fc07f017200b440d8031185e1c943b480d70e260f4a03fc249000e18bc0168031081e09f413f82d900fe208c06881d108ce0c94091407f805a206c2aa81d0805b00c4052802d049201fc33940a5800e029406d8108814b001c16d882b0d660ab4018840f03e625ec41483f103ae04e4019856714f2144430783bd06fa0714052402d800e07c40168307031900b600381f105b620ac35983ef05ae18fc15681db08a600b4286847303e625ec345882883e7042400340db800e0b6c41586b3055a25ec06d882883e3076c1b7872483b707bc3ea81f10ed6076c018882307ee001c5278b2683b7076c003818514e620a20f8c82303de1f54018890b03e208645a7418d800e0ab416d882b0212007c0c641f1921600c40038219164d061632c8317030a0c520f7c0d1000d058e0b18314830b068c11a415b849201fc0f74031800e0bcc0c2876b123e00c43528982806306143b5891f00621a944144031800e20840c2876b123e18a42428cb50fe629b44cb824902b619cc068813d00aa016c4d1803101ba33d462141ef989204f20c2c24902b63234339415b800e208465a87f305b60b3c359882b1026056c0c281db800e183c0eb855d1035075e2a78108830b0ab43b487890c6e12d431a876b123e018440b879b060a0c1c313862914da15ac24283af0a1220241f9844d1052208c5748aa482b70fac410410983a2146c08440f78cb2154203ec44d1719001e40a881700fa20840eb881b03b61f5414480070c261da43ba876b0f12243448f894f0c4e0ebc07b8813056a2b7431b86350c7a11a42b5838681ef)))) (q (q (ReplayFast.packedGroup 6 0x13e02781a9021a00bc1338cd3024a231444787cb198a216c39382a910e2016401288db108616c466d404f809e23143868429084e2b14090813b0119013e0c6810d006a334c027418d881e223c3e581a70e3221c402c88db0006062c4218027850a009a0c5c24918910606152808c82ff033c083417b85521d3a0bcc65b006a146c35b408982160224086416386ce1c220b0c65702c1048e09187da82c319c4337415b815a14d20a4c3ed0a3211fa0a0c38308a60d4a09cc5190b21048e00181230fb22eac14287d7136a28440cc87810fde07444a982e10c1e29e42ae87e0824706643c981230a4a1f5a091c2b514221fbc293804b03a226d43bd87810f12254c31a860f0b4e15742a384b90a2a1f844e283710c0e2992087c59b0005040e1ee858f0fa103ee094825880e70fb403940f586c61ad40cb40f381822ed452940db86ba325206cc23f058627a46508290819314745c340c3858618b43bd87870da21b0400c81fa8177002419440b18fd2000445f4081890a031a039c1a10021009e56486130b3e16343ba8027121a0572037c613004e1dd43b5890d123e0acc1e3849315e901b611f82c3051d0176247862480a30fb428c80b0809303643f387e90f2a10042034039833a0a62016c70d088900ae12687488043073c5384003800601ba003c45116e9000e010881b00061f54039848502ed000e010881b000620540038811050e253c242802a8043000c40a804900421f54059802c80432844414804907da000c40a8659007201440df8829000e204441180c1050e0fb400188150cb205142818175034618fc02e84df0d3a02440108a1e80bb20a41f68003102a196434a4051800e20441438a11105201241f68003102a196401c80650d5e08d42a78051028a2e34281863f067a132c43d85bf036217ca028ca11105200e40248003102a19640e5404d88ea299a024ca111052000c40a8007102201245938a5901ca0a1c3ea808b0cc2067c2a781ce80930f440248a3d0fa90126003881100720a1c106876b123e014453687f280731164003881108ba1f54143840f00062054309876b123e18a424b80390fe500fe152805c805b06d413340278912253a010c003102a152c2ac854f0aba20a440d865904720fb422c855108fe04dc34581448007000c4108021007e2cc44094021800e204414288170f361fcc30987690eea1dac3c4890d123e2fa45fa802110560aec3fe8629053a0bec61e849d00d205e41c44021800e204414286130eea243403780210f36205c3f980bd105200fc409861d004e206c0168bf9089a01242688325128100b605e8285055a0ae415b80c90aba184c3b98731092e28d41ef83c8804f1fcc0038811050a184c3b5891f17ea2fa43b9873100de00843cd8817017a20a41aa8027092e0624275862d13660ea403683cc804f113c1f6865309a2030c3b0804d0a0500860378823007e204c0038811004e180c30f861d0c4220ac43d80eb094e008440d8c8108b21092013c00710220a144d887f31046009c40d879b000e204440b80bd10520a14179802d090a125c24e848d08b20fb404082ad05760ae415b882b0ca61e840a285030a9e059c308876b123e2fd41c48061017606e2040c00710220a14040402d800e00b4408408185f61cdc0ba808b0fa900b6142894e804f30bc1818007102230bc3ba890d0f36205c040882b007e204c3b48355017a20a401682ad004e01fc3ea4081807e204c0038811050a02044a787d5090a01ca016c355000e204432987a1005a0dcc43387d4818f100422684268187194c3f6403f800e204406186e112a61762012c2af047e0a1401288f50b2a00fa061c00710220a143cd80c31036157453080248187001c408806f055e0a1417d817501161f54491873708b205043f9408b8166161a037c0031041008e011861480a31c9420285dd14d100e64108725049a138a015c02b1052163c0108007102201cc3ea8287154e1dcc379876b132e15741aa8817058a1c3453786d70856124c232832f085e01ba015c0210056208c2008007102201cc3ea82870aba16143f980b5085611dc193402b800e204403987d5050e2a9c3b48355085e03ac1a78465105619541b983848043001c40880730faa0a1c55387750cf6030c2c4858f10520a6c41180c1005603cc07a809102ea00e440a805100c205fc3f98b270bc60082028c0c30b1e01cc3ea85890536001c40882871046030455387750cf600ac07a80f3012200e42cc808b0ed21e2436280c68073001c408882301820a1c5538775121a15743cd802502f606040c588130fe631641258081105601440e9803880570a6c41180c30b1e20a42cc85890116001c40880730faa0a1c55387690f121b1401580c704e2003441540c79052205c3cd88151306196438686d7018e18fc27884ff03fa0f3c2f9882b0b4e2e9a063c00710220c6c18c82a5055a0a0c40940c3800e204403987d5050e2262045c0730faa001c4088287154e160c5064081800e204415d802680e701cc414855f0c1e1dac4cb80b30102116c216832f029102063cd80071022093c41180731052157c059860f0ed21c4c3a0876b132e030c2c787710dfa247c40b80eb07ba2a0404585df040a031c2c7855f082e020459b849301b5031e2c7855f000e204430787710dfa0f742ef88170ed6) (q (ReplayFast.packedGroup 6 0x1d6a025c0031796012a0aec653002d055e346862682ab134400b411188ba05e2087c60504f5003e24786290f0a1cc43bd8789017e1e0438787870d621b444b98a4f0136060c2fe810f026204cc0be8157001e04420a5c14b0019054e2a0821b0a2905360b183e4825b0c9c3868428804f0a94013412587da17d200dc23f0035023e147829103ca023a08fc541023d048641d87bb10fe01ba08fc609039e149c25c40b5816a003208dc32f0b361f32088c22f0235027e3a687510cd21c1c04f8a97098d02b636a8781051e0a4431581e5022a04440564005848e091400241178e1e254c20c811f0c1d043e2488c0f0e5a1dac275860f06b6107a084c50f0a22122a06cc1a90019033622b8178814b12a4006408383420434083802f0ea501e60d7800d801a184c3b5891f136a000a018c44d05f9009e32c80a5030900360018027100a003401887d301661c34508880d0b36189c3c0873912a630bc3ff86610b0e2dbc0cf832f1356073a018c0cd050e1fd400680030b36066431387a30f0233dc3ff400d821e0034288854f11f23234006402d816600c2006c027100a1fe43fd8797000601e401687f5050a184c3ba876b04ba243448f880f178a00343e98083175e2ddc0ae402d804e20145b68079049600b4001880d0ce6074414b82e10e1a183453c850f0ffe157462f4079804e20141558b6c806f10042a1402d80061564013880516da1fe4155802d0fea0a142be402d804e20145b680030b2e092c3398297187e1e0439c85590059009e50880370ff200043e98069101a149c3cb87c5101e1b7401387f50ca60a1430983ff0fee18743bc85690f4208741f984ce804f00dc3fc80010fa601a440687fb0f2e1b7401387f4806f01a44068527047200dc40783f90caa15941db85f50b06036434f83f307e227f46454037806e1fd40a9880700f21f4c08481b508aa1e64053817e821301e43e980370fea054c4038069101a149c0878c8b0aba1edc3ff4079806e1fd41438b45101a00dc3fa820d0ed6247c3b48789047201a4293807901eb169c2a08635055a04f203cc6590bde160c3134037901a08e4034852701a207443d187ff063e12b401b82ad00f203d432c85f70bea160c2d386c30c4d03d62478a2681b31e8431c861b10050336508880c819312dc57f40c3829a183a05bc54f14dd02b61b383ca814b0b440db8116812f014c41e40958fc2000444d409383aa0782046c20b1856156a033c7930f3e03443d3405988462e4200dc2870035013e1fd8097083501060208a96807b20bc41d80010fad00c605680150f29007e1dd83bf0849002e4478031101a00f4034800b0fde0164027887106ea210c143808d118a026c24d820d0ed21dd43b587890cf6242c48f8b99054a019c5ff801f040e058446d832115e102360278871030200f2027c00b009e1fba02cc00b0fde00c44068059010a21c202cc03d0062203400587ef00d20dd41528843011a083400188c50ed6166c48f816e804f009c001400b807a01a4125809310e20254462805911b60294421888f0f96000c013800a814b0b8c3394095812a228c0498871111e1f2c22e89490016048400140958062203404a81d91189025601880a51019002e01e800300622034034809310e2025446d8083118a126c00586cf0b36210c316828513a9020e12580b308b61c342148867084e020c2508c80812b025446280b308b6000c3868949158a04342cd884302ea0a145ca4093807a0a94393403d807a032405b8031101a0234001849714da1e0439c80930fde166c0bb89071146022c28d819f061a0082049c031101a00f4536878112a60834421860f016e057c066403d807a210c04982510015024e05b803d108601a4339810911461ea400140698332000a01ec0c9188e0324001859b00622034386803d1146334c21f87ef050e2a9c3b589970a2e2e6201ec0c9016e057c38680030b36216c11f82f30062203444787cb08b21b5c214848509423204315877b0f0e1e0436887890d621ce4483818f11b60b0c01e80930032030c0ac817d050e04cc03480f48103116c675403d819202dc048870d007a0a1c3f7845b158a0e3a01ec091016e032442d8031101a036405c803d0fde03044a78081119903664f480d90d8e04b45a640c982aa03243f78287006220345a588c48193032405b873f036a23141338003114600c44068cd301410326092885b02aa08fc4628031101a24e45a28781050e1fbc4628031101a12444ad870f02f6000c2cd80c882f700c44068bff131a233419785d119a5049646284110249057e126800a82ab231405b884304920334092c031044e2032066ccd30822042433940b790e202dc39387ef00020e9a05bc2ab006300c43f7817b10e2013e14482fe806302bc05b887101a2210c0d3804f0552000c005859b12ba00c446283d517ae033413387a91145033624784e1144e0b54451885b08ae08fc31388cd1916296c3c080c98192105205bc88f0f96000c05b80cd0243210c142806e819b000c124800b019a066433b40b7809e116c46280b7012a210c46d85e1001502de142804f08b6231422a88cd07ee06a413388a30006038c095888f0f96184c04a87690eea1dac46d8713121a247c15980ff16d62f14062871b086a0ffc05c885b034a0a9c35080b7001503160aa815f0189) (ReplayFast.packedGroup 6 0x20c0b1c15d1422002a041c10f142221c4124808302aa087c12380390282017c1f981ac828306bc55c4083804601a45088871102a166c087886b02c6159c1f6808302da1afc1038551032e06940c781410b4505b60ce81d702d904a622982fd0e91043e40a802301a702245d5408383ea07f412086bd032e17b2011c02308b605c4094808300aa07340d8810f126e034c5628b71021a13bc27e81dc82e3008c22d8171006a0704059808b09fa01c20e0c251006a116c059808b18c601c409581a1001213bc0e581d303b105c603f802380d2008c0ae800b0d46218c11d8250804720542cd80690046014c0e08163885e218c1a7855d0d460cd44388109137a148a011c069004609440b1823b10e2016e1f680a306a6016c117820682c709440aa8163026604ac631413382aa05ec0b881c703b9008e034881510c61574050806910c61a8c4388023105e20542cd813310d60d3c1298527031e145421081cf0c02318c00b81db0202075c17642538e7a0994129413381b2218c2ae88150b36055422a80cf0a0d008e03481330045070622f80350b5904ce40a815d00161a8c0e088630ed6247c128849b0645008e034881504c2126c011886314c2117c01a88710ace0fb402d84af040e1afc09981970b461542130c26104a2218a130c59b137104960ae854b0a9e15740c7812510c5091e0e682468477156411d425d83a2085a128c0d91342099a108c5a7042100262538008847b06bc02f423b89360c4210ac17b0422062c10a82a2843f05fc0cb817080b7016c12e404588be0112108c17b0421071e10f81c700bd08160bd81cb040908860c2851904420edc11e40dd834e075406881a30c7e07344d1827b021e094411d815501b900be017850284bb075c03942578472149c127c1d5049d05860b0850c849f063c2fa83b707e608f2125c18b04f9091e0d8827a847b063c05b80bb0479090e24285b10b360a1c5614241805e168211ec18f030a076a11ac1a703aa0c62010c021033d010e05a80428373092c0808258808702940214161805e00442f9847303be0632011c55d066a008a04cc035011605840d0402f805e160c04c416f8c7e06e40b7417182aa005a0b7c65909de090431f412d8216032a004c4a108b602cc004812c821715d4121402f877e00bc2ba85a2820f01e40f9831a819f121453740b7837e06e402f402f805e160c24280b68197159c1f6865912dd016622f803504ce01642574089823610343ed402f847a149c12180cf0cb2057427c84fd0236048c017803504ce016411a402f8236048c065839d005e0222067c2430af20e7c293823d077e160c122810b0bd613ec1f984f707da032c18d839d03e605bc25940cb8236048c1ce80a7020e032c067805f069e073c28a410b8a4e17d411c82330d7e046c09181a1048e00440b884d30526042c1a78178848f046c091848508b6117c02588630aba29ba122c527002e076c27681730949090e1df85a2848306940ec423d877e160c2d18a33061d08ee0d381dc846b0fb428c8382817718040c0817f01761082117c5410a7e07b653c805e806f00dc0f68194845b0b0c368878902fa01b40b28b2f03d6199459f4227847a28a2110c51905f1070e2ac81c2843b035c3a4421b83a228c210bc18f0edd084e22b835281e3146407842118316076a0f6c17103d900761fb801d086d083e0558748805700ac12c420b86860d3464e886a835b06b428481fd0d7906b60d681f50a1105062b383ed00be1afc105803302660502105c6bf0ace04cc2ad42078d7e2f22102c1a503b5080e53c82e0825704ac15541bb825606ea0dec12b0379050e09584b0808f04ac02341278256049a006c143001906760ce800c835b06b400641fd895600320fac4a30019066e0cd800c827704ec00641ab835600320f9c2a9001902ae055800c83e318bc17741ef8c5e0bc20f6c62f09b9077e31784de802f192400b41dd8c9a005a0edc64b002d0766327801683af135400b41d58cae005a0e9c5c9002d072e1728016838f0b9c00b41bf85be005a0dcc2dd002d06c61748016835f0bac00b41a985aa005a0d3c2db002d06962e28016832f16f400b418f87f2005a0c6c647002d062e1718016830b195400b41818c36005a0bfc619002d05ee30e801680c72b6c031408d847602320bcc52703b903be00080ee82431244090407388be01ca0b7c405080d03de11c80f682c7117c11641618a4e15da09ac2490ce5046e144816080d301a443440af905e21a4057849b023618a43ed878112a60832057c0030f5202bc431411b893618a40bb877b0f02218c3c4873902c621ac08d80e50a9e196c3a4411b88ae046c4388a6102f2098409a411b88ae00d40518003095e046c1a64163806a03ac1fb845f16a2284419784af10e102be4da878112a608343ed800d06ba02bc0b180eb0352099a0b1c9b50ef61e244b584b50f02254c10687db10d6115c34d874882c30a1c417415f850a08ac48a871e807300e40064139899a005a099c3e91875048604d818302650406153800c80d301a441d828502be002c001804b002e021c090865281c3196c196813880d301a4029846b0fcd01a60af800b0096005c217806901c2074415886090201057e001804b002e0bcc2e98559010e142c2be8285051220ec3f382490316336c0d0802f0b4a))) (q (ReplayFast.packedGroup 6 0x91c0d780d4802b002400180050026005456c802d8aba00a200ac02d0aba0052016c7b110ea01bc02440178f52153c0548ad90b36005624b8aac802700240028003002a174c2c98559147e005c3ee87930a16004c05e80430f061f5c37e8059038608440954017802a174c0028003001200d428586790a3600b403480b301160ee422e811117ca01c41da805704d606f40a1807b0302102c0f083e3002d00b6207802c802b00240028003001600542cd8031005e0c72018c54f0053125c53740158012000c002800b004601a42cd8014804700d42b380b301160ee422e8be500e20ed435f81bd0286078402a83f10cea04dc0498028802b00d4071800b0ace0d540c48491002a063c070854715920a143cf8831012e004c3e883f70ef61e1c3c0878507ae00c408b87130d821c3c398833906760d0c5ff80c900362a0c011804f172e1a5c0fb866503d20da2011c2250452053200ac54f0c1e1dac3b982550e620cbc27583d70706084c1be400580060024508800b008a00142cd8023002a06645a4802f811209242a38135048e00cc11e4015805e02d43d487e1106a0a240b5846511fa086c00a402f8f520252011c2851755001600480031422002c02289a1000a01a43868023007e008c0018a110016166c024855d141d008e00480031422002c02289a1000a01a42cd825b050a00bc01a808b08ba05d4038802302762eec51e402f84b6000c02289a10372166c0178024800b166c3d4848f14961dec3c0871312a61764646848f0009012641a80d9085e014a002c18f0e1e2c6c4d080e3170e29bc19d851d009200d40708547012e33e41fb8a97037220b40028156809320d4473820901b10116508800b000601143ed8193105e092412387490332074410b8c65146207b41a7404580122844005800313420114034870d18c601dc3c08953185e007c43140459342166c2478a6f0a9e15740c78863006a03842a3886b105e0fdc316877b0f021c3c517851d0ac2036c4234043991601a201fc08b08ba109c2d8813b147900b603485590b26322a011c2af028d007e045845d0276109a00dc151097e27c2009c4970c5900362ac800a8013002400680dd046a000c11c801b00150036006800903aa2844005823904ae008c009813d08f60c640d2802d00f205bc0ec815509e213cc2f98583000600fc0218287106a02840438045003d010e3f487d70fb21f8411f80a10bfe021c1fa801f803e281a01fc1d9096a144430a87690ed6242c4cb8523065e00fc0218219010e1094022c60303b5010e3b589970a460cbc3b4883d10aa15841fa8425008900fe3ec87410e261fa43eb87e103c60d1452282690871006e2ac800d0012075418c82230dbe075c0ec85a713822dfa009c1d5007d003600481d5037e02dc36f81b7001a000c2cd8a110016008c1f980cf0a11003600480b7036e01840df86df034e06a415681d502aa04e40c68043024e000c2cd8a110016095c01183f3019617cc0b0804701be118c04e8795001a004c00d875c80270e54416400d8a2220f444187bf10aa2274143823f002600340e440478dbe2a241e18046801b1b1c36486d3015a0a3c24e800c8087010c0044045917e227424d8c56808707540df86df020d00b60d280ca8047152c2a7824e801b07ac0474009801a0022008c459008500360068bcb00050026008800d0012008c3eb80030b360924386804508b2012402c812b02f6062c30681350a1e00b42a78a4080b300b44f14049814a02d421340458012008c3eb80110006166c3f0855d008a0d3c5088c2f00161dac08488f6808b103c217844d0091008e0048011001a0a14001846d0016057402283ed0906153c0418023044609e43ec40458b361f84017c55d0fc90026008845b01661c345628427021a00240d084fd09de05fc0e98016804705ec1f6818f0106081412280170a5a0512008c00d00d20004001802f0f520254022815508a6004417e8794802300042cd87930fba1f5c0448059001605741f680230022140c1118175090a259202cc59b000215640af80bd018e2e7a022c00d005e01a400187a9012a166c05880450492091c508800b02ba0fb402c854f06a629bc0468485093605b402f405983a2063c6328206808b00043d487930fba1f5c04480c4805f000c0348045085e014c22a8155001a1ea402c800b02ba00bc0998025004608cc0394025906a1ec443a884d136a00943c3854f029d016600687a9008a166c22a81550d3610bc029805904a2126c191878112a61c7c3ae40598ab21f9441a4045801a016c3d48249048e0684508800b02ba036402c804481b30d3c054825c80b70364005815d00b61ea4000889d106a1ec443a8ad9018b184c68187750ed6243448f8b61056603fc5fa83d9018a1ba417b88fd069103662cd80010456156411d80d91342099c17a88350f622b640af89e1018f0e8c15b81e68107063c29385f480632d1c525402f8366176a011c3ed005e1542006c163018e043c006815500621d22006c0c7001a043c011824901f6020c09540c7801a043c011881500d2092411d8871018e05540a086bf024a02840948862818f1f6c60f886a810708540b4824a801b020c052810f004620542cd80b50e1a092421580c7084e091c197886b08b200e4431865d0aba003429581690e6a1eac577827e8107) (q (ReplayFast.packedGroup 6 0x1b9c031836901e6144c0f48572802f001c2cd800f0332006c00c80168037000424281fd03ea2b0c35e830f023500660038005001e103c00081990026159c01c84f5023e073c2a0867f0ede21ac3a480ab04b226d4057877b0e2603f200bc007000a003c000819907da141425a8015049219cc1568637139e01da00ac001081e0014071803d015e06444358051077a083c0a540138332003c003800107da004c00a850d0a12114c25a886b032220bc124867303a2151c0b9820306e219b40bc40158332003c0008007048207f40fa80f10a7a1af2009c3ed007206742a08206801f001c0098659002a005c043800f0f521f8200bc0070026005400289b50f021ce42cd84410fc200360cc800c802b001400980070cb208e408389b50ef61e2401381b501a211ec15686350b4e032c00a8081010d005600289b50ef61e2431b863514be1e0438786d1000e126c0bb87b1109a20d40b2823f00da0a440ac817d03d6044c08a809f033216d2009c0050246001c0098017000a166c207804b10c6157419a846e8027004c002859b000e094404c845f014600d4034804b069a12bc24d886b065e0fdc1e240138a9e14442cd80070026005400bc07f00d100562a78005081e012c06188628027166c003845f006a12bc4da832f1485003e0038659000a0fb406580f7025a116409b8575028a140c64081a300fa077a006c027047219641f68149019603dc3d1831902161504284817303dd001e005800d001e004c0028a6d0f0a1cc43c08953092e05dc0038c09041a00540cc8b9d096a005c00c889d106a239c44240198f46065441e401791361e8c41d400780260bcc0028a6d0f0a1cc43c087390ef61e2424b81770b36006400b815b000e03ac25e831d00ce0a2c2bd806b017e0a7c36640078e1a001400d87e1000e227200dc0290fd2113c01b834d0099006600287e71136007407589070051004e00280690032004c0914019800a29b43c28731092e05dc0428c0910c606645ce843d10d5004e24b800502ee008c43187af19fe2272007c00d000a124400981830136089c020859b14b229b41d080ed12c6312c1438787067213043588121026200ec00783e50afe0462009c013001a1244002859b14da05dc1ab81990ef61e043c287890e1e1cc405f804f1636006c3c987e10fd2172c3eb80190fb20a9464a834d0b9612440488c8714a20cbc1fa855b05a232140dd80f902ce171a00cc7890da212440028471058601b4597823f003207942b8822d07b61bdc19d8684803700340028a6d0ef61e2436280150a9606641ab849102ee004c015859b004a2c8c1978925019a025c11c8005006a008400d802d190a047415682d10c6a0fc42d380470be100ae002800d03320d5c248817700260344012802b107a00bc41a402b801a1244002817706ae06640098025054a29b43c0870f16361e14398877b0f1202fc36886c5002a152c3c1859b0036213423882c300da2cbc0f285710dee1ec400c83db06720ec200dc2390cc200d4010801b038a041422b80b904e62152012c0a70f6603343994013800a103c025800d0026218c07783570332048c066886a803f054c0f840138922289a006c025003e07cc009802b001a257412c82430e0500360f9800d0eb500ae00980b50601009600f8013004a07cc002802b0e1a32544ae89e30f2a25d43ae832707360e441ce8c7308521144660402b83e617a2012c9a1016a1f9a00fc01300d2007c01280b513c6034a012c01f033202d44f180050a4e318c4da8c9512ba1dec19689750eba0a141b6401f833200144da877b0f021e244a9801f0246184c14480890f5604d43a480d7027d007e00289b50f02254c617877b0f12040400f8863004a213456b8052803f02d4386801e802700142cd8c8b1592153c2ae801303e600ac14380e701d21e8c3d5889d01ae1eca015c0050b36123c5648c8b0a9e157402e877b002607cc3c4802b16460cbc3c2873104722eb401881f3124a1f82018c1f3001a00b63ca85d10e6500ae0f989a101561e5414380e90f461eca009c005081e012c107802b000a103c02580af06ae1eac10e886a801b093412c40098f3a17ba002c003001a00140048185031e149c11c82210bde0edc2d180bb0d0e0e4c009834e805300b401488bf005f115c00dc0350a36006c086402d8166033445f40298a36161c0cf8231004100360058593001a283a00ec0d11075006e5f286df0041002600480050036061400b81f3003a08dc36f80b703360c5a00ec1f3062a0c6c0d580b6803719e4005401380ea0e72002c0090026006c431855d01ca001200dc005000600241bd80050012002c00d8029005e296200dc00b0ace0d5400980050006002401a8029031e0384018886b105e340401180690b36125c316831d07ee29bc3bd87870f021e1438986c10e1e1cc400d8a97145e0cbc28e801d09d60f5c1be83431506097c0ab401d82ea061c097810503f607e405c81ff003900a600280030012005e2a780158b3600a2009c0050006002400980150ab228fc00b81030fc1005e2ac8189002e00b41428033106a1ef43ac8953040100ce1248673055a1dda016c22b0ab228d200bc7a901522b645cf40158026002400280030016005400b859b0059005e04287e0802b004c00480050006005c018859b002900c612485470ce6) (ReplayFast.packedGroup 3 0xc508800b0b36001c002800f00021964006862703321dec3c0878912a6184c30782870a96157411c883501ea0c3c004400d800a0004003800c8003003c0008bcb0f52218a000c00f000e0004034819900ca00444da878112a6038c309811b0492074456a89e3040604aa008c007000200440344001801e166c00380010332004c62d83a110d60cbc0284013833200142b380170026092433981d10a8e31941018371003d004e0078001000e005c229886b07ee004c28080050b36103c0cc801b0ace1e9c42f835501c6022401e80150c262b0c06084c3098a1da43ba876b09321c4c33d820b086e1a041a482c90c62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h44 h50 h58 h59 h60 h61 h62 h64 h82 h84 h90 h92 h122 h123
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3969,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨Z386,Z4086,Z386,Z386⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2322 101),Z3359⟩,⟨Z583,(R (R Z1632 u30 30) u64 64),Z2480,Z3675⟩,⟨Z770,Z1869,(R u101 Z2745 101),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4008 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1177,Z2154,(R u121 Z3150 121)⟩,⟨⟨(R Z461 u26 26),Z4109,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1498,Z2356,Z3433⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),(R u50 Z2553 50),Z3752⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2801 u86 86) u114 114) u126 126),Z3906⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4045,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1250 57),Z2214,Z3251⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,Z1565,Z2392,Z3534⟩,⟨Z699,(R (R Z1763 u66 66) u114 114),(R Z2641 u123 123),Z3784⟩,⟨(R u1 Z823 1),(R u101 Z1940 101),Z2837,Z3924⟩⟩,⟨⟨⟨Z334,Z4066,Z334,Z334⟩,Z1346,(R Z2270 u124 124),(R (R Z3316 u124 124) u126 126)⟩,⟨Z545,Z1590,Z2435,Z3616⟩,⟨(R u71 Z733 71),(R Z1842 u44 44),Z2679,Z3835⟩,⟨(R (R u84 Z1021 84) u92 92),Z2031,(R Z2881 u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u60 Z1413 60),(R u62 Z2332 62),Z3385⟩,⟨(R Z596 u92 92),Z1641,Z2485,Z3696⟩,⟨Z774,(R u37 Z1880 37),(R u62 (R u50 Z2758 50) 62),Z3880⟩⟩,⟨⟨⟨Z156,(R Z4013 u86 86),Z156,Z156⟩,Z1196,(R Z2167 u122 122),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z470,Z4115,Z470,Z470⟩,(R u90 Z1538 90),Z2368,Z3445⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3757⟩,⟨Z797,(R u37 Z1908 37),Z2807,Z3910⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4051,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 (R u90 Z1265 90) 121),(R Z2221 u123 123),(R Z3258 u123 123)⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,Z1571,Z2406,Z3575⟩,⟨Z703,Z1788,(R Z2646 u123 123),Z3803⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),Z2847,Z3930⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4070,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1358,(R u37 Z2278 37),Z3322⟩,⟨Z552,Z1597,(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨(R u71 Z742 71),Z1846,(R (R Z2694 u114 114) u124 124),Z3858⟩,⟨Z1030,Z2051,Z2895,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4000 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1163 71),Z2122,(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z440,Z4096,Z440,Z440⟩,(R (R Z1470 u30 30) u61 61),Z2342,Z3413⟩,⟨Z602,Z1652,(R u57 (R u50 Z2490 50) 57),Z3713⟩,⟨Z779,(R u101 Z1890 101),(R u50 Z2765 50),Z3885⟩⟩,⟨⟨⟨Z185,Z4036,Z185,Z185⟩,(R u84 Z1213 84),Z2185,Z3231⟩,⟨⟨Z479,Z4119,Z479,Z479⟩,Z1555,(R Z2379 u126 126),Z3458⟩,⟨(R Z675 u30 30),Z1723,Z2606,Z3762⟩,⟨Z801,Z1931,Z2815,Z3915⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1277 121),Z2253,(R Z3263 u123 123)⟩,⟨⟨Z525,Z4148,Z525,Z525⟩,Z1581,Z2414,Z3589⟩,⟨(R u7 Z710 7),Z1814,(R u50 Z2650 50),Z3824⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z1997 71) 101),Z2858,Z3938⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4075,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1366 u59 59),(R Z2299 u61 61),Z3328⟩,⟨(R Z569 u44 44),Z1605,Z2468,Z3656⟩,⟨(R u71 Z749 71),Z1853,(R u37 Z2716 37),Z3862⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2056,Z2908,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4004 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),(R (R Z2138 u44 44) u58 58),(R u121 Z3142 121)⟩,⟨⟨Z451,Z4104,Z451,Z451⟩,Z1494,(R u62 Z2346 62),Z3425⟩,⟨(R Z625 u5 5),(R Z1657 u92 92),(R u121 Z2525 121),Z3722⟩,⟨Z785,(R u101 Z1896 101),(R u62 (R u50 Z2770 50) 62),Z3898⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,(R u84 Z1226 84),(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z493,Z4125,Z493,Z493⟩,Z1559,Z2385,Z3501⟩,⟨Z688,(R u50 Z1729 50),(R Z2618 u59 59),Z3778⟩,⟨Z805,(R u101 Z1936 101),Z2832,Z3920⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4060,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),Z2260,Z3310⟩,⟨⟨Z538,Z4161,Z538,Z538⟩,Z1585,Z2427,Z3608⟩,⟨(R u7 Z720 7),Z1824,(R u60 (R u50 Z2658 50) 60),Z3828⟩,⟨(R u84 (R u82 Z999 82) 84),Z2025,Z2863,Z3944⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4082,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1388 u92 92),(R u101 Z2313 101),Z3338⟩,⟨Z573,(R (R Z1628 u30 30) u64 64),Z2473,Z3665⟩,⟨Z761,Z1865,(R u101 Z2734 101),Z3868⟩,⟨(R (R Z1101 u18 18) u30 30),(R u57 Z2070 57),(R u57 Z2926 57),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3970,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1137 7),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z387,Z4087,Z387,Z387⟩,(R Z1393 u123 123),Z2325,Z3372⟩,⟨Z590,Z1634,Z2482,Z3677⟩,⟨Z771,Z1870,Z2753,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4009 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,Z2161,(R Z3155 u126 126)⟩,⟨⟨(R Z464 u26 26),Z4110,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1499,Z2359,Z3437⟩,⟨Z637,(R u37 (R u1 Z1677 1) 37),(R (R u50 Z2562 50) u58 58),Z3754⟩,⟨Z794,Z1905,(R (R (R Z2804 u86 86) u114 114) u126 126),Z3907⟩⟩,⟨⟨⟨Z288,Z4046,Z288,Z288⟩,(R u57 Z1251 57),(R Z2217 u123 123),Z3252⟩,⟨⟨Z509,Z4135,Z509,Z509⟩,Z1566,Z2394,Z3545⟩,⟨Z700,Z1765,(R Z2642 u123 123),Z3786⟩,⟨(R u1 Z828 1),(R u101 Z1941 101),Z2839,Z3925⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4067,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1347,(R Z2273 u124 124),Z3318⟩,⟨Z546,Z1592,Z2439,Z3619⟩,⟨(R u71 Z736 71),(R Z1843 u44 44),(R u84 Z2680 84),Z3837⟩,⟨Z1023,Z2033,(R Z2883 u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3975,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u7 Z1149 7),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),Z4093,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1415 u20 20) u26 26),(R u62 Z2335 62),Z3386⟩,⟨(R Z597 u92 92),Z1642,Z2486,Z3707⟩,⟨Z775,(R u37 Z1885 37),(R u50 Z2760 50),Z3881⟩⟩,⟨⟨⟨Z159,(R Z4016 u86 86),Z159,Z159⟩,Z1197,(R Z2168 u122 122),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨(R u90 Z472 90),Z4116,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R Z1550 u86 86) u126 126),Z2370,Z3446⟩,⟨Z652,(R u101 (R u65 Z1703 65) 101),(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3758⟩,⟨Z798,(R u37 Z1910 37),Z2808,Z3912⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4052,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2222 u123 123),(R Z3259 u123 123)⟩,⟨⟨Z520,Z4142,Z520,Z520⟩,Z1572,Z2409,Z3579⟩,⟨Z704,Z1791,Z2647,Z3820⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1973 7) 37),Z2850,Z3931⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4071,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1363 u59 59),(R u37 Z2281 37),Z3323⟩,⟨Z554,Z1598,(R (R Z2461 u44 44) u64 64),Z3649⟩,⟨(R u71 Z745 71),Z1848,(R u37 Z2703 37),Z3859⟩,⟨Z1032,Z2053,Z2901,Z3953⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),(R Z4001 u86 86),(R Z61 u18 18),(R Z61 u18 18)⟩,(R u71 Z1165 71),Z2124,(R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z441,Z4101,Z441,Z441⟩,(R (R Z1471 u30 30) u61 61),(R u62 Z2343 62),Z3417⟩,⟨Z605,(R Z1653 u92 92),(R u57 (R u50 Z2493 50) 57),Z3716⟩,⟨Z780,(R u101 Z1891 101),(R u50 Z2766 50),Z3895⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4037,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1215 84),(R (R Z2191 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u90 Z482 90),Z4122,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1556,(R Z2380 u126 126),Z3469⟩,⟨(R Z678 u30 30),(R u50 Z1724 50),Z2613,Z3763⟩,⟨Z802,(R u101 Z1932 101),Z2824,Z3916⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4056,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1280 121),Z2254,Z3298⟩,⟨⟨Z529,Z4149,Z529,Z529⟩,Z1582,Z2415,Z3591⟩,⟨(R u7 Z713 7),Z1817,(R u60 Z2652 60),Z3825⟩,⟨Z961,(R u101 (R u71 Z1999 71) 101),Z2859,Z3939⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4078,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1367 u59 59),(R u101 Z2304 101),Z3331⟩,⟨(R Z570 u44 44),Z1606,Z2470,Z3658⟩,⟨(R u71 Z751 71),Z1855,(R Z2722 u61 61),Z3863⟩,⟨Z1080,Z2057,Z2909,(R Z3961 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4005 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z453,Z4105,Z453,Z453⟩,Z1495,(R u62 Z2348 62),Z3427⟩,⟨Z626,(R Z1658 u92 92),(R (R Z2537 u81 81) u114 114),Z3733⟩,⟨Z787,(R u101 Z1898 101),(R u62 (R u50 Z2771 50) 62),(R Z3901 u86 86)⟩⟩,⟨⟨⟨Z261,Z4041,Z261,Z261⟩,(R u84 Z1227 84),Z2201,Z3245⟩,⟨⟨Z496,Z4130,Z496,Z496⟩,Z1560,Z2386,Z3506⟩,⟨Z694,(R u50 Z1732 50),Z2632,Z3780⟩,⟨Z806,(R u101 Z1937 101),Z2833,Z3921⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4061,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1341,Z2262,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z540,Z4164,Z540,Z540⟩,Z1586,Z2430,Z3610⟩,⟨(R u7 Z722 7),Z1830,(R u50 Z2659 50),Z3829⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2026,Z2872,Z3945⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4083,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2316 101),Z3339⟩,⟨Z576,(R (R Z1629 u30 30) u64 64),Z2476,Z3666⟩,⟨Z764,Z1866,(R u101 Z2738 101),Z3873⟩,⟨(R (R Z1102 u18 18) u30 30),(R u57 Z2074 57),(R u57 Z2927 57),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z389 1),Z4088,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u60 Z1401 60),Z2329,Z3382⟩,⟨(R Z593 u92 92),Z1635,Z2483,Z3689⟩,⟨Z772,(R u37 Z1873 37),(R u50 Z2754 50),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1184,(R Z2164 u122 122),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z467,Z4113,Z467,Z467⟩,(R u90 Z1527 90),Z2362,Z3439⟩,⟨Z644,(R u37 (R u1 Z1678 1) 37),(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3755⟩,⟨Z795,(R u37 Z1906 37),(R (R (R Z2805 u86 86) u114 114) u126 126),Z3908⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4049,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R u57 Z1253 57),(R Z2219 u123 123),Z3253⟩,⟨⟨Z514,Z4136,Z514,Z514⟩,Z1568,Z2401,Z3572⟩,⟨Z701,Z1773,(R Z2644 u123 123),Z3787⟩,⟨Z917,Z1958,Z2841,Z3926⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4068,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1349,(R Z2274 u124 124),Z3319⟩,⟨Z547,Z1594,(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨(R u71 Z739 71),(R Z1844 u44 44),(R u84 Z2683 84),Z3840⟩,⟨Z1025,Z2034,(R Z2884 u64 64),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1158 71),Z2112,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z428 65),Z4094,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1447,(R u62 Z2339 62),Z3388⟩,⟨(R Z598 u92 92),Z1646,Z2487,Z3708⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),(R u62 Z2762 62),Z3882⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4034,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1202,(R Z2169 u122 122),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u90 Z476 90),Z4117,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1553,Z2373,Z3449⟩,⟨Z659,(R u101 (R u65 Z1704 65) 101),Z2594,Z3759⟩,⟨Z799,(R u37 Z1911 37),Z2811,Z3913⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4053,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2250,(R Z3260 u123 123)⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,Z1579,Z2411,Z3581⟩,⟨Z705,Z1799,(R u50 Z2648 50),Z3821⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1974 7) 37),Z2855,Z3932⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1364 u59 59),(R u37 Z2285 37),Z3324⟩,⟨Z558,Z1600,Z2463,Z3651⟩,⟨(R u71 Z746 71),Z1849,(R u37 Z2710 37),Z3860⟩,⟨(R Z1046 u5 5),Z2054,Z2906,Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4002 u86 86),Z88,Z88⟩,(R u71 Z1167 71),Z2126,(R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60)⟩,⟨⟨Z444,Z4102,Z444,Z444⟩,(R (R Z1472 u30 30) u61 61),Z2344,Z3420⟩,⟨Z609,(R Z1654 u92 92),(R u57 (R u50 Z2497 50) 57),Z3718⟩,⟨Z782,(R u101 Z1892 101),(R u62 Z2767 62),Z3896⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4038,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1217,(R (R Z2193 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u90 Z485 90),Z4123,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1557,Z2382,Z3472⟩,⟨Z681,(R u50 Z1726 50),(R Z2615 u59 59),Z3775⟩,⟨Z803,(R u101 Z1933 101),Z2829,Z3918⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4057,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 (R u82 Z1319 82) 90),Z2256,Z3299⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,Z1583,Z2418,Z3593⟩,⟨(R u7 Z714 7),Z1818,Z2653,Z3826⟩,⟨(R Z969 u81 81),(R u101 (R u71 Z2000 71) 101),Z2860,(R Z3941 u86 86)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4079,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1378,(R u101 Z2307 101),Z3333⟩,⟨(R Z571 u44 44),Z1611,Z2471,Z3661⟩,⟨Z758,Z1858,(R u101 Z2729 101),Z3864⟩,⟨Z1092,Z2064,Z2910,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4006 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,Z1496,(R u62 Z2349 62),Z3428⟩,⟨Z631,Z1659,(R u50 Z2544 50),Z3746⟩,⟨Z788,(R u101 Z1899 101),(R u50 Z2772 50),(R Z3902 u86 86)⟩⟩,⟨⟨⟨Z264,Z4042,Z264,Z264⟩,Z1228,Z2203,Z3246⟩,⟨⟨Z499,Z4131,Z499,Z499⟩,Z1562,Z2388,Z3522⟩,⟨Z696,Z1749,Z2633,Z3782⟩,⟨Z808,(R u101 Z1938 101),Z2834,Z3922⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4064,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1342,Z2264,(R (R Z3312 u124 124) u126 126)⟩,⟨Z541,Z1588,Z2432,Z3613⟩,⟨(R u7 Z723 7),Z1831,(R u60 (R u50 Z2661 50) 60),Z3830⟩,⟨(R u84 Z1002 84),Z2028,Z2875,Z3946⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4084,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2317 101),Z3341⟩,⟨Z579,(R (R Z1630 u30 30) u64 64),Z2477,Z3668⟩,⟨Z768,Z1867,(R u101 Z2740 101),Z3874⟩,⟨Z1129,(R u57 Z2076 57),(R u57 Z2928 57),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1145 7),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),Z4089,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u60 Z1404 60),Z2330,Z3384⟩,⟨(R Z595 u92 92),Z1636,Z2484,Z3692⟩,⟨Z773,(R u37 Z1879 37),(R u62 Z2755 62),Z3879⟩⟩,⟨⟨⟨Z141,(R Z4012 u86 86),Z141,Z141⟩,Z1191,(R Z2166 u122 122),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u90 Z469 90),Z4114,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u90 Z1532 90),Z2366,Z3443⟩,⟨(R Z649 u69 69),(R u101 (R u65 Z1692 65) 101),(R (R u50 (R Z2565 u18 18) 50) u58 58),Z3756⟩,⟨Z796,(R u37 Z1907 37),Z2806,Z3909⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4050,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u57 Z1254 57),(R Z2220 u123 123),Z3257⟩,⟨⟨Z515,Z4139,Z515,Z515⟩,Z1569,Z2404,Z3574⟩,⟨Z702,Z1787,(R Z2645 u123 123),Z3791⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),Z2843,Z3929⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4069,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1353,(R Z2275 u124 124),Z3321⟩,⟨Z549,Z1595,(R (R Z2458 u44 44) u64 64),Z3644⟩,⟨(R u71 Z740 71),Z1845,(R u84 Z2692 84),Z3854⟩,⟨Z1028,Z2049,(R Z2885 u64 64),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3979,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1161 71),Z2117,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z436,Z4095,Z436,Z436⟩,(R (R Z1469 u30 30) u61 61),(R u62 Z2341 62),Z3390⟩,⟨Z599,Z1648,Z2488,Z3710⟩,⟨Z778,(R u101 Z1889 101),(R u62 (R u50 Z2764 50) 62),Z3883⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4035,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1205 u20 20),Z2170,Z3211⟩,⟨⟨(R u90 Z478 90),Z4118,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1554,(R Z2376 u126 126),Z3454⟩,⟨Z663,Z1712,Z2600,Z3760⟩,⟨Z800,(R u37 Z1913 37),Z2813,Z3914⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1274 121),Z2251,(R Z3262 u123 123)⟩,⟨⟨Z523,Z4146,Z523,Z523⟩,Z1580,Z2412,Z3586⟩,⟨(R u7 Z707 7),Z1813,(R u60 (R u50 Z2649 50) 60),Z3823⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1988 71) 101),Z2856,Z3937⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4074,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1365 u59 59),(R u37 Z2294 37),Z3326⟩,⟨(R Z568 u44 44),Z1603,Z2465,Z3652⟩,⟨(R u71 Z748 71),Z1852,(R u37 Z2712 37),Z3861⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2055,Z2907,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4003 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),Z2135,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z447,Z4103,Z447,Z447⟩,Z1477,(R u62 Z2345 62),Z3424⟩,⟨(R Z621 u5 5),(R Z1655 u92 92),(R u57 Z2499 57),Z3719⟩,⟨Z783,(R u101 Z1895 101),(R u62 Z2768 62),Z3897⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4039,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u84 Z1225 84),(R (R Z2194 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z488 u66 66),Z4124,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1558,Z2383,Z3500⟩,⟨Z686,(R u50 Z1728 50),(R Z2616 u59 59),Z3776⟩,⟨Z804,(R u101 Z1934 101),Z2830,Z3919⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u90 (R u82 Z1331 82) 90),Z2258,Z3300⟩,⟨⟨Z535,Z4158,Z535,Z535⟩,Z1584,Z2420,Z3596⟩,⟨(R u7 Z716 7),Z1819,(R u60 Z2655 60),Z3827⟩,⟨(R u84 (R u82 Z997 82) 84),Z2011,Z2862,Z3943⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4080,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1384,(R u101 Z2311 101),Z3337⟩,⟨(R Z572 u44 44),Z1612,Z2472,Z3663⟩,⟨Z759,Z1859,(R u101 Z2732 101),Z3866⟩,⟨(R (R Z1098 u18 18) u30 30),(R u57 Z2067 57),Z2911,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4007 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),(R (R Z2143 u44 44) u58 58),(R u121 Z3149 121)⟩,⟨⟨Z458,Z4107,Z458,Z458⟩,Z1497,Z2351,Z3432⟩,⟨Z632,(R u37 (R u1 Z1666 1) 37),(R u50 Z2547 50),Z3749⟩,⟨Z790,(R u101 Z1901 101),(R u62 Z2773 62),Z3905⟩⟩,⟨⟨⟨Z267,Z4043,Z267,Z267⟩,(R u57 Z1248 57),Z2205,Z3247⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,Z1563,Z2389,Z3531⟩,⟨Z698,(R (R Z1761 u66 66) u114 114),Z2639,Z3783⟩,⟨Z809,(R u101 Z1939 101),Z2836,Z3923⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4065,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1344,Z2267,(R (R Z3313 u124 124) u126 126)⟩,⟨Z544,Z1589,Z2434,Z3615⟩,⟨(R u7 Z725 7),(R Z1839 u44 44),(R u60 Z2664 60),Z3833⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2029,(R Z2880 u64 64),Z3947⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4085,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2320 101),Z3351⟩,⟨Z581,(R Z1631 u64 64),Z2479,Z3670⟩,⟨Z769,Z1868,(R u101 Z2742 101),Z3875⟩,⟨(R u7 Z1132 7),(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3968⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
